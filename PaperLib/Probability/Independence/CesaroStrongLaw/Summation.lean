module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Cesàro, Riesz, and Fejér Means, van der Corput's Inequality, and Robbins' Identity

Domain-agnostic summation identities and exponential-sum inequalities for 1-indexed Cesàro, Riesz,
and Fejér means in real modules and seminormed spaces, the general van der Corput fundamental
inequality for arbitrary complex sequences (without any boundedness assumption), and Robbins'
variance identity and geometric-series bounds for partial products of unit-modulus independent
complex random variables.

## Main declarations

* `PaperLib.ProbabilityTheory.cesaroMean`, `PaperLib.ProbabilityTheory.rieszMean`,
  `PaperLib.ProbabilityTheory.fejerMean`:
  1-indexed Cesàro, Riesz, and Fejér means on any real module `E`, with `_def`, `@[simp, grind =]`
  evaluations, linearity, constant-sequence values, complex/real formulas, norm bounds, and
  nontrivial witnesses on `ℝ`.
* `PaperLib.ProbabilityTheory.sum_Icc_sub_smul_eq_sum_Ico_sum`,
  `PaperLib.ProbabilityTheory.sum_Icc_smul_eq_smul_sum_sub_sum_Ico`,
  `PaperLib.ProbabilityTheory.cesaroMean_sub_fejerMean`,
  `PaperLib.ProbabilityTheory.cesaroMean_sub_fejerMean_eq_half_rieszMean`,
  `PaperLib.ProbabilityTheory.cesaroMean_eq_abel_rieszMean`: summation-by-parts identities.
* `PaperLib.ProbabilityTheory.tendsto_cesaroMean_of_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_fejerMean_of_tendsto_cesaroMean`,
  `PaperLib.ProbabilityTheory.tendsto_rieszMean_of_tendsto_cesaroMean`,
  `PaperLib.ProbabilityTheory.tendsto_cesaroMean_of_tendsto_rieszMean`,
  `PaperLib.ProbabilityTheory.tendsto_cesaroMean_iff_tendsto_rieszMean`,
  `PaperLib.ProbabilityTheory.tendsto_fejerMean_zero_of_tendsto_cesaroMean_zero`,
  `PaperLib.ProbabilityTheory.tendsto_fejer_zero_of_tendsto_cesaro_zero`:
  Cesàro–Riesz–Fejér convergence.
* `PaperLib.ProbabilityTheory.norm_sum_Icc_sq_eq_sum_norm_sq_add_two_mul_sum`,
  `PaperLib.ProbabilityTheory.norm_sum_Icc_sq_le_vanDerCorput`,
  `PaperLib.ProbabilityTheory.norm_cesaro_prod_sq_le_vanDerCorput`,
  `PaperLib.ProbabilityTheory.norm_cesaro_prod_range_sq_le_vanDerCorput`,
  `PaperLib.ProbabilityTheory.norm_cesaro_exp_sum_sq_le_vanDerCorput`,
  `PaperLib.ProbabilityTheory.norm_cesaro_exp_sum_range_sq_le_vanDerCorput`: general van der Corput
  inequality and unit-modulus / exponential-sum specializations (1-indexed and 0-indexed).
* `PaperLib.ProbabilityTheory.norm_cesaro_prod_range_sq_eq_robbins`,
  `PaperLib.ProbabilityTheory.norm_cesaro_prod_sq_eq_robbins`,
  `PaperLib.ProbabilityTheory.norm_cesaro_exp_sum_sq_eq_robbins`,
  `PaperLib.ProbabilityTheory.norm_cesaro_exp_sum_range_sq_eq_robbins`,
  `PaperLib.ProbabilityTheory.robbins_geometric_double_sum_le_mul_sub_one`,
  `PaperLib.ProbabilityTheory.robbins_geometric_double_sum_le_sub_one`,
  `PaperLib.ProbabilityTheory.robbins_geometric_double_sum_le`,
  `PaperLib.ProbabilityTheory.integrable_norm_cesaro_prod_range_sq`,
  `PaperLib.ProbabilityTheory.integral_norm_cesaro_prod_range_sq_eq`,
  `PaperLib.ProbabilityTheory.integral_norm_cesaro_prod_range_sq_eq_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_norm_cesaro_prod_range_sq_le_robbins`,
  `PaperLib.ProbabilityTheory.integral_norm_cesaro_prod_range_sq_le_sub_one_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_norm_cesaro_prod_range_sq_le_of_iIndepFun`:
  Robbins' deterministic identities, geometric double-sum bounds, and independent variance bounds.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace PaperLib.ProbabilityTheory
open _root_.ProbabilityTheory

/-! ### 1. Cesàro, Riesz, and Fejér 1-indexed means -/

section MeansMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- 1-indexed Cesàro mean $\frac{1}{L} \sum_{l=1}^L a_l$ of `a : ℕ → E` (`0` at `L = 0`). -/
@[expose] noncomputable def cesaroMean (a : ℕ → E) (L : ℕ) : E :=
  ((L : ℝ)⁻¹) • ∑ l ∈ Finset.Icc 1 L, a l

/-- 1-indexed Riesz mean $\frac{2}{L^2} \sum_{l=1}^L l a_l$ of `a : ℕ → E` (`0` at `L = 0`). -/
@[expose] noncomputable def rieszMean (a : ℕ → E) (L : ℕ) : E :=
  (2 / (L : ℝ) ^ 2) • ∑ l ∈ Finset.Icc 1 L, (l : ℝ) • a l

/-- 1-indexed Fejér mean $\frac{1}{L} \sum_{l=1}^L \frac{L - l}{L} a_l$ (`0` at `L = 0`). -/
@[expose] noncomputable def fejerMean (a : ℕ → E) (L : ℕ) : E :=
  ((L : ℝ)⁻¹) • ∑ l ∈ Finset.Icc 1 L, (((L : ℝ) - (l : ℝ)) / (L : ℝ)) • a l

/-- Explicit formula for `PaperLib.ProbabilityTheory.cesaroMean`. -/
theorem cesaroMean_def (a : ℕ → E) (L : ℕ) :
    cesaroMean a L = ((L : ℝ)⁻¹) • ∑ l ∈ Finset.Icc 1 L, a l := rfl

/-- Explicit formula for `PaperLib.ProbabilityTheory.rieszMean`. -/
theorem rieszMean_def (a : ℕ → E) (L : ℕ) :
    rieszMean a L = (2 / (L : ℝ) ^ 2) • ∑ l ∈ Finset.Icc 1 L, (l : ℝ) • a l := rfl

/-- Explicit formula for `PaperLib.ProbabilityTheory.fejerMean`. -/
theorem fejerMean_def (a : ℕ → E) (L : ℕ) :
    fejerMean a L = ((L : ℝ)⁻¹) • ∑ l ∈ Finset.Icc 1 L, (((L : ℝ) - (l : ℝ)) / (L : ℝ)) • a l :=
  rfl

@[simp, grind =] theorem cesaroMean_zero (a : ℕ → E) : cesaroMean a 0 = 0 := by simp [cesaroMean]

@[simp, grind =] theorem rieszMean_zero (a : ℕ → E) : rieszMean a 0 = 0 := by simp [rieszMean]

@[simp, grind =] theorem fejerMean_zero (a : ℕ → E) : fejerMean a 0 = 0 := by simp [fejerMean]

@[simp, grind =] theorem cesaroMean_one (a : ℕ → E) : cesaroMean a 1 = a 1 := by simp [cesaroMean]

@[simp, grind =] theorem rieszMean_one (a : ℕ → E) : rieszMean a 1 = (2 : ℝ) • a 1 := by
  simp [rieszMean]

@[simp, grind =] theorem fejerMean_one (a : ℕ → E) : fejerMean a 1 = 0 := by simp [fejerMean]

@[simp, grind =] theorem cesaroMean_zero_left (L : ℕ) : cesaroMean (0 : ℕ → E) L = 0 := by
  simp [cesaroMean]

@[simp, grind =] theorem rieszMean_zero_left (L : ℕ) : rieszMean (0 : ℕ → E) L = 0 := by
  simp [rieszMean]

@[simp, grind =] theorem fejerMean_zero_left (L : ℕ) : fejerMean (0 : ℕ → E) L = 0 := by
  simp [fejerMean]

/-- Pointwise congruence on `Finset.Icc 1 L` for `cesaroMean`. -/
theorem cesaroMean_congr {a b : ℕ → E} {L : ℕ} (h : ∀ l ∈ Finset.Icc 1 L, a l = b l) :
    cesaroMean a L = cesaroMean b L := by simp only [cesaroMean]; rw [Finset.sum_congr rfl h]

/-- Since the $l = L$ term vanishes, `fejerMean` can be summed over `Finset.Ico 1 L`. -/
theorem fejerMean_eq_sum_Ico (a : ℕ → E) (L : ℕ) :
    fejerMean a L = ((L : ℝ)⁻¹) • ∑ l ∈ Finset.Ico 1 L, (((L : ℝ) - (l : ℝ)) / (L : ℝ)) • a l := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [fejerMean_def]; congr 1
    have hs : Finset.Icc 1 L = insert L (Finset.Ico 1 L) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hs, Finset.sum_insert (by simp)]; simp

private lemma sum_Icc_natCast_eq (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, (l : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 L), ih]; push_cast; ring

private lemma sum_Ico_natCast_eq (L : ℕ) :
    ∑ l ∈ Finset.Ico 1 L, (l : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hs : Finset.Icc 1 L = insert L (Finset.Ico 1 L) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have h := sum_Icc_natCast_eq L; rw [hs, Finset.sum_insert (by simp)] at h; linarith

/-- The 1-indexed Cesàro mean of a constant sequence equals that constant for `1 ≤ L`. -/
theorem cesaroMean_const (c : E) {L : ℕ} (hL : 1 ≤ L) : cesaroMean (fun _ ↦ c) L = c := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [cesaroMean, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hL0, one_smul]

/-- The 1-indexed Riesz mean of a constant sequence at `1 ≤ L`. -/
theorem rieszMean_const (c : E) {L : ℕ} (hL : 1 ≤ L) :
    rieszMean (fun _ ↦ c) L = (((L : ℝ) + 1) / (L : ℝ)) • c := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rieszMean_def, ← Finset.sum_smul, sum_Icc_natCast_eq, smul_smul]; congr 1; field_simp [hL0]

/-- The 1-indexed Fejér mean of a constant sequence at `1 ≤ L`. -/
theorem fejerMean_const (c : E) {L : ℕ} (hL : 1 ≤ L) :
    fejerMean (fun _ ↦ c) L = (((L : ℝ) - 1) / (2 * (L : ℝ))) • c := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fejerMean_def, ← Finset.sum_smul, smul_smul]
  have hsum : ∑ l ∈ Finset.Icc 1 L, (((L : ℝ) - (l : ℝ)) / (L : ℝ)) = ((L : ℝ) - 1) / 2 := by
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, div_self hL0, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← Finset.sum_div, sum_Icc_natCast_eq]
    field_simp [hL0]; ring
  rw [hsum]; congr 1; field_simp [hL0]

/-- Additivity of `cesaroMean`. -/
theorem cesaroMean_add (a b : ℕ → E) (L : ℕ) :
    cesaroMean (a + b) L = cesaroMean a L + cesaroMean b L := by
  simp only [cesaroMean, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `cesaroMean`. -/
theorem cesaroMean_smul (r : ℝ) (a : ℕ → E) (L : ℕ) :
    cesaroMean (r • a) L = r • cesaroMean a L := by
  simp only [cesaroMean, Pi.smul_apply, ← Finset.smul_sum]; exact smul_comm _ _ _

/-- Additivity of `rieszMean`. -/
theorem rieszMean_add (a b : ℕ → E) (L : ℕ) :
    rieszMean (a + b) L = rieszMean a L + rieszMean b L := by
  simp only [rieszMean, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `rieszMean`. -/
theorem rieszMean_smul (r : ℝ) (a : ℕ → E) (L : ℕ) :
    rieszMean (r • a) L = r • rieszMean a L := by
  simp only [rieszMean, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _, ← Finset.smul_sum]; exact smul_comm _ _ _

/-- Additivity of `fejerMean`. -/
theorem fejerMean_add (a b : ℕ → E) (L : ℕ) :
    fejerMean (a + b) L = fejerMean a L + fejerMean b L := by
  simp only [fejerMean, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `fejerMean`. -/
theorem fejerMean_smul (r : ℝ) (a : ℕ → E) (L : ℕ) :
    fejerMean (r • a) L = r • fejerMean a L := by
  simp only [fejerMean, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _, ← Finset.smul_sum]; exact smul_comm _ _ _

end MeansMonoid

section MeansGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation commutes with `cesaroMean`. -/
theorem cesaroMean_neg (a : ℕ → E) (L : ℕ) : cesaroMean (-a) L = -cesaroMean a L := by
  simp only [cesaroMean, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

/-- Subtraction commutes with `cesaroMean`. -/
theorem cesaroMean_sub (a b : ℕ → E) (L : ℕ) :
    cesaroMean (a - b) L = cesaroMean a L - cesaroMean b L := by
  rw [sub_eq_add_neg, cesaroMean_add, cesaroMean_neg, ← sub_eq_add_neg]

/-- Negation commutes with `rieszMean`. -/
theorem rieszMean_neg (a : ℕ → E) (L : ℕ) : rieszMean (-a) L = -rieszMean a L := by
  simp only [rieszMean, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Subtraction commutes with `rieszMean`. -/
theorem rieszMean_sub (a b : ℕ → E) (L : ℕ) :
    rieszMean (a - b) L = rieszMean a L - rieszMean b L := by
  rw [sub_eq_add_neg, rieszMean_add, rieszMean_neg, ← sub_eq_add_neg]

/-- Negation commutes with `fejerMean`. -/
theorem fejerMean_neg (a : ℕ → E) (L : ℕ) : fejerMean (-a) L = -fejerMean a L := by
  simp only [fejerMean, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Subtraction commutes with `fejerMean`. -/
theorem fejerMean_sub (a b : ℕ → E) (L : ℕ) :
    fejerMean (a - b) L = fejerMean a L - fejerMean b L := by
  rw [sub_eq_add_neg, fejerMean_add, fejerMean_neg, ← sub_eq_add_neg]

end MeansGroup

section MeansScalar

/-- Scalar multiplication formula for `cesaroMean` on `ℝ`. -/
theorem cesaroMean_real_eq (a : ℕ → ℝ) (L : ℕ) :
    cesaroMean a L = (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 L, a l := rfl

/-- Complex multiplication formula for `cesaroMean` on `ℂ`. -/
theorem cesaroMean_complex_eq (a : ℕ → ℂ) (L : ℕ) :
    cesaroMean a L = (L : ℂ)⁻¹ * ∑ l ∈ Finset.Icc 1 L, a l := by
  simp [cesaroMean, Complex.real_smul]

/-- Complex multiplication formula for `rieszMean` on `ℂ`. -/
theorem rieszMean_complex_eq (a : ℕ → ℂ) (L : ℕ) :
    rieszMean a L = (2 / (L : ℂ) ^ 2) * ∑ l ∈ Finset.Icc 1 L, (l : ℂ) * a l := by
  simp [rieszMean, Complex.real_smul]

/-- Complex multiplication formula for `fejerMean` on `ℂ`. -/
theorem fejerMean_complex_eq (a : ℕ → ℂ) (L : ℕ) :
    fejerMean a L =
      (L : ℂ)⁻¹ * ∑ l ∈ Finset.Icc 1 L, (((L : ℂ) - (l : ℂ)) / (L : ℂ)) * a l := by
  simp [fejerMean, Complex.real_smul]

end MeansScalar

section MeansNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle inequality bound for `cesaroMean`. -/
theorem norm_cesaroMean_le (a : ℕ → E) (L : ℕ) :
    ‖cesaroMean a L‖ ≤ (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 L, ‖a l‖ := by
  rw [cesaroMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg L))

/-- Uniform norm bound for `cesaroMean` when all terms on `Finset.Icc 1 L` have norm at most `B`. -/
theorem norm_cesaroMean_le_of_le {a : ℕ → E} {L : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ l ∈ Finset.Icc 1 L, ‖a l‖ ≤ B) : ‖cesaroMean a L‖ ≤ B := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simpa using hB
  · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    calc ‖cesaroMean a L‖ ≤ (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 L, ‖a l‖ := norm_cesaroMean_le a L
      _ ≤ (L : ℝ)⁻¹ * ∑ _l ∈ Finset.Icc 1 L, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum ha) (inv_nonneg.mpr (Nat.cast_nonneg L))
      _ = B := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hL0]

/-- Triangle inequality bound for `rieszMean`. -/
theorem norm_rieszMean_le (a : ℕ → E) (L : ℕ) :
    ‖rieszMean a L‖ ≤ (2 / (L : ℝ) ^ 2) * ∑ l ∈ Finset.Icc 1 L, (l : ℝ) * ‖a l‖ := by
  rw [rieszMean_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg l)]

/-- Triangle inequality bound for `fejerMean`. -/
theorem norm_fejerMean_le (a : ℕ → E) (L : ℕ) :
    ‖fejerMean a L‖ ≤
      (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 L, (((L : ℝ) - (l : ℝ)) / (L : ℝ)) * ‖a l‖ := by
  rw [fejerMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_))
    (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hle : (l : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hl).2
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg L))]

end MeansNorm

section MeansWitnesses

/-- Concrete witness on `ℝ`: `cesaroMean` of the constant sequence `1` equals `1` for `1 ≤ L`. -/
theorem cesaroMean_const_one_eq_one {L : ℕ} (hL : 1 ≤ L) :
    cesaroMean (fun _ ↦ (1 : ℝ)) L = 1 := cesaroMean_const (1 : ℝ) hL

/-- Concrete witness on `ℝ`: `rieszMean` of the constant sequence `1` at `L = 2` is `3 / 2`. -/
theorem rieszMean_const_one_two : rieszMean (fun _ ↦ (1 : ℝ)) 2 = 3 / 2 := by
  rw [rieszMean_const (1 : ℝ) (by decide : 1 ≤ 2)]; norm_num

/-- Concrete witness on `ℝ`: `fejerMean` of the constant sequence `1` at `L = 2` is `1 / 4`. -/
theorem fejerMean_const_one_two : fejerMean (fun _ ↦ (1 : ℝ)) 2 = 1 / 4 := by
  rw [fejerMean_const (1 : ℝ) (by decide : 1 ≤ 2)]; norm_num

/-- Non-vacuity witness on `ℝ`: `cesaroMean`, `rieszMean`, and `fejerMean` are all nonzero at
`L = 2` for the constant sequence `1`. -/
theorem exists_nontrivial_means_nonzero :
    ∃ (a : ℕ → ℝ) (L : ℕ), cesaroMean a L ≠ 0 ∧ rieszMean a L ≠ 0 ∧ fejerMean a L ≠ 0 :=
  ⟨fun _ ↦ (1 : ℝ), 2,
    by rw [cesaroMean_const_one_eq_one (by decide : 1 ≤ 2)]; norm_num,
    by rw [rieszMean_const_one_two]; norm_num, by rw [fejerMean_const_one_two]; norm_num⟩

end MeansWitnesses

/-! ### 2. Summation-by-parts and Riesz–Cesàro–Fejér equivalence -/

section SummationByParts

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Summation by parts: $\sum_{l=1}^L (L - l) a_l = \sum_{l=1}^{L-1} \sum_{k=1}^l a_k$. -/
theorem sum_Icc_sub_smul_eq_sum_Ico_sum (a : ℕ → E) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, ((L : ℝ) - (l : ℝ)) • a l =
      ∑ l ∈ Finset.Ico 1 L, ∑ k ∈ Finset.Icc 1 l, a k := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 L)]
    simp only [sub_self, zero_smul, add_zero]
    rw [Finset.sum_congr rfl fun l _ ↦ by
      rw [show ((L + 1 : ℕ) : ℝ) - (l : ℝ) = ((L : ℝ) - (l : ℝ)) + 1 by push_cast; ring,
        add_smul, one_smul], Finset.sum_add_distrib, ih]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · rw [Finset.sum_Ico_succ_top hL]

/-- Expresses `fejerMean` as a weighted average of lower-order `cesaroMean`s. -/
theorem fejerMean_eq_sum_Ico_cesaroMean (a : ℕ → E) (L : ℕ) :
    fejerMean a L = ((L : ℝ) ^ 2)⁻¹ • ∑ l ∈ Finset.Ico 1 L, (l : ℝ) • cesaroMean a l := by
  rcases Nat.eq_zero_or_pos L with rfl | _hL
  · simp
  · have hinner : ∑ l ∈ Finset.Ico 1 L, (l : ℝ) • cesaroMean a l =
        ∑ l ∈ Finset.Ico 1 L, ∑ k ∈ Finset.Icc 1 l, a k :=
      Finset.sum_congr rfl fun l hl ↦ by
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hl).1; omega)
        rw [cesaroMean_def, smul_smul, mul_inv_cancel₀ hl0, one_smul]
    rw [hinner, ← sum_Icc_sub_smul_eq_sum_Ico_sum, fejerMean_def]
    simp_rw [div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum, smul_smul]; congr 1; ring

end SummationByParts

section SummationByPartsGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact difference between the 1-indexed Cesàro mean and Fejér mean. -/
theorem cesaroMean_sub_fejerMean (a : ℕ → E) (L : ℕ) :
    cesaroMean a L - fejerMean a L = ((L : ℝ) ^ 2)⁻¹ • ∑ l ∈ Finset.Icc 1 L, (l : ℝ) • a l := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    rw [cesaroMean_def, fejerMean_def, ← smul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∑ l ∈ Finset.Icc 1 L, (a l - (((L : ℝ) - (l : ℝ)) / (L : ℝ)) • a l) =
        (L : ℝ)⁻¹ • ∑ l ∈ Finset.Icc 1 L, (l : ℝ) • a l := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show a l - (((L : ℝ) - (l : ℝ)) / (L : ℝ)) • a l =
          (1 - ((L : ℝ) - (l : ℝ)) / (L : ℝ)) • a l by rw [sub_smul, one_smul], smul_smul]
      congr 1; field_simp [hL0]; ring
    rw [hterm, smul_smul]; congr 1; ring

/-- `cesaroMean a L - fejerMean a L = (2 : ℝ)⁻¹ • rieszMean a L` for all `L : ℕ`. -/
theorem cesaroMean_sub_fejerMean_eq_half_rieszMean (a : ℕ → E) (L : ℕ) :
    cesaroMean a L - fejerMean a L = (2 : ℝ)⁻¹ • rieszMean a L := by
  rw [cesaroMean_sub_fejerMean, rieszMean_def, smul_smul]; congr 1; ring

/-- Summation by parts:
$\sum_{l=1}^L l a_l = L \sum_{k=1}^L a_k - \sum_{l=1}^{L-1} \sum_{k=1}^l a_k$. -/
theorem sum_Icc_smul_eq_smul_sum_sub_sum_Ico (a : ℕ → E) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, (l : ℝ) • a l =
      (L : ℝ) • ∑ k ∈ Finset.Icc 1 L, a k - ∑ l ∈ Finset.Ico 1 L, ∑ k ∈ Finset.Icc 1 l, a k := by
  have h := sum_Icc_sub_smul_eq_sum_Ico_sum a L
  simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum] at h
  exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)

/-- Abel summation identity expressing `cesaroMean` in terms of `rieszMean` for `1 ≤ L`. -/
theorem cesaroMean_eq_abel_rieszMean (a : ℕ → E) {L : ℕ} (hL : 1 ≤ L) :
    cesaroMean a L = (2 : ℝ)⁻¹ • rieszMean a L +
      (2 : ℝ)⁻¹ • ((L : ℝ)⁻¹ • ∑ l ∈ Finset.Ico 1 L,
        ((l : ℝ) / ((l : ℝ) + 1)) • rieszMean a l) := by
  let R : ℕ → E := fun m ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) • a k
  have hR_sum : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, a k =
      (n : ℝ)⁻¹ • R n + ∑ l ∈ Finset.Ico 1 n, ((l : ℝ) * ((l : ℝ) + 1))⁻¹ • R l := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [R]
      · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih hm, Finset.sum_Ico_succ_top hm,
          show R (m + 1) = R m + ((m + 1 : ℕ) : ℝ) • a (m + 1) from
            Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) _,
          smul_add, smul_smul, inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), one_smul]
        conv_lhs => rw [show (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ + ((m : ℝ) * ((m : ℝ) + 1))⁻¹ by
          push_cast; field_simp [hm0, hm1], add_smul]
        abel
  have hR_riesz : ∀ l : ℕ, 1 ≤ l → R l = ((l : ℝ) ^ 2 / 2) • rieszMean a l := fun l hl ↦ by
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [rieszMean_def, smul_smul,
      show (l : ℝ) ^ 2 / 2 * (2 / (l : ℝ) ^ 2) = 1 by field_simp [hl0], one_smul]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cesaroMean_def, hR_sum L hL, smul_add, smul_smul, hR_riesz L hL, smul_smul,
    show (L : ℝ)⁻¹ * (L : ℝ)⁻¹ * ((L : ℝ) ^ 2 / 2) = (2 : ℝ)⁻¹ by field_simp [hL0]]
  congr 1; rw [smul_comm (2 : ℝ)⁻¹ (L : ℝ)⁻¹]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl_s : (l : ℝ) + 1 ≠ 0 := by positivity
  rw [hR_riesz l hl1, smul_smul, smul_smul]; congr 1; field_simp [hl0, hl_s]

end SummationByPartsGroup

section Convergence

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_cesaroMean_zero_of_tendsto_zero {a : ℕ → E}
    (ha : Tendsto a atTop (𝓝 0)) : Tendsto (cesaroMean a) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢; intro ε hε
  obtain ⟨M₀, hM₀⟩ := ha (ε / 2) (half_pos hε)
  set M : ℕ := max M₀ 1
  set C : ℝ := ∑ l ∈ Finset.Ico 1 M, ‖a l‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max M (max N₀ 1), fun L hL ↦ ?_⟩
  have hML : M ≤ L := (le_max_left _ _).trans hL
  have hNL : N₀ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.Icc 1 L = Finset.Ico 1 M ∪ Finset.Icc M L := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 M) (Finset.Icc M L) :=
    Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1; simp only [Finset.mem_Icc] at h2; omega
  rw [dist_zero_right]
  have hbound : ‖cesaroMean a L‖ ≤ (L : ℝ)⁻¹ * C + (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc M L, ‖a l‖ :=
    (norm_cesaroMean_le a L).trans_eq (by rw [hsplit, Finset.sum_union hdisj, mul_add])
  have hpart1 : (L : ℝ)⁻¹ * C < ε / 2 := by
    have h1 := (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr hNL))
    rw [inv_mul_eq_div, div_lt_iff₀ hLpos]; linarith
  have hpart2 : (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc M L, ‖a l‖ ≤ ε / 2 := by
    have hsum : ∑ l ∈ Finset.Icc M L, ‖a l‖ ≤ ((Finset.Icc M L).card : ℝ) * (ε / 2) :=
      (Finset.sum_le_sum fun l hl ↦ by
        have := hM₀ l ((le_max_left M₀ 1).trans (Finset.mem_Icc.mp hl).1)
        exact (by simpa [dist_zero_right] using this : ‖a l‖ < ε / 2).le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : ((Finset.Icc M L).card : ℝ) ≤ L := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc M L).card ≤ L)
    calc (L : ℝ)⁻¹ * ∑ l ∈ Finset.Icc M L, ‖a l‖
        ≤ (L : ℝ)⁻¹ * (((Finset.Icc M L).card : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hLpos.le)
      _ ≤ (L : ℝ)⁻¹ * ((L : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard (half_pos hε).le) (inv_nonneg.mpr hLpos.le)
      _ = ε / 2 := by field_simp [hLpos.ne']
  linarith

/-- Cesàro's theorem for 1-indexed means: if `a → c` in a real seminormed space, then
`cesaroMean a → c`. -/
theorem tendsto_cesaroMean_of_tendsto {a : ℕ → E} {c : E}
    (ha : Tendsto a atTop (𝓝 c)) : Tendsto (cesaroMean a) atTop (𝓝 c) := by
  have hsub : Tendsto (cesaroMean (fun l ↦ a l - c)) atTop (𝓝 0) :=
    tendsto_cesaroMean_zero_of_tendsto_zero
      (by simpa [sub_self] using ha.sub (tendsto_const_nhds (x := c)))
  refine (by simpa using hsub.add (tendsto_const_nhds (x := c)) :
      Tendsto (fun L ↦ cesaroMean (fun l ↦ a l - c) L + c) atTop (𝓝 c)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  change cesaroMean (a - fun _ ↦ c) L + c = cesaroMean a L
  rw [cesaroMean_sub, cesaroMean_const c hL, sub_add_cancel]

/-- If the Cesàro means of `a` converge to `c`, then the Fejér means converge to `(2 : ℝ)⁻¹ • c`. -/
theorem tendsto_fejerMean_of_tendsto_cesaroMean {a : ℕ → E} {c : E}
    (ha : Tendsto (cesaroMean a) atTop (𝓝 c)) :
    Tendsto (fejerMean a) atTop (𝓝 ((2 : ℝ)⁻¹ • c)) := by
  have hces_norm : Tendsto (cesaroMean (fun l ↦ ‖cesaroMean a l - c‖)) atTop (𝓝 0) :=
    tendsto_cesaroMean_of_tendsto (by simpa using (ha.sub (tendsto_const_nhds (x := c))).norm)
  have herr : Tendsto (fun L : ℕ ↦
      ((L : ℝ) ^ 2)⁻¹ • ∑ l ∈ Finset.Ico 1 L, (l : ℝ) • (cesaroMean a l - c)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) hces_norm)
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((L : ℝ) ^ 2)⁻¹ * ‖∑ l ∈ Finset.Ico 1 L, (l : ℝ) • (cesaroMean a l - c)‖
          ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.Ico 1 L, (L : ℝ) * ‖cesaroMean a l - c‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦
              ?_)) (by positivity)
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg l)]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.mem_Ico.mp hl).2.le) (norm_nonneg _)
        _ = (L : ℝ)⁻¹ * ∑ l ∈ Finset.Ico 1 L, ‖cesaroMean a l - c‖ := by
            rw [← Finset.mul_sum]; field_simp [hL0]
        _ ≤ cesaroMean (fun l ↦ ‖cesaroMean a l - c‖) L := by
            rw [cesaroMean_real_eq]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun l hl ↦ Finset.mem_Icc.mpr
                ⟨(Finset.mem_Ico.mp hl).1, (Finset.mem_Ico.mp hl).2.le⟩)
              (fun _ _ _ ↦ norm_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hcoeff : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) / (2 * (L : ℝ))) atTop (𝓝 ((2 : ℝ)⁻¹)) := by
    refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (2 : ℝ)⁻¹ :
      Tendsto (fun L : ℕ ↦ (2 : ℝ)⁻¹ * ((1 : ℝ) - (L : ℝ)⁻¹)) atTop (𝓝 ((2 : ℝ)⁻¹))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hL0]
  refine (by simpa using herr.add (hcoeff.smul_const c) : Tendsto (fun L : ℕ ↦
      ((L : ℝ) ^ 2)⁻¹ • ∑ l ∈ Finset.Ico 1 L, (l : ℝ) • (cesaroMean a l - c) +
        (((L : ℝ) - 1) / (2 * (L : ℝ))) • c) atTop (𝓝 ((2 : ℝ)⁻¹ • c))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fejerMean_eq_sum_Ico_cesaroMean]
  simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]
  rw [← Finset.sum_smul, sum_Ico_natCast_eq, smul_smul,
    show ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) * ((L : ℝ) - 1) / 2) = ((L : ℝ) - 1) / (2 * (L : ℝ)) by
      field_simp [hL0], sub_add_cancel]

/-- If the Cesàro means of `a` converge to `c`, then the Riesz means converge to `c`. -/
theorem tendsto_rieszMean_of_tendsto_cesaroMean {a : ℕ → E} {c : E}
    (ha : Tendsto (cesaroMean a) atTop (𝓝 c)) : Tendsto (rieszMean a) atTop (𝓝 c) := by
  have hlim : (2 : ℝ) • (c - (2 : ℝ)⁻¹ • c) = c := by
    rw [smul_sub, smul_smul]; norm_num; rw [two_smul, add_sub_cancel_right]
  refine (hlim ▸ (ha.sub (tendsto_fejerMean_of_tendsto_cesaroMean ha)).const_smul (2 : ℝ)).congr
    fun L ↦ by rw [cesaroMean_sub_fejerMean_eq_half_rieszMean, smul_smul]; norm_num

/-- If the Riesz means of `a` converge to `c`, then the Cesàro means converge to `c`. -/
theorem tendsto_cesaroMean_of_tendsto_rieszMean {a : ℕ → E} {c : E}
    (ha : Tendsto (rieszMean a) atTop (𝓝 c)) : Tendsto (cesaroMean a) atTop (𝓝 c) := by
  let b : ℕ → E := fun l ↦ ((l : ℝ) / ((l : ℝ) + 1)) • rieszMean a l
  have hratio : Tendsto (fun l : ℕ ↦ (l : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 1) := by
    have htop : Tendsto (fun l : ℕ ↦ (l : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) - ((l : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp htop)
    refine hinv.congr fun l ↦ ?_
    have hl : (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hl]; ring
  have hb : Tendsto b atTop (𝓝 c) := by simpa [b] using hratio.smul ha
  have hsum_b : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ • ∑ l ∈ Finset.Ico 1 L, b l) atTop (𝓝 c) := by
    have hsub_b : Tendsto (fun L : ℕ ↦ cesaroMean b L - (L : ℝ)⁻¹ • b L) atTop (𝓝 c) := by
      simpa using (tendsto_cesaroMean_of_tendsto hb).sub
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul hb)
    refine hsub_b.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hs : Finset.Icc 1 L = insert L (Finset.Ico 1 L) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [cesaroMean_def, hs, Finset.sum_insert (by simp), smul_add, add_comm, add_sub_cancel_right]
  have hlim : (2 : ℝ)⁻¹ • c + (2 : ℝ)⁻¹ • c = c := by rw [← add_smul]; norm_num
  refine (hlim ▸ (ha.const_smul (2 : ℝ)⁻¹).add (hsum_b.const_smul (2 : ℝ)⁻¹)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  exact (cesaroMean_eq_abel_rieszMean a hL).symm

/-- Equivalence of Cesàro and Riesz summability in any real seminormed space. -/
theorem tendsto_cesaroMean_iff_tendsto_rieszMean {a : ℕ → E} {c : E} :
    Tendsto (cesaroMean a) atTop (𝓝 c) ↔ Tendsto (rieszMean a) atTop (𝓝 c) :=
  ⟨tendsto_rieszMean_of_tendsto_cesaroMean, tendsto_cesaroMean_of_tendsto_rieszMean⟩

/-- Specialization of `tendsto_fejerMean_of_tendsto_cesaroMean` to limit `0`. -/
theorem tendsto_fejerMean_zero_of_tendsto_cesaroMean_zero {a : ℕ → E}
    (ha : Tendsto (cesaroMean a) atTop (𝓝 0)) : Tendsto (fejerMean a) atTop (𝓝 0) := by
  simpa using tendsto_fejerMean_of_tendsto_cesaroMean ha

/-- Complex explicit form of the Cesàro-to-Fejér zero-limit implication:
if $\frac{1}{L}\sum_{l=1}^L a_l \to 0$, then
$\frac{1}{L}\sum_{l=1}^L \frac{L - l}{L} a_l \to 0$. -/
theorem tendsto_fejer_zero_of_tendsto_cesaro_zero {a : ℕ → ℂ}
    (ha : Tendsto (fun L : ℕ ↦ (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L, a l) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ ↦
      (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L, (((L : ℂ) - (l : ℂ)) / (L : ℂ)) * a l)
      atTop (𝓝 0) :=
  (tendsto_fejerMean_zero_of_tendsto_cesaroMean_zero
    (ha.congr fun L ↦ by rw [cesaroMean_complex_eq, one_div])).congr
      fun L ↦ by rw [fejerMean_complex_eq, one_div]

/-- Sharpness witness on `ℝ`: `a n = (-1 : ℝ) ^ n` does not converge, yet its Cesàro, Riesz, and
Fejér means all converge to `0`. -/
theorem exists_not_tendsto_and_tendsto_cesaroMean_zero :
    ∃ a : ℕ → ℝ, (∀ c : ℝ, ¬ Tendsto a atTop (𝓝 c)) ∧
      Tendsto (cesaroMean a) atTop (𝓝 0) ∧
      Tendsto (rieszMean a) atTop (𝓝 0) ∧ Tendsto (fejerMean a) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hsum_bdd : ∀ L : ℕ, |∑ l ∈ Finset.Icc 1 L, a l| ≤ 1 := fun L ↦ by
    have heval : ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l = if Even L then 0 else -1 := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 L), ih]
        by_cases hE : Even L
        · have hO : ¬ Even (L + 1) := by rwa [Nat.even_add_one, not_not]
          simp [hE, hO, pow_succ, hE.neg_one_pow]
        · have hE' : Even (L + 1) := by rwa [Nat.even_add_one]
          simp [hE, hE', hE'.neg_one_pow]
    change |∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ l| ≤ 1; rw [heval]; split_ifs <;> norm_num
  have hces : Tendsto (cesaroMean a) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [cesaroMean_real_eq, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))]
    simpa using mul_le_mul_of_nonneg_left (hsum_bdd L) (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hnot : ∀ c : ℝ, ¬ Tendsto a atTop (𝓝 c) := fun c hc ↦ by
    have heven : Tendsto (fun n : ℕ ↦ a (2 * n)) atTop (𝓝 c) :=
      hc.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have hodd : Tendsto (fun n : ℕ ↦ a (2 * n + 1)) atTop (𝓝 c) :=
      hc.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have h1 : c = 1 := tendsto_nhds_unique heven (by simp [a, pow_mul])
    have h2 : c = -1 := tendsto_nhds_unique hodd (by simp [a, pow_succ, pow_mul])
    linarith
  exact ⟨a, hnot, hces, tendsto_rieszMean_of_tendsto_cesaroMean hces,
    tendsto_fejerMean_zero_of_tendsto_cesaroMean_zero hces⟩

end Convergence

/-! ### 3. General van der Corput fundamental inequality -/

section VanDerCorput

private lemma norm_sq_eq_mul_star_re (w : ℂ) : ‖w‖ ^ 2 = (w * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma mul_star_re_comm (a b : ℂ) : (a * star b).re = (b * star a).re := by
  simp [Complex.mul_re]; ring

private lemma norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (b * star a).re := by
  rw [norm_sq_eq_mul_star_re, norm_sq_eq_mul_star_re, norm_sq_eq_mul_star_re]
  simp only [star_add, add_mul, mul_add, Complex.add_re]; linarith [mul_star_re_comm a b]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f 1
  simp only [Pi.one_apply, mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans_eq (mul_comm _ _)

/-- Exact diagonal/off-diagonal expansion of `‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2`. -/
theorem norm_sum_Icc_sq_eq_sum_norm_sq_add_two_mul_sum (z : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
        2 * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (z n * star (z k)).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), norm_add_sq_complex, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    have hc : (z (N + 1) * star (∑ n ∈ Finset.Icc 1 N, z n)).re =
        ∑ k ∈ Finset.Ico 1 (N + 1), (z (N + 1) * star (z k)).re := by
      rw [star_sum, Finset.mul_sum, Complex.re_sum]; rfl
    rw [hc]; ring

private lemma norm_sum_range_sq_complex (L : ℕ) (f : ℕ → ℂ) :
    ‖∑ r ∈ Finset.range L, f r‖ ^ 2 =
      ∑ r ∈ Finset.range L, ‖f r‖ ^ 2 +
        2 * ∑ r₁ ∈ Finset.range L, ∑ r₂ ∈ Finset.Ico (r₁ + 1) L, (f r₁ * star (f r₂)).re := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, norm_add_sq_complex, ih, Finset.sum_range_succ]
    have hc : (f L * star (∑ r ∈ Finset.range L, f r)).re =
        ∑ r₁ ∈ Finset.range L, (f r₁ * star (f L)).re := by
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun r₁ _ ↦ mul_star_re_comm (f L) (f r₁)
    have hd : ∑ r₁ ∈ Finset.range (L + 1), ∑ r₂ ∈ Finset.Ico (r₁ + 1) (L + 1),
          (f r₁ * star (f r₂)).re =
        (∑ r₁ ∈ Finset.range L, ∑ r₂ ∈ Finset.Ico (r₁ + 1) L, (f r₁ * star (f r₂)).re) +
          ∑ r₁ ∈ Finset.range L, (f r₁ * star (f L)).re := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r₁ hr₁ ↦
        Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hr₁)) _
    rw [hc, hd]; ring

private lemma sum_shift_Icc_window {M : Type*} [AddCommMonoid M] (f : ℤ → M) {N L r : ℕ}
    (hr : r < L) (hf : ∀ k : ℤ, ¬ (1 ≤ k ∧ k ≤ N) → f k = 0) :
    ∑ p ∈ Finset.Icc 1 (N + L - 1), f ((p : ℤ) - (r : ℤ)) = ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) := by
  have h1 : ∑ p ∈ Finset.Icc 1 (N + L - 1), f ((p : ℤ) - (r : ℤ)) =
      ∑ p ∈ (Finset.Icc (1 : ℕ) (N + L - 1)).filter
        (fun p : ℕ ↦ 1 ≤ (p : ℤ) - (r : ℤ) ∧ (p : ℤ) - (r : ℤ) ≤ N),
        f ((p : ℤ) - (r : ℤ)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h
    · rfl
    · exact hf _ h
  rw [h1]; symm
  refine Finset.sum_bij' (fun n _ ↦ n + r) (fun p _ ↦ p - r)
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
    (fun p hp ↦ by simp only [Finset.mem_filter] at hp; rw [Finset.mem_Icc]; omega)
    (fun _ _ ↦ by omega) (fun p hp ↦ by simp only [Finset.mem_filter] at hp; omega)
    (fun _ _ ↦ by congr 1; omega)

private lemma sum_offdiag_shift_Icc (z : ℕ → ℂ) (N L : ℕ) :
    let w : ℤ → ℂ := fun k ↦ if 1 ≤ k ∧ k ≤ N then z k.toNat else 0
    ∑ p ∈ Finset.Icc 1 (N + L - 1),
      ∑ r₁ ∈ Finset.range L, ∑ r₂ ∈ Finset.Ico (r₁ + 1) L,
        (w ((p : ℤ) - (r₁ : ℤ)) * star (w ((p : ℤ) - (r₂ : ℤ)))).re =
      ∑ l ∈ Finset.Ico 1 L, ((L : ℝ) - (l : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (N - l), (z (j + l) * star (z j)).re := by
  intro w
  have hreidx : ∀ p ∈ Finset.Icc 1 (N + L - 1),
      ∑ r₁ ∈ Finset.range L, ∑ r₂ ∈ Finset.Ico (r₁ + 1) L,
        (w ((p : ℤ) - (r₁ : ℤ)) * star (w ((p : ℤ) - (r₂ : ℤ)))).re =
      ∑ l ∈ Finset.Ico 1 L, ∑ r₁ ∈ Finset.range (L - l),
        (w ((p : ℤ) - (r₁ : ℤ)) * star (w ((p : ℤ) - ((r₁ + l : ℕ) : ℤ)))).re := fun p _ ↦ by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun q _ ↦ ⟨q.2 - q.1, q.1⟩) (fun q _ ↦ ⟨q.2, q.2 + q.1⟩)
      (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega)
      (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
        exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
        dsimp only; rw [show q.1 + (q.2 - q.1) = q.2 by omega]
  rw [Finset.sum_congr rfl hreidx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_mem := Finset.mem_Ico.mp hl; rw [Finset.sum_comm]
  have hinner : ∀ r₁ ∈ Finset.range (L - l),
      ∑ p ∈ Finset.Icc 1 (N + L - 1),
        (w ((p : ℤ) - (r₁ : ℤ)) * star (w ((p : ℤ) - ((r₁ + l : ℕ) : ℤ)))).re =
      ∑ j ∈ Finset.Icc 1 (N - l), (z (j + l) * star (z j)).re := fun r₁ hr₁ ↦ by
    have hr₁_lt : r₁ + l < L := by have := Finset.mem_range.mp hr₁; omega
    let g : ℤ → ℝ := fun k ↦
      if 1 ≤ k ∧ k + (l : ℤ) ≤ N then (z (k.toNat + l) * star (z k.toNat)).re else 0
    have hmatch : ∀ p ∈ Finset.Icc 1 (N + L - 1),
        (w ((p : ℤ) - (r₁ : ℤ)) * star (w ((p : ℤ) - ((r₁ + l : ℕ) : ℤ)))).re =
          g ((p : ℤ) - ((r₁ + l : ℕ) : ℤ)) := fun p _ ↦ by
      by_cases hk : 1 ≤ (p : ℤ) - ((r₁ + l : ℕ) : ℤ) ∧
          (p : ℤ) - ((r₁ + l : ℕ) : ℤ) + (l : ℤ) ≤ N
      · have h1 : 1 ≤ (p : ℤ) - (r₁ : ℤ) ∧ (p : ℤ) - (r₁ : ℤ) ≤ N := by omega
        have h2 : 1 ≤ (p : ℤ) - ((r₁ + l : ℕ) : ℤ) ∧ (p : ℤ) - ((r₁ + l : ℕ) : ℤ) ≤ N := by omega
        have htn : ((p : ℤ) - (r₁ : ℤ)).toNat = ((p : ℤ) - ((r₁ + l : ℕ) : ℤ)).toNat + l := by omega
        simp only [w, g, h1, h2, hk, and_self, ↓reduceIte, htn]
      · simp only [g, hk, ↓reduceIte]
        by_cases h1 : 1 ≤ (p : ℤ) - (r₁ : ℤ) ∧ (p : ℤ) - (r₁ : ℤ) ≤ N
        · have h2 : ¬ (1 ≤ (p : ℤ) - ((r₁ + l : ℕ) : ℤ) ∧
              (p : ℤ) - ((r₁ + l : ℕ) : ℤ) ≤ N) := by omega
          simp only [w, h1, h2, and_self, ↓reduceIte, star_zero, mul_zero, Complex.zero_re]
        · simp only [w, h1, ↓reduceIte, zero_mul, Complex.zero_re]
    rw [Finset.sum_congr rfl hmatch, sum_shift_Icc_window g hr₁_lt
      (fun k hk ↦ by dsimp only [g]; rw [ite_eq_right_iff]; intro h; omega)]
    rw [show ∑ n ∈ Finset.Icc 1 N, g (n : ℤ) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n + l ≤ N), (z (n + l) * star (z n)).re by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hnl : n + l ≤ N
      · have hc : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) + (l : ℤ) ≤ (N : ℤ) := by omega
        simp only [g, hnl, hc, and_self, ↓reduceIte, Int.toNat_natCast]
      · have hc : ¬ ((1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) + (l : ℤ) ≤ (N : ℤ)) := by omega
        simp only [g, hnl, hc, ↓reduceIte]]
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub hl_mem.2.le]

/-- **General van der Corput fundamental inequality** for arbitrary complex sequences `z : ℕ → ℂ`
(no boundedness hypothesis required) and any shift parameter `1 ≤ L`:
$$\left|\sum_{n=1}^N z_n\right|^2 \le \frac{N + L - 1}{L} \sum_{n=1}^N |z_n|^2
  + 2\,\mathrm{Re}\!\left(\frac{N + L - 1}{L^2}
    \sum_{l=1}^{L-1} (L - l) \sum_{j=1}^{N-l} z_{j+l}\overline{z_j}\right).$$ -/
theorem norm_sum_Icc_sq_le_vanDerCorput (z : ℕ → ℂ) {N L : ℕ} (hL : 1 ≤ L) :
    ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 ≤
      (((N : ℝ) + (L : ℝ) - 1) / (L : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
        2 * (((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2)) *
          ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
            ∑ j ∈ Finset.Icc 1 (N - l), z (j + l) * star (z j))).re := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let w : ℤ → ℂ := fun k ↦ if 1 ≤ k ∧ k ≤ N then z k.toNat else 0
  have hw0 : ∀ k : ℤ, ¬ (1 ≤ k ∧ k ≤ N) → w k = 0 := fun k hk ↦ by simp [w, hk]
  have hwin : ∀ {M : Type} [AddCommMonoid M] (φ : ℂ → M), φ 0 = 0 →
      ∑ p ∈ Finset.Icc 1 (N + L - 1), ∑ r ∈ Finset.range L, φ (w ((p : ℤ) - (r : ℤ))) =
        L • ∑ n ∈ Finset.Icc 1 N, φ (z n) := fun φ hφ ↦ by
    rw [Finset.sum_comm]
    have hi : ∀ r ∈ Finset.range L,
        ∑ p ∈ Finset.Icc 1 (N + L - 1), φ (w ((p : ℤ) - (r : ℤ))) =
          ∑ n ∈ Finset.Icc 1 N, φ (z n) := fun r hr ↦ by
      rw [sum_shift_Icc_window (fun k ↦ φ (w k)) (Finset.mem_range.mp hr)
        (fun k hk ↦ by rw [hw0 k hk, hφ])]
      exact Finset.sum_congr rfl fun n hn ↦ by
        have := Finset.mem_Icc.mp hn
        have hc : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ) := by omega
        simp [w, hc]
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range]
  have hsum_id : (L : ℂ) * ∑ n ∈ Finset.Icc 1 N, z n =
      ∑ p ∈ Finset.Icc 1 (N + L - 1), ∑ r ∈ Finset.range L, w ((p : ℤ) - (r : ℤ)) := by
    rw [← nsmul_eq_mul]; exact (hwin (fun c : ℂ ↦ c) rfl).symm
  have hdiag : ∑ p ∈ Finset.Icc 1 (N + L - 1), ∑ r ∈ Finset.range L,
        ‖w ((p : ℤ) - (r : ℤ))‖ ^ 2 = (L : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 := by
    rw [hwin (fun c ↦ ‖c‖ ^ 2) (by simp), nsmul_eq_mul]
  have hcast : ((N + L - 1 : ℕ) : ℝ) = (N : ℝ) + (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N + L)]; push_cast; ring
  have hcs : (L : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 ≤
      ((N : ℝ) + (L : ℝ) - 1) *
        ∑ p ∈ Finset.Icc 1 (N + L - 1), ‖∑ r ∈ Finset.range L, w ((p : ℤ) - (r : ℤ))‖ ^ 2 := by
    rw [show (L : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 =
        ‖(L : ℂ) * ∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 by
      rw [norm_mul, Complex.norm_natCast, mul_pow], hsum_id]
    calc ‖∑ p ∈ Finset.Icc 1 (N + L - 1), ∑ r ∈ Finset.range L, w ((p : ℤ) - (r : ℤ))‖ ^ 2
        ≤ (∑ p ∈ Finset.Icc 1 (N + L - 1), ‖∑ r ∈ Finset.range L, w ((p : ℤ) - (r : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.Icc 1 (N + L - 1)).card : ℝ) *
            ∑ p ∈ Finset.Icc 1 (N + L - 1), ‖∑ r ∈ Finset.range L, w ((p : ℤ) - (r : ℤ))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq _ _
      _ = ((N : ℝ) + (L : ℝ) - 1) * _ := by rw [Nat.card_Icc, Nat.add_sub_cancel, hcast]
  have hexpand : ∑ p ∈ Finset.Icc 1 (N + L - 1),
        ‖∑ r ∈ Finset.range L, w ((p : ℤ) - (r : ℤ))‖ ^ 2 =
      (L : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
        2 * ∑ l ∈ Finset.Ico 1 L, ((L : ℝ) - (l : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), (z (j + l) * star (z j)).re := by
    rw [Finset.sum_congr rfl fun (p : ℕ) _ ↦
        norm_sum_range_sq_complex L (fun r ↦ w ((p : ℤ) - (r : ℤ))),
      Finset.sum_add_distrib, ← Finset.mul_sum, hdiag, sum_offdiag_shift_Icc z N L]
  rw [hexpand] at hcs
  have hre_eq :
      ((((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), z (j + l) * star (z j))).re) =
      (((N : ℝ) + (L : ℝ) - 1) / (L : ℝ) ^ 2) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℝ) - (l : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), (z (j + l) * star (z j)).re := by
    rw [show (((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2)) =
        ((((N : ℝ) + (L : ℝ) - 1) / ((L : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show ((L : ℂ) - (l : ℂ)) = (((L : ℝ) - (l : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre_eq]
  have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (L : ℝ)))
  calc ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2
      = ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2) := by
        field_simp [hLpos.ne']
    _ ≤ ((L : ℝ) ^ 2)⁻¹ * (((N : ℝ) + (L : ℝ) - 1) *
          ((L : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 +
            2 * ∑ l ∈ Finset.Ico 1 L, ((L : ℝ) - (l : ℝ)) *
              ∑ j ∈ Finset.Icc 1 (N - l), (z (j + l) * star (z j)).re)) := hmul
    _ = _ := by field_simp [hLpos.ne']

private lemma mul_star_eq_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

private lemma prod_Icc_mul_star_eq {w : ℕ → ℂ} {k n : ℕ} (hkn : k ≤ n)
    (hw : ∀ j ∈ Finset.Icc 1 k, ‖w j‖ = 1) :
    (∏ j ∈ Finset.Icc 1 n, w j) * star (∏ j ∈ Finset.Icc 1 k, w j) =
      ∏ j ∈ Finset.Icc (k + 1) n, w j := by
  have hs : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hs, Finset.prod_union hd, mul_right_comm,
    mul_star_eq_one_of_norm_eq_one (by rw [norm_prod]; exact Finset.prod_eq_one hw), one_mul]

private lemma prod_range_mul_star_eq {w : ℕ → ℂ} {k n : ℕ} (hkn : k ≤ n)
    (hw : ∀ j ∈ Finset.range k, ‖w j‖ = 1) :
    (∏ j ∈ Finset.range n, w j) * star (∏ j ∈ Finset.range k, w j) =
      ∏ j ∈ Finset.Ico k n, w j := by
  have hs : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range k) (Finset.Ico k n) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  rw [hs, Finset.prod_union hd, mul_right_comm,
    mul_star_eq_one_of_norm_eq_one (by rw [norm_prod]; exact Finset.prod_eq_one hw), one_mul]

/-- Van der Corput inequality for 1-indexed partial products $n \mapsto \prod_{k=1}^n w_k$ of
unit-modulus complex numbers (`1 ≤ L ≤ N`). -/
theorem norm_cesaro_prod_sq_le_vanDerCorput (w : ℕ → ℂ) {N L : ℕ}
    (hL : 1 ≤ L) (hLN : L ≤ N) (hw : ∀ k ∈ Finset.Icc 1 N, ‖w k‖ = 1) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ k ∈ Finset.Icc 1 n, w k‖ ^ 2 ≤
      2 / (L : ℝ) + 2 * (((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2 * (N : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Icc (j + 1) (j + l), w k)).re := by
  have hN : 1 ≤ N := hL.trans hLN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let z : ℕ → ℂ := fun n ↦ ∏ k ∈ Finset.Icc 1 n, w k
  have hvdc := norm_sum_Icc_sq_le_vanDerCorput z hL (N := N)
  have hdiag : ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 = (N : ℝ) := by
    rw [Finset.sum_congr rfl fun n hn ↦ by
        rw [show ‖z n‖ = 1 by
          rw [norm_prod]; exact Finset.prod_eq_one fun k hk ↦ hw k (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩),
          one_pow],
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hsum_eq : ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
        ∑ j ∈ Finset.Icc 1 (N - l), z (j + l) * star (z j) =
      ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
        ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Icc (j + 1) (j + l), w k :=
    Finset.sum_congr rfl fun l _ ↦ congrArg _ <| Finset.sum_congr rfl fun j hj ↦
      prod_Icc_mul_star_eq (Nat.le_add_right j l) fun k hk ↦ hw k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (by
          have := (Finset.mem_Icc.mp hj).2; omega)⟩)
  rw [hdiag, hsum_eq] at hvdc
  have hdiv := mul_le_mul_of_nonneg_left hvdc (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
  have hfirst :
      ((N : ℝ) ^ 2)⁻¹ * ((((N : ℝ) + (L : ℝ) - 1) / (L : ℝ)) * (N : ℝ)) ≤ 2 / (L : ℝ) := by
    have hLN' : (L : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hLN
    rw [show ((N : ℝ) ^ 2)⁻¹ * ((((N : ℝ) + (L : ℝ) - 1) / (L : ℝ)) * (N : ℝ)) =
      ((N : ℝ) + (L : ℝ) - 1) / ((N : ℝ) * (L : ℝ)) by field_simp [hNpos.ne', hLpos.ne'],
      div_le_div_iff₀ (mul_pos hNpos hLpos) hLpos]; nlinarith
  have hre : ((N : ℝ) ^ 2)⁻¹ *
      (((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Icc (j + 1) (j + l), w k).re) =
      ((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2 * (N : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Icc (j + 1) (j + l), w k).re := by
    rw [← Complex.re_ofReal_mul]; congr 1; rw [← mul_assoc]; congr 1; push_cast
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNc, hLc]
  rw [show ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 by
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]]
  linarith

/-- Van der Corput inequality for 0-indexed (`Finset.range`) partial products
$n \mapsto \prod_{k=0}^{n-1} w_k$ of unit-modulus complex numbers (`1 ≤ L ≤ N`). -/
theorem norm_cesaro_prod_range_sq_le_vanDerCorput (w : ℕ → ℂ) {N L : ℕ}
    (hL : 1 ≤ L) (hLN : L ≤ N) (hw : ∀ k ∈ Finset.range N, ‖w k‖ = 1) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ k ∈ Finset.range n, w k‖ ^ 2 ≤
      2 / (L : ℝ) + 2 * (((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2 * (N : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Ico j (j + l), w k)).re := by
  let w' : ℕ → ℂ := fun k ↦ w (k - 1)
  have h := norm_cesaro_prod_sq_le_vanDerCorput w' hL hLN fun k hk ↦
    hw (k - 1) (Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
  have h1 : ∀ n ∈ Finset.Icc 1 N, ∏ k ∈ Finset.Icc 1 n, w' k = ∏ k ∈ Finset.range n, w k :=
    fun n _ ↦ Finset.prod_bij' (fun k _ ↦ k - 1) (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  have h2 : ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
        ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Icc (j + 1) (j + l), w' k =
      ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
        ∑ j ∈ Finset.Icc 1 (N - l), ∏ k ∈ Finset.Ico j (j + l), w k :=
    Finset.sum_congr rfl fun l _ ↦ congrArg _ <| Finset.sum_congr rfl fun j _ ↦
      Finset.prod_bij' (fun k _ ↦ k - 1) (fun k _ ↦ k + 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  rwa [Finset.sum_congr rfl h1, h2] at h

private lemma prod_exp_I_mul (s : Finset ℕ) (x : ℕ → ℝ) :
    ∏ k ∈ s, Complex.exp (Complex.I * (x k : ℂ)) =
      Complex.exp (Complex.I * ((∑ k ∈ s, x k : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]

/-- Van der Corput inequality for 1-indexed exponential partial sums (`1 ≤ L ≤ N`). -/
theorem norm_cesaro_exp_sum_sq_le_vanDerCorput (x : ℕ → ℝ) {N L : ℕ}
    (hL : 1 ≤ L) (hLN : L ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ∑ k ∈ Finset.Icc 1 n, x k)‖ ^ 2 ≤
      2 / (L : ℝ) + 2 * (((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2 * (N : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l),
            Complex.exp (Complex.I * ∑ k ∈ Finset.Icc (j + 1) (j + l), x k))).re := by
  simpa only [prod_exp_I_mul] using
    norm_cesaro_prod_sq_le_vanDerCorput (fun k ↦ Complex.exp (Complex.I * (x k : ℂ))) hL hLN
      fun k _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Van der Corput inequality for 0-indexed (`Finset.range`) exponential partial sums
(`1 ≤ L ≤ N`). -/
theorem norm_cesaro_exp_sum_range_sq_le_vanDerCorput (x : ℕ → ℝ) {N L : ℕ}
    (hL : 1 ≤ L) (hLN : L ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ∑ k ∈ Finset.range n, x k)‖ ^ 2 ≤
      2 / (L : ℝ) + 2 * (((((N : ℂ) + (L : ℂ) - 1) / ((L : ℂ) ^ 2 * (N : ℂ) ^ 2)) *
        ∑ l ∈ Finset.Ico 1 L, ((L : ℂ) - (l : ℂ)) *
          ∑ j ∈ Finset.Icc 1 (N - l),
            Complex.exp (Complex.I * ∑ k ∈ Finset.Ico j (j + l), x k))).re := by
  simpa only [prod_exp_I_mul] using
    norm_cesaro_prod_range_sq_le_vanDerCorput (fun k ↦ Complex.exp (Complex.I * (x k : ℂ)))
      hL hLN fun k _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

end VanDerCorput

/-! ### 4. Robbins' exponential sum identity and independent variance bounds -/

section RobbinsDeterministic

/-- **Robbins' identity** for 0-indexed partial products `n ↦ ∏ j ∈ Finset.range n, w j` of
unit-modulus complex numbers (`1 ≤ N`). -/
theorem norm_cesaro_prod_range_sq_eq_robbins (w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (hw : ∀ j ∈ Finset.range N, ‖w j‖ = 1) :
    ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, w j) N‖ ^ 2 =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (∏ j ∈ Finset.Ico k n, w j).re := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z : ℕ → ℂ := fun n ↦ ∏ j ∈ Finset.range n, w j
  have hdiag : ∑ n ∈ Finset.Icc 1 N, ‖z n‖ ^ 2 = (N : ℝ) := by
    rw [Finset.sum_congr rfl fun n hn ↦ by
        rw [show ‖z n‖ = 1 by
          rw [norm_prod]; exact Finset.prod_eq_one fun j hj ↦ hw j (Finset.mem_range.mpr
            ((Finset.mem_range.mp hj).trans_le (Finset.mem_Icc.mp hn).2)), one_pow],
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hoff : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (z n * star (z k)).re =
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (∏ j ∈ Finset.Ico k n, w j).re :=
    Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k hk ↦ by
      have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
      rw [prod_range_mul_star_eq hk_lt.le fun j hj ↦ hw j (Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans (hk_lt.trans_le (Finset.mem_Icc.mp hn).2)))]
  rw [cesaroMean_complex_eq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
    norm_sum_Icc_sq_eq_sum_norm_sq_add_two_mul_sum, hdiag, hoff]
  field_simp [hN0]

/-- **Robbins' identity** for 1-indexed partial products `n ↦ ∏ j ∈ Finset.Icc 1 n, w j` of
unit-modulus complex numbers (`1 ≤ N`). -/
theorem norm_cesaro_prod_sq_eq_robbins (w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (hw : ∀ j ∈ Finset.Icc 1 N, ‖w j‖ = 1) :
    ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.Icc 1 n, w j) N‖ ^ 2 =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (∏ j ∈ Finset.Icc (k + 1) n, w j).re := by
  have h := norm_cesaro_prod_range_sq_eq_robbins (fun j ↦ w (j + 1)) hN fun j hj ↦
    hw (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
  have h1 : ∀ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.range n, w (j + 1) = ∏ j ∈ Finset.Icc 1 n, w j :=
    fun n _ ↦ Finset.prod_bij' (fun j _ ↦ j + 1) (fun j _ ↦ j - 1)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)
  rw [cesaroMean_congr h1] at h
  refine h.trans ?_; congr 2
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : ∏ j ∈ Finset.Ico k n, w (j + 1) = ∏ j ∈ Finset.Icc (k + 1) n, w j :=
    Finset.prod_bij' (fun j _ ↦ j + 1) (fun j _ ↦ j - 1)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega)
      (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)
  rw [h2]

/-- **Robbins' identity** for 1-indexed exponential partial sums (`1 ≤ N`). -/
theorem norm_cesaro_exp_sum_sq_eq_robbins (x : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ∑ k ∈ Finset.Icc 1 n, x k)‖ ^ 2 =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n,
          (Complex.exp (Complex.I * ∑ j ∈ Finset.Icc (k + 1) n, x j)).re := by
  simpa only [cesaroMean_complex_eq, prod_exp_I_mul] using
    norm_cesaro_prod_sq_eq_robbins (fun j ↦ Complex.exp (Complex.I * (x j : ℂ))) hN
      fun j _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **Robbins' identity** for 0-indexed (`Finset.range`) exponential partial sums (`1 ≤ N`). -/
theorem norm_cesaro_exp_sum_range_sq_eq_robbins (x : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ∑ k ∈ Finset.range n, x k)‖ ^ 2 =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n,
          (Complex.exp (Complex.I * ∑ j ∈ Finset.Ico k n, x j)).re := by
  simpa only [cesaroMean_complex_eq, prod_exp_I_mul] using
    norm_cesaro_prod_range_sq_eq_robbins (fun j ↦ Complex.exp (Complex.I * (x j : ℂ))) hN
      fun j _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Tight geometric double-sum bound in Robbins' variance estimate, retaining the factor $A$ in
the off-diagonal term (`0 ≤ A < 1`, `1 ≤ N`). -/
theorem robbins_geometric_double_sum_le_mul_sub_one {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) ≤
      (N : ℝ)⁻¹ + 2 * ((N : ℝ) - 1) * A / ((N : ℝ) ^ 2 * (1 - A)) := by
  have h1A : 0 < 1 - A := sub_pos.mpr hA1
  have hinner : ∀ n ∈ Finset.Icc 1 N,
      ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) ≤ (if n = 1 then 0 else A / (1 - A)) := fun n _ ↦ by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp only [hn1, ↓reduceIte]
      have hreidx : ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) = A * ∑ j ∈ Finset.range (n - 1), A ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_bij' (fun k _ ↦ n - k - 1) (fun j _ ↦ n - 1 - j)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
          fun k hk ↦ by
            rw [Finset.mem_Ico] at hk; rw [← pow_succ', show n - k - 1 + 1 = n - k by omega]
      rw [hreidx, geom_sum_eq hA1.ne, show (A ^ (n - 1) - 1) / (A - 1) =
          (1 - A ^ (n - 1)) / (1 - A) by field_simp [h1A.ne', sub_ne_zero.mpr hA1.ne]; ring,
        mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hA0 (n - 1)]) h1A.le
  have hsum : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) ≤
      ((N : ℝ) - 1) * (A / (1 - A)) := by
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    have hs : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, zero_add]
    have hconst : ∑ n ∈ Finset.Icc 2 N, (if n = 1 then (0 : ℝ) else A / (1 - A)) =
        ∑ _n ∈ Finset.Icc 2 N, (A / (1 - A)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hne : n ≠ 1 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [hne]
    rw [hconst, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show (N + 1 - 2 : ℕ) = N - 1 by omega, Nat.cast_sub hN, Nat.cast_one]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2)
  calc (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, A ^ (n - k)
      ≤ (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) * (((N : ℝ) - 1) * (A / (1 - A))) := by linarith
    _ = _ := by field_simp [hNpos.ne', h1A.ne']

/-- Geometric double-sum bound in the explicit $(N - 1) / (N^2 (1 - A))$ form
(`0 ≤ A < 1`, `1 ≤ N`). -/
theorem robbins_geometric_double_sum_le_sub_one {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) ≤
      (N : ℝ)⁻¹ + 2 * ((N : ℝ) - 1) / ((N : ℝ) ^ 2 * (1 - A)) := by
  refine (robbins_geometric_double_sum_le_mul_sub_one hA0 hA1 hN).trans ?_
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith) (by positivity))

/-- Geometric double-sum bound in the compact $(1 + A) / ((1 - A) N)$ form
(`0 ≤ A < 1`, `1 ≤ N`). -/
theorem robbins_geometric_double_sum_le {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) ≤
      (1 + A) / ((1 - A) * (N : ℝ)) := by
  refine (robbins_geometric_double_sum_le_mul_sub_one hA0 hA1 hN).trans ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1A : 0 < 1 - A := sub_pos.mpr hA1
  calc (N : ℝ)⁻¹ + 2 * ((N : ℝ) - 1) * A / ((N : ℝ) ^ 2 * (1 - A))
      ≤ (N : ℝ)⁻¹ + 2 * (N : ℝ) * A / ((N : ℝ) ^ 2 * (1 - A)) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    _ = (1 + A) / ((1 - A) * (N : ℝ)) := by field_simp [hNpos.ne', h1A.ne']; ring

end RobbinsDeterministic

section RobbinsProbabilistic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_prod_Ico_of_norm_eq_one [IsFiniteMeasure μ]
    {W : ℕ → Ω → ℂ} {N k n : ℕ} (hn : n ≤ N)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1) :
    Integrable (fun ω ↦ ∏ j ∈ Finset.Ico k n, W j ω) μ :=
  Integrable.of_bound
    (Finset.aestronglyMeasurable_fun_prod (Finset.Ico k n) fun j hj ↦
      hW_meas j (Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hn))) 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_prod]; exact le_of_eq (Finset.prod_eq_one fun j hj ↦
        hW_norm j (Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hn)) ω))

/-- On any finite measure space, the squared norm of the 1-indexed Cesàro mean of partial products
of unit-modulus `AEStronglyMeasurable` random variables is integrable. -/
theorem integrable_norm_cesaro_prod_range_sq [IsFiniteMeasure μ]
    {W : ℕ → Ω → ℂ} {N : ℕ}
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1) :
    Integrable (fun ω ↦ ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2) μ := by
  have hm_sum : AEStronglyMeasurable
      (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.range n, W j ω) μ :=
    Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 N) fun n hn ↦
      Finset.aestronglyMeasurable_fun_prod (Finset.range n) fun j hj ↦
        hW_meas j (Finset.mem_range.mpr
          ((Finset.mem_range.mp hj).trans_le (Finset.mem_Icc.mp hn).2))
  refine Integrable.of_bound (((hm_sum.const_smul ((N : ℝ)⁻¹)).norm).pow 2) 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ≤ 1 :=
    norm_cesaroMean_le_of_le zero_le_one fun n hn ↦ by
      rw [norm_prod]; exact le_of_eq (Finset.prod_eq_one fun j hj ↦
        hW_norm j (Finset.mem_range.mpr
          ((Finset.mem_range.mp hj).trans_le (Finset.mem_Icc.mp hn).2)) ω)
  nlinarith [norm_nonneg (cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N)]

/-- Integrated Robbins' identity on any probability space (no independence required):
$\mathbb{E}|T_N|^2 = \frac{1}{N} + \frac{2}{N^2} \sum_{n=1}^N \sum_{k=1}^{n-1}
  \mathrm{Re}\,\mathbb{E}\!\left[\prod_{j=k}^{n-1} W_j\right]$. -/
theorem integral_norm_cesaro_prod_range_sq_eq [IsProbabilityMeasure μ]
    {W : ℕ → Ω → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1) :
    ∫ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 ∂μ =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (∫ ω, ∏ j ∈ Finset.Ico k n, W j ω ∂μ).re := by
  have hpt : ∀ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (∏ j ∈ Finset.Ico k n, W j ω).re :=
    fun ω ↦ norm_cesaro_prod_range_sq_eq_robbins (fun j ↦ W j ω) hN (fun j hj ↦ hW_norm j hj ω)
  have ht : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Ico 1 n,
      Integrable (fun ω ↦ (∏ j ∈ Finset.Ico k n, W j ω).re) μ := fun n hn k _ ↦
    Complex.reCLM.integrable_comp
      (integrable_prod_Ico_of_norm_eq_one (Finset.mem_Icc.mp hn).2 hW_meas hW_norm)
  have hi : ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ ∑ k ∈ Finset.Ico 1 n, (∏ j ∈ Finset.Ico k n, W j ω).re) μ :=
    fun n hn ↦ integrable_finsetSum _ fun k hk ↦ ht n hn k hk
  simp_rw [hpt]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hi).const_mul _), integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    integral_finsetSum _ hi]
  congr 2; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ (fun k hk ↦ ht n hn k hk)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using Complex.reCLM.integral_comp_comm
    (integrable_prod_Ico_of_norm_eq_one (k := k) (Finset.mem_Icc.mp hn).2 hW_meas hW_norm)

private lemma integral_prod_Ico_eq_prod_integral_of_iIndepFun
    {W : ℕ → Ω → ℂ} {N k n : ℕ} (hn : n ≤ N) (hW_indep : iIndepFun W μ)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ) :
    ∫ ω, ∏ j ∈ Finset.Ico k n, W j ω ∂μ = ∏ j ∈ Finset.Ico k n, ∫ ω, W j ω ∂μ := by
  let s : Finset ℕ := Finset.Ico k n
  have h := (hW_indep.precomp (Subtype.val_injective (p := fun j ↦ j ∈ s)))
    |>.integral_fun_prod_eq_prod_integral fun i : s ↦
      hW_meas i.val (Finset.mem_range.mpr ((Finset.mem_Ico.mp i.property).2.trans_le hn))
  simpa only [show (fun ω ↦ ∏ i : s, W i.val ω) = fun ω ↦ ∏ j ∈ s, W j ω from
      funext fun ω ↦ Finset.prod_coe_sort s (fun j ↦ W j ω),
    Finset.prod_coe_sort s (fun j ↦ ∫ ω, W j ω ∂μ)] using h

/-- Exact integrated Robbins' identity for independent unit-modulus complex random variables
(`1 ≤ N`). -/
theorem integral_norm_cesaro_prod_range_sq_eq_of_iIndepFun
    {W : ℕ → Ω → ℂ} {N : ℕ} (hN : 1 ≤ N) (hW_indep : iIndepFun W μ)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1) :
    ∫ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 ∂μ =
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, (∏ j ∈ Finset.Ico k n, ∫ ω, W j ω ∂μ).re := by
  have := hW_indep.isProbabilityMeasure
  rw [integral_norm_cesaro_prod_range_sq_eq hN hW_meas hW_norm]; congr 2
  exact Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_prod_Ico_eq_prod_integral_of_iIndepFun (Finset.mem_Icc.mp hn).2 hW_indep hW_meas]

/-- Robbins' variance upper bound for independent unit-modulus complex random variables (`1 ≤ N`),
in terms of the individual expectation moduli `‖∫ ω, W j ω ∂μ‖`. -/
theorem integral_norm_cesaro_prod_range_sq_le_robbins
    {W : ℕ → Ω → ℂ} {N : ℕ} (hN : 1 ≤ N) (hW_indep : iIndepFun W μ)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1) :
    ∫ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 ∂μ ≤
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n,
          ∏ j ∈ Finset.Ico k n, ‖∫ ω, W j ω ∂μ‖ := by
  rw [integral_norm_cesaro_prod_range_sq_eq_of_iIndepFun hN hW_indep hW_meas hW_norm]
  refine add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2))
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    (Complex.re_le_norm _).trans_eq (norm_prod _ _)

private lemma integral_norm_cesaro_prod_range_sq_le_geom_sum
    {W : ℕ → Ω → ℂ} {N : ℕ} {A : ℝ} (hN : 1 ≤ N) (hW_indep : iIndepFun W μ)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1)
    (hA : ∀ j ∈ Finset.range N, ‖∫ ω, W j ω ∂μ‖ ≤ A) :
    ∫ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 ∂μ ≤
      (N : ℝ)⁻¹ + (2 / (N : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Ico 1 n, A ^ (n - k) := by
  refine (integral_norm_cesaro_prod_range_sq_le_robbins hN hW_indep hW_meas hW_norm).trans ?_
  refine add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2))
  refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun k _ ↦ ?_
  calc ∏ j ∈ Finset.Ico k n, ‖∫ ω, W j ω ∂μ‖
      ≤ ∏ _j ∈ Finset.Ico k n, A :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
          hA j (Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (Finset.mem_Icc.mp hn).2))
    _ = A ^ (n - k) := by rw [Finset.prod_const, Nat.card_Ico]

/-- Robbins' variance bound for independent unit-modulus complex random variables (`1 ≤ N`) with
uniform expectation-modulus cap `A < 1`, in the explicit $(N - 1) / (N^2 (1 - A))$ form. -/
theorem integral_norm_cesaro_prod_range_sq_le_sub_one_of_iIndepFun
    {W : ℕ → Ω → ℂ} {N : ℕ} {A : ℝ} (hN : 1 ≤ N) (hA1 : A < 1) (hW_indep : iIndepFun W μ)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1)
    (hA : ∀ j ∈ Finset.range N, ‖∫ ω, W j ω ∂μ‖ ≤ A) :
    ∫ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 ∂μ ≤
      (N : ℝ)⁻¹ + 2 * ((N : ℝ) - 1) / ((N : ℝ) ^ 2 * (1 - A)) :=
  (integral_norm_cesaro_prod_range_sq_le_geom_sum hN hW_indep hW_meas hW_norm hA).trans
    (robbins_geometric_double_sum_le_sub_one
      ((norm_nonneg _).trans (hA 0 (Finset.mem_range.mpr hN))) hA1 hN)

/-- Robbins' variance bound for independent unit-modulus complex random variables (`1 ≤ N`) with
uniform expectation-modulus cap `A < 1`, in the compact $(1 + A) / ((1 - A) N)$ form. -/
theorem integral_norm_cesaro_prod_range_sq_le_of_iIndepFun
    {W : ℕ → Ω → ℂ} {N : ℕ} {A : ℝ} (hN : 1 ≤ N) (hA1 : A < 1) (hW_indep : iIndepFun W μ)
    (hW_meas : ∀ j ∈ Finset.range N, AEStronglyMeasurable (W j) μ)
    (hW_norm : ∀ j ∈ Finset.range N, ∀ ω, ‖W j ω‖ = 1)
    (hA : ∀ j ∈ Finset.range N, ‖∫ ω, W j ω ∂μ‖ ≤ A) :
    ∫ ω, ‖cesaroMean (fun n ↦ ∏ j ∈ Finset.range n, W j ω) N‖ ^ 2 ∂μ ≤
      (1 + A) / ((1 - A) * (N : ℝ)) :=
  (integral_norm_cesaro_prod_range_sq_le_geom_sum hN hW_indep hW_meas hW_norm hA).trans
    (robbins_geometric_double_sum_le
      ((norm_nonneg _).trans (hA 0 (Finset.mem_range.mpr hN))) hA1 hN)

end RobbinsProbabilistic

end PaperLib.ProbabilityTheory
