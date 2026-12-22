module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Combinatorics.Additive.LevMomentEstimates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral-Angle Level-Set and Moment Bounds in `ZMod p`

This module defines the subset exponential sum and spectral angle on `ZMod k`, proves
orthogonality and Parseval's identity in `ZMod p`, establishes the subadditivity of the
spectral angle, deduces Lev's level-set upper bound via iterated sumsets and the
Cauchy–Davenport theorem, and integrates the level-set bound via a layer-cake representation
to bound the `ℓ`-th spectral moment of a subset `A ⊆ ZMod p`.

All results are proved under the standard Lean axioms.

## References

* Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*, arXiv:2602.16595 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ZMod

/-- Exponential sum of a finite subset `A ⊆ ZMod k` at frequency `r : ZMod k`. -/
noncomputable def subsetExpSum {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (r * a)

/-- Defining formula for `subsetExpSum`. -/
theorem subsetExpSum_def {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    subsetExpSum A r = ∑ a ∈ A, ZMod.stdAddChar (r * a) := by
  rw [subsetExpSum]

/-- At frequency `0`, the subset exponential sum equals the cardinality of `A`. -/
@[simp]
theorem subsetExpSum_zero {k : ℕ} [NeZero k] (A : Finset (ZMod k)) :
    subsetExpSum A 0 = (A.card : ℂ) := by
  simp [subsetExpSum_def]

private lemma norm_stdAddChar {k : ℕ} [NeZero k] (x : ZMod k) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma stdAddChar_neg {k : ℕ} [NeZero k] (x : ZMod k) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

/-- Negating the frequency conjugates the subset exponential sum. -/
theorem subsetExpSum_neg {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    subsetExpSum A (-r) = starRingEnd ℂ (subsetExpSum A r) := by
  simp only [subsetExpSum_def, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [neg_mul, stdAddChar_neg]

/-- Trivial triangle-inequality upper bound on the norm of `subsetExpSum`. -/
theorem norm_subsetExpSum_le {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    ‖subsetExpSum A r‖ ≤ (A.card : ℝ) := by
  rw [subsetExpSum_def]
  calc ‖∑ a ∈ A, (ZMod.stdAddChar (r * a) : ℂ)‖
      ≤ ∑ a ∈ A, ‖(ZMod.stdAddChar (r * a) : ℂ)‖ := norm_sum_le A _
    _ = ∑ _a ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun a _ ↦ norm_stdAddChar _
    _ = (A.card : ℝ) := by simp

/-- Character orthogonality for `ZMod.stdAddChar` over a prime-order cyclic group. -/
theorem sum_stdAddChar_mul_eq_ite {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ r : ZMod p, (ZMod.stdAddChar (r * y) : ℂ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [ZMod.card]
  · have hshift :
        ∑ r : ZMod p, (ZMod.stdAddChar (r * y) : ℂ) =
          (∑ r : ZMod p, (ZMod.stdAddChar (r * y) : ℂ)) * ZMod.stdAddChar (1 : ZMod p) := by
      have heq := Equiv.sum_comp (Equiv.addRight (y⁻¹ : ZMod p))
        (fun r : ZMod p ↦ (ZMod.stdAddChar (r * y) : ℂ))
      conv_lhs => rw [← heq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ZMod.stdAddChar ((r + y⁻¹) * y) = _
      rw [add_mul, inv_mul_cancel₀ hy, AddChar.map_add_eq_mul]
    have hchar_ne : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := fun h ↦
      (one_ne_zero : (1 : ZMod p) ≠ 0) (ZMod.injective_stdAddChar (by simpa using h))
    have hmul :
        (∑ r : ZMod p, (ZMod.stdAddChar (r * y) : ℂ)) *
          (ZMod.stdAddChar (1 : ZMod p) - 1) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hchar_ne)

/-- Parseval's identity for the subset exponential sum over `ZMod p`. -/
theorem parseval_subsetExpSum {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖subsetExpSum A r‖ ^ 2 = (p : ℝ) * (A.card : ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hterm : ∀ r : ZMod p,
      ((‖subsetExpSum A r‖ : ℂ) ^ 2) =
        ∑ a ∈ A, ∑ b ∈ A, (ZMod.stdAddChar (r * (a - b)) : ℂ) := by
    intro r
    have hsq : ((‖subsetExpSum A r‖ : ℂ) ^ 2) =
        subsetExpSum A r * starRingEnd ℂ (subsetExpSum A r) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hsq, ← subsetExpSum_neg, subsetExpSum_def, subsetExpSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring
  calc ∑ r : ZMod p, ((‖subsetExpSum A r‖ : ℂ) ^ 2)
      = ∑ r : ZMod p, ∑ a ∈ A, ∑ b ∈ A, (ZMod.stdAddChar (r * (a - b)) : ℂ) :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
    _ = ∑ a ∈ A, ∑ r : ZMod p, ∑ b ∈ A, (ZMod.stdAddChar (r * (a - b)) : ℂ) := Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r : ZMod p, (ZMod.stdAddChar (r * (a - b)) : ℂ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A, (if a - b = 0 then (p : ℂ) else 0) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          sum_stdAddChar_mul_eq_ite (a - b)
    _ = ∑ a ∈ A, (p : ℂ) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have heq : ∑ b ∈ A, (if a - b = 0 then (p : ℂ) else 0) =
            ∑ b ∈ A, (if b = a then (p : ℂ) else 0) :=
          Finset.sum_congr rfl fun b _ ↦ by simp [sub_eq_zero, eq_comm]
        rw [heq, Finset.sum_ite_eq' A a (fun _ ↦ (p : ℂ))]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ha h
    _ = (p : ℂ) * (A.card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma parseval_div_card {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : A.Nonempty) :
    ∑ r : ZMod p, (‖subsetExpSum A r‖ / (A.card : ℝ)) ^ 2 = (p : ℝ) / (A.card : ℝ) := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hsum : ∑ r : ZMod p, (‖subsetExpSum A r‖ / (A.card : ℝ)) ^ 2 =
      (∑ r : ZMod p, ‖subsetExpSum A r‖ ^ 2) / (A.card : ℝ) ^ 2 := by
    simp only [div_pow, Finset.sum_div]
  rw [hsum, parseval_subsetExpSum A]
  field_simp [hA_pos.ne']

/-- Spectral angle of a subset `A ⊆ ZMod k` at frequency `r : ZMod k`.
For nonempty `A`, this equals `arccos (‖subsetExpSum A r‖ / |A|)`;
when `A = ∅`, division by zero yields `π / 2`. -/
noncomputable def spectralAngle {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) : ℝ :=
  Real.arccos (‖subsetExpSum A r‖ / (A.card : ℝ))

/-- Defining formula for `spectralAngle`. -/
theorem spectralAngle_def {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    spectralAngle A r = Real.arccos (‖subsetExpSum A r‖ / (A.card : ℝ)) := by
  rw [spectralAngle]

/-- The spectral angle is nonnegative. -/
theorem spectralAngle_nonneg {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    0 ≤ spectralAngle A r :=
  Real.arccos_nonneg _

/-- The spectral angle is at most `π / 2`. -/
theorem spectralAngle_le_pi_div_two {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    spectralAngle A r ≤ Real.pi / 2 := by
  rw [spectralAngle_def, Real.arccos_le_pi_div_two]; positivity

/-- The cosine of the spectral angle recovers the normalized exponential-sum modulus. -/
theorem cos_spectralAngle {k : ℕ} [NeZero k] (A : Finset (ZMod k)) (r : ZMod k) :
    Real.cos (spectralAngle A r) = ‖subsetExpSum A r‖ / (A.card : ℝ) := by
  rw [spectralAngle_def]
  apply Real.cos_arccos
  · have hnn : 0 ≤ ‖subsetExpSum A r‖ / (A.card : ℝ) := by positivity
    linarith
  · by_cases hA : A.card = 0
    · simp [hA]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA))).mpr (norm_subsetExpSum_le A r)

/-- For a nonempty subset `A ⊆ ZMod k`, the spectral angle at frequency `0` vanishes. -/
theorem spectralAngle_zero {k : ℕ} [NeZero k] {A : Finset (ZMod k)} (hA : A.Nonempty) :
    spectralAngle A 0 = 0 := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [spectralAngle_def, subsetExpSum_zero, Complex.norm_natCast, div_self hpos.ne',
    Real.arccos_one]

private lemma exists_unit_mul_eq_norm (z : ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp [hne]

private lemma sum_sq_norm_unit_sub_cos {k : ℕ} {A : Finset (ZMod k)}
    {w : ZMod k → ℂ} {α : ℝ}
    (hw : ∀ a ∈ A, ‖w a‖ = 1)
    (hsum : ∑ a ∈ A, w a = (A.card : ℂ) * (Real.cos α : ℂ)) :
    ∑ a ∈ A, ‖w a - (Real.cos α : ℂ)‖ ^ 2 = (A.card : ℝ) * Real.sin α ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hconj_sum : ∑ a ∈ A, starRingEnd ℂ (w a) = (A.card : ℂ) * (Real.cos α : ℂ) := by
    rw [← map_sum, hsum, map_mul, map_natCast, Complex.conj_ofReal]
  have hterm : ∀ a ∈ A,
      ((‖w a - (Real.cos α : ℂ)‖ : ℂ) ^ 2) =
        1 - (Real.cos α : ℂ) * (w a + starRingEnd ℂ (w a)) + (Real.cos α : ℂ) ^ 2 := by
    intro a ha
    have hsq : ((‖w a - (Real.cos α : ℂ)‖ : ℂ) ^ 2) =
        (w a - (Real.cos α : ℂ)) * starRingEnd ℂ (w a - (Real.cos α : ℂ)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hw1 : w a * starRingEnd ℂ (w a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw a ha]; norm_num
    rw [hsq, map_sub, Complex.conj_ofReal]
    linear_combination hw1
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, hsum, hconj_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hsc : (Real.sin α : ℂ) ^ 2 = 1 - (Real.cos α : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (Real.sin_sq α)
  rw [hsc]
  ring

/-- Subadditivity of the spectral angle under frequency addition. -/
theorem spectralAngle_add_le {k : ℕ} [NeZero k] {A : Finset (ZMod k)} (hA : A.Nonempty)
    (r₁ r₂ : ZMod k) :
    spectralAngle A (r₁ + r₂) ≤ spectralAngle A r₁ + spectralAngle A r₂ := by
  set α₁ := spectralAngle A r₁
  set α₂ := spectralAngle A r₂
  by_cases hpi : Real.pi / 2 ≤ α₁ + α₂
  · exact (spectralAngle_le_pi_div_two A (r₁ + r₂)).trans hpi
  · push Not at hpi
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hα₁_nn : 0 ≤ α₁ := spectralAngle_nonneg A r₁
    have hα₂_nn : 0 ≤ α₂ := spectralAngle_nonneg A r₂
    have hα₁_le : α₁ ≤ Real.pi / 2 := spectralAngle_le_pi_div_two A r₁
    have hα₂_le : α₂ ≤ Real.pi / 2 := spectralAngle_le_pi_div_two A r₂
    have hcos₁ : ‖subsetExpSum A r₁‖ = (A.card : ℝ) * Real.cos α₁ := by
      have := cos_spectralAngle A r₁; field_simp [hA_pos.ne'] at this; linarith
    have hcos₂ : ‖subsetExpSum A r₂‖ = (A.card : ℝ) * Real.cos α₂ := by
      have := cos_spectralAngle A r₂; field_simp [hA_pos.ne'] at this; linarith
    obtain ⟨z₁, hz₁_norm, hz₁_mul⟩ := exists_unit_mul_eq_norm (subsetExpSum A r₁)
    obtain ⟨z₂, hz₂_norm, hz₂_mul⟩ := exists_unit_mul_eq_norm (subsetExpSum A r₂)
    let w₁ : ZMod k → ℂ := fun a ↦ z₁ * ZMod.stdAddChar (r₁ * a)
    let w₂ : ZMod k → ℂ := fun a ↦ starRingEnd ℂ z₂ * ZMod.stdAddChar (-(r₂ * a))
    let u : ZMod k → ℂ := fun a ↦ w₁ a - (Real.cos α₁ : ℂ)
    let v : ZMod k → ℂ := fun a ↦ w₂ a - (Real.cos α₂ : ℂ)
    have hw₁_norm : ∀ a ∈ A, ‖w₁ a‖ = 1 := fun a _ ↦ by simp [w₁, hz₁_norm]
    have hw₂_norm : ∀ a ∈ A, ‖w₂ a‖ = 1 := fun a _ ↦ by simp [w₂, hz₂_norm]
    have hw₁_sum : ∑ a ∈ A, w₁ a = (A.card : ℂ) * (Real.cos α₁ : ℂ) := by
      rw [show (∑ a ∈ A, w₁ a) = z₁ * subsetExpSum A r₁ by
            simp only [w₁, ← Finset.mul_sum, ← subsetExpSum_def],
          hz₁_mul, hcos₁, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hw₂_sum : ∑ a ∈ A, w₂ a = (A.card : ℂ) * (Real.cos α₂ : ℂ) := by
      have h1 : ∑ a ∈ A, w₂ a = starRingEnd ℂ (z₂ * subsetExpSum A r₂) := by
        rw [map_mul, ← subsetExpSum_neg, subsetExpSum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [w₂, neg_mul]
      rw [h1, hz₂_mul, hcos₂, Complex.ofReal_mul, Complex.ofReal_natCast, map_mul, map_natCast,
        Complex.conj_ofReal]
    have hu_sq : ∑ a ∈ A, ‖u a‖ ^ 2 = (A.card : ℝ) * Real.sin α₁ ^ 2 :=
      sum_sq_norm_unit_sub_cos hw₁_norm hw₁_sum
    have hv_sq : ∑ a ∈ A, ‖v a‖ ^ 2 = (A.card : ℝ) * Real.sin α₂ ^ 2 :=
      sum_sq_norm_unit_sub_cos hw₂_norm hw₂_sum
    have huv_sum :
        ∑ a ∈ A, u a * starRingEnd ℂ (v a) =
          z₁ * z₂ * subsetExpSum A (r₁ + r₂) -
            (A.card : ℂ) * (Real.cos α₁ : ℂ) * (Real.cos α₂ : ℂ) := by
      have hcw₂ : ∀ a : ZMod k, starRingEnd ℂ (w₂ a) = z₂ * ZMod.stdAddChar (r₂ * a) := fun a ↦ by
        simp only [w₂, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← stdAddChar_neg,
          neg_neg]
      have hterm : ∀ a ∈ A,
          u a * starRingEnd ℂ (v a) =
            z₁ * z₂ * ZMod.stdAddChar ((r₁ + r₂) * a) -
              (Real.cos α₂ : ℂ) * w₁ a -
              (Real.cos α₁ : ℂ) * starRingEnd ℂ (w₂ a) +
              (Real.cos α₁ : ℂ) * (Real.cos α₂ : ℂ) := by
        intro a _
        have hchar : ZMod.stdAddChar ((r₁ + r₂) * a) =
            ZMod.stdAddChar (r₁ * a) * ZMod.stdAddChar (r₂ * a) := by
          rw [add_mul, AddChar.map_add_eq_mul]
        dsimp only [u, v]
        rw [map_sub, Complex.conj_ofReal, hcw₂ a, hchar]
        dsimp only [w₁]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← subsetExpSum_def,
        ← Finset.mul_sum, hw₁_sum, ← Finset.mul_sum, ← map_sum, hw₂_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, map_mul, map_natCast, Complex.conj_ofReal]
      ring
    have hsin₁_nn : 0 ≤ Real.sin α₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα₁_nn (by linarith [Real.pi_pos])
    have hsin₂_nn : 0 ≤ Real.sin α₂ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα₂_nn (by linarith [Real.pi_pos])
    have hcs : ∑ a ∈ A, ‖u a‖ * ‖v a‖ ≤ (A.card : ℝ) * Real.sin α₁ * Real.sin α₂ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun a ↦ ‖u a‖) (fun a ↦ ‖v a‖)
      rw [hu_sq, hv_sq] at h
      have h1 : 0 ≤ ∑ a ∈ A, ‖u a‖ * ‖v a‖ :=
        Finset.sum_nonneg fun a _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h2 : 0 ≤ (A.card : ℝ) * Real.sin α₁ * Real.sin α₂ := by positivity
      nlinarith
    have hnorm_diff :
        ‖z₁ * z₂ * subsetExpSum A (r₁ + r₂) -
            (A.card : ℂ) * (Real.cos α₁ : ℂ) * (Real.cos α₂ : ℂ)‖ ≤
          (A.card : ℝ) * Real.sin α₁ * Real.sin α₂ := by
      rw [← huv_sum]
      calc ‖∑ a ∈ A, u a * starRingEnd ℂ (v a)‖
          ≤ ∑ a ∈ A, ‖u a * starRingEnd ℂ (v a)‖ := norm_sum_le A _
        _ = ∑ a ∈ A, ‖u a‖ * ‖v a‖ :=
            Finset.sum_congr rfl fun a _ ↦ by rw [norm_mul, Complex.norm_conj]
        _ ≤ (A.card : ℝ) * Real.sin α₁ * Real.sin α₂ := hcs
    have hcos₁_nn : 0 ≤ Real.cos α₁ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα₁_le⟩
    have hcos₂_nn : 0 ≤ Real.cos α₂ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα₂_le⟩
    have htri :
        (A.card : ℝ) * Real.cos α₁ * Real.cos α₂ ≤
          ‖subsetExpSum A (r₁ + r₂)‖ + (A.card : ℝ) * Real.sin α₁ * Real.sin α₂ := by
      have hnorm_c :
          ‖(A.card : ℂ) * (Real.cos α₁ : ℂ) * (Real.cos α₂ : ℂ)‖ =
            (A.card : ℝ) * Real.cos α₁ * Real.cos α₂ := by
        simp only [norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hcos₁_nn, Real.norm_of_nonneg hcos₂_nn]
      have hnorm_z : ‖z₁ * z₂ * subsetExpSum A (r₁ + r₂)‖ = ‖subsetExpSum A (r₁ + r₂)‖ := by
        rw [norm_mul, norm_mul, hz₁_norm, hz₂_norm, one_mul, one_mul]
      have hle := norm_sub_le (z₁ * z₂ * subsetExpSum A (r₁ + r₂))
        (z₁ * z₂ * subsetExpSum A (r₁ + r₂) -
          (A.card : ℂ) * (Real.cos α₁ : ℂ) * (Real.cos α₂ : ℂ))
      rw [sub_sub_cancel, hnorm_c, hnorm_z] at hle
      linarith
    have hcos_add : Real.cos (α₁ + α₂) ≤ ‖subsetExpSum A (r₁ + r₂)‖ / (A.card : ℝ) := by
      rw [Real.cos_add, le_div_iff₀ hA_pos]; linarith
    have h_arccos := Real.arccos_le_arccos hcos_add
    rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at h_arccos
    exact h_arccos

section LevelSetHelpers

open scoped Pointwise

private def iterSum {G : Type*} [AddCommGroup G] [DecidableEq G] (R : Finset G) :
    ℕ → Finset G
  | 0 => {0}
  | j + 1 => iterSum R j + R

private lemma zero_mem_iterSum {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R : Finset G} (h0 : 0 ∈ R) : ∀ j : ℕ, (0 : G) ∈ iterSum R j
  | 0 => Finset.mem_singleton_self 0
  | j + 1 => by
      change 0 ∈ iterSum R j + R
      exact Finset.mem_add.mpr ⟨0, zero_mem_iterSum h0 j, 0, h0, add_zero 0⟩

private lemma iterSum_subset_succ {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R : Finset G} (h0 : 0 ∈ R) (j : ℕ) : iterSum R j ⊆ iterSum R (j + 1) := fun x hx ↦
  Finset.mem_add.mpr ⟨x, hx, 0, h0, add_zero x⟩

private lemma spectralAngle_le_of_mem_iterSum {k : ℕ} [NeZero k] {A : Finset (ZMod k)}
    (hA : A.Nonempty) {t : ℝ} {R : Finset (ZMod k)} (hR : ∀ r ∈ R, spectralAngle A r ≤ t) :
    ∀ j : ℕ, ∀ r ∈ iterSum R j, spectralAngle A r ≤ (j : ℝ) * t
  | 0, r, hr => by
      simp only [iterSum, Finset.mem_singleton] at hr; subst hr; simp [spectralAngle_zero hA]
  | j + 1, r, hr => by
      rcases Finset.mem_add.mp hr with ⟨x, hx, y, hy, rfl⟩
      have h1 := spectralAngle_add_le hA x y
      have h2 := spectralAngle_le_of_mem_iterSum hA hR j x hx
      have h3 := hR y hy
      push_cast; linarith

private lemma min_le_card_iterSum {p : ℕ} [Fact p.Prime] {R : Finset (ZMod p)} (h0 : 0 ∈ R) :
    ∀ j : ℕ, min p (j * (R.card - 1) + 1) ≤ (iterSum R j).card
  | 0 => by simp [iterSum]
  | j + 1 => by
      have hne_j : (iterSum R j).Nonempty := ⟨0, zero_mem_iterSum h0 j⟩
      have hne_R : R.Nonempty := ⟨0, h0⟩
      have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hne_j hne_R
      have ih := min_le_card_iterSum h0 j
      have hR1 : 1 ≤ R.card := Finset.one_le_card.mpr hne_R
      have hmul : (j + 1) * (R.card - 1) = j * (R.card - 1) + (R.card - 1) := by ring
      have hstep : min p ((j + 1) * (R.card - 1) + 1) ≤
        min p ((iterSum R j).card + R.card - 1) := by
        omega
      exact hstep.trans hcd

private lemma sum_shell_lower_bound {p : ℕ} {R : Finset (ZMod p)} (h0 : 0 ∈ R)
    {u : ZMod p → ℝ} {a : ℕ → ℝ} {M : ℕ} (hu0 : u 0 = 1) (ha0 : a 0 = 1)
    (hu_ge : ∀ j ≤ M, ∀ r ∈ iterSum R j, a j ≤ u r) :
    ∀ n ≤ M,
      (a 0 - a 1) +
        ∑ j ∈ Finset.Icc 1 n, ((iterSum R j).card : ℝ) * (a j - a (j + 1)) +
        ((iterSum R n).card : ℝ) * a (n + 1) ≤
      ∑ r ∈ iterSum R n, u r
  | 0, _ => by simp [iterSum, hu0, ha0]
  | n + 1, hn => by
      have ih := sum_shell_lower_bound h0 hu0 ha0 hu_ge n (Nat.le_of_succ_le hn)
      have hsub : iterSum R n ⊆ iterSum R (n + 1) := iterSum_subset_succ h0 n
      have hsplit : ∑ r ∈ iterSum R (n + 1), u r =
          ∑ r ∈ iterSum R n, u r + ∑ r ∈ iterSum R (n + 1) \ iterSum R n, u r := by
        rw [← Finset.sum_sdiff hsub, add_comm]
      have hsdiff : (((iterSum R (n + 1)).card : ℝ) - ((iterSum R n).card : ℝ)) * a (n + 1) ≤
          ∑ r ∈ iterSum R (n + 1) \ iterSum R n, u r := by
        have h1 : ∑ _r ∈ iterSum R (n + 1) \ iterSum R n, a (n + 1) ≤
            ∑ r ∈ iterSum R (n + 1) \ iterSum R n, u r :=
          Finset.sum_le_sum fun r hr ↦ hu_ge (n + 1) hn r (Finset.mem_sdiff.mp hr).1
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
          Nat.cast_sub (Finset.card_le_card hsub)] at h1
        exact h1
      rw [hsplit, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      linarith

private lemma abel_sum_identity (c a : ℕ → ℝ) :
    ∀ M : ℕ,
      c 0 * (a 0 - a 1) + ∑ j ∈ Finset.Icc 1 M, c j * (a j - a (j + 1)) =
        c 0 * a 0 + ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * a j - c M * a (M + 1)
  | 0 => by simp; ring
  | M + 1 => by
      have ih := abel_sum_identity c a M
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), Finset.sum_Icc_succ_top (Nat.succ_pos M)]
      simp only [Nat.add_sub_cancel]
      linarith

private lemma min_step_diff {p Nstar j : ℕ} (hj : 1 ≤ j) (h1 : j * Nstar + 1 ≤ p) :
    ((min p (j * Nstar + 1) : ℕ) : ℝ) - ((min p ((j - 1) * Nstar + 1) : ℕ) : ℝ) = (Nstar : ℝ) := by
  have h2 : (j - 1) * Nstar + 1 ≤ p :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right Nstar (Nat.sub_le j 1)) 1) h1
  rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
  have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj, Nat.cast_one]; ring
  push_cast
  nlinarith

private lemma two_mul_sin_mul_sum_cos_two_mul (t : ℝ) :
    ∀ m : ℕ,
      2 * Real.sin t * (∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * t)) =
        Real.sin ((2 * (m : ℝ) + 1) * t) - Real.sin t
  | 0 => by simp
  | m + 1 => by
      have ih := two_mul_sin_mul_sum_cos_two_mul t m
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), mul_add, ih]
      have h1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * t = 2 * ((m + 1 : ℕ) : ℝ) * t + t := by
        push_cast; ring
      have h2 : (2 * (m : ℝ) + 1) * t = 2 * ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
      have htrig : Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * t) -
          Real.sin ((2 * (m : ℝ) + 1) * t) =
          2 * Real.sin t * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * t) := by
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      linarith

private lemma sum_cos_two_mul_nonneg {t : ℝ} (ht0 : 0 < t) {m : ℕ}
    (hm : ((m + 1 : ℕ) : ℝ) * t ≤ Real.pi / 2) :
    0 ≤ ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * t) := by
  have ht_le : t ≤ Real.pi / 2 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have htele := two_mul_sin_mul_sum_cos_two_mul t m
  set x := (2 * (m : ℝ) + 1) * t
  have hx_ge : t ≤ x := by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
  have hx_le : x ≤ Real.pi - t := by
    have : x = 2 * ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
    linarith
  have hsin_ge : Real.sin t ≤ Real.sin x := by
    by_cases hmid : x ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], ht_le⟩ ⟨by linarith [Real.pi_pos], hmid⟩ hx_ge
    · push Not at hmid
      rw [← Real.sin_pi_sub x]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], ht_le⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  nlinarith

private lemma sum_cos_sq_eq (t : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * t) ^ 2 =
      (m : ℝ) / 2 + (∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * t)) / 2 := by
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      Real.cos ((j : ℝ) * t) ^ 2 = (1 + Real.cos (2 * (j : ℝ) * t)) / 2 := by
    intro j _
    have h := Real.cos_two_mul ((j : ℝ) * t)
    rw [show 2 * ((j : ℝ) * t) = 2 * (j : ℝ) * t by ring] at h
    linarith
  rw [Finset.sum_congr rfl hterm]
  simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_div]
  ring

private lemma levelSet_poly_prod_ge_one {t : ℝ} (ht0 : 0 < t) (ht : t ≤ Real.pi / 6) :
    1 ≤ (Real.pi / (4 * t) - 1 / 2 - t ^ 2) *
      ((4 / Real.pi) * t + (8 / Real.pi ^ 2) * t ^ 2 + (7 / 2) * t ^ 3) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hident :
      (Real.pi / (4 * t) - 1 / 2 - t ^ 2) *
          ((4 / Real.pi) * t + (8 / Real.pi ^ 2) * t ^ 2 + (7 / 2) * t ^ 3) - 1 =
        t ^ 2 * ((7 * Real.pi / 8 - 4 / Real.pi ^ 2) -
          (7 / 4 + 4 / Real.pi) * t - (8 / Real.pi ^ 2) * t ^ 2 - (7 / 2) * t ^ 3) := by
    field_simp [ht0.ne', hpi_pos.ne']; ring
  have h1 : (7 / 4 + 4 / Real.pi) * t ≤ (7 / 4 + 4 / Real.pi) * (Real.pi / 6) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : (8 / Real.pi ^ 2) * t ^ 2 ≤ (8 / Real.pi ^ 2) * (Real.pi / 6) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h3 : (7 / 2 : ℝ) * t ^ 3 ≤ (7 / 2) * (Real.pi / 6) ^ 3 := by
    have hsq : t ^ 2 ≤ (Real.pi / 6) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
  have hval :
      (7 * Real.pi / 8 - 4 / Real.pi ^ 2) - (7 / 4 + 4 / Real.pi) * (Real.pi / 6) -
        (8 / Real.pi ^ 2) * (Real.pi / 6) ^ 2 - (7 / 2) * (Real.pi / 6) ^ 3 =
      7 * Real.pi / 12 - 8 / 9 - 4 / Real.pi ^ 2 - 7 * Real.pi ^ 3 / 432 := by
    field_simp [hpi_pos.ne']; ring
  have hinv_pi2 : 4 / Real.pi ^ 2 < 4 / (3.1415 : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
  have hpi3 : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by
    have : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbrack :
      0 ≤ (7 * Real.pi / 8 - 4 / Real.pi ^ 2) -
        (7 / 4 + 4 / Real.pi) * t - (8 / Real.pi ^ 2) * t ^ 2 - (7 / 2) * t ^ 3 := by
    linarith
  have hmul := mul_nonneg (sq_nonneg t) hbrack
  linarith

private lemma sin_concavity_bound {t θ : ℝ} (ht0 : 0 < t) (ht : t ≤ Real.pi / 6)
    (hθ1 : t ≤ θ) (hθ2 : θ ≤ 3 * t) :
    -(t ^ 2) ≤ (Real.sin θ / Real.sin t - θ / t) / 4 := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  set lam := (θ - t) / (2 * t)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by positivity)
  have hlam1 : lam ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hcomb : (1 - lam) * t + lam * (3 * t) = θ := by dsimp [lam]; field_simp [ht0.ne']; ring
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨ht0.le, by linarith [Real.pi_pos]⟩ : t ∈ Set.Icc 0 Real.pi)
    (⟨by linarith, by linarith [Real.pi_pos]⟩ : 3 * t ∈ Set.Icc 0 Real.pi)
    (by linarith : 0 ≤ 1 - lam) hlam0 (by ring : (1 - lam) + lam = 1)
  simp only [smul_eq_mul, hcomb] at hconc
  rw [Real.sin_three_mul] at hconc
  have hlin : (1 - lam) * Real.sin t + lam * (3 * Real.sin t - 4 * Real.sin t ^ 3) =
      (θ / t) * Real.sin t - 4 * lam * Real.sin t ^ 3 := by
    dsimp [lam]; field_simp [ht0.ne']; ring
  rw [hlin] at hconc
  have hsin_diff : -4 * Real.sin t ^ 3 ≤ Real.sin θ - (θ / t) * Real.sin t := by
    have : 0 ≤ Real.sin t ^ 3 := by positivity
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hsin_diff (by positivity : (0 : ℝ) ≤ 4 * Real.sin t)
  have hlhs : (-4 * Real.sin t ^ 3) / (4 * Real.sin t) = -(Real.sin t ^ 2) := by
    field_simp [hsin_pos.ne']
  have hrhs : (Real.sin θ - (θ / t) * Real.sin t) / (4 * Real.sin t) =
      (Real.sin θ / Real.sin t - θ / t) / 4 := by
    field_simp [hsin_pos.ne']
  rw [hlhs, hrhs] at hdiv
  have hsin_le_t : Real.sin t ≤ t := Real.sin_le ht0.le
  nlinarith

private lemma levelSet_cap_lt {p M Nstar : ℕ} {A : Finset (ZMod p)} {t : ℝ}
    [Fact p.Prime] (hA : 2 ≤ A.card) (ht0 : 0 < t)
    (hMt : ((M + 1 : ℕ) : ℝ) * t ≤ Real.pi / 2)
    (hparseval_lb :
      1 + ∑ j ∈ Finset.Icc 1 M,
          (((min p (j * Nstar + 1) : ℕ) : ℝ) -
            ((min p ((j - 1) * Nstar + 1) : ℕ) : ℝ)) *
          Real.cos ((j : ℝ) * t) ^ 2 ≤
        (p : ℝ) / (A.card : ℝ)) :
    M * Nstar < p - 1 := by
  by_contra hge
  push Not at hge
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hNpos : 0 < Nstar := by
    by_contra h0; have : Nstar = 0 := by omega
    rw [this, mul_zero] at hge; omega
  set J := (p - 1) / Nstar
  have hJM : J ≤ M := by
    simpa [Nat.mul_div_cancel _ hNpos] using Nat.div_le_div_right (c := Nstar) hge
  have hJmul_le : J * Nstar ≤ p - 1 := Nat.div_mul_le_self (p - 1) Nstar
  have hJsucc_gt : p - 1 < (J + 1) * Nstar := by
    have hmod := Nat.div_add_mod (p - 1) Nstar
    have hlt := Nat.mod_lt (p - 1) hNpos
    calc p - 1 = Nstar * J + (p - 1) % Nstar := hmod.symm
      _ < Nstar * J + Nstar := by omega
      _ = (J + 1) * Nstar := by ring
  set a : ℕ → ℝ := fun j ↦ Real.cos ((j : ℝ) * t) ^ 2
  set c : ℕ → ℝ := fun j ↦ ((min p (j * Nstar + 1) : ℕ) : ℝ)
  have hdiff_le : ∀ j ∈ Finset.Icc 1 J, c j - c (j - 1) = (Nstar : ℝ) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have h1 : j * Nstar + 1 ≤ p := by
      have := Nat.mul_le_mul_right Nstar hj.2; omega
    exact min_step_diff hj.1 h1
  have hL_ge : ((p : ℝ) + 1) / 2 ≤
      1 + ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * a j := by
    by_cases hJeq : J = M
    · have hp_eq : p - 1 = M * Nstar := by
        have : M * Nstar ≤ p - 1 := hJeq ▸ hJmul_le; omega
      have hsum : ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * a j =
          (Nstar : ℝ) * ∑ j ∈ Finset.Icc 1 M, a j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hdiff_le j (hJeq ▸ hj)]
      rw [hsum, sum_cos_sq_eq t M]
      have hDM : 0 ≤ ∑ j ∈ Finset.Icc 1 M, Real.cos (2 * (j : ℝ) * t) :=
        sum_cos_two_mul_nonneg ht0 hMt
      have hcast_p : (M : ℝ) * (Nstar : ℝ) = (p : ℝ) - 1 := by
        have : ((M * Nstar : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp_eq.symm
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this; simpa using this
      have hN_nn : (0 : ℝ) ≤ (Nstar : ℝ) := Nat.cast_nonneg Nstar
      nlinarith
    · have hJlt : J + 1 ≤ M := Nat.succ_le_of_lt (lt_of_le_of_ne hJM hJeq)
      have hpart1 :
          ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * a j =
            ∑ j ∈ Finset.Icc 1 (J + 1), (c j - c (j - 1)) * a j +
              ∑ j ∈ Finset.Icc (J + 2) M, (c j - c (j - 1)) * a j := by
        have hdisj : Disjoint (Finset.Icc 1 (J + 1)) (Finset.Icc (J + 2) M) :=
          Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by rw [Finset.mem_Icc] at hj1 hj2; omega
        have hunion : Finset.Icc 1 M = Finset.Icc 1 (J + 1) ∪ Finset.Icc (J + 2) M := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
          · by_cases h : j ≤ J + 1
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hJlt⟩
            · exact ⟨le_trans (Nat.le_add_left 1 (J + 1)) h1, h2⟩
        rw [hunion, Finset.sum_union hdisj]
      have htail0 : ∑ j ∈ Finset.Icc (J + 2) M, (c j - c (j - 1)) * a j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          have h1 : p ≤ j * Nstar + 1 := by
            have := Nat.mul_le_mul_right Nstar (by omega : J + 1 ≤ j); omega
          have h2 : p ≤ (j - 1) * Nstar + 1 := by
            have := Nat.mul_le_mul_right Nstar (by omega : J + 1 ≤ j - 1); omega
          simp only [c, Nat.min_eq_left h1, Nat.min_eq_left h2, sub_self, zero_mul]
      set r := ((p : ℝ) - 1) - (J : ℝ) * (Nstar : ℝ)
      have hrem : c (J + 1) - c J = r := by
        simp only [c, r, Nat.min_eq_left (by omega : p ≤ (J + 1) * Nstar + 1),
          Nat.min_eq_right (by omega : J * Nstar + 1 ≤ p)]
        push_cast; ring
      have hr0 : 0 ≤ r := by
        have : ((J * Nstar : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hJmul_le
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this; linarith
      have hr_le : r ≤ (Nstar : ℝ) := by
        have : ((p - 1 : ℕ) : ℝ) ≤ (((J + 1) * Nstar : ℕ) : ℝ) := by exact_mod_cast hJsucc_gt.le
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this; linarith
      have hhead :
          ∑ j ∈ Finset.Icc 1 (J + 1), (c j - c (j - 1)) * a j =
            ((Nstar : ℝ) - r) * (∑ j ∈ Finset.Icc 1 J, a j) +
              r * (∑ j ∈ Finset.Icc 1 (J + 1), a j) := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos J), Nat.add_sub_cancel, hrem]
        have hsumJ : ∑ j ∈ Finset.Icc 1 J, (c j - c (j - 1)) * a j =
            (Nstar : ℝ) * ∑ j ∈ Finset.Icc 1 J, a j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hdiff_le j hj]
        rw [hsumJ, Finset.sum_Icc_succ_top (Nat.succ_pos J)]; ring
      rw [hpart1, htail0, add_zero, hhead, sum_cos_sq_eq t J, sum_cos_sq_eq t (J + 1)]
      have hDJ : 0 ≤ ∑ j ∈ Finset.Icc 1 J, Real.cos (2 * (j : ℝ) * t) :=
        sum_cos_two_mul_nonneg ht0 (by
          have : ((J + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : J + 1 ≤ M + 1)
          nlinarith)
      have hDJ1 : 0 ≤ ∑ j ∈ Finset.Icc 1 (J + 1), Real.cos (2 * (j : ℝ) * t) :=
        sum_cos_two_mul_nonneg ht0 (by
          have : (((J + 1) + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : J + 2 ≤ M + 1)
          nlinarith)
      rw [show ((J + 1 : ℕ) : ℝ) = (J : ℝ) + 1 by push_cast; ring]
      have hcomb : 1 + ((Nstar : ℝ) - r) * ((J : ℝ) / 2) + r * (((J : ℝ) + 1) / 2) =
          ((p : ℝ) + 1) / 2 := by dsimp [r]; ring
      nlinarith
  have hdiv : (p : ℝ) / (A.card : ℝ) ≤ (p : ℝ) / 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by norm_num) (by exact_mod_cast hA)
  linarith

end LevelSetHelpers

/-- Lev's level-set upper bound for the number of nonzero frequencies with small spectral angle. -/
theorem card_spectralAngle_lt_le {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 2 ≤ A.card) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 6) :
    (((Finset.univ.erase (0 : ZMod p)).filter fun r ↦ spectralAngle A r < t).card : ℝ) /
        (p : ℝ) ≤
      (1 / (A.card : ℝ)) *
        ((4 / Real.pi) * t + (8 / Real.pi ^ 2) * t ^ 2 + (7 / 2) * t ^ 3) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hempty :
        ((Finset.univ.erase (0 : ZMod p)).filter fun r ↦ spectralAngle A r < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_lt.mpr (spectralAngle_nonneg A r)
    simp [hempty]
  · set R := Finset.univ.filter fun r : ZMod p ↦ spectralAngle A r < t
    have h0R : (0 : ZMod p) ∈ R := by simp [R, spectralAngle_zero hA_ne, ht_pos]
    have hfilter_eq :
        ((Finset.univ.erase (0 : ZMod p)).filter fun r ↦ spectralAngle A r < t) = R.erase 0 := by
      ext r; simp [R, and_comm]
    set Nstar := R.card - 1
    rw [hfilter_eq, Finset.card_erase_of_mem h0R]
    set K := Nat.floor (Real.pi / (2 * t))
    have hK_ge3 : 3 ≤ K :=
      Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by linarith : (3 : ℝ) * (2 * t) ≤ Real.pi))
    have hKt_le : (K : ℝ) * t ≤ Real.pi / 2 := by
      have h := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity : 0 ≤
        Real.pi / (2 * t)))
      linarith
    have hKt_gt : Real.pi / 2 < ((K + 1 : ℕ) : ℝ) * t := by
      have h := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (Real.pi / (2 * t)))
      push_cast; linarith
    set M := K - 1
    have hM_succ : M + 1 = K := Nat.sub_add_cancel (by omega)
    have hMt : ((M + 1 : ℕ) : ℝ) * t ≤ Real.pi / 2 := hM_succ.symm ▸ hKt_le
    let a : ℕ → ℝ := fun j ↦ if j ≤ M then Real.cos ((j : ℝ) * t) ^ 2 else 0
    have ha0 : a 0 = 1 := by simp [a]
    have ha_M1 : a (M + 1) = 0 := by simp [a]
    have ha_anti : ∀ j ≤ M, 0 ≤ a j - a (j + 1) := by
      intro j hj
      by_cases hjM : j = M
      · subst hjM
        have hnot : ¬ (M + 1 ≤ M) := by omega
        simp only [a, le_refl, hnot, ↓reduceIte, sub_zero]
        exact sq_nonneg _
      · have hj1 : j + 1 ≤ M := by omega
        simp only [a, hj, hj1, ↓reduceIte, sub_nonneg]
        have hjt : (j : ℝ) * t ≤ ((j + 1 : ℕ) : ℝ) * t := by
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          nlinarith
        have hjt1_le : ((j + 1 : ℕ) : ℝ) * t ≤ Real.pi / 2 := by
          have : ((j + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j + 1 ≤ M + 1)
          nlinarith
        have hjt1_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) * t := by positivity
        have hcos_nn : 0 ≤ Real.cos (((j + 1 : ℕ) : ℝ) * t) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hjt1_le⟩
        have hcos_le : Real.cos (((j + 1 : ℕ) : ℝ) * t) ≤ Real.cos ((j : ℝ) * t) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨hjt1_nn, by linarith [Real.pi_pos]⟩ hjt
        nlinarith
    let u : ZMod p → ℝ := fun r ↦ (‖subsetExpSum A r‖ / (A.card : ℝ)) ^ 2
    have hu0 : u 0 = 1 := by simp [u, subsetExpSum_zero, hA_pos.ne']
    have hu_ge : ∀ j ≤ M, ∀ r ∈ iterSum R j, a j ≤ u r := by
      intro j hj r hr
      simp only [a, hj, ↓reduceIte]
      have hα_le : spectralAngle A r ≤ (j : ℝ) * t :=
        spectralAngle_le_of_mem_iterSum hA_ne (fun x hx ↦ (Finset.mem_filter.mp hx).2.le) j r hr
      have hjt_nn : 0 ≤ (j : ℝ) * t := by positivity
      have hjt_le : (j : ℝ) * t ≤ Real.pi / 2 := by
        have : (j : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ M + 1)
        nlinarith
      have hcos_nn : 0 ≤ Real.cos ((j : ℝ) * t) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hjt_le⟩
      have hcos_le : Real.cos ((j : ℝ) * t) ≤ Real.cos (spectralAngle A r) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨spectralAngle_nonneg A r,
            (spectralAngle_le_pi_div_two A r).trans (by linarith [Real.pi_pos])⟩
          ⟨hjt_nn, by linarith [Real.pi_pos]⟩ hα_le
      rw [cos_spectralAngle] at hcos_le
      dsimp [u]; nlinarith
    have hiter_le : ∑ r ∈ iterSum R M, u r ≤ (p : ℝ) / (A.card : ℝ) := by
      rw [← parseval_div_card hA_ne]
      exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg _
    have hshell := sum_shell_lower_bound h0R hu0 ha0 hu_ge M le_rfl
    rw [ha_M1, mul_zero, add_zero] at hshell
    let c : ℕ → ℝ := fun j ↦ ((min p (j * Nstar + 1) : ℕ) : ℝ)
    have hc0 : c 0 = 1 := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      simp only [c, zero_mul, zero_add, Nat.min_eq_right hp1, Nat.cast_one]
    have hcd_lb :
        (1 - a 1) + ∑ j ∈ Finset.Icc 1 M, c j * (a j - a (j + 1)) ≤ (p : ℝ) / (A.card : ℝ) := by
      have hsum_le :
          ∑ j ∈ Finset.Icc 1 M, c j * (a j - a (j + 1)) ≤
            ∑ j ∈ Finset.Icc 1 M, ((iterSum R j).card : ℝ) * (a j - a (j + 1)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (by dsimp only [c, Nstar]; exact_mod_cast min_le_card_iterSum h0R j)
          (ha_anti j (Finset.mem_Icc.mp hj).2)
      linarith
    have habel := abel_sum_identity c a M
    rw [hc0, ha0, ha_M1, one_mul, mul_zero, sub_zero] at habel
    have hparseval_abel :
        1 + ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * Real.cos ((j : ℝ) * t) ^ 2 ≤
          (p : ℝ) / (A.card : ℝ) := by
      have hcongr : ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * a j =
          ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * Real.cos ((j : ℝ) * t) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [a, (Finset.mem_Icc.mp hj).2]
      rw [← hcongr]
      linarith
    have hcap : M * Nstar < p - 1 := levelSet_cap_lt hA ht_pos hMt hparseval_abel
    have hS_ub :
        (Nstar : ℝ) * (∑ j ∈ Finset.Icc 1 M, Real.cos ((j : ℝ) * t) ^ 2) ≤
          (p : ℝ) / (A.card : ℝ) := by
      have hcongr :
          ∑ j ∈ Finset.Icc 1 M, (c j - c (j - 1)) * Real.cos ((j : ℝ) * t) ^ 2 =
            (Nstar : ℝ) * ∑ j ∈ Finset.Icc 1 M, Real.cos ((j : ℝ) * t) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have h1 : j * Nstar + 1 ≤ p := by
          have := Nat.mul_le_mul_right Nstar hj.2; omega
        rw [min_step_diff hj.1 h1]
      rw [hcongr] at hparseval_abel; linarith
    set S := ∑ j ∈ Finset.Icc 1 M, Real.cos ((j : ℝ) * t) ^ 2
    set θ := Real.pi - (2 * (K : ℝ) - 1) * t
    have hθ1 : t ≤ θ := by dsimp [θ]; linarith
    have hθ2 : θ ≤ 3 * t := by
      have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hK1] at hKt_gt; dsimp [θ]; linarith
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have hS_formula :
        S = Real.pi / (4 * t) - 1 / 2 + (Real.sin θ / Real.sin t - θ / t) / 4 := by
      have hsum := sum_cos_sq_eq t M
      have htele := two_mul_sin_mul_sum_cos_two_mul t M
      have hM_cast : (M : ℝ) = (K : ℝ) - 1 := by
        have : ((M : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hM_succ
        linarith
      have hsin_eq : Real.sin ((2 * (M : ℝ) + 1) * t) = Real.sin θ := by
        rw [show (2 * (M : ℝ) + 1) * t = Real.pi - θ by dsimp [θ]; rw [hM_cast]; ring,
          Real.sin_pi_sub]
      rw [hsin_eq] at htele
      have hDM : ∑ j ∈ Finset.Icc 1 M, Real.cos (2 * (j : ℝ) * t) =
          (Real.sin θ - Real.sin t) / (2 * Real.sin t) := by
        field_simp [hsin_pos.ne']; linarith
      change S = _ at hsum
      rw [hsum, hDM, hM_cast]
      have hK_θ : (K : ℝ) * t = (Real.pi - θ + t) / 2 := by dsimp [θ]; ring
      field_simp [ht_pos.ne', hsin_pos.ne']
      nlinarith [hK_θ]
    have hS_lb : Real.pi / (4 * t) - 1 / 2 - t ^ 2 ≤ S := by
      rw [hS_formula]; linarith [sin_concavity_bound ht_pos ht hθ1 hθ2]
    set P := Real.pi / (4 * t) - 1 / 2 - t ^ 2
    set Q := (4 / Real.pi) * t + (8 / Real.pi ^ 2) * t ^ 2 + (7 / 2) * t ^ 3
    have hPQ : 1 ≤ P * Q := levelSet_poly_prod_ge_one ht_pos ht
    have hNP : (Nstar : ℝ) * P ≤ (p : ℝ) / (A.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hS_lb (Nat.cast_nonneg Nstar)).trans hS_ub
    calc (Nstar : ℝ) / (p : ℝ)
        ≤ ((Nstar : ℝ) / (p : ℝ)) * (P * Q) := le_mul_of_one_le_right (by positivity) hPQ
      _ = ((Nstar : ℝ) * P) * (Q / (p : ℝ)) := by ring
      _ ≤ ((p : ℝ) / (A.card : ℝ)) * (Q / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hNP (by positivity)
      _ = (1 / (A.card : ℝ)) * Q := by field_simp [hp_pos.ne']

section MomentHelpers

private lemma intervalIntegrable_finset_sum_apply {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x s hx ih =>
      have h1 : (fun t : ℝ ↦ ∑ i ∈ insert x s, f i t) =
          fun t : ℝ ↦ f x t + ∑ i ∈ s, f i t := by
        ext t; exact Finset.sum_insert hx
      rw [h1]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have h1 : (fun t : ℝ ↦ ∑ i ∈ insert x s, f i t) =
          fun t : ℝ ↦ f x t + ∑ i ∈ s, f i t := by
        ext t; exact Finset.sum_insert hx
      rw [h1, Finset.sum_insert hx,
        intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
          (intervalIntegrable_finset_sum_apply s f fun i hi ↦
            hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma layer_cake_integrable {α : ℝ} (hα0 : 0 ≤ α) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) {ℓ : ℕ} :
    IntervalIntegrable
      (fun t : ℝ ↦
        (if α < t then (1 : ℝ) else 0) * ((ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t))
      MeasureTheory.volume 0 θ₀ := by
  let g : ℝ → ℝ := fun t ↦ (ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t
  have hg_cont : Continuous g := by fun_prop
  by_cases hαθ : θ₀ ≤ α
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ0]
    exact (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)).congr_fun
      (fun t ht ↦ by simp [not_lt.mpr (ht.2.trans hαθ)]) measurableSet_Ioc
  · push Not at hαθ
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (if α < t then (1 : ℝ) else 0) * g t)
        MeasureTheory.volume 0 α := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα0]
      exact (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)).congr_fun
        (fun t ht ↦ by simp [not_lt.mpr ht.2]) measurableSet_Ioc
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (if α < t then (1 : ℝ) else 0) * g t)
        MeasureTheory.volume α θ₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαθ.le]
      exact hg_cont.integrableOn_Ioc.congr_fun (fun t ht ↦ by simp [ht.1]) measurableSet_Ioc
    exact h1.trans h2

private lemma hasDerivAt_cos_pow (ℓ : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos x ^ ℓ)
      ((ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * (-Real.sin t)) t := by
  have h := (hasDerivAt_pow ℓ (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  simpa [Function.comp_def] using h

private lemma layer_cake_cos_pow {α θ₀ : ℝ} (hα0 : 0 ≤ α) (hα_pi : α ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ₀) (hθ_pi : θ₀ ≤ Real.pi / 2) {ℓ : ℕ} :
    Real.cos α ^ ℓ =
      min (Real.cos α) (Real.cos θ₀) ^ ℓ +
        ∫ t in (0 : ℝ)..θ₀,
          (if α < t then (1 : ℝ) else 0) * ((ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t) := by
  let g : ℝ → ℝ := fun t ↦ (ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t
  let f : ℝ → ℝ := fun t ↦ (if α < t then (1 : ℝ) else 0) * g t
  have hg_cont : Continuous g := by fun_prop
  by_cases hαθ : θ₀ ≤ α
  · have hcos_le : Real.cos α ≤ Real.cos θ₀ :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hθ0, by linarith [Real.pi_pos]⟩ ⟨hα0, by linarith [Real.pi_pos]⟩ hαθ
    rw [min_eq_left hcos_le]
    have hint0 : ∫ t in (0 : ℝ)..θ₀, f t = 0 := by
      rw [intervalIntegral.integral_of_le hθ0]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [f, not_lt.mpr (ht.2.trans hαθ)]
    change Real.cos α ^ ℓ = Real.cos α ^ ℓ + ∫ t in (0 : ℝ)..θ₀, f t
    rw [hint0, add_zero]
  · push Not at hαθ
    have hcos_le : Real.cos θ₀ ≤ Real.cos α :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hα0, by linarith [Real.pi_pos]⟩ ⟨hθ0, by linarith [Real.pi_pos]⟩ hαθ.le
    rw [min_eq_right hcos_le]
    have h1_int : IntervalIntegrable f MeasureTheory.volume 0 α := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα0]
      exact (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)).congr_fun
        (fun t ht ↦ by simp [f, not_lt.mpr ht.2]) measurableSet_Ioc
    have h2_int : IntervalIntegrable f MeasureTheory.volume α θ₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαθ.le]
      exact hg_cont.integrableOn_Ioc.congr_fun (fun t ht ↦ by simp [f, ht.1]) measurableSet_Ioc
    have hsplit : ∫ t in (0 : ℝ)..θ₀, f t =
        (∫ t in (0 : ℝ)..α, f t) + (∫ t in α..θ₀, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals h1_int h2_int).symm
    have hint1 : ∫ t in (0 : ℝ)..α, f t = 0 := by
      rw [intervalIntegral.integral_of_le hα0]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [f, not_lt.mpr ht.2]
    have hint2 : ∫ t in α..θ₀, f t = Real.cos α ^ ℓ - Real.cos θ₀ ^ ℓ := by
      have hcongr : ∫ t in α..θ₀, f t = ∫ t in α..θ₀, g t := by
        rw [intervalIntegral.integral_of_le hαθ.le, intervalIntegral.integral_of_le hαθ.le]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [f, ht.1]
      rw [hcongr]
      have hderiv : ∀ t ∈ Set.uIcc α θ₀, HasDerivAt (fun x : ℝ ↦ -(Real.cos x ^ ℓ)) (g t) t :=
        fun t _ ↦ by convert (hasDerivAt_cos_pow ℓ t).neg using 1; dsimp [g]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
      ring
    change Real.cos α ^ ℓ = Real.cos θ₀ ^ ℓ + ∫ t in (0 : ℝ)..θ₀, f t
    rw [hsplit, hint1, hint2]; ring

private lemma integral_pow_mul_deriv_cos_le {k ℓ : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..(Real.pi / 6),
        t ^ k * ((ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t) ≤
      (k : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ (k - 1) * Real.cos t ^ ℓ := by
  set θ₀ := Real.pi / 6
  let f1 : ℝ → ℝ := fun t ↦ t ^ k * ((ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t)
  let f2 : ℝ → ℝ := fun t ↦ (k : ℝ) * (t ^ (k - 1) * Real.cos t ^ ℓ)
  let F : ℝ → ℝ := fun t ↦ -(t ^ k * Real.cos t ^ ℓ)
  have hf1_int : IntervalIntegrable f1 MeasureTheory.volume 0 θ₀ :=
    (by fun_prop : Continuous f1).intervalIntegrable _ _
  have hf2_int : IntervalIntegrable f2 MeasureTheory.volume 0 θ₀ :=
    (by fun_prop : Continuous f2).intervalIntegrable _ _
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) θ₀, HasDerivAt F (f1 t - f2 t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
      simpa using hasDerivAt_pow k t
    convert (h1.mul (hasDerivAt_cos_pow ℓ t)).neg using 1
    dsimp [f1, f2]; ring
  have hftc : ∫ t in (0 : ℝ)..θ₀, (f1 t - f2 t) = F θ₀ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hf1_int.sub hf2_int)
  rw [intervalIntegral.integral_sub hf1_int hf2_int] at hftc
  have hF0 : F 0 = 0 := by dsimp [F]; rw [zero_pow (by omega : k ≠ 0), zero_mul, neg_zero]
  have hFθ : F θ₀ ≤ 0 := by
    dsimp [F, θ₀]
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 6) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have : 0 ≤ (Real.pi / 6) ^ k * Real.cos (Real.pi / 6) ^ ℓ := by positivity
    linarith
  have hle_θ : ∫ t in (0 : ℝ)..θ₀, f1 t ≤ ∫ t in (0 : ℝ)..θ₀, f2 t := by linarith
  have hscale : ∫ t in (0 : ℝ)..θ₀, f2 t =
      (k : ℝ) * ∫ t in (0 : ℝ)..θ₀, t ^ (k - 1) * Real.cos t ^ ℓ := by simp [f2]
  have hmono :
      ∫ t in (0 : ℝ)..θ₀, t ^ (k - 1) * Real.cos t ^ ℓ ≤
        ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ (k - 1) * Real.cos t ^ ℓ := by
    let h : ℝ → ℝ := fun t ↦ t ^ (k - 1) * Real.cos t ^ ℓ
    have hh_cont : Continuous h := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 θ₀)
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) θ₀ (Real.pi / 2))
    have htail_nn : 0 ≤ ∫ t in θ₀..(Real.pi / 2), h t := by
      apply intervalIntegral.integral_nonneg (by dsimp [θ₀]; linarith [Real.pi_pos])
      intro t ht
      have ht_nn : 0 ≤ t := le_trans (by positivity) ht.1
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht.2⟩
      dsimp [h]; positivity
    linarith
  calc ∫ t in (0 : ℝ)..θ₀, f1 t
      ≤ ∫ t in (0 : ℝ)..θ₀, f2 t := hle_θ
    _ = (k : ℝ) * ∫ t in (0 : ℝ)..θ₀, t ^ (k - 1) * Real.cos t ^ ℓ := hscale
    _ ≤ (k : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ (k - 1) * Real.cos t ^ ℓ :=
        mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg k)

end MomentHelpers

/-- Moment upper bound for nonzero-frequency subset exponential sums over `ZMod p`. -/
theorem sum_norm_subsetExpSum_pow_le_levMomentSum {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 2 ≤ A.card) {ℓ : ℕ} (hℓ : 20 ≤ ℓ) :
    (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖subsetExpSum A r‖ ^ ℓ ≤
      (A.card : ℝ) ^ (ℓ - 1) *
        ((4 / Real.pi) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) +
          (16 / Real.pi ^ 2) * (1 / (ℓ : ℝ)) +
          (21 / 2) * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ)))) +
          (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  set θ₀ := Real.pi / 6
  have hθ0 : 0 ≤ θ₀ := by positivity
  have hθ_pi : θ₀ ≤ Real.pi / 2 := by dsimp [θ₀]; linarith [Real.pi_pos]
  let u : ZMod p → ℝ := fun r ↦ ‖subsetExpSum A r‖ / (A.card : ℝ)
  let g : ℝ → ℝ := fun t ↦ (ℓ : ℝ) * Real.cos t ^ (ℓ - 1) * Real.sin t
  let N : ℝ → ℝ := fun t ↦
    (((Finset.univ.erase (0 : ZMod p)).filter fun r ↦ spectralAngle A r < t).card : ℝ)
  set B : ℝ := (4 / Real.pi) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) +
    (16 / Real.pi ^ 2) * (1 / (ℓ : ℝ)) +
    (21 / 2) * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))))
  have hN_eq : ∀ t : ℝ,
      ∑ r ∈ Finset.univ.erase (0 : ZMod p),
          (if spectralAngle A r < t then (1 : ℝ) else 0) * g t = N t * g t := fun t ↦ by
    rw [← Finset.sum_mul]; congr 1
    dsimp [N]; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
  have hcos_θ₀_nn : 0 ≤ Real.cos θ₀ := by
    rw [show Real.cos θ₀ = Real.sqrt 3 / 2 from Real.cos_pi_div_six]; positivity
  have hcos_pow : Real.cos θ₀ ^ (ℓ - 2) = (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    have hsqrt : Real.cos θ₀ = Real.sqrt (3 / 4 : ℝ) := by
      rw [Real.cos_pi_div_six, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; push_cast; ring
  have hlayer_sum :
      ∑ r ∈ Finset.univ.erase (0 : ZMod p), u r ^ ℓ =
        (∑ r ∈ Finset.univ.erase (0 : ZMod p), min (u r) (Real.cos θ₀) ^ ℓ) +
          ∫ t in (0 : ℝ)..θ₀, N t * g t := by
    have hterm : ∀ r ∈ Finset.univ.erase (0 : ZMod p),
        u r ^ ℓ = min (u r) (Real.cos θ₀) ^ ℓ +
          ∫ t in (0 : ℝ)..θ₀, (if spectralAngle A r < t then (1 : ℝ) else 0) * g t := fun r _ ↦ by
      rw [show u r = Real.cos (spectralAngle A r) from (cos_spectralAngle A r).symm]
      exact layer_cake_cos_pow (spectralAngle_nonneg A r) (spectralAngle_le_pi_div_two A r)
        hθ0 hθ_pi
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [← integral_finset_sum_apply _ _ fun r _ ↦
      layer_cake_integrable (spectralAngle_nonneg A r) hθ0]
    exact intervalIntegral.integral_congr fun t _ ↦ hN_eq t
  have hpart1 :
      (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), min (u r) (Real.cos θ₀) ^ ℓ ≤
        (1 / (A.card : ℝ)) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by
    have hsum1 :
        ∑ r ∈ Finset.univ.erase (0 : ZMod p), min (u r) (Real.cos θ₀) ^ ℓ ≤
          Real.cos θ₀ ^ (ℓ - 2) * ∑ r : ZMod p, u r ^ 2 := by
      calc ∑ r ∈ Finset.univ.erase (0 : ZMod p), min (u r) (Real.cos θ₀) ^ ℓ
          ≤ ∑ r ∈ Finset.univ.erase (0 : ZMod p), Real.cos θ₀ ^ (ℓ - 2) * u r ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ by
              have hmin_nn : 0 ≤ min (u r) (Real.cos θ₀) :=
                le_min (by dsimp [u]; positivity) hcos_θ₀_nn
              conv_lhs => rw [show ℓ = (ℓ - 2) + 2 by omega, pow_add]
              exact mul_le_mul (pow_le_pow_left₀ hmin_nn (min_le_right _ _) (ℓ - 2))
                (pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2)
                (sq_nonneg _) (pow_nonneg hcos_θ₀_nn _)
        _ = Real.cos θ₀ ^ (ℓ - 2) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), u r ^ 2 :=
            (Finset.mul_sum ..).symm
        _ ≤ Real.cos θ₀ ^ (ℓ - 2) * ∑ r : ZMod p, u r ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg _) (pow_nonneg hcos_θ₀_nn _)
    rw [show ∑ r : ZMod p, u r ^ 2 = (p : ℝ) / (A.card : ℝ) from parseval_div_card hA_ne,
      hcos_pow] at hsum1
    calc (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), min (u r) (Real.cos θ₀) ^ ℓ
        ≤ (1 / (p : ℝ)) * ((3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) * ((p : ℝ) / (A.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = (1 / (A.card : ℝ)) * (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1) := by field_simp [hp_pos.ne']
  have hpart2 : (1 / (p : ℝ)) * ∫ t in (0 : ℝ)..θ₀, N t * g t ≤ (1 / (A.card : ℝ)) * B := by
    let Q : ℝ → ℝ := fun t ↦ (4 / Real.pi) * t + (8 / Real.pi ^ 2) * t ^ 2 + (7 / 2) * t ^ 3
    have hN_int : IntervalIntegrable (fun t : ℝ ↦ (1 / (p : ℝ)) * (N t * g t))
        MeasureTheory.volume 0 θ₀ := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ N t * g t) MeasureTheory.volume 0 θ₀ := by
        rw [show (fun t : ℝ ↦ N t * g t) = fun t : ℝ ↦
            ∑ r ∈ Finset.univ.erase (0 : ZMod p),
              (if spectralAngle A r < t then (1 : ℝ) else 0) * g t from
            funext fun t ↦ (hN_eq t).symm]
        exact intervalIntegrable_finset_sum_apply _ _ fun r _ ↦
          layer_cake_integrable (spectralAngle_nonneg A r) hθ0
      exact h1.const_mul (1 / (p : ℝ))
    have hmono : ∫ t in (0 : ℝ)..θ₀, (1 / (p : ℝ)) * (N t * g t) ≤
        ∫ t in (0 : ℝ)..θ₀, (1 / (A.card : ℝ)) * (Q t * g t) := by
      refine intervalIntegral.integral_mono_on hθ0 hN_int
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht ↦ ?_
      have hg_nn : 0 ≤ g t := by
        have hcos_nn : 0 ≤ Real.cos t :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.trans hθ_pi⟩
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        dsimp [g]; positivity
      rw [show (1 / (p : ℝ)) * (N t * g t) = (N t / (p : ℝ)) * g t by ring,
        show (1 / (A.card : ℝ)) * (Q t * g t) = ((1 / (A.card : ℝ)) * Q t) * g t by ring]
      exact mul_le_mul_of_nonneg_right (card_spectralAngle_lt_le hA ht.1 ht.2) hg_nn
    have hsplitQ : ∫ t in (0 : ℝ)..θ₀, (1 / (A.card : ℝ)) * (Q t * g t) =
        (1 / (A.card : ℝ)) *
          ((4 / Real.pi) * (∫ t in (0 : ℝ)..θ₀, t ^ 1 * g t) +
            (8 / Real.pi ^ 2) * (∫ t in (0 : ℝ)..θ₀, t ^ 2 * g t) +
            (7 / 2) * (∫ t in (0 : ℝ)..θ₀, t ^ 3 * g t)) := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      rw [show (fun t : ℝ ↦ Q t * g t) = fun t : ℝ ↦
          ((4 / Real.pi) * (t ^ 1 * g t) + (8 / Real.pi ^ 2) * (t ^ 2 * g t)) +
            (7 / 2) * (t ^ 3 * g t) by ext t; dsimp [Q]; ring]
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (4 / Real.pi) * (t ^ 1 * g t))
          MeasureTheory.volume 0 θ₀ := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (8 / Real.pi ^ 2) * (t ^ 2 * g t))
          MeasureTheory.volume 0 θ₀ := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun t : ℝ ↦ (7 / 2) * (t ^ 3 * g t))
          MeasureTheory.volume 0 θ₀ := (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hI1 : ∫ t in (0 : ℝ)..θ₀, t ^ 1 * g t ≤ Real.sqrt (Real.pi / (2 * (ℓ : ℝ))) := by
      have h := integral_pow_mul_deriv_cos_le (k := 1) (ℓ := ℓ) (by omega)
      simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at h
      exact h.trans (PaperLib.Real.integral_cos_pow_le_sqrt (by omega))
    have hI2 : ∫ t in (0 : ℝ)..θ₀, t ^ 2 * g t ≤ 2 * (1 / (ℓ : ℝ)) := by
      have h := integral_pow_mul_deriv_cos_le (k := 2) (ℓ := ℓ) (by omega)
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (PaperLib.Real.integral_mul_cos_pow_le_inv (by omega)) (by norm_num))
    have hI3 : ∫ t in (0 : ℝ)..θ₀, t ^ 3 * g t ≤
        3 * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ)))) := by
      have h := integral_pow_mul_deriv_cos_le (k := 3) (ℓ := ℓ) (by omega)
      simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (PaperLib.Real.integral_sq_mul_cos_pow_le_inv_sqrt (by omega)) (by norm_num))
    have hcomb :
        (4 / Real.pi) * (∫ t in (0 : ℝ)..θ₀, t ^ 1 * g t) +
            (8 / Real.pi ^ 2) * (∫ t in (0 : ℝ)..θ₀, t ^ 2 * g t) +
            (7 / 2) * (∫ t in (0 : ℝ)..θ₀, t ^ 3 * g t) ≤ B := by
      have h1 := mul_le_mul_of_nonneg_left hI1 (by positivity : 0 ≤ 4 / Real.pi)
      have h2 := mul_le_mul_of_nonneg_left hI2 (by positivity : 0 ≤ 8 / Real.pi ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hI3 (by norm_num : (0 : ℝ) ≤ 7 / 2)
      have heq2 : (8 / Real.pi ^ 2) * (2 * (1 / (ℓ : ℝ))) = (16 / Real.pi ^ 2) * (1 / (ℓ : ℝ)) := by
        ring
      have heq3 : (7 / 2 : ℝ) * (3 * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ))))) =
          (21 / 2) * ((1 / (ℓ : ℝ)) * Real.sqrt (Real.pi / (2 * (ℓ : ℝ)))) := by ring
      dsimp [B]; linarith
    rw [← intervalIntegral.integral_const_mul]
    exact hmono.trans (by rw [hsplitQ]; exact mul_le_mul_of_nonneg_left hcomb (by positivity))
  have hnorm_u : (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), u r ^ ℓ ≤
      (1 / (A.card : ℝ)) * (B + (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1)) := by
    rw [hlayer_sum, mul_add]; linarith
  have hscale_lhs :
      (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖subsetExpSum A r‖ ^ ℓ =
        (A.card : ℝ) ^ ℓ * ((1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), u r ^ ℓ) := by
    have hterm : ∀ r : ZMod p, ‖subsetExpSum A r‖ ^ ℓ = (A.card : ℝ) ^ ℓ * u r ^ ℓ := fun r ↦ by
      dsimp [u]; rw [div_pow]; field_simp [hA_pos.ne']
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum]; ring
  have hscale_rhs : (A.card : ℝ) ^ ℓ * (1 / (A.card : ℝ)) = (A.card : ℝ) ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, one_div, mul_inv_cancel₀ hA_pos.ne', mul_one]
  rw [hscale_lhs]
  calc (A.card : ℝ) ^ ℓ * ((1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), u r ^ ℓ)
      ≤ (A.card : ℝ) ^ ℓ * ((1 / (A.card : ℝ)) * (B + (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1))) :=
        mul_le_mul_of_nonneg_left hnorm_u (by positivity)
    _ = (A.card : ℝ) ^ (ℓ - 1) * (B + (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 - 1)) := by
        rw [← mul_assoc, hscale_rhs]

end PaperLib.ZMod

end
