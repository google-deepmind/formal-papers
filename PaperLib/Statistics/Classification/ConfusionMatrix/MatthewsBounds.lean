/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common algebra of the Matthews correlation bounds

Both the natural-count confusion matrix and the real-weighted confusion table use these
inequalities. The denominator identity is explicit so that the two representations of the
marginal product need not agree definitionally.
-/

public section

namespace ProbabilityTheory.MatthewsBounds

variable {tp tn fp fn d : ℝ}

/-- Difference between the product of the four marginals and the squared determinant. -/
theorem denom_sub_sq (hd : d = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :
    d - (tp * tn - fp * fn) ^ 2 = (tp + tn + fp + fn) *
      (tp * tn * (fp + fn) + fp * fn * (tp + tn)) := by
  rw [hd]
  ring

/-- The absolute determinant is bounded by the geometric mean of the marginal products. -/
theorem abs_det_le_sqrt (hd : d = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |tp * tn - fp * fn| ≤ Real.sqrt d := by
  apply Real.abs_le_sqrt
  apply sub_nonneg.mp
  rw [denom_sub_sq hd]
  positivity

/-- Dividing by the square root gives a value between -1 and 1, even for a zero marginal. -/
theorem corr_mem_Icc (hd : d = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    (tp * tn - fp * fn) / Real.sqrt d ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg d) with h | h
  · rw [← h, div_zero]
    exact ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩
  · apply abs_le.mp
    rw [abs_div, abs_of_pos h]
    exact (div_le_one h).mpr (abs_det_le_sqrt hd htp htn hfp hfn)

/-- For positive marginal product, correlation is one exactly when there are no errors. -/
theorem corr_eq_one_iff (hd : d = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hdpos : 0 < d) :
    (tp * tn - fp * fn) / Real.sqrt d = 1 ↔ fp = 0 ∧ fn = 0 := by
  have hs := Real.sqrt_pos.mpr hdpos
  rw [div_eq_one_iff_eq hs.ne']
  constructor
  · intro h
    have hdet : 0 < tp * tn - fp * fn := h ▸ hs
    have hp := lt_of_le_of_lt (mul_nonneg hfp hfn) (sub_pos.mp hdet)
    have ht : 0 < tp + tn + fp + fn := by
      have : 0 < tp := pos_of_mul_pos_left hp htn
      positivity
    have hsq : (tp * tn - fp * fn) ^ 2 = d := by rw [h, Real.sq_sqrt hdpos.le]
    have hz : (tp + tn + fp + fn) * (tp * tn * (fp + fn) + fp * fn * (tp + tn)) = 0 :=
      (denom_sub_sq hd).symm.trans (sub_eq_zero.mpr hsq.symm)
    have hsum := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have hdiag := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hp.le (add_nonneg hfp hfn)) (mul_nonneg (mul_nonneg hfp hfn)
        (add_nonneg htp htn))).mp hsum
    exact (add_eq_zero_iff_of_nonneg hfp hfn).mp ((mul_eq_zero.mp hdiag.1).resolve_left hp.ne')
  · rintro ⟨rfl, rfl⟩
    have hsq : d = (tp * tn) ^ 2 := by rw [hd]; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg htp htn)]
    ring

/-- Swapping the diagonal and off-diagonal pairs gives the lower endpoint criterion. -/
theorem corr_eq_neg_one_iff (hd : d = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hdpos : 0 < d) :
    (tp * tn - fp * fn) / Real.sqrt d = -1 ↔ tp = 0 ∧ tn = 0 := by
  have hswap : d = (fp + tp) * (fp + tn) * (fn + tp) * (fn + tn) := by rw [hd]; ring
  rw [← corr_eq_one_iff hswap hfp hfn htp htn hdpos, ← neg_inj, ← neg_div, neg_sub, neg_neg]

end ProbabilityTheory.MatthewsBounds
