module

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Diophantine Torus Skew-Shifts and Binomial Polynomial Orbits

Quantitative Diophantine conditions $DC(\gamma, \tau)$ (`Real.IsDiophantineWith`), convergent
localization, reciprocal fractional-part sums, and the torus skew-shift `UnitAddTorus.skewShift`
with its $\mathbb{Z}$-action, Haar invariance, and binomial polynomial orbits.

## Main declarations

- `Real.IsDiophantineWith`, `Real.IsDiophantineWith.irrational`,
  `Real.IsDiophantineWith.gamma_le_half`, `Real.IsDiophantineWith.mul_ratCast`,
  `Real.IsDiophantineWith.div_natCast`, `Real.IsDiophantineWith.div_factorial`,
  `Real.IsDiophantineWith.exists_convergent_den_mem_Ioc`,
  `Real.IsDiophantineWith.sum_Icc_min_inv_distInt_le`, `Real.isDiophantineWith_sqrt_two`,
  `Real.isDiophantineWith_sqrt_two_sub_one`.
- `UnitAddTorus.skewShift`, `UnitAddTorus.skewShiftInv`, `UnitAddTorus.skewShiftHomeomorph`,
  `UnitAddTorus.skewShiftZPow`, `UnitAddTorus.measurePreserving_skewShift`,
  `UnitAddTorus.measurePreserving_skewShiftZPow`.
- `UnitAddTorus.binomPoly`, `UnitAddTorus.intBinom`, `UnitAddTorus.skewShiftPolyVec`,
  `UnitAddTorus.skewShiftZPow_torusMk`, `UnitAddTorus.natDegree_skewShiftPolyVec`,
  `UnitAddTorus.degree_skewShiftPolyVec`, `UnitAddTorus.leadingCoeff_skewShiftPolyVec`,
  `UnitAddTorus.eval_skewShiftPolyVec_intCast`, `UnitAddTorus.abs_intBinom_le_add_pow`.

## References

* David Blessing, J. D. Mireles James, *Weighted Birkhoff Averages and the Parameterization
  Method*, arXiv:2306.16597 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-- Quantitative Diophantine condition $DC(\gamma, \tau)$ on $\alpha \in \mathbb{R}$. -/
def IsDiophantineWith (γ τ α : ℝ) : Prop :=
  0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ / |(k : ℝ)| ^ τ ≤ distInt ((k : ℝ) * α)

/-- Definitional equality for `Real.IsDiophantineWith`. -/
lemma isDiophantineWith_def (γ τ α : ℝ) :
    IsDiophantineWith γ τ α =
      (0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ / |(k : ℝ)| ^ τ ≤ distInt ((k : ℝ) * α)) := rfl

/-- Unfolding characterization of `Real.IsDiophantineWith`. -/
@[simp, grind =]
lemma isDiophantineWith_iff {γ τ α : ℝ} :
    IsDiophantineWith γ τ α ↔
      0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ / |(k : ℝ)| ^ τ ≤ distInt ((k : ℝ) * α) := Iff.rfl

/-- Characterization of `Real.IsDiophantineWith` via the `UnitAddCircle` norm. -/
theorem isDiophantineWith_iff_norm_unitAddCircle {γ τ α : ℝ} :
    IsDiophantineWith γ τ α ↔ 0 < γ ∧ 1 ≤ τ ∧
      ∀ k : ℤ, k ≠ 0 → γ / |(k : ℝ)| ^ τ ≤ ‖(((k : ℝ) * α : ℝ) : UnitAddCircle)‖ := by
  simp_rw [isDiophantineWith_iff, distInt_eq_norm_unitAddCircle]

/-- Characterization of `Real.IsDiophantineWith` using positive natural multipliers. -/
theorem isDiophantineWith_iff_natCast {γ τ α : ℝ} :
    IsDiophantineWith γ τ α ↔
      0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℕ, 1 ≤ k → γ / (k : ℝ) ^ τ ≤ distInt ((k : ℝ) * α) := by
  rw [isDiophantineWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)] using h (k : ℤ) (by omega)
  · have hdist : distInt ((k.natAbs : ℝ) * α) = distInt ((k : ℝ) * α) := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk0]
      · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk0.le, Int.cast_neg, neg_mul,
          distInt_neg]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← hdist]
    exact h k.natAbs (Int.natAbs_pos.mpr hk)

/-- Shifting by an integer preserves `Real.IsDiophantineWith`. -/
theorem isDiophantineWith_add_intCast_iff {γ τ α : ℝ} {m : ℤ} :
    IsDiophantineWith γ τ (α + m) ↔ IsDiophantineWith γ τ α := by
  have hshift : ∀ k : ℤ, distInt ((k : ℝ) * (α + m)) = distInt ((k : ℝ) * α) := fun k ↦ by
    rw [show (k : ℝ) * (α + m) = (k : ℝ) * α + ((k * m : ℤ) : ℝ) by push_cast; ring,
      distInt_add_intCast]
  simp only [isDiophantineWith_iff, hshift]

/-- Every real number satisfying `Real.IsDiophantineWith γ τ α` is irrational. -/
theorem IsDiophantineWith.irrational {γ τ α : ℝ} (h : IsDiophantineWith γ τ α) : Irrational α := by
  rintro ⟨r, rfl⟩
  have hlb := (isDiophantineWith_iff_natCast.mp h).2.2 r.den r.den_pos
  rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_pos.ne'), distInt_intCast] at hlb
  have hγ := h.1; have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  linarith [show 0 < γ / (r.den : ℝ) ^ τ by positivity]

/-- Any `γ` satisfying `Real.IsDiophantineWith γ τ α` obeys `γ ≤ 1 / 2`. -/
theorem IsDiophantineWith.gamma_le_half {γ τ α : ℝ} (h : IsDiophantineWith γ τ α) : γ ≤ 1 / 2 := by
  have h1 := h.2.2 1 one_ne_zero
  simp only [Int.cast_one, abs_one, one_rpow, div_one, one_mul] at h1
  exact h1.trans (distInt_le_half α)

/-- Scaling subadditivity for nearest-integer distance: `distInt (q * y) ≤ q * distInt y`. -/
theorem distInt_natCast_mul_le (q : ℕ) (y : ℝ) : distInt ((q : ℝ) * y) ≤ (q : ℝ) * distInt y := by
  calc distInt ((q : ℝ) * y) ≤ |(q : ℝ) * y - (((q : ℤ) * round y : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int _ _
    _ = |(q : ℝ) * (y - round y)| := by push_cast; ring_nf
    _ = (q : ℝ) * distInt y := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q), distInt_def]

/-- Rational-multiple stability of `Real.IsDiophantineWith` for `r : ℚ`, `r ≠ 0`. -/
theorem IsDiophantineWith.mul_ratCast {γ τ α : ℝ} (h : IsDiophantineWith γ τ α) {r : ℚ}
    (hr : r ≠ 0) :
    IsDiophantineWith (γ / ((r.den : ℝ) * |(r.num : ℝ)| ^ τ)) τ (α * (r : ℝ)) := by
  have hγ := h.1; have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hrnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hrnum_pos : (0 : ℝ) < |(r.num : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hrnum_ne)
  refine ⟨by positivity, h.2.1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hlb := h.2.2 (k * r.num) (mul_ne_zero hk hrnum_ne)
  have hid : ((k * r.num : ℤ) : ℝ) * α = (r.den : ℝ) * ((k : ℝ) * (α * (r : ℝ))) := by
    rw [Rat.cast_def]; push_cast; field_simp [hden_pos.ne']
  have hscale := hid ▸ distInt_natCast_mul_le r.den ((k : ℝ) * (α * (r : ℝ)))
  rw [show |((k * r.num : ℤ) : ℝ)| ^ τ = |(k : ℝ)| ^ τ * |(r.num : ℝ)| ^ τ by
    push_cast; rw [abs_mul, mul_rpow hk_pos.le hrnum_pos.le]] at hlb
  calc γ / ((r.den : ℝ) * |(r.num : ℝ)| ^ τ) / |(k : ℝ)| ^ τ =
        (γ / (|(k : ℝ)| ^ τ * |(r.num : ℝ)| ^ τ)) / (r.den : ℝ) := by ring
    _ ≤ ((r.den : ℝ) * distInt ((k : ℝ) * (α * (r : ℝ)))) / (r.den : ℝ) :=
        div_le_div_of_nonneg_right (hlb.trans hscale) hden_pos.le
    _ = distInt ((k : ℝ) * (α * (r : ℝ))) := mul_div_cancel_left₀ _ hden_pos.ne'

/-- Dividing a Diophantine number `α` by `m ≠ 0` in `ℕ` preserves `τ` with constant `γ / m`. -/
theorem IsDiophantineWith.div_natCast {γ τ α : ℝ} (h : IsDiophantineWith γ τ α) {m : ℕ}
    (hm : m ≠ 0) : IsDiophantineWith (γ / (m : ℝ)) τ (α / (m : ℝ)) := by
  have hmul := h.mul_ratCast (inv_ne_zero (Nat.cast_ne_zero.mpr hm))
  have hden : ((m : ℚ)⁻¹).den = m := Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hm)
  have hnum : ((m : ℚ)⁻¹).num = 1 := by
    rw [show (m : ℚ)⁻¹ = ((1 : ℤ) : ℚ) / (m : ℕ) by simp]
    exact_mod_cast Rat.num_div_eq_of_coprime (by omega : (0 : ℤ) < m) (by simp)
  rwa [hden, hnum, Int.cast_one, abs_one, one_rpow, mul_one, Rat.cast_inv, Rat.cast_natCast,
    ← div_eq_mul_inv] at hmul

/-- Dividing a Diophantine number `α` by `b!` preserves `τ` with constant `γ / b!`. -/
theorem IsDiophantineWith.div_factorial {γ τ α : ℝ} (h : IsDiophantineWith γ τ α) (b : ℕ) :
    IsDiophantineWith (γ / (b.factorial : ℝ)) τ (α / (b.factorial : ℝ)) :=
  h.div_natCast (Nat.factorial_ne_zero b)

/-- Sharpness at `r = 0`: `0` never satisfies `Real.IsDiophantineWith γ τ 0` for any `γ`. -/
theorem not_exists_isDiophantineWith_zero (τ : ℝ) : ¬ ∃ γ : ℝ, IsDiophantineWith γ τ 0 := by
  rintro ⟨γ, h⟩; exact (0 : ℚ).not_irrational (by simpa using h.irrational)

/-- **Convergent denominator localization in `((γ * N)^{1/τ}, N]`** under $DC(\gamma, \tau)$. -/
theorem IsDiophantineWith.exists_convergent_den_mem_Ioc {γ τ α : ℝ} (h : IsDiophantineWith γ τ α)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, Nat.Coprime (α.convergent n).num.natAbs (α.convergent n).den ∧
      (γ * (N : ℝ)) ^ (1 / τ) < ((α.convergent n).den : ℝ) ∧ (α.convergent n).den ≤ N ∧
      |α - ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ)| <
        1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) ∧
      |α - ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ)| ≤
        1 / ((α.convergent n).den : ℝ) ^ 2 := by
  classical
  have hirr := h.irrational
  have hex : ∃ m : ℕ, N < (α.convergent m).den :=
    ((tendsto_den_convergent hirr).eventually_gt_atTop N).exists
  let m := Nat.find hex; have hm_spec : N < (α.convergent m).den := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
    have hd0 : (α.convergent 0).den = 1 := by simp [convergent_zero]
    rw [hm0, hd0] at hm_spec; omega
  obtain ⟨n, hmn⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne0; rw [hmn] at hm_spec
  have hqn_le : (α.convergent n).den ≤ N := not_lt.mp (Nat.find_min hex (by omega : n < m))
  set q := (α.convergent n).den; set p := (α.convergent n).num; set q' := (α.convergent (n + 1)).den
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (α.convergent n).pos
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr (α.convergent (n + 1)).pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hid := den_convergent_mul_abs_err_add_eq_one (hirr.not_of_terminatedAt n)
  have herr_next_pos : 0 < (q : ℝ) * |(q' : ℝ) * α - (α.convergent (n + 1)).num| := by
    refine mul_pos hq_pos (abs_pos.mpr fun hz ↦
      hirr.ne_rat (((α.convergent (n + 1)).num : ℚ) / q') ?_)
    push_cast; exact eq_div_of_mul_eq hq'_pos.ne' (by linarith)
  have hprod_lt : (q' : ℝ) * |(q : ℝ) * α - (p : ℝ)| < 1 := by linarith
  have hsub_lt : |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (q' : ℝ)) := by
    have heq : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
      calc |(q : ℝ) * α - (p : ℝ)| = |(q : ℝ) * (α - (p : ℝ) / (q : ℝ))| := by
            congr 1; field_simp [hq_pos.ne']
        _ = (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
    rw [heq] at hprod_lt; exact (lt_div_iff₀ (mul_pos hq_pos hq'_pos)).mpr (by linarith)
  have hsub_sq : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 :=
    hsub_lt.le.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) (by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (monotone_den_convergent α n.le_succ)) hq_pos.le))
  have hdist_lt : distInt ((q : ℝ) * α) < 1 / (N : ℝ) :=
    ((distInt_le_abs_sub_int _ p).trans_lt ((lt_div_iff₀ hq'_pos).mpr (by linarith))).trans
      (one_div_lt_one_div_of_lt hN_pos (Nat.cast_lt.mpr hm_spec))
  have hγN_pow : γ * (N : ℝ) < (q : ℝ) ^ τ := by
    have hlt := ((isDiophantineWith_iff_natCast.mp h).2.2 q (α.convergent n).pos).trans_lt hdist_lt
    rwa [div_lt_div_iff₀ (rpow_pos_of_pos hq_pos τ) hN_pos, one_mul] at hlt
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one h.2.1
  have hroot_lt : (γ * (N : ℝ)) ^ (1 / τ) < (q : ℝ) := by
    have hr := rpow_lt_rpow (mul_pos h.1 hN_pos).le hγN_pow (one_div_pos.mpr hτ_pos)
    rwa [← rpow_mul hq_pos.le, mul_one_div_cancel hτ_pos.ne', rpow_one] at hr
  exact ⟨n, (α.convergent n).reduced, hroot_lt, hqn_le, hsub_lt, hsub_sq⟩

/-- Sharpness at `N = 0`: no convergent denominator is at most `0`. -/
theorem not_exists_den_convergent_le_zero (α : ℝ) :
    ¬ ∃ n : ℕ, (α.convergent n).den ≤ 0 := fun ⟨n, hn⟩ ↦
  Nat.not_lt_zero _ (lt_of_lt_of_le (α.convergent n).pos hn)

/-- **Quantitative Diophantine reciprocal fractional-part sum bound** under $DC(\gamma, \tau)$. -/
theorem IsDiophantineWith.sum_Icc_min_inv_distInt_le {γ τ α : ℝ} (h : IsDiophantineWith γ τ α)
    {N : ℕ} (hN : 1 ≤ N) (H : ℕ) :
    (∑ k ∈ Finset.Icc 1 H, min (N : ℝ) (distInt ((k : ℝ) * α))⁻¹) ≤
      8 * (γ ^ (-1 / τ) * (H : ℝ) * (N : ℝ) ^ (1 - 1 / τ) +
        (H : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ) * (1 + Real.log (N : ℝ))) := by
  obtain ⟨n, hcop, hq_gt, hq_le, _, hsq⟩ := h.exists_convergent_den_mem_Ioc hN
  set q := (α.convergent n).den; have hq1 : 1 ≤ q := (α.convergent n).pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hγ := h.1
  have hsum_min : (∑ k ∈ Finset.Icc 1 H, min (N : ℝ) (distInt ((k : ℝ) * α))⁻¹) ≤
      2 * ∑ k ∈ Finset.Icc 1 H, linearExpBound N ((k : ℝ) * α) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hnorm := norm_coe_natCast_mul_ne_zero_of_irrational h.irrational (Finset.mem_Icc.mp hk).1
    rw [linearExpBound_ne_zero N hnorm, ← distInt_eq_norm_unitAddCircle,
      mul_min_of_nonneg _ _ (by norm_num)]
    have hd_pos : 0 < distInt ((k : ℝ) * α) :=
      (distInt_nonneg _).lt_of_ne' (by rwa [← distInt_eq_norm_unitAddCircle] at hnorm)
    exact min_le_min (by linarith) (le_of_eq (by field_simp [hd_pos.ne']))
  have hweyl := PaperLib.Real.sum_Icc_linearExpBound_le (M := H) (N := N) hq1 hcop hsq
  have h1log_le : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    linarith [Real.log_le_log hq_pos (Nat.cast_le.mpr hq_le)]
  have h1log_N : 1 ≤ 1 + Real.log (N : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
  have hinv_q : 1 / (q : ℝ) ≤ γ ^ (-1 / τ) * (N : ℝ) ^ (-1 / τ) := by
    calc 1 / (q : ℝ) ≤ 1 / ((γ * (N : ℝ)) ^ (1 / τ)) :=
          one_div_le_one_div_of_le (rpow_pos_of_pos (mul_pos hγ hN_pos) _) hq_gt.le
      _ = (γ * (N : ℝ)) ^ (-(1 / τ)) := by rw [one_div, ← rpow_neg (mul_pos hγ hN_pos).le]
      _ = γ ^ (-1 / τ) * (N : ℝ) ^ (-1 / τ) := by rw [neg_div, mul_rpow hγ.le hN_pos.le]
  have hterm1 : 3 * (H : ℝ) * (N : ℝ) / (q : ℝ) ≤
      3 * γ ^ (-1 / τ) * (H : ℝ) * (N : ℝ) ^ (1 - 1 / τ) := by
    have hNmul : (N : ℝ) * (N : ℝ) ^ (-1 / τ) = (N : ℝ) ^ (1 - 1 / τ) := by
      rw [show (N : ℝ) ^ (1 - 1 / τ) = (N : ℝ) ^ ((1 : ℝ) + (-1 / τ)) by ring_nf,
        rpow_add hN_pos, rpow_one]
    calc 3 * (H : ℝ) * (N : ℝ) / (q : ℝ) = (3 * (H : ℝ) * (N : ℝ)) * (1 / (q : ℝ)) := by ring
      _ ≤ (3 * (H : ℝ) * (N : ℝ)) * (γ ^ (-1 / τ) * (N : ℝ) ^ (-1 / τ)) :=
          mul_le_mul_of_nonneg_left hinv_q (by positivity)
      _ = 3 * γ ^ (-1 / τ) * (H : ℝ) * (N : ℝ) ^ (1 - 1 / τ) := by rw [← hNmul]; ring
  have hterm2 := mul_le_mul_of_nonneg_left h1log_le (Nat.cast_nonneg (α := ℝ) H)
  have hterm34 : 3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 3 * N) h1log_N,
      mul_le_mul (Nat.cast_le.mpr hq_le) h1log_le (by positivity) (by positivity)]
  have hcomb : ((H : ℝ) / (q : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      4 * (γ ^ (-1 / τ) * (H : ℝ) * (N : ℝ) ^ (1 - 1 / τ) +
        (H : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ) * (1 + Real.log (N : ℝ))) := by
    rw [show ((H : ℝ) / (q : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) =
        3 * (H : ℝ) * (N : ℝ) / (q : ℝ) + (H : ℝ) * (1 + Real.log (q : ℝ)) +
          (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) by field_simp [hq_pos.ne']]
    linarith [show 0 ≤ γ ^ (-1 / τ) * (H : ℝ) * (N : ℝ) ^ (1 - 1 / τ) by positivity,
      show 0 ≤ (H : ℝ) * (1 + Real.log (N : ℝ)) by positivity]
  linarith [hsum_min, mul_le_mul_of_nonneg_left (hweyl.trans hcomb) (by norm_num : (0 : ℝ) ≤ 2)]

/-- Positive quadratic witness: `√2` satisfies $DC(2/7, \tau)$ for every $\tau \ge 1$. -/
theorem isDiophantineWith_sqrt_two {τ : ℝ} (hτ : 1 ≤ τ) :
    IsDiophantineWith (2 / 7) τ (Real.sqrt 2) := by
  refine isDiophantineWith_iff_natCast.mpr ⟨by norm_num, hτ, fun k hk ↦ ?_⟩
  set p : ℤ := round ((k : ℝ) * √2); set δ : ℝ := (k : ℝ) * √2 - p
  have hδ_abs : |δ| = distInt ((k : ℝ) * √2) := (distInt_def _).symm
  have hδ_le : |δ| ≤ 1 / 2 := hδ_abs ▸ distInt_le_half _
  have hM_ne : p ^ 2 - 2 * (k : ℤ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : ((p : ℝ) / (k : ℝ)) ^ 2 = 2 := by
      have h0R : (p : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2 = 0 := by exact_mod_cast h0
      field_simp [hk0]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq_sqrt zero_le_two]; push_cast; exact hsq.symm :
        (√2) ^ 2 = (((p : ℚ) / k : ℚ) : ℝ) ^ 2) with h1 | h2
    · exact irrational_sqrt_two ⟨(p : ℚ) / k, h1.symm⟩
    · exact irrational_sqrt_two ⟨-((p : ℚ) / k), by simpa using h2.symm⟩
  have hM1 : (1 : ℝ) ≤ |((p ^ 2 - 2 * (k : ℤ) ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hM_ne
  have hM_fac : ((p ^ 2 - 2 * (k : ℤ) ^ 2 : ℤ) : ℝ) = -δ * (2 * (k : ℝ) * √2 - δ) := by
    have hp_eq : (p : ℝ) = (k : ℝ) * √2 - δ := by simp [δ]
    push_cast; rw [hp_eq, show ((k : ℝ) * √2 - δ) ^ 2 - 2 * (k : ℝ) ^ 2 =
      (k : ℝ) ^ 2 * ((√2) ^ 2 - 2) - δ * (2 * (k : ℝ) * √2 - δ) by ring, sq_sqrt zero_le_two]
    ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt2_lt : 2 * √2 < 3 := by nlinarith [sq_sqrt zero_le_two, sqrt_nonneg 2]
  have h1_le : 1 ≤ distInt ((k : ℝ) * √2) * ((7 / 2 : ℝ) * (k : ℝ)) := by
    calc (1 : ℝ) ≤ |((p ^ 2 - 2 * (k : ℤ) ^ 2 : ℤ) : ℝ)| := hM1
      _ = |δ| * |2 * (k : ℝ) * √2 - δ| := by rw [hM_fac, abs_mul, abs_neg]
      _ ≤ |δ| * (2 * (k : ℝ) * √2 + |δ|) := by
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) (abs_nonneg δ)
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hk_pos.le) (sqrt_nonneg 2))]
      _ ≤ distInt ((k : ℝ) * √2) * ((7 / 2 : ℝ) * (k : ℝ)) := by
          rw [hδ_abs]; refine mul_le_mul_of_nonneg_left ?_ (distInt_nonneg _); nlinarith
  calc (2 / 7 : ℝ) / (k : ℝ) ^ τ ≤ (2 / 7 : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hk_pos
          (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hk1 hτ)
    _ ≤ distInt ((k : ℝ) * √2) := (div_le_iff₀ hk_pos).mpr (by linarith)

/-- Positive witness in $(0, 1)$: `√2 - 1` satisfies $DC(2/7, \tau)$ for every $\tau \ge 1$. -/
theorem isDiophantineWith_sqrt_two_sub_one {τ : ℝ} (hτ : 1 ≤ τ) :
    IsDiophantineWith (2 / 7) τ (Real.sqrt 2 - 1) := by
  simpa [sub_eq_add_neg] using
    (isDiophantineWith_add_intCast_iff (γ := 2 / 7) (τ := τ) (α := √2) (m := -1)).mpr
      (isDiophantineWith_sqrt_two hτ)

/-- Non-vacuity witness for `Real.IsDiophantineWith` at every exponent `τ ≥ 1`. -/
theorem exists_isDiophantineWith {τ : ℝ} (hτ : 1 ≤ τ) :
    ∃ γ α : ℝ, IsDiophantineWith γ τ α := ⟨2 / 7, √2 - 1, isDiophantineWith_sqrt_two_sub_one hτ⟩

/-- Negative witness for `Real.IsDiophantineWith`: `0` fails $DC(\gamma, \tau)$ for all `γ, τ`. -/
theorem exists_not_isDiophantineWith (γ τ : ℝ) : ∃ α : ℝ, ¬ IsDiophantineWith γ τ α :=
  ⟨0, fun h ↦ not_exists_isDiophantineWith_zero τ ⟨γ, h⟩⟩

end Real

namespace UnitAddTorus

open MeasureTheory Polynomial

/-- The torus skew-shift $T_\omega : (\mathbb{R}/\mathbb{Z})^b \to (\mathbb{R}/\mathbb{Z})^b$. -/
def skewShift (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) : UnitAddTorus (Fin b) :=
  fun i ↦ if i.val = 0 then x i + ω else x i + x ⟨i.val - 1, by omega⟩

/-- Definitional formula for `UnitAddTorus.skewShift`. -/
lemma skewShift_def (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    skewShift b ω x = fun i ↦ if i.val = 0 then x i + ω else x i + x ⟨i.val - 1, by omega⟩ := rfl

/-- Evaluation of `UnitAddTorus.skewShift` at coordinate `0` on `Fin (b + 1)`. -/
@[simp, grind =]
lemma skewShift_apply_zero {b : ℕ} (ω : UnitAddCircle) (x : UnitAddTorus (Fin (b + 1))) :
    skewShift (b + 1) ω x 0 = x 0 + ω := by simp [skewShift]

/-- Evaluation of `UnitAddTorus.skewShift` at coordinate `i.succ` on `Fin (b + 1)`. -/
@[simp, grind =]
lemma skewShift_apply_succ {b : ℕ} (ω : UnitAddCircle) (x : UnitAddTorus (Fin (b + 1)))
    (i : Fin b) : skewShift (b + 1) ω x i.succ = x i.succ + x i.castSucc := by
  simp [skewShift]; rfl

/-- Continuity of `UnitAddTorus.skewShift b ω`. -/
@[fun_prop]
theorem continuous_skewShift (b : ℕ) (ω : UnitAddCircle) : Continuous (skewShift b ω) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val = 0
  · simp_rw [show ∀ x, skewShift b ω x i = x i + ω from fun x ↦ by simp [skewShift, hi]]; fun_prop
  · simp_rw [show ∀ x, skewShift b ω x i = x i + x ⟨i.val - 1, by omega⟩ from
      fun x ↦ by simp [skewShift, hi]]; fun_prop

/-- Explicit continuous inverse of `UnitAddTorus.skewShift b ω`. -/
def skewShiftInv (b : ℕ) (ω : UnitAddCircle) (y : UnitAddTorus (Fin b)) : UnitAddTorus (Fin b) :=
  fun i ↦ (∑ r ∈ Finset.range (i.val + 1), ((-1 : ℤ) ^ r) • y ⟨i.val - r, by omega⟩) +
    ((-1 : ℤ) ^ (i.val + 1)) • ω

/-- Definitional formula for `UnitAddTorus.skewShiftInv`. -/
lemma skewShiftInv_def (b : ℕ) (ω : UnitAddCircle) (y : UnitAddTorus (Fin b)) :
    skewShiftInv b ω y = fun i ↦
      (∑ r ∈ Finset.range (i.val + 1), ((-1 : ℤ) ^ r) • y ⟨i.val - r, by omega⟩) +
        ((-1 : ℤ) ^ (i.val + 1)) • ω := rfl

/-- Coordinate evaluation of `UnitAddTorus.skewShiftInv`. -/
@[simp, grind =]
lemma skewShiftInv_apply (b : ℕ) (ω : UnitAddCircle) (y : UnitAddTorus (Fin b)) (i : Fin b) :
    skewShiftInv b ω y i =
      (∑ r ∈ Finset.range (i.val + 1), ((-1 : ℤ) ^ r) • y ⟨i.val - r, by omega⟩) +
        ((-1 : ℤ) ^ (i.val + 1)) • ω := rfl

/-- Continuity of `UnitAddTorus.skewShiftInv b ω`. -/
@[fun_prop]
theorem continuous_skewShiftInv (b : ℕ) (ω : UnitAddCircle) : Continuous (skewShiftInv b ω) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun y : UnitAddTorus (Fin b) ↦
    (∑ r ∈ Finset.range (i.val + 1), ((-1 : ℤ) ^ r) • y ⟨i.val - r, by omega⟩) +
      ((-1 : ℤ) ^ (i.val + 1)) • ω
  fun_prop

private lemma skewShiftInv_apply_succ_val {b : ℕ} (ω : UnitAddCircle) (y : UnitAddTorus (Fin b))
    {k : ℕ} (hk : k + 1 < b) :
    skewShiftInv b ω y ⟨k + 1, hk⟩ = y ⟨k + 1, hk⟩ - skewShiftInv b ω y ⟨k, by omega⟩ := by
  simp only [skewShiftInv_apply]; rw [Finset.sum_range_succ']
  simp only [pow_zero, one_smul, Nat.sub_zero, pow_succ', neg_one_mul, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg, neg_add_rev, neg_neg]
  rw [show (∑ x ∈ Finset.range (k + 1), ((-1 : ℤ) ^ x) • y ⟨k + 1 - (x + 1), by omega⟩) =
      ∑ x ∈ Finset.range (k + 1), ((-1 : ℤ) ^ x) • y ⟨k - x, by omega⟩ from
    Finset.sum_congr rfl fun x _ ↦ by congr 2; ext; simp [Nat.succ_sub_succ_eq_sub]]; abel

/-- Left inverse identity `skewShiftInv b ω (skewShift b ω x) = x`. -/
@[simp]
theorem skewShiftInv_skewShift {b : ℕ} (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    skewShiftInv b ω (skewShift b ω x) = x := by
  ext ⟨k, hk⟩; induction k with
  | zero =>
    simp only [skewShiftInv_apply, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_smul, pow_one, neg_smul, Nat.sub_zero, skewShift, ↓reduceIte]; abel
  | succ k ih =>
    rw [skewShiftInv_apply_succ_val ω _ hk,
      show skewShift b ω x ⟨k + 1, hk⟩ = x ⟨k + 1, hk⟩ + x ⟨k, by omega⟩ by simp [skewShift],
      ih (by omega)]; abel

/-- Right inverse identity `skewShift b ω (skewShiftInv b ω y) = y`. -/
@[simp]
theorem skewShift_skewShiftInv {b : ℕ} (ω : UnitAddCircle) (y : UnitAddTorus (Fin b)) :
    skewShift b ω (skewShiftInv b ω y) = y := by
  ext ⟨_ | k, hk⟩
  · simp only [skewShift, ↓reduceIte, skewShiftInv_apply, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, one_smul, pow_one, neg_smul, Nat.sub_zero]; abel
  · rw [show skewShift b ω (skewShiftInv b ω y) ⟨k + 1, hk⟩ =
        skewShiftInv b ω y ⟨k + 1, hk⟩ + skewShiftInv b ω y ⟨k, by omega⟩ by simp [skewShift],
      skewShiftInv_apply_succ_val ω y hk]; abel

/-- The torus skew-shift bundled as a self-homeomorphism of `UnitAddTorus (Fin b)`. -/
def skewShiftHomeomorph (b : ℕ) (ω : UnitAddCircle) :
    UnitAddTorus (Fin b) ≃ₜ UnitAddTorus (Fin b) :=
  ⟨⟨skewShift b ω, skewShiftInv b ω, skewShiftInv_skewShift ω, skewShift_skewShiftInv ω⟩,
    continuous_skewShift b ω, continuous_skewShiftInv b ω⟩

/-- Definitional equality for `UnitAddTorus.skewShiftHomeomorph`. -/
lemma skewShiftHomeomorph_def (b : ℕ) (ω : UnitAddCircle) :
    (skewShiftHomeomorph b ω : UnitAddTorus (Fin b) → UnitAddTorus (Fin b)) = skewShift b ω := rfl

/-- Forward application of `UnitAddTorus.skewShiftHomeomorph`. -/
@[simp, grind =]
lemma skewShiftHomeomorph_apply (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    skewShiftHomeomorph b ω x = skewShift b ω x := rfl

/-- Inverse application of `UnitAddTorus.skewShiftHomeomorph`. -/
@[simp, grind =]
lemma skewShiftHomeomorph_symm_apply (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    (skewShiftHomeomorph b ω).symm x = skewShiftInv b ω x := rfl

/-- Integer-time $\mathbb{Z}$-action of the torus skew-shift on `UnitAddTorus (Fin b)`. -/
def skewShiftZPow (b : ℕ) (ω : UnitAddCircle) (n : ℤ) (x : UnitAddTorus (Fin b)) :
    UnitAddTorus (Fin b) := ((skewShiftHomeomorph b ω).toEquiv ^ n) x

/-- Definitional formula for `UnitAddTorus.skewShiftZPow`. -/
lemma skewShiftZPow_def (b : ℕ) (ω : UnitAddCircle) (n : ℤ) (x : UnitAddTorus (Fin b)) :
    skewShiftZPow b ω n x = ((skewShiftHomeomorph b ω).toEquiv ^ n) x := rfl

/-- Zero-step evaluation of `UnitAddTorus.skewShiftZPow`. -/
@[simp, grind =]
lemma skewShiftZPow_zero (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    skewShiftZPow b ω 0 x = x := by simp [skewShiftZPow]

/-- One-step evaluation of `UnitAddTorus.skewShiftZPow`. -/
@[simp, grind =]
lemma skewShiftZPow_one (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    skewShiftZPow b ω 1 x = skewShift b ω x := by simp [skewShiftZPow]

/-- Inverse-step evaluation of `UnitAddTorus.skewShiftZPow`. -/
@[simp, grind =]
lemma skewShiftZPow_neg_one (b : ℕ) (ω : UnitAddCircle) (x : UnitAddTorus (Fin b)) :
    skewShiftZPow b ω (-1) x = (skewShiftHomeomorph b ω).symm x := by simp [skewShiftZPow]

/-- Group-action law $T_\omega^{m + n} x = T_\omega^m (T_\omega^n x)$ for $m, n \in \mathbb{Z}$. -/
theorem skewShiftZPow_add (b : ℕ) (ω : UnitAddCircle) (m n : ℤ) (x : UnitAddTorus (Fin b)) :
    skewShiftZPow b ω (m + n) x = skewShiftZPow b ω m (skewShiftZPow b ω n x) := by
  simp [skewShiftZPow, zpow_add, Equiv.Perm.mul_apply]

/-- Agreement of `UnitAddTorus.skewShiftZPow` with forward iteration on `ℕ`. -/
theorem skewShiftZPow_natCast (b : ℕ) (ω : UnitAddCircle) (n : ℕ) (x : UnitAddTorus (Fin b)) :
    skewShiftZPow b ω (n : ℤ) x = (skewShift b ω)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, skewShiftZPow_add, skewShiftZPow_one, ih, Function.iterate_succ',
      Function.comp_apply]

/-- `UnitAddTorus.skewShift b ω` preserves Haar measure `volume` on `UnitAddTorus (Fin b)`. -/
theorem measurePreserving_skewShift (b : ℕ) (ω : UnitAddCircle) :
    MeasurePreserving (skewShift b ω)
      (volume : Measure (UnitAddTorus (Fin b))) (volume : Measure (UnitAddTorus (Fin b))) := by
  let f : UnitAddTorus (Fin b) →+ UnitAddTorus (Fin b) :=
    { toFun := skewShift b 0
      map_zero' := by ext i; by_cases hi : i.val = 0 <;> simp [skewShift, hi]
      map_add' := fun x y ↦ by
        ext i; by_cases hi : i.val = 0
        · simp [skewShift, hi]
        · simp [skewShift, hi]; abel }
  have hmp_lin : MeasurePreserving f
      (volume : Measure (UnitAddTorus (Fin b))) (volume : Measure (UnitAddTorus (Fin b))) :=
    f.measurePreserving (continuous_skewShift b 0) (fun y ↦ ⟨skewShiftInv b 0 y,
      skewShift_skewShiftInv 0 y⟩) rfl
  rw [show skewShift b ω = (fun y ↦ y + fun i : Fin b ↦ if i.val = 0 then ω else 0) ∘ f by
    ext x i; by_cases hi : i.val = 0 <;> simp [f, skewShift, hi]]
  exact (measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin b))) _).comp hmp_lin

/-- Every integer iterate `UnitAddTorus.skewShiftZPow b ω n` preserves Haar measure `volume`. -/
theorem measurePreserving_skewShiftZPow (b : ℕ) (ω : UnitAddCircle) (n : ℤ) :
    MeasurePreserving (skewShiftZPow b ω n)
      (volume : Measure (UnitAddTorus (Fin b))) (volume : Measure (UnitAddTorus (Fin b))) := by
  have hmp_inv := (measurePreserving_skewShift b ω).symm
    (μa := (volume : Measure (UnitAddTorus (Fin b))))
    (μb := (volume : Measure (UnitAddTorus (Fin b)))) ((skewShiftHomeomorph b ω).toMeasurableEquiv)
  induction n using Int.induction_on with
  | zero => exact (by ext x; simp : skewShiftZPow b ω 0 = id) ▸ MeasurePreserving.id _
  | succ k ih =>
    exact (show skewShiftZPow b ω (k + 1) = skewShift b ω ∘ skewShiftZPow b ω k by
      ext x; rw [Function.comp_apply, add_comm, skewShiftZPow_add, skewShiftZPow_one]) ▸
      (measurePreserving_skewShift b ω).comp ih
  | pred k ih =>
    exact (show skewShiftZPow b ω (-(k : ℤ) - 1) =
        (skewShiftHomeomorph b ω).symm ∘ skewShiftZPow b ω (-k) by
      ext x; rw [Function.comp_apply, sub_eq_add_neg, add_comm, skewShiftZPow_add,
        skewShiftZPow_neg_one]) ▸ hmp_inv.comp ih

/-- Real binomial polynomial $\binom{X}{k} = \frac{1}{k!} \prod_{j=0}^{k-1} (X - j)$. -/
noncomputable def binomPoly (k : ℕ) : Polynomial ℝ :=
  (k.factorial : ℝ)⁻¹ • ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))

/-- Definitional formula for `UnitAddTorus.binomPoly`. -/
lemma binomPoly_def (k : ℕ) :
    binomPoly k =
      (k.factorial : ℝ)⁻¹ • ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ)) := rfl

/-- `binomPoly 0 = 1`. -/
@[simp, grind =]
lemma binomPoly_zero : binomPoly 0 = 1 := by simp [binomPoly]

private lemma natDegree_and_leadingCoeff_binomPoly (k : ℕ) :
    (binomPoly k).natDegree = k ∧ (binomPoly k).leadingCoeff = (k.factorial : ℝ)⁻¹ := by
  induction k with
  | zero => simp [binomPoly_zero]
  | succ k ih =>
    have hsucc : binomPoly (k + 1) =
        ((k + 1 : ℝ)⁻¹ • (X - C (k : ℝ))) * binomPoly k := by
      simp only [binomPoly, smul_eq_C_mul, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, mul_inv, map_mul]; ring
    have hk1 : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hfac_ne : (k.factorial : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hlin_lc :
        (((k + 1 : ℝ)⁻¹ • (X - C (k : ℝ))) : Polynomial ℝ).leadingCoeff = (k + 1 : ℝ)⁻¹ := by
      rw [smul_eq_C_mul, leadingCoeff_mul' (by
        rw [leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]; exact hk1),
        leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
    have hnz : (((k + 1 : ℝ)⁻¹ • (X - C (k : ℝ))) : Polynomial ℝ).leadingCoeff *
        (binomPoly k).leadingCoeff ≠ 0 := by rw [hlin_lc, ih.2]; exact mul_ne_zero hk1 hfac_ne
    rw [hsucc]; refine ⟨?_, ?_⟩
    · rw [natDegree_mul' hnz, smul_eq_C_mul, natDegree_C_mul hk1, natDegree_X_sub_C, ih.1]; ring
    · rw [leadingCoeff_mul' hnz, hlin_lc, ih.2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, mul_inv]

/-- The natural degree of `UnitAddTorus.binomPoly k` is `k`. -/
@[simp]
lemma natDegree_binomPoly (k : ℕ) : (binomPoly k).natDegree = k :=
  (natDegree_and_leadingCoeff_binomPoly k).1

/-- The leading coefficient of `UnitAddTorus.binomPoly k` is `(k! : ℝ)⁻¹`. -/
lemma leadingCoeff_binomPoly (k : ℕ) : (binomPoly k).leadingCoeff = (k.factorial : ℝ)⁻¹ :=
  (natDegree_and_leadingCoeff_binomPoly k).2

/-- The degree of `UnitAddTorus.binomPoly k` is `(k : WithBot ℕ)`. -/
lemma degree_binomPoly (k : ℕ) : (binomPoly k).degree = k := by
  have hne : binomPoly k ≠ 0 := fun h0 ↦ by
    have hlc := leadingCoeff_binomPoly k; rw [h0, leadingCoeff_zero] at hlc
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hlc.symm
  rw [degree_eq_natDegree hne, natDegree_binomPoly]

/-- Evaluation form of Pascal's identity for `UnitAddTorus.binomPoly` on all `t : ℝ`. -/
lemma eval_binomPoly_add_one (k : ℕ) (t : ℝ) :
    (binomPoly (k + 1)).eval (t + 1) = (binomPoly (k + 1)).eval t + (binomPoly k).eval t := by
  set P : ℝ := ∏ j ∈ Finset.range k, (t - (j : ℝ))
  have hprod : (∏ j ∈ Finset.range (k + 1), (t + 1 - (j : ℝ))) = (t + 1) * P := by
    rw [Finset.prod_range_succ']; simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
  simp only [binomPoly, smul_eq_C_mul, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [hprod, Finset.prod_range_succ, Nat.factorial_succ]
  change (((k + 1) * k.factorial : ℕ) : ℝ)⁻¹ * ((t + 1) * P) =
    (((k + 1) * k.factorial : ℕ) : ℝ)⁻¹ * (P * (t - (k : ℝ))) + (k.factorial : ℝ)⁻¹ * P
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; field_simp [hk_fac, show (k : ℝ) + 1 ≠ 0 by positivity]; ring

/-- Evaluation of `UnitAddTorus.binomPoly k` at `0` equals `1` for `k = 0` and `0` for `k > 0`. -/
@[simp, grind =]
lemma eval_binomPoly_zero (k : ℕ) : (binomPoly k).eval 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), binomPoly, smul_eq_C_mul, eval_mul,
      eval_prod, Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp),
      mul_zero]

/-- Integer-valued binomial coefficient $\binom{n}{k} \in \mathbb{Z}$ for $n \in \mathbb{Z}$,
$k \in \mathbb{N}$. -/
def intBinom (n : ℤ) (k : ℕ) : ℤ :=
  match n with
  | Int.ofNat m => (m.choose k : ℤ)
  | Int.negSucc m => (-1 : ℤ) ^ k * ((m + k).choose k : ℤ)

/-- Definitional formula for `UnitAddTorus.intBinom`. -/
lemma intBinom_def (n : ℤ) (k : ℕ) :
    intBinom n k = match n with
      | Int.ofNat m => (m.choose k : ℤ)
      | Int.negSucc m => (-1 : ℤ) ^ k * ((m + k).choose k : ℤ) := rfl

/-- `intBinom n 0 = 1` for every `n : ℤ`. -/
@[simp, grind =]
lemma intBinom_zero_right (n : ℤ) : intBinom n 0 = 1 := by cases n <;> simp [intBinom]

/-- `intBinom 0 k` equals `1` if `k = 0` and `0` otherwise. -/
@[simp, grind =]
lemma intBinom_zero_left (k : ℕ) : intBinom 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [intBinom, Nat.choose_zero_succ]

/-- For natural numbers `n : ℕ`, `intBinom (n : ℤ) k = (n.choose k : ℤ)`. -/
@[simp, grind =]
lemma intBinom_natCast (n k : ℕ) : intBinom (n : ℤ) k = (n.choose k : ℤ) := rfl

/-- Pascal's identity for `UnitAddTorus.intBinom` for all `n : ℤ` and `k : ℕ`. -/
lemma intBinom_succ_succ (n : ℤ) (k : ℕ) :
    intBinom (n + 1) (k + 1) = intBinom n (k + 1) + intBinom n k := by
  cases n with
  | ofNat m =>
    change ((m + 1).choose (k + 1) : ℤ) = (m.choose (k + 1) : ℤ) + (m.choose k : ℤ)
    have hch := Nat.choose_succ_succ m k
    exact_mod_cast (by linarith : (m + 1).choose (k + 1) = m.choose (k + 1) + m.choose k)
  | negSucc m =>
    cases m with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 from rfl, intBinom_zero_left,
        ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k))]
      simp only [intBinom, zero_add, Nat.choose_self, Nat.cast_one, mul_one, pow_succ',
        neg_one_mul]; ring
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]; simp only [intBinom, pow_succ',
        neg_one_mul]
      have hchZ : ((m + (k + 1)).choose (k + 1) : ℤ) + ((m + 1 + k).choose k : ℤ) =
          ((m + 1 + (k + 1)).choose (k + 1) : ℤ) := by
        exact_mod_cast (by
          rw [show m + 1 + (k + 1) = (m + k + 1) + 1 by omega,
            show m + (k + 1) = m + k + 1 by omega, show m + 1 + k = m + k + 1 by omega,
            add_comm, Nat.choose_succ_succ (m + k + 1) k])
      linear_combination -((-1 : ℤ) ^ k) * hchZ

/-- Exact agreement `(intBinom n k : ℝ) = (binomPoly k).eval (n : ℝ)` for all `n : ℤ`, `k : ℕ`. -/
theorem intCast_intBinom_eq_eval_binomPoly (n : ℤ) (k : ℕ) :
    (intBinom n k : ℝ) = (binomPoly k).eval (n : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ihk =>
    induction n using Int.induction_on with
    | zero => simp
    | succ m ihm =>
      rw [intBinom_succ_succ, Int.cast_add, Int.cast_add, Int.cast_one, eval_binomPoly_add_one,
        ihm, ihk m]
    | pred m ihm =>
      set z : ℤ := -(m : ℤ) - 1; have hz1 : z + 1 = -(m : ℤ) := sub_add_cancel _ _
      have h1R : (intBinom (-(m : ℤ)) (k + 1) : ℝ) =
          (intBinom z (k + 1) : ℝ) + (intBinom z k : ℝ) := by
        exact_mod_cast (hz1 ▸ intBinom_succ_succ z k)
      have h2 := eval_binomPoly_add_one k (z : ℝ)
      have hzR : (z : ℝ) + 1 = ((-(m : ℤ) : ℤ) : ℝ) := by rw [← Int.cast_one, ← Int.cast_add, hz1]
      rw [hzR, ← ihm, ← ihk z] at h2; linarith

/-- Growth bound `|intBinom n k| ≤ (|n| + k) ^ k` for all `n : ℤ` and `k : ℕ`. -/
theorem abs_intBinom_le (n : ℤ) (k : ℕ) : |intBinom n k| ≤ (|n| + k) ^ k := by
  have hchoose_le : ∀ a : ℕ, a.choose k ≤ a ^ k := fun a ↦
    ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose a k).symm).trans (Nat.descFactorial_le_pow a k)
  cases n with
  | ofNat m =>
    rw [show Int.ofNat m = (m : ℤ) from rfl, intBinom_natCast,
      abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (hchoose_le m).trans (Nat.pow_le_pow_left (Nat.le_add_right m k) k)
  | negSucc m =>
    simp only [intBinom, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Int.natCast_nonneg _)]
    rw [show |Int.negSucc m| = ((m + 1 : ℕ) : ℤ) by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by omega)]; push_cast; rfl]
    exact_mod_cast (hchoose_le (m + k)).trans
      (Nat.pow_le_pow_left (by omega : m + k ≤ m + 1 + k) k)

/-- Monotone relaxation `|intBinom n r| ≤ (|n| + b) ^ b` whenever `r ≤ b`. -/
theorem abs_intBinom_le_add_pow {b : ℕ} (n : ℤ) {r : ℕ} (hr : r ≤ b) :
    |intBinom n r| ≤ (|n| + b) ^ b := by
  refine (abs_intBinom_le n r).trans ?_
  have hn0 : 0 ≤ |n| := abs_nonneg n
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.cast_zero, add_zero, pow_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp
    · exact one_le_pow₀ (by omega : (1 : ℤ) ≤ |n| + b)
  · calc (|n| + (r : ℤ)) ^ r ≤ (|n| + (b : ℤ)) ^ r :=
          pow_le_pow_left₀ (by positivity) (by omega) r
      _ ≤ (|n| + (b : ℤ)) ^ b := pow_le_pow_right₀ (by omega) hr

/-- Coordinate polynomial vector describing the `n`-step orbit of `skewShift b ω` on `torusMk x`. -/
noncomputable def skewShiftPolyVec (b : ℕ) (ω : ℝ) (x : Fin b → ℝ) (i : Fin b) : Polynomial ℝ :=
  (∑ r ∈ Finset.range (i.val + 1), Polynomial.C (x ⟨i.val - r, by omega⟩) * binomPoly r) +
    Polynomial.C ω * binomPoly (i.val + 1)

/-- Definitional formula for `UnitAddTorus.skewShiftPolyVec`. -/
lemma skewShiftPolyVec_def (b : ℕ) (ω : ℝ) (x : Fin b → ℝ) (i : Fin b) :
    skewShiftPolyVec b ω x i =
      (∑ r ∈ Finset.range (i.val + 1), Polynomial.C (x ⟨i.val - r, by omega⟩) * binomPoly r) +
        Polynomial.C ω * binomPoly (i.val + 1) := rfl

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ r ∈ s, f r).eval t = ∑ r ∈ s, (f r).eval t := by rw [← coe_evalRingHom, map_sum]

private lemma skewShift_torusMk_eval_skewShiftPolyVec (b : ℕ) (ω : ℝ) (x : Fin b → ℝ) (t : ℝ) :
    skewShift b (ω : UnitAddCircle)
        (torusMk (fun i : Fin b ↦ (skewShiftPolyVec b ω x i).eval t)) =
      torusMk (fun i : Fin b ↦ (skewShiftPolyVec b ω x i).eval (t + 1)) := by
  ext ⟨_ | k, hk⟩
  · simp only [skewShift, ↓reduceIte, torusMk_apply]
    have h0 : (skewShiftPolyVec b ω x ⟨0, hk⟩).eval (t + 1) =
        (skewShiftPolyVec b ω x ⟨0, hk⟩).eval t + ω := by
      simp only [skewShiftPolyVec_def, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, binomPoly_zero, mul_one, eval_add, eval_C, eval_mul, eval_binomPoly_add_one,
        eval_one]; ring
    rw [h0]; rfl
  · rw [show skewShift b (ω : UnitAddCircle)
        (torusMk (fun i : Fin b ↦ (skewShiftPolyVec b ω x i).eval t)) ⟨k + 1, hk⟩ =
        torusMk (fun i : Fin b ↦ (skewShiftPolyVec b ω x i).eval t) ⟨k + 1, hk⟩ +
          torusMk (fun i : Fin b ↦ (skewShiftPolyVec b ω x i).eval t) ⟨k, by omega⟩ by
      simp [skewShift], torusMk_apply, torusMk_apply, torusMk_apply]
    have hs : (skewShiftPolyVec b ω x ⟨k + 1, hk⟩).eval (t + 1) =
        (skewShiftPolyVec b ω x ⟨k + 1, hk⟩).eval t +
          (skewShiftPolyVec b ω x ⟨k, by omega⟩).eval t := by
      simp only [skewShiftPolyVec_def, eval_add, eval_finset_sum_poly, eval_mul, eval_C]
      have hshift : ∀ f : ℕ → ℝ,
          (∑ r ∈ Finset.range (k + 2), x ⟨k + 1 - r, by omega⟩ * f r) =
            x ⟨k + 1, hk⟩ * f 0 + ∑ r ∈ Finset.range (k + 1), x ⟨k - r, by omega⟩ * f (r + 1) :=
        fun f ↦ by
          rw [Finset.sum_range_succ', add_comm]
          refine congrArg₂ (· + ·) (by congr 2) (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [show (⟨k + 1 - (r + 1), by omega⟩ : Fin b) = ⟨k - r, by omega⟩ from
            Fin.ext (Nat.succ_sub_succ_eq_sub k r)]
      rw [hshift (fun r ↦ (binomPoly r).eval (t + 1)), hshift (fun r ↦ (binomPoly r).eval t)]
      simp only [binomPoly_zero, eval_one, mul_one, eval_binomPoly_add_one, mul_add,
        Finset.sum_add_distrib]; ring
    rw [hs]; rfl

/-- **Exact binomial polynomial orbit formula for all `n : ℤ`**. -/
theorem skewShiftZPow_torusMk (b : ℕ) (ω : ℝ) (x : Fin b → ℝ) (n : ℤ) :
    skewShiftZPow b (ω : UnitAddCircle) n (torusMk x) =
      torusMk (fun i : Fin b ↦ (skewShiftPolyVec b ω x i).eval (n : ℝ)) := by
  induction n using Int.induction_on with
  | zero =>
    have h0 : ∀ i : Fin b, (skewShiftPolyVec b ω x i).eval 0 = x i := fun i ↦ by
      rw [skewShiftPolyVec_def, eval_add, eval_finset_sum_poly, eval_mul, eval_C,
        eval_binomPoly_zero, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero i.val)), mul_zero,
        add_zero, Finset.sum_eq_single 0 (fun r _ hr0 ↦ by simp [hr0]) (by simp)]; simp
    simp only [skewShiftZPow_zero, Int.cast_zero, h0]
  | succ k ih =>
    rw [add_comm, skewShiftZPow_add, skewShiftZPow_one, ih, Int.cast_add, Int.cast_one, add_comm,
      skewShift_torusMk_eval_skewShiftPolyVec]
  | pred k ih =>
    apply (skewShiftHomeomorph b (ω : UnitAddCircle)).injective
    have hstep := skewShift_torusMk_eval_skewShiftPolyVec b ω x ((-(k : ℤ) - 1 : ℤ) : ℝ)
    rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring] at hstep
    rw [skewShiftHomeomorph_apply, ← skewShiftZPow_one, ← skewShiftZPow_add,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih]; exact hstep.symm

private lemma natDegree_sum_skewShiftPolyVec_lt (b : ℕ) (x : Fin b → ℝ) (i : Fin b) :
    (∑ r ∈ Finset.range (i.val +
        1), Polynomial.C (x ⟨i.val - r, by omega⟩) * binomPoly r).natDegree <
      i.val + 1 := by
  refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  exact ⟨Nat.succ_pos i.val, fun r hr ↦
    (natDegree_C_mul_le _ _).trans_lt (by simpa [natDegree_binomPoly] using Finset.mem_range.mp hr)⟩

/-- Whenever `ω ≠ 0`, `skewShiftPolyVec b ω x i` has exact `natDegree = i.1 + 1`. -/
theorem natDegree_skewShiftPolyVec {b : ℕ} {ω : ℝ} (hω : ω ≠ 0) (x : Fin b → ℝ) (i : Fin b) :
    (skewShiftPolyVec b ω x i).natDegree = i.val + 1 := by
  rw [skewShiftPolyVec_def]
  have hdeg_lead : (Polynomial.C ω * binomPoly (i.val + 1)).natDegree = i.val + 1 := by
    rw [natDegree_C_mul hω, natDegree_binomPoly]
  rw [natDegree_add_eq_right_of_natDegree_lt
    ((natDegree_sum_skewShiftPolyVec_lt b x i).trans_eq hdeg_lead.symm), hdeg_lead]

/-- Whenever `ω ≠ 0`, `skewShiftPolyVec b ω x i` has exact `degree = (i.1 + 1 : ℕ)`. -/
theorem degree_skewShiftPolyVec {b : ℕ} {ω : ℝ} (hω : ω ≠ 0) (x : Fin b → ℝ) (i : Fin b) :
    (skewShiftPolyVec b ω x i).degree = (i.val + 1 : ℕ) := by
  have hne : skewShiftPolyVec b ω x i ≠ 0 := fun h0 ↦ by
    have hdeg := natDegree_skewShiftPolyVec hω x i; rw [h0, natDegree_zero] at hdeg; omega
  rw [degree_eq_natDegree hne, natDegree_skewShiftPolyVec hω x i]

/-- Whenever `ω ≠ 0`, `skewShiftPolyVec b ω x i` has leading coefficient `ω / (i.1 + 1)!`. -/
theorem leadingCoeff_skewShiftPolyVec {b : ℕ} {ω : ℝ} (hω : ω ≠ 0) (x : Fin b → ℝ) (i : Fin b) :
    (skewShiftPolyVec b ω x i).leadingCoeff = ω / ((i.val + 1).factorial : ℝ) := by
  rw [skewShiftPolyVec_def]
  have hdeg_lt : (∑ r ∈ Finset.range (i.val + 1),
      Polynomial.C (x ⟨i.val - r, by omega⟩) * binomPoly r).degree <
      (Polynomial.C ω * binomPoly (i.val + 1)).degree := by
    rw [degree_C_mul hω, degree_binomPoly]
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_sum_skewShiftPolyVec_lt b x i))
  have hnz : (Polynomial.C ω).leadingCoeff * (binomPoly (i.val + 1)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, leadingCoeff_binomPoly]
    exact mul_ne_zero hω (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  rw [leadingCoeff_add_of_degree_lt hdeg_lt, leadingCoeff_mul' hnz, leadingCoeff_C,
    leadingCoeff_binomPoly, div_eq_mul_inv]

/-- **Affine-in-`x` integer-binomial evaluation formula** for `skewShiftPolyVec b ω x i`. -/
theorem eval_skewShiftPolyVec_intCast (b : ℕ) (ω : ℝ) (x : Fin b → ℝ) (i : Fin b) (n : ℤ) :
    (skewShiftPolyVec b ω x i).eval (n : ℝ) =
      (∑ r ∈ Finset.range (i.val + 1), (intBinom n r : ℝ) * x ⟨i.val - r, by omega⟩) +
        ω * (intBinom n (i.val + 1) : ℝ) := by
  rw [skewShiftPolyVec_def, eval_add, eval_finset_sum_poly, eval_mul, eval_C,
    intCast_intBinom_eq_eval_binomPoly]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ by
    rw [eval_mul, eval_C, intCast_intBinom_eq_eval_binomPoly, mul_comm]) rfl

end UnitAddTorus
