module

public import PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Gelfand–Graev–Retakh Complex Gamma Function and Gaussian Regularization

This module develops the meromorphic Gelfand–Graev–Retakh complex-field Gamma function
$\Gamma^{\mathbb{C}}(\mathbf{a})$ on `Complex.FieldExponent` and its Gaussian-regularized
integral representation:

1. **Complex-field Gamma function (`Complex.gammaC`)**: defined across all four integer quadrants
   so that removable $\infty/\infty$ singularities in Quadrants II and IV evaluate to their exact
   meromorphic limit, together with quadrant switching (`gammaC_eq_fst_div`, `gammaC_eq_snd_div`),
   reflection in sine form (`gammaC_eq_sin_reflection`), diagonal specialization
   (`gammaC_ofComplex`), conjugation symmetry (`gammaC_conj`), nonvanishing on the open strip
   $0 < \lfloor \mathbf{a} \rfloor < 1$ (`gammaC_ne_zero_of_floor_mem_Ioo`), positivity on $(0, 1)$
   (`gammaC_ofComplex_real_pos`), shift and reflection identities (`gammaC_add_unit`,
   `gammaC_mul_gammaC_unit_sub`), and holomorphicity in complex shifts
   (`analyticAt_gammaC_ofComplex_add`).
2. **Gaussian-regularized complex Gamma integral (`Complex.gaussianGammaC`)**: integrability of
   the Gaussian-damped integrand (`integrable_gaussianGammaCIntegrand`), the exact
   polynomial-Gaussian evaluation on $\mathbb{C}$ (`integral_pow_mul_exp_neg_mul_norm_sq_add_re`),
   the Schwinger parameter representation on $0 < \lfloor \mathbf{a} \rfloor < 1$, uniform
   boundedness in $\delta > 0$ (`exists_bound_gaussianGammaC`), and convergence
   $\lim_{\delta \to 0^+} \mathrm{gaussianGammaC}(\delta, \mathbf{a}) =
   \Gamma^{\mathbb{C}}(\mathbf{a})$ (`tendsto_gaussianGammaC_zero`).
3. **Concrete non-vacuity and odd-spin reflection witnesses**: exact evaluation at
   $\mathbf{1}/\mathbf{2}$ (`gammaC_half_eq_one`) and $(5/4 \mid 1/4)$
   (`gammaC_five_fourths_one_fourth`), together with explicit verification that negating the
   exponent of $i$ in the sine reflection formula flips the sign at odd spin
   (`gammaC_five_fourths_one_fourth_ne_neg_sin`).

## Main declarations

- `Complex.gammaC`, `Complex.gammaC_def`, `Complex.gammaC_eq_fst_div`,
  `Complex.gammaC_eq_snd_div`, `Complex.gammaC_eq_sin_reflection`, `Complex.gammaC_ofComplex`,
  `Complex.gammaC_conj`, `Complex.gammaC_ne_zero_of_floor_mem_Ioo`,
  `Complex.gammaC_ofComplex_real_pos`, `Complex.gammaC_add_unit`,
  `Complex.gammaC_mul_gammaC_unit_sub`, `Complex.analyticAt_gammaC_ofComplex_add`:
  Gelfand–Graev–Retakh complex Gamma function and its functional/analytic API.
- `Complex.gaussianGammaCIntegrand`, `Complex.gaussianGammaC`,
  `Complex.integrable_gaussianGammaCIntegrand`,
  `Complex.integral_pow_mul_exp_neg_mul_norm_sq_add_re`,
  `Complex.gaussianGammaC_eq_schwinger_of_diff_nonneg`,
  `Complex.gaussianGammaC_eq_schwinger_of_diff_neg`,
  `Complex.exists_bound_gaussianGammaC`, `Complex.tendsto_gaussianGammaC_zero`:
  Gaussian-regularized integral, Schwinger representation, uniform bound, and limit theorem.
- `Complex.gammaC_half_eq_one`, `Complex.gammaC_five_fourths_one_fourth`,
  `Complex.gammaC_five_fourths_one_fourth_ne_neg_sin`:
  non-vacuity evaluations and odd-spin reflection sign witness.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Complex-field Gamma function `gammaC` -/

/-- The meromorphic Gelfand–Graev–Retakh complex-field Gamma function on `FieldExponent`,
defined so that removable `∞ / ∞` singularities in Quadrant II (`α.fst ∈ -ℕ`, `1 - α.snd ∈ -ℕ`)
evaluate via the conjugate branch `I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst))`. -/
noncomputable def gammaC (α : FieldExponent) : ℂ :=
  @ite ℂ ((∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ)))
    (Classical.propDecidable _)
    (I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)))
    (I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd)))

/-- Unfolding identity for `Complex.gammaC`. -/
theorem gammaC_def (α : FieldExponent) :
    gammaC α =
      @ite ℂ ((∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ)))
        (Classical.propDecidable _)
        (I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)))
        (I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd))) :=
  rfl

private lemma gammaC_eq_pos {α : FieldExponent}
    (h : (∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ))) :
    gammaC α = I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)) := by
  rw [gammaC_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hc ↦ False.elim (hc h)

/-- Evaluation of `gammaC` via `α.fst` away from Quadrant II integer points. -/
theorem gammaC_eq_fst_div {α : FieldExponent}
    (h : ¬ ((∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ)))) :
    gammaC α = I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd)) := by
  rw [gammaC_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hc ↦ False.elim (h hc)

/-- Evaluation of `gammaC` via `α.fst` when `0 ≤ α.diff`. -/
theorem gammaC_eq_fst_div_of_diff_nonneg {α : FieldExponent} (h : 0 ≤ α.diff) :
    gammaC α = I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd)) := by
  refine gammaC_eq_fst_div ?_
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hdiff : (α.diff : ℂ) = -((m + n + 1 : ℕ) : ℂ) := by
    rw [← FieldExponent.fst_sub_snd, hm, show α.snd = (n : ℂ) + 1 by linear_combination -hn]
    push_cast; ring
  have hdiff_int : α.diff = -((m + n + 1 : ℕ) : ℤ) := Int.cast_injective (by simpa using hdiff)
  omega

/-- Evaluation of `gammaC` via `α.fst` when `α.fst` is not a nonpositive integer. -/
theorem gammaC_eq_fst_div_of_fst_ne_neg_nat {α : FieldExponent}
    (h : ∀ m : ℕ, α.fst ≠ -(m : ℂ)) :
    gammaC α = I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd)) :=
  gammaC_eq_fst_div (fun ⟨⟨m, hm⟩, _⟩ ↦ h m hm)

/-- Evaluation of `gammaC` via `α.fst` when `1 - α.snd` is not a nonpositive integer. -/
theorem gammaC_eq_fst_div_of_one_sub_snd_ne_neg_nat {α : FieldExponent}
    (h : ∀ n : ℕ, 1 - α.snd ≠ -(n : ℂ)) :
    gammaC α = I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd)) :=
  gammaC_eq_fst_div (fun ⟨_, ⟨n, hn⟩⟩ ↦ h n hn)

private lemma sin_add_int_mul_pi_complex (z : ℂ) (k : ℤ) :
    sin (z + (k : ℂ) * π) = (-1 : ℂ) ^ k * sin z := by
  rw [sin_antiperiodic.add_int_mul_eq (x := z) k]
  congr 1
  exact_mod_cast Int.cast_negOnePow ℂ k

private lemma I_zpow_neg (k : ℤ) : I ^ (-k) = (-1 : ℂ) ^ k * I ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_I, neg_eq_neg_one_mul, mul_zpow]

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma exists_neg_nat_or_one_sub_neg_nat_of_int {z : ℂ} {k : ℤ} (hz : z = k) :
    (∃ m : ℕ, z = -(m : ℂ)) ∨ (∃ n : ℕ, 1 - z = -(n : ℂ)) := by
  rcases le_or_gt k 0 with hk | hk
  · refine Or.inl ⟨(-k).toNat, ?_⟩
    have hcast : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (neg_nonneg.mpr hk)
    rw [hz]; exact_mod_cast (by omega : k = -((-k).toNat : ℤ))
  · refine Or.inr ⟨(k - 1).toNat, ?_⟩
    have hcast : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    rw [hz]; exact_mod_cast (by omega : (1 : ℤ) - k = -((k - 1).toNat : ℤ))

/-- Evaluation of `gammaC` via `α.snd` away from Quadrant IV integer points. -/
theorem gammaC_eq_snd_div {α : FieldExponent}
    (h : ¬ ((∃ m : ℕ, α.snd = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.fst = -(n : ℂ)))) :
    gammaC α = I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)) := by
  classical
  by_cases hif : (∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ))
  · exact gammaC_eq_pos hif
  rw [gammaC_eq_fst_div hif]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hsin : sin ((π : ℂ) * α.snd) = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsin
    have hsnd_int : α.snd = (k : ℂ) := mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
    have hfst_int : α.fst = ((k + α.diff : ℤ) : ℂ) := by
      rw [FieldExponent.fst_eq_snd_add_diff, hsnd_int]; push_cast; ring
    rcases exists_neg_nat_or_one_sub_neg_nat_of_int hfst_int with ⟨m, hm⟩ | ⟨n, hn⟩
    · rcases exists_neg_nat_or_one_sub_neg_nat_of_int hsnd_int with ⟨m', hm'⟩ | hns
      · rw [hm, hm', Gamma_neg_nat_eq_zero, Gamma_neg_nat_eq_zero, zero_div, zero_div, mul_zero,
          mul_zero]
      · exact False.elim (hif ⟨⟨m, hm⟩, hns⟩)
    · rcases exists_neg_nat_or_one_sub_neg_nat_of_int hsnd_int with hms | ⟨n', hn'⟩
      · exact False.elim (h ⟨hms, ⟨n, hn⟩⟩)
      · rw [hn, hn', Gamma_neg_nat_eq_zero, Gamma_neg_nat_eq_zero, div_zero, div_zero, mul_zero,
          mul_zero]
  · have hsin_fst : sin ((π : ℂ) * α.fst) = (-1 : ℂ) ^ α.diff * sin ((π : ℂ) * α.snd) := by
      rw [show (π : ℂ) * α.fst = (π : ℂ) * α.snd + (α.diff : ℂ) * π by
        rw [FieldExponent.fst_eq_snd_add_diff]; ring, sin_add_int_mul_pi_complex]
    have hsin_fst_ne : sin ((π : ℂ) * α.fst) ≠ 0 := by
      rw [hsin_fst]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hsin
    have hrefl_fst := Gamma_mul_Gamma_one_sub α.fst
    have hrefl_snd := Gamma_mul_Gamma_one_sub α.snd
    have hG1fst : Gamma (1 - α.fst) ≠ 0 :=
      (mul_ne_zero_iff.mp (hrefl_fst ▸ div_ne_zero hpi hsin_fst_ne)).2
    have hG1snd : Gamma (1 - α.snd) ≠ 0 :=
      (mul_ne_zero_iff.mp (hrefl_snd ▸ div_ne_zero hpi hsin)).2
    have hratio : Gamma α.fst / Gamma (1 - α.snd) =
        (-1 : ℂ) ^ α.diff * (Gamma α.snd / Gamma (1 - α.fst)) := by
      rw [← mul_div_assoc, div_eq_div_iff hG1snd hG1fst, hrefl_fst, hsin_fst, div_mul_eq_div_div,
        div_right_comm, div_eq_inv_mul ((π : ℂ) / _), ← zpow_neg, neg_one_zpow_neg, ← hrefl_snd]
      ring
    rw [hratio, I_zpow_neg]; ring

/-- Evaluation of `gammaC` via `α.snd` when `α.diff ≤ 0`. -/
theorem gammaC_eq_snd_div_of_diff_nonpos {α : FieldExponent} (h : α.diff ≤ 0) :
    gammaC α = I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)) := by
  refine gammaC_eq_snd_div ?_
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hdiff : (α.diff : ℂ) = ((m + n + 1 : ℕ) : ℂ) := by
    rw [← FieldExponent.fst_sub_snd, hm, show α.fst = (n : ℂ) + 1 by linear_combination -hn]
    push_cast; ring
  have hdiff_int : α.diff = ((m + n + 1 : ℕ) : ℤ) := Int.cast_injective (by simpa using hdiff)
  omega

/-- Evaluation of `gammaC` via `α.snd` when `α.snd` is not a nonpositive integer. -/
theorem gammaC_eq_snd_div_of_snd_ne_neg_nat {α : FieldExponent}
    (h : ∀ m : ℕ, α.snd ≠ -(m : ℂ)) :
    gammaC α = I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)) :=
  gammaC_eq_snd_div (fun ⟨⟨m, hm⟩, _⟩ ↦ h m hm)

/-- Evaluation of `gammaC` via `α.snd` when `1 - α.fst` is not a nonpositive integer. -/
theorem gammaC_eq_snd_div_of_one_sub_fst_ne_neg_nat {α : FieldExponent}
    (h : ∀ n : ℕ, 1 - α.fst ≠ -(n : ℂ)) :
    gammaC α = I ^ (-α.diff) * (Gamma α.snd / Gamma (1 - α.fst)) :=
  gammaC_eq_snd_div (fun ⟨_, ⟨n, hn⟩⟩ ↦ h n hn)

/-- Reflection-sine representation of `gammaC` away from nonpositive integer poles of `α.fst`
and `α.snd` (note the exact exponent `I ^ α.diff`). -/
theorem gammaC_eq_sin_reflection {α : FieldExponent}
    (hfst : ∀ m : ℕ, α.fst ≠ -(m : ℂ)) (hsnd : ∀ n : ℕ, α.snd ≠ -(n : ℂ)) :
    gammaC α =
      I ^ α.diff / (π : ℂ) * Gamma α.fst * Gamma α.snd * sin ((π : ℂ) * α.snd) := by
  rw [gammaC_eq_fst_div_of_fst_ne_neg_nat hfst]
  have hrefl := Gamma_mul_Gamma_one_sub α.snd
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hG : Gamma (1 - α.snd) = 0
  · rw [hG, mul_zero, eq_comm, div_eq_zero_iff] at hrefl
    rw [hG, div_zero, mul_zero, hrefl.resolve_left hpi, mul_zero]
  · have hsin_ne : sin ((π : ℂ) * α.snd) ≠ 0 := fun hsin ↦ by
      rw [hsin, div_zero, mul_eq_zero] at hrefl
      exact hrefl.elim (Gamma_ne_zero hsnd) hG
    have hmul : Gamma (1 - α.snd) * (Gamma α.snd * sin ((π : ℂ) * α.snd)) = (π : ℂ) := by
      calc
        Gamma (1 - α.snd) * (Gamma α.snd * sin ((π : ℂ) * α.snd))
            = (Gamma α.snd * Gamma (1 - α.snd)) * sin ((π : ℂ) * α.snd) := by ring
        _ = (π : ℂ) := by rw [hrefl, div_mul_cancel₀ _ hsin_ne]
    have hinv : (Gamma (1 - α.snd))⁻¹ = Gamma α.snd * sin ((π : ℂ) * α.snd) / (π : ℂ) := by
      rw [eq_div_iff hpi]
      nth_rw 1 [← hmul]
      rw [← mul_assoc, inv_mul_cancel₀ hG, one_mul]
    rw [div_eq_mul_inv (Gamma α.fst), hinv]; ring

/-- Evaluation of `gammaC` on diagonal complex exponents `FieldExponent.ofComplex s`. -/
@[simp]
theorem gammaC_ofComplex (s : ℂ) :
    gammaC (FieldExponent.ofComplex s) = Gamma s / Gamma (1 - s) := by
  rw [gammaC_eq_fst_div_of_diff_nonneg (by simp)]
  simp

/-- Conjugation symmetry `gammaC α.conj = gammaC α`. -/
@[simp, grind =]
theorem gammaC_conj (α : FieldExponent) : gammaC α.conj = gammaC α := by
  classical
  by_cases hif : (∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ))
  · have hnot : ¬ ((∃ m : ℕ, α.conj.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.conj.snd = -(n : ℂ))) := by
      rintro ⟨⟨m, hm⟩, _⟩
      obtain ⟨_, ⟨n, hn⟩⟩ := hif
      rw [FieldExponent.conj_fst] at hm
      have h1 : (1 - α.snd) + α.snd = 1 := by ring
      rw [hn, hm] at h1
      have hre := congrArg Complex.re h1
      simp only [add_re, neg_re, natCast_re, one_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rw [gammaC_eq_pos hif, gammaC_eq_fst_div hnot]
    simp only [FieldExponent.conj_diff, FieldExponent.conj_fst, FieldExponent.conj_snd]
  · rw [gammaC_eq_fst_div hif]
    have hnot : ¬ ((∃ m : ℕ, α.conj.snd = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.conj.fst = -(n : ℂ))) := by
      simpa only [FieldExponent.conj_snd, FieldExponent.conj_fst] using hif
    rw [gammaC_eq_snd_div hnot]
    simp only [FieldExponent.conj_diff, neg_neg, FieldExponent.conj_snd, FieldExponent.conj_fst]

private lemma fst_re_eq_floor_add_half_diff (α : FieldExponent) :
    α.fst.re = α.floor + (α.diff : ℝ) / 2 := by rw [FieldExponent.floor_eq_fst_sub]; ring

private lemma snd_re_eq_floor_sub_half_diff (α : FieldExponent) :
    α.snd.re = α.floor - (α.diff : ℝ) / 2 := by
  rw [FieldExponent.floor_def, FieldExponent.snd_def, sub_re, intCast_re]; ring

/-- Nonvanishing of `gammaC α` on the open critical strip `0 < α.floor < 1`. -/
theorem gammaC_ne_zero_of_floor_mem_Ioo {α : FieldExponent} (h0 : 0 < α.floor) (h1 : α.floor < 1) :
    gammaC α ≠ 0 := by
  by_cases hd : 0 ≤ α.diff
  · rw [gammaC_eq_fst_div_of_diff_nonneg hd]
    have hd_real : (0 : ℝ) ≤ α.diff := by exact_mod_cast hd
    exact mul_ne_zero (zpow_ne_zero _ I_ne_zero) (div_ne_zero
      (Gamma_ne_zero_of_re_pos (by rw [fst_re_eq_floor_add_half_diff]; linarith))
      (Gamma_ne_zero_of_re_pos (by rw [sub_re, one_re, snd_re_eq_floor_sub_half_diff]; linarith)))
  · have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
    have hdc_real : (0 : ℝ) ≤ α.conj.diff := by exact_mod_cast hdc
    rw [← gammaC_conj, gammaC_eq_fst_div_of_diff_nonneg hdc]
    exact mul_ne_zero (zpow_ne_zero _ I_ne_zero) (div_ne_zero
      (Gamma_ne_zero_of_re_pos (by
        rw [fst_re_eq_floor_add_half_diff, FieldExponent.floor_conj]; linarith))
      (Gamma_ne_zero_of_re_pos (by
        rw [sub_re, one_re, snd_re_eq_floor_sub_half_diff, FieldExponent.floor_conj]; linarith)))

/-- On the open interval `(0, 1)`, `gammaC (FieldExponent.ofComplex r)` is real and positive. -/
theorem gammaC_ofComplex_real_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (gammaC (FieldExponent.ofComplex (r : ℂ))).re ∧
      (gammaC (FieldExponent.ofComplex (r : ℂ))).im = 0 := by
  have heq : gammaC (FieldExponent.ofComplex (r : ℂ)) =
      ((Real.Gamma r / Real.Gamma (1 - r) : ℝ) : ℂ) := by
    rw [gammaC_ofComplex, ← ofReal_one, ← ofReal_sub, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ofReal_div]
  rw [heq, ofReal_re, ofReal_im]
  exact ⟨div_pos (Real.Gamma_pos_of_pos hr0) (Real.Gamma_pos_of_pos (sub_pos.mpr hr1)), rfl⟩

private lemma gammaC_add_unit_of_diff_nonneg {α : FieldExponent} (hd : 0 ≤ α.diff)
    (h1 : α.fst ≠ 0 ∨ ∀ n : ℕ, α.snd ≠ -((n + 1 : ℕ) : ℂ)) :
    gammaC (α + FieldExponent.unit) = -α.fst * α.snd * gammaC α := by
  have hd_add : 0 ≤ (α + FieldExponent.unit).diff := by simpa using hd
  rw [gammaC_eq_fst_div_of_diff_nonneg hd_add, gammaC_eq_fst_div_of_diff_nonneg hd]
  simp only [FieldExponent.add_diff, FieldExponent.unit_diff, add_zero, FieldExponent.add_fst,
    FieldExponent.unit_fst, FieldExponent.add_snd, FieldExponent.unit_snd]
  by_cases hsnd0 : α.snd = 0
  · rw [hsnd0, zero_add, sub_self, Gamma_zero, div_zero, mul_zero, mul_zero, zero_mul]
  · by_cases hfst0 : α.fst = 0
    · have hsnd_int : α.snd = -(α.diff : ℂ) := by rw [FieldExponent.snd_def, hfst0, zero_sub]
      have hd_pos : 1 ≤ α.diff := by
        by_contra hd0
        exact hsnd0 (by rw [show α.diff = 0 by omega, Int.cast_zero, neg_zero] at hsnd_int
                        exact hsnd_int)
      exfalso
      refine (h1.resolve_left (not_not.mpr hfst0)) (α.diff - 1).toNat ?_
      have hcast : ((α.diff - 1).toNat : ℤ) = α.diff - 1 := Int.toNat_of_nonneg (by omega)
      rw [hsnd_int]; exact_mod_cast (by omega : -α.diff = -(((α.diff - 1).toNat + 1 : ℕ) : ℤ))
    · have hG_fst : Gamma (α.fst + 1) = α.fst * Gamma α.fst := Gamma_add_one α.fst hfst0
      have hG_snd : Gamma (1 - α.snd) = -α.snd * Gamma (-α.snd) := by
        rw [show 1 - α.snd = -α.snd + 1 by ring, Gamma_add_one (-α.snd) (neg_ne_zero.mpr hsnd0)]
      rw [show 1 - (α.snd + 1) = -α.snd by ring, hG_fst, hG_snd]
      by_cases hG0 : Gamma (-α.snd) = 0
      · rw [hG0, mul_zero, div_zero, div_zero, mul_zero, mul_zero]
      · field_simp [hG0, hsnd0]

private lemma gammaC_add_unit_aux {α : FieldExponent}
    (h1 : α.fst ≠ 0 ∨ ∀ n : ℕ, α.snd ≠ -((n + 1 : ℕ) : ℂ))
    (h2 : α.snd ≠ 0 ∨ ∀ m : ℕ, α.fst ≠ -((m + 1 : ℕ) : ℂ)) :
    gammaC (α + FieldExponent.unit) = -α.fst * α.snd * gammaC α := by
  by_cases hd : 0 ≤ α.diff
  · exact gammaC_add_unit_of_diff_nonneg hd h1
  · have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
    have h := gammaC_add_unit_of_diff_nonneg hdc
      (by simpa only [FieldExponent.conj_fst, FieldExponent.conj_snd] using h2)
    rw [← FieldExponent.conj_unit, ← FieldExponent.conj_add, gammaC_conj, gammaC_conj,
      FieldExponent.conj_fst, FieldExponent.conj_snd] at h
    linear_combination h

/-- Shift identity `gammaC (α + FieldExponent.unit) = -α.fst * α.snd * gammaC α` when both
`α.fst` and `α.snd` are nonzero. -/
theorem gammaC_add_unit {α : FieldExponent} (hfst : α.fst ≠ 0) (hsnd : α.snd ≠ 0) :
    gammaC (α + FieldExponent.unit) = -α.fst * α.snd * gammaC α :=
  gammaC_add_unit_aux (Or.inl hfst) (Or.inl hsnd)

/-- Shift identity `gammaC (α + FieldExponent.unit) = -α.fst * α.snd * gammaC α` whenever
`0 ≤ α.floor`. -/
theorem gammaC_add_unit_of_floor_nonneg {α : FieldExponent} (hα : 0 ≤ α.floor) :
    gammaC (α + FieldExponent.unit) = -α.fst * α.snd * gammaC α := by
  refine gammaC_add_unit_aux ?_ ?_
  · by_cases hfst : α.fst = 0
    · right; intro n hn
      have hfl : α.floor = -((n + 1 : ℕ) : ℝ) / 2 := by
        rw [FieldExponent.floor_def, hfst, zero_re, zero_add, hn, neg_re, natCast_re]
      linarith [(Nat.cast_pos (α := ℝ)).mpr (Nat.succ_pos n)]
    · exact Or.inl hfst
  · by_cases hsnd : α.snd = 0
    · right; intro m hm
      have hfl : α.floor = -((m + 1 : ℕ) : ℝ) / 2 := by
        rw [FieldExponent.floor_def, hsnd, zero_re, add_zero, hm, neg_re, natCast_re]
      linarith [(Nat.cast_pos (α := ℝ)).mpr (Nat.succ_pos m)]
    · exact Or.inl hsnd

private lemma gammaC_mul_gammaC_unit_sub_of_diff_nonneg {α : FieldExponent} (hd : 0 ≤ α.diff)
    (hQI : ¬ ((∃ m : ℕ, 1 - α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ))))
    (hQIII : ¬ ((∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, α.snd = -(n : ℂ)))) :
    gammaC α * gammaC (FieldExponent.unit - α) = (-1 : ℂ) ^ α.diff := by
  let k : ℕ := α.diff.toNat
  have hcast : (k : ℤ) = α.diff := Int.toNat_of_nonneg hd
  have hd_sub : (FieldExponent.unit - α).diff ≤ 0 := by
    simp only [FieldExponent.sub_diff, FieldExponent.unit_diff, zero_sub]; omega
  rw [gammaC_eq_fst_div_of_diff_nonneg hd, gammaC_eq_snd_div_of_diff_nonpos hd_sub]
  simp only [FieldExponent.sub_diff, FieldExponent.unit_diff, zero_sub, neg_neg,
    FieldExponent.sub_snd, FieldExponent.unit_snd, FieldExponent.sub_fst, FieldExponent.unit_fst,
    sub_sub_cancel]
  have hGfst_ne : Gamma α.fst ≠ 0 := by
    rw [ne_eq, Gamma_eq_zero_iff]
    rintro ⟨m, hm⟩
    refine hQIII ⟨⟨m, hm⟩, ⟨m + k, ?_⟩⟩
    rw [FieldExponent.snd_def, hm, ← hcast]; push_cast; ring
  have hG1snd_ne : Gamma (1 - α.snd) ≠ 0 := by
    rw [ne_eq, Gamma_eq_zero_iff]
    rintro ⟨n, hn⟩
    refine hQI ⟨⟨n + k, ?_⟩, ⟨n, hn⟩⟩
    rw [FieldExponent.fst_eq_snd_add_diff, ← hcast]
    calc
      1 - (α.snd + (k : ℂ)) = (1 - α.snd) - (k : ℂ) := by ring
      _ = -((n + k : ℕ) : ℂ) := by rw [hn]; push_cast; ring
  calc
    I ^ α.diff * (Gamma α.fst / Gamma (1 - α.snd)) *
        (I ^ α.diff * (Gamma (1 - α.snd) / Gamma α.fst))
        = (I ^ α.diff * I ^ α.diff) *
            ((Gamma α.fst / Gamma (1 - α.snd)) * (Gamma (1 - α.snd) / Gamma α.fst)) := by ring
    _ = (I ^ (2 : ℤ)) ^ α.diff * 1 := by
      rw [div_mul_div_cancel₀ hG1snd_ne, div_self hGfst_ne, ← zpow_add₀ I_ne_zero, ← two_mul,
        ← zpow_mul, mul_comm, zpow_mul]
    _ = (-1 : ℂ) ^ α.diff := by
      rw [show I ^ (2 : ℤ) = (-1 : ℂ) by norm_num [zpow_two], mul_one]

/-- Reflection identity `gammaC α * gammaC (FieldExponent.unit - α) = (-1 : ℂ) ^ α.diff` away
from Quadrant I (`1 - α.fst, 1 - α.snd ∈ -ℕ`) and Quadrant III (`α.fst, α.snd ∈ -ℕ`) integer
points. -/
theorem gammaC_mul_gammaC_unit_sub {α : FieldExponent}
    (hQI : ¬ ((∃ m : ℕ, 1 - α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, 1 - α.snd = -(n : ℂ))))
    (hQIII : ¬ ((∃ m : ℕ, α.fst = -(m : ℂ)) ∧ (∃ n : ℕ, α.snd = -(n : ℂ)))) :
    gammaC α * gammaC (FieldExponent.unit - α) = (-1 : ℂ) ^ α.diff := by
  by_cases hd : 0 ≤ α.diff
  · exact gammaC_mul_gammaC_unit_sub_of_diff_nonneg hd hQI hQIII
  · have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
    have h := gammaC_mul_gammaC_unit_sub_of_diff_nonneg hdc
      (by simpa only [FieldExponent.conj_fst, FieldExponent.conj_snd, and_comm] using hQI)
      (by simpa only [FieldExponent.conj_fst, FieldExponent.conj_snd, and_comm] using hQIII)
    rw [← FieldExponent.conj_unit, ← FieldExponent.conj_sub, gammaC_conj, gammaC_conj,
      FieldExponent.conj_diff, neg_one_zpow_neg] at h
    exact h

/-- Reflection identity `gammaC α * gammaC (FieldExponent.unit - α) = (-1 : ℂ) ^ α.diff` on
the open strip `0 < α.floor < 1`. -/
theorem gammaC_mul_gammaC_unit_sub_of_floor_mem_Ioo {α : FieldExponent}
    (h0 : 0 < α.floor) (h1 : α.floor < 1) :
    gammaC α * gammaC (FieldExponent.unit - α) = (-1 : ℂ) ^ α.diff := by
  refine gammaC_mul_gammaC_unit_sub ?_ ?_
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hfl : 1 - α.floor = -((m + n : ℕ) : ℝ) / 2 := by
      have hre1 := congrArg Complex.re hm; have hre2 := congrArg Complex.re hn
      simp only [sub_re, one_re, neg_re, natCast_re] at hre1 hre2
      rw [FieldExponent.floor_def]; push_cast; linarith
    linarith [Nat.cast_nonneg (α := ℝ) (m + n)]
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hfl : α.floor = -((m + n : ℕ) : ℝ) / 2 := by
      have hre1 := congrArg Complex.re hm; have hre2 := congrArg Complex.re hn
      simp only [neg_re, natCast_re] at hre1 hre2
      rw [FieldExponent.floor_def, hre1, hre2]; push_cast; ring
    linarith [Nat.cast_nonneg (α := ℝ) (m + n)]

private lemma analyticAt_gammaC_ofComplex_add_of_diff_nonneg (α : FieldExponent) {s : ℂ}
    (h0 : 0 < (FieldExponent.ofComplex s + α).floor) (hd : 0 ≤ α.diff) :
    AnalyticAt ℂ (fun w : ℂ ↦ gammaC (FieldExponent.ofComplex w + α)) s := by
  have hfun : (fun w : ℂ ↦ gammaC (FieldExponent.ofComplex w + α)) =
      fun w : ℂ ↦ I ^ α.diff * (Gamma (w + α.fst) * (Gamma (1 - (w + α.snd)))⁻¹) := by
    ext w
    rw [gammaC_eq_fst_div_of_diff_nonneg (by simpa using hd)]; simp [div_eq_mul_inv]
  rw [hfun]
  have hfst_re : 0 < (s + α.fst).re := by
    have hfl : (FieldExponent.ofComplex s + α).floor = (s + α.fst).re - (α.diff : ℝ) / 2 := by
      rw [FieldExponent.floor_eq_fst_sub]; simp
    have hd_real : (0 : ℝ) ≤ α.diff := by exact_mod_cast hd
    linarith
  have hfst_ne : ∀ m : ℕ, s + α.fst ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact analyticAt_const.mul ((AnalyticAt.comp (g := Gamma) (f := fun w : ℂ ↦ w + α.fst)
      (analyticAt_Gamma hfst_ne) (analyticAt_id.add analyticAt_const)).mul
    (AnalyticAt.comp (g := fun z : ℂ ↦ (Gamma z)⁻¹) (f := fun w : ℂ ↦ 1 - (w + α.snd))
      (differentiable_one_div_Gamma.analyticAt _)
      (analyticAt_const.sub (analyticAt_id.add analyticAt_const))))

/-- Complex analyticity of `w ↦ gammaC (FieldExponent.ofComplex w + α)` at `s` whenever
`0 < (FieldExponent.ofComplex s + α).floor`. -/
theorem analyticAt_gammaC_ofComplex_add (α : FieldExponent) {s : ℂ}
    (h0 : 0 < (FieldExponent.ofComplex s + α).floor) :
    AnalyticAt ℂ (fun w : ℂ ↦ gammaC (FieldExponent.ofComplex w + α)) s := by
  by_cases hd : 0 ≤ α.diff
  · exact analyticAt_gammaC_ofComplex_add_of_diff_nonneg α h0 hd
  · have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
    have h0c : 0 < (FieldExponent.ofComplex s + α.conj).floor := by
      rw [← FieldExponent.conj_ofComplex s, ← FieldExponent.conj_add, FieldExponent.floor_conj]
      exact h0
    rw [show (fun w : ℂ ↦ gammaC (FieldExponent.ofComplex w + α)) =
        fun w : ℂ ↦ gammaC (FieldExponent.ofComplex w + α.conj) from funext fun w ↦ by
      rw [← gammaC_conj (FieldExponent.ofComplex w + α), FieldExponent.conj_add,
        FieldExponent.conj_ofComplex]]
    exact analyticAt_gammaC_ofComplex_add_of_diff_nonneg α.conj h0c hdc

/-! ### Gaussian-regularized complex Gamma integral -/

/-- The Gaussian-damped integrand `fieldPow z (α - 1) * exp (-δ * ‖z‖ ^ 2 + 2 * I * z.re)` for
the regularized Gelfand–Graev–Retakh complex Gamma integral. -/
noncomputable def gaussianGammaCIntegrand (δ : ℝ) (α : FieldExponent) (z : ℂ) : ℂ :=
  fieldPow z (α - FieldExponent.unit) * exp (-(δ : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)

/-- Unfolding identity for `Complex.gaussianGammaCIntegrand`. -/
theorem gaussianGammaCIntegrand_def (δ : ℝ) (α : FieldExponent) (z : ℂ) :
    gaussianGammaCIntegrand δ α z =
      fieldPow z (α - FieldExponent.unit) * exp (-(δ : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re) := rfl

/-- The Gaussian-regularized complex-field Gamma integral
`(π : ℂ)⁻¹ * ∫ z : ℂ, gaussianGammaCIntegrand δ α z`. -/
noncomputable def gaussianGammaC (δ : ℝ) (α : FieldExponent) : ℂ :=
  (π : ℂ)⁻¹ * ∫ z : ℂ, gaussianGammaCIntegrand δ α z

/-- Unfolding identity for `Complex.gaussianGammaC`. -/
theorem gaussianGammaC_def (δ : ℝ) (α : FieldExponent) :
    gaussianGammaC δ α = (π : ℂ)⁻¹ * ∫ z : ℂ, gaussianGammaCIntegrand δ α z := rfl

/-- Conjugation symmetry `gaussianGammaC δ α.conj = gaussianGammaC δ α`. -/
@[simp, grind =]
theorem gaussianGammaC_conj (δ : ℝ) (α : FieldExponent) :
    gaussianGammaC δ α.conj = gaussianGammaC δ α := by
  rw [gaussianGammaC_def, gaussianGammaC_def]
  congr 1
  rw [← conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding]
  congr 1; ext z; simp only [gaussianGammaCIntegrand_def, conjLIE_apply]
  rw [fieldPow_conj, FieldExponent.conj_sub, FieldExponent.conj_unit, FieldExponent.conj_conj,
    RCLike.norm_conj, conj_re]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(a * y)) * y ^ (σ - 1)) (Ioi (0 : ℝ)) := by
  have h1 := (integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ ↦ Real.exp (-y) * y ^ (σ - 1)) 0 ha).mpr
    (by simpa [mul_zero] using Real.GammaIntegral_convergent hσ)
  refine IntegrableOn.congr_fun (h1.const_mul (a ^ (-(σ - 1)))) (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := hy
  calc a ^ (-(σ - 1)) * (Real.exp (-(a * y)) * (a * y) ^ (σ - 1))
      = (a ^ (-(σ - 1)) * a ^ (σ - 1)) * (Real.exp (-(a * y)) * y ^ (σ - 1)) := by
        rw [Real.mul_rpow ha.le hy0.le]; ring
    _ = Real.exp (-(a * y)) * y ^ (σ - 1) := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma integrableOn_rpow_mul_exp_neg_mul_sq_Ioi {p a : ℝ} (hp : -2 < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p + 1) * Real.exp (-(a * r ^ 2))) (Ioi (0 : ℝ)) := by
  have hsub := (integrableOn_Ioi_comp_rpow_iff'
    (fun y : ℝ ↦ Real.exp (-(a * y)) * y ^ ((p + 2) / 2 - 1)) two_ne_zero).mpr
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < (p + 2) / 2) ha)
  refine IntegrableOn.congr_fun hsub (fun r hr ↦ ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  dsimp only [smul_eq_mul]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  nth_rw 2 [← Real.rpow_natCast r 2]
  rw [← Real.rpow_mul hr0.le, Nat.cast_ofNat, show (2 : ℝ) * ((p + 2) / 2 - 1) = p by ring]
  calc
    r * (Real.exp (-(a * r ^ 2)) * r ^ p)
        = (r ^ p * r ^ (1 : ℝ)) * Real.exp (-(a * r ^ 2)) := by rw [Real.rpow_one]; ring
    _ = r ^ (p + 1) * Real.exp (-(a * r ^ 2)) := by rw [← Real.rpow_add hr0]

private lemma integrable_norm_rpow_mul_exp_neg_mul_sq_add {A : ℝ} (hA : 0 < A) (R p : ℝ)
    (hp : -2 < p) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ p * Real.exp (-A * ‖z‖ ^ 2 + R * ‖z‖)) volume := by
  have hmeas : Measurable (fun z : ℂ ↦ ‖z‖ ^ p * Real.exp (-A * ‖z‖ ^ 2 + R * ‖z‖)) :=
    (continuous_norm.measurable.pow_const p).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.mul continuous_norm))).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlin := (Complex.lintegral_comp_polarCoord_symm
    (fun z : ℂ ↦ ENNReal.ofReal ‖‖z‖ ^ p * Real.exp (-A * ‖z‖ ^ 2 + R * ‖z‖)‖)).symm
  simp only [smul_eq_mul] at hlin
  have hcongr :
      ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 * ENNReal.ofReal ‖‖Complex.polarCoord.symm q‖ ^
          p * Real.exp (-A * ‖Complex.polarCoord.symm q‖ ^ 2 + R * ‖Complex.polarCoord.symm q‖)‖ =
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (q.1 ^ (p + 1) * Real.exp (-A * q.1 ^ 2 + R * q.1)) * 1 := by
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ ?_
    have hr : 0 < q.1 := hq.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hr.le, mul_one, ← mul_assoc, mul_comm q.1 (q.1 ^ p),
      Real.rpow_add_one hr.ne']
  have hrad_meas : Measurable
      (fun r : ℝ ↦ ENNReal.ofReal (r ^ (p + 1) * Real.exp (-A * r ^ 2 + R * r))) :=
    Measurable.ennreal_ofReal ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_id.pow_const 2)).add
        (measurable_const.mul measurable_id))))
  rw [hlin, hcongr, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    lintegral_prod_mul hrad_meas.aemeasurable aemeasurable_const]
  simp only [setLIntegral_const, one_mul]
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (p + 1) * Real.exp (-A * r ^ 2 + R * r))
      (Ioi (0 : ℝ)) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul_sq_Ioi hp (half_pos hA)).const_mul
      (Real.exp (R ^ 2 / (2 * A)))).mono' ?_ ?_
    · exact ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_id.pow_const 2)).add
          (measurable_const.mul measurable_id)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hsq : 0 ≤ (A / 2) * (r - R / A) ^ 2 := mul_nonneg (half_pos hA).le (sq_nonneg _)
      have hexp : (A / 2) * (r - R / A) ^ 2 = A / 2 * r ^ 2 - R * r + R ^ 2 / (2 * A) := by
        field_simp [hA.ne']; ring
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)]
      calc
        r ^ (p + 1) * Real.exp (-A * r ^ 2 + R * r)
            ≤ r ^ (p + 1) * Real.exp (-(A / 2 * r ^ 2) + R ^ 2 / (2 * A)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (Real.rpow_nonneg (le_of_lt hr) _)
        _ = Real.exp (R ^ 2 / (2 * A)) * (r ^ (p + 1) * Real.exp (-(A / 2 * r ^ 2))) := by
          rw [Real.exp_add]; ring
  have hrad_lt :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (p + 1) * Real.exp (-A * r ^ 2 + R * r)) < ⊤ := by
    have hfin := hrad_int.hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hfin
    refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)]
  exact ENNReal.mul_lt_top hrad_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

/-- Integrability of `gaussianGammaCIntegrand δ α` on `ℂ` for `0 < δ` and `0 < α.floor`. -/
theorem integrable_gaussianGammaCIntegrand {δ : ℝ} (hδ : 0 < δ) {α : FieldExponent}
    (hα : 0 < α.floor) :
    Integrable (gaussianGammaCIntegrand δ α) volume := by
  have hmeas : Measurable (gaussianGammaCIntegrand δ α) :=
    (measurable_fieldPow (α - FieldExponent.unit)).mul (continuous_exp.measurable.comp
      (by fun_prop : Continuous (fun z : ℂ ↦ -(δ : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)).measurable)
  refine (integrable_norm_rpow_mul_exp_neg_mul_sq_add hδ 0 (2 * α.floor - 2) (by linarith)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : z = 0
  · subst hz
    simp only [gaussianGammaCIntegrand_def, fieldPow_zero_left, zero_mul, norm_zero, add_zero]
    positivity
  · rw [gaussianGammaCIntegrand_def, norm_mul, norm_fieldPow hz, FieldExponent.floor_sub,
      FieldExponent.floor_unit, Complex.norm_exp,
      show (-(δ : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re).re = -δ * ‖z‖ ^ 2 + 0 * ‖z‖ by
        simp [mul_re, ofReal_re, ofReal_im, sq], mul_sub, mul_one]

private noncomputable def polyGaussianGen (A : ℝ) (n : ℕ) (t : ℂ) : ℂ :=
  ∫ z : ℂ, z ^ n * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z)

private lemma integrable_polyGaussianGen_integrand {A : ℝ} (hA : 0 < A) (n : ℕ) (t : ℂ) :
    Integrable (fun z : ℂ ↦ z ^ n * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z))
      volume := by
  have hcont : Continuous
      (fun z : ℂ ↦ z ^ n * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z)) := by fun_prop
  refine (integrable_norm_rpow_mul_exp_neg_mul_sq_add hA ‖t‖ (n : ℝ)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul, norm_pow, Complex.norm_exp, Real.rpow_natCast]
  have hre : (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z).re ≤
      -A * ‖z‖ ^ 2 + ‖t‖ * ‖z‖ := by
    rw [show (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z).re = -A * ‖z‖ ^ 2 + (t * z).re
      by simp [mul_re, ofReal_re, ofReal_im, sq]]
    gcongr; exact (re_le_norm _).trans (norm_mul _ _).le
  gcongr

private lemma polyGaussianGen_zero {A : ℝ} (hA : 0 < A) (t : ℂ) :
    polyGaussianGen A 0 t = (π : ℂ) / (A : ℂ) * exp (-((A : ℂ)⁻¹) + I * (A : ℂ)⁻¹ * t) := by
  rw [polyGaussianGen]
  simp only [pow_zero, one_mul]
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    measurableEquivRealProd.symm.measurableEmbedding]
  have hsplit : (fun p : ℝ × ℝ ↦
      exp (-(A : ℂ) * (‖measurableEquivRealProd.symm p‖ ^ 2 : ℂ) +
        2 * I * (measurableEquivRealProd.symm p).re + t * measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ ↦
        exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + (2 * I + t) * (p.1 : ℂ) + 0) *
          exp (-(A : ℂ) * (p.2 : ℂ) ^ 2 + (I * t) * (p.2 : ℂ) + 0) := by
    ext ⟨x, y⟩
    have hmk : measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I := by
      apply Complex.ext <;> simp
    have hnorm : (‖measurableEquivRealProd.symm (x, y)‖ ^ 2 : ℂ) = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq]; simp [normSq_apply, sq]
    rw [hnorm, hmk]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_self,
      add_zero, ← Complex.exp_add]
    congr 1; ring
  rw [hsplit, Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul (fun x : ℝ ↦ exp (-(A : ℂ) * (x : ℂ) ^ 2 + (2 * I + t) * (x : ℂ) + 0))
      (fun y : ℝ ↦ exp (-(A : ℂ) * (y : ℂ) ^ 2 + (I * t) * (y : ℂ) + 0))]
  have hre_neg : (-(A : ℂ)).re < 0 := by rw [neg_re, ofReal_re, neg_lt_zero]; exact hA
  rw [integral_cexp_quadratic hre_neg (2 * I + t) 0, integral_cexp_quadratic hre_neg (I * t) 0]
  have hpiA : (π : ℂ) / -(-(A : ℂ)) = ((π / A : ℝ) : ℂ) := by rw [neg_neg, ofReal_div]
  have hsqrt : ((π / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((π / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (π : ℂ) / (A : ℂ) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hA.ne')), add_halves,
      cpow_one, ofReal_div]
  have hA_ne : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  calc
    ((π : ℂ) / -(-(A : ℂ))) ^ (1 / 2 : ℂ) * exp (0 - (2 * I + t) ^ 2 / (4 * -(A : ℂ))) *
        (((π : ℂ) / -(-(A : ℂ))) ^ (1 / 2 : ℂ) * exp (0 - (I * t) ^ 2 / (4 * -(A : ℂ))))
        = (((π / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((π / A : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
            (exp (0 - (2 * I + t) ^ 2 / (4 * -(A : ℂ))) *
              exp (0 - (I * t) ^ 2 / (4 * -(A : ℂ)))) := by rw [hpiA]; ring
    _ = (π : ℂ) / (A : ℂ) * exp (-((A : ℂ)⁻¹) + I * (A : ℂ)⁻¹ * t) := by
      rw [hsqrt, ← Complex.exp_add]
      congr 2
      have hid : (2 * I + t) ^ 2 + (I * t) ^ 2 = -4 + 4 * I * t := by
        calc (2 * I + t) ^ 2 + (I * t) ^ 2
            = 4 * I ^ 2 + 4 * I * t + t ^ 2 + I ^ 2 * t ^ 2 := by ring
          _ = -4 + 4 * I * t := by rw [I_sq]; ring
      simp_rw [zero_sub, mul_neg, div_neg, neg_neg]
      rw [← add_div, hid]; field_simp [hA_ne]

private lemma hasDerivAt_polyGaussianGen {A : ℝ} (hA : 0 < A) (n : ℕ) (t₀ : ℂ) :
    HasDerivAt (polyGaussianGen A n) (polyGaussianGen A (n + 1) t₀) t₀ := by
  let F : ℂ → ℂ → ℂ := fun t z ↦ z ^ n * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z)
  let F' : ℂ → ℂ → ℂ :=
    fun t z ↦ z ^ (n + 1) * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z)
  let bound : ℂ → ℝ :=
    fun z ↦ ‖z‖ ^ ((n + 1 : ℕ) : ℝ) * Real.exp (-A * ‖z‖ ^ 2 + (‖t₀‖ + 1) * ‖z‖)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    (integrable_polyGaussianGen_integrand hA n t₀)
    (by fun_prop : Continuous (F' t₀)).aestronglyMeasurable
    (Eventually.of_forall fun z t ht ↦ ?_)
    (integrable_norm_rpow_mul_exp_neg_mul_sq_add hA (‖t₀‖ + 1) ((n + 1 : ℕ) : ℝ)
      (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
    (Eventually.of_forall fun z t _ ↦ ?_)).2
  · have ht_norm : ‖t‖ ≤ ‖t₀‖ + 1 := by
      have hdist : ‖t - t₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp ht
      calc ‖t‖ = ‖(t - t₀) + t₀‖ := by ring_nf
        _ ≤ ‖t - t₀‖ + ‖t₀‖ := norm_add_le _ _
        _ ≤ ‖t₀‖ + 1 := by linarith
    simp only [F', norm_mul, norm_pow, Complex.norm_exp, Real.rpow_natCast]
    have hre : (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z).re ≤
        -A * ‖z‖ ^ 2 + (‖t₀‖ + 1) * ‖z‖ := by
      rw [show (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + t * z).re = -A * ‖z‖ ^ 2 + (t * z).re
        by simp [mul_re, ofReal_re, ofReal_im, sq]]
      gcongr
      exact (re_le_norm _).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right ht_norm (norm_nonneg z)))
    gcongr
  · have hlin :
        HasDerivAt (fun w : ℂ ↦ -(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re + w * z) z t := by
      simpa using
        ((hasDerivAt_id t).mul_const z).const_add (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)
    convert hlin.cexp.const_mul (z ^ n) using 1
    simp only [F', pow_succ]; ring

private lemma iteratedDeriv_polyGaussianGen {A : ℝ} (hA : 0 < A) (k n : ℕ) :
    iteratedDeriv k (polyGaussianGen A n) = polyGaussianGen A (n + k) := by
  induction k generalizing n with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (polyGaussianGen A n) = polyGaussianGen A (n + 1) from
      funext fun t ↦ (hasDerivAt_polyGaussianGen hA n t).deriv, ih (n + 1)]
    congr 1; ring

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (k : ℕ) (t : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ exp (c * w)) t = c ^ k * exp (c * t) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hderiv : deriv (fun w : ℂ ↦ exp (c * w)) = fun w : ℂ ↦ c * exp (c * w) := by
      ext w
      rw [(by simpa using ((hasDerivAt_id w).const_mul c).cexp :
        HasDerivAt (fun x : ℂ ↦ exp (c * x)) (exp (c * w) * c) w).deriv, mul_comm]
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih t, pow_succ', mul_assoc]

/-- Exact evaluation of the polynomial-Gaussian integral on `ℂ` for `0 < A` and `k : ℕ`. -/
theorem integral_pow_mul_exp_neg_mul_norm_sq_add_re {A : ℝ} (hA : 0 < A) (k : ℕ) :
    ∫ z : ℂ, z ^ k * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re) =
      (π : ℂ) * I ^ k * (A : ℂ) ^ (-(k : ℤ) - 1) * exp (-(A⁻¹ : ℂ)) := by
  have hlhs : ∫ z : ℂ, z ^ k * exp (-(A : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re) =
      polyGaussianGen A k 0 := by simp [polyGaussianGen]
  have hk0 : polyGaussianGen A k 0 = iteratedDeriv k (polyGaussianGen A 0) 0 := by
    rw [iteratedDeriv_polyGaussianGen hA k 0, zero_add]
  have hfun : polyGaussianGen A 0 =
      fun t : ℂ ↦ ((π : ℂ) / (A : ℂ) * exp (-((A : ℂ)⁻¹))) * exp ((I * (A : ℂ)⁻¹) * t) := by
    ext t; rw [polyGaussianGen_zero hA t, mul_assoc, Complex.exp_add, mul_assoc]
  rw [hlhs, hk0, hfun, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one, mul_pow]
  rw [zpow_sub₀ (ofReal_ne_zero.mpr hA.ne'), zpow_neg, zpow_natCast, zpow_one, inv_pow]; ring

private lemma fieldPow_sub_unit_of_diff_nonneg {α : FieldExponent} (hd : 0 ≤ α.diff)
    {z : ℂ} (hz : z ≠ 0) :
    fieldPow z (α - FieldExponent.unit) =
      z ^ α.diff.toNat * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (α.snd - 1) := by
  let k : ℕ := α.diff.toNat
  have hcast : (k : ℤ) = α.diff := Int.toNat_of_nonneg hd
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos hnorm_pos).ne'
  have hrad_inv : ((‖z‖ : ℂ) ^ k)⁻¹ = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-((k : ℂ) / 2)) := by
    rw [show -((k : ℂ) / 2) = (((-(k : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (sq_nonneg ‖z‖), ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le,
      Nat.cast_ofNat, show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring,
      Real.rpow_neg hnorm_pos.le, Real.rpow_natCast, ofReal_inv, ofReal_pow]
  rw [fieldPow_of_ne_zero hz]
  simp only [FieldExponent.sub_diff, FieldExponent.unit_diff, sub_zero, FieldExponent.sub_fst,
    FieldExponent.unit_fst, FieldExponent.sub_snd, FieldExponent.unit_snd]
  change ((‖z‖ ^ 2 : ℝ) : ℂ) ^ ((α.fst - 1 + (α.snd - 1)) / 2) * (z / (‖z‖ : ℂ)) ^ α.diff =
    z ^ k * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (α.snd - 1)
  rw [← hcast, zpow_natCast, div_pow, div_eq_mul_inv (z ^ k), hrad_inv, mul_left_comm,
    ← cpow_add _ _ hsq_ne]
  congr 2
  have hfst : α.fst = α.snd + (k : ℂ) := by
    rw [FieldExponent.fst_eq_snd_add_diff, ← hcast]; norm_cast
  rw [hfst]; ring

private lemma cpow_norm_sq_sub_one_eq_integral {c : ℂ} (hc : c.re < 1) {z : ℂ} (hz : z ≠ 0) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (c - 1) =
      (Gamma (1 - c))⁻¹ *
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-c) * exp (-((s : ℂ) * (‖z‖ ^ 2 : ℂ))) := by
  have ha_re : 0 < (1 - c).re := by rw [sub_re, one_re]; linarith
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hint := integral_cpow_mul_exp_neg_mul_Ioi ha_re hsq_pos
  rw [show (1 - c) - 1 = -c by ring] at hint
  have hbase : (1 / ((‖z‖ ^ 2 : ℝ) : ℂ)) ^ (1 - c) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (c - 1) := by
    rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hsq_pos.le]; exact Real.pi_ne_zero.symm),
      ← cpow_neg, show -(1 - c) = c - 1 by ring]
  have hint' : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-c) * exp (-((s : ℂ) * (‖z‖ ^ 2 : ℂ))) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (c - 1) * Gamma (1 - c) := by
    rw [← hbase, ← hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp [ofReal_pow, mul_comm]
  rw [hint', mul_left_comm, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos ha_re), mul_one]

private lemma aestronglyMeasurable_schwinger_integrand {δ : ℝ} (hδ : 0 < δ) (α : FieldExponent) :
    AEStronglyMeasurable (fun s : ℝ ↦ (s : ℂ) ^ (-α.snd) * ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1) *
      exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ))) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro s hs
  have hsδ : s + δ ≠ 0 := (add_pos hs hδ).ne'
  have h1' : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (-α.snd)) s :=
    (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hs)).comp continuous_ofReal.continuousAt
  have h2' : ContinuousAt (fun x : ℝ ↦ ((x + δ : ℝ) : ℂ) ^ (-α.diff - 1)) s :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-α.diff - 1)) (f := fun x : ℝ ↦ ((x + δ : ℝ) : ℂ))
      (continuousAt_id.zpow₀ _ (Or.inl (ofReal_ne_zero.mpr hsδ)))
      (continuous_ofReal.continuousAt.comp (continuousAt_id.add continuousAt_const))
  have h3' : ContinuousAt (fun x : ℝ ↦ exp (-(((x + δ : ℝ)⁻¹ : ℝ) : ℂ))) s :=
    ContinuousAt.cexp (ContinuousAt.neg
      (continuous_ofReal.continuousAt.comp ((continuousAt_id.add continuousAt_const).inv₀ hsδ)))
  exact ((h1'.mul h2').mul h3').continuousWithinAt

private lemma integrable_schwinger_prod {δ : ℝ} (hδ : 0 < δ) {α : FieldExponent}
    (h0 : 0 < α.floor) (h1 : α.floor < 1) (hd : 0 ≤ α.diff) :
    Integrable (Function.uncurry fun (s : ℝ) (z : ℂ) ↦
      (s : ℂ) ^ (-α.snd) * z ^ α.diff.toNat *
        exp (-((s + δ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℂ)) := by
  let k : ℕ := α.diff.toNat
  have hcast : (k : ℤ) = α.diff := Int.toNat_of_nonneg hd
  have hd_real : (0 : ℝ) ≤ α.diff := by exact_mod_cast hd
  have hsnd_re : α.snd.re < 1 := by rw [snd_re_eq_floor_sub_half_diff]; linarith
  have ha_re : 0 < (1 - α.snd).re := by rw [sub_re, one_re]; linarith
  let F : ℝ → ℂ → ℂ := fun s z ↦
    (s : ℂ) ^ (-α.snd) * z ^ k * exp (-((s + δ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℂ)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℂ)), Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
    intro ⟨s, z⟩ ⟨hs, _⟩
    have hpow : ContinuousAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ (-α.snd)) (s, z) :=
      ContinuousAt.comp (g := fun x : ℝ ↦ (x : ℂ) ^ (-α.snd)) (f := Prod.fst)
        ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hs)).comp
          continuous_ofReal.continuousAt) continuous_fst.continuousAt
    have hrest : Continuous (fun p : ℝ × ℂ ↦
        p.2 ^ k * exp (-((p.1 + δ : ℝ) : ℂ) * (‖p.2‖ ^ 2 : ℂ) + 2 * I * p.2.re)) := by fun_prop
    refine ContinuousAt.continuousWithinAt ?_
    convert hpow.mul hrest.continuousAt using 1
    ext ⟨s', z'⟩
    simp [F, mul_assoc]
  rw [integrable_prod_iff' hF_meas]
  constructor
  · filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hc : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (-α.snd) * exp (-((s : ℂ) * (‖z‖ ^ 2 : ℂ))))
        (Ioi (0 : ℝ)) := by
      refine (integrableOn_rpow_mul_exp_neg_mul_Ioi ha_re hsq_pos).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro s hs
        exact (((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hs)).comp
          continuous_ofReal.continuousAt).mul (by fun_prop)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, Complex.norm_exp,
          show (-((s : ℂ) * (‖z‖ ^ 2 : ℂ))).re = -(‖z‖ ^ 2 * s) by
            simp [mul_re, ofReal_re, ofReal_im, sq]; ring,
          sub_re, one_re, show 1 - α.snd.re - 1 = -α.snd.re by ring, mul_comm (Real.exp _)]
    refine IntegrableOn.congr_fun
      (hc.const_mul (z ^ k * exp (-(δ : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)))
      (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only [F, Function.uncurry]
    rw [mul_assoc, mul_left_comm (exp _), ← Complex.exp_add, ofReal_add]; ring_nf
  · refine ((integrable_norm_rpow_mul_exp_neg_mul_sq_add hδ 0 (2 * α.floor - 2)
      (by linarith)).const_mul (Real.Gamma (1 - α.snd.re))).congr ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    dsimp only [Function.uncurry]
    have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have heq_fun : Set.EqOn (fun s : ℝ ↦ ‖F s z‖)
        (fun s : ℝ ↦ (‖z‖ ^ k * Real.exp (-δ * ‖z‖ ^ 2)) *
          (s ^ ((1 - α.snd).re - 1) * Real.exp (-(‖z‖ ^ 2 * s)))) (Ioi (0 : ℝ)) := by
      intro s hs
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, norm_pow, Complex.norm_exp,
        sub_re, one_re,
        show (-((s + δ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re).re =
          -δ * ‖z‖ ^ 2 + -(‖z‖ ^ 2 * s) by simp [mul_re, ofReal_re, ofReal_im, sq]; ring,
        Real.exp_add]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi heq_fun, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha_re hsq_pos, sub_re, one_re]
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpow_eq : (1 / ‖z‖ ^ 2) ^ (1 - α.snd.re) * (‖z‖ ^ k) = ‖z‖ ^ (2 * α.floor - 2) := by
      rw [one_div, Real.inv_rpow hsq_pos.le, ← Real.rpow_neg hsq_pos.le,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat,
        ← Real.rpow_natCast ‖z‖ k, ← Real.rpow_add hnorm_pos]
      congr 1
      have hfl : α.floor = α.snd.re + (k : ℝ) / 2 := by
        rw [snd_re_eq_floor_sub_half_diff, ← hcast]; push_cast; ring
      rw [hfl]; ring
    rw [zero_mul, add_zero, ← hpow_eq]; ring

/-- Schwinger integral representation of `gaussianGammaC δ α` for `0 < δ`, `0 < α.floor < 1`,
and `0 ≤ α.diff`. -/
theorem gaussianGammaC_eq_schwinger_of_diff_nonneg {δ : ℝ} (hδ : 0 < δ) {α : FieldExponent}
    (h0 : 0 < α.floor) (h1 : α.floor < 1) (hd : 0 ≤ α.diff) :
    gaussianGammaC δ α =
      I ^ α.diff / Gamma (1 - α.snd) *
        ∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (-α.snd) * ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1) *
            exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ)) := by
  let k : ℕ := α.diff.toNat
  have hcast : (k : ℤ) = α.diff := Int.toNat_of_nonneg hd
  have hd_real : (0 : ℝ) ≤ α.diff := by exact_mod_cast hd
  have hsnd_re : α.snd.re < 1 := by rw [snd_re_eq_floor_sub_half_diff]; linarith
  let F : ℝ → ℂ → ℂ := fun s z ↦
    (s : ℂ) ^ (-α.snd) * z ^ k * exp (-((s + δ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)
  have houter : ∫ z : ℂ, gaussianGammaCIntegrand δ α z =
      (Gamma (1 - α.snd))⁻¹ * ∫ z : ℂ, ∫ s in Ioi (0 : ℝ), F s z := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
    rw [gaussianGammaCIntegrand_def, fieldPow_sub_unit_of_diff_nonneg hd hz,
      cpow_norm_sq_sub_one_eq_integral hsnd_re hz, mul_left_comm (z ^ k),
      mul_assoc (Gamma (1 - α.snd))⁻¹]
    congr 1
    rw [mul_comm _ (exp _), ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [F]
    rw [mul_comm ((s : ℂ) ^ _), mul_comm (exp _) (z ^ k), mul_assoc (z ^ k), ← mul_assoc (exp _),
      ← Complex.exp_add, ofReal_add]; ring_nf
  rw [gaussianGammaC_def, houter,
    (integral_integral_swap (integrable_schwinger_prod hδ h0 h1 hd)).symm]
  have hinner : Set.EqOn (fun s : ℝ ↦ ∫ z : ℂ, F s z)
      (fun s : ℝ ↦ ((π : ℂ) * I ^ k) *
        ((s : ℂ) ^ (-α.snd) * ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1) *
          exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ)))) (Ioi (0 : ℝ)) := by
    intro s hs
    have hFz : (fun z : ℂ ↦ F s z) = fun z : ℂ ↦ (s : ℂ) ^ (-α.snd) *
        (z ^ k * exp (-((s + δ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)) := by
      ext z; simp [F, mul_assoc]
    dsimp only
    rw [hFz, integral_const_mul, integral_pow_mul_exp_neg_mul_norm_sq_add_re (add_pos hs hδ) k,
      ← hcast, ofReal_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, ← hcast, zpow_natCast]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Schwinger integral representation of `gaussianGammaC δ α` for `0 < δ`, `0 < α.floor < 1`,
and `α.diff < 0`, obtained from `gaussianGammaC_eq_schwinger_of_diff_nonneg` via `α.conj`. -/
theorem gaussianGammaC_eq_schwinger_of_diff_neg {δ : ℝ} (hδ : 0 < δ) {α : FieldExponent}
    (h0 : 0 < α.floor) (h1 : α.floor < 1) (hd : α.diff < 0) :
    gaussianGammaC δ α =
      I ^ (-α.diff) / Gamma (1 - α.fst) *
        ∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (-α.fst) * ((s + δ : ℝ) : ℂ) ^ (α.diff - 1) *
            exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ)) := by
  have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
  simpa only [gaussianGammaC_conj, FieldExponent.conj_diff, neg_neg, FieldExponent.conj_snd,
    FieldExponent.conj_fst] using
    gaussianGammaC_eq_schwinger_of_diff_nonneg hδ (by simpa using h0) (by simpa using h1) hdc

private noncomputable def schwingerBound (α : FieldExponent) (s : ℝ) : ℝ :=
  if s ≤ 1 then (Nat.factorial (α.diff.toNat + 1) : ℝ) * s ^ (-α.snd.re) else s ^ (-α.fst.re - 1)

private lemma integrableOn_schwingerBound {α : FieldExponent} (h0 : 0 < α.floor) (h1 : α.floor < 1)
    (hd : 0 ≤ α.diff) :
    IntegrableOn (schwingerBound α) (Ioi (0 : ℝ)) := by
  have hd_real : (0 : ℝ) ≤ α.diff := by exact_mod_cast hd
  have ha : α.snd.re < 1 := by rw [snd_re_eq_floor_sub_half_diff]; linarith
  have hb : 0 < α.fst.re := by rw [fst_re_eq_floor_add_half_diff]; linarith
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hint := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < -α.snd.re))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    refine IntegrableOn.congr_fun (hint.const_mul (Nat.factorial (α.diff.toNat + 1) : ℝ))
      (fun s hs ↦ ?_) measurableSet_Ioc
    simp [schwingerBound, hs.2]
  · refine IntegrableOn.congr_fun (integrableOn_Ioi_rpow_of_lt (by linarith : -α.fst.re - 1 < -1)
      zero_lt_one) (fun s hs ↦ ?_) measurableSet_Ioi
    simp [schwingerBound, not_le.mpr hs]

private lemma schwinger_integrand_norm_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    {α : FieldExponent} (hd : 0 ≤ α.diff) :
    ‖(s : ℂ) ^ (-α.snd) * ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1) *
        exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ))‖ ≤ schwingerBound α s := by
  let k : ℕ := α.diff.toNat
  have hcast : (k : ℤ) = α.diff := Int.toNat_of_nonneg hd
  have hsδ : 0 < s + δ := add_pos hs hδ
  have hexp : ((-α.diff - 1 : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by
    rw [← hcast]; push_cast; ring
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, norm_zpow, norm_real,
    Real.norm_of_nonneg hsδ.le, ← Real.rpow_intCast, hexp, Complex.norm_exp, neg_re, ofReal_re]
  by_cases hs1 : s ≤ 1
  · simp only [schwingerBound, hs1, ↓reduceIte]
    have hfac := Real.pow_div_factorial_le_exp _ (inv_nonneg.mpr hsδ.le) (k + 1)
    have hpos_fac : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow_exp : (s + δ) ^ (-((k + 1 : ℕ) : ℝ)) * Real.exp (-((s + δ)⁻¹)) ≤
        (Nat.factorial (k + 1) : ℝ) := by
      rw [Real.rpow_neg hsδ.le, Real.rpow_natCast, ← inv_pow, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      calc
        ((s + δ)⁻¹) ^ (k + 1)
            = (((s + δ)⁻¹) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
                (Nat.factorial (k + 1) : ℝ) := by field_simp [hpos_fac.ne']
        _ ≤ Real.exp ((s + δ)⁻¹) * (Nat.factorial (k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hfac hpos_fac.le
        _ = (Nat.factorial (k + 1) : ℝ) * Real.exp ((s + δ)⁻¹) := mul_comm _ _
    rw [mul_assoc, mul_comm (Nat.factorial (k + 1) : ℝ)]
    exact mul_le_mul_of_nonneg_left hpow_exp (Real.rpow_nonneg hs.le _)
  · simp only [schwingerBound, hs1, ↓reduceIte]
    have hexp1 : Real.exp (-((s + δ)⁻¹)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hsδ.le))
    have hrpow : (s + δ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ s ^ (-((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hfst : -α.snd.re + -((k + 1 : ℕ) : ℝ) = -α.fst.re - 1 := by
      have hre : α.fst.re = α.snd.re + k := by
        rw [FieldExponent.fst_eq_snd_add_diff, ← hcast]; simp
      rw [hre]; push_cast; ring
    have hs_nn : 0 ≤ s ^ (-α.snd.re) := Real.rpow_nonneg hs.le _
    calc
      s ^ (-α.snd.re) * (s + δ) ^ (-((k + 1 : ℕ) : ℝ)) * Real.exp (-((s + δ)⁻¹))
          ≤ s ^ (-α.snd.re) * s ^ (-((k + 1 : ℕ) : ℝ)) * 1 := by gcongr
      _ = s ^ (-α.fst.re - 1) := by rw [mul_one, ← Real.rpow_add hs, hfst]

private lemma schwingerBound_nonneg {α : FieldExponent} {s : ℝ} (hs : 0 < s) :
    0 ≤ schwingerBound α s := by
  by_cases hs1 : s ≤ 1
  · simp only [schwingerBound, hs1, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hs.le _)
  · simp only [schwingerBound, hs1, ↓reduceIte]; exact Real.rpow_nonneg hs.le _

private lemma exists_bound_gaussianGammaC_of_diff_nonneg {α : FieldExponent} (h0 : 0 < α.floor)
    (h1 : α.floor < 1) (hd : 0 ≤ α.diff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ‖gaussianGammaC δ α‖ ≤ M := by
  have hB_int := integrableOn_schwingerBound h0 h1 hd
  refine ⟨‖I ^ α.diff / Gamma (1 - α.snd)‖ * ∫ s in Ioi (0 : ℝ), schwingerBound α s,
    mul_nonneg (norm_nonneg _)
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ schwingerBound_nonneg hs),
    fun δ hδ ↦ ?_⟩
  rw [gaussianGammaC_eq_schwinger_of_diff_nonneg hδ h0 h1 hd, norm_mul]
  gcongr
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_g : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (-α.snd) *
      ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1) * exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ))) (Ioi (0 : ℝ)) :=
    hB_int.mono' (aestronglyMeasurable_schwinger_integrand hδ α)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact schwinger_integrand_norm_le hδ hs hd)
  exact setIntegral_mono_on hint_g.norm hB_int measurableSet_Ioi
    fun s hs ↦ schwinger_integrand_norm_le hδ hs hd

/-- Uniform bound on `‖gaussianGammaC δ α‖` for all `δ > 0` when `0 < α.floor < 1`. -/
theorem exists_bound_gaussianGammaC {α : FieldExponent} (h0 : 0 < α.floor) (h1 : α.floor < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ‖gaussianGammaC δ α‖ ≤ M := by
  by_cases hd : 0 ≤ α.diff
  · exact exists_bound_gaussianGammaC_of_diff_nonneg h0 h1 hd
  · have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
    obtain ⟨M, hM0, hM⟩ := exists_bound_gaussianGammaC_of_diff_nonneg
      (by simpa using h0) (by simpa using h1) hdc
    exact ⟨M, hM0, fun δ hδ ↦ by rw [← gaussianGammaC_conj]; exact hM δ hδ⟩

private lemma tendsto_gaussianGammaC_zero_of_diff_nonneg {α : FieldExponent} (h0 : 0 < α.floor)
    (h1 : α.floor < 1) (hd : 0 ≤ α.diff) :
    Tendsto (fun δ : ℝ ↦ gaussianGammaC δ α) (𝓝[>] 0) (𝓝 (gammaC α)) := by
  have hd_real : (0 : ℝ) ≤ α.diff := by exact_mod_cast hd
  have hfst_pos : 0 < α.fst.re := by rw [fst_re_eq_floor_add_half_diff]; linarith
  let g : ℝ → ℝ → ℂ := fun δ s ↦
    (s : ℂ) ^ (-α.snd) * ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1) * exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ))
  let g₀ : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (-α.fst - 1) * exp (-((s⁻¹ : ℝ) : ℂ))
  have htend_int : Tendsto (fun δ ↦ ∫ s in Ioi (0 : ℝ), g δ s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), g₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (schwingerBound α)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact aestronglyMeasurable_schwinger_integrand hδ α)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact schwinger_integrand_norm_le hδ hs hd)
      (integrableOn_schwingerBound h0 h1 hd) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hs_c : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
    have ht_add : Tendsto (fun δ : ℝ ↦ ((s + δ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ ((s + δ : ℝ) : ℂ)) 0 :=
        continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
      simpa using hc.continuousWithinAt.tendsto
    have ht_zpow : Tendsto (fun δ : ℝ ↦ ((s + δ : ℝ) : ℂ) ^ (-α.diff - 1)) (𝓝[>] 0)
        (𝓝 ((s : ℂ) ^ (-α.diff - 1))) :=
      (ContinuousAt.zpow₀ continuousAt_id _ (Or.inl hs_c)).tendsto.comp ht_add
    have ht_exp : Tendsto (fun δ : ℝ ↦ exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ))) (𝓝[>] 0)
        (𝓝 (exp (-((s⁻¹ : ℝ) : ℂ)))) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ exp (-(((s + δ : ℝ)⁻¹ : ℝ) : ℂ))) 0 :=
        ContinuousAt.cexp (ContinuousAt.neg (continuous_ofReal.continuousAt.comp
          ((continuousAt_const.add continuousAt_id).inv₀ (by dsimp; rw [add_zero]; exact hs0.ne'))))
      simpa using hc.continuousWithinAt.tendsto
    have hprod := ((tendsto_const_nhds (x := (s : ℂ) ^ (-α.snd))).mul ht_zpow).mul ht_exp
    have hlim_eq : (s : ℂ) ^ (-α.snd) * (s : ℂ) ^ (-α.diff - 1) * exp (-((s⁻¹ : ℝ) : ℂ)) =
        g₀ s := by
      rw [← cpow_intCast (s : ℂ) (-α.diff - 1), ← cpow_add _ _ hs_c]
      congr 2
      rw [FieldExponent.fst_eq_snd_add_diff]; push_cast; ring
    rw [← hlim_eq]
    simpa [g, ofReal_add, ofReal_inv] using hprod
  have hg₀_eq : ∫ s in Ioi (0 : ℝ), g₀ s = Gamma α.fst := by
    have hcomp := integral_comp_rpow_Ioi
      (fun u : ℝ ↦ (u : ℂ) ^ (α.fst - 1) * exp (-(u : ℂ))) (by norm_num : (-1 : ℝ) ≠ 0)
    have hcongr : ∫ s in Ioi (0 : ℝ), (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) •
          (((s ^ (-1 : ℝ) : ℝ) : ℂ) ^ (α.fst - 1) * exp (-((s ^ (-1 : ℝ) : ℝ) : ℂ))) =
        ∫ s in Ioi (0 : ℝ), g₀ s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs_c : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hs)
      simp only [abs_neg, abs_one, one_mul, real_smul, Real.rpow_neg_one, g₀]
      rw [show ((-1 : ℝ) - 1 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ofReal_zpow,
        ← cpow_intCast (s : ℂ) (-2), ofReal_inv, inv_cpow _ _ (by
          rw [arg_ofReal_of_nonneg (le_of_lt hs)]; exact Real.pi_ne_zero.symm),
        ← cpow_neg, ← mul_assoc, ← cpow_add _ _ hs_c]
      congr 2; ring
    rw [← hcongr, hcomp, Gamma_eq_integral hfst_pos, GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [ofReal_exp, ofReal_neg, mul_comm]
  rw [hg₀_eq] at htend_int
  have hmul := tendsto_const_nhds (x := I ^ α.diff / Gamma (1 - α.snd)) |>.mul htend_int
  rw [show I ^ α.diff / Gamma (1 - α.snd) * Gamma α.fst = gammaC α by
    rw [gammaC_eq_fst_div_of_diff_nonneg hd]; ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (gaussianGammaC_eq_schwinger_of_diff_nonneg hδ h0 h1 hd).symm

/-- Convergence of the Gaussian-regularized complex Gamma integral as `δ → 0⁺`:
for `0 < α.floor < 1`, `gaussianGammaC δ α → gammaC α`. -/
theorem tendsto_gaussianGammaC_zero {α : FieldExponent} (h0 : 0 < α.floor) (h1 : α.floor < 1) :
    Tendsto (fun δ : ℝ ↦ gaussianGammaC δ α) (𝓝[>] 0) (𝓝 (gammaC α)) := by
  by_cases hd : 0 ≤ α.diff
  · exact tendsto_gaussianGammaC_zero_of_diff_nonneg h0 h1 hd
  · have hdc : 0 ≤ α.conj.diff := by rw [FieldExponent.conj_diff]; omega
    simpa only [gaussianGammaC_conj, gammaC_conj] using
      tendsto_gaussianGammaC_zero_of_diff_nonneg (by simpa using h0) (by simpa using h1) hdc

/-! ### Concrete non-vacuity and odd-spin reflection witnesses -/

/-- Concrete evaluation witness: `gammaC FieldExponent.half = 1`. -/
theorem gammaC_half_eq_one : gammaC FieldExponent.half = 1 := by
  rw [FieldExponent.half_def, gammaC_ofComplex, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  exact div_self (Gamma_ne_zero_of_re_pos (by norm_num))

/-- Concrete evaluation witness: `gammaC ⟨5 / 4, 1⟩ = I * (Gamma (5 / 4) / Gamma (3 / 4))`. -/
theorem gammaC_five_fourths_one_fourth :
    gammaC ⟨5 / 4, 1⟩ = I * (Gamma (5 / 4) / Gamma (3 / 4)) := by
  rw [gammaC_eq_fst_div_of_diff_nonneg (by norm_num : (0 : ℤ) ≤ 1)]
  simp only [FieldExponent.snd_def, Int.cast_one, zpow_one]; congr 3; norm_num

/-- Odd-spin reflection sign witness: at `α = ⟨5 / 4, 1⟩` (`α.diff = 1`), `gammaC α` differs by a
sign from `I ^ (-α.diff) / π * Gamma α.fst * Gamma α.snd * sin (π * α.snd)`. -/
theorem gammaC_five_fourths_one_fourth_ne_neg_sin :
    gammaC ⟨5 / 4, 1⟩ ≠
      I ^ (-(⟨5 / 4, 1⟩ : FieldExponent).diff) / (π : ℂ) *
        Gamma (⟨5 / 4, 1⟩ : FieldExponent).fst *
        Gamma (⟨5 / 4, 1⟩ : FieldExponent).snd *
        sin ((π : ℂ) * (⟨5 / 4, 1⟩ : FieldExponent).snd) := by
  have hfst : ∀ m : ℕ, (⟨5 / 4, 1⟩ : FieldExponent).fst ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsnd : ∀ n : ℕ, (⟨5 / 4, 1⟩ : FieldExponent).snd ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [FieldExponent.snd_def, Int.cast_one, sub_re, one_re, neg_re, natCast_re] at hre
    norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsin := gammaC_eq_sin_reflection hfst hsnd
  have hne := gammaC_ne_zero_of_floor_mem_Ioo (α := ⟨5 / 4, 1⟩)
    (by rw [FieldExponent.floor_eq_fst_sub]; norm_num)
    (by rw [FieldExponent.floor_eq_fst_sub]; norm_num)
  intro heq
  have hneg :
      I ^ (-(⟨5 / 4, 1⟩ : FieldExponent).diff) / (π : ℂ) *
          Gamma (⟨5 / 4, 1⟩ : FieldExponent).fst *
          Gamma (⟨5 / 4, 1⟩ : FieldExponent).snd *
          sin ((π : ℂ) * (⟨5 / 4, 1⟩ : FieldExponent).snd) =
        -gammaC ⟨5 / 4, 1⟩ := by
    rw [hsin, show I ^ (-(⟨5 / 4, 1⟩ : FieldExponent).diff) =
      -I ^ (⟨5 / 4, 1⟩ : FieldExponent).diff by
        change I ^ (-1 : ℤ) = -(I ^ (1 : ℤ)); rw [zpow_neg, zpow_one, inv_I]]
    ring
  rw [hneg] at heq
  have h2 : (2 : ℂ) * gammaC ⟨5 / 4, 1⟩ = 0 := by
    rw [two_mul]; nth_rw 2 [heq]; ring
  exact hne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

end Complex

