module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonAlgebra
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonContour

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.DougallFiveFour

/-!
# Dougall Pole Summation and Full Parameter Reduction for the de Branges--Wilson Integral

This module combines the regularized Dougall `${}_5F_4(1)` summation
(`Hypergeometric.hasSum_dougallFiveFourRegularized`), the algebraic residue factorization and
trigonometric collapse (`WilsonAlgebra`), and the analytic continuation, reflection symmetry, and
discrete shift reduction (`WilsonContour`) to:

1. Evaluate the four double-indexed residue pole series on the generic open box
   `B = {c : Fin 4 → ℂ | ∀ k, ‖c k - ((2k + 1) - (1/8) * I)‖ < 1/16}` when `∑ i, u i = 0`,
   showing that their total sum equals `Complex.deBrangesWilsonRHSPos c u`.
2. Reduce the full regularized complex de Branges--Wilson integral identity on the entire balanced
   lower half-plane domain `Ω = {a | (∀ i, (a i).im < 0) ∧ -2 < ∑ i, (a i).im}` and for all
   integer shifts `u : Fin 4 → ℤ` to the contour residue limit on `B`.

All results are proved under standard Lean axioms.

## Main Declarations

* `Complex.summable_norm_wilsonPoleTerm_prod`, `Complex.hasSum_wilsonPoleTerm_prod`:
  absolute summability and closed-form Dougall evaluation of `wilsonPoleTerm c u k` on `ℕ × ℕ`
  for `c ∈ B` and `∑ i, u i = 0`.
* `Complex.summable_norm_wilsonPoleTerm_int_nat`, `Complex.hasSum_wilsonPoleTerm_slice`,
  `Complex.tsum_int_sum_wilsonPoleTerm_eq_rhsPos`:
  transport along `wilsonPoleEquiv` to `ℤ × ℕ`, slice summability, and identification of the total
  pole sum with `Complex.deBrangesWilsonRHSPos c u`.
* `Complex.deBrangesWilsonPos_eq_rhsPos_of_tendsto_poles`:
  full reduction of the regularized de Branges--Wilson identity for all `a ∈ Ω` and all
  `u : Fin 4 → ℤ` from the residue-limit hypothesis on `B`, via one-dimensional analytic
  continuation, downward shift induction on `∑ i, u i ≤ 0`, and `u ↦ -u` symmetry.
* `Complex.exists_wilsonBox_params`:
  concrete non-vacuity witness for the generic box and zero-sum integer parameter hypotheses.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Topology

/-! ### Section 1: Generic Box Geometry and Three-Element Erasure Helpers -/

section BoxHelpers

private noncomputable abbrev wilsonBoxCenter (k : Fin 4) : ℂ :=
  (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)

private lemma wilsonBox_re_bounds {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (k : Fin 4) :
    (2 * (k : ℕ) + 1 : ℝ) - 1 / 16 < (c k).re ∧ (c k).re < (2 * (k : ℕ) + 1 : ℝ) + 1 / 16 := by
  have hre : |(c k - wilsonBoxCenter k).re| < 1 / 16 :=
    lt_of_le_of_lt (Complex.abs_re_le_norm _) (hc k)
  have hval : (c k - wilsonBoxCenter k).re = (c k).re - (2 * (k : ℕ) + 1 : ℝ) := by
    simp [wilsonBoxCenter]
  rw [hval, abs_lt] at hre
  constructor <;> linarith

private lemma wilsonBox_im_bounds {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (k : Fin 4) :
    -(3 / 16 : ℝ) < (c k).im ∧ (c k).im < -(1 / 16 : ℝ) := by
  have him : |(c k - wilsonBoxCenter k).im| < 1 / 16 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) (hc k)
  have hval : (c k - wilsonBoxCenter k).im = (c k).im + 1 / 8 := by
    simp [wilsonBoxCenter]
  rw [hval, abs_lt] at him
  constructor <;> linarith

private lemma wilsonBox_re_add_ne_zero {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (i j : Fin 4) :
    (c i + c j).re ≠ 0 := by
  have hi := (wilsonBox_re_bounds hc i).1
  have hj := (wilsonBox_re_bounds hc j).1
  have h0i : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h0j : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rw [add_re]
  linarith

private lemma wilsonBox_re_sub_ne_zero {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) {i j : Fin 4} (hij : i ≠ j) :
    (c i - c j).re ≠ 0 := by
  have hi := wilsonBox_re_bounds hc i
  have hj := wilsonBox_re_bounds hc j
  rw [sub_re]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hstep : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · have hstep : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith

private lemma wilsonBox_re_sum_ne_zero {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) :
    (∑ i : Fin 4, c i).re ≠ 0 := by
  have hgt : ∀ i : Fin 4, (15 / 16 : ℝ) < (c i).re := fun i ↦ by
    have hi := (wilsonBox_re_bounds hc i).1
    have h0i : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith
  rw [re_sum]
  have hsum : (∑ i : Fin 4, (15 / 16 : ℝ)) < ∑ i : Fin 4, (c i).re :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hgt i)
  have hval : (∑ _ : Fin 4, (15 / 16 : ℝ)) = 15 / 4 := by norm_num
  linarith

private lemma wilsonBox_im_lt_zero {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (k : Fin 4) :
    (c k).im < 0 := by
  linarith [(wilsonBox_im_bounds hc k).2]

private lemma wilsonBox_neg_three_fourths_lt_im {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (k : Fin 4) :
    -(3 / 4 : ℝ) < (c k).im := by
  linarith [(wilsonBox_im_bounds hc k).1]

private lemma wilsonBox_neg_one_lt_sum_im {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) :
    -1 < ∑ i : Fin 4, (c i).im := by
  have hsum : (∑ _ : Fin 4, -(3 / 16 : ℝ)) < ∑ i : Fin 4, (c i).im :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ (wilsonBox_im_bounds hc i).1)
  have hval : (∑ _ : Fin 4, -(3 / 16 : ℝ)) = -(3 / 4 : ℝ) := by norm_num
  linarith

private lemma wilsonBox_one_sub_sum_alpha_re_pos {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (hu : ∑ i : Fin 4, u i = 0) :
    0 < (1 - ∑ i : Fin 4, wilsonAlpha c u i).re := by
  have hsum_u : (∑ i : Fin 4, (u i : ℝ)) = 0 := by exact_mod_cast hu
  have hre : (1 - ∑ i : Fin 4, wilsonAlpha c u i).re =
      1 + (∑ i : Fin 4, (c i).im) / 2 := by
    have hterm : ∀ i : Fin 4, (wilsonAlpha c u i).re = (u i : ℝ) / 2 - (c i).im / 2 := fun i ↦ by
      simp only [wilsonAlpha_apply, div_ofNat_re, add_re, intCast_re, mul_re, I_re, I_im, zero_mul,
        one_mul, zero_sub]
      ring
    rw [sub_re, one_re, re_sum, Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, hsum_u]
    ring
  rw [hre]
  linarith [wilsonBox_neg_one_lt_sum_im hc]

private lemma wilsonBox_one_sub_sum_alphaTilde_re_pos {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (hu : ∑ i : Fin 4, u i = 0) :
    0 < (1 - ∑ i : Fin 4, wilsonAlphaTilde c u i).re := by
  have hsum_u : (∑ i : Fin 4, (u i : ℝ)) = 0 := by exact_mod_cast hu
  have hre : (1 - ∑ i : Fin 4, wilsonAlphaTilde c u i).re =
      1 + (∑ i : Fin 4, (c i).im) / 2 := by
    have hterm : ∀ i : Fin 4, (wilsonAlphaTilde c u i).re = -(u i : ℝ) / 2 - (c i).im / 2 :=
      fun i ↦ by
        simp only [wilsonAlphaTilde_apply, div_ofNat_re, add_re, neg_re, intCast_re, mul_re, I_re,
          I_im, zero_mul, one_mul, zero_sub]
        ring
    rw [sub_re, one_re, re_sum, Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, hsum_u]
    ring
  rw [hre]
  linarith [wilsonBox_neg_one_lt_sum_im hc]

private lemma wilsonBox_sq_ne {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (u : Fin 4 → ℤ) :
    ((u 0 : ℂ) + I * c 0) ^ 2 ≠ ((u 1 : ℂ) + I * c 1) ^ 2 := by
  intro hsq
  have h0 := wilsonBox_re_bounds hc 0
  have h1 := wilsonBox_re_bounds hc 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have him := congrArg Complex.im hpos
    simp only [add_im, intCast_im, zero_add, mul_im, I_re, I_im, zero_mul, one_mul] at him
    linarith
  · have him := congrArg Complex.im hneg
    simp only [add_im, neg_im, intCast_im, zero_add, mul_im, I_re, I_im, zero_mul, one_mul] at him
    linarith

private def eraseTriple (k : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match k with
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

private lemma erase_fin4_eq (k : Fin 4) :
    Finset.univ.erase k =
      {(eraseTriple k).1, (eraseTriple k).2.1, (eraseTriple k).2.2} := by
  fin_cases k <;> decide

private lemma erase_fin4_offDiag_filter_eq (k : Fin 4) :
    (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2) =
      {((eraseTriple k).1, (eraseTriple k).2.1),
       ((eraseTriple k).1, (eraseTriple k).2.2),
       ((eraseTriple k).2.1, (eraseTriple k).2.2)} := by
  fin_cases k <;> decide

private lemma prod_erase_fin4 (k : Fin 4) (f : Fin 4 → ℂ) :
    ∏ j ∈ Finset.univ.erase k, f j =
      f (eraseTriple k).1 * f (eraseTriple k).2.1 * f (eraseTriple k).2.2 := by
  fin_cases k <;>
    simp [erase_fin4_eq, eraseTriple, mul_assoc]

private lemma prod_erase_offDiag_filter_fin4 (k : Fin 4) (f : Fin 4 → Fin 4 → ℂ) :
    ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2), f p.1 p.2 =
      f (eraseTriple k).1 (eraseTriple k).2.1 *
        f (eraseTriple k).1 (eraseTriple k).2.2 *
        f (eraseTriple k).2.1 (eraseTriple k).2.2 := by
  fin_cases k <;>
    simp [erase_fin4_offDiag_filter_eq, eraseTriple, mul_assoc]

private lemma sum_fin4_eq_eraseTriple (k : Fin 4) (f : Fin 4 → ℂ) :
    ∑ i : Fin 4, f i =
      f k + f (eraseTriple k).1 + f (eraseTriple k).2.1 + f (eraseTriple k).2.2 := by
  fin_cases k <;> simp [eraseTriple, Fin.sum_univ_four] <;> ring

private lemma dougall_factor_eq_regularizedTerm (α : Fin 4 → ℂ) (k : Fin 4) (n : ℕ) :
    ((2 * α k + 2 * (n : ℂ)) * (ascPochhammer ℂ n).eval (2 * α k) *
        ∏ j ∈ Finset.univ.erase k, (ascPochhammer ℂ n).eval (α j + α k)) *
      ((n.factorial : ℂ)⁻¹ *
        ∏ j ∈ Finset.univ.erase k, (Gamma (1 + α k - α j + (n : ℂ)))⁻¹) =
      Hypergeometric.dougallFiveFourRegularizedTerm (2 * α k)
        (α (eraseTriple k).1 + α k) (α (eraseTriple k).2.1 + α k)
        (α (eraseTriple k).2.2 + α k) n := by
  rw [prod_erase_fin4, prod_erase_fin4, Hypergeometric.dougallFiveFourRegularizedTerm_apply]
  have hsub : ∀ j : Fin 4,
      1 + 2 * α k - (α j + α k) + (n : ℂ) = 1 + α k - α j + (n : ℂ) := fun j ↦ by ring
  rw [hsub, hsub, hsub]
  ring

private lemma dougall_rhs_eq_closed_factor (α : Fin 4 → ℂ) (k : Fin 4) :
    Gamma (1 + 2 * α k - (α (eraseTriple k).1 + α k) - (α (eraseTriple k).2.1 + α k) -
        (α (eraseTriple k).2.2 + α k)) *
      (Gamma (2 * α k))⁻¹ *
      (Gamma (1 + 2 * α k - (α (eraseTriple k).1 + α k) - (α (eraseTriple k).2.1 + α k)))⁻¹ *
      (Gamma (1 + 2 * α k - (α (eraseTriple k).1 + α k) - (α (eraseTriple k).2.2 + α k)))⁻¹ *
      (Gamma (1 + 2 * α k - (α (eraseTriple k).2.1 + α k) - (α (eraseTriple k).2.2 + α k)))⁻¹ =
      Gamma (1 - ∑ i : Fin 4, α i) * (Gamma (2 * α k))⁻¹ *
        ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
          (Gamma (1 - α p.1 - α p.2))⁻¹ := by
  rw [prod_erase_offDiag_filter_fin4 k (fun i j ↦ (Gamma (1 - α i - α j))⁻¹),
    sum_fin4_eq_eraseTriple k]
  have h0 : 1 + 2 * α k - (α (eraseTriple k).1 + α k) - (α (eraseTriple k).2.1 + α k) -
      (α (eraseTriple k).2.2 + α k) =
      1 - (α k + α (eraseTriple k).1 + α (eraseTriple k).2.1 + α (eraseTriple k).2.2) := by ring
  have h12 : 1 + 2 * α k - (α (eraseTriple k).1 + α k) - (α (eraseTriple k).2.1 + α k) =
      1 - α (eraseTriple k).1 - α (eraseTriple k).2.1 := by ring
  have h13 : 1 + 2 * α k - (α (eraseTriple k).1 + α k) - (α (eraseTriple k).2.2 + α k) =
      1 - α (eraseTriple k).1 - α (eraseTriple k).2.2 := by ring
  have h23 : 1 + 2 * α k - (α (eraseTriple k).2.1 + α k) - (α (eraseTriple k).2.2 + α k) =
      1 - α (eraseTriple k).2.1 - α (eraseTriple k).2.2 := by ring
  rw [h0, h12, h13, h23]
  ring

private lemma wilsonPoleTerm_eq_prefactor_mul_dougall {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (k : Fin 4) (m mt : ℕ) :
    wilsonPoleTerm c u k m mt =
      wilsonPolePrefactor c u k *
        Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlpha c u k)
          (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k)
          (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k)
          (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k) mt *
        Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlphaTilde c u k)
          (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k)
          (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k)
          (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k) m := by
  rw [wilsonPoleTerm_eq_mul_regularizedDougall c u (wilsonBox_re_add_ne_zero hc)
      (fun _ _ hij ↦ wilsonBox_re_sub_ne_zero hc hij) k m mt,
    dougall_factor_eq_regularizedTerm (wilsonAlpha c u) k mt,
    dougall_factor_eq_regularizedTerm (wilsonAlphaTilde c u) k m]

private lemma dougall_alpha_re_pos {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (hu : ∑ i : Fin 4, u i = 0)
    (k : Fin 4) :
    0 < (1 + 2 * wilsonAlpha c u k -
      (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k) -
      (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k) -
      (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k)).re := by
  have heq : 1 + 2 * wilsonAlpha c u k -
      (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k) -
      (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k) -
      (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k) =
      1 - ∑ i : Fin 4, wilsonAlpha c u i := by
    rw [sum_fin4_eq_eraseTriple k]; ring
  rw [heq]
  exact wilsonBox_one_sub_sum_alpha_re_pos hc hu

private lemma dougall_alphaTilde_re_pos {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (hu : ∑ i : Fin 4, u i = 0)
    (k : Fin 4) :
    0 < (1 + 2 * wilsonAlphaTilde c u k -
      (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k) -
      (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k) -
      (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k)).re := by
  have heq : 1 + 2 * wilsonAlphaTilde c u k -
      (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k) -
      (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k) -
      (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k) =
      1 - ∑ i : Fin 4, wilsonAlphaTilde c u i := by
    rw [sum_fin4_eq_eraseTriple k]; ring
  rw [heq]
  exact wilsonBox_one_sub_sum_alphaTilde_re_pos hc hu

end BoxHelpers

/-! ### Section 2: Dougall Evaluation of the Four Pole Series on the Generic Box -/

section DougallEvaluation

/-- Absolute summability on `ℕ × ℕ` of the `k`-th residue pole family for parameters `c` in the
generic open box `B` and zero-sum integer indices `u`. -/
theorem summable_norm_wilsonPoleTerm_prod {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (hu : ∑ i : Fin 4, u i = 0) (k : Fin 4) :
    Summable (fun p : ℕ × ℕ ↦ ‖wilsonPoleTerm c u k p.1 p.2‖) := by
  have hf := Hypergeometric.summable_norm_dougallFiveFourRegularized
    (dougall_alpha_re_pos hc hu k)
  have hg := Hypergeometric.summable_norm_dougallFiveFourRegularized
    (dougall_alphaTilde_re_pos hc hu k)
  have hprod : Summable (fun p : ℕ × ℕ ↦
      ‖Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlphaTilde c u k)
        (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k)
        (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k)
        (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k) p.1‖ *
      ‖Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlpha c u k)
        (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k)
        (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k)
        (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k) p.2‖) :=
    hg.mul_of_nonneg hf (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  convert hprod.mul_left ‖wilsonPolePrefactor c u k‖ using 1
  ext p
  rw [wilsonPoleTerm_eq_prefactor_mul_dougall hc k p.1 p.2, norm_mul, norm_mul]
  ring

/-- Exact closed-form evaluation of the double series of `wilsonPoleTerm c u k` on `ℕ × ℕ` via
two regularized Dougall `${}_5F_4(1)` summations. -/
theorem hasSum_wilsonPoleTerm_prod {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (hu : ∑ i : Fin 4, u i = 0) (k : Fin 4) :
    HasSum (fun p : ℕ × ℕ ↦ wilsonPoleTerm c u k p.1 p.2) (wilsonClosedTerm c u k) := by
  have hsn := summable_norm_wilsonPoleTerm_prod hc hu k
  have hs : Summable (fun p : ℕ × ℕ ↦ wilsonPoleTerm c u k p.1 p.2) := hsn.of_norm
  have htsum_f := (Hypergeometric.hasSum_dougallFiveFourRegularized
    (dougall_alpha_re_pos hc hu k)).tsum_eq
  have htsum_g := (Hypergeometric.hasSum_dougallFiveFourRegularized
    (dougall_alphaTilde_re_pos hc hu k)).tsum_eq
  suffices hval : (∑' p : ℕ × ℕ, wilsonPoleTerm c u k p.1 p.2) = wilsonClosedTerm c u k by
    exact hval ▸ hs.hasSum
  rw [hs.tsum_prod]
  calc
    (∑' m : ℕ, ∑' mt : ℕ, wilsonPoleTerm c u k m mt)
      = ∑' m : ℕ, ∑' mt : ℕ,
          (wilsonPolePrefactor c u k *
            Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlphaTilde c u k)
              (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k)
              (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k)
              (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k) m) *
          Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlpha c u k)
            (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k)
            (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k)
            (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k) mt := by
        refine tsum_congr fun m ↦ tsum_congr fun mt ↦ ?_
        rw [wilsonPoleTerm_eq_prefactor_mul_dougall hc k m mt]
        ring
    _ = ∑' m : ℕ,
          (wilsonPolePrefactor c u k *
            (∑' mt : ℕ, Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlpha c u k)
              (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k)
              (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k)
              (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k) mt)) *
          Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlphaTilde c u k)
            (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k)
            (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k)
            (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k) m := by
        refine tsum_congr fun m ↦ ?_
        rw [tsum_mul_left]
        ring
    _ = wilsonPolePrefactor c u k *
          (∑' mt : ℕ, Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlpha c u k)
            (wilsonAlpha c u (eraseTriple k).1 + wilsonAlpha c u k)
            (wilsonAlpha c u (eraseTriple k).2.1 + wilsonAlpha c u k)
            (wilsonAlpha c u (eraseTriple k).2.2 + wilsonAlpha c u k) mt) *
          (∑' m : ℕ, Hypergeometric.dougallFiveFourRegularizedTerm (2 * wilsonAlphaTilde c u k)
            (wilsonAlphaTilde c u (eraseTriple k).1 + wilsonAlphaTilde c u k)
            (wilsonAlphaTilde c u (eraseTriple k).2.1 + wilsonAlphaTilde c u k)
            (wilsonAlphaTilde c u (eraseTriple k).2.2 + wilsonAlphaTilde c u k) m) := by
        rw [tsum_mul_left]
    _ = wilsonClosedTerm c u k := by
        rw [htsum_f, htsum_g, dougall_rhs_eq_closed_factor, dougall_rhs_eq_closed_factor,
          wilsonClosedTerm_apply]

/-- Absolute summability of the `k`-th residue pole family on `ℤ × ℕ` obtained by transporting
along `wilsonPoleEquiv (u k)`. -/
theorem summable_norm_wilsonPoleTerm_int_nat {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (hu : ∑ i : Fin 4, u i = 0) (k : Fin 4) :
    Summable (fun p : ℤ × ℕ ↦
      ‖wilsonPoleTerm c u k (wilsonPoleM (u k - p.1) p.2) (wilsonPoleMt (u k - p.1) p.2)‖) := by
  have hcomp := (summable_norm_wilsonPoleTerm_prod hc hu k).comp_injective
    (wilsonPoleEquiv (u k)).injective
  simp only [Function.comp_def, wilsonPoleEquiv_apply] at hcomp
  exact hcomp

/-- Convergence of each fixed-`y` radial pole sum `∑' r : ℕ, wilsonPoleTerm c u k ...` for
`c ∈ B` and `∑ i, u i = 0`. -/
theorem hasSum_wilsonPoleTerm_slice {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (hu : ∑ i : Fin 4, u i = 0) (k : Fin 4) (y : ℤ) :
    HasSum
      (fun r : ℕ ↦ wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))
      (∑' r : ℕ, wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)) :=
  ((summable_norm_wilsonPoleTerm_int_nat hc hu k).comp_injective
    (Prod.mk_right_injective y)).of_norm.hasSum

/-- Total evaluation of the four residue pole families summed over `y : ℤ`, `k : Fin 4`, and
`r : ℕ`, matching `Complex.deBrangesWilsonRHSPos c u` on `B` when `∑ i, u i = 0`. -/
theorem tsum_int_sum_wilsonPoleTerm_eq_rhsPos {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (hu : ∑ i : Fin 4, u i = 0) :
    (∑' y : ℤ, ∑ k : Fin 4, ∑' r : ℕ,
        wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)) =
      deBrangesWilsonRHSPos c u := by
  have hs_y : ∀ k : Fin 4, Summable (fun y : ℤ ↦ ∑' r : ℕ,
      wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)) := fun k ↦ by
    have hnorm_prod := summable_norm_wilsonPoleTerm_int_nat hc hu k
    exact Summable.of_norm_bounded hnorm_prod.prod (fun y ↦
      norm_tsum_le_tsum_norm (hnorm_prod.comp_injective (Prod.mk_right_injective y)))
  rw [Summable.tsum_finsetSum (fun k _ ↦ hs_y k)]
  have hterm : ∀ k : Fin 4,
      (∑' y : ℤ, ∑' r : ℕ,
        wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)) =
        wilsonClosedTerm c u k := fun k ↦ by
    have hprod : Summable (fun p : ℤ × ℕ ↦
        wilsonPoleTerm c u k (wilsonPoleM (u k - p.1) p.2) (wilsonPoleMt (u k - p.1) p.2)) :=
      (summable_norm_wilsonPoleTerm_int_nat hc hu k).of_norm
    rw [← hprod.tsum_prod]
    have hequiv : (∑' p : ℤ × ℕ,
        wilsonPoleTerm c u k (wilsonPoleM (u k - p.1) p.2) (wilsonPoleMt (u k - p.1) p.2)) =
        ∑' q : ℕ × ℕ, wilsonPoleTerm c u k q.1 q.2 := by
      have h := (wilsonPoleEquiv (u k)).tsum_eq (fun q : ℕ × ℕ ↦ wilsonPoleTerm c u k q.1 q.2)
      simp only [wilsonPoleEquiv_apply] at h
      exact h
    rw [hequiv, (hasSum_wilsonPoleTerm_prod hc hu k).tsum_eq]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k),
    sum_wilsonClosedTerm_eq_rhsPos c u (wilsonBox_re_add_ne_zero hc)
      (fun _ _ hij ↦ wilsonBox_re_sub_ne_zero hc hij) (wilsonBox_re_sum_ne_zero hc),
    deBrangesWilsonRHSPos_apply]

end DougallEvaluation

/-! ### Section 3: Analytic Continuation and Full `u`-Shift Induction -/

section FullReduction

private lemma tendsto_wilsonPoleCount_atTop (d : ℤ) :
    Tendsto
      (fun N : ℕ ↦ if d.natAbs ≤ 2 * N then (2 * N - d.natAbs) / 2 + 1 else 0)
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M + d.natAbs, fun N hN ↦ ?_⟩
  have hle : d.natAbs ≤ 2 * N := by omega
  simp only [hle, ↓reduceIte]
  omega

private lemma deBrangesWilsonPos_eq_rhsPos_zero_sum_on_box
    (htend : ∀ (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ),
      (∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) →
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑ k : Fin 4,
            ∑ r ∈ Finset.range
              (if (u k - y).natAbs ≤ 2 * N then (2 * N - (u k - y).natAbs) / 2 + 1 else 0),
              wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))
        Filter.atTop
        (nhds (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ))))
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hc : ∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) (hu : ∑ i : Fin 4, u i = 0) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)) =
      deBrangesWilsonRHSPos c u := by
  have hy_eq : ∀ y : ℤ,
      (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)) =
        ∑ k : Fin 4, ∑' r : ℕ,
          wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r) := fun y ↦ by
    have hlim_sum : Tendsto
        (fun N : ℕ ↦
          ∑ k : Fin 4,
            ∑ r ∈ Finset.range
              (if (u k - y).natAbs ≤ 2 * N then (2 * N - (u k - y).natAbs) / 2 + 1 else 0),
              wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))
        atTop
        (𝓝 (∑ k : Fin 4, ∑' r : ℕ,
          wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))) :=
      tendsto_finsetSum Finset.univ fun k _ ↦
        (hasSum_wilsonPoleTerm_slice hc hu k y).tendsto_sum_nat.comp
          (tendsto_wilsonPoleCount_atTop (u k - y))
    exact tendsto_nhds_unique (htend c u y hc) hlim_sum
  rw [tsum_congr hy_eq]
  exact tsum_int_sum_wilsonPoleTerm_eq_rhsPos hc hu

private lemma deBrangesWilsonPos_eq_of_eq_on_box {u : Fin 4 → ℤ}
    (hbox : ∀ c : Fin 4 → ℂ, (∀ k : Fin 4, ‖c k - wilsonBoxCenter k‖ < 1 / 16) →
      (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)) =
        deBrangesWilsonRHSPos c u)
    {a : Fin 4 → ℂ} (ha : ∀ i : Fin 4, (a i).im < 0) (hbal : -2 < ∑ i : Fin 4, (a i).im) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) =
      deBrangesWilsonRHSPos a u := by
  have hb : ∀ i : Fin 4, (wilsonBoxCenter i).im < 0 := fun i ↦ by
    simp [wilsonBoxCenter]
  have hbbal : -2 < ∑ i : Fin 4, (wilsonBoxCenter i).im := by
    simp [wilsonBoxCenter]
    norm_num
  exact deBrangesWilson_eq_of_eq_on_ball (b := wilsonBoxCenter) (r := 1 / 16)
    (by norm_num) hb hbbal (fun c hc _ _ ↦ hbox c hc) ha hbal

private lemma deBrangesWilsonPos_eq_rhsPos_neg_nat_sum
    (htend : ∀ (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ),
      (∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) →
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑ k : Fin 4,
            ∑ r ∈ Finset.range
              (if (u k - y).natAbs ≤ 2 * N then (2 * N - (u k - y).natAbs) / 2 + 1 else 0),
              wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))
        Filter.atTop
        (nhds (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)))) :
    ∀ (n : ℕ) (u : Fin 4 → ℤ), ∑ i : Fin 4, u i = -(n : ℤ) →
      ∀ {a : Fin 4 → ℂ}, (∀ i : Fin 4, (a i).im < 0) → -2 < ∑ i : Fin 4, (a i).im →
      (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) =
        deBrangesWilsonRHSPos a u := by
  intro n
  induction n with
  | zero =>
    intro u hu a ha hbal
    have hu0 : ∑ i : Fin 4, u i = 0 := by simpa using hu
    exact deBrangesWilsonPos_eq_of_eq_on_box
      (fun c hc ↦ deBrangesWilsonPos_eq_rhsPos_zero_sum_on_box htend hc hu0) ha hbal
  | succ n ih =>
    intro u hu a ha hbal
    refine deBrangesWilsonPos_eq_of_eq_on_box (fun c hc ↦ ?_) ha hbal
    have hbal_c : -1 < ∑ i : Fin 4, (c i).im := wilsonBox_neg_one_lt_sum_im hc
    have h0 : (∑' y : ℤ, ∫ z : ℝ,
          deBrangesWilsonIntegrandPos (Function.update c 0 (c 0 - I))
            (Function.update u 0 (u 0 + 1)) y (z : ℂ)) =
        deBrangesWilsonRHSPos (Function.update c 0 (c 0 - I))
          (Function.update u 0 (u 0 + 1)) := by
      have hu0 : ∑ i : Fin 4, Function.update u 0 (u 0 + 1) i = -(n : ℤ) := by
        have hsum : ∑ i : Fin 4, Function.update u 0 (u 0 + 1) i = (∑ i : Fin 4, u i) + 1 := by
          simp [Fin.sum_univ_four]; ring
        rw [hsum, hu]; push_cast; ring
      have hc0_im : ∀ i : Fin 4, (Function.update c 0 (c 0 - I) i).im < 0 := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp only [Function.update_self, sub_im, I_im]
          linarith [wilsonBox_im_lt_zero hc 0]
        · simp [hi, wilsonBox_im_lt_zero hc i]
      have hc0_bal : -2 < ∑ i : Fin 4, (Function.update c 0 (c 0 - I) i).im := by
        have hsum : ∑ i : Fin 4, (Function.update c 0 (c 0 - I) i).im =
            (∑ i : Fin 4, (c i).im) - 1 := by
          simp [Fin.sum_univ_four]; ring
        linarith
      exact ih _ hu0 hc0_im hc0_bal
    have h1 : (∑' y : ℤ, ∫ z : ℝ,
          deBrangesWilsonIntegrandPos (Function.update c 1 (c 1 - I))
            (Function.update u 1 (u 1 + 1)) y (z : ℂ)) =
        deBrangesWilsonRHSPos (Function.update c 1 (c 1 - I))
          (Function.update u 1 (u 1 + 1)) := by
      have hu1 : ∑ i : Fin 4, Function.update u 1 (u 1 + 1) i = -(n : ℤ) := by
        have hsum : ∑ i : Fin 4, Function.update u 1 (u 1 + 1) i = (∑ i : Fin 4, u i) + 1 := by
          simp [Fin.sum_univ_four]; ring
        rw [hsum, hu]; push_cast; ring
      have hc1_im : ∀ i : Fin 4, (Function.update c 1 (c 1 - I) i).im < 0 := fun i ↦ by
        by_cases hi : i = 1
        · subst hi; simp only [Function.update_self, sub_im, I_im]
          linarith [wilsonBox_im_lt_zero hc 1]
        · simp [hi, wilsonBox_im_lt_zero hc i]
      have hc1_bal : -2 < ∑ i : Fin 4, (Function.update c 1 (c 1 - I) i).im := by
        have hsum : ∑ i : Fin 4, (Function.update c 1 (c 1 - I) i).im =
            (∑ i : Fin 4, (c i).im) - 1 := by
          simp [Fin.sum_univ_four]; ring
        linarith
      exact ih _ hu1 hc1_im hc1_bal
    exact deBrangesWilson_shift_step (wilsonBox_neg_three_fourths_lt_im hc)
      (wilsonBox_im_lt_zero hc) hbal_c (wilsonBox_sq_ne hc u) h0 h1

/-- **Full reduction of the regularized complex de Branges--Wilson integral**:
if the finite pole sums on the generic open box `B` converge to the line integral
`∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)`, then the identity
`∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ) = deBrangesWilsonRHSPos a u`
holds for every `a : Fin 4 → ℂ` in the balanced lower half-plane domain `Ω` and every integer
parameter tuple `u : Fin 4 → ℤ`. -/
theorem deBrangesWilsonPos_eq_rhsPos_of_tendsto_poles
    (htend : ∀ (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ),
      (∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) →
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑ k : Fin 4,
            ∑ r ∈ Finset.range
              (if (u k - y).natAbs ≤ 2 * N then (2 * N - (u k - y).natAbs) / 2 + 1 else 0),
              wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))
        Filter.atTop
        (nhds (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ))))
    {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha : ∀ i : Fin 4, (a i).im < 0)
    (hbal : -2 < ∑ i : Fin 4, (a i).im) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) =
      deBrangesWilsonRHSPos a u := by
  by_cases hle : ∑ i : Fin 4, u i ≤ 0
  · refine deBrangesWilsonPos_eq_rhsPos_neg_nat_sum htend (-(∑ i : Fin 4, u i)).toNat u ?_ ha hbal
    omega
  · have hneg := deBrangesWilson_neg_u (a := a) u
    rw [← hneg.1, ← hneg.2]
    refine deBrangesWilsonPos_eq_rhsPos_neg_nat_sum htend (∑ i : Fin 4, u i).toNat (-u) ?_ ha hbal
    have hsum : ∑ i : Fin 4, (-u) i = -(∑ i : Fin 4, u i) := by
      simp [Finset.sum_neg_distrib]
    rw [hsum]
    omega

end FullReduction

/-! ### Section 4: Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness showing that the generic box `B` and zero-sum integer condition
`∑ i, u i = 0` are jointly satisfiable with nontrivial integer indices. -/
theorem exists_wilsonBox_params :
    ∃ (c : Fin 4 → ℂ) (u : Fin 4 → ℤ),
      (∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) ∧
      ∑ i : Fin 4, u i = 0 := by
  refine ⟨wilsonBoxCenter, ![1, -1, 2, -2], fun k ↦ ?_, by decide⟩
  simp [wilsonBoxCenter]

end Witness

end Complex

end
