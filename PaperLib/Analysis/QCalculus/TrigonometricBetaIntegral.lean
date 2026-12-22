module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.QCalculus.TrigonometricBetaShift
import PaperLib.Analysis.QCalculus.TrigonometricBetaZero
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# The $S^2 \times S^1$ Trigonometric Beta Integral and Askey--Wilson $q = 0$ Evaluation

This module formalizes the $S^2 \times S^1$ trigonometric beta integral (the $q$-binomial /
supersymmetric index identity of Gahramanov and Rosengren):

1. Exact definitions `QCalculus.trigonometricBetaIntegrand`, `QCalculus.trigonometricBetaTerm`,
   and `QCalculus.trigonometricBetaRHS` on $\mathbb{C}$ using `TauCeti.qPochhammerInf` and
   integer powers of $q^{1/2}$ avoiding branch-cut discontinuities.
2. **Joint non-vacuity witness** (`QCalculus.exists_trigonometricBetaIntegral_hypotheses`),
   verifying joint satisfiability of all hypotheses and non-vanishing of the right-hand side at
   $q = 1/4$, $a_j = 4/5$, $u = 0$.
3. **Classical $q = 0$ Askey--Wilson residue base case** (`QCalculus.trigonometricBetaZeroLHS`,
   `QCalculus.trigonometricBetaZeroRHS`, `QCalculus.trigonometricBetaZero_eq`), proved via the
   circle residue theorem
   `TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg` and
   `TauCeti.Contour.residue_div_sub_pow_of_analyticAt`.
4. **Balancing-condition sharpness counterexample**
   (`QCalculus.not_trigonometricBetaIntegral_of_norm_prod_le`), exhibiting $q = 1/4$,
   $a = (3/5, 3/5, 3/5, 1/2)$, $u = 0$ where every other hypothesis holds and
   $\lVert \prod_j a_j \rVert \le \lVert q \rVert$, yet the bilateral sum diverges and differs
   from the nonzero right-hand side.
5. **Main theorem** (`QCalculus.trigonometricBetaIntegral_s2s1`): Gahramanov and Rosengren (2016),
   Eq. (2.1), proved from `PaperLib.Analysis.QCalculus.TrigonometricBetaKernel`,
   `PaperLib.Analysis.QCalculus.TrigonometricBetaShift`, and
   `PaperLib.Analysis.QCalculus.TrigonometricBetaZero`.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace QCalculus

/-! ### Trigonometric Beta Integral Definitions and API -/

section Definitions

/-- The $y$-th contour integrand of the $S^2 \times S^1$ trigonometric beta integral in the
variable $z \in \mathbb{C}$ with parameters $q \in \mathbb{C}$, $a \in \mathbb{C}^4$, and
magnetic fluxes $u \in \mathbb{Z}^4$. -/
noncomputable def trigonometricBetaIntegrand (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) (z : ℂ) : ℂ :=
  ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
    ∏ j : Fin 4,
      (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + y) / (a j * z)) q *
        TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y) * z / a j) q) /
      (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + y) * a j * z) q *
        TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j - y) * a j / z) q)

/-- Pointwise evaluation formula for `QCalculus.trigonometricBetaIntegrand`. -/
theorem trigonometricBetaIntegrand_apply (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) (z : ℂ) :
    trigonometricBetaIntegrand q a u y z =
      ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
        ∏ j : Fin 4,
          (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + y) / (a j * z)) q *
            TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y) * z / a j) q) /
          (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + y) * a j * z) q *
            TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j - y) * a j / z) q) := by
  rw [trigonometricBetaIntegrand]

/-- Unapplied defining equality for `QCalculus.trigonometricBetaIntegrand`. -/
theorem trigonometricBetaIntegrand_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) :
    trigonometricBetaIntegrand q a u y = fun z ↦
      ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
        ∏ j : Fin 4,
          (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + y) / (a j * z)) q *
            TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y) * z / a j) q) /
          (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + y) * a j * z) q *
            TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j - y) * a j / z) q) := by
  ext z
  exact trigonometricBetaIntegrand_apply q a u y z

/-- The $y$-th unit-circle contour integral summand of the $S^2 \times S^1$ trigonometric beta
integral. -/
noncomputable def trigonometricBetaTerm (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) : ℂ :=
  (4 * Real.pi * Complex.I)⁻¹ *
    circleIntegral (fun z ↦ z⁻¹ * trigonometricBetaIntegrand q a u y z) 0 1

/-- Defining equality for `QCalculus.trigonometricBetaTerm`. -/
theorem trigonometricBetaTerm_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) :
    trigonometricBetaTerm q a u y =
      (4 * Real.pi * Complex.I)⁻¹ *
        circleIntegral (fun z ↦ z⁻¹ * trigonometricBetaIntegrand q a u y z) 0 1 := by
  rw [trigonometricBetaTerm]

/-- The closed-form infinite $q$-Pochhammer product on the right-hand side of the
Gahramanov--Rosengren $S^2 \times S^1$ trigonometric beta integral. -/
noncomputable def trigonometricBetaRHS (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) : ℂ :=
  (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) * ∏ i : Fin 4, a i) q /
    TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q) *
    ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j,
      (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + u k) / (a j * a k)) q /
        TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q)

/-- Defining equality for `QCalculus.trigonometricBetaRHS`. -/
theorem trigonometricBetaRHS_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    trigonometricBetaRHS q a u =
      (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) * ∏ i : Fin 4, a i) q /
        TauCeti.qPochhammerInf
          (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q) *
        ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j,
          (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + u k) / (a j * a k)) q /
            TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q) := by
  rw [trigonometricBetaRHS]

end Definitions

/-! ### Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness for `QCalculus.trigonometricBetaIntegral_s2s1`: at $q = 1 / 4$,
$a = (4 / 5, 4 / 5, 4 / 5, 4 / 5)$, and $u = (0, 0, 0, 0)$, all hypotheses of the trigonometric
beta integral hold simultaneously and `QCalculus.trigonometricBetaRHS q a u ≠ 0`. -/
theorem exists_trigonometricBetaIntegral_hypotheses :
    ∃ (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ),
      q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ j : Fin 4, ‖a j‖ < 1) ∧ (∀ j : Fin 4, a j ≠ 0) ∧
      ‖q‖ < ‖∏ j : Fin 4, a j‖ ∧
      TauCeti.qPochhammerInf
        (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0 ∧
      (∀ j k : Fin 4, j < k →
        TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q ≠ 0) ∧
      trigonometricBetaRHS q a u ≠ 0 := by
  let q : ℂ := 1 / 4
  let a : Fin 4 → ℂ := fun _ ↦ 4 / 5
  let u : Fin 4 → ℤ := fun _ ↦ 0
  have hq₀ : q ≠ 0 := by norm_num [q]
  have hq₁ : ‖q‖ < 1 := by norm_num [q]
  have ha : ∀ j : Fin 4, ‖a j‖ < 1 := fun _ ↦ by norm_num [a]
  have ha₀ : ∀ j : Fin 4, a j ≠ 0 := fun _ ↦ by norm_num [a]
  have hprod : ∏ j : Fin 4, a j = 256 / 625 := by
    simp [a]
    norm_num
  have hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖ := by
    rw [hprod]
    norm_num [q]
  have hsum_u : ∑ i : Fin 4, u i = 0 := by simp [u]
  have hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0 := by
    rw [hsum_u, hprod, zpow_zero, mul_one]
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
    norm_num [q]
  have hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q ≠ 0 := by
    intro j k _
    simp only [u, add_zero, zpow_zero, one_mul]
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
    norm_num [a]
  have hrhs_ne : trigonometricBetaRHS q a u ≠ 0 := by
    have hden_sum' : TauCeti.qPochhammerInf (q / (256 / 625)) q ≠ 0 := by
      simpa [hsum_u, hprod] using hden_sum
    rw [trigonometricBetaRHS_def, hsum_u, hprod, zpow_zero, one_mul, mul_one]
    refine mul_ne_zero (div_ne_zero ?_ hden_sum') ?_
    · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
      norm_num
    · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      simp only [u, add_zero, zpow_zero, mul_one, one_mul]
      refine div_ne_zero ?_ ?_
      · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
        norm_num [q, a]
      · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
        norm_num [a]
  exact ⟨q, a, u, hq₀, hq₁, ha, ha₀, hbal, hden_sum, hden_pair, hrhs_ne⟩

end NonVacuity

/-! ### Classical $q = 0$ Askey--Wilson Residue Base Case -/

section ZeroLimit

/-- The unit-circle contour integral on the left-hand side of the classical $q = 0$ Askey--Wilson
trigonometric beta evaluation. -/
noncomputable def trigonometricBetaZeroLHS (a : Fin 4 → ℂ) : ℂ :=
  (4 * Real.pi * Complex.I)⁻¹ *
    circleIntegral (fun z ↦ z⁻¹ * (((1 - z ^ 2) * (1 - z ^ (-2 : ℤ))) /
      ∏ j : Fin 4, ((1 - a j * z) * (1 - a j / z)))) 0 1

/-- Defining equality for `QCalculus.trigonometricBetaZeroLHS`. -/
theorem trigonometricBetaZeroLHS_def (a : Fin 4 → ℂ) :
    trigonometricBetaZeroLHS a =
      (4 * Real.pi * Complex.I)⁻¹ *
        circleIntegral (fun z ↦ z⁻¹ * (((1 - z ^ 2) * (1 - z ^ (-2 : ℤ))) /
          ∏ j : Fin 4, ((1 - a j * z) * (1 - a j / z)))) 0 1 := by
  rw [trigonometricBetaZeroLHS]

/-- The rational closed form on the right-hand side of the classical $q = 0$ Askey--Wilson
trigonometric beta evaluation. -/
noncomputable def trigonometricBetaZeroRHS (a : Fin 4 → ℂ) : ℂ :=
  (1 - ∏ j : Fin 4, a j) / ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, (1 - a j * a k)

/-- Defining equality for `QCalculus.trigonometricBetaZeroRHS`. -/
theorem trigonometricBetaZeroRHS_def (a : Fin 4 → ℂ) :
    trigonometricBetaZeroRHS a =
      (1 - ∏ j : Fin 4, a j) / ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, (1 - a j * a k) := by
  rw [trigonometricBetaZeroRHS]

private lemma trigonometricBetaZero_integrand_eq {a : Fin 4 → ℂ} {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ * (((1 - z ^ 2) * (1 - z ^ (-2 : ℤ))) /
        ∏ j : Fin 4, ((1 - a j * z) * (1 - a j / z))) =
      (-z * (1 - z ^ 2) ^ 2) / ∏ j : Fin 4, ((1 - a j * z) * (z - a j)) := by
  have hnum : z⁻¹ * ((1 - z ^ 2) * (1 - z ^ (-2 : ℤ))) =
      (-z * (1 - z ^ 2) ^ 2) / z ^ 4 := by
    have hz2 : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    rw [hz2]
    field_simp [hz]
    ring
  have hden : (∏ j : Fin 4, ((1 - a j * z) * (1 - a j / z))) =
      (∏ j : Fin 4, ((1 - a j * z) * (z - a j))) / z ^ 4 := by
    have hfac : ∀ j : Fin 4, (1 - a j * z) * (1 - a j / z) = ((1 - a j * z) * (z - a j)) / z :=
      fun j ↦ by field_simp [hz]
    simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  rw [mul_div_assoc', hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 4 hz)]

private lemma trigonometricBetaZero_alg {a : Fin 4 → ℂ}
    (ha_pair : ∀ j k : Fin 4, 1 - a j * a k ≠ 0)
    (hinj : Function.Injective a) :
    (1 / 2 : ℂ) * ∑ i : Fin 4,
      ((-a i * (1 - a i ^ 2) ^ 2) /
        ((∏ j : Fin 4, (1 - a j * a i)) * ∏ j ∈ Finset.univ.erase i, (a i - a j))) =
      (1 - ∏ j : Fin 4, a j) / ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, (1 - a j * a k) := by
  have hterm : ∀ i : Fin 4,
      (-a i * (1 - a i ^ 2) ^ 2) /
        ((∏ j : Fin 4, (1 - a j * a i)) * ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      (-a i * (1 - a i ^ 2)) /
        ((∏ j ∈ Finset.univ.erase i, (1 - a j * a i)) *
          ∏ j ∈ Finset.univ.erase i, (a i - a j)) := by
    intro i
    have hi_sq : 1 - a i * a i ≠ 0 := ha_pair i i
    have hsplit : (∏ j : Fin 4, (1 - a j * a i)) =
        (1 - a i * a i) * ∏ j ∈ Finset.univ.erase i, (1 - a j * a i) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - a j * a i) (Finset.mem_univ i)).symm
    rw [hsplit, sq, sq]
    have h1 : 1 - a i * a i ≠ 0 := hi_sq
    field_simp [h1]
  simp_rw [hterm]
  have hne : ∀ i j : Fin 4, i ≠ j → a i - a j ≠ 0 :=
    fun i j hij ↦ sub_ne_zero.mpr (hinj.ne hij)
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  have hi0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hi1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hi2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hi3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [Fin.sum_univ_four,
    Fin.prod_univ_four (f := fun j ↦ ∏ k ∈ Finset.Ioi j, (1 - a j * a k)),
    Fin.prod_univ_four (f := a)]
  simp only [he0, he1, he2, he3, hi0, hi1, hi2, hi3, Finset.prod_insert,
    Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton, Finset.prod_empty,
    mul_one, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true]
  field_simp [ha_pair 0 1, ha_pair 0 2, ha_pair 0 3, ha_pair 1 2, ha_pair 1 3, ha_pair 2 3,
    ha_pair 1 0, ha_pair 2 0, ha_pair 2 1, ha_pair 3 0, ha_pair 3 1, ha_pair 3 2,
    hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
    hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide),
    hne 2 0 (by decide), hne 2 1 (by decide), hne 2 3 (by decide),
    hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
  ring

/-- **Classical $q = 0$ Askey--Wilson residue base case**: when $\lVert a_j \rVert < 1$ for each
$j \in \mathrm{Fin}\ 4$ and $a$ is injective, the $q = 0$ unit-circle contour integral equals
$(1 - a_0 a_1 a_2 a_3) / \prod_{0 \le j < k \le 3} (1 - a_j a_k)$. -/
theorem trigonometricBetaZero_eq {a : Fin 4 → ℂ} (ha : ∀ j : Fin 4, ‖a j‖ < 1)
    (hinj : Function.Injective a) :
    trigonometricBetaZeroLHS a = trigonometricBetaZeroRHS a := by
  rw [trigonometricBetaZeroLHS_def, trigonometricBetaZeroRHS_def]
  let F : ℂ → ℂ := fun z ↦
    (-z * (1 - z ^ 2) ^ 2) / ∏ j : Fin 4, ((1 - a j * z) * (z - a j))
  have hint_eq :
      circleIntegral (fun z ↦ z⁻¹ * (((1 - z ^ 2) * (1 - z ^ (-2 : ℤ))) /
        ∏ j : Fin 4, ((1 - a j * z) * (1 - a j / z)))) 0 1 = circleIntegral F 0 1 := by
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    have hzn : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    exact trigonometricBetaZero_integrand_eq (norm_ne_zero_iff.mp (by rw [hzn]; norm_num))
  have ha_pair : ∀ j : Fin 4, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - a j * z ≠ 0 := by
    intro j z hz heq
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hlt : ‖a j * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz1).trans_lt (ha j)
    have h1 : a j * z = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hF_mero : MeromorphicOn F (Metric.closedBall 0 1) := by
    intro z _
    change MeromorphicAt
      (fun w ↦ (-w * (1 - w ^ 2) ^ 2) / ∏ j : Fin 4, ((1 - a j * w) * (w - a j))) z
    fun_prop
  let S : Finset ℂ := Finset.univ.image a
  have hS_ball : (S : Set ℂ) ⊆ Metric.ball 0 1 := by
    intro s hs
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at hs
    obtain ⟨j, rfl⟩ := hs
    simpa [Metric.mem_ball, dist_zero_right] using ha j
  have hS_supp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, meromorphicOrderAt F z < 0 → z ∈ S := by
    intro z hz hord
    by_contra hzS
    have hden_ne : (∏ j : Fin 4, ((1 - a j * z) * (z - a j))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (ha_pair j z hz) ?_
      intro hzaj
      apply hzS
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      exact ⟨j, (sub_eq_zero.mp hzaj).symm⟩
    have hF_an : AnalyticAt ℂ F z := by
      change AnalyticAt ℂ
        (fun w ↦ (-w * (1 - w ^ 2) ^ 2) / ∏ j : Fin 4, ((1 - a j * w) * (w - a j))) z
      refine AnalyticAt.div ?_ ?_ hden_ne
      · fun_prop
      · exact Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ by fun_prop
    exact not_le.mpr hord hF_an.meromorphicOrderAt_nonneg
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    zero_lt_one S hF_mero hS_ball hS_supp
  have hsum_res :
      ∑ s ∈ S, TauCeti.Contour.residue F s =
        ∑ i : Fin 4, TauCeti.Contour.residue F (a i) :=
    Finset.sum_image fun i _ j _ hij ↦ hinj hij
  have hres_pt : ∀ i : Fin 4,
      TauCeti.Contour.residue F (a i) =
        (-a i * (1 - a i ^ 2) ^ 2) /
          ((∏ j : Fin 4, (1 - a j * a i)) * ∏ j ∈ Finset.univ.erase i, (a i - a j)) := by
    intro i
    let g : ℂ → ℂ := fun z ↦
      (-z * (1 - z ^ 2) ^ 2) /
        ((∏ j : Fin 4, (1 - a j * z)) * ∏ j ∈ Finset.univ.erase i, (z - a j))
    have hai_cb : a i ∈ Metric.closedBall (0 : ℂ) 1 :=
      Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right] using ha i)
    have hg_den_ne :
        (∏ j : Fin 4, (1 - a j * a i)) * ∏ j ∈ Finset.univ.erase i, (a i - a j) ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha_pair j (a i) hai_cb) ?_
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      exact sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1.symm)
    have hg_an : AnalyticAt ℂ g (a i) := by
      change AnalyticAt ℂ (fun w ↦
        (-w * (1 - w ^ 2) ^ 2) /
          ((∏ j : Fin 4, (1 - a j * w)) * ∏ j ∈ Finset.univ.erase i, (w - a j))) (a i)
      refine AnalyticAt.div (by fun_prop) ?_ hg_den_ne
      refine (Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ by fun_prop).mul ?_
      exact Finset.analyticAt_fun_prod (Finset.univ.erase i) fun j _ ↦ by fun_prop
    have hFg : F = fun z ↦ g z / (z - a i) ^ (0 + 1) := by
      ext z
      have hprod_split : (∏ j : Fin 4, ((1 - a j * z) * (z - a j))) =
          ((∏ j : Fin 4, (1 - a j * z)) * ∏ j ∈ Finset.univ.erase i, (z - a j)) * (z - a i) := by
        rw [Finset.prod_mul_distrib, mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, (z - a j)),
          Finset.mul_prod_erase Finset.univ (fun j ↦ z - a j) (Finset.mem_univ i)]
      simp only [F, g, zero_add, pow_one, hprod_split, div_mul_eq_div_div]
    rw [hFg, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0]
    simp [g]
  have ha_pair_ne : ∀ j k : Fin 4, 1 - a j * a k ≠ 0 := fun j k ↦
    ha_pair j (a k) (Metric.ball_subset_closedBall
      (by simpa [Metric.mem_ball, dist_zero_right] using ha k))
  rw [hint_eq, hres_thm, hsum_res]
  simp_rw [hres_pt]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  calc
    (4 * Real.pi * Complex.I)⁻¹ *
        (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i : Fin 4, (-a i * (1 - a i ^ 2) ^ 2) /
            ((∏ j : Fin 4, (1 - a j * a i)) * ∏ j ∈ Finset.univ.erase i, (a i - a j)))
        = (1 / 2 : ℂ) *
            ∑ i : Fin 4, (-a i * (1 - a i ^ 2) ^ 2) /
              ((∏ j : Fin 4, (1 - a j * a i)) * ∏ j ∈ Finset.univ.erase i, (a i - a j)) := by
          field_simp [hpi, hI]
          ring
    _ = (1 - ∏ j : Fin 4, a j) / ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, (1 - a j * a k) :=
          trigonometricBetaZero_alg ha_pair_ne hinj

end ZeroLimit

/-! ### Balancing-Condition Sharpness Counterexample -/

section Sharpness

private lemma norm_qPochhammerInf_sub_one_le {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    ‖TauCeti.qPochhammerInf w q - 1‖ ≤
      (1 + ‖w‖) * (Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1) + ‖w‖ := by
  have heq : TauCeti.qPochhammerInf w q - 1 =
      (1 - w) * ((∏' n : ℕ, (1 - q ^ (n + 1) * w)) - 1) - w := by
    rw [TauCeti.qPochhammerInf_def]
    ring
  rw [heq]
  have h1 : ‖1 - w‖ ≤ 1 + ‖w‖ := by
    simpa [norm_one] using norm_sub_le (1 : ℂ) w
  have h2 : ‖(∏' n : ℕ, (1 - q ^ (n + 1) * w)) - 1‖ ≤
      Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1 :=
    TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq w
  calc
    ‖(1 - w) * ((∏' n : ℕ, (1 - q ^ (n + 1) * w)) - 1) - w‖
        ≤ ‖(1 - w) * ((∏' n : ℕ, (1 - q ^ (n + 1) * w)) - 1)‖ + ‖w‖ := norm_sub_le _ _
    _ = ‖1 - w‖ * ‖(∏' n : ℕ, (1 - q ^ (n + 1) * w)) - 1‖ + ‖w‖ := by rw [norm_mul]
    _ ≤ (1 + ‖w‖) * (Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1) + ‖w‖ := by
          gcongr

private lemma norm_mul_sub_one_le {x y : ℂ} {ε₁ ε₂ : ℝ}
    (hx : ‖x - 1‖ ≤ ε₁) (hy : ‖y - 1‖ ≤ ε₂) :
    ‖x * y - 1‖ ≤ ε₁ * (1 + ε₂) + ε₂ := by
  have heq : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  have hy_norm : ‖y‖ ≤ 1 + ε₂ := by
    calc ‖y‖ = ‖(y - 1) + 1‖ := by ring_nf
      _ ≤ ‖y - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ ε₂ + 1 := by rw [norm_one]; exact add_le_add_left hy 1
      _ = 1 + ε₂ := add_comm _ _
  rw [heq]
  calc
    ‖(x - 1) * y + (y - 1)‖ ≤ ‖(x - 1) * y‖ + ‖y - 1‖ := norm_add_le _ _
    _ = ‖x - 1‖ * ‖y‖ + ‖y - 1‖ := by rw [norm_mul]
    _ ≤ ε₁ * (1 + ε₂) + ε₂ := add_le_add (mul_le_mul hx hy_norm (norm_nonneg _)
          (le_trans (norm_nonneg _) hx)) hy

private lemma norm_div_sub_one_le {x y : ℂ} {ε₁ ε₂ : ℝ}
    (hx : ‖x - 1‖ ≤ ε₁) (hy : ‖y - 1‖ ≤ ε₂) (hy₂ : ε₂ ≤ 1 / 2) :
    ‖x / y - 1‖ ≤ 2 * (ε₁ + ε₂) := by
  have hy_lb : 1 / 2 ≤ ‖y‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖y‖ + ‖1 - y‖ := by
      calc ‖(1 : ℂ)‖ = ‖y + (1 - y)‖ := by ring_nf
        _ ≤ ‖y‖ + ‖1 - y‖ := norm_add_le _ _
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq : x / y - 1 = ((x - 1) - (y - 1)) / y := by
    field_simp [hy0]
    ring
  rw [heq, norm_div]
  have hnum : ‖(x - 1) - (y - 1)‖ ≤ ε₁ + ε₂ :=
    (norm_sub_le _ _).trans (add_le_add hx hy)
  calc
    ‖(x - 1) - (y - 1)‖ / ‖y‖ ≤ (ε₁ + ε₂) / (1 / 2) :=
      div_le_div₀ (add_nonneg (le_trans (norm_nonneg _) hx) (le_trans (norm_nonneg _) hy))
        hnum (by norm_num) hy_lb
    _ = 2 * (ε₁ + ε₂) := by ring

private lemma norm_finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {ε : ℝ}
    (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ (1 + ε) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hfa : ‖f a - 1‖ ≤ ε := hf a (Finset.mem_insert_self a s)
    have hps : ‖(∏ i ∈ s, f i) - 1‖ ≤ (1 + ε) ^ s.card - 1 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := norm_mul_sub_one_le hfa hps
    have hcard : 1 + ((1 + ε) ^ s.card - 1) = (1 + ε) ^ s.card := by ring
    rw [hcard] at hmul
    linarith

private lemma sum_range_two_mul_shift (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (1 - (m : ℤ) + (k : ℤ)) = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hshift : ∑ k ∈ Finset.range (2 * m), (1 - ((m + 1 : ℕ) : ℤ) + (k : ℤ)) =
        ∑ k ∈ Finset.range (2 * m), ((1 - (m : ℤ) + (k : ℤ)) - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [hshift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ih]
    push_cast
    ring

private lemma qPochhammer_shift_reflect {q a z : ℂ} (hq₀ : q ≠ 0) (ha₀ : a ≠ 0) (hz₀ : z ≠ 0)
    (m : ℕ) :
    TauCeti.qPochhammer (q ^ (1 - (m : ℤ)) * z / a) q (2 * m) =
      q ^ m * (z / a) ^ (2 * m) * TauCeti.qPochhammer (q ^ (-(m : ℤ)) * a / z) q (2 * m) := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hfac : ∀ k ∈ Finset.range (2 * m),
      1 - (q ^ (1 - (m : ℤ)) * z / a) * q ^ k =
        (-(q ^ (1 - (m : ℤ) + (k : ℤ)) * (z / a))) *
          (1 - q ^ ((m : ℤ) - 1 - (k : ℤ)) * (a / z)) := by
    intro k _
    have hq1 : q ^ (1 - (m : ℤ)) * q ^ k = q ^ (1 - (m : ℤ) + (k : ℤ)) := by
      rw [← zpow_natCast q k, ← zpow_add₀ hq₀]
    have hq0 : q ^ (1 - (m : ℤ) + (k : ℤ)) * q ^ ((m : ℤ) - 1 - (k : ℤ)) = 1 := by
      rw [← zpow_add₀ hq₀, show (1 - (m : ℤ) + (k : ℤ)) + ((m : ℤ) - 1 - (k : ℤ)) = 0 by ring,
        zpow_zero]
    have hza : (z / a) * (a / z) = 1 := by field_simp [ha₀, hz₀]
    calc
      1 - (q ^ (1 - (m : ℤ)) * z / a) * q ^ k
          = (q ^ (1 - (m : ℤ) + (k : ℤ)) * q ^ ((m : ℤ) - 1 - (k : ℤ))) *
              ((z / a) * (a / z)) - q ^ (1 - (m : ℤ) + (k : ℤ)) * (z / a) := by
            rw [hq0, hza, one_mul, ← hq1]; ring
      _ = (-(q ^ (1 - (m : ℤ) + (k : ℤ)) * (z / a))) *
            (1 - q ^ ((m : ℤ) - 1 - (k : ℤ)) * (a / z)) := by ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hpre : (∏ k ∈ Finset.range (2 * m), -(q ^ (1 - (m : ℤ) + (k : ℤ)) * (z / a))) =
      q ^ m * (z / a) ^ (2 * m) := by
    have hsplit : (∏ k ∈ Finset.range (2 * m), -(q ^ (1 - (m : ℤ) + (k : ℤ)) * (z / a))) =
        (∏ _k ∈ Finset.range (2 * m), (-1 : ℂ)) *
          (∏ k ∈ Finset.range (2 * m), q ^ (1 - (m : ℤ) + (k : ℤ))) *
          (∏ _k ∈ Finset.range (2 * m), (z / a)) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    have hpow : (∏ k ∈ Finset.range (2 * m), q ^ (1 - (m : ℤ) + (k : ℤ))) =
        q ^ (∑ k ∈ Finset.range (2 * m), (1 - (m : ℤ) + (k : ℤ))) := by
      clear hsplit hfac
      induction Finset.range (2 * m) using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ hq₀]
    rw [hsplit, hpow, sum_range_two_mul_shift, zpow_natCast, Finset.prod_const,
      Finset.prod_const, Finset.card_range, Even.neg_one_pow (even_two_mul m), one_mul]
  have hrefl : (∏ k ∈ Finset.range (2 * m), (1 - q ^ ((m : ℤ) - 1 - (k : ℤ)) * (a / z))) =
      ∏ k ∈ Finset.range (2 * m), (1 - (q ^ (-(m : ℤ)) * a / z) * q ^ k) := by
    rw [← Finset.prod_range_reflect (fun k ↦ 1 - (q ^ (-(m : ℤ)) * a / z) * q ^ k) (2 * m)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_lt : k < 2 * m := Finset.mem_range.mp hk
    have hq_eq : q ^ (-(m : ℤ)) * q ^ (2 * m - 1 - k) = q ^ ((m : ℤ) - 1 - (k : ℤ)) := by
      rw [← zpow_natCast q (2 * m - 1 - k), ← zpow_add₀ hq₀,
        show (-(m : ℤ)) + ((2 * m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - (k : ℤ) by omega]
    rw [← hq_eq]; ring
  rw [hpre, hrefl]

private lemma trigonometricBetaIntegrand_even_zero_eq {q : ℂ} {a : Fin 4 → ℂ}
    (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) (ha₀ : ∀ j : Fin 4, a j ≠ 0) {z : ℂ} (hz₀ : z ≠ 0)
    (m : ℕ) (hfin : ∀ j : Fin 4, TauCeti.qPochhammer (q ^ (-(m : ℤ)) * a j / z) q (2 * m) ≠ 0) :
    trigonometricBetaIntegrand q a (fun _ ↦ 0) (2 * (m : ℤ)) z =
      (q / ∏ j : Fin 4, a j) ^ (2 * m) *
        ((1 - q ^ (2 * m) * z ^ 2) * (1 - q ^ (2 * m) * z ^ (-2 : ℤ)) *
          ∏ j : Fin 4,
            (TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q *
              TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q) /
            (TauCeti.qPochhammerInf (q ^ m * a j * z) q *
              TauCeti.qPochhammerInf (q ^ m * a j / z) q)) := by
  rw [trigonometricBetaIntegrand_apply]
  have hq2m : q ^ (2 * (m : ℤ)) = q ^ (2 * m) := by
    rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hz8m : z ^ (4 * (2 * (m : ℤ))) = z ^ (8 * m) := by
    rw [show (4 * (2 * (m : ℤ))) = ((8 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hfactor : ∀ j : Fin 4,
      (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (0 + 2 * (m : ℤ)) / (a j * z)) q *
        TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (0 - 2 * (m : ℤ)) * z / a j) q) /
      (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (0 + 2 * (m : ℤ)) * a j * z) q *
        TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (0 - 2 * (m : ℤ)) * a j / z) q) =
      (q ^ m * (z / a j) ^ (2 * m)) *
        ((TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q *
          TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q) /
         (TauCeti.qPochhammerInf (q ^ m * a j * z) q *
          TauCeti.qPochhammerInf (q ^ m * a j / z) q)) := by
    intro j
    have hplus : (q ^ (1 / 2 : ℂ)) ^ (0 + 2 * (m : ℤ)) = q ^ m := by
      rw [zero_add, cpow_half_two_mul, zpow_natCast]
    have hminus : (q ^ (1 / 2 : ℂ)) ^ (0 - 2 * (m : ℤ)) = q ^ (-(m : ℤ)) := by
      rw [zero_sub, ← mul_neg, cpow_half_two_mul]
    rw [hplus, hminus]
    have hq_m1 : q * q ^ m = q ^ (m + 1) := by rw [pow_succ']
    have hshift_n : q * q ^ (-(m : ℤ)) = q ^ (1 - (m : ℤ)) := by
      rw [← zpow_one_add₀ hq₀, sub_eq_add_neg]
    have hsplit_num :
        TauCeti.qPochhammerInf (q ^ (1 - (m : ℤ)) * z / a j) q =
          TauCeti.qPochhammer (q ^ (1 - (m : ℤ)) * z / a j) q (2 * m) *
            TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq₁ _ (2 * m)]
      have hqm : q ^ (1 - (m : ℤ)) * q ^ (2 * m) = q ^ (m + 1) := by
        rw [← zpow_natCast q (2 * m), ← zpow_add₀ hq₀, ← zpow_natCast q (m + 1)]; congr 1; omega
      congr 2
      rw [show q ^ (1 - (m : ℤ)) * z / a j * q ^ (2 * m) =
        (q ^ (1 - (m : ℤ)) * q ^ (2 * m)) * z / a j by ring, hqm]
    have hsplit_den :
        TauCeti.qPochhammerInf (q ^ (-(m : ℤ)) * a j / z) q =
          TauCeti.qPochhammer (q ^ (-(m : ℤ)) * a j / z) q (2 * m) *
            TauCeti.qPochhammerInf (q ^ m * a j / z) q := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq₁ _ (2 * m)]
      have hqm : q ^ (-(m : ℤ)) * q ^ (2 * m) = q ^ m := by
        rw [← zpow_natCast q (2 * m), ← zpow_add₀ hq₀, ← zpow_natCast q m]; congr 1; omega
      congr 2
      rw [show q ^ (-(m : ℤ)) * a j / z * q ^ (2 * m) =
        (q ^ (-(m : ℤ)) * q ^ (2 * m)) * a j / z by ring, hqm]
    rw [hq_m1, hshift_n, hsplit_num, hsplit_den, qPochhammer_shift_reflect hq₀ (ha₀ j) hz₀ m]
    have hfin_j : TauCeti.qPochhammer (q ^ (-(m : ℤ)) * a j / z) q (2 * m) ≠ 0 := hfin j
    set Fqp := TauCeti.qPochhammer (q ^ (-(m : ℤ)) * a j / z) q (2 * m)
    set N1 := TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q
    set N2 := TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q
    set D1 := TauCeti.qPochhammerInf (q ^ m * a j * z) q
    set D2 := TauCeti.qPochhammerInf (q ^ m * a j / z) q
    field_simp [hfin_j]
  rw [hq2m, hz8m, Finset.prod_congr rfl (fun j _ ↦ hfactor j), Finset.prod_mul_distrib]
  have hpre : (∏ j : Fin 4, (q ^ m * (z / a j) ^ (2 * m))) =
      q ^ (4 * m) * z ^ (8 * m) / (∏ j : Fin 4, a j) ^ (2 * m) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul,
      Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      div_pow, ← pow_mul]
    ring
  rw [hpre]
  set P := ∏ j : Fin 4,
    (TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q *
      TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q) /
    (TauCeti.qPochhammerInf (q ^ m * a j * z) q *
      TauCeti.qPochhammerInf (q ^ m * a j / z) q)
  have hq2m_ne : q ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hq₀
  have hz8m_ne : z ^ (8 * m) ≠ 0 := pow_ne_zero (8 * m) hz₀
  have hpa_ne : ∏ j : Fin 4, a j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha₀ j
  have hq4m : q ^ (4 * m) = q ^ (2 * m) * q ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  rw [div_pow, hq4m]
  field_simp [hq2m_ne, hz8m_ne, hpa_ne]

private noncomputable def sharpnessG (q : ℂ) (a : Fin 4 → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (1 - q ^ (2 * m) * z ^ 2) * (1 - q ^ (2 * m) * z ^ (-2 : ℤ)) *
    ∏ j : Fin 4,
      (TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q *
        TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q) /
      (TauCeti.qPochhammerInf (q ^ m * a j * z) q *
        TauCeti.qPochhammerInf (q ^ m * a j / z) q)

private lemma sharpness_qPochhammer_ne_zero {q : ℂ} {a : Fin 4 → ℂ} (hq₀ : q ≠ 0)
    (hq₁ : ‖q‖ < 1) (hq_norm : ‖q‖ = 1 / 4) (ha : ∀ j : Fin 4, ‖a j‖ < 1)
    (ha_lb : ∀ j : Fin 4, (1 / 2 : ℝ) ≤ ‖a j‖) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (j : Fin 4) :
    TauCeti.qPochhammer (q ^ (-(m : ℤ)) * a j / z) q (2 * m) ≠ 0 := by
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h1
  have hprod_eq : (q ^ (-(m : ℤ)) * a j / z) * q ^ k = q ^ (-(m : ℤ) + (k : ℤ)) * (a j / z) := by
    rw [← zpow_natCast q k]
    calc
      (q ^ (-(m : ℤ)) * a j / z) * q ^ (k : ℤ)
          = (q ^ (-(m : ℤ)) * q ^ (k : ℤ)) * (a j / z) := by ring
      _ = q ^ (-(m : ℤ) + (k : ℤ)) * (a j / z) := by rw [← zpow_add₀ hq₀]
  rw [hprod_eq] at h1
  rcases lt_or_ge k m with hkm | hmk
  · have hq_ge4 : (4 : ℝ) ≤ ‖q ^ (-(m : ℤ) + (k : ℤ))‖ := by
      have hpos : (1 : ℕ) ≤ (m - k) := by omega
      have hcast : -(m : ℤ) + (k : ℤ) = -((m - k : ℕ) : ℤ) := by omega
      rw [hcast, zpow_neg, zpow_natCast, norm_inv, norm_pow, hq_norm, one_div, inv_pow, inv_inv]
      calc
        (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ (m - k) := pow_le_pow_right₀ (by norm_num) hpos
    have hge2 : (2 : ℝ) ≤ ‖q ^ (-(m : ℤ) + (k : ℤ)) * (a j / z)‖ := by
      rw [norm_mul, norm_div, hz1, div_one]
      calc
        (2 : ℝ) = 4 * (1 / 2) := by norm_num
        _ ≤ ‖q ^ (-(m : ℤ) + (k : ℤ))‖ * ‖a j‖ :=
          mul_le_mul hq_ge4 (ha_lb j) (by norm_num) (by linarith)
    rw [h1, norm_one] at hge2
    linarith
  · have hcast : -(m : ℤ) + (k : ℤ) = ((k - m : ℕ) : ℤ) := by omega
    have hq_le1 : ‖q ^ (-(m : ℤ) + (k : ℤ))‖ ≤ 1 := by
      rw [hcast, zpow_natCast, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hq₁.le
    have hlt1 : ‖q ^ (-(m : ℤ) + (k : ℤ)) * (a j / z)‖ < 1 := by
      rw [norm_mul, norm_div, hz1, div_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq_le1).trans_lt (ha j)
    rw [h1, norm_one] at hlt1
    exact lt_irrefl 1 hlt1

private lemma sharpness_G_bound {q : ℂ} {a : Fin 4 → ℂ} (hq₁ : ‖q‖ < 1) (hq_norm : ‖q‖ = 1 / 4)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha_lb : ∀ j : Fin 4, (1 / 2 : ℝ) ≤ ‖a j‖) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖sharpnessG q a m z - 1‖ ≤ 1 / 2 := by
  let δ : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) ^ m
  let η : ℕ → ℝ := fun m ↦ (1 + δ m) * (Real.exp (δ m / 3) - 1) + δ m
  let ε₁ : ℕ → ℝ := fun m ↦ 4 * (η m * (1 + η m) + η m)
  let ε₂ : ℕ → ℝ := fun m ↦ (1 + ε₁ m) ^ 4 - 1
  let ε₀ : ℕ → ℝ := fun m ↦ δ m * (1 + δ m) + δ m
  let ε : ℕ → ℝ := fun m ↦ ε₀ m * (1 + ε₂ m) + ε₂ m
  have hδ_tend : Filter.Tendsto δ Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hη_tend : Filter.Tendsto η Filter.atTop (𝓝 0) := by
    have hdiv3 : Filter.Tendsto (fun m ↦ δ m / 3) Filter.atTop (𝓝 0) := by
      simpa using hδ_tend.div_const 3
    have hexp : Filter.Tendsto (fun m ↦ Real.exp (δ m / 3) - 1) Filter.atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp hdiv3).sub_const 1
    simpa [η] using (((tendsto_const_nhds (x := (1 : ℝ))).add hδ_tend).mul hexp).add hδ_tend
  have hη_quad : Filter.Tendsto (fun m ↦ η m * (1 + η m) + η m) Filter.atTop (𝓝 0) := by
    simpa using (hη_tend.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hη_tend)).add hη_tend
  have hε₁_tend : Filter.Tendsto ε₁ Filter.atTop (𝓝 0) := by
    simpa [ε₁] using hη_quad.const_mul 4
  have hε₂_tend : Filter.Tendsto ε₂ Filter.atTop (𝓝 0) := by
    simpa [ε₂] using (((tendsto_const_nhds (x := (1 : ℝ))).add hε₁_tend).pow 4).sub_const 1
  have hε₀_tend : Filter.Tendsto ε₀ Filter.atTop (𝓝 0) := by
    simpa [ε₀] using (hδ_tend.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hδ_tend)).add hδ_tend
  have hε_tend : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    simpa [ε] using (hε₀_tend.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hε₂_tend)).add hε₂_tend
  have h1 : ∀ᶠ m : ℕ in Filter.atTop, η m * (1 + η m) + η m ≤ 1 / 2 :=
    hη_quad.eventually (Iic_mem_nhds (by norm_num))
  have h2 : ∀ᶠ m : ℕ in Filter.atTop, ε m ≤ 1 / 2 :=
    hε_tend.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [h1, h2] with m hm1 hm2 z hz
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hδ_pos : 0 ≤ (1 / 4 : ℝ) ^ m := pow_nonneg (by norm_num) m
  have hqp_bound : ∀ {w : ℂ}, ‖w‖ ≤ (1 / 4 : ℝ) ^ m →
      ‖TauCeti.qPochhammerInf w q - 1‖ ≤ η m := by
    intro w hw
    have hb := norm_qPochhammerInf_sub_one_le hq₁ w
    have harg : ‖q‖ * ‖w‖ / (1 - ‖q‖) ≤ δ m / 3 := by
      rw [hq_norm]
      calc
        (1 / 4 : ℝ) * ‖w‖ / (1 - 1 / 4) = ‖w‖ / 3 := by ring
        _ ≤ δ m / 3 := div_le_div_of_nonneg_right hw (by norm_num)
    refine hb.trans ?_
    have hexp0 : 0 ≤ Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (sub_nonneg.mpr hq₁.le)))
    have hexp_le : Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1 ≤ Real.exp (δ m / 3) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr harg) 1
    have hmul_le : (1 + ‖w‖) * (Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1) ≤
        (1 + δ m) * (Real.exp (δ m / 3) - 1) :=
      mul_le_mul (add_le_add_right hw 1) hexp_le hexp0 (by linarith [hδ_pos])
    exact add_le_add hmul_le hw
  let fj : Fin 4 → ℂ := fun j ↦
    (TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q *
      TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q) /
    (TauCeti.qPochhammerInf (q ^ m * a j * z) q *
      TauCeti.qPochhammerInf (q ^ m * a j / z) q)
  have hfac_bound : ∀ j : Fin 4, ‖fj j - 1‖ ≤ ε₁ m := by
    intro j
    have hq_a : (1 / 4 : ℝ) * (1 / 4) ^ m / ‖a j‖ ≤ (1 / 4) ^ m :=
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hδ_pos) (by norm_num) (ha_lb j)).trans
        (by linarith)
    have w1 : ‖q ^ (m + 1) / (a j * z)‖ ≤ (1 / 4 : ℝ) ^ m := by
      simpa [norm_div, norm_mul, norm_pow, hq_norm, hz1, mul_one, pow_succ'] using hq_a
    have w2 : ‖q ^ (m + 1) * z / a j‖ ≤ (1 / 4 : ℝ) ^ m := by
      simpa [norm_div, norm_mul, norm_pow, hq_norm, hz1, mul_one, pow_succ'] using hq_a
    have w3 : ‖q ^ m * a j * z‖ ≤ (1 / 4 : ℝ) ^ m := by
      rw [norm_mul, norm_mul, norm_pow, hq_norm, hz1, mul_one]
      exact mul_le_of_le_one_right hδ_pos (ha j).le
    have w4 : ‖q ^ m * a j / z‖ ≤ (1 / 4 : ℝ) ^ m := by
      rw [norm_div, norm_mul, norm_pow, hq_norm, hz1, div_one]
      exact mul_le_of_le_one_right hδ_pos (ha j).le
    have hn : ‖TauCeti.qPochhammerInf (q ^ (m + 1) / (a j * z)) q *
        TauCeti.qPochhammerInf (q ^ (m + 1) * z / a j) q - 1‖ ≤ η m * (1 + η m) + η m :=
      norm_mul_sub_one_le (hqp_bound w1) (hqp_bound w2)
    have hd : ‖TauCeti.qPochhammerInf (q ^ m * a j * z) q *
        TauCeti.qPochhammerInf (q ^ m * a j / z) q - 1‖ ≤ η m * (1 + η m) + η m :=
      norm_mul_sub_one_le (hqp_bound w3) (hqp_bound w4)
    refine (norm_div_sub_one_le hn hd hm1).trans_eq ?_
    change 2 * (η m * (1 + η m) + η m + (η m * (1 + η m) + η m)) = 4 * (η m * (1 + η m) + η m)
    ring
  have hprod_bound : ‖(∏ j : Fin 4, fj j) - 1‖ ≤ ε₂ m := by
    simpa [Finset.card_fin] using
      norm_finset_prod_sub_one_le Finset.univ fj fun j _ ↦ hfac_bound j
  have hp1 : ‖(1 - q ^ (2 * m) * z ^ 2) - 1‖ ≤ (1 / 4 : ℝ) ^ m := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_pow, norm_pow, hz1, one_pow, mul_one,
      hq_norm]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hp2 : ‖(1 - q ^ (2 * m) * z ^ (-2 : ℤ)) - 1‖ ≤ (1 / 4 : ℝ) ^ m := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_pow, norm_zpow, hz1, one_zpow, mul_one,
      hq_norm]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpre_bound :
      ‖(1 - q ^ (2 * m) * z ^ 2) * (1 - q ^ (2 * m) * z ^ (-2 : ℤ)) - 1‖ ≤
        δ m * (1 + δ m) + δ m :=
    norm_mul_sub_one_le hp1 hp2
  have htot := norm_mul_sub_one_le hpre_bound hprod_bound
  rw [sharpnessG]
  exact htot.trans hm2

private lemma sharpness_G_cont {q : ℂ} {a : Fin 4 → ℂ} (hq₁ : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha₀ : ∀ j : Fin 4, a j ≠ 0) (m : ℕ) :
    ContinuousOn (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) (Metric.sphere (0 : ℂ) 1) := by
  have hz_ne : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ 0 := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    exact norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_id.inv₀ hz_ne
  refine hinv_cont.mul (ContinuousOn.sub ?_ continuousOn_const)
  refine ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).mul
    (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.zpow₀ (-2) fun z hz ↦ Or.inl (hz_ne z hz))))).mul ?_
  refine continuousOn_finsetProd Finset.univ fun j _ ↦ ContinuousOn.div ?_ ?_ ?_
  · refine ((TauCeti.continuous_qPochhammerInf_left hq₁).comp_continuousOn ?_).mul
      ((TauCeti.continuous_qPochhammerInf_left hq₁).comp_continuousOn ?_)
    · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun z hz ↦ mul_ne_zero (ha₀ j) (hz_ne z hz)
    · exact (continuousOn_const.mul continuousOn_id).div_const (a j)
  · refine ((TauCeti.continuous_qPochhammerInf_left hq₁).comp_continuousOn ?_).mul
      ((TauCeti.continuous_qPochhammerInf_left hq₁).comp_continuousOn ?_)
    · exact (continuousOn_const.mul continuousOn_const).mul continuousOn_id
    · exact continuousOn_const.div continuousOn_id hz_ne
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    refine mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_)
    · rw [norm_mul, norm_mul, norm_pow, hz1, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq₁.le)).trans_lt (ha j)
    · rw [norm_div, norm_mul, norm_pow, hz1, div_one]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq₁.le)).trans_lt (ha j)

/-- **Sharpness of the balancing condition $\lVert q \rVert < \lVert \prod_j a_j \rVert$**: when
$q = 1 / 4$, $a = (3 / 5, 3 / 5, 3 / 5, 1 / 2)$, and $u = (0, 0, 0, 0)$, all other hypotheses of
`QCalculus.trigonometricBetaIntegral_s2s1` hold and
$\lVert \prod_j a_j \rVert \le \lVert q \rVert$, yet the bilateral sum fails to be summable and
differs from the nonzero right-hand side. -/
theorem not_trigonometricBetaIntegral_of_norm_prod_le :
    ∃ (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ),
      q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ j : Fin 4, ‖a j‖ < 1) ∧ (∀ j : Fin 4, a j ≠ 0) ∧
      ‖∏ j : Fin 4, a j‖ ≤ ‖q‖ ∧
      TauCeti.qPochhammerInf
        (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0 ∧
      (∀ j k : Fin 4, j < k →
        TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q ≠ 0) ∧
      ¬ Summable (fun y : ℤ ↦ trigonometricBetaTerm q a u y) ∧
      (∑' y : ℤ, trigonometricBetaTerm q a u y) ≠ trigonometricBetaRHS q a u := by
  let q : ℂ := 1 / 4
  let a : Fin 4 → ℂ := fun i ↦ if i.val = 3 then (1 / 2 : ℂ) else (3 / 5 : ℂ)
  let u : Fin 4 → ℤ := fun _ ↦ 0
  have hq₀ : q ≠ 0 := by norm_num [q]
  have hq₁ : ‖q‖ < 1 := by norm_num [q]
  have hq_norm : ‖q‖ = 1 / 4 := by norm_num [q]
  have ha : ∀ j : Fin 4, ‖a j‖ < 1 := by
    intro j; fin_cases j <;> norm_num [a]
  have ha₀ : ∀ j : Fin 4, a j ≠ 0 := by
    intro j; fin_cases j <;> norm_num [a]
  have ha_lb : ∀ j : Fin 4, (1 / 2 : ℝ) ≤ ‖a j‖ := by
    intro j; fin_cases j <;> norm_num [a]
  have ha_ub : ∀ j : Fin 4, ‖a j‖ ≤ (3 / 5 : ℝ) := by
    intro j; fin_cases j <;> norm_num [a]
  have hprod : ∏ j : Fin 4, a j = 27 / 250 := by
    simp [a, Fin.prod_univ_four]
    norm_num
  have hbal_le : ‖∏ j : Fin 4, a j‖ ≤ ‖q‖ := by
    rw [hprod]
    norm_num [q]
  have hsum_u : ∑ i : Fin 4, u i = 0 := by simp [u]
  have hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0 := by
    rw [hsum_u, hprod, zpow_zero, mul_one]
    refine TauCeti.qPochhammerInf_ne_zero hq₁ fun k hk ↦ ?_
    have hk_eq : (125 : ℂ) = 54 * (4 : ℂ) ^ k := by
      have h1 : q / (27 / 250 : ℂ) = 125 / 54 := by norm_num [q]
      rw [h1] at hk
      have h4k : (4 : ℂ) ^ k ≠ 0 := by norm_num
      have hpow : (1 / 4 : ℂ) ^ k = ((4 : ℂ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [show q = (1 / 4 : ℂ) by rfl, hpow] at hk
      field_simp [h4k] at hk
      linear_combination hk
    have hnat : (125 : ℕ) = 54 * 4 ^ k := by exact_mod_cast hk_eq
    have h3 : 3 ∣ (125 : ℕ) := by
      rw [hnat]
      exact dvd_mul_of_dvd_left (by norm_num) _
    norm_num at h3
  have hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q ≠ 0 := by
    intro j k _
    simp only [u, add_zero, zpow_zero, one_mul]
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
    rw [norm_mul]
    exact (mul_le_mul (ha_ub j) (ha_ub k) (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have hrhs_ne : trigonometricBetaRHS q a u ≠ 0 := by
    have hden_sum' : TauCeti.qPochhammerInf (q / (27 / 250)) q ≠ 0 := by
      simpa [hsum_u, hprod] using hden_sum
    rw [trigonometricBetaRHS_def, hsum_u, hprod, zpow_zero, one_mul, mul_one]
    refine mul_ne_zero (div_ne_zero ?_ hden_sum') ?_
    · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
      norm_num
    · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      have hden_jk : TauCeti.qPochhammerInf (a j * a k) q ≠ 0 := by
        simpa [u] using hden_pair j k (Finset.mem_Ioi.mp hk)
      simp only [u, add_zero, zpow_zero, mul_one, one_mul]
      refine div_ne_zero ?_ hden_jk
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
      have hjk_lb : (3 / 10 : ℝ) ≤ ‖a j * a k‖ := by
        have hjk : j < k := Finset.mem_Ioi.mp hk
        fin_cases j <;> fin_cases k <;> simp_all [a] <;> norm_num
      rw [norm_div]
      exact (div_le_div₀ (norm_nonneg q) (by norm_num [q]) (by norm_num) hjk_lb).trans_lt
        (by norm_num)
  have hG_bound := sharpness_G_bound hq₁ hq_norm ha ha_lb
  have hterm_ge : ∀ᶠ m : ℕ in Filter.atTop,
      (1 / 4 : ℝ) ≤ ‖trigonometricBetaTerm q a u (2 * (m : ℤ))‖ := by
    filter_upwards [hG_bound] with m hm
    have hcongr :
        circleIntegral (fun z ↦ z⁻¹ * trigonometricBetaIntegrand q a u (2 * (m : ℤ)) z) 0 1 =
          (q / ∏ j : Fin 4, a j) ^ (2 * m) *
            circleIntegral (fun z ↦ z⁻¹ * sharpnessG q a m z) 0 1 := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
      have hfin := sharpness_qPochhammer_ne_zero hq₀ hq₁ hq_norm ha ha_lb m hz
      rw [trigonometricBetaIntegrand_even_zero_eq hq₀ hq₁ ha₀ hz₀ m hfin, sharpnessG]
      ring
    have hG_split :
        circleIntegral (fun z ↦ z⁻¹ * sharpnessG q a m z) 0 1 =
          circleIntegral (fun z : ℂ ↦ z⁻¹) 0 1 +
            circleIntegral (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) 0 1 := by
      have hint1 : CircleIntegrable (fun z : ℂ ↦ z⁻¹) 0 1 := by
        simpa using (circleIntegrable_sub_inv_iff (c := (0 : ℂ)) (w := 0) (R := 1)).mpr
          (Or.inr (by simp))
      have hint2 : CircleIntegrable (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) 0 1 :=
        (sharpness_G_cont hq₁ ha ha₀ m).circleIntegrable zero_le_one
      rw [← circleIntegral.integral_add hint1 hint2]
      refine circleIntegral.integral_congr zero_le_one fun z _ ↦ by ring
    have hcenter : circleIntegral (fun z : ℂ ↦ z⁻¹) 0 1 = 2 * (Real.pi : ℂ) * Complex.I := by
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
    have herr_norm :
        ‖(4 * Real.pi * Complex.I)⁻¹ *
          circleIntegral (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) 0 1‖ ≤ 1 / 4 := by
      have hnorm_le : ‖circleIntegral (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) 0 1‖ ≤
          2 * Real.pi * 1 * (1 / 2) := by
        refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz ↦ ?_
        have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        rw [norm_mul, norm_inv, hz1, inv_one, one_mul]
        exact hm z hz
      have hpre_norm : ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (4 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [norm_mul, hpre_norm]
      calc (4 * Real.pi)⁻¹ * ‖circleIntegral (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) 0 1‖
          ≤ (4 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (1 / 2)) :=
            mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = 1 / 4 := by field_simp [Real.pi_pos.ne']
    have hmain : (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I) = 1 / 2 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]; ring
    have hcirc_ge : (1 / 4 : ℝ) ≤
        ‖(4 * Real.pi * Complex.I)⁻¹ *
          circleIntegral (fun z ↦ z⁻¹ * sharpnessG q a m z) 0 1‖ := by
      rw [hG_split, mul_add, hcenter, hmain]
      set T := (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun z ↦ z⁻¹ * (sharpnessG q a m z - 1)) 0 1
      have htri : ‖(1 / 2 : ℂ)‖ ≤ ‖(1 / 2 : ℂ) + T‖ + ‖T‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le ((1 / 2 : ℂ) + T) T
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    have hpow_ge : (1 : ℝ) ≤ ‖(q / ∏ j : Fin 4, a j) ^ (2 * m)‖ := by
      rw [norm_pow, hprod]
      exact one_le_pow₀ (by norm_num [q])
    rw [trigonometricBetaTerm_def, hcongr, ← mul_assoc,
      mul_comm (4 * (Real.pi : ℂ) * Complex.I)⁻¹, mul_assoc, norm_mul]
    calc (1 / 4 : ℝ) = 1 * (1 / 4) := (one_mul _).symm
      _ ≤ ‖(q / ∏ j : Fin 4, a j) ^ (2 * m)‖ *
            ‖(4 * Real.pi * Complex.I)⁻¹ *
              circleIntegral (fun z ↦ z⁻¹ * sharpnessG q a m z) 0 1‖ :=
          mul_le_mul hpow_ge hcirc_ge (by norm_num) (norm_nonneg _)
  have hnot_sum : ¬ Summable (fun y : ℤ ↦ trigonometricBetaTerm q a u y) := by
    intro hsum
    have hinj_even : Function.Injective (fun m : ℕ ↦ 2 * (m : ℤ)) := fun m₁ m₂ h ↦
      Int.ofNat.inj (mul_left_cancel₀ (by norm_num) h)
    have htend_m : Filter.Tendsto (fun m : ℕ ↦ trigonometricBetaTerm q a u (2 * (m : ℤ)))
        Filter.atTop (𝓝 0) :=
      hsum.tendsto_cofinite_zero.comp (hinj_even.tendsto_cofinite.comp
        (by rw [Nat.cofinite_eq_atTop]; exact Filter.tendsto_id))
    have hsmall : ∀ᶠ m : ℕ in Filter.atTop,
        ‖trigonometricBetaTerm q a u (2 * (m : ℤ))‖ < 1 / 4 :=
      (by simpa using htend_m.norm : Filter.Tendsto
        (fun m : ℕ ↦ ‖trigonometricBetaTerm q a u (2 * (m : ℤ))‖) Filter.atTop (𝓝 0)).eventually
        (gt_mem_nhds (by norm_num))
    obtain ⟨m, hm1, hm2⟩ := (hterm_ge.and hsmall).exists
    linarith
  have hneq : (∑' y : ℤ, trigonometricBetaTerm q a u y) ≠ trigonometricBetaRHS q a u := by
    rw [tsum_eq_zero_of_not_summable hnot_sum]
    exact hrhs_ne.symm
  exact ⟨q, a, u, hq₀, hq₁, ha, ha₀, hbal_le, hden_sum, hden_pair, hnot_sum, hneq⟩

end Sharpness

/-! ### Gahramanov--Rosengren $S^2 \times S^1$ Trigonometric Beta Integral -/

section MainTheorem

/-- **The $S^2 \times S^1$ trigonometric beta integral**: for parameters $q \in \mathbb{C}$
($q \ne 0$, $\lVert q \rVert < 1$), $a \in \mathbb{C}^4$ ($\lVert a_j \rVert < 1$, $a_j \ne 0$,
and balancing condition $\lVert q \rVert < \lVert \prod_j a_j \rVert$), and magnetic fluxes
$u \in \mathbb{Z}^4$ satisfying denominator non-vanishing, the bilateral sum of $S^2 \times S^1$
contour integrals equals the closed-form infinite $q$-Pochhammer ratio.

Literature reference: I. Gahramanov and H. Rosengren (2016), *Basic hypergeometry of
supersymmetric dualities*, Nucl. Phys. B 913, 747–768, Eq. (2.1). -/
theorem trigonometricBetaIntegral_s2s1 {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1)
    (ha₀ : ∀ j : Fin 4, a j ≠ 0) (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖)
    (hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q ≠ 0) :
    (∑' y : ℤ, trigonometricBetaTerm q a u y) = trigonometricBetaRHS q a u := by
  have hterm : ∀ y : ℤ, trigonometricBetaTerm q a u y = trigBetaKernelTerm q a u y := fun y ↦ by
    rw [trigonometricBetaTerm_def, trigBetaKernelTerm_def]
    congr 1
    simpa only [trigonometricBetaIntegrand_apply] using
      circleIntegral_raw_eq_trigBetaKernel (u := u) hq₀ hq₁ ha₀ y
  have hrhs : trigonometricBetaRHS q a u = trigBetaDesingRHS q a u := by
    rw [trigonometricBetaRHS_def]
    exact trigBetaDesingRHS_eq_raw hq₀ hq₁ ha₀ hden_sum hden_pair
  rw [tsum_congr hterm, ← trigBetaLHS_def, hrhs]
  exact trigBetaLHS_eq_desingRHS_of_sum_zero hq₀ hq₁
    (fun u' hsum a' ha' ha₀' hbal' ↦
      trigBetaLHS_eq_desingRHS_sum_zero hq₀ hq₁ ha' ha₀' hbal' hsum)
    u a ha ha₀ hbal

end MainTheorem

end QCalculus
