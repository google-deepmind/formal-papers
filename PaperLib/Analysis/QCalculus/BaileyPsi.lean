module

public import PaperLib.Analysis.QCalculus.RamanujanPsi

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.VeryWellPoised
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bailey's Very-Well-Poised ${}_6\psi_6$ Summation

Algebraic and normed-field theory of Bailey's very-well-poised bilateral basic hypergeometric
series ${}_6\psi_6$, including its reduced well-poised summand, absolute summability over
complete normed fields, and Bailey's ${}_6\psi_6$ summation formula over $\mathbb{C}$ via
analytic continuation from Rogers's ${}_6\phi_5$ summation.

## Main declarations

* Reduced well-poised ${}_6\psi_6$ summand and square-root equivalence:
  `QCalculus.baileyPsi66Term`, `QCalculus.baileyPsi66Term_def`, `QCalculus.baileyPsi66Term_zero`,
  `QCalculus.qPochhammerZ_wellPoised_sq`, `QCalculus.baileyPsi66Term_eq_sq`.
* Absolute summability over complete normed fields:
  `QCalculus.summable_norm_baileyPsi66Term`, `QCalculus.summable_baileyPsi66Term`.
* Bailey's ${}_6\psi_6$ summation over $\mathbb{C}$:
  `QCalculus.tsum_bailey_psi66`, `QCalculus.tsum_bailey_psi66_sq`.
* Non-vacuity and sharpness witnesses:
  `QCalculus.tsum_bailey_psi66_witness`, `QCalculus.not_summable_baileyPsi66Term_at_boundary`.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On a new modular equation of degree five and
  Eisenstein series identities of associated levels*, arXiv:2604.22267 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Topology

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf qPochhammer_def qPochhammer_zero qPochhammer_succ
  qPochhammer_succ' qPochhammerInf_eq_mul_shift qPochhammerInf_eq_qPochhammer_mul
  qPochhammerInf_ne_zero qPochhammerInf_ne_zero_of_norm_lt_one differentiable_qPochhammerInf_left
  norm_qPochhammerInf_le tendsto_qPochhammer)

/-! ### Reduced well-poised ${}_6\psi_6$ summand and square-root equivalence -/

section BaileyPsi66Def

variable {F : Type*} [Field F]

/-- The $k$-th summand ($k \in \mathbb{Z}$) of Bailey's very-well-poised ${}_6\psi_6$ series in
reduced form (free of square roots $\pm\sqrt{P}$):
\[
  \frac{1 - P q^{2k}}{1 - P}
  \frac{(Q; q)_k (R; q)_k (S; q)_k (T; q)_k}
       {(P q / Q; q)_k (P q / R; q)_k (P q / S; q)_k (P q / T; q)_k}
  \left(\frac{q P^2}{Q R S T}\right)^k.
\] -/
def baileyPsi66Term (P Q R S T q : F) (k : ℤ) : F :=
  (1 - P * q ^ (2 * k)) / (1 - P) *
    (qPochhammerZ Q q k * qPochhammerZ R q k *
      qPochhammerZ S q k * qPochhammerZ T q k) /
    (qPochhammerZ (P * q / Q) q k * qPochhammerZ (P * q / R) q k *
      qPochhammerZ (P * q / S) q k * qPochhammerZ (P * q / T) q k) *
    (q * P ^ 2 / (Q * R * S * T)) ^ k

/-- Explicit formula for `QCalculus.baileyPsi66Term`. -/
theorem baileyPsi66Term_def (P Q R S T q : F) (k : ℤ) :
    baileyPsi66Term P Q R S T q k =
      (1 - P * q ^ (2 * k)) / (1 - P) *
        (qPochhammerZ Q q k * qPochhammerZ R q k *
          qPochhammerZ S q k * qPochhammerZ T q k) /
        (qPochhammerZ (P * q / Q) q k * qPochhammerZ (P * q / R) q k *
          qPochhammerZ (P * q / S) q k * qPochhammerZ (P * q / T) q k) *
        (q * P ^ 2 / (Q * R * S * T)) ^ k := by rfl

/-- Evaluation of `QCalculus.baileyPsi66Term` at $k = 0$ when $P \ne 1$. -/
@[simp, grind =]
theorem baileyPsi66Term_zero {P : F} (hP : P ≠ 1) (Q R S T q : F) :
    baileyPsi66Term P Q R S T q 0 = 1 := by
  simp [baileyPsi66Term_def, div_self (sub_ne_zero.mpr hP.symm)]

private lemma qPochhammerZ_ne_zero_of_forall {a q : F} (hq0 : q ≠ 0)
    (ha : ∀ n : ℤ, a * q ^ n ≠ 1) (k : ℤ) : qPochhammerZ a q k ≠ 0 := by
  cases k with
  | ofNat m =>
    rw [show (Int.ofNat m : ℤ) = (m : ℤ) by rfl, qPochhammerZ_natCast,
      TauCeti.qPochhammer_ne_zero_iff]
    exact fun j _ ↦ by rw [← zpow_natCast]; exact ha j
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, qPochhammerZ_neg_natCast]
    refine inv_ne_zero (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ ?_)
    rw [mul_assoc, ← zpow_natCast q j, ← zpow_add₀ hq0]; exact ha _

/-- Bilateral square-root telescoping identity for the very-well-poised factor over any field `F`:
when $u^2 = P$, $q \ne 0$, and $\pm u q^n \ne 1$ for all $n \in \mathbb{Z}$,
\[
  \frac{(q u; q)_k (-q u; q)_k}{(u; q)_k (-u; q)_k} = \frac{1 - P q^{2k}}{1 - P}
\]
for every $k \in \mathbb{Z}$. -/
theorem qPochhammerZ_wellPoised_sq {P u q : F} (hu : u ^ 2 = P) (hq0 : q ≠ 0)
    (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1) (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1) (k : ℤ) :
    qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k /
        (qPochhammerZ u q k * qPochhammerZ (-u) q k) =
      (1 - P * q ^ (2 * k)) / (1 - P) := by
  have hstep : ∀ {a : F}, (∀ n : ℤ, a * q ^ n ≠ 1) →
      qPochhammerZ (a * q) q k / qPochhammerZ a q k = (1 - a * q ^ k) / (1 - a) := by
    intro a ha
    have ha0 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using ha 0))
    have hak : 1 - a * q ^ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (ha k))
    have haq : ∀ n : ℤ, (a * q) * q ^ n ≠ 1 := fun n ↦ by
      rw [mul_assoc, ← zpow_one_add₀ hq0]; exact ha (1 + n)
    have hr := qPochhammerZ_div_mul_self hq0 ha k
    rw [div_eq_div_iff (qPochhammerZ_ne_zero_of_forall hq0 ha k) ha0]
    rw [div_eq_div_iff (qPochhammerZ_ne_zero_of_forall hq0 haq k) hak] at hr
    linear_combination -hr
  have h1 := hstep hu_ne; have h2 := hstep hnu_ne
  have hnum : (1 - u * q ^ k) * (1 - -u * q ^ k) = 1 - P * q ^ (2 * k) := by
    rw [two_mul, zpow_add₀ hq0, ← hu]; ring
  have hden : (1 - u) * (1 - -u) = 1 - P := by rw [← hu]; ring
  rw [mul_comm q u, show -q * u = -u * q by ring, ← div_mul_div_comm,
    h1, h2, div_mul_div_comm, hnum, hden]

/-- Agreement of `QCalculus.baileyPsi66Term` with the square-root very-well-poised
${}_6\psi_6$ summand whenever $u^2 = P$, $q \ne 0$, and $\pm u q^n \ne 1$ for all
$n \in \mathbb{Z}$. -/
theorem baileyPsi66Term_eq_sq {P u : F} (hu : u ^ 2 = P) (Q R S T : F) {q : F} (hq0 : q ≠ 0)
    (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1) (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1) (k : ℤ) :
    baileyPsi66Term P Q R S T q k =
      (qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k *
        qPochhammerZ Q q k * qPochhammerZ R q k *
        qPochhammerZ S q k * qPochhammerZ T q k) /
        (qPochhammerZ u q k * qPochhammerZ (-u) q k *
          qPochhammerZ (P * q / Q) q k * qPochhammerZ (P * q / R) q k *
          qPochhammerZ (P * q / S) q k * qPochhammerZ (P * q / T) q k) *
        (q * P ^ 2 / (Q * R * S * T)) ^ k := by
  rw [baileyPsi66Term_def, ← qPochhammerZ_wellPoised_sq hu hq0 hu_ne hnu_ne k]; ring

private lemma mul_div_four_eq (A B₁ B₂ B₃ B₄ C₁ C₂ C₃ C₄ Z : F) :
    A * (B₁ * B₂ * B₃ * B₄) / (C₁ * C₂ * C₃ * C₄) * Z =
      A * ((B₁ / C₁) * (B₂ / C₂) * (B₃ / C₃) * (B₄ / C₄)) * Z := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma qPochhammerZ_neg_wellPoised_ratio {P X q : F}
    (hq0 : q ≠ 0) (hP0 : P ≠ 0) (hX0 : X ≠ 0) (n : ℕ) :
    qPochhammerZ X q (-(n : ℤ)) / qPochhammerZ (P * q / X) q (-(n : ℤ)) =
      qPochhammer (X / P) q n / qPochhammer (q / X) q n * (P * q / X ^ 2) ^ n := by
  have h := qPochhammerZ_neg_natCast_div hq0 hX0 (div_ne_zero (mul_ne_zero hP0 hq0) hX0) n
  rwa [show q / (P * q / X) = X / P by field_simp [hq0, hP0, hX0],
    show (P * q / X) / X = P * q / X ^ 2 by field_simp [hX0]] at h

private lemma baileyPsi66Term_neg_natCast {P Q R S T q : F}
    (hq0 : q ≠ 0) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (n : ℕ) :
    baileyPsi66Term P Q R S T q (-(n : ℤ)) =
      ((q ^ (2 * n) - P) / (1 - P)) *
        (qPochhammer (Q / P) q n * qPochhammer (R / P) q n *
          qPochhammer (S / P) q n * qPochhammer (T / P) q n /
          (qPochhammer (q / Q) q n * qPochhammer (q / R) q n *
            qPochhammer (q / S) q n * qPochhammer (q / T) q n)) *
        (q * P ^ 2 / (Q * R * S * T)) ^ n := by
  have hP_rew : (1 - P * q ^ ((2 : ℤ) * -(n : ℤ))) = (q ^ (2 * n) - P) * (q ^ (2 * n))⁻¹ := by
    rw [show (2 : ℤ) * -(n : ℤ) = -((2 * n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero (2 * n) hq0]
  have hpow : (q ^ (2 * n))⁻¹ * ((P * q / Q ^ 2) ^ n * (P * q / R ^ 2) ^ n *
      (P * q / S ^ 2) ^ n * (P * q / T ^ 2) ^ n) *
      (q * P ^ 2 / (Q * R * S * T)) ^ (-(n : ℤ)) = (q * P ^ 2 / (Q * R * S * T)) ^ n := by
    rw [zpow_neg, zpow_natCast]
    simp only [sq, div_eq_mul_inv, mul_inv, inv_inv, mul_pow, inv_pow, two_mul, pow_add]
    field_simp [pow_ne_zero n hq0, pow_ne_zero n hP0, pow_ne_zero n hQ0,
      pow_ne_zero n hR0, pow_ne_zero n hS0, pow_ne_zero n hT0]
  rw [baileyPsi66Term_def, mul_div_four_eq,
    qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hQ0 n,
    qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hR0 n,
    qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hS0 n,
    qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hT0 n, hP_rew, ← hpow]
  simp only [div_eq_mul_inv, mul_inv]; ring

end BaileyPsi66Def

/-! ### Absolute summability of ${}_6\psi_6$ over complete normed fields -/

section SummabilityBaileyPsi66

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private noncomputable def qRatioCap (q : 𝕜) (A B c : ℝ) : ℝ :=
  Real.exp (A / (1 - ‖q‖)) * ((1 + B) * Real.exp (B / (1 - ‖q‖)) / c)

omit [CompleteSpace 𝕜] in
private lemma qRatioCap_nonneg (q : 𝕜) (A B c : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    0 ≤ qRatioCap q A B c := by unfold qRatioCap; positivity

private lemma norm_qPochhammer_div_le_cap {a b q : 𝕜} (hq : ‖q‖ < 1) {A B c : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc0 : 0 < c) (hbc : c ≤ ‖qPochhammerInf b q‖) (m : ℕ) :
    ‖qPochhammer a q m / qPochhammer b q m‖ ≤ qRatioCap q A B c := by
  have hb_ne : qPochhammerInf b q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc0 hbc)
  have hq1 : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hb
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul ((QCalculus.norm_qPochhammer_le_exp a hq m).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ha hq1.le)))
    ((QCalculus.norm_inv_qPochhammer_le hq hb_ne m).trans
      (div_le_div₀ (by positivity) (mul_le_mul (add_le_add_right hb 1)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hb hq1.le))
        (Real.exp_nonneg _) (by positivity)) hc0 hbc)) (norm_nonneg _) (Real.exp_nonneg _)

private lemma norm_three_qRatio_le_cap {a₁ a₂ a₃ b₁ b₂ b₃ q : 𝕜} (hq : ‖q‖ < 1)
    {A₁ A₂ A₃ B₁ B₂ B₃ c₁ c₂ c₃ : ℝ}
    (ha₁ : ‖a₁‖ ≤ A₁) (ha₂ : ‖a₂‖ ≤ A₂) (ha₃ : ‖a₃‖ ≤ A₃)
    (hb₁ : ‖b₁‖ ≤ B₁) (hb₂ : ‖b₂‖ ≤ B₂) (hb₃ : ‖b₃‖ ≤ B₃)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbc₁ : c₁ ≤ ‖qPochhammerInf b₁ q‖) (hbc₂ : c₂ ≤ ‖qPochhammerInf b₂ q‖)
    (hbc₃ : c₃ ≤ ‖qPochhammerInf b₃ q‖) (m : ℕ) :
    ‖qPochhammer a₁ q m * qPochhammer a₂ q m * qPochhammer a₃ q m /
        (qPochhammer b₁ q m * qPochhammer b₂ q m * qPochhammer b₃ q m)‖ ≤
      qRatioCap q A₁ B₁ c₁ * qRatioCap q A₂ B₂ c₂ * qRatioCap q A₃ B₃ c₃ := by
  rw [show qPochhammer a₁ q m * qPochhammer a₂ q m * qPochhammer a₃ q m /
        (qPochhammer b₁ q m * qPochhammer b₂ q m * qPochhammer b₃ q m) =
      (qPochhammer a₁ q m / qPochhammer b₁ q m) * (qPochhammer a₂ q m / qPochhammer b₂ q m) *
        (qPochhammer a₃ q m / qPochhammer b₃ q m) by ring, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (norm_qPochhammer_div_le_cap hq ha₁ hb₁ hc₁ hbc₁ m)
    (norm_qPochhammer_div_le_cap hq ha₂ hb₂ hc₂ hbc₂ m) (norm_nonneg _)
    (qRatioCap_nonneg _ _ _ _ ((norm_nonneg _).trans hb₁) hc₁.le))
    (norm_qPochhammer_div_le_cap hq ha₃ hb₃ hc₃ hbc₃ m) (norm_nonneg _)
    (mul_nonneg (qRatioCap_nonneg _ _ _ _ ((norm_nonneg _).trans hb₁) hc₁.le)
      (qRatioCap_nonneg _ _ _ _ ((norm_nonneg _).trans hb₂) hc₂.le))

omit [CompleteSpace 𝕜] in
private lemma norm_one_sub_pow_div_le {P q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    ‖(1 - P * q ^ (2 * m)) / (1 - P)‖ ≤ (1 + ‖P‖) / ‖1 - P‖ ∧
      ‖(q ^ (2 * m) - P) / (1 - P)‖ ≤ (1 + ‖P‖) / ‖1 - P‖ := by
  have hq2m : ‖q ^ (2 * m)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  refine ⟨?_, ?_⟩ <;> rw [norm_div] <;> refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  · exact (norm_sub_le (1 : 𝕜) _).trans
      (by rw [norm_one, norm_mul]; nlinarith [norm_nonneg P])
  · exact (norm_sub_le (q ^ (2 * m)) P).trans (by linarith)

private lemma norm_baileyPsi66Term_nonneg_le_cap {P Q R S T q : 𝕜} (hq : ‖q‖ < 1)
    {AQ AR AS AT BPQ BPR BPS BPT cPQ cPR cPS cPT zB : ℝ}
    (hQ : ‖Q‖ ≤ AQ) (hR : ‖R‖ ≤ AR) (hS : ‖S‖ ≤ AS) (hT : ‖T‖ ≤ AT)
    (hBPQ : ‖P * q / Q‖ ≤ BPQ) (hBPR : ‖P * q / R‖ ≤ BPR)
    (hBPS : ‖P * q / S‖ ≤ BPS) (hBPT : ‖P * q / T‖ ≤ BPT)
    (hcPQ : 0 < cPQ) (hcPR : 0 < cPR) (hcPS : 0 < cPS) (hcPT : 0 < cPT)
    (hPQ : cPQ ≤ ‖qPochhammerInf (P * q / Q) q‖) (hPR : cPR ≤ ‖qPochhammerInf (P * q / R) q‖)
    (hPS : cPS ≤ ‖qPochhammerInf (P * q / S) q‖) (hPT : cPT ≤ ‖qPochhammerInf (P * q / T) q‖)
    (hz : ‖q * P ^ 2 / (Q * R * S * T)‖ ≤ zB) (m : ℕ) :
    ‖baileyPsi66Term P Q R S T q (m : ℤ)‖ ≤ ((1 + ‖P‖) / ‖1 - P‖) *
      (qRatioCap q AQ BPQ cPQ * qRatioCap q AR BPR cPR *
        qRatioCap q AS BPS cPS * qRatioCap q AT BPT cPT) * zB ^ m := by
  rw [baileyPsi66Term_def]
  simp only [qPochhammerZ_natCast, show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega,
    zpow_natCast]
  rw [show ∀ a b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d : 𝕜, a * (b₁ * b₂ * b₃ * b₄) / (c₁ * c₂ * c₃ * c₄) * d =
      a * ((b₁ * b₂ * b₃ / (c₁ * c₂ * c₃)) * (b₄ / c₄)) * d by intros; ring,
    norm_mul, norm_mul, norm_mul, norm_pow]
  have hr1 := norm_three_qRatio_le_cap hq hQ hR hS hBPQ hBPR hBPS hcPQ hcPR hcPS hPQ hPR hPS m
  have hr4 := norm_qPochhammer_div_le_cap hq hT hBPT hcPT hPT m
  have h1 := (norm_one_sub_pow_div_le (P := P) hq m).1
  have hz_m := pow_le_pow_left₀ (norm_nonneg _) hz m
  exact mul_le_mul (mul_le_mul h1 (mul_le_mul hr1 hr4 (norm_nonneg _)
    ((norm_nonneg _).trans hr1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((norm_nonneg _).trans h1)) hz_m (pow_nonneg (norm_nonneg _) m)
    (mul_nonneg ((norm_nonneg _).trans h1)
      (mul_nonneg ((norm_nonneg _).trans hr1) ((norm_nonneg _).trans hr4)))

private lemma norm_baileyPsi66Term_neg_le_cap {P Q R S T q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    {AQP ARP ASP ATP BqQ BqR BqS BqT cqQ cqR cqS cqT zB : ℝ}
    (hQP : ‖Q / P‖ ≤ AQP) (hRP : ‖R / P‖ ≤ ARP) (hSP : ‖S / P‖ ≤ ASP) (hTP : ‖T / P‖ ≤ ATP)
    (hBqQ : ‖q / Q‖ ≤ BqQ) (hBqR : ‖q / R‖ ≤ BqR)
    (hBqS : ‖q / S‖ ≤ BqS) (hBqT : ‖q / T‖ ≤ BqT)
    (hcqQ : 0 < cqQ) (hcqR : 0 < cqR) (hcqS : 0 < cqS) (hcqT : 0 < cqT)
    (hqQ : cqQ ≤ ‖qPochhammerInf (q / Q) q‖) (hqR : cqR ≤ ‖qPochhammerInf (q / R) q‖)
    (hqS : cqS ≤ ‖qPochhammerInf (q / S) q‖) (hqT : cqT ≤ ‖qPochhammerInf (q / T) q‖)
    (hz : ‖q * P ^ 2 / (Q * R * S * T)‖ ≤ zB) (n : ℕ) :
    ‖baileyPsi66Term P Q R S T q (-(n : ℤ))‖ ≤ ((1 + ‖P‖) / ‖1 - P‖) *
      (qRatioCap q AQP BqQ cqQ * qRatioCap q ARP BqR cqR *
        qRatioCap q ASP BqS cqS * qRatioCap q ATP BqT cqT) * zB ^ n := by
  rw [baileyPsi66Term_neg_natCast hq0 hP0 hQ0 hR0 hS0 hT0 n,
    show ∀ a b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d : 𝕜, a * (b₁ * b₂ * b₃ * b₄ / (c₁ * c₂ * c₃ * c₄)) * d =
      a * ((b₁ * b₂ * b₃ / (c₁ * c₂ * c₃)) * (b₄ / c₄)) * d by intros; ring,
    norm_mul, norm_mul, norm_mul, norm_pow]
  have hr1 := norm_three_qRatio_le_cap hq hQP hRP hSP hBqQ hBqR hBqS hcqQ hcqR hcqS hqQ hqR hqS n
  have hr4 := norm_qPochhammer_div_le_cap hq hTP hBqT hcqT hqT n
  have h1 := (norm_one_sub_pow_div_le (P := P) hq n).2
  have hz_m := pow_le_pow_left₀ (norm_nonneg _) hz n
  exact mul_le_mul (mul_le_mul h1 (mul_le_mul hr1 hr4 (norm_nonneg _)
    ((norm_nonneg _).trans hr1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((norm_nonneg _).trans h1)) hz_m (pow_nonneg (norm_nonneg _) n)
    (mul_nonneg ((norm_nonneg _).trans h1)
      (mul_nonneg ((norm_nonneg _).trans hr1) ((norm_nonneg _).trans hr4)))

/-- Absolute summability of Bailey's very-well-poised ${}_6\psi_6$ series over any complete
normed field `𝕜`. (At `P = 1`, each summand vanishes by the field convention `x / 0 = 0`, so the
series is trivially summable.) -/
theorem summable_norm_baileyPsi66Term {P Q R S T q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hconv : ‖q * P ^ 2 / (Q * R * S * T)‖ < 1)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hPT : qPochhammerInf (P * q / T) q ≠ 0)
    (hqQ : qPochhammerInf (q / Q) q ≠ 0) (hqR : qPochhammerInf (q / R) q ≠ 0)
    (hqS : qPochhammerInf (q / S) q ≠ 0) (hqT : qPochhammerInf (q / T) q ≠ 0) :
    Summable fun k : ℤ ↦ ‖baileyPsi66Term P Q R S T q k‖ := by
  set z : 𝕜 := q * P ^ 2 / (Q * R * S * T); let CP : ℝ := (1 + ‖P‖) / ‖1 - P‖
  let Bpos : ℝ := qRatioCap q ‖Q‖ ‖P * q / Q‖ ‖qPochhammerInf (P * q / Q) q‖ *
    qRatioCap q ‖R‖ ‖P * q / R‖ ‖qPochhammerInf (P * q / R) q‖ *
    qRatioCap q ‖S‖ ‖P * q / S‖ ‖qPochhammerInf (P * q / S) q‖ *
    qRatioCap q ‖T‖ ‖P * q / T‖ ‖qPochhammerInf (P * q / T) q‖
  let Bneg : ℝ := qRatioCap q ‖Q / P‖ ‖q / Q‖ ‖qPochhammerInf (q / Q) q‖ *
    qRatioCap q ‖R / P‖ ‖q / R‖ ‖qPochhammerInf (q / R) q‖ *
    qRatioCap q ‖S / P‖ ‖q / S‖ ‖qPochhammerInf (q / S) q‖ *
    qRatioCap q ‖T / P‖ ‖q / T‖ ‖qPochhammerInf (q / T) q‖
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_baileyPsi66Term_nonneg_le_cap hq le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        le_rfl le_rfl (norm_pos_iff.mpr hPQ) (norm_pos_iff.mpr hPR) (norm_pos_iff.mpr hPS)
        (norm_pos_iff.mpr hPT) le_rfl le_rfl le_rfl le_rfl le_rfl m)
      ((summable_geometric_of_lt_one (norm_nonneg z) hconv).mul_left (CP * Bpos))
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_geometric_of_lt_one (norm_nonneg z) hconv).comp_injective
        (add_left_injective 1)).mul_left (CP * Bneg))
    set n : ℕ := m + 1; rw [show -((m : ℤ) + 1) = -(n : ℤ) by omega]
    exact norm_baileyPsi66Term_neg_le_cap hq0 hq hP0 hQ0 hR0 hS0 hT0 le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl (norm_pos_iff.mpr hqQ) (norm_pos_iff.mpr hqR)
      (norm_pos_iff.mpr hqS) (norm_pos_iff.mpr hqT) le_rfl le_rfl le_rfl le_rfl le_rfl n

/-- Summability of Bailey's very-well-poised ${}_6\psi_6$ series over any complete normed field
`𝕜`. (At `P = 1`, each summand vanishes by the field convention `x / 0 = 0`.) -/
theorem summable_baileyPsi66Term {P Q R S T q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hconv : ‖q * P ^ 2 / (Q * R * S * T)‖ < 1)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hPT : qPochhammerInf (P * q / T) q ≠ 0)
    (hqQ : qPochhammerInf (q / Q) q ≠ 0) (hqR : qPochhammerInf (q / R) q ≠ 0)
    (hqS : qPochhammerInf (q / S) q ≠ 0) (hqT : qPochhammerInf (q / T) q ≠ 0) :
    Summable (baileyPsi66Term P Q R S T q) :=
  (summable_norm_baileyPsi66Term hq0 hq hP0 hQ0 hR0 hS0 hT0 hconv
    hPQ hPR hPS hPT hqQ hqR hqS hqT).of_norm

end SummabilityBaileyPsi66

/-! ### Analytic continuation of Bailey's ${}_6\psi_6$ series over `ℂ` -/

section BaileyPsi66Analytic

private lemma exists_geometric_bound_prod_sub_pow {q : ℂ} (hq : ‖q‖ < 1) {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ r → ∀ m : ℕ,
      ‖∏ j ∈ Finset.range m, (w - q ^ (j + 1))‖ / R ^ m ≤ C * ρ ^ m := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (R - r) / 2) hq
  set ρ : ℝ := (R + r) / (2 * R); set A : ℝ := max 1 ((r + 1) / (R * ρ))
  have hρ_lt : ρ < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨A ^ J, by positivity, ρ, ⟨by positivity, hρ_lt⟩, fun w hw m ↦ ?_⟩
  let c : ℕ → ℝ := fun j ↦ if j < J then A else 1
  have hterm : ∀ j : ℕ, ‖w - q ^ (j + 1)‖ ≤ c j * ρ * R := fun j ↦ by
    have hqj1 : ‖q ^ (j + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hRρ : R * ρ = (R + r) / 2 := by simp only [ρ]; field_simp [hR0.ne']
    have hRρ_pos : 0 < R * ρ := by rw [hRρ]; linarith
    dsimp only [c]; split_ifs with hj
    · have hr1 : r + 1 ≤ A * (R * ρ) :=
        (div_mul_cancel₀ (r + 1) hRρ_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hRρ_pos.le)
      exact (norm_sub_le _ _).trans (by linarith [add_le_add hw hqj1])
    · have hqj : ‖q ^ (j + 1)‖ ≤ (R - r) / 2 := by
        rw [norm_pow]; exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)).trans hJ.le
      exact (norm_sub_le _ _).trans (by linarith [add_le_add hw hqj])
  have hprod : ‖∏ j ∈ Finset.range m, (w - q ^ (j + 1))‖ ≤
      (∏ j ∈ Finset.range m, c j) * ρ ^ m * R ^ m := by
    rw [norm_prod]
    calc ∏ j ∈ Finset.range m, ‖w - q ^ (j + 1)‖
        ≤ ∏ j ∈ Finset.range m, (c j * ρ * R) := by gcongr with j; exact hterm j
      _ = (∏ j ∈ Finset.range m, c j) * ρ ^ m * R ^ m := by simp [Finset.prod_mul_distrib]
  have hprod_c : ∏ j ∈ Finset.range m, c j ≤ A ^ J := by
    simp only [c, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact pow_le_pow_right₀ (le_max_left _ _) ((Finset.card_le_card fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq (Finset.card_range J))
  rw [div_le_iff₀ (pow_pos hR0 m)]; exact hprod.trans (by gcongr)

private noncomputable def baileyTerm (P Q R S q : ℂ) (k : ℤ) (x : ℂ) : ℂ :=
  if 0 ≤ k then
    (1 - P * q ^ (2 * k.toNat)) *
      (qPochhammer Q q k.toNat * qPochhammer R q k.toNat * qPochhammer S q k.toNat /
        (qPochhammer (P * q / Q) q k.toNat * qPochhammer (P * q / R) q k.toNat *
          qPochhammer (P * q / S) q k.toNat)) *
      qPochhammerInf x q * qPochhammerInf (P * x * q ^ k.toNat) q *
      (∏ j ∈ Finset.range k.toNat, (x - q ^ (j + 1))) * (P ^ 2 / (Q * R * S)) ^ k.toNat
  else
    (q ^ (2 * (-k).toNat) - P) *
      (qPochhammer (Q / P) q (-k).toNat * qPochhammer (R / P) q (-k).toNat *
        qPochhammer (S / P) q (-k).toNat /
        (qPochhammer (q / Q) q (-k).toNat * qPochhammer (q / R) q (-k).toNat *
          qPochhammer (q / S) q (-k).toNat)) *
      qPochhammerInf (P * x) q * qPochhammerInf (x * q ^ (-k).toNat) q *
      (∏ j ∈ Finset.range (-k).toNat, (P * x - q ^ (j + 1))) * (P / (Q * R * S)) ^ (-k).toNat

private noncomputable def baileyLHS (P Q R S q x : ℂ) : ℂ := ∑' k : ℤ, baileyTerm P Q R S q k x

private noncomputable def baileyRHS (P Q R S q x : ℂ) : ℂ :=
  (1 - P) * qPochhammerInf (P * q) q * qPochhammerInf (P * q / (Q * R)) q *
    qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * x / Q) q *
    qPochhammerInf (P * q / (R * S)) q * qPochhammerInf (P * x / R) q *
    qPochhammerInf (P * x / S) q * qPochhammerInf q q * qPochhammerInf (q / P) q /
    (qPochhammerInf (P * q / Q) q * qPochhammerInf (P * q / R) q *
      qPochhammerInf (P * q / S) q * qPochhammerInf (q / Q) q *
      qPochhammerInf (q / R) q * qPochhammerInf (q / S) q *
      qPochhammerInf (P ^ 2 * x / (Q * R * S)) q)

private lemma differentiable_baileyTerm (P Q R S : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (k : ℤ) :
    Differentiable ℂ (baileyTerm P Q R S q k) := by
  have hd := differentiable_qPochhammerInf_left hq
  unfold baileyTerm; split_ifs with hk
  · exact ((((hd.const_mul _).mul (hd.comp ((differentiable_id.const_mul P).mul_const _))).mul
      (Differentiable.fun_finsetProd fun _ _ ↦ differentiable_id.sub_const _)).mul_const _)
  · exact (((((hd.comp (differentiable_id.const_mul P)).const_mul _).mul
      (hd.comp (differentiable_id.mul_const _))).mul
      (Differentiable.fun_finsetProd fun _ _ ↦
        (differentiable_id.const_mul P).sub_const _)).mul_const _)

private lemma baileyTerm_eq_mul_baileyPsi66Term {P Q R S q x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hx0 : x ≠ 0)
    (hx_inf : qPochhammerInf x q ≠ 0) (hPx_inf : qPochhammerInf (P * x) q ≠ 0) (k : ℤ) :
    baileyTerm P Q R S q k x =
      (1 - P) * qPochhammerInf (P * x) q * qPochhammerInf x q *
        baileyPsi66Term P Q R S (q / x) q k := by
  have h1P : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hPqT : P * q / (q / x) = P * x := by field_simp [hq0]
  unfold baileyTerm; split_ifs with hk
  · set m : ℕ := k.toNat
    rw [show k = (m : ℤ) by omega, baileyPsi66Term_def, hPqT]
    simp only [qPochhammerZ_natCast, zpow_natCast]
    have hPxm_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hPx_inf m
    have hprod_qx :
        qPochhammer (q / x) q m * x ^ m = ∏ j ∈ Finset.range m, (x - q ^ (j + 1)) := by
      rw [qPochhammer_def, show x ^ m = ∏ _ ∈ Finset.range m, x by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ']; field_simp [hx0]
    rw [show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast,
      qPochhammerInf_eq_qPochhammer_mul hq (P * x) m,
      show (q * P ^ 2 / (Q * R * S * (q / x))) ^ m = x ^ m * (P ^ 2 / (Q * R * S)) ^ m by
        rw [← mul_pow]; congr 1; field_simp [hq0, hQ0, hR0, hS0, hx0], ← hprod_qx]
    field_simp [h1P, hPxm_ne]
  · set m : ℕ := (-k).toNat
    have hTdiv := qPochhammerZ_neg_natCast_div_eq_prod hq0 (div_ne_zero hq0 hx0) (P * x) m
    rw [show q / (q / x) = x by field_simp [hq0, hx0]] at hTdiv
    have hxm_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hx_inf m
    have hP_rew : (1 - P * q ^ ((2 : ℤ) * -(m : ℤ))) = (q ^ (2 * m) - P) * (q ^ (2 * m))⁻¹ := by
      rw [show (2 : ℤ) * -(m : ℤ) = -((2 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero (2 * m) hq0]
    have hpow_m : ((P * q / Q ^ 2) ^ m * (P * q / R ^ 2) ^ m * (P * q / S ^ 2) ^ m *
        ((q ^ (2 * m))⁻¹ * ((q / x) ^ m)⁻¹ *
          (q * P ^ 2 / (Q * R * S * (q / x))) ^ (-(m : ℤ)))) = (P / (Q * R * S)) ^ m := by
      rw [zpow_neg, zpow_natCast]
      simp only [sq, div_eq_mul_inv, mul_inv, inv_inv, mul_pow, inv_pow, two_mul, pow_add]
      field_simp [pow_ne_zero m hq0, pow_ne_zero m hP0, pow_ne_zero m hQ0,
        pow_ne_zero m hR0, pow_ne_zero m hS0, pow_ne_zero m hx0]
    rw [show k = -(m : ℤ) by omega, baileyPsi66Term_def, hPqT, mul_div_four_eq,
      qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hQ0 m,
      qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hR0 m,
      qPochhammerZ_neg_wellPoised_ratio hq0 hP0 hS0 m,
      hTdiv, hP_rew, qPochhammerInf_eq_qPochhammer_mul hq x m, ← hpow_m]
    simp only [div_eq_mul_inv, mul_inv]
    trans ((1 - P) * (1 - P)⁻¹) * (qPochhammer x q m * (qPochhammer x q m)⁻¹) *
        ((q ^ (2 * m) - P) * (qPochhammer (Q / P) q m * qPochhammer (R / P) q m *
          qPochhammer (S / P) q m * ((qPochhammer (q / Q) q m)⁻¹ * (qPochhammer (q / R) q m)⁻¹ *
            (qPochhammer (q / S) q m)⁻¹)) * qPochhammerInf (P * x) q *
          qPochhammerInf (x * q ^ m) q * (∏ j ∈ Finset.range m, (P * x - q ^ (j + 1))) *
          ((P * q * (Q ^ 2)⁻¹) ^ m * (P * q * (R ^ 2)⁻¹) ^ m * (P * q * (S ^ 2)⁻¹) ^ m *
            ((q ^ (2 * m))⁻¹ * ((q * x⁻¹) ^ m)⁻¹ *
              (q * P ^ 2 * (Q * R * S * (q * x⁻¹))⁻¹) ^ (-(m : ℤ)))))
    · rw [mul_inv_cancel₀ h1P, mul_inv_cancel₀ hxm_ne, one_mul, one_mul]; ring_nf
    · ring_nf

private lemma norm_qPochhammerInf_le_bound {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ} {v : ℂ} (hv : ‖v‖ ≤ r) :
    ‖qPochhammerInf v q‖ ≤ (1 + r) * Real.exp (‖q‖ * r / (1 - ‖q‖)) :=
  (norm_qPochhammerInf_le hq v).trans
    (mul_le_mul ((norm_sub_le (1 : ℂ) v).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (norm_nonneg q)) (by linarith)))
      (Real.exp_nonneg _) (by linarith [(norm_nonneg v).trans hv]))

private lemma uniform_bound_baileyTerm_on_closedBall {P Q R S q : ℂ} (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hqQ : qPochhammerInf (q / Q) q ≠ 0)
    (hqR : qPochhammerInf (q / R) q ≠ 0) (hqS : qPochhammerInf (q / S) q ≠ 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < ‖Q * R * S / P ^ 2‖) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ k : ℤ, ∀ x ∈ Metric.closedBall (0 : ℂ) r,
      ‖baileyTerm P Q R S q k x‖ ≤ u k := by
  set R0 : ℝ := ‖Q * R * S / P ^ 2‖
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hrR_P : ‖P‖ * r < ‖Q * R * S / P‖ := by
    have hnorm : ‖Q * R * S / P‖ = ‖P‖ * R0 := by
      simp only [R0, norm_div, sq, norm_mul P P, mul_assoc]; field_simp [hP_pos.ne']
    exact hnorm ▸ mul_lt_mul_of_pos_left hrR hP_pos
  obtain ⟨C1, hC1, ρ1, hρ1, hb1⟩ := exists_geometric_bound_prod_sub_pow hq hr0 hrR
  obtain ⟨C2, hC2, ρ2, hρ2, hb2⟩ :=
    exists_geometric_bound_prod_sub_pow hq (mul_nonneg (norm_nonneg P) hr0) hrR_P
  let Cx : ℝ := (1 + r) * Real.exp (‖q‖ * r / (1 - ‖q‖))
  let CPx : ℝ := (1 + ‖P‖ * r) * Real.exp (‖q‖ * (‖P‖ * r) / (1 - ‖q‖))
  let Bpos : ℝ := qRatioCap q ‖Q‖ ‖P * q / Q‖ ‖qPochhammerInf (P * q / Q) q‖ *
    qRatioCap q ‖R‖ ‖P * q / R‖ ‖qPochhammerInf (P * q / R) q‖ *
    qRatioCap q ‖S‖ ‖P * q / S‖ ‖qPochhammerInf (P * q / S) q‖
  let Bneg : ℝ := qRatioCap q ‖Q / P‖ ‖q / Q‖ ‖qPochhammerInf (q / Q) q‖ *
    qRatioCap q ‖R / P‖ ‖q / R‖ ‖qPochhammerInf (q / R) q‖ *
    qRatioCap q ‖S / P‖ ‖q / S‖ ‖qPochhammerInf (q / S) q‖
  have hq1 : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hCx : 0 ≤ Cx := by dsimp only [Cx]; positivity
  have hCPx : 0 ≤ CPx := by dsimp only [CPx]; positivity
  have hBpos : 0 ≤ Bpos := by dsimp only [Bpos, qRatioCap]; positivity
  have hBneg : 0 ≤ Bneg := by dsimp only [Bneg, qRatioCap]; positivity
  let Kpos : ℝ := (1 + ‖P‖) * Bpos * Cx * CPx * C1
  let Kneg : ℝ := (1 + ‖P‖) * Bneg * CPx * Cx * C2
  let u : ℤ → ℝ := fun k ↦ if 0 ≤ k then Kpos * ρ1 ^ k.toNat else Kneg * ρ2 ^ (-k).toNat
  have hu_sum : Summable u := by
    refine Summable.of_nat_of_neg_add_one
      (((summable_geometric_of_lt_one hρ1.1.le hρ1.2).mul_left Kpos).congr fun m ↦ by simp [u])
      ((((summable_geometric_of_lt_one hρ2.1.le hρ2.2).comp_injective
        (add_left_injective 1)).mul_left Kneg).congr fun m ↦ ?_)
    dsimp only [u, Function.comp_apply]; split_ifs with h <;> [omega; congr 1]
  refine ⟨u, hu_sum, fun k x hx ↦ ?_⟩
  have hxr : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  unfold baileyTerm; simp only [u]; split_ifs with hk
  · set m : ℕ := k.toNat
    have h1 : ‖1 - P * q ^ (2 * m)‖ ≤ 1 + ‖P‖ := by
      have : ‖P * q ^ (2 * m)‖ ≤ ‖P‖ := by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg P)
          (pow_le_one₀ (norm_nonneg q) hq.le)
      exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
    have hfrac := norm_three_qRatio_le_cap hq (a₁ := Q) (a₂ := R) (a₃ := S) le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl (norm_pos_iff.mpr hPQ) (norm_pos_iff.mpr hPR) (norm_pos_iff.mpr hPS)
      le_rfl le_rfl le_rfl m
    have hx_le := norm_qPochhammerInf_le_bound hq hxr
    have hPxq_le : ‖qPochhammerInf (P * x * q ^ m) q‖ ≤ CPx := by
      refine norm_qPochhammerInf_le_bound hq (r := ‖P‖ * r) ?_
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)).trans
        (mul_le_mul_of_nonneg_left hxr (norm_nonneg P))
    have hprod_le : ‖∏ j ∈ Finset.range m, (x - q ^ (j + 1))‖ *
        ‖(P ^ 2 / (Q * R * S)) ^ m‖ ≤ C1 * ρ1 ^ m := by
      rw [norm_pow, show ‖P ^ 2 / (Q * R * S)‖ = R0⁻¹ by simp only [R0, norm_div, inv_div],
        inv_pow, ← div_eq_mul_inv]
      exact hb1 x hxr m
    rw [show ∀ a b c d e f : ℂ, a * b * c * d * e * f = (a * b * c * d) * (e * f) by
        intros; ring, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have hhead := mul_le_mul (mul_le_mul (mul_le_mul h1 hfrac (norm_nonneg _) (by positivity))
      hx_le (norm_nonneg _) (by positivity)) hPxq_le (norm_nonneg _) (by positivity)
    exact (mul_le_mul hhead hprod_le (by positivity) (by positivity)).trans_eq (by ring)
  · set m : ℕ := (-k).toNat
    have h1 : ‖q ^ (2 * m) - P‖ ≤ 1 + ‖P‖ := by
      have : ‖q ^ (2 * m)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      exact (norm_sub_le (q ^ (2 * m)) P).trans (by linarith)
    have hfrac := norm_three_qRatio_le_cap hq (a₁ := Q / P) (a₂ := R / P) (a₃ := S / P)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (norm_pos_iff.mpr hqQ) (norm_pos_iff.mpr hqR)
      (norm_pos_iff.mpr hqS) le_rfl le_rfl le_rfl m
    have hPx_le := norm_qPochhammerInf_le_bound hq (r := ‖P‖ * r)
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hxr (norm_nonneg P))
    have hxqm_le : ‖qPochhammerInf (x * q ^ m) q‖ ≤ Cx := by
      refine norm_qPochhammerInf_le_bound hq ?_
      rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg x)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans hxr
    have hprod_le : ‖∏ j ∈ Finset.range m, (P * x - q ^ (j + 1))‖ *
        ‖(P / (Q * R * S)) ^ m‖ ≤ C2 * ρ2 ^ m := by
      rw [norm_pow,
        show ‖P / (Q * R * S)‖ = ‖Q * R * S / P‖⁻¹ by rw [norm_div, norm_div, inv_div],
        inv_pow, ← div_eq_mul_inv]
      exact hb2 (P * x) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hxr (norm_nonneg P)) m
    rw [show ∀ a b c d e f : ℂ, a * b * c * d * e * f = (a * b * c * d) * (e * f) by
        intros; ring, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have hhead := mul_le_mul (mul_le_mul (mul_le_mul h1 hfrac (norm_nonneg _) (by positivity))
      hPx_le (norm_nonneg _) (by positivity)) hxqm_le (norm_nonneg _) (by positivity)
    exact (mul_le_mul hhead hprod_le (by positivity) (by positivity)).trans_eq (by ring)

private lemma differentiableOn_baileyLHS {P Q R S q : ℂ} (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hqQ : qPochhammerInf (q / Q) q ≠ 0)
    (hqR : qPochhammerInf (q / R) q ≠ 0) (hqS : qPochhammerInf (q / S) q ≠ 0) :
    DifferentiableOn ℂ (baileyLHS P Q R S q) (Metric.ball 0 ‖Q * R * S / P ^ 2‖) := by
  intro x hx
  have hxR : ‖x‖ < ‖Q * R * S / P ^ 2‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  set r : ℝ := (‖x‖ + ‖Q * R * S / P ^ 2‖) / 2
  have hr0 : 0 ≤ r := by positivity
  have hrR : r < ‖Q * R * S / P ^ 2‖ := by dsimp only [r]; linarith
  have hxr : x ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith
  obtain ⟨u, hu_sum, hu_bound⟩ := uniform_bound_baileyTerm_on_closedBall hq hP0 hQ0 hR0 hS0
    hPQ hPR hPS hqQ hqR hqS hr0 hrR
  have hunif : TendstoUniformlyOn (fun (s : Finset ℤ) (w : ℂ) ↦ ∑ k ∈ s, baileyTerm P Q R S q k w)
      (baileyLHS P Q R S q) Filter.atTop (Metric.closedBall (0 : ℂ) r) :=
    tendstoUniformlyOn_tsum hu_sum hu_bound
  have hloc := (hunif.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hdiff_s : ∀ᶠ s : Finset ℤ in Filter.atTop,
      DifferentiableOn ℂ (fun w : ℂ ↦ ∑ k ∈ s, baileyTerm P Q R S q k w)
        (Metric.ball (0 : ℂ) r) := Filter.Eventually.of_forall fun s ↦ by
    rw [show (fun w : ℂ ↦ ∑ k ∈ s, baileyTerm P Q R S q k w) =
        ∑ k ∈ s, baileyTerm P Q R S q k from by ext w; simp]
    exact DifferentiableOn.sum fun k _ ↦ (differentiable_baileyTerm P Q R S hq k).differentiableOn
  exact ((hloc.differentiableOn hdiff_s Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds hxr)).differentiableWithinAt

private lemma differentiableOn_baileyRHS {P Q R S q : ℂ} (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hqQ : qPochhammerInf (q / Q) q ≠ 0)
    (hqR : qPochhammerInf (q / R) q ≠ 0) (hqS : qPochhammerInf (q / S) q ≠ 0) :
    DifferentiableOn ℂ (baileyRHS P Q R S q) (Metric.ball 0 ‖Q * R * S / P ^ 2‖) := by
  unfold baileyRHS
  have hdiv : ∀ c d : ℂ, Differentiable ℂ (fun x : ℂ ↦ qPochhammerInf (c * x / d) q) :=
    fun c d ↦ (differentiable_qPochhammerInf_left hq).comp
      ((differentiable_id.const_mul c).div_const d)
  have hnum : Differentiable ℂ (fun x : ℂ ↦
      (1 - P) * qPochhammerInf (P * q) q * qPochhammerInf (P * q / (Q * R)) q *
        qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * x / Q) q *
        qPochhammerInf (P * q / (R * S)) q * qPochhammerInf (P * x / R) q *
        qPochhammerInf (P * x / S) q * qPochhammerInf q q * qPochhammerInf (q / P) q) :=
    (((((((hdiv P Q).const_mul _).mul_const _).mul (hdiv P R)).mul (hdiv P S)).mul_const
      _).mul_const _)
  have hden : Differentiable ℂ (fun x : ℂ ↦
      qPochhammerInf (P * q / Q) q * qPochhammerInf (P * q / R) q *
        qPochhammerInf (P * q / S) q * qPochhammerInf (q / Q) q *
        qPochhammerInf (q / R) q * qPochhammerInf (q / S) q *
        qPochhammerInf (P ^ 2 * x / (Q * R * S)) q) :=
    (hdiv (P ^ 2) (Q * R * S)).const_mul _
  refine hnum.differentiableOn.div hden.differentiableOn fun x hx ↦ ?_
  have hxR : ‖x‖ < ‖Q * R * S / P ^ 2‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hnorm_lt : ‖P ^ 2 * x / (Q * R * S)‖ < 1 := by
    rw [norm_div, norm_mul, div_lt_one (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hQ0 hR0) hS0))]
    have hlt := (lt_div_iff₀' (norm_pos_iff.mpr (pow_ne_zero 2 hP0))).mp
      (((norm_div _ _).symm : ‖Q * R * S‖ / ‖P ^ 2‖ = ‖Q * R * S / P ^ 2‖) ▸ hxR)
    simpa only [mul_comm ‖P ^ 2‖ ‖x‖] using hlt
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hPQ hPR) hPS) hqQ) hqR) hqS)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq hnorm_lt)

private lemma qPochhammer_mul_inv_pow_ne_zero_of_lt {P q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {s : ℕ} (hs : ‖q‖ ^ (s + 1) < ‖P‖) :
    qPochhammer (P * q ^ (-(2 * s : ℤ))) q s ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ heq
  have h1 : P * q ^ (-(2 * s : ℤ) + (j : ℤ)) = 1 := by
    rwa [mul_assoc, ← zpow_natCast q j, ← zpow_add₀ hq0] at heq
  have hPeq : P = q ^ (2 * s - j) := by
    have hexp : -(2 * s : ℤ) + (j : ℤ) + ((2 * s - j : ℕ) : ℤ) = 0 := by omega
    calc P = P * q ^ (-(2 * s : ℤ) + (j : ℤ)) * q ^ (2 * s - j) := by
            rw [← zpow_natCast q (2 * s - j), mul_assoc, ← zpow_add₀ hq0,
              hexp, zpow_zero, mul_one]
      _ = q ^ (2 * s - j) := by rw [h1, one_mul]
  have hnorm_le : ‖P‖ ≤ ‖q‖ ^ (s + 1) := by
    rw [hPeq, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  linarith

private lemma qPochhammer_mul_zpow_neg_ne_zero {A q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA0 : A ≠ 0) (hqA : qPochhammerInf (q / A) q ≠ 0) (s : ℕ) :
    qPochhammer (A * q ^ (-(s : ℤ))) q s ≠ 0 := by
  rw [zpow_neg, zpow_natCast, QCalculus.qPochhammer_mul_inv_pow_eq hq0 hA0 s]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero s (by norm_num))
    (pow_ne_zero s hA0)) (inv_ne_zero (pow_ne_zero _ hq0)))
    (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqA s)

private lemma qPochhammerInf_mul_zpow_neg_ne_zero {A q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA0 : A ≠ 0) (hA : qPochhammerInf A q ≠ 0) (hqA : qPochhammerInf (q / A) q ≠ 0) (s : ℕ) :
    qPochhammerInf (A * q ^ (-(s : ℤ))) q ≠ 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul hq _ s,
    show A * q ^ (-(s : ℤ)) * q ^ s = A by
      rw [mul_assoc, ← zpow_natCast q s, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]]
  exact mul_ne_zero (qPochhammer_mul_zpow_neg_ne_zero hq0 hq hA0 hqA s) hA

private lemma qPochhammerInf_mul_zpow_neg_eq_mul {P q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (s : ℕ) :
    qPochhammerInf (P * q ^ (-(s : ℤ))) q =
      (1 - P) * ((-1 : ℂ) ^ s * P ^ s * q ^ (s + 1) / q ^ (s + 2).choose 2) *
        qPochhammer (q / P) q s * qPochhammerInf (P * q) q := by
  have hshift : P * q ^ (-(s : ℤ)) * q ^ (s + 1) = P * q := by
    rw [mul_assoc, ← zpow_natCast q (s + 1), ← zpow_add₀ hq0,
      show -(s : ℤ) + ((s + 1 : ℕ) : ℤ) = 1 by omega, zpow_one]
  have h1 : qPochhammerInf (P * q ^ (-(s : ℤ))) q =
      qPochhammer (P * q ^ (-(s : ℤ))) q (s + 1) * qPochhammerInf (P * q) q := by
    simpa only [hshift] using qPochhammerInf_eq_qPochhammer_mul hq (P * q ^ (-(s : ℤ))) (s + 1)
  have h2 : P * q ^ (-(s : ℤ)) = (P * q) * (q ^ (s + 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast, pow_succ' q s]; field_simp [hq0]
  have h3 := h2 ▸ QCalculus.qPochhammer_mul_inv_pow_eq hq0 (mul_ne_zero hP0 hq0) (s + 1)
  rw [h1, h3, show q / (P * q) = P⁻¹ by field_simp [hq0], qPochhammer_succ',
    show P⁻¹ * q = q / P by ring, show s + 1 + 1 = s + 2 by rfl,
    pow_succ (-1 : ℂ) s, mul_pow, pow_succ P s]
  field_simp [hP0, pow_ne_zero ((s + 2).choose 2) hq0]; ring

private lemma bailey_shift_pow_cancel {P Q R S q : ℂ} (hq0 : q ≠ 0) (hP0 : P ≠ 0)
    (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (s : ℕ) :
    ((-1 : ℂ) ^ s * P ^ s * q ^ (s + 1) / q ^ (s + 2).choose 2) *
        ((-q / Q) ^ s * q ^ s.choose 2 * ((-q / R) ^ s * q ^ s.choose 2) *
          ((-q / S) ^ s * q ^ s.choose 2)) *
        (P * q ^ (s + 1) / (Q * R * S)) ^ (-(s : ℤ)) = 1 := by
  have hcho2 : (s + 2).choose 2 = s.choose 2 + 2 * s + 1 := by
    rw [Nat.choose_succ_succ (s + 1) 1, Nat.choose_succ_succ s 1,
      Nat.choose_one_right, Nat.choose_one_right]; ring
  have hss : 2 * s.choose 2 + s = s * s := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
    cases s with | zero => simp | succ k => simp; ring
  have hexp : (s + 1) + s + s.choose 2 + s + s.choose 2 + s + s.choose 2 =
      (s + 2).choose 2 + s * (s + 1) := by linarith
  have hneg4 : ((-1 : ℂ) ^ s) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm s 4, pow_mul]; norm_num
  have hqpow : q ^ (s + 1) * q ^ s * q ^ s.choose 2 * q ^ s * q ^ s.choose 2 *
      q ^ s * q ^ s.choose 2 = q ^ (s + 2).choose 2 * q ^ (s * (s + 1)) := by
    simp only [← pow_add]; rw [hexp]
  rw [zpow_neg, zpow_natCast]
  simp only [div_pow, mul_pow, ← pow_mul, mul_comm (s + 1) s]
  rw [show (-q) ^ s = (-1 : ℂ) ^ s * q ^ s by rw [neg_eq_neg_one_mul, mul_pow]]
  trans ((-1 : ℂ) ^ s) ^ 4 * (q ^ (s + 1) * q ^ s * q ^ s.choose 2 * q ^ s * q ^ s.choose 2 *
      q ^ s * q ^ s.choose 2) * (P ^ s * Q ^ s * R ^ s * S ^ s) /
      (q ^ (s + 2).choose 2 * q ^ (s * (s + 1)) * (P ^ s * Q ^ s * R ^ s * S ^ s))
  · simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  · rw [hneg4, one_mul, hqpow]
    field_simp [pow_ne_zero _ hq0, pow_ne_zero s hP0, pow_ne_zero s hQ0,
      pow_ne_zero s hR0, pow_ne_zero s hS0]

private lemma shift_qdiv_eq {P X q : ℂ} (hq0 : q ≠ 0) (s : ℕ) :
    (P * q / X) * q ^ (-(s : ℤ)) = (P * q ^ (-(2 * s : ℤ))) * q / (X * q ^ (-(s : ℤ))) := by
  have h : q ^ (-(2 * s : ℤ)) = q ^ (-(s : ℤ)) * q ^ (-(s : ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 2; omega
  rw [h, show P * (q ^ (-(s : ℤ)) * q ^ (-(s : ℤ))) * q / (X * q ^ (-(s : ℤ))) =
      (P * q / X) * q ^ (-(s : ℤ)) * (q ^ (-(s : ℤ)) / q ^ (-(s : ℤ))) by ring,
    div_self (zpow_ne_zero _ hq0), mul_one]

private lemma shift_pair_div_eq {P X Y q : ℂ} (hq0 : q ≠ 0) (hX0 : X ≠ 0) (hY0 : Y ≠ 0) (s : ℕ) :
    (P * q ^ (-(2 * s : ℤ))) * q / ((X * q ^ (-(s : ℤ))) * (Y * q ^ (-(s : ℤ)))) =
      P * q / (X * Y) := by
  have h : q ^ (-(2 * s : ℤ)) = q ^ (-(s : ℤ)) * q ^ (-(s : ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 2; omega
  rw [h]; field_simp [hX0, hY0, zpow_ne_zero (-(s : ℤ)) hq0]

private lemma one_sub_mul_vwpTerm {a b c d q : ℂ} (j : ℕ) :
    (1 - a) * (veryWellPoisedFactor a q j * qPochhammer b q j * qPochhammer c q j *
        qPochhammer d q j /
        (qPochhammer q q j * qPochhammer (a * q / b) q j *
          qPochhammer (a * q / c) q j * qPochhammer (a * q / d) q j) *
        (q * a / (b * c * d)) ^ j) =
      (1 - a * q ^ (2 * j)) *
        (qPochhammer a q j * qPochhammer b q j * qPochhammer c q j * qPochhammer d q j /
          (qPochhammer q q j * qPochhammer (a * q / b) q j *
            qPochhammer (a * q / c) q j * qPochhammer (a * q / d) q j)) *
        (a * q / (b * c * d)) ^ j := by
  have h1 := one_sub_mul_veryWellPoisedFactor a q j
  rw [show q * a / (b * c * d) = a * q / (b * c * d) by ring]
  linear_combination (qPochhammer b q j * qPochhammer c q j * qPochhammer d q j /
    (qPochhammer q q j * qPochhammer (a * q / b) q j * qPochhammer (a * q / c) q j *
      qPochhammer (a * q / d) q j) * (a * q / (b * c * d)) ^ j) * h1

private lemma qPochhammerInf_split_zpow_neg {A B q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {s : ℕ}
    (hB : B * q ^ (-(s : ℤ)) = A) :
    qPochhammerInf A q = qPochhammer A q s * qPochhammerInf B q := by
  have h : A * q ^ s = B := by
    rw [← hB, mul_assoc, ← zpow_natCast q s, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
  rw [← h]; exact qPochhammerInf_eq_qPochhammer_mul hq A s

private lemma bailey_shift_term_assoc {P1 infPw infw P2 qQ qR qS qT pQ pR pS pT
    zS n1 n2 n3 n4 d1 d2 d3 d4 zJ : ℂ} (hP1 : P1 ≠ 0) :
    P1 * infPw * infw * (P2 / P1 * ((qQ * n1) * (qR * n2) * (qS * n3) * (qT * n4)) /
        ((pQ * d1) * (pR * d2) * (pS * d3) * (pT * d4)) * (zS * zJ)) =
      (infPw * infw * ((qQ * qR * qS * qT) / (pQ * pR * pS * pT)) * zS) *
        (P2 * (n4 * n1 * n2 * n3 / (d4 * d1 * d2 * d3)) * zJ) := by
  simp only [div_eq_mul_inv, mul_inv]
  trans (P1 * P1⁻¹) * (P2 * infPw * infw * (qQ * qR * qS * qT) * (n1 * n2 * n3 * n4) *
      (pQ⁻¹ * pR⁻¹ * pS⁻¹ * pT⁻¹) * (d1⁻¹ * d2⁻¹ * d3⁻¹ * d4⁻¹) * (zS * zJ))
  · ring
  · rw [mul_inv_cancel₀ hP1, one_mul]; ring

private lemma bailey_shift_rhs_cancel {P1 infPw infw infPq infQR infQS infRS infPQ infPR infPS
    infz infPwQ infPwR infPwS a's qqs pQ pR pS qQs qRs qSs qPs pFac qQ qR qS zS : ℂ}
    (ha's : a's ≠ 0) (_hqqs : qqs ≠ 0) (hpQ : pQ ≠ 0) (hpR : pR ≠ 0) (hpS : pS ≠ 0)
    (hPwQ : infPwQ ≠ 0) (hPwR : infPwR ≠ 0) (hPwS : infPwS ≠ 0)
    (hpow : pFac * (qQ * qR * qS) * zS = 1) :
    (infPw * infw * (((qQ / qQs) * (qR / qRs) * (qS / qSs) * a's⁻¹) /
        (pQ⁻¹ * pR⁻¹ * pS⁻¹ * qqs⁻¹)) * zS) *
      (a's * (P1 * pFac * qPs * infPq) * infQR * infQS * infRS /
        ((pQ * infPQ) * (pR * infPR) * (pS * infPS) * infz)) =
      P1 * infPq * infQR * infQS * infPwQ * infRS * infPwR * infPwS *
        (qqs * infPw) * (qPs * infw) /
        (infPQ * infPR * infPS * (qQs * infPwQ) * (qRs * infPwR) * (qSs * infPwS) * infz) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have h1 : (a's⁻¹ * a's) * (pQ * pQ⁻¹) * (pR * pR⁻¹) * (pS * pS⁻¹) = 1 := by
    rw [inv_mul_cancel₀ ha's, mul_inv_cancel₀ hpQ, mul_inv_cancel₀ hpR, mul_inv_cancel₀ hpS]; ring
  have h2 : (infPwQ * infPwQ⁻¹) * (infPwR * infPwR⁻¹) * (infPwS * infPwS⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hPwQ, mul_inv_cancel₀ hPwR, mul_inv_cancel₀ hPwS]; ring
  calc _ = ((a's⁻¹ * a's) * (pQ * pQ⁻¹) * (pR * pR⁻¹) * (pS * pS⁻¹)) *
          (pFac * (qQ * qR * qS) * zS) *
          (P1 * infPq * infQR * infQS * infRS * qPs * qqs * infPw * infw *
            (qQs⁻¹ * qRs⁻¹ * qSs⁻¹ * infPQ⁻¹ * infPR⁻¹ * infPS⁻¹ * infz⁻¹)) := by ring
    _ = (infPwQ * infPwQ⁻¹) * (infPwR * infPwR⁻¹) * (infPwS * infPwS⁻¹) *
          (P1 * infPq * infQR * infQS * infRS * qPs * qqs * infPw * infw *
            (qQs⁻¹ * qRs⁻¹ * qSs⁻¹ * infPQ⁻¹ * infPR⁻¹ * infPS⁻¹ * infz⁻¹)) := by
        rw [h1, hpow, h2, one_mul, one_mul]
    _ = _ := by ring

private lemma baileyRHS_shift_eq {P Q R S q w a' b' c' d' z' : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hqQ : qPochhammerInf (q / Q) q ≠ 0) (hqR : qPochhammerInf (q / R) q ≠ 0)
    (hqS : qPochhammerInf (q / S) q ≠ 0) (s : ℕ) (hw : w = q ^ (s + 1) / P)
    (ha' : a' = P * q ^ (-(2 * s : ℤ))) (hb' : b' = Q * q ^ (-(s : ℤ)))
    (hc' : c' = R * q ^ (-(s : ℤ))) (hd' : d' = S * q ^ (-(s : ℤ)))
    (hz'_eq : z' = P * q ^ (s + 1) / (Q * R * S))
    (ha's : qPochhammer a' q s ≠ 0) (hqq_s : qPochhammer q q s ≠ 0)
    (hpQ_s : qPochhammer (a' * q / b') q s ≠ 0) (hpR_s : qPochhammer (a' * q / c') q s ≠ 0)
    (hpS_s : qPochhammer (a' * q / d') q s ≠ 0) :
    (qPochhammerInf (P * w) q * qPochhammerInf w q *
        ((qPochhammerZ Q q (-(s : ℤ)) * qPochhammerZ R q (-(s : ℤ)) *
          qPochhammerZ S q (-(s : ℤ)) * qPochhammerZ (q / w) q (-(s : ℤ))) /
          (qPochhammerZ (P * q / Q) q (-(s : ℤ)) * qPochhammerZ (P * q / R) q (-(s : ℤ)) *
            qPochhammerZ (P * q / S) q (-(s : ℤ)) * qPochhammerZ (P * w) q (-(s : ℤ)))) *
        z' ^ (-(s : ℤ))) *
      ((1 - a') * (qPochhammerInf (a' * q) q * qPochhammerInf (a' * q / (b' * c')) q *
        qPochhammerInf (a' * q / (b' * d')) q * qPochhammerInf (a' * q / (c' * d')) q /
        (qPochhammerInf (a' * q / b') q * qPochhammerInf (a' * q / c') q *
          qPochhammerInf (a' * q / d') q * qPochhammerInf z' q))) =
      baileyRHS P Q R S q w := by
  have hPw : P * w = q ^ (s + 1) := by rw [hw]; exact mul_div_cancel₀ _ hP0
  have hqw : q / w = P * q ^ (-(s : ℤ)) := by
    rw [hw, zpow_neg, zpow_natCast, pow_succ q s]; field_simp [hq0, hP0]
  have ha'_mul : P * q ^ (-(s : ℤ)) * q ^ (-(s : ℤ)) = a' := by
    rw [ha', mul_assoc, ← zpow_add₀ hq0]; congr 2; omega
  have hPw_s : P * w * q ^ (-(s : ℤ)) = q := by
    rw [hPw, ← zpow_natCast q (s + 1), ← zpow_add₀ hq0,
      show ((s + 1 : ℕ) : ℤ) + -(s : ℤ) = 1 by omega, zpow_one]
  have hqX_split : ∀ X : ℂ, qPochhammerInf (q / X) q =
      qPochhammer (q / X) q s * qPochhammerInf (P * w / X) q := fun X ↦ by
    simpa only [hPw, show q / X * q ^ s = q ^ (s + 1) / X by rw [pow_succ' q s]; ring] using
      qPochhammerInf_eq_qPochhammer_mul hq (q / X) s
  have hqQ_split := hqX_split Q; have hqR_split := hqX_split R; have hqS_split := hqX_split S
  have hqP_split : qPochhammerInf (q / P) q = qPochhammer (q / P) q s * qPochhammerInf w q := by
    simpa only [show q / P * q ^ s = w by rw [hw, pow_succ' q s]; ring] using
      qPochhammerInf_eq_qPochhammer_mul hq (q / P) s
  have hq_split : qPochhammerInf q q = qPochhammer q q s * qPochhammerInf (P * w) q := by
    simpa only [hPw, pow_succ' q s] using qPochhammerInf_eq_qPochhammer_mul hq q s
  have ha'_split : qPochhammerInf a' q = qPochhammer a' q s * qPochhammerInf (q / w) q :=
    qPochhammerInf_split_zpow_neg hq0 hq (by rw [hqw]; exact ha'_mul)
  have hp_split : ∀ {X Y : ℂ}, Y = X * q ^ (-(s : ℤ)) → qPochhammerInf (a' * q / Y) q =
      qPochhammer (a' * q / Y) q s * qPochhammerInf (P * q / X) q := fun {X Y} hY ↦
    qPochhammerInf_split_zpow_neg hq0 hq (by rw [ha', hY]; exact shift_qdiv_eq hq0 s)
  have hpQ_split := hp_split hb'; have hpR_split := hp_split hc'; have hpS_split := hp_split hd'
  have hqw_mul : (1 - a') * qPochhammerInf (a' * q) q =
      qPochhammer a' q s * qPochhammerInf (q / w) q := by
    rw [← qPochhammerInf_eq_mul_shift hq a', ha'_split]
  have hpair_div : ∀ {X Y X' Y' : ℂ}, X ≠ 0 → Y ≠ 0 → X' = X * q ^ (-(s : ℤ)) →
      Y' = Y * q ^ (-(s : ℤ)) → a' * q / (X' * Y') = P * q / (X * Y) := fun hX hY hX' hY' ↦ by
    rw [ha', hX', hY']; exact shift_pair_div_eq hq0 hX hY s
  have hpair_QR := hpair_div hQ0 hR0 hb' hc'; have hpair_QS := hpair_div hQ0 hS0 hb' hd'
  have hpair_RS := hpair_div hR0 hS0 hc' hd'
  unfold baileyRHS
  rw [hpair_QR, hpair_QS, hpair_RS, show P ^ 2 * w / (Q * R * S) = z' by
      rw [hz'_eq, sq, mul_assoc P P w, hPw],
    ← mul_div_assoc (1 - a'),
    show (1 - a') * (qPochhammerInf (a' * q) q * qPochhammerInf (P * q / (Q * R)) q *
        qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * q / (R * S)) q) =
      ((1 - a') * qPochhammerInf (a' * q) q) * qPochhammerInf (P * q / (Q * R)) q *
        qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * q / (R * S)) q by ring,
    hqw_mul, hqw, qPochhammerInf_mul_zpow_neg_eq_mul hq0 hq hP0 s,
    hpQ_split, hpR_split, hpS_split, hqQ_split, hqR_split, hqS_split, hqP_split, hq_split,
    qPochhammerZ_neg_natCast_eq_div hq0 hQ0 s, qPochhammerZ_neg_natCast_eq_div hq0 hR0 s,
    qPochhammerZ_neg_natCast_eq_div hq0 hS0 s, qPochhammerZ_neg_natCast,
    qPochhammerZ_neg_natCast, qPochhammerZ_neg_natCast, qPochhammerZ_neg_natCast,
    qPochhammerZ_neg_natCast, ha'_mul,
    show (P * q / Q) * q ^ (-(s : ℤ)) = a' * q / b' by rw [ha', hb']; exact shift_qdiv_eq hq0 s,
    show (P * q / R) * q ^ (-(s : ℤ)) = a' * q / c' by rw [ha', hc']; exact shift_qdiv_eq hq0 s,
    show (P * q / S) * q ^ (-(s : ℤ)) = a' * q / d' by rw [ha', hd']; exact shift_qdiv_eq hq0 s,
    hPw_s]
  refine bailey_shift_rhs_cancel ha's hqq_s hpQ_s hpR_s hpS_s
    (right_ne_zero_of_mul (hqQ_split ▸ hqQ)) (right_ne_zero_of_mul (hqR_split ▸ hqR))
    (right_ne_zero_of_mul (hqS_split ▸ hqS)) ?_
  have hc := bailey_shift_pow_cancel hq0 hP0 hQ0 hR0 hS0 s
  rwa [← hz'_eq] at hc

private lemma baileyLHS_pow_succ_eq_baileyRHS {P Q R S q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hqQ : qPochhammerInf (q / Q) q ≠ 0)
    (hqR : qPochhammerInf (q / R) q ≠ 0) (hqS : qPochhammerInf (q / S) q ≠ 0)
    (hQP : qPochhammerInf (Q / P) q ≠ 0) (hRP : qPochhammerInf (R / P) q ≠ 0)
    (hSP : qPochhammerInf (S / P) q ≠ 0) {s : ℕ}
    (hkU : q ^ (s + 1) / P ∈ Metric.ball (0 : ℂ) ‖Q * R * S / P ^ 2‖)
    (hw_lt1 : ‖q ^ (s + 1) / P‖ < 1) (hsP : ‖q‖ ^ (s + 1) < ‖P‖) :
    baileyLHS P Q R S q (q ^ (s + 1) / P) = baileyRHS P Q R S q (q ^ (s + 1) / P) := by
  let w : ℂ := q ^ (s + 1) / P
  let a' : ℂ := P * q ^ (-(2 * s : ℤ)); let b' : ℂ := Q * q ^ (-(s : ℤ))
  let c' : ℂ := R * q ^ (-(s : ℤ)); let d' : ℂ := S * q ^ (-(s : ℤ))
  let z' : ℂ := a' * q / (b' * c' * d')
  have h1P : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hw0 : w ≠ 0 := div_ne_zero (pow_ne_zero _ hq0) hP0
  have hPw : P * w = q ^ (s + 1) := mul_div_cancel₀ _ hP0
  have hqw : q / w = P * q ^ (-(s : ℤ)) := by
    dsimp only [w]; rw [zpow_neg, zpow_natCast, pow_succ q s]; field_simp [hq0, hP0]
  have hw_inf : qPochhammerInf w q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hw_lt1
  have hPw_inf : qPochhammerInf (P * w) q ≠ 0 := hPw ▸ qPochhammerInf_ne_zero_of_norm_lt_one hq
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero s))
  have hzero_lt : ∀ k < -(s : ℤ), baileyTerm P Q R S q k w = 0 := fun k hk ↦ by
    have hprod : ∏ j ∈ Finset.range (-k).toNat, (P * w - q ^ (j + 1)) = 0 := by
      rw [hPw]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : s < (-k).toNat)) (sub_self _)
    dsimp only [baileyTerm]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hprod]; ring
  have hz'_eq : z' = P * q ^ (s + 1) / (Q * R * S) := by
    have hs3 : q ^ (-(s : ℤ)) * (q ^ (-(s : ℤ)) * q ^ (-(s : ℤ))) = q ^ (-(3 * s : ℤ)) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 2; omega
    have hs2 : q ^ (-(2 * s : ℤ)) * q = q ^ (-(3 * s : ℤ)) * q ^ (s + 1) := by
      rw [← zpow_natCast q (s + 1), ← zpow_add₀ hq0,
        show q ^ (-(2 * s : ℤ)) * q = q ^ (-(2 * s : ℤ)) * q ^ (1 : ℤ) by rw [zpow_one],
        ← zpow_add₀ hq0, show -(2 * s : ℤ) + 1 = -(3 * s : ℤ) + ((s + 1 : ℕ) : ℤ) by omega]
    dsimp only [z', a', b', c', d']
    rw [show P * q ^ (-(2 * s : ℤ)) * q / (Q * q ^ (-(s : ℤ)) * (R * q ^ (-(s : ℤ))) *
        (S * q ^ (-(s : ℤ)))) = (P * (q ^ (-(2 * s : ℤ)) * q)) /
        (Q * R * S * (q ^ (-(s : ℤ)) * (q ^ (-(s : ℤ)) * q ^ (-(s : ℤ))))) by ring,
      hs3, hs2, show P * (q ^ (-(3 * s : ℤ)) * q ^ (s + 1)) =
        P * q ^ (s + 1) * q ^ (-(3 * s : ℤ)) by ring,
      mul_div_mul_right _ _ (zpow_ne_zero (-(3 * s : ℤ)) hq0)]
  have hz'_sim : P ^ 2 * w / (Q * R * S) = z' := by rw [hz'_eq, sq, mul_assoc P P w, hPw]
  have hz'_qw : q * P ^ 2 / (Q * R * S * (q / w)) = z' := by
    rw [← hz'_sim]; field_simp [hq0, hQ0, hR0, hS0, hw0]
  have hz'_lt : ‖z'‖ < 1 := by
    have hwb : ‖w‖ < ‖Q * R * S / P ^ 2‖ := by simpa [w, dist_zero_right] using hkU
    rw [← hz'_sim, norm_div, norm_mul, div_lt_one (norm_pos_iff.mpr
      (mul_ne_zero (mul_ne_zero hQ0 hR0) hS0))]
    exact (lt_div_iff₀' (norm_pos_iff.mpr (pow_ne_zero 2 hP0))).mp (by rwa [← norm_div])
  have hz'0 : z' ≠ 0 := hz'_eq ▸ div_ne_zero (mul_ne_zero hP0 (pow_ne_zero _ hq0))
    (mul_ne_zero (mul_ne_zero hQ0 hR0) hS0)
  have hinf_shift : ∀ {X : ℂ}, X ≠ 0 → qPochhammerInf (P * q / X) q ≠ 0 →
      qPochhammerInf (X / P) q ≠ 0 →
      qPochhammerInf ((P * q ^ (-(2 * s : ℤ))) * q / (X * q ^ (-(s : ℤ)))) q ≠ 0 :=
    fun {X} hX hPX hXP ↦ by
      rw [← shift_qdiv_eq hq0 s]
      exact qPochhammerInf_mul_zpow_neg_ne_zero hq0 hq (div_ne_zero (mul_ne_zero hP0 hq0) hX)
        hPX (by rwa [show q / (P * q / X) = X / P by field_simp [hq0, hP0, hX]]) s
  have hab' := hinf_shift hQ0 hPQ hQP; have hac' := hinf_shift hR0 hPR hRP
  have had' := hinf_shift hS0 hPS hSP
  have ha's := qPochhammer_mul_inv_pow_ne_zero_of_lt hq0 hq hsP
  have hb's := qPochhammer_mul_zpow_neg_ne_zero hq0 hq hQ0 hqQ s
  have hc's := qPochhammer_mul_zpow_neg_ne_zero hq0 hq hR0 hqR s
  have hd's := qPochhammer_mul_zpow_neg_ne_zero hq0 hq hS0 hqS s
  have hpQ_s := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hab' s
  have hpR_s := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hac' s
  have hpS_s := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq had' s
  have hqq_s := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq s
  have hPw_s : P * w * q ^ (-(s : ℤ)) = q := by
    rw [hPw, ← zpow_natCast q (s + 1), ← zpow_add₀ hq0,
      show ((s + 1 : ℕ) : ℤ) + -(s : ℤ) = 1 by omega, zpow_one]
  let K₀ : ℂ := qPochhammerInf (P * w) q * qPochhammerInf w q *
    ((qPochhammerZ Q q (-(s : ℤ)) * qPochhammerZ R q (-(s : ℤ)) *
      qPochhammerZ S q (-(s : ℤ)) * qPochhammerZ (q / w) q (-(s : ℤ))) /
      (qPochhammerZ (P * q / Q) q (-(s : ℤ)) * qPochhammerZ (P * q / R) q (-(s : ℤ)) *
        qPochhammerZ (P * q / S) q (-(s : ℤ)) * qPochhammerZ (P * w) q (-(s : ℤ)))) *
    z' ^ (-(s : ℤ))
  have hshift_term : ∀ j : ℕ, baileyTerm P Q R S q ((j : ℤ) - (s : ℤ)) w =
      K₀ * ((1 - a') * (veryWellPoisedFactor a' q j * qPochhammer b' q j * qPochhammer c' q j *
        qPochhammer d' q j /
        (qPochhammer q q j * qPochhammer (a' * q / b') q j *
          qPochhammer (a' * q / c') q j * qPochhammer (a' * q / d') q j) *
        (q * a' / (b' * c' * d')) ^ j)) := fun j ↦ by
    rw [baileyTerm_eq_mul_baileyPsi66Term hq0 hq hP0 hP1 hQ0 hR0 hS0 hw0 hw_inf hPw_inf,
      baileyPsi66Term_def, show P * q / (q / w) = P * w by field_simp [hq0], hz'_qw,
      one_sub_mul_vwpTerm j,
      show P * q ^ ((2 : ℤ) * ((j : ℤ) - (s : ℤ))) = a' * q ^ (2 * j) by
        rw [show (2 : ℤ) * ((j : ℤ) - (s : ℤ)) = -(2 * s : ℤ) + ((2 * j : ℕ) : ℤ) by omega,
          zpow_add₀ hq0, zpow_natCast]; dsimp only [a']; ring,
      show z' ^ ((j : ℤ) - (s : ℤ)) = z' ^ (-(s : ℤ)) * z' ^ j by
        rw [sub_eq_add_neg, zpow_add₀ hz'0, zpow_natCast, mul_comm],
      qPochhammerZ_sub_natCast hq0 hb's, qPochhammerZ_sub_natCast hq0 hc's,
      qPochhammerZ_sub_natCast hq0 hd's,
      qPochhammerZ_sub_natCast hq0 (by rwa [hqw, show P * q ^ (-(s : ℤ)) * q ^ (-(s : ℤ)) = a' by
        dsimp only [a']; rw [mul_assoc, ← zpow_add₀ hq0]; congr 2; omega]),
      qPochhammerZ_sub_natCast hq0 (by rwa [shift_qdiv_eq hq0 s]),
      qPochhammerZ_sub_natCast hq0 (by rwa [shift_qdiv_eq hq0 s]),
      qPochhammerZ_sub_natCast hq0 (by rwa [shift_qdiv_eq hq0 s]),
      qPochhammerZ_sub_natCast hq0 (by rwa [hPw_s])]
    dsimp only [K₀, a', b', c', d', z']
    simp only [hqw, show P * q ^ (-(s : ℤ)) * q ^ (-(s : ℤ)) = P * q ^ (-(2 * s : ℤ)) by
        rw [mul_assoc, ← zpow_add₀ hq0]; congr 2; omega,
      shift_qdiv_eq hq0 s, hPw_s]
    exact bailey_shift_term_assoc h1P
  have hz'_lt' : ‖q * a' / (b' * c' * d')‖ < 1 := by
    rwa [show q * a' / (b' * c' * d') = a' * q / (b' * c' * d') by ring]
  have hsum_vwp : Summable fun j : ℕ ↦
      veryWellPoisedFactor a' q j * qPochhammer b' q j * qPochhammer c' q j * qPochhammer d' q j /
        (qPochhammer q q j * qPochhammer (a' * q / b') q j *
          qPochhammer (a' * q / c') q j * qPochhammer (a' * q / d') q j) *
        (q * a' / (b' * c' * d')) ^ j := by
    refine ((QCalculus.summable_norm_sixPhiFive_mul_qPochhammerInf a' b' c' d' hq
      hz'_lt').of_norm.div_const (qPochhammerInf (a' * q / b') q *
        qPochhammerInf (a' * q / c') q * qPochhammerInf (a' * q / d') q)).congr fun j ↦ ?_
    have hbf := qPochhammerInf_eq_qPochhammer_mul hq (a' * q / b') j
    have hcf := qPochhammerInf_eq_qPochhammer_mul hq (a' * q / c') j
    have hdf := qPochhammerInf_eq_qPochhammer_mul hq (a' * q / d') j
    set ib := qPochhammerInf (a' * q / b' * q ^ j) q
    set ic := qPochhammerInf (a' * q / c' * q ^ j) q
    set id' := qPochhammerInf (a' * q / d' * q ^ j) q
    rw [hbf, hcf, hdf]
    field_simp [left_ne_zero_of_mul (hbf ▸ hab'), left_ne_zero_of_mul (hcf ▸ hac'),
      left_ne_zero_of_mul (hdf ▸ had'), right_ne_zero_of_mul (hbf ▸ hab'),
      right_ne_zero_of_mul (hcf ▸ hac'), right_ne_zero_of_mul (hdf ▸ had')]
  have hsum_phi := hsum_vwp.hasSum
  have hphi_eq := QCalculus.tsum_sixPhiFive_vwp a' b' c' d' hq
    (mul_ne_zero hQ0 (zpow_ne_zero _ hq0)) (mul_ne_zero hR0 (zpow_ne_zero _ hq0))
    (mul_ne_zero hS0 (zpow_ne_zero _ hq0)) hz'_lt' hab' hac' had'
  have hsum_m := (hsum_phi.mul_left (1 - a')).mul_left K₀
  rw [hsum_phi.tsum_eq, hphi_eq] at hsum_m
  rw [baileyLHS, ((TauCeti.hasSum_int_iff_natCast_sub hzero_lt).mpr
    (hsum_m.congr_fun fun j ↦ hshift_term j)).tsum_eq,
    show q * a' / (b' * c' * d') = a' * q / (b' * c' * d') by ring]
  exact baileyRHS_shift_eq hq0 hq hP0 hQ0 hR0 hS0 hqQ hqR hqS s
    rfl rfl rfl rfl rfl hz'_eq ha's hqq_s hpQ_s hpR_s hpS_s

private lemma tsum_bailey_psi66_of_qDiv_ne {P Q R S T q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hconv : ‖q * P ^ 2 / (Q * R * S * T)‖ < 1)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hPT : qPochhammerInf (P * q / T) q ≠ 0)
    (hqQ : qPochhammerInf (q / Q) q ≠ 0) (hqR : qPochhammerInf (q / R) q ≠ 0)
    (hqS : qPochhammerInf (q / S) q ≠ 0) (hqT : qPochhammerInf (q / T) q ≠ 0)
    (hQP : qPochhammerInf (Q / P) q ≠ 0) (hRP : qPochhammerInf (R / P) q ≠ 0)
    (hSP : qPochhammerInf (S / P) q ≠ 0) :
    (∑' k : ℤ, baileyPsi66Term P Q R S T q k) =
      qPochhammerInf (P * q) q * qPochhammerInf (P * q / (Q * R)) q *
          qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * q / (Q * T)) q *
          qPochhammerInf (P * q / (R * S)) q * qPochhammerInf (P * q / (R * T)) q *
          qPochhammerInf (P * q / (S * T)) q * qPochhammerInf q q * qPochhammerInf (q / P) q /
        (qPochhammerInf (P * q / Q) q * qPochhammerInf (P * q / R) q *
          qPochhammerInf (P * q / S) q * qPochhammerInf (P * q / T) q *
          qPochhammerInf (q / Q) q * qPochhammerInf (q / R) q *
          qPochhammerInf (q / S) q * qPochhammerInf (q / T) q *
          qPochhammerInf (q * P ^ 2 / (Q * R * S * T)) q) := by
  set Rlim : ℝ := ‖Q * R * S / P ^ 2‖; set U : Set ℂ := Metric.ball 0 Rlim
  have hR_pos : 0 < Rlim := norm_pos_iff.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero hQ0 hR0) hS0) (pow_ne_zero 2 hP0))
  have hF_an : AnalyticOnNhd ℂ (baileyLHS P Q R S q) U := (differentiableOn_baileyLHS hq hP0 hQ0
    hR0 hS0 hPQ hPR hPS hqQ hqR hqS).analyticOnNhd Metric.isOpen_ball
  have hG_an : AnalyticOnNhd ℂ (baileyRHS P Q R S q) U := (differentiableOn_baileyRHS hq hP0 hQ0
    hR0 hS0 hPQ hPR hPS hqQ hqR hqS).analyticOnNhd Metric.isOpen_ball
  let w : ℕ → ℂ := fun s ↦ q ^ (s + 1) / P
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds (0 : ℂ)) := by
    simpa [w, zero_div] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (Filter.tendsto_add_atTop_nat 1)).div_const P
  have hw_nhds : Filter.Tendsto w Filter.atTop (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨hw_lim, Filter.Eventually.of_forall fun s ↦ div_ne_zero (pow_ne_zero (s + 1) hq0) hP0⟩
  have hev_eq : ∀ᶠ s : ℕ in Filter.atTop, baileyLHS P Q R S q (w s) = baileyRHS P Q R S q (w s) :=
    ((hw_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos))).and
      ((hw_lim.norm.eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))).and
        (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using hq)).comp
          (Filter.tendsto_add_atTop_nat 1)).eventually
          (Iio_mem_nhds (norm_pos_iff.mpr hP0))))).mono fun _ ⟨h1, h2, h3⟩ ↦
      baileyLHS_pow_succ_eq_baileyRHS hq0 hq hP0 hP1 hQ0 hR0 hS0 hPQ hPR hPS hqQ hqR hqS
        hQP hRP hSP h1 h2 h3
  have heqOn : Set.EqOn (baileyLHS P Q R S q) (baileyRHS P Q R S q) U :=
    hF_an.eqOn_of_preconnected_of_frequently_eq hG_an (convex_ball (0 : ℂ) Rlim).isPreconnected
      (Metric.mem_ball_self hR_pos) (hw_nhds.frequently hev_eq.frequently)
  have hxU : q / T ∈ U := by
    have hlt : ‖q * P ^ 2‖ / ‖Q * R * S * T‖ < 1 := by simpa only [norm_div] using hconv
    have h2 : ‖q‖ * ‖P ^ 2‖ < ‖Q * R * S‖ * ‖T‖ := by
      simpa only [norm_mul, mul_assoc] using (div_lt_one (norm_pos_iff.mpr
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ0 hR0) hS0) hT0))).mp hlt
    rw [Metric.mem_ball, dist_zero_right, norm_div]
    dsimp only [Rlim]
    rw [norm_div, div_lt_div_iff₀ (norm_pos_iff.mpr hT0) (norm_pos_iff.mpr (pow_ne_zero 2 hP0))]
    exact h2
  have hx_eq := heqOn hxU
  have hPqx : P * (q / T) = P * q / T := by ring
  have hLHS : baileyLHS P Q R S q (q / T) =
      (1 - P) * qPochhammerInf (P * q / T) q * qPochhammerInf (q / T) q *
        ∑' k : ℤ, baileyPsi66Term P Q R S T q k := by
    unfold baileyLHS; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [baileyTerm_eq_mul_baileyPsi66Term hq0 hq hP0 hP1 hQ0 hR0 hS0 (div_ne_zero hq0 hT0)
      hqT (hPqx ▸ hPT) k, hPqx, show q / (q / T) = T by field_simp [hq0]]
  rw [hLHS, baileyRHS] at hx_eq
  rw [mul_assoc (1 - P), mul_assoc (1 - P),
    show ∀ a b c d e f g h i j k : ℂ, a * b * c * d * e * f * g * h * i * j / k =
      a * (b * c * d * e * f * g * h * i * j / k) by intros; ring] at hx_eq
  have hx1 := mul_left_cancel₀ (sub_ne_zero.mpr hP1.symm) hx_eq
  have hdiv := congrArg
    (· / (qPochhammerInf (P * q / T) q * qPochhammerInf (q / T) q)) hx1
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hPT hqT)] at hdiv
  rw [hdiv, div_div, show P * (q / T) / Q = P * q / (Q * T) by ring,
    show P * (q / T) / R = P * q / (R * T) by ring,
    show P * (q / T) / S = P * q / (S * T) by ring,
    show P ^ 2 * (q / T) / (Q * R * S) = q * P ^ 2 / (Q * R * S * T) by ring]
  congr 1; ring

private lemma exists_pos_qPochhammerInf_one_add_mul_ne_zero {A q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hA : A ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → qPochhammerInf ((1 + (t : ℂ)) * A) q ≠ 0 := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (div_pos one_pos (mul_pos two_pos (norm_pos_iff.mpr hA))) hq
  have hfin : ∀ s : Finset ℕ, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∀ k ∈ s, (1 + (t : ℂ)) * A * q ^ k ≠ 1 := by
    intro s; induction s using Finset.induction with
    | empty => exact ⟨1, one_pos, fun _ _ _ _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
    | @insert m s _ ih =>
      obtain ⟨δ₁, hδ₁, hs⟩ := ih
      by_cases hm1 : (A * q ^ m)⁻¹ = 1
      · refine ⟨δ₁, hδ₁, fun t ht0 htδ k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · intro h_eq
          have h1 : 1 + (t : ℂ) = 1 := by
            rw [← mul_inv_cancel_right₀ (mul_ne_zero hA (pow_ne_zero k hq0)) (1 + (t : ℂ)),
              ← mul_assoc, h_eq, hm1, one_mul]
          exact absurd (Complex.ofReal_eq_zero.mp (by linear_combination h1)) (ne_of_gt ht0)
        · exact hs t ht0 htδ k hks
      · have hpos : 0 < ‖(A * q ^ m)⁻¹ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hm1)
        refine ⟨min δ₁ ‖(A * q ^ m)⁻¹ - 1‖, lt_min hδ₁ hpos, fun t ht0 htδ k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · intro h_eq
          have hnorm : ‖(1 + (t : ℂ)) - 1‖ < ‖(A * q ^ k)⁻¹ - 1‖ := by
            simpa [Complex.norm_real, Real.norm_of_nonneg ht0.le] using
              lt_of_lt_of_le htδ (min_le_right _ _)
          apply hnorm.ne; congr 2
          rw [← mul_inv_cancel_right₀ (mul_ne_zero hA (pow_ne_zero k hq0)) (1 + (t : ℂ)),
            ← mul_assoc, h_eq, one_mul]
        · exact hs t ht0 (lt_of_lt_of_le htδ (min_le_left _ _)) k hks
  obtain ⟨δ₀, hδ₀, hδ⟩ := hfin (Finset.range K)
  refine ⟨min 1 δ₀, lt_min one_pos hδ₀, fun t ht0 htδ ↦ qPochhammerInf_ne_zero hq fun k hk ↦ ?_⟩
  by_cases hkK : k < K
  · exact hδ t ht0 (lt_of_lt_of_le htδ (min_le_right _ _)) k (Finset.mem_range.mpr hkK) hk
  · have hnorm : ‖(1 + (t : ℂ)) * A * q ^ k‖ < 1 := by
      have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
      have hg : ‖1 + (t : ℂ)‖ < 2 := by
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have hqk : ‖q‖ ^ k < 1 / (2 * ‖A‖) :=
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)).trans_lt hK
      have hA0 : 0 < ‖A‖ := norm_pos_iff.mpr hA
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg.le hA0.le)
        (by positivity)).trans_lt ((mul_lt_mul_of_pos_left hqk (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity)))
    rw [hk, norm_one] at hnorm; exact absurd hnorm (lt_irrefl 1)

private lemma tendsto_qPochhammer_comp {α : Type*} {l : Filter α} {f : α → ℂ} {a q : ℂ}
    (m : ℕ) (hf : Filter.Tendsto f l (nhds a)) :
    Filter.Tendsto (fun x ↦ qPochhammer (f x) q m) l (nhds (qPochhammer a q m)) := by
  induction m with
  | zero => simpa using tendsto_const_nhds
  | succ n ih =>
    simpa only [qPochhammer_succ] using ih.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub
      (hf.mul_const (q ^ n)))

/-- **Bailey's very-well-poised ${}_6\psi_6$ summation formula** (reduced form, valid over
$\mathbb{C}$): for $0 < \lVert q \rVert < 1$, $P \notin \{0, 1\}$, $Q, R, S, T \ne 0$,
$\lVert q P^2 / (Q R S T) \rVert < 1$, and nonvanishing denominator infinite products,
\[
  \sum_{k \in \mathbb{Z}} B_k(P; Q, R, S, T; q)
  = \frac{(P q, P q / (Q R), P q / (Q S), P q / (Q T), P q / (R S), P q / (R T),
      P q / (S T), q, q / P; q)_\infty}
    {(P q / Q, P q / R, P q / S, P q / T, q / Q, q / R, q / S, q / T,
      q P^2 / (Q R S T); q)_\infty}.
\] -/
theorem tsum_bailey_psi66 {P Q R S T q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hconv : ‖q * P ^ 2 / (Q * R * S * T)‖ < 1)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hPT : qPochhammerInf (P * q / T) q ≠ 0)
    (hqQ : qPochhammerInf (q / Q) q ≠ 0) (hqR : qPochhammerInf (q / R) q ≠ 0)
    (hqS : qPochhammerInf (q / S) q ≠ 0) (hqT : qPochhammerInf (q / T) q ≠ 0) :
    (∑' k : ℤ, baileyPsi66Term P Q R S T q k) =
      qPochhammerInf (P * q) q * qPochhammerInf (P * q / (Q * R)) q *
          qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * q / (Q * T)) q *
          qPochhammerInf (P * q / (R * S)) q * qPochhammerInf (P * q / (R * T)) q *
          qPochhammerInf (P * q / (S * T)) q * qPochhammerInf q q * qPochhammerInf (q / P) q /
        (qPochhammerInf (P * q / Q) q * qPochhammerInf (P * q / R) q *
          qPochhammerInf (P * q / S) q * qPochhammerInf (P * q / T) q *
          qPochhammerInf (q / Q) q * qPochhammerInf (q / R) q *
          qPochhammerInf (q / S) q * qPochhammerInf (q / T) q *
          qPochhammerInf (q * P ^ 2 / (Q * R * S * T)) q) := by
  let g : ℝ → ℂ := fun t ↦ 1 + (t : ℂ)
  have hg_lim : Filter.Tendsto g (𝓝[>] (0 : ℝ)) (nhds (1 : ℂ)) := by
    simpa [g] using (tendsto_const_nhds (x := (1 : ℂ))).add
      ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hg_pos_norm : ∀ {t : ℝ}, 0 ≤ t → ‖g t‖ = 1 + t := fun {t} ht ↦ by
    rw [show g t = ((1 + t : ℝ) : ℂ) by dsimp only [g]; push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hg_ne0 : ∀ {t : ℝ}, 0 < t → g t ≠ 0 := fun {t} ht h ↦ by
    have := congrArg Complex.re h; simp [g] at this; linarith
  have hinf_of : ∀ {f : ℝ → ℂ}, Filter.Tendsto f (𝓝[>] 0) (nhds 1) → ∀ A : ℂ,
      Filter.Tendsto (fun t : ℝ ↦ qPochhammerInf (A / f t) q) (𝓝[>] 0)
        (nhds (qPochhammerInf A q)) := fun hf A ↦
    ((differentiable_qPochhammerInf_left hq).continuous.tendsto A).comp
      (by simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := A)).div hf one_ne_zero)
  have hinf_div := hinf_of hg_lim
  have hinf_div2 := hinf_of (by simpa only [mul_one] using hg_lim.mul hg_lim)
  have hinf_div3 := hinf_of (by simpa only [mul_one] using (hg_lim.mul hg_lim).mul hg_lim)
  have hinf_low : ∀ {A : ℂ}, qPochhammerInf A q ≠ 0 →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ‖qPochhammerInf A q‖ / 2 ≤ ‖qPochhammerInf (A / g t) q‖ :=
    fun {A} hA ↦ (hinf_div A).norm.eventually (Ici_mem_nhds (by linarith [norm_pos_iff.mpr hA]))
  obtain ⟨δQ, hδQ0, hδQ⟩ :=
    exists_pos_qPochhammerInf_one_add_mul_ne_zero hq0 hq (div_ne_zero hQ0 hP0)
  obtain ⟨δR, hδR0, hδR⟩ :=
    exists_pos_qPochhammerInf_one_add_mul_ne_zero hq0 hq (div_ne_zero hR0 hP0)
  obtain ⟨δS, hδS0, hδS⟩ :=
    exists_pos_qPochhammerInf_one_add_mul_ne_zero hq0 hq (div_ne_zero hS0 hP0)
  have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧
      qPochhammerInf (g t * Q / P) q ≠ 0 ∧ qPochhammerInf (g t * R / P) q ≠ 0 ∧
      qPochhammerInf (g t * S / P) q ≠ 0 ∧
      ‖qPochhammerInf (P * q / Q) q‖ / 2 ≤ ‖qPochhammerInf (P * q / (g t * Q)) q‖ ∧
      ‖qPochhammerInf (P * q / R) q‖ / 2 ≤ ‖qPochhammerInf (P * q / (g t * R)) q‖ ∧
      ‖qPochhammerInf (P * q / S) q‖ / 2 ≤ ‖qPochhammerInf (P * q / (g t * S)) q‖ ∧
      ‖qPochhammerInf (q / Q) q‖ / 2 ≤ ‖qPochhammerInf (q / (g t * Q)) q‖ ∧
      ‖qPochhammerInf (q / R) q‖ / 2 ≤ ‖qPochhammerInf (q / (g t * R)) q‖ ∧
      ‖qPochhammerInf (q / S) q‖ / 2 ≤ ‖qPochhammerInf (q / (g t * S)) q‖ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
      nhdsWithin_le_nhds (Iio_mem_nhds hδQ0), nhdsWithin_le_nhds (Iio_mem_nhds hδR0),
      nhdsWithin_le_nhds (Iio_mem_nhds hδS0), hinf_low hPQ, hinf_low hPR, hinf_low hPS,
      hinf_low hqQ, hinf_low hqR, hinf_low hqS] with
      t ht0 ht1 hQt hRt hSt hpQ hpR hpS hqQt hqRt hqSt
    have hdiv_rw : ∀ (A X : ℂ), A / (g t * X) = (A / X) / g t := fun A X ↦ by
      rw [mul_comm (g t) X, ← div_div]
    rw [mul_div_assoc (g t) Q P, mul_div_assoc (g t) R P, mul_div_assoc (g t) S P,
      hdiv_rw (P * q) Q, hdiv_rw (P * q) R, hdiv_rw (P * q) S,
      hdiv_rw q Q, hdiv_rw q R, hdiv_rw q S]
    exact ⟨ht0, ht1.le, hδQ t ht0 hQt, hδR t ht0 hRt, hδS t ht0 hSt,
      hpQ, hpR, hpS, hqQt, hqRt, hqSt⟩
  let zB : ℝ := ‖q * P ^ 2 / (Q * R * S * T)‖; let CP : ℝ := (1 + ‖P‖) / ‖1 - P‖
  let Bpos : ℝ := qRatioCap q (2 * ‖Q‖) ‖P * q / Q‖ (‖qPochhammerInf (P * q / Q) q‖ / 2) *
    qRatioCap q (2 * ‖R‖) ‖P * q / R‖ (‖qPochhammerInf (P * q / R) q‖ / 2) *
    qRatioCap q (2 * ‖S‖) ‖P * q / S‖ (‖qPochhammerInf (P * q / S) q‖ / 2) *
    qRatioCap q ‖T‖ ‖P * q / T‖ ‖qPochhammerInf (P * q / T) q‖
  let Bneg : ℝ := qRatioCap q (2 * ‖Q / P‖) ‖q / Q‖ (‖qPochhammerInf (q / Q) q‖ / 2) *
    qRatioCap q (2 * ‖R / P‖) ‖q / R‖ (‖qPochhammerInf (q / R) q‖ / 2) *
    qRatioCap q (2 * ‖S / P‖) ‖q / S‖ (‖qPochhammerInf (q / S) q‖ / 2) *
    qRatioCap q ‖T / P‖ ‖q / T‖ ‖qPochhammerInf (q / T) q‖
  let u : ℤ → ℝ := fun k ↦ if 0 ≤ k then CP * Bpos * zB ^ k.toNat else CP * Bneg * zB ^ (-k).toNat
  have hu_sum : Summable u := Summable.of_nat_of_neg_add_one
    (((summable_geometric_of_lt_one (norm_nonneg _) hconv).mul_left (CP * Bpos)).congr
      fun m ↦ by simp only [u, zB, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast])
    ((((summable_geometric_of_lt_one (norm_nonneg _) hconv).comp_injective
      (add_left_injective 1)).mul_left (CP * Bneg)).congr fun m ↦ by
      dsimp only [u, zB, Function.comp_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show (-(-((m : ℤ) + 1))).toNat = m + 1 by omega])
  have hz_le : ∀ {t : ℝ}, 0 ≤ t →
      ‖q * P ^ 2 / ((g t * Q) * (g t * R) * (g t * S) * T)‖ ≤ zB := fun {t} ht ↦ by
    have hg1 : 1 ≤ ‖g t‖ := by rw [hg_pos_norm ht]; linarith
    rw [show (g t * Q) * (g t * R) * (g t * S) * T = (Q * R * S * T) * (g t * g t * g t) by ring,
      ← div_div, norm_div]
    exact div_le_self (norm_nonneg _) (by rw [norm_mul, norm_mul]; nlinarith)
  have h_bound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : ℤ,
      ‖baileyPsi66Term P (g t * Q) (g t * R) (g t * S) T q k‖ ≤ u k :=
    hev_t.mono fun t ⟨ht0, ht1, _, _, _, hpQ, hpR, hpS, hqQt, hqRt, hqSt⟩ k ↦ by
      have hg2 : ‖g t‖ ≤ 2 := by rw [hg_pos_norm ht0.le]; linarith
      have hg1 : 1 ≤ ‖g t‖ := by rw [hg_pos_norm ht0.le]; linarith
      have hdiv_le : ∀ A X : ℂ, ‖A / (g t * X)‖ ≤ ‖A / X‖ := fun A X ↦ by
        rw [mul_comm (g t) X, ← div_div, norm_div]; exact div_le_self (norm_nonneg _) hg1
      have hmul_le : ∀ A : ℂ, ‖g t * A‖ ≤ 2 * ‖A‖ := fun A ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hg2 (norm_nonneg A)
      dsimp only [u]; split_ifs with hk
      · set m : ℕ := k.toNat; rw [show k = (m : ℤ) by omega]
        exact norm_baileyPsi66Term_nonneg_le_cap hq (hmul_le Q) (hmul_le R) (hmul_le S) le_rfl
          (hdiv_le (P * q) Q) (hdiv_le (P * q) R) (hdiv_le (P * q) S) le_rfl
          (by positivity) (by positivity) (by positivity) (norm_pos_iff.mpr hPT)
          hpQ hpR hpS le_rfl (hz_le ht0.le) m
      · set m : ℕ := (-k).toNat; rw [show k = -(m : ℤ) by omega]
        exact norm_baileyPsi66Term_neg_le_cap hq0 hq hP0 (mul_ne_zero (hg_ne0 ht0) hQ0)
          (mul_ne_zero (hg_ne0 ht0) hR0) (mul_ne_zero (hg_ne0 ht0) hS0) hT0
          (by rw [mul_div_assoc]; exact hmul_le (Q / P))
          (by rw [mul_div_assoc]; exact hmul_le (R / P))
          (by rw [mul_div_assoc]; exact hmul_le (S / P)) le_rfl
          (hdiv_le q Q) (hdiv_le q R) (hdiv_le q S) le_rfl
          (by positivity) (by positivity) (by positivity) (norm_pos_iff.mpr hqT)
          hqQt hqRt hqSt le_rfl (hz_le ht0.le) m
  have hterm_tend : ∀ k : ℤ, Filter.Tendsto
      (fun t : ℝ ↦ baileyPsi66Term P (g t * Q) (g t * R) (g t * S) T q k)
      (𝓝[>] 0) (nhds (baileyPsi66Term P Q R S T q k)) := fun k ↦ by
    have hdiv_lim : ∀ A : ℂ, Filter.Tendsto (fun t : ℝ ↦ A / g t) (𝓝[>] 0) (nhds A) := fun A ↦ by
      simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := A)).div hg_lim one_ne_zero
    have hmul_lim : ∀ A : ℂ, Filter.Tendsto (fun t : ℝ ↦ g t * A) (𝓝[>] 0) (nhds A) := fun A ↦ by
      simpa only [one_mul] using hg_lim.mul_const A
    have hzm_lim : Filter.Tendsto (fun t : ℝ ↦
        q * P ^ 2 / ((g t * Q) * (g t * R) * (g t * S) * T))
        (𝓝[>] 0) (nhds (q * P ^ 2 / (Q * R * S * T))) :=
      (tendsto_const_nhds (x := q * P ^ 2)).div (by simpa only [one_mul] using
        (((hg_lim.mul_const Q).mul (hg_lim.mul_const R)).mul (hg_lim.mul_const S)).mul_const T)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ0 hR0) hS0) hT0)
    by_cases hk : 0 ≤ k
    · set m : ℕ := k.toNat; have hkm : k = (m : ℤ) := (Int.toNat_of_nonneg hk).symm
      have hnum_t := (((tendsto_qPochhammer_comp (q := q) m (hmul_lim Q)).mul
        (tendsto_qPochhammer_comp (q := q) m (hmul_lim R))).mul
        (tendsto_qPochhammer_comp (q := q) m (hmul_lim S))).mul_const (qPochhammer T q m)
      have hden_t := (((tendsto_qPochhammer_comp (q := q) m (hdiv_lim (P * q / Q))).mul
        (tendsto_qPochhammer_comp (q := q) m (hdiv_lim (P * q / R)))).mul
        (tendsto_qPochhammer_comp (q := q) m (hdiv_lim (P * q / S)))).mul_const
        (qPochhammer (P * q / T) q m)
      have hden_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hPQ m)
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hPR m))
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hPS m))
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hPT m)
      rw [hkm]; simp only [baileyPsi66Term_def, qPochhammerZ_natCast, zpow_natCast]
      rw [mul_div_assoc ((1 - P * q ^ ((2 : ℤ) * (m : ℤ))) / (1 - P))]
      refine ((tendsto_const_nhds.mul (hnum_t.div hden_t hden_ne)).mul (hzm_lim.pow m)).congr
        fun t ↦ ?_
      simp only [Pi.div_def, show ∀ X : ℂ, P * q / X / g t = P * q / (g t * X) by
        intro X; rw [div_div, mul_comm X (g t)]]
      rw [mul_div_assoc ((1 - P * q ^ ((2 : ℤ) * (m : ℤ))) / (1 - P))]
    · push Not at hk; set m : ℕ := (-k).toNat
      have hkm : k = -(m : ℤ) := by have : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega); omega
      have hnum_t := (((tendsto_qPochhammer_comp (q := q) m (hmul_lim (Q / P))).mul
        (tendsto_qPochhammer_comp (q := q) m (hmul_lim (R / P)))).mul
        (tendsto_qPochhammer_comp (q := q) m (hmul_lim (S / P)))).mul_const
        (qPochhammer (T / P) q m)
      have hden_t := (((tendsto_qPochhammer_comp (q := q) m (hdiv_lim (q / Q))).mul
        (tendsto_qPochhammer_comp (q := q) m (hdiv_lim (q / R)))).mul
        (tendsto_qPochhammer_comp (q := q) m (hdiv_lim (q / S)))).mul_const
        (qPochhammer (q / T) q m)
      have hden_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqQ m)
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqR m))
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqS m))
        (QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqT m)
      rw [hkm, baileyPsi66Term_neg_natCast hq0 hP0 hQ0 hR0 hS0 hT0 m]
      refine ((tendsto_const_nhds.mul (hnum_t.div hden_t hden_ne)).mul (hzm_lim.pow m)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [baileyPsi66Term_neg_natCast hq0 hP0 (mul_ne_zero (hg_ne0 ht) hQ0)
        (mul_ne_zero (hg_ne0 ht) hR0) (mul_ne_zero (hg_ne0 ht) hS0) hT0 m]
      simp only [Pi.div_def,
        show ∀ X : ℂ, g t * X / P = g t * (X / P) by intro X; rw [mul_div_assoc],
        show ∀ X : ℂ, q / (g t * X) = q / X / g t by intro X; rw [mul_comm (g t) X, ← div_div]]
  have hLHS_lim := tendsto_tsum_of_dominated_convergence hu_sum hterm_tend h_bound
  let rhsFn : ℂ → ℂ → ℂ → ℂ → ℂ := fun Q' R' S' z' ↦
    qPochhammerInf (P * q) q * qPochhammerInf (P * q / (Q' * R')) q *
      qPochhammerInf (P * q / (Q' * S')) q * qPochhammerInf (P * q / (Q' * T)) q *
      qPochhammerInf (P * q / (R' * S')) q * qPochhammerInf (P * q / (R' * T)) q *
      qPochhammerInf (P * q / (S' * T)) q * qPochhammerInf q q * qPochhammerInf (q / P) q /
      (qPochhammerInf (P * q / Q') q * qPochhammerInf (P * q / R') q *
        qPochhammerInf (P * q / S') q * qPochhammerInf (P * q / T) q *
        qPochhammerInf (q / Q') q * qPochhammerInf (q / R') q *
        qPochhammerInf (q / S') q * qPochhammerInf (q / T) q * qPochhammerInf z' q)
  have hRHS_lim : Filter.Tendsto (fun t : ℝ ↦ rhsFn (g t * Q) (g t * R) (g t * S)
        (q * P ^ 2 / ((g t * Q) * (g t * R) * (g t * S) * T)))
      (𝓝[>] 0) (nhds (rhsFn Q R S (q * P ^ 2 / (Q * R * S * T)))) := by
    have hnum_lim := ((((((((tendsto_const_nhds (x := qPochhammerInf (P * q) q)).mul
      (hinf_div2 (P * q / (Q * R)))).mul (hinf_div2 (P * q / (Q * S)))).mul
      (hinf_div (P * q / (Q * T)))).mul (hinf_div2 (P * q / (R * S)))).mul
      (hinf_div (P * q / (R * T)))).mul (hinf_div (P * q / (S * T)))).mul_const
      (qPochhammerInf q q)).mul_const (qPochhammerInf (q / P) q)
    have hden_lim := ((((((((hinf_div (P * q / Q)).mul (hinf_div (P * q / R))).mul
      (hinf_div (P * q / S))).mul_const (qPochhammerInf (P * q / T) q)).mul
      (hinf_div (q / Q))).mul (hinf_div (q / R))).mul (hinf_div (q / S))).mul_const
      (qPochhammerInf (q / T) q)).mul (hinf_div3 (q * P ^ 2 / (Q * R * S * T)))
    have hden_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hPQ hPR) hPS) hPT) hqQ) hqR) hqS) hqT)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hconv)
    refine (hnum_lim.div hden_lim hden_ne).congr fun t ↦ ?_
    dsimp only [rhsFn]; simp only [Pi.div_def,
      show ∀ A X Y : ℂ, A / (X * Y) / (g t * g t) = A / (g t * X * (g t * Y)) from
        fun A X Y ↦ by rw [div_div]; congr 1; ring,
      show ∀ A X : ℂ, A / X / g t = A / (g t * X) by intro A X; rw [div_div, mul_comm X (g t)],
      show ∀ X : ℂ, g t * (X * T) = g t * X * T by intro X; ring,
      show q * P ^ 2 / (Q * R * S * T) / (g t * g t * g t) =
          q * P ^ 2 / (g t * Q * (g t * R) * (g t * S) * T) by rw [div_div]; congr 1; ring]
  have hpos_ne : ∀ {x : ℂ} {c : ℝ}, 0 < c → c ≤ ‖x‖ → x ≠ 0 :=
    fun hc h ↦ norm_pos_iff.mp (hc.trans_le h)
  have hev_eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∑' k : ℤ, baileyPsi66Term P (g t * Q) (g t * R) (g t * S) T q k) =
        rhsFn (g t * Q) (g t * R) (g t * S)
          (q * P ^ 2 / ((g t * Q) * (g t * R) * (g t * S) * T)) :=
    hev_t.mono fun t ⟨ht0, _, hQPt, hRPt, hSPt, hpQ, hpR, hpS, hqQt, hqRt, hqSt⟩ ↦
      tsum_bailey_psi66_of_qDiv_ne hq0 hq hP0 hP1 (mul_ne_zero (hg_ne0 ht0) hQ0)
        (mul_ne_zero (hg_ne0 ht0) hR0) (mul_ne_zero (hg_ne0 ht0) hS0) hT0
        ((hz_le ht0.le).trans_lt hconv) (hpos_ne (by positivity) hpQ)
        (hpos_ne (by positivity) hpR) (hpos_ne (by positivity) hpS) hPT
        (hpos_ne (by positivity) hqQt) (hpos_ne (by positivity) hqRt)
        (hpos_ne (by positivity) hqSt) hqT hQPt hRPt hSPt
  exact tendsto_nhds_unique (hLHS_lim.congr' hev_eq) hRHS_lim

/-- **Bailey's very-well-poised ${}_6\psi_6$ summation formula** in square-root form over
$\mathbb{C}$ when $u^2 = P$ and $\pm u q^n \ne 1$ for all $n \in \mathbb{Z}$. -/
theorem tsum_bailey_psi66_sq {P u Q R S T q : ℂ} (hu : u ^ 2 = P) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hconv : ‖q * P ^ 2 / (Q * R * S * T)‖ < 1)
    (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1) (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1)
    (hPQ : qPochhammerInf (P * q / Q) q ≠ 0) (hPR : qPochhammerInf (P * q / R) q ≠ 0)
    (hPS : qPochhammerInf (P * q / S) q ≠ 0) (hPT : qPochhammerInf (P * q / T) q ≠ 0)
    (hqQ : qPochhammerInf (q / Q) q ≠ 0) (hqR : qPochhammerInf (q / R) q ≠ 0)
    (hqS : qPochhammerInf (q / S) q ≠ 0) (hqT : qPochhammerInf (q / T) q ≠ 0) :
    (∑' k : ℤ, (qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k *
          qPochhammerZ Q q k * qPochhammerZ R q k *
          qPochhammerZ S q k * qPochhammerZ T q k) /
        (qPochhammerZ u q k * qPochhammerZ (-u) q k *
          qPochhammerZ (P * q / Q) q k * qPochhammerZ (P * q / R) q k *
          qPochhammerZ (P * q / S) q k * qPochhammerZ (P * q / T) q k) *
        (q * P ^ 2 / (Q * R * S * T)) ^ k) =
      qPochhammerInf (P * q) q * qPochhammerInf (P * q / (Q * R)) q *
          qPochhammerInf (P * q / (Q * S)) q * qPochhammerInf (P * q / (Q * T)) q *
          qPochhammerInf (P * q / (R * S)) q * qPochhammerInf (P * q / (R * T)) q *
          qPochhammerInf (P * q / (S * T)) q * qPochhammerInf q q * qPochhammerInf (q / P) q /
        (qPochhammerInf (P * q / Q) q * qPochhammerInf (P * q / R) q *
          qPochhammerInf (P * q / S) q * qPochhammerInf (P * q / T) q *
          qPochhammerInf (q / Q) q * qPochhammerInf (q / R) q *
          qPochhammerInf (q / S) q * qPochhammerInf (q / T) q *
          qPochhammerInf (q * P ^ 2 / (Q * R * S * T)) q) :=
  (tsum_congr fun k ↦ baileyPsi66Term_eq_sq hu Q R S T hq0 hu_ne hnu_ne k).symm.trans
    (tsum_bailey_psi66 hq0 hq hP0 hP1 hQ0 hR0 hS0 hT0 hconv
      hPQ hPR hPS hPT hqQ hqR hqS hqT)

end BaileyPsi66Analytic

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete nonzero evaluation witness for Bailey's ${}_6\psi_6$ summation over $\mathbb{C}$ at
$P = -1 / 2$, $Q = R = S = T = 3 / 4$, and $q = 1 / 4$. -/
theorem tsum_bailey_psi66_witness :
    (∑' k : ℤ, baileyPsi66Term (-1 / 2 : ℂ) (3 / 4) (3 / 4) (3 / 4) (3 / 4) (1 / 4) k) =
      qPochhammerInf (-1 / 8 : ℂ) (1 / 4) * qPochhammerInf (-2 / 9 : ℂ) (1 / 4) ^ 6 *
          qPochhammerInf (1 / 4 : ℂ) (1 / 4) * qPochhammerInf (-1 / 2 : ℂ) (1 / 4) /
        (qPochhammerInf (-1 / 6 : ℂ) (1 / 4) ^ 4 * qPochhammerInf (1 / 3 : ℂ) (1 / 4) ^ 4 *
          qPochhammerInf (16 / 81 : ℂ) (1 / 4)) ∧
      (∑' k : ℤ, baileyPsi66Term (-1 / 2 : ℂ) (3 / 4) (3 / 4) (3 / 4) (3 / 4) (1 / 4) k) ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hne : ∀ z : ℂ, ‖z‖ < 1 → qPochhammerInf z (1 / 4) ≠ 0 :=
    fun _ hz ↦ qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  let rhs : ℂ := qPochhammerInf (-1 / 8 : ℂ) (1 / 4) * qPochhammerInf (-2 / 9 : ℂ) (1 / 4) ^ 6 *
      qPochhammerInf (1 / 4 : ℂ) (1 / 4) * qPochhammerInf (-1 / 2 : ℂ) (1 / 4) /
    (qPochhammerInf (-1 / 6 : ℂ) (1 / 4) ^ 4 * qPochhammerInf (1 / 3 : ℂ) (1 / 4) ^ 4 *
      qPochhammerInf (16 / 81 : ℂ) (1 / 4))
  have h1 := tsum_bailey_psi66 (P := (-1 / 2 : ℂ)) (Q := 3 / 4) (R := 3 / 4) (S := 3 / 4)
    (T := 3 / 4) (q := 1 / 4) (by norm_num) hq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hne _ (by norm_num)) (hne _ (by norm_num)) (hne _ (by norm_num)) (hne _ (by norm_num))
    (hne _ (by norm_num)) (hne _ (by norm_num)) (hne _ (by norm_num)) (hne _ (by norm_num))
  norm_num at h1; simp only [← neg_div] at h1
  have h2 : (∑' k : ℤ, baileyPsi66Term (-1 / 2 : ℂ) (3 / 4) (3 / 4) (3 / 4) (3 / 4) (1 / 4) k) =
      rhs := by rw [h1]; dsimp only [rhs]; ring
  have hpow : rhs ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _ (by norm_num))
    (pow_ne_zero 6 (hne _ (by norm_num)))) (hne _ (by norm_num))) (hne _ (by norm_num)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (hne _ (by norm_num)))
      (pow_ne_zero 4 (hne _ (by norm_num)))) (hne _ (by norm_num)))
  exact ⟨h2, h2 ▸ hpow⟩

/-- Sharpness of the convergence bound $\lVert q P^2 / (Q R S T) \rVert < 1$: at
$P = -1$, $Q = R = S = T = 1 / 2$, and $q = 1 / 16$ over $\mathbb{C}$ (where
$q P^2 / (Q R S T) = 1$), the bilateral series `QCalculus.baileyPsi66Term` fails to be
summable because the positive-index terms converge to a nonzero limit. -/
theorem not_summable_baileyPsi66Term_at_boundary :
    ¬ Summable (baileyPsi66Term (-1 : ℂ) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 16)) := by
  intro hs
  have hzero := (hs.comp_injective Int.ofNat_injective).tendsto_atTop_zero
  have hq : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  have hnum_ne := qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  have hden_ne := qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num : ‖(-1 / 8 : ℂ)‖ < 1)
  have hfac : Filter.Tendsto (fun m : ℕ ↦ (1 - (-1 : ℂ) * (1 / 16 : ℂ) ^ (2 * m)) / 2)
      Filter.atTop (nhds (1 / 2 : ℂ)) := by
    simpa [pow_mul] using ((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := (-1 : ℂ))).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(1 / 16 : ℂ) ^ 2‖ < 1)))).div_const (2 : ℂ)
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      baileyPsi66Term (-1 : ℂ) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 16) (m : ℤ))
      Filter.atTop (nhds ((1 / 2 : ℂ) * (qPochhammerInf (1 / 2 : ℂ) (1 / 16) ^ 4 /
        qPochhammerInf (-1 / 8 : ℂ) (1 / 16) ^ 4))) := by
    refine (hfac.mul (((tendsto_qPochhammer hq (1 / 2 : ℂ)).pow 4).div
      ((tendsto_qPochhammer hq (-1 / 8 : ℂ)).pow 4) (pow_ne_zero 4 hden_ne))).congr fun m ↦ ?_
    rw [baileyPsi66Term_def]; simp only [qPochhammerZ_natCast,
      show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast]; norm_num; ring
  exact (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 4 hnum_ne)
    (pow_ne_zero 4 hden_ne))) (tendsto_nhds_unique hlim hzero)

end Witnesses

end QCalculus
