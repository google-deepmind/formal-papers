module

public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Algebra.ContinuedFractions.Basic

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Bailey--Daum Summation and Ramanujan's Entry 12 Continued Fraction

This module establishes the Bailey--Daum ($q$-Kummer) summation theorem for basic hypergeometric
series ${}_2\phi_1$ and Ramanujan's general continued fraction identity (Berndt, *Ramanujan's
Notebooks, Part III*, Chapter 16, Entry 12), completely under standard Lean axioms:

1. **Bailey--Daum ($q$-Kummer) summation** (`QSeries.tsum_baileyDaum`, `QSeries.phi21_baileyDaum`):
   over any complete normed field `𝕜`, for $\lVert q \rVert < 1$, $b \ne 0$, $\lVert a \rVert < 1$,
   $\lVert q / b \rVert < 1$, and $(q a / b) q^k \ne 1$,
   ${}_2\phi_1(a, b; q a / b \mid q; -q / b) =
   \frac{(-q; q)_\infty (a q; q^2)_\infty (a q^2 / b^2; q^2)_\infty}
        {(q a / b; q)_\infty (-q / b; q)_\infty}$.
2. **Ramanujan's Entry 12 continued fraction** (`QSeries.ramanujanEntry12ContFract`,
   `QSeries.tendsto_convs_ramanujanEntry12ContFract`,
   `QSeries.tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one`): definition of the generalized
   continued fraction, numerator/denominator recurrences, and convergence of its convergents to
   $\frac{(a^2 q^3; q^4)_\infty (b^2 q^3; q^4)_\infty}{(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty}$
   for all $a, b, q \in \mathbb{C}$ with $\lVert q \rVert < 1$, $\lVert a b \rVert < 1$, and
   nonvanishing denominator.
3. **Non-vacuity and sharpness witnesses**: concrete convergence witnesses for Bailey--Daum and
   Ramanujan's Entry 12 together with the terminating specialization $a = b q$.

## Main declarations

* `QSeries.phi21_baileyDaum`, `QSeries.tsum_baileyDaum`.
* `QSeries.ramanujanEntry12ContFract` and its API (`_def`, `_h`, `_s_get?_zero`, `_s_get?_succ`,
  `not_terminatedAt_ramanujanEntry12ContFract`, `nums_*`, `dens_*`, `convs_*`).
* `QSeries.tendsto_convs_ramanujanEntry12ContFract`,
  `QSeries.tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one`.
* `QSeries.phi21_baileyDaum_witness`, `QSeries.ramanujanEntry12ContFract_witness`,
  `QSeries.tendsto_convs_ramanujanEntry12ContFract_mul_right`.

## Source correspondence

* Literature: B. C. Berndt, *Ramanujan's Notebooks, Part III*, Springer, 1991, Chapter 16,
  Entry 12, p. 24; G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge
  University Press, 2004, Appendix (II.9).

## References

* Dipika Sarkar, S. N. Fathima, *On Ramanujan's $q$-Continued Fractions of Order Thirty-Four and
  Sixty-Eight*, arXiv:2605.28841 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QSeries

section NormHelpers

private lemma norm_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma norm_mul_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {x q : 𝕜} (hx : ‖x‖ < 1)
    (hq : ‖q‖ < 1) (k : ℕ) : ‖x * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hx

private lemma mul_pow_ne_one_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {x q : 𝕜} (hx : ‖x‖ < 1)
    (hq : ‖q‖ < 1) (k : ℕ) : x * q ^ k ≠ 1 := fun h1 ↦ by
  have hlt := norm_mul_pow_lt_one hx hq k; rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma qPochhammer_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) : TauCeti.qPochhammer a q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; exact fun k _ ↦ mul_pow_ne_one_of_norm_lt_one ha hq k

private lemma one_sub_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {x : 𝕜} (hx : ‖x‖ < 1) :
    1 - x ≠ 0 := fun h ↦ by
  rw [(sub_eq_zero.mp h).symm, norm_one] at hx; exact lt_irrefl 1 hx

private lemma one_add_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {x : 𝕜} (hx : ‖x‖ < 1) :
    1 + x ≠ 0 := fun h ↦ by
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hx; exact lt_irrefl 1 hx

private lemma norm_mul_lt_one_of_lt_one {𝕜 : Type*} [NormedField 𝕜] {x y : 𝕜} (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg x) hy.le).trans_lt hx

end NormHelpers

section BaileyDaum

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- The Bailey--Daum ($q$-Kummer) summation theorem for basic hypergeometric series over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$, $b \ne 0$, $\lVert a \rVert < 1$,
$\lVert q / b \rVert < 1$, and $(q a / b) q^k \ne 1$ for all $k$,
${}_2\phi_1(a, b; q a / b \mid q; -q / b) =
\frac{(-q; q)_\infty (a q; q^2)_\infty (a q^2 / b^2; q^2)_\infty}
     {(q a / b; q)_\infty (-q / b; q)_\infty}$. -/
theorem phi21_baileyDaum {a b q : 𝕜} (hq : ‖q‖ < 1) (hb : b ≠ 0) (ha : ‖a‖ < 1)
    (hqb : ‖q / b‖ < 1) (hc : ∀ k : ℕ, (q * a / b) * q ^ k ≠ 1) :
    QCalculus.phi21 a b (q * a / b) q (-(q / b)) =
      (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (a * q) (q ^ 2) *
          TauCeti.qPochhammerInf (a * q ^ 2 / b ^ 2) (q ^ 2)) /
        (TauCeti.qPochhammerInf (q * a / b) q * TauCeti.qPochhammerInf (-(q / b)) q) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hphi : QCalculus.phi21 (0 : 𝕜) b 0 q (-(q / b)) =
        TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (-(q / b)) q := by
      rw [QCalculus.phi21_eq_tsum]
      have hterm : (fun k : ℕ ↦
          TauCeti.qPochhammer (0 : 𝕜) q k * TauCeti.qPochhammer b q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer 0 q k) * (-(q / b)) ^ k) =
          fun k : ℕ ↦ TauCeti.qPochhammer b q k / TauCeti.qPochhammer q q k * (-(q / b)) ^ k := by
        ext k; simp [TauCeti.qPochhammer_zero_left]
      rw [hterm, QCalculus.tsum_qBinomial b hq (by simpa using hqb),
        show b * -(q / b) = -q by field_simp [hb]]
    simp only [mul_zero, zero_div, zero_mul, TauCeti.qPochhammerInf_zero_left, mul_one, one_mul]
    exact hphi
  · have hqz : ‖-(q / b)‖ < 1 := by simpa using hqb
    have hbz : ∀ k : ℕ, b * -(q / b) * q ^ k ≠ 1 := fun k ↦ by
      rw [show b * -(q / b) = -q by field_simp [hb]]
      exact mul_pow_ne_one_of_norm_lt_one (by simpa using hq) hq k
    have hcomm : QCalculus.phi21 a b (q * a / b) q (-(q / b)) =
        QCalculus.phi21 b a (q * a / b) q (-(q / b)) := by
      simp only [QCalculus.phi21_eq_tsum]; congr 1; ext k; ring
    rw [hcomm, QCalculus.heine_first_transform b hq hqz ha ha0 hc hbz,
      show b * -(q / b) = -q by field_simp [hb],
      show q * a / b / a = q / b by field_simp [ha0, hb], QCalculus.phi21_eq_tsum]
    have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hterm : (fun k : ℕ ↦
        TauCeti.qPochhammer (q / b) q k * TauCeti.qPochhammer (-(q / b)) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-q) q k) * a ^ k) =
        fun k : ℕ ↦ TauCeti.qPochhammer (q ^ 2 / b ^ 2) (q ^ 2) k /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * a ^ k := by
      ext k
      rw [← QCalculus.qPochhammer_sq_sq (q / b) q k, ← QCalculus.qPochhammer_sq_sq q q k, div_pow]
    rw [hterm, QCalculus.tsum_qBinomial (q ^ 2 / b ^ 2) hq2 ha]
    have ha_q2 : TauCeti.qPochhammerInf a (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ha
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd a hq,
      show q ^ 2 / b ^ 2 * a = a * q ^ 2 / b ^ 2 by ring]
    field_simp [ha_q2]

/-- Series form of the Bailey--Daum ($q$-Kummer) summation theorem over any complete normed field
`𝕜`. -/
theorem tsum_baileyDaum {a b q : 𝕜} (hq : ‖q‖ < 1) (hb : b ≠ 0) (ha : ‖a‖ < 1)
    (hqb : ‖q / b‖ < 1) (hc : ∀ k : ℕ, (q * a / b) * q ^ k ≠ 1) :
    (∑' k : ℕ,
        TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q * a / b) q k) * (-(q / b)) ^ k) =
      (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (a * q) (q ^ 2) *
          TauCeti.qPochhammerInf (a * q ^ 2 / b ^ 2) (q ^ 2)) /
        (TauCeti.qPochhammerInf (q * a / b) q * TauCeti.qPochhammerInf (-(q / b)) q) := by
  rw [← QCalculus.phi21_eq_tsum]; exact phi21_baileyDaum hq hb ha hqb hc

end BaileyDaum

section Entry12ContFractAPI

variable {K : Type*} [Field K]

/-- Generalized continued fraction for Ramanujan's Entry 12:
$$\cfrac{1}{1 - ab + \cfrac{(a - bq)(b - aq)}{(1 - ab)(q^2 + 1) +
  \cfrac{(a - bq^3)(b - aq^3)}{(1 - ab)(q^4 + 1) + \cdots}}}.$$ -/
def ramanujanEntry12ContFract (a b q : K) : GenContFract K :=
  ⟨0, Stream'.Seq.ofStream fun n ↦ match n with
    | 0 => ⟨1, 1 - a * b⟩
    | m + 1 =>
      ⟨(a - b * q ^ (2 * m + 1)) * (b - a * q ^ (2 * m + 1)),
       (1 - a * b) * (q ^ (2 * (m + 1)) + 1)⟩⟩

/-- Defining representation of `QSeries.ramanujanEntry12ContFract`. -/
theorem ramanujanEntry12ContFract_def (a b q : K) :
    ramanujanEntry12ContFract a b q =
      ⟨0, Stream'.Seq.ofStream fun n ↦ match n with
        | 0 => ⟨1, 1 - a * b⟩
        | m + 1 =>
          ⟨(a - b * q ^ (2 * m + 1)) * (b - a * q ^ (2 * m + 1)),
           (1 - a * b) * (q ^ (2 * (m + 1)) + 1)⟩⟩ := by rfl

@[simp, grind =]
theorem ramanujanEntry12ContFract_h (a b q : K) :
    (ramanujanEntry12ContFract a b q).h = 0 := by rfl

@[simp, grind =]
theorem ramanujanEntry12ContFract_s_get?_zero (a b q : K) :
    (ramanujanEntry12ContFract a b q).s.get? 0 = some ⟨1, 1 - a * b⟩ := by rfl

@[simp, grind =]
theorem ramanujanEntry12ContFract_s_get?_succ (a b q : K) (m : ℕ) :
    (ramanujanEntry12ContFract a b q).s.get? (m + 1) =
      some ⟨(a - b * q ^ (2 * m + 1)) * (b - a * q ^ (2 * m + 1)),
            (1 - a * b) * (q ^ (2 * (m + 1)) + 1)⟩ := by rfl

@[simp]
theorem not_terminatedAt_ramanujanEntry12ContFract (a b q : K) (n : ℕ) :
    ¬ (ramanujanEntry12ContFract a b q).TerminatedAt n := by
  rw [GenContFract.terminatedAt_iff_s_none]; cases n <;> simp

@[grind =]
theorem nums_ramanujanEntry12ContFract_zero (a b q : K) :
    (ramanujanEntry12ContFract a b q).nums 0 = 0 := by rfl

@[simp, grind =]
theorem nums_ramanujanEntry12ContFract_one (a b q : K) :
    (ramanujanEntry12ContFract a b q).nums 1 = 1 := by
  rw [GenContFract.first_num_eq (ramanujanEntry12ContFract_s_get?_zero a b q),
    ramanujanEntry12ContFract_h]; simp

/-- Two-term recurrence for the numerators of `QSeries.ramanujanEntry12ContFract`. -/
theorem nums_ramanujanEntry12ContFract_succ_succ (a b q : K) (n : ℕ) :
    (ramanujanEntry12ContFract a b q).nums (n + 2) =
      (1 - a * b) * (q ^ (2 * (n + 1)) + 1) * (ramanujanEntry12ContFract a b q).nums (n + 1) +
        (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)) *
          (ramanujanEntry12ContFract a b q).nums n := by
  rw [GenContFract.nums_recurrence (ramanujanEntry12ContFract_s_get?_succ a b q n) rfl rfl]

@[simp, grind =]
theorem dens_ramanujanEntry12ContFract_zero (a b q : K) :
    (ramanujanEntry12ContFract a b q).dens 0 = 1 := by rfl

@[simp, grind =]
theorem dens_ramanujanEntry12ContFract_one (a b q : K) :
    (ramanujanEntry12ContFract a b q).dens 1 = 1 - a * b := by
  rw [GenContFract.first_den_eq (ramanujanEntry12ContFract_s_get?_zero a b q)]

/-- Two-term recurrence for the denominators of `QSeries.ramanujanEntry12ContFract`. -/
theorem dens_ramanujanEntry12ContFract_succ_succ (a b q : K) (n : ℕ) :
    (ramanujanEntry12ContFract a b q).dens (n + 2) =
      (1 - a * b) * (q ^ (2 * (n + 1)) + 1) * (ramanujanEntry12ContFract a b q).dens (n + 1) +
        (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)) *
          (ramanujanEntry12ContFract a b q).dens n := by
  rw [GenContFract.dens_recurrence (ramanujanEntry12ContFract_s_get?_succ a b q n) rfl rfl]

/-- Zeroth convergent of `QSeries.ramanujanEntry12ContFract`. -/
@[grind =]
theorem convs_ramanujanEntry12ContFract_zero (a b q : K) :
    (ramanujanEntry12ContFract a b q).convs 0 = 0 := by simp

@[simp, grind =]
theorem convs_ramanujanEntry12ContFract_one (a b q : K) :
    (ramanujanEntry12ContFract a b q).convs 1 = (1 - a * b)⁻¹ := by
  simp [GenContFract.conv_eq_num_div_den]

end Entry12ContFractAPI

section Entry12MinimalSolution

private noncomputable def entry12Coeff (a b q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => ((1 - a * b) - (a ^ 2 + b ^ 2) * q) / ((1 - q ^ 2) * (1 + a * b * q ^ 2))
  | k + 2 =>
    (entry12Coeff a b q (k + 1) * q ^ (2 * k + 2) *
        ((1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * k + 3)) +
      a * b * q ^ (4 * k + 2) * entry12Coeff a b q k) /
      ((1 - q ^ (2 * k + 4)) * (1 + a * b * q ^ (2 * k + 4)))

private lemma entry12Coeff_comm (a b q : ℂ) (k : ℕ) :
    entry12Coeff a b q k = entry12Coeff b a q k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [entry12Coeff]; ring
    | k + 2 =>
      simp only [entry12Coeff]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

private lemma entry12Denom_ne_zero {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (m : ℕ)
    (hm : 1 ≤ m) :
    (1 - q ^ (2 * m)) * (1 + a * b * q ^ (2 * m)) ≠ 0 :=
  mul_ne_zero (one_sub_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by omega)))
    (one_add_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hab hq (2 * m)))

private lemma norm_entry12Denom_ge {a b q : ℂ} {ρ : ℝ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ ≤ ρ)
    (hρ : ρ < 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 - ‖q‖ ^ 2) * (1 - ρ * ‖q‖ ^ 2) ≤ ‖(1 - q ^ (2 * m)) * (1 + a * b * q ^ (2 * m))‖ := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hρ0 : 0 ≤ ρ := (norm_nonneg (a * b)).trans hab
  have hq2_le : ‖q‖ ^ (2 * m) ≤ ‖q‖ ^ 2 := pow_le_pow_of_le_one hq0 hq.le (by omega)
  have h1 : 1 - ‖q‖ ^ 2 ≤ ‖1 - q ^ (2 * m)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (2 * m))
    rw [norm_one, norm_pow] at hrev; linarith
  have h2 : 1 - ρ * ‖q‖ ^ 2 ≤ ‖1 + a * b * q ^ (2 * m)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-(a * b * q ^ (2 * m)))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, norm_pow] at hrev
    linarith [mul_le_mul hab hq2_le (pow_nonneg hq0 _) hρ0]
  rw [norm_mul]
  exact mul_le_mul h1 h2 (by nlinarith) (norm_nonneg _)

private lemma norm_entry12Coeff_le_uniform {q : ℂ} {Ma Mb ρ : ℝ} (hq : ‖q‖ < 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ a b : ℂ, ‖a‖ ≤ Ma → ‖b‖ ≤ Mb → ‖a * b‖ ≤ ρ → ∀ k : ℕ,
      ‖entry12Coeff a b q k‖ ≤ R ^ k * ‖q‖ ^ (k * (k - 1)) := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  set δ : ℝ := (1 - ‖q‖ ^ 2) * (1 - ρ * ‖q‖ ^ 2)
  have hδ : 0 < δ := mul_pos (by nlinarith) (by nlinarith)
  set S : ℝ := 1 + ρ + Ma ^ 2 + Mb ^ 2
  set M : ℝ := S / δ
  have hS : 0 ≤ S := by positivity
  have hM : 0 ≤ M := div_nonneg hS hδ.le
  refine ⟨max 1 (2 * M), le_max_left _ _, fun a b ha hb hab k ↦ ?_⟩
  set R : ℝ := max 1 (2 * M)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2M : 2 * M ≤ R := le_max_right _ _
  have hfac : ∀ j : ℕ, ‖(1 - a * b) - (a ^ 2 + b ^ 2) * q ^ j‖ ≤ S := fun j ↦ by
    have hsq : ‖a ^ 2 + b ^ 2‖ ≤ Ma ^ 2 + Mb ^ 2 := by
      calc ‖a ^ 2 + b ^ 2‖ ≤ ‖a ^ 2‖ + ‖b ^ 2‖ := norm_add_le _ _
        _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by simp [norm_pow]
        _ ≤ Ma ^ 2 + Mb ^ 2 := by gcongr
    calc ‖(1 - a * b) - (a ^ 2 + b ^ 2) * q ^ j‖
        ≤ (1 + ‖a * b‖) + ‖a ^ 2 + b ^ 2‖ * ‖q‖ ^ j := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow]; gcongr
          simpa [norm_one] using norm_sub_le (1 : ℂ) (a * b)
      _ ≤ (1 + ρ) + (Ma ^ 2 + Mb ^ 2) * 1 := by gcongr; exact pow_le_one₀ hq0 hq.le
      _ = S := by ring
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [entry12Coeff]
    | 1 =>
      simp only [entry12Coeff, norm_div, pow_one, tsub_self, mul_zero, pow_zero, mul_one]
      have hden : δ ≤ ‖(1 - q ^ 2) * (1 + a * b * q ^ 2)‖ := by
        simpa using norm_entry12Denom_ge hq hab hρ 1 le_rfl
      calc ‖(1 - a * b) - (a ^ 2 + b ^ 2) * q‖ / ‖(1 - q ^ 2) * (1 + a * b * q ^ 2)‖
          ≤ S / δ := div_le_div₀ hS (by simpa using hfac 1) hδ hden
        _ ≤ R := by linarith
    | k + 2 =>
      simp only [entry12Coeff, norm_div]
      have hden : δ ≤ ‖(1 - q ^ (2 * k + 4)) * (1 + a * b * q ^ (2 * k + 4))‖ := by
        simpa [show 2 * (k + 2) = 2 * k + 4 by omega] using
          norm_entry12Denom_ge hq hab hρ (k + 2) (by omega)
      have hih1 : ‖entry12Coeff a b q (k + 1)‖ ≤ R ^ (k + 1) * ‖q‖ ^ ((k + 1) * k) := by
        simpa using ih (k + 1) (by omega)
      have hih0 : ‖entry12Coeff a b q k‖ ≤ R ^ k * ‖q‖ ^ (k * (k - 1)) := ih k (by omega)
      have hp1 : ‖q‖ ^ ((k + 1) * k) * ‖q‖ ^ (2 * k + 2) = ‖q‖ ^ ((k + 2) * (k + 1)) := by
        rw [← pow_add]; congr 1; ring
      have hp0 : ‖q‖ ^ (4 * k + 2) * ‖q‖ ^ (k * (k - 1)) = ‖q‖ ^ ((k + 2) * (k + 1)) := by
        rw [← pow_add]; congr 1; cases k with | zero => simp | succ m => simp; ring
      have hnum :
          ‖entry12Coeff a b q (k + 1) * q ^ (2 * k + 2) *
              ((1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * k + 3)) +
            a * b * q ^ (4 * k + 2) * entry12Coeff a b q k‖ ≤
          S * (R ^ (k + 1) + R ^ k) * ‖q‖ ^ ((k + 2) * (k + 1)) := by
        calc _ ≤ ‖entry12Coeff a b q (k + 1)‖ * ‖q‖ ^ (2 * k + 2) *
                ‖(1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * k + 3)‖ +
              ‖a * b‖ * ‖q‖ ^ (4 * k + 2) * ‖entry12Coeff a b q k‖ := by
                refine (norm_add_le _ _).trans ?_; simp only [norm_mul, norm_pow]; exact le_rfl
          _ ≤ (R ^ (k + 1) * ‖q‖ ^ ((k + 1) * k)) * ‖q‖ ^ (2 * k + 2) * S +
              S * ‖q‖ ^ (4 * k + 2) * (R ^ k * ‖q‖ ^ (k * (k - 1))) := by
                gcongr
                · exact hfac (2 * k + 3)
                · dsimp only [S]; linarith [sq_nonneg Ma, sq_nonneg Mb]
          _ = S * (R ^ (k + 1) + R ^ k) * ‖q‖ ^ ((k + 2) * (k + 1)) := by
                linear_combination R ^ (k + 1) * S * hp1 + S * R ^ k * hp0
      calc _ ≤ (S * (R ^ (k + 1) + R ^ k) * ‖q‖ ^ ((k + 2) * (k + 1))) / δ :=
            div_le_div₀ (by positivity) hnum hδ hden
        _ = M * (R ^ (k + 1) + R ^ k) * ‖q‖ ^ ((k + 2) * (k + 1)) := by simp only [M]; ring
        _ ≤ M * (R ^ (k + 1) + R ^ (k + 1)) * ‖q‖ ^ ((k + 2) * (k + 1)) := by
            gcongr; exact Nat.le_succ k
        _ = (2 * M) * R ^ (k + 1) * ‖q‖ ^ ((k + 2) * (k + 1)) := by ring
        _ ≤ R * R ^ (k + 1) * ‖q‖ ^ ((k + 2) * (k + 1)) := by gcongr
        _ = R ^ (k + 2) * ‖q‖ ^ ((k + 2) * (k + 2 - 1)) := by
            rw [show k + 2 - 1 = k + 1 by omega]; ring

private lemma summable_superexp_geom {R r X : ℝ} (hR : 0 ≤ R) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hX : 0 ≤ X) :
    Summable fun k : ℕ ↦ R ^ k * r ^ (k * (k - 1)) * X ^ k := by
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
  have hsub : Filter.Tendsto (fun k : ℕ ↦ k - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have htend : Filter.Tendsto (fun k : ℕ ↦ (R * X) * r ^ (k - 1)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hsub).const_mul (R * X)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (R * X) * r ^ (k - 1) ≤ 1 / 2 :=
    htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  calc R ^ k * r ^ (k * (k - 1)) * X ^ k = (R * X * r ^ (k - 1)) ^ k := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) k]; ring
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by positivity) hk k

private lemma summable_norm_entry12Coeff_mul_pow {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (x : ℂ) :
    Summable fun k : ℕ ↦ ‖entry12Coeff a b q k * x ^ k‖ := by
  obtain ⟨R, hR1, hR⟩ := norm_entry12Coeff_le_uniform (Ma := ‖a‖) (Mb := ‖b‖) (ρ := ‖a * b‖)
    hq (norm_nonneg _) hab
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_superexp_geom (zero_le_one.trans hR1) (norm_nonneg q) hq (norm_nonneg x))
  rw [norm_mul, norm_pow]
  have hk := hR a b le_rfl le_rfl le_rfl k
  calc ‖entry12Coeff a b q k‖ * ‖x‖ ^ k ≤ (R ^ k * ‖q‖ ^ (k * (k - 1))) * ‖x‖ ^ k := by gcongr
    _ = R ^ k * ‖q‖ ^ (k * (k - 1)) * ‖x‖ ^ k := by ring

private noncomputable def entry12G (a b q x : ℂ) : ℂ :=
  ∑' k : ℕ, entry12Coeff a b q k * x ^ k

private lemma entry12G_zero (a b q : ℂ) : entry12G a b q 0 = 1 := by
  unfold entry12G
  rw [tsum_eq_single 0]
  · simp [entry12Coeff]
  · intro k hk; simp [zero_pow hk]

private lemma entry12G_comm (a b q x : ℂ) : entry12G a b q x = entry12G b a q x := by
  unfold entry12G; congr 1; ext k; rw [entry12Coeff_comm]

private lemma entry12G_func_eq {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (x : ℂ) :
    entry12G a b q x =
      (1 - a * b) * (1 + x) * entry12G a b q (q ^ 2 * x) +
        (a - b * q * x) * (b - a * q * x) * entry12G a b q (q ^ 4 * x) := by
  set c := entry12Coeff a b q
  have hsx := (summable_norm_entry12Coeff_mul_pow hq hab x).of_norm
  have hsq2 := (summable_norm_entry12Coeff_mul_pow hq hab (q ^ 2 * x)).of_norm
  have hsq4 := (summable_norm_entry12Coeff_mul_pow hq hab (q ^ 4 * x)).of_norm
  set T0 : ℕ → ℂ := fun k ↦ c k * ((1 - a * b) * q ^ (2 * k) + a * b * q ^ (4 * k)) * x ^ k
  set T1 : ℕ → ℂ := fun k ↦
    c k * ((1 - a * b) * q ^ (2 * k) - (a ^ 2 + b ^ 2) * q ^ (4 * k + 1)) * x ^ (k + 1)
  set T2 : ℕ → ℂ := fun k ↦ c k * (a * b * q ^ (4 * k + 2)) * x ^ (k + 2)
  have hT0 : Summable T0 := by
    have : T0 = fun k ↦ (1 - a * b) * (c k * (q ^ 2 * x) ^ k) +
        (a * b) * (c k * (q ^ 4 * x) ^ k) := by
      ext k; simp only [T0, mul_pow, ← pow_mul]; ring
    rw [this]; exact (hsq2.mul_left _).add (hsq4.mul_left _)
  have hT1 : Summable T1 := by
    have : T1 = fun k ↦ ((1 - a * b) * x) * (c k * (q ^ 2 * x) ^ k) +
        (-(a ^ 2 + b ^ 2) * q * x) * (c k * (q ^ 4 * x) ^ k) := by
      ext k; simp only [T1, mul_pow, ← pow_mul, pow_succ]; ring
    rw [this]; exact (hsq2.mul_left _).add (hsq4.mul_left _)
  have hT2 : Summable T2 := by
    have : T2 = fun k ↦ (a * b * q ^ 2 * x ^ 2) * (c k * (q ^ 4 * x) ^ k) := by
      ext k; simp only [T2, mul_pow, ← pow_mul, pow_add]; ring
    rw [this]; exact hsq4.mul_left _
  have hrhs :
      (1 - a * b) * (1 + x) * entry12G a b q (q ^ 2 * x) +
        (a - b * q * x) * (b - a * q * x) * entry12G a b q (q ^ 4 * x) =
      (∑' k : ℕ, T0 k) + (∑' k : ℕ, T1 k) + (∑' k : ℕ, T2 k) := by
    unfold entry12G
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsq2.mul_left _).tsum_add (hsq4.mul_left _),
      ← hT0.tsum_add hT1, ← (hT0.add hT1).tsum_add hT2]
    congr 1; ext k; simp only [T0, T1, T2, c, mul_pow, ← pow_mul, pow_succ]; ring
  rw [hrhs]
  have hshiftG : entry12G a b q x =
      c 0 * x ^ 0 + (c 1 * x ^ 1 + ∑' k : ℕ, c (k + 2) * x ^ (k + 2)) := by
    unfold entry12G
    rw [hsx.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsx).tsum_eq_zero_add]
  have hshiftT0 : (∑' k : ℕ, T0 k) = T0 0 + (T0 1 + ∑' k : ℕ, T0 (k + 2)) := by
    rw [hT0.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hT0).tsum_eq_zero_add]
  have hT0_s : Summable fun k : ℕ ↦ T0 (k + 2) := (summable_nat_add_iff 2).mpr hT0
  have hT1_s : Summable fun k : ℕ ↦ T1 (k + 1) := (summable_nat_add_iff 1).mpr hT1
  have htail : (∑' k : ℕ, T0 (k + 2)) + (∑' k : ℕ, T1 (k + 1)) + (∑' k : ℕ, T2 k) =
      ∑' k : ℕ, c (k + 2) * x ^ (k + 2) := by
    rw [← hT0_s.tsum_add hT1_s, ← (hT0_s.add hT1_s).tsum_add hT2]
    congr 1; ext k
    have hd : (1 - q ^ (2 * k + 4)) * (1 + a * b * q ^ (2 * k + 4)) ≠ 0 := by
      simpa [show 2 * (k + 2) = 2 * k + 4 by omega] using entry12Denom_ne_zero hq hab (k + 2)
        (by omega)
    have hc2 : c (k + 2) * ((1 - q ^ (2 * k + 4)) * (1 + a * b * q ^ (2 * k + 4))) =
        c (k + 1) * q ^ (2 * k + 2) * ((1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * k + 3)) +
          a * b * q ^ (4 * k + 2) * c k := div_mul_cancel₀ _ hd
    have hTsum : T0 (k + 2) + T1 (k + 1) + T2 k =
        (c (k + 2) * ((1 - a * b) * q ^ (2 * k + 4) + a * b * q ^ (4 * k + 8)) +
          (c (k + 1) * q ^ (2 * k + 2) * ((1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * k + 3)) +
            a * b * q ^ (4 * k + 2) * c k)) * x ^ (k + 2) := by
      simp only [T0, T1, T2]
      rw [show 2 * (k + 2) = 2 * k + 4 by omega, show 4 * (k + 2) = 4 * k + 8 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega,
        show 4 * (k + 1) + 1 = (2 * k + 2) + (2 * k + 3) by omega, pow_add]; ring
    rw [hTsum, ← hc2]; ring
  have h0 : T0 0 = c 0 * x ^ 0 := by simp [T0, c, entry12Coeff]
  have h1 : T0 1 + T1 0 = c 1 * x ^ 1 := by
    have hc1 : c 1 * ((1 - q ^ 2) * (1 + a * b * q ^ 2)) = (1 - a * b) - (a ^ 2 + b ^ 2) * q :=
      div_mul_cancel₀ _ (by simpa using entry12Denom_ne_zero hq hab 1 le_rfl)
    have hsum : T0 1 + T1 0 = (c 1 * ((1 - a * b) * q ^ 2 + a * b * q ^ 4) +
        ((1 - a * b) - (a ^ 2 + b ^ 2) * q)) * x := by simp only [T0, T1, c, entry12Coeff]; ring
    rw [hsum, ← hc1]; ring
  rw [hshiftG, hshiftT0, hT1.tsum_eq_zero_add]; linear_combination -(h0 + h1 + htail)

private lemma differentiable_entry12G_x {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) :
    Differentiable ℂ (fun x : ℂ ↦ entry12G a b q x) := fun x₀ ↦ by
  set r : ℝ := ‖x₀‖ + 1
  obtain ⟨R, hR1, hR⟩ := norm_entry12Coeff_le_uniform (Ma := ‖a‖) (Mb := ‖b‖) (ρ := ‖a * b‖)
    hq (norm_nonneg _) hab
  have hdiff : DifferentiableOn ℂ (fun x : ℂ ↦ entry12G a b q x) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ ↦ R ^ k * ‖q‖ ^ (k * (k - 1)) * r ^ k)
      (summable_superexp_geom (zero_le_one.trans hR1) (norm_nonneg q) hq (by positivity))
      (fun k ↦ ((differentiable_pow k).const_mul _).differentiableOn) Metric.isOpen_ball
      fun k w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul, norm_pow]
    have hk := hR a b le_rfl le_rfl le_rfl k
    calc ‖entry12Coeff a b q k‖ * ‖w‖ ^ k ≤ (R ^ k * ‖q‖ ^ (k * (k - 1))) * r ^ k := by gcongr
      _ = R ^ k * ‖q‖ ^ (k * (k - 1)) * r ^ k := by ring
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; linarith))

private lemma differentiableOn_entry12Coeff_b {a q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    DifferentiableOn ℂ (fun b : ℂ ↦ entry12Coeff a b q k) {b : ℂ | ‖a * b‖ < 1} := by
  have hfac : ∀ c : ℂ, DifferentiableOn ℂ (fun b : ℂ ↦ (1 - a * b) - (a ^ 2 + b ^ 2) * c)
      {b : ℂ | ‖a * b‖ < 1} := fun c ↦
    ((differentiable_const 1 |>.sub (differentiable_id.const_mul a)).sub
      (((differentiable_const (a ^ 2)).add (differentiable_pow 2)).mul_const c)).differentiableOn
  have hden : ∀ c : ℂ, DifferentiableOn ℂ (fun b : ℂ ↦ (1 - c) * (1 + a * b * c))
      {b : ℂ | ‖a * b‖ < 1} := fun c ↦
    ((differentiable_const 1 |>.add ((differentiable_id.const_mul a).mul_const c)).const_mul
      (1 - c)).differentiableOn
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [entry12Coeff]
    | 1 =>
      exact (hfac q).div (hden (q ^ 2)) fun b hb ↦ by
        simpa using entry12Denom_ne_zero hq hb 1 le_rfl
    | k + 2 =>
      refine ((((ih (k + 1) (by omega)).mul_const (q ^ (2 * k + 2))).mul
          (hfac (q ^ (2 * k + 3)))).add
        ((((differentiable_id.const_mul a).mul_const (q ^ (4 * k + 2))).differentiableOn).mul
          (ih k (by omega)))).div (hden (q ^ (2 * k + 4))) fun b hb ↦ by
        simpa [show 2 * (k + 2) = 2 * k + 4 by omega] using
          entry12Denom_ne_zero hq hb (k + 2) (by omega)

private lemma isOpen_mul_norm_lt_one (a : ℂ) : IsOpen {b : ℂ | ‖a * b‖ < 1} :=
  isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const

private lemma isPreconnected_mul_norm_lt_one (a : ℂ) :
    IsPreconnected {b : ℂ | ‖a * b‖ < 1} := by
  refine Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [Complex.real_smul, Complex.real_smul, mul_add]
  calc ‖a * (↑u * x) + a * (↑v * y)‖
      ≤ ‖a * (↑u * x)‖ + ‖a * (↑v * y)‖ := norm_add_le _ _
    _ = u * ‖a * x‖ + v * ‖a * y‖ := by
        rw [show a * (↑u * x) = ↑u * (a * x) by ring, show a * (↑v * y) = ↑v * (a * y) by ring]
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ < u * 1 + v * 1 := by
        rcases eq_or_lt_of_le hu with rfl | hu'
        · have hv' : v = 1 := by linarith
          subst hv'; simpa using hy
        · rcases eq_or_lt_of_le hv with rfl | hv'
          · have hu'' : u = 1 := by linarith
            subst hu''; simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx hu') (mul_lt_mul_of_pos_left hy hv')
    _ = 1 := by linarith

private lemma differentiableOn_entry12G_b {a q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    DifferentiableOn ℂ (fun b : ℂ ↦ entry12G a b q x) {b : ℂ | ‖a * b‖ < 1} := by
  intro b₀ hb₀
  simp only [Set.mem_ofPred_eq] at hb₀
  let ρ : ℝ := (‖a * b₀‖ + 1) / 2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [norm_nonneg (a * b₀)]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  let ε : ℝ := (1 - ‖a * b₀‖) / (2 * (‖a‖ + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hball_bound : ∀ b ∈ Metric.ball b₀ ε, ‖b‖ ≤ ‖b₀‖ + ε ∧ ‖a * b‖ ≤ ρ := fun b hb ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hb
    refine ⟨?_, ?_⟩
    · calc ‖b‖ = ‖b₀ + (b - b₀)‖ := by ring_nf
        _ ≤ ‖b₀‖ + ‖b - b₀‖ := norm_add_le _ _
        _ ≤ ‖b₀‖ + ε := by linarith [hb.le]
    · calc ‖a * b‖ = ‖a * b₀ + a * (b - b₀)‖ := by ring_nf
        _ ≤ ‖a * b₀‖ + ‖a * (b - b₀)‖ := norm_add_le _ _
        _ = ‖a * b₀‖ + ‖a‖ * ‖b - b₀‖ := by rw [norm_mul a (b - b₀)]
        _ ≤ ‖a * b₀‖ + (‖a‖ + 1) * ε := by
            linarith [mul_le_mul (by linarith : ‖a‖ ≤ ‖a‖ + 1) hb.le (norm_nonneg _)
              (by positivity)]
        _ = ρ := by
            dsimp only [ε, ρ]; have hpos : ‖a‖ + 1 ≠ 0 := by positivity
            field_simp [hpos]; ring
  have hsub : Metric.ball b₀ ε ⊆ {b : ℂ | ‖a * b‖ < 1} := fun b hb ↦
    (hball_bound b hb).2.trans_lt hρ1
  obtain ⟨R, hR1, hR⟩ := norm_entry12Coeff_le_uniform (Ma := ‖a‖) (Mb := ‖b₀‖ + ε) (ρ := ρ)
    hq hρ0 hρ1
  have hdiff : DifferentiableOn ℂ (fun b : ℂ ↦ entry12G a b q x) (Metric.ball b₀ ε) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ ↦ R ^ k * ‖q‖ ^ (k * (k - 1)) * ‖x‖ ^ k)
      (summable_superexp_geom (zero_le_one.trans hR1) (norm_nonneg q) hq (norm_nonneg x))
      (fun k ↦ ((differentiableOn_entry12Coeff_b hq k).mono hsub).mul_const (x ^ k))
      Metric.isOpen_ball ?_
    intro k b hb
    rw [norm_mul, norm_pow]
    have hk := hR a b le_rfl (hball_bound b hb).1 (hball_bound b hb).2 k
    calc ‖entry12Coeff a b q k‖ * ‖x‖ ^ k ≤ (R ^ k * ‖q‖ ^ (k * (k - 1))) * ‖x‖ ^ k := by gcongr
      _ = R ^ k * ‖q‖ ^ (k * (k - 1)) * ‖x‖ ^ k := by ring
  exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hε))).differentiableWithinAt

private noncomputable def entry12H (a b q : ℂ) : ℕ → ℂ
  | 0 => entry12G a b q 1 - (1 - a * b) * entry12G a b q (q ^ 2)
  | n + 1 => entry12G a b q (q ^ (2 * (n + 1)))

private lemma entry12H_zero_eq {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) :
    entry12H a b q 0 =
      (1 - a * b) * entry12H a b q 1 + (a - b * q) * (b - a * q) * entry12H a b q 2 := by
  simp only [entry12H]
  have h1 := entry12G_func_eq hq hab 1
  simp only [mul_one] at h1
  rw [h1]; ring

private lemma entry12H_succ_eq {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (m : ℕ) :
    entry12H a b q (m + 1) =
      (1 - a * b) * (q ^ (2 * (m + 1)) + 1) * entry12H a b q (m + 2) +
        (a - b * q ^ (2 * m + 3)) * (b - a * q ^ (2 * m + 3)) * entry12H a b q (m + 3) := by
  simp only [entry12H]
  have h1 := entry12G_func_eq hq hab (q ^ (2 * (m + 1)))
  have he1 : q ^ 2 * q ^ (2 * (m + 1)) = q ^ (2 * (m + 2)) := by rw [← pow_add]; congr 1; omega
  have he2 : q ^ 4 * q ^ (2 * (m + 1)) = q ^ (2 * (m + 3)) := by rw [← pow_add]; congr 1; omega
  have he3 : q * q ^ (2 * (m + 1)) = q ^ (2 * m + 3) := by rw [← pow_succ']; congr 1
  rw [he1, he2, mul_assoc b q _, mul_assoc a q _, he3] at h1
  rw [h1]; ring

private lemma tendsto_entry12H {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) :
    Filter.Tendsto (entry12H a b q) Filter.atTop (nhds 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ (2 * (n + 1))) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_pow_lt_one hq two_ne_zero)
    have h2 : (fun n : ℕ ↦ q ^ (2 * (n + 1))) = fun n : ℕ ↦ (q ^ 2) ^ (n + 1) := by
      ext n; rw [← pow_mul]
    rw [h2]; exact h1.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, entry12H, entry12G_zero] using
    ((differentiable_entry12G_x hq hab).continuous.tendsto 0).comp hpow

end Entry12MinimalSolution

section Entry12ProductEvaluation

private lemma phi21_zero_right' (A B C Q : ℂ) : QCalculus.phi21 A B C Q 0 = 1 := by
  rw [QCalculus.phi21_eq_tsum, tsum_eq_single 0]
  · simp [TauCeti.qPochhammer_zero]
  · intro k hk; simp [zero_pow hk]

private lemma phi21_qDiff_eq {A B C Q z : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hz : ‖z‖ < 1)
    (hC : ∀ k : ℕ, C * Q ^ k ≠ 1) :
    (1 - z) * QCalculus.phi21 A B C Q z =
      (1 + C / Q - (A + B) * z) * QCalculus.phi21 A B C Q (Q * z) -
        (C / Q - A * B * z) * QCalculus.phi21 A B C Q (Q ^ 2 * z) := by
  set u : ℕ → ℂ := fun n ↦
    TauCeti.qPochhammer A Q n * TauCeti.qPochhammer B Q n /
      (TauCeti.qPochhammer Q Q n * TauCeti.qPochhammer C Q n)
  have hQz : ‖Q * z‖ < 1 := norm_mul_lt_one_of_lt_one hQ hz
  have hQ2z : ‖Q ^ 2 * z‖ < 1 := norm_mul_lt_one_of_lt_one (norm_pow_lt_one hQ two_ne_zero) hz
  have hsz := QCalculus.summable_phi21_term A B hQ hz hC
  have hsQz := QCalculus.summable_phi21_term A B hQ hQz hC
  have hsQ2z := QCalculus.summable_phi21_term A B hQ hQ2z hC
  set L0 : ℕ → ℂ := fun n ↦ u n * z ^ n
  set L1 : ℕ → ℂ := fun n ↦ -(u n * z ^ (n + 1))
  set R0 : ℕ → ℂ := fun n ↦ u n * ((1 + C / Q) * Q ^ n - (C / Q) * Q ^ (2 * n)) * z ^ n
  set R1 : ℕ → ℂ := fun n ↦ u n * (-(A + B) * Q ^ n + A * B * Q ^ (2 * n)) * z ^ (n + 1)
  have hL1 : Summable L1 := by
    rw [show L1 = fun n ↦ (-z) * (u n * z ^ n) by ext n; simp [L1, pow_succ]; ring]
    exact hsz.mul_left _
  have hR0 : Summable R0 := by
    rw [show R0 = fun n ↦ (1 + C / Q) * (u n * (Q * z) ^ n) +
        (-(C / Q)) * (u n * (Q ^ 2 * z) ^ n) by
      ext n; simp only [R0, mul_pow, ← pow_mul]; ring]
    exact (hsQz.mul_left _).add (hsQ2z.mul_left _)
  have hR1 : Summable R1 := by
    rw [show R1 = fun n ↦ (-(A + B) * z) * (u n * (Q * z) ^ n) +
        (A * B * z) * (u n * (Q ^ 2 * z) ^ n) by
      ext n; simp only [R1, mul_pow, ← pow_mul, pow_succ]; ring]
    exact (hsQz.mul_left _).add (hsQ2z.mul_left _)
  have hlhs : (1 - z) * QCalculus.phi21 A B C Q z = (∑' n : ℕ, L0 n) + ∑' n : ℕ, L1 n := by
    rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left, ← hsz.tsum_add hL1]
    congr 1; ext n; simp only [L0, L1, u, pow_succ]; ring
  have hrhs :
      (1 + C / Q - (A + B) * z) * QCalculus.phi21 A B C Q (Q * z) -
        (C / Q - A * B * z) * QCalculus.phi21 A B C Q (Q ^ 2 * z) =
      (∑' n : ℕ, R0 n) + ∑' n : ℕ, R1 n := by
    rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsQz.mul_left _).tsum_sub (hsQ2z.mul_left _), ← hR0.tsum_add hR1]
    congr 1; ext n; simp only [R0, R1, u, mul_pow, ← pow_mul, pow_succ]; ring
  rw [hlhs, hrhs, hsz.tsum_eq_zero_add, hR0.tsum_eq_zero_add]
  have h0 : L0 0 = R0 0 := by simp [L0, R0]
  have hL0s : Summable fun n : ℕ ↦ L0 (n + 1) := (summable_nat_add_iff 1).mpr hsz
  have hR0s : Summable fun n : ℕ ↦ R0 (n + 1) := (summable_nat_add_iff 1).mpr hR0
  have htail : (∑' n : ℕ, L0 (n + 1)) + (∑' n : ℕ, L1 n) =
      (∑' n : ℕ, R0 (n + 1)) + ∑' n : ℕ, R1 n := by
    rw [← hL0s.tsum_add hL1, ← hR0s.tsum_add hR1]
    congr 1; ext n
    have hQn1 : 1 - Q ^ (n + 1) ≠ 0 :=
      one_sub_ne_zero_of_norm_lt_one (norm_pow_lt_one hQ (Nat.succ_ne_zero n))
    have hCn : 1 - C * Q ^ n ≠ 0 := sub_ne_zero.mpr (hC n).symm
    have hQqn : TauCeti.qPochhammer Q Q n ≠ 0 := qPochhammer_ne_zero_of_norm_lt_one hQ hQ n
    have hCqn : TauCeti.qPochhammer C Q n ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]; exact fun k _ ↦ hC k
    have hu_rec : u (n + 1) * ((1 - Q ^ (n + 1)) * (1 - C * Q ^ n)) =
        u n * ((1 - A * Q ^ n) * (1 - B * Q ^ n)) := by
      simp only [u, TauCeti.qPochhammer_succ, ← pow_succ']
      set d1 := 1 - Q ^ (n + 1)
      set d2 := 1 - C * Q ^ n
      field_simp [hQn1, hCn, hQqn, hCqn]
    have hfacL : 1 - (1 + C / Q) * Q ^ (n + 1) + (C / Q) * Q ^ (2 * (n + 1)) =
        (1 - Q ^ (n + 1)) * (1 - C * Q ^ n) := by
      rw [show Q ^ (2 * (n + 1)) = Q ^ (n + 1) * Q ^ (n + 1) by rw [← pow_add]; congr 1; omega,
        pow_succ]
      field_simp [hQ0]; ring
    have hfacR : 1 - (A + B) * Q ^ n + A * B * Q ^ (2 * n) =
        (1 - A * Q ^ n) * (1 - B * Q ^ n) := by
      rw [show Q ^ (2 * n) = Q ^ n * Q ^ n by rw [← pow_add]; congr 1; omega]; ring
    simp only [L0, L1, R0, R1]
    have hdiff : (u (n + 1) - u n) - (u (n + 1) * ((1 + C / Q) * Q ^ (n + 1) -
        (C / Q) * Q ^ (2 * (n + 1))) + u n * (-(A + B) * Q ^ n + A * B * Q ^ (2 * n))) = 0 := by
      linear_combination hu_rec + u (n + 1) * hfacL - u n * hfacR
    linear_combination hdiff * z ^ (n + 1)
  linear_combination h0 + htail

private lemma entry12G_eq_qPochhammerInf_mul_phi21 {a b q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (hb0 : b ≠ 0) (hbaq : ‖b‖ < ‖a * q‖) :
    ∀ x : ℂ, ‖b / (a * q) * x‖ < 1 →
      entry12G a b q x =
        TauCeti.qPochhammerInf (b / (a * q) * x) (q ^ 2) *
          QCalculus.phi21 (a ^ 2 * q) (-(a / b) * q) (-a * b * q ^ 2) (q ^ 2)
            (b / (a * q) * x) := by
  have haq0 : a * q ≠ 0 := mul_ne_zero ha0 hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hb1 : ‖b‖ < 1 := hbaq.trans (norm_mul_lt_one_of_lt_one ha1 hq)
  have hab : ‖a * b‖ < 1 := norm_mul_lt_one_of_lt_one ha1 hb1
  have hC_lt : ‖-a * b * q ^ 2‖ < 1 := by
    rw [show -a * b * q ^ 2 = -(a * b) * q ^ 2 by ring]
    exact norm_mul_lt_one_of_lt_one (by simpa using hab) hq2
  have hC : ∀ k : ℕ, (-a * b * q ^ 2) * (q ^ 2) ^ k ≠ 1 :=
    mul_pow_ne_one_of_norm_lt_one hC_lt hq2
  set w : ℂ := b / (a * q); set R0 : ℝ := ‖w‖⁻¹; set U : Set ℂ := Metric.ball 0 R0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (div_ne_zero hb0 haq0)
  have hR0_pos : 0 < R0 := inv_pos.mpr hw_pos
  have hmemU : ∀ x : ℂ, x ∈ U ↔ ‖w * x‖ < 1 := fun x ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_mul]
    exact ⟨fun hx ↦ (mul_lt_mul_of_pos_left hx hw_pos).trans_eq (mul_inv_cancel₀ hw_pos.ne'),
      fun hx ↦ by
        calc ‖x‖ = ‖w‖⁻¹ * (‖w‖ * ‖x‖) := by field_simp [hw_pos.ne']
          _ < ‖w‖⁻¹ * 1 := mul_lt_mul_of_pos_left hx hR0_pos
          _ = R0 := mul_one _⟩
  set g : ℂ → ℂ := fun x ↦ TauCeti.qPochhammerInf (w * x) (q ^ 2) *
      QCalculus.phi21 (a ^ 2 * q) (-(a / b) * q) (-a * b * q ^ 2) (q ^ 2) (w * x)
  have hg_func : ∀ x ∈ U,
      g x = (1 - a * b) * (1 + x) * g (q ^ 2 * x) +
        (a - b * q * x) * (b - a * q * x) * g (q ^ 4 * x) := fun x hx ↦ by
    have hqdiff := phi21_qDiff_eq (A := a ^ 2 * q) (B := -(a / b) * q) (C := -a * b * q ^ 2)
      hq2 (pow_ne_zero 2 hq0) ((hmemU x).mp hx) hC
    have hmul := congrArg (fun t ↦ TauCeti.qPochhammerInf (q ^ 2 * (w * x)) (q ^ 2) * t) hqdiff
    have hsh1 : TauCeti.qPochhammerInf (w * x) (q ^ 2) =
        (1 - w * x) * TauCeti.qPochhammerInf (q ^ 2 * (w * x)) (q ^ 2) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (w * x), mul_comm (w * x) (q ^ 2)]
    have hsh2 : TauCeti.qPochhammerInf (q ^ 2 * (w * x)) (q ^ 2) =
        (1 - q ^ 2 * (w * x)) * TauCeti.qPochhammerInf ((q ^ 2) ^ 2 * (w * x)) (q ^ 2) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ 2 * (w * x))]; congr 2; ring
    have hc1 : 1 + -a * b * q ^ 2 / q ^ 2 - (a ^ 2 * q + -(a / b) * q) * (w * x) =
        (1 - a * b) * (1 + x) := by simp only [w]; field_simp [ha0, hb0, hq0]; ring
    have hc2 : -((-a * b * q ^ 2 / q ^ 2 - a ^ 2 * q * (-(a / b) * q) * (w * x)) *
        (1 - q ^ 2 * (w * x))) = (a - b * q * x) * (b - a * q * x) := by
      simp only [w]; field_simp [ha0, hb0, hq0]; ring
    dsimp only [g]
    rw [show w * (q ^ 2 * x) = q ^ 2 * (w * x) by ring,
      show w * (q ^ 4 * x) = (q ^ 2) ^ 2 * (w * x) by ring, hsh1]
    set P1 := TauCeti.qPochhammerInf (q ^ 2 * (w * x)) (q ^ 2)
    set P2 := TauCeti.qPochhammerInf ((q ^ 2) ^ 2 * (w * x)) (q ^ 2)
    set φ1 := QCalculus.phi21 (a ^ 2 * q) (-(a / b) * q) (-a * b * q ^ 2) (q ^ 2) (q ^ 2 * (w * x))
    set φ2 := QCalculus.phi21 (a ^ 2 * q) (-(a / b) * q) (-a * b * q ^ 2) (q ^ 2)
      ((q ^ 2) ^ 2 * (w * x))
    linear_combination hmul + P1 * φ1 * hc1 -
      (-a * b * q ^ 2 / q ^ 2 - a ^ 2 * q * (-(a / b) * q) * (w * x)) * φ2 * hsh2 +
      P2 * φ2 * hc2
  have hg_diff : DifferentiableOn ℂ g U := by
    refine (((TauCeti.differentiable_qPochhammerInf_left hq2).comp
      (differentiable_id.const_mul w)).differentiableOn).mul fun x₀ hx₀ ↦ ?_
    have hx₀' : ‖w * x₀‖ < 1 := (hmemU x₀).mp hx₀
    let r : ℝ := (‖w * x₀‖ + 1) / 2; let ε : ℝ := (1 - ‖w * x₀‖) / (2 * ‖w‖)
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg (w * x₀)]
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hrc : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0]; dsimp only [r]; linarith
    have hdiff_ball : DifferentiableOn ℂ
        (fun x : ℂ ↦ QCalculus.phi21 (a ^ 2 * q) (-(a / b) * q) (-a * b * q ^ 2) (q ^ 2) (w * x))
        (Metric.ball x₀ ε) := by
      rw [show (fun x : ℂ ↦
          QCalculus.phi21 (a ^ 2 * q) (-(a / b) * q) (-a * b * q ^ 2) (q ^ 2) (w * x)) =
          fun x : ℂ ↦ ∑' k : ℕ,
            TauCeti.qPochhammer (a ^ 2 * q) (q ^ 2) k *
              TauCeti.qPochhammer (-(a / b) * q) (q ^ 2) k /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
                TauCeti.qPochhammer (-a * b * q ^ 2) (q ^ 2) k) * (w * x) ^ k from
        funext fun x ↦ QCalculus.phi21_eq_tsum _ _ _ _ _]
      refine Complex.differentiableOn_tsum_of_summable_norm
        (QCalculus.summable_norm_phi21_term (a ^ 2 * q) (-(a / b) * q) hq2 hrc hC)
        (fun k ↦ (((differentiable_id.const_mul w).pow k).const_mul _).differentiableOn)
        Metric.isOpen_ball fun k x hx ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hwx_le : ‖w * x‖ ≤ r := by
        calc ‖w * x‖ = ‖w * x₀ + w * (x - x₀)‖ := by ring_nf
          _ ≤ ‖w * x₀‖ + ‖w‖ * ‖x - x₀‖ := (norm_add_le _ _).trans (by rw [norm_mul w (x - x₀)])
          _ ≤ ‖w * x₀‖ + ‖w‖ * ε := by gcongr
          _ = r := by dsimp only [ε, r]; field_simp [hw_pos.ne']; ring
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      gcongr
    exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε))).differentiableWithinAt
  set f : ℂ → ℂ := fun x ↦ g x - entry12G a b q x
  have hf_an : AnalyticOnNhd ℂ f U :=
    (hg_diff.sub (differentiable_entry12G_x hq hab).differentiableOn).analyticOnNhd
      Metric.isOpen_ball
  have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hR0_pos
  have hf0 : f 0 = 0 := by
    simp only [f, g, mul_zero, TauCeti.qPochhammerInf_zero_left, phi21_zero_right', mul_one,
      entry12G_zero, sub_self]
  have hf_zero_nhds : ∀ᶠ x in nhds (0 : ℂ), f x = 0 := by
    by_contra hnot
    obtain ⟨n, h, hh_an, hh0, hfh⟩ :=
      (hf_an 0 h0U).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot
    have hfh' : ∀ᶠ x in nhds (0 : ℂ), f x = x ^ n * h x := by
      filter_upwards [hfh] with x hx; simpa [sub_zero, smul_eq_mul] using hx
    have hmul0 : ∀ c : ℂ, Filter.Tendsto (fun x : ℂ ↦ c * x) (nhds 0) (nhds 0) := fun c ↦ by
      simpa using (continuous_const_mul c).tendsto 0
    have heq_punc : ∀ᶠ x in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
        h x = (1 - a * b) * (1 + x) * (q ^ 2) ^ n * h (q ^ 2 * x) +
          (a - b * q * x) * (b - a * q * x) * (q ^ 4) ^ n * h (q ^ 4 * x) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hfh', (hmul0 (q ^ 2)).eventually hfh', (hmul0 (q ^ 4)).eventually hfh',
        Metric.isOpen_ball.mem_nhds h0U] with x hx hx2 hx4 hxU hx0
      have hf_eq : f x = (1 - a * b) * (1 + x) * f (q ^ 2 * x) +
          (a - b * q * x) * (b - a * q * x) * f (q ^ 4 * x) := by
        dsimp only [f]; rw [hg_func x hxU, entry12G_func_eq hq hab x]; ring
      rw [hx, hx2, hx4, mul_pow, mul_pow] at hf_eq
      apply mul_left_cancel₀ (pow_ne_zero n (Set.mem_compl_singleton_iff.mp hx0))
      linear_combination hf_eq
    have hlim_mul : ∀ c : ℂ, Filter.Tendsto (fun x : ℂ ↦ h (c * x))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (h 0)) := fun c ↦ by
      have hc : ContinuousAt (fun x : ℂ ↦ h (c * x)) 0 :=
        (show ContinuousAt h ((fun x : ℂ ↦ c * x) 0) by simpa using hh_an.continuousAt).comp
          (continuous_const_mul c).continuousAt
      simpa using hc.continuousWithinAt.tendsto
    have hid : Filter.Tendsto (fun x : ℂ ↦ x) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) :=
      continuousWithinAt_id.tendsto
    have hlimR : Filter.Tendsto
        (fun x : ℂ ↦ (1 - a * b) * (1 + x) * (q ^ 2) ^ n * h (q ^ 2 * x) +
          (a - b * q * x) * (b - a * q * x) * (q ^ 4) ^ n * h (q ^ 4 * x))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
        (nhds ((1 - a * b) * (q ^ 2) ^ n * h 0 + a * b * (q ^ 4) ^ n * h 0)) := by
      have ht1 := (((tendsto_const_nhds (x := 1 - a * b)).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add hid)).mul
        (tendsto_const_nhds (x := (q ^ 2) ^ n))).mul (hlim_mul (q ^ 2))
      have ht2 := ((((tendsto_const_nhds (x := a)).sub
        ((tendsto_const_nhds (x := b * q)).mul hid)).mul
        ((tendsto_const_nhds (x := b)).sub
          ((tendsto_const_nhds (x := a * q)).mul hid))).mul
        (tendsto_const_nhds (x := (q ^ 4) ^ n))).mul (hlim_mul (q ^ 4))
      simpa using ht1.add ht2
    have hEq0 : h 0 = (1 - a * b) * (q ^ 2) ^ n * h 0 + a * b * (q ^ 4) ^ n * h 0 :=
      tendsto_nhds_unique (hh_an.continuousAt.continuousWithinAt.tendsto.congr' heq_punc) hlimR
    cases n with
    | zero => exact hh0 ((by simpa using hfh'.self_of_nhds : f 0 = h 0).symm.trans hf0)
    | succ m =>
      have hfac : (1 - q ^ (2 * (m + 1))) * (1 + a * b * q ^ (2 * (m + 1))) * h 0 = 0 := by
        rw [show (q ^ 2) ^ (m + 1) = q ^ (2 * (m + 1)) by rw [← pow_mul],
          show (q ^ 4) ^ (m + 1) = q ^ (2 * (m + 1)) * q ^ (2 * (m + 1)) by
            rw [← pow_mul, ← pow_add]; congr 1; omega] at hEq0
        linear_combination hEq0
      exact mul_ne_zero (entry12Denom_ne_zero hq hab (m + 1) (Nat.succ_pos m)) hh0 hfac
  have hf_zero_U : Set.EqOn f 0 U :=
    hf_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℂ) R0).isPreconnected h0U
      ((hf_zero_nhds.filter_mono nhdsWithin_le_nhds).frequently)
  intro x hx; exact (sub_eq_zero.mp (hf_zero_U ((hmemU x).mpr hx))).symm

private lemma two_div_qPochhammer_neg_one {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) :
    2 / TauCeti.qPochhammer (-1) Q m = (1 + Q ^ m) / TauCeti.qPochhammer (-Q) Q m := by
  cases m with
  | zero => simp [TauCeti.qPochhammer_zero]; ring
  | succ k =>
    rw [TauCeti.qPochhammer_succ' (-1) Q k, TauCeti.qPochhammer_succ (-Q) Q k]
    have hk := qPochhammer_ne_zero_of_norm_lt_one (by simpa using hQ) hQ k
    have h1Q := one_add_ne_zero_of_norm_lt_one (norm_pow_lt_one hQ (Nat.succ_ne_zero k))
    rw [show (1 : ℂ) - (-1) = 2 by ring, show (-1 : ℂ) * Q = -Q by ring,
      show 1 - (-Q) * Q ^ k = 1 + Q ^ (k + 1) by rw [pow_succ']; ring]
    field_simp [hk, h1Q]

private lemma entry12H_eq_prod_small {a b q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (hb0 : b ≠ 0) (hbaq : ‖b‖ < ‖a * q‖) :
    entry12H a b q 0 =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) /
        TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ∧
    entry12H a b q 1 =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) /
        TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖(q ^ 2) ^ 2‖ < 1 := norm_pow_lt_one hq2 two_ne_zero
  have hw_lt : ‖b / (a * q)‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr (mul_ne_zero ha0 hq0))).mpr hbaq
  have hwq2_lt : ‖b / (a * q) * q ^ 2‖ < 1 := norm_mul_lt_one_of_lt_one hw_lt hq2
  set Q := q ^ 2; set A := a ^ 2 * q; set B := -(a / b) * q; set C := -a * b * q ^ 2
  have hA0 : A ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha0) hq0
  have hB0 : B ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ha0 hb0)) hq0
  have hA_lt : ‖A‖ < 1 := norm_mul_lt_one_of_lt_one (norm_pow_lt_one ha1 two_ne_zero) hq
  have hAQ_lt : ‖A * Q‖ < 1 := norm_mul_lt_one_of_lt_one hA_lt hq2
  have hb1 : ‖b‖ < 1 := hbaq.trans (norm_mul_lt_one_of_lt_one ha1 hq)
  have hC_lt : ‖C‖ < 1 := by
    rw [show C = -(a * b) * q ^ 2 by simp only [C]; ring]
    exact norm_mul_lt_one_of_lt_one (by simpa using norm_mul_lt_one_of_lt_one ha1 hb1) hq2
  have hC_ne : ∀ k : ℕ, C * Q ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hC_lt hq2
  have hG1 := entry12G_eq_qPochhammerInf_mul_phi21 hq hq0 ha0 ha1 hb0 hbaq 1 (by simpa using hw_lt)
  have hGq2 := entry12G_eq_qPochhammerInf_mul_phi21 hq hq0 ha0 ha1 hb0 hbaq (q ^ 2) hwq2_lt
  simp only [mul_one] at hG1
  have hz0_eq : b / (a * q) = -(1 / B) := by simp only [B]; field_simp [ha0, hb0, hq0]
  have hz1_eq : b / (a * q) * q ^ 2 = -(Q / B) := by simp only [Q, B]; field_simp [ha0, hb0, hq0]
  have hCA_eq : C / A = Q / B := by simp only [C, A, Q, B]; field_simp [ha0, hb0, hq0]
  have hC_eq : Q * A / B = C := by simp only [C, A, Q, B]; field_simp [ha0, hb0, hq0]
  have h1ab_eq : 1 - a * b = 1 + A / B := by simp only [A, B]; field_simp [ha0, hb0, hq0]; ring
  have hBz0_eq : B * -(1 / B) = -1 := by field_simp [hB0]
  have hBz1_eq : B * -(Q / B) = -Q := by field_simp [hB0]
  have hz0_lt : ‖-(1 / B)‖ < 1 := by rw [← hz0_eq]; exact hw_lt
  have hz1_lt : ‖-(Q / B)‖ < 1 := by rw [← hz1_eq]; exact hwq2_lt
  have hH1 : entry12H a b q 1 =
      TauCeti.qPochhammerInf (-Q) Q * TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) / TauCeti.qPochhammerInf C Q := by
    simp only [entry12H, show 2 * 1 = 2 by rfl]; rw [hGq2, hz1_eq]
    have hbd := phi21_baileyDaum hq2 hB0 hA_lt (by simpa using hz1_lt)
      (fun k ↦ by rw [hC_eq]; exact hC_ne k)
    rw [hC_eq] at hbd
    rw [hbd, show Q ^ 2 = q ^ 4 by simp only [Q]; ring,
      show A * Q = a ^ 2 * q ^ 3 by simp only [A, Q]; ring,
      show A * q ^ 4 / B ^ 2 = b ^ 2 * q ^ 3 by simp only [A, B]; field_simp [ha0, hb0, hq0]]
    have hnegQB_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hz1_lt
    set p1 := TauCeti.qPochhammerInf (-(Q / B)) Q; set p2 := TauCeti.qPochhammerInf C Q
    field_simp [hnegQB_ne]
  refine ⟨?_, hH1⟩
  simp only [entry12H]; rw [hG1, hGq2, hz1_eq, hz0_eq]
  have hneg1_ne_one : ∀ k : ℕ, (-1 : ℂ) * Q ^ k ≠ 1 := fun k h1 ↦ by
    cases k with
    | zero => norm_num at h1
    | succ m =>
      have hlt : ‖(-1 : ℂ) * Q ^ (m + 1)‖ < 1 := by
        simpa using norm_pow_lt_one hq2 (Nat.succ_ne_zero m)
      rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hcomm : ∀ z : ℂ, QCalculus.phi21 A B C Q z = QCalculus.phi21 B A C Q z := fun z ↦ by
    simp only [QCalculus.phi21_eq_tsum]; congr 1; ext k; ring
  have hT1 := QCalculus.heine_first_transform B hq2 hz0_lt hA_lt hA0 hC_ne
    (fun k ↦ by rw [hBz0_eq]; exact hneg1_ne_one k)
  have hT2 := QCalculus.heine_first_transform B hq2 hz1_lt hA_lt hA0 hC_ne
    (fun k ↦ by rw [hBz1_eq]; exact mul_pow_ne_one_of_norm_lt_one (by simpa using hq2) hq2 k)
  rw [hcomm (-(1 / B)), hcomm (-(Q / B)), hT1, hT2, hCA_eq, hBz0_eq, hBz1_eq, h1ab_eq]
  have hz0_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hz0_lt
  have hz1_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hz1_lt
  have hCinf := TauCeti.qPochhammerInf_ne_zero hq2 hC_ne
  have hneg1_inf : TauCeti.qPochhammerInf (-1) Q = 2 * TauCeti.qPochhammerInf (-Q) Q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (-1)]; ring_nf
  set c0 : ℂ := TauCeti.qPochhammerInf A Q * TauCeti.qPochhammerInf (-Q) Q /
    TauCeti.qPochhammerInf C Q
  set S1 : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer (Q / B) Q m * TauCeti.qPochhammer (-(1 / B)) Q m /
      (TauCeti.qPochhammer Q Q m * TauCeti.qPochhammer (-Q) Q m) * (1 + Q ^ m) * A ^ m
  set S2 : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer (Q ^ 2 / B ^ 2) (Q ^ 2) m /
      TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) m * A ^ m
  have hnegQ_ne := qPochhammer_ne_zero_of_norm_lt_one (by simpa using hq2) hq2
  have hneg1_ne : ∀ m : ℕ, TauCeti.qPochhammer (-1) Q m ≠ 0 := fun m ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; exact fun k _ ↦ hneg1_ne_one k
  have hQQ_ne := qPochhammer_ne_zero_of_norm_lt_one hq2 hq2
  have hS1_eq_phi : ∀ m : ℕ, S1 m = 2 * (TauCeti.qPochhammer (Q / B) Q m *
      TauCeti.qPochhammer (-(1 / B)) Q m /
      (TauCeti.qPochhammer Q Q m * TauCeti.qPochhammer (-1) Q m) * A ^ m) := fun m ↦ by
    have hqq := hQQ_ne m; have hn1 := hneg1_ne m; have hnq := hnegQ_ne m
    calc S1 m = (TauCeti.qPochhammer (Q / B) Q m * TauCeti.qPochhammer (-(1 / B)) Q m /
            TauCeti.qPochhammer Q Q m * A ^ m) *
            ((1 + Q ^ m) / TauCeti.qPochhammer (-Q) Q m) := by
          simp only [S1]; field_simp [hqq, hnq]
      _ = (TauCeti.qPochhammer (Q / B) Q m * TauCeti.qPochhammer (-(1 / B)) Q m /
            TauCeti.qPochhammer Q Q m * A ^ m) * (2 / TauCeti.qPochhammer (-1) Q m) := by
          rw [two_div_qPochhammer_neg_one hq2 m]
      _ = _ := by field_simp [hqq, hn1]
  have hS1_eq : TauCeti.qPochhammerInf (-(1 / B)) Q *
      (TauCeti.qPochhammerInf A Q * TauCeti.qPochhammerInf (-1) Q /
        (TauCeti.qPochhammerInf C Q * TauCeti.qPochhammerInf (-(1 / B)) Q) *
        QCalculus.phi21 (Q / B) (-(1 / B)) (-1) Q A) = c0 * ∑' m : ℕ, S1 m := by
    rw [hneg1_inf, QCalculus.phi21_eq_tsum, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext m; rw [hS1_eq_phi m]; simp only [c0]; field_simp [hz0_inf, hCinf]
  have hS2_eq : TauCeti.qPochhammerInf (-(Q / B)) Q *
      (TauCeti.qPochhammerInf A Q * TauCeti.qPochhammerInf (-Q) Q /
        (TauCeti.qPochhammerInf C Q * TauCeti.qPochhammerInf (-(Q / B)) Q) *
        QCalculus.phi21 (Q / B) (-(Q / B)) (-Q) Q A) = c0 * ∑' m : ℕ, S2 m := by
    rw [QCalculus.phi21_eq_tsum, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext m; simp only [c0, S2]
    rw [← QCalculus.qPochhammer_sq_sq (Q / B) Q m, ← QCalculus.qPochhammer_sq_sq Q Q m, div_pow]
    have hqq := hQQ_ne m; have hnq := hnegQ_ne m
    field_simp [hz1_inf, hCinf, hqq, hnq]
  rw [hS1_eq, hS2_eq]
  have hS1_sum : Summable S1 := by
    rw [funext hS1_eq_phi]
    exact (QCalculus.summable_phi21_term (Q / B) (-(1 / B)) hq2 hA_lt hneg1_ne_one).mul_left 2
  have hS2_sum : Summable S2 := QCalculus.summable_qBinomial_term (Q ^ 2 / B ^ 2) hq4 hA_lt
  set T : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer (1 / B ^ 2) (Q ^ 2) m / TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) m * (A * Q) ^ m
  have hT_sum : Summable T := QCalculus.summable_qBinomial_term (1 / B ^ 2) hq4 hAQ_lt
  have hcomb : (∑' m : ℕ, S1 m) - (1 + A / B) * (∑' m : ℕ, S2 m) = ∑' m : ℕ, T m := by
    have hS1_0 := hS1_sum.tsum_eq_zero_add
    have hS2_0 := hS2_sum.tsum_eq_zero_add
    have hT_0 := hT_sum.tsum_eq_zero_add
    have h0 : S1 0 - S2 0 = T 0 := by simp [S1, S2, T, TauCeti.qPochhammer_zero]
    have hS1s : Summable fun k : ℕ ↦ S1 (k + 1) := (summable_nat_add_iff 1).mpr hS1_sum
    have hS2s : Summable fun k : ℕ ↦ S2 (k + 1) := (summable_nat_add_iff 1).mpr hS2_sum
    have htail : (∑' k : ℕ, S1 (k + 1)) - (∑' k : ℕ, S2 (k + 1)) - (A / B) * (∑' k : ℕ, S2 k) =
        ∑' k : ℕ, T (k + 1) := by
      rw [← tsum_mul_left, ← hS1s.tsum_sub hS2s, ← (hS1s.sub hS2s).tsum_sub (hS2_sum.mul_left _)]
      congr 1; ext k; simp only [S1, S2, T]
      have h1Q2 : 1 - Q ^ 2 * (Q ^ 2) ^ k ≠ 0 :=
        one_sub_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one hq4 hq4 k)
      have hQ2_k_ne : TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) k ≠ 0 :=
        qPochhammer_ne_zero_of_norm_lt_one hq4 hq4 k
      have h1_S1 : TauCeti.qPochhammer (Q / B) Q (k + 1) *
            TauCeti.qPochhammer (-(1 / B)) Q (k + 1) =
          TauCeti.qPochhammer (Q ^ 2 / B ^ 2) (Q ^ 2) k * (1 - Q / B * Q ^ k) * (1 + 1 / B) := by
        rw [TauCeti.qPochhammer_succ (Q / B) Q k, TauCeti.qPochhammer_succ' (-(1 / B)) Q k,
          show -(1 / B) * Q = -(Q / B) by ring, show (1 : ℂ) - -(1 / B) = 1 + 1 / B by ring,
          ← div_pow, QCalculus.qPochhammer_sq_sq (Q / B) Q k]; ring
      have h1_T : TauCeti.qPochhammer (1 / B ^ 2) (Q ^ 2) (k + 1) =
          (1 - 1 / B ^ 2) * TauCeti.qPochhammer (Q ^ 2 / B ^ 2) (Q ^ 2) k := by
        rw [TauCeti.qPochhammer_succ', show 1 / B ^ 2 * Q ^ 2 = Q ^ 2 / B ^ 2 by ring]
      have hAlg : (1 - Q / B * Q ^ k) * (1 + 1 / B) * (1 + Q ^ (k + 1)) -
            (1 - Q ^ 2 / B ^ 2 * (Q ^ 2) ^ k) - (1 / B) * (1 - Q ^ 2 * (Q ^ 2) ^ k) =
          Q ^ (k + 1) * (1 - 1 / B ^ 2) := by
        have hqk : Q ^ 2 * (Q ^ 2) ^ k = (Q ^ (k + 1)) ^ 2 := by rw [← pow_succ', pow_right_comm]
        rw [show Q / B * Q ^ k = Q ^ (k + 1) / B by rw [pow_succ']; ring,
          show Q ^ 2 / B ^ 2 * (Q ^ 2) ^ k = (Q ^ (k + 1)) ^ 2 / B ^ 2 by rw [← hqk]; ring, hqk]
        field_simp [hB0]; ring
      rw [← QCalculus.qPochhammer_sq_sq Q Q (k + 1), h1_S1, h1_T,
        TauCeti.qPochhammer_succ (Q ^ 2 / B ^ 2) (Q ^ 2) k,
        TauCeti.qPochhammer_succ (Q ^ 2) (Q ^ 2) k,
        show (A * Q) ^ (k + 1) = Q ^ (k + 1) * (A ^ k * A) by rw [mul_pow, pow_succ]; ring,
        pow_succ A k]
      set p0 := TauCeti.qPochhammer (Q ^ 2 / B ^ 2) (Q ^ 2) k
      set q0 := TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) k
      set d := 1 - Q ^ 2 * (Q ^ 2) ^ k
      have hLHS : p0 * (1 - Q / B * Q ^ k) * (1 + 1 / B) / (q0 * d) * (1 + Q ^ (k + 1)) *
            (A ^ k * A) - p0 * (1 - Q ^ 2 / B ^ 2 * (Q ^ 2) ^ k) / (q0 * d) * (A ^ k * A) -
            A / B * (p0 / q0 * A ^ k) =
          p0 / (q0 * d) * (A ^ k * A) *
            ((1 - Q / B * Q ^ k) * (1 + 1 / B) * (1 + Q ^ (k + 1)) -
              (1 - Q ^ 2 / B ^ 2 * (Q ^ 2) ^ k) - (1 / B) * d) := by
        field_simp [hQ2_k_ne, h1Q2, hB0]
      rw [hLHS, hAlg]; ring
    linear_combination hS1_0 - hS2_0 - hT_0 + h0 + htail
  calc c0 * (∑' m : ℕ, S1 m) - (1 + A / B) * (c0 * ∑' m : ℕ, S2 m)
      = c0 * ∑' m : ℕ, T m := by rw [← hcomb]; ring
    _ = c0 * (TauCeti.qPochhammerInf (1 / B ^ 2 * (A * Q)) (Q ^ 2) /
          TauCeti.qPochhammerInf (A * Q) (Q ^ 2)) := by
        rw [QCalculus.tsum_qBinomial (1 / B ^ 2) hq4 hAQ_lt]
    _ = _ := by
        have hAQ_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hAQ_lt
        have hQ24 : Q ^ 2 = q ^ 4 := by simp only [Q]; ring
        rw [hQ24] at hAQ_inf; simp only [c0]
        rw [QCalculus.qPochhammerInf_eq_mul_even_odd A hq2,
          show 1 / B ^ 2 * (A * Q) = b ^ 2 * q by simp only [A, B, Q]; field_simp [ha0, hb0, hq0],
          hQ24]
        field_simp [hAQ_inf]

private lemma analytic_continue_symm {L R : ℂ → ℂ → ℂ} {q : ℂ} (hq0 : q ≠ 0)
    (hL_an : ∀ u : ℂ, AnalyticOnNhd ℂ (fun v ↦ L u v) {v | ‖u * v‖ < 1})
    (hR_an : ∀ u : ℂ, AnalyticOnNhd ℂ (fun v ↦ R u v) {v | ‖u * v‖ < 1})
    (hL_sym : ∀ u v : ℂ, L u v = L v u) (hR_sym : ∀ u v : ℂ, R u v = R v u)
    (hsmall : ∀ u v : ℂ, u ≠ 0 → ‖u‖ < 1 → v ≠ 0 → ‖v‖ < ‖u * q‖ → L u v = R u v)
    {a b : ℂ} (hab : ‖a * b‖ < 1) : L a b = R a b := by
  have hstep1 : ∀ u v : ℂ, u ≠ 0 → ‖u‖ < 1 → ‖u * v‖ < 1 → L u v = R u v := by
    intro u v hu0 hu1 huv
    have hev : ∀ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, L u w = R u w := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds 0 (norm_pos_iff.mpr (mul_ne_zero hu0 hq0))] with w hw hw0
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hsmall u w hu0 hu1 (Set.mem_compl_singleton_iff.mp hw0) hw
    exact (hL_an u).eqOn_of_preconnected_of_frequently_eq (hR_an u)
      (isPreconnected_mul_norm_lt_one u) (by simp) hev.frequently huv
  have hr_pos : 0 < min (1 : ℝ) (‖b‖ + 1)⁻¹ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hfa : ∀ᶠ u in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, L b u = R b u := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with u hu hu0
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hub : ‖u * b‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖b‖ ≤ ‖u‖ * (‖b‖ + 1) := by gcongr; linarith
        _ < (‖b‖ + 1)⁻¹ * (‖b‖ + 1) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hu (min_le_right _ _)) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    rw [hL_sym b u, hR_sym b u]
    exact hstep1 u b (Set.mem_compl_singleton_iff.mp hu0) (lt_of_lt_of_le hu (min_le_left _ _)) hub
  rw [hL_sym a b, hR_sym a b]
  exact (hL_an b).eqOn_of_preconnected_of_frequently_eq (hR_an b)
    (isPreconnected_mul_norm_lt_one b) (by simp) hfa.frequently
    (by change ‖b * a‖ < 1; rwa [mul_comm])

private lemma entry12H_eq_prod {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) :
    entry12H a b q 0 =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) /
        TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ∧
    entry12H a b q 1 =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) /
        TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hG1 : entry12G a b 0 1 = 1 + (1 - a * b) := by
      unfold entry12G; rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, entry12Coeff]
      · intro k hk; simp only [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [entry12Coeff]
    simp only [entry12H, show (0 : ℂ) ^ 2 = 0 by norm_num, show (0 : ℂ) ^ 3 = 0 by norm_num,
      show (0 : ℂ) ^ 4 = 0 by norm_num, neg_zero, mul_zero, TauCeti.qPochhammerInf_zero_left,
      hG1, entry12G_zero]
    constructor <;> ring
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hden_ne : ∀ u v : ℂ, ‖u * v‖ < 1 →
        TauCeti.qPochhammerInf (-u * v * q ^ 2) (q ^ 2) ≠ 0 := fun u v huv ↦ by
      apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
      rw [show -u * v * q ^ 2 = -(u * v) * q ^ 2 by ring]
      exact norm_mul_lt_one_of_lt_one (by simpa using huv) hq2
    have hR_an : ∀ (c u : ℂ), AnalyticOnNhd ℂ (fun v : ℂ ↦
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (u ^ 2 * c) (q ^ 4) *
          TauCeti.qPochhammerInf (v ^ 2 * c) (q ^ 4) /
          TauCeti.qPochhammerInf (-u * v * q ^ 2) (q ^ 2)) {v | ‖u * v‖ < 1} := fun c u ↦
      ((((TauCeti.differentiable_qPochhammerInf_left hq4).comp
        ((differentiable_pow 2).mul_const c)).const_mul _).differentiableOn.div
        (((TauCeti.differentiable_qPochhammerInf_left hq2).comp
          ((differentiable_id.const_mul (-u)).mul_const (q ^ 2))).differentiableOn)
        fun v hv ↦ hden_ne u v hv).analyticOnNhd (isOpen_mul_norm_lt_one u)
    refine ⟨analytic_continue_symm hq0
        (fun u ↦ ((differentiableOn_entry12G_b hq 1).sub
          (((differentiable_const 1).sub (differentiable_id.const_mul u)).differentiableOn.mul
            (differentiableOn_entry12G_b hq (q ^ 2)))).analyticOnNhd (isOpen_mul_norm_lt_one u))
        (hR_an q)
        (fun u v ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
          rw [entry12G_comm u v, entry12G_comm u v, mul_comm u v])
        (fun u v ↦ by ring_nf)
        (fun u v hu0 hu1 hv0 hvuq ↦ (entry12H_eq_prod_small hq hq0 hu0 hu1 hv0 hvuq).1) hab,
      analytic_continue_symm hq0
        (fun u ↦ by
          simpa only [entry12H, show 2 * 1 = 2 by rfl] using
            (differentiableOn_entry12G_b hq (q ^ 2)).analyticOnNhd (isOpen_mul_norm_lt_one u))
        (hR_an (q ^ 3))
        (fun u v ↦ by dsimp only [entry12H]; exact entry12G_comm u v q _)
        (fun u v ↦ by ring_nf)
        (fun u v hu0 hu1 hv0 hvuq ↦ (entry12H_eq_prod_small hq hq0 hu0 hu1 hv0 hvuq).2) hab⟩

end Entry12ProductEvaluation

section Entry12Convergence

private lemma tendsto_of_entry12_recurrence {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (X : ℕ → ℂ)
    (hX : ∀ n : ℕ, X (n + 2) =
      (1 - a * b) * (q ^ (2 * (n + 1)) + 1) * X (n + 1) +
        (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)) * X n) :
    ∃ L : ℂ, Filter.Tendsto X Filter.atTop (nhds L) := by
  have h1ab_ne : 1 + a * b ≠ 0 := one_add_ne_zero_of_norm_lt_one hab
  have h1ab_pos : 0 < ‖1 + a * b‖ := norm_pos_iff.mpr h1ab_ne
  set U : ℕ → ℂ := fun n ↦ X (n + 1) + a * b * X n; set V : ℕ → ℂ := fun n ↦ X (n + 1) - X n
  set ε : ℕ → ℂ := fun n ↦ (1 - a * b) * q ^ (2 * (n + 1))
  set δ : ℕ → ℂ := fun n ↦ -(a ^ 2 + b ^ 2) * q ^ (2 * n + 1) + a * b * q ^ (4 * n + 2)
  set P : ℕ → ℂ := fun n ↦ ε n * X (n + 1) + δ n * X n
  have hpow : ∀ n : ℕ, q ^ (2 * n + 1) * q ^ (2 * n + 1) = q ^ (4 * n + 2) := fun n ↦ by
    rw [← pow_add]; congr 1; omega
  have hU_rec : ∀ n : ℕ, U (n + 1) = U n + P n := fun n ↦ by
    simp only [U, P, ε, δ, hX n]; linear_combination a * b * X n * hpow n
  have hV_rec : ∀ n : ℕ, V (n + 1) = -(a * b) * V n + P n := fun n ↦ by
    simp only [V, P, ε, δ, hX n]; linear_combination a * b * X n * hpow n
  have hX_eq : ∀ n : ℕ, X n = (U n - V n) / (1 + a * b) := fun n ↦ by
    simp only [U, V]; field_simp [h1ab_ne]; ring
  have hX1_eq : ∀ n : ℕ, X (n + 1) = (U n + a * b * V n) / (1 + a * b) := fun n ↦ by
    simp only [U, V]; field_simp [h1ab_ne]; ring
  set C0 : ℝ := (1 + ‖a * b‖) + (‖a‖ ^ 2 + ‖b‖ ^ 2) + ‖a * b‖; have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hε_le : ∀ n : ℕ, ‖ε n‖ ≤ C0 * ‖q‖ ^ (2 * n + 1) := fun n ↦ by
    simp only [ε, norm_mul, norm_pow]
    have h1 : ‖1 - a * b‖ ≤ C0 := (norm_sub_le _ _).trans (by
      rw [norm_one]; dsimp only [C0]; linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, norm_nonneg (a * b)])
    exact mul_le_mul h1 (pow_le_pow_of_le_one hq0 hq.le (by omega)) (pow_nonneg hq0 _)
      (by positivity)
  have hδ_le : ∀ n : ℕ, ‖δ n‖ ≤ C0 * ‖q‖ ^ (2 * n + 1) := fun n ↦ by
    have h1 : ‖a ^ 2 + b ^ 2‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := (norm_add_le _ _).trans (by simp [norm_pow])
    have h2 : ‖q‖ ^ (4 * n + 2) ≤ ‖q‖ ^ (2 * n + 1) := pow_le_pow_of_le_one hq0 hq.le (by omega)
    calc ‖δ n‖ ≤ ‖a ^ 2 + b ^ 2‖ * ‖q‖ ^ (2 * n + 1) + ‖a * b‖ * ‖q‖ ^ (4 * n + 2) := by
          refine (norm_add_le _ _).trans ?_; simp only [norm_mul, norm_neg, norm_pow]; exact le_rfl
      _ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖q‖ ^ (2 * n + 1) + ‖a * b‖ * ‖q‖ ^ (2 * n + 1) := by gcongr
      _ ≤ C0 * ‖q‖ ^ (2 * n + 1) := by
          rw [← add_mul]; gcongr; dsimp only [C0]; linarith [norm_nonneg (a * b)]
  set M : ℕ → ℝ := fun n ↦ max ‖U n‖ ‖V n‖; set C1 : ℝ := 4 * C0 / ‖1 + a * b‖
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦ le_trans (norm_nonneg _) (le_max_left _ _)
  have hP_le : ∀ n : ℕ, ‖P n‖ ≤ C1 * ‖q‖ ^ (2 * n + 1) * M n := fun n ↦ by
    have hXn : ‖X n‖ ≤ 2 / ‖1 + a * b‖ * M n := by
      rw [hX_eq n, norm_div]
      calc ‖U n - V n‖ / ‖1 + a * b‖ ≤ (M n + M n) / ‖1 + a * b‖ := div_le_div_of_nonneg_right
            ((norm_sub_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _)))
            (norm_nonneg _)
        _ = 2 / ‖1 + a * b‖ * M n := by ring
    have hXn1 : ‖X (n + 1)‖ ≤ 2 / ‖1 + a * b‖ * M n := by
      rw [hX1_eq n, norm_div]
      have habV : ‖a * b‖ * ‖V n‖ ≤ 1 * M n :=
        mul_le_mul hab.le (le_max_right _ _) (norm_nonneg _) zero_le_one
      calc ‖U n + a * b * V n‖ / ‖1 + a * b‖ ≤ (M n + 1 * M n) / ‖1 + a * b‖ :=
            div_le_div_of_nonneg_right (((norm_add_le _ _).trans (by rw [norm_mul])).trans
              (add_le_add (le_max_left _ _) habV)) (norm_nonneg _)
        _ = 2 / ‖1 + a * b‖ * M n := by ring
    calc ‖P n‖ ≤ ‖ε n‖ * ‖X (n + 1)‖ + ‖δ n‖ * ‖X n‖ :=
          (norm_add_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
      _ ≤ (C0 * ‖q‖ ^ (2 * n + 1)) * (2 / ‖1 + a * b‖ * M n) +
            (C0 * ‖q‖ ^ (2 * n + 1)) * (2 / ‖1 + a * b‖ * M n) :=
          add_le_add (mul_le_mul (hε_le n) hXn1 (norm_nonneg _) (by positivity))
            (mul_le_mul (hδ_le n) hXn (norm_nonneg _) (by positivity))
      _ = C1 * ‖q‖ ^ (2 * n + 1) * M n := by dsimp only [C1]; ring
  have hM_step : ∀ n : ℕ, M (n + 1) ≤ Real.exp (C1 * ‖q‖ ^ (2 * n + 1)) * M n := fun n ↦ by
    have hU1 : ‖U (n + 1)‖ ≤ (1 + C1 * ‖q‖ ^ (2 * n + 1)) * M n := by
      rw [hU_rec n]
      have hU_le : ‖U n‖ ≤ M n := le_max_left ‖U n‖ ‖V n‖
      linarith [norm_add_le (U n) (P n), hP_le n]
    have hV1 : ‖V (n + 1)‖ ≤ (1 + C1 * ‖q‖ ^ (2 * n + 1)) * M n := by
      rw [hV_rec n]
      have habV : ‖a * b‖ * ‖V n‖ ≤ 1 * M n :=
        mul_le_mul hab.le (le_max_right _ _) (norm_nonneg _) zero_le_one
      have htri : ‖-(a * b) * V n + P n‖ ≤ ‖a * b‖ * ‖V n‖ + ‖P n‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_neg])
      linarith [hP_le n]
    exact (max_le hU1 hV1).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (C1 * ‖q‖ ^ (2 * n + 1))]) (hM_nonneg n))
  have hM_exp : ∀ n : ℕ, M n ≤ Real.exp (∑ k ∈ Finset.range n, C1 * ‖q‖ ^ (2 * k + 1)) * M 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Real.exp_add, mul_comm (Real.exp (∑ k ∈ Finset.range n, _)),
        mul_assoc]
      exact (hM_step n).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith
  have hsum_geom : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, C1 * ‖q‖ ^ (2 * k + 1)) ≤ C1 / (1 - ‖q‖ ^ 2) := fun n ↦ by
    have h1 : (∑ k ∈ Finset.range n, ‖q‖ ^ (2 * k + 1)) ≤ 1 / (1 - ‖q‖ ^ 2) := by
      rw [show (∑ k ∈ Finset.range n, ‖q‖ ^ (2 * k + 1)) =
          ‖q‖ * ∑ k ∈ Finset.range n, (‖q‖ ^ 2) ^ k by
        rw [Finset.mul_sum]; congr 1; ext k; rw [← pow_mul, ← pow_succ']]
      have hg := (summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).sum_le_tsum
        (Finset.range n) (fun k _ ↦ pow_nonneg (sq_nonneg ‖q‖) k)
      rw [tsum_geometric_of_lt_one (sq_nonneg ‖q‖) hq2] at hg
      exact (mul_le_mul hq.le hg (Finset.sum_nonneg fun k _ ↦ pow_nonneg (sq_nonneg ‖q‖) k)
        zero_le_one).trans_eq (by ring)
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  set K : ℝ := Real.exp (C1 / (1 - ‖q‖ ^ 2)) * M 0
  have hP_sum : Summable P := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).mul_left (C1 * K * ‖q‖)) fun n ↦ ?_
    have hMb := (hM_exp n).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsum_geom n)) (hM_nonneg 0))
    calc ‖P n‖ ≤ C1 * ‖q‖ ^ (2 * n + 1) * K := (hP_le n).trans (by gcongr)
      _ = (C1 * K * ‖q‖) * (‖q‖ ^ 2) ^ n := by rw [← pow_mul, pow_succ]; ring
  have hU_eq : ∀ n : ℕ, U n = U 0 + ∑ k ∈ Finset.range n, P k := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [hU_rec n, ih, Finset.sum_range_succ, add_assoc]
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds (U 0 + ∑' k : ℕ, P k)) := by
    simpa only [← hU_eq] using hP_sum.hasSum.tendsto_sum_nat.const_add (U 0)
  have hV_lim : Filter.Tendsto V Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have hP0 : Filter.Tendsto (fun n : ℕ ↦ ‖P n‖) Filter.atTop (nhds 0) := by
      simpa using hP_sum.tendsto_atTop_zero.norm
    have h1ρ : 0 < 1 - ‖a * b‖ := sub_pos.mpr hab
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hP0) ((1 - ‖a * b‖) * η / 2) (by positivity)
    have hstep_tail : ∀ m : ℕ, ‖V (N + m)‖ ≤ ‖a * b‖ ^ m * ‖V N‖ + η / 2 := fun m ↦ by
      induction m with
      | zero => simp; linarith
      | succ m ih =>
        have hPNm : ‖P (N + m)‖ ≤ (1 - ‖a * b‖) * η / 2 := by
          have h := hN (N + m) (Nat.le_add_right N m)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h; exact h.le
        rw [show N + (m + 1) = (N + m) + 1 by omega, hV_rec (N + m)]
        calc ‖-(a * b) * V (N + m) + P (N + m)‖ ≤ ‖a * b‖ * ‖V (N + m)‖ + ‖P (N + m)‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_neg])
          _ ≤ ‖a * b‖ * (‖a * b‖ ^ m * ‖V N‖ + η / 2) + (1 - ‖a * b‖) * η / 2 := by gcongr
          _ = ‖a * b‖ ^ (m + 1) * ‖V N‖ + η / 2 := by rw [pow_succ']; ring
    have hpow0 : Filter.Tendsto (fun m : ℕ ↦ ‖a * b‖ ^ m * ‖V N‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hab).mul_const ‖V N‖
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hpow0) (η / 2) (by positivity)
    refine ⟨N + M0, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N M0) hn)
    have h1 := hM0 m (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [dist_zero_right]; linarith [hstep_tail m]
  refine ⟨(U 0 + ∑' k : ℕ, P k) / (1 + a * b), ?_⟩
  simpa only [← hX_eq, sub_zero] using (hU_lim.sub hV_lim).div_const (1 + a * b)

private lemma entry12_casoratian_limit {a b q : ℂ} (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (X : ℕ → ℂ)
    (hX : ∀ n : ℕ, X (n + 2) =
      (1 - a * b) * (q ^ (2 * (n + 1)) + 1) * X (n + 1) +
        (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)) * X n) :
    ∃ L : ℂ, Filter.Tendsto X Filter.atTop (nhds L) ∧
      (1 + a * b) * L =
        X 1 * entry12H a b q 1 + (a - b * q) * (b - a * q) * X 0 * entry12H a b q 2 := by
  obtain ⟨L, hL⟩ := tendsto_of_entry12_recurrence hq hab X hX
  have hcas : ∀ n : ℕ, X (n + 1) * entry12H a b q (n + 1) +
      (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)) * X n * entry12H a b q (n + 2) =
      X 1 * entry12H a b q 1 + (a - b * q) * (b - a * q) * X 0 * entry12H a b q 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [hX m, ← ih, show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
      linear_combination -X (m + 1) * entry12H_succ_eq hq hab m
  have hH := tendsto_entry12H hq hab
  have hα : Filter.Tendsto (fun n : ℕ ↦ (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)))
      Filter.atTop (nhds (a * b)) := by
    have hqpow : Filter.Tendsto (fun n : ℕ ↦ q ^ (2 * n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
        (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
    simpa using (tendsto_const_nhds.sub (hqpow.const_mul b)).mul
      (tendsto_const_nhds.sub (hqpow.const_mul a))
  have hlim : Filter.Tendsto (fun n : ℕ ↦ X (n + 1) * entry12H a b q (n + 1) +
      (a - b * q ^ (2 * n + 1)) * (b - a * q ^ (2 * n + 1)) * X n * entry12H a b q (n + 2))
      Filter.atTop (nhds ((1 + a * b) * L)) := by
    have h1 := ((Filter.tendsto_add_atTop_iff_nat 1).mpr hL).mul
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hH)
    have h2 := (hα.mul hL).mul ((Filter.tendsto_add_atTop_iff_nat 2).mpr hH)
    simpa only [show L * 1 + a * b * L * 1 = (1 + a * b) * L by ring] using h1.add h2
  exact ⟨L, hL, tendsto_nhds_unique hlim (by simpa only [hcas] using tendsto_const_nhds)⟩

/-- Ramanujan's general continued fraction identity (Berndt, *Ramanujan's Notebooks, Part III*,
Chapter 16, Entry 12, p. 24): for all $a, b, q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\lVert a b \rVert < 1$, and $(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty \ne 0$, the convergents of
`QSeries.ramanujanEntry12ContFract a b q` converge to
$$\frac{(a^2 q^3; q^4)_\infty (b^2 q^3; q^4)_\infty}{(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty}.$$ -/
theorem tendsto_convs_ramanujanEntry12ContFract {a b q : ℂ}
    (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    Filter.Tendsto (ramanujanEntry12ContFract a b q).convs Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  obtain ⟨A_lim, hA_lim, hA_cas⟩ := entry12_casoratian_limit hq hab
    (ramanujanEntry12ContFract a b q).nums (nums_ramanujanEntry12ContFract_succ_succ a b q)
  obtain ⟨B_lim, hB_lim, hB_cas⟩ := entry12_casoratian_limit hq hab
    (ramanujanEntry12ContFract a b q).dens (dens_ramanujanEntry12ContFract_succ_succ a b q)
  rw [nums_ramanujanEntry12ContFract_zero, nums_ramanujanEntry12ContFract_one,
    one_mul, mul_zero, zero_mul, add_zero] at hA_cas
  rw [dens_ramanujanEntry12ContFract_zero, dens_ramanujanEntry12ContFract_one, mul_one,
    ← entry12H_zero_eq hq hab] at hB_cas
  obtain ⟨hH0, hH1⟩ := entry12H_eq_prod hq hab
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hnegq2_ne : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hq2)
  have hnegabq2_ne : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0 := by
    apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
    rw [show -a * b * q ^ 2 = -(a * b) * q ^ 2 by ring]
    exact norm_mul_lt_one_of_lt_one (by simpa using hab) hq2
  have hH0_ne : entry12H a b q 0 ≠ 0 := by
    rw [hH0]; exact div_ne_zero (by rw [mul_assoc]; exact mul_ne_zero hnegq2_ne hden) hnegabq2_ne
  have h1ab_ne : 1 + a * b ≠ 0 := one_add_ne_zero_of_norm_lt_one hab
  have hB_ne : B_lim ≠ 0 := fun hB0 ↦ by rw [hB0, mul_zero] at hB_cas; exact hH0_ne hB_cas.symm
  have hratio : A_lim / B_lim =
      (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
    rw [← mul_div_mul_left A_lim B_lim h1ab_ne, hA_cas, hB_cas, hH0, hH1]
    set p := TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)
    set d := TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2)
    set n1 := TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4)
    set n2 := TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)
    set d1 := TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4)
    set d2 := TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)
    field_simp [hnegq2_ne, hnegabq2_ne, hden]
  have hconv_eq : (ramanujanEntry12ContFract a b q).convs = fun n ↦
      (ramanujanEntry12ContFract a b q).nums n / (ramanujanEntry12ContFract a b q).dens n :=
    funext fun _ ↦ GenContFract.conv_eq_num_div_den
  rw [hconv_eq, ← hratio]; exact hA_lim.div hB_lim hB_ne

/-- Norm-bound corollary of `QSeries.tendsto_convs_ramanujanEntry12ContFract`: when
$\lVert q \rVert < 1$, $\lVert a b \rVert < 1$, $\lVert a^2 q \rVert < 1$, and
$\lVert b^2 q \rVert < 1$, the denominator $(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty$ is
automatically nonzero and the Entry 12 continued fraction converges to the product ratio. -/
theorem tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one {a b q : ℂ}
    (hq : ‖q‖ < 1) (hab : ‖a * b‖ < 1) (haq : ‖a ^ 2 * q‖ < 1) (hbq : ‖b ^ 2 * q‖ < 1) :
    Filter.Tendsto (ramanujanEntry12ContFract a b q).convs Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  exact tendsto_convs_ramanujanEntry12ContFract hq hab
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 haq)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hbq))

end Entry12Convergence

section Witnesses

/-- Concrete non-vacuity witness for `QSeries.phi21_baileyDaum` at
$(a, b, q) = (1 / 4, 1 / 2, 1 / 4)$ over $\mathbb{C}$, showing both the Bailey--Daum identity and
that its common value is nonzero. -/
theorem phi21_baileyDaum_witness :
    QCalculus.phi21 (1 / 4 : ℂ) (1 / 2) (((1 / 4 : ℂ) * (1 / 4)) / (1 / 2)) (1 / 4)
        (-((1 / 4 : ℂ) / (1 / 2))) =
      (TauCeti.qPochhammerInf (-(1 / 4 : ℂ)) (1 / 4) *
          TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 4)) ((1 / 4) ^ 2) *
          TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 4) ^ 2 / (1 / 2) ^ 2) ((1 / 4) ^ 2)) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 4) / (1 / 2)) (1 / 4) *
          TauCeti.qPochhammerInf (-((1 / 4 : ℂ) / (1 / 2))) (1 / 4)) ∧
    QCalculus.phi21 (1 / 4 : ℂ) (1 / 2) (((1 / 4 : ℂ) * (1 / 4)) / (1 / 2)) (1 / 4)
        (-((1 / 4 : ℂ) / (1 / 2))) ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 4 : ℂ) ^ 2‖ < 1 := by norm_num
  have heq := phi21_baileyDaum hq (by norm_num : (1 / 2 : ℂ) ≠ 0) hq (by norm_num)
    (mul_pow_ne_one_of_norm_lt_one (by norm_num) hq)
  refine ⟨heq, heq ▸ div_ne_zero (mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by norm_num)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by norm_num)))
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))⟩

/-- Concrete non-vacuity witness for `QSeries.tendsto_convs_ramanujanEntry12ContFract` at
$(a, b, q) = (1 / 4, 1 / 2, 1 / 2)$, certifying that the limit is nonzero and that the convergents
converge to it. -/
theorem ramanujanEntry12ContFract_witness :
    (TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4)) /
      (TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4)) ≠ 0 ∧
    Filter.Tendsto (ramanujanEntry12ContFract (1 / 4 : ℂ) (1 / 2) (1 / 2)).convs Filter.atTop
      (nhds ((TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4)) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4)))) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq4 : ‖(1 / 2 : ℂ) ^ 4‖ < 1 := by norm_num
  refine ⟨div_ne_zero
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by norm_num)))
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by norm_num))),
    tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one hq
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Terminating specialization of Ramanujan's Entry 12 at $a = b q$: the first partial numerator
vanishes, and for $\lVert q \rVert < 1$ and $\lVert b^2 q \rVert < 1$, the continued fraction
converges to $(1 - b^2 q)^{-1}$. -/
theorem tendsto_convs_ramanujanEntry12ContFract_mul_right {b q : ℂ}
    (hq : ‖q‖ < 1) (hbq : ‖b ^ 2 * q‖ < 1) :
    Filter.Tendsto (ramanujanEntry12ContFract (b * q) b q).convs Filter.atTop
      (nhds (1 - b ^ 2 * q)⁻¹) := by
  have hab : ‖(b * q) * b‖ < 1 := by simpa [show b * q * b = b ^ 2 * q by ring] using hbq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have haq : ‖(b * q) ^ 2 * q‖ < 1 := by
    rw [show (b * q) ^ 2 * q = (b ^ 2 * q) * q ^ 2 by ring]; exact norm_mul_lt_one_of_lt_one hbq hq2
  have hlim := tendsto_convs_ramanujanEntry12ContFract_of_norm_lt_one hq hab haq hbq
  have hshift : TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) =
      (1 - b ^ 2 * q) * TauCeti.qPochhammerInf ((b * q) ^ 2 * q ^ 3) (q ^ 4) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq4 (b ^ 2 * q)]; congr 2; ring
  have hne1 : TauCeti.qPochhammerInf ((b * q) ^ 2 * q ^ 3) (q ^ 4) ≠ 0 := by
    apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4
    rw [show (b * q) ^ 2 * q ^ 3 = (b ^ 2 * q) * q ^ 4 by ring]
    exact norm_mul_lt_one_of_lt_one hbq hq4
  have hne2 : TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) ≠ 0 := by
    apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4
    rw [show b ^ 2 * q ^ 3 = (b ^ 2 * q) * q ^ 2 by ring]; exact norm_mul_lt_one_of_lt_one hbq hq2
  have hval : (TauCeti.qPochhammerInf ((b * q) ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf ((b * q) ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) = (1 - b ^ 2 * q)⁻¹ := by
    rw [show (b * q) ^ 2 * q = b ^ 2 * q ^ 3 by ring, hshift]
    set x1 := TauCeti.qPochhammerInf ((b * q) ^ 2 * q ^ 3) (q ^ 4)
    set x2 := TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)
    have h1ne := one_sub_ne_zero_of_norm_lt_one hbq; field_simp [hne1, hne2, h1ne]
  rwa [hval] at hlim

end Witnesses

end QSeries
