module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Formal Exponential, Logarithm, and Central Series in Noncommutative Power Series

Develops the formal exponential `FreeFermion.expSeries`, invertible exponential units
`FreeFermion.expSeriesUnit`, formal logarithm `FreeFermion.logSeries`, central scalar-series
embedding `FreeFermion.centralSeries`, and the adjoint Baker-Campbell-Hausdorff identities for
formal power series over any `ℚ`-algebra (and commutative `ℚ`-algebras for `logSeries`). All
declarations are proved under standard Lean axioms.

## Main declarations

- `FreeFermion.expSeries`, `FreeFermion.expSeries_add_of_commute`, `FreeFermion.expSeriesUnit`,
  `FreeFermion.expSeriesUnit_zpow`, `FreeFermion.map_expSeries`, `FreeFermion.expSeries_sum`:
  formal exponential series, addition law for commuting nilpotent-constant series, and unit group.
- `FreeFermion.logSeries`, `FreeFermion.expSeries_neg_logSeries`, `FreeFermion.expSeries_logSeries`:
  formal logarithm `∑_{n ≥ 1} u^n / n` and its identities `exp(-log(u)) = 1 - u` and
  `exp(log(u)) = ∑_{N ≥ 0} u^N`.
- `FreeFermion.centralSeries`, `FreeFermion.commute_centralSeries`,
  `FreeFermion.centralSeries_expSeries`, `FreeFermion.conj_unit_expSeries`,
  `FreeFermion.conj_unit_expSeries_of_central_add`: central embedding `PowerSeries R →+*
  PowerSeries E` and unit-conjugation identities.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FreeFermion

open PowerSeries

section PowerSeriesExp

/-- Triple finite-sum interchange `∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c`. -/
private theorem sum_comm_three {α β γ M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (f : α → β → γ → M) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Collapses a double sum over `k < K` and `a + b = k` into a square sum over
`range K × range K`. -/
theorem sum_range_antidiag_eq {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ × ℕ → M)
    (hg : ∀ p : ℕ × ℕ, K ≤ p.1 + p.2 → g p = 0) :
    (∑ k ∈ Finset.range K, ∑ p ∈ Finset.antidiagonal k, g p) =
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, g (a, b) := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine (Finset.sum_bij (s := (Finset.range K).sigma Finset.antidiagonal)
    (t := (Finset.range K ×ˢ Finset.range K).filter fun p ↦ p.1 + p.2 < K) (fun q _ ↦ q.2)
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun q₁ hq₁ q₂ hq₂ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq₁ hq₂
      exact Sigma.ext (by rw [← hq₁.2, ← hq₂.2, h]) (heq_of_eq h))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.1 + p.2, p⟩, by simp [hp.2], rfl⟩)
    (fun _ _ ↦ rfl)).trans (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp ↦ by
      simp only [Finset.mem_filter, hp, true_and, not_lt] at hnp; exact hg p hnp)

/-- Rational factorial identity `(1 / (a + b)!) * C(a + b, a) = (1 / a!) * (1 / b!)`. -/
theorem rat_choose_inv_fac (a b : ℕ) :
    (1 / ((a + b).factorial : ℚ)) * ((a + b).choose a : ℚ) =
      (1 / (a.factorial : ℚ)) * (1 / (b.factorial : ℚ)) := by
  have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hab : ((a + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))
  have hc : ((a + b).choose a : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) =
      ((a + b).factorial : ℚ) := by
    exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b))
  field_simp; linarith

private theorem commute_zsmul_self {B : Type*} [Ring B] (x : B) (m : ℤ) : Commute (m • x) x := by
  rw [Commute, SemiconjBy]; induction m with
  | zero => simp
  | succ _ ih => rw [add_smul, one_smul, add_mul, mul_add, ih]
  | pred _ ih => rw [sub_smul, one_smul, sub_mul, mul_sub, ih]

/-- Iterated Lie adjoint action `ad_x^k(y) = [x, ad_x^{k-1}(y)]` in a ring `B`. -/
def adIter {B : Type*} [Ring B] (x y : B) : ℕ → B
  | 0 => y | k + 1 => x * adIter x y k - adIter x y k * x

@[simp] theorem adIter_zero {B : Type*} [Ring B] (x y : B) : adIter x y 0 = y := by rfl

@[simp] theorem adIter_succ {B : Type*} [Ring B] (x y : B) (k : ℕ) :
    adIter x y (k + 1) = x * adIter x y k - adIter x y k * x := by rfl

private def adTerm {B : Type*} [Ring B] [Algebra ℚ B] (x y : B) (p : ℕ × ℕ) : B :=
  algebraMap ℚ B ((1 / (p.1.factorial : ℚ)) * (1 / (p.2.factorial : ℚ))) *
    (x ^ p.1 * y * (-x) ^ p.2)

private theorem rat_succ_inv_fac (k a b : ℕ) :
    (1 / ((k + 1 : ℕ) : ℚ)) * ((1 / (a.factorial : ℚ)) * (1 / (b.factorial : ℚ))) =
      ((a + 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
        ((1 / ((a + 1).factorial : ℚ)) * (1 / (b.factorial : ℚ))) := by
  have : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]; push_cast; field_simp

/-- Expansion `(1 / k!) ad_x^k(y) = ∑_{a+b=k} (1/(a! b!)) x^a y (-x)^b`. -/
theorem inv_fac_adIter_eq_sum {B : Type*} [Ring B] [Algebra ℚ B] (x y : B) :
    ∀ k : ℕ, algebraMap ℚ B (1 / (k.factorial : ℚ)) * adIter x y k =
      ∑ p ∈ Finset.antidiagonal k,
        algebraMap ℚ B ((1 / (p.1.factorial : ℚ)) * (1 / (p.2.factorial : ℚ))) *
          (x ^ p.1 * y * (-x) ^ p.2)
  | 0 => by simp [adIter_zero]
  | k + 1 => by
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfac : (1 / ((k + 1).factorial : ℚ)) =
          (1 / ((k + 1 : ℕ) : ℚ)) * (1 / (k.factorial : ℚ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, one_div_mul_one_div]
      rw [adIter_succ, mul_sub, hfac, map_mul]
      have hL1 : algebraMap ℚ B (1 / ((k + 1 : ℕ) : ℚ)) *
            algebraMap ℚ B (1 / (k.factorial : ℚ)) * (x * adIter x y k) =
          ∑ i ∈ Finset.antidiagonal k,
            algebraMap ℚ B (1 / ((k + 1 : ℕ) : ℚ)) * (x * adTerm x y i) := by
        rw [mul_assoc, ← mul_assoc (algebraMap ℚ B (1 / (k.factorial : ℚ))),
          Algebra.commutes (1 / (k.factorial : ℚ)) x, mul_assoc,
          inv_fac_adIter_eq_sum x y k, Finset.mul_sum, Finset.mul_sum]; rfl
      have hR1 : algebraMap ℚ B (1 / ((k + 1 : ℕ) : ℚ)) *
            algebraMap ℚ B (1 / (k.factorial : ℚ)) * (adIter x y k * x) =
          ∑ i ∈ Finset.antidiagonal k,
            algebraMap ℚ B (1 / ((k + 1 : ℕ) : ℚ)) * (adTerm x y i * x) := by
        rw [mul_assoc, ← mul_assoc (algebraMap ℚ B (1 / (k.factorial : ℚ))),
          inv_fac_adIter_eq_sum x y k, Finset.sum_mul, Finset.mul_sum]; rfl
      rw [hL1, hR1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      have hL : (∑ i ∈ Finset.antidiagonal k,
            algebraMap ℚ B (1 / ((k + 1 : ℕ) : ℚ)) * (x * adTerm x y i)) =
          ∑ p ∈ Finset.antidiagonal (k + 1),
            algebraMap ℚ B ((p.1 : ℚ) / ((k + 1 : ℕ) : ℚ)) * adTerm x y p := by
        rw [Finset.Nat.sum_antidiagonal_succ]; simp only [Nat.cast_zero, zero_div, map_zero,
          zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [adTerm, ← mul_assoc, ← Algebra.commutes _ x, pow_succ']
        simp only [mul_assoc, ← map_mul, rat_succ_inv_fac k i.1 i.2]
      have hR : (∑ i ∈ Finset.antidiagonal k,
            -(algebraMap ℚ B (1 / ((k + 1 : ℕ) : ℚ)) * (adTerm x y i * x))) =
          ∑ p ∈ Finset.antidiagonal (k + 1),
            algebraMap ℚ B ((p.2 : ℚ) / ((k + 1 : ℕ) : ℚ)) * adTerm x y p := by
        rw [Finset.Nat.sum_antidiagonal_succ']; simp only [Nat.cast_zero, zero_div, map_zero,
          zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrat : (1 / ((k + 1 : ℕ) : ℚ)) * ((1 / (i.1.factorial : ℚ)) *
            (1 / (i.2.factorial : ℚ))) = ((i.2 + 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
              ((1 / (i.1.factorial : ℚ)) * (1 / ((i.2 + 1).factorial : ℚ))) := by
          simpa [mul_comm] using rat_succ_inv_fac k i.2 i.1
        simp only [adTerm]; rw [← mul_neg, mul_assoc (algebraMap ℚ B _), ← mul_neg,
          show -(x ^ i.1 * y * (-x) ^ i.2 * x) = x ^ i.1 * y * (-x) ^ (i.2 + 1) by
            rw [pow_succ, ← mul_assoc, mul_neg], ← mul_assoc, ← map_mul, hrat, map_mul, mul_assoc]
      rw [hL, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
      rw [← add_mul, ← map_add, ← add_div,
        show (p.1 : ℚ) + (p.2 : ℚ) = ((k + 1 : ℕ) : ℚ) by exact_mod_cast hp,
        div_self hk1, map_one, one_mul]; rfl

/-- Coefficients `coeff d (H ^ k)` vanish for `d < k` whenever `constantCoeff H = 0`. -/
theorem coeff_pow_eq_zero_of_lt {E : Type*} [Semiring E] {H : PowerSeries E}
    (hH : constantCoeff H = 0) : ∀ {k d : ℕ}, d < k → coeff d (H ^ k) = 0
  | 0, _, hd => absurd hd (Nat.not_lt_zero _)
  | _ + 1, _, hd => by
      rw [pow_succ, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp; by_cases hp2 : p.2 = 0
      · rw [hp2, coeff_zero_eq_constantCoeff, hH, mul_zero]
      · rw [coeff_pow_eq_zero_of_lt hH (by omega), zero_mul]

section RingExp
variable {E : Type*} [Ring E] [Algebra ℚ E]

/-- Formal exponential `∑_{k ≥ 0} (1 / k!) H^k` in `PowerSeries E` for a `ℚ`-algebra `E`. -/
def expSeries (H : PowerSeries E) : PowerSeries E :=
  mk fun d ↦ ∑ k ∈ Finset.range (d + 1), algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d (H ^ k)

theorem expSeries_def (H : PowerSeries E) : expSeries H =
    mk fun d ↦ ∑ k ∈ Finset.range (d + 1),
      algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d (H ^ k) := by rfl

@[simp] theorem coeff_expSeries (H : PowerSeries E) (d : ℕ) : coeff d (expSeries H) =
    ∑ k ∈ Finset.range (d + 1), algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d (H ^ k) :=
  coeff_mk d _

@[simp] theorem constantCoeff_expSeries (H : PowerSeries E) : constantCoeff (expSeries H) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries]; simp

@[simp] theorem expSeries_zero : expSeries (0 : PowerSeries E) = 1 := by
  ext d; rw [coeff_expSeries, coeff_one]; cases d <;> simp [Finset.sum_range_succ']

/-- Truncation of `coeff d (expSeries H)` to `range K` when `constantCoeff H = 0` and `d < K`. -/
theorem coeff_expSeries_eq_sum {H : PowerSeries E} (hH : constantCoeff H = 0) (d : ℕ) {K : ℕ}
    (hK : d < K) : coeff d (expSeries H) =
      ∑ k ∈ Finset.range K, algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d (H ^ k) := by
  rw [coeff_expSeries]; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; rw [coeff_pow_eq_zero_of_lt hH (by omega), mul_zero]

/-- Exponential addition law for commuting topologically nilpotent formal power series. -/
theorem expSeries_add_of_commute {H₁ H₂ : PowerSeries E}
    (h₁ : constantCoeff H₁ = 0) (h₂ : constantCoeff H₂ = 0) (hcomm : Commute H₁ H₂) :
    expSeries (H₁ + H₂) = expSeries H₁ * expSeries H₂ := by
  ext d; rw [coeff_expSeries, coeff_mul]
  have expand_lhs : ∑ k ∈ Finset.range (d + 1),
        algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d ((H₁ + H₂) ^ k) =
      ∑ k ∈ Finset.range (d + 1), ∑ p ∈ Finset.antidiagonal k,
        algebraMap ℚ E (1 / (p.1.factorial : ℚ)) * algebraMap ℚ E (1 / (p.2.factorial : ℚ)) *
          coeff d (H₁ ^ p.1 * H₂ ^ p.2) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hcomm.add_pow', map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hns : coeff d ((p.1 + p.2).choose p.1 • (H₁ ^ p.1 * H₂ ^ p.2)) =
          algebraMap ℚ E ((p.1 + p.2).choose p.1 : ℚ) * coeff d (H₁ ^ p.1 * H₂ ^ p.2) := by
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Algebra.smul_def, map_natCast]
      rw [← hp, hns, ← mul_assoc, ← map_mul, rat_choose_inv_fac, map_mul]
  rw [expand_lhs, sum_range_antidiag_eq (d + 1)]
  · simp_rw [coeff_mul, Finset.mul_sum]; rw [sum_comm_three]
    refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
    rw [coeff_expSeries_eq_sum h₁ q.1 (K := d + 1) (by omega),
      coeff_expSeries_eq_sum h₂ q.2 (K := d + 1) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [mul_assoc]; congr 1
    rw [← mul_assoc (algebraMap ℚ E _), Algebra.commutes (1 / (b.factorial : ℚ)), mul_assoc]
  · intro p hp; rw [coeff_mul, Finset.sum_eq_zero fun q hq ↦ by
      rw [Finset.mem_antidiagonal] at hq; by_cases hqa : q.1 < p.1
      · rw [coeff_pow_eq_zero_of_lt h₁ hqa, zero_mul]
      · rw [coeff_pow_eq_zero_of_lt h₂ (by omega), mul_zero], mul_zero]

/-- Right inverse law `expSeries H * expSeries (-H) = 1` when `constantCoeff H = 0`. -/
theorem expSeries_mul_neg {H : PowerSeries E} (hH : constantCoeff H = 0) :
    expSeries H * expSeries (-H) = 1 := by
  rw [← expSeries_add_of_commute hH (by simp [hH]) (Commute.refl H).neg_right, add_neg_cancel,
    expSeries_zero]

/-- Left inverse law `expSeries (-H) * expSeries H = 1` when `constantCoeff H = 0`. -/
theorem expSeries_neg_mul {H : PowerSeries E} (hH : constantCoeff H = 0) :
    expSeries (-H) * expSeries H = 1 := by
  rw [← expSeries_add_of_commute (by simp [hH]) hH (Commute.refl H).neg_left, neg_add_cancel,
    expSeries_zero]

/-- Commutativity passes from `H₁, H₂` (with zero constant terms) to `expSeries H₁, expSeries H₂`.
-/
theorem commute_expSeries {H₁ H₂ : PowerSeries E}
    (h₁ : constantCoeff H₁ = 0) (h₂ : constantCoeff H₂ = 0) (hc : Commute H₁ H₂) :
    Commute (expSeries H₁) (expSeries H₂) := by
  rw [Commute, SemiconjBy, ← expSeries_add_of_commute h₁ h₂ hc, add_comm,
    ← expSeries_add_of_commute h₂ h₁ hc.symm]

/-- Unit in `(PowerSeries E)ˣ` attached to `expSeries H` for any `H` with `constantCoeff H = 0`. -/
def expSeriesUnit (H : PowerSeries E) (hH : constantCoeff H = 0) : (PowerSeries E)ˣ :=
  ⟨expSeries H, expSeries (-H), expSeries_mul_neg hH, expSeries_neg_mul hH⟩

theorem expSeriesUnit_def (H : PowerSeries E) (hH : constantCoeff H = 0) : expSeriesUnit H hH =
    ⟨expSeries H, expSeries (-H), expSeries_mul_neg hH, expSeries_neg_mul hH⟩ := by rfl

@[simp] theorem val_expSeriesUnit (H : PowerSeries E) (hH : constantCoeff H = 0) :
    ((expSeriesUnit H hH : (PowerSeries E)ˣ) : PowerSeries E) = expSeries H := by rfl

/-- Underlying power series of `(expSeriesUnit H hH)⁻¹`, namely `expSeries (-H)`. -/
theorem val_inv_expSeriesUnit (H : PowerSeries E) (hH : constantCoeff H = 0) :
    (((expSeriesUnit H hH)⁻¹ : (PowerSeries E)ˣ) : PowerSeries E) = expSeries (-H) := by rfl

@[simp] theorem expSeriesUnit_inv (H : PowerSeries E) (hH : constantCoeff H = 0) :
    (expSeriesUnit H hH)⁻¹ = expSeriesUnit (-H) (by simp [hH]) := Units.ext rfl

@[simp] theorem expSeriesUnit_zero : expSeriesUnit (0 : PowerSeries E) (by simp) = 1 :=
  Units.ext expSeries_zero

/-- Multiplicative addition law for `expSeriesUnit` on commuting series. -/
theorem expSeriesUnit_add_of_commute {H₁ H₂ : PowerSeries E}
    (h₁ : constantCoeff H₁ = 0) (h₂ : constantCoeff H₂ = 0) (hcomm : Commute H₁ H₂) :
    expSeriesUnit (H₁ + H₂) (by simp [h₁, h₂]) = expSeriesUnit H₁ h₁ * expSeriesUnit H₂ h₂ :=
  Units.ext (expSeries_add_of_commute h₁ h₂ hcomm)

/-- Integer power law `(expSeriesUnit H hH) ^ m = expSeriesUnit (m • H) _` for `m : ℤ`. -/
theorem expSeriesUnit_zpow (H : PowerSeries E) (hH : constantCoeff H = 0) (m : ℤ) :
    expSeriesUnit H hH ^ m = expSeriesUnit (m • H)
      (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [hH]) := by
  have hzm : ∀ k : ℤ, constantCoeff (k • H) = 0 := fun k ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [hH]
  induction m with
  | zero => apply Units.ext; simp
  | succ n ih =>
    rw [zpow_add_one, ih]; apply Units.ext
    simp only [Units.val_mul, val_expSeriesUnit, add_smul, one_smul]
    exact (expSeries_add_of_commute (hzm n) hH (commute_zsmul_self H (n : ℤ))).symm
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, expSeriesUnit_inv]; apply Units.ext
    simp only [Units.val_mul, val_expSeriesUnit]; rw [add_smul, neg_one_smul]
    exact (expSeries_add_of_commute (hzm (-↑n)) (by simp [hH])
      (commute_zsmul_self H (-(n : ℤ))).neg_right).symm

/-- Conjugation BCH formula `coeff d (expSeries H * Y * expSeries (-H)) = ∑_{k ≤ d} ad_H^k(Y)/k!`.
-/
theorem coeff_expSeries_conj_eq_sum_adIter {H : PowerSeries E}
    (hH : constantCoeff H = 0) (Y : PowerSeries E) (d : ℕ) :
    coeff d (expSeries H * Y * expSeries (-H)) = ∑ k ∈ Finset.range (d + 1),
      algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d (adIter H Y k) := by
  have hneg : constantCoeff (-H) = 0 := by simp [hH]
  have hcast (q : ℚ) (Z : PowerSeries E) :
      coeff d (algebraMap ℚ (PowerSeries E) q * Z) = algebraMap ℚ E q * coeff d Z := by
    rw [algebraMap_apply, coeff_C_mul]
  have hrhs : ∑ k ∈ Finset.range (d + 1),
        algebraMap ℚ E (1 / (k.factorial : ℚ)) * coeff d (adIter H Y k) =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        algebraMap ℚ E (1 / (a.factorial : ℚ)) * algebraMap ℚ E (1 / (b.factorial : ℚ)) *
          coeff d (H ^ a * Y * (-H) ^ b) := by
    trans ∑ k ∈ Finset.range (d + 1), ∑ p ∈ Finset.antidiagonal k,
        algebraMap ℚ E (1 / (p.1.factorial : ℚ)) * algebraMap ℚ E (1 / (p.2.factorial : ℚ)) *
          coeff d (H ^ p.1 * Y * (-H) ^ p.2)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hcast, inv_fac_adIter_eq_sum H Y k, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hcast, map_mul]
    · refine sum_range_antidiag_eq (d + 1) _ fun p hp ↦ ?_
      rw [coeff_mul, Finset.sum_eq_zero fun q hq ↦ ?_, mul_zero]
      rw [Finset.mem_antidiagonal] at hq
      by_cases hq2 : q.2 < p.2
      · rw [coeff_pow_eq_zero_of_lt hneg hq2, mul_zero]
      · rw [coeff_mul, Finset.sum_eq_zero fun r hr ↦ by
          rw [Finset.mem_antidiagonal] at hr; rw [coeff_pow_eq_zero_of_lt hH (by omega), zero_mul],
          zero_mul]
  rw [hrhs, coeff_mul]; symm; simp_rw [coeff_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
  rw [sum_comm_three, coeff_expSeries_eq_sum hneg q.2 (K := d + 1) (by omega)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_antidiagonal] at hr
  rw [coeff_expSeries_eq_sum hH r.1 (K := d + 1) (by omega), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, ← show (coeff r.1 (H ^ a) * coeff r.2 Y) *
      (algebraMap ℚ E (1 / (b.factorial : ℚ)) * coeff q.2 ((-H) ^ b)) =
    algebraMap ℚ E (1 / (b.factorial : ℚ)) * (coeff r.1 (H ^ a) * coeff r.2 Y *
      coeff q.2 ((-H) ^ b)) by
    rw [← mul_assoc, ← Algebra.commutes (1 / (b.factorial : ℚ)) _, mul_assoc]]
  simp only [mul_assoc]
end RingExp

/-- A `ℚ`-algebra homomorphism commutes with `expSeries`. -/
theorem map_expSeries {E₁ E₂ : Type*} [Ring E₁] [Algebra ℚ E₁] [Ring E₂] [Algebra ℚ E₂]
    (f : E₁ →ₐ[ℚ] E₂) (H : PowerSeries E₁) :
    PowerSeries.map (f : E₁ →+* E₂) (expSeries H) =
      expSeries (PowerSeries.map (f : E₁ →+* E₂) H) := by
  ext d; simp only [coeff_map, coeff_expSeries, map_sum, map_mul, RingHom.coe_coe,
    AlgHom.commutes, ← map_pow]

/-- Exponential of a finite sum of topologically nilpotent series over a commutative `ℚ`-algebra. -/
theorem expSeries_sum {A ι : Type*} [CommRing A] [Algebra ℚ A] (s : Finset ι)
    (f : ι → PowerSeries A) (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    expSeries (∑ i ∈ s, f i) = ∏ i ∈ s, expSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, expSeries_add_of_commute
      (hf a (Finset.mem_insert_self a s))
      (by rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (Commute.all _ _), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Formal logarithmic series `∑_{n ≥ 1} (1 / n) u^n` for a topologically nilpotent series `u`. -/
def logSeries {A : Type*} [CommRing A] [Algebra ℚ A] (u : PowerSeries A) : PowerSeries A :=
  mk fun d ↦ ∑ n ∈ Finset.Icc 1 d, algebraMap ℚ A (1 / (n : ℚ)) * coeff d (u ^ n)

theorem logSeries_def {A : Type*} [CommRing A] [Algebra ℚ A] (u : PowerSeries A) : logSeries u =
    mk fun d ↦ ∑ n ∈ Finset.Icc 1 d, algebraMap ℚ A (1 / (n : ℚ)) * coeff d (u ^ n) := by rfl

@[simp] theorem coeff_logSeries {A : Type*} [CommRing A] [Algebra ℚ A] (u : PowerSeries A)
    (d : ℕ) : coeff d (logSeries u) =
    ∑ n ∈ Finset.Icc 1 d, algebraMap ℚ A (1 / (n : ℚ)) * coeff d (u ^ n) := coeff_mk d _

@[simp] theorem constantCoeff_logSeries {A : Type*} [CommRing A] [Algebra ℚ A] (u : PowerSeries A) :
    constantCoeff (logSeries u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]; simp

private theorem expSeries_eq_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    {u : PowerSeries A} (hu : constantCoeff u = 0) : expSeries u = (exp A).subst u := by
  have hsub := HasSubst.of_constantCoeff_zero' hu
  ext d; rw [coeff_expSeries, coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1)) _ fun k hk ↦ by
    rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; rw [coeff_pow_eq_zero_of_lt hu (by omega), smul_zero] at hk; exact hk rfl]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_exp, smul_eq_mul]

/-- `exp(-∑_{n ≥ 1} u^n / n) = 1 - u` for any formal power series `u` with zero constant term. -/
theorem expSeries_neg_logSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    {u : PowerSeries A} (hu : constantCoeff u = 0) : expSeries (-logSeries u) = 1 - u := by
  have hnu : constantCoeff (-u) = 0 := by simp [hu]
  have hsub := HasSubst.of_constantCoeff_zero' hnu
  have hlog : (log A).subst (-u) = -logSeries u := by
    ext d; rw [coeff_subst' hsub, map_neg, coeff_logSeries, ← Finset.sum_neg_distrib]
    rw [finsum_eq_sum_of_support_subset (s := Finset.Icc 1 d) _ fun n hn ↦ by
      rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨by by_contra h0; interval_cases n; exact hn (by simp), ?_⟩
      by_contra hgt; rw [coeff_pow_eq_zero_of_lt hnu (by omega), smul_zero] at hn; exact hn rfl]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hpow : (-u) ^ n = C ((-1 : A) ^ n) * u ^ n := by
      rw [show -u = C (-1 : A) * u by rw [map_neg, map_one, neg_one_mul], mul_pow, ← map_pow]
    have hq : ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) * (-1 : ℚ) ^ n = -(1 / (n : ℚ)) := by
      rw [div_mul_eq_mul_div, show (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ n = -1 by
        rw [pow_succ, mul_right_comm, ← mul_pow]; simp, neg_div]
    rw [coeff_log, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hpow, coeff_C_mul, smul_eq_mul,
      ← mul_assoc, show algebraMap ℚ A ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) * (-1 : A) ^ n =
        -algebraMap ℚ A (1 / (n : ℚ)) by simpa using congr_arg (algebraMap ℚ A) hq, neg_mul]
  rw [expSeries_eq_subst_exp (by simp [constantCoeff_logSeries]), ← hlog,
    ← subst_comp_subst_apply HasSubst.log hsub, subst_exp_log A,
    ← coe_substAlgHom hsub (R := A), map_add, map_one, substAlgHom_X, sub_eq_add_neg]

/-- `exp(∑_{n ≥ 1} u^n / n) = ∑_{N ≥ 0} u^N` for any series `u` with zero constant term. -/
theorem expSeries_logSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    {u : PowerSeries A} (hu : constantCoeff u = 0) :
    expSeries (logSeries u) = mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (u ^ N) := by
  set G : PowerSeries A := mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (u ^ N)
  have hmul : (1 - u) * G = 1 := by
    ext d; rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_mul, coeff_one]
    have huG : ∑ p ∈ Finset.antidiagonal d, coeff p.1 u * coeff p.2 G =
        ∑ N ∈ Finset.range d, coeff d (u ^ (N + 1)) := by
      trans ∑ p ∈ Finset.antidiagonal d, ∑ N ∈ Finset.range d, coeff p.1 u * coeff p.2 (u ^ N)
      · refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, coeff_zero_eq_constantCoeff_apply, hu, zero_mul]; simp
        · rw [coeff_mk, Finset.mul_sum]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun N _ hN ↦ ?_
          rw [Finset.mem_range, not_lt] at hN; rw [coeff_pow_eq_zero_of_lt hu (by omega), mul_zero]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun N _ ↦ by rw [pow_succ', coeff_mul]
    rw [huG, Finset.sum_range_succ', pow_zero, coeff_one]; ring
  calc expSeries (logSeries u) = expSeries (logSeries u) * ((1 - u) * G) := by rw [hmul, mul_one]
    _ = (expSeries (logSeries u) * expSeries (-logSeries u)) * G := by
        rw [expSeries_neg_logSeries hu, mul_assoc]
    _ = G := by rw [expSeries_mul_neg (constantCoeff_logSeries u), one_mul]

/-- Ring homomorphism embedding scalar series `PowerSeries R` into the center of `PowerSeries E`. -/
def centralSeries {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E] :
    PowerSeries R →+* PowerSeries E := PowerSeries.map (algebraMap R E)

theorem centralSeries_def {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E] :
    (centralSeries : PowerSeries R →+* PowerSeries E) = PowerSeries.map (algebraMap R E) := by rfl

@[simp] theorem coeff_centralSeries {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]
    (f : PowerSeries R) (d : ℕ) :
    coeff d (centralSeries (E := E) f) = algebraMap R E (coeff d f) := by rfl

@[simp] theorem constantCoeff_centralSeries {R E : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] (f : PowerSeries R) :
    constantCoeff (centralSeries (E := E) f) = algebraMap R E (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_centralSeries]

@[simp] theorem centralSeries_C {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E] (r : R) :
    centralSeries (E := E) (C r) = C (algebraMap R E r) := map_C (algebraMap R E) r

@[simp] theorem centralSeries_X {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E] :
    centralSeries (E := E) (X : PowerSeries R) = X := map_X (algebraMap R E)

/-- Any series in the image of `centralSeries` commutes with every `Φ : PowerSeries E`. -/
theorem commute_centralSeries {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]
    (f : PowerSeries R) (Φ : PowerSeries E) : Commute (centralSeries (E := E) f) Φ := by
  rw [Commute, SemiconjBy]; ext d
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.commutes]

/-- Left/right multiplication interchange `centralSeries f * Φ = Φ * centralSeries f`. -/
theorem centralSeries_mul_comm {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]
    (f : PowerSeries R) (Φ : PowerSeries E) : centralSeries (E := E) f * Φ = Φ * centralSeries f :=
  (commute_centralSeries f Φ).eq

/-- Central series embedding commutes with `expSeries` under compatible `ℚ`-algebra structures.
-/
theorem centralSeries_expSeries {R E : Type*} [CommRing R] [Algebra ℚ R] [Ring E]
    [Algebra R E] [Algebra ℚ E] [IsScalarTower ℚ R E] (f : PowerSeries R) :
    centralSeries (E := E) (expSeries f) = expSeries (centralSeries f) :=
  map_expSeries (IsScalarTower.toAlgHom ℚ R E) f

private def conjUnitAlgHom {E : Type*} [Ring E] [Algebra ℚ E] (u : Eˣ) : E →ₐ[ℚ] E where
  toFun x := (u : E) * x * (↑u⁻¹ : E)
  map_one' := by simp
  map_mul' _ _ := by simp [mul_assoc]
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]
  commutes' q := by rw [← Algebra.commutes q (u : E), mul_assoc, Units.mul_inv, mul_one]

/-- Conjugating `expSeries B` by a constant unit `PowerSeries.C u` pushes inside `expSeries`. -/
theorem conj_unit_expSeries {E : Type*} [Ring E] [Algebra ℚ E] (u : Eˣ) (B : PowerSeries E) :
    C (u : E) * expSeries B * C (↑u⁻¹ : E) = expSeries (C (u : E) * B * C (↑u⁻¹ : E)) := by
  have hmap : ∀ Φ : PowerSeries E, PowerSeries.map (conjUnitAlgHom u : E →+* E) Φ =
      C (u : E) * Φ * C (↑u⁻¹ : E) := fun Φ ↦ by
    ext d; simp [conjUnitAlgHom, coeff_C_mul, coeff_mul_C]
  rw [← hmap, map_expSeries, hmap]

/-- Central Baker-Campbell-Hausdorff identity for conjugating `expSeries B` by a constant unit. -/
theorem conj_unit_expSeries_of_central_add {R E : Type*} [CommRing R] [Algebra ℚ R]
    [Ring E] [Algebra R E] [Algebra ℚ E] [IsScalarTower ℚ R E] (u : Eˣ)
    {B : PowerSeries E} (hB : constantCoeff B = 0) {z : PowerSeries R} (hz : constantCoeff z = 0)
    (hconj : C (u : E) * B * C (↑u⁻¹ : E) = centralSeries z + B) :
    C (u : E) * expSeries B * C (↑u⁻¹ : E) = centralSeries (expSeries z) * expSeries B := by
  rw [conj_unit_expSeries, hconj, expSeries_add_of_commute (by simp [hz]) hB
    (commute_centralSeries z B), centralSeries_expSeries]

end PowerSeriesExp

end FreeFermion
