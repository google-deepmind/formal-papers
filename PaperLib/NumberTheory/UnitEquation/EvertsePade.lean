module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNorm

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Hypergeometric Padé Approximants for `(1 - z)^{1/3}`

Constructs explicit integer hypergeometric Padé approximants `padeP r, padeQ r ∈ ℤ[z]` of degree
at most `r` for `(1 - z)^{1/3}`, proves exact order-`(2r + 1)` Padé vanishing and Wronskian
nonvanishing, and derives sharp archimedean and `p`-adic approximation bounds (for both `p ≠ 3`
and `p = 3`) via finite truncation polynomials without infinite `p`-adic series.

## Main declarations

- `TauCeti.EvertsePade.ratChoose`, `TauCeti.EvertsePade.ratChoose_add`,
  `TauCeti.EvertsePade.exists_int_ratChoose_div_three`,
  `TauCeti.EvertsePade.padicNorm_ratChoose_third_le_one`,
  `TauCeti.EvertsePade.padicNorm_three_ratChoose_third_le`: rational binomial coefficients,
  Chu–Vandermonde, and `3`-adic / `p`-adic integrality
- `TauCeti.EvertsePade.padeP`, `TauCeti.EvertsePade.padeQ`,
  `TauCeti.EvertsePade.abs_coeff_padeP_le`, `TauCeti.EvertsePade.abs_coeff_padeQ_le`: explicit
  integer Padé polynomials of degree `≤ r` with `|coeff| ≤ 72^r`
- `TauCeti.EvertsePade.pade_wronskian_eq_monomial`, `TauCeti.EvertsePade.pade_wronskian_ne_zero`,
  `TauCeti.EvertsePade.exists_eval_linear_ne_zero`: monomial Wronskian and simultaneous
  nonvanishing of consecutive Padé linear forms
- `TauCeti.EvertsePade.pade_approx_archimedean`,
  `TauCeti.EvertsePade.pade_approx_padic_of_ne_three`,
  `TauCeti.EvertsePade.pade_approx_padic_three`: archimedean (`0 ≤ z ≤ 1/2`) and `p`-adic bounds
-/

@[expose] public section

namespace TauCeti.EvertsePade

open Finset Polynomial

private lemma finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R)
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma aeval_map_intCast {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial ℤ) (z : R) :
    Polynomial.aeval z (f.map (Int.castRingHom ℚ)) = Polynomial.aeval z f := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1; exact RingHom.ext_int _ _

private lemma sum_range_eq_min {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : ℕ → M)
    (h : ∀ k, min a b < k → k ≤ a → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (min a b + 1), f k :=
  (Finset.sum_subset_zero_on_sdiff
    (fun _ hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
    (fun k hk ↦ h k (by have := Finset.mem_sdiff.mp hk; simp only [mem_range] at this; omega)
      (by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1; omega))
    (fun _ _ ↦ rfl)).symm

private lemma sum_range_eq_of_zero {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : ℕ → M)
    (ha : ∀ k, b < k → k ≤ a → f k = 0) (hb : ∀ k, a < k → k ≤ b → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (b + 1), f k := by
  rw [sum_range_eq_min (a := a) (b := b) f fun k h1 h2 ↦ ha k (by omega) h2,
    sum_range_eq_min (a := b) (b := a) f fun k h1 h2 ↦ hb k (by omega) h2, min_comm]

private lemma padicNorm_pow {p : ℕ} [Fact p.Prime] (q : ℚ) :
    ∀ n : ℕ, padicNorm p (q ^ n) = padicNorm p q ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, padicNorm.mul, padicNorm_pow q n]

private lemma padicNorm_prod_le_one {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, padicNorm p (f i) ≤ 1) : padicNorm p (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, padicNorm.mul]
      exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma padicNorm_le_inv_of_lt_one {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : padicNorm p q < 1) : padicNorm p q ≤ (p : ℚ)⁻¹ := by
  by_cases h0 : q = 0
  · subst h0; simp only [padicNorm.zero]; positivity
  · obtain ⟨v, hv⟩ := padicNorm.values_discrete (p := p) h0
    rw [hv] at hq ⊢
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
    have hv_pos : (0 : ℤ) < v := by
      by_contra hle; push Not at hle; linarith [one_le_zpow₀ hp1.le (by omega : 0 ≤ -v)]
    exact (zpow_le_zpow_right₀ hp1.le (by omega : -v ≤ -1)).trans_eq (by simp)

private lemma padicNorm_eq_one_of_sub_one_lt {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : padicNorm p (x - 1) < 1) : padicNorm p x = 1 := by
  rw [show x = (x - 1) + 1 by ring,
    padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact ne_of_lt hx),
    padicNorm.one, max_eq_right hx.le]

/-! ### Rational binomial coefficients and Chu–Vandermonde -/

/-- Rational binomial coefficient `α (α - 1) ⋯ (α - n + 1) / n!`. -/
def ratChoose (α : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratChoose α n * (α - n) / (n + 1)

@[simp] lemma ratChoose_zero (α : ℚ) : ratChoose α 0 = 1 := rfl

/-- Successor recurrence `ratChoose α (n + 1) = ratChoose α n * (α - n) / (n + 1)`. -/
lemma ratChoose_succ (α : ℚ) (n : ℕ) :
    ratChoose α (n + 1) = ratChoose α n * (α - n) / (n + 1) := rfl

private noncomputable def polyChoose : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => Polynomial.C ((n + 1 : ℚ)⁻¹) * (polyChoose n * (Polynomial.X - Polynomial.C (n : ℚ)))

private lemma polyChoose_eval (α : ℚ) : ∀ n : ℕ, (polyChoose n).eval α = ratChoose α n
  | 0 => by simp [polyChoose]
  | n + 1 => by
      simp only [polyChoose, ratChoose_succ, eval_mul, eval_C, eval_sub, eval_X,
        polyChoose_eval α n]; ring

private lemma natDegree_polyChoose_le : ∀ n : ℕ, (polyChoose n).natDegree ≤ n
  | 0 => by simp [polyChoose]
  | n + 1 => (natDegree_C_mul_le _ _).trans <| natDegree_mul_le.trans <|
      Nat.add_le_add (natDegree_polyChoose_le n) ((natDegree_sub_le _ _).trans (by simp))

/-- On natural numbers, `ratChoose` agrees with `Nat.choose`. -/
lemma ratChoose_natCast (m : ℕ) : ∀ n : ℕ, ratChoose (m : ℚ) n = (Nat.choose m n : ℚ)
  | 0 => by simp
  | n + 1 => by
      rw [ratChoose_succ, ratChoose_natCast m n, div_eq_iff (by positivity : (n + 1 : ℚ) ≠ 0)]
      by_cases hmn : m < n
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hmn), Nat.choose_eq_zero_of_lt hmn]
      · push Not at hmn
        have hq : (Nat.choose m (n + 1) * (n + 1) : ℚ) = (Nat.choose m n * (m - n) : ℚ) := by
          exact_mod_cast (by linarith [Nat.choose_succ_right_eq m n] :
            Nat.choose m (n + 1) * (n + 1) = Nat.choose m n * (m - n))
        simpa [Nat.cast_mul, Nat.cast_sub hmn, eq_comm] using hq

/-- Chu–Vandermonde identity for rational binomial coefficients. -/
theorem ratChoose_add (α β : ℚ) : ∀ n : ℕ,
    ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) = ratChoose (α + β) n
  | 0 => by simp
  | n + 1 => by
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      rw [ratChoose_succ, div_mul_cancel₀ _ hne, ← ratChoose_add α β n, Finset.sum_mul]
      have hsplit :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (n + 1 : ℚ) =
            ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (k : ℚ) +
            ∑ k ∈ range (n + 2),
              ratChoose α k * ratChoose β (n + 1 - k) * ((n + 1 - k : ℕ) : ℚ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; push_cast; ring
      have h1 :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (k : ℚ) =
            ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) * (α - k) := by
        rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ratChoose_succ, Nat.succ_sub_succ_eq_sub]
        have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hk1]
      have h2 :
          ∑ k ∈ range (n + 2),
              ratChoose α k * ratChoose β (n + 1 - k) * ((n + 1 - k : ℕ) : ℚ) =
            ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) * (β - (n - k : ℕ)) := by
        rw [Finset.sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show n + 1 - k = (n - k) + 1 by omega, ratChoose_succ,
          show (((n - k) + 1 : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 by push_cast; ring]
        have hne' : ((n - k : ℕ) + 1 : ℚ) ≠ 0 := by positivity
        field_simp [hne']
      rw [hsplit, h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring

/-- For any `α ∈ [-1, 1]`, `|ratChoose α n| ≤ 1`. -/
lemma abs_ratChoose_le_one {α : ℚ} (h1 : -1 ≤ α) (h2 : α ≤ 1) : ∀ n : ℕ, |ratChoose α n| ≤ 1
  | 0 => by simp
  | n + 1 => by
      rw [ratChoose_succ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (n : ℚ) + 1),
        div_le_one (by positivity)]
      exact (mul_le_mul (abs_ratChoose_le_one h1 h2 n) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- For all `n ≥ 1`, `|ratChoose (1 / 3) n| ≤ 1 / 3`. -/
lemma abs_ratChoose_third_le_third : ∀ {n : ℕ}, 1 ≤ n → |ratChoose (1 / 3 : ℚ) n| ≤ 1 / 3
  | 0, hn => by omega
  | 1, _ => by norm_num [ratChoose]
  | n + 2, _ => by
      rw [ratChoose_succ, abs_div, abs_mul,
        abs_of_pos (by positivity : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) + 1), div_le_iff₀ (by positivity)]
      exact mul_le_mul (abs_ratChoose_third_le_third (n := n + 1) (by omega))
        (by rw [abs_le]; push_cast; constructor <;> linarith) (abs_nonneg _) (by norm_num)

/-- For `α ∈ [-1, 1]` and any `r, k : ℕ`, `|ratChoose (r + α) k| ≤ 2 ^ r`. -/
lemma abs_ratChoose_add_le (r k : ℕ) {α : ℚ} (h1 : -1 ≤ α) (h2 : α ≤ 1) :
    |ratChoose ((r : ℚ) + α) k| ≤ (2 : ℚ) ^ r := by
  rw [← ratChoose_add (r : ℚ) α k]
  calc |∑ j ∈ range (k + 1), ratChoose (r : ℚ) j * ratChoose α (k - j)|
      ≤ ∑ j ∈ range (k + 1), (Nat.choose r j : ℚ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, ratChoose_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (abs_ratChoose_le_one h1 h2 _)
            (Nat.cast_nonneg _)).trans_eq (mul_one _)
    _ ≤ ∑ j ∈ range (r + 1), (Nat.choose r j : ℚ) := by
        by_cases hkr : k ≤ r
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun _ _ _ ↦ Nat.cast_nonneg _)
        · exact le_of_eq <| sum_range_eq_of_zero _
            (fun j hj _ ↦ by simp [Nat.choose_eq_zero_of_lt hj]) (fun _ h1 h2 ↦ by omega)
    _ = (2 : ℚ) ^ r := by exact_mod_cast Nat.sum_range_choose r

/-! ### `3`-adic and `p`-adic integrality of `ratChoose (a / 3)` -/

private lemma ratChoose_div_three_eq (a : ℤ) :
    ∀ k : ℕ, ratChoose ((a : ℚ) / 3) k =
      (∏ j ∈ range k, ((a : ℚ) - 3 * (j : ℚ))) / ((3 : ℚ) ^ k * (k.factorial : ℚ))
  | 0 => by simp
  | k + 1 => by
      rw [ratChoose_succ, ratChoose_div_three_eq a k, Finset.prod_range_succ, Nat.factorial_succ]
      have h1 : (3 : ℚ) ^ k ≠ 0 := by positivity
      have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
      have h3 : (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast; rw [pow_succ]; field_simp [h1, h2, h3]

private lemma prod_sub_dvd_of_dvd {ι : Type*} (s : Finset ι) (m : ℤ) (f g : ι → ℤ)
    (h : ∀ i ∈ s, m ∣ f i - g i) : m ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        show f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
          (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _)
        (dvd_mul_of_dvd_right (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) _)

private lemma prod_range_sub_eq_descFactorial (b : ℕ) :
    ∀ k ≤ b, ∏ j ∈ range k, ((b : ℤ) - (j : ℤ)) = (b.descFactorial k : ℤ)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Finset.prod_range_succ, Nat.descFactorial_succ,
        prod_range_sub_eq_descFactorial b k (by omega), Nat.cast_mul, Nat.cast_sub (by omega),
        mul_comm]

/-- For every integer `a` and `k : ℕ`, `9^k * ratChoose (a / 3) k` is an integer. -/
theorem exists_int_ratChoose_div_three (a : ℤ) (k : ℕ) :
    ∃ z : ℤ, (9 : ℚ) ^ k * ratChoose ((a : ℚ) / 3) k = (z : ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set e : ℕ := multiplicity 3 k.factorial
  set m : ℕ := k.factorial / 3 ^ e
  have hfac : 3 ^ e * m = k.factorial := Nat.mul_div_cancel' (pow_multiplicity_dvd 3 _)
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 ↦ Nat.factorial_ne_zero k (by rw [← hfac, hm0, mul_zero])
  have hnot3 : ¬ 3 ∣ m := fun ⟨m', hm'⟩ ↦ by
    have hfin : FiniteMultiplicity 3 k.factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos k⟩
    have := (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfin).mp
      ⟨m', by rw [← hfac, hm', pow_succ]; ring⟩
    omega
  have hbez := Nat.gcd_eq_gcd_ab 3 m
  rw [((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot3).gcd_eq_one] at hbez
  set u : ℤ := Nat.gcdA 3 m
  set r₀ : ℤ := (a * u) % (m : ℤ)
  set b : ℕ := r₀.toNat + k * m
  have hb_ge : k ≤ b :=
    (mul_one k).symm.le.trans <| (Nat.mul_le_mul_left k hm_pos).trans (Nat.le_add_left _ _)
  have hm_dvd_a : (m : ℤ) ∣ a - 3 * (b : ℤ) := by
    have hr₀ : (r₀.toNat : ℤ) = r₀ := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    have hdiv := Int.mul_ediv_add_emod (a * u) (m : ℤ)
    have h1 : a = 3 * (a * u) + (m : ℤ) * (a * Nat.gcdB 3 m) := by
      have hbez' : (1 : ℤ) = 3 * u + (m : ℤ) * Nat.gcdB 3 m := by simpa [u] using hbez
      calc a = a * (3 * u + (m : ℤ) * Nat.gcdB 3 m) := by rw [← hbez', mul_one]
        _ = 3 * (a * u) + (m : ℤ) * (a * Nat.gcdB 3 m) := by ring
    exact ⟨a * Nat.gcdB 3 m + 3 * (a * u / (m : ℤ)) - 3 * (k : ℤ), by
      have : (b : ℤ) = r₀ + (k : ℤ) * (m : ℤ) := by simp [b, hr₀]
      rw [this]; linarith⟩
  have hm_dvd_prod : (m : ℤ) ∣ ∏ j ∈ range k, (a - 3 * (j : ℤ)) := by
    have hdiff := prod_sub_dvd_of_dvd (range k) (m : ℤ) (fun j ↦ a - 3 * (j : ℤ))
      (fun j ↦ 3 * ((b : ℤ) - (j : ℤ))) fun j _ ↦ by
        simpa [show a - 3 * (j : ℤ) - 3 * ((b : ℤ) - (j : ℤ)) = a - 3 * (b : ℤ) by ring]
          using hm_dvd_a
    have hprod_b : (m : ℤ) ∣ ∏ j ∈ range k, (3 * ((b : ℤ) - (j : ℤ))) := by
      rw [Finset.prod_mul_distrib, prod_range_sub_eq_descFactorial b k hb_ge,
        Nat.descFactorial_eq_factorial_mul_choose, ← hfac]
      exact ⟨(∏ _j ∈ range k, (3 : ℤ)) * ((3 ^ e : ℕ) : ℤ) * (b.choose k : ℤ), by push_cast; ring⟩
    simpa using dvd_add hdiff hprod_b
  have he_le : 2 * e ≤ k := by
    by_cases hk : k = 0
    · subst hk; simp [e]
    · exact le_of_lt (sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 hk)
  obtain ⟨q, hq⟩ := hm_dvd_prod
  refine ⟨(3 : ℤ) ^ (k - e) * q, ?_⟩
  rw [ratChoose_div_three_eq a k,
    show (∏ j ∈ range k, ((a : ℚ) - 3 * (j : ℚ))) = ((∏ j ∈ range k, (a - 3 * (j : ℤ)) : ℤ) : ℚ)
      by push_cast; rfl,
    hq, ← hfac, show (9 : ℚ) ^ k = (3 : ℚ) ^ k * (3 : ℚ) ^ k by rw [← mul_pow]; norm_num,
    show (3 : ℚ) ^ k = (3 : ℚ) ^ e * (3 : ℚ) ^ (k - e) by
      rw [← pow_add, show e + (k - e) = k by omega]]
  have h1 : (3 : ℚ) ^ e ≠ 0 := by positivity
  have h2 : (3 : ℚ) ^ (k - e) ≠ 0 := by positivity
  have h3 : (m : ℚ) ≠ 0 := by positivity
  push_cast; field_simp [h1, h2, h3]

/-- For every `n : ℕ`, `9^n * ratChoose (1 / 3) n` is an integer. -/
theorem exists_int_ratChoose_third (n : ℕ) :
    ∃ z : ℤ, (9 : ℚ) ^ n * ratChoose (1 / 3 : ℚ) n = (z : ℚ) := by
  simpa using exists_int_ratChoose_div_three 1 n

/-- For `k ≤ r`, `9^r * ratChoose (r + 1 / 3) k` is an integer. -/
theorem exists_int_ratChoose_add_third (r k : ℕ) (hk : k ≤ r) :
    ∃ z : ℤ, (9 : ℚ) ^ r * ratChoose ((r : ℚ) + 1 / 3) k = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_ratChoose_div_three (3 * (r : ℤ) + 1) k
  refine ⟨(9 : ℤ) ^ (r - k) * z, ?_⟩
  rw [show (r : ℚ) + 1 / 3 = (((3 * (r : ℤ) + 1 : ℤ) : ℚ) / 3) by push_cast; ring,
    show (9 : ℚ) ^ r = (9 : ℚ) ^ (r - k) * (9 : ℚ) ^ k by rw [← pow_add, Nat.sub_add_cancel hk],
    mul_assoc, hz]; push_cast; ring

/-- For `k ≤ r`, `9^r * ratChoose (r - 1 / 3) k` is an integer. -/
theorem exists_int_ratChoose_sub_third (r k : ℕ) (hk : k ≤ r) :
    ∃ z : ℤ, (9 : ℚ) ^ r * ratChoose ((r : ℚ) - 1 / 3) k = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_ratChoose_div_three (3 * (r : ℤ) - 1) k
  refine ⟨(9 : ℤ) ^ (r - k) * z, ?_⟩
  rw [show (r : ℚ) - 1 / 3 = (((3 * (r : ℤ) - 1 : ℤ) : ℚ) / 3) by push_cast; ring,
    show (9 : ℚ) ^ r = (9 : ℚ) ^ (r - k) * (9 : ℚ) ^ k by rw [← pow_add, Nat.sub_add_cancel hk],
    mul_assoc, hz]; push_cast; ring

/-- For every prime `p ≠ 3`, `ratChoose (1 / 3) k` is `p`-adically integral. -/
theorem padicNorm_ratChoose_third_le_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (k : ℕ) :
    padicNorm p (ratChoose (1 / 3 : ℚ) k) ≤ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : padicNorm p (3 : ℚ) = 1 := by
    simpa using padicNorm.padicNorm_of_prime_of_ne (p := p) (q := 3) hp
  have h9 : padicNorm p (9 : ℚ) = 1 := by
    rw [show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num, padicNorm_pow, h3, one_pow]
  obtain ⟨z, hz⟩ := exists_int_ratChoose_third k
  have hnorm := congrArg (padicNorm p) hz
  rw [padicNorm.mul, padicNorm_pow, h9, one_pow, one_mul] at hnorm
  rw [hnorm]; exact padicNorm.of_int z

/-- Sharp `3`-adic bound: `padicNorm 3 (ratChoose (1 / 3) k) ≤ 3 ^ (3 * k / 2)`. -/
theorem padicNorm_three_ratChoose_third_le (k : ℕ) :
    padicNorm 3 (ratChoose (1 / 3 : ℚ) k) ≤ (3 : ℚ) ^ (3 * k / 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (1 / 3 : ℚ) = ((1 : ℤ) : ℚ) / 3 by norm_num, ratChoose_div_three_eq 1 k,
    padicNorm.div, padicNorm.mul, padicNorm_pow]
  have hnum : padicNorm 3 (∏ j ∈ range k, (((1 : ℤ) : ℚ) - 3 * (j : ℚ))) ≤ 1 :=
    padicNorm_prod_le_one _ _ fun j _ ↦ by
      rw [show (((1 : ℤ) : ℚ) - 3 * (j : ℚ)) = ((1 - 3 * (j : ℤ) : ℤ) : ℚ) by push_cast; ring]
      exact padicNorm.of_int _
  have h3 : padicNorm 3 (3 : ℚ) = (3 : ℚ)⁻¹ := by
    simpa using padicNorm.padicNorm_p_of_prime (p := 3)
  have hfac : padicNorm 3 (k.factorial : ℚ) = (3 : ℚ) ^ (-(multiplicity 3 k.factorial : ℤ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k),
      padicValRat.of_nat]; norm_cast
  have hmult : 2 * multiplicity 3 k.factorial ≤ k := by
    by_cases hk : k = 0
    · subst hk; simp
    · exact le_of_lt (sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 hk)
  rw [h3, hfac]
  calc _ ≤ 1 / ((3 : ℚ)⁻¹ ^ k * (3 : ℚ) ^ (-(multiplicity 3 k.factorial : ℤ))) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (3 : ℚ) ^ (k + multiplicity 3 k.factorial) := by
        rw [inv_pow, one_div, mul_inv, inv_inv, zpow_neg, inv_inv, zpow_natCast, pow_add]
    _ ≤ (3 : ℚ) ^ (3 * k / 2) := pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### Core Padé binomial identity -/

private noncomputable def binomSeries (α : ℚ) : PowerSeries ℚ := PowerSeries.mk (ratChoose α)

private lemma binomSeries_mul (α β : ℚ) :
    binomSeries α * binomSeries β = binomSeries (α + β) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries α) * PowerSeries.coeff j (binomSeries β))]
  simpa [binomSeries] using ratChoose_add α β n

private lemma coeff_one_add_X_pow {R : Type*} [CommSemiring R] (r m : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ m).coeff r = (Nat.choose m r : R) := by
  rw [add_comm, add_pow, finset_sum_coeff]
  simp_rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ _),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (m + 1)) r]
  by_cases hrm : r ≤ m
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)]
  · simp [show r ∉ range (m + 1) from fun hc ↦ hrm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
      Nat.choose_eq_zero_of_lt (by omega : m < r)]

private lemma pade_two_way_poly (r a b : ℕ) (hab : a + b = 2 * r) :
    (1 + Polynomial.X) ^ a *
      ∑ k ∈ range (r + 1),
        Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) * Polynomial.X ^ k =
    (1 + Polynomial.X) ^ r *
      ∑ m ∈ range (r + 1),
        Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
          Polynomial.X ^ m := by
  let Z : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let F : Polynomial (Polynomial ℚ) :=
    (1 + Polynomial.X) ^ a * (1 + Z) ^ a * (1 + Polynomial.X + Z) ^ b
  have hway1 : F.coeff r =
      (1 + Polynomial.X) ^ a * ∑ k ∈ range (r + 1),
        C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) * X ^ k := by
    have hF1 : F = (1 + Z) ^ a * ∑ k ∈ range (b + 1),
        Polynomial.C (Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k) *
          (1 + Polynomial.X) ^ (2 * r - k) := by
      have h1 : (1 + Polynomial.X + Z) ^ b = ∑ k ∈ range (b + 1),
          Z ^ k * (1 + Polynomial.X) ^ (b - k) * (Nat.choose b k : Polynomial (Polynomial ℚ)) := by
        simpa [add_comm] using add_pow Z (1 + Polynomial.X) b
      rw [show F = (1 + Z) ^ a * ((1 + Polynomial.X) ^ a * (1 + Polynomial.X + Z) ^ b) by
        simp only [F]; ring, h1, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show Z ^ k = Polynomial.C (Polynomial.X ^ k) by simp [Z],
        show (Nat.choose b k : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (Nat.choose b k : ℚ)) by simp,
        ← show a + (b - k) = 2 * r - k by omega, pow_add, Polynomial.C_mul]; ring
    rw [hF1, show (1 + Z) ^ a = Polynomial.C ((1 + Polynomial.X) ^ a) by simp [Z],
      Polynomial.coeff_C_mul, finset_sum_coeff]
    congr 1; simp_rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow]
    have hteq (k : ℕ) : Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k *
        (Nat.choose (2 * r - k) r : Polynomial ℚ) =
        Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) *
          Polynomial.X ^ k := by rw [← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
    simp_rw [hteq]
    exact sum_range_eq_of_zero _
      (fun k hk _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : 2 * r - k < r)])
      (fun k hk _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : b < k)])
  have hway2 : F.coeff r =
      (1 + Polynomial.X) ^ r * ∑ m ∈ range (r + 1),
        C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) * X ^ m := by
    have hF2 : F = ∑ m ∈ range (a + 1),
        Polynomial.C (Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m) *
          (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (2 * r - m)) := by
      rw [show F = (Polynomial.X * Z + (1 + Polynomial.X + Z)) ^ a * (1 + Polynomial.X + Z) ^ b by
          simp only [F]; rw [← mul_pow]; congr 2; ring, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show (Polynomial.X * Z) ^ m = Polynomial.C (Polynomial.X ^ m) * Polynomial.X ^ m by
          rw [mul_pow]; simp [Z, mul_comm],
        show (Nat.choose a m : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (Nat.choose a m : ℚ)) by simp,
        show 1 + Polynomial.X + Z = Polynomial.X + (1 + Z) by ring,
        ← show a - m + b = 2 * r - m by omega, pow_add, Polynomial.C_mul]; ring
    have hshift (m : ℕ) (hm : m ≤ r) :
        ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ m *
          (Polynomial.X + (1 + Z)) ^ (2 * r - m)).coeff r =
          Polynomial.C (Nat.choose (2 * r - m) r : ℚ) * (1 + Polynomial.X) ^ r := by
      rw [Polynomial.coeff_X_pow_mul']; simp only [hm, ↓reduceIte]
      rw [add_pow, finset_sum_coeff]
      have hterm (k : ℕ) : ((Polynomial.X : Polynomial (Polynomial ℚ)) ^ k *
          (1 + Z) ^ (2 * r - m - k) * (Nat.choose (2 * r - m) k : Polynomial (Polynomial ℚ))).coeff
            (r - m) = if r - m = k then (1 + Polynomial.X) ^ (2 * r - m - k) *
              Polynomial.C (Nat.choose (2 * r - m) k : ℚ) else 0 := by
        rw [show (1 + Z) ^ (2 * r - m - k) =
            Polynomial.C ((1 + Polynomial.X) ^ (2 * r - m - k)) by simp [Z],
          show (Nat.choose (2 * r - m) k : Polynomial (Polynomial ℚ)) =
            Polynomial.C (Polynomial.C (Nat.choose (2 * r - m) k : ℚ)) by simp,
          mul_assoc, ← Polynomial.C_mul, mul_comm, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm]; rw [Finset.sum_ite_eq (range (2 * r - m + 1)) (r - m)]
      have hmem : r - m ∈ range (2 * r - m + 1) := Finset.mem_range.mpr (by omega)
      have hsub : 2 * r - m - (r - m) = r := by omega
      have hch : Nat.choose (2 * r - m) (r - m) = Nat.choose (2 * r - m) r := by
        rw [← Nat.choose_symm (by omega : r - m ≤ 2 * r - m), hsub]
      simp only [hmem, ↓reduceIte, hsub, hch]; ring
    rw [hF2, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul]; rw [Finset.mul_sum]
    rw [sum_range_eq_min (a := a) (b := r) _ fun m hm _ ↦ by
        rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ m ≤ r by omega],
      sum_range_eq_min (a := r) (b := a) _ fun m hm _ ↦ by
        simp [Nat.choose_eq_zero_of_lt (by omega : a < m)], min_comm r a]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hshift m (by have := Finset.mem_range.mp hm; omega), Polynomial.C_mul]; ring
  exact hway1.symm.trans hway2

private lemma pade_binom_identity_nat (r n a : ℕ) (ha : a ≤ 2 * r) :
    ∑ k ∈ range (r + 1),
      (if k ≤ n then
        ratChoose ((a : ℚ) - (r : ℚ)) (n - k) * ratChoose ((2 * r - a : ℕ) : ℚ) k *
          (Nat.choose (2 * r - k) r : ℚ)
       else 0) =
    if n ≤ r then ratChoose (a : ℚ) n * (Nat.choose (2 * r - n) r : ℚ) else 0 := by
  set b : ℕ := 2 * r - a
  let P (c : ℕ) : Polynomial ℚ := ∑ j ∈ range (r + 1),
    Polynomial.C ((Nat.choose c j : ℚ) * (Nat.choose (2 * r - j) r : ℚ)) * Polynomial.X ^ j
  have hpow (m : ℕ) : (((1 + Polynomial.X : Polynomial ℚ) ^ m : Polynomial ℚ) : PowerSeries ℚ) =
      binomSeries (m : ℚ) := by
    ext k; rw [Polynomial.coeff_coe, coeff_one_add_X_pow, binomSeries, PowerSeries.coeff_mk,
      ratChoose_natCast]
  have heq_ps : binomSeries ((a : ℚ) - r) * (P b : PowerSeries ℚ) = (P a : PowerSeries ℚ) := by
    have hlift := congrArg (fun p : Polynomial ℚ ↦ binomSeries (-(r : ℚ)) * (p : PowerSeries ℚ))
      (pade_two_way_poly r a b (Nat.add_sub_cancel' ha))
    simp only [Polynomial.coe_mul, ← mul_assoc] at hlift
    rw [hpow a, hpow r, binomSeries_mul, binomSeries_mul,
      show -(r : ℚ) + (a : ℚ) = (a : ℚ) - (r : ℚ) by ring,
      show -(r : ℚ) + (r : ℚ) = 0 by ring,
      show binomSeries 0 = 1 by simpa using (hpow 0).symm, one_mul] at hlift
    exact hlift
  have hsc (c m : ℕ) : PowerSeries.coeff m (P c : PowerSeries ℚ) =
      if m ≤ r then ratChoose (c : ℚ) m * (Nat.choose (2 * r - m) r : ℚ) else 0 := by
    rw [Polynomial.coeff_coe, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (r + 1)) m]
    by_cases hmr : m ≤ r
    · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hmr), hmr, ratChoose_natCast]
    · simp [show m ∉ range (r + 1) from fun hc ↦ hmr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
        hmr]
  have hcoeff := congrArg (PowerSeries.coeff n) heq_ps
  rw [PowerSeries.coeff_mul, hsc a n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries ((a : ℚ) - (r : ℚ))) *
      PowerSeries.coeff j (P b : PowerSeries ℚ)), ← Finset.sum_range_reflect] at hcoeff
  rw [← hcoeff]
  have hrefl : ∑ j ∈ range (n + 1),
      PowerSeries.coeff (n + 1 - 1 - j) (binomSeries ((a : ℚ) - (r : ℚ))) *
        PowerSeries.coeff (n - (n + 1 - 1 - j)) (P b : PowerSeries ℚ) =
      ∑ k ∈ range (n + 1), ratChoose ((a : ℚ) - (r : ℚ)) (n - k) *
        (if k ≤ r then ratChoose (b : ℚ) k * (Nat.choose (2 * r - k) r : ℚ) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn, binomSeries,
        PowerSeries.coeff_mk, hsc b j]
  rw [hrefl, sum_range_eq_min (a := r) (b := n) _ fun k hk _ ↦ by simp [show ¬ k ≤ n by omega],
    sum_range_eq_min (a := n) (b := r) _ fun k hk _ ↦ by simp [show ¬ k ≤ r by omega], min_comm n r]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  simp only [hkr, hkn, ↓reduceIte]; ring

/-- Core Padé binomial identity for all `α ∈ ℚ`, `r : ℕ`, and `n ≤ 2 * r`. -/
theorem pade_binom_identity (α : ℚ) (r n : ℕ) (hn : n ≤ 2 * r) :
    ∑ k ∈ range (r + 1),
      (if k ≤ n then
        ratChoose α (n - k) * ratChoose ((r : ℚ) - α) k * (Nat.choose (2 * r - k) r : ℚ)
       else 0) =
    if n ≤ r then ratChoose ((r : ℚ) + α) n * (Nat.choose (2 * r - n) r : ℚ) else 0 := by
  let lhsP : Polynomial ℚ :=
    ∑ k ∈ range (r + 1), if k ≤ n then polyChoose (n - k) *
      (polyChoose k).comp (Polynomial.C (r : ℚ) - Polynomial.X) *
      Polynomial.C (Nat.choose (2 * r - k) r : ℚ) else 0
  let rhsP : Polynomial ℚ :=
    if n ≤ r then (polyChoose n).comp (Polynomial.C (r : ℚ) + Polynomial.X) *
      Polynomial.C (Nat.choose (2 * r - n) r : ℚ) else 0
  let D : Polynomial ℚ := lhsP - rhsP
  have heval (x : ℚ) : D.eval x =
      (∑ k ∈ range (r + 1), (if k ≤ n then
          ratChoose x (n - k) * ratChoose ((r : ℚ) - x) k * (Nat.choose (2 * r - k) r : ℚ)
         else 0)) -
      (if n ≤ r then ratChoose ((r : ℚ) + x) n * (Nat.choose (2 * r - n) r : ℚ) else 0) := by
    simp only [D, lhsP, rhsP, eval_sub, eval_finset_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [polyChoose_eval]
    · split_ifs <;> simp [polyChoose_eval]
  have hdeg_comp (m : ℕ) (q : Polynomial ℚ) (hq : q.natDegree ≤ 1) :
      ((polyChoose m).comp q).natDegree ≤ m :=
    natDegree_comp_le.trans <| (Nat.mul_le_mul (natDegree_polyChoose_le m) hq).trans_eq (mul_one m)
  have hdeg_D : D.natDegree ≤ 2 * r := by
    refine ((natDegree_sub_le _ _).trans (max_le ?_ ?_)).trans hn
    · refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
      dsimp only [Function.comp_apply]; split_ifs with hkn
      · have h1 := hdeg_comp k (Polynomial.C (r : ℚ) - Polynomial.X)
          ((natDegree_sub_le _ _).trans (by simp))
        have h2 := natDegree_polyChoose_le (n - k)
        exact (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans (by omega))
      · simp
    · dsimp only [rhsP]; split_ifs
      · exact (natDegree_mul_C_le _ _).trans
          (hdeg_comp n (C (r : ℚ) + X) ((natDegree_add_le _ _).trans (by simp)))
      · simp
  have hD_zero : D = 0 := by
    by_contra hne
    let pts : Finset ℚ := (range (2 * r + 1)).image (fun a : ℕ ↦ (a : ℚ) - (r : ℚ))
    have hcard : pts.card = 2 * r + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
        exact_mod_cast (by linarith : (a : ℚ) = (b : ℚ)))]; exact Finset.card_range _
    have hsub : pts.val ⊆ D.roots := fun x hx ↦ by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      have ha' : a ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [heval, show (r : ℚ) - ((a : ℚ) - (r : ℚ)) = ((2 * r - a : ℕ) : ℚ) by
          rw [Nat.cast_sub ha']; push_cast; ring,
        show (r : ℚ) + ((a : ℚ) - (r : ℚ)) = (a : ℚ) by ring]
      exact sub_eq_zero.mpr (pade_binom_identity_nat r n a ha')
    have hle : pts.card ≤ D.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hbound := Polynomial.card_roots' D
    omega
  have h0 := congrArg (Polynomial.eval α) hD_zero
  rw [heval, eval_zero, sub_eq_zero] at h0; exact h0

/-! ### Explicit integer Padé polynomials `padeP r, padeQ r ∈ ℤ[X]` -/

private noncomputable def padeCoeff (s : ℤ) (r k : ℕ) : ℤ :=
  if k ≤ r then
    (-1 : ℤ) ^ k * ((9 : ℤ) ^ (r - k) * (exists_int_ratChoose_div_three (3 * r + s) k).choose) *
      (Nat.choose (2 * r - k) r : ℤ)
  else 0

private noncomputable def padePoly (s : ℤ) (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (r + 1), Polynomial.C (padeCoeff s r k) * Polynomial.X ^ k

private lemma padeCoeff_cast (s : ℤ) (r k : ℕ) (hk : k ≤ r) :
    (padeCoeff s r k : ℚ) =
      (-1 : ℚ) ^ k * ((9 : ℚ) ^ r * ratChoose ((r : ℚ) + (s : ℚ) / 3) k) *
        (Nat.choose (2 * r - k) r : ℚ) := by
  simp only [padeCoeff, hk, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_ofNat]
  rw [← (exists_int_ratChoose_div_three (3 * r + s) k).choose_spec,
    show (((3 * (r : ℤ) + s : ℤ) : ℚ) / 3) = (r : ℚ) + (s : ℚ) / 3 by push_cast; ring,
    show (9 : ℚ) ^ (r - k) * ((9 : ℚ) ^ k * ratChoose ((r : ℚ) + (s : ℚ) / 3) k) =
      (9 : ℚ) ^ r * ratChoose ((r : ℚ) + (s : ℚ) / 3) k by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]]

private lemma coeff_padePoly (s : ℤ) (r k : ℕ) : (padePoly s r).coeff k = padeCoeff s r k := by
  rw [padePoly, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (r + 1)) k]
  by_cases hk : k ≤ r
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  · simp [show k ∉ range (r + 1) from fun hc ↦ hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
      padeCoeff, hk]

private lemma natDegree_padePoly_le (s : ℤ) (r : ℕ) : (padePoly s r).natDegree ≤ r :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_padePoly, padeCoeff]; simp [show ¬ k ≤ r by omega]

private lemma padePoly_zero (s : ℤ) : padePoly s 0 = 1 := by
  ext k; rw [coeff_padePoly, Polynomial.coeff_one]; cases k with
  | zero => exact Int.cast_injective (α := ℚ) (by simpa using padeCoeff_cast s 0 0 le_rfl)
  | succ k => simp [padeCoeff]

private lemma abs_coeff_padePoly_le {s : ℤ} (hs1 : -1 ≤ (s : ℚ) / 3) (hs2 : (s : ℚ) / 3 ≤ 1)
    (r k : ℕ) : |((padePoly s r).coeff k : ℝ)| ≤ (72 : ℝ) ^ r := by
  rw [coeff_padePoly]; by_cases hk : k ≤ r
  · have hq : |(padeCoeff s r k : ℚ)| ≤ (72 : ℚ) ^ r := by
      rw [padeCoeff_cast s r k hk, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (9 : ℚ) ^ r), Nat.abs_cast]
      have hch : (Nat.choose (2 * r - k) r : ℚ) ≤ (4 : ℚ) ^ r := by
        have h1 : Nat.choose (2 * r - k) r ≤ 2 ^ (2 * r - k) := by
          rw [← Nat.sum_range_choose (2 * r - k)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 * r - k ≤ 2 * r)
        exact_mod_cast h1.trans (h2.trans_eq
          (show (2 : ℕ) ^ (2 * r) = 4 ^ r by rw [pow_mul]; norm_num))
      calc (9 : ℚ) ^ r * |ratChoose ((r : ℚ) + (s : ℚ) / 3) k| * (Nat.choose (2 * r - k) r : ℚ)
          ≤ (9 : ℚ) ^ r * (2 : ℚ) ^ r * (4 : ℚ) ^ r := by
            gcongr; exact abs_ratChoose_add_le r k hs1 hs2
        _ = (72 : ℚ) ^ r := by rw [← mul_pow, ← mul_pow]; norm_num
    have hr : ((|(padeCoeff s r k : ℚ)| : ℚ) : ℝ) ≤ ((72 : ℚ) ^ r : ℚ) := by exact_mod_cast hq
    simpa using hr
  · simp [padeCoeff, hk]

/-- Integer Padé numerator `P_r ∈ ℤ[X]` of degree `≤ r` for `(1 - z)^{1/3}`. -/
noncomputable def padeP (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (r + 1), Polynomial.C ((-1 : ℤ) ^ k * ((9 : ℤ) ^ (r - k) *
    (exists_int_ratChoose_div_three (3 * r + 1) k).choose) * (Nat.choose (2 * r - k) r : ℤ)) *
    Polynomial.X ^ k

/-- Definitional equality for `padeP`. -/
lemma padeP_def (r : ℕ) : padeP r =
    ∑ k ∈ range (r + 1), Polynomial.C ((-1 : ℤ) ^ k * ((9 : ℤ) ^ (r - k) *
      (exists_int_ratChoose_div_three (3 * r + 1) k).choose) * (Nat.choose (2 * r - k) r : ℤ)) *
      Polynomial.X ^ k := rfl

/-- Integer Padé denominator `Q_r ∈ ℤ[X]` of degree `≤ r` for `(1 - z)^{1/3}`. -/
noncomputable def padeQ (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (r + 1), Polynomial.C ((-1 : ℤ) ^ k * ((9 : ℤ) ^ (r - k) *
    (exists_int_ratChoose_div_three (3 * r + -1) k).choose) * (Nat.choose (2 * r - k) r : ℤ)) *
    Polynomial.X ^ k

/-- Definitional equality for `padeQ`. -/
lemma padeQ_def (r : ℕ) : padeQ r =
    ∑ k ∈ range (r + 1), Polynomial.C ((-1 : ℤ) ^ k * ((9 : ℤ) ^ (r - k) *
      (exists_int_ratChoose_div_three (3 * r + -1) k).choose) * (Nat.choose (2 * r - k) r : ℤ)) *
      Polynomial.X ^ k := rfl

private lemma padeP_eq_padePoly (r : ℕ) : padeP r = padePoly 1 r :=
  Finset.sum_congr rfl fun k hk ↦ by simp [padeCoeff, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]

private lemma padeQ_eq_padePoly (r : ℕ) : padeQ r = padePoly (-1) r :=
  Finset.sum_congr rfl fun k hk ↦ by simp [padeCoeff, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]

/-- Rational formula for the `k`-th coefficient of `padeP r` (`k ≤ r`). -/
lemma coeff_padeP_cast (r k : ℕ) (hk : k ≤ r) :
    ((padeP r).coeff k : ℚ) = (-1 : ℚ) ^ k * ((9 : ℚ) ^ r * ratChoose ((r : ℚ) + 1 / 3) k) *
      (Nat.choose (2 * r - k) r : ℚ) := by
  simpa [padeP_eq_padePoly, coeff_padePoly] using padeCoeff_cast 1 r k hk

/-- Rational formula for the `k`-th coefficient of `padeQ r` (`k ≤ r`). -/
lemma coeff_padeQ_cast (r k : ℕ) (hk : k ≤ r) :
    ((padeQ r).coeff k : ℚ) = (-1 : ℚ) ^ k * ((9 : ℚ) ^ r * ratChoose ((r : ℚ) - 1 / 3) k) *
      (Nat.choose (2 * r - k) r : ℚ) := by
  simpa [padeQ_eq_padePoly, coeff_padePoly, sub_eq_add_neg, neg_div] using
    padeCoeff_cast (-1) r k hk

/-- Degree bound `(padeP r).natDegree ≤ r`. -/
lemma natDegree_padeP_le (r : ℕ) : (padeP r).natDegree ≤ r :=
  padeP_eq_padePoly r ▸ natDegree_padePoly_le 1 r

/-- Degree bound `(padeQ r).natDegree ≤ r`. -/
lemma natDegree_padeQ_le (r : ℕ) : (padeQ r).natDegree ≤ r :=
  padeQ_eq_padePoly r ▸ natDegree_padePoly_le (-1) r

@[simp] lemma padeP_zero : padeP 0 = 1 := padeP_eq_padePoly 0 ▸ padePoly_zero 1

@[simp] lemma padeQ_zero : padeQ 0 = 1 := padeQ_eq_padePoly 0 ▸ padePoly_zero (-1)

private lemma padePoly_one (s : ℤ) :
    padePoly s 1 = Polynomial.C 18 - Polynomial.C (9 + 3 * s) * Polynomial.X := by
  ext k; match k with
  | 0 => apply Int.cast_injective (α := ℚ)
         rw [coeff_padePoly, padeCoeff_cast s 1 0 (by omega), coeff_sub, coeff_C, coeff_C_mul_X]
         norm_num
  | 1 => apply Int.cast_injective (α := ℚ)
         rw [coeff_padePoly, padeCoeff_cast s 1 1 (by omega), coeff_sub, coeff_C, coeff_C_mul_X]
         simp [ratChoose]; ring
  | k + 2 => rw [coeff_eq_zero_of_natDegree_lt ((natDegree_padePoly_le s 1).trans_lt (by omega)),
               coeff_sub, coeff_C, coeff_C_mul_X]; simp

/-- Explicit formula `padeP 1 = 18 - 12 X`. -/
lemma padeP_one : padeP 1 = Polynomial.C 18 - Polynomial.C 12 * Polynomial.X := by
  simpa [padeP_eq_padePoly] using padePoly_one 1

/-- Explicit formula `padeQ 1 = 18 - 6 X`. -/
lemma padeQ_one : padeQ 1 = Polynomial.C 18 - Polynomial.C 6 * Polynomial.X := by
  simpa [padeQ_eq_padePoly] using padePoly_one (-1)

/-- Every coefficient of `padeP r` has absolute value at most `72 ^ r`. -/
theorem abs_coeff_padeP_le (r k : ℕ) : |((padeP r).coeff k : ℝ)| ≤ (72 : ℝ) ^ r :=
  padeP_eq_padePoly r ▸ abs_coeff_padePoly_le (s := 1) (by norm_num) (by norm_num) r k

/-- Every coefficient of `padeQ r` has absolute value at most `72 ^ r`. -/
theorem abs_coeff_padeQ_le (r k : ℕ) : |((padeQ r).coeff k : ℝ)| ≤ (72 : ℝ) ^ r :=
  padeQ_eq_padePoly r ▸ abs_coeff_padePoly_le (s := -1) (by norm_num) (by norm_num) r k

/-! ### Truncation polynomial, Padé vanishing, and Wronskian nonvanishing -/

/-- Degree-`N` binomial truncation `S_N(z) = ∑_{m=0}^N choose(1/3, m) (-z)^m ∈ ℚ[X]`. -/
noncomputable def truncThird (N : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (N + 1), Polynomial.C ((-1 : ℚ) ^ m * ratChoose (1 / 3 : ℚ) m) * Polynomial.X ^ m

/-- Definitional equality for `truncThird`. -/
lemma truncThird_def (N : ℕ) : truncThird N =
    ∑ m ∈ range (N + 1),
      Polynomial.C ((-1 : ℚ) ^ m * ratChoose (1 / 3 : ℚ) m) * Polynomial.X ^ m := rfl

/-- Explicit `m`-th coefficient of `truncThird N`. -/
lemma coeff_truncThird (N m : ℕ) :
    (truncThird N).coeff m = if m ≤ N then (-1 : ℚ) ^ m * ratChoose (1 / 3 : ℚ) m else 0 := by
  rw [truncThird, finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (N + 1)) m]
  by_cases hm : m ≤ N
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm]
  · simp [show m ∉ range (N + 1) from fun hc ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
      hm]

/-- Degree bound `(truncThird N).natDegree ≤ N`. -/
lemma natDegree_truncThird_le (N : ℕ) : (truncThird N).natDegree ≤ N :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    rw [coeff_truncThird]; simp [show ¬ m ≤ N by omega]

/-- `(truncThird N)^3 - (1 - X)` vanishes in degrees `0, ..., N`. -/
lemma coeff_truncThird_pow_three_sub_eq_zero (N m : ℕ) (hm : m ≤ N) :
    ((truncThird N) ^ 3 - (1 - Polynomial.X)).coeff m = 0 := by
  let alt (α : ℚ) : PowerSeries ℚ := PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k * ratChoose α k
  have halt (α β : ℚ) : alt α * alt β = alt (α + β) := by
    ext k; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (alt α).coeff i * (alt β).coeff j),
      ← ratChoose_add α β k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      show (-1 : ℚ) ^ k = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j) by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring
  have hF3 : alt (1 / 3 : ℚ) ^ 3 = 1 - PowerSeries.X := by
    rw [show alt (1 / 3 : ℚ) ^ 3 = alt (1 / 3 : ℚ) * alt (1 / 3 : ℚ) * alt (1 / 3 : ℚ) by ring,
      halt, halt, show (1 / 3 : ℚ) + 1 / 3 + 1 / 3 = ((1 : ℕ) : ℚ) by norm_num]
    ext k; rw [PowerSeries.coeff_mk, ratChoose_natCast, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X]
    match k with
    | 0 | 1 => simp
    | k + 2 => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  have hpow : ∀ d : ℕ, ∀ k ≤ N,
      (((truncThird N : Polynomial ℚ) : PowerSeries ℚ) ^ d).coeff k =
        (alt (1 / 3 : ℚ) ^ d).coeff k := by
    intro d; induction d with
    | zero => intro k _; simp
    | succ d ih =>
        intro k hk; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        exact Finset.sum_congr rfl fun p hp ↦ by
          have := Finset.mem_antidiagonal.mp hp
          rw [ih p.1 (by omega), Polynomial.coeff_coe, coeff_truncThird, PowerSeries.coeff_mk]
          simp [show p.2 ≤ N by omega]
  have h1 := hpow 3 m hm
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe, hF3] at h1
  rw [Polynomial.coeff_sub, h1,
    show (1 - PowerSeries.X : PowerSeries ℚ).coeff m = (1 - Polynomial.X : Polynomial ℚ).coeff m by
      rw [← Polynomial.coe_one, ← Polynomial.coe_X, ← Polynomial.coe_sub, Polynomial.coeff_coe],
    sub_self]

/-- Padé vanishing: for any `M ≥ 2 * r`, `padeP r - truncThird M * padeQ r` vanishes in degrees
`0, ..., 2 * r`. -/
theorem coeff_pade_sub_truncThird_mul_eq_zero (r M n : ℕ) (hM : 2 * r ≤ M) (hn : n ≤ 2 * r) :
    ((padeP r).map (Int.castRingHom ℚ) -
      truncThird M * (padeQ r).map (Int.castRingHom ℚ)).coeff n = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (truncThird M).coeff i * ((padeQ r).map (Int.castRingHom ℚ)).coeff j),
    ← Finset.sum_range_reflect]
  have hsum_eq :
      ∑ j ∈ range (n + 1), (truncThird M).coeff (n + 1 - 1 - j) *
          ((padeQ r).map (Int.castRingHom ℚ)).coeff (n - (n + 1 - 1 - j)) =
      (-1 : ℚ) ^ n * (9 : ℚ) ^ r * ∑ k ∈ range (r + 1),
        (if k ≤ n then ratChoose (1 / 3 : ℚ) (n - k) * ratChoose ((r : ℚ) - 1 / 3) k *
          (Nat.choose (2 * r - k) r : ℚ) else 0) := by
    have hrefl : ∑ j ∈ range (n + 1), (truncThird M).coeff (n + 1 - 1 - j) *
          ((padeQ r).map (Int.castRingHom ℚ)).coeff (n - (n + 1 - 1 - j)) =
        ∑ k ∈ range (n + 1), (truncThird M).coeff (n - k) * ((padeQ r).coeff k : ℚ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn, Polynomial.coeff_map,
          eq_intCast]
    rw [hrefl, Finset.mul_sum,
      sum_range_eq_min (a := n) (b := r) _ fun k hk _ ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_padeQ_le r).trans_lt (by omega))]
        simp,
      sum_range_eq_min (a := r) (b := n) _ fun k hk _ ↦ by simp [show ¬ k ≤ n by omega],
      min_comm r n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [coeff_truncThird, coeff_padeQ_cast r k hkr]
    simp only [show n - k ≤ M by omega, hkn, ↓reduceIte]
    rw [show (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkn]]; ring
  rw [hsum_eq, pade_binom_identity (1 / 3 : ℚ) r n hn]
  by_cases hnr : n ≤ r
  · simp only [eq_intCast, hnr, ↓reduceIte, coeff_padeP_cast r n hnr]; ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_padeP_le r).trans_lt (by omega))]
    simp [hnr]

private lemma ratChoose_shift_succ (m : ℕ) (α : ℚ) :
    ratChoose ((m : ℚ) + 1 + α) (m + 1) =
      ((m : ℚ) + 1 + α) / (m + 1 : ℚ) * ratChoose ((m : ℚ) + α) m := by
  induction m generalizing α with
  | zero => simp [ratChoose]
  | succ m ih =>
      rw [ratChoose_succ ((m + 1 : ℕ) + 1 + α) (m + 1), ratChoose_succ ((m + 1 : ℕ) + α) m,
        show ((m + 1 : ℕ) : ℚ) + 1 + α = (m : ℚ) + 1 + (α + 1) by push_cast; ring,
        show ((m + 1 : ℕ) : ℚ) + α = (m : ℚ) + (α + 1) by push_cast; ring, ih (α + 1)]
      have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]; ring

private lemma ratChoose_add_third_ne_zero (r : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∀ m : ℕ, ratChoose ((r : ℚ) + (s : ℚ) / 3) m ≠ 0
  | 0 => by simp
  | m + 1 => by
      rw [ratChoose_succ]
      refine div_ne_zero (mul_ne_zero (ratChoose_add_third_ne_zero r hs m) fun heq ↦ ?_)
        (by positivity)
      have hint : (3 : ℤ) * ((r : ℤ) - (m : ℤ)) = -s :=
        Int.cast_injective (α := ℚ) (by push_cast; linarith)
      rcases hs with rfl | rfl <;> omega

/-- The Wronskian `padeP r * padeQ (r + 1) - padeP (r + 1) * padeQ r ∈ ℤ[X]` is a nonzero integer
multiple of `X^{2r + 1}`. -/
theorem pade_wronskian_eq_monomial (r : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧
      padeP r * padeQ (r + 1) - padeP (r + 1) * padeQ r =
        Polynomial.C c * Polynomial.X ^ (2 * r + 1) := by
  let W : Polynomial ℤ := padeP r * padeQ (r + 1) - padeP (r + 1) * padeQ r
  have hdeg : W.natDegree ≤ 2 * r + 1 := (natDegree_sub_le _ _).trans <| max_le
    (natDegree_mul_le.trans (by
      have := Nat.add_le_add (natDegree_padeP_le r) (natDegree_padeQ_le (r + 1)); omega))
    (natDegree_mul_le.trans (by
      have := Nat.add_le_add (natDegree_padeP_le (r + 1)) (natDegree_padeQ_le r); omega))
  have hlow : ∀ n ≤ 2 * r, W.coeff n = 0 := fun n hn ↦ by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, ← eq_intCast (Int.castRingHom ℚ), ← Polynomial.coeff_map]
    let S := truncThird (2 * r + 2)
    have hWmap : W.map (Int.castRingHom ℚ) =
        ((padeP r).map (Int.castRingHom ℚ) - S * (padeQ r).map (Int.castRingHom ℚ)) *
          (padeQ (r + 1)).map (Int.castRingHom ℚ) -
        ((padeP (r + 1)).map (Int.castRingHom ℚ) - S * (padeQ (r + 1)).map (Int.castRingHom ℚ)) *
          (padeQ r).map (Int.castRingHom ℚ) := by
      simp only [W, Polynomial.map_sub, Polynomial.map_mul]; ring
    rw [hWmap, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.sum_eq_zero fun p hp ↦ by
        have := Finset.mem_antidiagonal.mp hp
        rw [coeff_pade_sub_truncThird_mul_eq_zero r (2 * r + 2) p.1 (by omega) (by omega),
          zero_mul],
      Finset.sum_eq_zero fun p hp ↦ by
        have := Finset.mem_antidiagonal.mp hp
        rw [coeff_pade_sub_truncThird_mul_eq_zero (r + 1) (2 * r + 2) p.1 (by omega) (by omega),
          zero_mul], sub_self]
  have htop_prod (a b : ℕ) (hab : a + b = 2 * r + 1) :
      (padeP a * padeQ b).coeff (2 * r + 1) = (padeP a).coeff a * (padeQ b).coeff b := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
    · intro p hp hne; have := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 ≤ a
      · have hp2 : b < p.2 := by
          have : p.1 ≠ a ∨ p.2 ≠ b := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          omega
        rw [coeff_eq_zero_of_natDegree_lt ((natDegree_padeQ_le b).trans_lt hp2), mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_padeP_le a).trans_lt (by omega)), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr hab)).elim
  have htop : (W.coeff (2 * r + 1) : ℚ) ≠ 0 := by
    have hWtop : (W.coeff (2 * r + 1) : ℚ) =
        (-1 : ℚ) ^ (2 * r + 1) * (9 : ℚ) ^ (2 * r + 1) *
          ratChoose ((r : ℚ) + 1 / 3) r * ratChoose ((r : ℚ) - 1 / 3) r *
          (-2 / (3 * ((r : ℚ) + 1))) := by
      simp only [W, Polynomial.coeff_sub, htop_prod r (r + 1) (by omega),
        htop_prod (r + 1) r (by omega), Int.cast_sub, Int.cast_mul,
        coeff_padeP_cast r r le_rfl, coeff_padeQ_cast (r + 1) (r + 1) le_rfl,
        coeff_padeP_cast (r + 1) (r + 1) le_rfl, coeff_padeQ_cast r r le_rfl,
        show 2 * r - r = r by omega, show 2 * (r + 1) - (r + 1) = r + 1 by omega,
        Nat.choose_self, Nat.cast_one, mul_one,
        show ((r + 1 : ℕ) : ℚ) + 1 / 3 = (r : ℚ) + 1 + 1 / 3 by push_cast; ring,
        show ((r + 1 : ℕ) : ℚ) - 1 / 3 = (r : ℚ) + 1 + (-1 / 3 : ℚ) by push_cast; ring,
        ratChoose_shift_succ r (1 / 3 : ℚ), ratChoose_shift_succ r (-1 / 3 : ℚ),
        show (r : ℚ) + (-1 / 3 : ℚ) = (r : ℚ) - 1 / 3 by ring]
      rw [show (-1 : ℚ) ^ (2 * r + 1) = (-1 : ℚ) ^ r * (-1 : ℚ) ^ (r + 1) by
          rw [← pow_add]; congr 1; omega,
        show (9 : ℚ) ^ (2 * r + 1) = (9 : ℚ) ^ r * (9 : ℚ) ^ (r + 1) by
          rw [← pow_add]; congr 1; omega]
      have hrpos : (r : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hrpos]; ring
    rw [hWtop]
    have hplus : ratChoose ((r : ℚ) + 1 / 3) r ≠ 0 := by
      simpa using ratChoose_add_third_ne_zero r (s := 1) (Or.inl rfl) r
    have hminus : ratChoose ((r : ℚ) - 1 / 3) r ≠ 0 := by
      simpa [sub_eq_add_neg, neg_div] using ratChoose_add_third_ne_zero r (s := -1) (Or.inr rfl) r
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hplus) hminus)
      (div_ne_zero (by norm_num) (by positivity))
  refine ⟨W.coeff (2 * r + 1), fun h0 ↦ htop (by simp [h0]), ?_⟩
  change W = Polynomial.C (W.coeff (2 * r + 1)) * Polynomial.X ^ (2 * r + 1)
  ext k; rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k = 2 * r + 1
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    by_cases hlt : k ≤ 2 * r
    · exact hlow k hlt
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- For any nonzero `z` in a characteristic-`0` field `K`, the Wronskian of `padeP` and `padeQ`
does not vanish at `z`. -/
theorem pade_wronskian_ne_zero {K : Type*} [Field K] [CharZero K] (r : ℕ) {z : K} (hz : z ≠ 0) :
    Polynomial.aeval z (padeP r) * Polynomial.aeval z (padeQ (r + 1)) -
      Polynomial.aeval z (padeP (r + 1)) * Polynomial.aeval z (padeQ r) ≠ 0 := by
  obtain ⟨c, hc, hW⟩ := pade_wronskian_eq_monomial r
  have h := congrArg (Polynomial.aeval z) hW
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h
  rw [Polynomial.aeval_C, eq_intCast] at h
  rw [h]; exact mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hz)

/-- For any nonzero `z : ℚ` and `(u, v) ≠ (0, 0)`, at least one of the linear forms
`u * P_m(z) - v * Q_m(z)` for `m ∈ {r, r + 1}` is nonzero. -/
theorem exists_eval_linear_ne_zero (r : ℕ) {z u v : ℚ} (hz : z ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ m ∈ ({r, r + 1} : Finset ℕ),
      u * (Polynomial.aeval z (padeP m) : ℚ) - v * (Polynomial.aeval z (padeQ m) : ℚ) ≠ 0 := by
  by_contra h; push Not at h
  have hr := h r (by simp); have hr1 := h (r + 1) (by simp)
  have hW := pade_wronskian_ne_zero (K := ℚ) r hz
  set p0 : ℚ := Polynomial.aeval z (padeP r); set q0 : ℚ := Polynomial.aeval z (padeQ r)
  set p1 : ℚ := Polynomial.aeval z (padeP (r + 1)); set q1 : ℚ := Polynomial.aeval z (padeQ (r + 1))
  rcases huv with hu0 | hv0
  · exact hu0 ((mul_eq_zero.mp (by linear_combination q1 * hr - q0 * hr1 :
      u * (p0 * q1 - p1 * q0) = 0)).resolve_right hW)
  · exact hv0 ((mul_eq_zero.mp (by linear_combination p1 * hr - p0 * hr1 :
      v * (p0 * q1 - p1 * q0) = 0)).resolve_right hW)

/-! ### Archimedean approximation bound -/

private lemma abs_aeval_rat_le {f : Polynomial ℚ} {z : ℝ} {D : ℕ} (hD : f.natDegree ≤ D) :
    |(Polynomial.aeval z f : ℝ)| ≤ ∑ m ∈ range (D + 1), |(f.coeff m : ℝ)| * |z| ^ m := by
  have heq : (Polynomial.aeval z f : ℝ) = ∑ m ∈ range (D + 1), (f.coeff m : ℝ) * z ^ m := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]; simp [Algebra.smul_def]
  rw [heq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul, abs_pow]

private lemma sum_half_pow_le_two (n : ℕ) : ∑ m ∈ range n, (1 / 2 : ℝ) ^ m ≤ 2 := by
  have hsum : ∀ k : ℕ, ∑ m ∈ range k, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hsum n]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

private lemma abs_coeff_truncThird_le (N m : ℕ) : |((truncThird N).coeff m : ℝ)| ≤ 1 := by
  rw [coeff_truncThird]; split_ifs
  · have hq : |(-1 : ℚ) ^ m * ratChoose (1 / 3 : ℚ) m| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_ratChoose_le_one (by norm_num) (by norm_num) m
    exact_mod_cast hq
  · norm_num

private lemma abs_coeff_truncThird_le_third {N m : ℕ} (hm : 1 ≤ m) :
    |((truncThird N).coeff m : ℝ)| ≤ 1 / 3 := by
  rw [coeff_truncThird]; split_ifs
  · have hq : |(-1 : ℚ) ^ m * ratChoose (1 / 3 : ℚ) m| ≤ 1 / 3 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_ratChoose_third_le_third hm
    have hr : ((|(-1 : ℚ) ^ m * ratChoose (1 / 3 : ℚ) m| : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hr
  · norm_num

private lemma abs_coeff_mul_le {f g : Polynomial ℚ} {K m : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hg : g.natDegree ≤ K)
    (hf : ∀ k ≤ min m K, |(f.coeff (m - k) : ℝ)| ≤ A)
    (hgc : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((f * g).coeff m : ℝ)| ≤ (K + 1 : ℝ) * (A * B) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f.coeff i * g.coeff j), ← Finset.sum_range_reflect, Rat.cast_sum]
  have hrefl :
      ∑ k ∈ range (m + 1), ((f.coeff (m + 1 - 1 - k) * g.coeff (m - (m + 1 - 1 - k)) : ℚ) : ℝ) =
      ∑ k ∈ range (min m K + 1), ((f.coeff (m - k) * g.coeff k : ℚ) : ℝ) := by
    rw [sum_range_eq_min (a := m) (b := K) _ fun k hk1 hk2 ↦ by
      rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hk2,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega)), mul_zero, Rat.cast_zero]]
    refine Finset.sum_congr rfl fun k hk ↦ by
      have : k ≤ m := by have := Finset.mem_range.mp hk; omega
      rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self this]
  rw [hrefl]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgc 0)
  calc |∑ k ∈ range (min m K + 1), ((f.coeff (m - k) * g.coeff k : ℚ) : ℝ)|
      ≤ ∑ _k ∈ range (min m K + 1), A * B :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k hk ↦ by
          rw [Rat.cast_mul, abs_mul]
          exact mul_le_mul (hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            (hgc k) (abs_nonneg _) hA
    _ = ((min m K + 1 : ℕ) : ℝ) * (A * B) := by simp
    _ ≤ (K + 1 : ℝ) * (A * B) := by
        gcongr; exact_mod_cast Nat.succ_le_succ (min_le_right m K)

private lemma add_one_cube_le_mul_two_pow : ∀ M : ℕ, (M + 1 : ℝ) ^ 3 ≤ 64 * (2 : ℝ) ^ M
  | 0 | 1 | 2 | 3 => by norm_num
  | n + 4 => by
      have ih := add_one_cube_le_mul_two_pow (n + 3)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hstep : (((n + 4 : ℕ) : ℝ) + 1) ≤ (5 / 4 : ℝ) * (((n + 3 : ℕ) : ℝ) + 1) := by
        push_cast; linarith
      calc (((n + 4 : ℕ) : ℝ) + 1) ^ 3
          ≤ (5 / 4 : ℝ) ^ 3 * (((n + 3 : ℕ) : ℝ) + 1) ^ 3 :=
            (pow_le_pow_left₀ (by positivity) hstep 3).trans_eq (mul_pow _ _ 3)
        _ ≤ 2 * (64 * (2 : ℝ) ^ (n + 3)) :=
            mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
        _ = 64 * (2 : ℝ) ^ (n + 4) := by rw [pow_succ']; ring

private lemma truncThird_arch_error {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) {M : ℕ} (hM : 2 ≤ M) :
    |(Polynomial.aeval z (truncThird M) : ℝ) - (1 - z) ^ ((1 : ℝ) / 3)| ≤ 64 / (M + 1 : ℝ) := by
  set S : Polynomial ℚ := truncThird M
  set t : ℝ := Polynomial.aeval z S
  set ξ : ℝ := (1 - z) ^ ((1 : ℝ) / 3)
  have hξ_nonneg : 0 ≤ ξ := Real.rpow_nonneg (by linarith) _
  have hξ_cube : ξ ^ 3 = 1 - z := by
    rw [show ξ ^ 3 = ((1 - z) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]; norm_num
  have hξ_gt : (1 / 2 : ℝ) < ξ := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hξ_nonneg hle 3]
  have hS_sub : |t - 1| ≤ 1 / 3 := by
    have h1 := abs_aeval_rat_le (f := S - 1) (z := z) (D := M)
      ((natDegree_sub_le _ _).trans (max_le (natDegree_truncThird_le M) (by simp)))
    rw [map_sub, map_one] at h1
    refine h1.trans ?_
    rw [Finset.sum_range_succ', show (S - 1).coeff 0 = 0 by simp [S, coeff_truncThird],
      Rat.cast_zero, abs_zero, zero_mul, add_zero]
    calc ∑ m ∈ range M, |((S - 1).coeff (m + 1) : ℝ)| * |z| ^ (m + 1)
        ≤ ∑ m ∈ range M, (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul
            (by rw [Polynomial.coeff_sub, Polynomial.coeff_one]
                simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
                exact abs_coeff_truncThird_le_third (Nat.succ_pos m))
            (by rw [abs_of_nonneg hz0, pow_succ']; gcongr) (by positivity) (by norm_num)
      _ = (1 / 6 : ℝ) * ∑ m ∈ range M, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / 6 : ℝ) * 2 := by gcongr; exact sum_half_pow_le_two M
      _ = 1 / 3 := by norm_num
  have ht_ge : (2 / 3 : ℝ) ≤ t := by linarith [(abs_le.mp hS_sub).1]
  have hdiff_le : |t - ξ| ≤ |t ^ 3 - (1 - z)| := by
    rw [show t ^ 3 - (1 - z) = (t - ξ) * (t ^ 2 + t * ξ + ξ ^ 2) by rw [← hξ_cube]; ring,
      abs_mul, abs_of_pos (by nlinarith : (0 : ℝ) < t ^ 2 + t * ξ + ξ ^ 2)]
    exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
  refine hdiff_le.trans ?_
  let G : Polynomial ℚ := S ^ 3 - (1 - Polynomial.X)
  have hSdeg : S.natDegree ≤ M := natDegree_truncThird_le M
  have hG := abs_aeval_rat_le (f := G) (z := z) (D := 3 * M) ((natDegree_sub_le _ _).trans <| max_le
    (natDegree_pow_le.trans (by omega)) ((natDegree_sub_le _ _).trans (by simp; omega)))
  rw [show (Polynomial.aeval z G : ℝ) = t ^ 3 - (1 - z) by simp [G, t]] at hG
  refine hG.trans ?_
  rw [show 3 * M + 1 = (M + 1) + 2 * M by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun m hm ↦ by
      rw [coeff_truncThird_pow_three_sub_eq_zero M m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
        Rat.cast_zero, abs_zero, zero_mul], zero_add]
  have hS2 (k : ℕ) : |((S * S).coeff k : ℝ)| ≤ (M + 1 : ℝ) := by
    simpa using abs_coeff_mul_le zero_le_one hSdeg (fun _ _ ↦ abs_coeff_truncThird_le M _)
      (abs_coeff_truncThird_le M) (m := k)
  calc ∑ j ∈ range (2 * M), |(G.coeff (M + 1 + j) : ℝ)| * |z| ^ (M + 1 + j)
      ≤ ∑ j ∈ range (2 * M), (M + 1 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul (by
            rw [show G.coeff (M + 1 + j) = (S * S * S).coeff (M + 1 + j) by
              simp [G, pow_succ, Polynomial.coeff_one, Polynomial.coeff_X,
                show M + 1 + j ≠ 1 by omega]]
            simpa [sq] using abs_coeff_mul_le (by positivity) hSdeg (fun k _ ↦ hS2 _)
              (abs_coeff_truncThird_le M) (m := M + 1 + j))
          (by rw [abs_of_nonneg hz0, pow_add]; gcongr) (by positivity) (by positivity)
    _ = (M + 1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (M + 1) * ∑ j ∈ range (2 * M), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (M + 1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (M + 1) * 2 := by gcongr; exact sum_half_pow_le_two (2 * M)
    _ = (M + 1 : ℝ) ^ 2 / (2 : ℝ) ^ M := by rw [pow_succ, one_div_pow]; ring
    _ ≤ 64 / (M + 1 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [add_one_cube_le_mul_two_pow M,
          show (M + 1 : ℝ) ^ 2 * (M + 1 : ℝ) = (M + 1 : ℝ) ^ 3 by ring]

/-- Archimedean Padé approximation bound for `(1 - z)^{1/3}`: for `0 ≤ z ≤ 1 / 2` and every
`r : ℕ`, `|P_r(z) - (1 - z)^{1/3} * Q_r(z)| ≤ 200^r * z^{2r + 1}`. -/
theorem pade_approx_archimedean (r : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    |(Polynomial.aeval z (padeP r) : ℝ) -
        (1 - z) ^ ((1 : ℝ) / 3) * (Polynomial.aeval z (padeQ r) : ℝ)| ≤
      (200 : ℝ) ^ r * z ^ (2 * r + 1) := by
  set ξ : ℝ := (1 - z) ^ ((1 : ℝ) / 3)
  have hξ_nonneg : 0 ≤ ξ := Real.rpow_nonneg (by linarith) _
  have hξ_cube : ξ ^ 3 = 1 - z := by
    rw [show ξ ^ 3 = ((1 - z) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]; norm_num
  cases r with
  | zero =>
      simp only [padeP_zero, padeQ_zero, map_one, mul_one, pow_zero, one_mul, mul_zero, zero_add,
        pow_one]
      have hξ_le : ξ ≤ 1 := by
        by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by decide : 3 ≠ 0)]
      rw [abs_of_nonneg (by linarith)]
      nlinarith [show (1 - ξ) * (1 + ξ + ξ ^ 2) = z by linarith]
  | succ r' =>
      set r : ℕ := r' + 1
      let Pq : Polynomial ℚ := (padeP r).map (Int.castRingHom ℚ)
      let Qq : Polynomial ℚ := (padeQ r).map (Int.castRingHom ℚ)
      set pv : ℝ := Polynomial.aeval z Pq; set qv : ℝ := Polynomial.aeval z Qq
      have hconst : (2 / 3 : ℝ) * (r + 1 : ℝ) * (72 : ℝ) ^ r ≤ (200 : ℝ) ^ r := by
        have hlin : ∀ k : ℕ, 1 ≤ k → (2 / 3 : ℝ) * (k + 1 : ℝ) ≤ (25 / 9 : ℝ) ^ k := by
          intro k hk; induction k with
          | zero => omega
          | succ k ih =>
              cases k with
              | zero => norm_num
              | succ k' =>
                  have hih := ih (by omega); have hk0 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
                  calc (2 / 3 : ℝ) * (((k' + 2 : ℕ) : ℝ) + 1)
                      ≤ (25 / 9 : ℝ) * ((2 / 3 : ℝ) * (((k' + 1 : ℕ) : ℝ) + 1)) := by
                        push_cast; linarith
                    _ ≤ (25 / 9 : ℝ) * (25 / 9 : ℝ) ^ (k' + 1) := by gcongr
                    _ = (25 / 9 : ℝ) ^ (k' + 2) := (pow_succ' _ _).symm
        calc (2 / 3 : ℝ) * (r + 1 : ℝ) * (72 : ℝ) ^ r
            ≤ (25 / 9 : ℝ) ^ r * (72 : ℝ) ^ r := by gcongr; exact hlin r (by omega)
          _ = (200 : ℝ) ^ r := by rw [← mul_pow]; norm_num
      have hrem_le : ∀ M : ℕ, 2 * r ≤ M →
          |pv - (Polynomial.aeval z (truncThird M) : ℝ) * qv| ≤
            (200 : ℝ) ^ r * z ^ (2 * r + 1) := fun M hM ↦ by
        let R : Polynomial ℚ := Pq - truncThird M * Qq
        have hQdeg : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padeQ_le r)
        have h1 := abs_aeval_rat_le (f := R) (z := z) (D := M + r)
          ((natDegree_sub_le _ _).trans <| max_le
            ((natDegree_map_le.trans (natDegree_padeP_le r)).trans (by omega))
            (natDegree_mul_le.trans (Nat.add_le_add (natDegree_truncThird_le M) hQdeg)))
        rw [show (Polynomial.aeval z R : ℝ) = pv - (Polynomial.aeval z (truncThird M) : ℝ) * qv by
          simp [R, pv, qv]] at h1
        refine h1.trans ?_
        rw [show M + r + 1 = (2 * r + 1) + (M - r) by omega, Finset.sum_range_add,
          Finset.sum_eq_zero fun m hm ↦ by
            rw [coeff_pade_sub_truncThird_mul_eq_zero r M m hM
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Rat.cast_zero, abs_zero, zero_mul],
          zero_add]
        have hcoeffR : ∀ m, 2 * r + 1 ≤ m →
            |(R.coeff m : ℝ)| ≤ (r + 1 : ℝ) * ((1 / 3 : ℝ) * (72 : ℝ) ^ r) := fun m hm ↦ by
          have hP0 : Pq.coeff m = 0 := by
            rw [Polynomial.coeff_map,
              Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_padeP_le r).trans_lt (by omega)),
              map_zero]
          rw [show R.coeff m = -(truncThird M * Qq).coeff m by simp [R, hP0],
            Rat.cast_neg, abs_neg]
          exact abs_coeff_mul_le (by norm_num) hQdeg
            (fun k hk ↦ abs_coeff_truncThird_le_third (by omega))
            (fun k ↦ by simpa [Qq, Polynomial.coeff_map] using abs_coeff_padeQ_le r k)
        calc ∑ j ∈ range (M - r), |(R.coeff (2 * r + 1 + j) : ℝ)| * |z| ^ (2 * r + 1 + j)
            ≤ ∑ j ∈ range (M - r), ((r + 1 : ℝ) * ((1 / 3 : ℝ) * (72 : ℝ) ^ r)) *
                (z ^ (2 * r + 1) * (1 / 2 : ℝ) ^ j) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul (hcoeffR _ (by omega))
                (by rw [abs_of_nonneg hz0, pow_add]; gcongr) (by positivity) (by positivity)
          _ = ((r + 1 : ℝ) * ((1 / 3 : ℝ) * (72 : ℝ) ^ r) * z ^ (2 * r + 1)) *
                ∑ j ∈ range (M - r), (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ((r + 1 : ℝ) * ((1 / 3 : ℝ) * (72 : ℝ) ^ r) * z ^ (2 * r + 1)) * 2 := by
              gcongr; exact sum_half_pow_le_two (M - r)
          _ = (2 / 3 : ℝ) * (r + 1 : ℝ) * (72 : ℝ) ^ r * z ^ (2 * r + 1) := by ring
          _ ≤ (200 : ℝ) ^ r * z ^ (2 * r + 1) := by gcongr
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (64 * (|qv| + 1) / ε)
      let M : ℕ := max (2 * r) N
      have hMN : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right (2 * r) N
      have hM_bound : 64 / (M + 1 : ℝ) * |qv| ≤ ε := by
        have hmul : 64 * (|qv| + 1) < (M + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (M + 1 : ℝ))]
        nlinarith [abs_nonneg qv]
      rw [← aeval_map_intCast (padeP r) z, ← aeval_map_intCast (padeQ r) z]
      change |pv - ξ * qv| ≤ _
      rw [show pv - ξ * qv =
        (pv - (Polynomial.aeval z (truncThird M) : ℝ) * qv) +
        ((Polynomial.aeval z (truncThird M) : ℝ) - ξ) * qv by ring]
      calc _ ≤ |pv - (Polynomial.aeval z (truncThird M) : ℝ) * qv| +
            |(Polynomial.aeval z (truncThird M) : ℝ) - ξ| * |qv| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (200 : ℝ) ^ r * z ^ (2 * r + 1) + 64 / (M + 1 : ℝ) * |qv| :=
            add_le_add (hrem_le M (le_max_left _ _)) (mul_le_mul_of_nonneg_right
              (truncThird_arch_error hz0 hz1 (le_trans (by omega : 2 ≤ 2 * r) (le_max_left _ _)))
              (abs_nonneg _))
        _ ≤ (200 : ℝ) ^ r * z ^ (2 * r + 1) + ε := by gcongr

/-! ### Non-archimedean (`p`-adic) approximation bounds -/

private lemma padicNorm_aeval_rat_le {p : ℕ} [Fact p.Prime] {f : Polynomial ℚ} {z B : ℚ}
    (hB : 0 ≤ B) {D : ℕ} (hD : f.natDegree ≤ D)
    (hm : ∀ m ∈ range (D + 1), padicNorm p (f.coeff m) * padicNorm p z ^ m ≤ B) :
    padicNorm p (Polynomial.aeval z f) ≤ B := by
  have heq : (Polynomial.aeval z f : ℚ) = ∑ m ∈ range (D + 1), f.coeff m * z ^ m := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]; simp
  rw [heq]
  exact padicNorm.sum_le' (fun m hmem ↦ by rw [padicNorm.mul, padicNorm_pow]; exact hm m hmem) hB

private lemma padicNorm_aeval_int_le_one {p : ℕ} [Fact p.Prime] (f : Polynomial ℤ) {z : ℚ}
    (hz : padicNorm p z ≤ 1) : padicNorm p (Polynomial.aeval z f : ℚ) ≤ 1 := by
  rw [← aeval_map_intCast f z]
  refine padicNorm_aeval_rat_le zero_le_one (natDegree_map_le (f := Int.castRingHom ℚ)) fun m _ ↦ ?_
  rw [Polynomial.coeff_map, eq_intCast]
  exact (mul_le_mul (padicNorm.of_int _) (pow_le_one₀ (padicNorm.nonneg _) hz)
    (pow_nonneg (padicNorm.nonneg _) _) zero_le_one).trans_eq (one_mul 1)

private lemma padicNorm_coeff_truncThird_le {p : ℕ} [Fact p.Prime] {B : ℚ} (hB : 0 ≤ B)
    {N m : ℕ} (h : m ≤ N → padicNorm p (ratChoose (1 / 3 : ℚ) m) ≤ B) :
    padicNorm p ((truncThird N).coeff m) ≤ B := by
  rw [coeff_truncThird]; split_ifs with hm
  · rw [padicNorm.mul, padicNorm_pow, padicNorm.neg, padicNorm.one, one_pow, one_mul]; exact h hm
  · rw [padicNorm.zero]; exact hB

private lemma padicNorm_coeff_truncThird_pow_le {p : ℕ} [Fact p.Prime] (f : ℕ → ℚ)
    (hf0 : ∀ m, 0 ≤ f m) (hf1 : 1 ≤ f 0) (hfmul : ∀ a b, f a * f b ≤ f (a + b))
    (hfc : ∀ k, padicNorm p (ratChoose (1 / 3 : ℚ) k) ≤ f k) (N : ℕ) :
    ∀ d m : ℕ, padicNorm p (((truncThird N) ^ d).coeff m) ≤ f m
  | 0, m => by
      rw [pow_zero, Polynomial.coeff_one]; split_ifs with h
      · subst h; rw [padicNorm.one]; exact hf1
      · rw [padicNorm.zero]; exact hf0 m
  | d + 1, m => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine padicNorm.sum_le' (fun q hq ↦ ?_) (hf0 m)
      have hadd : q.1 + q.2 = m := Finset.mem_antidiagonal.mp hq
      rw [padicNorm.mul]
      exact (mul_le_mul (padicNorm_coeff_truncThird_pow_le f hf0 hf1 hfmul hfc N d q.1)
        (padicNorm_coeff_truncThird_le (hf0 q.2) fun _ ↦ hfc q.2)
        (padicNorm.nonneg _) (hf0 q.1)).trans (hadd ▸ hfmul q.1 q.2)

private lemma padicNorm_pade_approx_core {p : ℕ} [Fact p.Prime] (r : ℕ) {z ξ B C : ℚ}
    (f : ℕ → ℚ) (hf0 : ∀ m, 0 ≤ f m) (hf1 : ∀ m, 1 ≤ f m) (hfmul : ∀ a b, f a * f b ≤ f (a + b))
    (hfc : ∀ k, padicNorm p (ratChoose (1 / 3 : ℚ) k) ≤ f k)
    (hB0 : 0 ≤ B) (hC0 : 0 < C) (hz1 : padicNorm p z ≤ 1) (hξ : ξ ^ 3 = 1 - z)
    (hU : C ≤ padicNorm p ((Polynomial.aeval z (truncThird (2 * r)) : ℚ) ^ 2 +
      (Polynomial.aeval z (truncThird (2 * r)) : ℚ) * ξ + ξ ^ 2))
    (hf_tail : ∀ m, 2 * r + 1 ≤ m → f m * padicNorm p z ^ (m - (2 * r + 1)) ≤ B * C)
    (hf_rem : ∀ k, k ≤ 2 * r → f k ≤ B) :
    padicNorm p ((Polynomial.aeval z (padeP r) : ℚ) - ξ * (Polynomial.aeval z (padeQ r) : ℚ)) ≤
      B * (padicNorm p z) ^ (2 * r + 1) := by
  set N : ℕ := 2 * r
  let S : Polynomial ℚ := truncThird N
  let Pq : Polynomial ℚ := (padeP r).map (Int.castRingHom ℚ)
  let Qq : Polynomial ℚ := (padeQ r).map (Int.castRingHom ℚ)
  let T : ℚ := Polynomial.aeval z S
  have hz0 : 0 ≤ padicNorm p z := padicNorm.nonneg _
  have hSdeg : S.natDegree ≤ N := natDegree_truncThird_le N
  have hQdeg : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padeQ_le r)
  have hBC0 : 0 ≤ B * C * padicNorm p z ^ (N + 1) :=
    mul_nonneg (mul_nonneg hB0 hC0.le) (pow_nonneg hz0 _)
  have hBpow : 0 ≤ B * padicNorm p z ^ (N + 1) := mul_nonneg hB0 (pow_nonneg hz0 _)
  have hT_cube : padicNorm p (T ^ 3 - (1 - z)) ≤ B * C * padicNorm p z ^ (N + 1) := by
    let G : Polynomial ℚ := S ^ 3 - (1 - Polynomial.X)
    have h1 := padicNorm_aeval_rat_le (p := p) (f := G) (z := z) (D := 3 * N + 1)
      (B := B * C * padicNorm p z ^ (N + 1)) hBC0
      ((natDegree_sub_le _ _).trans <| max_le (natDegree_pow_le.trans (by omega))
        ((natDegree_sub_le _ _).trans (by simp))) fun m _ ↦ ?_
    · simpa [G, T] using h1
    · by_cases hm : m ≤ N
      · rw [coeff_truncThird_pow_three_sub_eq_zero N m hm, padicNorm.zero, zero_mul]; exact hBC0
      · have hc : padicNorm p (G.coeff m) ≤ f m := by
          by_cases hm1 : m = 1
          · have hS1 : S = 1 := by
              ext k; rw [coeff_truncThird, Polynomial.coeff_one, show N = 0 by omega]
              cases k <;> simp
            rw [hm1, show G.coeff 1 = 1 by simp [G, hS1], padicNorm.one]; exact hf1 1
          · rw [show G.coeff m = (S ^ 3).coeff m by
              simp [G, Polynomial.coeff_one, Polynomial.coeff_X, show m ≠ 0 by omega, hm1]]
            exact padicNorm_coeff_truncThird_pow_le f hf0 (hf1 0) hfmul hfc N 3 m
        calc padicNorm p (G.coeff m) * padicNorm p z ^ m
            ≤ f m * (padicNorm p z ^ (N + 1) * padicNorm p z ^ (m - (N + 1))) := by
              rw [← pow_add, show (N + 1) + (m - (N + 1)) = m by omega]
              exact mul_le_mul_of_nonneg_right hc (pow_nonneg hz0 _)
          _ = (f m * padicNorm p z ^ (m - (N + 1))) * padicNorm p z ^ (N + 1) := by ring
          _ ≤ (B * C) * padicNorm p z ^ (N + 1) :=
              mul_le_mul_of_nonneg_right (hf_tail m (by omega)) (pow_nonneg hz0 _)
  have hT_xi : padicNorm p (T - ξ) ≤ B * padicNorm p z ^ (N + 1) := by
    refine le_of_mul_le_mul_right ?_ hC0
    calc padicNorm p (T - ξ) * C
        ≤ padicNorm p (T - ξ) * padicNorm p (T ^ 2 + T * ξ + ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hU (padicNorm.nonneg _)
      _ = padicNorm p (T ^ 3 - (1 - z)) := by rw [← padicNorm.mul, ← hξ]; congr 1; ring
      _ ≤ B * padicNorm p z ^ (N + 1) * C := by linarith
  have hrem : padicNorm p (Polynomial.aeval z Pq - T * Polynomial.aeval z Qq) ≤
      B * padicNorm p z ^ (N + 1) := by
    let R : Polynomial ℚ := Pq - S * Qq
    have h1 := padicNorm_aeval_rat_le (p := p) (f := R) (z := z) (D := 3 * r)
      (B := B * padicNorm p z ^ (N + 1)) hBpow ((natDegree_sub_le _ _).trans <| max_le
        ((natDegree_map_le.trans (natDegree_padeP_le r)).trans (by omega))
        (natDegree_mul_le.trans (by omega))) fun m _ ↦ ?_
    · simpa [R, T] using h1
    · by_cases hm : m ≤ N
      · rw [coeff_pade_sub_truncThird_mul_eq_zero r N m le_rfl hm, padicNorm.zero, zero_mul]
        exact hBpow
      · have hP0 : Pq.coeff m = 0 := by
          rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_padeP_le r).trans_lt (by omega)),
            map_zero]
        have hcR : padicNorm p (R.coeff m) ≤ B := by
          rw [show R.coeff m = -(S * Qq).coeff m by simp [R, hP0], padicNorm.neg,
            Polynomial.coeff_mul]
          refine padicNorm.sum_le' (fun q _ ↦ ?_) hB0
          rw [padicNorm.mul]
          exact (mul_le_mul
            (padicNorm_coeff_truncThird_le hB0 fun hq1 ↦ (hfc q.1).trans (hf_rem q.1 hq1))
            (by simp only [Qq, Polynomial.coeff_map, eq_intCast]; exact padicNorm.of_int _)
            (padicNorm.nonneg _) hB0).trans_eq (mul_one B)
        exact mul_le_mul hcR (pow_le_pow_of_le_one hz0 hz1 (by omega)) (pow_nonneg hz0 _) hB0
  rw [← aeval_map_intCast (padeP r) z, ← aeval_map_intCast (padeQ r) z,
    show Polynomial.aeval z Pq - ξ * Polynomial.aeval z Qq =
      (Polynomial.aeval z Pq - T * Polynomial.aeval z Qq) + (T - ξ) * Polynomial.aeval z Qq by
      ring]
  refine padicNorm.nonarchimedean.trans (max_le hrem ?_)
  rw [padicNorm.mul, aeval_map_intCast (padeQ r) z]
  exact (mul_le_mul hT_xi (padicNorm_aeval_int_le_one (padeQ r) hz1) (padicNorm.nonneg _)
    hBpow).trans_eq (mul_one _)

/-- Non-archimedean Padé bound for every prime `p ≠ 3`: if `ξ ^ 3 = 1 - z` and `|ξ - 1|_p < 1`,
then `|P_r(z) - ξ * Q_r(z)|_p ≤ |z|_p ^ (2r + 1)`. -/
theorem pade_approx_padic_of_ne_three {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (r : ℕ) {z ξ : ℚ}
    (hξ : ξ ^ 3 = 1 - z) (hξ1 : padicNorm p (ξ - 1) < 1) :
    padicNorm p ((Polynomial.aeval z (padeP r) : ℚ) - ξ * (Polynomial.aeval z (padeQ r) : ℚ)) ≤
      (padicNorm p z) ^ (2 * r + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Polynomial ℚ := truncThird (2 * r)
  let T : ℚ := Polynomial.aeval z S
  have hz0 : 0 ≤ padicNorm p z := padicNorm.nonneg _
  have hξ_eq1 : padicNorm p ξ = 1 := padicNorm_eq_one_of_sub_one_lt hξ1
  have hz_lt : padicNorm p z < 1 := by
    rw [show z = -(ξ - 1) * (ξ ^ 2 + ξ + 1) by linear_combination hξ, padicNorm.mul, padicNorm.neg]
    have hfac : padicNorm p (ξ ^ 2 + ξ + 1) ≤ 1 :=
      padicNorm.nonarchimedean.trans <| max_le (padicNorm.nonarchimedean.trans <| max_le
        (by rw [padicNorm_pow, hξ_eq1, one_pow]) hξ_eq1.le) (by rw [padicNorm.one])
    exact (mul_le_mul_of_nonneg_left hfac (padicNorm.nonneg _)).trans_lt (by linarith)
  have hT_sub : padicNorm p (T - 1) < 1 := by
    have hle := padicNorm_aeval_rat_le (p := p) (f := S - 1) (z := z) (D := 2 * r)
      (B := padicNorm p z) hz0 ((natDegree_sub_le _ _).trans (max_le (natDegree_truncThird_le _)
        (by simp))) fun m _ ↦ ?_
    · rw [map_sub, map_one] at hle; exact hle.trans_lt hz_lt
    · cases m with
      | zero =>
          rw [show (S - 1).coeff 0 = 0 by simp [S, coeff_truncThird], padicNorm.zero, zero_mul]
          exact hz0
      | succ m =>
          have hc : padicNorm p ((S - 1).coeff (m + 1)) ≤ 1 := by
            rw [coeff_sub, coeff_one]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
            exact padicNorm_coeff_truncThird_le zero_le_one fun _ ↦
              padicNorm_ratChoose_third_le_one hp _
          exact (mul_le_mul hc (by simpa using pow_le_pow_of_le_one hz0 hz_lt.le (Nat.succ_pos m))
            (pow_nonneg hz0 _) zero_le_one).trans_eq (one_mul _)
  have hT_eq1 : padicNorm p T = 1 := padicNorm_eq_one_of_sub_one_lt hT_sub
  have hU : 1 ≤ padicNorm p (T ^ 2 + T * ξ + ξ ^ 2) := by
    have h3 : padicNorm p (3 : ℚ) = 1 := by
      simpa using padicNorm.padicNorm_of_prime_of_ne (p := p) (q := 3) hp
    have hT1 : padicNorm p (T + 1) ≤ 1 :=
      padicNorm.nonarchimedean.trans (max_le hT_eq1.le (by rw [padicNorm.one]))
    have hξ1' : padicNorm p (ξ + 1) ≤ 1 :=
      padicNorm.nonarchimedean.trans (max_le hξ_eq1.le (by rw [padicNorm.one]))
    have hdiff : padicNorm p (T ^ 2 + T * ξ + ξ ^ 2 - 3) < 1 := by
      rw [show T ^ 2 + T * ξ + ξ ^ 2 - 3 =
        (T - 1) * (T + 1) + ((T - 1) * ξ + (ξ - 1)) + (ξ - 1) * (ξ + 1) by ring]
      refine padicNorm.nonarchimedean.trans_lt (max_lt (padicNorm.nonarchimedean.trans_lt
        (max_lt ?_ (padicNorm.nonarchimedean.trans_lt (max_lt ?_ hξ1)))) ?_)
      · rw [padicNorm.mul]
        exact (mul_le_mul_of_nonneg_left hT1 (padicNorm.nonneg _)).trans_lt (by linarith)
      · rw [padicNorm.mul, hξ_eq1, mul_one]; exact hT_sub
      · rw [padicNorm.mul]
        exact (mul_le_mul_of_nonneg_left hξ1' (padicNorm.nonneg _)).trans_lt (by linarith)
    rw [show T ^ 2 + T * ξ + ξ ^ 2 = (T ^ 2 + T * ξ + ξ ^ 2 - 3) + 3 by ring,
      padicNorm.add_eq_max_of_ne (by linarith), h3, max_eq_right hdiff.le]
  simpa using padicNorm_pade_approx_core (p := p) r (B := 1) (C := 1) (f := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    (padicNorm_ratChoose_third_le_one hp) zero_le_one zero_lt_one hz_lt.le hξ hU
    (fun m _ ↦ by simpa using pow_le_one₀ hz0 hz_lt.le) (fun _ _ ↦ le_rfl)

/-- Non-archimedean Padé bound at the ramified prime `p = 3`: if `ξ ^ 3 = 1 - z` and
`|ξ - 1|_3 < 1`, then `|P_r(z) - ξ * Q_r(z)|_3 ≤ 3 ^ (3r + 2) * |z|_3 ^ (2r + 1)`. -/
theorem pade_approx_padic_three (r : ℕ) {z ξ : ℚ} (hξ : ξ ^ 3 = 1 - z)
    (hξ1 : padicNorm 3 (ξ - 1) < 1) :
    padicNorm 3 ((Polynomial.aeval z (padeP r) : ℚ) - ξ * (Polynomial.aeval z (padeQ r) : ℚ)) ≤
      (3 : ℚ) ^ (3 * r + 2) * (padicNorm 3 z) ^ (2 * r + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Polynomial ℚ := truncThird (2 * r)
  let T : ℚ := Polynomial.aeval z S
  have hz0 : 0 ≤ padicNorm 3 z := padicNorm.nonneg _
  have h3 : padicNorm 3 (3 : ℚ) = 1 / 3 := by
    simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 3)
  have hξ1_le : padicNorm 3 (ξ - 1) ≤ 1 / 3 := by
    simpa [one_div] using padicNorm_le_inv_of_lt_one (p := 3) hξ1
  have hz_le9 : padicNorm 3 z ≤ 1 / 9 := by
    set t : ℚ := ξ - 1
    rw [show z = -(3 * t + 3 * t ^ 2 + t ^ 3) by
      linear_combination hξ -
        (by simp only [t]; ring : ξ ^ 3 - (1 + 3 * t + 3 * t ^ 2 + t ^ 3) = 0),
      padicNorm.neg]
    refine padicNorm.nonarchimedean.trans <| max_le
      (padicNorm.nonarchimedean.trans (max_le ?_ ?_)) ?_
    · rw [padicNorm.mul, h3]; linarith
    · rw [padicNorm.mul, h3, padicNorm_pow]
      linarith [pow_le_pow_left₀ (padicNorm.nonneg _) hξ1_le 2]
    · rw [padicNorm_pow]; linarith [pow_le_pow_left₀ (padicNorm.nonneg _) hξ1_le 3]
  have hT_sub : padicNorm 3 (T - 1) ≤ 1 / 3 := by
    have hle := padicNorm_aeval_rat_le (p := 3) (f := S - 1) (z := z) (D := 2 * r) (B := 1 / 3)
      (by norm_num) ((natDegree_sub_le _ _).trans (max_le (natDegree_truncThird_le _) (by simp)))
      fun m _ ↦ ?_
    · rw [map_sub, map_one] at hle; exact hle
    · cases m with
      | zero => rw [show (S - 1).coeff 0 = 0 by simp [S, coeff_truncThird]]; norm_num
      | succ m =>
          have hc : padicNorm 3 ((S - 1).coeff (m + 1)) ≤ (3 : ℚ) ^ (2 * m + 1) := by
            rw [coeff_sub, coeff_one]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
            exact padicNorm_coeff_truncThird_le (by positivity) fun _ ↦
              (padicNorm_three_ratChoose_third_le (m + 1)).trans
                (pow_le_pow_right₀ (by norm_num) (by omega))
          calc padicNorm 3 ((S - 1).coeff (m + 1)) * padicNorm 3 z ^ (m + 1)
              ≤ (3 : ℚ) ^ (2 * m + 1) * (1 / 9 : ℚ) ^ (m + 1) :=
                mul_le_mul hc (pow_le_pow_left₀ hz0 hz_le9 _) (pow_nonneg hz0 _) (by positivity)
            _ = 1 / 3 := by
                rw [show (1 / 9 : ℚ) = ((3 : ℚ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul,
                  show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; field_simp; ring
  have hU : 1 / 3 ≤ padicNorm 3 (T ^ 2 + T * ξ + ξ ^ 2) := by
    have hsq : padicNorm 3 ((T - ξ) ^ 2) ≤ 1 / 9 := by
      have hdiff : padicNorm 3 (T - ξ) ≤ 1 / 3 :=
        (by ring : T - ξ = (T - 1) - (ξ - 1)) ▸ padicNorm.sub.trans (max_le hT_sub hξ1_le)
      rw [padicNorm_pow]
      exact (pow_le_pow_left₀ (padicNorm.nonneg _) hdiff 2).trans_eq (by norm_num)
    have h3Tξ : padicNorm 3 (3 * T * ξ) = 1 / 3 := by
      rw [padicNorm.mul, padicNorm.mul, h3,
        padicNorm_eq_one_of_sub_one_lt (by linarith : padicNorm 3 (T - 1) < 1),
        padicNorm_eq_one_of_sub_one_lt hξ1]; ring
    rw [show T ^ 2 + T * ξ + ξ ^ 2 = (T - ξ) ^ 2 + 3 * T * ξ by ring,
      padicNorm.add_eq_max_of_ne (by linarith), h3Tξ, max_eq_right (by linarith)]
  refine padicNorm_pade_approx_core (p := 3) r (B := (3 : ℚ) ^ (3 * r + 2)) (C := 1 / 3)
    (f := fun m ↦ (3 : ℚ) ^ (3 * m / 2)) (fun _ ↦ by positivity)
    (fun _ ↦ one_le_pow₀ (by norm_num))
    (fun a b ↦ by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
    padicNorm_three_ratChoose_third_le (by positivity) (by norm_num) (by linarith) hξ hU
    (fun m hm ↦ ?_) (fun k hk ↦ pow_le_pow_right₀ (by norm_num) (by omega))
  set t : ℕ := m - (2 * r + 1)
  calc (3 : ℚ) ^ (3 * m / 2) * padicNorm 3 z ^ t
      ≤ (3 : ℚ) ^ (3 * r + 1 + 2 * t) * (1 / 9 : ℚ) ^ t :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_left₀ hz0 hz_le9 t) (pow_nonneg hz0 _) (by positivity)
    _ = (3 : ℚ) ^ (3 * r + 2) * (1 / 3 : ℚ) := by
        rw [pow_add, show (1 / 9 : ℚ) = ((3 : ℚ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul,
          show 3 * r + 2 = (3 * r + 1) + 1 by omega, pow_succ]
        field_simp [show (3 : ℚ) ^ (2 * t) ≠ 0 by positivity]; ring

end TauCeti.EvertsePade
