module

public import PaperLib.NumberTheory.SelbergDelange.SatheSelberg

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums

/-!
# Uniform Sathe–Selberg Lower Bound in the Double-Logarithmic Range

Elementary proof under standard Lean axioms of the uniform Sathe–Selberg lower bound for the
counting functions of squarefree integers and all integers up to `x` with exactly `k` distinct prime
factors, uniformly for `1 ≤ k ≤ A * log (log x)` and `x ≥ X₀(A)`:
$$
  \#\{1 \le m \le x : \mu^2(m) = 1,\ \omega(m) = k\}
  \ge c(A)\, \frac{x}{\log x}\, \frac{(\log\log x)^{k - 1}}{(k - 1)!},
$$
$$
  \#\{1 \le m \le x : \omega(m) = k\}
  \ge c(A)\, \frac{x}{\log x}\, \frac{(\log\log x)^{k - 1}}{(k - 1)!}.
$$

For `k = 1`, the bound follows directly from the Prime Number Theorem
(`ArithmeticFunction.primeCounting_floor_isEquivalent_div_log`). For `k ≥ 2` and `j = k - 1`, we
restrict prime factors to the interval `(K₀, x^{1 / (30 A')}]`, combine Mertens' second theorem
(`EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le`) with an inductive
diagonal bound using the prime reciprocal-square tail
(`EulerProduct.tsum_prime_gt_one_div_sq_le`), remove products exceeding `y = x^{1/3}` via Rankin's
trick and Mertens' first upper bound (`ArithmeticFunction.mertensFirstSum_le_log`), and multiply
each remaining squarefree `j`-prime product `b ≤ y` by a prime `p ∈ (y, x / b]`.

## Main declarations

- `ArithmeticFunction.cardDistinctFactorsCount_two_three`: concrete sharpness witness showing
  `cardDistinctFactorsCount 2 3 = 0` (so `X₀` must depend on `A`).
- `ArithmeticFunction.exists_satheSelberg_squarefreeCardDistinctFactorsCount_lower`: uniform
  Sathe–Selberg lower bound for squarefree integers with `k` distinct prime factors in the range
  `1 ≤ k ≤ A * log (log x)`.
- `ArithmeticFunction.exists_satheSelberg_cardDistinctFactorsCount_lower`: uniform Sathe–Selberg
  lower bound for all integers with `k` distinct prime factors in the range
  `1 ≤ k ≤ A * log (log x)`.

## References

* Cheuk Fung (Joshua) Lau, *On the number of prime factors of consecutive integers*,
  arXiv:2604.15042 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics Nat

namespace ArithmeticFunction

/-! ### Elementary exponential, prime-product, and symmetric-sum helpers -/

private lemma exp_le_one_add_exp_one_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + Real.exp 1 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

private lemma coprime_prod_primes {a : ℕ} {s : Finset ℕ} (ha : a.Prime) (hnot : a ∉ s)
    (hs : ∀ q ∈ s, q.Prime) : Nat.Coprime a (∏ q ∈ s, q) :=
  Nat.Coprime.prod_right fun q hq ↦ ha.coprime_iff_not_dvd.mpr fun hdvd ↦
    hnot ((Nat.prime_dvd_prime_iff_eq ha (hs q hq)).mp hdvd ▸ hq)

private lemma squarefree_prod_primes {C : Finset ℕ} (hC : ∀ q ∈ C, q.Prime) :
    Squarefree (∏ q ∈ C, q) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hC a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hC q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha]
    exact (Nat.squarefree_mul (coprime_prod_primes ha_pr ha hs_pr)).mpr ⟨ha_pr.squarefree, ih hs_pr⟩

private lemma primeFactors_prod_primes {C : Finset ℕ} (hC : ∀ q ∈ C, q.Prime) :
    (∏ q ∈ C, q).primeFactors = C := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hC a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hC q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs_pr q hq).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero hs_ne,
      ha_pr.primeFactors, ih hs_pr]
    ext q; simp

private lemma cardDistinctFactors_prod_primes {C : Finset ℕ} (hC : ∀ q ∈ C, q.Prime) :
    ArithmeticFunction.cardDistinctFactors (∏ q ∈ C, q) = C.card := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hC a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hC q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, cardDistinctFactors_mul (coprime_prod_primes ha_pr ha hs_pr),
      cardDistinctFactors_apply_prime ha_pr, ih hs_pr, Finset.card_insert_of_notMem ha, add_comm]

private lemma prod_rpow_eq {B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ B, 0 ≤ f x) (α : ℝ) :
    (∏ x ∈ B, f x) ^ α = ∏ x ∈ B, (f x) ^ α := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ x ∈ s, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha_nn (Finset.prod_nonneg hs_nn), ih hs_nn]

private lemma sum_powersetCard_succ_eq_sum_sdiff (S : Finset ℕ) (m : ℕ)
    (F : Finset ℕ → ℕ → ℝ) :
    ∑ B ∈ S.powersetCard (m + 1), ∑ a ∈ B, F (B.erase a) a =
      ∑ C ∈ S.powersetCard m, ∑ a ∈ S \ C, F C a := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨B, a⟩ hx
    rw [Finset.mem_sigma] at hx ⊢
    obtain ⟨hBS, hcard⟩ := Finset.mem_powersetCard.mp hx.1
    refine ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset a B).trans hBS, ?_⟩,
      Finset.mem_sdiff.mpr ⟨hBS hx.2, Finset.notMem_erase a B⟩⟩
    rw [Finset.card_erase_of_mem hx.2, hcard]
    omega
  · rintro ⟨B₁, a₁⟩ hx₁ ⟨B₂, a₂⟩ hx₂ h
    rw [Finset.mem_sigma] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨herase, rfl⟩
    dsimp only at hx₁ hx₂
    have hB : B₁ = B₂ := by
      rw [← Finset.insert_erase hx₁.2, herase, Finset.insert_erase hx₂.2]
    subst hB
    rfl
  · rintro ⟨C, a⟩ hy
    rw [Finset.mem_sigma] at hy
    obtain ⟨hCS, hcard⟩ := Finset.mem_powersetCard.mp hy.1
    obtain ⟨haS, haC⟩ := Finset.mem_sdiff.mp hy.2
    refine ⟨⟨insert a C, a⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨haS, hCS⟩, ?_⟩,
        Finset.mem_insert_self a C⟩
      rw [Finset.card_insert_of_notMem haC, hcard]
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Finset.erase_insert haC
  · rintro ⟨B, a⟩ _
    rfl

private lemma succ_mul_sum_powersetCard_eq (S : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x =
      ∑ A ∈ S.powersetCard j, (∏ x ∈ A, f x) * ∑ a ∈ S \ A, f a := by
  classical
  calc ((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x
      = ∑ B ∈ S.powersetCard (j + 1), ∑ a ∈ B, f a * ∏ x ∈ B.erase a, f x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hcard : B.card = j + 1 := (Finset.mem_powersetCard.mp hB).2
        calc ((j + 1 : ℕ) : ℝ) * ∏ x ∈ B, f x
            = ∑ _a ∈ B, ∏ x ∈ B, f x := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ = ∑ a ∈ B, f a * ∏ x ∈ B.erase a, f x :=
              Finset.sum_congr rfl fun a ha ↦ (Finset.mul_prod_erase B f ha).symm
    _ = ∑ A ∈ S.powersetCard j, ∑ a ∈ S \ A, f a * ∏ x ∈ A, f x :=
        sum_powersetCard_succ_eq_sum_sdiff S j fun C a ↦ f a * ∏ x ∈ C, f x
    _ = ∑ A ∈ S.powersetCard j, (∏ x ∈ A, f x) * ∑ a ∈ S \ A, f a :=
        Finset.sum_congr rfl fun A _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma factorial_mul_sum_powersetCard_le (S : Finset ℕ) {f : ℕ → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ B ∈ S.powersetCard j, ∏ x ∈ B, f x ≤
      (∑ x ∈ S, f x) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := factorial_mul_sum_powersetCard_le S hf j
    have hstep :
        ((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x ≤
          (∑ x ∈ S, f x) * ∑ A ∈ S.powersetCard j, ∏ x ∈ A, f x := by
      rw [succ_mul_sum_powersetCard_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
      have hprod_nn : 0 ≤ ∏ x ∈ A, f x := Finset.prod_nonneg fun x hx ↦ hf x (hAS hx)
      rw [mul_comm (∑ x ∈ S, f x)]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ ↦ hf x hx) hprod_nn
    have hfac_nn : (0 : ℝ) ≤ (j.factorial : ℝ) := by positivity
    have hP_nn : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg hf
    calc (((j + 1).factorial : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x
        = (j.factorial : ℝ) *
            (((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (j.factorial : ℝ) * ((∑ x ∈ S, f x) * ∑ A ∈ S.powersetCard j, ∏ x ∈ A, f x) :=
          mul_le_mul_of_nonneg_left hstep hfac_nn
      _ = (∑ x ∈ S, f x) * ((j.factorial : ℝ) * ∑ A ∈ S.powersetCard j, ∏ x ∈ A, f x) := by ring
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ j := mul_le_mul_of_nonneg_left ih hP_nn
      _ = (∑ x ∈ S, f x) ^ (j + 1) := (pow_succ' _ _).symm

private lemma sum_powersetCard_mul_sum_mem_le (S : Finset ℕ) {f : ℕ → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (m : ℕ) :
    ∑ A ∈ S.powersetCard (m + 1), (∏ x ∈ A, f x) * ∑ a ∈ A, f a ≤
      (∑ x ∈ S, (f x) ^ 2) * ∑ C ∈ S.powersetCard m, ∏ x ∈ C, f x := by
  classical
  have hlhs :
      ∑ A ∈ S.powersetCard (m + 1), (∏ x ∈ A, f x) * ∑ a ∈ A, f a =
        ∑ A ∈ S.powersetCard (m + 1), ∑ a ∈ A, (f a) ^ 2 * ∏ x ∈ A.erase a, f x := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.mul_prod_erase A f ha]
    ring
  rw [hlhs, sum_powersetCard_succ_eq_sum_sdiff S m fun C a ↦ (f a) ^ 2 * ∏ x ∈ C, f x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hCS : C ⊆ S := (Finset.mem_powersetCard.mp hC).1
  have hprod_nn : 0 ≤ ∏ x ∈ C, f x := Finset.prod_nonneg fun x hx ↦ hf x (hCS hx)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _) hprod_nn

private lemma pow_sub_factorial_mul_sum_powersetCard_le (S : Finset ℕ) {f : ℕ → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∀ j : ℕ, 2 ≤ j →
      (∑ x ∈ S, f x) ^ j - (j.factorial : ℝ) * ∑ B ∈ S.powersetCard j, ∏ x ∈ B, f x ≤
        (j.choose 2 : ℝ) * (∑ x ∈ S, (f x) ^ 2) * (∑ x ∈ S, f x) ^ (j - 2) := by
  set P₁ := ∑ x ∈ S, f x
  set P₂ := ∑ x ∈ S, (f x) ^ 2
  have hP₁_nn : 0 ≤ P₁ := Finset.sum_nonneg hf
  have hP₂_nn : 0 ≤ P₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrec : ∀ m : ℕ,
      P₁ * (((m + 1).factorial : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (m + 1), ∏ x ∈ A, f x -
          (((m + 2).factorial : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (m + 2), ∏ x ∈ B, f x ≤
        ((m + 1 : ℕ) : ℝ) * P₂ * P₁ ^ m := by
    intro m
    have hsplit :
        ((m + 2 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (m + 2), ∏ x ∈ B, f x =
          P₁ * (∑ A ∈ S.powersetCard (m + 1), ∏ x ∈ A, f x) -
            ∑ A ∈ S.powersetCard (m + 1), (∏ x ∈ A, f x) * ∑ a ∈ A, f a := by
      rw [succ_mul_sum_powersetCard_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hsdiff : ∑ a ∈ S \ A, f a = P₁ - ∑ a ∈ A, f a :=
        eq_sub_of_add_eq (Finset.sum_sdiff (Finset.mem_powersetCard.mp hA).1)
      rw [hsdiff]; ring
    have hmul_rem :
        (((m + 1).factorial : ℕ) : ℝ) *
            ∑ A ∈ S.powersetCard (m + 1), (∏ x ∈ A, f x) * ∑ a ∈ A, f a ≤
          ((m + 1 : ℕ) : ℝ) * P₂ * P₁ ^ m := by
      calc (((m + 1).factorial : ℕ) : ℝ) *
              ∑ A ∈ S.powersetCard (m + 1), (∏ x ∈ A, f x) * ∑ a ∈ A, f a
          ≤ (((m + 1).factorial : ℕ) : ℝ) * (P₂ * ∑ C ∈ S.powersetCard m, ∏ x ∈ C, f x) :=
            mul_le_mul_of_nonneg_left (sum_powersetCard_mul_sum_mem_le S hf m) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * P₂ *
              ((m.factorial : ℝ) * ∑ C ∈ S.powersetCard m, ∏ x ∈ C, f x) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ ((m + 1 : ℕ) : ℝ) * P₂ * P₁ ^ m :=
            mul_le_mul_of_nonneg_left (factorial_mul_sum_powersetCard_le S hf m) (by positivity)
    have hfact2 :
        (((m + 2).factorial : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (m + 2), ∏ x ∈ B, f x =
          (((m + 1).factorial : ℕ) : ℝ) *
            (((m + 2 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (m + 2), ∏ x ∈ B, f x) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfact2, hsplit]; linarith
  refine Nat.le_induction ?_ ?_
  · have h1 : ∑ A ∈ S.powersetCard 1, ∏ x ∈ A, f x = P₁ := by
      rw [Finset.powersetCard_one, Finset.sum_map]; simp [P₁]
    have h0 := hrec 0; rw [h1] at h0; norm_num at h0 ⊢; linarith
  · intro k hk ih
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmul :
        P₁ ^ (m + 2) - P₁ * (((m + 1).factorial : ℕ) : ℝ) *
            ∑ A ∈ S.powersetCard (m + 1), ∏ x ∈ A, f x ≤
          ((m + 1).choose 2 : ℝ) * P₂ * P₁ ^ m := by
      have hpow : P₁ * P₁ ^ (m + 1 - 2) = P₁ ^ m := by
        rw [← pow_succ', show m + 1 - 2 + 1 = m by omega]
      calc P₁ ^ (m + 2) - P₁ * (((m + 1).factorial : ℕ) : ℝ) *
              ∑ A ∈ S.powersetCard (m + 1), ∏ x ∈ A, f x
          = P₁ * (P₁ ^ (m + 1) - (((m + 1).factorial : ℕ) : ℝ) *
              ∑ A ∈ S.powersetCard (m + 1), ∏ x ∈ A, f x) := by
            rw [pow_succ' P₁ (m + 1)]; ring
        _ ≤ P₁ * (((m + 1).choose 2 : ℝ) * P₂ * P₁ ^ (m + 1 - 2)) :=
            mul_le_mul_of_nonneg_left ih hP₁_nn
        _ = ((m + 1).choose 2 : ℝ) * P₂ * P₁ ^ m := by rw [← hpow]; ring
    have hchoose : ((m + 2).choose 2 : ℝ) = ((m + 1).choose 2 : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
        (m + 2).choose 2 = (m + 1).choose 2 + (m + 1))
    rw [show m + 1 + 1 = m + 2 by omega, Nat.add_sub_cancel, hchoose]
    linarith [hrec m]

private lemma sum_powersetCard_ge_seven_eighths (S : Finset ℕ) {f : ℕ → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) {j : ℕ} (hj1 : 1 ≤ j) {A' : ℝ}
    (hP₁_pos : 0 < ∑ x ∈ S, f x) (hjP₁ : (j : ℝ) ≤ 2 * A' * ∑ x ∈ S, f x)
    (hP₂ : ∑ x ∈ S, (f x) ^ 2 ≤ 1 / (16 * A' ^ 2)) (hA' : 0 < A') :
    (7 / 8 : ℝ) * ((∑ x ∈ S, f x) ^ j / (j.factorial : ℝ)) ≤
      ∑ B ∈ S.powersetCard j, ∏ x ∈ B, f x := by
  set P₁ := ∑ x ∈ S, f x
  set P₂ := ∑ x ∈ S, (f x) ^ 2
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · have h1 : ∑ B ∈ S.powersetCard 1, ∏ x ∈ B, f x = P₁ := by
      rw [Finset.powersetCard_one, Finset.sum_map]; simp [P₁]
    rw [h1]; norm_num; linarith
  · have hdiag := pow_sub_factorial_mul_sum_powersetCard_le S hf j hj2
    have hch_le : (j.choose 2 : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by
      have hnat : 2 * j.choose 2 ≤ j * j := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j |>.two_dvd)]
        exact Nat.mul_le_mul_left j (Nat.sub_le j 1)
      have : (2 : ℝ) * (j.choose 2 : ℝ) ≤ (j : ℝ) * (j : ℝ) := by exact_mod_cast hnat
      linarith [sq (j : ℝ)]
    have hP₂_nn : 0 ≤ P₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hj_sq : (j : ℝ) ^ 2 ≤ 4 * A' ^ 2 * P₁ ^ 2 := by
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg j) hjP₁ 2,
        show (2 * A' * P₁) ^ 2 = 4 * A' ^ 2 * P₁ ^ 2 by ring]
    have hcoeff : (j.choose 2 : ℝ) * P₂ ≤ (1 / 8 : ℝ) * P₁ ^ 2 := by
      calc (j.choose 2 : ℝ) * P₂
          ≤ ((j : ℝ) ^ 2 / 2) * (1 / (16 * A' ^ 2)) :=
            mul_le_mul hch_le hP₂ hP₂_nn (by positivity)
        _ ≤ ((4 * A' ^ 2 * P₁ ^ 2) / 2) * (1 / (16 * A' ^ 2)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_sq zero_le_two)
              (by positivity)
        _ = (1 / 8 : ℝ) * P₁ ^ 2 := by field_simp [hA'.ne']; ring
    have hpow : P₁ ^ 2 * P₁ ^ (j - 2) = P₁ ^ j := by
      rw [← pow_add, show 2 + (j - 2) = j by omega]
    have hbound : (j.choose 2 : ℝ) * P₂ * P₁ ^ (j - 2) ≤ (1 / 8 : ℝ) * P₁ ^ j := by
      calc (j.choose 2 : ℝ) * P₂ * P₁ ^ (j - 2)
          ≤ ((1 / 8 : ℝ) * P₁ ^ 2) * P₁ ^ (j - 2) :=
            mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hP₁_pos.le (j - 2))
        _ = (1 / 8 : ℝ) * P₁ ^ j := by rw [← hpow]; ring
    rw [mul_div_assoc', div_le_iff₀ hfac_pos]; linarith

/-! ### Prime counting, Mertens tail, and Rankin overflow bounds -/

private lemma exists_primeCounting_two_sided :
    ∃ T₁ : ℝ, 3 ≤ T₁ ∧ ∀ t : ℝ, T₁ ≤ t →
      (1 / 2 : ℝ) * (t / Real.log t) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ 2 * (t / Real.log t) := by
  have hden_ne : ∀ᶠ t : ℝ in atTop, t / Real.log t ≠ 0 := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have hlog : 0 < Real.log t := Real.log_pos (by linarith)
    positivity
  have hlim : Tendsto (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t))
      atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp primeCounting_floor_isEquivalent_div_log
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  refine ⟨max M 3, le_max_right M 3, fun t ht ↦ ?_⟩
  have ht3 : 3 ≤ t := (le_max_right M 3).trans ht
  have hden_pos : 0 < t / Real.log t := div_pos (by linarith) (Real.log_pos (by linarith))
  have hdist := (hM t ((le_max_left M 3).trans ht)).le
  rw [Real.dist_eq, abs_le] at hdist
  exact ⟨(le_div_iff₀ hden_pos).mp (by linarith), (div_le_iff₀ hden_pos).mp (by linarith)⟩

private lemma card_primes_Ioc_eq_primeCounting_sub {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hab, (Nat.mem_primesLE.mp hp).2⟩
  have hsdiff : Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
    ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨hpb, hp⟩, hna⟩ ↦ ⟨⟨by by_contra hle; exact hna ⟨by omega, hp⟩, hpb⟩, hp⟩,
      fun ⟨⟨hap, hpb⟩, hp⟩ ↦ ⟨⟨hpb, hp⟩, fun h ↦ by omega⟩⟩
  have hcard : ∀ n : ℕ, (Nat.primesLE n).card = Nat.primeCounting n := fun n ↦ by
    rw [Nat.primesLE, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.primesBelow_eq_filter_range]
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub, hcard, hcard]

private lemma sum_inv_sq_prime_gt_le {K₀ N : ℕ} (hK₀ : Real.exp 1 < (K₀ : ℝ)) :
    ∑ p ∈ (Finset.Icc (K₀ + 1) N).filter Nat.Prime, ((p : ℝ)⁻¹) ^ 2 ≤ 8 / (K₀ : ℝ) := by
  set S := (Finset.Icc (K₀ + 1) N).filter Nat.Prime
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := (Real.exp_pos 1).trans hK₀
  have hlogK₀ : 1 < Real.log (K₀ : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hK₀
  have hlog4 : Real.log 4 < 2 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
  have hterm : ∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2 =
      ∑ p ∈ S, if p.Prime ∧ (K₀ : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    have hgt : (K₀ : ℝ) < (p : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hIcc).1; omega : K₀ < p)
    rw [ite_eq_left ⟨hpr, hgt⟩, inv_pow, one_div]
  have htsum_ge := (EulerProduct.summable_prime_gt_one_div_sq (K₀ : ℝ)).sum_le_tsum S
    fun _ _ ↦ by split_ifs <;> positivity
  have htail := EulerProduct.tsum_prime_gt_one_div_sq_le hK₀
  have hfrac : 4 * Real.log 4 / ((K₀ : ℝ) * Real.log (K₀ : ℝ)) ≤ 8 / (K₀ : ℝ) := by
    calc 4 * Real.log 4 / ((K₀ : ℝ) * Real.log (K₀ : ℝ))
        ≤ 4 * 2 / ((K₀ : ℝ) * 1) := div_le_div₀ (by norm_num) (by linarith) (by positivity)
          (by nlinarith)
      _ = 8 / (K₀ : ℝ) := by ring
  linarith

private lemma mertensSecondSum_sub_eq_sum_Icc {K₀ : ℕ} {z₀ : ℝ} (hK₀ : K₀ ≤ ⌊z₀⌋₊) :
    EulerProduct.mertensSecondSum z₀ - EulerProduct.mertensSecondSum (K₀ : ℝ) =
      ∑ p ∈ (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
  rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq, Nat.floor_natCast]
  have hsub : Nat.primesLE K₀ ⊆ Nat.primesLE ⌊z₀⌋₊ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hK₀, (Nat.mem_primesLE.mp hp).2⟩
  have hsdiff : Nat.primesLE ⌊z₀⌋₊ \ Nat.primesLE K₀ =
      (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hpz, hp⟩, hna⟩ ↦ ⟨⟨by by_contra hle; exact hna ⟨by omega, hp⟩, hpz⟩, hp⟩,
      fun ⟨⟨hkp, hpz⟩, hp⟩ ↦ ⟨⟨hpz, hp⟩, fun h ↦ by omega⟩⟩
  have hdiff := Finset.sum_sdiff (f := fun p : ℕ ↦ 1 / (p : ℝ)) hsub
  rw [hsdiff] at hdiff
  have heq : ∑ p ∈ (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime, 1 / (p : ℝ) =
      ∑ p ∈ (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ one_div _
  linarith

private lemma exp_rankin_factor_le_eighth {A' : ℝ} (hA' : 1 ≤ A') :
    Real.exp (-10 * A') * Real.exp (2 * A' * Real.exp 1) ≤ 1 / 8 := by
  rw [← Real.exp_add]
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_natCast_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two he_ge2 4)
  calc Real.exp (-10 * A' + 2 * A' * Real.exp 1)
      ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
    _ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hexp4
    _ ≤ 1 / 8 := by norm_num

private lemma rankin_weight_sum_le {K₀ : ℕ} {z₀ : ℝ} (hz₀ : 3 ≤ z₀) :
    let S := (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime
    ∑ p ∈ S, (p : ℝ) ^ (1 / Real.log z₀) * (p : ℝ)⁻¹ ≤ (∑ p ∈ S, (p : ℝ)⁻¹) + Real.exp 1 := by
  intro S
  have hz₀_pos : 0 < z₀ := by linarith
  have hlogz₀_pos : 0 < Real.log z₀ := Real.log_pos (by linarith)
  set α : ℝ := 1 / Real.log z₀
  have hα_pos : 0 < α := div_pos zero_lt_one hlogz₀_pos
  have hpt : ∀ p ∈ S,
      (p : ℝ) ^ α * (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ + Real.exp 1 * α * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_le_z₀ : (p : ℝ) ≤ z₀ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hz₀_pos.le)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log z₀ := Real.log_le_log hp_pos hp_le_z₀
    have hu1 : α * Real.log (p : ℝ) ≤ 1 := by
      simp only [α, one_div]; exact (inv_mul_le_iff₀ hlogz₀_pos).mpr (by linarith)
    have hexp := exp_le_one_add_exp_one_mul (mul_nonneg hα_pos.le hlogp_nn) hu1
    calc (p : ℝ) ^ α * (p : ℝ)⁻¹
        = Real.exp (α * Real.log (p : ℝ)) * (p : ℝ)⁻¹ := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) α]
      _ ≤ (1 + Real.exp 1 * (α * Real.log (p : ℝ))) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hp_pos.le)
      _ = (p : ℝ)⁻¹ + Real.exp 1 * α * (Real.log (p : ℝ) / (p : ℝ)) := by
          rw [div_eq_mul_inv]; ring
  have hsub : S ⊆ (Finset.Icc 1 ⌊z₀⌋₊).filter Nat.Prime := fun p hp ↦ by
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_Icc.mp hIcc).2⟩, hpr⟩
  have hmert1 : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log z₀ := by
    have hfl2 : 2 ≤ ⌊z₀⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hfl_pos : (0 : ℝ) < (⌊z₀⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊z₀⌋₊)
    calc ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)
        ≤ mertensFirstSum ⌊z₀⌋₊ := by
          rw [mertensFirstSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
              (Nat.cast_nonneg p)
      _ ≤ Real.log (⌊z₀⌋₊ : ℝ) := mertensFirstSum_le_log hfl2
      _ ≤ Real.log z₀ := Real.log_le_log hfl_pos (Nat.floor_le hz₀_pos.le)
  calc ∑ p ∈ S, (p : ℝ) ^ α * (p : ℝ)⁻¹
      ≤ ∑ p ∈ S, ((p : ℝ)⁻¹ + Real.exp 1 * α * (Real.log (p : ℝ) / (p : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = (∑ p ∈ S, (p : ℝ)⁻¹) + Real.exp 1 * α * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ p ∈ S, (p : ℝ)⁻¹) + Real.exp 1 * α * Real.log z₀ := by gcongr
    _ = (∑ p ∈ S, (p : ℝ)⁻¹) + Real.exp 1 := by
        simp only [α, one_div]; field_simp [hlogz₀_pos.ne']

private lemma rankin_overflow_le {A' x : ℝ} {K₀ j : ℕ}
    (hA' : 1 ≤ A') (hx1 : 1 < x) (hK₀_le : (K₀ : ℝ) + 1 ≤ x ^ (1 / (30 * A')))
    (hK₀_ge : 2 ≤ K₀)
    (hP₁_pos : 0 < ∑ p ∈ (Finset.Icc (K₀ + 1) ⌊x ^ (1 / (30 * A'))⌋₊).filter Nat.Prime, (p : ℝ)⁻¹)
    (hjP₁ : (j : ℝ) ≤ 2 * A' *
      ∑ p ∈ (Finset.Icc (K₀ + 1) ⌊x ^ (1 / (30 * A'))⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) :
    let z₀ := x ^ (1 / (30 * A'))
    let y := x ^ (1 / 3 : ℝ)
    let S := (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime
    let P₁ := ∑ p ∈ S, (p : ℝ)⁻¹
    ∑ B ∈ (S.powersetCard j).filter (fun B ↦ y < ((∏ p ∈ B, p : ℕ) : ℝ)),
        (∏ p ∈ B, (p : ℝ))⁻¹ ≤
      (1 / 8 : ℝ) * (P₁ ^ j / (j.factorial : ℝ)) := by
  intro z₀ y S P₁
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hz₀_ge3 : 3 ≤ z₀ := by
    linarith [show (2 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀_ge]
  have hlogz₀_eq : Real.log z₀ = Real.log x / (30 * A') := by
    simp only [z₀]; rw [Real.log_rpow hx0]; ring
  have hlogz₀_pos : 0 < Real.log z₀ := Real.log_pos (by linarith)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  set α : ℝ := 1 / Real.log z₀
  have hα_pos : 0 < α := div_pos zero_lt_one hlogz₀_pos
  have hy_rpow_neg : y ^ (-α) = Real.exp (-10 * A') := by
    have hlogy : Real.log y = Real.log x / 3 := by simp only [y]; rw [Real.log_rpow hx0]; ring
    have hα_eq : α = 30 * A' / Real.log x := by
      simp only [α, hlogz₀_eq]; field_simp [show A' ≠ 0 by linarith, hlogx_pos.ne']
    rw [Real.rpow_def_of_pos hy_pos, hlogy, hα_eq]; congr 1; field_simp [hlogx_pos.ne']; ring
  set S_bad := (S.powersetCard j).filter (fun B ↦ y < ((∏ p ∈ B, p : ℕ) : ℝ))
  let g : ℕ → ℝ := fun p ↦ (p : ℝ) ^ α * (p : ℝ)⁻¹
  have hg_nn : ∀ p ∈ S, 0 ≤ g p := fun p hp ↦ by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact mul_nonneg (Real.rpow_nonneg hp0.le α) (inv_nonneg.mpr hp0.le)
  have hrankin_step :
      ∑ B ∈ S_bad, (∏ p ∈ B, (p : ℝ))⁻¹ ≤
        Real.exp (-10 * A') * ∑ B ∈ S.powersetCard j, ∏ p ∈ B, g p := by
    calc ∑ B ∈ S_bad, (∏ p ∈ B, (p : ℝ))⁻¹
        ≤ ∑ B ∈ S_bad, Real.exp (-10 * A') * ∏ p ∈ B, g p := by
          refine Finset.sum_le_sum fun B hB ↦ ?_
          obtain ⟨hBp, hBy⟩ := Finset.mem_filter.mp hB
          have hBS : B ⊆ S := (Finset.mem_powersetCard.mp hBp).1
          rw [show ((∏ p ∈ B, p : ℕ) : ℝ) = ∏ p ∈ B, (p : ℝ) by push_cast; rfl] at hBy
          have hb_pos : 0 < ∏ p ∈ B, (p : ℝ) :=
            Finset.prod_pos fun p hp ↦ by exact_mod_cast (Finset.mem_filter.mp (hBS hp)).2.pos
          have h1_le : 1 ≤ Real.exp (-10 * A') * (∏ p ∈ B, (p : ℝ)) ^ α := by
            rw [← hy_rpow_neg]
            have hmul := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hy_pos.le hBy.le hα_pos.le) (Real.rpow_nonneg hy_pos.le (-α))
            rwa [← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero] at hmul
          have hprod_g : (∏ p ∈ B, (p : ℝ)) ^ α * (∏ p ∈ B, (p : ℝ))⁻¹ = ∏ p ∈ B, g p := by
            rw [prod_rpow_eq
                (fun p hp ↦ by exact_mod_cast (Finset.mem_filter.mp (hBS hp)).2.pos.le) α,
              ← Finset.prod_inv_distrib _, ← Finset.prod_mul_distrib]
          calc (∏ p ∈ B, (p : ℝ))⁻¹
              = 1 * (∏ p ∈ B, (p : ℝ))⁻¹ := (one_mul _).symm
            _ ≤ (Real.exp (-10 * A') * (∏ p ∈ B, (p : ℝ)) ^ α) * (∏ p ∈ B, (p : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right h1_le (inv_nonneg.mpr hb_pos.le)
            _ = Real.exp (-10 * A') * ∏ p ∈ B, g p := by rw [← hprod_g]; ring
      _ = Real.exp (-10 * A') * ∑ B ∈ S_bad, ∏ p ∈ B, g p := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-10 * A') * ∑ B ∈ S.powersetCard j, ∏ p ∈ B, g p :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun B hB _ ↦
              Finset.prod_nonneg fun p hp ↦ hg_nn p ((Finset.mem_powersetCard.mp hB).1 hp))
            (Real.exp_pos _).le
  have hsum_g_le : ∑ p ∈ S, g p ≤ P₁ + Real.exp 1 := rankin_weight_sum_le hz₀_ge3
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hP₁_ne : P₁ ≠ 0 := hP₁_pos.ne'
  have hpow_g : (∑ p ∈ S, g p) ^ j ≤ Real.exp (2 * A' * Real.exp 1) * P₁ ^ j := by
    have hsplit : P₁ + Real.exp 1 = P₁ * (1 + Real.exp 1 / P₁) := by field_simp [hP₁_ne]
    calc (∑ p ∈ S, g p) ^ j
        ≤ (P₁ + Real.exp 1) ^ j := pow_le_pow_left₀ (Finset.sum_nonneg hg_nn) hsum_g_le j
      _ = P₁ ^ j * (1 + Real.exp 1 / P₁) ^ j := by rw [hsplit, mul_pow]
      _ ≤ P₁ ^ j * (Real.exp (Real.exp 1 / P₁)) ^ j :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.exp 1 / P₁)])
              j) (pow_nonneg hP₁_pos.le j)
      _ = Real.exp ((j : ℝ) * (Real.exp 1 / P₁)) * P₁ ^ j := by
          rw [← Real.exp_natCast_mul, mul_comm]
      _ ≤ Real.exp (2 * A' * Real.exp 1) * P₁ ^ j := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hP₁_pos.le j)
          calc (j : ℝ) * (Real.exp 1 / P₁)
              ≤ (2 * A' * P₁) * (Real.exp 1 / P₁) := mul_le_mul_of_nonneg_right hjP₁ (by positivity)
            _ = 2 * A' * Real.exp 1 := by field_simp [hP₁_ne]
  have hsum_le : ∑ B ∈ S.powersetCard j, ∏ p ∈ B, g p ≤
      Real.exp (2 * A' * Real.exp 1) * (P₁ ^ j / (j.factorial : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hfac_pos, mul_comm]
    exact (factorial_mul_sum_powersetCard_le S hg_nn j).trans hpow_g
  calc ∑ B ∈ S_bad, (∏ p ∈ B, (p : ℝ))⁻¹
      ≤ Real.exp (-10 * A') * ∑ B ∈ S.powersetCard j, ∏ p ∈ B, g p := hrankin_step
    _ ≤ Real.exp (-10 * A') * (Real.exp (2 * A' * Real.exp 1) * (P₁ ^ j / (j.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = (Real.exp (-10 * A') * Real.exp (2 * A' * Real.exp 1)) * (P₁ ^ j / (j.factorial : ℝ)) := by
        ring
    _ ≤ (1 / 8 : ℝ) * (P₁ ^ j / (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (exp_rankin_factor_le_eighth hA') (by positivity)

private lemma squarefreeCardDistinctFactorsCount_ge_sum_good {x y z₀ : ℝ} {K₀ k : ℕ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz₀0 : 0 ≤ z₀) (hz₀y : z₀ ≤ y) (hk2 : 2 ≤ k) :
    let j := k - 1
    let S := (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime
    let S_good := (S.powersetCard j).filter (fun B ↦ ((∏ q ∈ B, q : ℕ) : ℝ) ≤ y)
    ∑ B ∈ S_good,
        (((Finset.Ioc ⌊y⌋₊ ⌊x / ((∏ q ∈ B, q : ℕ) : ℝ)⌋₊).filter Nat.Prime).card : ℝ) ≤
      (squarefreeCardDistinctFactorsCount k x : ℝ) := by
  classical
  intro j S S_good
  set M_k := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = k)
  let P_B : Finset ℕ → Finset ℕ := fun B ↦
    (Finset.Ioc ⌊y⌋₊ ⌊x / ((∏ q ∈ B, q : ℕ) : ℝ)⌋₊).filter Nat.Prime
  set Ω := S_good.sigma P_B
  let mulMap : (Σ _ : Finset ℕ, ℕ) → ℕ := fun u ↦ (∏ q ∈ u.1, q) * u.2
  have hlt : ∀ u ∈ Ω, ∀ q ∈ u.1, q < u.2 := by
    rintro ⟨B, p⟩ hu q hqB
    rw [Finset.mem_sigma] at hu
    have hBS : B ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu.1).1).1
    have hqS := Finset.mem_filter.mp (hBS hqB)
    have hqz : (q : ℝ) ≤ z₀ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hqS.1).2).trans (Nat.floor_le hz₀0)
    have hyp : y < (p : ℝ) :=
      (Nat.floor_lt hy0).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu.2).1).1
    exact_mod_cast hqz.trans_lt (hz₀y.trans_lt hyp)
  have hprimes : ∀ u ∈ Ω, ∀ q ∈ insert u.2 u.1, q.Prime := by
    rintro ⟨B, p⟩ hu q hq
    rw [Finset.mem_sigma] at hu
    rcases Finset.mem_insert.mp hq with rfl | hqB
    · exact (Finset.mem_filter.mp hu.2).2
    · have hBS : B ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu.1).1).1
      exact (Finset.mem_filter.mp (hBS hqB)).2
  have hnotmem : ∀ u ∈ Ω, u.2 ∉ u.1 := fun u hu hmem ↦ (hlt u hu u.2 hmem).false
  have hmap_eq : ∀ u ∈ Ω, mulMap u = ∏ q ∈ insert u.2 u.1, q := fun u hu ↦ by
    simp only [mulMap]
    rw [Finset.prod_insert (hnotmem u hu), mul_comm]
  have hmaps : ∀ u ∈ Ω, mulMap u ∈ M_k := by
    rintro ⟨B, p⟩ hu
    have hu' := hu
    rw [Finset.mem_sigma] at hu'
    have hB_card : B.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu'.1).1).2
    have hBS : B ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu'.1).1).1
    have hb_pos : 0 < ∏ q ∈ B, q :=
      Finset.prod_pos fun q hq ↦ (Finset.mem_filter.mp (hBS hq)).2.pos
    have hp_pr : p.Prime := (Finset.mem_filter.mp hu'.2).2
    have hp_le : p ≤ ⌊x / ((∏ q ∈ B, q : ℕ) : ℝ)⌋₊ :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu'.2).1).2
    have hdiv_nn : 0 ≤ x / ((∏ q ∈ B, q : ℕ) : ℝ) := div_nonneg hx0 (Nat.cast_nonneg _)
    have hbp_le_x : ((∏ q ∈ B, q) * p : ℝ) ≤ x := by
      have hp_real : (p : ℝ) ≤ x / ((∏ q ∈ B, q : ℕ) : ℝ) :=
        (Nat.le_floor_iff hdiv_nn).mp hp_le
      have hb_rpos : (0 : ℝ) < ((∏ q ∈ B, q : ℕ) : ℝ) := by exact_mod_cast hb_pos
      have hmul := mul_le_mul_of_nonneg_left hp_real hb_rpos.le
      rw [mul_div_cancel₀ _ hb_rpos.ne'] at hmul
      exact_mod_cast hmul
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hb_pos hp_pr.pos, ?_⟩, ?_, ?_⟩
    · exact (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hbp_le_x)
    · rw [hmap_eq ⟨B, p⟩ hu]
      exact squarefree_prod_primes (hprimes ⟨B, p⟩ hu)
    · rw [hmap_eq ⟨B, p⟩ hu, cardDistinctFactors_prod_primes (hprimes ⟨B, p⟩ hu),
        Finset.card_insert_of_notMem (hnotmem ⟨B, p⟩ hu), hB_card]
      omega
  have hinj : Set.InjOn mulMap (Ω : Set (Σ _ : Finset ℕ, ℕ)) := by
    rintro ⟨B₁, p₁⟩ hu₁ ⟨B₂, p₂⟩ hu₂ heq
    rw [Finset.mem_coe] at hu₁ hu₂
    have hpf : insert p₁ B₁ = insert p₂ B₂ := by
      rw [← primeFactors_prod_primes (hprimes ⟨B₁, p₁⟩ hu₁),
        ← primeFactors_prod_primes (hprimes ⟨B₂, p₂⟩ hu₂),
        ← hmap_eq ⟨B₁, p₁⟩ hu₁, ← hmap_eq ⟨B₂, p₂⟩ hu₂, heq]
    have hp₁_le : p₁ ≤ p₂ := by
      have hmem : p₁ ∈ insert p₂ B₂ := hpf ▸ Finset.mem_insert_self p₁ B₁
      rcases Finset.mem_insert.mp hmem with rfl | hB₂
      · exact le_rfl
      · exact (hlt ⟨B₂, p₂⟩ hu₂ p₁ hB₂).le
    have hp₂_le : p₂ ≤ p₁ := by
      have hmem : p₂ ∈ insert p₁ B₁ := hpf.symm ▸ Finset.mem_insert_self p₂ B₂
      rcases Finset.mem_insert.mp hmem with rfl | hB₁
      · exact le_rfl
      · exact (hlt ⟨B₁, p₁⟩ hu₁ p₂ hB₁).le
    have hp_eq : p₁ = p₂ := le_antisymm hp₁_le hp₂_le
    subst hp_eq
    have hnm₁ : p₁ ∉ B₁ := hnotmem ⟨B₁, p₁⟩ hu₁
    have hnm₂ : p₁ ∉ B₂ := hnotmem ⟨B₂, p₁⟩ hu₂
    have hB_eq : B₁ = B₂ := by
      rw [← Finset.erase_insert hnm₁, hpf, Finset.erase_insert hnm₂]
    subst hB_eq
    rfl
  have hcard_le : Ω.card ≤ M_k.card := Finset.card_le_card_of_injOn mulMap hmaps hinj
  rw [Finset.card_sigma] at hcard_le
  rw [squarefreeCardDistinctFactorsCount_def]
  exact_mod_cast hcard_le

private lemma prime_interval_card_ge_quarter {x T₁ : ℝ} {b : ℕ}
    (hT₁ : ∀ t : ℝ, T₁ ≤ t →
      (1 / 2 : ℝ) * (t / Real.log t) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ 2 * (t / Real.log t))
    (hx1 : 1 < x) (hy_ge_T₁ : T₁ ≤ x ^ (1 / 3 : ℝ)) (hy_ge_24 : 24 ≤ x ^ (1 / 3 : ℝ))
    (hb_pos : 0 < b) (hb_le : (b : ℝ) ≤ x ^ (1 / 3 : ℝ)) :
    (1 / 4 : ℝ) * (x / Real.log x) * (b : ℝ)⁻¹ ≤
      (((Finset.Ioc ⌊x ^ (1 / 3 : ℝ)⌋₊ ⌊x / (b : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
  set y : ℝ := x ^ (1 / 3 : ℝ)
  set t : ℝ := x / (b : ℝ)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hy_pos : 0 < y := by linarith
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
  have hy_cube : y ^ 3 = x := by
    simp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx0.le]
    norm_num
  have ht_ge_y2 : y ^ 2 ≤ t := by
    have h1 : y ^ 2 = x / y := by
      rw [eq_div_iff hy_pos.ne']
      linarith [show y ^ 2 * y = y ^ 3 by ring]
    rw [h1]
    exact div_le_div_of_nonneg_left hx0.le hb_rpos hb_le
  have ht_ge_24y : 24 * y ≤ t := by nlinarith only [hy_ge_24, ht_ge_y2]
  have ht_ge_T₁ : T₁ ≤ t := by nlinarith only [hy_ge_T₁, ht_ge_24y, hy_pos]
  have ht_le_x : t ≤ x := div_le_self hx0.le hb_ge1
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogt_le : Real.log t ≤ Real.log x := Real.log_le_log (by linarith) ht_le_x
  have hpi_t : (1 / 2 : ℝ) * (t / Real.log x) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by linarith) hlogt_pos hlogt_le) (by norm_num)).trans
      (hT₁ t ht_ge_T₁).1
  have hlogy : Real.log y = Real.log x / 3 := by
    simp only [y]; rw [Real.log_rpow hx0]; ring
  have hpi_y : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 6 * (y / Real.log x) := by
    calc (Nat.primeCounting ⌊y⌋₊ : ℝ)
        ≤ 2 * (y / Real.log y) := (hT₁ y hy_ge_T₁).2
      _ = 6 * (y / Real.log x) := by rw [hlogy]; field_simp [hlogx_pos.ne']; ring
  have hfl_le : ⌊y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (by linarith)
  have hpi_le : Nat.primeCounting ⌊y⌋₊ ≤ Nat.primeCounting ⌊t⌋₊ :=
    Nat.monotone_primeCounting hfl_le
  rw [card_primes_Ioc_eq_primeCounting_sub hfl_le, Nat.cast_sub hpi_le]
  have ht_div : (x / Real.log x) * (b : ℝ)⁻¹ = t / Real.log x := by
    simp only [t]; field_simp [hlogx_pos.ne', hb_rpos.ne']
  have h6y_le : 6 * (y / Real.log x) ≤ (1 / 4 : ℝ) * (t / Real.log x) := by
    have h1 := div_le_div_of_nonneg_right ht_ge_24y hlogx_pos.le
    linarith [show 24 * y / Real.log x = 24 * (y / Real.log x) by ring]
  linarith only [hpi_t, hpi_y, ht_div, h6y_le]

private lemma mertens_pow_lower_bound {A' x : ℝ} {K₀ j : ℕ}
    (hA'_ge1 : 1 ≤ A') (hK₀_ge132 : 132 ≤ K₀) (hK₀_gt_e : Real.exp 1 < (K₀ : ℝ))
    (hx1 : 1 < x) (hz₀_ge : (K₀ : ℝ) + 1 ≤ x ^ (1 / (30 * A')))
    (hll_pos : 0 < Real.log (Real.log x))
    (hll_ge_2C₁ : 2 * (Real.log (30 * A') + |EulerProduct.meisselMertensConstant| + 15 +
      EulerProduct.mertensSecondSum (K₀ : ℝ)) ≤ Real.log (Real.log x))
    (hjA' : (j : ℝ) ≤ A' * Real.log (Real.log x)) :
    let C₁ := Real.log (30 * A') + |EulerProduct.meisselMertensConstant| + 15 +
      EulerProduct.mertensSecondSum (K₀ : ℝ)
    let P₁ := ∑ p ∈ (Finset.Icc (K₀ + 1) ⌊x ^ (1 / (30 * A'))⌋₊).filter Nat.Prime, (p : ℝ)⁻¹
    0 < P₁ ∧ (j : ℝ) ≤ 2 * A' * P₁ ∧
      Real.exp (-2 * A' * C₁) * (Real.log (Real.log x)) ^ j ≤ P₁ ^ j := by
  intro C₁ P₁
  set z₀ : ℝ := x ^ (1 / (30 * A'))
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hA'_pos : 0 < A' := by linarith
  have hC₁_pos : 0 < C₁ := by
    have h1 : 0 < Real.log (30 * A') := Real.log_pos (by linarith)
    have h2 : 0 ≤ |EulerProduct.meisselMertensConstant| := abs_nonneg _
    have h3 : 0 ≤ EulerProduct.mertensSecondSum (K₀ : ℝ) := EulerProduct.mertensSecondSum_nonneg _
    linarith
  have hK₀_le_fl : K₀ ≤ ⌊z₀⌋₊ := Nat.le_floor (by linarith)
  have hP₁_ge : Real.log (Real.log x) - C₁ ≤ P₁ := by
    have hsub_eq := mertensSecondSum_sub_eq_sum_Icc hK₀_le_fl
    have hz₀_ge2 : 2 ≤ z₀ := by
      linarith [show (132 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀_ge132]
    have hlogz₀_ge1 : 1 ≤ Real.log z₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hmert := abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz₀_ge2)
    have h15 : 15 / Real.log z₀ ≤ 15 := div_le_self (by norm_num) hlogz₀_ge1
    have hlogz₀ : Real.log z₀ = Real.log x / (30 * A') := by
      simp only [z₀]; rw [Real.log_rpow hx0]; ring
    have hllz₀ : Real.log (Real.log z₀) = Real.log (Real.log x) - Real.log (30 * A') := by
      rw [hlogz₀, Real.log_div hlogx_pos.ne' (by linarith)]
    have hB : -|EulerProduct.meisselMertensConstant| ≤ EulerProduct.meisselMertensConstant :=
      neg_abs_le _
    have hP₁_eq : P₁ = EulerProduct.mertensSecondSum z₀ -
        EulerProduct.mertensSecondSum (K₀ : ℝ) := hsub_eq.symm
    linarith [hmert.1]
  have hP₁_half : Real.log (Real.log x) / 2 ≤ P₁ := by linarith only [hP₁_ge, hll_ge_2C₁]
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_half, hll_pos]
  have hjP₁ : (j : ℝ) ≤ 2 * A' * P₁ := by nlinarith only [hjA', hP₁_half, hA'_pos]
  refine ⟨hP₁_pos, hjP₁, ?_⟩
  have hrat : Real.log (Real.log x) / P₁ ≤ Real.exp (C₁ / P₁) := by
    calc Real.log (Real.log x) / P₁
        ≤ (P₁ + C₁) / P₁ := div_le_div_of_nonneg_right (by linarith only [hP₁_ge]) hP₁_pos.le
      _ = 1 + C₁ / P₁ := by field_simp [hP₁_pos.ne']
      _ ≤ Real.exp (C₁ / P₁) := by linarith [Real.add_one_le_exp (C₁ / P₁)]
  have hpow : (Real.log (Real.log x) / P₁) ^ j ≤ Real.exp (2 * A' * C₁) := by
    calc (Real.log (Real.log x) / P₁) ^ j
        ≤ (Real.exp (C₁ / P₁)) ^ j :=
          pow_le_pow_left₀ (div_nonneg hll_pos.le hP₁_pos.le) hrat j
      _ = Real.exp ((j : ℝ) * (C₁ / P₁)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (2 * A' * C₁) := by
          refine Real.exp_le_exp.mpr ?_
          calc (j : ℝ) * (C₁ / P₁)
              ≤ (2 * A' * P₁) * (C₁ / P₁) := mul_le_mul_of_nonneg_right hjP₁ (by positivity)
            _ = 2 * A' * C₁ := by field_simp [hP₁_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hP₁_pos j)] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-2 * A' * C₁)).le
  have hcancel : Real.exp (-2 * A' * C₁) * (Real.exp (2 * A' * C₁) * P₁ ^ j) = P₁ ^ j := by
    rw [← mul_assoc, ← Real.exp_add, show -2 * A' * C₁ + 2 * A' * C₁ = 0 by ring,
      Real.exp_zero, one_mul]
  linarith only [hmul, hcancel]

/-! ### Sharpness witness and main uniform Sathe–Selberg lower bounds -/

/-- Concrete sharpness witness: there are no integers `1 ≤ m ≤ 3` with `2` distinct prime factors,
showing that the threshold `X₀` in the uniform Sathe–Selberg lower bound cannot be taken
independently of `A`. -/
theorem cardDistinctFactorsCount_two_three : cardDistinctFactorsCount 2 3 = 0 := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have h1 : cardDistinctFactors 1 = 0 := cardDistinctFactors_one
  have h2 : cardDistinctFactors 2 = 1 := cardDistinctFactors_apply_prime Nat.prime_two
  have h3 : cardDistinctFactors 3 = 1 := cardDistinctFactors_apply_prime Nat.prime_three
  have hset : (Finset.Icc 1 3).filter (fun m ↦ cardDistinctFactors m = 2) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hm1, hm3⟩
    interval_cases m <;> simp [h1, h2, h3]
  rw [cardDistinctFactorsCount_def, hfl, hset, Finset.card_empty]

/-- **Uniform Sathe–Selberg lower bound (squarefree integers)**: for every real `A > 0`, there
exist `c > 0` and `X₀ ≥ 3` such that for all `x ≥ X₀` and all integers `k` satisfying
`1 ≤ k ≤ A * log (log x)`,
$$
  \#\{1 \le m \le x : \mu^2(m) = 1,\ \omega(m) = k\}
  \ge c\, \frac{x}{\log x}\, \frac{(\log\log x)^{k - 1}}{(k - 1)!}.
$$ -/
theorem exists_satheSelberg_squarefreeCardDistinctFactorsCount_lower {A : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ A * Real.log (Real.log x) →
        c * (x / Real.log x) * (Real.log (Real.log x)) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
          (squarefreeCardDistinctFactorsCount k x : ℝ) := by
  set A' : ℝ := max A 1
  have hA'_ge1 : 1 ≤ A' := le_max_right A 1
  have hA_le_A' : A ≤ A' := le_max_left A 1
  have hA'_pos : 0 < A' := by linarith
  set K₀ : ℕ := ⌈128 * A' ^ 2⌉₊ + 4
  have hK₀_ge132 : 132 ≤ K₀ := by
    have h1 : (128 : ℝ) ≤ (⌈128 * A' ^ 2⌉₊ : ℝ) :=
      le_trans (by nlinarith only [hA'_ge1]) (Nat.le_ceil _)
    have h2 : 128 ≤ ⌈128 * A' ^ 2⌉₊ := by exact_mod_cast h1
    omega
  have hK₀_real : 128 * A' ^ 2 ≤ (K₀ : ℝ) := by
    have h1 : 128 * A' ^ 2 ≤ (⌈128 * A' ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈128 * A' ^ 2⌉₊ : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast Nat.le_add_right _ 4
    linarith
  have hK₀_gt_e : Real.exp 1 < (K₀ : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h132 : (132 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_ge132
    linarith
  set C₁ : ℝ := Real.log (30 * A') + |EulerProduct.meisselMertensConstant| + 15 +
    EulerProduct.mertensSecondSum (K₀ : ℝ)
  have hC₁_pos : 0 < C₁ := by
    have h1 : 0 < Real.log (30 * A') := Real.log_pos (by linarith)
    have h2 : 0 ≤ |EulerProduct.meisselMertensConstant| := abs_nonneg _
    have h3 : 0 ≤ EulerProduct.mertensSecondSum (K₀ : ℝ) := EulerProduct.mertensSecondSum_nonneg _
    linarith
  obtain ⟨T₁, _, hT₁⟩ := exists_primeCounting_two_sided
  set c : ℝ := (3 / 16 : ℝ) * Real.exp (-2 * A' * C₁)
  have hc_le_half : c ≤ 1 / 2 := by
    have hexp_le1 : Real.exp (-2 * A' * C₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hA'_pos, hC₁_pos])
    dsimp only [c]; linarith only [hexp_le1]
  set M_y : ℝ := max T₁ 24
  set X₀ : ℝ := max (max 3 T₁)
    (max (M_y ^ 3) (max (((K₀ : ℝ) + 1) ^ (30 * A')) (Real.exp (Real.exp (max (2 * C₁) 2)))))
  have hX₀_ge3 : 3 ≤ X₀ := (le_max_left 3 T₁).trans (le_max_left _ _)
  refine ⟨c, by positivity, X₀, hX₀_ge3, fun x hx k hk1 hkA ↦ ?_⟩
  have hx3 : 3 ≤ x := hX₀_ge3.trans hx
  have hxT₁ : T₁ ≤ x := ((le_max_right 3 T₁).trans (le_max_left _ _)).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hll_ge : max (2 * C₁) 2 ≤ Real.log (Real.log x) := by
    have hx_ee : Real.exp (Real.exp (max (2 * C₁) 2)) ≤ x :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
    have hlog1 : Real.exp (max (2 * C₁) 2) ≤ Real.log x := by
      rw [← Real.log_exp (Real.exp (max (2 * C₁) 2))]
      exact Real.log_le_log (Real.exp_pos _) hx_ee
    rw [← Real.log_exp (max (2 * C₁) 2)]
    exact Real.log_le_log (Real.exp_pos _) hlog1
  have hll_pos : 0 < Real.log (Real.log x) := by linarith [le_max_right (2 * C₁) 2]
  have hll_ge_2C₁ : 2 * C₁ ≤ Real.log (Real.log x) := (le_max_left _ _).trans hll_ge
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [squarefreeCardDistinctFactorsCount_one_eq_primeCounting]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (mul_le_mul_of_nonneg_right hc_le_half (div_nonneg hx0.le hlogx_pos.le)).trans
      (hT₁ x hxT₁).1
  · set j : ℕ := k - 1
    have hj1 : 1 ≤ j := by omega
    have hjA' : (j : ℝ) ≤ A' * Real.log (Real.log x) := by
      have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hAA' : A * Real.log (Real.log x) ≤ A' * Real.log (Real.log x) :=
        mul_le_mul_of_nonneg_right hA_le_A' hll_pos.le
      linarith
    set z₀ : ℝ := x ^ (1 / (30 * A'))
    set y : ℝ := x ^ (1 / 3 : ℝ)
    have hy_ge_My : M_y ≤ y := by
      have hMy_pos : 0 < M_y := by linarith [le_max_right T₁ 24]
      have hx_My : M_y ^ 3 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
      have h1 := Real.rpow_le_rpow (by positivity) hx_My (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : (M_y ^ 3) ^ (1 / 3 : ℝ) = M_y := by
        rw [← Real.rpow_natCast M_y 3, ← Real.rpow_mul hMy_pos.le]; norm_num
      linarith
    have hy_ge_T₁ : T₁ ≤ y := (le_max_left T₁ 24).trans hy_ge_My
    have hy_ge_24 : 24 ≤ y := (le_max_right T₁ 24).trans hy_ge_My
    have hy_pos : 0 < y := by linarith
    have hz₀_ge : (K₀ : ℝ) + 1 ≤ z₀ := by
      have hx_z₀ : ((K₀ : ℝ) + 1) ^ (30 * A') ≤ x :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
      have hbase_pos : (0 : ℝ) < (K₀ : ℝ) + 1 := by positivity
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hx_z₀
        (by positivity : (0 : ℝ) ≤ 1 / (30 * A'))
      have h2 : (((K₀ : ℝ) + 1) ^ (30 * A')) ^ (1 / (30 * A')) = (K₀ : ℝ) + 1 := by
        rw [← Real.rpow_mul hbase_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one]
      linarith
    have hz₀_pos : 0 < z₀ := by positivity
    have hz₀_le_y : z₀ ≤ y := Real.rpow_le_rpow_of_exponent_le hx1.le
      ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    set S : Finset ℕ := (Finset.Icc (K₀ + 1) ⌊z₀⌋₊).filter Nat.Prime
    set P₁ : ℝ := ∑ p ∈ S, (p : ℝ)⁻¹
    -- Step 1: Mertens lower bound on `P₁` and comparison of `P₁ ^ j` to `(log (log x)) ^ j`
    obtain ⟨hP₁_pos, hjP₁, hP₁_pow_ge⟩ := mertens_pow_lower_bound hA'_ge1 hK₀_ge132 hK₀_gt_e
      hx1 hz₀_ge hll_pos hll_ge_2C₁ hjA'
    -- Step 2: Diagonal lower bound on `T_j`
    have hP₂_le : ∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2 ≤ 1 / (16 * A' ^ 2) := by
      calc ∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2
          ≤ 8 / (K₀ : ℝ) := sum_inv_sq_prime_gt_le hK₀_gt_e
        _ ≤ 8 / (128 * A' ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hK₀_real
        _ = 1 / (16 * A' ^ 2) := by ring
    have hT_ge : (7 / 8 : ℝ) * (P₁ ^ j / (j.factorial : ℝ)) ≤
        ∑ B ∈ S.powersetCard j, (∏ p ∈ B, (p : ℝ))⁻¹ := by
      have h := sum_powersetCard_ge_seven_eighths S
        (f := fun p : ℕ ↦ (p : ℝ)⁻¹) (fun _ _ ↦ by positivity) hj1 hP₁_pos hjP₁ hP₂_le hA'_pos
      have heq : ∑ B ∈ S.powersetCard j, ∏ p ∈ B, (p : ℝ)⁻¹ =
          ∑ B ∈ S.powersetCard j, (∏ p ∈ B, (p : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun B _ ↦ Finset.prod_inv_distrib _
      linarith only [h, heq]
    -- Step 3: Rankin overflow bound and lower bound on `G_j`
    set S_good := (S.powersetCard j).filter (fun B ↦ ((∏ q ∈ B, q : ℕ) : ℝ) ≤ y)
    set S_bad := (S.powersetCard j).filter (fun B ↦ y < ((∏ q ∈ B, q : ℕ) : ℝ))
    have hpart :
        ∑ B ∈ S.powersetCard j, (∏ p ∈ B, (p : ℝ))⁻¹ =
          (∑ B ∈ S_good, (∏ p ∈ B, (p : ℝ))⁻¹) + ∑ B ∈ S_bad, (∏ p ∈ B, (p : ℝ))⁻¹ := by
      have hbad_eq : S_bad = (S.powersetCard j).filter (fun B ↦ ¬((∏ q ∈ B, q : ℕ) : ℝ) ≤ y) := by
        ext B; simp only [S_bad, Finset.mem_filter, not_le]
      rw [hbad_eq]
      exact (Finset.sum_filter_add_sum_filter_not (S.powersetCard j)
        (fun B ↦ ((∏ q ∈ B, q : ℕ) : ℝ) ≤ y) (fun B ↦ (∏ p ∈ B, (p : ℝ))⁻¹)).symm
    have hoverflow := rankin_overflow_le hA'_ge1 hx1 hz₀_ge (by omega : 2 ≤ K₀) hP₁_pos hjP₁
    have hG_ge : (3 / 4 : ℝ) * (P₁ ^ j / (j.factorial : ℝ)) ≤
        ∑ B ∈ S_good, (∏ p ∈ B, (p : ℝ))⁻¹ := by linarith
    -- Step 4: Multiply each good `B` by a large prime `p ∈ (y, x / b]`
    have hcount_ge := squarefreeCardDistinctFactorsCount_ge_sum_good (K₀ := K₀)
      hx0.le hy_pos.le hz₀_pos.le hz₀_le_y hk2
    have hterm_ge : ∀ B ∈ S_good,
        (1 / 4 : ℝ) * (x / Real.log x) * (∏ p ∈ B, (p : ℝ))⁻¹ ≤
          (((Finset.Ioc ⌊y⌋₊ ⌊x / ((∏ q ∈ B, q : ℕ) : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      intro B hB
      obtain ⟨hBp, hBy⟩ := Finset.mem_filter.mp hB
      have hBS : B ⊆ S := (Finset.mem_powersetCard.mp hBp).1
      have hb_pos : 0 < ∏ q ∈ B, q :=
        Finset.prod_pos fun q hq ↦ (Finset.mem_filter.mp (hBS hq)).2.pos
      rw [show (∏ p ∈ B, (p : ℝ)) = ((∏ q ∈ B, q : ℕ) : ℝ) by push_cast; rfl]
      exact prime_interval_card_ge_quarter hT₁ hx1 hy_ge_T₁ hy_ge_24 hb_pos hBy
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hsum_ge : (1 / 4 : ℝ) * (x / Real.log x) * ∑ B ∈ S_good, (∏ p ∈ B, (p : ℝ))⁻¹ ≤
        (squarefreeCardDistinctFactorsCount k x : ℝ) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm_ge).trans hcount_ge
    calc c * (x / Real.log x) * (Real.log (Real.log x)) ^ j / (j.factorial : ℝ)
        = (3 / 16 : ℝ) * (x / Real.log x) *
            ((Real.exp (-2 * A' * C₁) * (Real.log (Real.log x)) ^ j) / (j.factorial : ℝ)) := by
          simp only [c]; ring
      _ ≤ (3 / 16 : ℝ) * (x / Real.log x) * (P₁ ^ j / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP₁_pow_ge hfac_pos.le)
            (by positivity)
      _ = (1 / 4 : ℝ) * (x / Real.log x) * ((3 / 4 : ℝ) * (P₁ ^ j / (j.factorial : ℝ))) := by ring
      _ ≤ (1 / 4 : ℝ) * (x / Real.log x) * ∑ B ∈ S_good, (∏ p ∈ B, (p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hG_ge (by positivity)
      _ ≤ (squarefreeCardDistinctFactorsCount k x : ℝ) := hsum_ge

/-- **Uniform Sathe–Selberg lower bound**: for every real `A > 0`, there exist `c > 0` and `X₀ ≥ 3`
such that for all `x ≥ X₀` and all integers `k` satisfying `1 ≤ k ≤ A * log (log x)`,
$$
  \#\{1 \le m \le x : \omega(m) = k\}
  \ge c\, \frac{x}{\log x}\, \frac{(\log\log x)^{k - 1}}{(k - 1)!}.
$$ -/
theorem exists_satheSelberg_cardDistinctFactorsCount_lower {A : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ A * Real.log (Real.log x) →
        c * (x / Real.log x) * (Real.log (Real.log x)) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
          (cardDistinctFactorsCount k x : ℝ) := by
  obtain ⟨c, hc, X₀, hX₀, hlo⟩ := exists_satheSelberg_squarefreeCardDistinctFactorsCount_lower hA
  refine ⟨c, hc, X₀, hX₀, fun x hx k hk1 hkA ↦ (hlo x hx k hk1 hkA).trans ?_⟩
  exact_mod_cast squarefreeCardDistinctFactorsCount_le_cardDistinctFactorsCount k x

end ArithmeticFunction
