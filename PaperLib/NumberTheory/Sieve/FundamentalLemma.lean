module

public import PaperLib.NumberTheory.Sieve.BetaSieveLemma

/-!
# Super-Exponential Fundamental Lemma of Sieve Theory and Koukoulopoulos Sieve Axioms

This module strengthens `PaperLib.NumberTheory.Sieve.BetaSieveLemma` from fixed
$\beta = 9\kappa + 1$ to the variable-parameter Rosser--Iwaniec beta-sieve at $\beta = s / 4$,
establishing the super-exponential Fundamental Lemma of Sieve Theory with error
$O_{\kappa, K}(u^{-u / 2})$ uniformly for all $u \ge 1$, together with the bridge from
Koukoulopoulos's Mertens-type sieve axioms to `Nat.IsOneSidedSieveDimension`:

- **Monotonicity and $\beta = s / 4$ super-exponential beta-sieve bounds**:
  `Nat.IsOneSidedSieveDimension.mono_dvd`, `Nat.betaSieve_stoppedPair_slice_quarter_le`,
  `Nat.abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le`, and
  `Nat.abs_sum_divisors_betaSieveWeight_quarter_sieveDualDensity_sub_one_le`.
- **Uniform $u \ge 1$ super-exponential Fundamental Lemma**:
  `Finset.exists_abs_siftedSum_sub_le_rpow`, `Finset.exists_abs_siftedSum_Icc_sub_le_rpow`,
  `Finset.exists_abs_siftedCard_int_sub_le_rpow`, and
  `BoundingSieve.exists_abs_siftedSum_sub_le_rpow`, covering both the large-$u$ regime (via
  $\beta = u / 4$) and the small-$u$ regime $1 \le u < S_0$ (via prime restriction to
  $p < z^{u / S_0}$).
- **Koukoulopoulos sieve axioms and Fundamental Lemma**: `Nat.IsKoukoulopoulosSieveDensity` with
  non-vacuity witnesses on $P = 1, 2, 6$ and non-tautology witness $\nu \equiv 0$, Abel-summation
  bridge `Nat.isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity` and
  `Nat.exists_isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity`, and the integer-set
  Fundamental Lemma `Finset.fundamentalLemma_of_isKoukoulopoulosSieveDensity` (with specialization
  `Finset.fundamentalLemma_max'_of_isKoukoulopoulosSieveDensity` at $y = \max S$).

## Main declarations

- `Nat.IsOneSidedSieveDimension.mono_dvd`, `Nat.betaSieve_stoppedPair_slice_quarter_le`,
  `Nat.abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le`,
  `Nat.abs_sum_divisors_betaSieveWeight_quarter_sieveDualDensity_sub_one_le`
- `Finset.exists_abs_siftedSum_sub_le_rpow`, `Finset.exists_abs_siftedSum_Icc_sub_le_rpow`,
  `Finset.exists_abs_siftedCard_int_sub_le_rpow`, `BoundingSieve.exists_abs_siftedSum_sub_le_rpow`
- `Nat.IsKoukoulopoulosSieveDensity`,
  `Nat.isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity`,
  `Nat.exists_isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity`
- `Finset.fundamentalLemma_of_isKoukoulopoulosSieveDensity`,
  `Finset.fundamentalLemma_max'_of_isKoukoulopoulosSieveDensity`

*
  (; H. Iwaniec, *Acta Arith.* 36, 1980, 171–202;
  D. Koukoulopoulos, *The Distribution of Prime Numbers*, AMS, 2019, Chapter 18):
  - `Nat.IsOneSidedSieveDimension.mono_dvd`,
    `Nat.betaSieve_stoppedPair_slice_quarter_le`,
    `Nat.abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le`,
    `Nat.abs_sum_divisors_betaSieveWeight_quarter_sieveDualDensity_sub_one_le`
  - `Finset.exists_abs_siftedSum_sub_le_rpow`,
    `Finset.exists_abs_siftedSum_Icc_sub_le_rpow`, `Finset.exists_abs_siftedCard_int_sub_le_rpow`,
    `BoundingSieve.exists_abs_siftedSum_sub_le_rpow`
  - `Nat.IsKoukoulopoulosSieveDensity`,
    `Nat.isKoukoulopoulosSieveDensity_iff`, `Nat.isKoukoulopoulosSieveDensity_one`,
    `Nat.isKoukoulopoulosSieveDensity_two_one`, `Nat.isKoukoulopoulosSieveDensity_six_one`,
    `Nat.exists_isKoukoulopoulosSieveDensity`, `Nat.not_isKoukoulopoulosSieveDensity_zero`,
    `Nat.exists_not_isKoukoulopoulosSieveDensity`
  -
    `Nat.isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity`,
    `Nat.exists_isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity`,
    `Finset.fundamentalLemma_of_isKoukoulopoulosSieveDensity`,
    `Finset.fundamentalLemma_max'_of_isKoukoulopoulosSieveDensity`

## References

* Jake Chinis, *Siegel Zeros and Sarnak's Conjecture*, arXiv:2105.14653 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Super-Exponential Beta-Sieve Bounds at $\beta = s / 4$ -/

private lemma prod_le_prod_of_nonneg {S : Finset ℕ} {f g : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x)
    (hfg : ∀ x ∈ S, f x ≤ g x) : ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_cons_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
      ((hf a (Finset.mem_cons_self a s)).trans (hfg a (Finset.mem_cons_self a s)))

/-- One-sided sieve dimension restricts to every divisor $Q \mid P$ of a nonzero modulus $P$. -/
theorem IsOneSidedSieveDimension.mono_dvd {P Q : ℕ} {g : ℕ → ℝ} {κ K : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hQP : Q ∣ P) (hP0 : P ≠ 0) :
    IsOneSidedSieveDimension Q g κ K := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨hκ, hK, hmult, hgp, hprod⟩
  have hsub : Q.primeFactors ⊆ P.primeFactors := fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hQP, hP0⟩
  refine isOneSidedSieveDimension_iff.mpr ⟨hκ, hK, hmult.mono_dvd hQP,
    fun p hp ↦ hgp p (hsub hp), fun w z hw hwz ↦ le_trans ?_ (hprod hw hwz)⟩
  rw [← Finset.prod_sdiff (Finset.filter_subset_filter
    (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) hsub)]
  refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp ↦
    inv_nonneg.mpr (sub_pos.mpr (hgp p (hsub (Finset.mem_filter.mp hp).1)).2).le) ?_
  have h1 := prod_le_prod_of_nonneg (f := fun _ ↦ (1 : ℝ)) (g := fun p ↦ (1 - g p)⁻¹)
    (S := (P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)) \
      (Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)))
    (fun _ _ ↦ zero_le_one) fun p hp ↦ by
      have hgp' := hgp p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
      exact (one_le_inv₀ (sub_pos.mpr hgp'.2)).mpr (by linarith)
  simpa only [Finset.prod_const_one] using h1

private lemma mul_log_le_mul_log_of_isBetaSieveStoppedPair {upper : Bool} {D β z s : ℝ} {a p : ℕ}
    (hD_pos : 0 < D) (hz1 : 1 < z) (hβ1 : 1 < β) (hD : z ^ s ≤ D)
    (hstop : IsBetaSieveStoppedPair upper D β a p) (j : ℕ) (h2j : 2 * j ≤ a.primeFactors.card)
    (hqz : ∀ q ∈ a.primeFactors, (q : ℝ) < z) :
    ((β - 1) / (β + 1)) ^ j * (s - ((a.primeFactors.card - 2 * j : ℕ) : ℝ)) * Real.log z ≤
      (β + 1) * Real.log (p : ℝ) := by
  have hz_pos : 0 < z := by linarith
  rcases isBetaSieveStoppedPair_iff.mp hstop with ⟨ha_div, hp, hpar, hstop_ge⟩
  have hrec := log_le_of_isBetaSieveDivisor_active_parity hD_pos hz_pos hβ1 j ha_div hpar h2j hqz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (isBetaSieveDivisor_iff.mp ha_div).1.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog_stop : Real.log D ≤ Real.log (a : ℝ) + (β + 1) * Real.log (p : ℝ) := by
    have h := Real.log_le_log hD_pos hstop_ge
    rwa [Real.log_mul ha_pos.ne' (Real.rpow_pos_of_pos hp_pos _).ne', Real.log_rpow hp_pos] at h
  have hlogD_ge : s * Real.log z ≤ Real.log D := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hz_pos s) hD; rwa [Real.log_rpow hz_pos] at h
  set γ := (β - 1) / (β + 1)
  have hγ_pos : 0 < γ := _root_.div_pos (by linarith) (by linarith)
  change Real.log (a : ℝ) ≤
    (1 - γ ^ j) * Real.log D + γ ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ) * Real.log z at hrec
  linarith [mul_le_mul_of_nonneg_left hlogD_ge (show 0 ≤ γ ^ j by positivity)]

private lemma log_div_le_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) ≤ (a - b) / b :=
  (Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)).trans_eq (div_sub_one hb.ne')

private lemma prod_primeFactors_gt_dvd {P : ℕ} (hP : Squarefree P) (p : ℕ) :
    (∏ q ∈ P.primeFactors with p < q, q) ∣ P := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hP]
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

private lemma nonneg_of_isOneSidedSieveDimension_of_dvd {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) {a : ℕ} (haP : a ∣ P) : 0 ≤ g a := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨_, _, hg_m, hgp, _⟩
  rw [hg_m.eq_prod_primeFactors hP haP]
  exact Finset.prod_nonneg fun q hq ↦ (hgp q (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)).1

private lemma exp_mul_pow_div_factorial_quarter_le {κ K s : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K)
    (hs : 40 * κ + 20 ≤ s) {ms j : ℕ} (hms_half : s / 2 ≤ (ms : ℝ)) (hms2 : 2 ≤ ms) :
    Real.exp (Real.log K + 10 * κ * ((j : ℝ) + 1) / s) *
        ((Real.log K + 10 * κ * ((j : ℝ) + 1) / s) ^ (ms + 2 * j) /
          ((ms + 2 * j).factorial : ℝ)) ≤
      K * (Real.exp 2 * (2 * Real.log K + 5 * κ) / s) ^ (ms + 2 * j) := by
  set n := ms + 2 * j
  set Xj := Real.log K + 10 * κ * ((j : ℝ) + 1) / s
  have hs_pos : 0 < s := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hXj_nn : 0 ≤ Xj := add_nonneg (Real.log_nonneg hK) (by positivity)
  have h2j1_le : 2 * ((j : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show 2 * (j + 1) ≤ n by omega)
  have hn_ge_half : s / 2 ≤ (n : ℝ) := hms_half.trans (Nat.cast_le.mpr (Nat.le_add_right ms _))
  have hexp_n : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
  have hfac : Xj ^ n / (n.factorial : ℝ) ≤ (Real.exp 1 * Xj / (n : ℝ)) ^ n := by
    have hst := (Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n).trans_eq hexp_n
    rw [show Xj ^ n / (n.factorial : ℝ) =
      (Xj / (n : ℝ)) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) by rw [div_pow]; field_simp]
    exact (mul_le_mul_of_nonneg_left hst (pow_nonneg (div_nonneg hXj_nn hn_pos.le) n)).trans_eq
      (by rw [← mul_pow]; congr 1; ring)
  have hexp_Xj : Real.exp Xj ≤ K * Real.exp 1 ^ n := by
    have htail : 10 * κ * ((j : ℝ) + 1) / s ≤ (n : ℝ) :=
      (div_le_iff₀ hs_pos).mpr (by nlinarith [mul_pos hκ hn_pos])
    rw [Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr htail).trans_eq hexp_n) (by linarith)
  have hXj_div : Xj / (n : ℝ) ≤ (2 * Real.log K + 5 * κ) / s := by
    have h1 : Real.log K / (n : ℝ) ≤ 2 * Real.log K / s := (div_le_div_iff₀ hn_pos hs_pos).mpr
      (by linarith [mul_le_mul_of_nonneg_left hn_ge_half (Real.log_nonneg hK)])
    have h2 : 10 * κ * ((j : ℝ) + 1) / s / (n : ℝ) ≤ 5 * κ / s := by
      rw [div_div, div_le_div_iff₀ (mul_pos hs_pos hn_pos) hs_pos]; nlinarith [mul_pos hκ hs_pos]
    have hadd : Xj / (n : ℝ) = Real.log K / (n : ℝ) + 10 * κ * ((j : ℝ) + 1) / s / (n : ℝ) :=
      add_div _ _ _
    have hrhs : (2 * Real.log K + 5 * κ) / s = 2 * Real.log K / s + 5 * κ / s := by ring
    linarith
  calc Real.exp Xj * (Xj ^ n / (n.factorial : ℝ))
      ≤ (K * Real.exp 1 ^ n) * (Real.exp 1 * Xj / (n : ℝ)) ^ n :=
        mul_le_mul hexp_Xj hfac (div_nonneg (pow_nonneg hXj_nn n) (by positivity)) (by positivity)
    _ = K * (Real.exp 2 * (Xj / (n : ℝ))) ^ n := by
        rw [mul_assoc, ← mul_pow, show Real.exp 1 * (Real.exp 1 * Xj / (n : ℝ)) =
          Real.exp 2 * (Xj / (n : ℝ)) by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring]
    _ ≤ K * (Real.exp 2 * (2 * Real.log K + 5 * κ) / s) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [show Real.exp 2 * (2 * Real.log K + 5 * κ) / s =
          Real.exp 2 * ((2 * Real.log K + 5 * κ) / s) by ring]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hXj_div (Real.exp_pos 2).le) n

private lemma betaSieve_stoppedPair_slice_general {upper : Bool} {P : ℕ} (hP : Squarefree P)
    {g : ℕ → ℝ} {κ K z D β uj Xj : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (huj_pos : 0 < uj) (hXj_nn : 0 ≤ Xj)
    (hlog_Xj : Real.log K + κ * Real.log (1 / uj) ≤ Xj) (n : ℕ)
    (hinner_zero : ∀ p ∈ P.primeFactors, ¬ (uj * Real.log z ≤ Real.log (p : ℝ)) →
      (∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = n, g a) = 0) :
    (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = n, g a) ≤
    (∏ q ∈ P.primeFactors, (1 - g q)) * (Real.exp Xj * (Xj ^ n / (n.factorial : ℝ))) := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨hκ, hK, hg_m, hgp, _⟩
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  have hz1 : 1 < z := by linarith
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  by_cases huj1 : 1 ≤ uj
  · rw [Finset.sum_eq_zero fun p hpP ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpP).pos
      rw [hinner_zero p hpP (by
        linarith [Real.log_lt_log hp_pos (hpz p hpP),
          le_mul_of_one_le_left (Real.log_pos hz1).le huj1]), mul_zero]]
    exact mul_nonneg hVP_nn (mul_nonneg (Real.exp_pos Xj).le (by positivity))
  · let w := max 2 (z ^ uj)
    have hw2 : 2 ≤ w := le_max_left 2 _
    have hwz : w ≤ z := max_le hz (by
      conv_rhs => rw [← Real.rpow_one z]
      exact Real.rpow_le_rpow_of_exponent_le hz1.le (lt_of_not_ge huj1).le)
    have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hratio_le : Real.log z / Real.log w ≤ 1 / uj := by
      rw [div_le_div_iff₀ hlogw_pos huj_pos, one_mul, mul_comm]
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) uj) (le_max_right 2 (z ^ uj))
      rwa [Real.log_rpow (by linarith)] at h2
    have hlog_ratio_Xj : Real.log K + κ * Real.log (Real.log z / Real.log w) ≤ Xj := by
      have hl := Real.log_le_log (_root_.div_pos (Real.log_pos hz1) hlogw_pos) hratio_le
      linarith [mul_le_mul_of_nonneg_left hl hκ.le]
    have hprod_Xj : K * (Real.log z / Real.log w) ^ κ ≤ Real.exp Xj := by
      have hdiv_pos : 0 < Real.log z / Real.log w := _root_.div_pos (Real.log_pos hz1) hlogw_pos
      rw [show K * (Real.log z / Real.log w) ^ κ =
        Real.exp (Real.log K + κ * Real.log (Real.log z / Real.log w)) by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm κ, Real.exp_mul,
          Real.exp_log hdiv_pos]]
      exact Real.exp_le_exp.mpr hlog_ratio_Xj
    have hvanish : (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = n, g a) =
        ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p *
          (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = n, g a := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpP hnot ↦ ?_
      have hpw : (p : ℝ) < w := lt_of_not_ge fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hpP, hge⟩)
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hpP).two_le
      rw [hinner_zero p hpP fun hlow ↦ not_le_of_gt hpw (max_le hp2 (by
        rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by linarith : (0 : ℝ) < p)]
        exact Real.exp_le_exp.mpr (by linarith))), mul_zero]
    have hp_restrict : (∑ p ∈ P.primeFactors, g p *
        (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = n, g a) ≤
        (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          (Xj ^ n / (n.factorial : ℝ)) := by
      rw [hvanish, Finset.sum_mul]; refine Finset.sum_le_sum fun p hp_flt ↦ ?_
      rcases Finset.mem_filter.mp hp_flt with ⟨hpP, hwp⟩
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
      have hQgt_pf : (Qgt p).primeFactors = P.primeFactors.filter (p < ·) :=
        Nat.primeFactors_prod fun _ hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have ha_mult := sum_divisors_card_primeFactors_le_pow_div_factorial
        (hP.squarefree_of_dvd (prod_primeFactors_gt_dvd hP p))
        (hg_m.mono_dvd (prod_primeFactors_gt_dvd hP p))
        (fun q hq ↦ (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) n
      have hsum_q_le : (∑ q ∈ (Qgt p).primeFactors, g q) ≤ Xj := by
        rw [hQgt_pf]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            hwp.trans (Nat.cast_le.mpr (Finset.mem_filter.mp hq).2.le)⟩)
          fun q hq _ ↦ (hgp q (Finset.mem_filter.mp hq).1).1).trans
          ((sum_primeFactors_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
            hlog_ratio_Xj)
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2.2⟩)
        fun a ha _ ↦ nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
            (prod_primeFactors_gt_dvd hP p))).trans (ha_mult.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq ↦
          (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) hsum_q_le _) (by positivity)))
    have htele := (sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_Xj 1) hVP_nn)
    refine hp_restrict.trans ((mul_le_mul_of_nonneg_right htele
      (div_nonneg (pow_nonneg hXj_nn n) (by positivity))).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (pow_nonneg hXj_nn n) (by positivity))) hVP_nn

/-- Single-$j$ Buchstab stopped-pair slice bound for the Rosser--Iwaniec beta-sieve at
$\beta = s / 4$ whenever $s \ge 40 \kappa + 20$. -/
theorem betaSieve_stoppedPair_slice_quarter_le (upper : Bool) {P : ℕ} (hP : Squarefree P)
    {g : ℕ → ℝ} {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 40 * κ + 20 ≤ s) (hD : z ^ s ≤ D)
    (ms j : ℕ) (hθ_pos : 0 < (ms : ℝ) + s / 4 + 1 - s)
    (hθ_le2 : (ms : ℝ) + s / 4 + 1 - s ≤ 2) :
    (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D (s / 4) a p ∧
          a.primeFactors.card = ms + 2 * j, g a) ≤
    (∏ q ∈ P.primeFactors, (1 - g q)) *
      (K * (Real.exp 2 * (2 * Real.log K + 5 * κ) / s) ^ (ms + 2 * j)) := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨hκ, hK, _, hgp, _⟩
  set β := s / 4; set θ := (ms : ℝ) + s / 4 + 1 - s
  have hs_pos : 0 < s := by linarith
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos (by linarith) s).trans_le hD
  have hβ1 : 1 < β := by simp only [β]; linarith
  have hβ_sub1 : s / 5 ≤ β - 1 := by simp only [β]; linarith
  have hβ_sub1_pos : 0 < β - 1 := by linarith
  have hs_sub_ms : β - 1 ≤ s - (ms : ℝ) := by simp only [θ, β] at hθ_le2 ⊢; linarith
  have hs_ms_pos : 0 < s - (ms : ℝ) := by linarith
  set γ := (β - 1) / (β + 1); set uj := γ ^ j * (s - (ms : ℝ)) / (β + 1)
  have hγ_pos : 0 < γ := _root_.div_pos (by linarith) (by linarith)
  have hlog_inv_uj : κ * Real.log (1 / uj) ≤ 10 * κ * ((j : ℝ) + 1) / s := by
    have hd_pos : 0 < (β + 1) / (β - 1) := _root_.div_pos (by linarith) hβ_sub1_pos
    have hinv_eq : 1 / uj = ((β + 1) / (s - (ms : ℝ))) * ((β + 1) / (β - 1)) ^ j := by
      have h1 : s - (ms : ℝ) ≠ 0 := hs_ms_pos.ne'
      have h2 : β - 1 ≠ 0 := hβ_sub1_pos.ne'; have h3 : β + 1 ≠ 0 := by linarith
      simp only [uj, γ, div_pow]; field_simp
    rw [hinv_eq, Real.log_mul (_root_.div_pos (by linarith) hs_ms_pos).ne' (pow_pos hd_pos j).ne',
      Real.log_pow]
    have htwo_div : 2 / (β - 1) ≤ 10 / s := (div_le_div_iff₀ hβ_sub1_pos hs_pos).mpr (by linarith)
    have hb1 : Real.log ((β + 1) / (s - (ms : ℝ))) ≤ 10 / s := by
      have hl := log_div_le_sub_div (by linarith : 0 < β + 1) hs_ms_pos
      rw [show β + 1 - (s - (ms : ℝ)) = θ by simp only [θ, β]; ring] at hl
      exact hl.trans ((div_le_div_of_nonneg_left hθ_pos.le hβ_sub1_pos hs_sub_ms).trans
        ((div_le_div_of_nonneg_right hθ_le2 hβ_sub1_pos.le).trans htwo_div))
    have hb2 : (j : ℝ) * Real.log ((β + 1) / (β - 1)) ≤ 10 * (j : ℝ) / s := by
      have hl : Real.log ((β + 1) / (β - 1)) ≤ 10 / s :=
        (log_div_le_sub_div (by linarith : 0 < β + 1) hβ_sub1_pos).trans
          (by rw [show β + 1 - (β - 1) = 2 by ring]; exact htwo_div)
      exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)).trans_eq (by ring)
    have hsum : Real.log ((β + 1) / (s - (ms : ℝ))) +
        (j : ℝ) * Real.log ((β + 1) / (β - 1)) ≤ 10 * ((j : ℝ) + 1) / s := by
      linarith [show 10 / s + 10 * (j : ℝ) / s = 10 * ((j : ℝ) + 1) / s by ring]
    exact (mul_le_mul_of_nonneg_left hsum hκ.le).trans_eq (by ring)
  have hinner_zero : ∀ p ∈ P.primeFactors, ¬ (uj * Real.log z ≤ Real.log (p : ℝ)) →
      (∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) = 0 :=
    fun p _ hnot ↦ Finset.sum_eq_zero fun a ha ↦ False.elim <| hnot <| by
      rcases Finset.mem_filter.mp ha with ⟨haQ, hstop, hcj⟩
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
      have hlog := mul_log_le_mul_log_of_isBetaSieveStoppedPair hD_pos (by linarith) hβ1 hD hstop j
        (by omega) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)
      rw [show a.primeFactors.card - 2 * j = ms by omega] at hlog
      rw [show uj * Real.log z = γ ^ j * (s - (ms : ℝ)) * Real.log z / (β + 1) by
        simp only [uj]; ring]
      exact (div_le_iff₀ (by linarith)).mpr (by change γ ^ j * _ * _ ≤ _ at hlog; linarith)
  have hslice := betaSieve_stoppedPair_slice_general
    (Xj := Real.log K + 10 * κ * ((j : ℝ) + 1) / s) hP hdim hz hpz (by positivity)
    (add_nonneg (Real.log_nonneg hK) (by positivity)) (by linarith) (ms + 2 * j) hinner_zero
  have hms_ge2 : 2 ≤ ms := by
    exact_mod_cast (show (2 : ℝ) ≤ (ms : ℝ) by simp only [θ] at hθ_pos; linarith)
  exact hslice.trans (mul_le_mul_of_nonneg_left
    (exp_mul_pow_div_factorial_quarter_le hκ hK hs (by simp only [θ] at hθ_pos; linarith) hms_ge2)
    (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le))

private lemma exists_active_cutoff_decomp {upper : Bool} {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D β : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hβ1 : 1 < β) (hsβ : β ≤ s) (hD : z ^ s ≤ D) :
    ∃ ms : ℕ, 0 < (ms : ℝ) + β + 1 - s ∧ (ms : ℝ) + β + 1 - s ≤ 2 ∧
      |(∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) -
        (∏ p ∈ P.primeFactors, (1 - g p))| ≤
      ∑ j ∈ Finset.range (P.primeFactors.card + 1),
        ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨_, _, hg, hgp, _⟩
  have hz1 : 1 < z := by linarith
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos (by linarith) s).trans_le hD
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  let par : ℕ := if upper then 0 else 1
  have hpar_le1 : par ≤ 1 := by simp only [par]; split_ifs <;> omega
  let k₀ : ℕ := if s < (par : ℝ) + (β + 1) then 0 else ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ + 1
  let ms : ℕ := 2 * k₀ + par
  have hms_gt : s < (ms : ℝ) + (β + 1) := by
    simp only [ms, k₀]; split_ifs with hlt <;> push_cast
    · linarith
    · linarith [Nat.lt_floor_add_one ((s - (β + 1) - (par : ℝ)) / 2)]
  have hk₀_min : ∀ k < k₀, (2 * (k : ℝ) + (par : ℝ)) + (β + 1) ≤ s := fun k hk ↦ by
    simp only [k₀] at hk; split_ifs at hk with hlt
    · omega
    · linarith [(Nat.cast_le.mpr (show k ≤ ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ by omega)).trans
        (Nat.floor_le (div_nonneg (by linarith) (by norm_num)))]
  have hθ_le2 : (ms : ℝ) + β + 1 - s ≤ 2 := by
    by_cases hk0 : k₀ = 0
    · have hpar_r : (par : ℝ) ≤ 1 := by exact_mod_cast hpar_le1
      simp only [ms, hk0, mul_zero, zero_add]; linarith
    · have hprev := hk₀_min (k₀ - 1) (by omega)
      have : (ms : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) + (par : ℝ) + 2 := by
        simp only [ms]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]; ring
      linarith
  refine ⟨ms, by linarith, hθ_le2, ?_⟩
  rw [sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg, abs_mul,
    show |(if upper then (1 : ℝ) else -1)| = 1 by cases upper <;> norm_num, one_mul,
    abs_of_nonneg (Finset.sum_nonneg fun p hpP ↦ mul_nonneg (mul_nonneg (hgp p hpP).1
      (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
      (Finset.sum_nonneg fun a ha ↦ nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
        ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
          (prod_primeFactors_gt_dvd hP p))))]
  have hno_small : ∀ p ∈ P.primeFactors, ∀ a ∈ (Qgt p).divisors,
      IsBetaSieveStoppedPair upper D β a p → ms ≤ a.primeFactors.card := fun p hpP a haQ hstop ↦ by
    by_contra hlt_ms
    rcases isBetaSieveStoppedPair_iff.mp hstop with ⟨_, hp_prime, hpar_a, _⟩
    obtain ⟨k, hk_eq⟩ : ∃ k, a.primeFactors.card = 2 * k + par := by
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, par] at hpar_a ⊢ <;>
        rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k, by omega⟩
    have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
    have hlog0 := mul_log_le_mul_log_of_isBetaSieveStoppedPair hD_pos hz1 hβ1 hD hstop 0
      (Nat.zero_le _) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)
    simp only [_root_.pow_zero, one_mul, mul_zero, tsub_zero] at hlog0
    have hlt_log := mul_lt_mul_of_pos_left
      (Real.log_lt_log (by exact_mod_cast hp_prime.pos) (hpz p hpP)) (by linarith : 0 < β + 1)
    have hcard_r : (a.primeFactors.card : ℝ) + (β + 1) ≤ s := by
      rw [hk_eq]; push_cast; exact hk₀_min k (by simp only [ms] at hlt_ms; omega)
    nlinarith [Real.log_pos hz1]
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun p hpP ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
    (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
  have hsub : ((Qgt p).divisors.filter fun a ↦ IsBetaSieveStoppedPair upper D β a p) ⊆
      (Finset.range (P.primeFactors.card + 1)).biUnion fun j ↦ (Qgt p).divisors.filter fun a ↦
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j := by
    intro a ha; rcases Finset.mem_filter.mp ha with ⟨haQ, hstop⟩
    have hge := hno_small p hpP a haQ hstop
    have hpar_a := (isBetaSieveStoppedPair_iff.mp hstop).2.2.1
    obtain ⟨j, hj_eq⟩ : ∃ j, a.primeFactors.card = ms + 2 * j := by
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, ms, par] at hpar_a hge ⊢ <;>
        rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k - k₀, by omega⟩
    have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
    have hcard_le : a.primeFactors.card ≤ P.primeFactors.card :=
      Finset.card_le_card fun q hq ↦ Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨haQ, hstop, hj_eq⟩⟩
  rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun a h1 h2 ↦ hne
    (by have e1 := (Finset.mem_filter.mp h1).2.2; have e2 := (Finset.mem_filter.mp h2).2.2; omega)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ by
    rcases Finset.mem_biUnion.mp ha with ⟨_, _, ha'⟩
    exact nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
      ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha').1).trans (prod_primeFactors_gt_dvd hP p))

/-- Super-exponential Buchstab error bound for the Rosser--Iwaniec beta-sieve at $\beta = s / 4$:
for $s \ge \max(40 \kappa + 20, 2 C_0, C_0^4)$ with $C_0 = e^2 (2 \log K + 5 \kappa)$ and
$z^s \le D$, $|\sum_{d \mid P} \lambda_d^\pm g(d) - V(P)| \le 2 K s^{-s / 2} V(P)$. -/
theorem abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs1 : 40 * κ + 20 ≤ s)
    (hs2 : 2 * (Real.exp 2 * (2 * Real.log K + 5 * κ)) ≤ s)
    (hs3 : (Real.exp 2 * (2 * Real.log K + 5 * κ)) ^ 4 ≤ s) (hD : z ^ s ≤ D) :
    |(∑ d ∈ P.divisors, betaSieveWeight upper P D (s / 4) d * g d) -
      (∏ p ∈ P.primeFactors, (1 - g p))| ≤
      2 * K * s ^ (-s / 2) * ∏ p ∈ P.primeFactors, (1 - g p) := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨hκ, hK, _, hgp, _⟩
  obtain ⟨ms, hθ_pos, hθ_le2, hdecomp⟩ := exists_active_cutoff_decomp (upper := upper)
    hP hdim hz hpz (by linarith : 1 < s / 4) (by linarith : s / 4 ≤ s) hD
  refine hdecomp.trans ((Finset.sum_le_sum fun j _ ↦
    betaSieve_stoppedPair_slice_quarter_le upper hP hdim hz hpz hs1 hD ms j hθ_pos hθ_le2).trans ?_)
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  set C₀ := Real.exp 2 * (2 * Real.log K + 5 * κ); set r := C₀ / s
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  have hC₀_pos : 0 < C₀ := mul_pos (Real.exp_pos 2)
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Real.log_nonneg hK)) (by positivity))
  have hs_pos : 0 < s := by linarith
  have hr_le_half : r ≤ 1 / 2 := (div_le_div_iff₀ hs_pos (by norm_num)).mpr (by linarith)
  have hr2_le : r ^ 2 ≤ 1 / 4 := by nlinarith [div_nonneg hC₀_pos.le hs_pos.le]
  have hgeom : ∑ j ∈ Finset.range (P.primeFactors.card + 1), (r ^ 2) ^ j ≤ 2 := by
    have hts : ∑ j ∈ Finset.range (P.primeFactors.card + 1), (r ^ 2) ^ j ≤ (1 - r ^ 2)⁻¹ := by
      simpa [tsum_geometric_of_lt_one (sq_nonneg r) (by linarith)] using
        (summable_geometric_of_lt_one (sq_nonneg r) (by linarith)).sum_le_tsum
          (Finset.range (P.primeFactors.card + 1)) fun _ _ ↦ pow_nonneg (sq_nonneg r) _
    exact hts.trans ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
  have hr_le_s : r ≤ s ^ (-(3 / 4 : ℝ)) := by
    have hC₀_le : C₀ ≤ s ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg hC₀_pos.le 4) hs3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast C₀ 4, ← Real.rpow_mul hC₀_pos.le,
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    calc r ≤ s ^ (1 / 4 : ℝ) / s := div_le_div_of_nonneg_right hC₀_le hs_pos.le
      _ = s ^ (1 / 4 : ℝ) / s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_sub hs_pos]; congr 1; norm_num
  have hrm_le : r ^ ms ≤ s ^ (-s / 2) :=
    (pow_le_pow_left₀ (div_nonneg hC₀_pos.le hs_pos.le) hr_le_s ms).trans (by
      rw [← Real.rpow_natCast (s ^ (-(3 / 4 : ℝ))) ms, ← Real.rpow_mul hs_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  rw [show ∑ j ∈ Finset.range (P.primeFactors.card + 1), VP * (K * r ^ (ms + 2 * j)) =
      VP * (K * r ^ ms * ∑ j ∈ Finset.range (P.primeFactors.card + 1), (r ^ 2) ^ j) by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [_root_.pow_add, _root_.pow_mul]; ring]
  have hinner : K * r ^ ms * ∑ j ∈ Finset.range (P.primeFactors.card + 1), (r ^ 2) ^ j ≤
      2 * K * s ^ (-s / 2) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hrm_le (by linarith)) hgeom
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sq_nonneg r) _) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hinner hVP_nn).trans_eq (by ring)

/-- Dual-density super-exponential error bound for the Rosser--Iwaniec beta-sieve at
$\beta = s / 4$. -/
theorem abs_sum_divisors_betaSieveWeight_quarter_sieveDualDensity_sub_one_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs1 : 40 * κ + 20 ≤ s)
    (hs2 : 2 * (Real.exp 2 * (2 * Real.log K + 5 * κ)) ≤ s)
    (hs3 : (Real.exp 2 * (2 * Real.log K + 5 * κ)) ^ 4 ≤ s) (hD : z ^ s ≤ D) :
    |(∑ b ∈ P.divisors,
        (∑ d ∈ b.divisors, betaSieveWeight upper P D (s / 4) d) * sieveDualDensity g b) - 1| ≤
      2 * K * s ^ (-s / 2) := by
  rcases isOneSidedSieveDimension_iff.mp hdim with ⟨_, _, hmult, hgp, _⟩
  have hVP_pos : 0 < ∏ p ∈ P.primeFactors, (1 - g p) :=
    Finset.prod_pos fun p hp ↦ sub_pos.mpr (hgp p hp).2
  have hmain :=
    abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le upper hP hdim hz hpz hs1 hs2 hs3 hD
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hmult fun p hp ↦ (hgp p hp).2.ne,
    ← _root_.mul_sub_one, abs_mul, abs_of_pos hVP_pos,
    mul_comm (∏ p ∈ P.primeFactors, (1 - g p))] at hmain
  exact le_of_mul_le_mul_right hmain hVP_pos

end Nat

namespace Finset

/-! ### Uniform $u \ge 1$ Super-Exponential Fundamental Lemma -/

private noncomputable def superExpBase (κ K : ℝ) : ℝ :=
  Real.exp 2 * (2 * Real.log K + 5 * κ)

private noncomputable def superExpThreshold (κ K : ℝ) : ℝ :=
  max (40 * κ + 20) (max (2 * superExpBase κ K) (superExpBase κ K ^ 4))

private noncomputable def superExpConst (κ K : ℝ) : ℝ :=
  (1 + 2 * K) * K * superExpThreshold κ K ^ κ *
    superExpThreshold κ K ^ (superExpThreshold κ K / 2)

private lemma superExpThreshold_ge {κ K : ℝ} (hκ : 0 < κ) : 20 ≤ superExpThreshold κ K := by
  unfold superExpThreshold
  linarith [le_max_left (40 * κ + 20) (max (2 * superExpBase κ K) (superExpBase κ K ^ 4))]

private lemma superExpConst_pos {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) : 0 < superExpConst κ K := by
  have hS : (0 : ℝ) < superExpThreshold κ K := by linarith [superExpThreshold_ge (K := K) hκ]
  unfold superExpConst; positivity

private lemma two_mul_le_superExpConst {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    2 * K ≤ superExpConst κ K := by
  have hS1 : (1 : ℝ) ≤ superExpThreshold κ K := by linarith [superExpThreshold_ge (K := K) hκ]
  have h1 : 1 ≤ superExpThreshold κ K ^ κ := Real.one_le_rpow hS1 hκ.le
  have h2 : 1 ≤ superExpThreshold κ K ^ (superExpThreshold κ K / 2) :=
    Real.one_le_rpow hS1 (by linarith)
  calc 2 * K ≤ (1 + 2 * K) * K * 1 * 1 := by nlinarith
    _ ≤ superExpConst κ K := by unfold superExpConst; gcongr

private lemma sum_mul_sum_divisors_gcd_val_eq_add {ι : Type*} {I : Finset ι} {P : ℕ}
    (hP : P ≠ 0) (a : ι → ℝ) (f : ι → ℕ) (g w : ℕ → ℝ) (X : ℝ) :
    ∑ i ∈ I, a i * (∑ d ∈ (Nat.gcd (f i) P).divisors, w d) =
      X * (∑ d ∈ P.divisors, w d * g d) +
        ∑ d ∈ P.divisors, w d * ((∑ i ∈ I with d ∣ f i, a i) - g d * X) := by
  have heq : ∑ i ∈ I, a i * (∑ d ∈ (Nat.gcd (f i) P).divisors, w d) =
      ∑ d ∈ P.divisors, w d * ∑ i ∈ I with d ∣ f i, a i := by
    have hflt : ∀ i ∈ I, a i * (∑ d ∈ (Nat.gcd (f i) P).divisors, w d) =
        ∑ d ∈ P.divisors, if d ∣ f i then a i * w d else 0 := fun i _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_filter,
        ← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_right (f i) P)]
      exact Finset.sum_congr (by ext d; simp +contextual [Nat.dvd_gcd_iff]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hflt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [heq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

private lemma exists_strict_cutoff_rpow {y u : ℝ} (hy : 2 ≤ y) (hu : 1 ≤ u) :
    ∃ z : ℝ, y < z ∧ ∀ d : ℕ, (d : ℝ) < z ^ u ↔ (d : ℝ) ≤ y ^ u := by
  have hy_pos : 0 < y := by linarith
  have hyu_pos : 0 < y ^ u := Real.rpow_pos_of_pos hy_pos u
  let M : ℝ := (y ^ u + ((⌊y ^ u⌋₊ : ℝ) + 1)) / 2
  have hM_gt : y ^ u < M := by simp only [M]; linarith [Nat.lt_floor_add_one (y ^ u)]
  have hM_lt : M < (⌊y ^ u⌋₊ : ℝ) + 1 := by simp only [M]; linarith [Nat.lt_floor_add_one (y ^ u)]
  refine ⟨M ^ (1 / u), ?_, fun d ↦ ?_⟩
  · have h1 := Real.rpow_lt_rpow hyu_pos.le hM_gt (by positivity : (0 : ℝ) < 1 / u)
    rwa [← Real.rpow_mul hy_pos.le, mul_one_div_cancel (by linarith : u ≠ 0), Real.rpow_one] at h1
  · rw [← Real.rpow_mul (hyu_pos.trans hM_gt).le, one_div_mul_cancel (by linarith : u ≠ 0),
      Real.rpow_one]
    refine ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt hM_gt⟩
    have hd_lt : d < ⌊y ^ u⌋₊ + 1 := by
      have : (d : ℝ) < ((⌊y ^ u⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hd_lt)).trans (Nat.floor_le hyu_pos.le)

private lemma abs_sum_betaSieveWeight_mul_le {S : Finset ℕ} (upper : Bool) (P : ℕ) (D β : ℝ)
    (r : ℕ → ℝ) :
    |∑ d ∈ S, Nat.betaSieveWeight upper P D β d * r d| ≤ ∑ d ∈ S, |r d| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _))

private lemma abs_siftedSum_sub_le_large {ι : Type*} {I : Finset ι} {P : ℕ}
    (hP : Squarefree P) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) {f : ι → ℕ}
    {g : ℕ → ℝ} {X κ K z s : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : superExpThreshold κ K ≤ s) :
    |I.siftedSum a (fun i ↦ Nat.gcd (f i) P) - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
      2 * K * s ^ (-s / 2) * X * (∏ p ∈ P.primeFactors, (1 - g p)) +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ s),
          |(∑ i ∈ I with d ∣ f i, a i) - g d * X| := by
  have hκ : 0 < κ := (Nat.isOneSidedSieveDimension_iff.mp hdim).1
  have hs1 : 40 * κ + 20 ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 * (Real.exp 2 * (2 * Real.log K + 5 * κ)) ≤ s :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs3 : (Real.exp 2 * (2 * Real.log K + 5 * κ)) ^ 4 ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hD_gt1 : 1 < z ^ s := Real.one_lt_rpow (by linarith) (by linarith)
  have hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < z ^ s := fun p hp ↦ (hpz p hp).trans_le (by
    conv_lhs => rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let rem : ℕ → ℝ := fun d ↦ (∑ i ∈ I with d ∣ f i, a i) - g d * X
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hsift : I.siftedSum a (fun i ↦ Nat.gcd (f i) P) ≤
        ∑ i ∈ I, a i * ∑ d ∈ (Nat.gcd (f i) P).divisors,
          Nat.betaSieveWeight true P (z ^ s) (s / 4) d := by
      rw [Finset.siftedSum_eq_sum_mul_ite]
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ha i hi)
      simpa [Nat.Coprime] using
        Nat.le_sum_divisors_gcd_betaSieveWeight_true hP (z ^ s) (s / 4) (f i)
    rw [sum_mul_sum_divisors_gcd_val_eq_add hP.ne_zero a f g _ X,
      Nat.sum_divisors_betaSieveWeight_true_eq_filter_lt hD_gt1 (by linarith) rem] at hsift
    have hmain := mul_le_mul_of_nonneg_left (abs_le.mp
      (Nat.abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le true hP hdim
        hz hpz hs1 hs2 hs3 le_rfl)).2 hX
    have hrem := (abs_le.mp (abs_sum_betaSieveWeight_mul_le true P (z ^ s) (s / 4) rem
      (S := P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ s)))).2
    linarith
  · have hsift : ∑ i ∈ I, a i * ∑ d ∈ (Nat.gcd (f i) P).divisors,
          Nat.betaSieveWeight false P (z ^ s) (s / 4) d ≤
        I.siftedSum a (fun i ↦ Nat.gcd (f i) P) := by
      rw [Finset.siftedSum_eq_sum_mul_ite]
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ha i hi)
      simpa [Nat.Coprime] using
        Nat.sum_divisors_gcd_betaSieveWeight_false_le hP (z ^ s) (s / 4) (f i)
    rw [sum_mul_sum_divisors_gcd_val_eq_add hP.ne_zero a f g _ X,
      Nat.sum_divisors_betaSieveWeight_false_eq_filter_lt hP.ne_zero hD_gt1 (by linarith)
        hpD rem] at hsift
    have hmain := mul_le_mul_of_nonneg_left (abs_le.mp
      (Nat.abs_sum_divisors_betaSieveWeight_quarter_mul_sub_prod_le false hP hdim
        hz hpz hs1 hs2 hs3 le_rfl)).1 hX
    have hrem := (abs_le.mp (abs_sum_betaSieveWeight_mul_le false P (z ^ s) (s / 4) rem
      (S := P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ s)))).1
    linarith

private lemma siftedSum_le_small_upper {ι : Type*} {I : Finset ι} {P : ℕ}
    (hP : Squarefree P) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) {f : ι → ℕ}
    {g : ℕ → ℝ} {X κ K z u : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hu1 : 1 ≤ u)
    (huS : u < superExpThreshold κ K) :
    I.siftedSum a (fun i ↦ Nat.gcd (f i) P) ≤
      (1 + 2 * K) * K * superExpThreshold κ K ^ κ * X * (∏ p ∈ P.primeFactors, (1 - g p)) +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ u),
          |(∑ i ∈ I with d ∣ f i, a i) - g d * X| := by
  rcases Nat.isOneSidedSieveDimension_iff.mp hdim with ⟨hκ, hK, hg_m, hgp, hprod_le⟩
  set S₀ := superExpThreshold κ K; set VP := ∏ p ∈ P.primeFactors, (1 - g p)
  have hS₀20 : 20 ≤ S₀ := superExpThreshold_ge hκ
  have hS₀_pos : 0 < S₀ := by linarith
  have hz_pos : 0 < z := by linarith
  have hVP_pos : 0 < VP := Finset.prod_pos fun p hp ↦ sub_pos.mpr (hgp p hp).2
  set R := ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ u),
    |(∑ i ∈ I with d ∣ f i, a i) - g d * X|
  set z' := z ^ (u / S₀)
  by_cases hz'2 : z' < 2
  · have hsum_le : I.siftedSum a (fun i ↦ Nat.gcd (f i) P) ≤ ∑ i ∈ I, a i := by
      rw [Finset.siftedSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ ha i hi
    have hrem1 : |(∑ i ∈ I, a i) - X| ≤ R := by
      rw [show (∑ i ∈ I, a i) - X = (∑ i ∈ I with 1 ∣ f i, a i) - g 1 * X by simp [hg_m.1]]
      exact Finset.single_le_sum (f := fun d ↦ |(∑ i ∈ I with d ∣ f i, a i) - g d * X|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨one_dvd P, hP.ne_zero⟩, by
            rw [Nat.cast_one]; exact Real.one_lt_rpow (by linarith) (by linarith)⟩)
    have hlog_ratio : Real.log z / Real.log 2 ≤ S₀ := by
      have hlt := Real.log_lt_log (Real.rpow_pos_of_pos hz_pos _) hz'2
      rw [Real.log_rpow hz_pos, div_mul_eq_mul_div, div_lt_iff₀ hS₀_pos] at hlt
      exact ((div_lt_div_iff₀ (Real.log_pos one_lt_two) (by linarith)).mpr
        (by linarith) : Real.log z / Real.log 2 < S₀ / u).le.trans (div_le_self hS₀_pos.le hu1)
    have hVP_inv : VP⁻¹ ≤ K * S₀ ^ κ := by
      have hflt : P.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z) =
          P.primeFactors := by
        ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hp ↦ ⟨Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le, hpz p hp⟩
      rw [show VP⁻¹ = ∏ p ∈ P.primeFactors, (1 - g p)⁻¹ by rw [Finset.prod_inv_distrib], ← hflt]
      exact (hprod_le le_rfl hz).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le)
        hlog_ratio hκ.le) (by linarith))
    have h1_le_VP : 1 ≤ K * S₀ ^ κ * VP := by
      have h := mul_le_mul_of_nonneg_right hVP_inv hVP_pos.le
      rwa [inv_mul_cancel₀ hVP_pos.ne'] at h
    have hX_le : X ≤ (1 + 2 * K) * K * S₀ ^ κ * X * VP := by
      have h1 : X ≤ K * S₀ ^ κ * X * VP := by linarith [mul_le_mul_of_nonneg_left h1_le_VP hX]
      linarith [le_mul_of_one_le_left (show 0 ≤ K * S₀ ^ κ * X * VP by positivity)
        (by linarith : 1 ≤ 1 + 2 * K)]
    linarith [(abs_le.mp hrem1).2]
  · have hz'2' : 2 ≤ z' := le_of_not_gt hz'2
    let P' := ∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < z'), p
    have hP'P : P' ∣ P := by
      conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
    have hP'_pf : P'.primeFactors = P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < z') :=
      Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hpz' : ∀ p ∈ P'.primeFactors, (p : ℝ) < z' := fun p hp ↦ by
      have hp' : p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < z') := hP'_pf ▸ hp
      exact (Finset.mem_filter.mp hp').2
    have hzu_eq : z' ^ S₀ = z ^ u := by
      rw [← Real.rpow_mul hz_pos.le, div_mul_cancel₀ u hS₀_pos.ne']
    have hsift_mono : I.siftedSum a (fun i ↦ Nat.gcd (f i) P) ≤
        I.siftedSum a (fun i ↦ Nat.gcd (f i) P') := by
      rw [Finset.siftedSum_def, Finset.siftedSum_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i hi _ ↦
        ha i (Finset.mem_filter.mp hi).1
      rcases Finset.mem_filter.mp hi with ⟨hiI, hcop⟩
      exact Finset.mem_filter.mpr ⟨hiI, Nat.Coprime.coprime_dvd_right hP'P hcop⟩
    have hlarge := abs_siftedSum_sub_le_large (hP.squarefree_of_dvd hP'P) ha (f := f) hX
      (hdim.mono_dvd hP'P hP.ne_zero) hz'2' hpz' le_rfl
    rw [hzu_eq] at hlarge
    have hup' := (abs_sub_le_iff.mp hlarge).1
    set VP' := ∏ p ∈ P'.primeFactors, (1 - g p)
    have hVP'_nn : 0 ≤ VP' := Finset.prod_nonneg fun p hp ↦
      (sub_pos.mpr (hgp p (Finset.mem_filter.mp (hP'_pf ▸ hp)).1).2).le
    have hrem_le : ∑ d ∈ P'.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ u),
        |(∑ i ∈ I with d ∣ f i, a i) - g d * X| ≤ R :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Nat.divisors_subset_of_dvd hP.ne_zero hP'P))
        fun _ _ _ ↦ abs_nonneg _
    have hVP'_le : VP' ≤ K * S₀ ^ κ * VP := by
      let Shi := P.primeFactors.filter (fun p : ℕ ↦ z' ≤ (p : ℝ) ∧ (p : ℝ) < z)
      have hhi_eq : Shi = P.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) < z') := by
        ext p; simp only [Finset.mem_filter, not_lt, Shi]
        exact ⟨fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, h1, hpz p hp⟩⟩
      have hpart : VP = VP' * ∏ p ∈ Shi, (1 - g p) := by
        rw [show VP' = ∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < z'), (1 - g p) by
          simp only [VP', hP'_pf], hhi_eq, Finset.prod_filter_mul_prod_filter_not]
      have hinv_hi : (∏ p ∈ Shi, (1 - g p)) * (∏ p ∈ Shi, (1 - g p)⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun p hp ↦
          mul_inv_cancel₀ (sub_pos.mpr (hgp p (Finset.mem_filter.mp hp).1).2).ne'
      have hlog_eq : Real.log z / Real.log z' = S₀ / u := by
        rw [Real.log_rpow hz_pos]
        have h1 : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'; have h2 : u ≠ 0 := by linarith
        field_simp
      have hz'_le_z : z' ≤ z := by
        conv_rhs => rw [← Real.rpow_one z]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_one hS₀_pos).mpr huS.le)
      have hprod_hi : (∏ p ∈ Shi, (1 - g p)⁻¹) ≤ K * S₀ ^ κ := by
        refine (hprod_le hz'2' hz'_le_z).trans ?_
        rw [hlog_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (div_le_self hS₀_pos.le hu1) hκ.le) (by linarith)
      rw [show VP' = VP * ∏ p ∈ Shi, (1 - g p)⁻¹ by rw [hpart, mul_assoc, hinv_hi, mul_one]]
      exact (mul_le_mul_of_nonneg_left hprod_hi hVP_pos.le).trans_eq (by ring)
    have hS_rpow_le1 : S₀ ^ (-S₀ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hmain_step : (1 + 2 * K * S₀ ^ (-S₀ / 2)) * X * VP' ≤
        (1 + 2 * K) * K * S₀ ^ κ * X * VP :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 1 + 2 * K * S₀ ^ (-S₀ / 2) ≤ 1 + 2 * K by nlinarith) hX) hVP'_nn).trans
        ((mul_le_mul_of_nonneg_left hVP'_le (by positivity)).trans_eq (by ring))
    linarith

private lemma abs_siftedSum_sub_le_superExpConst {ι : Type*} {I : Finset ι} {P : ℕ}
    (hP : Squarefree P) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) {f : ι → ℕ}
    {g : ℕ → ℝ} {X κ K y u : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hy : 2 ≤ y)
    (hpy : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ y) (hu : 1 ≤ u) :
    |I.siftedSum a (fun i ↦ Nat.gcd (f i) P) - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
      superExpConst κ K * u ^ (-u / 2) * X * (∏ p ∈ P.primeFactors, (1 - g p)) +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
          |(∑ i ∈ I with d ∣ f i, a i) - g d * X| := by
  rcases Nat.isOneSidedSieveDimension_iff.mp hdim with ⟨hκ, hK, _, hgp, _⟩
  obtain ⟨z, hyz, hz_iff⟩ := exists_strict_cutoff_rpow hy hu
  have hflt_eq : P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ u) =
      P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u) := by ext d; simp [hz_iff d]
  have hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z := fun p hp ↦ (hpy p hp).trans_lt hyz
  set VP := ∏ p ∈ P.primeFactors, (1 - g p)
  have hVP_pos : 0 < VP := Finset.prod_pos fun p hp ↦ sub_pos.mpr (hgp p hp).2
  by_cases huS : superExpThreshold κ K ≤ u
  · have h := abs_siftedSum_sub_le_large hP ha (f := f) hX hdim (hy.trans hyz.le) hpz huS
    rw [hflt_eq] at h
    have hC : 2 * K * u ^ (-u / 2) * X * VP ≤ superExpConst κ K * u ^ (-u / 2) * X * VP := by
      gcongr; exact two_mul_le_superExpConst hκ hK
    linarith
  · set S₀ := superExpThreshold κ K
    have hS₀20 : 20 ≤ S₀ := superExpThreshold_ge hκ
    have hR_nn : 0 ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
        |(∑ i ∈ I with d ∣ f i, a i) - g d * X| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hC1_ge1 : 1 ≤ (1 + 2 * K) * K * S₀ ^ κ :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (Real.one_le_rpow (by linarith) hκ.le)
    have hpow_abs : 1 ≤ S₀ ^ (S₀ / 2) * u ^ (-u / 2) := by
      have h1 : u ^ (u / 2) ≤ S₀ ^ (S₀ / 2) :=
        (Real.rpow_le_rpow (by linarith) (lt_of_not_ge huS).le (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.rpow_pos_of_pos (by linarith : 0 < u) (-u / 2)).le
      rwa [← Real.rpow_add (by linarith : 0 < u), show u / 2 + -u / 2 = 0 by ring,
        Real.rpow_zero] at h2
    have hup_core := siftedSum_le_small_upper hP ha (f := f) hX hdim (hy.trans hyz.le) hpz hu
      (lt_of_not_ge huS)
    rw [hflt_eq] at hup_core
    have hscale : (1 + 2 * K) * K * S₀ ^ κ * X * VP ≤
        superExpConst κ K * u ^ (-u / 2) * X * VP := by
      have h := mul_le_mul_of_nonneg_left hpow_abs
        (show 0 ≤ (1 + 2 * K) * K * S₀ ^ κ * X * VP by positivity)
      rw [mul_one] at h; exact h.trans_eq (by simp only [superExpConst, S₀]; ring)
    have hsift_nn : 0 ≤ I.siftedSum a (fun i ↦ Nat.gcd (f i) P) := Finset.siftedSum_nonneg I _ ha
    have hXVP_nn : 0 ≤ X * VP := mul_nonneg hX hVP_pos.le
    have hXVP_le : X * VP ≤ (1 + 2 * K) * K * S₀ ^ κ * X * VP := by
      linarith [mul_le_mul_of_nonneg_right hC1_ge1 hXVP_nn]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform super-exponential Fundamental Lemma of Sieve Theory for arbitrary finite indexed
nonnegative sequences: for every $\kappa > 0$ and $K \ge 1$, there exists $C > 0$ such that for
every squarefree modulus $P$ with prime factors $\le y$ ($y \ge 2$), density $g$ of one-sided sieve
dimension $(\kappa, K)$, mass $X \ge 0$, and $u \ge 1$, the sifted sum agrees with
$X \prod_{p \mid P} (1 - g(p))$ up to $C u^{-u / 2} X \prod_{p \mid P} (1 - g(p))$ plus the
level-$y^u$ remainder sum. -/
theorem exists_abs_siftedSum_sub_le_rpow {ι : Type*} {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ι) (P : ℕ), Squarefree P →
      ∀ (a : ι → ℝ) (f : ι → ℕ) (g : ℕ → ℝ), (∀ i ∈ I, 0 ≤ a i) →
        ∀ (X y : ℝ), 0 ≤ X → 2 ≤ y →
          Nat.IsOneSidedSieveDimension P g κ K →
          (∀ p ∈ P.primeFactors, (p : ℝ) ≤ y) →
          ∀ u : ℝ, 1 ≤ u →
            |I.siftedSum a (fun i ↦ Nat.gcd (f i) P) - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
              C * u ^ (-u / 2) * X * (∏ p ∈ P.primeFactors, (1 - g p)) +
                ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
                  |(∑ i ∈ I with d ∣ f i, a i) - g d * X| :=
  ⟨superExpConst κ K, superExpConst_pos hκ hK,
    fun _ _ hP _ _ _ ha _ _ hX hy hdim hpy _ hu ↦
      abs_siftedSum_sub_le_superExpConst hP ha hX hdim hy hpy hu⟩

/-- Uniform super-exponential Fundamental Lemma of Sieve Theory on intervals `Finset.Icc 1 N`:
for $\kappa > 0$ and $K \ge 1$, there exists $C > 0$ yielding an $O(u^{-u / 2})$ error uniformly
for all $u \ge 1$, squarefree moduli $P$, intervals $\{1, \dots, N\}$, nonnegative weights $a$, and
one-sided sieve densities $g$ of dimension $(\kappa, K)$. -/
theorem exists_abs_siftedSum_Icc_sub_le_rpow {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ), Squarefree P → ∀ (a g : ℕ → ℝ) (N : ℕ),
      (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) →
      ∀ (X z : ℝ), 0 ≤ X → 2 ≤ z →
        Nat.IsOneSidedSieveDimension P g κ K →
        (∀ p ∈ P.primeFactors, (p : ℝ) ≤ z) →
        ∀ u : ℝ, 1 ≤ u →
          |(Finset.Icc 1 N).siftedSum a (Nat.gcd · P) - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
            C * u ^ (-u / 2) * X * (∏ p ∈ P.primeFactors, (1 - g p)) +
              ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z ^ u),
                |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| :=
  ⟨superExpConst κ K, superExpConst_pos hκ hK,
    fun _ hP _ _ _ ha _ _ hX hz hdim hpz _ hu ↦
      abs_siftedSum_sub_le_superExpConst hP ha (f := id) hX hdim hz hpz hu⟩

/-- Uniform super-exponential Fundamental Lemma of Sieve Theory for sifted cardinalities of
arbitrary finite sets of integers $A \subseteq \mathbb{Z}$ and finite prime sets $S$. -/
theorem exists_abs_siftedCard_int_sub_le_rpow {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ (g : ℕ → ℝ) (X y : ℝ), 0 ≤ X → 2 ≤ y →
        Nat.IsOneSidedSieveDimension (∏ p ∈ S, p) g κ K →
        (∀ p ∈ S, (p : ℝ) ≤ y) →
        ∀ u : ℝ, 1 ≤ u →
          |((A.filter (fun a ↦ ∀ p ∈ S, ¬ (p : ℤ) ∣ a)).card : ℝ) -
              X * ∏ p ∈ S, (1 - g p)| ≤
            C * u ^ (-u / 2) * X * (∏ p ∈ S, (1 - g p)) +
              ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
                |((A.filter (fun a ↦ (d : ℤ) ∣ a)).card : ℝ) - g d * X| := by
  refine ⟨superExpConst κ K, superExpConst_pos hκ hK,
    fun A S hS g X y hX hy hdim hpy u hu ↦ ?_⟩
  set P := ∏ p ∈ S, p
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS _ hp) (hS _ hq)).mpr hpq))
    (fun _ hp ↦ (hS _ hp).squarefree)
  have hP_pf : P.primeFactors = S := Nat.primeFactors_prod hS
  have hmain := abs_siftedSum_sub_le_superExpConst (I := A) (a := fun _ ↦ (1 : ℝ))
    (f := Int.natAbs) hP_sq (fun _ _ ↦ zero_le_one) hX hdim hy (fun p hp ↦ hpy p (hP_pf ▸ hp)) hu
  have hsift_eq : A.siftedSum (fun _ ↦ (1 : ℝ)) (fun a ↦ Nat.gcd a.natAbs P) =
      ((A.filter (fun a ↦ ∀ p ∈ S, ¬ (p : ℤ) ∣ a)).card : ℝ) := by
    rw [Finset.siftedSum_one]; congr 2; ext a
    simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    change Nat.Coprime a.natAbs (∏ p ∈ S, p) ↔ _
    rw [Nat.coprime_prod_right_iff]
    exact forall₂_congr fun p hp ↦ by
      rw [Nat.coprime_comm, (hS p hp).coprime_iff_not_dvd, Int.natCast_dvd]
  have hrem_eq : ∀ d : ℕ, (∑ a ∈ A with d ∣ a.natAbs, (1 : ℝ)) =
      ((A.filter (fun a ↦ (d : ℤ) ∣ a)).card : ℝ) := fun d ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext a; simp [Int.natCast_dvd]
  rw [hsift_eq, hP_pf] at hmain
  simpa only [hrem_eq] using hmain

end Finset

namespace BoundingSieve

/-- Uniform super-exponential Fundamental Lemma of Sieve Theory on `BoundingSieve`: for $\kappa > 0$
and $K \ge 1$, there exists $C > 0$ such that every `BoundingSieve` datum sharing one-sided sieve
dimension $(\kappa, K)$ satisfies the $C u^{-u / 2}$ error bound uniformly for all $u \ge 1$. -/
theorem exists_abs_siftedSum_sub_le_rpow {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bs : BoundingSieve), 0 ≤ bs.totalMass →
      ∀ z : ℝ, 2 ≤ z →
        Nat.IsOneSidedSieveDimension bs.prodPrimes bs.nu κ K →
        (∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
        ∀ u : ℝ, 1 ≤ u →
          |bs.siftedSum - bs.totalMass * ∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)| ≤
            C * u ^ (-u / 2) * bs.totalMass *
                (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) +
              ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z ^ u), |bs.rem d| := by
  obtain ⟨C, hC, hbound⟩ := Finset.exists_abs_siftedSum_sub_le_rpow (ι := ℕ) hκ hK
  refine ⟨C, hC, fun bs hX z hz hdim hpz u hu ↦ ?_⟩
  have h := hbound bs.support bs.prodPrimes bs.prodPrimes_squarefree bs.weights id bs.nu
    (fun n _ ↦ bs.weights_nonneg n) bs.totalMass z hX hz hdim hpz u hu
  have hsift : bs.siftedSum =
      bs.support.siftedSum bs.weights (fun n ↦ Nat.gcd n bs.prodPrimes) := by
    rw [bs.siftedSum_eq_finset_siftedSum]; simp only [Finset.siftedSum_def, Nat.gcd_comm]
  have hrem : ∀ d : ℕ, (∑ n ∈ bs.support with d ∣ n, bs.weights n) - bs.nu d * bs.totalMass =
      bs.rem d := fun d ↦ by
    have hm := bs.multSum_eq_main_err d
    have : ∑ n ∈ bs.support with d ∣ n, bs.weights n = bs.multSum d := by simp [Finset.sum_filter]
    linarith
  simp only [id_eq] at h; rw [← hsift] at h; simpa only [hrem] using h

end BoundingSieve

namespace Nat

/-! ### Koukoulopoulos Sieve Axioms and Bridge to One-Sided Sieve Dimension -/

/-- Koukoulopoulos's Mertens-type sieve density axioms on prime divisors of $P$ with sieve dimension
$\kappa \ge 0$, upper bound $k \ge 0$, non-degeneracy margin $\varepsilon \in (0, 1]$, and Mertens
error constant $C_2 \ge 0$: $d \mapsto \nu(d) / d$ is multiplicative on divisors of $P$,
$0 \le \nu(p) \le \min(k, (1 - \varepsilon) p)$ for every $p \in P.\mathrm{primeFactors}$, and
$|\sum_{p \mid P,\, p \le w} \nu(p) \log p / p - \kappa \log w| \le C_2$ for all $1 \le w$ bounded
above by some prime factor of $P$. -/
def IsKoukoulopoulosSieveDensity (P : ℕ) (ν : ℕ → ℝ) (κ k ε C₂ : ℝ) : Prop :=
  0 ≤ κ ∧ 0 ≤ k ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C₂ ∧
    IsMultiplicativeOnDivisors P (fun d ↦ ν d / (d : ℝ)) ∧
    (∀ p ∈ P.primeFactors, 0 ≤ ν p ∧ ν p ≤ min k ((1 - ε) * (p : ℝ))) ∧
    ∀ w : ℝ, 1 ≤ w → (∃ p ∈ P.primeFactors, w ≤ (p : ℝ)) →
      |(∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ w),
          ν p * Real.log (p : ℝ) / (p : ℝ)) - κ * Real.log w| ≤ C₂

/-- Definitional characterization of `Nat.IsKoukoulopoulosSieveDensity`. -/
@[simp, grind =]
lemma isKoukoulopoulosSieveDensity_iff {P : ℕ} {ν : ℕ → ℝ} {κ k ε C₂ : ℝ} :
    IsKoukoulopoulosSieveDensity P ν κ k ε C₂ ↔
      0 ≤ κ ∧ 0 ≤ k ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C₂ ∧
        IsMultiplicativeOnDivisors P (fun d ↦ ν d / (d : ℝ)) ∧
        (∀ p ∈ P.primeFactors, 0 ≤ ν p ∧ ν p ≤ min k ((1 - ε) * (p : ℝ))) ∧
        ∀ w : ℝ, 1 ≤ w → (∃ p ∈ P.primeFactors, w ≤ (p : ℝ)) →
          |(∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ w),
              ν p * Real.log (p : ℝ) / (p : ℝ)) - κ * Real.log w| ≤ C₂ := Iff.rfl

/-- At $P = 1$, the unit indicator density satisfies `Nat.IsKoukoulopoulosSieveDensity` for any
admissible parameters. -/
lemma isKoukoulopoulosSieveDensity_one {κ k ε C₂ : ℝ} (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hC₂ : 0 ≤ C₂) :
    IsKoukoulopoulosSieveDensity 1 (fun d ↦ if d = 1 then 1 else 0) κ k ε C₂ := by
  refine isKoukoulopoulosSieveDensity_iff.mpr ⟨hκ, hk, hε0, hε1, hC₂, ?_, by simp, by simp⟩
  refine isMultiplicativeOnDivisors_iff.mpr ⟨by simp, fun a b _ _ _ ↦ ?_⟩
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, mul_eq_one]

/-- Active-locus prime witness ($P = 2$, $\nu \equiv 1$): the Eratosthenes density satisfies
`Nat.IsKoukoulopoulosSieveDensity 2 (fun _ ↦ 1) 1 1 (1 / 2) 1`. -/
lemma isKoukoulopoulosSieveDensity_two_one :
    IsKoukoulopoulosSieveDensity 2 (fun _ ↦ (1 : ℝ)) 1 1 (1 / 2) 1 := by
  refine isKoukoulopoulosSieveDensity_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      isMultiplicativeOnDivisors_iff.mpr ⟨by norm_num, fun _ _ _ _ _ ↦ by push_cast; ring⟩,
      fun p hp ↦ by rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp; subst hp; norm_num,
      fun w hw ⟨p, hp, hwp⟩ ↦ ?_⟩
  rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp; subst hp
  rw [Nat.prime_two.primeFactors, Finset.filter_singleton]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogw_nn := Real.log_nonneg hw
  have hlogw_le : Real.log w ≤ Real.log 2 := Real.log_le_log (by linarith) (by simpa using hwp)
  split_ifs with h2w
  · rw [Finset.sum_singleton, show w = 2 from le_antisymm (by simpa using hwp) h2w, abs_le]
    constructor <;> norm_num <;> linarith
  · rw [Finset.sum_empty, abs_le]; constructor <;> linarith

/-- Active-locus composite witness ($P = 6$, $\nu \equiv 1$): the Eratosthenes density satisfies
`Nat.IsKoukoulopoulosSieveDensity 6 (fun _ ↦ 1) 1 1 (1 / 2) 2`. -/
lemma isKoukoulopoulosSieveDensity_six_one :
    IsKoukoulopoulosSieveDensity 6 (fun _ ↦ (1 : ℝ)) 1 1 (1 / 2) 2 := by
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    have hcop : Nat.Coprime 2 3 := by decide
    rw [show (6 : ℕ) = 2 * 3 by rfl, hcop.primeFactors_mul, Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]; rfl
  refine isKoukoulopoulosSieveDensity_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      isMultiplicativeOnDivisors_iff.mpr ⟨by norm_num, fun _ _ _ _ _ ↦ by push_cast; ring⟩,
      fun p hp ↦ by
        rw [hpf6] at hp; rcases Finset.mem_insert.mp hp with rfl | hp3
        · norm_num
        · rw [Finset.mem_singleton.mp hp3]; norm_num,
      fun w hw ⟨p, hp, hwp⟩ ↦ ?_⟩
  have hw3 : w ≤ 3 := by
    rw [hpf6] at hp; rcases Finset.mem_insert.mp hp with rfl | hp3
    · linarith [show w ≤ (2 : ℝ) by simpa using hwp]
    · rw [Finset.mem_singleton.mp hp3] at hwp; simpa using hwp
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlogw_nn := Real.log_nonneg hw
  have hlogw_le : Real.log w ≤ Real.log 3 := Real.log_le_log (by linarith) hw3
  have hterm_nn : ∀ q ∈ (6 : ℕ).primeFactors, 0 ≤ (1 : ℝ) * Real.log (q : ℝ) / (q : ℝ) :=
    fun q hq ↦ div_nonneg (mul_nonneg zero_le_one
      (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hq).pos)))
      (by positivity)
  have hsum_nn : 0 ≤ ∑ q ∈ (6 : ℕ).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ w),
      (1 : ℝ) * Real.log (q : ℝ) / (q : ℝ) :=
    Finset.sum_nonneg fun q hq ↦ hterm_nn q (Finset.mem_filter.mp hq).1
  have hsum_le : ∑ q ∈ (6 : ℕ).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ w),
      (1 : ℝ) * Real.log (q : ℝ) / (q : ℝ) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ ↦
      hterm_nn q hq).trans (by
        rw [hpf6, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; norm_num; linarith)
  rw [abs_le]; constructor <;> linarith

/-- Satisfiability witness for `Nat.IsKoukoulopoulosSieveDensity`. -/
lemma exists_isKoukoulopoulosSieveDensity :
    ∃ (P : ℕ) (ν : ℕ → ℝ) (κ k ε C₂ : ℝ), IsKoukoulopoulosSieveDensity P ν κ k ε C₂ :=
  ⟨6, fun _ ↦ 1, 1, 1, 1 / 2, 2, isKoukoulopoulosSieveDensity_six_one⟩

/-- The identically zero function fails `Nat.IsKoukoulopoulosSieveDensity`. -/
lemma not_isKoukoulopoulosSieveDensity_zero (P : ℕ) (κ k ε C₂ : ℝ) :
    ¬ IsKoukoulopoulosSieveDensity P (fun _ ↦ 0) κ k ε C₂ := fun h ↦ by
  have hmult := (isKoukoulopoulosSieveDensity_iff.mp h).2.2.2.2.2.1
  have h1 := (isMultiplicativeOnDivisors_iff.mp hmult).1
  norm_num at h1

/-- Non-tautology witness for `Nat.IsKoukoulopoulosSieveDensity`. -/
lemma exists_not_isKoukoulopoulosSieveDensity (P : ℕ) (κ k ε C₂ : ℝ) :
    ∃ ν : ℕ → ℝ, ¬ IsKoukoulopoulosSieveDensity P ν κ k ε C₂ :=
  ⟨fun _ ↦ 0, not_isKoukoulopoulosSieveDensity_zero P κ k ε C₂⟩

private lemma sum_Icc_sub_mul_eq (M f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (M n - M (n - 1)) * f n =
      M b * f b - M (a - 1) * f a + ∑ n ∈ Finset.Ico a b, M n * (f n - f (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp; ring
  | succ k hak ih =>
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih,
      Finset.sum_Ico_succ_top hak, Nat.add_sub_cancel]; ring

private lemma sum_Ico_sub_eq (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring

private lemma abel_sum_Icc_log_le {M : ℕ → ℝ} {κ C₂ : ℝ} (hκ : 0 ≤ κ) (hC₂ : 0 ≤ C₂)
    {a b : ℕ} (ha2 : 2 ≤ a) (hab : a ≤ b)
    (hM : ∀ n : ℕ, a - 1 ≤ n → n ≤ b → |M n - κ * Real.log (n : ℝ)| ≤ C₂) :
    ∑ n ∈ Finset.Icc a b, (M n - M (n - 1)) * (Real.log (n : ℝ))⁻¹ ≤
      κ + 2 * C₂ / Real.log 2 + κ * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦ (Real.log (m : ℝ))⁻¹
  rw [sum_Icc_sub_mul_eq M f hab]
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hterm_b : M b * f b ≤ κ + C₂ * f b :=
    (mul_le_mul_of_nonneg_right
      (show M b ≤ κ * Real.log (b : ℝ) + C₂ by linarith [(abs_le.mp (hM b (by omega) le_rfl)).2])
      (inv_pos.mpr hlogb_pos).le).trans_eq (by simp only [f]; field_simp [hlogb_pos.ne'])
  have hterm_a : -M (a - 1) * f a ≤ C₂ * f a := by
    have hMa : -M (a - 1) ≤ C₂ - κ * Real.log ((a - 1 : ℕ) : ℝ) := by
      linarith [(abs_le.mp (hM (a - 1) le_rfl (by omega))).1]
    have hlog_am1 : 0 ≤ Real.log ((a - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ a - 1 by omega))
    exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_pos.mpr hloga_pos).le
  have hterm_mid : ∑ n ∈ Finset.Ico a b, M n * (f n - f (n + 1)) ≤
      κ * (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) + C₂ * (f a - f b) := by
    have hstep : ∀ n ∈ Finset.Ico a b, M n * (f n - f (n + 1)) ≤
        κ * (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) +
          C₂ * (f n - f (n + 1)) := fun n hn ↦ by
      rcases Finset.mem_Ico.mp hn with ⟨hna, hnb⟩
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
      have hfd_nn : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr ((inv_le_inv₀ hln1_pos hln_pos).mpr
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
          (by exact_mod_cast Nat.le_succ n)))
      have hlog_step : Real.log (n : ℝ) * (f n - f (n + 1)) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hln_pos hln1_pos)
        rw [Real.log_div hln_pos.ne' hln1_pos.ne'] at h1
        have hid : Real.log (n : ℝ) * (f n - f (n + 1)) =
            1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
          simp only [f]; field_simp [hln_pos.ne', hln1_pos.ne']
        linarith
      have hm1 := mul_le_mul_of_nonneg_right (show M n ≤ κ * Real.log (n : ℝ) + C₂ by
        linarith [(abs_le.mp (hM n (by omega) (by omega))).2]) hfd_nn
      have hm2 := mul_le_mul_of_nonneg_left hlog_step hκ
      linarith
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Ico_sub_eq (fun m ↦ Real.log (Real.log (m : ℝ))) hab,
      show ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b by
        simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using sum_Ico_sub_eq (fun m ↦ -f m) hab]
  have hC2_fa : 2 * C₂ * f a ≤ 2 * C₂ / Real.log 2 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hloga_pos (Real.log_pos one_lt_two)).mpr
      (Real.log_le_log (by norm_num) (by exact_mod_cast ha2))) (by linarith)
  rw [Real.log_div hlogb_pos.ne' hloga_pos.ne']; linarith

private lemma sum_primeFactors_div_le_of_isKoukoulopoulosSieveDensity {P : ℕ} {ν : ℕ → ℝ}
    {κ k ε C₂ w z : ℝ} (hkouk : IsKoukoulopoulosSieveDensity P ν κ k ε C₂)
    (hw : 2 ≤ w) (hwz : w ≤ z) (hzp : ∃ p ∈ P.primeFactors, z ≤ (p : ℝ)) :
    (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z), ν p / (p : ℝ)) ≤
      κ + 2 * C₂ / Real.log 2 + κ * Real.log (Real.log z / Real.log w) := by
  rcases isKoukoulopoulosSieveDensity_iff.mp hkouk with ⟨hκ, _, _, _, hC₂, _, _, hmertens⟩
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlog_ratio_nn : 0 ≤ Real.log (Real.log z / Real.log w) :=
    Real.log_nonneg ((one_le_div hlogw_pos).mpr (Real.log_le_log (by linarith) hwz))
  let a : ℕ := ⌈w⌉₊; let b : ℕ := ⌊z⌋₊
  by_cases hab : a ≤ b
  · have ha2 : 2 ≤ a := by
      by_contra hlt; have : (a : ℝ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by omega)
      linarith [Nat.le_ceil w]
    have hwa : w ≤ (a : ℝ) := Nat.le_ceil w; have hbz : (b : ℝ) ≤ z := Nat.floor_le (by linarith)
    let M : ℕ → ℝ := fun m ↦ ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ (m : ℝ)),
      ν p * Real.log (p : ℝ) / (p : ℝ)
    have hdiff : ∀ n ∈ Finset.Icc a b,
        (M n - M (n - 1)) * (Real.log (n : ℝ))⁻¹ =
          if n ∈ P.primeFactors then ν n / (n : ℝ) else 0 := fun n hn ↦ by
      have hna := (Finset.mem_Icc.mp hn).1
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      by_cases hnp : n ∈ P.primeFactors
      · have hins : P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ (n : ℝ)) =
            insert n (P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ ((n - 1 : ℕ) : ℝ))) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_insert, Nat.cast_le]
          exact ⟨fun ⟨hp, hpn⟩ ↦ (eq_or_lt_of_le hpn).imp id (fun _ ↦ ⟨hp, by omega⟩),
            fun h ↦ h.elim (fun heq ↦ heq.symm ▸ ⟨hnp, le_rfl⟩) (fun ⟨hp, _⟩ ↦ ⟨hp, by omega⟩)⟩
        have hn_not : n ∉ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ ((n - 1 : ℕ) : ℝ)) := by
          simp only [Finset.mem_filter, Nat.cast_le]; omega
        simp only [M, hins, Finset.sum_insert hn_not, add_sub_cancel_right, hnp, ↓reduceIte]
        field_simp [hlogn_pos.ne']
      · have heq : P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ (n : ℝ)) =
            P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ ((n - 1 : ℕ) : ℝ)) := by
          ext p; simp only [Finset.mem_filter, Nat.cast_le]
          exact ⟨fun ⟨hp, hpn⟩ ↦ ⟨hp, by have : p ≠ n := fun h ↦ hnp (h ▸ hp); omega⟩,
            fun ⟨hp, _⟩ ↦ ⟨hp, by omega⟩⟩
        simp only [M, heq, sub_self, zero_mul, hnp, ↓reduceIte]
    have hsum_eq : (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z),
        ν p / (p : ℝ)) = ∑ n ∈ Finset.Icc a b, (M n - M (n - 1)) * (Real.log (n : ℝ))⁻¹ := by
      rw [Finset.sum_congr rfl hdiff, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, a, b, Nat.ceil_le,
        Nat.le_floor_iff (by linarith : 0 ≤ z)]; tauto
    rw [hsum_eq]
    refine (abel_sum_Icc_log_le hκ hC₂ ha2 hab fun n hna hnb ↦ ?_).trans ?_
    · rcases hzp with ⟨p, hp, hzp'⟩
      exact hmertens (n : ℝ) (by exact_mod_cast (show 1 ≤ n by omega))
        ⟨p, hp, ((Nat.cast_le.mpr hnb).trans hbz).trans hzp'⟩
    · have hlogb_pos : 0 < Real.log (b : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < b by omega))
      have hloga_pos : 0 < Real.log (a : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < a by omega))
      have hlog_le : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤
          Real.log (Real.log z / Real.log w) :=
        Real.log_le_log (_root_.div_pos hlogb_pos hloga_pos)
          (div_le_div₀ (Real.log_nonneg (by linarith))
            (Real.log_le_log (by exact_mod_cast (show 0 < b by omega)) hbz)
            hlogw_pos (Real.log_le_log (by linarith) hwa))
      linarith [mul_le_mul_of_nonneg_left hlog_le hκ]
  · have hemp : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ ⟨hwp, hpz'⟩
      have h1 : a ≤ p := Nat.ceil_le.mpr hwp; have h2 : p ≤ b := Nat.le_floor hpz'; omega
    rw [hemp, Finset.sum_empty]; have := Real.log_pos one_lt_two; positivity

private lemma sum_sq_inv_le_one {S : Finset ℕ} (hS : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S, ((1 : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := by
  let N : ℕ := S.sup id + 2
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_Icc.mpr
    ⟨hS n hn, (Finset.le_sup (f := id) hn).trans (Nat.le_add_right _ 2)⟩)
    fun _ _ _ ↦ sq_nonneg _).trans
    ((Finset.sum_le_sum (g := fun n ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))
      fun n hn ↦ ?_).trans ?_)
  · have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    rw [div_pow, one_pow, div_sub_div _ _ hnm1_pos.ne' hn_pos.ne',
      div_le_div_iff₀ (sq_pos_of_pos hn_pos) (mul_pos hnm1_pos hn_pos),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; nlinarith
  · have htel : ∀ M : ℕ, 2 ≤ M →
        ∑ n ∈ Finset.Icc 2 M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (M : ℝ) := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih, Nat.add_sub_cancel]; ring
    rw [htel N (by omega)]; have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-- Explicit bridge from `Nat.IsKoukoulopoulosSieveDensity` to `Nat.IsOneSidedSieveDimension`:
every density $\nu$ satisfying Koukoulopoulos's axioms with parameters
$(\kappa, k, \varepsilon, C_2)$ has one-sided sieve dimension $\max(\kappa, 1)$ with explicit
uniform constant $K = \exp(\kappa + 2 C_2 / \log 2 + k^2 / \varepsilon) \ge 1$. -/
theorem isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity {P : ℕ} {ν : ℕ → ℝ}
    {κ k ε C₂ : ℝ} (hkouk : IsKoukoulopoulosSieveDensity P ν κ k ε C₂) :
    IsOneSidedSieveDimension P (fun d ↦ ν d / (d : ℝ)) (max κ 1)
      (Real.exp (κ + 2 * C₂ / Real.log 2 + k ^ 2 / ε)) := by
  rcases isKoukoulopoulosSieveDensity_iff.mp hkouk with ⟨hκ, _, hε0, _, hC₂, hmult, hν_bd, _⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK1 : 1 ≤ Real.exp (κ + 2 * C₂ / Real.log 2 + k ^ 2 / ε) := Real.one_le_exp (by positivity)
  have hgp : ∀ p ∈ P.primeFactors, 0 ≤ ν p / (p : ℝ) ∧ ν p / (p : ℝ) < 1 := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hle_eps : ν p ≤ (1 - ε) * (p : ℝ) := (hν_bd p hp).2.trans (min_le_right _ _)
    exact ⟨div_nonneg (hν_bd p hp).1 hp_pos.le, (div_lt_one hp_pos).mpr (by nlinarith)⟩
  refine isOneSidedSieveDimension_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one (le_max_right κ 1), hK1, hmult, hgp, fun w z hw hwz ↦ ?_⟩
  let S := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hdiv_ge1 : 1 ≤ Real.log z / Real.log w :=
    (one_le_div hlogw_pos).mpr (Real.log_le_log (by linarith) hwz)
  by_cases hS : S.Nonempty
  · let p₀ := S.max' hS
    have hp₀_mem : p₀ ∈ S := Finset.max'_mem S hS
    have hwp₀ : w ≤ (p₀ : ℝ) := (Finset.mem_filter.mp hp₀_mem).2.1
    have hS_sub : S ⊆ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ (p₀ : ℝ)) :=
      fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2.1, Nat.cast_le.mpr (Finset.le_max' S p hp)⟩
    have hlin : ∑ p ∈ S, ν p / (p : ℝ) ≤
        κ + 2 * C₂ / Real.log 2 + κ * Real.log (Real.log z / Real.log w) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub
        fun p hp _ ↦ (hgp p (Finset.mem_filter.mp hp).1).1).trans
        ((sum_primeFactors_div_le_of_isKoukoulopoulosSieveDensity hkouk hw hwp₀
          ⟨p₀, (Finset.mem_filter.mp hp₀_mem).1, le_rfl⟩).trans ?_)
      have hlog_le := Real.log_le_log (_root_.div_pos (Real.log_pos (by linarith)) hlogw_pos)
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by linarith) (Finset.mem_filter.mp hp₀_mem).2.2.le) hlogw_pos.le)
      linarith [mul_le_mul_of_nonneg_left hlog_le hκ]
    have hsq : (∑ p ∈ S, (ν p / (p : ℝ)) ^ 2 / ε) ≤ k ^ 2 / ε := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hε0.le)
      calc ∑ p ∈ S, (ν p / (p : ℝ)) ^ 2
          ≤ ∑ p ∈ S, (k * (1 / (p : ℝ))) ^ 2 := Finset.sum_le_sum fun p hp ↦ by
            have hpP := (Finset.mem_filter.mp hp).1
            have hp_pos : (0 : ℝ) < (p : ℝ) :=
              by exact_mod_cast (Nat.prime_of_mem_primeFactors hpP).pos
            exact pow_le_pow_left₀ (hgp p hpP).1 (by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right ((hν_bd p hpP).2.trans (min_le_left _ _))
                hp_pos.le) 2
        _ = k ^ 2 * ∑ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
        _ ≤ k ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_sq_inv_le_one fun p hp ↦
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le) (sq_nonneg k)
        _ = k ^ 2 := mul_one _
    have hprod_exp : (∏ p ∈ S, (1 - ν p / (p : ℝ))⁻¹) ≤
        Real.exp (∑ p ∈ S, (ν p / (p : ℝ) + (ν p / (p : ℝ)) ^ 2 / ε)) := by
      rw [Real.exp_sum]
      refine prod_le_prod_of_nonneg (fun p hp ↦
        inv_nonneg.mpr (sub_pos.mpr (hgp p (Finset.mem_filter.mp hp).1).2).le) fun p hp ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpP).pos
      set x := ν p / (p : ℝ)
      have hx1 : ε ≤ 1 - x := by
        linarith [(div_le_iff₀ hp_pos).mpr ((hν_bd p hpP).2.trans (min_le_right _ _))]
      have hid : (1 - x)⁻¹ = 1 + x + x ^ 2 / (1 - x) := by
        field_simp [(lt_of_lt_of_le hε0 hx1).ne']; ring
      have hle : (1 - x)⁻¹ ≤ 1 + (x + x ^ 2 / ε) := by
        rw [hid]; linarith [div_le_div_of_nonneg_left (sq_nonneg x) hε0 hx1]
      exact hle.trans (by linarith [Real.add_one_le_exp (x + x ^ 2 / ε)])
    refine hprod_exp.trans ?_
    rw [Finset.sum_add_distrib]
    calc Real.exp ((∑ p ∈ S, ν p / (p : ℝ)) + ∑ p ∈ S, (ν p / (p : ℝ)) ^ 2 / ε)
        ≤ Real.exp ((κ + 2 * C₂ / Real.log 2 + k ^ 2 / ε) +
            κ * Real.log (Real.log z / Real.log w)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (κ + 2 * C₂ / Real.log 2 + k ^ 2 / ε) * (Real.log z / Real.log w) ^ κ := by
          rw [Real.exp_add, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hdiv_ge1), mul_comm κ]
      _ ≤ Real.exp (κ + 2 * C₂ / Real.log 2 + k ^ 2 / ε) *
            (Real.log z / Real.log w) ^ (max κ 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hdiv_ge1 (le_max_left κ 1)) (Real.exp_pos _).le
  · change (∏ p ∈ S, (1 - ν p / (p : ℝ))⁻¹) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.prod_empty]
    exact one_le_mul_of_one_le_of_one_le hK1
      (Real.one_le_rpow hdiv_ge1 (le_trans zero_le_one (le_max_right κ 1)))

/-- Existential bridge from `Nat.IsKoukoulopoulosSieveDensity` to `Nat.IsOneSidedSieveDimension`:
for fixed $\kappa, C_2 \ge 0$, $k \in \mathbb{R}$, and $\varepsilon > 0$, there exists a uniform
constant $K \ge 1$ such that every $(P, \nu)$ satisfying Koukoulopoulos's axioms has one-sided
sieve dimension $(\max(\kappa, 1), K)$. -/
theorem exists_isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity {κ : ℝ} (k : ℝ) {ε C₂ : ℝ}
    (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hC₂ : 0 ≤ C₂) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : ℕ) (ν : ℕ → ℝ),
      IsKoukoulopoulosSieveDensity P ν κ k ε C₂ →
        IsOneSidedSieveDimension P (fun d ↦ ν d / (d : ℝ)) (max κ 1) K := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨Real.exp (κ + 2 * C₂ / Real.log 2 + k ^ 2 / ε),
    Real.one_le_exp (by positivity),
    fun _ _ hkouk ↦ isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity hkouk⟩

end Nat

namespace Finset

/-- The Fundamental Lemma of Sieve Theory under Koukoulopoulos's sieve axioms: for any parameters
$\kappa, C_2 \ge 0$, $k \in \mathbb{R}$, and $\varepsilon > 0$, there exists $C > 0$ such that for
every finite set of integers $A \subseteq \mathbb{Z}$, finite set of primes $S$ with $p \le y$
($y \ge 2$), density $\nu$ satisfying `Nat.IsKoukoulopoulosSieveDensity`, mass $X \ge 0$, and
$u \ge 1$, the sifted cardinality satisfies
$|\#\{a \in A : \forall p \in S,\, p \nmid a\} - X \prod_{p \in S} (1 - \nu(p) / p)| \le
C u^{-u / 2} X \prod_{p \in S} (1 - \nu(p) / p) +
\sum_{d \mid \prod S,\, d \le y^u} |A_d - (\nu(d) / d) X|$. -/
theorem fundamentalLemma_of_isKoukoulopoulosSieveDensity {κ : ℝ} (k : ℝ) {ε C₂ : ℝ}
    (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ (y : ℝ), 2 ≤ y → (∀ p ∈ S, (p : ℝ) ≤ y) →
      ∀ (ν : ℕ → ℝ) (X : ℝ), 0 ≤ X →
        Nat.IsKoukoulopoulosSieveDensity (∏ p ∈ S, p) ν κ k ε C₂ →
        ∀ u : ℝ, 1 ≤ u →
          |((A.filter (fun a ↦ ∀ p ∈ S, ¬ (p : ℤ) ∣ a)).card : ℝ) -
              X * ∏ p ∈ S, (1 - ν p / (p : ℝ))| ≤
            C * u ^ (-u / 2) * X * (∏ p ∈ S, (1 - ν p / (p : ℝ))) +
              ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ y ^ u),
                |((A.filter (fun a ↦ (d : ℤ) ∣ a)).card : ℝ) - (ν d / (d : ℝ)) * X| := by
  obtain ⟨K, hK, hK_dim⟩ :=
    Nat.exists_isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity k hκ hε0 hC₂
  obtain ⟨C, hC, hbound⟩ := Finset.exists_abs_siftedCard_int_sub_le_rpow
    (lt_of_lt_of_le zero_lt_one (le_max_right κ 1)) hK
  exact ⟨C, hC, fun A S hS y hy hpy ν X hX hkouk u hu ↦
    hbound A S hS (fun d ↦ ν d / (d : ℝ)) X y hX hy (hK_dim _ ν hkouk) hpy u hu⟩

/-- Specialization of `Finset.fundamentalLemma_of_isKoukoulopoulosSieveDensity` to the exact sieve
threshold $y = \max S$ for every nonempty finite set of primes $S$. -/
theorem fundamentalLemma_max'_of_isKoukoulopoulosSieveDensity {κ : ℝ} (k : ℝ) {ε C₂ : ℝ}
    (hκ : 0 ≤ κ) (hε0 : 0 < ε) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (S : Finset ℕ) (hS_ne : S.Nonempty),
      (∀ p ∈ S, p.Prime) →
      ∀ (ν : ℕ → ℝ) (X : ℝ), 0 ≤ X →
        Nat.IsKoukoulopoulosSieveDensity (∏ p ∈ S, p) ν κ k ε C₂ →
        ∀ u : ℝ, 1 ≤ u →
          |((A.filter (fun a ↦ ∀ p ∈ S, ¬ (p : ℤ) ∣ a)).card : ℝ) -
              X * ∏ p ∈ S, (1 - ν p / (p : ℝ))| ≤
            C * u ^ (-u / 2) * X * (∏ p ∈ S, (1 - ν p / (p : ℝ))) +
              ∑ d ∈ (∏ p ∈ S, p).divisors.filter
                  (fun d : ℕ ↦ (d : ℝ) ≤ (S.max' hS_ne : ℝ) ^ u),
                |((A.filter (fun a ↦ (d : ℤ) ∣ a)).card : ℝ) - (ν d / (d : ℝ)) * X| := by
  obtain ⟨C, hC, hfl⟩ := fundamentalLemma_of_isKoukoulopoulosSieveDensity k hκ hε0 hC₂
  refine ⟨C, hC, fun A S hS_ne hS ν X hX hkouk u hu ↦
    hfl A S hS (S.max' hS_ne : ℝ)
      (Nat.ofNat_le_cast.mpr (hS _ (Finset.max'_mem S hS_ne)).two_le)
      (fun p hp ↦ Nat.cast_le.mpr (Finset.le_max' S p hp)) ν X hX hkouk u hu⟩

end Finset
