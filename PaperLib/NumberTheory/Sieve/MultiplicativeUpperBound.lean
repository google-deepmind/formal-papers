module

public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Multiplicative Upper Bounds and Progression Prime Counts

Elementary multiplicative upper bounds of Halberstam--Richert and Iwaniec--Kowalski type for
bounded submultiplicative functions $f : \mathbb{N} \to [0, 1]$, together with applications to
integers avoiding primes in a coprime arithmetic progression and explicit prime-counting bounds
in arithmetic progressions.

## Main declarations

- `Nat.sum_Icc_div_le_prod_inv_sub`: Euler product reciprocal majorant
  $\sum_{1 \le n \le N} f(n)/n \le \prod_{p \le N} (1 - f(p)/p)^{-1}$ for bounded
  submultiplicative $f : \mathbb{N} \to [0, 1]$ with $f(1) = 1$.
- `Nat.sum_Icc_mul_log_le_const_mul_sum_div`: logarithmically weighted Halberstam--Richert bound
  $\sum_{1 \le n \le X} f(n) \log n \le (\log 4 + 4) X \sum_{1 \le m \le X} f(m) / m$.
- `Nat.sum_Icc_le_sqrt_add_mul_prod_inv_sub`: Halberstam--Richert / Iwaniec--Kowalski upper bound
  for $\sum_{1 \le n \le X} f(n)$ in terms of the truncated Euler product over $p \le X$.
- `Nat.exists_card_Icc_no_prime_dvd_mod_le`: upper bound $O(X / (\log X)^{1 / \varphi(A)})$ for
  integers $1 \le n \le X$ having no prime factor $p \ge p_0$ in a coprime residue class
  $B \pmod A$.
- `Nat.exists_prime_mod_card_ge`: asymptotic lower bound $c X / \log X \le \pi(X; d, a)$ for
  coprime progressions $(d, a)$ from Siegel--Walfisz for $\vartheta(X; d, a)$.
- `Nat.card_primesLE_le_div_log`: explicit Chebyshev upper bound $\pi(X) \le 5 X / \log X$
  for $X \ge 3$.
- `Nat.card_primesMod_le_mul_div_totient_log`: explicit Brun--Titchmarsh upper bound
  $\pi(X; d, a) \le 18 X / (\varphi(d) \log X)$ for $X \ge 3$ and $d^2 \le X$.

## References

* Alex Kontorovich, Xin Zhang, *On the Local-Global Conjecture for Combinatorial Period Lengths
  of Closed Billiards on the Regular Pentagon*, arXiv:2409.10682 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Finset

namespace Nat

/-! ### Elementary real, logarithmic, and finite-sum estimates -/

private lemma one_le_log_of_three_le {X : ℝ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  simpa [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hX)

private lemma log_le_sqrt_of_pos {X : ℝ} (hX : 0 < X) : Real.log X ≤ Real.sqrt X := by
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hsq zero_lt_two)
  rw [Real.log_div hsq.ne' two_ne_zero] at h1
  have h2 : Real.log (Real.sqrt X) ≤ Real.sqrt X / 2 := by linarith [Real.log_two_le_one]
  have h3 : Real.log X = 2 * Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX.le]; ring
  linarith

private lemma sqrt_le_div_log_of_three_le {X : ℝ} (hX : 3 ≤ X) :
    Real.sqrt X ≤ X / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX)
  rw [le_div_iff₀ hlog]
  calc
    Real.sqrt X * Real.log X ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hXpos) (Real.sqrt_nonneg X)
    _ = X := Real.mul_self_sqrt hXpos.le

private lemma log_inv_one_sub_le {t : ℝ} (ht : t ≤ 1 / 2) :
    Real.log ((1 - t)⁻¹) ≤ t + 2 * t ^ 2 := by
  have h1t : 0 < 1 - t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  have hsub : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [h1t.ne']; ring
  have hrat : t / (1 - t) ≤ t + 2 * t ^ 2 := by
    rw [div_le_iff₀ h1t]
    nlinarith [sq_nonneg t]
  linarith

private lemma sum_range_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ range K, r ^ k) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hne : r ≠ 1 := hr1.ne
  rw [geom_sum_eq hne, inv_eq_one_div]
  have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hne, h1r.ne']; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) h1r.le

private lemma sum_Icc_inv_sq_le_one (N : ℕ) :
    (∑ k ∈ Icc 2 N, 1 / (k : ℝ) ^ 2) ≤ 1 := by
  by_cases hN : 2 ≤ N
  · have hstep : ∀ k : ℕ, 2 ≤ k →
        1 / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
          1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        field_simp [hk1.ne', hkp.ne']
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hk1 hkp) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hkp.le
    have htel : ∀ M : ℕ, 2 ≤ M → (∑ k ∈ Icc 2 M, 1 / (k : ℝ) ^ 2) ≤ 1 - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => norm_num
      | succ j hj ihj =>
        rw [sum_Icc_succ_top (by omega : 2 ≤ j + 1)]
        have hs := hstep (j + 1) (by omega)
        rw [Nat.add_sub_cancel] at hs
        linarith
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith [htel N hN]
  · rw [Icc_eq_empty (by omega), sum_empty]
    norm_num

private lemma sum_primesLE_inv_sq_le_one (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Icc 2 N := fun p hp ↦ by
    rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
    exact mem_Icc.mpr ⟨hpr.two_le, hle⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_Icc_inv_sq_le_one N)

/-! ### Euler product reciprocal majorant for bounded submultiplicative functions -/

private lemma submult_pow_le {f : ℕ → ℝ} (hf1 : f 1 = 1) (hf0 : ∀ n, 0 ≤ f n)
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n) {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    f (a ^ k) ≤ (f a) ^ k := by
  induction k with
  | zero => simp [hf1]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (hsub (a ^ m) a (Nat.one_le_pow m a ha) ha).trans
      (mul_le_mul_of_nonneg_right ih (hf0 a))

private lemma submult_finset_prod_le {ι : Type*} {f : ℕ → ℝ}
    (hf1 : f 1 = 1) (hf0 : ∀ n, 0 ≤ f n)
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n)
    (s : Finset ι) {g : ι → ℕ} (hg : ∀ i ∈ s, 1 ≤ g i) :
    f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf1]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    have ha1 : 1 ≤ g a := hg a (mem_insert_self a t)
    have ht1 : ∀ i ∈ t, 1 ≤ g i := fun i hi ↦ hg i (mem_insert_of_mem hi)
    have hpt1 : 1 ≤ ∏ i ∈ t, g i := Finset.one_le_prod ht1
    exact (hsub (g a) (∏ i ∈ t, g i) ha1 hpt1).trans
      (mul_le_mul_of_nonneg_left (ih ht1) (hf0 (g a)))

private lemma eq_prod_primesLE_factorization {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n = ∏ p ∈ Nat.primesLE N, p ^ (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ Nat.primesLE N := fun p hp ↦ by
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)).trans hnN,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn0]
    _ = ∏ p ∈ Nat.primesLE N, p ^ (n.factorization p) := by
      refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpnot
      simp [hpnot]

/-- Euler product reciprocal majorant: for every bounded submultiplicative function
$f : \mathbb{N} \to [0, 1]$ with $f(1) = 1$ and every $N \in \mathbb{N}$,
$\sum_{1 \le n \le N} f(n) / n \le \prod_{p \le N} (1 - f(p) / p)^{-1}$. -/
theorem sum_Icc_div_le_prod_inv_sub {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hf0 : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n / (n : ℝ)) ≤
      ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹ := by
  classical
  let P := Nat.primesLE N
  let K := N + 1
  have hterm : ∀ n ∈ Icc 1 N,
      f n / (n : ℝ) ≤ ∏ p ∈ P, (f p / (p : ℝ)) ^ (n.factorization p) := by
    intro n hn
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hn_eq : n = ∏ p ∈ P, p ^ (n.factorization p) := eq_prod_primesLE_factorization hn1 hnN
    have hf_prod : f n ≤ ∏ p ∈ P, (f p) ^ (n.factorization p) := by
      calc
        f n = f (∏ p ∈ P, p ^ (n.factorization p)) := congrArg f hn_eq
        _ ≤ ∏ p ∈ P, f (p ^ (n.factorization p)) :=
          submult_finset_prod_le hf1 hf0 hsub P fun p hp ↦
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).one_le
        _ ≤ ∏ p ∈ P, (f p) ^ (n.factorization p) :=
          Finset.prod_le_prod₀ (fun p _ ↦ hf0 _) fun p hp ↦
            submult_pow_le hf1 hf0 hsub (Nat.prime_of_mem_primesLE hp).one_le _
    have hn_cast : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [hn_eq]
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ Nat.cast_pow _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    calc
      f n / (n : ℝ) ≤ (∏ p ∈ P, (f p) ^ (n.factorization p)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hf_prod hn_pos.le
      _ = (∏ p ∈ P, (f p) ^ (n.factorization p)) /
            (∏ p ∈ P, (p : ℝ) ^ (n.factorization p)) := by rw [hn_cast]
      _ = ∏ p ∈ P, (f p / (p : ℝ)) ^ (n.factorization p) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ (div_pow _ _ _).symm
  let emb : ℕ → ∀ p ∈ P, ℕ := fun n p _ ↦ n.factorization p
  have hemb_mem : ∀ n ∈ Icc 1 N, emb n ∈ P.pi (fun _ ↦ range K) := by
    intro n hn
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [mem_pi]
    intro p hp
    rw [mem_range]
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE hp).two_le
    have hpow_le : 2 ^ (n.factorization p) ≤ n :=
      (Nat.pow_le_pow_left hp2 _).trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
    have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    dsimp only [emb, K]
    omega
  have hemb_inj : Set.InjOn emb (Icc 1 N : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    rcases mem_Icc.mp hn₁ with ⟨h11, h1N⟩
    rcases mem_Icc.mp hn₂ with ⟨h21, h2N⟩
    rw [eq_prod_primesLE_factorization h11 h1N, eq_prod_primesLE_factorization h21 h2N]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hval : n₁.factorization p = n₂.factorization p := by
      simpa [emb] using congrFun (congrFun hEq p) hp
    rw [hval]
  have hsum_img :
      (∑ n ∈ Icc 1 N, ∏ p ∈ P, (f p / (p : ℝ)) ^ (n.factorization p)) =
        ∑ e ∈ (Icc 1 N).image emb,
          ∏ p ∈ P.attach, (f p.val / (p.val : ℝ)) ^ (e p.val p.property) := by
    rw [Finset.sum_image hemb_inj]
    exact Finset.sum_congr rfl fun n _ ↦
      (Finset.prod_attach P (fun p ↦ (f p / (p : ℝ)) ^ (n.factorization p))).symm
  have himg_sub : (Icc 1 N).image emb ⊆ P.pi (fun _ ↦ range K) := by
    intro e he
    rcases mem_image.mp he with ⟨n, hn, rfl⟩
    exact hemb_mem n hn
  have hpi_eq :
      (∑ e ∈ P.pi (fun _ ↦ range K),
          ∏ p ∈ P.attach, (f p.val / (p.val : ℝ)) ^ (e p.val p.property)) =
        ∏ p ∈ P, ∑ k ∈ range K, (f p / (p : ℝ)) ^ k :=
    (Finset.prod_sum (s := P) (t := fun _ ↦ range K)
      (f := fun p k ↦ (f p / (p : ℝ)) ^ k)).symm
  calc
    (∑ n ∈ Icc 1 N, f n / (n : ℝ))
        ≤ ∑ n ∈ Icc 1 N, ∏ p ∈ P, (f p / (p : ℝ)) ^ (n.factorization p) :=
      Finset.sum_le_sum hterm
    _ = ∑ e ∈ (Icc 1 N).image emb,
          ∏ p ∈ P.attach, (f p.val / (p.val : ℝ)) ^ (e p.val p.property) := hsum_img
    _ ≤ ∑ e ∈ P.pi (fun _ ↦ range K),
          ∏ p ∈ P.attach, (f p.val / (p.val : ℝ)) ^ (e p.val p.property) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ ↦
        Finset.prod_nonneg fun p _ ↦ pow_nonneg (div_nonneg (hf0 p.val) (Nat.cast_nonneg p.val)) _
    _ = ∏ p ∈ P, ∑ k ∈ range K, (f p / (p : ℝ)) ^ k := hpi_eq
    _ ≤ ∏ p ∈ P, (1 - f p / (p : ℝ))⁻¹ := by
      refine Finset.prod_le_prod₀
        (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦
          pow_nonneg (div_nonneg (hf0 p) (Nat.cast_nonneg p)) _)
        fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hr0 : 0 ≤ f p / (p : ℝ) := div_nonneg (hf0 p) (by linarith)
      have hr1 : f p / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith [hf_le p]
      exact sum_range_pow_le_inv_one_sub hr0 hr1 K

/-! ### Halberstam--Richert / Iwaniec--Kowalski multiplicative upper bound -/

/-- Logarithmically weighted Halberstam--Richert bound: for every bounded submultiplicative
function $f : \mathbb{N} \to [0, 1]$ and every $X \ge 0$,
$\sum_{1 \le n \le X} f(n) \log n \le (\log 4 + 4) X \sum_{1 \le m \le X} f(m) / m$. -/
theorem sum_Icc_mul_log_le_const_mul_sum_div {f : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n) {X : ℝ} (hX : 0 ≤ X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, f n * Real.log (n : ℝ)) ≤
      (Real.log 4 + 4) * X * ∑ m ∈ Icc 1 ⌊X⌋₊, f m / (m : ℝ) := by
  let N := ⌊X⌋₊
  have hswap :
      (∑ n ∈ Icc 1 N, f n * Real.log (n : ℝ)) =
        ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), f (m * d) * ArithmeticFunction.vonMangoldt d := by
    have hlhs :
        (∑ n ∈ Icc 1 N, f n * Real.log (n : ℝ)) =
          ∑ p ∈ (Icc 1 N).sigma (fun n ↦ n.divisors),
            f p.1 * ArithmeticFunction.vonMangoldt p.2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    have hrhs :
        (∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), f (m * d) * ArithmeticFunction.vonMangoldt d) =
          ∑ q ∈ (Icc 1 N).sigma (fun m ↦ Icc 1 (N / m)),
            f (q.1 * q.2) * ArithmeticFunction.vonMangoldt q.2 := by
      rw [Finset.sum_sigma]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 / p.2, p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_sigma.mp hp with ⟨hn, hd⟩
      rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, _⟩
      have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hq1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
      have hqN : p.1 / p.2 ≤ N := (Nat.div_le_self p.1 p.2).trans hnN
      have hd_le : p.2 ≤ N / (p.1 / p.2) :=
        (Nat.le_div_iff_mul_le hq1).mpr (by rw [Nat.mul_div_cancel' hdvd]; exact hnN)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq1, hqN⟩, mem_Icc.mpr ⟨hd1, hd_le⟩⟩
    · intro q hq
      rcases mem_sigma.mp hq with ⟨hm, hd⟩
      rcases mem_Icc.mp hm with ⟨hm1, _⟩
      rcases mem_Icc.mp hd with ⟨hd1, hdN⟩
      have hprod_le : q.1 * q.2 ≤ N := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp hdN
      have hprod_pos : 0 < q.1 * q.2 := Nat.mul_pos hm1 hd1
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod_pos, hprod_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left q.2 q.1, Nat.ne_of_gt hprod_pos⟩⟩
    · intro p hp
      rcases Nat.mem_divisors.mp (mem_sigma.mp hp).2 with ⟨hdvd, _⟩
      ext
      · exact Nat.div_mul_cancel hdvd
      · rfl
    · intro q hq
      have hd1 : 1 ≤ q.2 := (mem_Icc.mp (mem_sigma.mp hq).2).1
      ext
      · exact Nat.mul_div_cancel q.1 hd1
      · rfl
    · intro p hp
      rcases Nat.mem_divisors.mp (mem_sigma.mp hp).2 with ⟨hdvd, _⟩
      dsimp only
      rw [Nat.div_mul_cancel hdvd]
  have hinner : ∀ m ∈ Icc 1 N,
      (∑ d ∈ Icc 1 (N / m), f (m * d) * ArithmeticFunction.vonMangoldt d) ≤
        f m * ((Real.log 4 + 4) * (X / (m : ℝ))) := by
    intro m hm
    rcases mem_Icc.mp hm with ⟨hm1, _⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdiv_le : N / m ≤ ⌊X / (m : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hm_pos]
      have hmul : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N m
      exact hmul.trans (Nat.floor_le hX)
    have hpsi_le :
        (∑ d ∈ Icc 1 (N / m), ArithmeticFunction.vonMangoldt d) ≤
          Chebyshev.psi (X / (m : ℝ)) := by
      rw [Chebyshev.psi]
      have hsubI : Icc 1 (N / m) ⊆ Ioc 0 ⌊X / (m : ℝ)⌋₊ := fun d hd ↦ by
        rcases mem_Icc.mp hd with ⟨hd1, hdle⟩
        exact mem_Ioc.mpr ⟨by omega, hdle.trans hdiv_le⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ ↦
        ArithmeticFunction.vonMangoldt_nonneg
    calc
      (∑ d ∈ Icc 1 (N / m), f (m * d) * ArithmeticFunction.vonMangoldt d)
          ≤ ∑ d ∈ Icc 1 (N / m), f m * ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hmd : f (m * d) ≤ f m :=
          (hsub m d hm1 (mem_Icc.mp hd).1).trans (mul_le_of_le_one_right (hf0 m) (hf_le d))
        exact mul_le_mul_of_nonneg_right hmd ArithmeticFunction.vonMangoldt_nonneg
      _ = f m * ∑ d ∈ Icc 1 (N / m), ArithmeticFunction.vonMangoldt d :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ f m * Chebyshev.psi (X / (m : ℝ)) := mul_le_mul_of_nonneg_left hpsi_le (hf0 m)
      _ ≤ f m * ((Real.log 4 + 4) * (X / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Chebyshev.psi_le_const_mul_self (div_nonneg hX hm_pos.le)) (hf0 m)
  rw [hswap]
  calc
    (∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), f (m * d) * ArithmeticFunction.vonMangoldt d)
        ≤ ∑ m ∈ Icc 1 N, f m * ((Real.log 4 + 4) * (X / (m : ℝ))) :=
      Finset.sum_le_sum hinner
    _ = (Real.log 4 + 4) * X * ∑ m ∈ Icc 1 N, f m / (m : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Halberstam--Richert / Iwaniec--Kowalski multiplicative upper bound: for every bounded
submultiplicative function $f : \mathbb{N} \to [0, 1]$ with $f(1) = 1$ and every $X \ge 3$,
$\sum_{1 \le n \le X} f(n) \le \sqrt{X} + \frac{2 (\log 4 + 4) X}{\log X}
\prod_{p \le X} (1 - f(p) / p)^{-1}$. -/
theorem sum_Icc_le_sqrt_add_mul_prod_inv_sub {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hf0 : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n) {X : ℝ} (hX : 3 ≤ X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, f n) ≤
      Real.sqrt X + (2 * (Real.log 4 + 4) * X / Real.log X) *
        ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - f p / (p : ℝ))⁻¹ := by
  let N := ⌊X⌋₊
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX)
  rw [(Finset.sum_filter_add_sum_filter_not (Icc 1 N)
    (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt X) f).symm]
  have hsmall :
      (∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt X), f n) ≤ Real.sqrt X := by
    let S := (Icc 1 N).filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt X)
    have hSsub : S ⊆ Icc 1 ⌊Real.sqrt X⌋₊ := fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hnI, hnle⟩
      exact mem_Icc.mpr ⟨(mem_Icc.mp hnI).1, Nat.le_floor hnle⟩
    calc
      (∑ n ∈ S, f n) ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf_le n
      _ = (S.card : ℝ) := by simp
      _ ≤ ((Icc 1 ⌊Real.sqrt X⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hSsub
      _ = (⌊Real.sqrt X⌋₊ : ℝ) := by simp
      _ ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hlarge :
      (∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ ¬ (n : ℝ) ≤ Real.sqrt X), f n) ≤
        (2 * (Real.log 4 + 4) * X / Real.log X) *
          ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹ := by
    let B := (Icc 1 N).filter (fun n : ℕ ↦ ¬ (n : ℝ) ≤ Real.sqrt X)
    have hlog_mul :
        (Real.log X / 2) * (∑ n ∈ B, f n) ≤ ∑ n ∈ Icc 1 N, f n * Real.log (n : ℝ) := by
      rw [Finset.mul_sum]
      calc
        (∑ n ∈ B, (Real.log X / 2) * f n) ≤ ∑ n ∈ B, f n * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hgt : Real.sqrt X < (n : ℝ) := not_le.mp (mem_filter.mp hn).2
          have hln : Real.log X / 2 ≤ Real.log (n : ℝ) := by
            rw [← Real.log_sqrt hXpos.le]
            exact Real.log_le_log (Real.sqrt_pos.mpr hXpos) hgt.le
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hln (hf0 n)
        _ ≤ ∑ n ∈ Icc 1 N, f n * Real.log (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
            mul_nonneg (hf0 n) (Real.log_natCast_nonneg n)
    have hbound :
        ∑ n ∈ Icc 1 N, f n * Real.log (n : ℝ) ≤
          (Real.log 4 + 4) * X * ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹ :=
      (sum_Icc_mul_log_le_const_mul_sum_div hf0 hf_le hsub hXpos.le).trans
        (mul_le_mul_of_nonneg_left
          (sum_Icc_div_le_prod_inv_sub hf1 hf0 hf_le hsub N)
          (mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) hXpos.le))
    have hdiv := (le_div_iff₀' (half_pos hlogX)).mpr (hlog_mul.trans hbound)
    exact hdiv.trans_eq (by field_simp [hlogX.ne'])
  exact _root_.add_le_add hsmall hlarge

/-! ### Upper bound for integers avoiding primes in an arithmetic progression -/

private lemma prod_inv_sub_avoid_mod_le {A : ℕ} (hA : 1 ≤ A) {B : ℤ}
    (hAB : IsCoprime B (A : ℤ)) (p₀ : ℕ) {C_sw : ℝ}
    (hSW : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ), IsCoprime a (d : ℤ) →
      ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p ↦ d < p), (1 / (p : ℝ))) -
            Real.log (Real.log x) / (d.totient : ℝ)| ≤
          C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {X : ℝ} (hee : Real.exp (Real.exp 1) ≤ X) (hA_log : (A : ℝ) ≤ Real.log X) :
    (∏ p ∈ Nat.primesLE ⌊X⌋₊,
      (1 - (if ∀ q ∈ p.primeFactors, p₀ ≤ q → ¬ ((q : ℤ) ≡ B [ZMOD (A : ℤ)])
        then (1 : ℝ) else 0) / (p : ℝ))⁻¹) ≤
      Real.exp (C_sw + C_sw * (1 + Real.log (A : ℝ)) / (A.totient : ℝ) + (p₀ : ℝ) + 2) *
        (Real.log X) ^ (1 - 1 / (A.totient : ℝ)) := by
  let P := Nat.primesLE ⌊X⌋₊
  let α : ℝ := 1 / (A.totient : ℝ)
  let K_err : ℝ := C_sw + C_sw * (1 + Real.log (A : ℝ)) / (A.totient : ℝ) + (p₀ : ℝ) + 2
  let E_good := P.filter (fun p ↦ ¬ (p₀ ≤ p ∧ (p : ℤ) ≡ B [ZMOD (A : ℤ)]))
  let E_bad := P.filter (fun p ↦ p₀ ≤ p ∧ (p : ℤ) ≡ B [ZMOD (A : ℤ)])
  let f : ℕ → ℝ := fun n ↦
    if ∀ q ∈ n.primeFactors, p₀ ≤ q → ¬ ((q : ℤ) ≡ B [ZMOD (A : ℤ)]) then 1 else 0
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos _) hee
    rw [Real.log_exp] at h1
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogX_pos : 0 < Real.log X := by linarith
  have hfp : ∀ p ∈ P,
      f p = if ¬ (p₀ ≤ p ∧ (p : ℤ) ≡ B [ZMOD (A : ℤ)]) then 1 else 0 := by
    intro p hp
    dsimp [f]
    rw [(Nat.prime_of_mem_primesLE hp).primeFactors]
    simp only [mem_singleton, forall_eq]
    exact if_congr ⟨fun h ⟨h3, h4⟩ ↦ h h3 h4, fun h h3 h4 ↦ h ⟨h3, h4⟩⟩ rfl rfl
  have hsw1 : (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log (Real.log X) + C_sw := by
    have h1 := hSW 1 le_rfl 1 isCoprime_one_left X hee (by simpa [Real.rpow_one] using hlogX_ge1)
    have hflt : (Nat.primesMod 1 1 X).filter (fun p ↦ 1 < p) = P := by
      rw [Nat.primesMod_one_left]
      exact Finset.filter_true_of_mem fun p hp ↦ (Nat.prime_of_mem_primesLE hp).one_lt
    rw [hflt, Nat.totient_one, Nat.cast_one, Real.log_one] at h1
    simp only [div_one, add_zero, mul_one] at h1
    linarith [(abs_le.mp h1).2]
  have hswA :
      Real.log (Real.log X) / (A.totient : ℝ) -
          C_sw * (1 + Real.log (A : ℝ)) / (A.totient : ℝ) ≤
        ∑ p ∈ (Nat.primesMod A B X).filter (fun p ↦ A < p), 1 / (p : ℝ) := by
    have h2 := hSW A hA B hAB X hee (by simpa [Real.rpow_one] using hA_log)
    linarith [(abs_le.mp h2).1]
  have hbad_ge :
      (∑ p ∈ (Nat.primesMod A B X).filter (fun p ↦ A < p), 1 / (p : ℝ)) - (p₀ : ℝ) ≤
        ∑ p ∈ E_bad, 1 / (p : ℝ) := by
    let M_gt := (Nat.primesMod A B X).filter (fun p ↦ A < p)
    rw [← Finset.sum_filter_add_sum_filter_not M_gt (fun p ↦ p₀ ≤ p) (fun p ↦ 1 / (p : ℝ))]
    have hge_part : (∑ p ∈ M_gt.filter (fun p ↦ p₀ ≤ p), 1 / (p : ℝ)) ≤
        ∑ p ∈ E_bad, 1 / (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
      rcases mem_filter.mp hp with ⟨hM, hp0⟩
      rcases Nat.mem_primesMod_iff_le_floor.mp (mem_filter.mp hM).1 with ⟨hpr, hle, hmod⟩
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hpr⟩, ⟨hp0, hmod⟩⟩
    have hlt_part : (∑ p ∈ M_gt.filter (fun p ↦ ¬ p₀ ≤ p), 1 / (p : ℝ)) ≤ (p₀ : ℝ) := by
      have hsubR : M_gt.filter (fun p ↦ ¬ p₀ ≤ p) ⊆ range p₀ := fun p hp ↦
        mem_range.mpr (not_le.mp (mem_filter.mp hp).2)
      calc
        (∑ p ∈ M_gt.filter (fun p ↦ ¬ p₀ ≤ p), 1 / (p : ℝ))
            ≤ ∑ _p ∈ M_gt.filter (fun p ↦ ¬ p₀ ≤ p), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpr := (Nat.mem_primesMod_iff_le_floor.mp
            (mem_filter.mp (mem_filter.mp hp).1).1).1
          exact div_le_one_of_le₀ (by exact_mod_cast hpr.one_le) (by positivity)
        _ = ((M_gt.filter (fun p ↦ ¬ p₀ ≤ p)).card : ℝ) := by simp
        _ ≤ ((range p₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubR
        _ = (p₀ : ℝ) := by simp
    linarith
  have hgood_sum : (∑ p ∈ E_good, 1 / (p : ℝ)) ≤ (1 - α) * Real.log (Real.log X) + (K_err - 2) := by
    have hpart := Finset.sum_filter_add_sum_filter_not P
      (fun p ↦ p₀ ≤ p ∧ (p : ℤ) ≡ B [ZMOD (A : ℤ)]) (fun p ↦ 1 / (p : ℝ))
    have hrw : (1 - α) * Real.log (Real.log X) =
        Real.log (Real.log X) - Real.log (Real.log X) / (A.totient : ℝ) := by dsimp [α]; ring
    dsimp [K_err]; linarith
  have hfac_pos : ∀ p ∈ P, 0 < (1 - f p / (p : ℝ))⁻¹ := fun p hp ↦ inv_pos.mpr <| by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hfle : f p ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
    have : f p / (p : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hfle (by linarith)).trans
        (one_div_le_one_div_of_le zero_lt_two hp2)
    linarith
  have hlog_prod :
      Real.log (∏ p ∈ P, (1 - f p / (p : ℝ))⁻¹) ≤ (1 - α) * Real.log (Real.log X) + K_err := by
    rw [Real.log_prod fun p hp ↦ (hfac_pos p hp).ne']
    have hterm_log : ∀ p ∈ P, Real.log ((1 - f p / (p : ℝ))⁻¹) =
        if ¬ (p₀ ≤ p ∧ (p : ℤ) ≡ B [ZMOD (A : ℤ)]) then
          Real.log ((1 - 1 / (p : ℝ))⁻¹) else 0 := fun p hp ↦ by
      rw [hfp p hp]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm_log, ← Finset.sum_filter]
    have hsq_bound : (∑ p ∈ E_good, 1 / (p : ℝ) ^ 2) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans (sum_primesLE_inv_sq_le_one ⌊X⌋₊)
    calc
      (∑ p ∈ E_good, Real.log ((1 - 1 / (p : ℝ))⁻¹))
          ≤ ∑ p ∈ E_good, (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun p hp ↦ log_inv_one_sub_le (one_div_le_one_div_of_le zero_lt_two
          (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le))
      _ = (∑ p ∈ E_good, 1 / (p : ℝ)) + 2 * ∑ p ∈ E_good, 1 / (p : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ ((1 - α) * Real.log (Real.log X) + (K_err - 2)) + 2 * 1 :=
        _root_.add_le_add hgood_sum (mul_le_mul_of_nonneg_left hsq_bound zero_le_two)
      _ = (1 - α) * Real.log (Real.log X) + K_err := by ring
  have hexp := Real.exp_le_exp.mpr hlog_prod
  rw [Real.exp_log (Finset.prod_pos hfac_pos), Real.exp_add, mul_comm (1 - α),
    ← Real.rpow_def_of_pos hlogX_pos, mul_comm] at hexp
  exact hexp

/-- Prime-avoiding arithmetic progression upper bound: for every modulus $A \ge 1$, every integer
$B$ coprime to $A$, and every cutoff $p_0 \in \mathbb{N}$, there exists $C > 0$ such that for all
$X \ge 3$, the number of integers $1 \le n \le X$ having no prime divisor $p \ge p_0$ with
$p \equiv B \pmod A$ is at most $C X / (\log X)^{1 / \varphi(A)}$. -/
theorem exists_card_Icc_no_prime_dvd_mod_le {A : ℕ} (hA : 1 ≤ A) {B : ℤ}
    (hAB : IsCoprime B (A : ℤ)) (p₀ : ℕ) :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter
        (fun n ↦ ∀ p ∈ n.primeFactors, p₀ ≤ p →
          ¬ ((p : ℤ) ≡ B [ZMOD (A : ℤ)]))).card : ℝ) ≤
        C * X / (Real.log X) ^ (1 / (A.totient : ℝ)) := by
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  let α : ℝ := 1 / (A.totient : ℝ)
  have htot_ge1 : (1 : ℝ) ≤ (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have htot_pos : (0 : ℝ) < (A.totient : ℝ) := by linarith
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ htot_ge1 htot_pos.le
  let X₀ : ℝ := max (Real.exp (Real.exp 1)) (Real.exp (A : ℝ))
  let K_err : ℝ :=
    C_sw + C_sw * (1 + Real.log (A : ℝ)) / (A.totient : ℝ) + (p₀ : ℝ) + 2
  let C_big : ℝ := 1 + 2 * (Real.log 4 + 4) * Real.exp K_err
  let C : ℝ := max (Real.log X₀) C_big
  have hC_pos : 0 < C := by
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    exact lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := one_le_log_of_three_le hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hrpow_pos : 0 < (Real.log X) ^ α := Real.rpow_pos_of_pos hlogX_pos α
  have hrpow_le_log : (Real.log X) ^ α ≤ Real.log X := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hα_le1
  by_cases hsmall : X < X₀
  · have hcard_le :
        (((Icc 1 ⌊X⌋₊).filter
          (fun n ↦ ∀ p ∈ n.primeFactors, p₀ ≤ p →
            ¬ ((p : ℤ) ≡ B [ZMOD (A : ℤ)]))).card : ℝ) ≤ X := by
      calc
        (((Icc 1 ⌊X⌋₊).filter _).card : ℝ) ≤ ((Icc 1 ⌊X⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (filter_subset _ _)
        _ = (⌊X⌋₊ : ℝ) := by simp
        _ ≤ X := Nat.floor_le hXpos.le
    have hX_le : X ≤ Real.log X₀ * X / (Real.log X) ^ α := by
      rw [le_div_iff₀ hrpow_pos]
      calc
        X * (Real.log X) ^ α ≤ X * Real.log X₀ :=
          mul_le_mul_of_nonneg_left (hrpow_le_log.trans (Real.log_le_log hXpos hsmall.le)) hXpos.le
        _ = Real.log X₀ * X := mul_comm _ _
    exact hcard_le.trans (hX_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) hrpow_pos.le))
  · have hXge : X₀ ≤ X := not_lt.mp hsmall
    have hee : Real.exp (Real.exp 1) ≤ X := (le_max_left _ _).trans hXge
    have hA_log : (A : ℝ) ≤ Real.log X := by
      have h1 := Real.log_le_log (Real.exp_pos (A : ℝ)) ((le_max_right _ _).trans hXge)
      rwa [Real.log_exp] at h1
    let f : ℕ → ℝ := fun n ↦
      if ∀ p ∈ n.primeFactors, p₀ ≤ p → ¬ ((p : ℤ) ≡ B [ZMOD (A : ℤ)]) then 1 else 0
    have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
    have hf_le : ∀ n, f n ≤ 1 := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
    have hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n := by
      intro m n hm hn
      dsimp [f]
      split_ifs with hmn hm' hn'
      · norm_num
      · exact absurd (fun p hp ↦ hmn p (by
          rw [Nat.primeFactors_mul (by omega) (by omega)]; exact mem_union_right _ hp)) hn'
      · exact absurd (fun p hp ↦ hmn p (by
          rw [Nat.primeFactors_mul (by omega) (by omega)]; exact mem_union_left _ hp)) hm'
      · exact absurd (fun p hp ↦ hmn p (by
          rw [Nat.primeFactors_mul (by omega) (by omega)]; exact mem_union_left _ hp)) hm'
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    have hcard_eq :
        (((Icc 1 ⌊X⌋₊).filter
          (fun n ↦ ∀ p ∈ n.primeFactors, p₀ ≤ p →
            ¬ ((p : ℤ) ≡ B [ZMOD (A : ℤ)]))).card : ℝ) =
          ∑ n ∈ Icc 1 ⌊X⌋₊, f n := by
      dsimp [f]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hik := sum_Icc_le_sqrt_add_mul_prod_inv_sub (by simp [f]) hf0 hf_le hsub hX
    have hprod_le := prod_inv_sub_avoid_mod_le hA hAB p₀ hSW hee hA_log
    have hsqrt_le : Real.sqrt X ≤ X / (Real.log X) ^ α :=
      (sqrt_le_div_log_of_three_le hX).trans
        (div_le_div_of_nonneg_left hXpos.le hrpow_pos hrpow_le_log)
    have hrpow_div : (Real.log X) ^ (1 - α) / Real.log X = 1 / (Real.log X) ^ α := by
      rw [Real.rpow_sub hlogX_pos, Real.rpow_one, div_div, mul_comm (Real.log X ^ α),
        ← div_div, div_self hlogX_pos.ne']
    have hmain_le :
        (2 * (Real.log 4 + 4) * X / Real.log X) *
            (∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - f p / (p : ℝ))⁻¹) ≤
          (2 * (Real.log 4 + 4) * Real.exp K_err) * X / (Real.log X) ^ α := by
      have hfac_nn : 0 ≤ 2 * (Real.log 4 + 4) * X / Real.log X := by
        have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      calc
        (2 * (Real.log 4 + 4) * X / Real.log X) *
            (∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - f p / (p : ℝ))⁻¹)
            ≤ (2 * (Real.log 4 + 4) * X / Real.log X) *
                (Real.exp K_err * (Real.log X) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hprod_le hfac_nn
        _ = (2 * (Real.log 4 + 4) * Real.exp K_err) * X *
              ((Real.log X) ^ (1 - α) / Real.log X) := by ring
        _ = (2 * (Real.log 4 + 4) * Real.exp K_err) * X / (Real.log X) ^ α := by
          rw [hrpow_div]; ring
    rw [hcard_eq]
    calc
      (∑ n ∈ Icc 1 ⌊X⌋₊, f n)
          ≤ Real.sqrt X + (2 * (Real.log 4 + 4) * X / Real.log X) *
              (∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - f p / (p : ℝ))⁻¹) := hik
      _ ≤ X / (Real.log X) ^ α +
            (2 * (Real.log 4 + 4) * Real.exp K_err) * X / (Real.log X) ^ α :=
        _root_.add_le_add hsqrt_le hmain_le
      _ = C_big * X / (Real.log X) ^ α := by dsimp [C_big]; ring
      _ ≤ C * X / (Real.log X) ^ α :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) hrpow_pos.le

/-! ### Prime-counting bounds in arithmetic progressions -/

private lemma thetaIntMod_le_card_primesMod_mul_log (d : ℕ) (a : ℤ) (X : ℝ) :
    Chebyshev.thetaIntMod X d a ≤ ((Nat.primesMod d a X).card : ℝ) * Real.log X := by
  rw [Chebyshev.thetaIntMod_def]
  have hflt :
      (Ioc 0 ⌊X⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (d : ℤ)]) =
        Nat.primesMod d a X := by
    ext p
    rw [mem_filter, mem_Ioc, Nat.mem_primesMod_iff_le_floor]
    exact ⟨fun ⟨⟨_, hle⟩, hpr, hmod⟩ ↦ ⟨hpr, hle, hmod⟩,
      fun ⟨hpr, hle, hmod⟩ ↦ ⟨⟨hpr.pos, hle⟩, hpr, hmod⟩⟩
  rw [hflt]
  calc
    (∑ p ∈ Nat.primesMod d a X, Real.log (p : ℝ))
        ≤ ∑ _p ∈ Nat.primesMod d a X, Real.log X := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases Nat.mem_primesMod_iff.mp hp with ⟨hpr, hle, _⟩
      exact Real.log_le_log (by exact_mod_cast hpr.pos) hle
    _ = ((Nat.primesMod d a X).card : ℝ) * Real.log X := by simp

/-- Dirichlet progression prime count lower bound: for every modulus $d \ge 1$ and integer $a$
coprime to $d$, there exist $c > 0$ and $X_0 \ge 3$ such that
$c X / \log X \le |\mathrm{primesMod}\, d\, a\, X|$ for all $X \ge X_0$. -/
theorem exists_prime_mod_card_ge {d : ℕ} (hd : 1 ≤ d) {a : ℤ}
    (ha : IsCoprime a (d : ℤ)) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X / Real.log X ≤ ((Nat.primesMod d a X).card : ℝ) := by
  obtain ⟨C, hC, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 1 zero_lt_one
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  let c : ℝ := 1 / (2 * (d.totient : ℝ))
  let X₀ : ℝ := max 3 (max (Real.exp (d : ℝ)) (Real.exp (2 * C * (d.totient : ℝ))))
  refine ⟨c, by dsimp [c]; positivity, X₀, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX3)
  have hd_le : (d : ℝ) ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos (d : ℝ))
      (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
    rwa [Real.log_exp] at h1
  have h2C_le : 2 * C * (d.totient : ℝ) ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
    rwa [Real.log_exp] at h1
  have hsw := hSW X hX3 d hd (by simpa [Real.rpow_one] using hd_le) a ha
  rw [Real.rpow_one] at hsw
  have herr : C * X / Real.log X ≤ X / (2 * (d.totient : ℝ)) := by
    rw [div_le_div_iff₀ hlogX_pos (by positivity)]
    have : C * X * (2 * (d.totient : ℝ)) = X * (2 * C * (d.totient : ℝ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2C_le (by linarith)
  have htheta_ge : c * X ≤ Chebyshev.thetaIntMod X d a := by
    have hlo : X / (d.totient : ℝ) - C * X / Real.log X ≤ Chebyshev.thetaIntMod X d a := by
      linarith [(abs_le.mp hsw).1]
    have hhalf : c * X = X / (d.totient : ℝ) - X / (2 * (d.totient : ℝ)) := by
      dsimp [c]; field_simp [htot_pos.ne']; ring
    linarith
  exact (div_le_iff₀ hlogX_pos).mpr (htheta_ge.trans (thetaIntMod_le_card_primesMod_mul_log d a X))

/-- Explicit Chebyshev upper bound for primes up to $X \ge 3$:
$|\mathrm{primesLE}\, \lfloor X \rfloor_+| \le 5 X / \log X$. -/
theorem card_primesLE_le_div_log {X : ℝ} (hX : 3 ≤ X) :
    ((Nat.primesLE ⌊X⌋₊).card : ℝ) ≤ 5 * X / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX)
  have hpi := Chebyshev.pi_le_log4_mul_div (by linarith : 1 < X)
  rw [Nat.primesLE_card_eq_primeCounting]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_le_one]
  have hterm1 : Real.log 4 * X / Real.log (Real.sqrt X) ≤ 4 * X / Real.log X := by
    rw [Real.log_sqrt hXpos.le, div_div_eq_mul_div]
    calc
      Real.log 4 * X * 2 / Real.log X = (2 * Real.log 4) * X / Real.log X := by ring
      _ ≤ 4 * X / Real.log X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hXpos.le) hlogX.le
  have hterm2 : Real.sqrt X ≤ X / Real.log X := sqrt_le_div_log_of_three_le hX
  linarith [show 4 * X / Real.log X + X / Real.log X = 5 * X / Real.log X by ring]

/-- Explicit Brun--Titchmarsh upper bound for primes in a residue class: for every modulus
$d \ge 1$, every integer $a$, and every $X \ge \max(3, d^2)$,
$|\mathrm{primesMod}\, d\, a\, X| \le 18 X / (\varphi(d) \log X)$. -/
theorem card_primesMod_le_mul_div_totient_log {d : ℕ} (hd : 1 ≤ d) (a : ℤ) {X : ℝ}
    (hX : 3 ≤ X) (hdX : (d : ℝ) ^ 2 ≤ X) :
    ((Nat.primesMod d a X).card : ℝ) ≤ 18 * X / ((d.totient : ℝ) * Real.log X) := by
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htp : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX)
  have hd_lt_X : (d : ℝ) < X := by
    rcases eq_or_lt_of_le hd with rfl | h2
    · push_cast; linarith
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
      nlinarith
  have hlog_half : Real.log X / 2 ≤ Real.log (X / (d : ℝ)) := by
    rw [Real.log_div hXpos.ne' hdp.ne']
    have hld : 2 * Real.log (d : ℝ) ≤ Real.log X := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos hdp 2) hdX
    linarith
  rw [Nat.card_primesMod_eq_primeCountingMod]
  have hbt := Nat.primeCountingMod_le_nine_mul_div hd a hd_lt_X
  have hdenom :
      (d.totient : ℝ) * (Real.log X / 2) ≤ (d.totient : ℝ) * Real.log (X / (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_half htp.le
  calc
    (Nat.primeCountingMod X d a : ℝ)
        ≤ 9 * (X / ((d.totient : ℝ) * Real.log (X / (d : ℝ)))) := hbt
    _ ≤ 9 * (X / ((d.totient : ℝ) * (Real.log X / 2))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hXpos.le (by positivity) hdenom) (by norm_num)
    _ = 18 * X / ((d.totient : ℝ) * Real.log X) := by
      field_simp [htp.ne', hlogX.ne']; ring

end Nat
