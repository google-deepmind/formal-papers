module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Full-Moduli Bombieri–Vinogradov Equidistribution and Admissible Primes

This module extends the prime-modulus Bombieri–Vinogradov theory in
`PaperLib.NumberTheory.Sieve.BombieriVinogradov` to all integer moduli $q \le Q$ uniformly
over the interval $y \in [2, x]$, and deduces the infinitude of primes $q$ having many primes
$p \le q^4$ with $p \equiv 1 \pmod q$.

## Main declarations

- `Nat.sum_Icc_inv_totient_le`: elementary reciprocal totient bound
  $\sum_{1 \le k \le K} \varphi(k)^{-1} \le 12 (\log K + 1)$.
- `Chebyshev.maxPsiModErrorInterval`: interval-supremum coprime progression error
  $E_\psi^*(x; q) = \max_{\gcd(a, q) = 1} \sup_{2 \le y \le x} |\psi(y; q, a) - y / \varphi(q)|$
  (extended by $0$ when $x < 2$ or $q = 0$), with `_def`, `_zero_right`, `_of_lt_two`, `_nonneg`,
  `bddAbove_abs_psiIntMod_sub_image_Icc`, `maxPsiModErrorInterval_le_iff`,
  `maxPsiModErrorInterval_le`, and `abs_psiIntMod_sub_le_maxPsiModErrorInterval`.
- `Chebyshev.exists_bombieri_vinogradov_psiIntMod`: full-moduli Bombieri–Vinogradov theorem
  $\sum_{1 \le q \le Q} E_\psi^*(x; q) \le C x / (\log x)^A$ for $Q \le \sqrt{x} / (\log x)^B$.
- `Nat.exists_prime_ge_card_primesCongrOne_pow_four_ge`,
  `Nat.card_primesCongrOne_two_pow_four_eq`, and `Nat.card_primesCongrOne_two_pow_four_ge`:
  infinitude of primes $q$ with at least $q^3 / (32 \log q)$ primes $p \le q^4$,
  $p \equiv 1 \pmod q$, and concrete witness at $q = 2$.

## References

* Giulio Malavolta, Alon Rosen, *Uncertainty Principles for the Number Theoretic Transform*,
  arXiv:2606.08662 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset DirichletCharacter ArithmeticFunction LargeSieve

/-! ### Reciprocal totient sum bound -/

private lemma odd_le_totient_sq (m : ℕ) (hm : 1 ≤ m) (hodd : Odd m) : m ≤ m.totient ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm1
    · simp
    let p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1.ne'
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp3 : 3 ≤ p := by
      have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      rcases eq_or_lt_of_le hp.two_le with hp2 | hp3
      · exact absurd (hp2 ▸ hp_odd) (by decide)
      · exact hp3
    let k : ℕ := m.factorization p
    have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
    let r : ℕ := ordCompl[p] m
    have hmul : p ^ k * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hmul; omega
    have hr_lt : r < m := by
      have hp1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    have hr_odd : Odd r := hodd.of_dvd_nat ⟨p ^ k, by rw [mul_comm, hmul]⟩
    have hcop : (p ^ k).Coprime r := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    have hpk_le : p ^ k ≤ (p ^ k).totient ^ 2 := by
      rw [Nat.totient_prime_pow hp hk1, mul_pow, ← pow_mul]
      have hp_sq : p ≤ (p - 1) ^ 2 := by
        have h3p : p ^ 2 ≥ 3 * p := by nlinarith
        zify [hp.one_le]; nlinarith
      have hpow_le : p ^ (k - 1) ≤ p ^ ((k - 1) * 2) := Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk1]
        _ ≤ p ^ ((k - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hp_sq
    calc m = p ^ k * r := hmul.symm
      _ ≤ (p ^ k).totient ^ 2 * r.totient ^ 2 := Nat.mul_le_mul hpk_le (ih r hr_lt hr1 hr_odd)
      _ = m.totient ^ 2 := by rw [← mul_pow, ← Nat.totient_mul hcop, hmul]

private lemma nat_le_two_mul_totient_sq (d : ℕ) (hd : 1 ≤ d) : d ≤ 2 * d.totient ^ 2 := by
  let k : ℕ := d.factorization 2
  let m : ℕ := ordCompl[2] d
  have hmul : 2 ^ k * m = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hmul; omega
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd]; intro hm_even
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) (even_iff_two_dvd.mp hm_even)
  have hm_sq : m ≤ m.totient ^ 2 := odd_le_totient_sq m hm1 hm_odd
  have hcop : (2 ^ k).Coprime m := (Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left k
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hdm : m = d := by simpa [hk0] using hmul
    rw [← hdm]; linarith
  · have h2k : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
      rw [Nat.totient_prime_pow Nat.prime_two hk1, show 2 - 1 = 1 by rfl, mul_one, ← pow_mul]
      calc 2 ^ k = 2 * 2 ^ (k - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk1]
        _ ≤ 2 * 2 ^ ((k - 1) * 2) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc d = 2 ^ k * m := hmul.symm
      _ ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2k hm_sq
      _ = 2 * d.totient ^ 2 := by rw [mul_assoc, ← mul_pow, ← Nat.totient_mul hcop, hmul]

private lemma prod_sub_one_eq_totient_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (p - 1)) = (∏ p ∈ s, p).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs' q hq)).mpr fun h ↦ hp_not (h ▸ hq)
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs']

private lemma div_totient_eq_sum_squarefree {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) / (k.totient : ℝ) = ∑ d ∈ k.divisors.filter Squarefree, (d.totient : ℝ)⁻¹ := by
  rw [Nat.div_totient_eq_prod_primeFactors hk]
  have h1 : (∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ k.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [h1, Finset.prod_one_add]
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors k).toFinset = k.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [Nat.sum_divisors_filter_squarefree hk, hnorm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  rw [s.prod_val, Function.id_def, ← prod_sub_one_eq_totient_prod hs_pr, Nat.cast_prod,
    Finset.prod_inv_distrib]

/-- Elementary upper bound on the sum of reciprocals of Euler's totient function: for every
$K \in \mathbb{N}$, $\sum_{k=1}^K \frac{1}{\varphi(k)} \le 12 (\log K + 1)$. -/
theorem Nat.sum_Icc_inv_totient_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k.totient : ℝ)⁻¹ ≤ 12 * (Real.log K + 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  let F : ℕ → ℕ → ℝ := fun d q ↦
    if Squarefree d then ((d * q : ℕ) : ℝ)⁻¹ * (d.totient : ℝ)⁻¹ else 0
  have h_eq : (∑ k ∈ Finset.Icc 1 K, (k.totient : ℝ)⁻¹) =
      ∑ k ∈ Finset.Icc 1 K, ∑ d ∈ k.divisors, F d (k / d) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have h_inner : ∑ d ∈ k.divisors, F d (k / d) =
        (k : ℝ)⁻¹ * ∑ d ∈ k.divisors.filter Squarefree, (d.totient : ℝ)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      dsimp [F]; split_ifs
      · rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      · simp
    rw [h_inner, ← div_totient_eq_sum_squarefree hk_pos.ne']
    field_simp [Nat.cast_ne_zero.mpr hk_pos.ne']
  rw [h_eq, Nat.sum_Icc_sum_divisors K F]
  have h_rearrange : (∑ d ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 (K / d), F d q) ≤
      (∑ d ∈ Finset.Icc 1 K, ((d : ℝ) * d.totient)⁻¹) * ∑ q ∈ Finset.Icc 1 K, (q : ℝ)⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun d _ ↦ ?_
    have h_each : (∑ q ∈ Finset.Icc 1 (K / d), F d q) ≤
        ((d : ℝ) * d.totient)⁻¹ * ∑ q ∈ Finset.Icc 1 (K / d), (q : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
      dsimp [F]; split_ifs
      · rw [Nat.cast_mul, mul_inv]; exact le_of_eq (by ring)
      · positivity
    refine h_each.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_le_self K d)) fun _ _ _ ↦ by positivity
  have h_sqrt : (∑ d ∈ Finset.Icc 1 K, ((d : ℝ) * d.totient)⁻¹) ≤
      2 * ∑ d ∈ Finset.Icc 1 K, 1 / ((d : ℝ) * Real.sqrt d) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    have h_sq : (d : ℝ) ≤ 2 * (d.totient : ℝ) ^ 2 := by
      exact_mod_cast nat_le_two_mul_totient_sq d hd1
    have h_le_tot : Real.sqrt d ≤ 2 * (d.totient : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith : (d : ℝ) ≤ 4 * (d.totient : ℝ) ^ 2)).trans_eq (by
        rw [show (4 : ℝ) * (d.totient : ℝ) ^ 2 = (2 * (d.totient : ℝ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)])
    have h_inv_tot : (d.totient : ℝ)⁻¹ ≤ 2 / Real.sqrt d := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hd_pos), inv_mul_le_iff₀ htot_pos, mul_comm]
      exact h_le_tot
    calc ((d : ℝ) * d.totient)⁻¹ = (d : ℝ)⁻¹ * (d.totient : ℝ)⁻¹ := mul_inv _ _
      _ ≤ (d : ℝ)⁻¹ * (2 / Real.sqrt d) := mul_le_mul_of_nonneg_left h_inv_tot (by positivity)
      _ = 2 * (1 / ((d : ℝ) * Real.sqrt d)) := by ring
  have h_prod := mul_le_mul
    (h_sqrt.trans ((mul_le_mul_of_nonneg_left
      (Real.sum_Icc_one_inv_mul_sqrt_le K) (by norm_num)).trans (by norm_num : (2 : ℝ) * 3 ≤ 12)))
    (Nat.sum_Icc_inv_le_log_add_one hK)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  exact h_rearrange.trans (h_prod.trans_eq (by ring))

/-! ### Interval-supremum progression error -/

namespace Chebyshev

/-- Maximum coprime progression error over the interval $y \in [2, x]$:
$E_\psi^*(x; q) = \max_{0 \le a < q,\, \gcd(a, q) = 1} \sup_{2 \le y \le x}
|\psi(y; q, a) - y / \varphi(q)|$ when $x \ge 2$ and $q \ge 1$, and $0$ otherwise. -/
noncomputable def maxPsiModErrorInterval (x : ℝ) (q : ℕ) : ℝ :=
  if 2 ≤ x ∧ 1 ≤ q then
    ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal (sSup ((fun y ↦ |psiIntMod y q a - y / q.totient|) '' Set.Icc 2 x)) :
        NNReal) : ℝ)
  else 0

/-- Definitional formula for `Chebyshev.maxPsiModErrorInterval`. -/
theorem maxPsiModErrorInterval_def (x : ℝ) (q : ℕ) :
    maxPsiModErrorInterval x q =
      if 2 ≤ x ∧ 1 ≤ q then
        ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
          Real.toNNReal (sSup ((fun y ↦ |psiIntMod y q a - y / q.totient|) '' Set.Icc 2 x)) :
            NNReal) : ℝ)
      else 0 := by rfl

/-- At modulus $q = 0$, `Chebyshev.maxPsiModErrorInterval` vanishes. -/
@[simp, grind =]
theorem maxPsiModErrorInterval_zero_right (x : ℝ) : maxPsiModErrorInterval x 0 = 0 := by
  simp [maxPsiModErrorInterval_def]

/-- For $x < 2$, `Chebyshev.maxPsiModErrorInterval` vanishes. -/
@[simp, grind =]
theorem maxPsiModErrorInterval_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) :
    maxPsiModErrorInterval x q = 0 := by
  simp [maxPsiModErrorInterval_def, not_le.mpr hx]

/-- Nonnegativity of `Chebyshev.maxPsiModErrorInterval`. -/
@[simp]
theorem maxPsiModErrorInterval_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxPsiModErrorInterval x q := by
  rw [maxPsiModErrorInterval_def]
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- On $y \in [2, x]$, the discrepancy $|\psi(y; q, a) - y / \varphi(q)|$ is bounded above. -/
theorem bddAbove_abs_psiIntMod_sub_image_Icc (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y ↦ |psiIntMod y q a - y / q.totient|) '' Set.Icc 2 x) := by
  refine ⟨Chebyshev.psi x + max x 0, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have hpsi_nn : 0 ≤ psiIntMod y q a := by
    rw [psiIntMod_def]; exact Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hpsi_le : psiIntMod y q a ≤ Chebyshev.psi x := by
    rw [psiIntMod_def, Chebyshev.psi]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ vonMangoldt_nonneg
    exact (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyx))
  have hdiv_nn : 0 ≤ y / q.totient := div_nonneg hy0 (Nat.cast_nonneg _)
  have hdiv_le : y / q.totient ≤ max x 0 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
      exact (div_le_self hy0 htot1).trans (hyx.trans (le_max_left x 0))
  rw [abs_le]; constructor <;> linarith [Chebyshev.psi_nonneg x]

private lemma filter_range_coprime_nonempty {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range q).filter (·.Coprime q)).Nonempty := by
  refine ⟨1 % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 hq), ?_⟩⟩
  rcases eq_or_lt_of_le hq with rfl | hq2
  · decide
  · rw [Nat.mod_eq_of_lt hq2]; exact Nat.coprime_one_left q

/-- Equivalence characterizing `Chebyshev.maxPsiModErrorInterval x q ≤ B` when $x \ge 2$ and
$q \ge 1$. -/
theorem maxPsiModErrorInterval_le_iff {x B : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxPsiModErrorInterval x q ≤ B ↔
      ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
        |psiIntMod y q a - y / q.totient| ≤ B := by
  rw [maxPsiModErrorInterval_def, ite_eq_left ⟨hx, hq⟩]
  have hne_cop := filter_range_coprime_nonempty hq
  have hne_y : (Set.Icc (2 : ℝ) x).Nonempty := Set.nonempty_Icc.mpr hx
  constructor
  · intro h a ha y hy
    have h1 := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun b : ℕ ↦
        Real.toNNReal (sSup ((fun t ↦ |psiIntMod t q b - t / q.totient|) '' Set.Icc 2 x))) ha)
    have hsup_nn : 0 ≤ sSup ((fun t ↦ |psiIntMod t q a - t / q.totient|) '' Set.Icc 2 x) :=
      (abs_nonneg _).trans
        (le_csSup (bddAbove_abs_psiIntMod_sub_image_Icc x q a) ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
    rw [Real.coe_toNNReal _ hsup_nn] at h1
    exact (le_csSup (bddAbove_abs_psiIntMod_sub_image_Icc x q a) ⟨y, hy, rfl⟩).trans (h1.trans h)
  · intro h
    obtain ⟨a₀, ha₀⟩ := hne_cop
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (h a₀ ha₀ 2 ⟨le_rfl, hx⟩)
    rw [← Real.coe_toNNReal B hB_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
    refine csSup_le (hne_y.image _) ?_
    rintro _ ⟨y, hy, rfl⟩; exact h a ha y hy

/-- Upper-bound criterion for `Chebyshev.maxPsiModErrorInterval`. -/
theorem maxPsiModErrorInterval_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
      |psiIntMod y q a - y / q.totient| ≤ B) :
    maxPsiModErrorInterval x q ≤ B := by
  by_cases hcond : 2 ≤ x ∧ 1 ≤ q
  · exact (maxPsiModErrorInterval_le_iff hcond.1 hcond.2).mpr h
  · rw [maxPsiModErrorInterval_def, ite_eq_right hcond]; exact hB

/-- Pointwise progression error bound for `Chebyshev.psiIntMod` on $2 \le y \le x$ and coprime
classes modulo $q \ge 1$. -/
theorem abs_psiIntMod_sub_le_maxPsiModErrorInterval {x y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |psiIntMod y q a - y / q.totient| ≤ maxPsiModErrorInterval x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← psiIntMod_congr y q hr_mod]
  exact (maxPsiModErrorInterval_le_iff (hy2.trans hyx) hq).mp le_rfl r hr_mem y ⟨hy2, hyx⟩

/-! ### Full-moduli Bombieri–Vinogradov helpers -/

private lemma three_le_sqrt_exp_twenty : (3 : ℝ) ≤ Real.sqrt (Real.exp 20) := by
  have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 10
  rw [← Real.exp_natCast_mul] at h10
  have hexp10 : (3 : ℝ) ≤ Real.exp 10 := by norm_num at h10; linarith
  have hsq20 : Real.exp 10 = Real.sqrt (Real.exp 20) := by
    rw [show Real.exp 20 = (Real.exp 10) ^ 2 by rw [← Real.exp_natCast_mul]; norm_num,
      Real.sqrt_sq (Real.exp_pos 10).le]
  linarith

private lemma two_le_exp_twenty : (2 : ℝ) ≤ Real.exp 20 := by
  exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num))

private lemma psi_le_self_mul_log {y : ℝ} (hy : 2 ≤ y) : Chebyshev.psi y ≤ y * Real.log y := by
  rw [Chebyshev.psi]
  calc ∑ n ∈ Ioc 0 ⌊y⌋₊, vonMangoldt n
      ≤ ∑ _n ∈ Ioc 0 ⌊y⌋₊, Real.log y := Finset.sum_le_sum fun n hn ↦ by
        exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hn).1)
          ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))))
    _ = (⌊y⌋₊ : ℝ) * Real.log y := by simp
    _ ≤ y * Real.log y :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg (by linarith))

private lemma norm_psiTwist_le_self_mul_log {q : ℕ} (χ : DirichletCharacter ℂ q)
    {y : ℝ} (hy : 2 ≤ y) : ‖Chebyshev.psiTwist χ y‖ ≤ y * Real.log y := by
  rw [Chebyshev.psiTwist_def]
  calc ‖∑ n ∈ Ioc 0 ⌊y⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ ∑ n ∈ Ioc 0 ⌊y⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 ⌊y⌋₊, vonMangoldt n := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one n)
    _ ≤ y * Real.log y := by simpa only [Chebyshev.psi] using psi_le_self_mul_log hy

private lemma exists_pnt_interval_bound (A : ℝ) (_hA : 0 < A) :
    ∃ X₁ C_pnt : ℝ, Real.exp 20 ≤ X₁ ∧ 0 < C_pnt ∧
      ∀ x y : ℝ, X₁ ≤ x → 2 ≤ y → y ≤ x →
        |Chebyshev.psi y - y| ≤ C_pnt * x / (Real.log x) ^ (A + 10) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hPNT⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_exp_error
  obtain ⟨K₁, hK₁, hK₁_bd⟩ := MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le
    (c₁ / Real.sqrt 2) (A + 10) (by positivity)
  obtain ⟨X₀, hX₀, hlog_sqrt⟩ := Real.exists_threshold_rpow_log_le (A + 11) (1 / 2) (by norm_num)
  refine ⟨X₀, 2 + C₁ * K₁, hX₀, by positivity, fun x y hx hy2 hyx ↦ ?_⟩
  have hx20 : Real.exp 20 ≤ x := hX₀.trans hx
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  by_cases hsmall : y ≤ x / (Real.log x) ^ (A + 11)
  · have hpsi_le : Chebyshev.psi y ≤ y * Real.log x := (psi_le_self_mul_log hy2).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hyx) (by linarith))
    have htriv : |Chebyshev.psi y - y| ≤ 2 * y * Real.log x := by
      rw [abs_le]; constructor <;> nlinarith [Chebyshev.psi_nonneg y]
    have hmul : 2 * y * Real.log x ≤ 2 * x / (Real.log x) ^ (A + 10) := by
      calc 2 * y * Real.log x ≤ 2 * (x / (Real.log x) ^ (A + 11)) * Real.log x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) hlogx_pos.le
        _ = 2 * x / (Real.log x) ^ (A + 10) := by
            rw [show A + 11 = (A + 10) + 1 by ring, Real.rpow_add hlogx_pos, Real.rpow_one]
            field_simp [hlogx_pos.ne']
    exact htriv.trans (hmul.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [mul_pos hC₁ hK₁]) hx_pos.le) (by positivity)))
  · push Not at hsmall
    have hsqrt_le_y : Real.sqrt x ≤ y := by
      have h1 := hlog_sqrt x hx
      rw [← Real.sqrt_eq_rpow] at h1
      have h2 : Real.sqrt x ≤ x / (Real.log x) ^ (A + 11) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
        exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)).trans_eq
          (Real.mul_self_sqrt hx_pos.le)
      exact h2.trans hsmall.le
    have hy3 : 3 ≤ y :=
      (three_le_sqrt_exp_twenty.trans (Real.sqrt_le_sqrt hx20)).trans hsqrt_le_y
    have hlog_y : Real.log x / 2 ≤ Real.log y := by
      rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hsqrt_le_y
    have hsqrt_log : Real.sqrt (Real.log x) / Real.sqrt 2 ≤ Real.sqrt (Real.log y) := by
      rw [← Real.sqrt_div hlogx_pos.le]; exact Real.sqrt_le_sqrt hlog_y
    have hexp_le : Real.exp (-c₁ * Real.sqrt (Real.log y)) ≤
        Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_log hc₁.le
        linarith [show c₁ * (Real.sqrt (Real.log x) / Real.sqrt 2) =
          c₁ / Real.sqrt 2 * Real.sqrt (Real.log x) by ring])
    have hK := hK₁_bd x (by linarith [Real.sqrt_nonneg x, hsqrt_le_y])
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    calc |Chebyshev.psi y - y| * (Real.log x) ^ (A + 10)
        ≤ (C₁ * y * Real.exp (-c₁ * Real.sqrt (Real.log y))) * (Real.log x) ^ (A + 10) :=
          mul_le_mul_of_nonneg_right (hPNT y hy3) (by positivity)
      _ ≤ (C₁ * x * Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log x))) *
            (Real.log x) ^ (A + 10) := by gcongr
      _ = C₁ * x * ((Real.log x) ^ (A + 10) *
            Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log x))) := by ring
      _ ≤ C₁ * x * K₁ := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ (2 + C₁ * K₁) * x := by nlinarith

private lemma norm_psiTwist_one_sub_psi_le {q : ℕ} (hq : 1 ≤ q) {x y : ℝ}
    (hy2 : 2 ≤ y) (hyx : y ≤ x) :
    ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)‖ ≤
      2 * Real.log q * Real.log x := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [Chebyshev.psiTwist_modOne]
  let N : ℕ := ⌊y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have heq : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ) =
      - ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ n.Coprime q), (vonMangoldt n : ℂ) := by
    rw [Chebyshev.psiTwist_def, Chebyshev.psi, Complex.ofReal_sum, Finset.sum_filter,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : n.Coprime q
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · simp [hcop, MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
  rw [heq, norm_neg, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
  have hsub : (Ioc 0 N).filter (fun n ↦ ¬ n.Coprime q ∧ vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ :=
      (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hp_dvd : p ∣ q := by
      by_contra hnd; exact hncop ((hp_pr.coprime_iff_not_dvd.mpr hnd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(mem_Ioc.mp hnI).1, (mem_Ioc.mp hnI).2⟩,
        dvd_pow_self p hk_pos.ne'⟩⟩
  have hbiUnion_le : ∀ S : Finset ℕ,
      (∑ n ∈ S.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n) ≤
        ∑ p ∈ S, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n := by
    classical
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := (Icc 1 N).filter (fun n ↦ a ∣ n))
        (s₂ := s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n))) (f := vonMangoldt)
      have h2 : 0 ≤ ∑ n ∈ (Icc 1 N).filter (fun n ↦ a ∣ n) ∩
          s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
      linarith
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := (calc
      2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ q.primeFactors.card : ℕ))
      (Nat.cast_le.mpr hpow)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    nlinarith [show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]]
  have hlogN_le : Real.log N ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr hN1) ((Nat.floor_le (by linarith)).trans hyx)
  calc ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ n.Coprime q), vonMangoldt n
      = ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ n.Coprime q ∧ vonMangoldt n ≠ 0), vonMangoldt n := by
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun n _ ↦ by by_cases hΛ : vonMangoldt n = 0 <;> simp [hΛ]
    _ ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)),
          vonMangoldt n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n :=
        hbiUnion_le q.primeFactors
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N := Finset.sum_le_sum fun p hp ↦
        sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
    _ ≤ (2 * Real.log q) * Real.log x := by
        simpa using mul_le_mul hcard_le hlogN_le (Real.log_natCast_nonneg N) (by positivity)
    _ = 2 * Real.log q * Real.log x := by ring

private noncomputable def liftPrim {q d : ℕ} (χ : DirichletCharacter ℂ q) (h : χ.conductor = d) :
    DirichletCharacter ℂ d :=
  DirichletCharacter.changeLevel (dvd_of_eq h) χ.primitiveCharacter

private lemma liftPrim_isPrimitive {q d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) : (liftPrim χ h).IsPrimitive := by
  have hnd : NeZero d := ⟨by omega⟩
  rw [DirichletCharacter.isPrimitive_def, liftPrim, DirichletCharacter.conductor_changeLevel]
  exact ((DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive).trans h

private lemma psiTwist_liftPrim {q d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) (y : ℝ) :
    Chebyshev.psiTwist (liftPrim χ h) y = Chebyshev.psiTwist χ.primitiveCharacter y := by
  have hnd : NeZero d := ⟨by omega⟩
  have hnc : NeZero χ.conductor := ⟨by omega⟩
  rw [Chebyshev.psiTwist_def, Chebyshev.psiTwist_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  by_cases hcop : IsCoprime (n : ℤ) (d : ℤ)
  · rw [liftPrim, ← Int.cast_natCast n,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_of_eq h) hcop, Int.cast_natCast]
  · have hcop' : ¬ IsCoprime (n : ℤ) (χ.conductor : ℤ) := by rwa [h]
    rw [← Int.cast_natCast n, (DirichletCharacter.apply_eq_zero_iff (liftPrim χ h) (n : ℤ)).mpr
      hcop]
    rw [← Int.cast_natCast n, (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter
      (n : ℤ)).mpr hcop']

private lemma liftPrim_inj {q d : ℕ} (hq : 1 ≤ q) (hd_dvd : d ∣ q)
    {χ₁ χ₂ : DirichletCharacter ℂ q} (h₁ : χ₁.conductor = d) (h₂ : χ₂.conductor = d)
    (heq : liftPrim χ₁ h₁ = liftPrim χ₂ h₂) : χ₁ = χ₂ := by
  have hnq : NeZero q := ⟨by omega⟩
  have h_app := congr_arg (DirichletCharacter.changeLevel hd_dvd) heq
  dsimp only [liftPrim] at h_app
  rwa [← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans,
    DirichletCharacter.changeLevel_primitiveCharacter,
    DirichletCharacter.changeLevel_primitiveCharacter] at h_app

private lemma bddAbove_norm_psiTwist_image_Icc {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) :
    BddAbove ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) := by
  refine ⟨max x 0 * max (Real.log x) 0, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  exact (norm_psiTwist_le_self_mul_log χ hy2).trans (mul_le_mul (hyx.trans (le_max_left x 0))
    ((Real.log_le_log (by linarith) hyx).trans (le_max_left _ _))
    (Real.log_nonneg (by linarith)) (le_max_of_le_left (by linarith)))

private lemma maxPsiModErrorInterval_le_sum_conductor {x E_pnt : ℝ} (hx : 2 ≤ x)
    {q : ℕ} (hq : 1 ≤ q) (hE : ∀ y : ℝ, 2 ≤ y → y ≤ x → |Chebyshev.psi y - y| ≤ E_pnt) :
    maxPsiModErrorInterval x q ≤
      (q.totient : ℝ)⁻¹ * E_pnt + 2 * Real.log q * Real.log x +
        (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·),
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) := by
  classical
  have hnq : NeZero q := ⟨by omega⟩
  have hE_nn : 0 ≤ E_pnt := (abs_nonneg _).trans (hE 2 le_rfl hx)
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (· ≠ 1)
  let supSum (d : ℕ) : ℝ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      DirichletCharacter.IsPrimitive, sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)
  have hsup_nn : ∀ d, 0 ≤ supSum d := fun d ↦ Finset.sum_nonneg fun χ _ ↦
    (norm_nonneg _).trans
      (le_csSup (bddAbove_norm_psiTwist_image_Icc χ x) ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
  have hB_nn : 0 ≤ (q.totient : ℝ)⁻¹ * E_pnt + 2 * Real.log q * Real.log x +
      (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d :=
    add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ ↦ hsup_nn d))
  refine maxPsiModErrorInterval_le hB_nn fun a ha y ⟨hy2, hyx⟩ ↦ ?_
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2
  have hsplit : (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ y) =
      Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y +
        ∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply ha_unit, star_one, one_mul]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext χ; simp [nonprinc]
  have hdiff_c : ((psiIntMod y q a - y / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ((Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)) +
          ((Chebyshev.psi y : ℂ) - (y : ℂ)) +
          (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
            (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)) +
          (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ.primitiveCharacter y)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, psiIntMod_eq_psiMod,
      Int.cast_natCast, Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha_unit y, hsplit]
    have hsum_chi : (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ y) =
        (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
          (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)) +
        ∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ.primitiveCharacter y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_chi]; ring
  have hnorm_eq := congr_arg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hnorm_eq
  have hcard_np : 1 + nonprinc.card = q.totient := by
    have h2 : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card = nonprinc.card := by
      congr 1; ext χ; simp [nonprinc]
    rw [← h2, add_comm, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hdefects :
      ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)‖ +
        ‖∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
          (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)‖ ≤
        (q.totient : ℝ) * (2 * Real.log q * Real.log x) := by
    have h1 := norm_psiTwist_one_sub_psi_le hq hy2 hyx
    have h2 : ‖∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
          (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)‖ ≤
        (nonprinc.card : ℝ) * (2 * Real.log q * Real.log x) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun χ _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        ((Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ hy2).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hyx) (by positivity)))
    have hcast : ((1 + nonprinc.card : ℕ) : ℝ) = (q.totient : ℝ) := by exact_mod_cast hcard_np
    push_cast at hcast
    calc ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)‖ +
          ‖∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
            (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)‖
        ≤ (1 + (nonprinc.card : ℝ)) * (2 * Real.log q * Real.log x) := by linarith
      _ = (q.totient : ℝ) * (2 * Real.log q * Real.log x) := by rw [hcast]
  let fib (d : ℕ) : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ ↦ χ.conductor = d)
  have hcov : nonprinc ⊆ (q.divisors.filter (2 ≤ ·)).biUnion fib := fun χ hχ ↦ by
    have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    have hne1 : χ.conductor ≠ 1 := fun h1 ↦
      hχ_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    exact Finset.mem_biUnion.mpr ⟨χ.conductor,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdisj : ((q.divisors.filter (2 ≤ ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint fib :=
    fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun χ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hprim_sum : ‖∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
        Chebyshev.psiTwist χ.primitiveCharacter y‖ ≤
      ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d := by
    calc ‖∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ.primitiveCharacter y‖
        ≤ ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ.primitiveCharacter y‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_star]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
      _ ≤ ∑ d ∈ q.divisors.filter (2 ≤ ·),
            ∑ χ ∈ fib d, ‖Chebyshev.psiTwist χ.primitiveCharacter y‖ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ norm_nonneg _).trans_eq
            (Finset.sum_biUnion hdisj)
      _ ≤ ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_mem := Finset.mem_filter.mp hd
          have hd2 : 2 ≤ d := hd_mem.2
          have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd_mem.1
          let g (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ d :=
            if h : χ.conductor = d then liftPrim χ h else 1
          have hg_inj : Set.InjOn g (fib d) := fun χ₁ h₁ χ₂ h₂ heq ↦ by
            have h1c : χ₁.conductor = d := (Finset.mem_filter.mp h₁).2
            have h2c : χ₂.conductor = d := (Finset.mem_filter.mp h₂).2
            dsimp [g] at heq; simp only [h1c, h2c, ↓reduceDIte] at heq
            exact liftPrim_inj hq hd_dvd h1c h2c heq
          have hg_sub : (fib d).image g ⊆ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive := fun _ hmem ↦ by
            rcases Finset.mem_image.mp hmem with ⟨χ, hχ, rfl⟩
            have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
            dsimp [g]; simp only [hc, ↓reduceDIte]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, liftPrim_isPrimitive (by omega) χ hc⟩
          calc ∑ χ ∈ fib d, ‖Chebyshev.psiTwist χ.primitiveCharacter y‖
              ≤ ∑ χ ∈ fib d, sSup ((fun z ↦ ‖Chebyshev.psiTwist (g χ) z‖) '' Set.Icc 2 x) :=
                Finset.sum_le_sum fun χ hχ ↦ by
                  have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
                  have htw : Chebyshev.psiTwist (g χ) y =
                      Chebyshev.psiTwist χ.primitiveCharacter y := by
                    dsimp [g]; simp only [hc, ↓reduceDIte]
                    exact psiTwist_liftPrim (by omega) χ hc y
                  rw [← htw]
                  exact le_csSup (bddAbove_norm_psiTwist_image_Icc _ x) ⟨y, ⟨hy2, hyx⟩, rfl⟩
            _ = ∑ χ ∈ (fib d).image g,
                  sSup ((fun z ↦ ‖Chebyshev.psiTwist χ z‖) '' Set.Icc 2 x) :=
                (Finset.sum_image (f := fun χ' ↦
                  sSup ((fun z ↦ ‖Chebyshev.psiTwist χ' z‖) '' Set.Icc 2 x))
                  fun χ₁ h₁ χ₂ h₂ h ↦ hg_inj h₁ h₂ h).symm
            _ ≤ supSum d := Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun χ _ _ ↦
                (norm_nonneg _).trans
                  (le_csSup (bddAbove_norm_psiTwist_image_Icc χ x) ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
  have hnorm_pnt : ‖(Chebyshev.psi y : ℂ) - (y : ℂ)‖ ≤ E_pnt := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hE y hy2 hyx
  rw [hnorm_eq]
  have hinner :
      ‖(Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)) +
          ((Chebyshev.psi y : ℂ) - (y : ℂ)) +
          (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
            (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)) +
          (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ.primitiveCharacter y)‖ ≤
        E_pnt + (q.totient : ℝ) * (2 * Real.log q * Real.log x) +
          ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d := by
    have htri1 := (norm_add_le
      ((Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)) +
        ((Chebyshev.psi y : ℂ) - (y : ℂ)))
      (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
        (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y)))
    have htri2 := norm_add_le
      (Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ))
      ((Chebyshev.psi y : ℂ) - (y : ℂ))
    have htri3 := norm_add_le
      ((Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) y - (Chebyshev.psi y : ℂ)) +
        ((Chebyshev.psi y : ℂ) - (y : ℂ)) +
        ∑ χ ∈ nonprinc, star (χ (a : ZMod q)) *
          (Chebyshev.psiTwist χ y - Chebyshev.psiTwist χ.primitiveCharacter y))
      (∑ χ ∈ nonprinc, star (χ (a : ZMod q)) * Chebyshev.psiTwist χ.primitiveCharacter y)
    linarith
  calc (q.totient : ℝ)⁻¹ * ‖_‖
      ≤ (q.totient : ℝ)⁻¹ * (E_pnt + (q.totient : ℝ) * (2 * Real.log q * Real.log x) +
          ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (q.totient : ℝ)⁻¹ * E_pnt + 2 * Real.log q * Real.log x +
          (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d := by
        rw [mul_add, mul_add, inv_mul_cancel_left₀ htot_pos.ne']

private lemma sum_Icc_maxPsiModErrorInterval_le {x Q E_pnt : ℝ} (hx : Real.exp 20 ≤ x)
    (hQ : Q ≤ Real.sqrt x)
    (hE : ∀ y : ℝ, 2 ≤ y → y ≤ x → |Chebyshev.psi y - y| ≤ E_pnt) :
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPsiModErrorInterval x q) ≤
      (24 * Real.log x) * E_pnt + 2 * Real.sqrt x * (Real.log x) ^ 2 +
        (24 * Real.log x) * ∑ d ∈ Finset.Icc 2 ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) := by
  have hx2 : 2 ≤ x := two_le_exp_twenty.trans hx
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hE_nn : 0 ≤ E_pnt := (abs_nonneg _).trans (hE 2 le_rfl hx2)
  let supSum (d : ℕ) : ℝ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      DirichletCharacter.IsPrimitive, sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)
  have hsup_nn : ∀ d, 0 ≤ supSum d := fun d ↦ Finset.sum_nonneg fun χ _ ↦
    (norm_nonneg _).trans
      (le_csSup (bddAbove_norm_psiTwist_image_Icc χ x) ⟨2, ⟨le_rfl, hx2⟩, rfl⟩)
  rcases Nat.eq_zero_or_pos ⌊Q⌋₊ with hQ0 | hQ_pos
  · rw [hQ0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    have h1 : Finset.Icc 2 0 = ∅ := by decide
    rw [h1, Finset.sum_empty]; positivity
  have hQ_nonneg : 0 ≤ Q := by
    by_contra hneg; rw [Nat.floor_of_nonpos (not_le.mp hneg).le] at hQ_pos; omega
  have hQx : (⌊Q⌋₊ : ℝ) ≤ x :=
    (Nat.floor_le hQ_nonneg).trans (hQ.trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))
  have htot_sum : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤ 24 * Real.log x := by
    have h1 := Nat.sum_Icc_inv_totient_le ⌊Q⌋₊
    have hlogQ := Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQx
    linarith
  have hpt : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPsiModErrorInterval x q ≤
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * E_pnt) +
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, 2 * Real.log q * Real.log x) +
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq ↦
      maxPsiModErrorInterval_le_sum_conductor hx2 (Finset.mem_Icc.mp hq).1 hE
  have ht1 : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * E_pnt) ≤ (24 * Real.log x) * E_pnt := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right htot_sum hE_nn
  have ht2 : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, 2 * Real.log q * Real.log x) ≤
      2 * Real.sqrt x * (Real.log x) ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, 2 * Real.log q * Real.log x
        ≤ ∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, 2 * (Real.log x) ^ 2 := Finset.sum_le_sum fun q hq ↦ by
          have hlogq := Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1)
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hQx)
          nlinarith
      _ = (⌊Q⌋₊ : ℝ) * (2 * (Real.log x) ^ 2) := by simp
      _ ≤ Real.sqrt x * (2 * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right ((Nat.floor_le hQ_nonneg).trans hQ) (by positivity)
      _ = 2 * Real.sqrt x * (Real.log x) ^ 2 := by ring
  let F : ℕ → ℕ → ℝ := fun d k ↦ if 2 ≤ d then ((d * k).totient : ℝ)⁻¹ * supSum d else 0
  have ht3_eq : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d) =
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ d ∈ q.divisors, F d (q / d) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp [F]; split_ifs
    · rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    · simp
  have ht3 : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.filter (2 ≤ ·), supSum d) ≤
      (24 * Real.log x) * ∑ d ∈ Finset.Icc 2 ⌊Q⌋₊, (d.totient : ℝ)⁻¹ * supSum d := by
    rw [ht3_eq, Nat.sum_Icc_sum_divisors ⌊Q⌋₊ F]
    have hsplit : Finset.Icc 1 ⌊Q⌋₊ = insert 1 (Finset.Icc 2 ⌊Q⌋₊) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      Finset.sum_eq_zero (s := Finset.Icc 1 (⌊Q⌋₊ / 1)) fun k _ ↦ by simp [F], zero_add,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsum_k : (∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), F d k) ≤
        ((d.totient : ℝ)⁻¹ * supSum d) * (24 * Real.log x) := by
      calc ∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), F d k
          ≤ ∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ * supSum d :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              dsimp [F]; rw [ite_eq_left hd2]
              have hinv : ((d * k).totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
                rw [← mul_inv, ← Nat.cast_mul]
                exact inv_anti₀ (by exact_mod_cast (Nat.mul_pos (Nat.totient_pos.mpr (by omega))
                  (Nat.totient_pos.mpr hk1)))
                  (by exact_mod_cast Nat.totient_super_multiplicative d k)
              exact mul_le_mul_of_nonneg_right hinv (hsup_nn d)
        _ = ((d.totient : ℝ)⁻¹ * supSum d) * ∑ k ∈ Finset.Icc 1 (⌊Q⌋₊ / d), (k.totient : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ ≤ ((d.totient : ℝ)⁻¹ * supSum d) * ∑ k ∈ Finset.Icc 1 ⌊Q⌋₊, (k.totient : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.div_le_self ⌊Q⌋₊ d)) fun _ _ _ ↦ by positivity)
              (mul_nonneg (by positivity) (hsup_nn d))
        _ ≤ ((d.totient : ℝ)⁻¹ * supSum d) * (24 * Real.log x) :=
            mul_le_mul_of_nonneg_left htot_sum (mul_nonneg (by positivity) (hsup_nn d))
    linarith
  linarith

/-! ### Small-conductor Siegel–Walfisz regime and large-conductor Type I/II bounds -/

private lemma exists_small_conductor_bound (A : ℝ) (hA : 0 < A) :
    ∃ X₂ C_sm : ℝ, Real.exp 20 ≤ X₂ ∧ 0 < C_sm ∧ ∀ x Q : ℝ, X₂ ≤ x → Q ≤ Real.sqrt x →
      (∑ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ (Real.log x) ^ (2 * A + 20)),
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)) ≤
        C_sm * x / (Real.log x) ^ (A + 2) := by
  obtain ⟨C_sw, c_sw, hC_sw, hc_sw, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound (2 * A + 21) (by positivity)
  obtain ⟨K_sw, hK_sw, hK_sw_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le
      (c_sw / Real.sqrt 2) (3 * A + 30) (by positivity)
  obtain ⟨X₀, hX₀, hlog_sqrt⟩ :=
    Real.exists_threshold_rpow_log_le (3 * A + 30) (1 / 2) (by norm_num)
  let X₂ : ℝ := max X₀ (Real.exp (4 * (2 : ℝ) ^ (2 * A + 20)))
  refine ⟨X₂, 1 + C_sw * K_sw, hX₀.trans (le_max_left _ _), by positivity, fun x Q hx _ ↦ ?_⟩
  have hX₀x : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx20 : Real.exp 20 ≤ x := hX₀.trans hX₀x
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_ge_2pow : 4 * (2 : ℝ) ^ (2 * A + 20) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  let P₀ : ℝ := (Real.log x) ^ (2 * A + 20)
  have hpt : ∀ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ P₀),
      ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
          (1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29) := by
    intro d hd χ hχ
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_P₀ : (d : ℝ) ≤ P₀ := (Finset.mem_filter.mp hd).2
    have hnd : NeZero d := ⟨by omega⟩
    have hχ_prim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    have hχ_ne : χ ≠ 1 := fun h1 ↦ by
      have hp := (DirichletCharacter.isPrimitive_def χ).mp hχ_prim
      rw [h1, DirichletCharacter.conductor_one] at hp; omega
    refine csSup_le ((Set.nonempty_Icc.mpr (two_le_exp_twenty.trans hx20)).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    by_cases hsmall : y ≤ x / (Real.log x) ^ (3 * A + 30)
    · calc ‖Chebyshev.psiTwist χ y‖ ≤ y * Real.log y := norm_psiTwist_le_self_mul_log χ hy2
        _ ≤ (x / (Real.log x) ^ (3 * A + 30)) * Real.log x :=
            mul_le_mul hsmall (Real.log_le_log (by linarith) hyx)
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = x / (Real.log x) ^ (3 * A + 29) := by
            rw [show 3 * A + 30 = (3 * A + 29) + 1 by ring, Real.rpow_add hlogx_pos, Real.rpow_one]
            field_simp [hlogx_pos.ne']
        _ ≤ (1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29) :=
            div_le_div_of_nonneg_right (by nlinarith [mul_pos hC_sw hK_sw]) (by positivity)
    · push Not at hsmall
      have hsqrt_le_y : Real.sqrt x ≤ y := by
        have h1 := hlog_sqrt x hX₀x; rw [← Real.sqrt_eq_rpow] at h1
        have h2 : Real.sqrt x ≤ x / (Real.log x) ^ (3 * A + 30) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
          exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)).trans_eq
            (Real.mul_self_sqrt hx_pos.le)
        exact h2.trans hsmall.le
      have hy3 : 3 ≤ y :=
        (three_le_sqrt_exp_twenty.trans (Real.sqrt_le_sqrt hx20)).trans hsqrt_le_y
      have hlog_y : Real.log x / 2 ≤ Real.log y := by
        rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hsqrt_le_y
      have hlogy_pos : 0 < Real.log y := by linarith
      have hd_logy : (d : ℝ) ≤ (Real.log y) ^ (2 * A + 21) := by
        have h2pow_le : (2 : ℝ) ^ (2 * A + 20) ≤ Real.log y := by linarith
        calc (d : ℝ) ≤ (Real.log x) ^ (2 * A + 20) := hd_P₀
          _ ≤ (2 * Real.log y) ^ (2 * A + 20) :=
              Real.rpow_le_rpow hlogx_pos.le (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (2 * A + 20) * (Real.log y) ^ (2 * A + 20) :=
              Real.mul_rpow (by norm_num) hlogy_pos.le
          _ ≤ Real.log y * (Real.log y) ^ (2 * A + 20) :=
              mul_le_mul_of_nonneg_right h2pow_le (by positivity)
          _ = (Real.log y) ^ (2 * A + 21) := by
              have h1 : Real.log y * (Real.log y) ^ (2 * A + 20) =
                  (Real.log y) ^ (1 : ℝ) * (Real.log y) ^ (2 * A + 20) := by rw [Real.rpow_one]
              rw [h1, ← Real.rpow_add hlogy_pos, show (1 : ℝ) + (2 * A + 20) = 2 * A + 21 by ring]
      have hsqrt_log : Real.sqrt (Real.log x) / Real.sqrt 2 ≤ Real.sqrt (Real.log y) := by
        rw [← Real.sqrt_div hlogx_pos.le]; exact Real.sqrt_le_sqrt hlog_y
      have hexp_le : Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤
          Real.exp (-(c_sw / Real.sqrt 2) * Real.sqrt (Real.log x)) :=
        Real.exp_le_exp.mpr (by
          have hmul := mul_le_mul_of_nonneg_left hsqrt_log hc_sw.le
          linarith [show c_sw * (Real.sqrt (Real.log x) / Real.sqrt 2) =
            c_sw / Real.sqrt 2 * Real.sqrt (Real.log x) by ring])
      have hlog_pow_le : (Real.log x) ^ (3 * A + 29) ≤ (Real.log x) ^ (3 * A + 30) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      calc ‖Chebyshev.psiTwist χ y‖ * (Real.log x) ^ (3 * A + 29)
          ≤ (C_sw * y * Real.exp (-c_sw * Real.sqrt (Real.log y))) *
              (Real.log x) ^ (3 * A + 30) :=
            mul_le_mul (hSW y hy3 d hd_logy χ hχ_ne) hlog_pow_le (by positivity) (by positivity)
        _ ≤ (C_sw * x * Real.exp (-(c_sw / Real.sqrt 2) * Real.sqrt (Real.log x))) *
              (Real.log x) ^ (3 * A + 30) := by gcongr
        _ = C_sw * x * ((Real.log x) ^ (3 * A + 30) *
              Real.exp (-(c_sw / Real.sqrt 2) * Real.sqrt (Real.log x))) := by ring
        _ ≤ C_sw * x * K_sw := mul_le_mul_of_nonneg_left (hK_sw_bd x (by linarith)) (by positivity)
        _ ≤ (1 + C_sw * K_sw) * x := by nlinarith
  have hsum_d :
      (∑ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ P₀),
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)) ≤
        ∑ _d ∈ (Finset.Icc (2 : ℕ) ⌊P₀⌋₊),
          ((1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29)) := by
    have hsub : (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ P₀) ⊆
        Finset.Icc (2 : ℕ) ⌊P₀⌋₊ := by
      intro d hd; rcases Finset.mem_filter.mp hd with ⟨hI, hd_le⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, Nat.le_floor hd_le⟩
    refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
    calc (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, sSup _
        ≤ (d.totient : ℝ)⁻¹ * ((((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive).card : ℝ) *
            ((1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29))) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun χ hχ ↦ hpt d hd χ hχ).trans_eq
            (by simp)) (by positivity)
      _ = ((d.totient : ℝ)⁻¹ * (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive).card : ℝ)) *
            ((1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29)) := by ring
      _ ≤ 1 * ((1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29)) :=
          mul_le_mul_of_nonneg_right (inv_totient_mul_card_primitive_le_one hd1) (by positivity)
      _ = _ := one_mul _
  refine hsum_d.trans ?_
  have hcard_P₀ : ((Finset.Icc 2 ⌊P₀⌋₊).card : ℝ) ≤ P₀ :=
    (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)).trans (Nat.floor_le (by positivity))
  calc ∑ _d ∈ Finset.Icc 2 ⌊P₀⌋₊, (1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29)
      = ((Finset.Icc 2 ⌊P₀⌋₊).card : ℝ) * ((1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29)) :=
        by simp
    _ ≤ P₀ * ((1 + C_sw * K_sw) * x / (Real.log x) ^ (3 * A + 29)) :=
        mul_le_mul_of_nonneg_right hcard_P₀ (by positivity)
    _ = (1 + C_sw * K_sw) * x / (Real.log x) ^ (A + 9) := by
        dsimp [P₀]
        have h_add : (Real.log x) ^ (2 * A + 20) * (Real.log x) ^ (A + 9) =
            (Real.log x) ^ (3 * A + 29) := by rw [← Real.rpow_add hlogx_pos]; congr 1; ring
        rw [← h_add]; field_simp
    _ ≤ (1 + C_sw * K_sw) * x / (Real.log x) ^ (A + 2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos _)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

/-! ### Full-moduli Bombieri–Vinogradov theorem -/

/-- **Full-moduli Bombieri–Vinogradov theorem**: for every $A > 0$, there exist constants $B > 0$
and $C > 0$ such that for all $x \ge 2$ and $Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^{\lfloor Q \rfloor_+} E_\psi^*(x; q) \le C \frac{x}{(\log x)^A}$. -/
theorem exists_bombieri_vinogradov_psiIntMod (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPsiModErrorInterval x q) ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨X_sq, hX_sq, hlog_sq⟩ := Real.exists_threshold_rpow_log_le (A + 2) (1 / 2) (by norm_num)
  obtain ⟨X₁, C_pnt, hX₁, hC_pnt, hPNT⟩ := exists_pnt_interval_bound A hA
  obtain ⟨X₂, C_sm, hX₂, hC_sm, hSM⟩ := exists_small_conductor_bound A hA
  obtain ⟨X₃, C_lg, hX₃, hC_lg, hLG⟩ := exists_large_conductor_psiTwist_sup_le A hA
  let X_thr : ℝ := max X_sq (max X₁ (max X₂ X₃))
  have hX_thr20 : Real.exp 20 ≤ X_thr := hX_sq.trans (le_max_left _ _)
  have hX_thr2 : 2 ≤ X_thr := two_le_exp_twenty.trans hX_thr20
  let B : ℝ := A + 10
  let C_big : ℝ := 24 * C_pnt + 2 + 24 * (C_sm + C_lg)
  let C_small : ℝ := ((Real.log X_thr) ^ A / 2) * (Real.sqrt X_thr / (Real.log 2) ^ B) *
    (X_thr * Real.log X_thr + X_thr) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX_pos : 0 < Real.log X_thr := Real.log_pos (by linarith)
  refine ⟨B, by dsimp [B]; positivity, max C_big C_small, by positivity, fun x hx Q hQ ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : X_thr ≤ x
  · have hX₁x : X₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hbig)
    have hX₂x : X₂ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hbig))
    have hX₃x : X₃ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hbig))
    have hXsqx : X_sq ≤ x := (le_max_left _ _).trans hbig
    have hx20 : Real.exp 20 ≤ x := hX_thr20.trans hbig
    have hlogx_ge20 : 20 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
    have hlogB_ge1 : 1 ≤ (Real.log x) ^ B :=
      Real.one_le_rpow (by linarith) (by dsimp [B]; positivity)
    have hQ_sqrt : Q ≤ Real.sqrt x := hQ.trans (div_le_self (Real.sqrt_nonneg x) hlogB_ge1)
    let supSum (d : ℕ) : ℝ :=
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)
    have h_split_d :
        (∑ d ∈ Finset.Icc (2 : ℕ) ⌊Q⌋₊, (d.totient : ℝ)⁻¹ * supSum d) =
        (∑ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter
            (fun d : ℕ ↦ (d : ℝ) ≤ (Real.log x) ^ (2 * A + 20)),
          (d.totient : ℝ)⁻¹ * supSum d) +
        (∑ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter
            (fun d : ℕ ↦ (Real.log x) ^ (2 * A + 20) < (d : ℝ)),
          (d.totient : ℝ)⁻¹ * supSum d) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (2 : ℕ) ⌊Q⌋₊)
        (fun d : ℕ ↦ (d : ℝ) ≤ (Real.log x) ^ (2 * A + 20))]
      congr 2; ext d; simp [not_le]
    have hmain := sum_Icc_maxPsiModErrorInterval_le hx20 hQ_sqrt (fun y ↦ hPNT x y hX₁x)
    change _ ≤ _ + _ + (24 * Real.log x) *
        (∑ d ∈ Finset.Icc (2 : ℕ) ⌊Q⌋₊, (d.totient : ℝ)⁻¹ * supSum d) at hmain
    rw [h_split_d] at hmain
    have h1 : (24 * Real.log x) * (C_pnt * x / (Real.log x) ^ (A + 10)) ≤
        24 * C_pnt * x / (Real.log x) ^ A := by
      have hexp : (Real.log x) ^ (A + 1) ≤ (Real.log x) ^ (A + 10) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc 24 * Real.log x * (C_pnt * x) * (Real.log x) ^ A
          = 24 * C_pnt * x * ((Real.log x) ^ A * Real.log x) := by ring
        _ = 24 * C_pnt * x * (Real.log x) ^ (A + 1) := by
            rw [Real.rpow_add hlogx_pos, Real.rpow_one]
        _ ≤ 24 * C_pnt * x * (Real.log x) ^ (A + 10) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have h2 : 2 * Real.sqrt x * (Real.log x) ^ 2 ≤ 2 * x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      calc 2 * Real.sqrt x * (Real.log x) ^ 2 * (Real.log x) ^ A
          = 2 * Real.sqrt x * (Real.log x) ^ (A + 2) := by
            rw [mul_assoc (2 * Real.sqrt x), ← Real.rpow_natCast (Real.log x) 2,
              ← Real.rpow_add hlogx_pos]; congr 2; ring
        _ ≤ 2 * Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left ((hlog_sq x hXsqx).trans_eq (Real.sqrt_eq_rpow x).symm)
              (by positivity)
        _ = 2 * x := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
    have h3 : (24 * Real.log x) * (C_sm * x / (Real.log x) ^ (A + 2) +
          C_lg * x / (Real.log x) ^ (A + 2)) ≤ 24 * (C_sm + C_lg) * x / (Real.log x) ^ A := by
      have hexp : (Real.log x) ^ (A + 1) ≤ (Real.log x) ^ (A + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [← add_div, ← add_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc 24 * Real.log x * ((C_sm + C_lg) * x) * (Real.log x) ^ A
          = 24 * (C_sm + C_lg) * x * (Real.log x) ^ (A + 1) := by
            rw [Real.rpow_add hlogx_pos, Real.rpow_one]; ring
        _ ≤ 24 * (C_sm + C_lg) * x * (Real.log x) ^ (A + 2) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hsum_sm_lg := add_le_add (hSM x Q hX₂x hQ_sqrt) (hLG x Q hX₃x hQ)
    have hcomb := hmain.trans (add_le_add (add_le_add h1 h2)
      ((mul_le_mul_of_nonneg_left hsum_sm_lg (by positivity)).trans h3))
    refine hcomb.trans ?_
    calc 24 * C_pnt * x / (Real.log x) ^ A + 2 * x / (Real.log x) ^ A +
          24 * (C_sm + C_lg) * x / (Real.log x) ^ A
        = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (by positivity)
  · have hx_lt : x < X_thr := not_le.mp hbig
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        maxPsiModErrorInterval x q ≤ X_thr * Real.log X_thr + X_thr := fun q hq ↦ by
      refine maxPsiModErrorInterval_le (by positivity) fun a _ y ⟨hy2, hyx⟩ ↦ ?_
      have hpsi_le : psiIntMod y q a ≤ X_thr * Real.log X_thr := by
        have h1 : psiIntMod y q a ≤ Chebyshev.psi x := by
          rw [psiIntMod_def, Chebyshev.psi]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyx)))
            fun _ _ _ ↦ vonMangoldt_nonneg
        exact h1.trans ((psi_le_self_mul_log hx).trans
          (mul_le_mul hx_lt.le (Real.log_le_log (by linarith) hx_lt.le)
            (Real.log_nonneg (by linarith)) (by linarith)))
      have hpsi_nn : 0 ≤ psiIntMod y q a := by
        rw [psiIntMod_def]; exact Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
      have hdiv_le : y / q.totient ≤ X_thr := by
        have htot1 : (1 : ℝ) ≤ q.totient :=
          Nat.one_le_cast.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1)
        exact (div_le_self (by linarith) htot1).trans (hyx.trans hx_lt.le)
      rw [abs_le]
      constructor <;> linarith [div_nonneg (by linarith : 0 ≤ y) (Nat.cast_nonneg q.totient)]
    have hQ_ub : (⌊Q⌋₊ : ℝ) ≤ Real.sqrt X_thr / (Real.log 2) ^ B := by
      rcases le_or_gt Q 0 with hQ0 | hQpos
      · rw [Nat.floor_of_nonpos hQ0, Nat.cast_zero]; positivity
      · have hlog_le : (Real.log 2) ^ B ≤ (Real.log x) ^ B :=
          Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx) (by dsimp [B]; positivity)
        exact (Nat.floor_le hQpos.le).trans (hQ.trans (div_le_div₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt hx_lt.le) (Real.rpow_pos_of_pos hlog2_pos _) hlog_le))
    have hcard_le : ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) ≤ Real.sqrt X_thr / (Real.log 2) ^ B := by
      simpa using hQ_ub
    have hrhs_lb : C_small * (2 / (Real.log X_thr) ^ A) ≤
        max C_big C_small * x / (Real.log x) ^ A := by
      have hx_div : 2 / (Real.log X_thr) ^ A ≤ x / (Real.log x) ^ A :=
        div_le_div₀ (by positivity) hx (Real.rpow_pos_of_pos hlogx_pos _)
          (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hx_lt.le) hA.le)
      calc C_small * (2 / (Real.log X_thr) ^ A)
          ≤ max C_big C_small * (x / (Real.log x) ^ A) :=
            mul_le_mul (le_max_right C_big C_small) hx_div (by positivity) (by positivity)
        _ = max C_big C_small * x / (Real.log x) ^ A := mul_div_assoc' _ _ _
    calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPsiModErrorInterval x q)
        ≤ ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) * (X_thr * Real.log X_thr + X_thr) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (Real.sqrt X_thr / (Real.log 2) ^ B) * (X_thr * Real.log X_thr + X_thr) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ C_small * (2 / (Real.log X_thr) ^ A) := by
          dsimp [C_small]
          have heq : (((Real.log X_thr) ^ A / 2) * (Real.sqrt X_thr / (Real.log 2) ^ B) *
              (X_thr * Real.log X_thr + X_thr)) * (2 / (Real.log X_thr) ^ A) =
              (Real.sqrt X_thr / (Real.log 2) ^ B) * (X_thr * Real.log X_thr + X_thr) := by
            field_simp [(Real.rpow_pos_of_pos hlogX_pos A).ne']
          linarith [show (0 : ℝ) ≤ 2 / (Real.log X_thr) ^ A by positivity]
      _ ≤ _ := hrhs_lb

end Chebyshev

/-! ### Infinitely many admissible primes -/

/-- Exact count of primes $p \le 2^4 = 16$ satisfying $p \equiv 1 \pmod 2$. -/
theorem Nat.card_primesCongrOne_two_pow_four_eq :
    ((Finset.Ioc 0 (2 ^ 4)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 2])).card = 5 := by
  decide

/-- Concrete $q = 2$ witness for `Nat.exists_prime_ge_card_primesCongrOne_pow_four_ge`:
$2^3 / (32 \log 2) \le 5$. -/
theorem Nat.card_primesCongrOne_two_pow_four_ge :
    ((2 : ℕ) : ℝ) ^ 3 / (32 * Real.log (2 : ℕ)) ≤
      (((Finset.Ioc 0 (2 ^ 4)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 2])).card : ℝ) := by
  rw [Nat.card_primesCongrOne_two_pow_four_eq]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Infinitely many primes $q$ satisfy $\#\{p \le q^4 : p \text{ prime},\; p \equiv 1 \pmod q\}
\ge \frac{q^3}{32 \log q}$, proved unconditionally via full-moduli Bombieri–Vinogradov
(`Chebyshev.exists_bombieri_vinogradov_psiIntMod` at $A = 3$) and the Prime Number Theorem. -/
theorem Nat.exists_prime_ge_card_primesCongrOne_pow_four_ge (M : ℕ) :
    ∃ q : ℕ, M ≤ q ∧ q.Prime ∧
      (q : ℝ) ^ 3 / (32 * Real.log q) ≤
        (((Finset.Ioc 0 (q ^ 4)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) := by
  obtain ⟨B, hB, C_bv, hC_bv, hBV⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod 3 (by norm_num)
  obtain ⟨C_pnt, c_pnt, hC_pnt, hc_pnt, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_exp_error
  obtain ⟨K_pnt, hK_pnt, hK_pnt_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c_pnt 1 hc_pnt
  obtain ⟨X_b, hX_b, hlog_b⟩ := Real.exists_threshold_rpow_log_le B (1 / 2) (by norm_num)
  obtain ⟨X_1, hX_1, hlog_1⟩ := Real.exists_threshold_rpow_log_le 1 (1 / 4) (by norm_num)
  let T_max : ℝ := max (max (M : ℝ) 100) (max X_b (max X_1 (max ((8 : ℝ) ^ (2 * B))
    (max ((64 : ℝ) ^ 4) (max (Real.exp (12 * C_pnt * K_pnt))
      (max (Real.exp (Real.sqrt (2 * C_bv))) (Real.exp 20)))))))
  let N : ℕ := Nat.ceil T_max
  have hNT : T_max ≤ (N : ℝ) := Nat.le_ceil T_max
  have hMN : M ≤ N := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hNT)
  have hN100 : (100 : ℝ) ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hNT)
  have hNXb : X_b ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hNT)
  have hNX1 : X_1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hNT))
  have hN8B : (8 : ℝ) ^ (2 * B) ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hNT)))
  have hN64 : (64 : ℝ) ^ 4 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNT))))
  have hN_pnt : Real.exp (12 * C_pnt * K_pnt) ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hNT)))))
  have hN_bv : Real.exp (Real.sqrt (2 * C_bv)) ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNT))))))
  have hN_exp20 : Real.exp 20 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNT))))))
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN3 : (3 : ℝ) ≤ N := by linarith
  have h2N3 : (3 : ℝ) ≤ (2 * N : ℕ) := by push_cast; linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log N := by
    rw [Real.log_mul two_ne_zero hN_pos.ne']
    linarith [Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ N)]
  have hlogN_14 : Real.log N ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using hlog_1 N hNX1
  have hN14_ge64 : (64 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN64 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (64 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have h32_log : 32 * Real.log (2 * (N : ℝ)) ≤ N := by
    have hN12 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ N := by
      rw [← Real.rpow_add hN_pos]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
        (Real.rpow_one _)
    calc 32 * Real.log (2 * (N : ℝ)) ≤ 32 * (2 * Real.log N) := by linarith
      _ = 64 * Real.log N := by ring
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul hN14_ge64 hlogN_14
          (by positivity) (by positivity)
      _ ≤ N := hN12
  let x : ℝ := (2 * (N : ℝ)) ^ 4
  have hx2 : 2 ≤ x := calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
    _ ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hsqrt_x : Real.sqrt x = (2 * (N : ℝ)) ^ 2 := by
    dsimp [x]; rw [show (2 * (N : ℝ)) ^ 4 = ((2 * (N : ℝ)) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hlog_x : Real.log x = 4 * Real.log (2 * (N : ℝ)) := by
    dsimp [x]; rw [Real.log_pow]; push_cast; ring
  have hQ_bv : 2 * (N : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B := by
    have h8B_le : (8 : ℝ) ^ B ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hN8B (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by norm_num), show 2 * B * (1 / 2) = B by ring] at h1; exact h1
    have hlogx_B : (Real.log x) ^ B ≤ N := calc
      (Real.log x) ^ B ≤ (8 * Real.log N) ^ B :=
          Real.rpow_le_rpow (Real.log_nonneg (by dsimp [x]; nlinarith))
            (by rw [hlog_x]; linarith) hB.le
      _ = (8 : ℝ) ^ B * (Real.log N) ^ B := Real.mul_rpow (by norm_num) hlogN_pos.le
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul h8B_le (hlog_b N hNXb) (by positivity) (by positivity)
      _ = N := by rw [← Real.rpow_add hN_pos, add_halves, Real.rpow_one]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _), hsqrt_x]
    calc (2 * (N : ℝ)) * (Real.log x) ^ B ≤ (2 * (N : ℝ)) * N :=
          mul_le_mul_of_nonneg_left hlogx_B (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith
  have hθ_diff_lb : (N : ℝ) / 2 ≤ Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) := by
    have hpnt_err : 3 * C_pnt * Real.exp (-c_pnt * Real.sqrt (Real.log N)) ≤ 1 / 4 := by
      have hlog_ge : 12 * C_pnt * K_pnt ≤ Real.log N := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN_pnt
      have h1 := hK_pnt_bd N hN3; rw [Real.rpow_one] at h1
      calc 3 * C_pnt * Real.exp (-c_pnt * Real.sqrt (Real.log N))
          ≤ 3 * C_pnt * (K_pnt / Real.log N) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ hlogN_pos).mpr (by linarith)) (by positivity)
        _ = (3 * C_pnt * K_pnt) / Real.log N := by ring
        _ ≤ (3 * C_pnt * K_pnt) / (12 * C_pnt * K_pnt) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
        _ = 1 / 4 := by field_simp [hC_pnt.ne', hK_pnt.ne']; ring
    have hpsi_2N := (abs_le.mp (hPNT (2 * (N : ℝ)) (by linarith))).1
    have hpsi_N := (abs_le.mp (hPNT (N : ℝ) hN3)).2
    have hexp_2N : Real.exp (-c_pnt * Real.sqrt (Real.log (2 * (N : ℝ)))) ≤
        Real.exp (-c_pnt * Real.sqrt (Real.log N)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (Real.log_le_log hN_pos (by linarith))) (by linarith))
    have hpsi_diff : (3 / 4 : ℝ) * N ≤ Chebyshev.psi (2 * (N : ℝ)) - Chebyshev.psi (N : ℝ) := by
      have hsub1 : (3 / 4 : ℝ) * N ≤
          N - (3 * C_pnt * Real.exp (-c_pnt * Real.sqrt (Real.log N))) * N := by nlinarith
      have hsub2 : N - (3 * C_pnt * Real.exp (-c_pnt * Real.sqrt (Real.log N))) * N =
          (2 * (N : ℝ) - C_pnt * (2 * N) * Real.exp (-c_pnt * Real.sqrt (Real.log N))) -
            (N + C_pnt * N * Real.exp (-c_pnt * Real.sqrt (Real.log N))) := by ring
      have hsub3 : (2 * (N : ℝ) - C_pnt * (2 * N) * Real.exp (-c_pnt * Real.sqrt (Real.log N))) -
            (N + C_pnt * N * Real.exp (-c_pnt * Real.sqrt (Real.log N))) ≤
          (2 * (N : ℝ) - C_pnt * (2 * N) * Real.exp (-c_pnt * Real.sqrt (Real.log (2 * (N : ℝ))))) -
            (N + C_pnt * N * Real.exp (-c_pnt * Real.sqrt (Real.log N))) := by
        gcongr
      linarith
    have hpsi_theta_2N : Chebyshev.psi (2 * (N : ℝ)) - Chebyshev.theta (2 * (N : ℝ)) ≤
        (N : ℝ) / 4 := by
      have h1 := Chebyshev.psi_sub_theta_le (x := 2 * (N : ℝ)) (by linarith)
      have hsq2N : Real.sqrt (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hN_pos.le, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        gcongr
      have hN34 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = N := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
      have h8 : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 4 := by linarith
      have h2 : 2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) ≤ (N : ℝ) / 4 := calc
        2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ))
            ≤ 2 * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log N) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq2N (by norm_num)) hlog2N_le
                (Real.log_nonneg (by linarith)) (by positivity)
        _ = (8 * Real.log N) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ (((N : ℝ) ^ (1 / 4 : ℝ) / 4) * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h8 hlogN_14 (Real.log_nonneg (by linarith))
              (by positivity)) (by positivity)
        _ = ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 4 := by ring
        _ = (N : ℝ) / 4 := by rw [hN34]
      exact h1.trans h2
    linarith [Chebyshev.theta_le_psi (N : ℝ)]
  let P : Finset ℕ := (Finset.Ioc N (2 * N)).filter Nat.Prime
  have hθ_sum : Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) =
      ∑ q ∈ P, Real.log q := by
    rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast,
      show ⌊2 * (N : ℝ)⌋₊ = 2 * N by exact_mod_cast Nat.floor_natCast (2 * N)]
    have hsp : Finset.Ioc 0 (2 * N) = Finset.Ioc 0 N ∪ Finset.Ioc N (2 * N) := by
      ext q; simp only [mem_Ioc, mem_union]; omega
    rw [hsp, filter_union, sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have := (mem_Ioc.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega)]
    ring
  have hP_card : (N : ℝ) / (2 * Real.log (2 * (N : ℝ))) ≤ P.card := by
    have h1 : ∑ q ∈ P, Real.log (q : ℝ) ≤ (P.card : ℝ) * Real.log (2 * (N : ℝ)) :=
      (Finset.sum_le_sum fun (q : ℕ) (hq : q ∈ P) ↦ Real.log_le_log
        (Nat.cast_pos.mpr (Finset.mem_filter.mp hq).2.pos)
        (((by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2 :
          (q : ℝ) ≤ ((2 * N : ℕ) : ℝ))).trans_eq (by push_cast; rfl))).trans (by simp)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero] at hP_card
    have : 0 < (N : ℝ) / (2 * Real.log (2 * (N : ℝ))) := by positivity
    linarith
  have hbv_avg : ∑ q ∈ P, Chebyshev.maxPsiModErrorInterval x q ≤
      (P.card : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ 3) := by
    have hsub : P ⊆ Finset.Icc 1 ⌊2 * (N : ℝ)⌋₊ := fun q hq ↦ by
      rw [show ⌊2 * (N : ℝ)⌋₊ = 2 * N by exact_mod_cast Nat.floor_natCast (2 * N)]
      have := mem_Ioc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, this.2⟩
    have hsum_bv := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ Chebyshev.maxPsiModErrorInterval_nonneg _ _).trans (hBV x hx2 (2 * N) hQ_bv)
    have h2C : 2 * C_bv ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by
      have h1 : Real.sqrt (2 * C_bv) ≤ Real.log N := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN_bv
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      exact h2.trans (pow_le_pow_left₀ hlogN_pos.le
        (Real.log_le_log hN_pos (by linarith)) 2)
    have hrhs_le : C_bv * x / (Real.log x) ^ (3 : ℝ) ≤
        (P.card : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ 3) := by
      have hLHS : C_bv * x / (Real.log x) ^ (3 : ℝ) =
          C_bv * (N : ℝ) ^ 4 / (4 * (Real.log (2 * (N : ℝ))) ^ 3) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hlog_x]
        dsimp [x]; ring
      have hRHS : (N : ℝ) ^ 4 / (8 * Real.log (2 * (N : ℝ))) ≤
          (P.card : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ 3) := by
        calc (N : ℝ) ^ 4 / (8 * Real.log (2 * (N : ℝ)))
            = ((N : ℝ) / (2 * Real.log (2 * (N : ℝ)))) * ((1 / 4 : ℝ) * (N : ℝ) ^ 3) := by ring
          _ ≤ (P.card : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hP_card (by positivity)
      rw [hLHS]
      refine (div_le_div_iff₀ (by positivity) (by positivity) |>.mpr ?_).trans hRHS
      calc C_bv * (N : ℝ) ^ 4 * (8 * Real.log (2 * (N : ℝ)))
          = 4 * (2 * C_bv) * (N : ℝ) ^ 4 * Real.log (2 * (N : ℝ)) := by ring
        _ ≤ 4 * (Real.log (2 * (N : ℝ))) ^ 2 * (N : ℝ) ^ 4 * Real.log (2 * (N : ℝ)) := by gcongr
        _ = (N : ℝ) ^ 4 * (4 * (Real.log (2 * (N : ℝ))) ^ 3) := by ring
    exact hsum_bv.trans hrhs_le
  have hex_q : ∃ q ∈ P, Chebyshev.maxPsiModErrorInterval x q ≤ (1 / 4 : ℝ) * (N : ℝ) ^ 3 := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty hP_ne fun q hq ↦ hall q hq
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨q, hqP, hq_err⟩ := hex_q
  have hq_mem := mem_Ioc.mp (mem_filter.mp hqP).1
  have hq_pr : q.Prime := (mem_filter.mp hqP).2
  have hqN : (N : ℝ) < q := by exact_mod_cast hq_mem.1
  have hq2N : q ≤ 2 * N := hq_mem.2
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_pr.two_le
  have hy_mem : (2 : ℝ) ≤ ((q ^ 4 : ℕ) : ℝ) ∧ ((q ^ 4 : ℕ) : ℝ) ≤ x := by
    have hq_2N : ((q ^ 4 : ℕ) : ℝ) ≤ x := by
      push_cast; dsimp [x]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq2N) 4
    have h2_q : (2 : ℝ) ≤ ((q ^ 4 : ℕ) : ℝ) := by
      push_cast; calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq_ge2 4
    exact ⟨h2_q, hq_2N⟩
  have hpsi_mod_lb : (3 / 4 : ℝ) * (q : ℝ) ^ 3 ≤
      Chebyshev.psiIntMod ((q ^ 4 : ℕ) : ℝ) q 1 := by
    have h1 := (abs_le.mp (Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval hy_mem.1
      hy_mem.2 hq_pr.one_lt.le isCoprime_one_left)).1
    have hmain_ge : (q : ℝ) ^ 3 ≤ ((q ^ 4 : ℕ) : ℝ) / (q.totient : ℝ) := by
      rw [Nat.totient_prime hq_pr, Nat.cast_pow, le_div_iff₀
        (by exact_mod_cast (by have := hq_pr.two_le; omega : 0 < q - 1))]
      have htot_le : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      calc (q : ℝ) ^ 3 * ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ 3 * q :=
            mul_le_mul_of_nonneg_left htot_le (by positivity)
        _ = (q : ℝ) ^ 4 := by ring
    have hNq3 : (1 / 4 : ℝ) * (N : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * (q : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqN.le 3) (by positivity)
    linarith
  have htheta_mod_lb : (1 / 2 : ℝ) * (q : ℝ) ^ 3 ≤
      Chebyshev.thetaIntMod ((q ^ 4 : ℕ) : ℝ) q 1 := by
    have hdiff := (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta ((q ^ 4 : ℕ) : ℝ) q 1).trans
      (Chebyshev.psi_sub_theta_le (by linarith [hy_mem.1]))
    have hsqrt_q4 : Real.sqrt ((q ^ 4 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
      rw [Nat.cast_pow, show (q : ℝ) ^ 4 = ((q : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hlog_q4 : Real.log ((q ^ 4 : ℕ) : ℝ) = 4 * Real.log q := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
    have hlog_q_le : 32 * Real.log q ≤ q := by
      have h1 : Real.log q ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hq2N)
      linarith
    have herr_q : 2 * Real.sqrt ((q ^ 4 : ℕ) : ℝ) * Real.log ((q ^ 4 : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * (q : ℝ) ^ 3 := by
      rw [hsqrt_q4, hlog_q4]
      calc 2 * (q : ℝ) ^ 2 * (4 * Real.log q) = (q : ℝ) ^ 2 * (8 * Real.log q) := by ring
        _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 / 4 : ℝ) * (q : ℝ) ^ 3 := by ring
    linarith
  have hθ_eq_sum : Chebyshev.thetaIntMod ((q ^ 4 : ℕ) : ℝ) q 1 =
      ∑ p ∈ (Finset.Ioc (0 : ℕ) (q ^ 4)).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 1 [MOD q]),
        Real.log p := by
    rw [Chebyshev.thetaIntMod_def, Nat.floor_natCast]
    refine Finset.sum_congr (by
      ext p; simp only [mem_filter, mem_Ioc, ← Int.natCast_one, Int.natCast_modEq_iff])
      fun _ _ ↦ rfl
  have hθ_ub : Chebyshev.thetaIntMod ((q ^ 4 : ℕ) : ℝ) q 1 ≤
      (((Finset.Ioc (0 : ℕ) (q ^ 4)).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) *
        (4 * Real.log q) := by
    rw [hθ_eq_sum]
    calc ∑ p ∈ (Finset.Ioc (0 : ℕ) (q ^ 4)).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 1 [MOD q]),
            Real.log p
        ≤ ∑ _p ∈ (Finset.Ioc (0 : ℕ) (q ^ 4)).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 1 [MOD q]),
            (4 * Real.log q) := Finset.sum_le_sum fun p hp ↦ by
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1
          have hp_le : (p : ℝ) ≤ ((q ^ 4 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2
          simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log hp_pos hp_le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨q, hMN.trans hq_mem.1.le, hq_pr, ?_⟩
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hdiv : (q : ℝ) ^ 3 / (8 * Real.log q) ≤
      (((Finset.Ioc 0 (q ^ 4)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h32 : (q : ℝ) ^ 3 / (32 * Real.log q) ≤ (q : ℝ) ^ 3 / (8 * Real.log q) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact h32.trans hdiv
