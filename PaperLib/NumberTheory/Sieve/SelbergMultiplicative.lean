module

public import PaperLib.NumberTheory.Sieve.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The Multiplicative Selberg $\Lambda^2$ Sieve and Prime-Density Denominator Lower Bounds

Three-fold divisor function $\tau_3$, the multiplicative Selberg $\Lambda^2$ upper-bound sieve on
`BoundingSieve`, and unconditional logarithmic lower bounds for the strict Selberg denominator
$V(z) = \sum_{d < z,\, d \mid P} h(d)$ under prime-density asymptotics of sieve dimensions
$\kappa = 1$ ($V(z) \gg \log z$) and $\kappa = 2$ ($V(z) \gg (\log z)^2$).

## Main declarations

- `Nat.tauThree`, `Nat.tauThree_eq_card_triples`, `Nat.card_divisors_lcm_le_tauThree`,
  `Nat.card_divisors_lcm_eq_tauThree`
- `BoundingSieve.selbergStrictSum`, `BoundingSieve.siftedSum_le_div_selbergStrictSum_add`,
  `Finset.siftedSum_le_div_sum_selberg_add`
- `Nat.HasSelbergPrimeDensity`, `BoundingSieve.sum_squarefree_prod_le_selbergStrictSum_mul_exp`,
  `Nat.HasSelbergPrimeDensity.exists_sum_abs_model_sub_le`
- `Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one`,
  `Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime`, `Real.log_le_sum_Ico_inv`,
  `Finset.sq_sum_squarefree_prod_inv_sub_one_le`
- `Nat.HasSelbergPrimeDensity.exists_pos_mul_log_le_sum_selberg`,
  `Nat.HasSelbergPrimeDensity.exists_pos_mul_log_sq_le_sum_selberg`

## References

* Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*, arXiv:2304.08674
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open scoped ArithmeticFunction.zeta

/-- Three-fold divisor function $\tau_3(d) := (\zeta^3)(d)$. -/
def tauThree (d : ℕ) : ℕ := ((ζ : ArithmeticFunction ℕ) ^ 3) d

/-- Definitional unfolding of `Nat.tauThree`. -/
lemma tauThree_def (d : ℕ) : tauThree d = ((ζ : ArithmeticFunction ℕ) ^ 3) d := rfl

/-- Multiplicativity of $\zeta^3$. -/
lemma isMultiplicative_zeta_pow_three :
    ArithmeticFunction.IsMultiplicative ((ζ : ArithmeticFunction ℕ) ^ 3) :=
  ArithmeticFunction.isMultiplicative_zeta.pow

/-- Evaluation of `Nat.tauThree` at $0$. -/
@[simp, grind =] lemma tauThree_zero : tauThree 0 = 0 := ArithmeticFunction.map_zero

/-- Evaluation of `Nat.tauThree` at $1$. -/
@[simp, grind =] lemma tauThree_one : tauThree 1 = 1 := isMultiplicative_zeta_pow_three.map_one

/-- Coprime multiplicativity of `Nat.tauThree`. -/
theorem tauThree_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    tauThree (m * n) = tauThree m * tauThree n :=
  isMultiplicative_zeta_pow_three.map_mul_of_coprime hcop

/-- Divisor-sum expansion $\tau_3(d) = \sum_{a \in \mathrm{divisors}(d)} |\mathrm{divisors}(a)|$. -/
theorem tauThree_eq_sum_divisors_card (d : ℕ) :
    tauThree d = ∑ a ∈ d.divisors, a.divisors.card := by
  rw [tauThree_def, pow_three, ArithmeticFunction.zeta_mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ArithmeticFunction.zeta_mul_apply]
  exact (Finset.sum_congr (g := fun _ ↦ 1) rfl fun x hx ↦ by
    simp [ArithmeticFunction.zeta_apply, (Nat.pos_of_mem_divisors hx).ne']).trans (by simp)

/-- At any prime $p$, $\tau_3(p) = 3$. -/
@[simp, grind =] theorem tauThree_prime {p : ℕ} (hp : p.Prime) : tauThree p = 3 := by
  rw [tauThree_eq_sum_divisors_card, hp.divisors, Finset.sum_pair hp.one_lt.ne,
    Nat.divisors_one, Finset.card_singleton, hp.divisors, Finset.card_pair hp.one_lt.ne]

/-- At any prime power $p^k$, $\tau_3(p^k) = (k + 1)(k + 2) / 2$. -/
theorem tauThree_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tauThree (p ^ k) = (k + 1) * (k + 2) / 2 := by
  rw [tauThree_eq_sum_divisors_card, Nat.divisors_prime_pow hp, Finset.sum_map,
    Finset.sum_congr rfl fun i _ ↦ (by simp [Nat.divisors_prime_pow hp] :
      (({ toFun := (p ^ ·), inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) i).divisors.card =
        i + 1)]
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), (i + 1) = (n + 1) * (n + 2) := fun n ↦ by
    induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith
  have := hsum k; omega

/-- Positivity $1 \le \tau_3(d)$ for $d > 0$. -/
theorem one_le_tauThree {d : ℕ} (hd : 0 < d) : 1 ≤ tauThree d := by
  rw [tauThree_eq_sum_divisors_card]
  exact (show 1 ≤ ((1 : ℕ).divisors).card by simp).trans (Finset.single_le_sum
    (f := fun a : ℕ ↦ a.divisors.card) (fun _ _ ↦ Nat.zero_le _) (Nat.one_mem_divisors.mpr hd.ne'))

/-- Squarefree evaluation $\tau_3(d) = 3^{\omega(d)}$. -/
theorem tauThree_eq_three_pow_of_squarefree {d : ℕ} (hd : Squarefree d) :
    tauThree d = 3 ^ d.primeFactors.card := by
  have hpr : ((ζ : ArithmeticFunction ℕ) ^ 3) d = ∏ p ∈ d.primeFactors, tauThree p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    rw [isMultiplicative_zeta_pow_three.map_prod_of_subset_primeFactors d d.primeFactors subset_rfl]
    rfl
  rw [tauThree_def, hpr, Finset.prod_congr rfl fun p hp ↦
    tauThree_prime (Nat.prime_of_mem_primeFactors hp), Finset.prod_const]

/-- Ordered divisor-triple representation of $\tau_3(d)$ for $d > 0$. -/
theorem tauThree_eq_card_triples {d : ℕ} (hd : 0 < d) :
    tauThree d = ((d.divisors ×ˢ d.divisors ×ˢ d.divisors).filter
      fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2 = d).card := by
  rw [tauThree_eq_sum_divisors_card, ← Nat.sum_div_divisors, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to fun t ht ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  have had := Nat.dvd_of_mem_divisors ha; have ha0 := (Nat.pos_of_mem_divisors ha).ne'
  have haq : a * (d / a) = d := Nat.mul_div_cancel' had
  have hq0 : d / a ≠ 0 := fun h0 ↦ hd.ne' (by rw [← haq, h0, mul_zero])
  refine Finset.card_bij (fun b _ ↦ (a, b, (d / a) / b)) (fun b hb ↦ ?_)
    (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1) fun t ht ↦ ?_
  · have hbq := Nat.dvd_of_mem_divisors hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hbq.trans (Nat.div_dvd_of_dvd had), hd.ne'⟩,
        Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hbq).trans (Nat.div_dvd_of_dvd had), hd.ne'⟩⟩⟩,
      by rw [mul_assoc, Nat.mul_div_cancel' hbq, haq]⟩, rfl⟩
  · rcases Finset.mem_filter.mp ht with ⟨ht1, hta⟩
    have hbc : t.2.1 * t.2.2 = d / a := mul_left_cancel₀ ha0
      (by rw [← mul_assoc, ← hta, (Finset.mem_filter.mp ht1).2, hta, haq])
    have hbq : t.2.1 ∣ d / a := ⟨t.2.2, hbc.symm⟩
    exact ⟨t.2.1, Nat.mem_divisors.mpr ⟨hbq, hq0⟩, Prod.ext hta.symm (Prod.ext rfl
      (mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hq0 hbq)
        (by dsimp only; rw [Nat.mul_div_cancel' hbq, hbc])))⟩

/-- LCM-pair multiplicity upper bound $\#\{(d_1, d_2) \mid d : \mathrm{lcm}(d_1, d_2) = d\} \le
\tau_3(d)$. -/
theorem card_divisors_lcm_le_tauThree (d : ℕ) :
    ((d.divisors ×ˢ d.divisors).filter fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d).card ≤ tauThree d := by
  rcases eq_or_ne d 0 with rfl | hd0; · simp
  rw [tauThree_eq_card_triples (Nat.pos_of_ne_zero hd0)]
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦ (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2, p.1.gcd p.2)
  refine Finset.card_le_card_of_injOn f (fun p hp ↦ ?_) fun p₁ _ p₂ _ heq ↦ ?_
  · rcases Finset.mem_filter.mp hp with ⟨hp_prod, hlcm⟩
    have hg1 := Nat.gcd_dvd_left p.1 p.2; have hg2 := Nat.gcd_dvd_right p.1 p.2
    have hg0 : p.1.gcd p.2 ≠ 0 :=
      Nat.gcd_ne_zero_left (Nat.pos_of_mem_divisors (Finset.mem_product.mp hp_prod).1).ne'
    have htr : (p.1 / p.1.gcd p.2) * (p.2 / p.1.gcd p.2) * p.1.gcd p.2 = d :=
      mul_right_cancel₀ hg0 (calc
        (p.1 / p.1.gcd p.2) * (p.2 / p.1.gcd p.2) * p.1.gcd p.2 * p.1.gcd p.2
          = ((p.1 / p.1.gcd p.2) * p.1.gcd p.2) * ((p.2 / p.1.gcd p.2) * p.1.gcd p.2) := by ring
        _ = d * p.1.gcd p.2 := by
          rw [Nat.div_mul_cancel hg1, Nat.div_mul_cancel hg2, ← Nat.gcd_mul_lcm p.1 p.2, hlcm,
            mul_comm])
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨_, by rw [← mul_assoc, htr]⟩, hd0⟩, Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨(p.1 / p.1.gcd p.2) * p.1.gcd p.2, by rw [← htr]; ring⟩, hd0⟩,
          Nat.mem_divisors.mpr ⟨⟨(p.1 / p.1.gcd p.2) * (p.2 / p.1.gcd p.2), by rw [← htr]; ring⟩,
            hd0⟩⟩⟩, htr⟩
  · rcases Prod.ext_iff.mp heq with ⟨h1, h23⟩; rcases Prod.ext_iff.mp h23 with ⟨h2, h3⟩
    dsimp [f] at h1 h2 h3
    exact Prod.ext (by rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left p₁.1 p₁.2), h1, h3,
        Nat.div_mul_cancel (Nat.gcd_dvd_left p₂.1 p₂.2)])
      (by rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right p₁.1 p₁.2), h2, h3,
        Nat.div_mul_cancel (Nat.gcd_dvd_right p₂.1 p₂.2)])

/-- Exact LCM-pair multiplicity for squarefree $d$. -/
theorem card_divisors_lcm_eq_tauThree {d : ℕ} (hd : Squarefree d) :
    ((d.divisors ×ˢ d.divisors).filter fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d).card = tauThree d := by
  refine le_antisymm (card_divisors_lcm_le_tauThree d) ?_
  rw [tauThree_eq_card_triples (Nat.pos_of_ne_zero hd.ne_zero)]
  have hgcd_tr : ∀ t : ℕ × ℕ × ℕ, t.1 * t.2.1 * t.2.2 = d → (t.1 * t.2.2).gcd (t.2.1 * t.2.2) =
      t.2.2 := fun t hpr ↦ by
    rw [Nat.gcd_mul_right,
      (Nat.squarefree_mul_iff.mp (hd.squarefree_of_dvd ⟨t.2.2, hpr.symm⟩)).1.gcd_eq_one, one_mul]
  refine Finset.card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ ↦ (t.1 * t.2.2, t.2.1 * t.2.2))
    (fun t ht ↦ ?_) fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
  · have hprod := (Finset.mem_filter.mp ht).2; have hg := hgcd_tr t hprod
    have hc0 : t.2.2 ≠ 0 := ne_zero_of_dvd_ne_zero hd.ne_zero ⟨t.1 * t.2.1, by rw [← hprod]; ring⟩
    have hlcm : (t.1 * t.2.2).lcm (t.2.1 * t.2.2) = d := mul_left_cancel₀ hc0 (calc
      t.2.2 * (t.1 * t.2.2).lcm (t.2.1 * t.2.2)
        = (t.1 * t.2.2).gcd (t.2.1 * t.2.2) * (t.1 * t.2.2).lcm (t.2.1 * t.2.2) := by rw [hg]
      _ = (t.1 * t.2.2) * (t.2.1 * t.2.2) := Nat.gcd_mul_lcm _ _
      _ = t.2.2 * d := by rw [← hprod]; ring)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨t.2.1, by rw [← hprod]; ring⟩, hd.ne_zero⟩,
        Nat.mem_divisors.mpr ⟨⟨t.1, by rw [← hprod]; ring⟩, hd.ne_zero⟩⟩, hlcm⟩
  · have hp₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩; dsimp only at h1 h2
    have hc : t₁.2.2 = t₂.2.2 := by rw [← hgcd_tr t₁ hp₁, h1, h2, hgcd_tr t₂ hp₂]
    have hc0 : t₂.2.2 ≠ 0 := ne_zero_of_dvd_ne_zero hd.ne_zero ⟨t₂.1 * t₂.2.1, by rw [← hp₂]; ring⟩
    exact Prod.ext (mul_right_cancel₀ hc0 (hc ▸ h1)) (Prod.ext (mul_right_cancel₀ hc0 (hc ▸ h2)) hc)

end Nat

namespace BoundingSieve

/-- Strict Selberg denominator $V(y) := \sum_{l \mid P,\, (l : \mathbb{R}) < y} h(l)$. -/
noncomputable def selbergStrictSum (s : BoundingSieve) (y : ℝ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < y, s.selbergTerms l

/-- Definitional unfolding of `BoundingSieve.selbergStrictSum`. -/
lemma selbergStrictSum_def (s : BoundingSieve) (y : ℝ) : s.selbergStrictSum y =
    ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < y, s.selbergTerms l := rfl

/-- For cutoffs $y \le 1$, `BoundingSieve.selbergStrictSum` vanishes. -/
@[simp, grind =] lemma selbergStrictSum_of_le_one (s : BoundingSieve) {y : ℝ} (hy : y ≤ 1) :
    s.selbergStrictSum y = 0 := by
  rw [selbergStrictSum_def, Finset.sum_eq_zero]; intro l hl
  linarith [show (1 : ℝ) ≤ l by exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1,
    (Finset.mem_filter.mp hl).2]

/-- At cutoff $y = 0$, `BoundingSieve.selbergStrictSum` vanishes. -/
lemma selbergStrictSum_zero (s : BoundingSieve) : s.selbergStrictSum 0 = 0 :=
  s.selbergStrictSum_of_le_one zero_le_one

/-- Lower bound $1 \le V(y)$ for $y > 1$. -/
theorem one_le_selbergStrictSum (s : BoundingSieve) {y : ℝ} (hy : 1 < y) :
    1 ≤ s.selbergStrictSum y := by
  rw [← s.selbergTerms_isMultiplicative.map_one, selbergStrictSum_def]
  exact Finset.single_le_sum
    (fun l hl ↦ (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
    (by simp [s.prodPrimes_ne_zero, hy])

/-- Identification $V(y) = S(\lceil y \rceil - 1)$ for $y > 0$. -/
theorem selbergStrictSum_eq_selbergSum_ceil_sub_one (s : BoundingSieve) {y : ℝ} (hy : 0 < y) :
    s.selbergStrictSum y = s.selbergSum (⌈y⌉₊ - 1) := by
  rw [selbergStrictSum_def, selbergSum_def]; have hceil : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by rw [← Nat.lt_ceil]; omega

/-- Multiplicative Selberg $\Lambda^2$ upper-bound sieve on `BoundingSieve` ($z > 1$). -/
theorem siftedSum_le_div_selbergStrictSum_add (s : BoundingSieve) {z : ℝ} (hz : 1 < z) :
    s.siftedSum ≤ s.totalMass / s.selbergStrictSum z +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2),
        (Nat.tauThree d : ℝ) * |s.rem d| := by
  have hceil2 : 2 ≤ ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  let m := ⌈z⌉₊ - 1
  have hlt_iff : ∀ k : ℕ, k ≤ m ↔ (k : ℝ) < z := fun k ↦ by rw [← Nat.lt_ceil]; omega
  have hbase := s.siftedSum_le_div_selbergSum_add (show 1 ≤ m by omega)
  rw [← s.selbergStrictSum_eq_selbergSum_ceil_sub_one (zero_lt_one.trans hz)] at hbase
  refine hbase.trans (add_le_add_right ?_ _)
  let D := s.prodPrimes.divisors.filter fun d : ℕ ↦ d ≤ m
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
    (t := s.prodPrimes.divisors.filter fun d : ℕ ↦ (d : ℝ) < z ^ 2) fun p hp ↦ ?_]
  · refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    rw [(Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]).trans (by simp :
      (∑ _ ∈ (D ×ˢ D).filter (fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d), |s.rem d|) =
        (((D ×ˢ D).filter fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d).card : ℝ) * |s.rem d|)]
    have hsub : (D ×ˢ D).filter (fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d) ⊆
        (d.divisors ×ˢ d.divisors).filter fun p : ℕ × ℕ ↦ p.1.lcm p.2 = d := fun p hp ↦ by
      have hlcm := (Finset.mem_filter.mp hp).2
      have hd0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨hlcm ▸ Nat.dvd_lcm_left p.1 p.2, hd0⟩, Nat.mem_divisors.mpr
        ⟨hlcm ▸ Nat.dvd_lcm_right p.1 p.2, hd0⟩⟩, hlcm⟩
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card hsub).trans (Nat.card_divisors_lcm_le_tauThree d))
      (abs_nonneg _)
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hd1, hm1'⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hd2, hm2'⟩
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1)
      (Nat.dvd_of_mem_divisors hd2), s.prodPrimes_ne_zero⟩, (Nat.cast_le.mpr (Nat.le_of_dvd
        (mul_pos (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2))
        (Nat.lcm_dvd_mul p.1 p.2))).trans_lt ?_⟩
    rw [Nat.cast_mul, sq]
    exact mul_lt_mul'' ((hlt_iff p.1).mp hm1') ((hlt_iff p.2).mp hm2')
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Build a `BoundingSieve` from prime-factor values `g` on a squarefree `P`. -/
private noncomputable def mkProdPrimeFactors (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {P : ℕ} (hP : Squarefree P) (X : ℝ) {g : ℕ → ℝ}
    (hg_pos : ∀ p, p.Prime → p ∣ P → 0 < g p) (hg_lt : ∀ p, p.Prime → p ∣ P → g p < 1) :
    BoundingSieve where
  support := A
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := a
  weights_nonneg := ha
  totalMass := X
  nu := ArithmeticFunction.prodPrimeFactors g
  nu_mult := by arith_mult
  nu_pos_of_prime p hp hpP := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]; exact hg_pos p hp hpP
  nu_lt_one_of_prime p hp hpP := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]; exact hg_lt p hp hpP

private lemma mkProdPrimeFactors_selbergTerms (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {P : ℕ} (hP : Squarefree P) (X : ℝ) {g : ℕ → ℝ}
    (hg_pos : ∀ p, p.Prime → p ∣ P → 0 < g p) (hg_lt : ∀ p, p.Prime → p ∣ P → g p < 1)
    {d : ℕ} (hdP : d ∣ P) :
    (mkProdPrimeFactors A ha hP X hg_pos hg_lt).selbergTerms d =
      ∏ p ∈ d.primeFactors, (g p / (1 - g p)) := by
  let s := mkProdPrimeFactors A ha hP X hg_pos hg_lt
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hdP
  have hnu_d : s.nu d = ∏ p ∈ d.primeFactors, g p := by
    dsimp [s, mkProdPrimeFactors]; rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
  have hinv : (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) = ∏ p ∈ d.primeFactors, (1 - g p)⁻¹ :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      dsimp [s, mkProdPrimeFactors]
      rw [ArithmeticFunction.prodPrimeFactors_apply hp_pr.ne_zero, hp_pr.primeFactors,
        Finset.prod_singleton]
  rw [BoundingSieve.selbergTerms_apply, hnu_d, hinv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ div_eq_mul_inv (g p) (1 - g p)

end BoundingSieve

namespace Finset

/-- Standalone multiplicative Selberg $\Lambda^2$ upper-bound sieve at level $D > 1$. -/
theorem siftedSum_le_div_sum_selberg_add (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    {P : ℕ} (hP : Squarefree P) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hPS : ∀ p ∈ S, ¬ p ∣ P) (X : ℝ) {g h r : ℕ → ℝ} (hg1 : g 1 = 1)
    (hg_mult : ∀ d₁ d₂ : ℕ, Squarefree d₁ → Squarefree d₂ → (∀ p ∈ S, ¬ p ∣ d₁) →
      (∀ p ∈ S, ¬ p ∣ d₂) → d₁.Coprime d₂ → g (d₁ * d₂) = g d₁ * g d₂)
    (hg_pos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < g p)
    (hg_lt : ∀ p : ℕ, p.Prime → p ∣ P → g p < 1)
    (hh : ∀ d : ℕ, d ∣ P → h d = ∏ p ∈ d.primeFactors, (g p / (1 - g p)))
    (hr : ∀ d : ℕ, d ∣ P → (∑ n ∈ A, if d ∣ n then a n else 0) = g d * X + r d)
    {D : ℝ} (hD : 1 < D) :
    (∑ n ∈ A, if P.Coprime n then a n else 0) ≤
      X * (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < Real.sqrt D), h d)⁻¹ +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), (Nat.tauThree d : ℝ) * |r d| := by
  let s := BoundingSieve.mkProdPrimeFactors A ha hP X hg_pos hg_lt
  have hg_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∉ S) → g (∏ p ∈ T, p) = ∏ p ∈ T, g p := by
    intro T hT; revert hT
    refine Finset.cons_induction (by simp [hg1]) (fun p T' hpT' ih hT' ↦ ?_) T
    have hp_prime := (hT' p (Finset.mem_cons_self p T')).1
    have hp_notS := (hT' p (Finset.mem_cons_self p T')).2
    have hT'' : ∀ q ∈ T', q.Prime ∧ q ∉ S := fun q hq ↦ hT' q (Finset.mem_cons.mpr (Or.inr hq))
    have hT_sq := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q₁ hq₁ q₂ hq₂ hne ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hT'' q₁ hq₁).1 (hT'' q₂ hq₂).1).mpr hne))
      fun q hq ↦ (hT'' q hq).1.squarefree
    have hp_noS : ∀ q ∈ S, ¬ q ∣ p := fun q hq hqp ↦
      ((Nat.dvd_prime hp_prime).mp hqp).elim (hS q hq).ne_one fun h ↦ hp_notS (h ▸ hq)
    have hT_noS : ∀ q ∈ S, ¬ q ∣ ∏ r ∈ T', r := fun q hq hqd ↦ by
      rcases ((hS q hq).prime.dvd_finsetProd_iff id).mp hqd with ⟨r, hrT, hqr⟩
      exact ((Nat.dvd_prime (hT'' r hrT).1).mp hqr).elim (hS q hq).ne_one
        fun h ↦ (hT'' q (h ▸ hrT)).2 hq
    have hcop : p.Coprime (∏ r ∈ T', r) := Nat.Coprime.prod_right fun r hr ↦
      hp_prime.coprime_iff_not_dvd.mpr fun hpr ↦
        hpT' (((Nat.dvd_prime (hT'' r hr).1).mp hpr).resolve_left hp_prime.ne_one ▸ hr)
    rw [Finset.prod_cons, Finset.prod_cons,
      hg_mult p _ hp_prime.squarefree hT_sq hp_noS hT_noS hcop, ih hT'']
  have hr_eq : ∀ d : ℕ, d ∣ P → s.rem d = r d := fun d hdP ↦ by
    have hd_sq := hP.squarefree_of_dvd hdP
    have hg_nu : g d = s.nu d := by
      dsimp [s, BoundingSieve.mkProdPrimeFactors]
      rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero,
        ← hg_prod d.primeFactors fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
          fun hpS ↦ hPS p hpS ((Nat.dvd_of_mem_primeFactors hp).trans hdP)⟩,
        Nat.prod_primeFactors_of_squarefree hd_sq]
    rw [BoundingSieve.rem, BoundingSieve.multSum]; dsimp [s, BoundingSieve.mkProdPrimeFactors]
    rw [hr d hdP, hg_nu]; dsimp [s, BoundingSieve.mkProdPrimeFactors]; ring
  have hmain := s.siftedSum_le_div_selbergStrictSum_add
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hD)
  have hV : s.selbergStrictSum (Real.sqrt D) =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < Real.sqrt D), h d :=
    Finset.sum_congr rfl fun d hd ↦ by
      have hdP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [hh d hdP]; exact BoundingSieve.mkProdPrimeFactors_selbergTerms A ha hP X hg_pos hg_lt hdP
  rw [Real.sq_sqrt (zero_le_one.trans hD.le), div_eq_mul_inv, hV] at hmain
  exact hmain.trans_eq (congrArg _ (Finset.sum_congr rfl fun d hd ↦ by
    rw [hr_eq d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]))

end Finset

namespace Nat

/-- Prime-density asymptotic condition of sieve dimension $\kappa \in \mathbb{R}$, error $C \ge 0$,
and exponent $\theta > 1$ outside $S$. -/
def HasSelbergPrimeDensity (S : Finset ℕ) (g : ℕ → ℝ) (κ C θ : ℝ) : Prop :=
  0 ≤ C ∧ 1 < θ ∧ ∀ p : ℕ, p.Prime → p ∉ S →
    0 < g p ∧ g p < 1 ∧ |g p - κ / (p : ℝ)| ≤ C / (p : ℝ) ^ θ

/-- Logical characterization of `Nat.HasSelbergPrimeDensity`. -/
@[simp, grind =] lemma hasSelbergPrimeDensity_iff {S : Finset ℕ} {g : ℕ → ℝ} {κ C θ : ℝ} :
    HasSelbergPrimeDensity S g κ C θ ↔ 0 ≤ C ∧ 1 < θ ∧ ∀ p : ℕ, p.Prime → p ∉ S →
      0 < g p ∧ g p < 1 ∧ |g p - κ / (p : ℝ)| ≤ C / (p : ℝ) ^ θ := Iff.rfl

/-- Concrete $\kappa = 1$ witness: $g(n) = 1 / n$ outside $\{2\}$. -/
lemma hasSelbergPrimeDensity_inv_nat :
    HasSelbergPrimeDensity {2} (fun n : ℕ ↦ 1 / (n : ℝ)) 1 0 2 :=
  ⟨le_rfl, one_lt_two, fun p hp _ ↦ ⟨_root_.div_pos one_pos (by exact_mod_cast hp.pos),
    (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt), by simp⟩⟩

/-- Concrete $\kappa = 2$ witness: $g(n) = 2 / n$ outside $\{2\}$. -/
lemma hasSelbergPrimeDensity_two_div_nat :
    HasSelbergPrimeDensity {2} (fun n : ℕ ↦ 2 / (n : ℝ)) 2 0 2 := by
  refine ⟨le_rfl, one_lt_two, fun p hp hp2 ↦ ?_⟩
  have := Finset.notMem_singleton.mp hp2; have := hp.two_le
  exact ⟨_root_.div_pos two_pos (by exact_mod_cast hp.pos),
    (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast (by omega)), by simp⟩

/-- Satisfiability witness for `Nat.HasSelbergPrimeDensity`. -/
lemma exists_hasSelbergPrimeDensity : ∃ g : ℕ → ℝ, HasSelbergPrimeDensity {2} g 1 0 2 :=
  ⟨fun n ↦ 1 / (n : ℝ), hasSelbergPrimeDensity_inv_nat⟩

/-- Negative witness: $0$ never satisfies `Nat.HasSelbergPrimeDensity`. -/
lemma not_hasSelbergPrimeDensity_zero (S : Finset ℕ) (κ C θ : ℝ) :
    ¬ HasSelbergPrimeDensity S (fun _ ↦ 0) κ C θ := fun h ↦ by
  rcases Nat.exists_infinite_primes (S.sup id + 2) with ⟨p, hp_ge, hp_prime⟩
  exact lt_irrefl 0 (h.2.2 p hp_prime fun hm ↦ by
    have : p ≤ S.sup id := Finset.le_sup (f := id) hm; omega).1

/-- Non-tautology witness for `Nat.HasSelbergPrimeDensity`. -/
lemma exists_not_hasSelbergPrimeDensity (S : Finset ℕ) (κ C θ : ℝ) :
    ∃ g : ℕ → ℝ, ¬ HasSelbergPrimeDensity S g κ C θ :=
  ⟨fun _ ↦ 0, not_hasSelbergPrimeDensity_zero S κ C θ⟩

/-- Summable-tail bound $|\kappa / p - g(p) / (1 - g(p))| \le C_1 / p^{\min(\theta, 2)}$. -/
lemma HasSelbergPrimeDensity.exists_abs_div_sub_selbergFactor_le
    {S : Finset ℕ} {g : ℕ → ℝ} {κ C θ : ℝ} (hg : HasSelbergPrimeDensity S g κ C θ)
    (hκ : 0 ≤ κ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ p : ℕ, p.Prime → p ∉ S →
      |κ / (p : ℝ) - g p / (1 - g p)| ≤ C₁ / (p : ℝ) ^ min θ 2 := by
  rcases hg with ⟨hC, hθ, hgp⟩
  let N : ℕ := max 2 ⌈2 * (κ + C)⌉₊
  let B : Finset ℕ := (Finset.range (N + 1)).filter fun p : ℕ ↦ p.Prime ∧ p ∉ S
  let M : ℝ := ∑ p ∈ B, |κ / (p : ℝ) - g p / (1 - g p)| * (p : ℝ) ^ min θ 2
  refine ⟨2 * (C + (κ + C) ^ 2) + M, add_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)), fun p hp hpS ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hrpow_pos : 0 < (p : ℝ) ^ min θ 2 := Real.rpow_pos_of_pos hp_pos _
  by_cases hpN : p ≤ N
  · rw [le_div_iff₀ hrpow_pos]
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpS⟩
    have hle_M := Finset.single_le_sum (f := fun q : ℕ ↦ |κ / q - g q / (1 - g q)| *
      (q : ℝ) ^ min θ 2) (fun q _ ↦ mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg q) _)) hpB
    linarith [show 0 ≤ 2 * (C + (κ + C) ^ 2) by positivity]
  · push Not at hpN; rcases hgp p hp hpS with ⟨hpos, _, habs⟩
    have h2kC : 2 * (κ + C) < (p : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (le_max_right 2 _).trans_lt hpN)
    have hrpow_ge_p : (p : ℝ) ≤ (p : ℝ) ^ θ := by
      have hr1 : (1 : ℝ) ≤ (p : ℝ) ^ (θ - 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : (0 : ℝ) ≤ θ - 1)
      have hsp : (p : ℝ) ^ θ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (θ - 1) := by
        rw [← Real.rpow_add hp_pos]; ring_nf
      rw [hsp, Real.rpow_one]; nlinarith
    have hg_le : g p ≤ (κ + C) / p := by
      linarith [(abs_le.mp habs).2, div_le_div_of_nonneg_left hC hp_pos hrpow_ge_p,
        show κ / (p : ℝ) + C / p = (κ + C) / p by ring]
    have hg_half : g p ≤ 1 / 2 :=
      (le_div_iff₀ two_pos).mpr (by nlinarith [(le_div_iff₀ hp_pos).mp hg_le])
    have hone_sub_pos : 0 < 1 - g p := by linarith
    have habs_num : |(κ / (p : ℝ) - g p) - κ / p * g p| ≤
        C / (p : ℝ) ^ θ + (κ + C) ^ 2 / (p : ℝ) ^ (2 : ℝ) := by
      have hnn : 0 ≤ (κ / (p : ℝ)) * g p := mul_nonneg (div_nonneg hκ hp_pos.le) hpos.le
      have htri : |(κ / (p : ℝ) - g p) - κ / p * g p| ≤ |g p - κ / p| + (κ / p) * g p :=
        (abs_sub _ _).trans_eq (by rw [abs_sub_comm, abs_of_nonneg hnn])
      have hm := mul_le_mul (div_le_div_of_nonneg_right (by linarith) hp_pos.le :
        κ / (p : ℝ) ≤ (κ + C) / p) hg_le hpos.le (div_nonneg (by linarith) hp_pos.le)
      linarith [show ((κ + C) / (p : ℝ)) * ((κ + C) / p) = (κ + C) ^ 2 / (p : ℝ) ^ (2 : ℝ) by
        rw [Real.rpow_two]; ring]
    have h1_le := div_le_div_of_nonneg_left hC hrpow_pos
      (Real.rpow_le_rpow_of_exponent_le hp1 (min_le_left _ _))
    have h2_le := div_le_div_of_nonneg_left (sq_nonneg (κ + C)) hrpow_pos
      (Real.rpow_le_rpow_of_exponent_le hp1 (min_le_right _ _))
    rw [show κ / (p : ℝ) - g p / (1 - g p) = ((κ / p - g p) - κ / p * g p) / (1 - g p) by
      field_simp [hp_pos.ne', hone_sub_pos.ne']; ring, abs_div, abs_of_pos hone_sub_pos]
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun q _ ↦
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    exact (div_le_div₀ (by positivity) (by linarith : |(κ / (p : ℝ) - g p) - κ / p * g p| ≤
      C / (p : ℝ) ^ min θ 2 + (κ + C) ^ 2 / (p : ℝ) ^ min θ 2) (by norm_num) (by linarith)).trans
      ((by ring : (C / (p : ℝ) ^ min θ 2 + (κ + C) ^ 2 / (p : ℝ) ^ min θ 2) / (1 / 2) =
        2 * (C + (κ + C) ^ 2) / (p : ℝ) ^ min θ 2).le.trans
        (div_le_div_of_nonneg_right (by linarith) hrpow_pos.le))

/-- Uniform upper bound on $\sum_{p < z,\, p \notin S} |f_0(p) - h(p)|$ when $\kappa \ge 0$. -/
theorem HasSelbergPrimeDensity.exists_sum_abs_model_sub_le
    {S : Finset ℕ} {g f₀ : ℕ → ℝ} {κ C θ A : ℝ}
    (hg : HasSelbergPrimeDensity S g κ C θ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hf₀ : ∀ p : ℕ, p.Prime → p ∉ S → |f₀ p - κ / (p : ℝ)| ≤ A / (p : ℝ) ^ (2 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℕ → ℝ) (z : ℝ),
      (∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → h p = g p / (1 - g p)) →
      (∑ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ p ∉ S), |f₀ p - h p|) ≤ B := by
  rcases hg.exists_abs_div_sub_selbergFactor_le hκ with ⟨C₁, hC₁, hdiff⟩
  let α : ℝ := min θ 2
  have hsum : Summable fun n : ℕ ↦ (A + C₁) * ((n : ℝ) ^ α)⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (lt_min hg.2.1 one_lt_two)).mul_left (A + C₁)
  refine ⟨∑' n : ℕ, (A + C₁) * ((n : ℝ) ^ α)⁻¹, tsum_nonneg fun n ↦ mul_nonneg (by linarith)
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) α)), fun h z hhz ↦
    (Finset.sum_le_sum fun p hp ↦ ?_).trans (hsum.sum_le_tsum _ fun n _ ↦ mul_nonneg (by linarith)
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) α)))⟩
  rcases Finset.mem_filter.mp hp with ⟨hp_lt, hp_pr, hpS⟩
  have hrpow_pos : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hp_pr.pos) α
  have hA_le := div_le_div_of_nonneg_left hA hrpow_pos
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_pr.one_le) (min_le_right θ 2))
  rw [hhz p hp_pr (Nat.lt_ceil.mp (Finset.mem_range.mp hp_lt)) hpS]
  have htri : |f₀ p - g p / (1 - g p)| ≤ |f₀ p - κ / p| + |κ / p - g p / (1 - g p)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (f₀ p - κ / p) (κ / p - g p / (1 - g p))
  exact (htri.trans (by linarith [hf₀ p hp_pr hpS, hdiff p hp_pr hpS] :
    _ ≤ A / (p : ℝ) ^ α + C₁ / (p : ℝ) ^ α)).trans_eq (by rw [← add_div, div_eq_mul_inv])

end Nat

namespace BoundingSieve

/-- Squarefree Dirichlet convolution comparison bounding $\sum_{1 \le d < z} \prod_{p \mid d}
f_0(p)$ above by $V(z)\,\exp(\sum_{p < z,\, p \notin S} |f_0(p) - h(p)|)$. -/
theorem sum_squarefree_prod_le_selbergStrictSum_mul_exp (s : BoundingSieve) {S : Finset ℕ}
    {f₀ : ℕ → ℝ} (hf₀ : ∀ p : ℕ, p.Prime → p ∉ S → 0 ≤ f₀ p) {z : ℝ}
    (hPz : ∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → p ∣ s.prodPrimes) :
    (∑ d ∈ (Finset.Ico 1 ⌈z⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
      ∏ p ∈ d.primeFactors, f₀ p) ≤
      s.selbergStrictSum z * Real.exp (∑ p ∈ (Finset.range ⌈z⌉₊).filter
        (fun p : ℕ ↦ p.Prime ∧ p ∉ S), |f₀ p - s.selbergTerms p|) := by
  let Q := (Finset.range ⌈z⌉₊).filter fun p : ℕ ↦ p.Prime ∧ p ∉ S
  let D := (Finset.Ico 1 ⌈z⌉₊).filter fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d
  let Vset := s.prodPrimes.divisors.filter fun a : ℕ ↦ (a : ℝ) < z
  let u : ℕ → ℝ := fun p ↦ |f₀ p - s.selbergTerms p|
  have hQ_pr : ∀ p ∈ Q, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  refine (Finset.sum_le_sum (g := fun d ↦ ∑ a ∈ d.divisors,
      s.selbergTerms a * ∏ p ∈ (d / a).primeFactors, u p) fun d hd ↦ ?_).trans ?_
  · rcases Finset.mem_filter.mp hd with ⟨_, hd_sq, hd_noS⟩
    refine (Finset.prod_le_prod₀ (g := fun p ↦ s.selbergTerms p + u p)
      (fun p hp ↦ hf₀ p (Nat.prime_of_mem_primeFactors hp)
        fun hm ↦ hd_noS p hm (Nat.dvd_of_mem_primeFactors hp))
      fun p _ ↦ by dsimp [u]; linarith [le_abs_self (f₀ p - s.selbergTerms p)]).trans_eq ?_
    rw [Finset.prod_add]
    refine Finset.sum_bij (fun T _ ↦ ∏ p ∈ T, p)
      (fun T hT ↦ Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
        (Finset.mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd d), hd_sq.ne_zero⟩)
      (fun T₁ hT₁ T₂ hT₂ heq ↦ by
        rw [← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors
          (Finset.mem_powerset.mp hT₁ hp), heq, Nat.primeFactors_prod fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp)])
      (fun a ha ↦ ⟨a.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors ha) hd_sq.ne_zero), Nat.prod_primeFactors_of_squarefree
          (hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))⟩) fun T hT ↦ ?_
    have hsub := Finset.mem_powerset.mp hT
    have hmul_T : (∏ p ∈ T, p) * (∏ p ∈ d.primeFactors \ T, p) = d := by
      rw [mul_comm, Finset.prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree hd_sq]
    have hdiv_T : d / (∏ p ∈ T, p) = ∏ p ∈ d.primeFactors \ T, p :=
      mul_left_cancel₀ (fun h0 : (∏ p ∈ T, p) = 0 ↦ hd_sq.ne_zero (by rw [← hmul_T, h0, zero_mul]))
        (by rw [Nat.mul_div_cancel' ⟨_, hmul_T.symm⟩, hmul_T])
    rw [s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors d T hsub, hdiv_T,
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)]
  rw [Finset.sum_sigma']
  let Pairs := Vset ×ˢ Q.powerset
  let φ : ℕ × Finset ℕ → Σ _ : ℕ, ℕ := fun x ↦ ⟨x.1 * ∏ p ∈ x.2, p, x.1⟩
  have hsub_pairs : D.sigma (fun d ↦ d.divisors) ⊆ Pairs.image φ := by
    rintro ⟨d, a⟩ hda; rcases Finset.mem_sigma.mp hda with ⟨hd, ha⟩
    dsimp only at hd ha
    rcases Finset.mem_filter.mp hd with ⟨hdIco, hd_sq, hd_noS⟩
    have had : a ∣ d := Nat.dvd_of_mem_divisors ha; have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hdIco).1
    have hd_lt : (d : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp hdIco).2
    have hab : a * (d / a) = d := Nat.mul_div_cancel' had
    have haP : a ∣ s.prodPrimes := by
      rw [← Nat.prod_primeFactors_of_squarefree (hd_sq.squarefree_of_dvd had)]
      refine (Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_).trans
        (Nat.prod_primeFactors_dvd s.prodPrimes)
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpd := (Nat.dvd_of_mem_primeFactors hp).trans had
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hPz p hp_pr ((Nat.cast_le.mpr
        (Nat.le_of_dvd hd1 hpd)).trans_lt hd_lt) fun hm ↦ hd_noS p hm hpd, s.prodPrimes_ne_zero⟩
    refine Finset.mem_image.mpr ⟨(a, (d / a).primeFactors), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨haP, s.prodPrimes_ne_zero⟩,
        (Nat.cast_le.mpr (Nat.le_of_dvd hd1 had)).trans_lt hd_lt⟩, Finset.mem_powerset.mpr
        fun p hp ↦ ?_⟩, ?_⟩
    · have hpd : p ∣ d := (Nat.dvd_of_mem_primeFactors hp).trans ⟨a, by rw [mul_comm, hab]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr ((Nat.cast_le.mpr
        (Nat.le_of_dvd hd1 hpd)).trans_lt hd_lt)), Nat.prime_of_mem_primeFactors hp,
        fun hm ↦ hd_noS p hm hpd⟩
    · dsimp [φ]; rw [Nat.prod_primeFactors_of_squarefree
        (hd_sq.squarefree_of_dvd ⟨a, by rw [mul_comm, hab]⟩), hab]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_pairs fun y hy _ ↦ ?_).trans ?_
  · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact mul_nonneg (s.selbergTerms_pos (Nat.dvd_of_mem_divisors
      (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1)).le
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hinj_φ : Set.InjOn φ ↑Pairs := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₁) with ⟨haV₁, hTQ₁⟩
    have ha0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp haV₁).1
    have hfst : x₁.1 * ∏ p ∈ x₁.2, p = x₂.1 * ∏ p ∈ x₂.2, p := congrArg Sigma.fst heq
    have hsnd : x₁.1 = x₂.1 := congrArg Sigma.snd heq
    have hprod_eq : ∏ p ∈ x₁.2, p = ∏ p ∈ x₂.2, p := mul_left_cancel₀ ha0.ne' (hsnd ▸ hfst)
    exact Prod.ext hsnd (by rw [← Nat.primeFactors_prod fun p hp ↦
      hQ_pr p (Finset.mem_powerset.mp hTQ₁ hp), hprod_eq,
      Nat.primeFactors_prod fun p hp ↦
        hQ_pr p (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx₂)).2 hp)])
  have hpair_eq : ∀ x ∈ Pairs,
      s.selbergTerms (φ x).2 * (∏ p ∈ ((φ x).1 / (φ x).2).primeFactors, u p) =
      s.selbergTerms x.1 * ∏ p ∈ x.2, u p := fun x hx ↦ by
    rcases Finset.mem_product.mp hx with ⟨haV, hTQ⟩
    dsimp [φ]; rw [Nat.mul_div_right _ (Nat.pos_of_mem_divisors (Finset.mem_filter.mp haV).1),
      Nat.primeFactors_prod fun p hp ↦ hQ_pr p (Finset.mem_powerset.mp hTQ hp)]
  rw [Finset.sum_image hinj_φ, Finset.sum_congr rfl hpair_eq,
    Finset.sum_product' Vset Q.powerset fun a T ↦ s.selbergTerms a * ∏ p ∈ T, u p]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.prod_one_add]
  exact mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ ↦ by dsimp [u]; positivity)
    fun p _ ↦ by linarith [Real.add_one_le_exp (u p)]).trans_eq (Real.exp_sum Q u).symm)
    (Finset.sum_nonneg fun a ha ↦
      (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)).le)

end BoundingSieve

namespace Real

/-- Logarithmic lower bound $\log z \le \sum_{1 \le m < z} \frac{1}{m}$ for $z \ge 1$. -/
theorem log_le_sum_Ico_inv {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Finset.Ico 1 ⌈z⌉₊, (1 / (m : ℝ)) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hceil1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz0).ne'
  rw [show Finset.Ico 1 ⌈z⌉₊ = Finset.Icc 1 (⌈z⌉₊ - 1) by ext m; simp; omega,
    show (∑ m ∈ Finset.Icc 1 (⌈z⌉₊ - 1), (1 / (m : ℝ))) = (harmonic (⌈z⌉₊ - 1) : ℝ) by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]]
  exact (show Real.log z ≤ Real.log ((⌈z⌉₊ - 1 + 1 : ℕ) : ℝ) by
    rw [Nat.sub_add_cancel hceil1]; exact Real.log_le_log hz0 (Nat.le_ceil z)).trans
    (log_add_one_le_harmonic (⌈z⌉₊ - 1))

end Real

namespace Finset

/-- Geometric-series radical bound on $\sum_{1 \le n < z,\, \forall p \in S,\, p \nmid n} 1/n$. -/
theorem sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one (S : Finset ℕ) (z : ℝ) :
    (∑ n ∈ (Finset.Ico 1 ⌈z⌉₊).filter (fun n : ℕ ↦ ∀ p ∈ S, ¬ p ∣ n), (1 / (n : ℝ))) ≤
      ∑ d ∈ (Finset.Ico 1 ⌈z⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
        ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
  let Nset := (Finset.Ico 1 ⌈z⌉₊).filter fun n : ℕ ↦ ∀ p ∈ S, ¬ p ∣ n
  let rad : ℕ → ℕ := fun n ↦ ∏ p ∈ n.primeFactors, p
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.Ico 1 ⌈z⌉₊).filter
    fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d) fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIco, hnS⟩
      rcases Finset.mem_Ico.mp hnIco with ⟨hn1, hnz⟩
      have hsq : Squarefree (rad n) := Finset.squarefree_prod_of_pairwise_isCoprime
        (fun q₁ hq₁ q₂ hq₂ hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
          (Nat.prime_of_mem_primeFactors hq₁) (Nat.prime_of_mem_primeFactors hq₂)).mpr hne))
        fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).squarefree
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hsq.ne_zero,
        (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)).trans_lt hnz⟩, hsq,
        fun p hpS hprad ↦ hnS p hpS (hprad.trans (Nat.prod_primeFactors_dvd n))⟩]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  let ψ : (∀ p ∈ d.primeFactors, ℕ) → ℕ :=
      fun f ↦ ∏ p ∈ d.primeFactors.attach, p.val ^ f p.val p.property
  have hsub : Nset.filter (fun n ↦ rad n = d) ⊆
      (d.primeFactors.pi fun _ ↦ Finset.Icc 1 ⌈z⌉₊).image ψ := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnN, hrad_eq⟩
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hnN).1 with ⟨hn1, hnz⟩
    have hpf : n.primeFactors = d.primeFactors := by
      rw [← hrad_eq]
      exact (Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors hp).symm
    refine Finset.mem_image.mpr ⟨fun p _ ↦ n.factorization p, Finset.mem_pi.mpr fun p hp ↦ ?_, ?_⟩
    · have hp_n := hpf ▸ hp
      have hexp1 := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_n)
        (by omega) (Nat.dvd_of_mem_primeFactors hp_n)
      have hlt2 := Nat.lt_two_pow_self (n := n.factorization p)
      have hp2 := (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp_n).two_le _).trans
        (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p))
      exact Finset.mem_Icc.mpr ⟨hexp1, by omega⟩
    · dsimp [ψ]; rw [Finset.prod_attach d.primeFactors fun p ↦ p ^ n.factorization p, ← hpf]
      exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans ?_)
  rw [show (∑ f ∈ d.primeFactors.pi fun _ ↦ Finset.Icc 1 ⌈z⌉₊, 1 / (ψ f : ℝ)) =
      ∏ p ∈ d.primeFactors, ∑ e ∈ Finset.Icc 1 ⌈z⌉₊, (1 / ((p : ℝ) ^ e)) by
    rw [Finset.prod_sum]; exact Finset.sum_congr rfl fun f _ ↦ by
      dsimp [ψ]; rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun x _ ↦ by rw [Nat.cast_pow, one_div]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have htel : ∀ k : ℕ, ((p : ℝ) - 1) * (∑ e ∈ Finset.Icc 1 k, (1 / ((p : ℝ) ^ e))) =
      1 - 1 / ((p : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext; simp; omega,
        Finset.sum_insert (by simp), mul_add, ih, pow_succ]
      field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
  exact (le_div_iff₀ (by linarith)).mpr
    (by rw [mul_comm, htel ⌈z⌉₊]; linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ ⌈z⌉₊) by positivity])

/-- Prime-sifted harmonic lower bound $(\prod_{p \in S}(1-1/p)) \sum_{m < z} 1/m \le \sum_{(n,S)=1}
1/n$. -/
theorem prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (z : ℝ) :
    (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (∑ m ∈ Finset.Ico 1 ⌈z⌉₊, (1 / (m : ℝ))) ≤
      ∑ n ∈ (Finset.Ico 1 ⌈z⌉₊).filter (fun n : ℕ ↦ ∀ p ∈ S, ¬ p ∣ n), (1 / (n : ℝ)) := by
  revert hS; refine Finset.cons_induction (by simp) (fun q T hqT ih hST ↦ ?_) S
  have hq := hST q (Finset.mem_cons_self q T)
  have h1q_pos : (0 : ℝ) < 1 - 1 / q := by
    linarith [one_div_le_one_div_of_le two_pos (by exact_mod_cast hq.two_le : (2 : ℝ) ≤ q)]
  rw [Finset.prod_cons, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (ih fun p hp ↦ hST p (Finset.mem_cons.mpr (Or.inr hp)))
    h1q_pos.le).trans ?_
  let A := (Finset.Ico 1 ⌈z⌉₊).filter fun n : ℕ ↦ ∀ p ∈ T, ¬ p ∣ n
  have hpart := (Finset.sum_filter_add_sum_filter_not A (q ∣ ·) fun n : ℕ ↦ 1 / (n : ℝ)).symm
  have hdvd_le :
      (∑ n ∈ A.filter (q ∣ ·), (1 / (n : ℝ))) ≤ (1 / (q : ℝ)) * ∑ n ∈ A, (1 / (n : ℝ)) := by
    have hinj : Set.InjOn (· / q) ↑(A.filter (q ∣ ·)) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
      dsimp at heq; rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2, heq,
        Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2]
    have hval : ∀ m ∈ A.filter (q ∣ ·), (1 / (m : ℝ)) = (1 / (q : ℝ)) * (1 / ((m / q : ℕ) : ℝ)) :=
      fun m hm ↦ by
        have hmq : (m : ℝ) = q * ((m / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2).symm
        rw [hmq, one_div_mul_one_div_rev, mul_comm]
    rw [Finset.sum_congr rfl hval, ← Finset.mul_sum,
      ← Finset.sum_image (f := fun k : ℕ ↦ 1 / (k : ℝ)) hinj]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      fun _ _ _ ↦ by positivity) (by positivity)
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hmA, hqm⟩
    rcases Finset.mem_filter.mp hmA with ⟨hmIco, hmT⟩
    rcases Finset.mem_Ico.mp hmIco with ⟨hm1, hmz⟩
    have hmq_eq := Nat.mul_div_cancel' hqm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, mul_zero] at hmq_eq; omega, (Nat.div_le_self m q).trans_lt hmz⟩,
      fun p hpT hpk ↦ hmT p hpT (hpk.trans ⟨q, by rw [mul_comm, hmq_eq]⟩)⟩
  rw [show (Finset.Ico 1 ⌈z⌉₊).filter (fun n : ℕ ↦ ∀ p ∈ Finset.cons q T hqT, ¬ p ∣ n) =
    A.filter (¬ q ∣ ·) by ext n; simp only [A, Finset.mem_filter, Finset.forall_mem_cons]; tauto]
  linarith

private lemma sum_divisors_card_div_mul_prod_inv_sub_one {m : ℕ} (hm_sq : Squarefree m) :
    (∑ g ∈ m.divisors, ((m / g).divisors.card : ℝ) * (∏ p ∈ g.primeFactors, (1 / ((p : ℝ) - 1)))) =
      ∏ p ∈ m.primeFactors, (1 / ((p : ℝ) - 1) + 2) := by
  rw [Finset.prod_add]
  refine (Finset.sum_bij (fun T _ ↦ ∏ p ∈ T, p)
    (fun T hT ↦ Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
      (Finset.mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd m), hm_sq.ne_zero⟩)
    (fun T₁ hT₁ T₂ hT₂ heq ↦ by
      rw [← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors
        (Finset.mem_powerset.mp hT₁ hp), heq, Nat.primeFactors_prod fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp)])
    (fun g hg ↦ ⟨g.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors hg) hm_sq.ne_zero), Nat.prod_primeFactors_of_squarefree
        (hm_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hg))⟩) fun T hT ↦ ?_).symm
  have hsubT := Finset.mem_powerset.mp hT
  have hmul_T : (∏ p ∈ T, p) * (∏ p ∈ m.primeFactors \ T, p) = m := by
    rw [mul_comm, Finset.prod_sdiff hsubT, Nat.prod_primeFactors_of_squarefree hm_sq]
  have hdiv_T : m / (∏ p ∈ T, p) = ∏ p ∈ m.primeFactors \ T, p :=
    mul_left_cancel₀ (fun h0 : (∏ p ∈ T, p) = 0 ↦ hm_sq.ne_zero (by rw [← hmul_T, h0, zero_mul]))
      (by rw [Nat.mul_div_cancel' ⟨_, hmul_T.symm⟩, hmul_T])
  have hsq_rem := hm_sq.squarefree_of_dvd ⟨∏ p ∈ T, p, by rw [mul_comm, hmul_T]⟩
  have hcard : (∏ p ∈ m.primeFactors \ T, p).divisors.card = 2 ^ (m.primeFactors \ T).card := by
    rw [Nat.card_divisors hsq_rem.ne_zero, Nat.primeFactors_prod fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp), Finset.prod_congr rfl fun p hp ↦ ?_,
      Finset.prod_const]
    have h1 := (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).factorization_pos_of_dvd
      hsq_rem.ne_zero (Finset.dvd_prod_of_mem id hp)
    have := hsq_rem.natFactorization_le_one p; omega
  rw [hdiv_T, hcard, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const,
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hsubT hp), mul_comm]

private lemma sum_lcm_eq_prod_two_mul_sub_one_div_sq {m : ℕ} (hm_sq : Squarefree m) :
    (∑ q ∈ (m.divisors ×ˢ m.divisors).filter (fun q : ℕ × ℕ ↦ q.1.lcm q.2 = m),
      (∏ p ∈ q.1.primeFactors, (1 / ((p : ℝ) - 1))) *
        (∏ p ∈ q.2.primeFactors, (1 / ((p : ℝ) - 1)))) =
      ∏ p ∈ m.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
  let f₁ : ℕ → ℝ := fun d ↦ ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))
  have hf₁_mult : ∀ {a b : ℕ}, a.Coprime b → f₁ (a * b) = f₁ a * f₁ b := fun hcop ↦ by
    dsimp [f₁]; rw [hcop.primeFactors_mul]; exact Finset.prod_union hcop.disjoint_primeFactors
  have hterm : ∀ q ∈ (m.divisors ×ˢ m.divisors).filter (fun q : ℕ × ℕ ↦ q.1.lcm q.2 = m),
      f₁ q.1 * f₁ q.2 = f₁ m * f₁ (q.1.gcd q.2) ∧ q.1.gcd q.2 ∣ m ∧
      (q.1 / q.1.gcd q.2) * (q.2 / q.1.gcd q.2) * q.1.gcd q.2 = m := fun q hq ↦ by
    have hlcm := (Finset.mem_filter.mp hq).2; let g := q.1.gcd q.2
    have hg1 := Nat.gcd_dvd_left q.1 q.2; have hg2 := Nat.gcd_dvd_right q.1 q.2
    have hq1 := Nat.div_mul_cancel hg1; have hq2 := Nat.div_mul_cancel hg2
    have hgm : g ∣ m := hlcm ▸ hg1.trans (Nat.dvd_lcm_left _ _)
    have hg0 := (hm_sq.squarefree_of_dvd hgm).ne_zero
    have hm_eq : (q.1 / g) * (q.2 / g) * g = m := mul_right_cancel₀ hg0 (calc
      (q.1 / g) * (q.2 / g) * g * g = ((q.1 / g) * g) * ((q.2 / g) * g) := by ring
      _ = m * g := by rw [hq1, hq2, ← Nat.gcd_mul_lcm q.1 q.2, hlcm, mul_comm])
    have hc1g := (Nat.squarefree_mul_iff.mp (hq1.symm ▸ hm_sq.squarefree_of_dvd
      (hlcm ▸ Nat.dvd_lcm_left q.1 q.2))).1
    have hc2g := (Nat.squarefree_mul_iff.mp (hq2.symm ▸ hm_sq.squarefree_of_dvd
      (hlcm ▸ Nat.dvd_lcm_right q.1 q.2))).1
    have hc12 := (Nat.squarefree_mul_iff.mp (hm_sq.squarefree_of_dvd ⟨g, hm_eq.symm⟩)).1
    refine ⟨?_, hgm, hm_eq⟩
    calc f₁ q.1 * f₁ q.2 = (f₁ (q.1 / g) * f₁ g) * (f₁ (q.2 / g) * f₁ g) := by
          rw [← hf₁_mult hc1g, ← hf₁_mult hc2g, hq1, hq2]
      _ = (f₁ (q.1 / g) * f₁ (q.2 / g) * f₁ g) * f₁ g := by ring
      _ = f₁ m * f₁ g := by rw [← hf₁_mult hc12, ← hf₁_mult (hc1g.mul_left hc2g), hm_eq]
  rw [Finset.sum_congr rfl fun q hq ↦ (hterm q hq).1]
  have hbij : (∑ q ∈ (m.divisors ×ˢ m.divisors).filter (fun q : ℕ × ℕ ↦ q.1.lcm q.2 = m),
      f₁ m * f₁ (q.1.gcd q.2)) = ∑ x ∈ m.divisors.sigma (fun g ↦ (m / g).divisors),
        f₁ m * f₁ x.1 := by
    refine Finset.sum_bij (fun q _ ↦ ⟨q.1.gcd q.2, q.1 / q.1.gcd q.2⟩) (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun x hx ↦ ?_) fun _ _ ↦ rfl
    · rcases hterm q hq with ⟨_, hgm, hm_eq⟩
      have hg0 := (hm_sq.squarefree_of_dvd hgm).ne_zero
      exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hgm, hm_sq.ne_zero⟩, Nat.mem_divisors.mpr
        ⟨⟨q.2 / q.1.gcd q.2, mul_right_cancel₀ hg0 (calc
          (m / q.1.gcd q.2) * q.1.gcd q.2 = m := Nat.div_mul_cancel hgm
          _ = ((q.1 / q.1.gcd q.2) * (q.2 / q.1.gcd q.2)) * q.1.gcd q.2 := hm_eq.symm)⟩,
          fun h0 ↦ hm_sq.ne_zero (by
            have := Nat.mul_div_cancel' hgm; rw [h0, mul_zero] at this; exact this.symm)⟩⟩
    · have hlcm₁ := (Finset.mem_filter.mp hq₁).2; have hlcm₂ := (Finset.mem_filter.mp hq₂).2
      have hg_eq : q₁.1.gcd q₁.2 = q₂.1.gcd q₂.2 := congrArg Sigma.fst heq
      have ha_eq := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hq1_eq : q₁.1 = q₂.1 := by
        rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left q₁.1 q₁.2), ha_eq, hg_eq,
          Nat.div_mul_cancel (Nat.gcd_dvd_left q₂.1 q₂.2)]
      exact Prod.ext hq1_eq (mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hm_sq.ne_zero
        (hlcm₂ ▸ Nat.dvd_lcm_left q₂.1 q₂.2)) (by rw [← hq1_eq, ← Nat.gcd_mul_lcm q₁.1 q₁.2,
          hlcm₁, hg_eq, ← hlcm₂, Nat.gcd_mul_lcm q₂.1 q₂.2, hq1_eq]))
    · rcases Finset.mem_sigma.mp hx with ⟨hg_div, ha_div⟩
      have hgm := Nat.dvd_of_mem_divisors hg_div; have had := Nat.dvd_of_mem_divisors ha_div
      let b := (m / x.1) / x.2
      have hm_eq : x.2 * b * x.1 = m := by rw [Nat.mul_div_cancel' had, Nat.div_mul_cancel hgm]
      have hg0 := (Nat.pos_of_mem_divisors hg_div).ne'
      have hgcd : (x.2 * x.1).gcd (b * x.1) = x.1 := by
        rw [Nat.gcd_mul_right, (Nat.squarefree_mul_iff.mp
          (hm_sq.squarefree_of_dvd ⟨x.1, hm_eq.symm⟩)).1.gcd_eq_one, one_mul]
      have hlcm : (x.2 * x.1).lcm (b * x.1) = m := mul_left_cancel₀ hg0 (calc
        x.1 * (x.2 * x.1).lcm (b * x.1)
          = (x.2 * x.1).gcd (b * x.1) * (x.2 * x.1).lcm (b * x.1) := by rw [hgcd]
        _ = (x.2 * x.1) * (b * x.1) := Nat.gcd_mul_lcm _ _
        _ = x.1 * m := by rw [← hm_eq]; ring)
      exact ⟨(x.2 * x.1, b * x.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨b, by rw [← hm_eq]; ring⟩, hm_sq.ne_zero⟩,
          Nat.mem_divisors.mpr ⟨⟨x.2, by rw [← hm_eq]; ring⟩, hm_sq.ne_zero⟩⟩, hlcm⟩,
        Sigma.ext hgcd (heq_of_eq (by rw [hgcd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hg0)]))⟩
  rw [hbij, Finset.sum_sigma, show (∑ g ∈ m.divisors, ∑ _ ∈ (m / g).divisors, f₁ m * f₁ g) =
      f₁ m * ∑ g ∈ m.divisors, ((m / g).divisors.card : ℝ) * f₁ g by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]; ring,
    sum_divisors_card_div_mul_prod_inv_sub_one hm_sq]
  dsimp [f₁]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Squarefree hyperbola lower bound for the $\kappa = 2$ model factor. -/
theorem sq_sum_squarefree_prod_inv_sub_one_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (y : ℝ) :
    (∑ d ∈ (Finset.Ico 1 ⌈y⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
      ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) ^ 2 ≤
    ∑ m ∈ (Finset.Ico 1 ⌈y ^ 2⌉₊).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m),
      ∏ p ∈ m.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
  by_cases hy : y ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hy]
    simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.filter_empty, Finset.sum_empty,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun m _ ↦ Finset.prod_nonneg fun p hp ↦ div_nonneg
      (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le])
      (sq_nonneg _)
  let Dy := (Finset.Ico 1 ⌈y⌉₊).filter fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d
  let f₁ : ℕ → ℝ := fun d ↦ ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product' Dy Dy fun d₁ d₂ ↦ f₁ d₁ * f₁ d₂,
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.Ico 1 ⌈y ^ 2⌉₊).filter
      fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m) fun q hq ↦ ?_]
  · refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_sq := (Finset.mem_filter.mp hm).2.1
    have hf₁_nn : ∀ d, 0 ≤ f₁ d := fun d ↦ Finset.prod_nonneg fun p hp ↦ div_nonneg zero_le_one
      (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le])
    exact (Finset.sum_le_sum_of_subset_of_nonneg (t := (m.divisors ×ˢ m.divisors).filter
      fun q : ℕ × ℕ ↦ q.1.lcm q.2 = m) (fun q hq ↦ by
        have hlcm := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left q.1 q.2, hm_sq.ne_zero⟩,
            Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right q.1 q.2, hm_sq.ne_zero⟩⟩, hlcm⟩)
      fun q _ _ ↦ mul_nonneg (hf₁_nn q.1) (hf₁_nn q.2)).trans
      (sum_lcm_eq_prod_two_mul_sub_one_div_sq hm_sq).le
  · rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hI1, hsq1, hS1⟩
    rcases Finset.mem_filter.mp hq2 with ⟨hI2, hsq2, hS2⟩
    rcases Finset.mem_Ico.mp hI1 with ⟨h1_1, h1_lt⟩; rcases Finset.mem_Ico.mp hI2 with ⟨h1_2, h2_lt⟩
    have hlcm_dvd := Nat.lcm_dvd_mul q.1 q.2
    have hlcm0 := Nat.lcm_ne_zero hsq1.ne_zero hsq2.ne_zero
    have hlcm_sq : Squarefree (q.1.lcm q.2) :=
      Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ by
        have hfac : 2 ≤ (q.1.lcm q.2).factorization p :=
          (hp.pow_dvd_iff_le_factorization hlcm0).mp (by simpa [sq] using hpp)
        rw [Nat.factorization_lcm hsq1.ne_zero hsq2.ne_zero, Finsupp.sup_apply] at hfac
        have := hsq1.natFactorization_le_one p; have := hsq2.natFactorization_le_one p; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hlcm0,
      Nat.lt_ceil.mpr ((Nat.cast_le.mpr (Nat.le_of_dvd (mul_pos h1_1 h1_2) hlcm_dvd)).trans_lt ?_)⟩,
      hlcm_sq, fun p hpS hpd ↦ ((hS p hpS).prime.dvd_mul.mp (hpd.trans hlcm_dvd)).elim
        (hS1 p hpS) (hS2 p hpS)⟩
    rw [Nat.cast_mul, sq]
    exact mul_lt_mul'' (Nat.lt_ceil.mp h1_lt) (Nat.lt_ceil.mp h2_lt)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Finset

namespace Nat
private lemma HasSelbergPrimeDensity.sum_squarefree_prod_le_sum_selberg_mul_exp
    {S : Finset ℕ} {g f₀ h : ℕ → ℝ} {κ C θ B z : ℝ} {P : ℕ}
    (hg : HasSelbergPrimeDensity S g κ C θ) (hP : Squarefree P) (hPS : ∀ p ∈ S, ¬ p ∣ P)
    (hh : ∀ d : ℕ, d ∣ P → h d = ∏ p ∈ d.primeFactors, (g p / (1 - g p)))
    (hf₀_nn : ∀ p : ℕ, p.Prime → p ∉ S → 0 ≤ f₀ p)
    (hPz : ∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → p ∣ P)
    (hB : ∀ (h' : ℕ → ℝ) (z' : ℝ),
      (∀ p : ℕ, p.Prime → (p : ℝ) < z' → p ∉ S → h' p = g p / (1 - g p)) →
      (∑ p ∈ (Finset.range ⌈z'⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ p ∉ S), |f₀ p - h' p|) ≤ B) :
    (∑ d ∈ (Finset.Ico 1 ⌈z⌉₊).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d),
      ∏ p ∈ d.primeFactors, f₀ p) ≤
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B := by
  let s := BoundingSieve.mkProdPrimeFactors ∅ (a := fun _ ↦ 0) (fun _ ↦ le_rfl) hP 0
    (g := fun p ↦ if p ∣ P then g p else 1 / 2)
    (fun p hp hpP ↦ by simp [hpP, (hg.2.2 p hp fun hm ↦ hPS p hm hpP).1])
    (fun p hp hpP ↦ by simp [hpP, (hg.2.2 p hp fun hm ↦ hPS p hm hpP).2.1])
  have hh_eq : ∀ d : ℕ, d ∣ P → h d = s.selbergTerms d := fun d hdP ↦ by
    rw [hh d hdP, BoundingSieve.mkProdPrimeFactors_selbergTerms _ _ hP _ _ _ hdP]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [(Nat.dvd_of_mem_primeFactors hp).trans hdP]
  rw [show (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) = s.selbergStrictSum z from
    Finset.sum_congr rfl fun d hd ↦ hh_eq d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]
  exact (s.sum_squarefree_prod_le_selbergStrictSum_mul_exp hf₀_nn hPz).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB s.selbergTerms z fun p hp hpz hpS ↦ by
      have hpP := hPz p hp hpz hpS
      rw [← hh_eq p hpP, hh p hpP, hp.primeFactors, Finset.prod_singleton]))
      (Finset.sum_nonneg fun d hd ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).le))

/-- Dimension-one ($\kappa = 1$) Selberg denominator lower bound $c \log z \le \sum_{d \mid P,\,
d < z} h(d)$. -/
theorem HasSelbergPrimeDensity.exists_pos_mul_log_le_sum_selberg
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {g : ℕ → ℝ} {C θ : ℝ}
    (hg : HasSelbergPrimeDensity S g 1 C θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : ℕ}, Squarefree P → (∀ p ∈ S, ¬ p ∣ P) →
      ∀ {h : ℕ → ℝ}, (∀ d : ℕ, d ∣ P → h d = ∏ p ∈ d.primeFactors, (g p / (1 - g p))) →
      ∀ {z : ℝ}, 1 ≤ z → (∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → p ∣ P) →
      c * Real.log z ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d := by
  let f₀ : ℕ → ℝ := fun p ↦ 1 / ((p : ℝ) - 1)
  have hf₀_diff : ∀ p : ℕ, p.Prime → p ∉ S → |f₀ p - 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ (2 : ℝ) :=
    fun p hp _ ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [show f₀ p - 1 / p = 1 / ((p : ℝ) * (p - 1)) by
          dsimp [f₀]; field_simp [hp_pos.ne', hp1_pos.ne']; ring,
        abs_of_pos (_root_.div_pos one_pos (mul_pos hp_pos hp1_pos)), Real.rpow_two,
        div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (sq_pos_of_pos hp_pos)]; nlinarith
  rcases hg.exists_sum_abs_model_sub_le zero_le_one zero_le_two hf₀_diff with ⟨B, _, hB⟩
  let E : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  have hE_pos : 0 < E := Finset.prod_pos fun p hp ↦ by
    linarith [one_div_le_one_div_of_le two_pos (by exact_mod_cast (hS p hp).two_le : (2 : ℝ) ≤ p)]
  refine ⟨E * Real.exp (-B), mul_pos hE_pos (Real.exp_pos _), fun {P} hP hPS {h} hh {z} hz hPz ↦ ?_⟩
  have hf₀_nn : ∀ p : ℕ, p.Prime → p ∉ S → 0 ≤ f₀ p := fun p hp _ ↦ div_nonneg zero_le_one
    (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le])
  have hchain := (mul_le_mul_of_nonneg_left (Real.log_le_sum_Ico_inv hz) hE_pos.le).trans
    ((Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS z).trans
      ((Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S z).trans
        (hg.sum_squarefree_prod_le_sum_selberg_mul_exp hP hPS hh hf₀_nn hPz hB)))
  calc E * Real.exp (-B) * Real.log z = (E * Real.log z) * Real.exp (-B) := by ring
    _ ≤ ((∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B) * Real.exp (-B) :=
      mul_le_mul_of_nonneg_right hchain (Real.exp_pos _).le
    _ = ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Dimension-two ($\kappa = 2$) Selberg denominator lower bound $c (\log z)^2 \le \sum_{d \mid P,\,
d < z} h(d)$. -/
theorem HasSelbergPrimeDensity.exists_pos_mul_log_sq_le_sum_selberg
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {g : ℕ → ℝ} {C θ : ℝ}
    (hg : HasSelbergPrimeDensity S g 2 C θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : ℕ}, Squarefree P → (∀ p ∈ S, ¬ p ∣ P) →
      ∀ {h : ℕ → ℝ}, (∀ d : ℕ, d ∣ P → h d = ∏ p ∈ d.primeFactors, (g p / (1 - g p))) →
      ∀ {z : ℝ}, 1 ≤ z → (∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∉ S → p ∣ P) →
      c * (Real.log z) ^ 2 ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d := by
  let f₀ : ℕ → ℝ := fun p ↦ (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2
  have hf₀_diff : ∀ p : ℕ, p.Prime → p ∉ S → |f₀ p - 2 / (p : ℝ)| ≤ 12 / (p : ℝ) ^ (2 : ℝ) :=
    fun p hp _ ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hden_pos := mul_pos hp_pos (sq_pos_of_pos hp1_pos)
      rw [show f₀ p - 2 / p = (3 * (p : ℝ) - 2) / (p * (p - 1) ^ 2) by
          dsimp [f₀]; field_simp [hp_pos.ne', hp1_pos.ne']; ring,
        abs_of_pos (_root_.div_pos (by linarith) hden_pos), Real.rpow_two,
        div_le_div_iff₀ hden_pos (sq_pos_of_pos hp_pos)]; nlinarith
  rcases hg.exists_sum_abs_model_sub_le zero_le_two (by norm_num) hf₀_diff with ⟨B, _, hB⟩
  let E : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  have hE_pos : 0 < E := Finset.prod_pos fun p hp ↦ by
    linarith [one_div_le_one_div_of_le two_pos (by exact_mod_cast (hS p hp).two_le : (2 : ℝ) ≤ p)]
  refine ⟨(E ^ 2 / 4) * Real.exp (-B), by positivity, fun {P} hP hPS {h} hh {z} hz hPz ↦ ?_⟩
  have hf₀_nn : ∀ p : ℕ, p.Prime → p ∉ S → 0 ≤ f₀ p := fun p hp _ ↦ div_nonneg
    (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]) (sq_nonneg _)
  let y := Real.sqrt z
  have hy1 : 1 ≤ y := by dsimp [y]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz
  have h1_chain := (mul_le_mul_of_nonneg_left (Real.log_le_sum_Ico_inv hy1) hE_pos.le).trans
    ((Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS y).trans
      (Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S y))
  have hsq_chain : (E * Real.log y) ^ 2 ≤
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B :=
    (pow_le_pow_left₀ (mul_nonneg hE_pos.le (Real.log_nonneg hy1)) h1_chain 2).trans
      ((Finset.sq_sum_squarefree_prod_inv_sub_one_le hS y).trans
        ((by rw [Real.sq_sqrt (zero_le_one.trans hz)] :
          (∑ m ∈ (Finset.Ico 1 ⌈y ^ 2⌉₊).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ S, ¬ p ∣ m),
            ∏ p ∈ m.primeFactors, f₀ p) = _).le.trans
          (hg.sum_squarefree_prod_le_sum_selberg_mul_exp hP hPS hh hf₀_nn hPz hB)))
  calc (E ^ 2 / 4) * Real.exp (-B) * (Real.log z) ^ 2
      = (E * Real.log y) ^ 2 * Real.exp (-B) := by rw [Real.log_sqrt (zero_le_one.trans hz)]; ring
    _ ≤ ((∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d) * Real.exp B) * Real.exp (-B) :=
      mul_le_mul_of_nonneg_right hsq_chain (Real.exp_pos _).le
    _ = ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Nat
