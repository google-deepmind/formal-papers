module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.NumberTheory.Chebyshev

/-!
# Smooth Shifted Primes, Equal-Divisor-Sum Coprime Pairs, and Erdős's Conjectures

This module formalizes finite sets of $z$-smooth shifted primes, Erdős's dyadic and cumulative
smooth shifted primes conjectures, coprime integer pairs with equal sum of divisors, and Erdős
Problem #824 under standard Lean axioms, following:
* cumulative and half-open finite sets `Nat.smoothShiftedPrimesUpTo` ($\mathcal{P}_a(X, z)$) and
  `Nat.smoothShiftedPrimesIoc` ($\mathcal{P}_a((X_1, X_2], z)$) of primes $p$ with $p - a > 0$
  $z$-smooth, greatest-prime-factor characterizations via `Nat.maxPrimeFac` (with a sharpness
  witness at $z = 1 / 2$ for `Nat.maxPrimeFac 1 = 1`), specializations at $a = -1$ and $a = 1$,
  and monotonicity;
* Erdős's dyadic (`Nat.SmoothShiftedPrimesConjectureFor`, `Nat.SmoothShiftedPrimesConjecture`) and
  cumulative (`Nat.SmoothShiftedPrimesUpToConjectureFor`, `Nat.SmoothShiftedPrimesUpToConjecture`)
  smooth shifted primes conjectures as `Prop` predicates, `Filter.atTop` characterizations,
  cutoff-and-scale equivalence (`Nat.smoothShiftedPrimesUpToConjectureFor_iff_lt_and_mul`),
  dyadic-to-interval scaling and dyadic-to-cumulative implications, unconditional validity for
  $\delta > 1$ via Chebyshev's prime-counting bounds, and refutations at $a = 0$;
* coprime equal-divisor-sum pair sets and counts (`Nat.equalSigmaCoprimePairs`,
  `Nat.equalSigmaCoprimeCount`, `Nat.equalSigmaCoprimePairsReal`, `Nat.equalSigmaCoprimeCountReal`)
  and their squarefree counterparts, ceiling reductions to `⌈x⌉₊`, quadratic upper bounds
  $h(n) < n^2$ and $h(x) < x^2$, Erdős Problem #824 (`Nat.ErdosProblem824`) and its equivalences
  with integer cutoffs and $\lim_{x \to \infty} (\log h(x) / \log x) = 2$, and exact evaluations
  and separation witnesses ($h(11) = 0$, $h(12) = 1$, $(6, 11)$, $(14, 15)$, $(16, 25)$).

## Main declarations

- `Nat.smoothShiftedPrimesUpTo`, `Nat.smoothShiftedPrimesIoc`: cumulative and half-open finite sets
  $\mathcal{P}_a(X, z)$ and $\mathcal{P}_a((X_1, X_2], z)$ of $z$-smooth $a$-shifted primes
- `Nat.mem_smoothShiftedPrimesUpTo_iff_maxPrimeFac`,
  `Nat.mem_smoothShiftedPrimesUpTo_neg_one_iff_maxPrimeFac`,
  `Nat.mem_smoothShiftedPrimesUpTo_one_iff_maxPrimeFac`,
  `Nat.mem_smoothShiftedPrimesIoc_iff_maxPrimeFac`: greatest-prime-factor characterizations
- `Nat.SmoothShiftedPrimesConjectureFor`, `Nat.SmoothShiftedPrimesConjecture`,
  `Nat.SmoothShiftedPrimesUpToConjectureFor`, `Nat.SmoothShiftedPrimesUpToConjecture`: Erdős's
  dyadic and cumulative smooth shifted primes conjectures
- `Nat.smoothShiftedPrimesUpToConjectureFor_iff_lt_and_mul`,
  `Nat.SmoothShiftedPrimesConjectureFor.exists_card_smoothShiftedPrimesIoc_ge`,
  `Nat.SmoothShiftedPrimesConjectureFor.smoothShiftedPrimesUpToConjectureFor`: cutoff-and-scale
  equivalence and dyadic-to-cumulative implications
- `Nat.exists_card_smoothShiftedPrimesUpTo_ge_of_one_lt`,
  `Nat.exists_card_smoothShiftedPrimesIoc_two_five_ge_of_one_lt`,
  `Nat.not_smoothShiftedPrimesConjectureFor_zero`,
  `Nat.not_smoothShiftedPrimesUpToConjectureFor_zero`: unconditional $\delta > 1$ Chebyshev bounds
  and sharpness at $a = 0$
- `Nat.equalSigmaCoprimePairs`, `Nat.equalSigmaCoprimeCount`, `Nat.equalSigmaCoprimePairsReal`,
  `Nat.equalSigmaCoprimeCountReal`, `Nat.squarefreeEqualSigmaCoprimePairs`,
  `Nat.squarefreeEqualSigmaCoprimeCount`, `Nat.squarefreeEqualSigmaCoprimePairsReal`,
  `Nat.squarefreeEqualSigmaCoprimeCountReal`: coprime equal-$\sigma$ pair sets and counts
- `Nat.ErdosProblem824`, `Nat.erdosProblem824_iff_nat`,
  `Nat.erdosProblem824_iff_tendsto_log_div_log`: Erdős Problem #824 and its equivalences

## References

* Shisheng Li, Zhong Zhuang, *Coprime pairs with equal sum of divisors, assuming smooth shifted
  primes*, arXiv:2610.15674 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Smooth Shifted Prime Sets -/

section SmoothShiftedPrimes

private lemma forall_mem_primeFactors_le_iff_maxPrimeFac_le_of_one_lt {m : ℕ} (hm : 1 < m)
    {z : ℝ} : (∀ q ∈ m.primeFactors, (q : ℝ) ≤ z) ↔ (m.maxPrimeFac : ℝ) ≤ z := by
  refine ⟨fun h ↦ h m.maxPrimeFac (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_maxPrimeFac_of_one_lt hm, Nat.maxPrimeFac_dvd, by omega⟩), fun h q hq ↦ ?_⟩
  exact (Nat.cast_le.mpr (Nat.le_maxPrimeFac (by omega) (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq))).trans h

private lemma forall_mem_primeFactors_le_iff_maxPrimeFac_le {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : 1 ≤ z) : (∀ q ∈ m.primeFactors, (q : ℝ) ≤ z) ↔ (m.maxPrimeFac : ℝ) ≤ z := by
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · simp [hz]
  · exact forall_mem_primeFactors_le_iff_maxPrimeFac_le_of_one_lt hm_gt

/-- The cumulative finite set $\mathcal{P}_a(X, z)$ of primes $p \le X$ with $p - a > 0$ and every
prime factor $q$ of $|p - a|$ satisfying $q \le z$. -/
noncomputable def smoothShiftedPrimesUpTo (a : ℤ) (X z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊X⌋₊).filter fun p : ℕ ↦
    0 < (p : ℤ) - a ∧ ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ z

/-- Explicit definition of `Nat.smoothShiftedPrimesUpTo`. -/
theorem smoothShiftedPrimesUpTo_def (a : ℤ) (X z : ℝ) :
    smoothShiftedPrimesUpTo a X z = (Nat.primesLE ⌊X⌋₊).filter fun p : ℕ ↦
      0 < (p : ℤ) - a ∧ ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ z := rfl

/-- Membership characterization of `Nat.smoothShiftedPrimesUpTo`. -/
@[simp, grind =]
theorem mem_smoothShiftedPrimesUpTo {a : ℤ} {X z : ℝ} {p : ℕ} :
    p ∈ smoothShiftedPrimesUpTo a X z ↔ p.Prime ∧ (p : ℝ) ≤ X ∧ 0 < (p : ℤ) - a ∧
      ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ z := by
  simp only [smoothShiftedPrimesUpTo, Finset.mem_filter, Nat.mem_primesLE]
  refine ⟨fun ⟨⟨hp_fl, hp⟩, hpa, hq⟩ ↦ ?_, fun ⟨hp, hpX, hpa, hq⟩ ↦ ?_⟩
  · have hX0 : 0 ≤ X := by
      by_contra! hlt; rw [Nat.floor_of_nonpos hlt.le] at hp_fl; have := hp.two_le; omega
    exact ⟨hp, (Nat.le_floor_iff hX0).mp hp_fl, hpa, hq⟩
  · exact ⟨⟨(Nat.le_floor_iff (le_trans (by positivity : (0 : ℝ) ≤ p) hpX)).mpr hpX, hp⟩, hpa, hq⟩

/-- Greatest-prime-factor characterization of `Nat.smoothShiftedPrimesUpTo` for $z \ge 1$. -/
theorem mem_smoothShiftedPrimesUpTo_iff_maxPrimeFac {a : ℤ} {X z : ℝ} (hz : 1 ≤ z) {p : ℕ} :
    p ∈ smoothShiftedPrimesUpTo a X z ↔ p.Prime ∧ (p : ℝ) ≤ X ∧ 0 < (p : ℤ) - a ∧
      ((((p : ℤ) - a).natAbs.maxPrimeFac : ℕ) : ℝ) ≤ z := by
  rw [mem_smoothShiftedPrimesUpTo]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_mem_primeFactors_le_iff_maxPrimeFac_le (by omega) hz

/-- Sharpness witness for $1 \le z$ in `mem_smoothShiftedPrimesUpTo_iff_maxPrimeFac`:
$2 \in \mathcal{P}_1(5, 1 / 2)$, while `Nat.maxPrimeFac 1 = 1 > 1 / 2`. -/
theorem mem_smoothShiftedPrimesUpTo_one_five_half_two :
    2 ∈ smoothShiftedPrimesUpTo 1 5 (1 / 2) ∧
      ¬ (((((2 : ℕ) : ℤ) - 1).natAbs.maxPrimeFac : ℝ) ≤ 1 / 2) := by
  rw [mem_smoothShiftedPrimesUpTo]
  exact ⟨⟨Nat.prime_two, by norm_num, by omega, by simp⟩, by norm_num [Nat.maxPrimeFac_one]⟩

/-- Specialization of `Nat.smoothShiftedPrimesUpTo` at $a = -1$ ($p + 1$ $z$-smooth). -/
theorem mem_smoothShiftedPrimesUpTo_neg_one {X z : ℝ} {p : ℕ} :
    p ∈ smoothShiftedPrimesUpTo (-1) X z ↔
      p.Prime ∧ (p : ℝ) ≤ X ∧ ∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ z := by
  rw [mem_smoothShiftedPrimesUpTo]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hnat : ((p : ℤ) - -1).natAbs = p + 1 := by omega
  rw [hnat, and_iff_right (by omega : 0 < (p : ℤ) - -1)]

/-- Unconditional `maxPrimeFac` characterization of `Nat.smoothShiftedPrimesUpTo` at $a = -1$. -/
theorem mem_smoothShiftedPrimesUpTo_neg_one_iff_maxPrimeFac {X z : ℝ} {p : ℕ} :
    p ∈ smoothShiftedPrimesUpTo (-1) X z ↔
      p.Prime ∧ (p : ℝ) ≤ X ∧ (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ z := by
  rw [mem_smoothShiftedPrimesUpTo_neg_one]
  exact and_congr_right fun hp ↦ and_congr_right fun _ ↦
    forall_mem_primeFactors_le_iff_maxPrimeFac_le_of_one_lt (by have := hp.two_le; omega)

/-- Specialization of `Nat.smoothShiftedPrimesUpTo` at $a = 1$ ($p - 1$ $z$-smooth). -/
theorem mem_smoothShiftedPrimesUpTo_one {X z : ℝ} {p : ℕ} :
    p ∈ smoothShiftedPrimesUpTo 1 X z ↔
      p.Prime ∧ (p : ℝ) ≤ X ∧ ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ z := by
  rw [mem_smoothShiftedPrimesUpTo]
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
  have := hp.two_le; have hnat : ((p : ℤ) - 1).natAbs = p - 1 := by omega
  rw [hnat, and_iff_right (by omega)]

/-- `maxPrimeFac` characterization of `Nat.smoothShiftedPrimesUpTo` at $a = 1$ for $z \ge 1$. -/
theorem mem_smoothShiftedPrimesUpTo_one_iff_maxPrimeFac {X z : ℝ} (hz : 1 ≤ z) {p : ℕ} :
    p ∈ smoothShiftedPrimesUpTo 1 X z ↔
      p.Prime ∧ (p : ℝ) ≤ X ∧ (((p - 1).maxPrimeFac : ℕ) : ℝ) ≤ z := by
  rw [mem_smoothShiftedPrimesUpTo_one]
  exact and_congr_right fun hp ↦ and_congr_right fun _ ↦
    forall_mem_primeFactors_le_iff_maxPrimeFac_le (by have := hp.two_le; omega) hz

/-- The half-open finite set $\mathcal{P}_a((X_1, X_2], z)$ of $z$-smooth $a$-shifted primes in
$(X_1, X_2]$. -/
noncomputable def smoothShiftedPrimesIoc (a : ℤ) (X₁ X₂ z : ℝ) : Finset ℕ :=
  (smoothShiftedPrimesUpTo a X₂ z).filter fun p : ℕ ↦ X₁ < (p : ℝ)

/-- Explicit definition of `Nat.smoothShiftedPrimesIoc`. -/
theorem smoothShiftedPrimesIoc_def (a : ℤ) (X₁ X₂ z : ℝ) :
    smoothShiftedPrimesIoc a X₁ X₂ z =
      (smoothShiftedPrimesUpTo a X₂ z).filter fun p : ℕ ↦ X₁ < (p : ℝ) := rfl

/-- Membership characterization of `Nat.smoothShiftedPrimesIoc`. -/
@[simp, grind =]
theorem mem_smoothShiftedPrimesIoc {a : ℤ} {X₁ X₂ z : ℝ} {p : ℕ} :
    p ∈ smoothShiftedPrimesIoc a X₁ X₂ z ↔ p.Prime ∧ X₁ < (p : ℝ) ∧ (p : ℝ) ≤ X₂ ∧
      0 < (p : ℤ) - a ∧ ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ z := by
  rw [smoothShiftedPrimesIoc, Finset.mem_filter, mem_smoothShiftedPrimesUpTo]; tauto

/-- Greatest-prime-factor characterization of `Nat.smoothShiftedPrimesIoc` for $z \ge 1$. -/
theorem mem_smoothShiftedPrimesIoc_iff_maxPrimeFac {a : ℤ} {X₁ X₂ z : ℝ} (hz : 1 ≤ z) {p : ℕ} :
    p ∈ smoothShiftedPrimesIoc a X₁ X₂ z ↔ p.Prime ∧ X₁ < (p : ℝ) ∧ (p : ℝ) ≤ X₂ ∧
      0 < (p : ℤ) - a ∧ ((((p : ℤ) - a).natAbs.maxPrimeFac : ℕ) : ℝ) ≤ z := by
  rw [smoothShiftedPrimesIoc, Finset.mem_filter, mem_smoothShiftedPrimesUpTo_iff_maxPrimeFac hz]
  tauto

/-- Unconditional `maxPrimeFac` characterization of `Nat.smoothShiftedPrimesIoc` at $a = -1$. -/
theorem mem_smoothShiftedPrimesIoc_neg_one_iff_maxPrimeFac {X₁ X₂ z : ℝ} {p : ℕ} :
    p ∈ smoothShiftedPrimesIoc (-1) X₁ X₂ z ↔
      p.Prime ∧ X₁ < (p : ℝ) ∧ (p : ℝ) ≤ X₂ ∧ (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ z := by
  rw [smoothShiftedPrimesIoc, Finset.mem_filter,
    mem_smoothShiftedPrimesUpTo_neg_one_iff_maxPrimeFac]; tauto

/-- Monotonicity of `Nat.smoothShiftedPrimesUpTo` in $(X, z)$. -/
theorem smoothShiftedPrimesUpTo_mono {a : ℤ} {X₁ X₂ z₁ z₂ : ℝ} (hX : X₁ ≤ X₂) (hz : z₁ ≤ z₂) :
    smoothShiftedPrimesUpTo a X₁ z₁ ⊆ smoothShiftedPrimesUpTo a X₂ z₂ := fun _ hp ↦ by
  rw [mem_smoothShiftedPrimesUpTo] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hX, hp.2.2.1, fun q hq ↦ (hp.2.2.2 q hq).trans hz⟩

/-- Inclusion of `Nat.smoothShiftedPrimesIoc` into `Nat.smoothShiftedPrimesUpTo`. -/
theorem smoothShiftedPrimesIoc_subset_smoothShiftedPrimesUpTo (a : ℤ) (X₁ X₂ z : ℝ) :
    smoothShiftedPrimesIoc a X₁ X₂ z ⊆ smoothShiftedPrimesUpTo a X₂ z := Finset.filter_subset _ _

/-- Monotonicity of `Nat.smoothShiftedPrimesIoc` under widening $(X_1, X_2]$ and increasing $z$. -/
theorem smoothShiftedPrimesIoc_mono {a : ℤ} {X₁ X₁' X₂ X₂' z₁ z₂ : ℝ} (hX₁ : X₁' ≤ X₁)
    (hX₂ : X₂ ≤ X₂') (hz : z₁ ≤ z₂) :
    smoothShiftedPrimesIoc a X₁ X₂ z₁ ⊆ smoothShiftedPrimesIoc a X₁' X₂' z₂ := fun _ hp ↦ by
  rw [mem_smoothShiftedPrimesIoc] at hp ⊢
  exact ⟨hp.1, hX₁.trans_lt hp.2.1, hp.2.2.1.trans hX₂, hp.2.2.2.1,
    fun q hq ↦ (hp.2.2.2.2 q hq).trans hz⟩

end SmoothShiftedPrimes

/-! ### Erdős's Smooth Shifted Primes Conjectures and Unconditional Bounds -/

section SmoothShiftedPrimesConjectures

private lemma exists_ge_one_rpow_ge (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c ≤ x ^ d := by
  refine ⟨(max c 1) ^ (1 / d), Real.one_le_rpow (le_max_right c 1) (by positivity), fun x hx ↦ ?_⟩
  have h1 : max c 1 = ((max c 1) ^ (1 / d)) ^ d := by
    rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right c 1)), one_div_mul_cancel hd.ne',
      Real.rpow_one]
  exact (le_max_left c 1).trans (h1.trans_le (Real.rpow_le_rpow (by positivity) hx hd.le))

private lemma exists_ge_one_mul_rpow_le_rpow (c : ℝ) {α β : ℝ} (hαβ : α < β) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * x ^ α ≤ x ^ β := by
  obtain ⟨x₀, hx₀, h⟩ := exists_ge_one_rpow_ge c (sub_pos.mpr hαβ)
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hx₀.trans hx)
  have heq : x ^ β = x ^ (β - α) * x ^ α := by rw [← Real.rpow_add hx_pos, sub_add_cancel]
  exact heq ▸ mul_le_mul_of_nonneg_right (h x hx) (Real.rpow_nonneg hx_pos.le α)

private lemma exists_linear_rpow_scaling (k δ' δ η' η : ℝ) (hk : 0 < k) (hδ : δ' < δ)
    (hη : 1 - η < 1 - η') (t₀ : ℝ) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      t₀ ≤ k * x ∧ (k * x) ^ δ' ≤ x ^ δ ∧ x ^ (1 - η) ≤ (k * x) ^ (1 - η') := by
  obtain ⟨x₁, hx₁, h_z⟩ := exists_ge_one_mul_rpow_le_rpow (k ^ δ') hδ
  obtain ⟨x₂, hx₂, h_c⟩ := exists_ge_one_mul_rpow_le_rpow (k ^ (-(1 - η'))) hη
  refine ⟨max (max x₁ x₂) (t₀ / k), le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun x hx ↦ ?_⟩
  have hx_ge₁ : x₁ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx_ge₂ : x₂ ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hx₁.trans hx_ge₁)
  refine ⟨(div_le_iff₀ hk).mp ((le_max_right _ _).trans hx) |>.trans_eq (mul_comm _ _),
    Real.mul_rpow hk.le hx_pos.le ▸ h_z x hx_ge₁, ?_⟩
  rw [Real.mul_rpow hk.le hx_pos.le]
  have h1 := h_c x hx_ge₂
  rwa [Real.rpow_neg hk.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hk _)] at h1

/-- Erdős's dyadic smooth shifted primes conjecture at shift `a`: for all $\delta, \eta > 0$,
$|\mathcal{P}_a((x, 2x], x^\delta)| \ge x^{1 - \eta}$ for sufficiently large $x \ge 1$. -/
def SmoothShiftedPrimesConjectureFor (a : ℤ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    x ^ (1 - η) ≤ ((smoothShiftedPrimesIoc a x (2 * x) (x ^ δ)).card : ℝ)

/-- Explicit definition of `Nat.SmoothShiftedPrimesConjectureFor`. -/
theorem smoothShiftedPrimesConjectureFor_def (a : ℤ) :
    SmoothShiftedPrimesConjectureFor a = (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤ ((smoothShiftedPrimesIoc a x (2 * x) (x ^ δ)).card : ℝ)) := rfl

/-- Equivalence characterization of `Nat.SmoothShiftedPrimesConjectureFor`. -/
@[simp, grind =]
theorem smoothShiftedPrimesConjectureFor_iff {a : ℤ} :
    SmoothShiftedPrimesConjectureFor a ↔ ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤ ((smoothShiftedPrimesIoc a x (2 * x) (x ^ δ)).card : ℝ) := Iff.rfl

/-- `Filter.atTop` characterization of `Nat.SmoothShiftedPrimesConjectureFor`. -/
theorem smoothShiftedPrimesConjectureFor_iff_eventually {a : ℤ} :
    SmoothShiftedPrimesConjectureFor a ↔ ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (1 - η) ≤ ((smoothShiftedPrimesIoc a x (2 * x) (x ^ δ)).card : ℝ) := by
  simp only [SmoothShiftedPrimesConjectureFor, Filter.eventually_atTop]
  exact forall₄_congr fun _ _ _ _ ↦ ⟨fun ⟨x₀, _, hx₀⟩ ↦ ⟨x₀, hx₀⟩,
    fun ⟨b, hb⟩ ↦ ⟨max 1 b, le_max_left 1 b, fun x hx ↦ hb x ((le_max_right 1 b).trans hx)⟩⟩

/-- Erdős's global dyadic smooth shifted primes conjecture (`a ≠ 0`). -/
def SmoothShiftedPrimesConjecture : Prop := ∀ a : ℤ, a ≠ 0 → SmoothShiftedPrimesConjectureFor a

/-- Explicit definition of `Nat.SmoothShiftedPrimesConjecture`. -/
theorem smoothShiftedPrimesConjecture_def :
    SmoothShiftedPrimesConjecture = (∀ a : ℤ, a ≠ 0 → SmoothShiftedPrimesConjectureFor a) := rfl

/-- Equivalence characterization of `Nat.SmoothShiftedPrimesConjecture`. -/
@[simp, grind =]
theorem smoothShiftedPrimesConjecture_iff :
    SmoothShiftedPrimesConjecture ↔ ∀ a : ℤ, a ≠ 0 → SmoothShiftedPrimesConjectureFor a := Iff.rfl

/-- Erdős's cumulative smooth shifted primes conjecture at shift `a`: for all $\delta, \eta > 0$,
$|\mathcal{P}_a(x, x^\delta)| \ge x^{1 - \eta}$ for sufficiently large $x \ge 1$. -/
def SmoothShiftedPrimesUpToConjectureFor (a : ℤ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    x ^ (1 - η) ≤ ((smoothShiftedPrimesUpTo a x (x ^ δ)).card : ℝ)

/-- Explicit definition of `Nat.SmoothShiftedPrimesUpToConjectureFor`. -/
theorem smoothShiftedPrimesUpToConjectureFor_def (a : ℤ) :
    SmoothShiftedPrimesUpToConjectureFor a = (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤ ((smoothShiftedPrimesUpTo a x (x ^ δ)).card : ℝ)) := rfl

/-- Equivalence characterization of `Nat.SmoothShiftedPrimesUpToConjectureFor`. -/
@[simp, grind =]
theorem smoothShiftedPrimesUpToConjectureFor_iff {a : ℤ} :
    SmoothShiftedPrimesUpToConjectureFor a ↔ ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤ ((smoothShiftedPrimesUpTo a x (x ^ δ)).card : ℝ) := Iff.rfl

/-- `Filter.atTop` characterization of `Nat.SmoothShiftedPrimesUpToConjectureFor`. -/
theorem smoothShiftedPrimesUpToConjectureFor_iff_eventually {a : ℤ} :
    SmoothShiftedPrimesUpToConjectureFor a ↔ ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (1 - η) ≤ ((smoothShiftedPrimesUpTo a x (x ^ δ)).card : ℝ) := by
  simp only [SmoothShiftedPrimesUpToConjectureFor, Filter.eventually_atTop]
  exact forall₄_congr fun _ _ _ _ ↦ ⟨fun ⟨x₀, _, hx₀⟩ ↦ ⟨x₀, hx₀⟩,
    fun ⟨b, hb⟩ ↦ ⟨max 1 b, le_max_left 1 b, fun x hx ↦ hb x ((le_max_right 1 b).trans hx)⟩⟩

/-- Erdős's global cumulative smooth shifted primes conjecture (`a ≠ 0`). -/
def SmoothShiftedPrimesUpToConjecture : Prop :=
  ∀ a : ℤ, a ≠ 0 → SmoothShiftedPrimesUpToConjectureFor a

/-- Explicit definition of `Nat.SmoothShiftedPrimesUpToConjecture`. -/
theorem smoothShiftedPrimesUpToConjecture_def :
    SmoothShiftedPrimesUpToConjecture = (∀ a : ℤ, a ≠ 0 → SmoothShiftedPrimesUpToConjectureFor a) :=
  rfl

/-- Equivalence characterization of `Nat.SmoothShiftedPrimesUpToConjecture`. -/
@[simp, grind =]
theorem smoothShiftedPrimesUpToConjecture_iff :
    SmoothShiftedPrimesUpToConjecture ↔ ∀ a : ℤ, a ≠ 0 → SmoothShiftedPrimesUpToConjectureFor a :=
  Iff.rfl

/-- Cutoff-and-scale equivalence for `Nat.SmoothShiftedPrimesUpToConjectureFor`
($0 < \delta < \delta_0$ with scaled cutoff $c y$). -/
theorem smoothShiftedPrimesUpToConjectureFor_iff_lt_and_mul {a : ℤ} {δ₀ c : ℝ}
    (hδ₀ : 0 < δ₀) (hc : 0 < c) :
    SmoothShiftedPrimesUpToConjectureFor a ↔ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ η : ℝ, 0 < η →
      ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
        y ^ (1 - η) ≤ ((smoothShiftedPrimesUpTo a (c * y) (y ^ δ)).card : ℝ) := by
  constructor
  · intro h δ hδ _ η hη; set η' : ℝ := min (η / 2) (1 / 2)
    obtain ⟨x₀, _, hx₀⟩ := h (δ / 2) (half_pos hδ) η' (lt_min (half_pos hη) (by norm_num))
    obtain ⟨y₀, hy₀, hsc⟩ := exists_linear_rpow_scaling c (δ / 2) δ η' η hc (half_lt_self hδ)
      (by have : η' ≤ η / 2 := min_le_left _ _; linarith) x₀
    refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩; rcases hsc y hy with ⟨hcy, hz_le, hpow_le⟩
    exact hpow_le.trans ((hx₀ (c * y) hcy).trans
      (Nat.cast_le.mpr (Finset.card_le_card (smoothShiftedPrimesUpTo_mono le_rfl hz_le))))
  · intro h δ hδ η hη; set δ₁ : ℝ := min (δ / 2) (δ₀ / 2); set η' : ℝ := min (η / 2) (1 / 2)
    obtain ⟨y₀, _, hy⟩ := h δ₁ (lt_min (half_pos hδ) (half_pos hδ₀))
      ((min_le_right _ _).trans_lt (half_lt_self hδ₀)) η' (lt_min (half_pos hη) (by norm_num))
    obtain ⟨x₀, hx₀, hsc⟩ := exists_linear_rpow_scaling c⁻¹ δ₁ δ η' η (inv_pos.mpr hc)
      ((min_le_left _ _).trans_lt (half_lt_self hδ))
      (by have : η' ≤ η / 2 := min_le_left _ _; linarith) y₀
    refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩; rcases hsc x hx with ⟨hy_ge, hz_le, hpow_le⟩
    have hcy : c * (c⁻¹ * x) = x := mul_inv_cancel_left₀ hc.ne' x
    exact hpow_le.trans ((hy (c⁻¹ * x) hy_ge).trans
      (Nat.cast_le.mpr (Finset.card_le_card (smoothShiftedPrimesUpTo_mono hcy.le hz_le))))

/-- Dyadic-to-interval scaling: `SmoothShiftedPrimesConjectureFor a` implies an $x^{1 - \eta}$
bound on $|\mathcal{P}_a((c_1 x + c_0, c_2 x], x^\delta)|$ ($2 c_1 \le c_2$, $c_0 \le 0$). -/
theorem SmoothShiftedPrimesConjectureFor.exists_card_smoothShiftedPrimesIoc_ge {a : ℤ}
    (h : SmoothShiftedPrimesConjectureFor a) {c₁ c₂ c₀ δ η : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 2 * c₁ ≤ c₂) (hc₀ : c₀ ≤ 0) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      x ^ (1 - η) ≤ ((smoothShiftedPrimesIoc a (c₁ * x + c₀) (c₂ * x) (x ^ δ)).card : ℝ) := by
  set η' : ℝ := min (η / 2) (1 / 2)
  obtain ⟨t₀, _, ht₀⟩ := h (δ / 2) (half_pos hδ) η' (lt_min (half_pos hη) (by norm_num))
  obtain ⟨x₀, hx₀, hsc⟩ := exists_linear_rpow_scaling c₁ (δ / 2) δ η' η hc₁ (half_lt_self hδ)
    (by have : η' ≤ η / 2 := min_le_left _ _; linarith) t₀
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  rcases hsc x hx with ⟨ht_ge, hz_le, hpow_le⟩
  have hx0 : 0 ≤ x := le_trans zero_le_one (hx₀.trans hx)
  have hsub := smoothShiftedPrimesIoc_mono (a := a) (by linarith : c₁ * x + c₀ ≤ c₁ * x)
    (by nlinarith : 2 * (c₁ * x) ≤ c₂ * x) hz_le
  exact hpow_le.trans ((ht₀ (c₁ * x) ht_ge).trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))

/-- The dyadic conjecture at shift `a` implies the cumulative conjecture at shift `a`. -/
theorem SmoothShiftedPrimesConjectureFor.smoothShiftedPrimesUpToConjectureFor {a : ℤ}
    (h : SmoothShiftedPrimesConjectureFor a) : SmoothShiftedPrimesUpToConjectureFor a := by
  intro δ hδ η hη
  obtain ⟨x₀, hx₀, hx⟩ := h.exists_card_smoothShiftedPrimesIoc_ge
    (c₁ := 1 / 2) (c₂ := 1) (c₀ := 0) (by norm_num) (by norm_num) le_rfl hδ hη
  refine ⟨x₀, hx₀, fun x hxx₀ ↦ (hx x hxx₀).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  simpa only [one_mul] using
    smoothShiftedPrimesIoc_subset_smoothShiftedPrimesUpTo a (1 / 2 * x + 0) (1 * x) (x ^ δ)

/-- Erdős's global dyadic conjecture implies Erdős's global cumulative conjecture. -/
theorem SmoothShiftedPrimesConjecture.smoothShiftedPrimesUpToConjecture
    (h : SmoothShiftedPrimesConjecture) : SmoothShiftedPrimesUpToConjecture :=
  fun a ha ↦ (h a ha).smoothShiftedPrimesUpToConjectureFor

/-- Unconditional validity on $(2x, 5x]$ for $\delta > 1$ via Chebyshev's prime-counting bounds. -/
theorem exists_card_smoothShiftedPrimesIoc_two_five_ge_of_one_lt (a : ℤ) {δ η : ℝ}
    (hδ : 1 < δ) (hη : 0 < η) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      x ^ (1 - η) ≤ ((smoothShiftedPrimesIoc a (2 * x) (5 * x) (x ^ δ)).card : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  set C₁ := Real.log 2 + 8 * (5 : ℝ) ^ (1 / 4 : ℝ) + 8 * (5 : ℝ) ^ (3 / 4 : ℝ)
  obtain ⟨x₁, hx₁, hx_err⟩ := exists_ge_one_mul_rpow_le_rpow (C₁ / (Real.log 2 / 2))
    (by norm_num : (3 / 4 : ℝ) < 1)
  set ε : ℝ := min (η / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hη) (by norm_num)
  set c_main := (Real.log 2 / 2) / ((5 : ℝ) ^ ε / ε)
  have hc_main_pos : 0 < c_main := by positivity
  obtain ⟨x₂, hx₂, hx_pow⟩ := exists_ge_one_mul_rpow_le_rpow c_main⁻¹
    (by have : ε ≤ η / 2 := min_le_left _ _; linarith : 1 - η < 1 - ε)
  obtain ⟨x₃, hx₃, hx_smooth⟩ := exists_ge_one_mul_rpow_le_rpow 6 hδ
  refine ⟨max (max x₁ x₂) (max x₃ (|(a : ℝ)| + 1)),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun x hx ↦ ?_⟩
  have hx_ge₁ : x₁ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx_ge₂ : x₂ ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hx_ge₃ : x₃ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx_abs : |(a : ℝ)| + 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hx1 : 1 ≤ x := hx₁.trans hx_ge₁
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set P : Finset ℕ := (Nat.primesLE ⌊5 * x⌋₊).filter fun p : ℕ ↦ 2 * x < (p : ℝ)
  have htheta_diff : Chebyshev.theta (5 * x) - Chebyshev.theta (2 * x) ≤
      (P.card : ℝ) * Real.log (5 * x) := by
    have hpart : Nat.primesLE ⌊2 * x⌋₊ =
        (Nat.primesLE ⌊5 * x⌋₊).filter (fun p : ℕ ↦ ¬ 2 * x < (p : ℝ)) := by
      ext p; simp only [Nat.mem_primesLE, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨hp2, hp⟩ ↦ ⟨⟨hp2.trans (Nat.floor_mono (by linarith)), hp⟩,
        (Nat.le_floor_iff (by positivity)).mp hp2⟩,
        fun ⟨⟨_, hp⟩, hp2⟩ ↦ ⟨(Nat.le_floor_iff (by positivity)).mpr hp2, hp⟩⟩
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊5 * x⌋₊)
      (fun p : ℕ ↦ 2 * x < (p : ℝ)) (fun p : ℕ ↦ Real.log (p : ℝ))).symm
    rw [← hpart, ← Chebyshev.theta_eq_sum_primesLE (5 * x),
      ← Chebyshev.theta_eq_sum_primesLE (2 * x)] at hsplit
    calc
      Chebyshev.theta (5 * x) - Chebyshev.theta (2 * x) = ∑ p ∈ P, Real.log (p : ℝ) := by linarith
      _ ≤ ∑ _p ∈ P, Real.log (5 * x) := Finset.sum_le_sum fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp5, _⟩
        exact Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp5).pos)
          ((Nat.le_floor_iff (by positivity)).mp (Nat.le_of_mem_primesLE hp5))
      _ = (P.card : ℝ) * Real.log (5 * x) := by simp
  have htheta_lower : (Real.log 2 / 2) * x ≤ Chebyshev.theta (5 * x) - Chebyshev.theta (2 * x) := by
    have hge := Chebyshev.theta_ge' (x := 5 * x) (by linarith)
    have hle := Chebyshev.theta_le_log4_mul_x (x := 2 * x) (by positivity)
    rw [hlog4] at hle
    have hlog_5x_quarter : Real.log (5 * x) ≤ 4 * (5 * x) ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_rpow_div (x := 5 * x) (ε := 1 / 4) (by positivity) (by norm_num)]
    have hlog_5x2 : Real.log (5 * x + 2) ≤ 8 * (5 : ℝ) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
      have hsq : Real.log (5 * x + 2) ≤ 2 * Real.log (5 * x) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (show 5 * x + 2 ≤ (5 * x) ^ (2 : ℕ) by nlinarith)
      have h14 : (5 * x) ^ (1 / 4 : ℝ) ≤ (5 : ℝ) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx_pos.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
          (by positivity)
      linarith
    have hsqrt_mul : Real.sqrt (5 * x) * Real.log (5 * x) ≤
        4 * (5 : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (5 * x) ^ (1 / 2 : ℝ) * Real.log (5 * x)
          ≤ (5 * x) ^ (1 / 2 : ℝ) * (4 * (5 * x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_5x_quarter (by positivity)
        _ = 4 * (5 * x) ^ (3 / 4 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add (by positivity)]; norm_num
        _ = 4 * (5 : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hx_pos.le]; ring
    have hlog2_le : Real.log 2 ≤ Real.log 2 * x ^ (3 / 4 : ℝ) :=
      le_mul_of_one_le_right hlog2_pos.le (Real.one_le_rpow hx1 (by norm_num))
    have herr_bound : C₁ * x ^ (3 / 4 : ℝ) ≤ (Real.log 2 / 2) * x := by
      have h1 := hx_err x hx_ge₁
      rwa [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ (half_pos hlog2_pos), mul_comm x] at h1
    dsimp [C₁] at herr_bound; linarith
  have hcard_P : x ^ (1 - η) ≤ (P.card : ℝ) := by
    have hlog5x_le : Real.log (5 * x) ≤ ((5 : ℝ) ^ ε / ε) * x ^ ε := by
      have h1 := Real.log_le_rpow_div (x := 5 * x) (by positivity) hε_pos
      rwa [Real.mul_rpow (by norm_num) hx_pos.le, mul_div_right_comm] at h1
    have hP_ge : c_main * x ^ (1 - ε) ≤ (P.card : ℝ) := by
      have hmul : (Real.log 2 / 2) * x ^ (1 - ε) * x ^ ε ≤
          ((P.card : ℝ) * ((5 : ℝ) ^ ε / ε)) * x ^ ε := by
        have hx_split : x ^ (1 - ε) * x ^ ε = x := by
          rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        rw [mul_assoc (Real.log 2 / 2), hx_split, mul_assoc (P.card : ℝ)]
        exact (htheta_lower.trans htheta_diff).trans
          (mul_le_mul_of_nonneg_left hlog5x_le (Nat.cast_nonneg _))
      have hcancel := le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hx_pos ε)
      dsimp [c_main]; rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact ((inv_mul_le_iff₀ hc_main_pos).mp (hx_pow x hx_ge₂)).trans hP_ge
  have hP_sub : P ⊆ smoothShiftedPrimesIoc a (2 * x) (5 * x) (x ^ δ) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp5, hp2⟩
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp5
    have hp_le5 : (p : ℝ) ≤ 5 * x :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_mem_primesLE hp5)
    have ha_lt : (a : ℝ) < (p : ℝ) := by linarith [le_abs_self (a : ℝ)]
    have hpa_pos : 0 < (p : ℤ) - a := by have : (a : ℤ) < (p : ℤ) := mod_cast ha_lt; omega
    rw [mem_smoothShiftedPrimesIoc]
    refine ⟨hp_pr, hp2, hp_le5, hpa_pos, fun q hq ↦ ?_⟩
    have hq_real : (q : ℝ) ≤ (((p : ℤ) - a).natAbs : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq))
    have hcast : (((p : ℤ) - a).natAbs : ℤ) = (p : ℤ) - a := Int.natAbs_of_nonneg hpa_pos.le
    have hnat_real : (((p : ℤ) - a).natAbs : ℝ) = (p : ℝ) - (a : ℝ) := by
      rw [← Int.cast_natCast, hcast, Int.cast_sub, Int.cast_natCast]
    have h6x_le : 6 * x ≤ x ^ δ := by simpa only [Real.rpow_one] using hx_smooth x hx_ge₃
    linarith [neg_le_abs (a : ℝ)]
  exact hcard_P.trans (Nat.cast_le.mpr (Finset.card_le_card hP_sub))

/-- Unconditional validity up to $x$ for $\delta > 1$. -/
theorem exists_card_smoothShiftedPrimesUpTo_ge_of_one_lt (a : ℤ) {δ η : ℝ}
    (hδ : 1 < δ) (hη : 0 < η) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      x ^ (1 - η) ≤ ((smoothShiftedPrimesUpTo a x (x ^ δ)).card : ℝ) := by
  set δ' : ℝ := (1 + δ) / 2; set η' : ℝ := min (η / 2) (1 / 2)
  have hη' : 0 < η' := lt_min (half_pos hη) (by norm_num)
  obtain ⟨y₀, _, hy⟩ := exists_card_smoothShiftedPrimesIoc_two_five_ge_of_one_lt a
    (by dsimp [δ']; linarith : 1 < δ') hη'
  obtain ⟨x₀, hx₀, hsc⟩ := exists_linear_rpow_scaling (1 / 5) δ' δ η' η (by norm_num)
    (by dsimp [δ']; linarith) (by have : η' ≤ η / 2 := min_le_left _ _; linarith) y₀
  refine ⟨max x₀ 5, le_trans hx₀ (le_max_left _ _), fun x hx ↦ ?_⟩
  rcases hsc x (le_trans (le_max_left _ _) hx) with ⟨hy_ge, hz_le, hpow_le⟩
  have hx0 : 0 ≤ x := le_trans zero_le_one (hx₀.trans (le_trans (le_max_left _ _) hx))
  have hsub := (smoothShiftedPrimesIoc_subset_smoothShiftedPrimesUpTo a (2 * (1 / 5 * x))
    (5 * (1 / 5 * x)) ((1 / 5 * x) ^ δ')).trans
    (smoothShiftedPrimesUpTo_mono (X₂ := x) (by linarith) hz_le)
  exact hpow_le.trans ((hy (1 / 5 * x) hy_ge).trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))

/-- Sharpness of $a \ne 0$: the cumulative smooth shifted primes conjecture fails at $a = 0$. -/
theorem not_smoothShiftedPrimesUpToConjectureFor_zero :
    ¬ SmoothShiftedPrimesUpToConjectureFor 0 := by
  intro h
  obtain ⟨x₀, _, hx⟩ := h (1 / 4) (by norm_num) (1 / 4) (by norm_num)
  set x := max x₀ 2
  have hx2 : (2 : ℝ) ≤ x := le_max_right _ _
  have hcard := hx x (le_max_left _ _)
  have hsub : smoothShiftedPrimesUpTo 0 x (x ^ (1 / 4 : ℝ)) ⊆ Finset.Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊ := by
    intro p hp; rw [mem_smoothShiftedPrimesUpTo] at hp
    have hnat : ((p : ℤ) - 0).natAbs = p := by omega
    have hp_mem : p ∈ ((p : ℤ) - 0).natAbs.primeFactors := by
      rw [hnat]; exact Nat.mem_primeFactors.mpr ⟨hp.1, dvd_rfl, hp.1.ne_zero⟩
    exact Finset.mem_Icc.mpr
      ⟨hp.1.one_le, (Nat.le_floor_iff (by positivity)).mpr (hp.2.2.2 p hp_mem)⟩
  have hcard_le : ((smoothShiftedPrimesUpTo 0 x (x ^ (1 / 4 : ℝ))).card : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa using Nat.floor_le (by positivity : 0 ≤ x ^ (1 / 4 : ℝ)))
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < x)
    (by norm_num : (1 / 4 : ℝ) < 1 - 1 / 4)]

/-- Sharpness of $a \ne 0$: the dyadic smooth shifted primes conjecture fails at $a = 0$. -/
theorem not_smoothShiftedPrimesConjectureFor_zero : ¬ SmoothShiftedPrimesConjectureFor 0 :=
  fun h ↦ not_smoothShiftedPrimesUpToConjectureFor_zero h.smoothShiftedPrimesUpToConjectureFor

end SmoothShiftedPrimesConjectures

/-! ### Coprime Equal-Divisor-Sum Pairs and Erdős Problem #824 -/

section EqualSigmaCoprimePairs

/-- The finite set $\mathcal{H}(n)$ of ordered coprime pairs $(a, b)$ with $1 \le a < b < n$ and
$\sigma_1(a) = \sigma_1(b)$. -/
def equalSigmaCoprimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter fun p ↦
    p.1 < p.2 ∧ p.1.Coprime p.2 ∧ ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2

/-- Explicit definition of `Nat.equalSigmaCoprimePairs`. -/
theorem equalSigmaCoprimePairs_def (n : ℕ) :
    equalSigmaCoprimePairs n = (Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter fun p ↦
      p.1 < p.2 ∧ p.1.Coprime p.2 ∧
        ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2 := rfl

/-- Membership characterization of `Nat.equalSigmaCoprimePairs`. -/
@[simp, grind =]
theorem mem_equalSigmaCoprimePairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ equalSigmaCoprimePairs n ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < n ∧ p.1.Coprime p.2 ∧
      ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2 := by
  simp only [equalSigmaCoprimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  exact ⟨fun ⟨⟨⟨ha1, _⟩, ⟨_, hbn⟩⟩, hab, hcop, hsig⟩ ↦ ⟨ha1, hab, hbn, hcop, hsig⟩,
    fun ⟨ha1, hab, hbn, hcop, hsig⟩ ↦ ⟨⟨⟨ha1, by omega⟩, ⟨by omega, hbn⟩⟩, hab, hcop, hsig⟩⟩

/-- The count $h(n) = |\mathcal{H}(n)|$ of coprime pairs $(a, b)$ with $1 \le a < b < n$ and
$\sigma_1(a) = \sigma_1(b)$. -/
def equalSigmaCoprimeCount (n : ℕ) : ℕ := (equalSigmaCoprimePairs n).card

/-- Explicit definition of `Nat.equalSigmaCoprimeCount`. -/
theorem equalSigmaCoprimeCount_def (n : ℕ) :
    equalSigmaCoprimeCount n = (equalSigmaCoprimePairs n).card := rfl

/-- The finite set $\mathcal{H}(x)$ of ordered coprime pairs $(a, b)$ with $1 \le a < b < x$
($x \in \mathbb{R}$) and $\sigma_1(a) = \sigma_1(b)$. -/
noncomputable def equalSigmaCoprimePairsReal (x : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 ⌈x⌉₊ ×ˢ Finset.Ico 1 ⌈x⌉₊).filter fun p ↦
    p.1 < p.2 ∧ (p.2 : ℝ) < x ∧ p.1.Coprime p.2 ∧
      ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2

/-- Explicit definition of `Nat.equalSigmaCoprimePairsReal`. -/
theorem equalSigmaCoprimePairsReal_def (x : ℝ) :
    equalSigmaCoprimePairsReal x = (Finset.Ico 1 ⌈x⌉₊ ×ˢ Finset.Ico 1 ⌈x⌉₊).filter fun p ↦
      p.1 < p.2 ∧ (p.2 : ℝ) < x ∧ p.1.Coprime p.2 ∧
        ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2 := rfl

/-- Membership characterization of `Nat.equalSigmaCoprimePairsReal`. -/
@[simp, grind =]
theorem mem_equalSigmaCoprimePairsReal {x : ℝ} {p : ℕ × ℕ} :
    p ∈ equalSigmaCoprimePairsReal x ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ (p.2 : ℝ) < x ∧ p.1.Coprime p.2 ∧
      ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2 := by
  simp only [equalSigmaCoprimePairsReal, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  refine ⟨fun ⟨⟨⟨ha1, _⟩, _⟩, hab, hbx, hcop, hsig⟩ ↦ ⟨ha1, hab, hbx, hcop, hsig⟩,
    fun ⟨ha1, hab, hbx, hcop, hsig⟩ ↦ ?_⟩
  have hb_ceil : p.2 < ⌈x⌉₊ := Nat.lt_ceil.mpr hbx
  exact ⟨⟨⟨ha1, by omega⟩, ⟨by omega, hb_ceil⟩⟩, hab, hbx, hcop, hsig⟩

/-- The count $h(x) = |\mathcal{H}(x)|$ of coprime pairs $(a, b)$ with $1 \le a < b < x$ and
$\sigma_1(a) = \sigma_1(b)$. -/
noncomputable def equalSigmaCoprimeCountReal (x : ℝ) : ℕ := (equalSigmaCoprimePairsReal x).card

/-- Explicit definition of `Nat.equalSigmaCoprimeCountReal`. -/
theorem equalSigmaCoprimeCountReal_def (x : ℝ) :
    equalSigmaCoprimeCountReal x = (equalSigmaCoprimePairsReal x).card := rfl

/-- Set-cardinality (`Set.ncard`) expression for `Nat.equalSigmaCoprimeCountReal`. -/
theorem equalSigmaCoprimeCountReal_eq_ncard (x : ℝ) :
    equalSigmaCoprimeCountReal x =
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ (p.2 : ℝ) < x ∧ p.1.Coprime p.2 ∧
        ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2}.ncard := by
  have hcoe : ((equalSigmaCoprimePairsReal x : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) =
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ (p.2 : ℝ) < x ∧ p.1.Coprime p.2 ∧
        ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2} := by ext p; simp
  rw [equalSigmaCoprimeCountReal, ← Set.ncard_coe_finset, hcoe]

/-- The finite set $\mathcal{H}^{\mathrm{sf}}(n)$ of ordered squarefree coprime pairs $(a, b)$ with
$1 \le a < b < n$ and $\sigma_1(a) = \sigma_1(b)$. -/
def squarefreeEqualSigmaCoprimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (equalSigmaCoprimePairs n).filter fun p ↦ Squarefree p.1 ∧ Squarefree p.2

/-- Explicit definition of `Nat.squarefreeEqualSigmaCoprimePairs`. -/
theorem squarefreeEqualSigmaCoprimePairs_def (n : ℕ) :
    squarefreeEqualSigmaCoprimePairs n =
      (equalSigmaCoprimePairs n).filter fun p ↦ Squarefree p.1 ∧ Squarefree p.2 := rfl

/-- Membership characterization of `Nat.squarefreeEqualSigmaCoprimePairs`. -/
@[simp, grind =]
theorem mem_squarefreeEqualSigmaCoprimePairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ squarefreeEqualSigmaCoprimePairs n ↔
      (1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < n ∧ p.1.Coprime p.2 ∧
        ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2) ∧
        Squarefree p.1 ∧ Squarefree p.2 := by simp [squarefreeEqualSigmaCoprimePairs]

/-- The count $h^{\mathrm{sf}}(n) = |\mathcal{H}^{\mathrm{sf}}(n)|$. -/
def squarefreeEqualSigmaCoprimeCount (n : ℕ) : ℕ := (squarefreeEqualSigmaCoprimePairs n).card

/-- Explicit definition of `Nat.squarefreeEqualSigmaCoprimeCount`. -/
theorem squarefreeEqualSigmaCoprimeCount_def (n : ℕ) :
    squarefreeEqualSigmaCoprimeCount n = (squarefreeEqualSigmaCoprimePairs n).card := rfl

/-- The finite set $\mathcal{H}^{\mathrm{sf}}(x)$ of ordered squarefree coprime pairs $(a, b)$ with
$1 \le a < b < x$ ($x \in \mathbb{R}$) and $\sigma_1(a) = \sigma_1(b)$. -/
noncomputable def squarefreeEqualSigmaCoprimePairsReal (x : ℝ) : Finset (ℕ × ℕ) :=
  (equalSigmaCoprimePairsReal x).filter fun p ↦ Squarefree p.1 ∧ Squarefree p.2

/-- Explicit definition of `Nat.squarefreeEqualSigmaCoprimePairsReal`. -/
theorem squarefreeEqualSigmaCoprimePairsReal_def (x : ℝ) :
    squarefreeEqualSigmaCoprimePairsReal x =
      (equalSigmaCoprimePairsReal x).filter fun p ↦ Squarefree p.1 ∧ Squarefree p.2 := rfl

/-- Membership characterization of `Nat.squarefreeEqualSigmaCoprimePairsReal`. -/
@[simp, grind =]
theorem mem_squarefreeEqualSigmaCoprimePairsReal {x : ℝ} {p : ℕ × ℕ} :
    p ∈ squarefreeEqualSigmaCoprimePairsReal x ↔
      (1 ≤ p.1 ∧ p.1 < p.2 ∧ (p.2 : ℝ) < x ∧ p.1.Coprime p.2 ∧
        ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2) ∧
        Squarefree p.1 ∧ Squarefree p.2 := by simp [squarefreeEqualSigmaCoprimePairsReal]

/-- The count $h^{\mathrm{sf}}(x) = |\mathcal{H}^{\mathrm{sf}}(x)|$. -/
noncomputable def squarefreeEqualSigmaCoprimeCountReal (x : ℝ) : ℕ :=
  (squarefreeEqualSigmaCoprimePairsReal x).card

/-- Explicit definition of `Nat.squarefreeEqualSigmaCoprimeCountReal`. -/
theorem squarefreeEqualSigmaCoprimeCountReal_def (x : ℝ) :
    squarefreeEqualSigmaCoprimeCountReal x = (squarefreeEqualSigmaCoprimePairsReal x).card := rfl

/-- Ceiling reduction: $\mathcal{H}(x) = \mathcal{H}(\lceil x \rceil_+)$ for $x \in \mathbb{R}$. -/
theorem equalSigmaCoprimePairsReal_eq_ceil (x : ℝ) :
    equalSigmaCoprimePairsReal x = equalSigmaCoprimePairs ⌈x⌉₊ := by ext p; simp [Nat.lt_ceil]

/-- Ceiling reduction for the pair count: $h(x) = h(\lceil x \rceil_+)$. -/
theorem equalSigmaCoprimeCountReal_eq_ceil (x : ℝ) :
    equalSigmaCoprimeCountReal x = equalSigmaCoprimeCount ⌈x⌉₊ := by
  rw [equalSigmaCoprimeCountReal, equalSigmaCoprimeCount, equalSigmaCoprimePairsReal_eq_ceil]

/-- Ceiling reduction for `Nat.squarefreeEqualSigmaCoprimePairsReal` to `⌈x⌉₊`. -/
theorem squarefreeEqualSigmaCoprimePairsReal_eq_ceil (x : ℝ) :
    squarefreeEqualSigmaCoprimePairsReal x = squarefreeEqualSigmaCoprimePairs ⌈x⌉₊ := by
  rw [squarefreeEqualSigmaCoprimePairsReal, squarefreeEqualSigmaCoprimePairs,
    equalSigmaCoprimePairsReal_eq_ceil]

/-- Ceiling reduction for `Nat.squarefreeEqualSigmaCoprimeCountReal` to `⌈x⌉₊`. -/
theorem squarefreeEqualSigmaCoprimeCountReal_eq_ceil (x : ℝ) :
    squarefreeEqualSigmaCoprimeCountReal x = squarefreeEqualSigmaCoprimeCount ⌈x⌉₊ := by
  rw [squarefreeEqualSigmaCoprimeCountReal, squarefreeEqualSigmaCoprimeCount,
    squarefreeEqualSigmaCoprimePairsReal_eq_ceil]

/-- Agreement of real and integer pair counts at $x = n \in \mathbb{N}$. -/
@[simp, grind =]
theorem equalSigmaCoprimeCountReal_natCast (n : ℕ) :
    equalSigmaCoprimeCountReal n = equalSigmaCoprimeCount n := by
  simp only [equalSigmaCoprimeCountReal_eq_ceil, Nat.ceil_natCast]

/-- Agreement of real and integer squarefree pair counts at $x = n \in \mathbb{N}$. -/
@[simp, grind =] theorem squarefreeEqualSigmaCoprimeCountReal_natCast (n : ℕ) :
    squarefreeEqualSigmaCoprimeCountReal n = squarefreeEqualSigmaCoprimeCount n := by
  simp only [squarefreeEqualSigmaCoprimeCountReal_eq_ceil, Nat.ceil_natCast]

/-- Inclusion bound: $h^{\mathrm{sf}}(n) \le h(n)$. -/
theorem squarefreeEqualSigmaCoprimeCount_le (n : ℕ) :
    squarefreeEqualSigmaCoprimeCount n ≤ equalSigmaCoprimeCount n := Finset.card_filter_le _ _

/-- Inclusion bound at real cutoffs: $h^{\mathrm{sf}}(x) \le h(x)$. -/
theorem squarefreeEqualSigmaCoprimeCountReal_le (x : ℝ) :
    squarefreeEqualSigmaCoprimeCountReal x ≤ equalSigmaCoprimeCountReal x :=
  Finset.card_filter_le _ _

/-- Monotonicity of `Nat.equalSigmaCoprimePairs` in `n`. -/
theorem equalSigmaCoprimePairs_mono {m n : ℕ} (hmn : m ≤ n) :
    equalSigmaCoprimePairs m ⊆ equalSigmaCoprimePairs n := fun _ hp ↦ by
  rw [mem_equalSigmaCoprimePairs] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans_le hmn, hp.2.2.2.1, hp.2.2.2.2⟩

/-- Monotonicity of `Nat.equalSigmaCoprimeCount` in `n`. -/
theorem equalSigmaCoprimeCount_mono : Monotone equalSigmaCoprimeCount :=
  fun _ _ hmn ↦ Finset.card_le_card (equalSigmaCoprimePairs_mono hmn)

/-- Monotonicity of `Nat.squarefreeEqualSigmaCoprimePairs` in `n`. -/
theorem squarefreeEqualSigmaCoprimePairs_mono {m n : ℕ} (hmn : m ≤ n) :
    squarefreeEqualSigmaCoprimePairs m ⊆ squarefreeEqualSigmaCoprimePairs n :=
  Finset.filter_subset_filter _ (equalSigmaCoprimePairs_mono hmn)

/-- Monotonicity of `Nat.squarefreeEqualSigmaCoprimeCount` in `n`. -/
theorem squarefreeEqualSigmaCoprimeCount_mono : Monotone squarefreeEqualSigmaCoprimeCount :=
  fun _ _ hmn ↦ Finset.card_le_card (squarefreeEqualSigmaCoprimePairs_mono hmn)

/-- Monotonicity of `Nat.equalSigmaCoprimePairsReal` in `x`. -/
theorem equalSigmaCoprimePairsReal_mono {x y : ℝ} (hxy : x ≤ y) :
    equalSigmaCoprimePairsReal x ⊆ equalSigmaCoprimePairsReal y := by
  simpa only [equalSigmaCoprimePairsReal_eq_ceil] using
    equalSigmaCoprimePairs_mono (Nat.ceil_mono hxy)

/-- Monotonicity of `Nat.equalSigmaCoprimeCountReal` in `x`. -/
theorem equalSigmaCoprimeCountReal_mono : Monotone equalSigmaCoprimeCountReal :=
  fun _ _ hxy ↦ Finset.card_le_card (equalSigmaCoprimePairsReal_mono hxy)

/-- Monotonicity of `Nat.squarefreeEqualSigmaCoprimePairsReal` in `x`. -/
theorem squarefreeEqualSigmaCoprimePairsReal_mono {x y : ℝ} (hxy : x ≤ y) :
    squarefreeEqualSigmaCoprimePairsReal x ⊆ squarefreeEqualSigmaCoprimePairsReal y :=
  Finset.filter_subset_filter _ (equalSigmaCoprimePairsReal_mono hxy)

/-- Monotonicity of `Nat.squarefreeEqualSigmaCoprimeCountReal` in `x`. -/
theorem squarefreeEqualSigmaCoprimeCountReal_mono : Monotone squarefreeEqualSigmaCoprimeCountReal :=
  fun _ _ hxy ↦ Finset.card_le_card (squarefreeEqualSigmaCoprimePairsReal_mono hxy)

private lemma equalSigmaCoprimeCount_le_pred_sq (n : ℕ) : equalSigmaCoprimeCount n ≤ (n - 1) ^ 2 :=
  (Finset.card_filter_le _ _).trans_eq (by simp [sq])

/-- Strict quadratic upper bound at integer cutoffs: $h(n) < n^2$ for all $n \ge 1$. -/
theorem equalSigmaCoprimeCount_lt_sq {n : ℕ} (hn : 1 ≤ n) : equalSigmaCoprimeCount n < n ^ 2 :=
  (equalSigmaCoprimeCount_le_pred_sq n).trans_lt (Nat.pow_lt_pow_left (by omega) two_ne_zero)

/-- Strict quadratic upper bound at real cutoffs: $h(x) < x^2$ for all $x > 0$. -/
theorem cast_equalSigmaCoprimeCountReal_lt_sq {x : ℝ} (hx : 0 < x) :
    (equalSigmaCoprimeCountReal x : ℝ) < x ^ 2 := by
  rw [equalSigmaCoprimeCountReal_eq_ceil]
  have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hpred_lt : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
    by_contra! hle; have := Nat.ceil_le.mpr hle; omega
  have hle_sq : (equalSigmaCoprimeCount ⌈x⌉₊ : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast equalSigmaCoprimeCount_le_pred_sq ⌈x⌉₊
  exact hle_sq.trans_lt (pow_lt_pow_left₀ hpred_lt (Nat.cast_nonneg _) two_ne_zero)

/-- Exact evaluation $h(11) = 0$: $\sigma_1(1), \dots, \sigma_1(10)$ are pairwise distinct. -/
theorem equalSigmaCoprimeCount_eleven : equalSigmaCoprimeCount 11 = 0 := by decide

/-- Exact evaluation $h(12) = 1$, witnessed by $(6, 11)$ ($\sigma_1(6) = \sigma_1(11) = 12$). -/
theorem equalSigmaCoprimeCount_twelve : equalSigmaCoprimeCount 12 = 1 := by decide

private lemma one_le_equalSigmaCoprimeCountReal {x : ℝ} (hx : 12 ≤ x) :
    1 ≤ equalSigmaCoprimeCountReal x := by
  have h12 : ((12 : ℕ) : ℝ) ≤ x := by norm_num; exact hx
  have hceil : 12 ≤ ⌈x⌉₊ := by simpa only [Nat.ceil_natCast] using Nat.ceil_mono h12
  rw [equalSigmaCoprimeCountReal_eq_ceil, ← equalSigmaCoprimeCount_twelve]
  exact equalSigmaCoprimeCount_mono hceil

/-- For $n \ge 12$, $(6, 11) \in \mathcal{H}^{\mathrm{sf}}(n)$ with $\sigma_1(6) = 12$. -/
theorem mem_squarefreeEqualSigmaCoprimePairs_six_eleven {n : ℕ} (hn : 12 ≤ n) :
    (6, 11) ∈ squarefreeEqualSigmaCoprimePairs n := by
  rw [mem_squarefreeEqualSigmaCoprimePairs]
  refine ⟨⟨by omega, by omega, by omega, by decide, by decide⟩, ?_,
    (by decide : Nat.Prime 11).squarefree⟩
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

/-- For $n \ge 16$, $(14, 15) \in \mathcal{H}^{\mathrm{sf}}(n)$ with $\sigma_1(14) = 24$. -/
theorem mem_squarefreeEqualSigmaCoprimePairs_fourteen_fifteen {n : ℕ} (hn : 16 ≤ n) :
    (14, 15) ∈ squarefreeEqualSigmaCoprimePairs n := by
  rw [mem_squarefreeEqualSigmaCoprimePairs]
  exact ⟨⟨by omega, by omega, by omega, by decide, by decide⟩,
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 7)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 7).squarefree⟩,
    (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩⟩

/-- For $n \ge 26$, $(16, 25) \in \mathcal{H}(n)$ ($\sigma_1(16) = \sigma_1(25) = 31$). -/
theorem mem_equalSigmaCoprimePairs_sixteen_twentyFive {n : ℕ} (hn : 26 ≤ n) :
    (16, 25) ∈ equalSigmaCoprimePairs n := by
  rw [mem_equalSigmaCoprimePairs]
  exact ⟨by omega, by omega, by omega, by decide, by decide⟩

/-- Separation: $(16, 25) \notin \mathcal{H}^{\mathrm{sf}}(n)$ for all $n \in \mathbb{N}$. -/
theorem not_mem_squarefreeEqualSigmaCoprimePairs_sixteen_twentyFive (n : ℕ) :
    (16, 25) ∉ squarefreeEqualSigmaCoprimePairs n := by
  rw [mem_squarefreeEqualSigmaCoprimePairs]; rintro ⟨_, h16, _⟩
  exact absurd (h16 2 (by decide)) (by decide)

/-- **Erdős Problem #824**: for every $\varepsilon > 0$, there exists $X \in \mathbb{R}$ such that
$h(x) > x^{2 - \varepsilon}$ for all $x \ge X$. -/
def ErdosProblem824 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x ^ (2 - ε) < (equalSigmaCoprimeCountReal x : ℝ)

/-- Explicit definition of `Nat.ErdosProblem824`. -/
theorem erdosProblem824_def :
    ErdosProblem824 = (∀ ε : ℝ, 0 < ε →
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x ^ (2 - ε) < (equalSigmaCoprimeCountReal x : ℝ)) := rfl

/-- Equivalence characterization of `Nat.ErdosProblem824`. -/
@[simp, grind =]
theorem erdosProblem824_iff :
    ErdosProblem824 ↔ ∀ ε : ℝ, 0 < ε →
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x ^ (2 - ε) < (equalSigmaCoprimeCountReal x : ℝ) := Iff.rfl

/-- `Filter.atTop` characterization of `Nat.ErdosProblem824`. -/
theorem erdosProblem824_iff_eventually :
    ErdosProblem824 ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in Filter.atTop, x ^ (2 - ε) < (equalSigmaCoprimeCountReal x : ℝ) := by
  simp only [ErdosProblem824, Filter.eventually_atTop]

/-- Equivalence between `Nat.ErdosProblem824` and its integer-cutoff formulation. -/
theorem erdosProblem824_iff_nat :
    ErdosProblem824 ↔ ∀ ε : ℝ, 0 < ε →
      ∃ X : ℝ, ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) ^ (2 - ε) < (equalSigmaCoprimeCount n : ℝ) := by
  constructor
  · intro h ε hε; obtain ⟨X, hX⟩ := h ε hε
    exact ⟨X, fun n hn ↦ by simpa only [equalSigmaCoprimeCountReal_natCast] using hX n hn⟩
  · intro h ε hε; set ε' := min (ε / 2) 1
    obtain ⟨X₀, hX₀⟩ := h ε' (lt_min (half_pos hε) one_pos)
    obtain ⟨x₁, _, hx_pow⟩ := exists_ge_one_mul_rpow_le_rpow ((2 : ℝ) ^ (2 - ε'))
      (by have : ε' ≤ ε / 2 := min_le_left _ _; linarith : 2 - ε < 2 - ε')
    refine ⟨max (max x₁ 2) (X₀ + 1), fun x hx ↦ ?_⟩
    have hx_ge₁ : x₁ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
    have hxX₀ : X₀ + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hn_gt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have hpow_le : x ^ (2 - ε) ≤ (⌊x⌋₊ : ℝ) ^ (2 - ε') := by
      have h1 := hx_pow x hx_ge₁
      have h2_rpow : (2 : ℝ) ^ (2 - ε') * (x / 2) ^ (2 - ε') = x ^ (2 - ε') := by
        rw [← Real.mul_rpow two_pos.le (by positivity)]; ring_nf
      rw [← h2_rpow] at h1
      exact (le_of_mul_le_mul_left h1 (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith)
          (by have : ε' ≤ 1 := min_le_right _ _; linarith))
    have hmono : (equalSigmaCoprimeCount ⌊x⌋₊ : ℝ) ≤ (equalSigmaCoprimeCountReal x : ℝ) := by
      rw [equalSigmaCoprimeCountReal_eq_ceil]
      exact Nat.cast_le.mpr (equalSigmaCoprimeCount_mono (Nat.floor_le_ceil x))
    exact (hpow_le.trans_lt (hX₀ ⌊x⌋₊ (by linarith))).trans_le hmono

/-- Equivalence between `Nat.ErdosProblem824` and $\lim_{x \to \infty} (\log h(x) / \log x) = 2$. -/
theorem erdosProblem824_iff_tendsto_log_div_log :
    ErdosProblem824 ↔
      Filter.Tendsto (fun x : ℝ ↦ Real.log (equalSigmaCoprimeCountReal x) / Real.log x)
        Filter.atTop (nhds 2) := by
  rw [tendsto_order]; constructor
  · refine fun h ↦ ⟨fun a ha ↦ Filter.eventually_atTop.mpr ?_,
      fun b hb ↦ Filter.eventually_atTop.mpr ⟨12, fun x hx ↦ ?_⟩⟩
    · obtain ⟨X, hX⟩ := h (2 - a) (sub_pos.mpr ha)
      refine ⟨max X 2, fun x hx ↦ ?_⟩
      have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
      have hx_pos : 0 < x := by linarith
      have hlt := hX x (le_trans (le_max_left _ _) hx)
      rw [show 2 - (2 - a) = a by ring] at hlt
      rw [lt_div_iff₀ (Real.log_pos (by linarith))]
      simpa only [Real.log_rpow hx_pos, mul_comm] using
        Real.log_lt_log (Real.rpow_pos_of_pos hx_pos a) hlt
    · have hpos : (0 : ℝ) < equalSigmaCoprimeCountReal x :=
        Nat.cast_pos.mpr (one_le_equalSigmaCoprimeCountReal hx)
      have hlog_lt : Real.log (equalSigmaCoprimeCountReal x) < 2 * Real.log x := by
        simpa only [Real.log_pow, Nat.cast_ofNat] using
          Real.log_lt_log hpos (cast_equalSigmaCoprimeCountReal_lt_sq (by linarith))
      exact ((div_lt_iff₀ (Real.log_pos (by linarith))).mpr hlog_lt).trans hb
  · rintro ⟨hlow, _⟩ ε hε
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlow (2 - ε) (by linarith))
    refine ⟨max X₀ 12, fun x hx ↦ ?_⟩
    have hx12 : (12 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hx_pos : 0 < x := by linarith
    have hpos : (0 : ℝ) < equalSigmaCoprimeCountReal x :=
      Nat.cast_pos.mpr (one_le_equalSigmaCoprimeCountReal hx12)
    have hdiv := hX₀ x (le_trans (le_max_left _ _) hx)
    rw [lt_div_iff₀ (Real.log_pos (by linarith))] at hdiv
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr (by linarith)

end EqualSigmaCoprimePairs

end Nat
