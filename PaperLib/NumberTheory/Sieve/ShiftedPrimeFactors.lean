module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac

import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Large Prime Factors of Shifted Primes

This module defines the counting finset `Nat.shiftedPrimeLargeFactorFinset`, counting function
`Nat.shiftedPrimeLargeFactorCount`, and density predicate `Nat.HasShiftedPrimeLargeFactor` for
primes $p \le x$ whose shifted value $p - 1$ has greatest prime factor $P^+(p - 1) \ge p^\alpha$.

It establishes:
1. Monotonicity in the cutoff $x$, antitonicity in the exponent $\alpha$, and membership
   characterizations for the counting finset and predicate.
2. An unconditional, elementary base case `Nat.hasShiftedPrimeLargeFactor_inv_hundred` proved
   under standard Lean axioms showing that `Nat.HasShiftedPrimeLargeFactor (1 / 100)` holds
   (via Chebyshev's lower bound on $\theta(x)$, the Brun--Titchmarsh inequality, Mertens' first sum
   inequality, and the prime-power logarithmic defect).
3. Hypothesis-sharpness counterexamples proving that `Nat.HasShiftedPrimeLargeFactor α` fails
   for every $\alpha \ge 1$ and that the uniform lower bound cannot start at $X_0 = 2$ for any
   $\alpha > 0$.

## Main declarations

- `Nat.shiftedPrimeLargeFactorFinset`, `Nat.shiftedPrimeLargeFactorFinset_def`,
  `Nat.mem_shiftedPrimeLargeFactorFinset_iff`
- `Nat.shiftedPrimeLargeFactorCount`, `Nat.shiftedPrimeLargeFactorCount_def`
- `Nat.HasShiftedPrimeLargeFactor`, `Nat.hasShiftedPrimeLargeFactor_iff`
- `Nat.shiftedPrimeLargeFactorFinset_mono_left`, `Nat.shiftedPrimeLargeFactorCount_mono_left`,
  `Nat.shiftedPrimeLargeFactorFinset_anti_right`, `Nat.shiftedPrimeLargeFactorCount_anti_right`,
  `Nat.HasShiftedPrimeLargeFactor.anti`
- `Nat.hasShiftedPrimeLargeFactor_inv_hundred`, `Nat.hasShiftedPrimeLargeFactor_of_le_inv_hundred`
- `Nat.shiftedPrimeLargeFactorFinset_eq_empty_of_one_le`,
  `Nat.not_hasShiftedPrimeLargeFactor_of_one_le`,
  `Nat.shiftedPrimeLargeFactorCount_two_eq_zero`,
  `Nat.not_forall_ge_two_shiftedPrimeLargeFactorCount`

## References

* Dragos Ghioca, Alina Ostafe, Sina Saleh, Igor E. Shparlinski, *On sparsity of representations
  of polynomials as linear combinations of exponential functions*, arXiv:2102.01949 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open scoped ArithmeticFunction.vonMangoldt

/-! ### 1. Definitions and Basic API -/

/-- The finite set of primes $p \le \lfloor x \rfloor_+$ whose shifted value $p - 1$ has greatest
prime factor satisfying $p^\alpha \le P^+(p - 1)$. -/
noncomputable def shiftedPrimeLargeFactorFinset (x α : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ^ α ≤ ((p - 1).maxPrimeFac : ℝ)

/-- Definitional unfolding of `Nat.shiftedPrimeLargeFactorFinset`. -/
theorem shiftedPrimeLargeFactorFinset_def (x α : ℝ) :
    shiftedPrimeLargeFactorFinset x α =
      (Finset.Icc 2 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ^ α ≤ ((p - 1).maxPrimeFac : ℝ) := by
  rfl

/-- Membership characterization for `Nat.shiftedPrimeLargeFactorFinset`. -/
@[simp, grind =]
theorem mem_shiftedPrimeLargeFactorFinset_iff {x α : ℝ} {p : ℕ} :
    p ∈ shiftedPrimeLargeFactorFinset x α ↔
      p.Prime ∧ (p : ℝ) ≤ x ∧ (p : ℝ) ^ α ≤ ((p - 1).maxPrimeFac : ℝ) := by
  rw [shiftedPrimeLargeFactorFinset_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpx⟩, hp, hpow⟩
    have hx0 : 0 ≤ x := by
      by_contra hlt
      rw [Nat.floor_of_nonpos (not_le.mp hlt).le] at hpx
      have := hp.two_le
      omega
    exact ⟨hp, (Nat.le_floor_iff hx0).mp hpx, hpow⟩
  · rintro ⟨hp, hpx, hpow⟩
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg p) hpx
    exact ⟨⟨hp.two_le, (Nat.le_floor_iff hx0).mpr hpx⟩, hp, hpow⟩

/-- The number of primes $p \le \lfloor x \rfloor_+$ with $P^+(p - 1) \ge p^\alpha$. -/
noncomputable def shiftedPrimeLargeFactorCount (x α : ℝ) : ℕ :=
  (shiftedPrimeLargeFactorFinset x α).card

/-- Definitional unfolding of `Nat.shiftedPrimeLargeFactorCount`. -/
theorem shiftedPrimeLargeFactorCount_def (x α : ℝ) :
    shiftedPrimeLargeFactorCount x α = (shiftedPrimeLargeFactorFinset x α).card := by
  rfl

/-- Predicate asserting that a positive proportion of primes $p \le x$ satisfy
$P^+(p - 1) \ge p^\alpha$: there exist $c > 0$ and $X_0 \ge 2$ such that
$c \, x / \log x \le \#\{p \le x : p \text{ prime},\; P^+(p - 1) \ge p^\alpha\}$ for all
$x \ge X_0$. -/
def HasShiftedPrimeLargeFactor (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ X₀ : ℝ, 2 ≤ X₀ ∧
    ∀ x : ℝ, X₀ ≤ x → c * (x / Real.log x) ≤ (shiftedPrimeLargeFactorCount x α : ℝ)

/-- Unfolding characterization of `Nat.HasShiftedPrimeLargeFactor`. -/
@[grind =]
theorem hasShiftedPrimeLargeFactor_iff {α : ℝ} :
    HasShiftedPrimeLargeFactor α ↔
      ∃ c > (0 : ℝ), ∃ X₀ : ℝ, 2 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x → c * (x / Real.log x) ≤ (shiftedPrimeLargeFactorCount x α : ℝ) :=
  Iff.rfl

/-- Monotonicity of `Nat.shiftedPrimeLargeFactorFinset` in the cutoff $x$. -/
theorem shiftedPrimeLargeFactorFinset_mono_left {x₁ x₂ α : ℝ} (hx : x₁ ≤ x₂) :
    shiftedPrimeLargeFactorFinset x₁ α ⊆ shiftedPrimeLargeFactorFinset x₂ α := by
  intro p hp
  rw [mem_shiftedPrimeLargeFactorFinset_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hx, hp.2.2⟩

/-- Monotonicity of `Nat.shiftedPrimeLargeFactorCount` in the cutoff $x$. -/
theorem shiftedPrimeLargeFactorCount_mono_left {x₁ x₂ α : ℝ} (hx : x₁ ≤ x₂) :
    shiftedPrimeLargeFactorCount x₁ α ≤ shiftedPrimeLargeFactorCount x₂ α :=
  Finset.card_le_card (shiftedPrimeLargeFactorFinset_mono_left hx)

/-- Antitonicity of `Nat.shiftedPrimeLargeFactorFinset` in the exponent $\alpha$. -/
theorem shiftedPrimeLargeFactorFinset_anti_right {x α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    shiftedPrimeLargeFactorFinset x α₂ ⊆ shiftedPrimeLargeFactorFinset x α₁ := by
  intro p hp
  rw [mem_shiftedPrimeLargeFactorFinset_iff] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.1.one_le) hα).trans hp.2.2

/-- Antitonicity of `Nat.shiftedPrimeLargeFactorCount` in the exponent $\alpha$. -/
theorem shiftedPrimeLargeFactorCount_anti_right {x α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    shiftedPrimeLargeFactorCount x α₂ ≤ shiftedPrimeLargeFactorCount x α₁ :=
  Finset.card_le_card (shiftedPrimeLargeFactorFinset_anti_right hα)

/-- Antitonicity of `Nat.HasShiftedPrimeLargeFactor` in the exponent $\alpha$: if the bound holds
at $\alpha_2$ and $\alpha_1 \le \alpha_2$, then it also holds at $\alpha_1$. -/
theorem HasShiftedPrimeLargeFactor.anti {α₁ α₂ : ℝ} (h : HasShiftedPrimeLargeFactor α₂)
    (hα : α₁ ≤ α₂) : HasShiftedPrimeLargeFactor α₁ := by
  obtain ⟨c, hc, X₀, hX₀, hbound⟩ := hasShiftedPrimeLargeFactor_iff.mp h
  refine hasShiftedPrimeLargeFactor_iff.mpr ⟨c, hc, X₀, hX₀, fun x hx ↦ ?_⟩
  exact (hbound x hx).trans (by exact_mod_cast shiftedPrimeLargeFactorCount_anti_right hα)

/-! ### 2. Hypothesis-Sharpness Counterexamples -/

/-- For every exponent $\alpha \ge 1$ and cutoff $x \in \mathbb{R}$, no prime $p$ satisfies
$p^\alpha \le P^+(p - 1)$ because $P^+(p - 1) \le p - 1 < p \le p^\alpha$; hence
`Nat.shiftedPrimeLargeFactorFinset x α` is empty. -/
theorem shiftedPrimeLargeFactorFinset_eq_empty_of_one_le {x α : ℝ} (hα : 1 ≤ α) :
    shiftedPrimeLargeFactorFinset x α = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_shiftedPrimeLargeFactorFinset_iff] at hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.one_le
  have hpow : (p : ℝ) ≤ (p : ℝ) ^ α := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp1 hα
  have hmpf : ((p - 1).maxPrimeFac : ℝ) < (p : ℝ) := by
    have hle : (p - 1).maxPrimeFac ≤ p - 1 := Nat.maxPrimeFac_le
    have hlt : p - 1 < p := Nat.sub_lt hp.1.pos zero_lt_one
    exact_mod_cast hle.trans_lt hlt
  linarith [hp.2.2]

/-- Hypothesis-sharpness counterexample in the exponent: `Nat.HasShiftedPrimeLargeFactor α` fails
for every $\alpha \ge 1$. -/
theorem not_hasShiftedPrimeLargeFactor_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    ¬ HasShiftedPrimeLargeFactor α := by
  intro h
  obtain ⟨c, hc, X₀, hX₀, hbound⟩ := hasShiftedPrimeLargeFactor_iff.mp h
  have hX₀_pos : 0 < X₀ := by linarith
  have hlog_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  have hpos : 0 < c * (X₀ / Real.log X₀) := mul_pos hc (_root_.div_pos hX₀_pos hlog_pos)
  have hcnt : shiftedPrimeLargeFactorCount X₀ α = 0 := by
    rw [shiftedPrimeLargeFactorCount_def, shiftedPrimeLargeFactorFinset_eq_empty_of_one_le hα,
      Finset.card_empty]
  have hle := hbound X₀ le_rfl
  rw [hcnt, Nat.cast_zero] at hle
  linarith

/-- At cutoff $x = 2$, the only prime $p \le 2$ is $p = 2$, which satisfies $P^+(2 - 1) = 1 <
2^\alpha$ for every $\alpha > 0$; hence `Nat.shiftedPrimeLargeFactorCount 2 α = 0`. -/
theorem shiftedPrimeLargeFactorCount_two_eq_zero {α : ℝ} (hα : 0 < α) :
    shiftedPrimeLargeFactorCount 2 α = 0 := by
  rw [shiftedPrimeLargeFactorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_shiftedPrimeLargeFactorFinset_iff] at hp
  have hp2 : p = 2 := by
    have hle : p ≤ 2 := by exact_mod_cast hp.2.1
    have hge : 2 ≤ p := hp.1.two_le
    omega
  subst hp2
  have h1lt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
  have hpow : (2 : ℝ) ^ α ≤ 1 := by simpa using hp.2.2
  linarith

/-- Hypothesis-sharpness counterexample in the threshold: for every $\alpha > 0$ and $c > 0$, the
lower bound $c \, x / \log x \le \mathrm{shiftedPrimeLargeFactorCount}(x, \alpha)$ cannot hold
uniformly for all $x \ge 2$ (it fails at $x = 2$). -/
theorem not_forall_ge_two_shiftedPrimeLargeFactorCount {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ x : ℝ, 2 ≤ x → c * (x / Real.log x) ≤ (shiftedPrimeLargeFactorCount x α : ℝ) := by
  intro h
  have hle := h 2 le_rfl
  rw [shiftedPrimeLargeFactorCount_two_eq_zero hα, Nat.cast_zero] at hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < c * (2 / Real.log 2) := mul_pos hc (_root_.div_pos (by norm_num) hlog2)
  linarith

/-! ### 3. Elementary Analytic and Combinatorial Helpers for the Base Case -/

private lemma sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_le_rpow_div {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    Real.log t ≤ t ^ δ / δ := by
  have h1 : Real.log (t ^ δ) ≤ t ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht δ)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hδ, mul_comm]
  linarith

private lemma rpow_ge_of_exp_le {A x δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hx : Real.exp A ≤ x) :
    (A * δ) ^ 2 / 2 ≤ x ^ δ := by
  calc (A * δ) ^ 2 / 2 ≤ Real.exp (A * δ) := sq_div_two_le_exp (mul_nonneg hA hδ.le)
    _ = (Real.exp A) ^ δ := Real.exp_mul A δ
    _ ≤ x ^ δ := Real.rpow_le_rpow (Real.exp_pos A).le hx hδ.le

private lemma five_hundred_thousand_le_of_exp_1000_le {x : ℝ} (hx : Real.exp 1000 ≤ x) :
    (500000 : ℝ) ≤ x := by
  have h := rpow_ge_of_exp_le (A := 1000) (δ := 1) (by norm_num) (by norm_num) hx
  rw [Real.rpow_one] at h; norm_num at h; linarith

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → β} {f : β → ℝ} (hf : ∀ b ∈ s.image g, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem g ha) (fun a ↦ f (g a))]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  have hmem : a ∈ s.filter (fun x ↦ g x = g a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
  calc f (g a) = ∑ x ∈ ({a} : Finset α), f (g x) := by simp
    _ ≤ ∑ x ∈ s.filter (fun x ↦ g x = g a), f (g x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hmem)
        fun x hx _ ↦ hf (g x) (Finset.mem_image_of_mem g (Finset.mem_filter.mp hx).1)

private lemma sum_inv_pow_Icc_le {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  by_cases hK : K < 2
  · rw [Finset.Icc_eq_empty_of_lt hK, Finset.sum_empty]
    positivity
  · push Not at hK
    have hshift : ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) =
        ((1 : ℝ) / (q : ℝ) ^ 2) * ∑ j ∈ Finset.range (K - 1), ((q : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hk
        have hkeq : k = 2 + (k - 2) := by omega
        conv_lhs => rw [hkeq, pow_add]
        rw [inv_pow, one_div, one_div, mul_inv]
    rw [hshift]
    have hgeom : ∑ j ∈ Finset.range (K - 1), ((q : ℝ)⁻¹) ^ j ≤ 1 / (1 - (q : ℝ)⁻¹) := by
      have hlt1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (q : ℝ))
      rw [geom_sum_eq hlt1.ne]
      have hdenom : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr hlt1
      rw [show (((q : ℝ)⁻¹) ^ (K - 1) - 1) / ((q : ℝ)⁻¹ - 1) =
          (1 - ((q : ℝ)⁻¹) ^ (K - 1)) / (1 - (q : ℝ)⁻¹) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hq_pos.le) (K - 1)])
        hdenom.le
    calc ((1 : ℝ) / (q : ℝ) ^ 2) * ∑ j ∈ Finset.range (K - 1), ((q : ℝ)⁻¹) ^ j
        ≤ ((1 : ℝ) / (q : ℝ) ^ 2) * (1 / (1 - (q : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
          field_simp [hq_pos.ne', hq1_pos.ne']

private lemma sum_inv_mul_sub_one_Ioc_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ q ∈ Finset.Ioc M N, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / (M : ℝ) := by
  by_cases hMN : N < M
  · rw [Finset.Ioc_eq_empty_of_le hMN.le, Finset.sum_empty]
    positivity
  · push Not at hMN
    have htel : ∀ n : ℕ, M ≤ n →
        ∑ q ∈ Finset.Ioc M n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
          1 / (M : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ioc_succ_top hk, ih]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        push_cast
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
    rw [htel N hMN]
    have hN_pos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma primeCountingMod_one_le_div {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (primeCountingMod x d 1 : ℝ) ≤ x / (d : ℝ) := by
  rw [primeCountingMod_one_right]
  have hcard : (primesCongrOne d x).card ≤ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p - 1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rw [Finset.mem_coe, mem_primesCongrOne_iff_le_floor] at hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hdvd : d ∣ p - 1 :=
        (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp (isPrimeCongrOne_iff.mpr ⟨hp.1, hp.2.2⟩)).2
      have hp2 := hp.1.two_le
      dsimp only
      exact ⟨⟨by omega, by omega⟩, hdvd⟩
    · rw [Finset.mem_coe, mem_primesCongrOne_iff_le_floor] at hp₁ hp₂
      have h1 := hp₁.1.two_le
      have h2 := hp₂.1.two_le
      dsimp only at heq
      omega
  exact (by exact_mod_cast hcard : ((primesCongrOne d x).card : ℝ) ≤ _).trans
    (card_filter_dvd_Icc_le hd hx)

private lemma sum_log_primes_Icc_eq_theta (x : ℝ) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨Nat.zero_le p, h2⟩, hp⟩,
    fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩⟩

private lemma card_primes_Icc_eq_primeCounting (x : ℝ) :
    ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).card = ⌊x⌋₊.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le h2, hp⟩,
    fun ⟨h2, hp⟩ ↦ ⟨⟨hp.two_le, Nat.le_of_lt_succ h2⟩, hp⟩⟩

private lemma sum_log_sub_one_ge {x : ℝ} (hx : Real.exp 1000 ≤ x) :
    (1 / 2 : ℝ) * x ≤
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, Real.log ((p - 1 : ℕ) : ℝ) := by
  set P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  have hx_500k : (500000 : ℝ) ≤ x := five_hundred_thousand_le_of_exp_1000_le hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : (1000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hq4_ge : (31250 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h := rpow_ge_of_exp_le (A := 1000) (δ := 1 / 4) (by norm_num) (by norm_num) hx
    norm_num at h
    linarith
  have hlogx_le : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h := log_le_rpow_div hx_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hpt : ∀ p ∈ P, Real.log (p : ℝ) ≤
      Real.log ((p - 1 : ℕ) : ℝ) + Real.log (3 / 2 : ℝ) +
        if p = 2 then Real.log 2 else 0 := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog32_nn : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      norm_num
      linarith
    · simp only [hp2, ↓reduceIte, add_zero]
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have hratio : (p : ℝ) ≤ (3 / 2 : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        have hnat : 2 * p ≤ 3 * (p - 1) := by omega
        have hcast : (2 : ℝ) * (p : ℝ) ≤ (3 : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hlog := Real.log_le_log (by exact_mod_cast hpr.pos) hratio
      rw [Real.log_mul (by norm_num) hpm1_pos.ne'] at hlog
      linarith
  have hsum_le : Chebyshev.theta x ≤
      (∑ p ∈ P, Real.log ((p - 1 : ℕ) : ℝ)) +
        Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ) + Real.log 2 := by
    rw [← sum_log_primes_Icc_eq_theta x]
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm (P.card : ℝ), card_primes_Icc_eq_primeCounting x] at h1
    have h2 : (∑ p ∈ P, if p = 2 then Real.log 2 else 0) ≤ Real.log 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact Real.log_nonneg one_le_two
    linarith
  have hth := Chebyshev.theta_ge' (by linarith : (1 : ℝ) ≤ x)
  have hpi : (⌊x⌋₊.primeCounting : ℝ) ≤ 9 * (x / Real.log x) := by
    have hcard : ⌊x⌋₊.primeCounting = primeCountingMod x 1 1 := by
      rw [← card_primes_Icc_eq_primeCounting x, primeCountingMod_one_right]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesCongrOne_iff_le_floor, Nat.modEq_one,
        and_true]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨hp, h2⟩, fun ⟨hp, h2⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩⟩
    rw [hcard]
    simpa [Nat.totient_one] using
      primeCountingMod_le_nine_mul_div le_rfl 1 (by norm_cast; linarith : ((1 : ℕ) : ℝ) < x)
  have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog32_le : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hlog32_nn : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  have hpi_term : Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ) ≤ (1 / 100 : ℝ) * x := by
    have h2 : Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ) ≤ (9 / 2 : ℝ) * (x / Real.log x) := by
      calc Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ)
          ≤ (1 / 2 : ℝ) * (9 * (x / Real.log x)) :=
            mul_le_mul hlog32_le hpi (Nat.cast_nonneg _) (by norm_num)
        _ = (9 / 2 : ℝ) * (x / Real.log x) := by ring
    have h3 : (9 / 2 : ℝ) * (x / Real.log x) ≤ (1 / 100 : ℝ) * x := by
      rw [mul_div_assoc', div_le_iff₀ hlogx_pos]
      nlinarith
    exact h2.trans h3
  have hx34_mul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx_pos]
    norm_num
  have hx34_le : 8 * x ^ (3 / 4 : ℝ) ≤ (1 / 100 : ℝ) * x := by
    have hx34_nn : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx_pos.le _
    nlinarith
  have hsqrt_term : 2 * Real.sqrt x * Real.log x ≤ (1 / 100 : ℝ) * x := by
    have hprod : Real.sqrt x * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hlogx_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x)
    have hrw : 2 * Real.sqrt x * (4 * x ^ (1 / 4 : ℝ)) = 8 * x ^ (3 / 4 : ℝ) := by
      linarith [show Real.sqrt x * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) from hprod]
    linarith
  have hlogx2_term : Real.log (x + 2) ≤ (2 / 100 : ℝ) * x := by
    have h1 : Real.log (x + 2) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h1
    have hq_le : x ^ (1 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  nlinarith

private lemma sum_log_sub_one_eq_sum_vonMangoldt (x : ℝ) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, Real.log ((p - 1 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (primeCountingMod x d 1 : ℝ) * Λ d := by
  set P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  calc ∑ p ∈ P, Real.log ((p - 1 : ℕ) : ℝ)
      = ∑ p ∈ P, ∑ d ∈ (p - 1).divisors, Λ d :=
        Finset.sum_congr rfl fun _ _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ p ∈ P, ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, if d ∣ p - 1 then Λ d else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpr⟩
        have hp2 := hpr.two_le
        have hpx := (Finset.mem_Icc.mp hpIcc).2
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hdvd, hne⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
            (Nat.le_of_dvd (by omega) hdvd).trans (by omega)⟩, hdvd⟩,
          fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ P, if d ∣ p - 1 then Λ d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ _p ∈ primesCongrOne d x, Λ d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_Icc, mem_primesCongrOne_iff_le_floor]
        constructor
        · rintro ⟨⟨⟨_, hpx⟩, hpr⟩, hdvd⟩
          exact ⟨hpr, hpx, (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hdvd⟩).modEq⟩
        · rintro ⟨hpr, hpx, hmod⟩
          exact ⟨⟨⟨hpr.two_le, hpx⟩, hpr⟩,
            (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
              (isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2⟩
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (primeCountingMod x d 1 : ℝ) * Λ d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, primeCountingMod_one_right]

private lemma partA_small_primes_le {x : ℝ} (hx : Real.exp 1000 ≤ x) :
    ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ (1 / 100 : ℝ)),
        (primeCountingMod x d 1 : ℝ) * Λ d ≤ (1 / 5 : ℝ) * x := by
  have hx_500k : (500000 : ℝ) ≤ x := five_hundred_thousand_le_of_exp_1000_le hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set y : ℝ := x ^ (1 / 100 : ℝ)
  have hy_ge : (50 : ℝ) ≤ y := by
    have h := rpow_ge_of_exp_le (A := 1000) (δ := 1 / 100) (by norm_num) (by norm_num) hx
    norm_num at h; exact h
  have hy_pos : 0 < y := by linarith
  have hy_lt_x : y < x := by
    calc y = x ^ (1 / 100 : ℝ) := rfl
      _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hset_eq : (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ y) =
      (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hpr, hqy⟩
      exact ⟨⟨h1, (Nat.le_floor_iff hy_pos.le).mpr hqy⟩, hpr⟩
    · rintro ⟨⟨h1, hqy⟩, hpr⟩
      have hqyR : (q : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp hqy
      exact ⟨⟨h1, (Nat.le_floor_iff hx_pos.le).mpr (hqyR.trans hy_lt_x.le)⟩, hpr, hqyR⟩
  rw [hset_eq]
  have hterm : ∀ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      (primeCountingMod x q 1 : ℝ) * Λ q ≤
        20 * (x / Real.log x) * (Real.log (q : ℝ) / (q : ℝ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hpr⟩
    have hqyR : (q : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp (Finset.mem_Icc.mp hqIcc).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.pos
    have hq_lt_x : (q : ℝ) < x := hqyR.trans_lt hy_lt_x
    have hbt := primeCountingMod_le_nine_mul_div hpr.one_le 1 hq_lt_x
    have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hpr]
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
      linarith
    have hlog_ge : (99 / 100 : ℝ) * Real.log x ≤ Real.log (x / (q : ℝ)) := by
      have hdiv : x ^ (99 / 100 : ℝ) ≤ x / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        calc x ^ (99 / 100 : ℝ) * (q : ℝ) ≤ x ^ (99 / 100 : ℝ) * x ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hqyR (Real.rpow_nonneg hx_pos.le _)
          _ = x ^ ((99 / 100 : ℝ) + 1 / 100) := (Real.rpow_add hx_pos _ _).symm
          _ = x := by norm_num
      have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hdiv
      rwa [Real.log_rpow hx_pos] at h
    have hbt' : (primeCountingMod x q 1 : ℝ) ≤ 20 * (x / Real.log x) / (q : ℝ) := by
      have hdenom : ((q : ℝ) / 2) * ((99 / 100 : ℝ) * Real.log x) ≤
          (q.totient : ℝ) * Real.log (x / (q : ℝ)) :=
        mul_le_mul htot_ge hlog_ge (by positivity)
          (by exact_mod_cast (Nat.totient_pos.mpr hpr.pos).le)
      have h1 : 9 * (x / ((q.totient : ℝ) * Real.log (x / (q : ℝ)))) ≤
          9 * (x / (((q : ℝ) / 2) * ((99 / 100 : ℝ) * Real.log x))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hx_pos.le (by positivity) hdenom) (by norm_num)
      have h2 : 9 * (x / (((q : ℝ) / 2) * ((99 / 100 : ℝ) * Real.log x))) =
          (200 / 11 : ℝ) * ((x / Real.log x) / (q : ℝ)) := by
        field_simp [hq_pos.ne', hlogx_pos.ne']; ring
      have h3 : (200 / 11 : ℝ) * ((x / Real.log x) / (q : ℝ)) ≤
          20 * (x / Real.log x) / (q : ℝ) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact hbt.trans (h1.trans (h2.le.trans h3))
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    have hmul := mul_le_mul_of_nonneg_right hbt'
      (Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (q : ℝ)))
    have heq : 20 * (x / Real.log x) / (q : ℝ) * Real.log (q : ℝ) =
        20 * (x / Real.log x) * (Real.log (q : ℝ) / (q : ℝ)) := by ring
    linarith
  calc ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (primeCountingMod x q 1 : ℝ) * Λ q
      ≤ ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
          20 * (x / Real.log x) * (Real.log (q : ℝ) / (q : ℝ)) := Finset.sum_le_sum hterm
    _ = 20 * (x / Real.log x) * ArithmeticFunction.mertensFirstSum ⌊y⌋₊ := by
        rw [← Finset.mul_sum, ArithmeticFunction.mertensFirstSum_def]
    _ ≤ 20 * (x / Real.log x) * Real.log (⌊y⌋₊ : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ArithmeticFunction.mertensFirstSum_le_log
          (Nat.le_floor (by norm_cast; linarith : ((2 : ℕ) : ℝ) ≤ y))
    _ ≤ 20 * (x / Real.log x) * Real.log y := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.log_le_log (by exact_mod_cast Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ y))
          (Nat.floor_le hy_pos.le)
    _ = (1 / 5 : ℝ) * x := by
        rw [Real.log_rpow hx_pos]
        field_simp [hlogx_pos.ne']
        ring

private lemma half_le_totient_of_isPrimePow {d : ℕ} (hd : IsPrimePow d) :
    (d : ℝ) / 2 ≤ (d.totient : ℝ) := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hd
  rw [Nat.totient_prime_pow hq hk]
  have hq2 := hq.two_le
  have hnat : q ^ k ≤ 2 * (q ^ (k - 1) * (q - 1)) := by
    calc q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
      _ ≤ q ^ (k - 1) * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (q ^ (k - 1) * (q - 1)) := by ring
  have hcast : ((q ^ k : ℕ) : ℝ) ≤ ((2 * (q ^ (k - 1) * (q - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  linarith

private lemma partB1_small_primePows_le {x : ℝ} (hx : Real.exp 1000 ≤ x) :
    ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ (d : ℝ) ≤ Real.sqrt x),
        (primeCountingMod x d 1 : ℝ) * Λ d ≤ (4 / 100 : ℝ) * x := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ (d : ℝ) ≤ Real.sqrt x)
  have hx_500k : (500000 : ℝ) ≤ x := five_hundred_thousand_le_of_exp_1000_le hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : (1000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsqrt_lt : Real.sqrt x < x := by
    rw [Real.sqrt_lt' hx_pos]
    nlinarith
  have hterm : ∀ d ∈ S, (primeCountingMod x d 1 : ℝ) * Λ d ≤
      36 * (x / Real.log x) * (Λ d / (d : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, _, hpp, hdsqrt⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hbt := primeCountingMod_le_nine_mul_div hd1 1 (hdsqrt.trans_lt hsqrt_lt)
    have htot_ge : (d : ℝ) / 2 ≤ (d.totient : ℝ) := half_le_totient_of_isPrimePow hpp
    have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (d : ℝ)) := by
      have hdiv : Real.sqrt x ≤ x / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        calc Real.sqrt x * (d : ℝ) ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hdsqrt (Real.sqrt_nonneg x)
          _ = x := Real.mul_self_sqrt hx_pos.le
      have h := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hdiv
      rwa [Real.log_sqrt hx_pos.le, div_eq_mul_inv, mul_comm, ← one_div] at h
    have hbt' : (primeCountingMod x d 1 : ℝ) ≤ 36 * (x / Real.log x) / (d : ℝ) := by
      have hdenom : ((d : ℝ) / 2) * ((1 / 2 : ℝ) * Real.log x) ≤
          (d.totient : ℝ) * Real.log (x / (d : ℝ)) :=
        mul_le_mul htot_ge hlog_ge (by positivity)
          (by exact_mod_cast (Nat.totient_pos.mpr hd1).le)
      have h1 : 9 * (x / ((d.totient : ℝ) * Real.log (x / (d : ℝ)))) ≤
          9 * (x / (((d : ℝ) / 2) * ((1 / 2 : ℝ) * Real.log x))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hx_pos.le (by positivity) hdenom) (by norm_num)
      have h2 : 9 * (x / (((d : ℝ) / 2) * ((1 / 2 : ℝ) * Real.log x))) =
          36 * (x / Real.log x) / (d : ℝ) := by
        field_simp [hd_pos.ne', hlogx_pos.ne']; ring
      exact hbt.trans (h1.trans_eq h2)
    have hmul := mul_le_mul_of_nonneg_right hbt' (@ArithmeticFunction.vonMangoldt_nonneg d)
    have heq : 36 * (x / Real.log x) / (d : ℝ) * Λ d =
        36 * (x / Real.log x) * (Λ d / (d : ℝ)) := by ring
    linarith
  set Q := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set K := Nat.log 2 ⌊x⌋₊
  have hsub : S ⊆ (Q ×ˢ Finset.Icc 2 K).image (fun p ↦ p.1 ^ p.2) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hnotp, hpp, _⟩
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hnotp; exact hnotp hq
    have hdx : q ^ k ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hdIcc).2
    have hq_le : q ≤ ⌊x⌋₊ := (le_self_pow₀ hq.one_le (by omega : k ≠ 0)).trans hdx
    have hk_le : k ≤ K :=
      Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le k).trans hdx)
    exact Finset.mem_image.mpr ⟨(q, k),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hq_le⟩, hq⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hsum_pp : ∑ d ∈ S, (Λ d / (d : ℝ)) ≤ 1 := by
    have h1 : ∑ d ∈ S, (Λ d / (d : ℝ)) ≤
        ∑ d ∈ (Q ×ˢ Finset.Icc 2 K).image (fun p ↦ p.1 ^ p.2), (Λ d / (d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have h2 : ∑ d ∈ (Q ×ˢ Finset.Icc 2 K).image (fun p ↦ p.1 ^ p.2), (Λ d / (d : ℝ)) ≤
        ∑ p ∈ Q ×ˢ Finset.Icc 2 K, (Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ)) :=
      sum_image_le_of_nonneg fun _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have h3 : ∑ p ∈ Q ×ˢ Finset.Icc 2 K, (Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ)) ≤
        ∑ q ∈ Q, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hpr : q.Prime := (Finset.mem_filter.mp hq).2
      have heq : ∑ k ∈ Finset.Icc 2 K, (Λ (q ^ k) / ((q ^ k : ℕ) : ℝ)) =
          Real.log (q : ℝ) * ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, mul_one_div]
      rw [heq]
      calc Real.log (q : ℝ) * ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k)
          ≤ Real.log (q : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hpr.two_le K)
              (Real.log_nonneg (by exact_mod_cast hpr.one_le))
        _ = Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by ring
    have h4 : ∑ q ∈ Q, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 := by
      have hsub_eq : ∑ q ∈ Q, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
          ∑ p ∈ Q.subtype Nat.Prime,
            Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) :=
        Finset.sum_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : Nat.Primes))
          (fun _ hq ↦ Finset.mem_subtype.mpr hq) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p hp ↦ ⟨p.val, Finset.mem_subtype.mp hp, rfl⟩) (fun _ _ ↦ rfl)
      have hle_tsum : ∑ p ∈ Q.subtype Nat.Prime,
          Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ≤
          ArithmeticFunction.primePowerLogDefect :=
        ge_of_tendsto ArithmeticFunction.hasSum_primePowerLogDefect
          (Filter.eventually_atTop.mpr ⟨Q.subtype Nat.Prime, fun t ht ↦
            Finset.sum_le_sum_of_subset_of_nonneg ht fun p _ _ ↦ by
              have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
              exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)⟩)
      rw [hsub_eq]
      linarith [ArithmeticFunction.primePowerLogDefect_lt]
    exact ((h1.trans h2).trans h3).trans h4
  calc ∑ d ∈ S, (primeCountingMod x d 1 : ℝ) * Λ d
      ≤ ∑ d ∈ S, 36 * (x / Real.log x) * (Λ d / (d : ℝ)) := Finset.sum_le_sum hterm
    _ = 36 * (x / Real.log x) * ∑ d ∈ S, (Λ d / (d : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 36 * (x / Real.log x) * 1 := mul_le_mul_of_nonneg_left hsum_pp (by positivity)
    _ ≤ (4 / 100 : ℝ) * x := by rw [mul_one, mul_div_assoc', div_le_iff₀ hlogx_pos]; nlinarith

private lemma partB2_large_primePows_le {x : ℝ} (hx : Real.exp 1000 ≤ x) :
    ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ Real.sqrt x < (d : ℝ)),
        (primeCountingMod x d 1 : ℝ) * Λ d ≤ (4 / 100 : ℝ) * x := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ Real.sqrt x < (d : ℝ))
  have hx_500k : (500000 : ℝ) ≤ x := five_hundred_thousand_le_of_exp_1000_le hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h16_ge : (10000 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
    have h := rpow_ge_of_exp_le (A := 1000) (δ := 1 / 6) (by norm_num) (by norm_num) hx
    norm_num at h; linarith
  have h112_ge : (3000 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
    have h := rpow_ge_of_exp_le (A := 1000) (δ := 1 / 12) (by norm_num) (by norm_num) hx
    norm_num at h; linarith
  have hlogx_le : Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
    have h := log_le_rpow_div hx_pos (by norm_num : (0 : ℝ) < 1 / 12); linarith
  have htriv : ∑ d ∈ S, (primeCountingMod x d 1 : ℝ) * Λ d ≤
      x * ∑ d ∈ S, (Λ d / (d : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have h1 := mul_le_mul_of_nonneg_right (primeCountingMod_one_le_div hd1 hx_pos.le)
      (@ArithmeticFunction.vonMangoldt_nonneg d)
    linarith [show x / (d : ℝ) * Λ d = x * (Λ d / (d : ℝ)) by ring]
  set M := ⌊x ^ (1 / 6 : ℝ)⌋₊
  set K := Nat.log 2 ⌊x⌋₊
  set S_hi := Finset.Ioc M ⌊x⌋₊ ×ˢ Finset.Icc 2 K
  set S_lo := (Finset.Icc 2 M ×ˢ Finset.Icc 2 K).filter
    (fun p : ℕ × ℕ ↦ Real.sqrt x < ((p.1 ^ p.2 : ℕ) : ℝ))
  have hM_ge : (1 / 2 : ℝ) * x ^ (1 / 6 : ℝ) ≤ (M : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (x ^ (1 / 6 : ℝ)); linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by linarith)
  have hK_le : (K : ℝ) ≤ 2 * Real.log x := by
    have hfl_ne : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ x)).ne'
    have hpow : ((2 ^ K : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne : ((2 ^ K : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
        (Nat.floor_le hx_pos.le)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    nlinarith [Real.half_le_log_two, Nat.cast_nonneg (α := ℝ) K]
  have hsub : S ⊆ S_hi.image (fun p ↦ p.1 ^ p.2) ∪ S_lo.image (fun p ↦ p.1 ^ p.2) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hnotp, hpp, hdsqrt⟩
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnotp
      exact hnotp hq
    have hdx : q ^ k ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hdIcc).2
    have hq_le : q ≤ ⌊x⌋₊ :=
      (le_self_pow₀ hq.one_le (by omega : k ≠ 0)).trans hdx
    have hk_le : k ≤ K :=
      Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le k).trans hdx)
    by_cases hqM : M < q
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q, k),
        Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hqM, hq_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩,
        rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, k),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hq.two_le, not_lt.mp hqM⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩,
          hdsqrt⟩, rfl⟩)
  have hsum_hi : ∑ p ∈ S_hi, (Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ)) ≤ (1 / 100 : ℝ) := by
    rw [Finset.sum_product]
    have hstep1 : ∑ q ∈ Finset.Ioc M ⌊x⌋₊,
        ∑ k ∈ Finset.Icc 2 K, (Λ (q ^ k) / ((q ^ k : ℕ) : ℝ)) ≤
        Real.log x * ∑ q ∈ Finset.Ioc M ⌊x⌋₊, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases Finset.mem_Ioc.mp hq with ⟨hqM, hqx⟩
      have hq2 : 2 ≤ q := by omega
      have hqR_le : (q : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hqx
      have hinner : ∑ k ∈ Finset.Icc 2 K, (Λ (q ^ k) / ((q ^ k : ℕ) : ℝ)) ≤
          Real.log x * ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, Nat.cast_pow, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hqR_le)
      exact hinner.trans (mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hq2 K) hlogx_pos.le)
    have hstep2 : Real.log x * ∑ q ∈ Finset.Ioc M ⌊x⌋₊, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        Real.log x / (M : ℝ) := by
      calc _ ≤ Real.log x * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_sub_one_Ioc_le hM1 ⌊x⌋₊) hlogx_pos.le
        _ = Real.log x / (M : ℝ) := by ring
    have hstep3 : Real.log x / (M : ℝ) ≤ 1 / 100 := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hsq12 : x ^ (1 / 12 : ℝ) * x ^ (1 / 12 : ℝ) = x ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hx_pos]
        norm_num
      rw [div_le_iff₀ hM_pos]
      nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 12 : ℝ)]
    exact (hstep1.trans hstep2).trans hstep3
  have hsum_lo : ∑ p ∈ S_lo, (Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ)) ≤ (3 / 100 : ℝ) := by
    have hpt : ∀ p ∈ S_lo, Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ) ≤ Real.log x / Real.sqrt x := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpProd, hgt⟩
      rcases Finset.mem_product.mp hpProd with ⟨hqIcc, hkIcc⟩
      have hq2 : 2 ≤ p.1 := (Finset.mem_Icc.mp hqIcc).1
      have hk0 : p.2 ≠ 0 := by have := (Finset.mem_Icc.mp hkIcc).1; omega
      have hqR_le : (p.1 : ℝ) ≤ x := by
        have h1 : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hqIcc).2
        have h2 : (M : ℝ) ≤ x ^ (1 / 6 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
        have h3 : x ^ (1 / 6 : ℝ) ≤ x := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
            (by norm_num : (1 / 6 : ℝ) ≤ 1)
        linarith
      have hnum : Λ (p.1 ^ p.2) ≤ Real.log x := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < p.1)) hqR_le)
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left hlogx_pos.le (Real.sqrt_pos.mpr hx_pos) hgt.le)
    have hcard : (S_lo.card : ℝ) ≤ x ^ (1 / 6 : ℝ) * (2 * Real.log x) := by
      have h1 : S_lo.card ≤ M * K := by
        calc S_lo.card ≤ (Finset.Icc 2 M ×ˢ Finset.Icc 2 K).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = (Finset.Icc 2 M).card * (Finset.Icc 2 K).card := Finset.card_product _ _
          _ ≤ M * K := by
              rw [Nat.card_Icc, Nat.card_Icc]
              exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : (S_lo.card : ℝ) ≤ (M : ℝ) * (K : ℝ) := by exact_mod_cast h1
      exact h2.trans (mul_le_mul (Nat.floor_le (Real.rpow_nonneg hx_pos.le _)) hK_le
        (Nat.cast_nonneg K) (Real.rpow_nonneg hx_pos.le _))
    have hsum1 : ∑ p ∈ S_lo, (Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ)) ≤
        (S_lo.card : ℝ) * (Real.log x / Real.sqrt x) := by
      calc _ ≤ ∑ _p ∈ S_lo, (Real.log x / Real.sqrt x) := Finset.sum_le_sum hpt
        _ = (S_lo.card : ℝ) * (Real.log x / Real.sqrt x) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (S_lo.card : ℝ) * (Real.log x / Real.sqrt x) ≤ (3 / 100 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Real.log x / Real.sqrt x)
      have hsq12 : (x ^ (1 / 12 : ℝ)) ^ 2 = x ^ (1 / 6 : ℝ) := by
        rw [sq, ← Real.rpow_add hx_pos]
        norm_num
      have hpow_id : x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
        norm_num
      have hlogsq : (Real.log x) ^ 2 ≤ 144 * x ^ (1 / 6 : ℝ) := by
        have h := mul_le_mul hlogx_le hlogx_le hlogx_pos.le (by positivity)
        nlinarith
      have hgoal : x ^ (1 / 6 : ℝ) * (2 * Real.log x) * (Real.log x / Real.sqrt x) ≤ 3 / 100 := by
        rw [show x ^ (1 / 6 : ℝ) * (2 * Real.log x) * (Real.log x / Real.sqrt x) =
            (2 * x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2) / Real.sqrt x by ring,
          div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)]
        have h16_pos : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx_pos _
        nlinarith [mul_le_mul_of_nonneg_left hlogsq (by positivity : 0 ≤ 2 * x ^ (1 / 6 : ℝ))]
      exact hmul.trans hgoal
    exact hsum1.trans hsum2
  have hsum_S : ∑ d ∈ S, (Λ d / (d : ℝ)) ≤ 4 / 100 := by
    have h1 : ∑ d ∈ S, (Λ d / (d : ℝ)) ≤
        ∑ d ∈ S_hi.image (fun p ↦ p.1 ^ p.2) ∪ S_lo.image (fun p ↦ p.1 ^ p.2), (Λ d / (d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have h2 : ∑ d ∈ S_hi.image (fun p ↦ p.1 ^ p.2) ∪ S_lo.image (fun p ↦ p.1 ^ p.2),
          (Λ d / (d : ℝ)) ≤
        (∑ d ∈ S_hi.image (fun p ↦ p.1 ^ p.2), (Λ d / (d : ℝ))) +
        (∑ d ∈ S_lo.image (fun p ↦ p.1 ^ p.2), (Λ d / (d : ℝ))) := by
      have hint_nn : 0 ≤ ∑ d ∈ S_hi.image (fun p ↦ p.1 ^ p.2) ∩ S_lo.image (fun p ↦ p.1 ^ p.2),
          (Λ d / (d : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      linarith [Finset.sum_union_inter (s₁ := S_hi.image (fun p ↦ p.1 ^ p.2))
        (s₂ := S_lo.image (fun p ↦ p.1 ^ p.2)) (f := fun d : ℕ ↦ Λ d / (d : ℝ))]
    have h3 := sum_image_le_of_nonneg (s := S_hi) (g := fun p : ℕ × ℕ ↦ p.1 ^ p.2)
      (f := fun d : ℕ ↦ Λ d / (d : ℝ)) fun _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have h4 := sum_image_le_of_nonneg (s := S_lo) (g := fun p : ℕ × ℕ ↦ p.1 ^ p.2)
      (f := fun d : ℕ ↦ Λ d / (d : ℝ)) fun _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    linarith
  exact htriv.trans (by nlinarith)

private lemma partC_large_primes_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ x ^ (1 / 100 : ℝ) < (d : ℝ)),
        (primeCountingMod x d 1 : ℝ) * Λ d ≤
      (shiftedPrimeLargeFactorCount x (1 / 100) : ℝ) * Real.log x := by
  set D := (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ x ^ (1 / 100 : ℝ) < (d : ℝ))
  set L := shiftedPrimeLargeFactorFinset x (1 / 100)
  have hx_pos : 0 < x := by linarith
  have hmem_L : ∀ d ∈ D, ∀ p ∈ primesCongrOne d x, p ∈ L := by
    intro d hd p hp
    rcases Finset.mem_filter.mp hd with ⟨_, hd_prime, hxd⟩
    rcases mem_primesCongrOne_iff.mp hp with ⟨hp_prime, hpx, hmod⟩
    have hdvd : d ∣ p - 1 :=
      (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp (isPrimeCongrOne_iff.mpr ⟨hp_prime, hmod⟩)).2
    have hpm1_ne : p - 1 ≠ 0 := by have := hp_prime.two_le; omega
    have hmpf : d ≤ (p - 1).maxPrimeFac := Nat.le_maxPrimeFac hpm1_ne hd_prime hdvd
    rw [mem_shiftedPrimeLargeFactorFinset_iff]
    refine ⟨hp_prime, hpx, ?_⟩
    have hp_rpow : (p : ℝ) ^ (1 / 100 : ℝ) ≤ x ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg p) hpx (by norm_num)
    exact hp_rpow.trans (hxd.le.trans (by exact_mod_cast hmpf))
  calc ∑ d ∈ D, (primeCountingMod x d 1 : ℝ) * Λ d
      = ∑ d ∈ D, ∑ _p ∈ primesCongrOne d x, Λ d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, primeCountingMod_one_right]
    _ = ∑ d ∈ D, ∑ p ∈ L, if d ∣ p - 1 then Λ d else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_filter]
        constructor
        · intro hp
          refine ⟨hmem_L d hd p hp, ?_⟩
          rcases mem_primesCongrOne_iff.mp hp with ⟨hp_prime, _, hmod⟩
          exact (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
            (isPrimeCongrOne_iff.mpr ⟨hp_prime, hmod⟩)).2
        · rintro ⟨hpL, hdvd⟩
          rcases mem_shiftedPrimeLargeFactorFinset_iff.mp hpL with ⟨hp_prime, hpx, _⟩
          exact mem_primesCongrOne_iff.mpr
            ⟨hp_prime, hpx, (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_prime, hdvd⟩).modEq⟩
    _ = ∑ p ∈ L, ∑ d ∈ D, if d ∣ p - 1 then Λ d else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ L, ∑ d ∈ (p - 1).divisors, Λ d := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
          (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        rcases Finset.mem_filter.mp hd with ⟨_, hdvd⟩
        have hp_prime := (mem_shiftedPrimeLargeFactorFinset_iff.mp hp).1
        have hpm1_ne : p - 1 ≠ 0 := by have := hp_prime.two_le; omega
        exact Nat.mem_divisors.mpr ⟨hdvd, hpm1_ne⟩
    _ = ∑ p ∈ L, Real.log ((p - 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ ArithmeticFunction.vonMangoldt_sum
    _ ≤ ∑ _p ∈ L, Real.log x := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases mem_shiftedPrimeLargeFactorFinset_iff.mp hp with ⟨hp_prime, hpx, _⟩
        have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          have := hp_prime.two_le; exact_mod_cast (by omega : 0 < p - 1)
        have hpm1_le : ((p - 1 : ℕ) : ℝ) ≤ x :=
          (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ)).trans hpx
        exact Real.log_le_log hpm1_pos hpm1_le
    _ = (shiftedPrimeLargeFactorCount x (1 / 100) : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul, shiftedPrimeLargeFactorCount_def]

/-! ### 4. Unconditional Nontrivial Base Case -/

/-- Unconditional base case under standard Lean axioms: at exponent $\alpha = 1 / 100$, a
positive proportion of primes $p \le x$ satisfy $P^+(p - 1) \ge p^{1/100}$ for all sufficiently
large $x$ (specifically with $c = 1 / 5$ and $X_0 = e^{1000}$). -/
theorem hasShiftedPrimeLargeFactor_inv_hundred :
    HasShiftedPrimeLargeFactor ((1 : ℝ) / 100) := by
  refine hasShiftedPrimeLargeFactor_iff.mpr ⟨1 / 5, by norm_num, Real.exp 1000, ?_, fun x hx ↦ ?_⟩
  · linarith [Real.add_one_le_exp (1000 : ℝ)]
  · have hx_ge2 : 2 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1000 : ℝ)]) hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlo := sum_log_sub_one_ge hx
    rw [sum_log_sub_one_eq_sum_vonMangoldt x] at hlo
    set f : ℕ → ℝ := fun d ↦ (primeCountingMod x d 1 : ℝ) * Λ d
    have hsplit1 : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d =
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f d) +
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime), f d) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplitP : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f d =
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ (1 / 100 : ℝ)), f d) +
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ (1 / 100 : ℝ) < (d : ℝ)), f d) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime)
        (fun d : ℕ ↦ (d : ℝ) ≤ x ^ (1 / 100 : ℝ))]
      congr 1 <;> rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext d; simp [not_le]) fun _ _ ↦ rfl
    have hsplitNP : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime), f d =
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ (d : ℝ) ≤ Real.sqrt x), f d) +
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ Real.sqrt x < (d : ℝ)), f d) := by
      have hpp_eq : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime), f d =
          ∑ d ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime)).filter IsPrimePow, f d := by
        symm
        refine Finset.sum_filter_of_ne fun d _ hne ↦ ?_
        by_contra hnotpp
        exact hne (by simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp])
      rw [hpp_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun d : ℕ ↦ (d : ℝ) ≤ Real.sqrt x)]
      congr 1
      · rw [Finset.filter_filter, Finset.filter_filter]
      · rw [Finset.filter_filter, Finset.filter_filter]
        refine Finset.sum_congr (by ext d; simp [not_le]) fun _ _ ↦ rfl
    have hA := partA_small_primes_le hx
    have hB1 := partB1_small_primePows_le hx
    have hB2 := partB2_large_primePows_le hx
    have hC := partC_large_primes_le hx_ge2
    have hmul : (1 / 5 : ℝ) * x ≤
        (shiftedPrimeLargeFactorCount x (1 / 100) : ℝ) * Real.log x := by
      dsimp only [f] at hsplit1 hsplitP hsplitNP; linarith
    rw [mul_div_assoc', div_le_iff₀ hlogx_pos]; exact hmul

/-- Unconditional corollary under standard Lean axioms: `Nat.HasShiftedPrimeLargeFactor α` holds
for every exponent $\alpha \le 1 / 100$. -/
theorem hasShiftedPrimeLargeFactor_of_le_inv_hundred {α : ℝ} (hα : α ≤ 1 / 100) :
    HasShiftedPrimeLargeFactor α :=
  hasShiftedPrimeLargeFactor_inv_hundred.anti hα

end Nat
