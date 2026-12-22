module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Computability.Circuit.Defs.Combinators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Negligible Functions, Distinguishing Advantage, and Computational Indistinguishability

This module develops the foundational asymptotic and circuit-complexity definitions of
computational indistinguishability for discrete probability ensembles under standard Lean axioms:

1. **Negligible functions (`IsNegligible`, `IsNegligibleOn`)**: super-polynomial decay on
   $\mathbb{N}$ and on index subsets $S \subseteq \mathbb{N}$, closure under negation, absolute
   value, eventual domination, addition, and scalar multiplication, super-polynomial decay of
   stretched exponentials $\exp(-n^k)$ ($k \ge 1$), and frequent-lower-bound refutations.
2. **Boolean distinguishing advantage (`distinguishingAdvantage`)**: acceptance-probability gap of
   a deterministic Boolean distinguisher, pseudometric laws, invariance under output negation,
   upper bound by statistical distance, acceptance/rejection lower bounds, and exact counting
   formulas under `PMF.uniformFintype`.
3. **Non-uniform computational indistinguishability (`ComputationallyIndistinguishable`,
   `ComputationallyIndistinguishableOn`)**: indistinguishability against polynomial-size families
   of De Morgan Boolean circuits, equivalence-relation laws, implication from negligible
   statistical distance, distinguisher refutation criteria, Yao's coin-fixing equivalence with
   randomized polynomial-size circuits fed uniform coins, and explicit non-vacuity separation.

## Main declarations

- `Computability.IsNegligible`, `Computability.IsNegligibleOn`, `Computability.IsNegligible.zero`,
  `Computability.IsNegligible.neg`, `Computability.IsNegligible.abs`,
  `Computability.IsNegligible.mono`, `Computability.IsNegligible.add`,
  `Computability.IsNegligible.const_mul`, `Computability.isNegligible_exp_neg_pow`,
  `Computability.not_isNegligible_of_frequently_ge`,
  `Computability.not_isNegligibleOn_of_frequently_ge`,
  `Computability.not_isNegligible_const_of_ne_zero`.
- `Computability.distinguishingAdvantage`, `Computability.toReal_map_bool_true_add_false`,
  `Computability.distinguishingAdvantage_nonneg`, `Computability.distinguishingAdvantage_le_one`,
  `Computability.distinguishingAdvantage_self`, `Computability.distinguishingAdvantage_comm`,
  `Computability.distinguishingAdvantage_triangle`, `Computability.distinguishingAdvantage_not`,
  `Computability.distinguishingAdvantage_le_statisticalDistance`,
  `Computability.le_distinguishingAdvantage_of_prob_bounds`,
  `Computability.toReal_map_uniformFintype_true`, `Computability.toReal_map_uniformFintype_false`.
- `Computability.ComputationallyIndistinguishable`,
  `Computability.ComputationallyIndistinguishableOn`,
  `Computability.ComputationallyIndistinguishable.of_statisticalDistance`,
  `Computability.not_computationallyIndistinguishable_of_distinguisher`,
  `Computability.not_computationallyIndistinguishableOn_of_distinguisher`,
  `Computability.hasCircuitSize_fixCoins`,
  `Computability.exists_coin_fixing_ge_randomized_advantage`,
  `Computability.computationallyIndistinguishable_iff_randomized`,
  `Computability.computationallyIndistinguishableOn_iff_randomized`,
  `Computability.not_computationallyIndistinguishable_pure_true_false`.

Exposition
(following O. Goldreich, *Foundations of Cryptography*, Vol. 1, Cambridge University Press, 2001,
Sections 1.3.4 and 3.2):
- section overview.
- `IsNegligible`, `isNegligible_def`, `isNegligible_iff`,
  `IsNegligibleOn`, `isNegligibleOn_def`, `isNegligibleOn_iff`, `isNegligibleOn_univ_iff`.
- `IsNegligibleOn.zero`, `IsNegligibleOn.mono`,
  `IsNegligibleOn.add`, `IsNegligible.zero`, `IsNegligible.neg`, `IsNegligible.abs`,
  `IsNegligible.mono`, `IsNegligible.add`, `IsNegligible.const_mul`,
  `not_isNegligibleOn_of_frequently_ge`, `not_isNegligible_of_frequently_ge`,
  `not_isNegligible_const_of_ne_zero`.
- `isNegligible_exp_neg_pow`.
- `distinguishingAdvantage`, `distinguishingAdvantage_def`,
  `toReal_map_bool_true_add_false`, `toReal_map_uniformFintype_true`,
  `toReal_map_uniformFintype_false`.
- `distinguishingAdvantage_nonneg`,
  `distinguishingAdvantage_le_one`, `distinguishingAdvantage_self`,
  `distinguishingAdvantage_comm`, `distinguishingAdvantage_triangle`,
  `distinguishingAdvantage_not`, `distinguishingAdvantage_le_statisticalDistance`,
  `le_distinguishingAdvantage_of_prob_bounds`.
- `ComputationallyIndistinguishable`,
  `computationallyIndistinguishable_def`, `computationallyIndistinguishable_iff`,
  `ComputationallyIndistinguishableOn`, `computationallyIndistinguishableOn_def`,
  `computationallyIndistinguishableOn_iff`, `computationallyIndistinguishableOn_univ_iff`.
- `ComputationallyIndistinguishable.refl`,
  `ComputationallyIndistinguishable.symm`, `ComputationallyIndistinguishable.trans`,
  `ComputationallyIndistinguishableOn.refl`, `ComputationallyIndistinguishableOn.symm`,
  `ComputationallyIndistinguishableOn.trans`,
  `ComputationallyIndistinguishable.of_statisticalDistance`,
  `not_computationallyIndistinguishable_of_distinguisher`,
  `not_computationallyIndistinguishableOn_of_distinguisher`,
  `not_computationallyIndistinguishable_pure_true_false`.
- `hasCircuitSize_fixCoins`,
  `exists_coin_fixing_ge_randomized_advantage`,
  `computationallyIndistinguishable_iff_randomized`,
  `computationallyIndistinguishableOn_iff_randomized`.

## References

* Keller Blackwell, Mary Wootters, *A Note on the Permuted Puzzles Toy Conjecture*,
  arXiv:2108.07885 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped ENNReal

namespace Computability

/-! ### Negligible Functions -/

/-- A sequence $f : \mathbb{N} \to \mathbb{R}$ is negligible if for every $c \in \mathbb{N}$ there
exists $N \ge 1$ such that $|f(n)| < n^{-c}$ for all $n \ge N$. -/
def IsNegligible (f : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → |f n| < (n : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `IsNegligible`. -/
theorem isNegligible_def (f : ℕ → ℝ) :
    IsNegligible f = ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → |f n| < (n : ℝ) ^ (-(c : ℤ)) := by
  rfl

@[simp, grind =] theorem isNegligible_iff {f : ℕ → ℝ} :
    IsNegligible f ↔ ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → |f n| < (n : ℝ) ^ (-(c : ℤ)) := by
  rfl

/-- A sequence defined on $S \subseteq \mathbb{N}$ is negligible on $S$ if for every
$c \in \mathbb{N}$ there exists $N \ge 1$ such that $|f(n)| < n^{-c}$ for all $n \in S$ with
$n \ge N$. -/
def IsNegligibleOn (S : Set ℕ) (f : (n : ℕ) → n ∈ S → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) (hn : n ∈ S), N ≤ n → |f n hn| < (n : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `IsNegligibleOn`. -/
theorem isNegligibleOn_def (S : Set ℕ) (f : (n : ℕ) → n ∈ S → ℝ) :
    IsNegligibleOn S f =
      ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) (hn : n ∈ S), N ≤ n →
        |f n hn| < (n : ℝ) ^ (-(c : ℤ)) := by rfl

@[simp, grind =] theorem isNegligibleOn_iff {S : Set ℕ} {f : (n : ℕ) → n ∈ S → ℝ} :
    IsNegligibleOn S f ↔
      ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) (hn : n ∈ S), N ≤ n →
        |f n hn| < (n : ℝ) ^ (-(c : ℤ)) := by rfl

/-- Negligibility on `Set.univ` coincides with `IsNegligible`. -/
theorem isNegligibleOn_univ_iff {f : ℕ → ℝ} :
    IsNegligibleOn Set.univ (fun n _ ↦ f n) ↔ IsNegligible f := by simp

/-- The identically zero function on $S \subseteq \mathbb{N}$ is negligible on $S$. -/
theorem IsNegligibleOn.zero (S : Set ℕ) : IsNegligibleOn S (fun _ _ ↦ 0) :=
  fun c ↦ ⟨1, le_rfl, fun n _ hn ↦ by
    simpa using zpow_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n) (-(c : ℤ))⟩

/-- Eventual absolute domination on $S$ preserves `IsNegligibleOn`. -/
theorem IsNegligibleOn.mono {S : Set ℕ} {f g : (n : ℕ) → n ∈ S → ℝ} (hg : IsNegligibleOn S g)
    (h : ∃ M : ℕ, ∀ (n : ℕ) (hn : n ∈ S), M ≤ n → |f n hn| ≤ |g n hn|) :
    IsNegligibleOn S f := by
  rcases h with ⟨M, hM⟩; intro c; rcases hg c with ⟨N, hN1, hN⟩
  exact ⟨max N M, le_trans hN1 (le_max_left N M), fun n hn hle ↦
    lt_of_le_of_lt (hM n hn (le_trans (le_max_right N M) hle))
      (hN n hn (le_trans (le_max_left N M) hle))⟩

private lemma mul_zpow_neg_succ_eq {n c : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) = (n : ℝ) ^ (-(c : ℤ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (n : ℝ) * (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ))
      = (n : ℝ) ^ (1 : ℤ) * (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) := by rw [zpow_one]
    _ = (n : ℝ) ^ ((1 : ℤ) + -((c + 1 : ℕ) : ℤ)) := (zpow_add₀ hn0 _ _).symm
    _ = (n : ℝ) ^ (-(c : ℤ)) := by push_cast; ring_nf

/-- Negligible functions on $S \subseteq \mathbb{N}$ are closed under pointwise addition. -/
theorem IsNegligibleOn.add {S : Set ℕ} {f g : (n : ℕ) → n ∈ S → ℝ}
    (hf : IsNegligibleOn S f) (hg : IsNegligibleOn S g) :
    IsNegligibleOn S (fun n hn ↦ f n hn + g n hn) := by
  intro c
  rcases hf (c + 1) with ⟨N₁, _, hf₁⟩; rcases hg (c + 1) with ⟨N₂, _, hg₁⟩
  refine ⟨max 2 (max N₁ N₂), by omega, fun n hn hle ↦ ?_⟩
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left 2 _) hle
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 2 _)) hle
  have hN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 2 _)) hle
  calc |f n hn + g n hn| ≤ |f n hn| + |g n hn| := abs_add_le _ _
    _ < (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) + (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) :=
        add_lt_add (hf₁ n hn hN₁) (hg₁ n hn hN₂)
    _ = 2 * (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) := (two_mul _).symm
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right h2n (by positivity)
    _ = (n : ℝ) ^ (-(c : ℤ)) := mul_zpow_neg_succ_eq (by omega)

/-- The identically zero function is negligible. -/
theorem IsNegligible.zero : IsNegligible (fun _ ↦ 0) :=
  isNegligibleOn_univ_iff.mp (IsNegligibleOn.zero Set.univ)

/-- Negligibility is preserved under pointwise negation. -/
theorem IsNegligible.neg {f : ℕ → ℝ} (hf : IsNegligible f) : IsNegligible (fun n ↦ -f n) :=
  fun c ↦ let ⟨N, hN1, hN⟩ := hf c; ⟨N, hN1, fun n hn ↦ by simpa only [abs_neg] using hN n hn⟩

/-- Negligibility is preserved under pointwise absolute value. -/
theorem IsNegligible.abs {f : ℕ → ℝ} (hf : IsNegligible f) : IsNegligible (fun n ↦ |f n|) :=
  fun c ↦ let ⟨N, hN1, hN⟩ := hf c; ⟨N, hN1, fun n hn ↦ by simpa only [abs_abs] using hN n hn⟩

/-- Eventual absolute domination preserves `IsNegligible`. -/
theorem IsNegligible.mono {f g : ℕ → ℝ} (hg : IsNegligible g)
    (h : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → |f n| ≤ |g n|) : IsNegligible f :=
  let ⟨M, hM⟩ := h
  isNegligibleOn_univ_iff.mp ((isNegligibleOn_univ_iff.mpr hg).mono ⟨M, fun n _ ↦ hM n⟩)

/-- Negligible functions are closed under pointwise addition. -/
theorem IsNegligible.add {f g : ℕ → ℝ} (hf : IsNegligible f) (hg : IsNegligible g) :
    IsNegligible (fun n ↦ f n + g n) :=
  isNegligibleOn_univ_iff.mp
    ((isNegligibleOn_univ_iff.mpr hf).add (isNegligibleOn_univ_iff.mpr hg))

/-- Negligible functions are closed under multiplication by any real constant. -/
theorem IsNegligible.const_mul (a : ℝ) {f : ℕ → ℝ} (hf : IsNegligible f) :
    IsNegligible (fun n ↦ a * f n) := by
  intro c; rcases hf (c + 1) with ⟨N₁, hN₁, hf₁⟩
  let M : ℕ := Nat.ceil |a| + 1
  refine ⟨max M N₁, le_trans hN₁ (le_max_right M N₁), fun n hn ↦ ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left M N₁) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right M N₁) hn
  have hn1 : 1 ≤ n := le_trans hN₁ hnN₁
  have ha_le : |a| ≤ (n : ℝ) := (Nat.le_ceil |a|).trans (by exact_mod_cast (by omega : _ ≤ n))
  calc |a * f n| = |a| * |f n| := abs_mul a (f n)
    _ ≤ (n : ℝ) * |f n| := mul_le_mul_of_nonneg_right ha_le (abs_nonneg (f n))
    _ < (n : ℝ) * (n : ℝ) ^ (-((c + 1 : ℕ) : ℤ)) :=
        mul_lt_mul_of_pos_left (hf₁ n hnN₁) (Nat.cast_pos.mpr (by omega))
    _ = (n : ℝ) ^ (-(c : ℤ)) := mul_zpow_neg_succ_eq hn1

/-- For every integer exponent $k \ge 1$, $n \mapsto \exp(-n^k)$ is negligible. -/
theorem isNegligible_exp_neg_pow {k : ℕ} (hk : 1 ≤ k) :
    IsNegligible (fun n ↦ Real.exp (-((n : ℝ) ^ k))) := by
  intro c; refine ⟨(c + 1).factorial + 2, by omega, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < ((c + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (c + 1))
  have hfact_lt : ((c + 1).factorial : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : _ < n)
  have hpow_le : (n : ℝ) ^ (c + 1) ≤ ((n : ℝ) ^ k) ^ (c + 1) :=
    pow_le_pow_left₀ hn_pos.le (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)) _
  have hexp : ((n : ℝ) ^ k) ^ (c + 1) ≤ ((c + 1).factorial : ℝ) * Real.exp ((n : ℝ) ^ k) := by
    rw [mul_comm]
    exact (div_le_iff₀ hfact_pos).mp
      (Real.pow_div_factorial_le_exp ((n : ℝ) ^ k) (by positivity) (c + 1))
  have hmul : ((c + 1).factorial : ℝ) * (n : ℝ) ^ c <
      ((c + 1).factorial : ℝ) * Real.exp ((n : ℝ) ^ k) :=
    calc ((c + 1).factorial : ℝ) * (n : ℝ) ^ c
        < (n : ℝ) * (n : ℝ) ^ c := mul_lt_mul_of_pos_right hfact_lt (pow_pos hn_pos c)
      _ = (n : ℝ) ^ (c + 1) := (pow_succ' _ _).symm
      _ ≤ ((c + 1).factorial : ℝ) * Real.exp ((n : ℝ) ^ k) := hpow_le.trans hexp
  rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, zpow_neg, zpow_natCast]
  exact inv_strictAnti₀ (pow_pos hn_pos c) (lt_of_mul_lt_mul_left hmul hfact_pos.le)

/-- Any sequence on $S \subseteq \mathbb{N}$ of magnitude at least $\delta > 0$ at arbitrarily
large indices in $S$ is not negligible on $S$. -/
theorem not_isNegligibleOn_of_frequently_ge {S : Set ℕ} {f : (n : ℕ) → n ∈ S → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ N : ℕ, ∃ (n : ℕ) (hn : n ∈ S), N ≤ n ∧ δ ≤ |f n hn|) :
    ¬ IsNegligibleOn S f := by
  intro hneg; rcases hneg 1 with ⟨N, _, hN⟩
  let M : ℕ := Nat.ceil δ⁻¹ + 1
  rcases hf (max N M) with ⟨n, hnS, hnm, hfn⟩
  have hinv_lt : δ⁻¹ < (n : ℝ) := (Nat.le_ceil δ⁻¹).trans_lt
    ((by exact_mod_cast Nat.lt_succ_self _ : (_ : ℝ) < M).trans_le
      (by exact_mod_cast le_trans (le_max_right N M) hnm))
  have hn_inv_lt : (n : ℝ)⁻¹ < δ := by
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ) hinv_lt
  have hbound : |f n hnS| < (n : ℝ)⁻¹ := by simpa using hN n hnS (le_trans (le_max_left N M) hnm)
  linarith

/-- Any sequence taking values of magnitude at least $\delta > 0$ infinitely often is not
negligible. -/
theorem not_isNegligible_of_frequently_ge {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ δ ≤ |f n|) : ¬ IsNegligible f := by
  rw [← isNegligibleOn_univ_iff]
  exact not_isNegligibleOn_of_frequently_ge hδ fun N ↦
    let ⟨n, hn, hfn⟩ := hf N; ⟨n, trivial, hn, hfn⟩

/-- No nonzero constant sequence is negligible. -/
theorem not_isNegligible_const_of_ne_zero {a : ℝ} (ha : a ≠ 0) : ¬ IsNegligible (fun _ ↦ a) :=
  not_isNegligible_of_frequently_ge (abs_pos.mpr ha) fun N ↦ ⟨N, le_rfl, le_rfl⟩

/-! ### Boolean Distinguishing Advantage -/

/-- Acceptance-probability gap of a deterministic Boolean distinguisher
$D : \alpha \to \mathrm{Bool}$ between two probability mass functions
$P, Q : \mathrm{PMF}\, \alpha$. -/
noncomputable def distinguishingAdvantage {α : Type u} (P Q : PMF α) (D : α → Bool) : ℝ :=
  |((P.map D) true).toReal - ((Q.map D) true).toReal|

/-- Definitional unfolding of `distinguishingAdvantage`. -/
theorem distinguishingAdvantage_def {α : Type u} (P Q : PMF α) (D : α → Bool) :
    distinguishingAdvantage P Q D = |((P.map D) true).toReal - ((Q.map D) true).toReal| := by rfl

/-- Acceptance and rejection probabilities of $D$ under $P$ sum to $1$. -/
theorem toReal_map_bool_true_add_false {α : Type u} (P : PMF α) (D : α → Bool) :
    ((P.map D) true).toReal + ((P.map D) false).toReal = 1 := by
  have hsum : (P.map D) true + (P.map D) false = 1 := by
    have htsum : ∑' b : Bool, (P.map D) b = 1 := (P.map D).tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at htsum
  rw [← ENNReal.toReal_add ((P.map D).apply_ne_top true) ((P.map D).apply_ne_top false),
    hsum, ENNReal.toReal_one]

/-- Boolean distinguishing advantage is nonnegative. -/
theorem distinguishingAdvantage_nonneg {α : Type u} (P Q : PMF α) (D : α → Bool) :
    0 ≤ distinguishingAdvantage P Q D := abs_nonneg _

/-- Boolean distinguishing advantage is at most $1$. -/
theorem distinguishingAdvantage_le_one {α : Type u} (P Q : PMF α) (D : α → Bool) :
    distinguishingAdvantage P Q D ≤ 1 := by
  rw [distinguishingAdvantage_def, abs_le]
  have hp := toReal_map_bool_true_add_false P D
  have hq := toReal_map_bool_true_add_false Q D
  have hp0 : 0 ≤ ((P.map D) true).toReal := ENNReal.toReal_nonneg
  have hp0' : 0 ≤ ((P.map D) false).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ((Q.map D) true).toReal := ENNReal.toReal_nonneg
  have hq0' : 0 ≤ ((Q.map D) false).toReal := ENNReal.toReal_nonneg
  constructor <;> linarith

/-- Distinguishing advantage between a distribution and itself is zero. -/
@[simp] theorem distinguishingAdvantage_self {α : Type u} (P : PMF α) (D : α → Bool) :
    distinguishingAdvantage P P D = 0 := by simp [distinguishingAdvantage_def]

/-- Boolean distinguishing advantage is symmetric in the two distributions. -/
theorem distinguishingAdvantage_comm {α : Type u} (P Q : PMF α) (D : α → Bool) :
    distinguishingAdvantage P Q D = distinguishingAdvantage Q P D := abs_sub_comm _ _

/-- Boolean distinguishing advantage satisfies the triangle inequality. -/
theorem distinguishingAdvantage_triangle {α : Type u} (P Q R : PMF α) (D : α → Bool) :
    distinguishingAdvantage P R D ≤
      distinguishingAdvantage P Q D + distinguishingAdvantage Q R D := abs_sub_le _ _ _

private lemma map_not_true_eq_map_false {α : Type u} (P : PMF α) (D : α → Bool) :
    (P.map (fun x ↦ !D x)) true = (P.map D) false := by
  change (P.map (Bool.not ∘ D)) true = (P.map D) false
  rw [← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp

/-- Negating the Boolean output of a distinguisher leaves its distinguishing advantage unchanged. -/
theorem distinguishingAdvantage_not {α : Type u} (P Q : PMF α) (D : α → Bool) :
    distinguishingAdvantage P Q (fun x ↦ !D x) = distinguishingAdvantage P Q D := by
  rw [distinguishingAdvantage_def, distinguishingAdvantage_def,
    map_not_true_eq_map_false, map_not_true_eq_map_false]
  have hp := toReal_map_bool_true_add_false P D
  have hq := toReal_map_bool_true_add_false Q D
  rw [show ((P.map D) false).toReal - ((Q.map D) false).toReal =
      -(((P.map D) true).toReal - ((Q.map D) true).toReal) by linarith, abs_neg]

/-- On a finite sample space, Boolean distinguishing advantage is bounded above by statistical
distance. -/
theorem distinguishingAdvantage_le_statisticalDistance {α : Type u} [Fintype α]
    (P Q : PMF α) (D : α → Bool) :
    distinguishingAdvantage P Q D ≤ statisticalDistance P Q := by
  rw [distinguishingAdvantage_def, ← PMF.bind_pure_comp D P, ← PMF.bind_pure_comp D Q]
  exact distinguishing_advantage_le_statisticalDistance P Q (PMF.pure ∘ D) true

/-- If $D$ accepts $P$ with probability $1$ and rejects $Q$ with probability at least
$1 - \varepsilon$, then $D$ achieves distinguishing advantage at least $1 - \varepsilon$. -/
theorem le_distinguishingAdvantage_of_prob_bounds {α : Type u} {P Q : PMF α} {D : α → Bool}
    {ε : ℝ} (hP : ((P.map D) true).toReal = 1) (hQ : 1 - ε ≤ ((Q.map D) false).toReal) :
    1 - ε ≤ distinguishingAdvantage P Q D := by
  rw [distinguishingAdvantage_def]
  have hQsum := toReal_map_bool_true_add_false Q D
  exact le_trans (by linarith) (le_abs_self _)

private lemma toReal_map_uniformFintype_bool {α : Type u} [Fintype α] [Nonempty α]
    (D : α → Bool) (b : Bool) :
    (((PMF.uniformFintype α).map D) b).toReal =
      ((Finset.univ.filter fun x ↦ D x = b).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [PMF.uniformFintype_apply]
    trans (∑ x : α, if D x = b then (Fintype.card α : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases b <;> cases D x <;> simp
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro x _; split_ifs
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · exact ENNReal.zero_ne_top

/-- Under `PMF.uniformFintype α`, the acceptance probability of $D$ equals the fraction of inputs
mapping to `true`. -/
theorem toReal_map_uniformFintype_true {α : Type u} [Fintype α] [Nonempty α] (D : α → Bool) :
    (((PMF.uniformFintype α).map D) true).toReal =
      ((Finset.univ.filter fun x ↦ D x = true).card : ℝ) / (Fintype.card α : ℝ) :=
  toReal_map_uniformFintype_bool D true

/-- Under `PMF.uniformFintype α`, the rejection probability of $D$ equals the fraction of inputs
mapping to `false`. -/
theorem toReal_map_uniformFintype_false {α : Type u} [Fintype α] [Nonempty α] (D : α → Bool) :
    (((PMF.uniformFintype α).map D) false).toReal =
      ((Finset.univ.filter fun x ↦ D x = false).card : ℝ) / (Fintype.card α : ℝ) :=
  toReal_map_uniformFintype_bool D false

/-! ### Non-Uniform Computational Indistinguishability -/

/-- Two Boolean distribution ensembles are non-uniformly computationally indistinguishable if every
polynomial-size family of De Morgan Boolean circuits achieves negligible distinguishing
advantage. -/
def ComputationallyIndistinguishable {α : ℕ → Type u}
    (X Y : (n : ℕ) → PMF (α n → Bool)) : Prop :=
  ∀ (p : Polynomial ℕ) (D : (n : ℕ) → (α n → Bool) → Bool),
    (∀ n, BooleanCircuit.HasCircuitSize (D n) (p.eval n)) →
      IsNegligible (fun n ↦ distinguishingAdvantage (X n) (Y n) (D n))

/-- Definitional unfolding of `ComputationallyIndistinguishable`. -/
theorem computationallyIndistinguishable_def {α : ℕ → Type u}
    (X Y : (n : ℕ) → PMF (α n → Bool)) :
    ComputationallyIndistinguishable X Y =
      ∀ (p : Polynomial ℕ) (D : (n : ℕ) → (α n → Bool) → Bool),
        (∀ n, BooleanCircuit.HasCircuitSize (D n) (p.eval n)) →
          IsNegligible (fun n ↦ distinguishingAdvantage (X n) (Y n) (D n)) := by rfl

@[simp, grind =] theorem computationallyIndistinguishable_iff {α : ℕ → Type u}
    {X Y : (n : ℕ) → PMF (α n → Bool)} :
    ComputationallyIndistinguishable X Y ↔
      ∀ (p : Polynomial ℕ) (D : (n : ℕ) → (α n → Bool) → Bool),
        (∀ n, BooleanCircuit.HasCircuitSize (D n) (p.eval n)) →
          IsNegligible (fun n ↦ distinguishingAdvantage (X n) (Y n) (D n)) := by rfl

/-- Non-uniform computational indistinguishability of Boolean distribution ensembles indexed by an
index subset $S \subseteq \mathbb{N}$. -/
def ComputationallyIndistinguishableOn {α : ℕ → Type u} (S : Set ℕ)
    (X Y : (n : ℕ) → n ∈ S → PMF (α n → Bool)) : Prop :=
  ∀ (p : Polynomial ℕ) (D : (n : ℕ) → (hn : n ∈ S) → (α n → Bool) → Bool),
    (∀ n hn, BooleanCircuit.HasCircuitSize (D n hn) (p.eval n)) →
      IsNegligibleOn S (fun n hn ↦ distinguishingAdvantage (X n hn) (Y n hn) (D n hn))

/-- Definitional unfolding of `ComputationallyIndistinguishableOn`. -/
theorem computationallyIndistinguishableOn_def {α : ℕ → Type u} (S : Set ℕ)
    (X Y : (n : ℕ) → n ∈ S → PMF (α n → Bool)) :
    ComputationallyIndistinguishableOn S X Y =
      ∀ (p : Polynomial ℕ) (D : (n : ℕ) → (hn : n ∈ S) → (α n → Bool) → Bool),
        (∀ n hn, BooleanCircuit.HasCircuitSize (D n hn) (p.eval n)) →
          IsNegligibleOn S (fun n hn ↦ distinguishingAdvantage (X n hn) (Y n hn) (D n hn)) := by
  rfl

@[simp, grind =] theorem computationallyIndistinguishableOn_iff {α : ℕ → Type u} {S : Set ℕ}
    {X Y : (n : ℕ) → n ∈ S → PMF (α n → Bool)} :
    ComputationallyIndistinguishableOn S X Y ↔
      ∀ (p : Polynomial ℕ) (D : (n : ℕ) → (hn : n ∈ S) → (α n → Bool) → Bool),
        (∀ n hn, BooleanCircuit.HasCircuitSize (D n hn) (p.eval n)) →
          IsNegligibleOn S (fun n hn ↦ distinguishingAdvantage (X n hn) (Y n hn) (D n hn)) := by
  rfl

/-- Non-uniform computational indistinguishability on `Set.univ` coincides with
`ComputationallyIndistinguishable`. -/
theorem computationallyIndistinguishableOn_univ_iff {α : ℕ → Type u}
    {X Y : (n : ℕ) → PMF (α n → Bool)} :
    ComputationallyIndistinguishableOn Set.univ (fun n _ ↦ X n) (fun n _ ↦ Y n) ↔
      ComputationallyIndistinguishable X Y :=
  ⟨fun h p D hs ↦ isNegligibleOn_univ_iff.mp (h p (fun n _ ↦ D n) (fun n _ ↦ hs n)),
   fun h p D hs ↦ isNegligibleOn_univ_iff.mpr (h p (fun n ↦ D n trivial) (fun n ↦ hs n trivial))⟩

/-- Non-uniform computational indistinguishability on $S \subseteq \mathbb{N}$ is reflexive. -/
theorem ComputationallyIndistinguishableOn.refl {α : ℕ → Type u} (S : Set ℕ)
    (X : (n : ℕ) → n ∈ S → PMF (α n → Bool)) : ComputationallyIndistinguishableOn S X X :=
  fun _ _ _ ↦ by simpa only [distinguishingAdvantage_self] using IsNegligibleOn.zero S

/-- Non-uniform computational indistinguishability on $S \subseteq \mathbb{N}$ is symmetric. -/
theorem ComputationallyIndistinguishableOn.symm {α : ℕ → Type u} {S : Set ℕ}
    {X Y : (n : ℕ) → n ∈ S → PMF (α n → Bool)} (h : ComputationallyIndistinguishableOn S X Y) :
    ComputationallyIndistinguishableOn S Y X :=
  fun p D hs ↦ by simpa only [distinguishingAdvantage_comm] using h p D hs

/-- Non-uniform computational indistinguishability on $S \subseteq \mathbb{N}$ is transitive. -/
theorem ComputationallyIndistinguishableOn.trans {α : ℕ → Type u} {S : Set ℕ}
    {X Y Z : (n : ℕ) → n ∈ S → PMF (α n → Bool)}
    (hXY : ComputationallyIndistinguishableOn S X Y)
    (hYZ : ComputationallyIndistinguishableOn S Y Z) :
    ComputationallyIndistinguishableOn S X Z := by
  intro p D hs; refine ((hXY p D hs).add (hYZ p D hs)).mono ⟨0, fun n hn _ ↦ ?_⟩
  rw [abs_of_nonneg (distinguishingAdvantage_nonneg _ _ _),
    abs_of_nonneg (add_nonneg (distinguishingAdvantage_nonneg _ _ _)
      (distinguishingAdvantage_nonneg _ _ _))]
  exact distinguishingAdvantage_triangle (X n hn) (Y n hn) (Z n hn) (D n hn)

/-- Non-uniform computational indistinguishability is reflexive. -/
theorem ComputationallyIndistinguishable.refl {α : ℕ → Type u}
    (X : (n : ℕ) → PMF (α n → Bool)) : ComputationallyIndistinguishable X X :=
  computationallyIndistinguishableOn_univ_iff.mp
    (ComputationallyIndistinguishableOn.refl Set.univ (fun n _ ↦ X n))

/-- Non-uniform computational indistinguishability is symmetric. -/
theorem ComputationallyIndistinguishable.symm {α : ℕ → Type u}
    {X Y : (n : ℕ) → PMF (α n → Bool)} (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable Y X :=
  computationallyIndistinguishableOn_univ_iff.mp
    (ComputationallyIndistinguishableOn.symm (computationallyIndistinguishableOn_univ_iff.mpr h))

/-- Non-uniform computational indistinguishability is transitive. -/
theorem ComputationallyIndistinguishable.trans {α : ℕ → Type u}
    {X Y Z : (n : ℕ) → PMF (α n → Bool)}
    (hXY : ComputationallyIndistinguishable X Y) (hYZ : ComputationallyIndistinguishable Y Z) :
    ComputationallyIndistinguishable X Z :=
  computationallyIndistinguishableOn_univ_iff.mp
    ((computationallyIndistinguishableOn_univ_iff.mpr hXY).trans
      (computationallyIndistinguishableOn_univ_iff.mpr hYZ))

/-- Statistical indistinguishability implies non-uniform computational indistinguishability. -/
theorem ComputationallyIndistinguishable.of_statisticalDistance {α : ℕ → Type u}
    [∀ n, Fintype (α n → Bool)] {X Y : (n : ℕ) → PMF (α n → Bool)}
    (h : IsNegligible (fun n ↦ statisticalDistance (X n) (Y n))) :
    ComputationallyIndistinguishable X Y :=
  fun _ D _ ↦ h.mono ⟨0, fun n _ ↦ by
    rw [abs_of_nonneg (distinguishingAdvantage_nonneg _ _ _),
      abs_of_nonneg (statisticalDistance_nonneg _ _)]
    exact distinguishingAdvantage_le_statisticalDistance (X n) (Y n) (D n)⟩

/-- Existence of a polynomial-size circuit distinguisher with non-negligible advantage refutes
`ComputationallyIndistinguishable`. -/
theorem not_computationallyIndistinguishable_of_distinguisher {α : ℕ → Type u}
    {X Y : (n : ℕ) → PMF (α n → Bool)} (p : Polynomial ℕ) (D : (n : ℕ) → (α n → Bool) → Bool)
    (hsize : ∀ n, BooleanCircuit.HasCircuitSize (D n) (p.eval n))
    (hadv : ¬ IsNegligible (fun n ↦ distinguishingAdvantage (X n) (Y n) (D n))) :
    ¬ ComputationallyIndistinguishable X Y := fun h ↦ hadv (h p D hsize)

/-- Existence of a polynomial-size circuit distinguisher on $S$ with advantage not negligible on $S$
refutes `ComputationallyIndistinguishableOn`. -/
theorem not_computationallyIndistinguishableOn_of_distinguisher {α : ℕ → Type u} {S : Set ℕ}
    {X Y : (n : ℕ) → n ∈ S → PMF (α n → Bool)} (p : Polynomial ℕ)
    (D : (n : ℕ) → (hn : n ∈ S) → (α n → Bool) → Bool)
    (hsize : ∀ n hn, BooleanCircuit.HasCircuitSize (D n hn) (p.eval n))
    (hadv : ¬ IsNegligibleOn S (fun n hn ↦ distinguishingAdvantage (X n hn) (Y n hn) (D n hn))) :
    ¬ ComputationallyIndistinguishableOn S X Y := fun h ↦ hadv (h p D hsize)

/-! ### Yao Coin-Fixing and Randomized Circuit Distinguishers -/

private def fixRightWire {α : Type u} {β : Type*} {k : ℕ} (ω : β → Bool) :
    BooleanCircuit.Wire (α ⊕ β) k → BooleanCircuit.Wire α k
  | .const b => .const b
  | .input (Sum.inl x) => .input x
  | .input (Sum.inr y) => .const (ω y)
  | .gate j => .gate j

private lemma evalVal_fixRightWire {α : Type u} {β : Type*} {k : ℕ} (ω : β → Bool)
    (v : α → Bool) (prev : Fin k → Bool) (w : BooleanCircuit.Wire (α ⊕ β) k) :
    (fixRightWire ω w).evalVal v prev = w.evalVal (Sum.elim v ω) prev := by
  cases w with
  | const b => simp [fixRightWire]
  | input s => cases s <;> simp [fixRightWire]
  | gate j => simp [fixRightWire]

private def fixRightGate {α : Type u} {β : Type*} {k : ℕ} (ω : β → Bool) :
    BooleanCircuit.Gate (α ⊕ β) k → BooleanCircuit.Gate α k
  | .compl w => .compl (fixRightWire ω w)
  | .inf w₁ w₂ => .inf (fixRightWire ω w₁) (fixRightWire ω w₂)
  | .sup w₁ w₂ => .sup (fixRightWire ω w₁) (fixRightWire ω w₂)

private lemma evalVal_fixRightGate {α : Type u} {β : Type*} {k : ℕ} (ω : β → Bool)
    (v : α → Bool) (prev : Fin k → Bool) (g : BooleanCircuit.Gate (α ⊕ β) k) :
    (fixRightGate ω g).evalVal v prev = g.evalVal (Sum.elim v ω) prev := by
  cases g <;> simp [fixRightGate, evalVal_fixRightWire]

private def fixRightCircuit {α : Type u} {β : Type*} (ω : β → Bool)
    (C : BooleanCircuit.Circuit (α ⊕ β)) : BooleanCircuit.Circuit α :=
  ⟨C.size, fun k ↦ fixRightGate ω (C.gates k), fixRightWire ω C.output⟩

private lemma size_fixRightCircuit {α : Type u} {β : Type*} (ω : β → Bool)
    (C : BooleanCircuit.Circuit (α ⊕ β)) : (fixRightCircuit ω C).size = C.size := rfl

private lemma gateVal_fixRightCircuit {α : Type u} {β : Type*} (ω : β → Bool)
    (C : BooleanCircuit.Circuit (α ⊕ β)) (v : α → Bool)
    (k : Fin (fixRightCircuit ω C).size) :
    (fixRightCircuit ω C).gateVal v k =
      C.gateVal (Sum.elim v ω) (k.cast (size_fixRightCircuit ω C)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind _ ih =>
    subst hn; rw [BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Circuit.gateVal_eq]
    dsimp only [fixRightCircuit, Fin.val_cast]; rw [evalVal_fixRightGate]
    congr 1; ext j; exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

private lemma eval_fixRightCircuit {α : Type u} {β : Type*} (ω : β → Bool)
    (C : BooleanCircuit.Circuit (α ⊕ β)) (v : α → Bool) :
    (fixRightCircuit ω C).eval v = C.eval (Sum.elim v ω) := by
  rw [BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.eval_def,
    BooleanCircuit.Circuit.wireVal_def, BooleanCircuit.Circuit.wireVal_def]
  dsimp only [fixRightCircuit]; rw [evalVal_fixRightWire]
  congr 1; ext j; exact gateVal_fixRightCircuit ω C v j

/-- Hardwiring any fixed Boolean assignment $\omega : \beta \to \mathrm{Bool}$ to the right input
summand of a Boolean function over $\alpha \oplus \beta$ preserves De Morgan circuit size bounds. -/
theorem hasCircuitSize_fixCoins {α : Type u} {β : Type*} {C : ((α ⊕ β) → Bool) → Bool} {s : ℕ}
    (hC : BooleanCircuit.HasCircuitSize C s) (ω : β → Bool) :
    BooleanCircuit.HasCircuitSize (fun x ↦ C (Sum.elim x ω)) s :=
  let ⟨C₀, hs, hc⟩ := hC
  ⟨fixRightCircuit ω C₀, hs, fun v ↦ (eval_fixRightCircuit ω C₀ v).trans (hc _)⟩

private lemma toReal_bind_map_fintype_true {γ : Type u} {Ω : Type*} [Fintype Ω]
    (P : PMF γ) (R : PMF Ω) (f : γ → Ω → Bool) :
    ((P.bind fun x ↦ R.map (f x)) true).toReal =
      ∑ ω : Ω, (R ω).toReal * ((P.map fun x ↦ f x ω) true).toReal := by
  have hcomm : (P.bind fun x ↦ R.map (f x)) = R.bind fun ω ↦ P.map fun x ↦ f x ω := by
    simp only [← PMF.bind_pure_comp]; exact PMF.bind_comm P R (fun x ω ↦ PMF.pure (f x ω))
  rw [hcomm, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  · exact fun ω _ ↦ ENNReal.mul_ne_top (R.apply_ne_top ω) ((P.map _).apply_ne_top true)

/-- **Yao's coin-fixing lemma**: for any randomized Boolean circuit distinguisher taking $m$
uniform random coin bits, there exists a deterministic coin assignment achieving at least the same
distinguishing advantage. -/
theorem exists_coin_fixing_ge_randomized_advantage {α : Type u} (m : ℕ)
    (P Q : PMF (α → Bool)) (C : ((α ⊕ Fin m) → Bool) → Bool) :
    ∃ ω : Fin m → Bool,
      |((P.bind fun x ↦
            (PMF.uniformFintype (Fin m → Bool)).map fun r ↦ C (Sum.elim x r)) true).toReal -
          ((Q.bind fun x ↦
            (PMF.uniformFintype (Fin m → Bool)).map fun r ↦ C (Sum.elim x r)) true).toReal| ≤
        distinguishingAdvantage P Q (fun x ↦ C (Sum.elim x ω)) := by
  let R : PMF (Fin m → Bool) := PMF.uniformFintype (Fin m → Bool)
  obtain ⟨ω₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ω : Fin m → Bool ↦ distinguishingAdvantage P Q (fun x ↦ C (Sum.elim x ω)))
    Finset.univ_nonempty
  refine ⟨ω₀, ?_⟩
  rw [toReal_bind_map_fintype_true P R (fun x r ↦ C (Sum.elim x r)),
    toReal_bind_map_fintype_true Q R (fun x r ↦ C (Sum.elim x r)), ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun ω _ ↦ (mul_sub (R ω).toReal _ _).symm]
  have hsum_one : ∑ ω : Fin m → Bool, (R ω).toReal = 1 := by
    have htsum : ∑' ω : Fin m → Bool, R ω = 1 := R.tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun ω _ ↦ R.apply_ne_top ω), htsum, ENNReal.toReal_one]
  calc |∑ ω : Fin m → Bool, (R ω).toReal * (((P.map fun x ↦ C (Sum.elim x ω)) true).toReal -
          ((Q.map fun x ↦ C (Sum.elim x ω)) true).toReal)|
      ≤ ∑ ω : Fin m → Bool, |(R ω).toReal * (((P.map fun x ↦ C (Sum.elim x ω)) true).toReal -
          ((Q.map fun x ↦ C (Sum.elim x ω)) true).toReal)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : Fin m → Bool,
          (R ω).toReal * distinguishingAdvantage P Q (fun x ↦ C (Sum.elim x ω)) :=
        Finset.sum_congr rfl fun ω _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, distinguishingAdvantage_def]
    _ ≤ ∑ ω : Fin m → Bool,
          (R ω).toReal * distinguishingAdvantage P Q (fun x ↦ C (Sum.elim x ω₀)) :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hmax ω (Finset.mem_univ ω)) ENNReal.toReal_nonneg
    _ = distinguishingAdvantage P Q (fun x ↦ C (Sum.elim x ω₀)) := by
        rw [← Finset.sum_mul, hsum_one, one_mul]

/-- Equivalence of `ComputationallyIndistinguishableOn` with indistinguishability against
randomized polynomial-size De Morgan circuits fed uniform random coin bits. -/
theorem computationallyIndistinguishableOn_iff_randomized {α : ℕ → Type u} {S : Set ℕ}
    {X Y : (n : ℕ) → n ∈ S → PMF (α n → Bool)} :
    ComputationallyIndistinguishableOn S X Y ↔
      ∀ (p r : Polynomial ℕ)
        (C : (n : ℕ) → (hn : n ∈ S) → ((α n ⊕ Fin (r.eval n)) → Bool) → Bool),
        (∀ n hn, BooleanCircuit.HasCircuitSize (C n hn) (p.eval n)) →
          IsNegligibleOn S fun n hn ↦
            |(((X n hn).bind fun x ↦ (PMF.uniformFintype (Fin (r.eval n) → Bool)).map
                fun ω ↦ C n hn (Sum.elim x ω)) true).toReal -
              (((Y n hn).bind fun x ↦ (PMF.uniformFintype (Fin (r.eval n) → Bool)).map
                fun ω ↦ C n hn (Sum.elim x ω)) true).toReal| := by
  constructor
  · intro hXY p r C hsize
    have hex := fun (n : ℕ) (hn : n ∈ S) ↦
      exists_coin_fixing_ge_randomized_advantage (r.eval n) (X n hn) (Y n hn) (C n hn)
    refine (hXY p (fun n hn x ↦ C n hn (Sum.elim x (hex n hn).choose))
      (fun n hn ↦ hasCircuitSize_fixCoins (hsize n hn) _)).mono ⟨0, fun n hn _ ↦ ?_⟩
    rw [abs_abs, abs_of_nonneg (distinguishingAdvantage_nonneg _ _ _)]
    exact (hex n hn).choose_spec
  · intro hrand p D hsize
    have hCsize : ∀ n hn, BooleanCircuit.HasCircuitSize
        (fun v : (α n ⊕ Fin ((0 : Polynomial ℕ).eval n)) → Bool ↦ D n hn (v ∘ Sum.inl))
        (p.eval n) := fun n hn ↦
      let ⟨C₀, hs, hc⟩ := hsize n hn
      ⟨C₀.mapInput Sum.inl, by simpa using hs,
        fun v ↦ (C₀.eval_mapInput Sum.inl v).trans (hc (v ∘ Sum.inl))⟩
    refine (hrand p 0 (fun n hn v ↦ D n hn (v ∘ Sum.inl)) hCsize).mono ⟨0, fun n hn _ ↦ ?_⟩
    have hbind : ∀ R : PMF (α n → Bool),
        (R.bind fun x ↦ (PMF.uniformFintype (Fin ((0 : Polynomial ℕ).eval n) → Bool)).map
            fun ω ↦ D n hn ((Sum.elim x ω) ∘ Sum.inl)) = R.map (D n hn) := fun R ↦ by
      have hconst : ∀ x : α n → Bool,
          ((PMF.uniformFintype (Fin ((0 : Polynomial ℕ).eval n) → Bool)).map
            fun ω ↦ D n hn ((Sum.elim x ω) ∘ Sum.inl)) = PMF.pure (D n hn x) :=
        fun x ↦ PMF.map_const _ (D n hn x)
      simp_rw [hconst]
      exact PMF.bind_pure_comp (D n hn) R
    rw [hbind (X n hn), hbind (Y n hn), ← distinguishingAdvantage_def]

/-- **Yao's equivalence for computational indistinguishability**: non-uniform computational
indistinguishability against deterministic polynomial-size circuits is equivalent to
indistinguishability against randomized polynomial-size circuits fed uniform random coin bits. -/
theorem computationallyIndistinguishable_iff_randomized {α : ℕ → Type u}
    {X Y : (n : ℕ) → PMF (α n → Bool)} :
    ComputationallyIndistinguishable X Y ↔
      ∀ (p r : Polynomial ℕ)
        (C : (n : ℕ) → ((α n ⊕ Fin (r.eval n)) → Bool) → Bool),
        (∀ n, BooleanCircuit.HasCircuitSize (C n) (p.eval n)) →
          IsNegligible fun n ↦
            |(((X n).bind fun x ↦ (PMF.uniformFintype (Fin (r.eval n) → Bool)).map
                fun ω ↦ C n (Sum.elim x ω)) true).toReal -
              (((Y n).bind fun x ↦ (PMF.uniformFintype (Fin (r.eval n) → Bool)).map
                fun ω ↦ C n (Sum.elim x ω)) true).toReal| := by
  rw [← computationallyIndistinguishableOn_univ_iff,
    computationallyIndistinguishableOn_iff_randomized]
  exact ⟨fun h p r C hs ↦ isNegligibleOn_univ_iff.mp (h p r (fun n _ ↦ C n) (fun n _ ↦ hs n)),
    fun h p r C hs ↦ isNegligibleOn_univ_iff.mpr
      (h p r (fun n ↦ C n trivial) (fun n ↦ hs n trivial))⟩

/-- Non-vacuity separation: the constant pure `true` and pure `false` ensembles on `Unit → Bool`
are not computationally indistinguishable. -/
theorem not_computationallyIndistinguishable_pure_true_false :
    ¬ ComputationallyIndistinguishable
        (fun _ : ℕ ↦ PMF.pure (fun _ : Unit ↦ true))
        (fun _ : ℕ ↦ PMF.pure (fun _ : Unit ↦ false)) := by
  refine not_computationallyIndistinguishable_of_distinguisher 0 (fun _ v ↦ v ())
    (fun _ ↦ ⟨BooleanCircuit.Circuit.var (), by simp, fun v ↦ BooleanCircuit.Circuit.eval_var () v⟩)
    ?_
  rw [show (fun _ : ℕ ↦ distinguishingAdvantage (PMF.pure (fun _ : Unit ↦ true))
      (PMF.pure (fun _ : Unit ↦ false)) (fun v : Unit → Bool ↦ v ())) = fun _ ↦ 1 from by
    ext _; rw [distinguishingAdvantage_def, PMF.pure_map, PMF.pure_map]; simp]
  exact not_isNegligible_const_of_ne_zero one_ne_zero

end Computability
