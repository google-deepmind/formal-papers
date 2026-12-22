module

public import PaperLib.Computability.Complexity.ComputationalIndistinguishability
public import PaperLib.Computability.Complexity.Distributions
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Prod

/-!
# Negligible Functions, Uniform Birthday Collisions, and Pseudorandom Function Advantage

This module develops asymptotic polynomial bounds, inverse-polynomial and limit
characterizations of negligible functions, finite uniform birthday collision probabilities, and
pseudorandom function advantage on top of `ComputationalIndistinguishability`:

1. **Polynomially bounded functions (`ℕ → ℕ`)**: functions dominated pointwise by the evaluation
   of a univariate polynomial over `ℕ`, together with closure under constants, the identity,
   addition, multiplication, powers, pointwise monotonicity, and an exponential separation showing
   that `n ↦ 2 ^ n` is not polynomially bounded.
2. **Negligible functions (`ℕ → ℝ`)**: extending `Computability.IsNegligible` with the strict
   `1 / n ^ c` characterization (`isNegligible_iff_forall_lt_inv_pow`), the `|f n| * n ^ c → 0`
   product limit characterization (`isNegligible_iff_tendsto`), `@[simp]` absolute-value
   equivalence, global/nonnegative domination, multiplication by polynomially bounded functions,
   exponential and birthday-bound examples, and non-negligibility of inverse polynomials.
3. **Uniform birthday collision probability**: the exact collision probability
   `collisionProbUniform α Q` of `Q` independent uniform samples `(Fin Q → α)` on a finite
   nonempty alphabet `α`, its pushforward `PMF` representation, base cases (`Q = 0, 1, 2`), the
   general `Q * (Q - 1) / (2 * |α|)` union bound, and negligibility on `n`-bit strings for any
   polynomially bounded query schedule `Q`.
4. **Keyed pseudorandom function advantage and fresh uniform evaluation**: the distinguishing
   advantage `prfAdvantage F B` of a Boolean distinguisher `B` against a keyed family
   `F : Seed → Dom → Out`, its statistical-distance upper bound, and exact independence of a
   fresh evaluation point `z₀ ∉ S` from restrictions to `S` under the uniform distribution on
   `Dom → Out`.

## Main declarations

- `Computability.IsPolyBounded`, `Computability.isPolyBounded_def`,
  `Computability.isPolyBounded_iff`, `Computability.isPolyBounded_const`,
  `Computability.isPolyBounded_id`, `Computability.IsPolyBounded.add`,
  `Computability.IsPolyBounded.mul`, `Computability.IsPolyBounded.pow`,
  `Computability.IsPolyBounded.mono`, `Computability.not_isPolyBounded_two_pow`.
- `Computability.isNegligible_iff_forall_lt_inv_pow`, `Computability.isNegligible_iff_tendsto`,
  `Computability.isNegligible_abs_iff`, `Computability.IsNegligible.of_abs_le`,
  `Computability.IsNegligible.mono_nonneg`, `Computability.IsNegligible.mul_isPolyBounded`,
  `Computability.isNegligible_inv_two_pow`, `Computability.isNegligible_isPolyBounded_div_two_pow`,
  `Computability.isNegligible_birthday_bound`, `Computability.not_isNegligible_inv_add_one_pow`.
- `Computability.collisionProbUniform`, `Computability.collisionProbUniform_def`,
  `Computability.collisionProbUniform_eq_pmf_map_toReal`,
  `Computability.collisionProbUniform_nonneg`, `Computability.collisionProbUniform_le_one`,
  `Computability.collisionProbUniform_zero`, `Computability.collisionProbUniform_one`,
  `Computability.collisionProbUniform_two`, `Computability.collisionProbUniform_le`,
  `Computability.collisionProbUniform_bitstring_le`,
  `Computability.isNegligible_collisionProbUniform_bitstring`.
- `Computability.prfAdvantage`, `Computability.prfAdvantage_def`,
  `Computability.prfAdvantage_nonneg`, `Computability.prfAdvantage_le_one`,
  `Computability.prfAdvantage_id`, `Computability.prfAdvantage_le_statisticalDistance`,
  `Computability.uniformFintype_fun_eval_notMem`.

## References

* Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut, et al., *Feedback
  Coding Enables Inference-Time Covert Agentic Communication*, arXiv:2609.24994 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace Computability

/-! ### 1. Polynomially Bounded Functions (`ℕ → ℕ`) -/

section PolyBounded

/-- A function `f : ℕ → ℕ` is polynomially bounded if it is bounded pointwise above by the
evaluation of some univariate polynomial with natural-number coefficients. -/
def IsPolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n : ℕ, f n ≤ p.eval n

/-- Propositional equality unfolding `IsPolyBounded`. -/
theorem isPolyBounded_def (f : ℕ → ℕ) :
    IsPolyBounded f = (∃ p : Polynomial ℕ, ∀ n : ℕ, f n ≤ p.eval n) :=
  propext ⟨ id, id ⟩

/-- Logical equivalence unfolding `IsPolyBounded`. -/
@[simp]
theorem isPolyBounded_iff {f : ℕ → ℕ} :
    IsPolyBounded f ↔ ∃ p : Polynomial ℕ, ∀ n : ℕ, f n ≤ p.eval n :=
  Iff.rfl

/-- Every constant function `ℕ → ℕ` is polynomially bounded. -/
theorem isPolyBounded_const (c : ℕ) : IsPolyBounded (fun _ ↦ c) :=
  ⟨Polynomial.C c, fun _ ↦ by simp⟩

/-- The identity function `id : ℕ → ℕ` is polynomially bounded. -/
theorem isPolyBounded_id : IsPolyBounded id :=
  ⟨Polynomial.X, fun _ ↦ by simp⟩

/-- Pointwise sums of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBounded.add {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n ↦ f n + g n) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p + q, fun n ↦ ?_⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (hp n) (hq n)

/-- Pointwise products of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBounded.mul {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n ↦ f n * g n) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p * q, fun n ↦ ?_⟩
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (hp n) (hq n)

/-- Pointwise natural powers of a polynomially bounded function are polynomially bounded. -/
theorem IsPolyBounded.pow {f : ℕ → ℕ} (hf : IsPolyBounded f) (k : ℕ) :
    IsPolyBounded (fun n ↦ f n ^ k) := by
  rcases hf with ⟨p, hp⟩
  refine ⟨p ^ k, fun n ↦ ?_⟩
  rw [Polynomial.eval_pow]
  exact Nat.pow_le_pow_left (hp n) k

/-- Any function dominated pointwise by a polynomially bounded function is polynomially bounded. -/
theorem IsPolyBounded.mono {f g : ℕ → ℕ} (hg : IsPolyBounded g) (hfg : ∀ n, f n ≤ g n) :
    IsPolyBounded f := by
  rcases hg with ⟨p, hp⟩
  exact ⟨p, fun n ↦ (hfg n).trans (hp n)⟩

private lemma poly_eval_le_mul_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simpa using Nat.mul_le_mul_left (p.coeff i) (Nat.pow_le_pow_right hn hi')

/-- Exponential growth `n ↦ 2 ^ n` is not polynomially bounded. -/
theorem not_isPolyBounded_two_pow : ¬ IsPolyBounded (fun n ↦ 2 ^ n) := by
  rintro ⟨p, hp⟩
  let C : ℝ := ((p.eval 1 : ℕ) : ℝ)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ C * ((n : ℝ) ^ p.natDegree / (2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_const_div_const_pow_of_one_lt p.natDegree one_lt_two)
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ C * ((n : ℝ) ^ p.natDegree / (2 : ℝ) ^ n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← mul_div_assoc, one_le_div h2pos]
    dsimp only [C]
    exact_mod_cast (hp n).trans (poly_eval_le_mul_pow p hn)
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hle
  linarith

end PolyBounded

/-! ### 2. Negligible Functions (`ℕ → ℝ`) -/

section Negligible

/-- Eventual strict inverse-polynomial characterization of negligible functions: `f` is negligible
if and only if for every `c : ℕ`, there exists `N ≥ 1` such that `|f n| < 1 / n ^ c` for all
`n ≥ N`. -/
theorem isNegligible_iff_forall_lt_inv_pow {f : ℕ → ℝ} :
    IsNegligible f ↔ ∀ c : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → |f n| < 1 / (n : ℝ) ^ c := by
  rw [isNegligible_iff]
  simp_rw [zpow_neg, zpow_natCast, one_div]

/-- Asymptotic product-limit characterization of negligible functions: `f` is negligible if and
only if `|f n| * n ^ c → 0` as `n → ∞` for every exponent `c : ℕ`. -/
theorem isNegligible_iff_tendsto {f : ℕ → ℝ} :
    IsNegligible f ↔
      ∀ c : ℕ, Filter.Tendsto (fun n : ℕ ↦ |f n| * (n : ℝ) ^ c) Filter.atTop (nhds 0) := by
  rw [isNegligible_iff_forall_lt_inv_pow]
  constructor
  · intro h c
    rcases h (c + 1) with ⟨N, hN1, hN⟩
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle : |f n| ≤ 1 / (n : ℝ) ^ (c + 1) := le_of_lt (hN n hn)
    calc |f n| * (n : ℝ) ^ c
        ≤ (1 / (n : ℝ) ^ (c + 1)) * (n : ℝ) ^ c :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [pow_succ]
          field_simp [hnpos.ne']
  · intro hf c
    have hlt : ∀ᶠ n : ℕ in Filter.atTop, |f n| * (n : ℝ) ^ c < 1 :=
      (hf c).eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hlt
    rcases hlt with ⟨M, hM⟩
    refine ⟨max M 1, le_max_right M 1, fun n hn ↦ ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) ^ c := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    rw [lt_div_iff₀ hnpos]
    exact hM n ((le_max_left M 1).trans hn)

/-- Pointwise absolute value is negligible if and only if the original function is negligible. -/
theorem isNegligible_abs_iff {f : ℕ → ℝ} : IsNegligible (fun n ↦ |f n|) ↔ IsNegligible f :=
  ⟨fun h ↦ by
    rw [isNegligible_iff] at h ⊢
    simpa only [abs_abs] using h,
   IsNegligible.abs⟩

/-- Any function dominated in absolute value by a negligible function is negligible. -/
theorem IsNegligible.of_abs_le {f g : ℕ → ℝ} (hg : IsNegligible g) (hle : ∀ n, |f n| ≤ |g n|) :
    IsNegligible f :=
  hg.mono ⟨0, fun n _ ↦ hle n⟩

/-- Any nonnegative function bounded above by a negligible function is negligible. -/
theorem IsNegligible.mono_nonneg {f g : ℕ → ℝ} (hg : IsNegligible g)
    (hf0 : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n) : IsNegligible f :=
  hg.of_abs_le fun n ↦ by
    rw [abs_of_nonneg (hf0 n), abs_of_nonneg ((hf0 n).trans (hle n))]
    exact hle n

/-- Multiplying a negligible function by a polynomially bounded natural-valued function yields a
negligible function. -/
theorem IsNegligible.mul_isPolyBounded {Q : ℕ → ℕ} {η : ℕ → ℝ}
    (hQ : IsPolyBounded Q) (hη : IsNegligible η) :
    IsNegligible (fun n ↦ (Q n : ℝ) * η n) := by
  rw [isNegligible_iff_tendsto]
  have hηt := isNegligible_iff_tendsto.mp hη
  rcases hQ with ⟨p, hp⟩
  let C : ℝ := ((p.eval 1 : ℕ) : ℝ)
  intro c
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ C * (|η n| * (n : ℝ) ^ (p.natDegree + c)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hηt (p.natDegree + c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hQn : (Q n : ℝ) ≤ C * (n : ℝ) ^ p.natDegree := by
    dsimp only [C]
    exact_mod_cast (hp n).trans (poly_eval_le_mul_pow p hn)
  calc |(Q n : ℝ) * η n| * (n : ℝ) ^ c
      = (Q n : ℝ) * (|η n| * (n : ℝ) ^ c) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (Q n)), mul_assoc]
    _ ≤ (C * (n : ℝ) ^ p.natDegree) * (|η n| * (n : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_right hQn (by positivity)
    _ = C * (|η n| * (n : ℝ) ^ (p.natDegree + c)) := by
        rw [pow_add]
        ring

/-- Reciprocal powers of two `n ↦ 1 / 2 ^ n` form a negligible function. -/
theorem isNegligible_inv_two_pow : IsNegligible (fun n ↦ 1 / (2 : ℝ) ^ n) := by
  rw [isNegligible_iff_tendsto]
  intro c
  have h := tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two
  refine h.congr fun n ↦ ?_
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
  rw [abs_of_nonneg hpos, one_div_mul_eq_div]

/-- Any polynomially bounded numerator divided by `2 ^ n` is negligible. -/
theorem isNegligible_isPolyBounded_div_two_pow {Q : ℕ → ℕ} (hQ : IsPolyBounded Q) :
    IsNegligible (fun n ↦ (Q n : ℝ) / (2 : ℝ) ^ n) := by
  refine (isNegligible_inv_two_pow.mul_isPolyBounded hQ).of_abs_le fun n ↦ ?_
  rw [div_eq_mul_one_div]

/-- The birthday-collision upper bound `Q(n) * (Q(n) - 1) / 2 ^ (n + 1)` is negligible whenever
`Q` is polynomially bounded. -/
theorem isNegligible_birthday_bound {Q : ℕ → ℕ} (hQ : IsPolyBounded Q) :
    IsNegligible (fun n ↦ ((Q n : ℝ) * ((Q n : ℝ) - 1)) / (2 : ℝ) ^ (n + 1)) := by
  refine (isNegligible_isPolyBounded_div_two_pow (hQ.pow 2)).of_abs_le fun n ↦ ?_
  have hnum : |(Q n : ℝ) * ((Q n : ℝ) - 1)| ≤ ((Q n ^ 2 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Q n) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (Q n : ℝ) := by exact_mod_cast hpos
      have hnonneg : 0 ≤ (Q n : ℝ) * ((Q n : ℝ) - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr h1)
      rw [abs_of_nonneg hnonneg, Nat.cast_pow]
      nlinarith
  have hden : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  calc |((Q n : ℝ) * ((Q n : ℝ) - 1)) / (2 : ℝ) ^ (n + 1)|
      = |(Q n : ℝ) * ((Q n : ℝ) - 1)| / (2 : ℝ) ^ (n + 1) := by
        rw [abs_div, abs_of_pos h2pos]
    _ ≤ ((Q n ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right hnum h2pos.le
    _ ≤ ((Q n ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
    _ = |((Q n ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ n| :=
        (abs_of_nonneg (by positivity)).symm

/-- No inverse polynomial `n ↦ 1 / (n + 1) ^ k` is negligible. -/
theorem not_isNegligible_inv_add_one_pow (k : ℕ) :
    ¬ IsNegligible (fun n ↦ 1 / ((n : ℝ) + 1) ^ k) := by
  intro h
  rw [isNegligible_iff_tendsto] at h
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / (2 : ℝ) ^ k ≤ |1 / ((n : ℝ) + 1) ^ k| * (n : ℝ) ^ k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hpow : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
      calc ((n : ℝ) + 1) ^ k
          ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
    rw [abs_of_pos (by positivity), one_div_mul_eq_div]
    calc (1 : ℝ) / (2 : ℝ) ^ k
        = (n : ℝ) ^ k / ((2 : ℝ) ^ k * (n : ℝ) ^ k) := by
          field_simp [hnpos.ne']
      _ ≤ (n : ℝ) ^ k / ((n : ℝ) + 1) ^ k :=
          div_le_div_of_nonneg_left hnpos.le (by positivity) hpow
  have hbound : (1 : ℝ) / (2 : ℝ) ^ k ≤ 0 := ge_of_tendsto (h k) hle
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ k := by positivity
  linarith

end Negligible

/-! ### 3. Uniform Birthday Collision Probability -/

section BirthdayCollision

/-- Probability that `Q` independent uniform samples `ν : Fin Q → α` from a finite nonempty type
`α` contain at least one collision (`¬ Function.Injective ν`). -/
noncomputable def collisionProbUniform (α : Type*) [Fintype α] [Nonempty α] (Q : ℕ) : ℝ := by
  classical
  exact (((PMF.uniformFintype (Fin Q → α)).map
    (fun ν ↦ decide (¬ Function.Injective ν))) true).toReal

/-- Representation of `collisionProbUniform α Q` as the probability of `true` under pushing
forward `PMF.uniformFintype (Fin Q → α)` by the collision indicator. -/
theorem collisionProbUniform_eq_pmf_map_toReal (α : Type*) [Fintype α] [Nonempty α] (Q : ℕ)
    [DecidablePred (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)] :
    collisionProbUniform α Q =
      (((PMF.uniformFintype (Fin Q → α)).map
        (fun ν ↦ decide (¬ Function.Injective ν))) true).toReal := by
  unfold collisionProbUniform
  congr 3
  funext ν
  congr 1

/-- Counting-ratio formula for `collisionProbUniform` under any `DecidablePred` instance for
non-injectivity. -/
theorem collisionProbUniform_def (α : Type*) [Fintype α] [Nonempty α] (Q : ℕ)
    [DecidablePred (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)] :
    collisionProbUniform α Q =
      ((Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card : ℝ) /
        (Fintype.card (Fin Q → α) : ℝ) := by
  have hmap : ((PMF.uniformFintype (Fin Q → α)).map
      (fun ν ↦ decide (¬ Function.Injective ν))) true =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν),
        PMF.uniformFintype (Fin Q → α) ν := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h : ¬ Function.Injective ν <;> simp [h]
  rw [collisionProbUniform_eq_pmf_map_toReal, hmap]
  simp only [PMF.uniformFintype_apply, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

/-- Uniform collision probability is nonnegative. -/
theorem collisionProbUniform_nonneg (α : Type*) [Fintype α] [Nonempty α] (Q : ℕ) :
    0 ≤ collisionProbUniform α Q := by
  classical
  rw [collisionProbUniform_def]
  positivity

/-- Uniform collision probability is at most `1`. -/
theorem collisionProbUniform_le_one (α : Type*) [Fintype α] [Nonempty α] (Q : ℕ) :
    collisionProbUniform α Q ≤ 1 := by
  classical
  rw [collisionProbUniform_def]
  have hpos : (0 : ℝ) < (Fintype.card (Fin Q → α) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_le_univ _)

/-- Zero samples cannot collide. -/
@[simp]
theorem collisionProbUniform_zero (α : Type*) [Fintype α] [Nonempty α] :
    collisionProbUniform α 0 = 0 := by
  classical
  rw [collisionProbUniform_def]
  have hempty : Finset.univ.filter (fun ν : Fin 0 → α ↦ ¬ Function.Injective ν) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ν _
    exact not_not.mpr (Function.injective_of_subsingleton ν)
  rw [hempty]
  simp

/-- A single sample cannot collide with itself. -/
@[simp]
theorem collisionProbUniform_one (α : Type*) [Fintype α] [Nonempty α] :
    collisionProbUniform α 1 = 0 := by
  classical
  rw [collisionProbUniform_def]
  have hempty : Finset.univ.filter (fun ν : Fin 1 → α ↦ ¬ Function.Injective ν) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ν _
    exact not_not.mpr (Function.injective_of_subsingleton ν)
  rw [hempty]
  simp

/-- Two independent uniform samples from `α` collide with probability `1 / |α|`. -/
theorem collisionProbUniform_two (α : Type*) [Fintype α] [Nonempty α] :
    collisionProbUniform α 2 = 1 / (Fintype.card α : ℝ) := by
  classical
  rw [collisionProbUniform_def]
  have hiff : ∀ ν : Fin 2 → α, ¬ Function.Injective ν ↔ ν 0 = ν 1 := by
    intro ν
    constructor
    · intro h
      by_contra hne
      apply h
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
    · intro h01 hinj
      have : (0 : Fin 2) = 1 := hinj h01
      exact absurd this (by decide)
  have hcard : (Finset.univ.filter (fun ν : Fin 2 → α ↦ ¬ Function.Injective ν)).card =
      Fintype.card α := by
    have hfilt : Finset.univ.filter (fun ν : Fin 2 → α ↦ ¬ Function.Injective ν) =
        Finset.univ.image (fun a : α ↦ (fun _ : Fin 2 ↦ a)) := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_image]
      constructor
      · intro h01
        refine ⟨ν 0, funext fun i ↦ ?_⟩
        fin_cases i
        · rfl
        · exact h01
      · rintro ⟨a, rfl⟩
        rfl
    rw [hfilt, Finset.card_image_of_injective _ (fun a b hab ↦ congr_fun hab 0),
      Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hcard, Fintype.card_fun, Fintype.card_fin]
  push_cast
  field_simp [hpos.ne']

private lemma card_strict_pairs_fin (Q : ℕ) :
    (((Finset.univ : Finset (Fin Q × Fin Q)).filter (fun p ↦ p.1 < p.2)).card : ℝ) =
      ((Q : ℝ) * ((Q : ℝ) - 1)) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    let S := (Finset.univ : Finset (Fin (Q + 1) × Fin (Q + 1))).filter (fun p ↦ p.1 < p.2)
    let S₁ := ((Finset.univ : Finset (Fin Q × Fin Q)).filter (fun p ↦ p.1 < p.2)).map
      ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun p q hpq ↦
        Prod.ext (Fin.castSucc_injective Q (congr_arg Prod.fst hpq))
          (Fin.castSucc_injective Q (congr_arg Prod.snd hpq))⟩
    let S₂ := (Finset.univ : Finset (Fin Q)).map
      ⟨fun i ↦ (i.castSucc, Fin.last Q), fun i j hij ↦
        Fin.castSucc_injective Q (congr_arg Prod.fst hij)⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨p, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨i, _, hi⟩
      exact (Fin.castSucc_lt_last p.2).ne (congr_arg Prod.snd hi).symm
    have hunion : S = S₁ ∪ S₂ := by
      ext ⟨a, b⟩
      simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · intro hab
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · have ha : a < Fin.last Q := hab.trans (Fin.castSucc_lt_last b')
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · left
            exact ⟨(a', b'), Fin.castSucc_lt_castSucc_iff.mp hab, rfl⟩
          · exact absurd ha (lt_irrefl _)
        · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · right
            exact ⟨a', rfl⟩
          · exact absurd hab (lt_irrefl _)
      · rintro (⟨⟨a', b'⟩, hab', hpair⟩ | ⟨a', hpair⟩)
        · cases hpair
          exact Fin.castSucc_lt_castSucc_iff.mpr hab'
        · cases hpair
          exact Fin.castSucc_lt_last a'
    have hcard : S.card =
        ((Finset.univ : Finset (Fin Q × Fin Q)).filter (fun p ↦ p.1 < p.2)).card + Q := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      simp [S₁, S₂]
    change (S.card : ℝ) = _
    rw [hcard, Nat.cast_add, ih]
    push_cast
    ring

private lemma card_collision_pair_mul_card (α : Type*) [Fintype α] {Q : ℕ}
    [DecidableEq α] {i j : Fin Q} (hij : i ≠ j) :
    (Finset.univ.filter (fun ν : Fin Q → α ↦ ν i = ν j)).card * Fintype.card α =
      Fintype.card (Fin Q → α) := by
  have htot : Fintype.card (Fin Q → α) =
      Fintype.card α * Fintype.card ({k : Fin Q // k ≠ i} → α) := by
    rw [Fintype.card_congr (Equiv.piSplitAt i (fun _ : Fin Q ↦ α)), Fintype.card_prod]
  have hsub : Fintype.card {ν : Fin Q → α // ν i = ν j} =
      Fintype.card ({k : Fin Q // k ≠ i} → α) := by
    refine Fintype.card_congr
      { toFun := fun ν k ↦ ν.val k.val
        invFun := fun g ↦
          ⟨fun k ↦ if h : k = i then g ⟨j, hij.symm⟩ else g ⟨k, h⟩, by simp [hij.symm]⟩
        left_inv := fun ⟨ν, hν⟩ ↦ by
          ext k
          dsimp only
          split_ifs with hki
          · subst hki
            exact hν.symm
          · rfl
        right_inv := fun g ↦ by
          funext ⟨k, hki⟩
          dsimp only
          split_ifs with h
          · exact absurd h hki
          · rfl }
  have hfilt : (Finset.univ.filter (fun ν : Fin Q → α ↦ ν i = ν j)).card =
      Fintype.card {ν : Fin Q → α // ν i = ν j} :=
    (Fintype.card_of_subtype (Finset.univ.filter (fun ν : Fin Q → α ↦ ν i = ν j))
      (fun _ ↦ Finset.mem_filter_univ _)).symm
  rw [hfilt, hsub, htot, mul_comm]

/-- Birthday union bound: the collision probability of `Q` uniform samples on `α` is at most
`Q * (Q - 1) / (2 * |α|)`. -/
theorem collisionProbUniform_le (α : Type*) [Fintype α] [Nonempty α] (Q : ℕ) :
    collisionProbUniform α Q ≤ ((Q : ℝ) * ((Q : ℝ) - 1)) / (2 * (Fintype.card α : ℝ)) := by
  classical
  rw [collisionProbUniform_def]
  let P : Finset (Fin Q × Fin Q) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hsub : Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν) ⊆
      P.biUnion (fun p ↦ Finset.univ.filter (fun ν : Fin Q → α ↦ ν p.1 = ν p.2)) := by
    intro ν hν
    have hnot : ¬ Function.Injective ν := (Finset.mem_filter.mp hν).2
    rw [Function.Injective] at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij_eq, hij_ne⟩
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_eq⟩⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_eq.symm⟩⟩
  have hcard_le : (Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card ≤
      ∑ p ∈ P, (Finset.univ.filter (fun ν : Fin Q → α ↦ ν p.1 = ν p.2)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmul_le : (Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card *
      Fintype.card α ≤ P.card * Fintype.card (Fin Q → α) := by
    calc (Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card * Fintype.card α
        ≤ (∑ p ∈ P, (Finset.univ.filter (fun ν : Fin Q → α ↦ ν p.1 = ν p.2)).card) *
            Fintype.card α := Nat.mul_le_mul_right _ hcard_le
      _ = ∑ p ∈ P, (Finset.univ.filter (fun ν : Fin Q → α ↦ ν p.1 = ν p.2)).card *
            Fintype.card α := Finset.sum_mul _ _ _
      _ = ∑ _p ∈ P, Fintype.card (Fin Q → α) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact card_collision_pair_mul_card α (Finset.mem_filter.mp hp).2.ne
      _ = P.card * Fintype.card (Fin Q → α) := by simp
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfun_pos : (0 : ℝ) < (Fintype.card (Fin Q → α) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hreal : ((Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card : ℝ) *
      (Fintype.card α : ℝ) ≤ (P.card : ℝ) * (Fintype.card (Fin Q → α) : ℝ) := by
    exact_mod_cast hmul_le
  have hP : (P.card : ℝ) = ((Q : ℝ) * ((Q : ℝ) - 1)) / 2 := card_strict_pairs_fin Q
  rw [div_le_div_iff₀ hfun_pos (by positivity)]
  calc ((Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card : ℝ) *
        (2 * (Fintype.card α : ℝ))
      = 2 * (((Finset.univ.filter (fun ν : Fin Q → α ↦ ¬ Function.Injective ν)).card : ℝ) *
          (Fintype.card α : ℝ)) := by ring
    _ ≤ 2 * ((P.card : ℝ) * (Fintype.card (Fin Q → α) : ℝ)) := by linarith
    _ = ((Q : ℝ) * ((Q : ℝ) - 1)) * (Fintype.card (Fin Q → α) : ℝ) := by
        rw [hP]
        ring

/-- Birthday collision bound specialized to `n`-bit strings `Fin n → Bool`. -/
theorem collisionProbUniform_bitstring_le (n Q : ℕ) :
    collisionProbUniform (Fin n → Bool) Q ≤ ((Q : ℝ) * ((Q : ℝ) - 1)) / (2 : ℝ) ^ (n + 1) := by
  have h := collisionProbUniform_le (Fin n → Bool) Q
  have hcard : (2 * (Fintype.card (Fin n → Bool) : ℝ)) = (2 : ℝ) ^ (n + 1) := by
    simp [pow_succ, mul_comm]
  rwa [hcard] at h

/-- On `n`-bit strings, the uniform collision probability of `Q(n)` samples is negligible whenever
`Q` is polynomially bounded. -/
theorem isNegligible_collisionProbUniform_bitstring {Q : ℕ → ℕ} (hQ : IsPolyBounded Q) :
    IsNegligible (fun n ↦ collisionProbUniform (Fin n → Bool) (Q n)) :=
  (isNegligible_birthday_bound hQ).mono_nonneg
    (fun n ↦ collisionProbUniform_nonneg (Fin n → Bool) (Q n))
    (fun n ↦ collisionProbUniform_bitstring_le n (Q n))

end BirthdayCollision

/-! ### 4. Keyed Pseudorandom Function Advantage & Fresh Uniform Function Evaluation -/

section PRFAdvantage

private lemma uniformFintype_fintype_congr {X : Type*} (h₁ h₂ : Fintype X) [Nonempty X] :
    @PMF.uniformFintype X h₁ _ = @PMF.uniformFintype X h₂ _ := by
  congr 1
  exact Subsingleton.elim h₁ h₂

/-- Distinguishing advantage of a randomized Boolean distinguisher `B : (Dom → Out) → PMF Bool`
against a keyed function family `F : Seed → Dom → Out` relative to a truly uniform random function
`Dom → Out`. -/
noncomputable def prfAdvantage {Seed Dom Out : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Dom] [Fintype Out] [Nonempty Out]
    (F : Seed → Dom → Out) (B : (Dom → Out) → PMF Bool) : ℝ := by
  classical
  exact |(((PMF.uniformFintype Seed).bind (fun κ ↦ B (F κ))) true).toReal -
    (((PMF.uniformFintype (Dom → Out)).bind B) true).toReal|

/-- Definitional unfolding of `prfAdvantage` under any `DecidableEq Dom` instance. -/
theorem prfAdvantage_def {Seed Dom Out : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Dom] [DecidableEq Dom] [Fintype Out] [Nonempty Out]
    (F : Seed → Dom → Out) (B : (Dom → Out) → PMF Bool) :
    prfAdvantage F B =
      |(((PMF.uniformFintype Seed).bind (fun κ ↦ B (F κ))) true).toReal -
        (((PMF.uniformFintype (Dom → Out)).bind B) true).toReal| := by
  unfold prfAdvantage
  rw [uniformFintype_fintype_congr (X := Dom → Out) _ inferInstance]

/-- Pseudorandom function distinguishing advantage is nonnegative. -/
theorem prfAdvantage_nonneg {Seed Dom Out : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Dom] [Fintype Out] [Nonempty Out]
    (F : Seed → Dom → Out) (B : (Dom → Out) → PMF Bool) :
    0 ≤ prfAdvantage F B := by
  classical
  rw [prfAdvantage_def]
  exact abs_nonneg _

/-- Pseudorandom function distinguishing advantage is at most `1`. -/
theorem prfAdvantage_le_one {Seed Dom Out : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Dom] [Fintype Out] [Nonempty Out]
    (F : Seed → Dom → Out) (B : (Dom → Out) → PMF Bool) :
    prfAdvantage F B ≤ 1 := by
  classical
  rw [prfAdvantage_def]
  have h01 : ∀ P : PMF Bool, 0 ≤ (P true).toReal ∧ (P true).toReal ≤ 1 := fun P ↦
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using P.coe_le_one true)⟩
  obtain ⟨hl0, hl1⟩ := h01 ((PMF.uniformFintype Seed).bind (fun κ ↦ B (F κ)))
  obtain ⟨hr0, hr1⟩ := h01 ((PMF.uniformFintype (Dom → Out)).bind B)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Against the identity family `(Dom → Out) → Dom → Out`, every distinguisher has zero PRF
advantage. -/
@[simp]
theorem prfAdvantage_id {Dom Out : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Out] [Nonempty Out] (B : (Dom → Out) → PMF Bool) :
    prfAdvantage (id : (Dom → Out) → Dom → Out) B = 0 := by
  rw [prfAdvantage_def]
  simp

/-- The PRF advantage of any distinguisher `B` against `F` is bounded above by the statistical
distance between the induced function distribution `(PMF.uniformFintype Seed).map F` and the
uniform distribution on `Dom → Out`. -/
theorem prfAdvantage_le_statisticalDistance {Seed Dom Out : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Dom] [DecidableEq Dom] [Fintype Out] [Nonempty Out]
    (F : Seed → Dom → Out) (B : (Dom → Out) → PMF Bool) :
    prfAdvantage F B ≤
      statisticalDistance ((PMF.uniformFintype Seed).map F) (PMF.uniformFintype (Dom → Out)) := by
  rw [prfAdvantage_def]
  have hmap : (((PMF.uniformFintype Seed).map F).bind B) =
      (PMF.uniformFintype Seed).bind (fun κ ↦ B (F κ)) :=
    PMF.bind_map (PMF.uniformFintype Seed) F B
  rw [← hmap]
  exact distinguishing_advantage_le_statisticalDistance
    ((PMF.uniformFintype Seed).map F) (PMF.uniformFintype (Dom → Out)) B true

private def splitEvalNotMemEquiv {Dom Out : Type*} [DecidableEq Dom]
    (S : Finset Dom) {z₀ : Dom} (hz₀ : z₀ ∉ S) :
    (Dom → Out) ≃ ((S → Out) × Out) × ({d : Dom // d ∉ insert z₀ S} → Out) where
  toFun R := ((fun x : S ↦ R x.val, R z₀), fun u ↦ R u.val)
  invFun p d :=
    if hdS : d ∈ S then p.1.1 ⟨d, hdS⟩
    else if hdz : d = z₀ then p.1.2
    else p.2 ⟨d, by simp [hdS, hdz]⟩
  left_inv R := by
    funext d
    dsimp only
    split_ifs with hdS hdz
    · rfl
    · subst hdz; rfl
    · rfl
  right_inv := by
    rintro ⟨⟨g, y⟩, h⟩
    ext1
    · ext1
      · funext ⟨d, hdS⟩
        simp [hdS]
      · simp [hz₀]
    · funext ⟨d, hd⟩
      have hd' : d ≠ z₀ ∧ d ∉ S := by simpa using hd
      simp [hd'.1, hd'.2]

/-- Under a uniformly random function `R : Dom → Out`, restricting `R` to `S : Finset Dom` and
evaluating `R` at any fresh point `z₀ ∉ S` are independent and each uniformly distributed. -/
theorem uniformFintype_fun_eval_notMem {Dom Out : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Out] [Nonempty Out] (S : Finset Dom) {z₀ : Dom} (hz₀ : z₀ ∉ S) :
    (PMF.uniformFintype (Dom → Out)).map (fun R ↦ (fun x : S ↦ R x.val, R z₀)) =
      (PMF.uniformFintype (S → Out)).prod (PMF.uniformFintype Out) := by
  classical
  let e := splitEvalNotMemEquiv (Out := Out) S hz₀
  let Rest := {d : Dom // d ∉ insert z₀ S} → Out
  have hcard_dom : Fintype.card (Dom → Out) =
      (Fintype.card (S → Out) * Fintype.card Out) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  ext ⟨g, y⟩
  have hmap : ((PMF.uniformFintype (Dom → Out)).map (fun R ↦ (fun x : S ↦ R x.val, R z₀))) (g, y) =
      ∑ R ∈ Finset.univ.filter (fun R : Dom → Out ↦ (e R).1 = (g, y)),
        PMF.uniformFintype (Dom → Out) R := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    have hiff : ((g, y) = (fun x : S ↦ R x.val, R z₀)) ↔ ((e R).1 = (g, y)) := by
      simp only [e, splitEvalNotMemEquiv, Equiv.coe_fn_mk]
      exact eq_comm
    by_cases h : (e R).1 = (g, y)
    · have h' : (g, y) = (fun x : S ↦ R x.val, R z₀) := hiff.mpr h
      simp [h, h']
    · have h' : ¬ ((g, y) = (fun x : S ↦ R x.val, R z₀)) := mt hiff.mp h
      simp [h, h']
  rw [hmap, PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Finset.sum_congr rfl (fun R _ ↦ PMF.uniformFintype_apply R), Finset.sum_const, nsmul_eq_mul]
  have hfiber : (Finset.univ.filter (fun R : Dom → Out ↦ (e R).1 = (g, y))).card =
      Fintype.card Rest := by
    rw [← Fintype.card_of_subtype (Finset.univ.filter (fun R : Dom → Out ↦ (e R).1 = (g, y)))
      (fun _ ↦ Finset.mem_filter_univ _)]
    refine Fintype.card_congr
      { toFun := fun R ↦ (e R.val).2
        invFun := fun h ↦ ⟨e.symm ((g, y), h), by simp⟩
        left_inv := fun ⟨R, hR⟩ ↦ by
          ext1
          dsimp only
          have hpair : ((g, y), (e R).2) = e R := Prod.ext hR.symm rfl
          rw [hpair, e.symm_apply_apply]
        right_inv := fun h ↦ by simp }
  rw [hfiber, hcard_dom]
  have hA0 : (Fintype.card (S → Out) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB0 : (Fintype.card Out : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC0 : (Fintype.card Rest : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAtop : (Fintype.card (S → Out) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hBtop : (Fintype.card Out : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hCtop : (Fintype.card Rest : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hAB0 : (Fintype.card (S → Out) : ℝ≥0∞) * (Fintype.card Out : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero hA0 hB0
  have hABtop : (Fintype.card (S → Out) : ℝ≥0∞) * (Fintype.card Out : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top hAtop hBtop
  push_cast
  rw [ENNReal.mul_inv (Or.inl hAB0) (Or.inl hABtop),
    ENNReal.mul_inv (Or.inl hA0) (Or.inl hAtop),
    ← mul_assoc, mul_comm (Fintype.card Rest : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel hC0 hCtop, mul_one]

end PRFAdvantage

end Computability
