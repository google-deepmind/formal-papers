module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.TuranKubilius
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Chebyshev

/-!
# Normal Order, Turán--Kubilius Inequality, and Prime-Sum Tail Bounds

Develops restricted distinct prime-factor counting, the natural-density-one filter and
Hardy--Ramanujan normal orders, unconditional Turán--Kubilius inequalities over `[RCLike 𝕜]`
(for finite prime sets, restricted prime-factor counts, and general additive functions centered
at either the prime-only expectation or the prime-power expectation), Mertens--Chebyshev
prime-sum and tail bounds (including a sharp lower bound refuting $O(1 / z^2)$ decay for
$\sum_{p > z} (\log p) / p^2$), and totient log-ratio bounds.

## Main declarations

- Restricted prime-factor counting: `ArithmeticFunction.cardDistinctFactorsIn`,
  `ArithmeticFunction.isAdditive_cardDistinctFactorsIn`,
  `ArithmeticFunction.not_isCompletelyAdditive_cardDistinctFactorsIn_of_mem`.
- Density-one filter and normal order: `Nat.densityOneFilter`, `Nat.IsLittleOAlmostAll`,
  `Nat.HasNormalOrder`, `Nat.hasNormalOrder_of_tendsto_avg_relErr`,
  `Nat.hasNormalOrder_of_tendsto_sum_sq_div_sq`.
- Turán--Kubilius inequalities (`[RCLike 𝕜]`): `Nat.primePowersLE`,
  `ArithmeticFunction.primeExpectation`, `ArithmeticFunction.primePowerExpectation`,
  `ArithmeticFunction.primePowerVariance`, `ArithmeticFunction.sum_norm_primeSum_sub_sq_le`,
  `ArithmeticFunction.sum_sq_primeSum_sub_le`,
  `ArithmeticFunction.sum_sq_cardDistinctFactorsIn_sub_le`,
  `ArithmeticFunction.IsAdditive.sum_norm_sub_primeExpectation_sq_le`,
  `ArithmeticFunction.IsAdditive.sum_norm_sub_primePowerExpectation_sq_le`.
- Mertens--Chebyshev prime tails and totient log-ratio bounds:
  `ArithmeticFunction.abs_sum_primesLE_log_div_sub_log_le_of_one_le`,
  `ArithmeticFunction.sum_primesLE_log_sq_div_le`,
  `ArithmeticFunction.sum_primesLE_log_sq_div_le_three_mul_sq`,
  `ArithmeticFunction.summable_prime_gt_log_div_sq`,
  `ArithmeticFunction.tsum_prime_gt_log_div_sq_le`,
  `ArithmeticFunction.one_div_exp_ten_mul_le_tsum_prime_gt_log_div_sq`,
  `ArithmeticFunction.not_exists_tsum_prime_gt_log_div_sq_le_div_sq`,
  `Nat.log_div_totient_eq_sum_primeFactors`, `Nat.log_div_totient_le_log_log_log`,
  `Nat.log_div_totient_le_log_log`, `Nat.div_totient_le_const_mul_log_log`.
-/

@[expose] public section
open Filter Finset ProbabilityTheory
open scoped Asymptotics Topology

/-! ### Part 1: Restricted distinct prime factor counting -/
namespace ArithmeticFunction
open scoped omega
/-- Number of distinct prime factors of `n` lying in `S : Set ℕ` (with `0 ↦ 0`). -/
noncomputable def cardDistinctFactorsIn (S : Set ℕ) : ArithmeticFunction ℕ where
  toFun n := ∑ p ∈ n.primeFactors, S.indicator (1 : ℕ → ℕ) p
  map_zero' := by simp

lemma cardDistinctFactorsIn_def (S : Set ℕ) : cardDistinctFactorsIn S =
    ⟨fun n ↦ ∑ p ∈ n.primeFactors, S.indicator (1 : ℕ → ℕ) p, by simp⟩ := rfl

@[simp, grind =] lemma cardDistinctFactorsIn_apply (S : Set ℕ) (n : ℕ) :
    cardDistinctFactorsIn S n = ∑ p ∈ n.primeFactors, S.indicator (1 : ℕ → ℕ) p := rfl

lemma cardDistinctFactorsIn_apply_zero (S : Set ℕ) : cardDistinctFactorsIn S 0 = 0 := by simp

lemma cardDistinctFactorsIn_apply_one (S : Set ℕ) : cardDistinctFactorsIn S 1 = 0 := by simp

/-- Express `cardDistinctFactorsIn S n` as the cardinality of `n.primeFactors.filter (· ∈ S)`. -/
theorem cardDistinctFactorsIn_eq_card_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) :
    cardDistinctFactorsIn S n = (n.primeFactors.filter (· ∈ S)).card := by
  rw [cardDistinctFactorsIn_apply, card_filter]
  exact sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ S <;> simp [hp]

/-- Evaluation of `cardDistinctFactorsIn S` at a prime `p`. -/
theorem cardDistinctFactorsIn_apply_prime {S : Set ℕ} {p : ℕ} (hp : p.Prime) :
    cardDistinctFactorsIn S p = S.indicator (1 : ℕ → ℕ) p := by simp [hp.primeFactors]

/-- Evaluation of `cardDistinctFactorsIn S` at a positive prime power `p ^ k`. -/
theorem cardDistinctFactorsIn_apply_prime_pow {S : Set ℕ} {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    cardDistinctFactorsIn S (p ^ k) = S.indicator (1 : ℕ → ℕ) p := by
  simp [Nat.primeFactors_pow p hk, hp.primeFactors]

/-- Restricting `cardDistinctFactorsIn` to `Set.univ` recovers `ω`. -/
@[simp, grind =] theorem cardDistinctFactorsIn_univ_eq_cardDistinctFactors :
    cardDistinctFactorsIn Set.univ = ω := by ext n; simp [cardDistinctFactors_eq_card_primeFactors]

/-- Restricting `cardDistinctFactorsIn` to the empty set yields `0`. -/
@[simp, grind =] theorem cardDistinctFactorsIn_empty :
    cardDistinctFactorsIn ∅ = 0 := by ext n; simp

/-- Monotonicity of `cardDistinctFactorsIn` in the prime subset `S`. -/
theorem cardDistinctFactorsIn_mono {S T : Set ℕ} (hST : S ⊆ T) (n : ℕ) :
    cardDistinctFactorsIn S n ≤ cardDistinctFactorsIn T n := by
  rw [cardDistinctFactorsIn_apply, cardDistinctFactorsIn_apply]
  exact sum_le_sum fun p _ ↦ by by_cases hp : p ∈ S <;> simp [hp, show p ∈ S → p ∈ T from @hST p]

/-- Upper bound `cardDistinctFactorsIn S n ≤ ω n`. -/
theorem cardDistinctFactorsIn_le_cardDistinctFactors (S : Set ℕ) (n : ℕ) :
    cardDistinctFactorsIn S n ≤ ω n := by
  simpa using cardDistinctFactorsIn_mono (Set.subset_univ S) n

/-- Coprime additivity of `cardDistinctFactorsIn S`. -/
theorem cardDistinctFactorsIn_mul_of_coprime (S : Set ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) : cardDistinctFactorsIn S (m * n) =
      cardDistinctFactorsIn S m + cardDistinctFactorsIn S n :=
  (sum_congr (Nat.primeFactors_mul hm hn) fun _ _ ↦ rfl).trans
    (sum_union hmn.disjoint_primeFactors)

/-- `cardDistinctFactorsIn S` is an additive arithmetic function. -/
theorem isAdditive_cardDistinctFactorsIn (S : Set ℕ) : (cardDistinctFactorsIn S).IsAdditive :=
  isAdditive_iff.mpr ⟨cardDistinctFactorsIn_apply_one S,
    fun hm hn hmn ↦ cardDistinctFactorsIn_mul_of_coprime S hm hn hmn⟩

/-- Cast of `cardDistinctFactorsIn S n` into any `AddCommMonoidWithOne`. -/
theorem cardDistinctFactorsIn_cast_eq_sum {R : Type*} [AddCommMonoidWithOne R] (S : Set ℕ) (n : ℕ) :
    (cardDistinctFactorsIn S n : R) = ∑ p ∈ n.primeFactors, S.indicator (1 : ℕ → R) p := by
  rw [cardDistinctFactorsIn_apply, Nat.cast_sum]
  exact sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ S <;> simp [hp]

/-- Positive witness: `6` has exactly one odd prime factor. -/
theorem cardDistinctFactorsIn_odd_six : cardDistinctFactorsIn {p : ℕ | Odd p} 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, cardDistinctFactorsIn_mul_of_coprime _ (by decide)
    (by decide) (by decide), cardDistinctFactorsIn_apply_prime Nat.prime_two,
    cardDistinctFactorsIn_apply_prime Nat.prime_three]
  simp [show ¬ Odd (2 : ℕ) by decide, show Odd (3 : ℕ) by decide]

/-- Zero witness: `4` has no odd prime factors. -/
theorem cardDistinctFactorsIn_odd_four : cardDistinctFactorsIn {p : ℕ | Odd p} 4 = 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, cardDistinctFactorsIn_apply_prime_pow Nat.prime_two
    (by decide)]; simp [show ¬ Odd (2 : ℕ) by decide]

/-- Whenever `S` contains a prime `p`, `cardDistinctFactorsIn S` is not completely additive. -/
theorem not_isCompletelyAdditive_cardDistinctFactorsIn_of_mem {S : Set ℕ} {p : ℕ}
    (hp : p.Prime) (hS : p ∈ S) : ¬ (cardDistinctFactorsIn S).IsCompletelyAdditive := fun h ↦ by
  have hmul := h.map_mul hp.ne_zero hp.ne_zero
  rw [← sq, cardDistinctFactorsIn_apply_prime_pow hp (by decide),
    cardDistinctFactorsIn_apply_prime hp] at hmul; simp [hS] at hmul
end ArithmeticFunction

/-! ### Part 2: Asymptotic density-one filter and normal order -/
namespace Nat
section DensityOneFilter
/-- A set `S : Set ℕ` has asymptotic density `1` iff its complement has asymptotic density `0`. -/
theorem hasAsymptoticDensity_one_iff_compl_zero {S : Set ℕ} :
    HasAsymptoticDensity S 1 ↔ HasAsymptoticDensity Sᶜ 0 :=
  ⟨fun h ↦ by simpa using h.compl, fun h ↦ by simpa using h.compl⟩

/-- The filter of subsets of `ℕ` of asymptotic natural density `1`. -/
def densityOneFilter : Filter ℕ where
  sets := {S : Set ℕ | HasAsymptoticDensity Sᶜ 0}
  univ_sets := by simpa using hasAsymptoticDensity_empty
  sets_of_superset hx hxy :=
    PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_zero (Set.compl_subset_compl.mpr hxy) hx
  inter_sets {x y} hx hy := by
    change HasAsymptoticDensity (x ∩ y)ᶜ 0; rw [Set.compl_inter]
    exact PaperLib.ProbabilityTheory.HasAsymptoticDensity.union_zero hx hy

lemma densityOneFilter_def :
    densityOneFilter.sets = {S : Set ℕ | HasAsymptoticDensity Sᶜ 0} := rfl

@[simp, grind =] lemma mem_densityOneFilter_iff {S : Set ℕ} :
    S ∈ densityOneFilter ↔ HasAsymptoticDensity Sᶜ 0 := Iff.rfl

/-- Membership in `Nat.densityOneFilter` is equivalent to having asymptotic density `1`. -/
theorem hasAsymptoticDensity_one_iff_mem_densityOneFilter {S : Set ℕ} :
    HasAsymptoticDensity S 1 ↔ S ∈ densityOneFilter := hasAsymptoticDensity_one_iff_compl_zero

/-- Eventual truth along `Nat.densityOneFilter` means the failure set has density `0`. -/
theorem eventually_densityOneFilter_iff {p : ℕ → Prop} :
    (∀ᶠ n in densityOneFilter, p n) ↔ HasAsymptoticDensity {n : ℕ | ¬ p n} 0 := Iff.rfl

/-- Eventual truth along `Nat.densityOneFilter` means the truth set has density `1`. -/
theorem eventually_densityOneFilter_iff_density_one {p : ℕ → Prop} :
    (∀ᶠ n in densityOneFilter, p n) ↔ HasAsymptoticDensity {n : ℕ | p n} 1 :=
  hasAsymptoticDensity_one_iff_compl_zero.symm

/-- `Nat.densityOneFilter` is non-degenerate (`NeBot`). -/
instance instNeBotDensityOneFilter : densityOneFilter.NeBot := neBot_iff.mpr fun hbot ↦ by
  have h0 : HasAsymptoticDensity (∅ : Set ℕ)ᶜ 0 := by rw [← mem_densityOneFilter_iff, hbot]; trivial
  rw [Set.compl_empty] at h0; have := h0.unique hasAsymptoticDensity_univ; norm_num at this

/-- Every cofinite subset of `ℕ` belongs to `Nat.densityOneFilter`. -/
theorem densityOneFilter_le_atTop : densityOneFilter ≤ atTop := fun _ hS ↦ by
  rcases mem_atTop_sets.mp hS with ⟨N, hN⟩
  exact ((Set.finite_Iio N).subset fun n hn ↦ by
    by_contra hlt; exact hn (hN n (Nat.le_of_not_lt hlt))).hasAsymptoticDensity_zero

/-- Witness: the complement of positive squares belongs to `Nat.densityOneFilter`. -/
theorem mem_densityOneFilter_not_posSq :
    {n : ℕ | ¬ ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2} ∈ densityOneFilter := by
  rw [mem_densityOneFilter_iff, show ({n : ℕ | ¬ ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2} : Set ℕ)ᶜ =
    {n : ℕ | ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2} by ext n; simp]
  exact PaperLib.ProbabilityTheory.hasAsymptoticDensity_posSq

/-- Witness: the even integers do not belong to `Nat.densityOneFilter`. -/
theorem not_mem_densityOneFilter_even : {n : ℕ | Even n} ∉ densityOneFilter := fun h ↦ by
  have := (hasAsymptoticDensity_one_iff_mem_densityOneFilter.mpr h).unique hasAsymptoticDensity_even
  norm_num at this

/-- `Nat.densityOneFilter` is strictly finer than `Filter.atTop`. -/
theorem densityOneFilter_lt_atTop : densityOneFilter < atTop :=
  lt_of_le_of_ne densityOneFilter_le_atTop fun hEq ↦ by
    rcases mem_atTop_sets.mp (hEq ▸ mem_densityOneFilter_not_posSq) with ⟨N, hN⟩
    exact hN ((N + 1) ^ 2) (by nlinarith) ⟨N + 1, by omega, rfl⟩

/-- Characterization of `S ∈ densityOneFilter` via `Dynamics.prefixCardIcc`. -/
theorem mem_densityOneFilter_iff_tendsto_prefixCardIcc {S : Set ℕ} : S ∈ densityOneFilter ↔
    Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc Sᶜ N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc

/-- Characterization of eventual truth along `densityOneFilter` via `Icc 1 N` failure counts. -/
theorem eventually_densityOneFilter_iff_tendsto_card_filter_Icc_div_zero
    {p : ℕ → Prop} [DecidablePred p] : (∀ᶠ n in densityOneFilter, p n) ↔
      Tendsto (fun N : ℕ ↦ (((Icc 1 N).filter (¬ p ·)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  rw [Filter.Eventually, mem_densityOneFilter_iff_tendsto_prefixCardIcc]
  exact tendsto_congr fun N ↦ by congr 2; rw [Dynamics.prefixCardIcc_eq_card_filter]; rfl

/-- Forward direction of the `Icc 1 N` failure-count characterization of `densityOneFilter`. -/
theorem tendsto_card_filter_Icc_div_zero_of_eventually {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ᶠ n in densityOneFilter, p n) :
    Tendsto (fun N : ℕ ↦ (((Icc 1 N).filter (¬ p ·)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  eventually_densityOneFilter_iff_tendsto_card_filter_Icc_div_zero.mp h

/-- Backward direction of the `Icc 1 N` failure-count characterization of `densityOneFilter`. -/
theorem eventually_densityOneFilter_of_tendsto_card_filter_Icc_div_zero {p : ℕ → Prop}
    [DecidablePred p] (h : Tendsto (fun N : ℕ ↦
      (((Icc 1 N).filter (¬ p ·)).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in densityOneFilter, p n :=
  eventually_densityOneFilter_iff_tendsto_card_filter_Icc_div_zero.mpr h
end DensityOneFilter
section NormalOrder
/-- `f = o(g)` for almost all `n` (along `Nat.densityOneFilter`). -/
def IsLittleOAlmostAll (f g : ℕ → ℝ) : Prop := Asymptotics.IsLittleO densityOneFilter f g

lemma isLittleOAlmostAll_def (f g : ℕ → ℝ) :
    IsLittleOAlmostAll f g = (f =o[densityOneFilter] g) := rfl

@[simp, grind =] lemma isLittleOAlmostAll_iff_isLittleO {f g : ℕ → ℝ} :
    IsLittleOAlmostAll f g ↔ f =o[densityOneFilter] g := Iff.rfl

/-- Density-one characterization of `Nat.IsLittleOAlmostAll`. -/
theorem isLittleOAlmostAll_iff {f g : ℕ → ℝ} : IsLittleOAlmostAll f g ↔
    ∀ ε > 0, HasAsymptoticDensity {n : ℕ | |f n| ≤ ε * |g n|} 1 := by
  rw [isLittleOAlmostAll_iff_isLittleO, Asymptotics.isLittleO_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
    simpa [Real.norm_eq_abs] using eventually_densityOneFilter_iff_density_one

/-- Density-zero exceptional-set characterization of `Nat.IsLittleOAlmostAll`. -/
theorem isLittleOAlmostAll_iff_zero {f g : ℕ → ℝ} : IsLittleOAlmostAll f g ↔
    ∀ ε > 0, HasAsymptoticDensity {n : ℕ | ε * |g n| < |f n|} 0 := by
  rw [isLittleOAlmostAll_iff]; refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  rw [hasAsymptoticDensity_one_iff_compl_zero,
    show ({n : ℕ | |f n| ≤ ε * |g n|} : Set ℕ)ᶜ = {n : ℕ | ε * |g n| < |f n|} by ext n; simp]

/-- Pointwise `f =o[atTop] g` implies `Nat.IsLittleOAlmostAll f g`. -/
theorem IsLittleOAlmostAll.of_atTop {f g : ℕ → ℝ} (h : f =o[atTop] g) : IsLittleOAlmostAll f g :=
  h.mono densityOneFilter_le_atTop

/-- Positive witness: `1 = o(n)` for almost all `n`. -/
theorem isLittleOAlmostAll_one_natCast :
    IsLittleOAlmostAll (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) :=
  IsLittleOAlmostAll.of_atTop <| Asymptotics.isLittleO_of_tendsto'
    (by filter_upwards [eventually_gt_atTop 0] with n hn h0
        exact absurd h0 (Nat.cast_ne_zero.mpr hn.ne'))
    (by simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma hasAsymptoticDensity_posNat : HasAsymptoticDensity {n : ℕ | 1 ≤ n} 1 := by
  rw [hasAsymptoticDensity_one_iff_compl_zero, show ({n : ℕ | 1 ≤ n} : Set ℕ)ᶜ = {0} by ext n; simp]
  exact hasAsymptoticDensity_singleton 0

/-- Negative witness: `n` is not `o(n)` for almost all `n`. -/
theorem not_isLittleOAlmostAll_natCast_self :
    ¬ IsLittleOAlmostAll (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := fun h ↦ by
  have h0 : HasAsymptoticDensity {n : ℕ | 1 ≤ n} 0 :=
    PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ by
      have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      change (1 / 2 : ℝ) * |(n : ℝ)| < |(n : ℝ)|; rw [abs_of_pos hp]; linarith)
      ((isLittleOAlmostAll_iff_zero.mp h) (1 / 2) (by norm_num))
  have := h0.unique hasAsymptoticDensity_posNat; norm_num at this

/-- Hardy--Ramanujan normal order: `f ~ g` along `Nat.densityOneFilter`. -/
def HasNormalOrder (f g : ℕ → ℝ) : Prop := Asymptotics.IsEquivalent densityOneFilter f g

lemma hasNormalOrder_def (f g : ℕ → ℝ) : HasNormalOrder f g = (f ~[densityOneFilter] g) := rfl

@[simp, grind =] lemma hasNormalOrder_iff_isEquivalent {f g : ℕ → ℝ} :
    HasNormalOrder f g ↔ f ~[densityOneFilter] g := Iff.rfl

/-- `HasNormalOrder f g` is equivalent to `IsLittleOAlmostAll (f - g) g`. -/
theorem hasNormalOrder_iff_isLittleOAlmostAll {f g : ℕ → ℝ} :
    HasNormalOrder f g ↔ IsLittleOAlmostAll (fun n ↦ f n - g n) g := Iff.rfl

/-- Density-one characterization of `Nat.HasNormalOrder`. -/
theorem hasNormalOrder_iff {f g : ℕ → ℝ} : HasNormalOrder f g ↔
    ∀ ε > 0, HasAsymptoticDensity {n : ℕ | |f n - g n| ≤ ε * |g n|} 1 := isLittleOAlmostAll_iff

/-- Density-zero exceptional-set characterization of `Nat.HasNormalOrder`. -/
theorem hasNormalOrder_iff_zero {f g : ℕ → ℝ} : HasNormalOrder f g ↔
    ∀ ε > 0, HasAsymptoticDensity {n : ℕ | ε * |g n| < |f n - g n|} 0 := isLittleOAlmostAll_iff_zero

/-- Reflexivity of `Nat.HasNormalOrder`. -/
theorem HasNormalOrder.refl (f : ℕ → ℝ) : HasNormalOrder f f := Asymptotics.IsEquivalent.refl

/-- Symmetry of `Nat.HasNormalOrder`. -/
theorem HasNormalOrder.symm {f g : ℕ → ℝ} (h : HasNormalOrder f g) : HasNormalOrder g f :=
  Asymptotics.IsEquivalent.symm h

/-- Transitivity of `Nat.HasNormalOrder`. -/
theorem HasNormalOrder.trans {f g h : ℕ → ℝ} (hfg : HasNormalOrder f g) (hgh : HasNormalOrder g h) :
    HasNormalOrder f h := Asymptotics.IsEquivalent.trans hfg hgh

/-- Pointwise equivalence `f ~[atTop] g` implies `Nat.HasNormalOrder f g`. -/
theorem HasNormalOrder.of_isEquivalent_atTop {f g : ℕ → ℝ} (h : f ~[atTop] g) :
    HasNormalOrder f g := h.mono densityOneFilter_le_atTop

/-- Perturbing a normal order by an `IsLittleOAlmostAll` error preserves `Nat.HasNormalOrder`. -/
theorem HasNormalOrder.add_isLittleO {f g e : ℕ → ℝ} (hf : HasNormalOrder f g)
    (he : IsLittleOAlmostAll e g) : HasNormalOrder (fun n ↦ f n + e n) g := by
  change ((fun n ↦ f n + e n) - g) =o[densityOneFilter] g
  rw [show (fun n ↦ f n + e n) - g = (f - g) + e by ext n; simp [add_sub_right_comm]]
  exact hf.add he

/-- Congruence of `Nat.HasNormalOrder` modulo an `IsLittleOAlmostAll` difference. -/
theorem HasNormalOrder.congr_of_isLittleO {f f' g : ℕ → ℝ} (hf : HasNormalOrder f g)
    (hdiff : IsLittleOAlmostAll (fun n ↦ f' n - f n) g) : HasNormalOrder f' g := by
  rw [show f' = fun n ↦ f n + (f' n - f n) by ext n; ring]; exact hf.add_isLittleO hdiff

/-- Congruence of `Nat.HasNormalOrder` under eventual equality along `densityOneFilter`. -/
theorem HasNormalOrder.congr_eventually {f f' g : ℕ → ℝ} (h : f =ᶠ[densityOneFilter] f')
    (hf : HasNormalOrder f g) : HasNormalOrder f' g := Asymptotics.IsEquivalent.congr_left hf h

/-- Scaling both sides of `Nat.HasNormalOrder` by a real constant. -/
theorem HasNormalOrder.const_mul (c : ℝ) {f g : ℕ → ℝ} (h : HasNormalOrder f g) :
    HasNormalOrder (fun n ↦ c * f n) (fun n ↦ c * g n) :=
  Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl h

/-- Difference of two functions with the same normal order `g` is `o(g)` almost everywhere. -/
theorem HasNormalOrder.sub_isLittleOAlmostAll {f₁ f₂ g : ℕ → ℝ} (h₁ : HasNormalOrder f₁ g)
    (h₂ : HasNormalOrder f₂ g) : IsLittleOAlmostAll (fun n ↦ f₁ n - f₂ n) g := by
  rw [isLittleOAlmostAll_iff_isLittleO,
    show (fun n ↦ f₁ n - f₂ n) = (f₁ - g) - (f₂ - g) by ext n; simp]; exact h₁.sub h₂

/-- Criterion for `Nat.HasNormalOrder` from vanishing exceptional-set proportions on `Icc 1 N`. -/
theorem HasNormalOrder.of_tendsto_exceptional_div_zero {f g : ℕ → ℝ} (h : ∀ ε > 0, Tendsto
    (fun N : ℕ ↦ (((Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0)) : HasNormalOrder f g := by
  rw [hasNormalOrder_iff_zero]; intro ε hε
  rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  exact (h ε hε).congr fun N ↦ by congr 2; rw [Dynamics.prefixCardIcc_eq_card_filter]; rfl

private lemma card_split_le (S : Finset ℕ) (M : ℕ) :
    (S.card : ℝ) ≤ (M : ℝ) + ((S.filter (M ≤ ·)).card : ℝ) := by
  have hle := (card_le_card (show S ⊆ range M ∪ S.filter (M ≤ ·) from fun n hn ↦
    if hlt : n < M then mem_union_left _ (mem_range.mpr hlt)
    else mem_union_right _ (mem_filter.mpr ⟨hn, Nat.le_of_not_lt hlt⟩))).trans (card_union_le _ _)
  rw [card_range] at hle; exact_mod_cast hle

/-- Markov-type $L^1$ transfer to `Nat.HasNormalOrder`. -/
theorem hasNormalOrder_of_tendsto_avg_relErr {f g : ℕ → ℝ} (hg_nz : ∀ᶠ n in atTop, g n ≠ 0)
    (hsum : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Icc 1 N, |f n - g n| / |g n|) / (N : ℝ)) atTop (𝓝 0)) : HasNormalOrder f g := by
  classical
  rcases eventually_atTop.mp hg_nz with ⟨N₀, hN₀⟩
  refine HasNormalOrder.of_tendsto_exceptional_div_zero fun ε hε ↦ squeeze_zero
    (g := fun N : ℕ ↦ (N₀ : ℝ) / N + (1 / ε) * ((∑ n ∈ Icc 1 N, |f n - g n| / |g n|) / N))
    (fun _ ↦ by positivity) (fun N ↦ ?_) (by simpa only [mul_zero, add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (N₀ : ℝ)).add (hsum.const_mul (1 / ε)))
  set S := (Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|)
  have h2 : ε * ((S.filter (N₀ ≤ ·)).card : ℝ) ≤ ∑ n ∈ Icc 1 N, |f n - g n| / |g n| :=
    ((show _ = ∑ _n ∈ S.filter (N₀ ≤ ·), ε by rw [sum_const, nsmul_eq_mul, mul_comm]).trans_le
      <| sum_le_sum fun n hn ↦ (le_div_iff₀ (abs_pos.mpr (hN₀ n (mem_filter.mp hn).2))).mpr
        (mem_filter.mp (mem_filter.mp hn).1).2.le).trans <| sum_le_sum_of_subset_of_nonneg
      (fun _ hn ↦ (mem_filter.mp (mem_filter.mp hn).1).1) fun _ _ _ ↦ by positivity
  have h2' : ((S.filter (N₀ ≤ ·)).card : ℝ) ≤ (1 / ε) * ∑ n ∈ Icc 1 N, |f n - g n| / |g n| := by
    rw [one_div_mul_eq_div, le_div_iff₀' hε]; exact h2
  exact (div_le_div_of_nonneg_right (by linarith [card_split_le S N₀] : (S.card : ℝ) ≤
    (N₀ : ℝ) + (1 / ε) * ∑ n ∈ Icc 1 N, |f n - g n| / |g n|) (Nat.cast_nonneg N)).trans_eq
    (by rw [add_div, mul_div_assoc])

/-- Chebyshev $L^2$ transfer to `Nat.HasNormalOrder` for slowly varying scales `g`. -/
theorem hasNormalOrder_of_tendsto_sum_sq_div_sq {f g : ℕ → ℝ} (hg_nz : ∀ᶠ n in atTop, g n ≠ 0)
    (hg_scale : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      ∀ n ∈ Icc ⌈δ * (N : ℝ)⌉₊ N, c * |g N| ≤ |g n|)
    (hvar : Tendsto (fun N : ℕ ↦ (∑ n ∈ Icc 1 N, (f n - g n) ^ 2) / ((N : ℝ) * (g N) ^ 2))
      atTop (𝓝 0)) : HasNormalOrder f g := by
  classical
  refine HasNormalOrder.of_tendsto_exceptional_div_zero fun ε hε ↦
    Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  set δ : ℝ := min (η / 3) (1 / 2)
  obtain ⟨c, hc_pos, hc_ev⟩ :=
    hg_scale δ ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hεc_pos : 0 < (ε * c) ^ 2 := by positivity
  filter_upwards [hg_nz, hc_ev,
    (Metric.tendsto_nhds.mp hvar) ((η / 3) * (ε * c) ^ 2) (by positivity),
    (Metric.tendsto_nhds.mp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) (η / 3) (by positivity),
    eventually_gt_atTop 0] with N hgN hscale hv h1N hNpos
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let M : ℕ := ⌈δ * (N : ℝ)⌉₊; set S := (Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|)
  have hcheb : (ε * c) ^ 2 * (g N) ^ 2 * ((S.filter (M ≤ ·)).card : ℝ) ≤
      ∑ n ∈ Icc 1 N, (f n - g n) ^ 2 :=
    ((show _ = ∑ _n ∈ S.filter (M ≤ ·), (ε * c * |g N|) ^ 2 by
      rw [sum_const, nsmul_eq_mul, mul_comm]; congr 1; symm; rw [mul_pow, sq_abs]).trans_le <|
        sum_le_sum fun n hn ↦ by
          rcases mem_filter.mp hn with ⟨hnS, hnM⟩; rcases mem_filter.mp hnS with ⟨hnIcc, hlt⟩
          have hsc := hscale n (mem_Icc.mpr ⟨hnM, (mem_Icc.mp hnIcc).2⟩)
          simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
            (by nlinarith [mul_le_mul_of_nonneg_left hsc hε.le] : ε * c * |g N| ≤ |f n - g n|) 2)
      |>.trans <| sum_le_sum_of_subset_of_nonneg
        (fun _ hn ↦ (mem_filter.mp (mem_filter.mp hn).1).1) fun _ _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity))] at hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1N ⊢
  have htail : ((S.filter (M ≤ ·)).card : ℝ) / (N : ℝ) < η / 3 :=
    (show _ ≤ ((∑ n ∈ Icc 1 N, (f n - g n) ^ 2) / ((N : ℝ) * (g N) ^ 2)) / (ε * c) ^ 2 by
      rw [le_div_iff₀ hεc_pos, div_mul_eq_mul_div,
        div_le_div_iff₀ hNR (mul_pos hNR (sq_pos_of_ne_zero hgN))]; nlinarith).trans_lt
      ((div_lt_div_of_pos_right hv hεc_pos).trans_eq (mul_div_cancel_right₀ _ hεc_pos.ne'))
  have hM : (M : ℝ) / (N : ℝ) ≤ δ + 1 / (N : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hNR.le).trans_eq
      (by field_simp [hNR.ne'])
  have hsp := (div_le_div_of_nonneg_right (card_split_le S M) hNR.le).trans_eq (add_div _ _ _)
  linarith [min_le_left (η / 3) (1 / 2), (by simpa [one_div] using h1N : 1 / (N : ℝ) < η / 3)]

/-- Concrete witness: the identity function `n ↦ (n : ℝ)` has normal order `n`. -/
theorem hasNormalOrder_natCast_self :
    HasNormalOrder (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := HasNormalOrder.refl _

/-- Concrete non-example: `n ↦ (n : ℝ)` does not have normal order `2 * n`. -/
theorem not_hasNormalOrder_natCast_two_mul :
    ¬ HasNormalOrder (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ 2 * (n : ℝ)) := fun h ↦
  not_isLittleOAlmostAll_natCast_self <| isLittleOAlmostAll_iff_isLittleO.mpr <| by
    have h1 : (fun n : ℕ ↦ -(n : ℝ)) =o[densityOneFilter] (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) := by
      have h' := isLittleOAlmostAll_iff_isLittleO.mp (hasNormalOrder_iff_isLittleOAlmostAll.mp h)
      rwa [show (fun n : ℕ ↦ (n : ℝ) - 2 * (n : ℝ)) = fun n : ℕ ↦ -(n : ℝ) by ext; ring] at h'
    exact h1.of_neg_left.of_const_mul_right
end NormalOrder

/-! ### Part 3: Turán--Kubilius inequalities for prime sets and general additive functions -/
/-- The finite set of prime powers `q = p ^ k` (`p` prime, `k ≥ 1`) with `q ≤ N`. -/
def primePowersLE (N : ℕ) : Finset ℕ := (Icc 2 N).filter IsPrimePow

lemma primePowersLE_def (N : ℕ) : primePowersLE N = (Icc 2 N).filter IsPrimePow := rfl

@[simp, grind =] lemma mem_primePowersLE {N q : ℕ} :
    q ∈ primePowersLE N ↔ q ≤ N ∧ IsPrimePow q := by
  simp only [primePowersLE_def, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨_, hqN⟩, hpp⟩ ↦ ⟨hqN, hpp⟩, fun ⟨hqN, hpp⟩ ↦ ⟨⟨hpp.two_le, hqN⟩, hpp⟩⟩

private lemma primePowersLE_eq_empty {N : ℕ} (hN : N < 2) : primePowersLE N = ∅ := by
  ext q; simp only [mem_primePowersLE, notMem_empty, iff_false, not_and]
  exact fun _ hpp ↦ absurd hpp.two_le (by omega)

@[simp, grind =] lemma primePowersLE_zero : primePowersLE 0 = ∅ := primePowersLE_eq_empty (by omega)

@[simp, grind =] lemma primePowersLE_one : primePowersLE 1 = ∅ := primePowersLE_eq_empty (by omega)

/-- Every prime up to `N` belongs to `Nat.primePowersLE N`. -/
theorem primesLE_subset_primePowersLE (N : ℕ) : Nat.primesLE N ⊆ primePowersLE N := fun _ hp ↦
  let h := mem_primesLE.mp hp; mem_primePowersLE.mpr ⟨h.1, h.2.isPrimePow⟩

/-- Non-vacuity witness: `4 = 2 ^ 2` lies in `Nat.primePowersLE 4`. -/
theorem four_mem_primePowersLE_four : 4 ∈ primePowersLE 4 := mem_primePowersLE.mpr
  ⟨le_rfl, (isPrimePow_nat_iff 4).mpr ⟨2, 2, prime_two, by decide, by norm_num⟩⟩

/-- Separation witness: `6 = 2 * 3` is not in `Nat.primePowersLE 6`. -/
theorem six_notMem_primePowersLE_six : 6 ∉ primePowersLE 6 := fun h ↦ by
  rcases (isPrimePow_nat_iff 6).mp (mem_primePowersLE.mp h).2 with ⟨p, _, hp, _, heq⟩
  have := (hp.dvd_iff_eq prime_two.ne_one).mp (prime_two.dvd_of_dvd_pow (heq ▸ (by decide : 2 ∣ 6)))
  have := (hp.dvd_iff_eq prime_three.ne_one).mp
    (prime_three.dvd_of_dvd_pow (heq ▸ (by decide : 3 ∣ 6)))
  omega
end Nat

namespace ArithmeticFunction
/-- Prime-only Turán--Kubilius expectation `∑_{p ≤ ⌊x⌋₊} f(p) / p`. -/
noncomputable def primeExpectation {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜)
    (x : ℝ) : 𝕜 := ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : 𝕜)

lemma primeExpectation_def {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) (x : ℝ) :
    primeExpectation f x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : 𝕜) := rfl

/-- Standard Turán--Kubilius expectation `A_f(x) = ∑_{p^k ≤ ⌊x⌋₊} f(p^k) / p^k`. -/
noncomputable def primePowerExpectation {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜)
    (x : ℝ) : 𝕜 := ∑ q ∈ Nat.primePowersLE ⌊x⌋₊, f q / (q : 𝕜)

lemma primePowerExpectation_def {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) (x : ℝ) :
    primePowerExpectation f x = ∑ q ∈ Nat.primePowersLE ⌊x⌋₊, f q / (q : 𝕜) := rfl

/-- Turán--Kubilius variance `B_f(x) = ∑_{p^k ≤ ⌊x⌋₊} ‖f(p^k)‖^2 / p^k`. -/
noncomputable def primePowerVariance {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜)
    (x : ℝ) : ℝ := ∑ q ∈ Nat.primePowersLE ⌊x⌋₊, ‖f q‖ ^ 2 / (q : ℝ)

lemma primePowerVariance_def {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) (x : ℝ) :
    primePowerVariance f x = ∑ q ∈ Nat.primePowersLE ⌊x⌋₊, ‖f q‖ ^ 2 / (q : ℝ) := rfl

@[simp, grind =] lemma primeExpectation_zero {𝕜 : Type*} [RCLike 𝕜] (x : ℝ) :
    primeExpectation (0 : ArithmeticFunction 𝕜) x = 0 := by simp [primeExpectation_def]

@[simp, grind =] lemma primePowerExpectation_zero {𝕜 : Type*} [RCLike 𝕜] (x : ℝ) :
    primePowerExpectation (0 : ArithmeticFunction 𝕜) x = 0 := by simp [primePowerExpectation_def]

@[simp, grind =] lemma primePowerVariance_zero {𝕜 : Type*} [RCLike 𝕜] (x : ℝ) :
    primePowerVariance (0 : ArithmeticFunction 𝕜) x = 0 := by simp [primePowerVariance_def]

lemma primePowerVariance_nonneg {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) (x : ℝ) :
    0 ≤ primePowerVariance f x := sum_nonneg fun _ _ ↦ by positivity

private lemma primePowersLE_two_eq : Nat.primePowersLE ⌊(2 : ℝ)⌋₊ = {2} := by
  rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; ext q; simp only [Nat.mem_primePowersLE, mem_singleton]
  exact ⟨fun ⟨_, hpp⟩ ↦ by have := hpp.two_le; omega,
    fun hq ↦ by subst hq; exact ⟨le_rfl, Nat.prime_two.isPrimePow⟩⟩

/-- Evaluation witness: `primeExpectation ω 2 = 1 / 2`. -/
theorem primeExpectation_cardDistinctFactors_two :
    primeExpectation (cardDistinctFactors : ArithmeticFunction ℝ) 2 = 1 / 2 := by
  rw [primeExpectation_def, show Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} by
    rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; ext p; simp only [Nat.mem_primesLE, mem_singleton]
    exact ⟨fun ⟨_, hp⟩ ↦ by have := hp.two_le; omega,
      fun hp ↦ by subst hp; exact ⟨le_rfl, Nat.prime_two⟩⟩,
    sum_singleton]
  simp [cardDistinctFactors_eq_card_primeFactors, Nat.prime_two.primeFactors]

/-- Evaluation witness: `primePowerExpectation ω 2 = 1 / 2`. -/
theorem primePowerExpectation_cardDistinctFactors_two :
    primePowerExpectation (cardDistinctFactors : ArithmeticFunction ℝ) 2 = 1 / 2 := by
  rw [primePowerExpectation_def, primePowersLE_two_eq, sum_singleton]
  simp [cardDistinctFactors_eq_card_primeFactors, Nat.prime_two.primeFactors]

/-- Evaluation witness: `primePowerVariance ω 2 = 1 / 2`. -/
theorem primePowerVariance_cardDistinctFactors_two :
    primePowerVariance (cardDistinctFactors : ArithmeticFunction ℝ) 2 = 1 / 2 := by
  rw [primePowerVariance_def, primePowersLE_two_eq, sum_singleton]
  simp [cardDistinctFactors_eq_card_primeFactors, Nat.prime_two.primeFactors]

private lemma primesLE_eq_empty_of_lt_two {N : ℕ} (hN : N < 2) : Nat.primesLE N = ∅ := by
  ext p; simp only [Nat.mem_primesLE, notMem_empty, iff_false, not_and]
  exact fun _ hp ↦ absurd hp.two_le (by omega)

private lemma sum_primesLE_inv_mul_sub_one_le_one (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ let h := Nat.mem_primesLE.mp hp
    mem_Icc.mpr ⟨h.2.two_le, h.1⟩) fun m hm _ ↦ div_nonneg zero_le_one (by
      have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
      nlinarith)).trans ?_
  rcases lt_or_ge M 2 with hM | hM
  · rw [Icc_eq_empty (by omega), sum_empty]; exact zero_le_one
  · have htele : ∑ m ∈ Icc 2 M, 1 / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
      induction M, hM using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [sum_Icc_succ_top (by omega), ih]; push_cast
        field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

private lemma sum_primes_gt_sqrt_inv_le (N : ℕ) :
    ∑ p ∈ (Nat.primesLE N).filter (Nat.sqrt N < ·), (1 / (p : ℝ)) ≤ 8 := by
  rcases lt_or_ge N 2 with hN | hN
  · rw [primesLE_eq_empty_of_lt_two hN]; simp
  · have hlogN : 0.69 < Real.log (N : ℝ) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (by exact_mod_cast hN : (2 : ℝ) ≤ N)]
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hdiv4 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) < 0.69) hlogN.le
    refine ((sum_le_sum fun p hp ↦ ?_).trans_eq (mul_sum _ _ _).symm).trans <|
      (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)).trans
        (Nat.sum_primesLE_log_div_le (by omega))) (by positivity)).trans <|
      (show (2 / Real.log (N : ℝ)) * (Real.log (N : ℝ) + 2) = 2 + 4 / Real.log (N : ℝ) by
        field_simp [hlogN_pos.ne']; ring).trans_le (by linarith)
    have hgt := (mem_filter.mp hp).2
    have hlog_lt : Real.log (N : ℝ) < 2 * Real.log (p : ℝ) := by
      simpa [Real.log_pow] using Real.log_lt_log (by exact_mod_cast (by omega : 0 < N))
        (show (N : ℝ) < (p : ℝ) ^ 2 by
          rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul hgt hgt))
    exact (one_mul _).symm.trans_le ((mul_le_mul_of_nonneg_right
      (by rw [div_mul_eq_mul_div, one_le_div hlogN_pos]; linarith :
        1 ≤ (2 / Real.log (N : ℝ)) * Real.log (p : ℝ)) (by positivity)).trans_eq (by ring))

private lemma sum_norm_sq_add_sub_le {𝕜 : Type*} [RCLike 𝕜] (a b c : 𝕜) :
    ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri := norm_add_le (a + b) (-c); rw [← sub_eq_add_neg, norm_neg] at htri
  have := pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_add_le a b] : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma card_filter_dvd_Icc_le (N d : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  refine (card_le_card (show (Icc 1 N).filter (d ∣ ·) ⊆ (Icc 1 (N / d)).image (d * ·) from ?_))
    |>.trans (card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
  rintro k hk; rcases mem_filter.mp hk with ⟨hkI, j, rfl⟩; rcases mem_Icc.mp hkI with ⟨h1, hN⟩
  exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨by rcases eq_or_ne j 0 with rfl | _ <;> [simp at h1; omega],
    (Nat.le_div_iff_mul_le hd).mpr (mul_comm d j ▸ hN)⟩, rfl⟩

private lemma cauchy_inv_sq_bound (S : Finset ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hB : ∑ q ∈ S, 1 / (q : ℝ) ≤ B) :
    (∑ q ∈ S, a q / (q : ℝ)) ^ 2 ≤ (∑ q ∈ S, (a q) ^ 2 / (q : ℝ)) * B := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun q ↦ a q / Real.sqrt q) (fun q ↦ 1 / Real.sqrt q)
  simp_rw [div_mul_div_comm, mul_one, ← sq, div_pow, one_pow] at h
  simp_rw [show ∀ q : ℕ, Real.sqrt (q : ℝ) ^ 2 = q from fun q ↦
    Real.sq_sqrt (Nat.cast_nonneg q)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hB (sum_nonneg fun _ _ ↦ by positivity))

private lemma norm_sum_div_sq_le {𝕜 : Type*} [RCLike 𝕜] (S : Finset ℕ) (f : ℕ → 𝕜) (B : ℝ)
    (hB : ∑ q ∈ S, 1 / (q : ℝ) ≤ B) :
    ‖∑ q ∈ S, f q / (q : 𝕜)‖ ^ 2 ≤ B * ∑ q ∈ S, ‖f q‖ ^ 2 / (q : ℝ) :=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
    (sum_congr rfl fun _ _ ↦ by rw [norm_div, RCLike.norm_natCast])) 2).trans
    ((cauchy_inv_sq_bound S (fun q ↦ ‖f q‖) B hB).trans_eq (mul_comm _ _))

private lemma sum_coprime_subset_sq_le (N : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (S : ℕ → Finset ℕ) (hsub : ∀ n ∈ Icc 1 N, S n ⊆ Q)
    (hdvd : ∀ n ∈ Icc 1 N, ∀ q ∈ S n, q ∣ n)
    (hcop : ∀ n ∈ Icc 1 N, ∀ q₁ ∈ S n, ∀ q₂ ∈ S n, q₁ ≠ q₂ → q₁.Coprime q₂) :
    ∑ n ∈ Icc 1 N, (∑ q ∈ S n, w q) ^ 2 ≤
      (N : ℝ) * (∑ q ∈ Q, (w q) ^ 2 / (q : ℝ)) + (N : ℝ) * (∑ q ∈ Q, w q / (q : ℝ)) ^ 2 := by
  have hcl {d : ℕ} (hd : 0 < d) : (((Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
    (Nat.cast_le.mpr (card_filter_dvd_Icc_le N d hd)).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast Nat.div_mul_le_self N d))
  have hpt (n : ℕ) (hn : n ∈ Icc 1 N) : (∑ q ∈ S n, w q) ^ 2 ≤
      (∑ q ∈ Q with q ∣ n, (w q) ^ 2) + ∑ q₁ ∈ Q, ∑ q₂ ∈ Q with q₁ * q₂ ∣ n, w q₁ * w q₂ := by
    rw [sq, sum_mul_sum, show ∑ q₁ ∈ S n, ∑ q₂ ∈ S n, w q₁ * w q₂ =
      ∑ q₁ ∈ S n, (w q₁ ^ 2 + ∑ q₂ ∈ (S n).erase q₁, w q₁ * w q₂) from
      sum_congr rfl fun q₁ hq₁ ↦ by
        rw [sq]; exact (add_sum_erase (S n) (fun q₂ ↦ w q₁ * w q₂) hq₁).symm, sum_add_distrib]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun q hq ↦
      mem_filter.mpr ⟨hsub n hn hq, hdvd n hn q hq⟩) fun _ _ _ ↦ sq_nonneg _) <|
      (sum_le_sum fun q₁ hq₁ ↦ sum_le_sum_of_subset_of_nonneg (fun q₂ hq₂ ↦
        let ⟨hne, h2⟩ := mem_erase.mp hq₂
        mem_filter.mpr ⟨hsub n hn h2, (hcop n hn q₁ hq₁ q₂ h2 hne.symm).mul_dvd_of_dvd_of_dvd
          (hdvd n hn q₁ hq₁) (hdvd n hn q₂ h2)⟩) fun _ _ _ ↦ mul_nonneg (hw _) (hw _)).trans <|
      sum_le_sum_of_subset_of_nonneg (hsub n hn) fun _ _ _ ↦ sum_nonneg fun _ _ ↦
        mul_nonneg (hw _) (hw _)
  refine (sum_le_sum hpt).trans <| by
    rw [sum_add_distrib]; refine add_le_add ?_ ?_
    · simp_rw [sum_filter]; rw [sum_comm, mul_sum]; refine sum_le_sum fun q hq ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hcl (hQ q hq)) (sq_nonneg _)).trans_eq (by ring)
    · simp_rw [sum_filter]; rw [sum_comm]; simp_rw [sum_comm (s := Icc 1 N) (t := Q)]
      refine (sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ ?_).trans_eq
        (by rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hcl (Nat.mul_pos (hQ q₁ hq₁) (hQ q₂ hq₂)))
        (mul_nonneg (hw _) (hw _))).trans_eq (by push_cast; ring)

private noncomputable def rcToComplex {𝕜 : Type*} [RCLike 𝕜] : 𝕜 →+ ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring

private lemma norm_rcToComplex {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) : ‖rcToComplex x‖ = ‖x‖ := by
  have h1 : ‖rcToComplex x‖ ^ 2 = (RCLike.re x) ^ 2 + (RCLike.im x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [rcToComplex, sq]
  have h2 : ‖x‖ ^ 2 = (RCLike.re x) ^ 2 + (RCLike.im x) ^ 2 := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]; ring
  nlinarith [norm_nonneg (rcToComplex x), norm_nonneg x]

private lemma rcToComplex_div_natCast {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) (p : ℕ) :
    rcToComplex (x / (p : 𝕜)) = rcToComplex x / (p : ℂ) :=
  if hp : p = 0 then by simp [hp] else by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hp)]
    have hm := map_nsmul rcToComplex p (x / (p : 𝕜))
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp)] at hm
    rw [mul_comm, hm]

/-- **Turán--Kubilius for Finite Prime Sets (`[RCLike 𝕜]`)**: for `P ⊆ Nat.primesLE N` and `c`,
`∑_{n=1}^N ‖(∑_{p ∈ P, p ∣ n} c p) - ∑_{p ∈ P} c p / p‖^2 ≤ 51 * N * ∑_{p ∈ P} ‖c p‖^2 / p`. -/
theorem sum_norm_primeSum_sub_sq_le {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N) (c : ℕ → 𝕜) :
    ∑ n ∈ Icc 1 N, ‖(∑ p ∈ P with p ∣ n, c p) - ∑ p ∈ P, c p / (p : 𝕜)‖ ^ 2 ≤
      51 * (N : ℝ) * ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) := by
  let Ps := P.filter (· ≤ Nat.sqrt N); let Pl := P.filter (fun p ↦ ¬ p ≤ Nat.sqrt N)
  have hdisj : Disjoint Ps Pl := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : Ps ∪ Pl = P := filter_union_filter_not_eq _ P
  let As : ℕ → 𝕜 := fun n ↦ ∑ p ∈ Ps with p ∣ n, c p; let μs : 𝕜 := ∑ p ∈ Ps, c p / (p : 𝕜)
  let Al : ℕ → 𝕜 := fun n ↦ ∑ p ∈ Pl with p ∣ n, c p; let μl : 𝕜 := ∑ p ∈ Pl, c p / (p : 𝕜)
  let Vs : ℝ := ∑ p ∈ Ps, ‖c p‖ ^ 2 / (p : ℝ); let Vl : ℝ := ∑ p ∈ Pl, ‖c p‖ ^ 2 / (p : ℝ)
  have hsmall : ∑ n ∈ Icc 1 N, ‖As n - μs‖ ^ 2 ≤ 3 * (N : ℝ) * Vs := by
    let cC : ℕ → ℂ := fun p ↦ rcToComplex (c p)
    have htk' : ∑ n ∈ Icc 1 N, ‖As n - μs‖ ^ 2 ≤ (N : ℝ) * Vs + 2 * (∑ p ∈ Ps, ‖c p‖) ^ 2 := by
      rw [show ∑ n ∈ Icc 1 N, ‖As n - μs‖ ^ 2 = ∑ n ∈ Icc 1 N,
        ‖Nat.progressionAdditiveSum Ps 1 0 cC n - Nat.progressionPrimeMean Ps cC‖ ^ 2 from
        sum_congr rfl fun n _ ↦ by
          rw [← norm_rcToComplex (As n - μs), map_sub, Nat.progressionAdditiveSum_def,
            Nat.progressionPrimeMean_def]; simp only [one_mul, add_zero]; congr 2; congr 1
          · dsimp [As, cC]; rw [map_sum]
          · dsimp [μs, cC]; rw [map_sum]; exact sum_congr rfl fun _ _ ↦ rcToComplex_div_natCast _ _]
      simpa only [cC, norm_rcToComplex] using Nat.sum_norm_progressionAdditiveSum_sub_sq_le N 1 0 Ps
        (fun p hp ↦ let h := (hP p (mem_of_mem_filter p hp)).1; ⟨h, h.not_dvd_one⟩) cC
    have hcs := sum_mul_sq_le_sq_mul_sq Ps (fun q ↦ Real.sqrt q) (fun q ↦ ‖c q‖ / Real.sqrt q)
    rw [show ∑ q ∈ Ps, Real.sqrt q * (‖c q‖ / Real.sqrt q) = ∑ q ∈ Ps, ‖c q‖ from
          sum_congr rfl fun q hq ↦ mul_div_cancel₀ _
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hP q (mem_of_mem_filter q hq)).1.pos)).ne',
        show ∑ q ∈ Ps, (‖c q‖ / Real.sqrt q) ^ 2 = Vs from
          sum_congr rfl fun q _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]] at hcs
    have hcs2 : ∑ q ∈ Ps, Real.sqrt q ^ 2 ≤ (N : ℝ) := by
      have hsub : Ps ⊆ Icc 1 (Nat.sqrt N) := fun q hq ↦
        mem_Icc.mpr ⟨(hP q (mem_of_mem_filter q hq)).1.one_le, (mem_filter.mp hq).2⟩
      refine ((sum_congr rfl fun q _ ↦ Real.sq_sqrt (Nat.cast_nonneg q)).trans_le <|
        (sum_le_sum (g := fun _ ↦ (Nat.sqrt N : ℝ)) fun q hq ↦
          by exact_mod_cast (mem_filter.mp hq).2).trans_eq
          (by rw [sum_const, nsmul_eq_mul])).trans ?_
      exact_mod_cast (Nat.mul_le_mul_right _ ((card_le_card hsub).trans_eq
        (by rw [Nat.card_Icc, Nat.add_sub_cancel]))).trans (Nat.sqrt_le N)
    linarith [hcs.trans (mul_le_mul_of_nonneg_right hcs2 (sum_nonneg fun _ _ ↦ by positivity))]
  have hinv : ∑ p ∈ Pl, 1 / (p : ℝ) ≤ 8 := (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hpP, hp_gt⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hP p hpP).2, (hP p hpP).1⟩, lt_of_not_ge hp_gt⟩)
    fun _ _ _ ↦ by positivity).trans (sum_primes_gt_sqrt_inv_le N)
  have hcs_l := cauchy_inv_sq_bound Pl (fun p ↦ ‖c p‖) 8 hinv
  have hlarge_sum : ∑ n ∈ Icc 1 N, ‖Al n‖ ^ 2 ≤ 9 * (N : ℝ) * Vl :=
    (sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      ((sum_coprime_subset_sq_le N Pl (fun p hp ↦ (hP p (mem_of_mem_filter p hp)).1.pos)
        (fun p ↦ ‖c p‖) (fun _ ↦ norm_nonneg _) (fun n ↦ Pl.filter (· ∣ n))
        (fun _ _ ↦ filter_subset _ _) (fun _ _ _ h ↦ (mem_filter.mp h).2)
        (fun _ _ p₁ hp₁ p₂ hp₂ hne ↦ (Nat.coprime_primes
          (hP p₁ (mem_of_mem_filter p₁ (mem_filter.mp hp₁).1)).1
          (hP p₂ (mem_of_mem_filter p₂ (mem_filter.mp hp₂).1)).1).mpr hne)).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) N]))
  have hlarge_mean : ‖μl‖ ^ 2 ≤ 8 * Vl := norm_sum_div_sq_le Pl c 8 hinv
  calc _ ≤ ∑ n ∈ Icc 1 N, 3 * (‖As n - μs‖ ^ 2 + ‖Al n‖ ^ 2 + ‖μl‖ ^ 2) := sum_le_sum fun n _ ↦ by
          rw [show (∑ p ∈ P with p ∣ n, c p) - ∑ p ∈ P, c p / (p : 𝕜) = (As n - μs) + Al n - μl by
            rw [← hunion, filter_union,
              sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
              sum_union hdisj]; dsimp [As, Al, μs, μl]; ring]
          exact sum_norm_sq_add_sub_le _ _ _
    _ = 3 * (∑ n ∈ Icc 1 N, ‖As n - μs‖ ^ 2 + ∑ n ∈ Icc 1 N, ‖Al n‖ ^ 2 + (N : ℝ) * ‖μl‖ ^ 2) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ 3 * (3 * (N : ℝ) * Vs + 9 * (N : ℝ) * Vl + (N : ℝ) * (8 * Vl)) := by gcongr
    _ ≤ 51 * (N : ℝ) * (Vs + Vl) := by
        have hVs : 0 ≤ Vs := sum_nonneg fun _ _ ↦ by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ = 51 * (N : ℝ) * ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) := by
        dsimp [Vs, Vl]; rw [← sum_union hdisj, hunion]

/-- Real-valued Turán--Kubilius inequality for finite prime sets `P ⊆ Nat.primesLE N`. -/
theorem sum_sq_primeSum_sub_le (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N) (c : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ((∑ p ∈ P with p ∣ n, c p) - ∑ p ∈ P, c p / (p : ℝ)) ^ 2 ≤
      51 * (N : ℝ) * ∑ p ∈ P, (c p) ^ 2 / (p : ℝ) := by
  simpa only [Real.norm_eq_abs, sq_abs] using sum_norm_primeSum_sub_sq_le N P hP c

/-- Turán--Kubilius variance inequality specialized to `cardDistinctFactorsIn S`. -/
theorem sum_sq_cardDistinctFactorsIn_sub_le (S : Set ℕ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ((cardDistinctFactorsIn S n : ℝ) -
        ∑ p ∈ Nat.primesLE N, S.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) ^ 2 ≤
      51 * (N : ℝ) * ∑ p ∈ Nat.primesLE N, S.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p := by
  classical
  let P := (Nat.primesLE N).filter (· ∈ S)
  have h := sum_sq_primeSum_sub_le N P
    (fun _ hp ↦ let h := Nat.mem_primesLE.mp (mem_of_mem_filter _ hp); ⟨h.2, h.1⟩) (fun _ ↦ 1)
  simp only [one_pow] at h
  rw [show ∑ p ∈ P, (1 : ℝ) / (p : ℝ) = ∑ p ∈ Nat.primesLE N,
    S.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p by
      rw [sum_filter]; exact sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ S <;> simp [hp]] at h
  refine le_of_eq_of_le (sum_congr rfl fun n hn ↦ ?_) h
  congr 2; rw [cardDistinctFactorsIn_eq_card_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1; congr 1; ext p; simp only [P, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
  rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
  exact ⟨fun ⟨⟨hpp, hpdvd, _⟩, hpS⟩ ↦ ⟨⟨⟨(Nat.le_of_dvd hn1 hpdvd).trans hnN, hpp⟩, hpS⟩, hpdvd⟩,
    fun ⟨⟨⟨_, hpp⟩, hpS⟩, hpdvd⟩ ↦ ⟨⟨hpp, hpdvd, by omega⟩, hpS⟩⟩

private lemma geom_inv_pow_sum_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    (∑ k ∈ Icc 2 K, (1 / (p : ℝ) ^ k)) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp_rw [← one_div_pow, pow_add, ← mul_sum]
  rw [geom_sum_eq (by rw [one_div, inv_ne_one]; exact hp1.ne'),
    show ((1 / (p : ℝ)) ^ (Order.succ K - 2) - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ (Order.succ K - 2)) / (1 - 1 / (p : ℝ)) by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self 1 (by positivity))
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1.le))) (sq_nonneg _)).trans_eq ?_
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

private lemma sum_higher_primePowers_weighted_le (M : ℕ) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ q ∈ (Nat.primePowersLE M).filter (fun q ↦ ¬ q.Prime), g q.minFac / (q : ℝ) ≤
      ∑ p ∈ Nat.primesLE M, g p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  let S := (Nat.primePowersLE M).filter (fun q ↦ ¬ q.Prime)
  let T := (Nat.primesLE M).sigma fun p ↦ Icc 2 (Nat.log p M)
  let emb : ℕ → Σ _ : ℕ, ℕ := fun q ↦ ⟨q.minFac, q.factorization q.minFac⟩
  have hmaps : ∀ q ∈ S, emb q ∈ T := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqM, hnotp⟩; rcases Nat.mem_primePowersLE.mp hqM with ⟨hle, hpp⟩
    have hp := Nat.minFac_prime hpp.ne_one; have heq := hpp.minFac_pow_factorization_eq
    have hkne := Nat.factorization_minFac_ne_zero hpp.one_lt
    have hk2 : 2 ≤ q.factorization q.minFac := by
      by_contra hlt; rw [show q.factorization q.minFac = 1 by omega, pow_one] at heq
      exact hnotp (heq ▸ hp)
    exact mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hpp.pos).trans hle, hp⟩,
      mem_Icc.mpr ⟨hk2, Nat.le_log_of_pow_le hp.one_lt (heq.le.trans hle)⟩⟩
  have hinj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, emb q₁ = emb q₂ → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have h1 : q₁.minFac = q₂.minFac := congrArg Sigma.fst heq
    have h2 : q₁.factorization q₁.minFac = q₂.factorization q₂.minFac :=
      eq_of_heq (by simpa [emb] using congrArg Sigma.snd heq)
    rw [← (Nat.mem_primePowersLE.mp (mem_filter.mp hq₁).1).2.minFac_pow_factorization_eq,
      ← (Nat.mem_primePowersLE.mp (mem_filter.mp hq₂).1).2.minFac_pow_factorization_eq, h2, h1]
  have himg : ∑ q ∈ S, g q.minFac / (q : ℝ) ≤ ∑ x ∈ T, g x.1 / (x.1 : ℝ) ^ x.2 :=
    ((sum_congr rfl fun q hq ↦ by
      dsimp [emb]; rw [← Nat.cast_pow,
        (Nat.mem_primePowersLE.mp (mem_filter.mp hq).1).2.minFac_pow_factorization_eq]).trans
      (sum_image (f := fun x : Σ _ : ℕ, ℕ ↦ g x.1 / (x.1 : ℝ) ^ x.2) hinj).symm).trans_le <|
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun x _ _ ↦
        div_nonneg (hg x.1) (by positivity)
  exact (by simpa [T, sum_sigma'] using himg : _ ≤
    ∑ p ∈ Nat.primesLE M, ∑ k ∈ Icc 2 (Nat.log p M), g p / (p : ℝ) ^ k).trans <|
    (sum_le_sum fun p hp ↦ (show _ = g p * ∑ k ∈ Icc 2 (Nat.log p M), 1 / (p : ℝ) ^ k by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring).trans_le <|
      mul_le_mul_of_nonneg_left
        (geom_inv_pow_sum_le (Nat.mem_primesLE.mp hp).2 (Nat.log p M)) (hg p)).trans_eq
      (sum_congr rfl fun _ _ ↦ by ring)

private lemma sum_higher_primePowers_inv_le (M : ℕ) :
    ∑ q ∈ (Nat.primePowersLE M).filter (fun q ↦ ¬ q.Prime), (1 / (q : ℝ)) ≤ 1 :=
  (sum_higher_primePowers_weighted_le M (fun _ ↦ 1) (fun _ ↦ zero_le_one)).trans
    (sum_primesLE_inv_mul_sub_one_le_one M)

/-- **General Turán--Kubilius Inequality (`[RCLike 𝕜]`)**: for additive `f : ArithmeticFunction 𝕜`
and any `N : ℕ`,
`∑_{n=1}^N ‖f n - primePowerExpectation f N‖^2 ≤ 118 * N * primePowerVariance f N`. -/
theorem IsAdditive.sum_norm_sub_primePowerExpectation_sq_le {𝕜 : Type*} [RCLike 𝕜]
    {f : ArithmeticFunction 𝕜} (hf : f.IsAdditive) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖f n - primePowerExpectation f (N : ℝ)‖ ^ 2 ≤
      118 * (N : ℝ) * primePowerVariance f (N : ℝ) := by
  let P := Nat.primesLE N; let Q₂ := (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime)
  have hdisj : Disjoint P Q₂ := disjoint_left.mpr fun _ hp hq ↦
    (mem_filter.mp hq).2 (Nat.mem_primesLE.mp hp).2
  have hunion : P ∪ Q₂ = Nat.primePowersLE N := by
    ext q; simp only [P, Q₂, mem_union, mem_filter, Nat.mem_primesLE, Nat.mem_primePowersLE]
    exact ⟨fun h ↦ h.elim (fun ⟨hle, hp⟩ ↦ ⟨hle, hp.isPrimePow⟩) (fun h ↦ h.1),
      fun ⟨hle, hpp⟩ ↦ if hp : q.Prime then Or.inl ⟨hle, hp⟩ else Or.inr ⟨⟨hle, hpp⟩, hp⟩⟩
  let B₁ : ℝ := ∑ p ∈ P, ‖f p‖ ^ 2 / (p : ℝ); let B₂ : ℝ := ∑ q ∈ Q₂, ‖f q‖ ^ 2 / (q : ℝ)
  let μ₁ : 𝕜 := ∑ p ∈ P, f p / (p : 𝕜); let μ₂ : 𝕜 := ∑ q ∈ Q₂, f q / (q : 𝕜)
  have hB : primePowerVariance f (N : ℝ) = B₁ + B₂ := by
    rw [primePowerVariance_def, Nat.floor_natCast, ← hunion, sum_union hdisj]
  have hμ : primePowerExpectation f (N : ℝ) = μ₁ + μ₂ := by
    rw [primePowerExpectation_def, Nat.floor_natCast, ← hunion, sum_union hdisj]
  let a : ℕ → 𝕜 := fun n ↦ (∑ p ∈ P with p ∣ n, f p) - μ₁
  let e : ℕ → 𝕜 := fun n ↦
    ∑ p ∈ n.primeFactors with 2 ≤ n.factorization p, (f (p ^ n.factorization p) - f p)
  have hdecomp (n : ℕ) (hn : n ∈ Icc 1 N) :
      f n - primePowerExpectation f (N : ℝ) = a n + (e n - μ₂) := by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩; have hne : n ≠ 0 := by omega
    have hpf : P.filter (· ∣ n) = n.primeFactors := by
      ext p; simp only [P, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      exact ⟨fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨hp, hdvd, hne⟩,
        fun ⟨hp, hdvd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd hn1 hdvd).trans hnN, hp⟩, hdvd⟩⟩
    have hdiff : f n - ∑ p ∈ P with p ∣ n, f p = e n := by
      rw [hf.apply_eq_sum_primeFactors_pow n, hpf, ← sum_sub_distrib,
        ← sum_filter_add_sum_filter_not n.primeFactors (fun p ↦ 2 ≤ n.factorization p)]
      have h0 : ∑ p ∈ n.primeFactors with ¬ 2 ≤ n.factorization p,
          (f (p ^ n.factorization p) - f p) = 0 := sum_eq_zero fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpf, hlt⟩
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpf))
        rw [show n.factorization p = 1 by omega, pow_one, sub_self]
      rw [h0, add_zero]
    rw [hμ]; dsimp [a]; rw [← hdiff]; ring
  have ha : ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤ 51 * (N : ℝ) * B₁ :=
    sum_norm_primeSum_sub_sq_le N P (fun _ hp ↦ let h := Nat.mem_primesLE.mp hp; ⟨h.2, h.1⟩) f
  have he : ∑ n ∈ Icc 1 N, ‖e n‖ ^ 2 ≤ 4 * (N : ℝ) * (B₁ + B₂) := by
    let w : ℕ → ℝ := fun q ↦ ‖f q - f q.minFac‖
    let Sn : ℕ → Finset ℕ := fun n ↦
      (n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p)).image (fun p ↦ p ^ n.factorization p)
    have hnorm (n : ℕ) : ‖e n‖ ^ 2 ≤ (∑ q ∈ Sn n, w q) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
      rw [sum_image (f := w) fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 := Nat.prime_of_mem_primeFactors (mem_filter.mp hp₁).1
        have h2 := Nat.prime_of_mem_primeFactors (mem_filter.mp hp₂).1
        have := (mem_filter.mp hp₁).2
        exact ((h2.dvd_iff_eq h1.ne_one).mp
          (h1.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (by omega)))).symm]
      exact sum_congr rfl fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpf, he2⟩
        dsimp [w]; rw [(Nat.prime_of_mem_primeFactors hpf).pow_minFac (by omega)]
    have hw_var : ∑ q ∈ Q₂, (w q) ^ 2 / (q : ℝ) ≤ 2 * (B₁ + B₂) := by
      have hmin : ∑ q ∈ Q₂, ‖f q.minFac‖ ^ 2 / (q : ℝ) ≤ B₁ :=
        (sum_higher_primePowers_weighted_le N (fun p ↦ ‖f p‖ ^ 2) (fun _ ↦ sq_nonneg _)).trans
          (sum_le_sum fun p hp ↦ by
            have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by nlinarith))
      have hsum_le : ∑ q ∈ Q₂, (w q) ^ 2 / (q : ℝ) ≤
          ∑ q ∈ Q₂, (2 * (‖f q‖ ^ 2 / (q : ℝ)) + 2 * (‖f q.minFac‖ ^ 2 / (q : ℝ))) :=
        sum_le_sum fun q _ ↦ (div_le_div_of_nonneg_right (show (w q) ^ 2 ≤
          2 * ‖f q‖ ^ 2 + 2 * ‖f q.minFac‖ ^ 2 by
            have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f q) (f q.minFac)) 2
            nlinarith [sq_nonneg (‖f q‖ - ‖f q.minFac‖)]) (Nat.cast_nonneg q)).trans_eq (by ring)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum_le; linarith
    have hmain := sum_coprime_subset_sq_le N Q₂
      (fun _ hq ↦ (Nat.mem_primePowersLE.mp (mem_filter.mp hq).1).2.pos) w (fun _ ↦ norm_nonneg _)
      Sn (fun n hn _ hq ↦ by
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩; rcases mem_filter.mp hp with ⟨hpf, he2⟩
        have hpr := Nat.prime_of_mem_primeFactors hpf
        refine mem_filter.mpr ⟨Nat.mem_primePowersLE.mpr
          ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.ordProj_dvd n p)).trans (mem_Icc.mp hn).2,
            hpr.isPrimePow.pow (by omega)⟩, fun hprime ↦
          (hprime.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega))).elim hpr.ne_one fun hs ↦ ?_⟩
        have := Nat.pow_lt_pow_right hpr.one_lt (by omega : 1 < n.factorization p)
        rw [pow_one] at this; omega)
      (fun _ _ _ hq ↦ by rcases mem_image.mp hq with ⟨p, _, rfl⟩; exact Nat.ordProj_dvd _ p)
      (fun _ _ _ hq₁ _ hq₂ hne ↦ by
        rcases mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩; rcases mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp₁).1)
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hp₂).1)).mpr
          fun h ↦ by subst h; exact hne rfl).pow _ _)
    have hcs := cauchy_inv_sq_bound Q₂ w 1 (sum_higher_primePowers_inv_le N)
    exact (sum_le_sum fun n _ ↦ hnorm n).trans
      (hmain.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N]))
  have hμ2 : ‖μ₂‖ ^ 2 ≤ B₂ := by
    simpa [one_mul] using norm_sum_div_sq_le Q₂ f 1 (sum_higher_primePowers_inv_le N)
  calc _ ≤ ∑ n ∈ Icc 1 N, (2 * ‖a n‖ ^ 2 + 4 * ‖e n‖ ^ 2 + 4 * ‖μ₂‖ ^ 2) := sum_le_sum fun n hn ↦ by
          rw [hdecomp n hn]
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a n) (e n - μ₂)) 2
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (e n) μ₂) 2
          nlinarith [sq_nonneg (‖a n‖ - ‖e n - μ₂‖), sq_nonneg (‖e n‖ - ‖μ₂‖)]
    _ = 2 * (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2) + 4 * (∑ n ∈ Icc 1 N, ‖e n‖ ^ 2) +
          4 * ((N : ℝ) * ‖μ₂‖ ^ 2) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
    _ ≤ 2 * (51 * (N : ℝ) * B₁) + 4 * (4 * (N : ℝ) * (B₁ + B₂)) + 4 * ((N : ℝ) * B₂) := by gcongr
    _ ≤ 118 * (N : ℝ) * (B₁ + B₂) := by
        have hB2 : 0 ≤ B₂ := sum_nonneg fun _ _ ↦ by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ = 118 * (N : ℝ) * primePowerVariance f (N : ℝ) := by rw [hB]

/-- Unconditional Turán--Kubilius inequality for additive arithmetic functions over `[RCLike 𝕜]`,
centered at the prime-only expectation `primeExpectation f N = ∑_{p ≤ N} f(p) / p`. -/
theorem IsAdditive.sum_norm_sub_primeExpectation_sq_le {𝕜 : Type*} [RCLike 𝕜]
    {f : ArithmeticFunction 𝕜} (hf : f.IsAdditive) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖f n - primeExpectation f (N : ℝ)‖ ^ 2 ≤
      238 * (N : ℝ) * primePowerVariance f (N : ℝ) := by
  let P := Nat.primesLE N
  let Q₂ := (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime)
  have hdisj : Disjoint P Q₂ := disjoint_left.mpr fun _ hp hq ↦
    (mem_filter.mp hq).2 (Nat.mem_primesLE.mp hp).2
  have hunion : P ∪ Q₂ = Nat.primePowersLE N := by
    ext q; simp only [P, Q₂, mem_union, mem_filter, Nat.mem_primesLE, Nat.mem_primePowersLE]
    exact ⟨fun h ↦ h.elim (fun ⟨hle, hp⟩ ↦ ⟨hle, hp.isPrimePow⟩) (fun h ↦ h.1),
      fun ⟨hle, hpp⟩ ↦ if hp : q.Prime then Or.inl ⟨hle, hp⟩ else Or.inr ⟨⟨hle, hpp⟩, hp⟩⟩
  let μ₂ : 𝕜 := ∑ q ∈ Q₂, f q / (q : 𝕜)
  have hμ : primePowerExpectation f (N : ℝ) = primeExpectation f (N : ℝ) + μ₂ := by
    rw [primePowerExpectation_def, primeExpectation_def, Nat.floor_natCast, ← hunion,
      sum_union hdisj]
  have hμ2 : ‖μ₂‖ ^ 2 ≤ primePowerVariance f (N : ℝ) :=
    (by simpa [one_mul] using norm_sum_div_sq_le Q₂ f 1 (sum_higher_primePowers_inv_le N) :
      ‖μ₂‖ ^ 2 ≤ ∑ q ∈ Q₂, ‖f q‖ ^ 2 / (q : ℝ)).trans <| by
      rw [primePowerVariance_def, Nat.floor_natCast]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
  have htk := hf.sum_norm_sub_primePowerExpectation_sq_le N
  calc _ ≤ ∑ n ∈ Icc 1 N, (2 * ‖f n - primePowerExpectation f (N : ℝ)‖ ^ 2 + 2 * ‖μ₂‖ ^ 2) :=
        sum_le_sum fun n _ ↦ by
          rw [show f n - primeExpectation f (N : ℝ) =
              (f n - primePowerExpectation f (N : ℝ)) + μ₂ by rw [hμ]; ring]
          have := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (f n - primePowerExpectation f (N : ℝ)) μ₂) 2
          nlinarith [sq_nonneg (‖f n - primePowerExpectation f (N : ℝ)‖ - ‖μ₂‖)]
    _ = 2 * (∑ n ∈ Icc 1 N, ‖f n - primePowerExpectation f (N : ℝ)‖ ^ 2) +
          2 * ((N : ℝ) * ‖μ₂‖ ^ 2) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
    _ ≤ 2 * (118 * (N : ℝ) * primePowerVariance f (N : ℝ)) +
          2 * ((N : ℝ) * primePowerVariance f (N : ℝ)) := by gcongr
    _ = 238 * (N : ℝ) * primePowerVariance f (N : ℝ) := by ring

/-! ### Part 4: Mertens--Chebyshev prime-sum and tail bounds -/
/-- Mertens' first estimate extended to all `1 ≤ x`: `|(∑_{p ≤ ⌊x⌋₊} log p / p) - log x| ≤ 7`. -/
theorem abs_sum_primesLE_log_div_sub_log_le_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 7 :=
  if hx2 : 2 ≤ x then EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx2 else by
    rw [show ⌊x⌋₊ = 1 from (Nat.floor_eq_iff (by linarith)).mpr
        ⟨by push_cast; linarith, by push_cast; linarith⟩,
      primesLE_eq_empty_of_lt_two (by omega), sum_empty, zero_sub,
      abs_neg, abs_of_nonneg (Real.log_nonneg hx)]
    linarith [Real.log_lt_log (by linarith) (lt_of_not_ge hx2), Real.log_two_lt_d9]

/-- Elementary upper bound `∑_{p ≤ ⌊x⌋₊} (log p)^2 / p ≤ (log x) * (log x + 2)` (`1 ≤ x`). -/
theorem sum_primesLE_log_sq_div_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ Real.log x * (Real.log x + 2) := by
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  refine ((sum_le_sum fun p hp ↦ ?_).trans_eq (mul_sum _ _ _).symm).trans <|
    mul_le_mul_of_nonneg_left ((Nat.sum_primesLE_log_div_le hfl1).trans <| by
      linarith [Real.log_le_log (by exact_mod_cast hfl1) (Nat.floor_le (by linarith))])
      (Real.log_nonneg hx)
  rcases Nat.mem_primesLE.mp hp with ⟨hpfl, hpp⟩
  exact (show (Real.log (p : ℝ)) ^ 2 / p = Real.log p * (Real.log p / p) by ring) ▸
    mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hpp.pos)
      ((Nat.cast_le.mpr hpfl).trans (Nat.floor_le (by linarith))))
      (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))

/-- Convenience corollary for `exp 1 < x`: `∑_{p ≤ ⌊x⌋₊} (log p)^2 / p ≤ 3 * (log x)^2`. -/
theorem sum_primesLE_log_sq_div_le_three_mul_sq {x : ℝ} (hx : Real.exp 1 < x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 3 * (Real.log x) ^ 2 := by
  have hlog : 1 < Real.log x := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
  exact (sum_primesLE_log_sq_div_le (by linarith [Real.one_lt_exp_iff.mpr one_pos])).trans
    (by nlinarith)

/-- Summability of `∑'_{p > z} (log p) / p^2` for every real cutoff `z`. -/
theorem summable_prime_gt_log_div_sq (z : ℝ) : Summable (fun p : ℕ ↦
    if p.Prime ∧ z < (p : ℝ) then Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity) fun p ↦ ?_
  split_ifs with hp
  · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.1.pos
    have hsq := Real.sqrt_pos.mpr hp0; have h1 := Real.log_le_sub_one_of_pos (half_pos hsq)
    rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hp0.le] at h1
    refine (div_le_div_of_nonneg_right (by linarith [Real.log_two_lt_d9] :
      Real.log (p : ℝ) ≤ Real.sqrt p) (sq_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      ← Real.rpow_sub hp0, show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hp0.le, inv_eq_one_div]
  · positivity

/-- **Dyadic Chebyshev tail bound**: `∑'_{p > z} (log p) / p^2 ≤ 4 * log 4 / z` (`z > 0`). -/
theorem tsum_prime_gt_log_div_sq_le {z : ℝ} (hz : 0 < z) :
    (∑' p : ℕ, if p.Prime ∧ z < (p : ℝ) then Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0) ≤
      4 * Real.log 4 / z := by
  refine (summable_prime_gt_log_div_sq z).tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (((s.sup id : ℕ) : ℝ) / z)
  have hsup : ((s.sup id : ℕ) : ℝ) ≤ (2 : ℝ) ^ K * z := by
    have h1 := (div_lt_iff₀ hz).mp hK
    have h2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    nlinarith
  let shell : ℕ → Finset ℕ := fun k ↦
    s.filter fun p : ℕ ↦ p.Prime ∧ (2 : ℝ) ^ k * z < (p : ℝ) ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * z
  have hdisj : Set.PairwiseDisjoint (↑(range K) : Set ℕ) shell := fun i _ j _ hij ↦
    disjoint_left.mpr fun p hpi hpj ↦ by
      have hstep {a b : ℕ} (hab : a < b) (ha : p ∈ shell a) (hb : p ∈ shell b) : False := by
        have : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := by
          exact_mod_cast Nat.pow_le_pow_right two_pos hab
        nlinarith [(mem_filter.mp ha).2.2.2, (mem_filter.mp hb).2.2.1]
      exact (lt_or_gt_of_ne hij).elim (fun h ↦ hstep h hpi hpj) (fun h ↦ hstep h hpj hpi)
  have hcover : s.filter (fun p : ℕ ↦ p.Prime ∧ z < (p : ℝ)) ⊆ (range K).biUnion shell := by
    intro p hp; rcases mem_filter.mp hp with ⟨hps, hpp, hzp⟩
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ K * z := (Nat.cast_le.mpr (le_sup (f := id) hps)).trans hsup
    have hK0 : 0 < K := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp_le; linarith
    have hfind : ∃ m : ℕ, m < K ∧ (p : ℝ) ≤ (2 : ℝ) ^ (m + 1) * z :=
      ⟨K - 1, by omega, by rwa [show K - 1 + 1 = K by omega]⟩
    classical
    have hk := Nat.find_spec hfind
    refine mem_biUnion.mpr ⟨Nat.find hfind, mem_range.mpr hk.1, mem_filter.mpr ⟨hps, hpp, ?_, hk.2⟩⟩
    rcases hfeq : Nat.find hfind with _ | k'
    · simpa using hzp
    · exact not_le.mp fun hle ↦
        Nat.find_min hfind (by omega : k' < Nat.find hfind) ⟨by omega, hle⟩
  have hshell (k : ℕ) : ∑ p ∈ shell k, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
      (2 * Real.log 4 / z) * (1 / 2 : ℝ) ^ k :=
    calc _ ≤ (∑ p ∈ shell k, Real.log (p : ℝ)) / ((2 : ℝ) ^ k * z) ^ 2 := by
          rw [sum_div]; exact sum_le_sum fun p hp ↦ by have := (mem_filter.mp hp).2.2.1; gcongr
      _ ≤ (Real.log 4 * ((2 : ℝ) ^ (k + 1) * z)) / ((2 : ℝ) ^ k * z) ^ 2 :=
          div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
            rcases mem_filter.mp hp with ⟨_, hpp, _, hhi⟩
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p, Nat.le_floor hhi⟩, hpp⟩)
            fun p _ _ ↦ Real.log_natCast_nonneg p).trans
            (Chebyshev.theta_eq_sum_Icc _ ▸ Chebyshev.theta_le_log4_mul_x (by positivity)))
            (sq_nonneg _)
      _ = (2 * Real.log 4 / z) * (1 / 2 : ℝ) ^ k := by
          rw [pow_succ, one_div, inv_pow]; field_simp [hz.ne', show (2 : ℝ) ^ k ≠ 0 by positivity]
  have hgeom : ∑ k ∈ range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
      show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K by ring]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]
  exact ((sum_filter _ _).symm.trans_le <| (sum_le_sum_of_subset_of_nonneg hcover fun p _ _ ↦
      div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _)).trans <|
    (sum_biUnion hdisj).trans_le <| (sum_le_sum fun k _ ↦ hshell k).trans_eq (mul_sum _ _ _).symm
      |>.trans <| mul_le_mul_of_nonneg_left hgeom
        (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))) hz.le)).trans_eq
    (by ring)

/-- **Sharp lower bound** refuting `O(1 / z^2)`: `1 / (exp 10 * z) ≤ ∑'_{p > z} (log p) / p^2`. -/
theorem one_div_exp_ten_mul_le_tsum_prime_gt_log_div_sq {z : ℝ} (hz : 1 ≤ z) :
    1 / (Real.exp 10 * z) ≤
      ∑' p : ℕ, if p.Prime ∧ z < (p : ℝ) then Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0 := by
  let w : ℝ := Real.exp 10 * z
  have he10 : (2 : ℝ) ≤ Real.exp 10 := by
    linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)]
  have hw_ge2 : 2 ≤ w := by dsimp [w]; nlinarith
  have hsub : Nat.primesLE ⌊z⌋₊ ⊆ Nat.primesLE ⌊w⌋₊ := fun _ hp ↦ let h := Nat.mem_primesLE.mp hp
    Nat.mem_primesLE.mpr ⟨h.1.trans (Nat.floor_mono (by dsimp [w]; nlinarith)), h.2⟩
  let S := Nat.primesLE ⌊w⌋₊ \ Nat.primesLE ⌊z⌋₊
  have hm_w := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hw_ge2)).1
  have hfl1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz
  have hsum_ge : 1 ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
    rw [sum_sdiff_eq_sub hsub]
    have : Real.log w = 10 + Real.log z := by
      dsimp [w]; rw [Real.log_mul (Real.exp_ne_zero 10) (by linarith), Real.log_exp]
    linarith [Nat.sum_primesLE_log_div_le hfl1,
      Real.log_le_log (by exact_mod_cast hfl1) (Nat.floor_le (by linarith))]
  have hS_sq : (1 / w) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
    have hpw := (mem_sdiff.mp hp).1
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hpw).2.pos
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp0
      ((Nat.cast_le.mpr (Nat.mem_primesLE.mp hpw).1).trans (Nat.floor_le (by linarith))))
      (div_nonneg (Real.log_natCast_nonneg p) hp0.le)).trans_eq (by ring)
  have hS_eq : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 =
      ∑ p ∈ S, if p.Prime ∧ z < (p : ℝ) then Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0 :=
    sum_congr rfl fun p hp ↦ by
      rcases mem_sdiff.mp hp with ⟨hpw, hpz⟩; have hpp := (Nat.mem_primesLE.mp hpw).2
      have hgt : ⌊z⌋₊ < p := not_le.mp fun hle ↦ hpz (Nat.mem_primesLE.mpr ⟨hle, hpp⟩)
      simp [hpp, (Nat.lt_floor_add_one z).trans_le
        (by exact_mod_cast Nat.succ_le_of_lt hgt : ((⌊z⌋₊ : ℝ) + 1) ≤ p)]
  exact ((show 1 / (Real.exp 10 * z) = (1 / w) * 1 by dsimp [w]; ring).trans_le <|
    (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans hS_sq).trans <|
    hS_eq ▸ (summable_prime_gt_log_div_sq z).sum_le_tsum S fun _ _ ↦ by split_ifs <;> positivity

/-- Sharpness of the $O(1 / z)$ prime-tail bound: no `C > 0` satisfies
`∑'_{p > z} (log p) / p^2 ≤ C / z^2` for all `z > exp 1`. -/
theorem not_exists_tsum_prime_gt_log_div_sq_le_div_sq :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, Real.exp 1 < z →
      (∑' p : ℕ, if p.Prime ∧ z < (p : ℝ) then Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0) ≤
        C / z ^ 2 := by
  rintro ⟨C, hC, hbound⟩; let z : ℝ := max (Real.exp 1 + 1) (C * Real.exp 10 + 1)
  have hze : Real.exp 1 < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hz1 : 1 ≤ z := by linarith [Real.one_lt_exp_iff.mpr one_pos]
  have hle := (one_div_exp_ten_mul_le_tsum_prime_gt_log_div_sq hz1).trans (hbound z hze)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hle
  nlinarith [lt_of_lt_of_le (by linarith : C * Real.exp 10 < C * Real.exp 10 + 1)
    (le_max_right (Real.exp 1 + 1) (C * Real.exp 10 + 1))]
end ArithmeticFunction

namespace Nat
/-- Logarithmic Euler-product formula: `log (n / φ(n)) = ∑_{p ∣ n} log (p / (p - 1))`. -/
theorem log_div_totient_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Real.log ((n : ℝ) / (n.totient : ℝ)) =
      ∑ p ∈ n.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [Nat.div_totient_eq_prod_primeFactors hn, Real.log_prod]; intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
  exact (_root_.div_pos (by linarith : (0 : ℝ) < p) (by linarith : (0 : ℝ) < (p : ℝ) - 1)).ne'

/-- Nonnegativity of `log (n / φ(n))` for every `n : ℕ`. -/
theorem log_div_totient_nonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) / (n.totient : ℝ)) :=
  if hn : n = 0 then by simp [hn]
  else Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (totient_pos.mpr (pos_of_ne_zero hn)))).mpr
    (by exact_mod_cast totient_le n))

/-- Elementary upper bound `log (n / φ(n)) ≤ ∑_{p ∣ n} (p - 1)⁻¹` for `n ≠ 0`. -/
theorem log_div_totient_le_sum_inv_sub_one {n : ℕ} (hn : n ≠ 0) :
    Real.log ((n : ℝ) / (n.totient : ℝ)) ≤ ∑ p ∈ n.primeFactors, ((p : ℝ) - 1)⁻¹ := by
  rw [log_div_totient_eq_sum_primeFactors hn]; refine sum_le_sum fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact (Real.log_le_sub_one_of_pos (_root_.div_pos (by linarith : (0 : ℝ) < p) hp1)).trans_eq
    (by field_simp [hp1.ne']; ring)

private lemma log_div_totient_large_tail {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ ⌊Real.log (n : ℝ)⌋₊), ((p : ℝ) - 1)⁻¹ ≤ 4 := by
  set B := n.primeFactors.filter (fun p ↦ ¬ p ≤ ⌊Real.log (n : ℝ)⌋₊)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow : 2 ^ B.card ≤ n := ((prod_const 2).symm.trans_le <|
    (prod_le_prod fun _ hp ↦ (prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).trans <|
    (prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun _ hp _ ↦
      (prime_of_mem_primeFactors hp).one_le)).trans (le_of_dvd (by omega) (prod_primeFactors_dvd n))
  have hcard : (B.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast hpow : (2 : ℝ) ^ B.card ≤ n)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (((sum_le_sum fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hp_pf, hp_gt⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp_pf).two_le
    exact (show ((p : ℝ) - 1)⁻¹ ≤ 2 / (p : ℝ) by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith).trans
      (div_le_div_of_nonneg_left zero_le_two hlogn ((lt_floor_add_one _).trans_le
        (by exact_mod_cast succ_le_of_lt (lt_of_not_ge hp_gt))).le)).trans_eq
    (by rw [sum_const, nsmul_eq_mul])).trans <| mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by linarith)).mpr hcard) (by positivity)).trans <|
    (show (Real.log (n : ℝ) / Real.log 2) * (2 / Real.log (n : ℝ)) = 2 / Real.log 2 by
      field_simp [hlogn.ne']).trans_le (by rw [div_le_iff₀ (by linarith)]; linarith)

private lemma two_le_log_of_eight_le {n : ℕ} (hn : 8 ≤ n) : 2 ≤ Real.log (n : ℝ) := by
  have he2 : Real.exp 2 ≤ (8 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans (by exact_mod_cast hn))

/-- **Deterministic Landau-type totient log-ratio bound**: for every `n ≥ 8`,
`log (n / φ(n)) ≤ log (log (log n)) + 11`. -/
theorem log_div_totient_le_log_log_log {n : ℕ} (hn : 8 ≤ n) :
    Real.log ((n : ℝ) / (n.totient : ℝ)) ≤ Real.log (Real.log (Real.log (n : ℝ))) + 11 := by
  let M : ℕ := ⌊Real.log (n : ℝ)⌋₊; have hlog8 := two_le_log_of_eight_le hn
  have hM2 : 2 ≤ M := le_floor hlog8
  have hsmall : ∑ p ∈ n.primeFactors.filter (· ≤ M), ((p : ℝ) - 1)⁻¹ ≤
      Real.log (Real.log (Real.log (n : ℝ))) + 7 :=
    ((sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ mem_primesLE.mpr ⟨(mem_filter.mp hp).2,
        prime_of_mem_primeFactors (mem_filter.mp hp).1⟩) fun p hp _ ↦ by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
        exact inv_nonneg.mpr (by linarith)).trans_eq <| by
      rw [← sum_add_distrib]; refine sum_congr rfl fun p hp ↦ ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring).trans <|
      (_root_.add_le_add (sum_primesLE_inv_le hM2)
        (ArithmeticFunction.sum_primesLE_inv_mul_sub_one_le_one M)).trans (by
          linarith [Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < M)))
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (floor_le (by linarith)))])
  exact ((log_div_totient_le_sum_inv_sub_one (by omega)).trans_eq <| by
    rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1), filter_union_filter_not_eq]).trans
    ((_root_.add_le_add hsmall (log_div_totient_large_tail (by omega))).trans_eq (by ring))

/-- Deterministic totient log-ratio upper bound for `n ≥ 3`: `log (n / φ(n)) ≤ log (log n) + 11`. -/
theorem log_div_totient_le_log_log {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n : ℝ) / (n.totient : ℝ)) ≤ Real.log (Real.log (n : ℝ)) + 11 := by
  have hlog3 : 1 ≤ Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (by exact_mod_cast hn))
  by_cases hn8 : 8 ≤ n
  · linarith [Real.log_le_sub_one_of_pos (Real.log_pos (by linarith [two_le_log_of_eight_le hn8])),
      log_div_totient_le_log_log_log hn8]
  · have hφ : (1 : ℝ) ≤ (n.totient : ℝ) := by exact_mod_cast totient_pos.mpr (by omega)
    have hdiv : (n : ℝ) / (n.totient : ℝ) ≤ 7 :=
      (_root_.div_le_self (Nat.cast_nonneg n) hφ).trans (by exact_mod_cast (by omega : n ≤ 7))
    linarith [Real.log_le_sub_one_of_pos (_root_.div_pos (Nat.cast_pos.mpr (by omega : 0 < n))
      (by linarith : (0 : ℝ) < n.totient)), Real.log_nonneg hlog3]

/-- Exponentiated Landau-type totient ratio bound: `n / φ(n) ≤ exp 11 * log (log n)` (`n ≥ 8`). -/
theorem div_totient_le_const_mul_log_log {n : ℕ} (hn : 8 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) ≤ Real.exp 11 * Real.log (Real.log (n : ℝ)) := by
  have h := Real.exp_le_exp.mpr (log_div_totient_le_log_log_log hn)
  rwa [Real.exp_log (_root_.div_pos (by exact_mod_cast (by omega : 0 < n))
    (Nat.cast_pos.mpr (totient_pos.mpr (by omega)))), Real.exp_add,
    Real.exp_log (Real.log_pos (by linarith [two_le_log_of_eight_le hn])), mul_comm] at h
end Nat
