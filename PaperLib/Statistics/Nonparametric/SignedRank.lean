module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.IdentDistribIndep
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Tie-Averaged Sample Ranks, Wilcoxon Signed-Rank Statistics, and Finite-Sample Null Laws

This module develops tie-averaged (midrank) 1-based sample ranks `ProbabilityTheory.sampleRank`,
the Wilcoxon signed-rank statistic `ProbabilityTheory.wilcoxonSignedRank`, the one-sided positive
signed-rank sum `ProbabilityTheory.wilcoxonSignedRankPlus`, the univariate sign test statistic
`ProbabilityTheory.signTestPlus`, their canonical finite-sample null distributions
`ProbabilityTheory.wilcoxonNullLaw` and `ProbabilityTheory.wilcoxonPlusNullLaw`, and exact
finite-sample null distribution theorems under sign-flip invariance
(`ProbabilityTheory.IsSignFlipInvariant`).

All rank-sum identities (`ProbabilityTheory.sum_sampleRank_eq`), permutation invariances, and
reflection antisymmetry (`ProbabilityTheory.wilcoxonSignedRank_neg`) hold unconditionally for
arbitrary real tuples, including ties and zeros. Under sign-flip invariance,
`ProbabilityTheory.wilcoxonSignedRank` has reflection-symmetric law and exact mean zero even in the
presence of ties and zeros; when coordinates are almost surely nonzero with distinct magnitudes,
`ProbabilityTheory.wilcoxonSignedRank` and `ProbabilityTheory.wilcoxonSignedRankPlus` follow the
canonical Rademacher and Bernoulli rank-sum laws with exact mean $0$ (respectively $n(n+1)/4$) and
exact variance $n(n+1)(2n+1)/24$, while `ProbabilityTheory.signTestPlus` follows the symmetric
binomial law $\mathrm{Bin}(n, 1/2)$ under coordinate independence and marginal sign symmetry.

## Main declarations

- `ProbabilityTheory.sampleRank`, `ProbabilityTheory.sampleRank_def`,
  `ProbabilityTheory.sampleRank_const`, `ProbabilityTheory.sampleRank_comp_perm`,
  `ProbabilityTheory.one_le_sampleRank`, `ProbabilityTheory.sampleRank_le_card`,
  `ProbabilityTheory.sum_sampleRank_eq`, `ProbabilityTheory.sampleRank_strictMono_comp`,
  `ProbabilityTheory.sampleRank_lt_of_lt`, `ProbabilityTheory.sampleRank_eq_of_injective`,
  `ProbabilityTheory.sampleRank_eq_sort_symm_of_injective`,
  `ProbabilityTheory.measurable_sampleRank`: tie-averaged 1-based sample ranks, range bounds,
  tie-invariant rank-sum identity, order-embedding and sorting characterizations, and Borel
  measurability.
- `ProbabilityTheory.wilcoxonSignedRank`, `ProbabilityTheory.wilcoxonSignedRank_def`,
  `ProbabilityTheory.wilcoxonSignedRankPlus`, `ProbabilityTheory.wilcoxonSignedRankPlus_def`,
  `ProbabilityTheory.signTestPlus`, `ProbabilityTheory.signTestPlus_def`,
  `ProbabilityTheory.wilcoxonSignedRank_neg`, `ProbabilityTheory.wilcoxonSignedRank_comp_perm`,
  `ProbabilityTheory.wilcoxonSignedRankPlus_comp_perm`, `ProbabilityTheory.signTestPlus_comp_perm`,
  `ProbabilityTheory.wilcoxonSignedRank_add_quarter_eq_plus_add_zero_ranks`,
  `ProbabilityTheory.wilcoxonSignedRank_add_quarter_eq_plus`,
  `ProbabilityTheory.measurable_wilcoxonSignedRank`,
  `ProbabilityTheory.measurable_wilcoxonSignedRankPlus`,
  `ProbabilityTheory.measurable_signTestPlus`: Wilcoxon signed-rank statistics, univariate sign
  count, permutation invariance, zero-adjusted conversion identity, and Borel measurability.
- `ProbabilityTheory.wilcoxonNullLaw`, `ProbabilityTheory.wilcoxonNullLaw_def`,
  `ProbabilityTheory.wilcoxonPlusNullLaw`, `ProbabilityTheory.wilcoxonPlusNullLaw_def`,
  `ProbabilityTheory.wilcoxonNullLaw_map_neg`, `ProbabilityTheory.wilcoxonNullLaw_map_add_quarter`,
  `ProbabilityTheory.integral_id_wilcoxonNullLaw`,
  `ProbabilityTheory.integral_id_wilcoxonPlusNullLaw`,
  `ProbabilityTheory.variance_id_wilcoxonNullLaw`,
  `ProbabilityTheory.variance_id_wilcoxonPlusNullLaw`: canonical finite-sample Wilcoxon null
  measures, reflection symmetry, shift coupling, and exact first and second moments.
- `ProbabilityTheory.IsSignFlipInvariant`, `ProbabilityTheory.isSignFlipInvariant_def`,
  `ProbabilityTheory.isSignFlipInvariant_iff`, `ProbabilityTheory.isSignFlipInvariant_of_iIndepFun`,
  `ProbabilityTheory.wilcoxonSignedRank_neg_map_eq`,
  `ProbabilityTheory.integral_wilcoxonSignedRank_eq_zero`,
  `ProbabilityTheory.hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant`,
  `ProbabilityTheory.hasLaw_wilcoxonSignedRankPlus_of_isSignFlipInvariant`,
  `ProbabilityTheory.variance_wilcoxonSignedRank_of_isSignFlipInvariant`,
  `ProbabilityTheory.integral_wilcoxonSignedRankPlus_of_isSignFlipInvariant`,
  `ProbabilityTheory.variance_wilcoxonSignedRankPlus_of_isSignFlipInvariant`,
  `ProbabilityTheory.hasLaw_signTestPlus_binomial`: sign-flip invariance, unconditional null
  symmetry and centering, exact finite-sample Wilcoxon and binomial sign-test laws, and moment
  corollaries.
- `ProbabilityTheory.exists_fin_three_signedRank_distinct_witness`,
  `ProbabilityTheory.exists_fin_three_signedRank_zero_tie_witness`,
  `ProbabilityTheory.exists_fin_three_rademacher_signedRank_null_witness`: concrete `Fin 3`
  deterministic and stochastic witnesses for distinct magnitudes, ties with zeros, and exact null
  laws.

## References

* Mark J. Meyer, *Sign and signed rank tests for paired functions*, arXiv:2509.24170 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Tie-Averaged 1-Based Sample Ranks -/

section SampleRank

/-- The tie-averaged (midrank) 1-based sample rank of observation `i` in `x : Fin n → ℝ`:
the number of entries strictly below `x i` plus `(1 + #{j | x j = x i}) / 2`. When `x` is
injective, this equals `#{j | x j < x i} + 1`. -/
@[expose]
def sampleRank {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (#{j : Fin n | x j < x i} : ℝ) + (1 + (#{j : Fin n | x j = x i} : ℝ)) / 2

/-- Unfolding identity for `ProbabilityTheory.sampleRank`. -/
lemma sampleRank_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sampleRank x i =
      (#{j : Fin n | x j < x i} : ℝ) + (1 + (#{j : Fin n | x j = x i} : ℝ)) / 2 :=
  rfl

/-- Every entry of a constant sample has midrank `(n + 1) / 2`. -/
@[simp]
lemma sampleRank_const {n : ℕ} (c : ℝ) (i : Fin n) :
    sampleRank (fun _ : Fin n ↦ c) i = (n + 1 : ℝ) / 2 := by
  have hlt : (#{j : Fin n | (fun _ : Fin n ↦ c) j < c} : ℕ) = 0 := by simp
  have heq : (#{j : Fin n | (fun _ : Fin n ↦ c) j = c} : ℕ) = n := by simp
  rw [sampleRank_def, hlt, heq]
  push_cast
  ring

/-- `ProbabilityTheory.sampleRank` is equivariant under arbitrary coordinate permutations. -/
@[simp, grind =]
lemma sampleRank_comp_perm {n : ℕ} (x : Fin n → ℝ) (perm : Equiv.Perm (Fin n)) (i : Fin n) :
    sampleRank (x ∘ perm) i = sampleRank x (perm i) := by
  have hlt : (#{j : Fin n | (x ∘ perm) j < (x ∘ perm) i} : ℕ) = #{j : Fin n | x j < x (perm i)} :=
    Finset.card_equiv perm (by simp)
  have heq : (#{j : Fin n | (x ∘ perm) j = (x ∘ perm) i} : ℕ) = #{j : Fin n | x j = x (perm i)} :=
    Finset.card_equiv perm (by simp)
  rw [sampleRank_def, sampleRank_def, hlt, heq]

private lemma one_le_eq_card_real {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (1 : ℝ) ≤ (#{j : Fin n | x j = x i} : ℝ) := by
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j = x i) := by simp
  exact_mod_cast Finset.one_le_card.mpr ⟨i, hmem⟩

private lemma disjoint_filter_lt_eq {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Disjoint (Finset.univ.filter (fun j : Fin n ↦ x j < x i))
      (Finset.univ.filter (fun j : Fin n ↦ x j = x i)) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
  exact hj1.ne hj2

/-- Every tie-averaged 1-based sample rank is at least `1`. -/
theorem one_le_sampleRank {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    1 ≤ sampleRank x i := by
  have hcard := one_le_eq_card_real x i
  have hnonneg : (0 : ℝ) ≤ (#{j : Fin n | x j < x i} : ℝ) := Nat.cast_nonneg _
  rw [sampleRank_def]
  linarith

/-- Every tie-averaged 1-based sample rank is at most the sample size `n`. -/
theorem sampleRank_le_card {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sampleRank x i ≤ n := by
  have hcard_pos := one_le_eq_card_real x i
  have hsum_le : (#{j : Fin n | x j < x i} : ℕ) + #{j : Fin n | x j = x i} ≤ n := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter_lt_eq x i)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsum_real : (#{j : Fin n | x j < x i} : ℝ) + (#{j : Fin n | x j = x i} : ℝ) ≤ n := by
    exact_mod_cast hsum_le
  rw [sampleRank_def]
  linarith

/-- For every `x : Fin n → ℝ`, regardless of ties, the tie-averaged sample ranks sum to
`n * (n + 1) / 2`. -/
theorem sum_sampleRank_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, sampleRank x i = (n * (n + 1) : ℝ) / 2 := by
  let ltCount : ℕ := ∑ i : Fin n, #{j : Fin n | x j < x i}
  let eqCount : ℕ := ∑ i : Fin n, #{j : Fin n | x j = x i}
  have hswap : ltCount = ∑ i : Fin n, #{j : Fin n | x i < x j} := by
    dsimp [ltCount]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hpair : 2 * ltCount + eqCount = n * n := by
    have hsplit :
        2 * ltCount + eqCount =
          ∑ i : Fin n, ∑ j : Fin n,
            ((if x j < x i then (1 : ℕ) else 0) +
              (if x i < x j then 1 else 0) +
              (if x j = x i then 1 else 0)) := by
      have h1 :
          ltCount + ltCount =
            ∑ i : Fin n, ∑ j : Fin n,
              ((if x j < x i then (1 : ℕ) else 0) + (if x i < x j then 1 else 0)) := by
        nth_rw 2 [hswap]
        dsimp [ltCount]
        simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
      calc
        2 * ltCount + eqCount = (ltCount + ltCount) + eqCount := by ring
        _ = (∑ i : Fin n, ∑ j : Fin n,
              ((if x j < x i then (1 : ℕ) else 0) + (if x i < x j then 1 else 0))) +
              ∑ i : Fin n, ∑ j : Fin n, (if x j = x i then 1 else 0) := by
            rw [h1]
            simp_rw [eqCount, Finset.card_filter]
        _ = _ := by simp_rw [← Finset.sum_add_distrib]
    rw [hsplit]
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n,
          ((if x j < x i then (1 : ℕ) else 0) +
            (if x i < x j then 1 else 0) +
            (if x j = x i then 1 else 0))) =
        ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (x j) (x i) with h | h | h
      · simp [h, h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    rw [h1]
    simp
  have hpair_real : 2 * (ltCount : ℝ) + (eqCount : ℝ) = (n : ℝ) * n := by exact_mod_cast hpair
  have hsum :
      ∑ i : Fin n, sampleRank x i = (ltCount : ℝ) + ((n : ℝ) + (eqCount : ℝ)) / 2 := by
    simp_rw [sampleRank_def, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    simp [ltCount, eqCount]
  rw [hsum]
  linarith

/-- Composing a sample with a strictly monotone function preserves all tie-averaged sample
ranks. -/
theorem sampleRank_strictMono_comp {n : ℕ} {f : ℝ → ℝ} (hf : StrictMono f)
    (x : Fin n → ℝ) (i : Fin n) :
    sampleRank (f ∘ x) i = sampleRank x i := by
  have hlt : (#{j : Fin n | (f ∘ x) j < (f ∘ x) i} : ℕ) = #{j : Fin n | x j < x i} := by
    congr 1; ext j; simp [hf.lt_iff_lt]
  have heq : (#{j : Fin n | (f ∘ x) j = (f ∘ x) i} : ℕ) = #{j : Fin n | x j = x i} := by
    congr 1; ext j; simp [hf.injective.eq_iff]
  rw [sampleRank_def, sampleRank_def, hlt, heq]

/-- Strictly smaller sample entries have strictly smaller tie-averaged sample ranks. -/
theorem sampleRank_lt_of_lt {n : ℕ} {x : Fin n → ℝ} {i k : Fin n} (h : x i < x k) :
    sampleRank x i < sampleRank x k := by
  have hcard_i := one_le_eq_card_real x i
  have hcard_k := one_le_eq_card_real x k
  have hsub :
      (Finset.univ.filter (fun j : Fin n ↦ x j < x i)) ∪
        (Finset.univ.filter (fun j : Fin n ↦ x j = x i)) ⊆
        Finset.univ.filter (fun j : Fin n ↦ x j < x k) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with hj | hj
    · exact hj.trans h
    · exact hj.trans_lt h
  have hle :
      (#{j : Fin n | x j < x i} : ℕ) + #{j : Fin n | x j = x i} ≤ #{j : Fin n | x j < x k} := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter_lt_eq x i)]
    exact Finset.card_le_card hsub
  have hle_real :
      (#{j : Fin n | x j < x i} : ℝ) + (#{j : Fin n | x j = x i} : ℝ) ≤
        (#{j : Fin n | x j < x k} : ℝ) := by
    exact_mod_cast hle
  rw [sampleRank_def, sampleRank_def]
  linarith

/-- For an injective tuple `x : Fin n → ℝ`, `sampleRank x i` simplifies to
`#{j | x j < x i} + 1`. -/
theorem sampleRank_eq_of_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (i : Fin n) :
    sampleRank x i = (#{j : Fin n | x j < x i} : ℝ) + 1 := by
  have heq : Finset.univ.filter (fun j : Fin n ↦ x j = x i) = {i} := by
    ext j; simp [hx.eq_iff]
  rw [sampleRank_def, heq, Finset.card_singleton]
  norm_num

/-- For an injective tuple `x : Fin n → ℝ`, `sampleRank x i` equals the 1-based position
`((Tuple.sort x).symm i : ℝ) + 1` in the increasing rearrangement of `x`. -/
theorem sampleRank_eq_sort_symm_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) :
    sampleRank x i = ((Tuple.sort x).symm i : ℝ) + 1 := by
  rw [sampleRank_eq_of_injective hx i, Tuple.val_sort_symm_apply (fun _ h ↦ hx h)]

/-- For every coordinate `i : Fin n`, `x ↦ sampleRank x i` is Borel measurable on `Fin n → ℝ`. -/
theorem measurable_sampleRank {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ sampleRank x i) := by
  have hlt : Measurable (fun x : Fin n → ℝ ↦ (#{j : Fin n | x j < x i} : ℝ)) := by
    have hsum :
        (fun x : Fin n → ℝ ↦ (#{j : Fin n | x j < x i} : ℝ)) =
          fun x ↦ ∑ j : Fin n, if x j < x i then (1 : ℝ) else 0 := by
      ext x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum]
    exact Finset.measurable_sum _ fun j _ ↦
      Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
        measurable_const measurable_const
  have heq : Measurable (fun x : Fin n → ℝ ↦ (#{j : Fin n | x j = x i} : ℝ)) := by
    have hsum :
        (fun x : Fin n → ℝ ↦ (#{j : Fin n | x j = x i} : ℝ)) =
          fun x ↦ ∑ j : Fin n, if x j = x i then (1 : ℝ) else 0 := by
      ext x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum]
    exact Finset.measurable_sum _ fun j _ ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i))
        measurable_const measurable_const
  exact hlt.add ((measurable_const.add heq).div_const 2)

end SampleRank

/-! ### Wilcoxon Signed-Rank Statistics and Univariate Sign Statistic -/

section SignedRankStatistics

/-- The two-sided Wilcoxon signed-rank statistic
`W(x) = (1 / 2) * ∑ i, Real.sign (x i) * sampleRank (|x|) i`. -/
@[expose]
def wilcoxonSignedRank {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin n, Real.sign (x i) * sampleRank (fun j ↦ |x j|) i

/-- Unfolding identity for `ProbabilityTheory.wilcoxonSignedRank`. -/
lemma wilcoxonSignedRank_def {n : ℕ} (x : Fin n → ℝ) :
    wilcoxonSignedRank x =
      (1 / 2) * ∑ i : Fin n, Real.sign (x i) * sampleRank (fun j ↦ |x j|) i :=
  rfl

/-- The one-sided positive Wilcoxon signed-rank sum
`W⁺(x) = ∑_{i : x i > 0} sampleRank (|x|) i`. -/
@[expose]
def wilcoxonSignedRankPlus {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < x i), sampleRank (fun j ↦ |x j|) i

/-- Unfolding identity for `ProbabilityTheory.wilcoxonSignedRankPlus`. -/
lemma wilcoxonSignedRankPlus_def {n : ℕ} (x : Fin n → ℝ) :
    wilcoxonSignedRankPlus x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < x i), sampleRank (fun j ↦ |x j|) i :=
  rfl

/-- The univariate positive sign test statistic `S⁺(x) = #{i | 0 < x i}`. -/
@[expose]
def signTestPlus {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  #{i : Fin n | 0 < x i}

/-- Unfolding identity for `ProbabilityTheory.signTestPlus`. -/
lemma signTestPlus_def {n : ℕ} (x : Fin n → ℝ) :
    signTestPlus x = #{i : Fin n | 0 < x i} :=
  rfl

/-- The two-sided Wilcoxon signed-rank statistic vanishes at the zero vector. -/
@[simp]
lemma wilcoxonSignedRank_zero {n : ℕ} :
    wilcoxonSignedRank (0 : Fin n → ℝ) = 0 := by
  simp [wilcoxonSignedRank_def]

/-- The one-sided positive Wilcoxon signed-rank statistic vanishes at the zero vector. -/
@[simp]
lemma wilcoxonSignedRankPlus_zero {n : ℕ} :
    wilcoxonSignedRankPlus (0 : Fin n → ℝ) = 0 := by
  simp [wilcoxonSignedRankPlus_def]

/-- The univariate positive sign statistic vanishes at the zero vector. -/
@[simp]
lemma signTestPlus_zero {n : ℕ} :
    signTestPlus (0 : Fin n → ℝ) = 0 := by
  simp [signTestPlus_def]

/-- Negating all coordinates negates `ProbabilityTheory.wilcoxonSignedRank`, even in the
presence of zeros and ties. -/
@[simp]
theorem wilcoxonSignedRank_neg {n : ℕ} (x : Fin n → ℝ) :
    wilcoxonSignedRank (-x) = -wilcoxonSignedRank x := by
  have habs : (fun j : Fin n ↦ |(-x) j|) = (fun j : Fin n ↦ |x j|) := by ext j; simp
  rw [wilcoxonSignedRank_def, wilcoxonSignedRank_def, habs]
  have hsum :
      ∑ i : Fin n, Real.sign ((-x) i) * sampleRank (fun j ↦ |x j|) i =
        -∑ i : Fin n, Real.sign (x i) * sampleRank (fun j ↦ |x j|) i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.sign_neg]
  rw [hsum]
  ring

/-- `ProbabilityTheory.wilcoxonSignedRank` is invariant under coordinate permutations. -/
@[simp, grind =]
theorem wilcoxonSignedRank_comp_perm {n : ℕ} (x : Fin n → ℝ) (perm : Equiv.Perm (Fin n)) :
    wilcoxonSignedRank (x ∘ perm) = wilcoxonSignedRank x := by
  have habs : (fun j : Fin n ↦ |(x ∘ perm) j|) = (fun j : Fin n ↦ |x j|) ∘ perm := rfl
  rw [wilcoxonSignedRank_def, wilcoxonSignedRank_def, habs]
  congr 1
  simp_rw [Function.comp_apply, sampleRank_comp_perm (fun j : Fin n ↦ |x j|) perm]
  exact Equiv.sum_comp perm (fun i ↦ Real.sign (x i) * sampleRank (fun j ↦ |x j|) i)

/-- `ProbabilityTheory.wilcoxonSignedRankPlus` is invariant under coordinate permutations. -/
@[simp, grind =]
theorem wilcoxonSignedRankPlus_comp_perm {n : ℕ} (x : Fin n → ℝ) (perm : Equiv.Perm (Fin n)) :
    wilcoxonSignedRankPlus (x ∘ perm) = wilcoxonSignedRankPlus x := by
  have habs : (fun j : Fin n ↦ |(x ∘ perm) j|) = (fun j : Fin n ↦ |x j|) ∘ perm := rfl
  rw [wilcoxonSignedRankPlus_def, wilcoxonSignedRankPlus_def, habs, Finset.sum_filter,
    Finset.sum_filter]
  simp_rw [Function.comp_apply, sampleRank_comp_perm (fun j : Fin n ↦ |x j|) perm]
  exact Equiv.sum_comp perm (fun i ↦ if 0 < x i then sampleRank (fun j ↦ |x j|) i else 0)

/-- `ProbabilityTheory.signTestPlus` is invariant under coordinate permutations. -/
@[simp, grind =]
theorem signTestPlus_comp_perm {n : ℕ} (x : Fin n → ℝ) (perm : Equiv.Perm (Fin n)) :
    signTestPlus (x ∘ perm) = signTestPlus x := by
  rw [signTestPlus_def, signTestPlus_def]
  exact Finset.card_equiv perm (by simp)

/-- General conversion identity relating `wilcoxonSignedRank` and `wilcoxonSignedRankPlus`
across all real tuples, accounting explicitly for the half-ranks of any zero coordinates. -/
theorem wilcoxonSignedRank_add_quarter_eq_plus_add_zero_ranks {n : ℕ} (x : Fin n → ℝ) :
    wilcoxonSignedRank x + (n * (n + 1) : ℝ) / 4 =
      wilcoxonSignedRankPlus x +
        (1 / 2) * ∑ i ∈ Finset.univ.filter (fun i ↦ x i = 0),
          sampleRank (fun j ↦ |x j|) i := by
  let R : Fin n → ℝ := fun i ↦ sampleRank (fun j ↦ |x j|) i
  have hsumR : ∑ i : Fin n, R i = (n * (n + 1) : ℝ) / 2 :=
    sum_sampleRank_eq (fun j ↦ |x j|)
  have hterm :
      ∑ i : Fin n, ((1 / 2) * (Real.sign (x i) * R i) + (1 / 2) * R i) =
        (∑ i : Fin n, if 0 < x i then R i else 0) +
          (1 / 2) * ∑ i : Fin n, if x i = 0 then R i else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
    · have hnotpos : ¬ (0 < x i) := hneg.not_gt
      simp [Real.sign_of_neg hneg, hnotpos, hneg.ne]
    · simp [hzero]
    · simp [Real.sign_of_pos hpos, hpos, hpos.ne']
      ring
  rw [wilcoxonSignedRank_def, wilcoxonSignedRankPlus_def, Finset.sum_filter, Finset.sum_filter]
  change (1 / 2) * ∑ i : Fin n, Real.sign (x i) * R i + (n * (n + 1) : ℝ) / 4 =
    (∑ i : Fin n, if 0 < x i then R i else 0) +
      (1 / 2) * ∑ i : Fin n, if x i = 0 then R i else 0
  have hquarter : (n * (n + 1) : ℝ) / 4 = (1 / 2) * ∑ i : Fin n, R i := by rw [hsumR]; ring
  rw [hquarter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact hterm

/-- When all entries of `x : Fin n → ℝ` are nonzero (even if ties occur in `|x|`),
`wilcoxonSignedRank x + n * (n + 1) / 4 = wilcoxonSignedRankPlus x`. -/
theorem wilcoxonSignedRank_add_quarter_eq_plus {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ≠ 0) :
    wilcoxonSignedRank x + (n * (n + 1) : ℝ) / 4 = wilcoxonSignedRankPlus x := by
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ x i = 0) = ∅ := by ext i; simp [hx i]
  rw [wilcoxonSignedRank_add_quarter_eq_plus_add_zero_ranks x, hfilter]
  simp

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma measurable_abs_tuple {n : ℕ} :
    Measurable (fun x : Fin n → ℝ ↦ fun j : Fin n ↦ |x j|) := by
  simp_rw [← Real.norm_eq_abs]
  exact Measurable.of_eval fun j ↦ (measurable_pi_apply j).norm

/-- `ProbabilityTheory.wilcoxonSignedRank` is Borel measurable on `Fin n → ℝ`. -/
theorem measurable_wilcoxonSignedRank {n : ℕ} :
    Measurable (wilcoxonSignedRank (n := n)) := by
  have heq :
      (wilcoxonSignedRank (n := n)) =
        fun x ↦ (1 / 2) * ∑ i : Fin n, Real.sign (x i) * sampleRank (fun j ↦ |x j|) i :=
    rfl
  rw [heq]
  exact (Finset.measurable_sum _ fun i _ ↦
    (measurable_real_sign.comp (measurable_pi_apply i)).mul
      ((measurable_sampleRank i).comp measurable_abs_tuple)).const_mul (1 / 2)

/-- `ProbabilityTheory.wilcoxonSignedRankPlus` is Borel measurable on `Fin n → ℝ`. -/
theorem measurable_wilcoxonSignedRankPlus {n : ℕ} :
    Measurable (wilcoxonSignedRankPlus (n := n)) := by
  have heq :
      (wilcoxonSignedRankPlus (n := n)) =
        fun x ↦ ∑ i : Fin n, if 0 < x i then sampleRank (fun j ↦ |x j|) i else 0 := by
    ext x; rw [wilcoxonSignedRankPlus_def, Finset.sum_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      ((measurable_sampleRank i).comp measurable_abs_tuple) measurable_const

/-- `ProbabilityTheory.signTestPlus` is Borel measurable from `Fin n → ℝ` to `ℕ`. -/
theorem measurable_signTestPlus {n : ℕ} :
    Measurable (signTestPlus (n := n)) := by
  have heq :
      (signTestPlus (n := n)) = fun x ↦ ∑ i : Fin n, if 0 < x i then (1 : ℕ) else 0 := by
    ext x; rw [signTestPlus_def, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const

end SignedRankStatistics

/-! ### Canonical Wilcoxon Null Laws and Exact Moments -/

section NullLaws

/-- The canonical finite-sample null distribution of `ProbabilityTheory.wilcoxonSignedRank` for
sample size `n`: the pushforward of `n` i.i.d. Rademacher signs under
`ε ↦ (1 / 2) * ∑ k, (k + 1) * ε k`. -/
@[expose]
def wilcoxonNullLaw (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)).map
    (fun ε ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k)

/-- Unfolding identity for `ProbabilityTheory.wilcoxonNullLaw`. -/
lemma wilcoxonNullLaw_def (n : ℕ) :
    wilcoxonNullLaw n =
      (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)).map
        (fun ε ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k) :=
  rfl

/-- The canonical finite-sample null distribution of `ProbabilityTheory.wilcoxonSignedRankPlus`
for sample size `n`: the pushforward of `n` i.i.d. `Bernoulli(1 / 2)` variables under
`b ↦ ∑ k, (k + 1) * b k`. -/
@[expose]
def wilcoxonPlusNullLaw (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩))).map
    (fun b ↦ ∑ k : Fin n, ((k : ℝ) + 1) * b k)

/-- Unfolding identity for `ProbabilityTheory.wilcoxonPlusNullLaw`. -/
lemma wilcoxonPlusNullLaw_def (n : ℕ) :
    wilcoxonPlusNullLaw n =
      (Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩))).map
        (fun b ↦ ∑ k : Fin n, ((k : ℝ) + 1) * b k) :=
  rfl

private lemma measurable_wilcoxonLinearForm (n : ℕ) :
    Measurable (fun ε : Fin n → ℝ ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k) :=
  (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _).const_mul _

private lemma measurable_wilcoxonPlusLinearForm (n : ℕ) :
    Measurable (fun b : Fin n → ℝ ↦ ∑ k : Fin n, ((k : ℝ) + 1) * b k) :=
  Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _

/-- `ProbabilityTheory.wilcoxonNullLaw n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_wilcoxonNullLaw (n : ℕ) :
    IsProbabilityMeasure (wilcoxonNullLaw n) :=
  ⟨by rw [wilcoxonNullLaw_def, Measure.map_apply (measurable_wilcoxonLinearForm n)
    MeasurableSet.univ]; simp⟩

/-- `ProbabilityTheory.wilcoxonPlusNullLaw n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_wilcoxonPlusNullLaw (n : ℕ) :
    IsProbabilityMeasure (wilcoxonPlusNullLaw n) :=
  ⟨by rw [wilcoxonPlusNullLaw_def, Measure.map_apply (measurable_wilcoxonPlusLinearForm n)
    MeasurableSet.univ]; simp⟩

/-- For sample size `0`, `ProbabilityTheory.wilcoxonNullLaw 0` is the point mass at `0`. -/
@[simp]
theorem wilcoxonNullLaw_zero :
    wilcoxonNullLaw 0 = Measure.dirac 0 := by
  rw [wilcoxonNullLaw_def]
  have hconst :
      (fun ε : Fin 0 → ℝ ↦ (1 / 2) * ∑ k : Fin 0, ((k : ℝ) + 1) * ε k) = fun _ ↦ (0 : ℝ) := by
    ext ε; simp
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- For sample size `0`, `ProbabilityTheory.wilcoxonPlusNullLaw 0` is the point mass at `0`. -/
@[simp]
theorem wilcoxonPlusNullLaw_zero :
    wilcoxonPlusNullLaw 0 = Measure.dirac 0 := by
  rw [wilcoxonPlusNullLaw_def]
  have hconst : (fun b : Fin 0 → ℝ ↦ ∑ k : Fin 0, ((k : ℝ) + 1) * b k) = fun _ ↦ (0 : ℝ) := by
    ext b; simp
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- `ProbabilityTheory.wilcoxonNullLaw n` is symmetric under reflection through the origin. -/
theorem wilcoxonNullLaw_map_neg (n : ℕ) :
    (wilcoxonNullLaw n).map (fun t : ℝ ↦ -t) = wilcoxonNullLaw n := by
  let μ : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  let g : (Fin n → ℝ) → ℝ := fun ε ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k
  have hneg_pi : μ.map (fun ε k ↦ -ε k) = μ := by
    dsimp [μ]
    rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
    congr 1; funext _; exact TauCeti.Probability.rademacherMeasure_map_neg
  have hcomp : (fun t : ℝ ↦ -t) ∘ g = g ∘ (fun ε k ↦ -ε k) := by
    ext ε; dsimp [g]; rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [wilcoxonNullLaw_def]
  change (μ.map g).map (fun t : ℝ ↦ -t) = μ.map g
  rw [Measure.map_map measurable_neg (measurable_wilcoxonLinearForm n), hcomp,
    ← Measure.map_map (measurable_wilcoxonLinearForm n) (by fun_prop), hneg_pi]

/-- `ProbabilityTheory.wilcoxonNullLaw n` is invariant under negation. -/
instance isNegInvariant_wilcoxonNullLaw (n : ℕ) :
    (wilcoxonNullLaw n).IsNegInvariant :=
  ⟨by simpa [Measure.neg_def] using wilcoxonNullLaw_map_neg n⟩

private lemma sum_fin_nat_add_one (n : ℕ) :
    ∑ k : Fin n, ((k : ℝ) + 1) = (n * (n + 1) : ℝ) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1)) n]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_fin_nat_add_one_sq (n : ℕ) :
    ∑ k : Fin n, ((k : ℝ) + 1) ^ 2 = (n * (n + 1) * (2 * n + 1) : ℝ) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) n]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Shifting `ProbabilityTheory.wilcoxonNullLaw n` by `n * (n + 1) / 4` yields
`ProbabilityTheory.wilcoxonPlusNullLaw n`. -/
theorem wilcoxonNullLaw_map_add_quarter (n : ℕ) :
    (wilcoxonNullLaw n).map (fun t : ℝ ↦ t + (n * (n + 1) : ℝ) / 4) =
      wilcoxonPlusNullLaw n := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let μRad : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  let μBer : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf))
  let shift : ℝ → ℝ := fun u ↦ (u + 1) / 2
  have hshift_one : TauCeti.Probability.rademacherMeasure.map shift = Ber((1 : ℝ), 0, pHalf) := by
    have hmeas : Measurable shift := by fun_prop
    rw [TauCeti.Probability.rademacherMeasure_eq, bernoulliMeasure_def,
      Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
      Measure.map_smul _ hmeas.aemeasurable, Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]
    have h1 : shift (-1) = 0 := by dsimp [shift]; norm_num
    have h2 : shift 1 = 1 := by dsimp [shift]; norm_num
    have hp : unitInterval.toNNReal pHalf = (1 / 2 : ℝ≥0) := by ext; simp [pHalf]
    have hσ : unitInterval.toNNReal (unitInterval.symm pHalf) = (1 / 2 : ℝ≥0) := by
      ext; simp [pHalf]; norm_num
    rw [h1, h2, hp, hσ, add_comm]
  have hshift_pi : μRad.map (fun ε k ↦ shift (ε k)) = μBer := by
    dsimp [μRad, μBer]
    rw [Measure.pi_map_pi (fun _ ↦ (by fun_prop : Measurable shift).aemeasurable)]
    congr 1; funext _; exact hshift_one
  have hcomp :
      (fun t : ℝ ↦ t + (n * (n + 1) : ℝ) / 4) ∘
          (fun ε : Fin n → ℝ ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k) =
        (fun b : Fin n → ℝ ↦ ∑ k : Fin n, ((k : ℝ) + 1) * b k) ∘
          (fun ε k ↦ shift (ε k)) := by
    ext ε
    simp only [Function.comp_apply, shift]
    have hsum :
        ∑ k : Fin n, ((k : ℝ) + 1) * ((ε k + 1) / 2) =
          (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k +
            (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hsum, sum_fin_nat_add_one n]; ring
  rw [wilcoxonNullLaw_def, wilcoxonPlusNullLaw_def]
  change (μRad.map _).map (fun t : ℝ ↦ t + (n * (n + 1) : ℝ) / 4) = μBer.map _
  rw [Measure.map_map (by fun_prop) (measurable_wilcoxonLinearForm n), hcomp,
    ← Measure.map_map (measurable_wilcoxonPlusLinearForm n) (by fun_prop), hshift_pi]

/-- The mean of `ProbabilityTheory.wilcoxonNullLaw n` is `0`. -/
theorem integral_id_wilcoxonNullLaw (n : ℕ) :
    ∫ t : ℝ, t ∂wilcoxonNullLaw n = 0 := by
  let μRad : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  have hint_coord (k : Fin n) :
      Integrable (fun ε : Fin n → ℝ ↦ ((k : ℝ) + 1) * ε k) μRad :=
    (integrable_comp_eval (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) (i := k)
      (TauCeti.Probability.integrable_rademacherMeasure id)).const_mul _
  rw [wilcoxonNullLaw_def,
    integral_map (measurable_wilcoxonLinearForm n).aemeasurable (by fun_prop)]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_coord k]
  have hzero (k : Fin n) : ∫ ε : Fin n → ℝ, ((k : ℝ) + 1) * ε k ∂μRad = 0 := by
    rw [integral_const_mul]
    change ((k : ℝ) + 1) *
      ∫ a : Fin n → ℝ, id (a k)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) = 0
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) (i := k)
        aestronglyMeasurable_id]
    simp only [id_eq, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  simp [hzero]

/-- The mean of `ProbabilityTheory.wilcoxonPlusNullLaw n` is `n * (n + 1) / 4`. -/
theorem integral_id_wilcoxonPlusNullLaw (n : ℕ) :
    ∫ t : ℝ, t ∂wilcoxonPlusNullLaw n = (n * (n + 1) : ℝ) / 4 := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let μBer : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf))
  have hint_coord (k : Fin n) :
      Integrable (fun b : Fin n → ℝ ↦ ((k : ℝ) + 1) * b k) μBer :=
    (integrable_comp_eval (μ := fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf)) (i := k)
      (integrable_bernoulliMeasure (1 : ℝ) 0 pHalf id)).const_mul _
  rw [wilcoxonPlusNullLaw_def,
    integral_map (measurable_wilcoxonPlusLinearForm n).aemeasurable (by fun_prop)]
  rw [integral_finsetSum _ fun k _ ↦ hint_coord k]
  have hcoord (k : Fin n) :
      ∫ b : Fin n → ℝ, ((k : ℝ) + 1) * b k ∂μBer = ((k : ℝ) + 1) * (1 / 2) := by
    rw [integral_const_mul]
    change ((k : ℝ) + 1) *
      ∫ a : Fin n → ℝ, id (a k) ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf)) =
      ((k : ℝ) + 1) * (1 / 2)
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf)) (i := k)
        aestronglyMeasurable_id]
    simp only [id_eq, TauCeti.Probability.integral_id_bernoulliMeasure]
    rfl
  simp_rw [hcoord, ← Finset.sum_mul, sum_fin_nat_add_one n]; ring

/-- The variance of `ProbabilityTheory.wilcoxonNullLaw n` is `n * (n + 1) * (2 * n + 1) / 24`. -/
theorem variance_id_wilcoxonNullLaw (n : ℕ) :
    Var[id; wilcoxonNullLaw n] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  let μRad : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  let g : (Fin n → ℝ) → ℝ := fun ε ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k
  have hlaw : HasLaw g (wilcoxonNullLaw n) μRad :=
    ⟨(measurable_wilcoxonLinearForm n).aemeasurable, rfl⟩
  have hmem_rad : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hmem (k : Fin n) : MemLp (fun ε : Fin n → ℝ ↦ ε k) 2 μRad :=
    hmem_rad.comp_measurePreserving (measurePreserving_eval _ k)
  have hindep : Pairwise fun j k : Fin n ↦
      IndepFun (fun ε : Fin n → ℝ ↦ ε j) (fun ε : Fin n → ℝ ↦ ε k) μRad :=
    fun j k hjk ↦ (iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ aemeasurable_id)).indepFun hjk
  have hg : g = fun ε : Fin n → ℝ ↦ ∑ k : Fin n, ((1 / 2) * ((k : ℝ) + 1)) * ε k := by
    ext ε; dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hvar_coord (k : Fin n) : Var[fun ε : Fin n → ℝ ↦ ε k; μRad] = 1 := by
    have hk : HasLaw (Function.eval k) TauCeti.Probability.rademacherMeasure μRad :=
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) k).hasLaw
    rw [hk.variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]
  rw [← hlaw.variance_eq, hg,
    TauCeti.Probability.variance_weighted_coordinate_sum _ (fun k _ ↦ hmem k)
      (hindep.set_pairwise _)]
  simp_rw [hvar_coord, mul_one, mul_pow]
  rw [← Finset.mul_sum, sum_fin_nat_add_one_sq n]; ring

/-- The variance of `ProbabilityTheory.wilcoxonPlusNullLaw n` is
`n * (n + 1) * (2 * n + 1) / 24`. -/
theorem variance_id_wilcoxonPlusNullLaw (n : ℕ) :
    Var[id; wilcoxonPlusNullLaw n] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let μBer : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf))
  let gPlus : (Fin n → ℝ) → ℝ := fun b ↦ ∑ k : Fin n, ((k : ℝ) + 1) * b k
  have hlaw : HasLaw gPlus (wilcoxonPlusNullLaw n) μBer :=
    ⟨(measurable_wilcoxonPlusLinearForm n).aemeasurable, rfl⟩
  have hmem_ber : MemLp (id : ℝ → ℝ) 2 Ber((1 : ℝ), 0, pHalf) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_bernoulliMeasure _ _ _ _)
  have hmem (k : Fin n) : MemLp (fun b : Fin n → ℝ ↦ b k) 2 μBer :=
    hmem_ber.comp_measurePreserving (measurePreserving_eval _ k)
  have hindep : Pairwise fun j k : Fin n ↦
      IndepFun (fun b : Fin n → ℝ ↦ b j) (fun b : Fin n → ℝ ↦ b k) μBer :=
    fun j k hjk ↦ (iIndepFun_pi (μ := fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf))
      (fun _ ↦ aemeasurable_id)).indepFun hjk
  have hvar_coord (k : Fin n) : Var[fun b : Fin n → ℝ ↦ b k; μBer] = 1 / 4 := by
    have hk : HasLaw (Function.eval k) Ber((1 : ℝ), 0, pHalf) μBer :=
      (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℝ), 0, pHalf)) k).hasLaw
    rw [hk.variance_eq, TauCeti.Probability.variance_id_bernoulliMeasure]
    dsimp [pHalf]; norm_num
  rw [← hlaw.variance_eq,
    TauCeti.Probability.variance_weighted_coordinate_sum _ (fun k _ ↦ hmem k)
      (hindep.set_pairwise _)]
  simp_rw [hvar_coord, ← Finset.sum_mul, sum_fin_nat_add_one_sq n]; ring

end NullLaws

/-! ### Sign-Flip Invariance and Exact Finite-Sample Null Distribution Theorems -/

section NullDistribution

/-- A random vector `X : Ω → Fin n → ℝ` is **sign-flip invariant** under `P` if multiplying
coordinates by any deterministic sign pattern `ε : Fin n → ℝ` with `ε i ∈ {1, -1}` preserves
its joint distribution `P.map X`. -/
@[expose]
def IsSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → ℝ) (P : Measure Ω) : Prop :=
  ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
    P.map (fun ω i ↦ ε i * X ω i) = P.map X

/-- Unfolding equivalence for `ProbabilityTheory.IsSignFlipInvariant`. -/
lemma isSignFlipInvariant_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → ℝ) (P : Measure Ω) :
    IsSignFlipInvariant X P ↔
      ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        P.map (fun ω i ↦ ε i * X ω i) = P.map X :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsSignFlipInvariant`. -/
@[simp, grind =]
lemma isSignFlipInvariant_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → ℝ) (P : Measure Ω) :
    IsSignFlipInvariant X P ↔
      ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        P.map (fun ω i ↦ ε i * X ω i) = P.map X :=
  Iff.rfl

/-- Independent coordinates with reflection-symmetric marginal laws form a sign-flip invariant
random vector. -/
theorem isSignFlipInvariant_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ X ω i))
    (hsym : ∀ i, P.map (fun ω ↦ -X ω i) = P.map (fun ω ↦ X ω i)) :
    IsSignFlipInvariant X P := by
  intro ε hε
  let Y : Fin n → Ω → ℝ := fun i ω ↦ ε i * X ω i
  have hY_ind : iIndepFun Y P :=
    hindep.comp (fun i t ↦ ε i * t) (fun i ↦ measurable_const_mul (ε i))
  have hid : ∀ i, IdentDistrib (Y i) (fun ω ↦ X ω i) P P := fun i ↦ by
    refine ⟨((hmeas i).const_mul (ε i)).aemeasurable, (hmeas i).aemeasurable, ?_⟩
    rcases hε i with h1 | hm1
    · have hfun : Y i = fun ω ↦ X ω i := by ext ω; simp [Y, h1]
      rw [hfun]
    · have hfun : Y i = fun ω ↦ -X ω i := by ext ω; simp [Y, hm1]
      rw [hfun, hsym i]
  exact (IdentDistrib.pi hid hY_ind hindep).map_eq

/-- Under sign-flip invariance, the law of `wilcoxonSignedRank (X ω)` is reflection-symmetric
around `0`, unconditionally even when ties or zeros occur. -/
theorem wilcoxonSignedRank_neg_map_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {P : Measure Ω}
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X) :
    P.map (fun ω ↦ -wilcoxonSignedRank (X ω)) = P.map (fun ω ↦ wilcoxonSignedRank (X ω)) := by
  have hfun_neg : (fun ω i ↦ (-1 : ℝ) * X ω i) = (fun ω ↦ -X ω) := by ext ω i; simp
  have hneg : P.map (fun ω ↦ -X ω) = P.map X := by
    rw [← hfun_neg]
    exact hinv (fun _ ↦ (-1 : ℝ)) (fun _ ↦ Or.inr rfl)
  have hcomp :
      (fun ω ↦ -wilcoxonSignedRank (X ω)) = wilcoxonSignedRank ∘ (fun ω ↦ -X ω) := by
    ext ω; simp
  have hnegX : Measurable (fun ω ↦ -X ω) := hX.neg
  rw [hcomp, ← Measure.map_map measurable_wilcoxonSignedRank hnegX, hneg,
    Measure.map_map measurable_wilcoxonSignedRank hX]
  rfl

/-- Under sign-flip invariance, `wilcoxonSignedRank (X ω)` has expectation `0` unconditionally,
even when ties or zeros occur. -/
theorem integral_wilcoxonSignedRank_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {P : Measure Ω}
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X) :
    ∫ ω, wilcoxonSignedRank (X ω) ∂P = 0 := by
  have hm : Measurable (fun ω ↦ wilcoxonSignedRank (X ω)) :=
    measurable_wilcoxonSignedRank.comp hX
  have hm_neg : Measurable (fun ω ↦ -wilcoxonSignedRank (X ω)) := hm.neg
  have h1 :
      ∫ ω, -wilcoxonSignedRank (X ω) ∂P = ∫ ω, wilcoxonSignedRank (X ω) ∂P := by
    change ∫ ω, id (-wilcoxonSignedRank (X ω)) ∂P = ∫ ω, id (wilcoxonSignedRank (X ω)) ∂P
    rw [← integral_map (φ := fun ω ↦ -wilcoxonSignedRank (X ω)) (f := id)
        hm_neg.aemeasurable aestronglyMeasurable_id,
      wilcoxonSignedRank_neg_map_eq hinv hX,
      integral_map (φ := fun ω ↦ wilcoxonSignedRank (X ω)) (f := id)
        hm.aemeasurable aestronglyMeasurable_id]
  rw [integral_neg] at h1
  linarith

private def signVec {n : ℕ} (s : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if s i then 1 else -1

private lemma signVec_mem {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    signVec s i = 1 ∨ signVec s i = -1 := by
  dsimp [signVec]; cases s i <;> simp

private lemma abs_signVec_mul {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) :
    (fun j : Fin n ↦ |signVec s j * x j|) = (fun j : Fin n ↦ |x j|) := by
  ext j; dsimp [signVec]; cases s j <;> simp

private def alignSignEquiv {n : ℕ} (x : Fin n → ℝ) (perm : Equiv.Perm (Fin n)) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun s k := if 0 < x (perm k) then s (perm k) else !(s (perm k))
  invFun t i := if 0 < x i then t (perm.symm i) else !(t (perm.symm i))
  left_inv s := by ext i; by_cases h : 0 < x i <;> simp [h]
  right_inv t := by ext k; by_cases h : 0 < x (perm k) <;> simp [h]

private lemma sign_signVec_mul_eq {n : ℕ} {x : Fin n → ℝ} (hx0 : ∀ i, x i ≠ 0)
    (perm : Equiv.Perm (Fin n)) (s : Fin n → Bool) (k : Fin n) :
    Real.sign (signVec s (perm k) * x (perm k)) = signVec (alignSignEquiv x perm s) k := by
  rcases lt_trichotomy (x (perm k)) 0 with hneg | hzero | hpos
  · have hnotpos : ¬ (0 < x (perm k)) := hneg.not_gt
    cases hs : s (perm k)
    · have hprod : 0 < -x (perm k) := neg_pos.mpr hneg
      simp [signVec, alignSignEquiv, hs, hnotpos, Real.sign_of_pos hprod]
    · simp [signVec, alignSignEquiv, hs, hnotpos, Real.sign_of_neg hneg]
  · exact absurd hzero (hx0 (perm k))
  · cases hs : s (perm k)
    · have hprod : -x (perm k) < 0 := neg_lt_zero.mpr hpos
      simp [signVec, alignSignEquiv, hs, hpos, Real.sign_of_neg hprod]
    · simp [signVec, alignSignEquiv, hs, hpos, Real.sign_of_pos hpos]

private lemma sum_signVec_wilcoxon_eq {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ i, x i ≠ 0) (hxabs : Function.Injective (fun j : Fin n ↦ |x j|))
    (F : ℝ → ℝ) :
    (∑ s : Fin n → Bool, F (wilcoxonSignedRank (fun i ↦ signVec s i * x i))) =
      ∑ t : Fin n → Bool,
        F ((1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * signVec t k) := by
  let perm : Equiv.Perm (Fin n) := Tuple.sort (fun j : Fin n ↦ |x j|)
  have hterm (s : Fin n → Bool) :
      wilcoxonSignedRank (fun i ↦ signVec s i * x i) =
        (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * signVec (alignSignEquiv x perm s) k := by
    rw [wilcoxonSignedRank_def, abs_signVec_mul]
    congr 1
    have hrank :
        ∑ i : Fin n, Real.sign (signVec s i * x i) * sampleRank (fun j ↦ |x j|) i =
          ∑ i : Fin n, Real.sign (signVec s i * x i) * ((perm.symm i : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sampleRank_eq_sort_symm_of_injective hxabs i]
    rw [hrank, ← Equiv.sum_comp perm
      (fun i ↦ Real.sign (signVec s i * x i) * ((perm.symm i : ℝ) + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Equiv.symm_apply_apply, sign_signVec_mul_eq hx0 perm s k]
    ring
  simp_rw [hterm]
  exact Equiv.sum_comp (alignSignEquiv x perm)
    (fun t : Fin n → Bool ↦ F ((1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * signVec t k))

private lemma integral_wilcoxonNullLaw_eq_sum {n : ℕ} {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ y : ℝ, F y ∂wilcoxonNullLaw n =
      (1 / 2 : ℝ) ^ n *
        ∑ t : Fin n → Bool,
          F ((1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * signVec t k) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ₀ : Measure Bool := Ber(true, false, pHalf)
  let μBool : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let toRad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hp : unitInterval.toNNReal pHalf = (1 / 2 : ℝ≥0) := by ext; simp [pHalf]
  have hσ : unitInterval.toNNReal (unitInterval.symm pHalf) = (1 / 2 : ℝ≥0) := by
    ext; simp [pHalf]; norm_num
  have hmap_one : μ₀.map toRad = TauCeti.Probability.rademacherMeasure := by
    dsimp [μ₀]
    rw [map_bernoulliMeasure, TauCeti.Probability.rademacherMeasure_eq]
    have h1 : toRad true = 1 := rfl
    have h2 : toRad false = -1 := rfl
    rw [h1, h2, bernoulliMeasure_def, hp, hσ, add_comm]
  have hmap_pi :
      μBool.map (signVec (n := n)) =
        Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
    have hsign_eq : signVec (n := n) = fun t k ↦ toRad (t k) := rfl
    dsimp [μBool]
    rw [hsign_eq, Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    congr 1; funext _; exact hmap_one
  have hsingle (t : Fin n → Bool) : μBool.real {t} = (1 / 2 : ℝ) ^ n := by
    have hset : ({t} : Set (Fin n → Bool)) = Set.univ.pi (fun k ↦ {t k}) := by
      ext u; simp [funext_iff]
    have hμ₀ (b : Bool) : μ₀ {b} = (1 / 2 : ℝ≥0∞) := by
      dsimp [μ₀]
      rw [bernoulliMeasure_def, hp, hσ]
      cases b <;> simp
    rw [measureReal_def, hset]
    dsimp [μBool]
    rw [Measure.pi_pi]
    simp_rw [hμ₀]
    simp [ENNReal.toReal_pow]
  let : IsFiniteMeasure μBool := by dsimp [μBool]; infer_instance
  rw [wilcoxonNullLaw_def,
    integral_map (measurable_wilcoxonLinearForm n).aemeasurable hF.aestronglyMeasurable,
    ← hmap_pi]
  change ∫ x : Fin n → ℝ,
    (F ∘ fun ε : Fin n → ℝ ↦ (1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * ε k) x
    ∂(μBool.map (signVec (n := n))) = _
  rw [integral_map (Measurable.of_discrete).aemeasurable
      (hF.comp (measurable_wilcoxonLinearForm n)).aestronglyMeasurable,
    integral_fintype (hf := Integrable.of_finite)]
  simp_rw [hsingle, smul_eq_mul, ← Finset.mul_sum]
  rfl

/-- **Exact finite-sample null distribution of `ProbabilityTheory.wilcoxonSignedRank`.**
If `X : Ω → Fin n → ℝ` is sign-flip invariant under a probability measure `P` and almost surely
has nonzero entries with distinct absolute values, then `wilcoxonSignedRank (X ω)` has law
`wilcoxonNullLaw n`. -/
theorem hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X)
    (hzero : ∀ᵐ ω ∂P, ∀ i, X ω i ≠ 0)
    (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |X ω i| ≠ |X ω j|) :
    HasLaw (fun ω ↦ wilcoxonSignedRank (X ω)) (wilcoxonNullLaw n) P := by
  have hW_meas : Measurable (fun ω ↦ wilcoxonSignedRank (X ω)) :=
    measurable_wilcoxonSignedRank.comp hX
  have hmap_eq : P.map (fun ω ↦ wilcoxonSignedRank (X ω)) = wilcoxonNullLaw n := by
    refine Measure.ext fun A hA ↦ ?_
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ A) (measure_ne_top _ A)).mp ?_
    let f : ℝ → ℝ := A.indicator 1
    have hf_meas : Measurable f := measurable_one.indicator hA
    have hXs (s : Fin n → Bool) : Measurable (fun ω i ↦ signVec s i * X ω i) :=
      Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp hX).const_mul (signVec s i)
    have hflip_int (s : Fin n → Bool) :
        ∫ ω, f (wilcoxonSignedRank (fun i ↦ signVec s i * X ω i)) ∂P =
          ∫ ω, f (wilcoxonSignedRank (X ω)) ∂P := by
      have hWs : Measurable (fun ω ↦ wilcoxonSignedRank (fun i ↦ signVec s i * X ω i)) :=
        measurable_wilcoxonSignedRank.comp (hXs s)
      have hmap_s :
          P.map (fun ω ↦ wilcoxonSignedRank (fun i ↦ signVec s i * X ω i)) =
            P.map (fun ω ↦ wilcoxonSignedRank (X ω)) := by
        have hcomp :
            (fun ω ↦ wilcoxonSignedRank (fun i ↦ signVec s i * X ω i)) =
              wilcoxonSignedRank ∘ (fun ω i ↦ signVec s i * X ω i) := rfl
        rw [hcomp, ← Measure.map_map measurable_wilcoxonSignedRank (hXs s),
          hinv (signVec s) (signVec_mem s),
          Measure.map_map measurable_wilcoxonSignedRank hX]
        rfl
      rw [← integral_map (φ := fun ω ↦ wilcoxonSignedRank (fun i ↦ signVec s i * X ω i))
        hWs.aemeasurable hf_meas.aestronglyMeasurable, hmap_s,
        integral_map hW_meas.aemeasurable hf_meas.aestronglyMeasurable]
    have hint_s (s : Fin n → Bool) :
        Integrable (fun ω ↦ f (wilcoxonSignedRank (fun i ↦ signVec s i * X ω i))) P := by
      refine (integrable_const (1 : ℝ)).mono'
        (hf_meas.comp (measurable_wilcoxonSignedRank.comp (hXs s))).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      dsimp [f]
      by_cases hmem : wilcoxonSignedRank (fun i ↦ signVec s i * X ω i) ∈ A <;> simp [hmem]
    let C : ℝ :=
      (1 / 2 : ℝ) ^ n *
        ∑ t : Fin n → Bool, f ((1 / 2) * ∑ k : Fin n, ((k : ℝ) + 1) * signVec t k)
    have hae :
        (fun ω ↦ (1 / 2 : ℝ) ^ n *
          ∑ s : Fin n → Bool, f (wilcoxonSignedRank (fun i ↦ signVec s i * X ω i))) =ᵐ[P]
          fun _ ↦ C := by
      filter_upwards [hzero, habs] with ω hω0 hωabs
      have hinj : Function.Injective (fun j : Fin n ↦ |X ω j|) := by
        intro i j hij; by_contra hne; exact hωabs i j hne hij
      dsimp [C]
      rw [sum_signVec_wilcoxon_eq hω0 hinj f]
    have hcard_bool : (∑ _s : Fin n → Bool, (1 / 2 : ℝ) ^ n) = 1 := by
      simp [Fintype.card_pi]
    have havg : ∫ ω, f (wilcoxonSignedRank (X ω)) ∂P = C := by
      calc
        ∫ ω, f (wilcoxonSignedRank (X ω)) ∂P
            = (∑ _s : Fin n → Bool, (1 / 2 : ℝ) ^ n) *
                ∫ ω, f (wilcoxonSignedRank (X ω)) ∂P := by rw [hcard_bool, one_mul]
        _ = ∑ s : Fin n → Bool,
              (1 / 2 : ℝ) ^ n * ∫ ω, f (wilcoxonSignedRank (fun i ↦ signVec s i * X ω i)) ∂P := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hflip_int s]
        _ = (1 / 2 : ℝ) ^ n *
              ∑ s : Fin n → Bool, ∫ ω, f (wilcoxonSignedRank (fun i ↦ signVec s i * X ω i)) ∂P := by
              rw [Finset.mul_sum]
        _ = ∫ ω, ((1 / 2 : ℝ) ^ n *
              ∑ s : Fin n → Bool, f (wilcoxonSignedRank (fun i ↦ signVec s i * X ω i))) ∂P := by
              rw [← integral_finsetSum _ fun s _ ↦ hint_s s, ← integral_const_mul]
        _ = ∫ _ω : Ω, C ∂P := integral_congr_ae hae
        _ = C := by simp
    have hpre :
        (fun ω ↦ f (wilcoxonSignedRank (X ω))) =
          ((fun ω ↦ wilcoxonSignedRank (X ω)) ⁻¹' A).indicator 1 := rfl
    rw [map_measureReal_apply hW_meas hA, ← integral_indicator_one (hW_meas hA), ← hpre, havg]
    dsimp [C]
    rw [← integral_wilcoxonNullLaw_eq_sum hf_meas, integral_indicator_one hA]
  exact ⟨hW_meas.aemeasurable, hmap_eq⟩

/-- **Exact finite-sample null distribution of `ProbabilityTheory.wilcoxonSignedRankPlus`.**
Under the hypotheses of `hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant`,
`wilcoxonSignedRankPlus (X ω)` has law `wilcoxonPlusNullLaw n`. -/
theorem hasLaw_wilcoxonSignedRankPlus_of_isSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Ω → Fin n → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X)
    (hzero : ∀ᵐ ω ∂P, ∀ i, X ω i ≠ 0)
    (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |X ω i| ≠ |X ω j|) :
    HasLaw (fun ω ↦ wilcoxonSignedRankPlus (X ω)) (wilcoxonPlusNullLaw n) P := by
  have hW := hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant hinv hX hzero habs
  have hshift :
      HasLaw (fun t : ℝ ↦ t + (n * (n + 1) : ℝ) / 4)
        (wilcoxonPlusNullLaw n) (wilcoxonNullLaw n) :=
    ⟨(measurable_id.add_const _).aemeasurable, wilcoxonNullLaw_map_add_quarter n⟩
  have hae :
      (fun ω ↦ wilcoxonSignedRank (X ω) + (n * (n + 1) : ℝ) / 4) =ᵐ[P]
        (fun ω ↦ wilcoxonSignedRankPlus (X ω)) :=
    hzero.mono fun _ hω ↦ wilcoxonSignedRank_add_quarter_eq_plus hω
  exact (hshift.comp hW).congr hae.symm

/-- Under sign-flip invariance and almost-surely nonzero distinct-magnitude entries, the variance
of `wilcoxonSignedRank (X ω)` is `n * (n + 1) * (2 * n + 1) / 24`. -/
theorem variance_wilcoxonSignedRank_of_isSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Ω → Fin n → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X)
    (hzero : ∀ᵐ ω ∂P, ∀ i, X ω i ≠ 0)
    (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |X ω i| ≠ |X ω j|) :
    Var[fun ω ↦ wilcoxonSignedRank (X ω); P] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  rw [(hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant hinv hX hzero habs).variance_eq,
    variance_id_wilcoxonNullLaw n]

/-- Under sign-flip invariance and almost-surely nonzero distinct-magnitude entries, the
expectation of `wilcoxonSignedRankPlus (X ω)` is `n * (n + 1) / 4`. -/
theorem integral_wilcoxonSignedRankPlus_of_isSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Ω → Fin n → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X)
    (hzero : ∀ᵐ ω ∂P, ∀ i, X ω i ≠ 0)
    (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |X ω i| ≠ |X ω j|) :
    ∫ ω, wilcoxonSignedRankPlus (X ω) ∂P = (n * (n + 1) : ℝ) / 4 := by
  rw [(hasLaw_wilcoxonSignedRankPlus_of_isSignFlipInvariant hinv hX hzero habs).integral_eq,
    integral_id_wilcoxonPlusNullLaw n]

/-- Under sign-flip invariance and almost-surely nonzero distinct-magnitude entries, the variance
of `wilcoxonSignedRankPlus (X ω)` is `n * (n + 1) * (2 * n + 1) / 24`. -/
theorem variance_wilcoxonSignedRankPlus_of_isSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Ω → Fin n → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hinv : IsSignFlipInvariant X P) (hX : Measurable X)
    (hzero : ∀ᵐ ω ∂P, ∀ i, X ω i ≠ 0)
    (habs : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → |X ω i| ≠ |X ω j|) :
    Var[fun ω ↦ wilcoxonSignedRankPlus (X ω); P] = (n * (n + 1) * (2 * n + 1) : ℝ) / 24 := by
  rw [(hasLaw_wilcoxonSignedRankPlus_of_isSignFlipInvariant hinv hX hzero habs).variance_eq,
    variance_id_wilcoxonPlusNullLaw n]

/-- **Exact binomial null distribution of the univariate sign test statistic.**
If `X ω 0, ..., X ω (n - 1)` are independent, reflection-symmetric, and almost surely nonzero,
then `signTestPlus (X ω)` has law `Bin(n, 1 / 2)` (even when ties occur in `|X ω i|`). -/
theorem hasLaw_signTestPlus_binomial {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ X ω i))
    (hsym : ∀ i, P.map (fun ω ↦ -X ω i) = P.map (fun ω ↦ X ω i))
    (hzero : ∀ i, ∀ᵐ ω ∂P, X ω i ≠ 0) :
    HasLaw (fun ω ↦ signTestPlus (X ω)) Bin(n, ⟨1 / 2, by norm_num⟩) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let ind : ℝ → ℕ := fun t ↦ if 0 < t then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  let B : Fin n → Ω → ℕ := fun i ω ↦ ind (X ω i)
  have hB_ind : iIndepFun B P := hindep.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hB_law : ∀ i : Fin n, HasLaw (B i) Ber((1 : ℕ), 0, pHalf) P := by
    intro i
    let s : Set Ω := {ω | 0 < X ω i}
    have hs_meas : MeasurableSet s := measurableSet_lt measurable_const (hmeas i)
    let μᵢ : Measure ℝ := P.map (fun ω ↦ X ω i)
    have hμᵢ_prob : IsProbabilityMeasure μᵢ :=
      ⟨by rw [Measure.map_apply (hmeas i) MeasurableSet.univ]; simp⟩
    have hμᵢ_neg : μᵢ.map (fun t : ℝ ↦ -t) = μᵢ := by
      dsimp [μᵢ]; rw [Measure.map_map measurable_neg (hmeas i)]; exact hsym i
    have hμᵢ_zero : μᵢ {0} = 0 := by
      have hset : (fun ω ↦ X ω i) ⁻¹' {0} = {ω | ¬ X ω i ≠ 0} := by ext ω; simp
      dsimp [μᵢ]
      rw [Measure.map_apply (hmeas i) (measurableSet_singleton 0), hset]
      exact ae_iff.mp (hzero i)
    have hIoi_eq_Iio : μᵢ (Set.Iio 0) = μᵢ (Set.Ioi 0) := by
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' (Set.Iio (0 : ℝ)) = Set.Ioi 0 := by ext t; simp
      calc
        μᵢ (Set.Iio 0) = (μᵢ.map (fun t : ℝ ↦ -t)) (Set.Iio 0) := by rw [hμᵢ_neg]
        _ = μᵢ ((fun t : ℝ ↦ -t) ⁻¹' Set.Iio 0) :=
            Measure.map_apply measurable_neg measurableSet_Iio
        _ = μᵢ (Set.Ioi 0) := by rw [hpre]
    have hIic_eq : μᵢ (Set.Iic 0) = μᵢ (Set.Ioi 0) := by
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} := by
        rw [Set.disjoint_left]; intro t ht1 ht2
        simp only [Set.mem_Iio, Set.mem_singleton_iff] at ht1 ht2; exact ht1.ne ht2
      rw [← Set.Iio_union_right, measure_union hdisj (measurableSet_singleton 0), hμᵢ_zero,
        add_zero, hIoi_eq_Iio]
    have hreal_half : μᵢ.real (Set.Ioi 0) = 1 / 2 := by
      have hsum : μᵢ.real (Set.Ioi 0) + μᵢ.real (Set.Iic 0) = 1 := by
        rw [← Set.compl_Ioi, measureReal_add_measureReal_compl measurableSet_Ioi]
        simp [measureReal_def]
      have hreal_eq : μᵢ.real (Set.Iic 0) = μᵢ.real (Set.Ioi 0) := by
        simp [measureReal_def, hIic_eq]
      linarith
    have hs_real : P.real s = 1 / 2 := by
      have hs_eq : P.real s = μᵢ.real (Set.Ioi 0) := by
        dsimp [s, μᵢ]; rw [map_measureReal_apply (hmeas i) measurableSet_Ioi]; rfl
      exact hs_eq.trans hreal_half
    have hBer := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℕ) hs_meas.nullMeasurableSet
    have hp_eq : (⟨P.real s, by simp⟩ : unitInterval) = pHalf := Subtype.ext hs_real
    have hB_eq : s.indicator (1 : Ω → ℕ) = B i := by
      ext ω; by_cases hω : 0 < X ω i <;> simp [s, B, ind, hω]
    rw [hp_eq, hB_eq] at hBer
    exact hBer
  have hsum : HasLaw (fun ω ↦ ∑ i : Fin n, B i ω) Bin(n, pHalf) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hB_ind hB_law
  have heq : (fun ω ↦ ∑ i : Fin n, B i ω) = (fun ω ↦ signTestPlus (X ω)) := by
    ext ω; rw [signTestPlus_def, Finset.card_filter]
  rw [heq] at hsum
  exact hsum

end NullDistribution

/-! ### Concrete Finite-Sample Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete `Fin 3` witness with nonzero distinct-magnitude entries `(-3, 1, 4)`, verifying exact
evaluations `wilcoxonSignedRank x = 1`, `wilcoxonSignedRankPlus x = 4`, and `signTestPlus x = 2`. -/
theorem exists_fin_three_signedRank_distinct_witness :
    ∃ x : Fin 3 → ℝ,
      (∀ i, x i ≠ 0) ∧
      Function.Injective (fun j ↦ |x j|) ∧
      wilcoxonSignedRank x = 1 ∧
      wilcoxonSignedRankPlus x = 4 ∧
      signTestPlus x = 2 := by
  let x : Fin 3 → ℝ := ![(-3 : ℝ), 1, 4]
  have hx0 : ∀ i : Fin 3, x i ≠ 0 := by intro i; fin_cases i <;> norm_num [x]
  have hxabs : Function.Injective (fun j : Fin 3 ↦ |x j|) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [x] at hij; norm_num at hij)
  have hr0 : sampleRank (fun j : Fin 3 ↦ |x j|) 0 = 2 := by
    simp only [sampleRank_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  have hr1 : sampleRank (fun j : Fin 3 ↦ |x j|) 1 = 1 := by
    simp only [sampleRank_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  have hr2 : sampleRank (fun j : Fin 3 ↦ |x j|) 2 = 3 := by
    simp only [sampleRank_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  have hW : wilcoxonSignedRank x = 1 := by
    rw [wilcoxonSignedRank_def, Fin.sum_univ_three, hr0, hr1, hr2]
    rw [Real.sign_of_neg (by norm_num [x]), Real.sign_of_pos (by norm_num [x]),
      Real.sign_of_pos (by norm_num [x])]
    norm_num
  have hWplus : wilcoxonSignedRankPlus x = 4 := by
    rw [← wilcoxonSignedRank_add_quarter_eq_plus hx0, hW]; norm_num
  have hS : signTestPlus x = 2 := by
    simp only [signTestPlus_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  exact ⟨x, hx0, hxabs, hW, hWplus, hS⟩

/-- Concrete `Fin 3` zero-and-tie witness `(0, 2, -2)`, showing that `wilcoxonSignedRank (-x) =
-wilcoxonSignedRank x` still holds while the zero-free identity
`wilcoxonSignedRank x + 3 * (3 + 1) / 4 = wilcoxonSignedRankPlus x` fails (`0 + 3 ≠ 5 / 2`). -/
theorem exists_fin_three_signedRank_zero_tie_witness :
    ∃ x : Fin 3 → ℝ,
      (∃ i, x i = 0) ∧
      (∃ i j, i ≠ j ∧ |x i| = |x j|) ∧
      wilcoxonSignedRank (-x) = -wilcoxonSignedRank x ∧
      wilcoxonSignedRank x + (3 * (3 + 1) : ℝ) / 4 ≠ wilcoxonSignedRankPlus x ∧
      wilcoxonSignedRank x = 0 ∧
      wilcoxonSignedRankPlus x = 5 / 2 := by
  let x : Fin 3 → ℝ := ![(0 : ℝ), 2, -2]
  have hr0 : sampleRank (fun j : Fin 3 ↦ |x j|) 0 = 1 := by
    simp only [sampleRank_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  have hr1 : sampleRank (fun j : Fin 3 ↦ |x j|) 1 = 5 / 2 := by
    simp only [sampleRank_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  have hr2 : sampleRank (fun j : Fin 3 ↦ |x j|) 2 = 5 / 2 := by
    simp only [sampleRank_def, Finset.card_filter, Fin.sum_univ_three, Fin.isValue]
    norm_num [x]
  have hW : wilcoxonSignedRank x = 0 := by
    rw [wilcoxonSignedRank_def, Fin.sum_univ_three, hr0, hr1, hr2]
    have hs0 : Real.sign (x 0) = 0 := by simp [x]
    rw [hs0, Real.sign_of_pos (by norm_num [x]), Real.sign_of_neg (by norm_num [x])]
    norm_num
  have hWplus : wilcoxonSignedRankPlus x = 5 / 2 := by
    simp only [wilcoxonSignedRankPlus_def, Finset.sum_filter, Fin.sum_univ_three, Fin.isValue]
    rw [hr0, hr1, hr2]
    norm_num [x]
  refine ⟨x, ⟨0, rfl⟩, ⟨1, 2, by decide, by norm_num [x]⟩, wilcoxonSignedRank_neg x, ?_, hW, hWplus⟩
  rw [hW, hWplus]
  norm_num

/-- Non-degenerate stochastic `Fin 3` witness under the product Rademacher law, realizing
`IsSignFlipInvariant`, the exact null laws `wilcoxonNullLaw 3`, `wilcoxonPlusNullLaw 3`, and
`Bin(3, 1 / 2)`, mean `0`, and variance `7 / 2`. -/
theorem exists_fin_three_rademacher_signedRank_null_witness :
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
    let X : (Fin 3 → ℝ) → Fin 3 → ℝ := fun ω i ↦ ((i : ℝ) + 1) * ω i
    IsSignFlipInvariant X P ∧
      HasLaw (fun ω ↦ wilcoxonSignedRank (X ω)) (wilcoxonNullLaw 3) P ∧
      HasLaw (fun ω ↦ wilcoxonSignedRankPlus (X ω)) (wilcoxonPlusNullLaw 3) P ∧
      HasLaw (fun ω ↦ signTestPlus (X ω)) Bin(3, ⟨1 / 2, by norm_num⟩) P ∧
      ∫ ω, wilcoxonSignedRank (X ω) ∂P = 0 ∧
      Var[fun ω ↦ wilcoxonSignedRank (X ω); P] = 7 / 2 := by
  dsimp only
  let P : Measure (Fin 3 → ℝ) :=
    Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
  let X : (Fin 3 → ℝ) → Fin 3 → ℝ := fun ω i ↦ ((i : ℝ) + 1) * ω i
  have hmeas_coord (i : Fin 3) : Measurable (fun ω : Fin 3 → ℝ ↦ X ω i) :=
    (measurable_pi_apply i).const_mul _
  have hX : Measurable X := Measurable.of_eval hmeas_coord
  have hindep : iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ X ω i) P :=
    (iIndepFun_pi (μ := fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ aemeasurable_id)).comp
      (fun i (t : ℝ) ↦ ((i : ℝ) + 1) * t) (fun i ↦ measurable_const_mul _)
  have hsym (i : Fin 3) : P.map (fun ω ↦ -X ω i) = P.map (fun ω ↦ X ω i) := by
    have hcomp1 :
        (fun ω : Fin 3 → ℝ ↦ -X ω i) =
          (fun t : ℝ ↦ ((i : ℝ) + 1) * (-t)) ∘ (fun ω : Fin 3 → ℝ ↦ ω i) := by
      ext ω; simp [X]
    have hcomp2 :
        (fun ω : Fin 3 → ℝ ↦ X ω i) =
          (fun t : ℝ ↦ ((i : ℝ) + 1) * t) ∘ (fun ω : Fin 3 → ℝ ↦ ω i) := rfl
    have heval : P.map (fun ω : Fin 3 → ℝ ↦ ω i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    have hm1 : Measurable (fun t : ℝ ↦ ((i : ℝ) + 1) * (-t)) := measurable_neg.const_mul _
    have hm2 : Measurable (fun t : ℝ ↦ ((i : ℝ) + 1) * t) := measurable_const_mul _
    have hcomp3 :
        (fun t : ℝ ↦ ((i : ℝ) + 1) * (-t)) = (fun t : ℝ ↦ ((i : ℝ) + 1) * t) ∘ Neg.neg := rfl
    rw [hcomp1, hcomp2,
      ← Measure.map_map hm1 (measurable_pi_apply i),
      ← Measure.map_map hm2 (measurable_pi_apply i), heval, hcomp3,
      ← Measure.map_map hm2 measurable_neg,
      TauCeti.Probability.rademacherMeasure_map_neg]
  have hinv : IsSignFlipInvariant X P := isSignFlipInvariant_of_iIndepFun hindep hmeas_coord hsym
  have hae_rad (i : Fin 3) : ∀ᵐ ω ∂P, ω i = -1 ∨ ω i = 1 := by
    have heval : HasLaw (Function.eval i) TauCeti.Probability.rademacherMeasure P :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
    have hpred : Measurable (fun t : ℝ ↦ t = -1 ∨ t = 1) :=
      (measurable_id.eq_const (-1)).or (measurable_id.eq_const 1)
    refine (heval.ae_iff hpred).2 ?_
    rw [TauCeti.Probability.rademacherMeasure_eq]
    simp
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin 3, ω i = -1 ∨ ω i = 1 := ae_all_iff.2 hae_rad
  have hzero : ∀ᵐ ω ∂P, ∀ i : Fin 3, X ω i ≠ 0 := by
    refine hae_all.mono fun ω hω i ↦ ?_
    have hi := hω i
    fin_cases i <;> dsimp [X] at hi ⊢ <;> rcases hi with h | h <;> norm_num [h]
  have habs : ∀ᵐ ω ∂P, ∀ i j : Fin 3, i ≠ j → |X ω i| ≠ |X ω j| := by
    refine hae_all.mono fun ω hω i j hij ↦ ?_
    have hi := hω i
    have hj := hω j
    fin_cases i <;> fin_cases j <;> dsimp [X] at hij hi hj ⊢ <;>
      rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      first | exact absurd rfl hij | norm_num [hi, hj]
  refine ⟨hinv,
    hasLaw_wilcoxonSignedRank_of_isSignFlipInvariant hinv hX hzero habs,
    hasLaw_wilcoxonSignedRankPlus_of_isSignFlipInvariant hinv hX hzero habs,
    hasLaw_signTestPlus_binomial hindep hmeas_coord hsym (fun i ↦ hzero.mono fun _ hω ↦ hω i),
    integral_wilcoxonSignedRank_eq_zero hinv hX, ?_⟩
  rw [variance_wilcoxonSignedRank_of_isSignFlipInvariant hinv hX hzero habs]
  norm_num

end Witnesses

end ProbabilityTheory
