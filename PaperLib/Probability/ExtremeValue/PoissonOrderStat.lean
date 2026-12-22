module

public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Poisson.Tail

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weibull--Poisson Order Statistics and Asymptotic Mark Independence

Weibull--Gamma density identities, finite marked order-statistic extraction via merge-sort,
disjoint-interval characterizations, and an abstract marked Poisson convergence theorem yielding
regularized-gamma limiting distributions for the `k`-th smallest distance and asymptotic
independence of the associated `k`-th mark.

## Main declarations

- `ProbabilityTheory.hasDerivAt_regularizedGamma_pow_four`,
  `ProbabilityTheory.regularizedGamma_pow_four_eq_integral`,
  `ProbabilityTheory.cdf_gammaMeasure_one_pow_four`.
- `ProbabilityTheory.sortedByDist`, `ProbabilityTheory.sortedByDist_def`,
  `ProbabilityTheory.sortedByDist_perm`, `ProbabilityTheory.sortedByDist_pairwise_le`,
  `ProbabilityTheory.sortedByDist_pairwise_lt`,
  `ProbabilityTheory.sortedByDist_eq_of_perm_of_pairwise`, `ProbabilityTheory.kthSmallestDist`,
  `ProbabilityTheory.kthSmallestDist_def`, `ProbabilityTheory.kthSmallestMark`,
  `ProbabilityTheory.kthSmallestMark_def`, `ProbabilityTheory.kthSmallestDist_le_iff`,
  `ProbabilityTheory.rectCount`, `ProbabilityTheory.rectCount_def`,
  `ProbabilityTheory.kthSmallestDist_le_and_kthSmallestMark_mem_iff`.
- `ProbabilityTheory.tendsto_kthSmallestDist_and_kthSmallestMark`,
  `ProbabilityTheory.tendsto_kthSmallestDist_and_kthSmallestMark_of_factorialMoment`,
  `ProbabilityTheory.tendsto_probReal_le_card_one`,
  `ProbabilityTheory.exists_markedWeibullPoissonWitness`.

## References

* Renjie Feng, Dong Yao, *Smallest distances between zeros of Gaussian analytic functions*,
  arXiv:2604.26316 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Weibull--Gamma PDF Integral Identity -/

/-- Derivative of `t ↦ regularizedGamma k (t ^ 4)` for `1 ≤ k` and `0 < x`. -/
theorem hasDerivAt_regularizedGamma_pow_four {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ regularizedGamma k (t ^ 4))
      ((4 * x ^ (4 * k - 1) / ((k - 1)! : ℝ)) * Real.exp (-x ^ 4)) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hasDerivAt_pow 4 x
  have hgam : Real.Gamma (k : ℝ) = ((k - 1)! : ℝ) := by
    rw [← Nat.sub_add_cancel hk, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
      Nat.add_one_sub_one]
  have hpow : (x ^ 4) ^ ((k : ℝ) - 1) * (4 * x ^ 3) = 4 * x ^ (4 * k - 1) := by
    rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one],
      Real.rpow_natCast, ← pow_mul, mul_comm _ (4 * x ^ 3), mul_assoc, ← pow_add,
      show 3 + 4 * (k - 1) = 4 * k - 1 by omega]
  refine ((TauCeti.hasDerivAt_regularizedGamma (Nat.cast_pos.mpr hk)
    (pow_pos hx 4)).comp_of_eq x hinner rfl).congr_deriv ?_
  rw [hgam, div_mul_eq_mul_div, mul_right_comm _ (Real.exp _), hpow]; ring

/-- Integral representation of `regularizedGamma k (x ^ 4)` over `Set.Ioc 0 x`
(`1 ≤ k`, `0 ≤ x`). -/
theorem regularizedGamma_pow_four_eq_integral {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    regularizedGamma k (x ^ 4) =
      ∫ t in Set.Ioc (0 : ℝ) x, (4 * t ^ (4 * k - 1) / ((k - 1)! : ℝ)) * Real.exp (-t ^ 4) := by
  rcases hx.eq_or_lt with rfl | hx_pos; · simp
  let F : ℝ → ℝ := fun t ↦ regularizedGamma k (t ^ 4)
  have hFc : Continuous F := (TauCeti.continuous_regularizedGamma (k : ℝ)).comp (continuous_pow 4)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx_pos (f := F)
    (f' := fun t ↦ (4 * t ^ (4 * k - 1) / ((k - 1)! : ℝ)) * Real.exp (-t ^ 4))
    (fa := F 0) (fb := F x) (fun _ ht ↦ hasDerivAt_regularizedGamma_pow_four hk ht.1)
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
    (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← intervalIntegral.integral_of_le hx_pos.le, hftc]
  simp [F, TauCeti.regularizedGamma_eq_zero_of_nonpos_right]

/-- Connection between `cdf (gammaMeasure k 1) (x ^ 4)` and
`4 * t ^ 3 * gammaPDFReal k 1 (t ^ 4)`. -/
theorem cdf_gammaMeasure_one_pow_four {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    cdf (gammaMeasure k 1) (x ^ 4) =
      ∫ t in Set.Ioc (0 : ℝ) x, 4 * t ^ 3 * gammaPDFReal k 1 (t ^ 4) := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq (Nat.cast_pos.mpr hk) one_pos, one_mul,
    regularizedGamma_pow_four_eq_integral hk hx]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hk (pow_nonneg ht.1.le 4)]
  simp only [one_pow, one_div, one_mul, ← pow_mul]
  rw [show t ^ (4 * k - 1) = t ^ 3 * t ^ (4 * (k - 1)) by
    rw [← pow_add, show 3 + 4 * (k - 1) = 4 * k - 1 by omega], div_eq_mul_inv]; ring

/-! ### 2. Finite Marked Order-Statistic and Mark Extraction -/

/-- Elements of a finite set `E : Finset α` sorted by nondecreasing `d : α → ℝ`. -/
noncomputable def sortedByDist {α : Type*} (E : Finset α) (d : α → ℝ) : List α :=
  E.toList.mergeSort (fun a b ↦ decide (d a ≤ d b))

/-- Definitional unfolding of `ProbabilityTheory.sortedByDist`. -/
lemma sortedByDist_def {α : Type*} (E : Finset α) (d : α → ℝ) :
    sortedByDist E d = E.toList.mergeSort (fun a b ↦ decide (d a ≤ d b)) := rfl

/-- `sortedByDist E d` is a permutation of `E.toList`. -/
theorem sortedByDist_perm {α : Type*} (E : Finset α) (d : α → ℝ) :
    (sortedByDist E d).Perm E.toList := List.mergeSort_perm _ _

/-- Length of `sortedByDist E d` equals `E.card`. -/
@[simp] theorem sortedByDist_length {α : Type*} (E : Finset α) (d : α → ℝ) :
    (sortedByDist E d).length = E.card :=
  (sortedByDist_perm E d).length_eq.trans E.length_toList

/-- `sortedByDist E d` has no duplicate elements. -/
theorem sortedByDist_nodup {α : Type*} (E : Finset α) (d : α → ℝ) :
    (sortedByDist E d).Nodup := (sortedByDist_perm E d).nodup_iff.mpr E.nodup_toList

/-- Membership in `sortedByDist E d` is equivalent to membership in `E`. -/
@[simp] theorem mem_sortedByDist {α : Type*} {E : Finset α} {d : α → ℝ} {a : α} :
    a ∈ sortedByDist E d ↔ a ∈ E := (sortedByDist_perm E d).mem_iff.trans Finset.mem_toList

/-- `sortedByDist E d` is pairwise nondecreasing in `d`. -/
theorem sortedByDist_pairwise_le {α : Type*} (E : Finset α) (d : α → ℝ) :
    (sortedByDist E d).Pairwise (fun a b ↦ d a ≤ d b) :=
  (List.pairwise_mergeSort
    (fun _ _ _ hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by simp [le_total (d a) (d b)]) E.toList).imp of_decide_eq_true

/-- When `d` is injective on `E`, `sortedByDist E d` is pairwise strictly increasing in `d`. -/
theorem sortedByDist_pairwise_lt {α : Type*} {E : Finset α} {d : α → ℝ}
    (hinj : Set.InjOn d E) : (sortedByDist E d).Pairwise (fun a b ↦ d a < d b) :=
  ((sortedByDist_pairwise_le E d).and (sortedByDist_nodup E d)).imp_of_mem
    fun ha hb ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun heq ↦
      hne (hinj (mem_sortedByDist.mp ha) (mem_sortedByDist.mp hb) heq)

/-- Uniqueness of `sortedByDist E d`: when `d` is injective on `E`, any sorted permutation of
`E.toList` coincides with `sortedByDist E d`. -/
theorem sortedByDist_eq_of_perm_of_pairwise {α : Type*} {E : Finset α} {d : α → ℝ}
    {l : List α} (hperm : l.Perm E.toList) (hpair : l.Pairwise (fun a b ↦ d a ≤ d b))
    (hinj : Set.InjOn d E) : l = sortedByDist E d :=
  List.Perm.eq_of_pairwise (fun _ _ ha hb hab hba ↦
    hinj (Finset.mem_toList.mp (hperm.mem_iff.mp ha)) (mem_sortedByDist.mp hb)
      (le_antisymm hab hba))
    hpair (sortedByDist_pairwise_le E d) (hperm.trans (sortedByDist_perm E d).symm)

/-- The `k`-th smallest `d`-value in `E` (`1`-indexed), totalized to `0` when out of bounds. -/
noncomputable def kthSmallestDist {α : Type*} (E : Finset α) (d : α → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ E.card then
    d ((sortedByDist E d)[k - 1]'(by rw [sortedByDist_length]; omega))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.kthSmallestDist`. -/
lemma kthSmallestDist_def {α : Type*} (E : Finset α) (d : α → ℝ) (k : ℕ) :
    kthSmallestDist E d k = if h : 1 ≤ k ∧ k ≤ E.card then
      d ((sortedByDist E d)[k - 1]'(by rw [sortedByDist_length]; omega)) else 0 := rfl

@[simp] theorem kthSmallestDist_zero {α : Type*} (E : Finset α) (d : α → ℝ) :
    kthSmallestDist E d 0 = 0 := by simp [kthSmallestDist]

@[simp] theorem kthSmallestDist_of_lt {α : Type*} {E : Finset α} (d : α → ℝ) {k : ℕ}
    (hk : E.card < k) : kthSmallestDist E d k = 0 :=
  kthSmallestDist_def E d k ▸ dite_eq_right (fun h ↦ by omega)

/-- The mark `m e` of the `k`-th smallest element of `E` (`1`-indexed), totalized to `default`
when out of bounds. -/
noncomputable def kthSmallestMark {α M : Type*} [Inhabited M] (E : Finset α) (d : α → ℝ)
    (m : α → M) (k : ℕ) : M :=
  if h : 1 ≤ k ∧ k ≤ E.card then
    m ((sortedByDist E d)[k - 1]'(by rw [sortedByDist_length]; omega))
  else default

/-- Definitional unfolding of `ProbabilityTheory.kthSmallestMark`. -/
lemma kthSmallestMark_def {α M : Type*} [Inhabited M] (E : Finset α) (d : α → ℝ)
    (m : α → M) (k : ℕ) :
    kthSmallestMark E d m k = if h : 1 ≤ k ∧ k ≤ E.card then
      m ((sortedByDist E d)[k - 1]'(by rw [sortedByDist_length]; omega)) else default := rfl

@[simp] theorem kthSmallestMark_zero {α M : Type*} [Inhabited M] (E : Finset α) (d : α → ℝ)
    (m : α → M) : kthSmallestMark E d m 0 = default := by simp [kthSmallestMark]

@[simp] theorem kthSmallestMark_of_lt {α M : Type*} [Inhabited M] {E : Finset α} (d : α → ℝ)
    (m : α → M) {k : ℕ} (hk : E.card < k) : kthSmallestMark E d m k = default :=
  kthSmallestMark_def E d m k ▸ dite_eq_right (fun h ↦ by omega)

/-- Threshold characterization of the `k`-th smallest distance: for `1 ≤ k ≤ E.card`,
`kthSmallestDist E d k ≤ x ↔ k ≤ (E.filter (fun e ↦ d e ≤ x)).card`. -/
theorem kthSmallestDist_le_iff {α : Type*} {E : Finset α} {d : α → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ E.card) (x : ℝ) :
    kthSmallestDist E d k ≤ x ↔ k ≤ (E.filter (fun e ↦ d e ≤ x)).card := by
  classical
  let l := sortedByDist E d; have hlen : l.length = E.card := sortedByDist_length E d
  have hki : k - 1 < l.length := by rw [hlen]; omega
  have hpair := List.pairwise_iff_getElem.mp (sortedByDist_pairwise_le E d)
  have hcard : (E.filter (fun e ↦ d e ≤ x)).card =
      (l.filter (fun e ↦ decide (d e ≤ x))).length := by
    rw [← List.toFinset_card_of_nodup ((sortedByDist_nodup E d).filter _)]; congr 1; ext e; simp
  rw [kthSmallestDist_def, dite_eq_left ⟨hk1, hk2⟩, hcard]
  change d l[k - 1] ≤ x ↔ k ≤ (l.filter (fun e ↦ decide (d e ≤ x))).length
  refine ⟨fun hle ↦ ?_, fun hle ↦ by_contra fun hlt ↦ ?_⟩
  · have htake : (l.take k).filter (fun e ↦ decide (d e ≤ x)) = l.take k := by
      rw [List.filter_eq_self]; intro a ha; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hj_lt : j < k := by rwa [List.length_take, min_eq_left (hlen.symm ▸ hk2)] at hj
      simp only [decide_eq_true_eq, List.getElem_take]
      rcases (by omega : j ≤ k - 1).eq_or_lt with rfl | hlt' <;>
        [exact hle; exact (hpair j (k - 1) (hj_lt.trans_le (hlen.symm ▸ hk2)) hki hlt').trans hle]
    exact (List.length_take_of_le (hlen.symm ▸ hk2)).symm.trans_le
      (htake ▸ ((List.take_prefix k l).sublist.filter _).length_le)
  · have hlt' : x < d l[k - 1] := lt_of_not_ge hlt
    have hdrop : (l.drop (k - 1)).filter (fun e ↦ decide (d e ≤ x)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [decide_eq_true_eq, not_le, List.getElem_drop]
      rcases eq_or_ne j 0 with rfl | hj0
      · simpa using hlt'
      · rw [List.length_drop] at hj; exact hlt'.trans_le (hpair (k - 1) (k - 1 + j) hki
          (Nat.add_lt_of_lt_sub' hj) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hj0)))
    have hsplit : l.filter (fun e ↦ decide (d e ≤ x)) =
        (l.take (k - 1)).filter (fun e ↦ decide (d e ≤ x)) := by
      conv_lhs => rw [← List.take_append_drop (k - 1) l, List.filter_append, hdrop, List.append_nil]
    have : (l.filter (fun e ↦ decide (d e ≤ x))).length ≤ k - 1 :=
      hsplit ▸ (List.length_filter_le _ _).trans (List.length_take_le _ _)
    omega

/-- Number of elements `e ∈ E` whose `(d e, m e)` pair lies in the rectangle `I ×ˢ U`. -/
noncomputable def rectCount {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (I : Set ℝ) (U : Set M) : ℕ :=
  ∑ e ∈ E, (I ×ˢ U).indicator (1 : ℝ × M → ℕ) (d e, m e)

/-- Definitional unfolding of `ProbabilityTheory.rectCount`. -/
lemma rectCount_def {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M) (I : Set ℝ) (U : Set M) :
    rectCount E d m I U = ∑ e ∈ E, (I ×ˢ U).indicator (1 : ℝ × M → ℕ) (d e, m e) := rfl

/-- Expresses `rectCount E d m I U` as the cardinality of the filtered subset of `E`. -/
lemma rectCount_eq_card_filter {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (I : Set ℝ) (U : Set M) [DecidablePred (fun e ↦ d e ∈ I ∧ m e ∈ U)] :
    rectCount E d m I U = (E.filter (fun e ↦ d e ∈ I ∧ m e ∈ U)).card := by
  rw [rectCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : d e ∈ I ∧ m e ∈ U <;> simp [h]

@[simp] theorem rectCount_empty_left {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (U : Set M) : rectCount E d m ∅ U = 0 := by simp [rectCount]

@[simp] theorem rectCount_empty_right {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (I : Set ℝ) : rectCount E d m I ∅ = 0 := by simp [rectCount]

/-- Upper bound `rectCount E d m I U ≤ E.card`. -/
theorem rectCount_le_card {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (I : Set ℝ) (U : Set M) : rectCount E d m I U ≤ E.card := by
  classical rw [rectCount_eq_card_filter]; exact Finset.card_filter_le _ _

/-- Monotonicity of `rectCount` in the mark set `U`. -/
theorem rectCount_mono_right {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (I : Set ℝ) {U V : Set M} (hUV : U ⊆ V) : rectCount E d m I U ≤ rectCount E d m I V := by
  classical
  simp only [rectCount_eq_card_filter]
  exact Finset.card_le_card fun e he ↦ by
    simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.1, hUV he.2.2⟩

/-- Partition identity `rectCount E d m I U + rectCount E d m I Uᶜ = rectCount E d m I Set.univ`. -/
theorem rectCount_add_compl {α M : Type*} (E : Finset α) (d : α → ℝ) (m : α → M)
    (I : Set ℝ) (U : Set M) :
    rectCount E d m I U + rectCount E d m I Uᶜ = rectCount E d m I Set.univ := by
  classical
  simp only [rectCount_eq_card_filter]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2 h1)]
  congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff,
    Set.mem_univ, and_true]; tauto

private lemma card_filter_lt_getElem_sortedByDist {α : Type*} {E : Finset α} {d : α → ℝ}
    (hinj : Set.InjOn d E) {idx : ℕ} (hidx : idx < (sortedByDist E d).length) :
    (E.filter (fun e ↦ d e < d (sortedByDist E d)[idx])).card = idx := by
  classical
  let l := sortedByDist E d
  have hpair := List.pairwise_iff_getElem.mp (sortedByDist_pairwise_lt hinj)
  have hset : E.filter (fun e ↦ d e < d l[idx]) = (l.take idx).toFinset := by
    ext e; simp only [Finset.mem_filter]; constructor
    · intro ⟨heE, hlt⟩; obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (mem_sortedByDist.mpr heE)
      have hj_lt : j < idx := by_contra fun hij ↦ by
        rcases (not_lt.mp hij).eq_or_lt with rfl | hgt <;>
          [exact lt_irrefl _ (hje ▸ hlt); exact (hje ▸ hlt).asymm (hpair idx j hidx hj hgt)]
      exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
        ⟨j, by rw [List.length_take, min_eq_left hidx.le]; exact hj_lt, by simpa using hje⟩)
    · intro he; obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
      have hj_lt : j < idx := by rw [List.length_take, min_eq_left hidx.le] at hj; exact hj
      have hlj : l[j] = e := by simpa [List.getElem_take] using hje
      exact ⟨mem_sortedByDist.mp (hlj ▸ List.getElem_mem (hj_lt.trans hidx)),
        hlj ▸ hpair j idx (hj_lt.trans hidx) hidx hj_lt⟩
  rw [hset, List.toFinset_card_of_nodup ((sortedByDist_nodup E d).sublist (List.take_sublist _ l)),
    List.length_take_of_le hidx.le]

/-- **Disjoint-interval characterization** of the joint order-statistic and mark event:
when `1 ≤ k ≤ E.card`, `d` is injective and nonnegative on `E`, `I : Fin N → Set ℝ` partitions
`[0, x]` in increasing order, and every `I j` contains at most one element of `E`, the event
`kthSmallestDist E d k ≤ x ∧ kthSmallestMark E d m k ∈ U` holds if and only if there is a
(necessarily unique) interval index `j` preceded by `k - 1` points of `E` and containing one
`U`-marked point of `E`. -/
theorem kthSmallestDist_le_and_kthSmallestMark_mem_iff
    {α M : Type*} [Inhabited M] {E : Finset α} {d : α → ℝ} {m : α → M}
    {k N : ℕ} {x : ℝ} {I : Fin N → Set ℝ} {U : Set M}
    (hk1 : 1 ≤ k) (hk2 : k ≤ E.card) (hinj : Set.InjOn d E) (hnn : ∀ e ∈ E, 0 ≤ d e)
    (hcov : (⋃ j : Fin N, I j) = Set.Icc 0 x)
    (hord : ∀ ⦃i j : Fin N⦄, i < j → ∀ u ∈ I i, ∀ v ∈ I j, u < v)
    (hle1 : ∀ j : Fin N, rectCount E d m (I j) Set.univ ≤ 1) :
    (kthSmallestDist E d k ≤ x ∧ kthSmallestMark E d m k ∈ U) ↔
      ∃ j : Fin N,
        (∑ i ∈ Finset.univ.filter (· < j), rectCount E d m (I i) Set.univ) = k - 1 ∧
          rectCount E d m (I j) U = 1 := by
  classical
  let l := sortedByDist E d; have hki : k - 1 < l.length := by rw [sortedByDist_length]; omega
  let e₀ := l[k - 1]; have he₀E : e₀ ∈ E := mem_sortedByDist.mp (List.getElem_mem hki)
  have hsum_eq j e' (he'E : e' ∈ E) (he'I : d e' ∈ I j) : (E.filter (fun e ↦ d e < d e')).card =
      ∑ i ∈ Finset.univ.filter (· < j), rectCount E d m (I i) Set.univ := by
    have hset : E.filter (fun e ↦ d e < d e') = (Finset.univ.filter (· < j)).biUnion
        (fun i ↦ E.filter (fun e ↦ d e ∈ I i ∧ m e ∈ Set.univ)) := by
      ext e; simp only [Finset.mem_filter]
      refine ⟨fun ⟨heE, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [hcov]; exact ⟨hnn e heE,
          hlt.le.trans (Set.mem_Icc.mp (hcov ▸ Set.mem_iUnion.mpr ⟨j, he'I⟩)).2⟩)
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨heE, hi, trivial⟩⟩
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact hij
        · have hle_one := hle1 i; rw [rectCount_eq_card_filter] at hle_one
          have heq := Finset.card_le_one.mp hle_one e (Finset.mem_filter.mpr ⟨heE, hi, trivial⟩)
            e' (Finset.mem_filter.mpr ⟨he'E, he'I, trivial⟩)
          subst heq; exact absurd hlt (lt_irrefl _)
        · exact absurd (hord hij _ he'I _ hi) hlt.asymm
      · obtain ⟨i, hi, he'⟩ := Finset.mem_biUnion.mp h
        obtain ⟨heE, hiI, _⟩ := Finset.mem_filter.mp he'
        exact ⟨heE, hord (Finset.mem_filter.mp hi).2 _ hiI _ he'I⟩
    rw [hset, Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_filter.mpr
      fun e _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by rcases hne.lt_or_gt with hlt | hgt <;>
        [exact (hord hlt _ h1 _ h2).ne rfl; exact (hord hgt _ h2 _ h1).ne rfl]]
    exact Finset.sum_congr rfl fun i _ ↦ (rectCount_eq_card_filter _ _ _ _ _).symm
  constructor
  · rintro ⟨hxle, hmU⟩
    obtain ⟨j, hjI⟩ := Set.mem_iUnion.mp (by rw [hcov]; exact ⟨hnn e₀ he₀E,
      by simpa [kthSmallestDist_def, hk1, hk2, e₀, l] using hxle⟩)
    refine ⟨j, (hsum_eq j e₀ he₀E hjI).symm.trans (card_filter_lt_getElem_sortedByDist hinj hki),
      le_antisymm ((rectCount_mono_right E d m (I j) (Set.subset_univ U)).trans (hle1 j)) ?_⟩
    rw [rectCount_eq_card_filter]; exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr
      ⟨he₀E, hjI, by simpa [kthSmallestMark_def, hk1, hk2, e₀, l] using hmU⟩⟩
  · rintro ⟨j, hsum, hcnt⟩; rw [rectCount_eq_card_filter] at hcnt
    obtain ⟨e', he'⟩ := Finset.card_pos.mp (hcnt ▸ Nat.zero_lt_one)
    obtain ⟨he'E, he'I, he'U⟩ := Finset.mem_filter.mp he'
    obtain ⟨idx, hidx, hidx_e⟩ := List.mem_iff_getElem.mp (mem_sortedByDist.mpr he'E)
    have hidx_eq : idx = k - 1 := by
      rw [← card_filter_lt_getElem_sortedByDist hinj hidx, hidx_e, hsum_eq j e' he'E he'I, hsum]
    have hl_eq : l[k - 1] = e' := by simpa only [l, ← hidx_eq] using hidx_e
    exact ⟨by simpa [kthSmallestDist_def, hk1, hk2, l] using
        hl_eq ▸ (Set.mem_Icc.mp (hcov ▸ Set.mem_iUnion.mpr ⟨j, he'I⟩)).2,
      by simpa [kthSmallestMark_def, hk1, hk2, l, hl_eq] using he'U⟩

/-! ### 3. Abstract Marked Poisson Convergence and Asymptotic Mark Independence -/

private noncomputable def gridEndpoint (x : ℝ) (N j : ℕ) : ℝ := (j : ℝ) / (N : ℝ) * x

private noncomputable def gridIvl (x : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  if (j : ℕ) = 0 then Set.Icc 0 (gridEndpoint x N 1)
  else Set.Ioc (gridEndpoint x N j) (gridEndpoint x N (j + 1))

private lemma gridIvl_eq_ite (x : ℝ) (N : ℕ) (j : Fin N) :
    gridIvl x N j =
      if decide ((j : ℕ) = 0) then Set.Icc (gridEndpoint x N j) (gridEndpoint x N (j + 1))
      else Set.Ioc (gridEndpoint x N j) (gridEndpoint x N (j + 1)) := by
  by_cases hj : (j : ℕ) = 0 <;> simp [gridIvl, hj, gridEndpoint]

private lemma gridEndpoint_mono_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridEndpoint x N i ≤ gridEndpoint x N j := by
  dsimp only [gridEndpoint]; rcases eq_or_ne N 0 with rfl | hN <;> [simp; gcongr]

private lemma gridEndpoint_lt {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 0 < N) {i j : ℕ}
    (hij : i < j) : gridEndpoint x N i < gridEndpoint x N j :=
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hN)) hx

private lemma gridIvl_cover {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, gridIvl x N j) = Set.Icc 0 x := by
  ext y; simp only [Set.mem_iUnion, Set.mem_Icc]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; constructor
  · rintro ⟨j, hj⟩; rw [gridIvl] at hj; split_ifs at hj
    · exact ⟨hj.1, hj.2.trans (by simpa [gridEndpoint, hNne] using gridEndpoint_mono_le hx.le N hN)⟩
    · exact ⟨le_trans (by dsimp only [gridEndpoint]; positivity) hj.1.le, hj.2.trans (by
        simpa [gridEndpoint, hNne] using gridEndpoint_mono_le hx.le N (Nat.succ_le_of_lt j.isLt))⟩
  · rintro ⟨hy0, hyx⟩; by_cases hy1 : y ≤ gridEndpoint x N 1
    · exact ⟨⟨0, hN⟩, by simpa [gridIvl] using ⟨hy0, hy1⟩⟩
    · push Not at hy1; let S := (Finset.range N).filter (fun j ↦ gridEndpoint x N j < y)
      have h1N : 1 < N := by_contra fun _ ↦ by
        have : N = 1 := by omega
        subst this; simp [gridEndpoint] at hy1; linarith
      have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1N, hy1⟩
      let j := S.max' ⟨1, h1S⟩; have hjS := Finset.max'_mem S ⟨1, h1S⟩
      have hgj1 : y ≤ gridEndpoint x N (j + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1))
          with hEq | hlt
        · rw [gridEndpoint, show j + 1 = N from hEq]; simpa [hNne] using hyx
        · exact by_contra fun hlt_y ↦ absurd (Finset.le_max' S (j + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hlt, lt_of_not_ge hlt_y⟩)) (by omega)
      refine ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hjS).1⟩, ?_⟩
      dsimp only [gridIvl]; split_ifs with hj0
      · exact absurd hj0 (Nat.ne_of_gt (Finset.le_max' S 1 h1S))
      · exact ⟨(Finset.mem_filter.mp hjS).2, hgj1⟩

private lemma gridIvl_ordered {x : ℝ} (hx : 0 < x) {N : ℕ} :
    ∀ ⦃i j : Fin N⦄, i < j → ∀ u ∈ gridIvl x N i, ∀ v ∈ gridIvl x N j, u < v := by
  intro i j hij u hu v hv
  have hi_le : u ≤ gridEndpoint x N (i + 1) := by
    rw [gridIvl] at hu; split_ifs at hu with hi0 <;> [simpa [hi0] using hu.2; exact hu.2]
  have hj_lt : gridEndpoint x N j < v := by
    rw [gridIvl] at hv; split_ifs at hv with hj0
    · exact absurd hj0 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij))
    · exact hv.1
  exact lt_of_le_of_lt (hi_le.trans (gridEndpoint_mono_le hx.le N (Nat.succ_le_of_lt hij))) hj_lt

private lemma gridIvl_disjoint {x : ℝ} (hx : 0 < x) {N : ℕ} :
    Pairwise (fun i j : Fin N ↦ Disjoint (gridIvl x N i) (gridIvl x N j)) := fun i j hij ↦
  Set.disjoint_left.mpr fun u hui huj ↦ by rcases hij.lt_or_gt with hlt | hgt <;>
    [exact (gridIvl_ordered hx hlt u hui u huj).false;
     exact (gridIvl_ordered hx hgt u huj u hui).false]

private lemma poissonMeasure_real_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {m | 2 ≤ m} ≤ (r : ℝ) ^ 2 := by
  rw [show {m : ℕ | 2 ≤ m} = ({0} ∪ {1} : Set ℕ)ᶜ from by ext; simp; omega,
    probReal_compl_eq_one_sub .of_discrete, measureReal_union (by simp) .of_discrete,
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  linarith [Real.add_one_le_exp (-(r : ℝ)), mul_nonneg r.coe_nonneg
    (sub_nonneg.mpr (by linarith [Real.add_one_le_exp (-(r : ℝ))] : (1 : ℝ) - r ≤ Real.exp (-r)))]

private lemma poissonMeasure_real_singleton_one (r : ℝ≥0) :
    (poissonMeasure r).real {1} = (r : ℝ) * Real.exp (-(r : ℝ)) := by
  rw [poissonMeasure_real_singleton]; simp [mul_comm]

private lemma symm_diff_probReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S₁ S₂ Ebad : Set Ω} (hsub : ∀ ω, ω ∉ Ebad → (ω ∈ S₁ ↔ ω ∈ S₂)) :
    |P.real S₁ - P.real S₂| ≤ P.real Ebad := by
  have hle {A B : Set Ω} (h : ∀ ω, ω ∉ Ebad → (ω ∈ A → ω ∈ B)) :
      P.real A ≤ P.real B + P.real Ebad := (measureReal_mono fun ω ha ↦ by
    by_cases he : ω ∈ Ebad <;> [exact Or.inr he; exact Or.inl (h ω he ha)]).trans
    (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith [hle fun ω he ↦ (hsub ω he).mpr],
    by linarith [hle fun ω he ↦ (hsub ω he).mp]⟩

private lemma tendsto_one_sub_regularizedGamma_atTop {Λr : ℝ → ℝ≥0}
    (hΛ_top : Tendsto Λr atTop atTop) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun y : ℝ ↦ 1 - regularizedGamma k (Λr y)) atTop (𝓝 0) := by
  have hΛ_coe : Tendsto (fun y ↦ (Λr y : ℝ)) atTop atTop := Filter.tendsto_atTop.mpr fun b ↦
    (hΛ_top.eventually (Filter.eventually_ge_atTop b.toNNReal)).mono fun y hy ↦
      (le_max_left b 0).trans (by simpa [Real.coe_toNNReal'] using NNReal.coe_le_coe.mpr hy)
  simpa only [sub_self, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((TauCeti.tendsto_regularizedGamma_atTop (Nat.cast_pos.mpr hk)).comp hΛ_coe)

private abbrev RectMeasHyp {M : Type*} [MeasurableSpace M] {α : ℕ → Type*}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (E : ∀ n, Ω n → Finset (α n))
    (d : ∀ n, Ω n → α n → ℝ) (m : ∀ n, Ω n → α n → M) : Prop :=
  ∀ n (lc : Bool) {a b : ℝ}, (lc = true → a = 0) → 0 ≤ a → a < b → ∀ {U : Set M}, MeasurableSet U →
    Measurable (fun ω ↦ rectCount (E n ω) (d n ω) (m n ω)
      (if lc then Set.Icc a b else Set.Ioc a b) U)

private abbrev JointPoissonHyp {M : Type*} [MeasurableSpace M] (μM : Measure M)
    (Λr : ℝ → ℝ≥0) {α : ℕ → Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (E : ∀ n, Ω n → Finset (α n))
    (d : ∀ n, Ω n → α n → ℝ) (m : ∀ n, Ω n → α n → M) : Prop :=
  ∀ (r : ℕ) (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set M),
    (∀ j, lc j = true → a j = 0) → (∀ j, 0 ≤ a j ∧ a j < b j) → (∀ j, MeasurableSet (U j)) →
    Pairwise (fun i j ↦ Disjoint
      ((if lc i then Set.Icc (a i) (b i) else Set.Ioc (a i) (b i)) ×ˢ U i)
      ((if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ×ˢ U j)) →
    ∀ q : Fin r → ℕ, Tendsto (fun n ↦ (P n).real {ω | ∀ j : Fin r, rectCount (E n ω) (d n ω)
      (m n ω) (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) = q j})
      atTop (𝓝 (∏ j : Fin r, (poissonMeasure ((Λr (b j) - Λr (a j)) *
        ⟨μM.real (U j), measureReal_nonneg⟩)).real {q j}))

section AbstractConvergence

variable {M : Type*} [MeasurableSpace M] {μM : Measure M} [IsProbabilityMeasure μM]
  {Λr : ℝ → ℝ≥0} {α : ℕ → Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {E : ∀ n, Ω n → Finset (α n)} {d : ∀ n, Ω n → α n → ℝ} {m : ∀ n, Ω n → α n → M}

private lemma nnreal_mul_probReal_univ (c : ℝ≥0) :
    c * ⟨μM.real Set.univ, measureReal_nonneg⟩ = c :=
  NNReal.eq (by change (c : ℝ) * μM.real Set.univ = c; rw [probReal_univ, mul_one])

private lemma measurable_rectCount_gridIvl (hmeas : RectMeasHyp E d m)
    {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) (n : ℕ) (i : Fin N)
    {V : Set M} (hV : MeasurableSet V) :
    Measurable (fun ω ↦ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) V) := by
  simpa only [gridIvl_eq_ite] using hmeas n (decide ((i : ℕ) = 0))
    (fun hi ↦ by simp [gridEndpoint, decide_eq_true_eq.mp hi])
    (by dsimp only [gridEndpoint]; positivity) (gridEndpoint_lt hx hN (lt_add_one _)) hV

omit [∀ n, IsProbabilityMeasure (P n)] in
private lemma tendsto_rectCount_univ (hpois : JointPoissonHyp μM Λr P E d m)
    (lc : Bool) (a b : ℝ) (hlc : lc = true → a = 0) (ha : 0 ≤ a) (hab : a < b) (q : ℕ) :
    Tendsto (fun n ↦ (P n).real {ω | rectCount (E n ω) (d n ω) (m n ω)
      (if lc then Set.Icc a b else Set.Ioc a b) Set.univ = q}) atTop
      (𝓝 ((poissonMeasure (Λr b - Λr a)).real {q})) := by
  have hp := hpois 1 (fun _ ↦ lc) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ Set.univ)
    (fun _ ↦ hlc) (fun _ ↦ ⟨ha, hab⟩) (fun _ ↦ .univ)
    (fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl) hij) (fun _ ↦ q)
  simp only [Fin.forall_fin_one, Fin.prod_univ_one, nnreal_mul_probReal_univ] at hp; exact hp

private lemma tendsto_probReal_rectCount_lt
    (hΛ_zero : Λr 0 = 0) (hmeas : RectMeasHyp E d m) (hpois : JointPoissonHyp μM Λr P E d m)
    {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n ↦ (P n).real {ω | rectCount (E n ω) (d n ω) (m n ω)
      (Set.Icc 0 y) Set.univ < k}) atTop (𝓝 (1 - regularizedGamma k (Λr y))) := by
  let Z n ω := rectCount (E n ω) (d n ω) (m n ω) (Set.Icc 0 y) Set.univ
  have hsum_n n :
      (P n).real {ω | Z n ω < k} = ∑ q ∈ Finset.range k, (P n).real {ω | Z n ω = q} := by
    rw [show {ω | Z n ω < k} = ⋃ q ∈ Finset.range k, {ω | Z n ω = q} from by ext; simp]
    exact measureReal_biUnion_finset (s := Finset.range k)
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2))
      fun q _ ↦ (hmeas n true (fun _ ↦ rfl) le_rfl hy .univ) (.singleton q)
  rw [show 1 - regularizedGamma k (Λr y) = ∑ q ∈ Finset.range k, (poissonMeasure (Λr y)).real {q}
    from by rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hk).symm,
      ← TauCeti.Probability.poissonMeasure_real_Iic (Λr y) (k - 1),
      ← show (Finset.range k : Set ℕ) = Set.Iic (k - 1) from by ext m; simp; omega,
      ← sum_measureReal_singleton]]
  refine (tendsto_finsetSum (Finset.range k) fun q _ ↦ ?_).congr fun n ↦ (hsum_n n).symm
  simpa only [↓reduceIte, hΛ_zero, tsub_zero] using
    tendsto_rectCount_univ hpois true 0 y (fun _ ↦ rfl) le_rfl hy q

private lemma tendsto_probReal_card_lt_zero
    (hΛ_zero : Λr 0 = 0) (hΛ_top : Tendsto Λr atTop atTop)
    (hmeas : RectMeasHyp E d m) (hpois : JointPoissonHyp μM Λr P E d m) (k : ℕ) :
    Tendsto (fun n ↦ (P n).real {ω | (E n ω).card < k}) atTop (𝓝 0) := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨y, hy0, hy_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_one_sub_regularizedGamma_atTop hΛ_top hk).eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < ε / 2)))).exists
  filter_upwards [(tendsto_probReal_rectCount_lt (M := M) (μM := μM) (Λr := Λr) hΛ_zero hmeas
    hpois hk hy0).eventually (Iio_mem_nhds (Set.mem_Iio.mp hy_lt))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono fun ω hω ↦ (rectCount_le_card (E n ω) (d n ω) (m n ω)
    (Set.Icc 0 y) Set.univ).trans_lt hω).trans_lt hn).trans (half_lt_self hε)

private lemma tendsto_kthSmallestDist_aux
    (hΛ_zero : Λr 0 = 0) (hΛ_top : Tendsto Λr atTop atTop)
    (hreg : ∀ n, ∀ᵐ ω ∂(P n), Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e)
    (hmeas : RectMeasHyp E d m) (hpois : JointPoissonHyp μM Λr P E d m)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x}) atTop
      (𝓝 (regularizedGamma k (Λr x))) := by
  let Z n ω := rectCount (E n ω) (d n ω) (m n ω) (Set.Icc 0 x) Set.univ
  have hZ_ge : Tendsto (fun n ↦ (P n).real {ω | k ≤ Z n ω}) atTop
      (𝓝 (regularizedGamma k (Λr x))) := by
    have hcomp n : (P n).real {ω | k ≤ Z n ω} = 1 - (P n).real {ω | Z n ω < k} := by
      have hmZ : Measurable (Z n) := by
        simpa only [↓reduceIte] using hmeas n true (fun _ ↦ rfl) le_rfl hx .univ
      have h1 := probReal_compl_eq_one_sub (μ := P n) (hmZ (measurableSet_Ici (a := k)))
      rw [show ((Z n) ⁻¹' Set.Ici k)ᶜ = {ω | Z n ω < k} from by ext; simp] at h1
      change (P n).real (Z n ⁻¹' Set.Ici k) = _; linarith
    simp_rw [hcomp]; simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_probReal_rectCount_lt (M := M) (μM := μM) (Λr := Λr) hΛ_zero hmeas hpois hk hx)
  have hdiff n : |(P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x} -
      (P n).real {ω | k ≤ Z n ω}| ≤ (P n).real {ω | (E n ω).card < k} := by
    let N0 : Set (Ω n) := {ω | ¬ (Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e)}
    have hN0 : (P n).real N0 = 0 := by rw [measureReal_def, ae_iff.mp (hreg n), ENNReal.toReal_zero]
    refine (symm_diff_probReal_le (Ebad := {ω | (E n ω).card < k} ∪ N0) fun ω hω ↦ ?_).trans
      ((measureReal_union_le _ _).trans (by rw [hN0, add_zero]))
    simp only [N0, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not] at hω
    simp only [Set.mem_ofPred_eq]; rw [kthSmallestDist_le_iff hk hω.1 x]
    classical
    simp only [Z, rectCount_eq_card_filter, Set.mem_Icc, Set.mem_univ, and_true]
    exact ⟨fun h ↦ h.trans (Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp he).1, hω.2.2 _ (Finset.mem_filter.mp he).1,
          (Finset.mem_filter.mp he).2⟩),
      fun h ↦ h.trans (Finset.card_le_card fun e he ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hZ_ge) (ε / 2) (by positivity),
    (Metric.tendsto_nhds.mp (tendsto_probReal_card_lt_zero (M := M) (μM := μM) (Λr := Λr)
      hΛ_zero hΛ_top hmeas hpois k)) (ε / 2) (by positivity)] with n hn1 hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn2; rw [Real.dist_eq] at hn1 ⊢
  linarith [abs_sub_le ((P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x})
    ((P n).real {ω | k ≤ Z n ω}) (regularizedGamma k (Λr x)), hdiff n]

private lemma grid_evS_partition {k N : ℕ} {c : Fin N → ℕ} {cU cUc : ℕ} {j : Fin N} :
    ((∀ i : Fin N, i < j → c i ≤ 1) ∧
      (∑ i ∈ Finset.univ.filter (· < j), c i) = k - 1 ∧ cU = 1 ∧ cUc = 0) ↔
    ∃ S ∈ (Finset.univ.filter (· < j)).powersetCard (k - 1),
      (∀ t : Fin j.val, c ⟨t.val, t.isLt.trans j.isLt⟩ =
          if ⟨t.val, t.isLt.trans j.isLt⟩ ∈ S then 1 else 0) ∧
      cU = 1 ∧ cUc = 0 := by
  let pre := Finset.univ.filter (· < j); constructor
  · rintro ⟨hle, hsum, h1, h0⟩; let S := pre.filter (fun i ↦ c i = 1)
    have hsub {i : Fin N} (hi : i ∈ pre) : c i = if i ∈ S then 1 else 0 := by
      have := hle i (Finset.mem_filter.mp hi).2
      by_cases hc1 : c i = 1 <;> [simp [S, hi, hc1]; simp [S, show c i = 0 by omega]]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩, fun t ↦
      hsub (Finset.mem_filter.mpr ⟨mem_univ _, t.isLt⟩), h1, h0⟩
    rw [Finset.sum_congr rfl fun _ hi ↦ hsub hi, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsum; exact_mod_cast hsum
  · rintro ⟨S, hS, hω, h1, h0⟩; obtain ⟨hSpre, hScard⟩ := Finset.mem_powersetCard.mp hS
    refine ⟨fun i hij ↦ by rw [hω ⟨i.val, hij⟩]; split_ifs <;> omega, ?_, h1, h0⟩
    rw [show ∑ i ∈ pre, c i = ∑ i ∈ pre, if i ∈ S then 1 else 0 from Finset.sum_congr rfl
        fun i hi ↦ by simpa only [Fin.eta] using hω ⟨i.val, (Finset.mem_filter.mp hi).2⟩,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSpre, Finset.sum_const, smul_eq_mul,
      mul_one, hScard]

private def gridEv {M α Ω : Type*} (E : Ω → Finset α) (d : Ω → α → ℝ) (m : Ω → α → M)
    {N : ℕ} (k : ℕ) (x : ℝ) (V : Set M) (j : Fin N) : Set Ω :=
  {ω | (∀ i : Fin N, i < j → rectCount (E ω) (d ω) (m ω) (gridIvl x N i) Set.univ ≤ 1) ∧
    (∑ i ∈ Finset.univ.filter (· < j),
      rectCount (E ω) (d ω) (m ω) (gridIvl x N i) Set.univ) = k - 1 ∧
    rectCount (E ω) (d ω) (m ω) (gridIvl x N j) V = 1 ∧
    rectCount (E ω) (d ω) (m ω) (gridIvl x N j) Vᶜ = 0}

private def gridEvS {M α Ω : Type*} (E : Ω → Finset α) (d : Ω → α → ℝ) (m : Ω → α → M)
    {N : ℕ} (x : ℝ) (V : Set M) (j : Fin N) (S : Finset (Fin N)) : Set Ω :=
  {ω | (∀ t : Fin j.val, rectCount (E ω) (d ω) (m ω)
      (gridIvl x N ⟨t.val, t.isLt.trans j.isLt⟩) Set.univ =
        if ⟨t.val, t.isLt.trans j.isLt⟩ ∈ S then 1 else 0) ∧
    rectCount (E ω) (d ω) (m ω) (gridIvl x N j) V = 1 ∧
    rectCount (E ω) (d ω) (m ω) (gridIvl x N j) Vᶜ = 0}

private noncomputable def gridLimTerm (Λr : ℝ → ℝ≥0) {N : ℕ} (k : ℕ) (x : ℝ) (j : Fin N) : ℝ :=
  let lam : Fin N → ℝ≥0 := fun i ↦ Λr (gridEndpoint x N (i + 1)) - Λr (gridEndpoint x N i)
  ∑ S ∈ (Finset.univ.filter (· < j)).powersetCard (k - 1),
    (∏ i ∈ S, (lam i : ℝ) * Real.exp (-(lam i : ℝ))) *
      (∏ i ∈ Finset.univ.filter (· < j) \ S, Real.exp (-(lam i : ℝ))) *
      ((lam j : ℝ) * Real.exp (-(lam j : ℝ)))

private lemma measurableSet_gridEv (hmeas : RectMeasHyp E d m)
    {k N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) {V : Set M} (hV : MeasurableSet V)
    (j : Fin N) (n : ℕ) : MeasurableSet (gridEv (E n) (d n) (m n) k x V j) := by
  have hm i {W : Set M} (hW : MeasurableSet W) := measurable_rectCount_gridIvl hmeas hN hx n i hW
  rw [show gridEv (E n) (d n) (m n) k x V j = (⋂ i : Fin N, ⋂ (hij : i < j),
        {ω | rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ ≤ 1}) ∩
      (((fun ω ↦ ∑ i ∈ Finset.univ.filter (· < j),
        rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ) ⁻¹' {k - 1}) ∩
      (((fun ω ↦ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N j) V) ⁻¹' {1}) ∩
        ((fun ω ↦ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N j) Vᶜ) ⁻¹' {0}))) from by
    ext; simp [gridEv]]
  exact .inter (.iInter fun i ↦ .iInter fun _ ↦ (hm i .univ) measurableSet_Iic)
    (.inter ((Finset.measurable_sum _ fun i _ ↦ hm i .univ) (.singleton _))
      (.inter ((hm j hV) (.singleton 1)) ((hm j hV.compl) (.singleton 0))))

private lemma pairwise_disjoint_gridEv {M α Ω : Type*} (E : Ω → Finset α) (d : Ω → α → ℝ)
    (m : Ω → α → M) {k N : ℕ} (x : ℝ) (V : Set M) :
    Pairwise (fun j₁ j₂ : Fin N ↦ Disjoint (gridEv E d m k x V j₁) (gridEv E d m k x V j₂)) := by
  have hle {a b : Fin N} (hab : a < b) {ω : Ω}
      (ha : ω ∈ gridEv E d m k x V a) (hb : ω ∈ gridEv E d m k x V b) : False := by
    have hs := Finset.sum_le_sum_of_subset
      (f := fun i ↦ rectCount (E ω) (d ω) (m ω) (gridIvl x N i) Set.univ)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          [exact hab; exact (Finset.mem_filter.mp hi').2.trans hab]⟩ :
        insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b))
    rw [Finset.sum_insert (by simp)] at hs
    have htot := rectCount_add_compl (E ω) (d ω) (m ω) (gridIvl x N a) V
    have h1 := ha.2.1; have h2 := hb.2.1; rw [ha.2.2.1, ha.2.2.2] at htot; omega
  intro j₁ j₂ hne; rw [Set.disjoint_left]; intro ω h1 h2
  rcases hne.lt_or_gt with hlt | hgt <;> [exact hle hlt h1 h2; exact hle hgt h2 h1]

omit [∀ n, IsProbabilityMeasure (P n)] in
private lemma tendsto_grid_evS
    (hpois : JointPoissonHyp μM Λr P E d m)
    {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) {U : Set M} (hU : MeasurableSet U)
    (j : Fin N) (S : Finset (Fin N)) (hS_sub : S ⊆ Finset.univ.filter (· < j)) :
    let lam : Fin N → ℝ≥0 := fun i ↦ Λr (gridEndpoint x N (i + 1)) - Λr (gridEndpoint x N i)
    Tendsto (fun n ↦ (P n).real (gridEvS (E n) (d n) (m n) x U j S)) atTop
      (𝓝 (μM.real U * ((∏ i ∈ S, (lam i : ℝ) * Real.exp (-(lam i : ℝ))) *
        (∏ i ∈ Finset.univ.filter (· < j) \ S, Real.exp (-(lam i : ℝ))) *
        ((lam j : ℝ) * Real.exp (-(lam j : ℝ)))))) := by
  classical
  intro lam; let pre := Finset.univ.filter (· < j)
  let idx (t : Fin j.val) : Fin N := ⟨t.val, t.isLt.trans j.isLt⟩
  have hidx_inj : Function.Injective idx := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let eqv := (Fintype.equivFin (Fin j.val ⊕ Bool)).symm; let r := Fintype.card (Fin j.val ⊕ Bool)
  let coord : Fin j.val ⊕ Bool → Fin N := fun | .inl t => idx t | .inr _ => j
  let Vset : Fin j.val ⊕ Bool → Set M := fun | .inl _ => Set.univ | .inr c => if c then U else Uᶜ
  let qval : Fin j.val ⊕ Bool → ℕ :=
    fun | .inl t => if idx t ∈ S then 1 else 0 | .inr c => if c then 1 else 0
  have hp := hpois r (fun u ↦ decide ((coord (eqv u) : ℕ) = 0))
    (fun u ↦ gridEndpoint x N (coord (eqv u)))
    (fun u ↦ gridEndpoint x N ((coord (eqv u) : ℕ) + 1)) (fun u ↦ Vset (eqv u))
    (fun u hu ↦ by simp [gridEndpoint, decide_eq_true_eq.mp hu])
    (fun u ↦ ⟨by dsimp only [gridEndpoint]; positivity, gridEndpoint_lt hx hN (lt_add_one _)⟩)
    (fun u ↦ by rcases eqv u with _ | c <;> [exact .univ; cases c <;> simp [Vset, hU, hU.compl]])
    (fun u₁ u₂ hne ↦ by
      dsimp only; simp_rw [← gridIvl_eq_ite]; have hne' := eqv.injective.ne hne
      cases h1 : eqv u₁ <;> cases h2 : eqv u₂
      · exact Set.disjoint_prod.mpr (.inl (gridIvl_disjoint hx
          (hidx_inj.ne fun h ↦ hne' (h1.trans (h ▸ h2.symm)))))
      · exact Set.disjoint_prod.mpr (.inl (gridIvl_disjoint hx (Fin.ne_of_lt (‹Fin j.val›).isLt)))
      · exact Set.disjoint_prod.mpr (.inl (gridIvl_disjoint hx (Fin.ne_of_gt (‹Fin j.val›).isLt)))
      · rename_i c₁ c₂; have hc : c₁ ≠ c₂ := fun h ↦ hne' (h1.trans (h ▸ h2.symm))
        cases c₁ <;> cases c₂ <;> first | exact absurd rfl hc |
          exact Set.disjoint_prod.mpr (.inr disjoint_compl_left) |
          exact Set.disjoint_prod.mpr (.inr disjoint_compl_right))
    (fun u ↦ qval (eqv u))
  have hev_congr n : {ω | ∀ u : Fin r, rectCount (E n ω) (d n ω) (m n ω)
      (if decide ((coord (eqv u) : ℕ) = 0) then
        Set.Icc (gridEndpoint x N (coord (eqv u))) (gridEndpoint x N ((coord (eqv u) : ℕ) + 1))
      else Set.Ioc (gridEndpoint x N (coord (eqv u))) (gridEndpoint x N ((coord (eqv u) : ℕ) + 1)))
      (Vset (eqv u)) = qval (eqv u)} = gridEvS (E n) (d n) (m n) x U j S := by
    ext ω; simp only [Set.mem_ofPred_eq, gridEvS]; rw [eqv.forall_congr_left]
    simp_rw [← gridIvl_eq_ite, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ ⟨fun t ↦ h (.inl t), h (.inr true), h (.inr false)⟩, fun ⟨h1, h2, h3⟩ s ↦ by
      rcases s with t | c <;> [exact h1 t; cases c <;> [exact h3; exact h2]]⟩
  let f s : ℝ := (poissonMeasure ((Λr (gridEndpoint x N ((coord s : ℕ) + 1)) -
    Λr (gridEndpoint x N (coord s))) * ⟨μM.real (Vset s), measureReal_nonneg⟩)).real {qval s}
  have hp_lim : (∏ u : Fin r, f (eqv u)) = μM.real U *
      ((∏ i ∈ S, (lam i : ℝ) * Real.exp (-(lam i : ℝ))) *
        (∏ i ∈ pre \ S, Real.exp (-(lam i : ℝ))) * ((lam j : ℝ) * Real.exp (-(lam j : ℝ)))) := by
    rw [Equiv.prod_comp eqv f, Fintype.prod_sum_type, Fintype.prod_bool]
    have hinl : (∏ t : Fin j.val, f (.inl t)) = (∏ i ∈ S, (lam i : ℝ) * Real.exp (-(lam i : ℝ))) *
          (∏ i ∈ pre \ S, Real.exp (-(lam i : ℝ))) := by
      have hterm t : f (.inl t) = if idx t ∈ S then
          (lam (idx t) : ℝ) * Real.exp (-(lam (idx t) : ℝ))
          else Real.exp (-(lam (idx t) : ℝ)) := by
        simp only [f, coord, Vset, qval, nnreal_mul_probReal_univ]
        change (poissonMeasure (lam (idx t))).real {if idx t ∈ S then 1 else 0} = _
        split_ifs <;> [exact poissonMeasure_real_singleton_one _;
          exact TauCeti.Probability.poissonMeasure_real_singleton_zero _]
      simp_rw [hterm]
      rw [← Finset.prod_image (f := fun i ↦ if i ∈ S then
          (lam i : ℝ) * Real.exp (-(lam i : ℝ)) else Real.exp (-(lam i : ℝ)))
        (fun _ _ _ _ h ↦ hidx_inj h), ← show pre = Finset.image idx Finset.univ from by
          ext i; simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hij ↦ ⟨⟨i.val, hij⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩,
        ← Finset.prod_sdiff hS_sub, mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [hi])
        (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2])
    let pM : ℝ≥0 := ⟨μM.real U, measureReal_nonneg⟩
    let pMc : ℝ≥0 := ⟨μM.real Uᶜ, measureReal_nonneg⟩
    have hinr : f (.inr true) * f (.inr false) =
        μM.real U * ((lam j : ℝ) * Real.exp (-(lam j : ℝ))) := by
      simp only [f, coord, Vset, qval, ↓reduceIte, Bool.false_eq_true]
      rw [poissonMeasure_real_singleton_one, TauCeti.Probability.poissonMeasure_real_singleton_zero]
      change ((lam j * pM : ℝ≥0) : ℝ) * Real.exp (-((lam j * pM : ℝ≥0) : ℝ)) *
        Real.exp (-((lam j * pMc : ℝ≥0) : ℝ)) = _
      simp only [NNReal.coe_mul, mul_assoc ((lam j : ℝ) * (pM : ℝ)), ← Real.exp_add]
      have hp_add : (pM : ℝ) + (pMc : ℝ) = 1 := by
        change μM.real U + μM.real Uᶜ = 1; rw [probReal_compl_eq_one_sub hU]; ring
      rw [show -(↑(lam j) * (pM : ℝ)) + -(↑(lam j) * (pMc : ℝ)) = -(lam j : ℝ) by
        linear_combination -(lam j : ℝ) * hp_add]
      change (lam j : ℝ) * μM.real U * Real.exp (-(lam j : ℝ)) = _; ring
    rw [hinl, hinr]; ring
  simp_rw [hev_congr] at hp; exact hp_lim ▸ hp

private lemma tendsto_grid_mark_event (hmeas : RectMeasHyp E d m)
    (hpois : JointPoissonHyp μM Λr P E d m) {k N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x)
    {U : Set M} (hU : MeasurableSet U) (j : Fin N) :
    Tendsto (fun n ↦ (P n).real (gridEv (E n) (d n) (m n) k x U j)) atTop
      (𝓝 (μM.real U * gridLimTerm Λr k x j)) := by
  classical
  let pre := Finset.univ.filter (· < j); let idx (t : Fin j.val) : Fin N :=
      ⟨t.val, t.isLt.trans j.isLt⟩
  have hevS_meas S n : MeasurableSet (gridEvS (E n) (d n) (m n) x U j S) := by
    have hm i {W : Set M} (hW : MeasurableSet W) := measurable_rectCount_gridIvl hmeas hN hx n i hW
    rw [show gridEvS (E n) (d n) (m n) x U j S = (⋂ t : Fin j.val, (fun ω ↦ rectCount (E n ω)
        (d n ω) (m n ω) (gridIvl x N (idx t)) Set.univ) ⁻¹' {if idx t ∈ S then 1 else 0}) ∩
      (((fun ω ↦ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N j) U) ⁻¹' {1}) ∩
        ((fun ω ↦ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N j) Uᶜ) ⁻¹' {0})) from by
      ext; simp [gridEvS, idx]]
    exact .inter (.iInter fun t ↦ (hm (idx t) .univ) (.singleton _))
      (.inter ((hm j hU) (.singleton 1)) ((hm j hU.compl) (.singleton 0)))
  have hevS_disj n : ∀ S₁ ∈ pre.powersetCard (k - 1), ∀ S₂ ∈ pre.powersetCard (k - 1),
      S₁ ≠ S₂ → Disjoint (gridEvS (E n) (d n) (m n) x U j S₁)
        (gridEvS (E n) (d n) (m n) x U j S₂) := by
    intro S₁ hS₁ S₂ hS₂ hne; rw [Set.disjoint_left]; intro ω h1 h2
    obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr hne
    rcases Finset.mem_symmDiff.mp hi with ⟨hi1, hi2⟩ | ⟨hi2, hi1⟩ <;>
      [have hij := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₁).1 hi1)).2;
       have hij := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₂).1 hi2)).2] <;>
      · have h1t := h1.1 ⟨i.val, hij⟩; have h2t := h2.1 ⟨i.val, hij⟩
        simp only [hi1, hi2, ↓reduceIte] at h1t h2t
        first | exact one_ne_zero (h1t.symm.trans h2t) | exact zero_ne_one (h1t.symm.trans h2t)
  have hsum_n n : (P n).real (gridEv (E n) (d n) (m n) k x U j) =
      ∑ S ∈ pre.powersetCard (k - 1), (P n).real (gridEvS (E n) (d n) (m n) x U j S) := by
    rw [show gridEv (E n) (d n) (m n) k x U j = ⋃ S ∈ pre.powersetCard (k - 1),
      gridEvS (E n) (d n) (m n) x U j S from by
      ext; simp only [gridEv, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, gridEvS]
      exact grid_evS_partition]
    exact measureReal_biUnion_finset (hevS_disj n) fun S _ ↦ hevS_meas S n
  dsimp only [gridLimTerm]; rw [Finset.mul_sum]; simp_rw [hsum_n]
  exact tendsto_finsetSum _ fun S hS ↦ tendsto_grid_evS (M := M) (μM := μM) (Λr := Λr) hpois
    hN hx hU j S (Finset.mem_powersetCard.mp hS).1

private lemma tendsto_grid_bad_sum (hmeas : RectMeasHyp E d m)
    (hpois : JointPoissonHyp μM Λr P E d m) {N : ℕ} (hN_pos : 0 < N) {x : ℝ} (hx : 0 < x) :
    let lam : Fin N → ℝ≥0 := fun i ↦ Λr (gridEndpoint x N (i + 1)) - Λr (gridEndpoint x N i)
    Tendsto (fun n ↦ ∑ i : Fin N,
      (P n).real {ω | 2 ≤ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ}) atTop
      (𝓝 (∑ i : Fin N, (poissonMeasure (lam i)).real {m | 2 ≤ m})) := by
  intro lam; refine tendsto_finsetSum _ fun i _ ↦ ?_
  have hi_tend q : Tendsto (fun n ↦
      (P n).real {ω | rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ = q}) atTop
      (𝓝 ((poissonMeasure (lam i)).real {q})) := by
    have h' := tendsto_rectCount_univ hpois (decide ((i : ℕ) = 0)) (gridEndpoint x N i)
      (gridEndpoint x N (i + 1)) (fun hi ↦ by simp [gridEndpoint, decide_eq_true_eq.mp hi])
      (by dsimp only [gridEndpoint]; positivity) (gridEndpoint_lt hx hN_pos (lt_add_one _)) q
    simp_rw [← gridIvl_eq_ite] at h'; exact h'
  have hcompl_n n :
      (P n).real {ω | 2 ≤ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ} =
      1 - ((P n).real {ω | rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ = 0} +
        (P n).real {ω | rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ = 1}) := by
    have hm := measurable_rectCount_gridIvl hmeas hN_pos hx n i .univ
    let Z : Ω n → ℕ := fun ω ↦ rectCount (E n ω) (d n ω) (m n ω) (gridIvl x N i) Set.univ
    have hm0 : MeasurableSet {ω | Z ω = 0} := hm (.singleton 0)
    have hm1 : MeasurableSet {ω | Z ω = 1} := hm (.singleton 1)
    change (P n).real {ω | 2 ≤ Z ω} = 1 - ((P n).real {ω | Z ω = 0} + (P n).real {ω | Z ω = 1})
    have hdisj : Disjoint {ω | Z ω = 0} {ω | Z ω = 1} :=
      Set.disjoint_left.mpr fun _ h0 h1 ↦ absurd (h0.symm.trans h1) zero_ne_one
    rw [show {ω | 2 ≤ Z ω} = ({ω | Z ω = 0} ∪ {ω | Z ω = 1})ᶜ from by ext; simp; omega,
      probReal_compl_eq_one_sub (hm0.union hm1), measureReal_union hdisj hm1]
  have hcompl_p : (poissonMeasure (lam i)).real {m | 2 ≤ m} =
      1 - ((poissonMeasure (lam i)).real {0} + (poissonMeasure (lam i)).real {1}) := by
    rw [show {m : ℕ | 2 ≤ m} = ({0} ∪ {1} : Set ℕ)ᶜ from by ext; simp; omega,
      probReal_compl_eq_one_sub .of_discrete, measureReal_union (by simp) .of_discrete]
  simp_rw [hcompl_n, hcompl_p]; exact tendsto_const_nhds.sub ((hi_tend 0).add (hi_tend 1))

private lemma exists_grid_sum_sq_le
    (hΛ_cont : ContinuousOn Λr (Set.Ici 0)) (hΛ_mono : StrictMonoOn Λr (Set.Ici 0))
    (hΛ_zero : Λr 0 = 0) {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∑ i : Fin N, ((Λr (gridEndpoint x N (i + 1)) -
      Λr (gridEndpoint x N i) : ℝ≥0) : ℝ) ^ 2 ≤ ε / 6 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((NNReal.continuous_coe.comp_continuousOn hΛ_cont).mono Set.Icc_subset_Ici_self))
    (ε / (6 * ((Λr x : ℝ) + 1))) (by positivity)
  dsimp only [Function.comp_def] at hδ; obtain ⟨N0, hN0⟩ := exists_nat_gt (x / δ)
  let N := max N0 1; have hN_pos : 0 < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_lt : x / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by
    calc x = δ * (x / δ) := by field_simp [hδ_pos.ne']
      _ < δ * (N0 : ℝ) := mul_lt_mul_of_pos_left hN0 hδ_pos
      _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) hδ_pos.le)
  refine ⟨N, hN_pos, ?_⟩
  let lam : Fin N → ℝ≥0 := fun i ↦ Λr (gridEndpoint x N (i + 1)) - Λr (gridEndpoint x N i)
  have hmono i : Λr (gridEndpoint x N i) ≤ Λr (gridEndpoint x N (i + 1)) :=
    hΛ_mono.monotoneOn (Set.mem_Ici.mpr (by dsimp only [gridEndpoint]; positivity))
      (Set.mem_Ici.mpr (by dsimp only [gridEndpoint]; positivity))
      (gridEndpoint_mono_le hx.le N (Nat.le_succ _))
  have hlam_le i : (lam i : ℝ) ≤ ε / (6 * ((Λr x : ℝ) + 1)) := by
    have hdist : dist (gridEndpoint x N (i + 1)) (gridEndpoint x N i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg
          (sub_nonneg.mpr (gridEndpoint_mono_le hx.le N (Nat.le_succ _))),
        show gridEndpoint x N (i + 1) - gridEndpoint x N i = x / (N : ℝ) by
          dsimp only [gridEndpoint]; push_cast; ring]
      exact hN_lt
    have hΛd := hδ _ ⟨by dsimp only [gridEndpoint]; positivity,
        by simpa [gridEndpoint, hNne] using gridEndpoint_mono_le hx.le N (Nat.succ_le_of_lt i.isLt)⟩
      _ ⟨by dsimp only [gridEndpoint]; positivity,
        by simpa [gridEndpoint, hNne] using gridEndpoint_mono_le hx.le N i.isLt.le⟩ hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmono i)))] at hΛd
    simpa only [lam, NNReal.coe_sub (hmono i)] using hΛd.le
  have hlam_sum : ∑ i : Fin N, (lam i : ℝ) = (Λr x : ℝ) := by
    dsimp only [lam]; simp_rw [fun i ↦ NNReal.coe_sub (hmono i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Λr (gridEndpoint x N (i + 1)) : ℝ) -
        (Λr (gridEndpoint x N i) : ℝ)) N,
      Finset.sum_range_sub (fun i : ℕ ↦ (Λr (gridEndpoint x N i) : ℝ)) N]
    simp [gridEndpoint, hNne, hΛ_zero]
  calc ∑ i : Fin N, (lam i : ℝ) ^ 2 = ∑ i : Fin N, (lam i : ℝ) * (lam i : ℝ) := by simp_rw [sq]
    _ ≤ ∑ i : Fin N, (ε / (6 * ((Λr x : ℝ) + 1))) * (lam i : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlam_le i) (lam i).coe_nonneg
    _ = (ε / 6) * ((Λr x : ℝ) / ((Λr x : ℝ) + 1)) := by rw [← Finset.mul_sum, hlam_sum]; field_simp
    _ ≤ ε / 6 :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

private lemma tendsto_kthSmallestDist_and_kthSmallestMark_aux
    (hΛ_cont : ContinuousOn Λr (Set.Ici 0)) (hΛ_mono : StrictMonoOn Λr (Set.Ici 0))
    (hΛ_zero : Λr 0 = 0) (hΛ_top : Tendsto Λr atTop atTop)
    (hreg : ∀ n, ∀ᵐ ω ∂(P n), Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e)
    (hmeas : RectMeasHyp E d m) (hpois : JointPoissonHyp μM Λr P E d m)
    [Inhabited M] {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) {U : Set M} (hU : MeasurableSet U) :
    Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x ∧
      kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}) atTop
      (𝓝 (regularizedGamma k (Λr x) * μM.real U)) := by
  have ha := tendsto_kthSmallestDist_aux (M := M) (μM := μM) (Λr := Λr)
    hΛ_zero hΛ_top hreg hmeas hpois hk hx
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN_pos, hsum_sq_le⟩ := exists_grid_sum_sq_le hΛ_cont hΛ_mono hΛ_zero hx hε
  let I := gridIvl x N; let ev V (j : Fin N) n := gridEv (E n) (d n) (m n) k x V j
  let L := gridLimTerm (N := N) Λr k x
  have hev_tend V (hV : MeasurableSet V) : Tendsto (fun n ↦ (P n).real (⋃ j : Fin N, ev V j n))
      atTop (𝓝 (μM.real V * ∑ j : Fin N, L j)) := by
    rw [show (fun n ↦ (P n).real (⋃ j : Fin N, ev V j n)) =
        fun n ↦ ∑ j : Fin N, (P n).real (ev V j n) from funext fun n ↦ by
      rw [show (⋃ j : Fin N, ev V j n) = ⋃ j ∈ (Finset.univ : Finset (Fin N)), ev V j n from by
        ext; simp]
      exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_gridEv _ _ _ _ _ hne)
        fun j _ ↦ measurableSet_gridEv hmeas hN_pos hx hV j n]
    simp_rw [Finset.mul_sum]; exact tendsto_finsetSum _ fun j _ ↦
      tendsto_grid_mark_event (M := M) (μM := μM) (Λr := Λr) hmeas hpois hN_pos hx hV j
  have hAll_tend := hev_tend Set.univ .univ; rw [probReal_univ, one_mul] at hAll_tend
  let badI n := ⋃ i : Fin N, {ω | 2 ≤ rectCount (E n ω) (d n ω) (m n ω) (I i) Set.univ}
  have hbad_sum_le : ∑ i : Fin N, (poissonMeasure
      (Λr (gridEndpoint x N (i + 1)) - Λr (gridEndpoint x N i))).real {m | 2 ≤ m} ≤ ε / 6 :=
    (Finset.sum_le_sum fun i _ ↦ poissonMeasure_real_two_le _).trans hsum_sq_le
  have hsymm n (S₁ S₂ : Set (Ω n))
      (hsub : ∀ ω, Set.InjOn (d n ω) (E n ω) → (∀ e ∈ E n ω, 0 ≤ d n ω e) →
        k ≤ (E n ω).card → ω ∉ badI n → (ω ∈ S₁ ↔ ω ∈ S₂)) :
      |(P n).real S₁ - (P n).real S₂| ≤ (P n).real {ω | (E n ω).card < k} +
        ∑ i : Fin N, (P n).real {ω | 2 ≤ rectCount (E n ω) (d n ω) (m n ω) (I i) Set.univ} := by
    let N0 : Set (Ω n) := {ω | ¬ (Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e)}
    have hN0 : (P n).real N0 = 0 := by rw [measureReal_def, ae_iff.mp (hreg n), ENNReal.toReal_zero]
    refine (symm_diff_probReal_le (Ebad := N0 ∪ ({ω | (E n ω).card < k} ∪ badI n)) fun ω hω ↦ by
        simp only [N0, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_lt] at hω
        exact hsub ω hω.1.1 hω.1.2 hω.2.1 hω.2.2).trans ((measureReal_union_le _ _).trans ?_)
    rw [hN0, zero_add, show badI n = ⋃ i ∈ (Finset.univ : Finset (Fin N)),
      {ω | 2 ≤ rectCount (E n ω) (d n ω) (m n ω) (I i) Set.univ} from by ext; simp [badI]]
    exact (measureReal_union_le _ _).trans (by gcongr; exact measureReal_biUnion_finset_le _ _)
  have hgood (V : Set M) (n : ℕ) (ω : Ω n) (hinj : Set.InjOn (d n ω) (E n ω))
      (hnn : ∀ e ∈ E n ω, 0 ≤ d n ω e) (hkc : k ≤ (E n ω).card) (hnb : ω ∉ badI n) :
      (kthSmallestDist (E n ω) (d n ω) k ≤ x ∧
        kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ V) ↔ ω ∈ ⋃ j : Fin N, ev V j n := by
    have hle1 i : rectCount (E n ω) (d n ω) (m n ω) (I i) Set.univ ≤ 1 :=
      by_contra fun hgt ↦ hnb (Set.mem_iUnion.mpr ⟨i, lt_of_not_ge hgt⟩)
    rw [kthSmallestDist_le_and_kthSmallestMark_mem_iff hk hkc hinj hnn
      (gridIvl_cover hx hN_pos) (gridIvl_ordered hx) hle1]
    simp only [Set.mem_iUnion, ev, gridEv, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hsum, hV1⟩ ↦ ⟨j, fun i _ ↦ hle1 i, hsum, hV1, ?_⟩,
      fun ⟨j, _, hsum, hV1, _⟩ ↦ ⟨j, hsum, hV1⟩⟩
    have := rectCount_add_compl (E n ω) (d n ω) (m n ω) (I j) V
    have := hle1 j; dsimp only [I] at *; omega
  have mt {S : ℕ → ℝ} {L : ℝ} (h : Tendsto S atTop (𝓝 L)) := (Metric.tendsto_nhds.mp h) (ε / 12)
  filter_upwards [mt ha (by positivity), mt hAll_tend (by positivity),
    mt (hev_tend U hU) (by positivity),
    mt (tendsto_probReal_card_lt_zero (M := M) (μM := μM) (Λr := Λr) hΛ_zero hΛ_top hmeas hpois k)
      (by positivity),
    mt (tendsto_grid_bad_sum (M := M) (μM := μM) (Λr := Λr) hmeas hpois hN_pos hx)
      (by positivity)] with n hna hnAll hnL hncard hnbad
  rw [Real.dist_eq] at hna hnAll hnL hncard hnbad ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hncard
  have hbad_bound : ∑ i : Fin N,
      (P n).real {ω | 2 ≤ rectCount (E n ω) (d n ω) (m n ω) (I i) Set.univ} < ε / 4 := by
    linarith [(abs_lt.mp hnbad).2]
  have herr_mark := hsymm n {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x ∧
    kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U} (⋃ j : Fin N, ev U j n) (hgood U n)
  have herr_all := hsymm n {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x}
    (⋃ j : Fin N, ev Set.univ j n) fun ω hinj hnn hkc hnb ↦ by
      simpa only [Set.mem_ofPred_eq, Set.mem_univ, and_true] using hgood .univ n ω hinj hnn hkc hnb
  have hL_diff : |∑ j : Fin N, L j - regularizedGamma k (Λr x)| < ε / 2 := by
    rw [abs_sub_comm] at hnAll herr_all
    linarith [abs_sub_le (∑ j : Fin N, L j) ((P n).real (⋃ j : Fin N, ev Set.univ j n))
        (regularizedGamma k (Λr x)), abs_sub_le ((P n).real (⋃ j : Fin N, ev Set.univ j n))
        ((P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x}) (regularizedGamma k (Λr x))]
  have hmul_diff :
      |μM.real U * ∑ j : Fin N, L j - regularizedGamma k (Λr x) * μM.real U| < ε / 2 := by
    rw [mul_comm (regularizedGamma k (Λr x)), ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans_lt hL_diff
  linarith [abs_sub_le ((P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x ∧
      kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}) ((P n).real (⋃ j : Fin N, ev U j n))
      (regularizedGamma k (Λr x) * μM.real U), abs_sub_le ((P n).real (⋃ j : Fin N, ev U j n))
      (μM.real U * ∑ j : Fin N, L j) (regularizedGamma k (Λr x) * μM.real U)]

end AbstractConvergence

/-- As a consequence of rectangle Poisson convergence with `Λr → ∞`, `(P n).real {ω | k ≤ #E_n}`
tends to `1`. -/
theorem tendsto_probReal_le_card_one
    {M : Type*} [MeasurableSpace M] {μM : Measure M} [IsProbabilityMeasure μM]
    {Λr : ℝ → ℝ≥0} (hΛ_zero : Λr 0 = 0) (hΛ_top : Tendsto Λr atTop atTop)
    {α : ℕ → Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E : ∀ n, Ω n → Finset (α n)} {d : ∀ n, Ω n → α n → ℝ} {m : ∀ n, Ω n → α n → M}
    (hmeas : ∀ n (lc : Bool) {a b : ℝ}, (lc = true → a = 0) → 0 ≤ a → a < b →
      ∀ {U : Set M}, MeasurableSet U → Measurable (fun ω ↦
        rectCount (E n ω) (d n ω) (m n ω) (if lc then Set.Icc a b else Set.Ioc a b) U))
    (hpois : ∀ (r : ℕ) (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set M),
      (∀ j, lc j = true → a j = 0) → (∀ j, 0 ≤ a j ∧ a j < b j) → (∀ j, MeasurableSet (U j)) →
      Pairwise (fun i j ↦ Disjoint
        ((if lc i then Set.Icc (a i) (b i) else Set.Ioc (a i) (b i)) ×ˢ U i)
        ((if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ×ˢ U j)) →
      ∀ q : Fin r → ℕ, Tendsto (fun n ↦ (P n).real {ω | ∀ j : Fin r, rectCount (E n ω) (d n ω)
        (m n ω) (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) = q j})
        atTop (𝓝 (∏ j : Fin r, (poissonMeasure ((Λr (b j) - Λr (a j)) *
          ⟨μM.real (U j), measureReal_nonneg⟩)).real {q j}))) (k : ℕ) :
    Tendsto (fun n ↦ (P n).real {ω | k ≤ (E n ω).card}) atTop (𝓝 1) := by
  have hlt := tendsto_probReal_card_lt_zero (M := M) (μM := μM) (Λr := Λr)
    hΛ_zero hΛ_top hmeas hpois k
  have hge n : 1 - (P n).real {ω | (E n ω).card < k} ≤ (P n).real {ω | k ≤ (E n ω).card} := by
    have h1 : 1 ≤ (P n).real {ω | (E n ω).card < k} + (P n).real {ω | k ≤ (E n ω).card} :=
      probReal_univ.symm.trans_le ((measureReal_mono fun ω _ ↦
        lt_or_ge (E n ω).card k).trans (measureReal_union_le _ _))
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlt)
    tendsto_const_nhds hge (fun _ ↦ measureReal_le_one)

/-- **Abstract Marked Poisson Convergence → Order Statistic & Asymptotic Mark Independence
Theorem**: given probability spaces `(Ω n, P n)`, random finite marked sets `(E n ω, d n ω, m n ω)`
with almost-surely injective nonnegative distances, measurable rectangle counts on bounded
intervals `Icc 0 b` and `Ioc a b`, and joint Poisson count convergence with intensity
`Λr × μM` (where `Λr` is continuous, strictly increasing on `[0, ∞)`, `Λr 0 = 0`, and
`Λr → ∞`), for every `k ≥ 1`, `x > 0`, and measurable `U ⊆ M`:
1. `(P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x} → regularizedGamma k (Λr x)`;
2. `(P n).real {ω | kthSmallestDist ... ≤ x ∧ kthSmallestMark ... ∈ U} →
   regularizedGamma k (Λr x) * μM.real U`;
3. `(P n).real {ω | kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U} → μM.real U`. -/
theorem tendsto_kthSmallestDist_and_kthSmallestMark
    {M : Type*} [MeasurableSpace M] [Inhabited M] {μM : Measure M} [IsProbabilityMeasure μM]
    {Λr : ℝ → ℝ≥0} (hΛ_cont : ContinuousOn Λr (Set.Ici 0))
    (hΛ_mono : StrictMonoOn Λr (Set.Ici 0)) (hΛ_zero : Λr 0 = 0) (hΛ_top : Tendsto Λr atTop atTop)
    {α : ℕ → Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E : ∀ n, Ω n → Finset (α n)} {d : ∀ n, Ω n → α n → ℝ} {m : ∀ n, Ω n → α n → M}
    (hreg : ∀ n, ∀ᵐ ω ∂(P n), Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e)
    (hmeas : ∀ n (lc : Bool) {a b : ℝ}, (lc = true → a = 0) → 0 ≤ a → a < b →
      ∀ {U : Set M}, MeasurableSet U → Measurable (fun ω ↦
        rectCount (E n ω) (d n ω) (m n ω) (if lc then Set.Icc a b else Set.Ioc a b) U))
    (hpois : ∀ (r : ℕ) (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set M),
      (∀ j, lc j = true → a j = 0) → (∀ j, 0 ≤ a j ∧ a j < b j) → (∀ j, MeasurableSet (U j)) →
      Pairwise (fun i j ↦ Disjoint
        ((if lc i then Set.Icc (a i) (b i) else Set.Ioc (a i) (b i)) ×ˢ U i)
        ((if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ×ˢ U j)) →
      ∀ q : Fin r → ℕ, Tendsto (fun n ↦ (P n).real {ω | ∀ j : Fin r, rectCount (E n ω) (d n ω)
        (m n ω) (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) = q j})
        atTop (𝓝 (∏ j : Fin r, (poissonMeasure ((Λr (b j) - Λr (a j)) *
          ⟨μM.real (U j), measureReal_nonneg⟩)).real {q j})))
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) {U : Set M} (hU : MeasurableSet U) :
    Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x}) atTop
        (𝓝 (regularizedGamma k (Λr x))) ∧
      Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x ∧
        kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}) atTop
        (𝓝 (regularizedGamma k (Λr x) * μM.real U)) ∧
      Tendsto (fun n ↦ (P n).real {ω | kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}) atTop
        (𝓝 (μM.real U)) := by
  refine ⟨tendsto_kthSmallestDist_aux (M := M) (μM := μM) (Λr := Λr)
      hΛ_zero hΛ_top hreg hmeas hpois hk hx,
    tendsto_kthSmallestDist_and_kthSmallestMark_aux (M := M) (μM := μM) (Λr := Λr)
      hΛ_cont hΛ_mono hΛ_zero hΛ_top hreg hmeas hpois hk hx hU, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨y, hy0, hy_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_one_sub_regularizedGamma_atTop hΛ_top hk).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8)))).exists
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_kthSmallestDist_and_kthSmallestMark_aux
      (M := M) (μM := μM) (Λr := Λr) hΛ_cont hΛ_mono hΛ_zero hΛ_top hreg hmeas hpois hk hy0 hU))
      (ε / 8) (by positivity),
    (Metric.tendsto_nhds.mp (tendsto_probReal_rectCount_lt (M := M) (μM := μM) (Λr := Λr)
      hΛ_zero hmeas hpois hk hy0)) (ε / 8) (by positivity)] with n hnb hnz
  rw [Real.dist_eq] at hnb hnz ⊢
  let A_n := {ω : Ω n | kthSmallestDist (E n ω) (d n ω) k ≤ y ∧
    kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}
  let M_n := {ω : Ω n | kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}
  let Z_n := {ω : Ω n | rectCount (E n ω) (d n ω) (m n ω) (Set.Icc 0 y) Set.univ < k}
  have hlo : (P n).real A_n ≤ (P n).real M_n := measureReal_mono fun _ h ↦ h.2
  have hhi : (P n).real M_n ≤ (P n).real A_n + (P n).real Z_n := by
    refine (measureReal_mono fun ω hM ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hz : ω ∈ Z_n; · exact Or.inr hz
    refine Or.inl ⟨?_, hM⟩; simp only [Z_n, Set.mem_ofPred_eq, not_lt] at hz
    rw [kthSmallestDist_le_iff hk (hz.trans (rectCount_le_card _ _ _ _ _)) y]
    classical rw [rectCount_eq_card_filter] at hz
    exact hz.trans (Finset.card_le_card fun _ _ ↦ by simp_all)
  have hg0 : 0 ≤ 1 - regularizedGamma k (Λr y) := by
    linarith [TauCeti.regularizedGamma_le_one (k : ℝ) (Λr y)]
  have hgam_diff : |regularizedGamma k (Λr y) * μM.real U - μM.real U| < ε / 8 := by
    rw [show regularizedGamma k (Λr y) * μM.real U - μM.real U =
      -(1 - regularizedGamma k (Λr y)) * μM.real U by ring,
      abs_mul, abs_neg, abs_of_nonneg hg0, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right hg0 measureReal_le_one).trans_lt (Set.mem_Iio.mp hy_lt)
  rw [abs_lt] at hnb hgam_diff ⊢; constructor <;> linarith [(abs_lt.mp hnz).2, Set.mem_Iio.mp hy_lt]

/-- Convenience bridge from joint falling-factorial moment convergence to marked order-statistic
and asymptotic mark independence via
`tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment`. -/
theorem tendsto_kthSmallestDist_and_kthSmallestMark_of_factorialMoment
    {M : Type*} [MeasurableSpace M] [Inhabited M] {μM : Measure M} [IsProbabilityMeasure μM]
    {Λr : ℝ → ℝ≥0} (hΛ_cont : ContinuousOn Λr (Set.Ici 0))
    (hΛ_mono : StrictMonoOn Λr (Set.Ici 0)) (hΛ_zero : Λr 0 = 0) (hΛ_top : Tendsto Λr atTop atTop)
    {α : ℕ → Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E : ∀ n, Ω n → Finset (α n)} {d : ∀ n, Ω n → α n → ℝ} {m : ∀ n, Ω n → α n → M}
    (hreg : ∀ n, ∀ᵐ ω ∂(P n), Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e)
    (hmeas : ∀ n (lc : Bool) {a b : ℝ}, (lc = true → a = 0) → 0 ≤ a → a < b →
      ∀ {U : Set M}, MeasurableSet U → Measurable (fun ω ↦
        rectCount (E n ω) (d n ω) (m n ω) (if lc then Set.Icc a b else Set.Ioc a b) U))
    (hint : ∀ (r : ℕ) (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set M),
      (∀ j, lc j = true → a j = 0) → (∀ j, 0 ≤ a j ∧ a j < b j) → (∀ j, MeasurableSet (U j)) →
      Pairwise (fun i j ↦ Disjoint
        ((if lc i then Set.Icc (a i) (b i) else Set.Ioc (a i) (b i)) ×ˢ U i)
        ((if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ×ˢ U j)) →
      ∀ t : Fin r → ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ ∏ j : Fin r,
        (descPochhammer ℝ (t j)).eval (rectCount (E n ω) (d n ω) (m n ω)
          (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) : ℝ)) (P n))
    (hfac : ∀ (r : ℕ) (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set M),
      (∀ j, lc j = true → a j = 0) → (∀ j, 0 ≤ a j ∧ a j < b j) → (∀ j, MeasurableSet (U j)) →
      Pairwise (fun i j ↦ Disjoint
        ((if lc i then Set.Icc (a i) (b i) else Set.Ioc (a i) (b i)) ×ˢ U i)
        ((if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ×ˢ U j)) →
      ∀ t : Fin r → ℕ, Tendsto (fun n ↦ ∫ ω, (∏ j : Fin r,
        (descPochhammer ℝ (t j)).eval (rectCount (E n ω) (d n ω) (m n ω)
          (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) : ℝ)) ∂P n)
        atTop (𝓝 (∏ j : Fin r, (((Λr (b j) - Λr (a j)) *
          ⟨μM.real (U j), measureReal_nonneg⟩ : ℝ≥0) : ℝ) ^ (t j))))
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) {U : Set M} (hU : MeasurableSet U) :
    Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x}) atTop
        (𝓝 (regularizedGamma k (Λr x))) ∧
      Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) k ≤ x ∧
        kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}) atTop
        (𝓝 (regularizedGamma k (Λr x) * μM.real U)) ∧
      Tendsto (fun n ↦ (P n).real {ω | kthSmallestMark (E n ω) (d n ω) (m n ω) k ∈ U}) atTop
        (𝓝 (μM.real U)) := by
  refine tendsto_kthSmallestDist_and_kthSmallestMark hΛ_cont hΛ_mono hΛ_zero hΛ_top hreg hmeas
    (fun r lc a b U' hlc hab hU' hdisj q ↦ ?_) hk hx hU
  simpa only [Finset.mem_univ, forall_true_left] using
    tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment (l := atTop) (P := P) Finset.univ
      (Z := fun n j ω ↦ rectCount (E n ω) (d n ω) (m n ω)
        (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U' j))
      (y := fun j ↦ ((Λr (b j) - Λr (a j)) * ⟨μM.real (U' j), measureReal_nonneg⟩ : ℝ≥0))
      (fun n j _ ↦ (hmeas n (lc j) (hlc j) (hab j).1 (hab j).2 (hU' j)).aemeasurable)
      (fun t _ ↦ hint r lc a b U' hlc hab hU' hdisj t)
      (fun t _ ↦ hfac r lc a b U' hlc hab hU' hdisj t) q

private lemma expMeasure_singleton_zero {r : ℝ} (hr : 0 < r) (x : ℝ) : expMeasure r {x} = 0 := by
  have := isProbabilityMeasure_expMeasure hr
  refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right (measure_ne_top _ _)
  rcases le_or_gt x 0 with hx0 | hx0
  · exact le_antisymm ((measureReal_mono (s₂ := Set.Iic 0) (Set.singleton_subset_iff.mpr hx0)
      ).trans_eq (by rw [← cdf_eq_real, cdf_expMeasure_eq hr]; simp)) measureReal_nonneg
  · have htend : Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-r * x)) -
        (1 - Real.exp (-r * (x - ε)))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_zero, sub_self] using ((show Continuous (fun ε : ℝ ↦
        (1 - Real.exp (-r * x)) - (1 - Real.exp (-r * (x - ε)))) by fun_prop).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_) measureReal_nonneg
    filter_upwards [Ioo_mem_nhdsGT hx0] with ε ⟨_, hεx⟩
    refine (measureReal_mono (s₂ := Set.Ioc (x - ε) x)
      (Set.singleton_subset_iff.mpr ⟨by linarith, le_rfl⟩)).trans_eq ?_
    rw [Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith), cdf_expMeasure_eq hr,
      cdf_expMeasure_eq hr]; simp [hx0.le, hεx.le]

private lemma ae_pos_expMeasure {r : ℝ} (hr : 0 < r) : ∀ᵐ t ∂(expMeasure r), 0 < t := by
  have := isProbabilityMeasure_expMeasure hr
  rw [ae_iff, show {t : ℝ | ¬ 0 < t} = Set.Iic 0 from by ext; simp]
  exact ((ENNReal.toReal_eq_zero_iff _).mp (by
    rw [← Measure.real_def, ← cdf_eq_real, cdf_expMeasure_eq hr]; simp)).resolve_right
    (measure_ne_top _ _)

private noncomputable abbrev witnessMarkLaw : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

private instance : IsProbabilityMeasure witnessMarkLaw :=
  ⟨by simp [witnessMarkLaw, ENNReal.inv_two_add_inv_two]⟩

private noncomputable abbrev witnessLaw (n : ℕ) : Measure (ℝ × Fin 2) :=
  (expMeasure (1 / ((n : ℝ) + 1))).prod witnessMarkLaw

private instance (n : ℕ) : IsProbabilityMeasure (witnessLaw n) :=
  have := isProbabilityMeasure_expMeasure (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  inferInstance

private noncomputable def witnessIntensity (t : ℝ) : ℝ≥0 := ⟨max t 0 ^ 4, by positivity⟩

private lemma witnessIntensity_coe (t : ℝ) : (witnessIntensity t : ℝ) = max t 0 ^ 4 := rfl

private abbrev witnessSpace (n : ℕ) := Fin (n + 1) → ℝ × Fin 2

private noncomputable abbrev witnessProb (n : ℕ) : Measure (witnessSpace n) :=
  Measure.pi (fun _ ↦ witnessLaw n)

private noncomputable def witnessDist (n : ℕ) (ω : witnessSpace n) (i : Fin (n + 1)) : ℝ :=
  (max (ω i).1 0) ^ ((4 : ℝ)⁻¹)

private def witnessMark (n : ℕ) (ω : witnessSpace n) (i : Fin (n + 1)) : Fin 2 := (ω i).2

private lemma witness_hreg (n : ℕ) :
    ∀ᵐ ω ∂(witnessProb n), Set.InjOn (witnessDist n ω) (Finset.univ : Finset (Fin (n + 1))) ∧
      ∀ e ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ witnessDist n ω e := by
  have hpos_i i : ∀ᵐ ω ∂(witnessProb n), 0 < (ω i).1 := (MeasureTheory.measurePreserving_fst.comp
    (MeasureTheory.measurePreserving_eval (fun _ ↦ witnessLaw n) i)).quasiMeasurePreserving.ae
    (ae_pos_expMeasure (by positivity))
  have hneq (i j : Fin (n + 1)) (hij : i ≠ j) : ∀ᵐ ω ∂(witnessProb n), (ω i).1 ≠ (ω j).1 := by
    let S : Set ((∀ _ : {k // k = i}, ℝ × Fin 2) × (∀ _ : {k // ¬ k = i}, ℝ × Fin 2)) :=
      {p | (p.1 ⟨i, rfl⟩).1 = (p.2 ⟨j, hij.symm⟩).1}
    have hms : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [ae_iff, show {ω : witnessSpace n | ¬ (ω i).1 ≠ (ω j).1} =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) ↦ ℝ × Fin 2)
          (fun k ↦ k = i)) ⁻¹' S from by ext; simp [S],
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (n + 1) ↦ witnessLaw n)
        (fun k ↦ k = i)).measure_preimage hms.nullMeasurableSet, Measure.prod_apply_symm hms]
    refine (MeasureTheory.lintegral_congr fun y : (∀ _ : {k // ¬ k = i}, ℝ × Fin 2) ↦ ?_).trans
      lintegral_zero
    exact ((MeasureTheory.measurePreserving_fst.comp (@MeasureTheory.measurePreserving_eval
      {k // k = i} (fun _ ↦ ℝ × Fin 2) (Subtype.fintype _) _ (fun _ ↦ witnessLaw n) inferInstance
      ⟨i, rfl⟩)).measure_preimage (measurableSet_singleton
      (y ⟨j, hij.symm⟩).1).nullMeasurableSet).trans (expMeasure_singleton_zero (by positivity) _)
  filter_upwards [ae_all_iff.mpr hpos_i,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hneq i j)] with ω hpos hne
  refine ⟨fun i _ j _ heq ↦ by_contra fun hij ↦ hne i j hij ?_,
    fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _⟩
  simpa only [witnessDist, max_eq_left (hpos i).le, max_eq_left (hpos j).le,
    ← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le, ← Real.rpow_mul (hpos j).le,
    show (4 : ℝ)⁻¹ * (4 : ℕ) = 1 by norm_num, Real.rpow_one] using congrArg (· ^ (4 : ℕ)) heq

private lemma witness_hmeas (n : ℕ) (lc : Bool) (a b : ℝ) (U : Set (Fin 2)) (hU : MeasurableSet U) :
    Measurable (fun ω : witnessSpace n ↦ rectCount (Finset.univ : Finset (Fin (n + 1)))
      (witnessDist n ω) (witnessMark n ω) (if lc then Set.Icc a b else Set.Ioc a b) U) := by
  classical
  simp_rw [rectCount_eq_card_filter, Finset.card_filter]
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (((measurable_fst.comp (measurable_pi_apply i)).max measurable_const).pow_const _
    (by cases lc <;> simp [measurableSet_Icc, measurableSet_Ioc])).inter
    ((measurable_snd.comp (measurable_pi_apply i)) hU)

private lemma witness_hint {r : ℕ} (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set (Fin 2))
    (hU : ∀ j, MeasurableSet (U j)) (t : Fin r → ℕ) :
    ∀ᶠ n in atTop, Integrable (fun ω : witnessSpace n ↦ ∏ j : Fin r,
      (descPochhammer ℝ (t j)).eval (rectCount (Finset.univ : Finset (Fin (n + 1)))
        (witnessDist n ω) (witnessMark n ω)
        (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) : ℝ))
      (witnessProb n) := by
  refine Eventually.of_forall fun n ↦ Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _
      fun j _ ↦ ((Measurable.of_discrete (α := ℕ) (f := fun k : ℕ ↦ (descPochhammer ℝ (t j)).eval
        (k : ℝ))).comp (witness_hmeas n (lc j) (a j) (b j) (U j) (hU j))).aestronglyMeasurable)
    (∏ j : Fin r, ((n + 1 : ℕ) : ℝ) ^ (t j)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, abs_of_nonneg (Nat.cast_nonneg _)]
  simpa only [Nat.cast_pow] using Nat.cast_le (α := ℝ).mpr ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left ((rectCount_le_card _ _ _ _ _).trans_eq (Finset.card_fin _)) _))

private lemma witness_prod_descPochhammer_eq {r n : ℕ} (t : Fin r → ℕ)
    (S : Fin r → Finset (Fin (n + 1))) (hS_disj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) :
    (∏ j : Fin r, (descPochhammer ℝ (t j)).eval ((S j).card : ℝ)) =
      ∑ f : (Σ j : Fin r, Fin (t j)) ↪ Fin (n + 1), if ∀ p, f p ∈ S p.1 then (1 : ℝ) else 0 := by
  classical
  simp_rw [show ∀ j, (descPochhammer ℝ (t j)).eval ((S j).card : ℝ) =
      ∑ f : Fin (t j) ↪ Fin (n + 1), if ∀ u, f u ∈ S j then (1 : ℝ) else 0 from fun j ↦ by
    rw [descPochhammer_eval_eq_descFactorial, show (S j).card.descFactorial (t j) =
        Fintype.card {f : Fin (t j) ↪ Fin (n + 1) // ∀ u, f u ∈ S j} from by
      simpa only [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] using
        Fintype.card_congr (α := Fin (t j) ↪ ↥(S j))
          ⟨fun g ↦ ⟨⟨fun u ↦ (g u).val, fun _ _ h ↦ g.injective (Subtype.ext h)⟩,
             fun u ↦ (g u).property⟩,
           fun f ↦ ⟨fun u ↦ ⟨f.val u, f.property u⟩,
             fun _ _ h ↦ f.val.injective (congrArg Subtype.val h)⟩,
           fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩,
      Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by aesop]
  rw [Fintype.prod_sum]
  let emb (f : (Σ j : Fin r, Fin (t j)) ↪ Fin (n + 1)) (j : Fin r) : Fin (t j) ↪ Fin (n + 1) :=
    ⟨fun u ↦ f ⟨j, u⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (f.injective h)).2⟩
  refine (Finset.sum_of_injOn emb
    (fun _ _ _ _ h ↦ by ext ⟨j, u⟩; exact Fin.val_eq_of_eq (congrArg (fun g ↦ g j u) h))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_).symm
  · intro F _ hF_not; by_contra hne
    have hall j u : F j u ∈ S j := by
      have hj := Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
      split_ifs at hj with h <;> [exact h u; exact absurd rfl hj]
    refine hF_not ⟨⟨fun p ↦ F p.1 p.2, fun ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ heq ↦ ?_⟩, Finset.mem_univ _, rfl⟩
    rcases eq_or_ne j₁ j₂ with rfl | hjne
    · exact congrArg (Sigma.mk j₁) ((F j₁).injective heq)
    · exact False.elim ((Finset.disjoint_left.mp (hS_disj hjne))
        (by dsimp at heq; exact heq ▸ hall j₁ u₁) (hall j₂ u₂))
  · intro f _; by_cases h : ∀ p, f p ∈ S p.1
    · simp [h, show ∀ j u, emb f j u ∈ S j from fun j u ↦ h ⟨j, u⟩]
    · simp only [h, ↓reduceIte]; push Not at h; obtain ⟨⟨j₀, u₀⟩, hj₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        simp only [emb, ite_eq_right_iff, one_ne_zero, imp_false, not_forall]
        exact ⟨u₀, hj₀⟩)).symm

private lemma witness_prob_lim {lc : Bool} {a b : ℝ} (hlc : lc = true → a = 0)
    (hab : 0 ≤ a ∧ a < b) {U : Set (Fin 2)} :
    let A : Set (ℝ × Fin 2) :=
      {p | (max p.1 0) ^ ((4 : ℝ)⁻¹) ∈ (if lc then Set.Icc a b else Set.Ioc a b) ∧ p.2 ∈ U}
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (witnessLaw n).real A) atTop
      (𝓝 ((b ^ 4 - a ^ 4) * witnessMarkLaw.real U)) := by
  intro A
  have hν_eq (n : ℕ) : (witnessLaw n).real A =
      (Real.exp (-(a ^ 4) / ((n : ℝ) + 1)) - Real.exp (-(b ^ 4) / ((n : ℝ) + 1))) *
        witnessMarkLaw.real U := by
    let J := {t : ℝ | (max t 0) ^ ((4 : ℝ)⁻¹) ∈ if lc then Set.Icc a b else Set.Ioc a b}
    rw [show A = J ×ˢ U from rfl, witnessLaw, Measure.real_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    congr 1; have hrate : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have := isProbabilityMeasure_expMeasure hrate
    have hae : J =ᵐ[expMeasure (1 / ((n : ℝ) + 1))] Set.Ioc (a ^ 4) (b ^ 4) := by
      filter_upwards [ae_pos_expMeasure hrate] with t ht
      have h4 : (t ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
      have hlt {u : ℝ} (hu : 0 ≤ u) : u < t ^ ((4 : ℝ)⁻¹) ↔ u ^ 4 < t := by
        rw [← pow_lt_pow_iff_left₀ hu (Real.rpow_nonneg ht.le _) (by norm_num : 4 ≠ 0), h4]
      have hle {u : ℝ} (hu : 0 ≤ u) : t ^ ((4 : ℝ)⁻¹) ≤ u ↔ t ≤ u ^ 4 := by
        rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg ht.le _) hu (by norm_num : 4 ≠ 0), h4]
      simp only [Set.mem_Ioc, Set.mem_ofPred_eq, J, max_eq_left ht.le]
      cases hlcj : lc
      · simpa using and_congr (hlt hab.1) (hle (hab.1.trans hab.2.le))
      · simp only [↓reduceIte, Set.mem_Icc, hlc hlcj, zero_pow (by norm_num : 4 ≠ 0)]
        exact ⟨fun ⟨_, h2⟩ ↦ ⟨ht, (hle (hab.1.trans hab.2.le)).mp h2⟩,
          fun ⟨_, h2⟩ ↦ ⟨Real.rpow_nonneg ht.le _, (hle (hab.1.trans hab.2.le)).mpr h2⟩⟩
    rw [measureReal_congr hae, Measure.measureReal_Ioc_eq_cdf_sub _
        (pow_le_pow_left₀ hab.1 hab.2.le 4), cdf_expMeasure_eq hrate, cdf_expMeasure_eq hrate]
    simp only [pow_nonneg (hab.1.trans hab.2.le) 4, pow_nonneg hab.1 4, one_div,
      mul_comm _ (a ^ 4), mul_comm _ (b ^ 4), ← div_eq_mul_inv, neg_div, ↓reduceIte]; ring
  have hexp_lim c : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (Real.exp (-c / ((n : ℝ) + 1)) - 1))
      atTop (𝓝 (-c)) := by
    rcases eq_or_ne c 0 with rfl | hc; · simp
    have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [Real.exp_zero, smul_eq_mul, zero_add] at hd
    have hinv : Tendsto (fun n : ℕ ↦ -c / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ by simp [hc, show (n : ℝ) + 1 ≠ 0 by positivity]⟩
    simpa only [mul_one] using ((hd.comp hinv).const_mul (-c)).congr' (Eventually.of_forall fun n ↦
      by simp only [Function.comp_def]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity])
  have h := ((hexp_lim (a ^ 4)).sub (hexp_lim (b ^ 4))).mul_const (witnessMarkLaw.real U)
  rw [show -(a ^ 4) - -(b ^ 4) = b ^ 4 - a ^ 4 by ring] at h
  exact h.congr fun n ↦ by rw [hν_eq]; ring

private lemma witness_hint_ind {r : ℕ} (t : Fin r → ℕ) (A : Fin r → Set (ℝ × Fin 2))
    (hA_meas : ∀ j, MeasurableSet (A j)) (n : ℕ) (f : (Σ j : Fin r, Fin (t j)) ↪ Fin (n + 1)) :
    ∫ ω : witnessSpace n, ({ω' : witnessSpace n | ∀ p, ω' (f p) ∈ A p.1}).indicator
      (1 : witnessSpace n → ℝ) ω ∂(witnessProb n) =
      ∏ j : Fin r, ((witnessLaw n).real (A j)) ^ (t j) := by
  let B i : Set (ℝ × Fin 2) := if h : ∃ p, f p = i then A h.choose.1 else Set.univ
  have hset_pi : {ω' : witnessSpace n | ∀ p, ω' (f p) ∈ A p.1} = Set.univ.pi B := by
    ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, B]
    refine ⟨fun hω i ↦ ?_, fun hω p ↦ ?_⟩
    · split_ifs with hex
      · exact (congrArg (fun k ↦ ω' k ∈ A hex.choose.1) hex.choose_spec).mp (hω hex.choose)
      · trivial
    · have hmem := hω (f p); split_ifs at hmem with hex <;>
        [rwa [f.injective hex.choose_spec] at hmem; exact absurd ⟨p, rfl⟩ hex]
  have hm : MeasurableSet {ω' : witnessSpace n | ∀ p, ω' (f p) ∈ A p.1} := by
    rw [show {ω' : witnessSpace n | ∀ p, ω' (f p) ∈ A p.1} =
      ⋂ p, (fun ω' ↦ ω' (f p)) ⁻¹' A p.1 from by ext; simp]
    exact .iInter fun p ↦ (measurable_pi_apply (f p)) (hA_meas p.1)
  rw [integral_indicator_one hm, hset_pi, Measure.real_def, Measure.pi_pi _ B, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi ↦ by
      have hnot : ¬ ∃ p, f p = i := fun ⟨p, hp⟩ ↦
        hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
      simp only [B, hnot, ↓reduceDIte, probReal_univ],
    Finset.prod_image (fun _ _ _ _ h ↦ f.injective h), Fintype.prod_sigma]
  simp_rw [fun p ↦ show (witnessLaw n).real (B (f p)) = (witnessLaw n).real (A p.1) from by
    have hex : ∃ q, f q = f p := ⟨p, rfl⟩
    simp only [B, hex, ↓reduceDIte, f.injective hex.choose_spec]]
  simp only [Finset.prod_const, Finset.card_fin]

private lemma witness_hfac {r : ℕ} (lc : Fin r → Bool) (a b : Fin r → ℝ) (U : Fin r → Set (Fin 2))
    (hlc : ∀ j, lc j = true → a j = 0) (hab : ∀ j, 0 ≤ a j ∧ a j < b j)
    (hU : ∀ j, MeasurableSet (U j)) (hdisj : Pairwise fun i j ↦ Disjoint
      ((if lc i then Set.Icc (a i) (b i) else Set.Ioc (a i) (b i)) ×ˢ U i)
      ((if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ×ˢ U j)) (t : Fin r → ℕ) :
    Tendsto (fun n ↦ ∫ ω : witnessSpace n, (∏ j : Fin r, (descPochhammer ℝ (t j)).eval
      (rectCount (Finset.univ : Finset (Fin (n + 1))) (witnessDist n ω) (witnessMark n ω)
        (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) : ℝ)) ∂(witnessProb n))
      atTop (𝓝 (∏ j : Fin r, (((b j) ^ 4 - (a j) ^ 4) * witnessMarkLaw.real (U j)) ^ (t j))) := by
  classical
  let A j : Set (ℝ × Fin 2) := {p | (max p.1 0) ^ ((4 : ℝ)⁻¹) ∈
    (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) ∧ p.2 ∈ U j}
  have hA_meas j : MeasurableSet (A j) := (((measurable_fst.max measurable_const).pow_const _)
    (by cases lc j <;> simp [measurableSet_Icc, measurableSet_Ioc])).inter (measurable_snd (hU j))
  have hA_disj : Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun p h1 h2 ↦
      (Set.disjoint_left.mp (hdisj hne)) (show ((max p.1 0) ^ ((4 : ℝ)⁻¹), p.2) ∈ _ from h1) h2
  let T := ∑ j : Fin r, t j
  have hEq_int (n : ℕ) : ∫ ω : witnessSpace n, (∏ j : Fin r, (descPochhammer ℝ (t j)).eval
      (rectCount (Finset.univ : Finset (Fin (n + 1))) (witnessDist n ω) (witnessMark n ω)
        (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) : ℝ)) ∂(witnessProb n) =
      (((n + 1).descFactorial T : ℕ) : ℝ) * ∏ j : Fin r, ((witnessLaw n).real (A j)) ^ (t j) := by
    have hprod_ind ω : (∏ j : Fin r, (descPochhammer ℝ (t j)).eval
        (rectCount (Finset.univ : Finset (Fin (n + 1))) (witnessDist n ω) (witnessMark n ω)
          (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) : ℝ)) =
        ∑ f : (Σ j : Fin r, Fin (t j)) ↪ Fin (n + 1),
          ({ω' : witnessSpace n | ∀ p, ω' (f p) ∈ A p.1}).indicator (1 : witnessSpace n → ℝ) ω := by
      simp_rw [show ∀ j, rectCount (Finset.univ : Finset (Fin (n + 1))) (witnessDist n ω)
          (witnessMark n ω) (if lc j then Set.Icc (a j) (b j) else Set.Ioc (a j) (b j)) (U j) =
          (Finset.univ.filter fun i : Fin (n + 1) ↦ ω i ∈ A j).card from fun j ↦
        rectCount_eq_card_filter _ _ _ _ _]
      rw [witness_prod_descPochhammer_eq t (fun j ↦ Finset.univ.filter fun i : Fin (n + 1) ↦
          ω i ∈ A j) fun _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          (Set.disjoint_left.mp (hA_disj hne)) h1 h2]
      exact Finset.sum_congr rfl fun f _ ↦ by
        by_cases h : ∀ p : (Σ j : Fin r, Fin (t j)), ω (f p) ∈ A p.1 <;> simp [h]
    simp_rw [hprod_ind]; rw [integral_finsetSum]
    · simp_rw [witness_hint_ind t A hA_meas n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_embedding_eq, Fintype.card_sigma, Fintype.card_fin]; rfl
    · exact fun f _ ↦ (integrable_const (1 : ℝ)).indicator (by
        rw [show {ω' : witnessSpace n | ∀ p, ω' (f p) ∈ A p.1} =
          ⋂ p, (fun ω' ↦ ω' (f p)) ⁻¹' A p.1 from by ext; simp]
        exact .iInter fun p ↦ (measurable_pi_apply (f p)) (hA_meas p.1))
  have hdesc : Tendsto (fun n : ℕ ↦ (((n + 1).descFactorial T : ℕ) : ℝ) / ((n : ℝ) + 1) ^ T)
      atTop (𝓝 1) := by
    simp_rw [show ∀ n : ℕ, (((n + 1).descFactorial T : ℕ) : ℝ) / ((n : ℝ) + 1) ^ T =
        ∏ u ∈ Finset.range T, (1 - (u : ℝ) / ((n : ℝ) + 1)) from fun n ↦ by
      rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range,
        show ((n : ℝ) + 1) ^ T = ∏ _u ∈ Finset.range T, ((n : ℝ) + 1) by simp,
        ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun u _ ↦ by
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; push_cast; ring]
    conv_rhs => rw [show (1 : ℝ) = ∏ _u ∈ Finset.range T, (1 : ℝ) by simp]
    exact tendsto_finsetProd _ fun u _ ↦ by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (u : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hmul_eq (n : ℕ) : (((n + 1).descFactorial T : ℕ) : ℝ) *
      ∏ j : Fin r, ((witnessLaw n).real (A j)) ^ (t j) =
      ((((n + 1).descFactorial T : ℕ) : ℝ) / ((n : ℝ) + 1) ^ T) *
        ∏ j : Fin r, (((n : ℝ) + 1) * (witnessLaw n).real (A j)) ^ (t j) := by
    rw [show ((n : ℝ) + 1) ^ T = ∏ j : Fin r, ((n : ℝ) + 1) ^ (t j) by
      simp only [T, Finset.prod_pow_eq_pow_sum]]
    simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, ← mul_assoc,
      div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity)]
  change Tendsto _ atTop _; simp_rw [hEq_int, hmul_eq]
  simpa only [one_mul] using
    hdesc.mul (tendsto_finsetProd _ fun j _ ↦ (witness_prob_lim (hlc j) (hab j)).pow (t j))

/-- **Non-vacuity witness** on the nontrivial two-point mark space `Fin 2` with uniform mark law
`μM = 1/2 (δ₀ + δ₁)` and Weibull intensity `Λr t = max t 0 ^ 4`: realized by i.i.d.
`(expMeasure (1 / (n + 1))).prod μM` points `(T_i, M_i)` with `d_i = (max T_i 0)^(1/4)`. -/
theorem exists_markedWeibullPoissonWitness :
    ∃ (μM : Measure (Fin 2)) (Λr : ℝ → ℝ≥0) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (mΩ n)) (E : ∀ n, Ω n → Finset (Fin (n + 1)))
      (d : ∀ n, Ω n → Fin (n + 1) → ℝ) (m : ∀ n, Ω n → Fin (n + 1) → Fin 2),
      IsProbabilityMeasure μM ∧ (∀ n, IsProbabilityMeasure (P n)) ∧
      ContinuousOn Λr (Set.Ici 0) ∧ StrictMonoOn Λr (Set.Ici 0) ∧
      Λr 0 = 0 ∧ Tendsto Λr atTop atTop ∧
      (∀ n, ∀ᵐ ω ∂(P n), Set.InjOn (d n ω) (E n ω) ∧ ∀ e ∈ E n ω, 0 ≤ d n ω e) ∧
      μM.real ({0} : Set (Fin 2)) = 1 / 2 ∧
      Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) 1 ≤ 1}) atTop
        (𝓝 (regularizedGamma 1 1)) ∧
      Tendsto (fun n ↦ (P n).real {ω | kthSmallestDist (E n ω) (d n ω) 1 ≤ 1 ∧
        kthSmallestMark (E n ω) (d n ω) (m n ω) 1 ∈ ({0} : Set (Fin 2))}) atTop
        (𝓝 (regularizedGamma 1 1 * (1 / 2))) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        kthSmallestMark (E n ω) (d n ω) (m n ω) 1 ∈ ({0} : Set (Fin 2))}) atTop (𝓝 (1 / 2)) := by
  have hΛ_cont : ContinuousOn witnessIntensity (Set.Ici 0) := by
    have heq : witnessIntensity = fun t ↦ Real.toNNReal t ^ 4 := funext fun t ↦
      NNReal.eq (by simp [witnessIntensity_coe, Real.coe_toNNReal'])
    rw [heq]; fun_prop
  have hΛ_mono : StrictMonoOn witnessIntensity (Set.Ici 0) := fun a ha b hb hab ↦ by
    rw [← NNReal.coe_lt_coe, witnessIntensity_coe, witnessIntensity_coe,
      max_eq_left ha, max_eq_left hb]
    exact pow_lt_pow_left₀ hab ha (by norm_num)
  have hμ0 : witnessMarkLaw.real ({0} : Set (Fin 2)) = 1 / 2 := by
    simp [witnessMarkLaw, Measure.real]
  have hΛ_top : Tendsto witnessIntensity atTop atTop := Filter.tendsto_atTop.mpr fun b ↦
    (eventually_ge_atTop (max (b : ℝ) 1)).mono fun t ht ↦ by
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      rw [← NNReal.coe_le_coe, witnessIntensity_coe, max_eq_left (zero_le_one.trans ht1)]
      exact (le_max_left (b : ℝ) 1).trans (ht.trans (le_self_pow₀ ht1 (by norm_num)))
  have hΛ_zero : witnessIntensity 0 = 0 := NNReal.eq (by simp [witnessIntensity_coe])
  have hΛ1 : witnessIntensity 1 = 1 := NNReal.eq (by simp [witnessIntensity_coe])
  refine ⟨witnessMarkLaw, witnessIntensity, witnessSpace, fun _ ↦ inferInstance,
    witnessProb, fun _ _ ↦ Finset.univ, witnessDist, witnessMark,
    inferInstance, fun _ ↦ inferInstance, hΛ_cont, hΛ_mono, hΛ_zero, hΛ_top,
    witness_hreg, hμ0, ?_⟩
  simpa only [hμ0, hΛ1, NNReal.coe_one, Nat.cast_one] using
    tendsto_kthSmallestDist_and_kthSmallestMark_of_factorialMoment (M := Fin 2)
      (μM := witnessMarkLaw) (Λr := witnessIntensity) hΛ_cont hΛ_mono hΛ_zero hΛ_top
      witness_hreg (fun n lc {a b} _ _ _ {U} hU ↦ witness_hmeas n lc a b U hU)
      (fun r lc a b U _ _ hU _ t ↦ witness_hint lc a b U hU t)
      (fun r lc a b U hlc hab hU hdisj t ↦ by
        have heq j : (((witnessIntensity (b j) - witnessIntensity (a j)) *
            ⟨witnessMarkLaw.real (U j), measureReal_nonneg⟩ : ℝ≥0) : ℝ) =
            ((b j) ^ 4 - (a j) ^ 4) * witnessMarkLaw.real (U j) := by
          have hm := hΛ_mono.monotoneOn (hab j).1 ((hab j).1.trans (hab j).2.le) (hab j).2.le
          change ((witnessIntensity (b j) - witnessIntensity (a j) : ℝ≥0) : ℝ) *
            witnessMarkLaw.real (U j) = _
          rw [NNReal.coe_sub hm, witnessIntensity_coe, witnessIntensity_coe,
            max_eq_left ((hab j).1.trans (hab j).2.le), max_eq_left (hab j).1]
        simpa only [← heq] using witness_hfac lc a b U hlc hab hU hdisj t)
      le_rfl zero_lt_one (measurableSet_singleton 0)

end ProbabilityTheory
