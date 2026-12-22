module

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Sequential Binomial and Hierarchical Multinomial Decompositions

Structural decompositions of `TauCeti.Probability.multinomialMeasure` and finite i.i.d.
categorical sampling:

1. **Sequential binomial decomposition**: `condHeadProb`, `tailCondSimplex`, `seqCondProb`,
   `seqBinomialMeasure`, and `seqBinomialPrefixMeasure`, matching `multinomialMeasure m p` for
   all `N ≥ 1` (`seqBinomialMeasure_eq_multinomialMeasure`).
2. **Hierarchical (grouped) multinomial decomposition and i.i.d. categorical sampling**:
   `fiberCondSimplex`, `groupedFiberMeasure`, `multinomialMeasure_eq_grouped_bind`,
   `categoricalGroupCounts`, `categoricalItemCounts`, `fiberOrderSample`, conditional independence
   and law of `fiberOrderSample`, and `iid_categorical_eq_grouped_multinomial`.
3. **Concrete non-vacuity witnesses**: explicit evaluations on `Fin 3` (`m = 2`) and
   `Fin 4 → Fin 2` (asymmetric interior and zero-weight fiber boundary simplices).

## Main declarations

- `Convexity.StdSimplex.condHeadProb`, `Convexity.StdSimplex.tailCondSimplex`,
  `Convexity.StdSimplex.seqCondProb`, `Convexity.StdSimplex.fiberCondSimplex`.
- `ProbabilityTheory.seqBinomialMeasure`, `ProbabilityTheory.seqBinomialMeasure_succ_eq_bind`,
  `ProbabilityTheory.seqBinomialPrefixMeasure`,
  `ProbabilityTheory.seqBinomialMeasure_succ_eq_prefix_map_snoc`,
  `ProbabilityTheory.seqBinomialMeasure_eq_multinomialMeasure`.
- `ProbabilityTheory.groupedFiberMeasure`,
  `ProbabilityTheory.multinomialMeasure_eq_grouped_bind`.
- `ProbabilityTheory.categoricalGroupCounts`, `ProbabilityTheory.categoricalItemCounts`,
  `ProbabilityTheory.fiberOrderSample`,
  `ProbabilityTheory.map_categoricalGroupCounts_pi_categoricalMeasure`,
  `ProbabilityTheory.map_categoricalItemCounts_pi_categoricalMeasure`,
  `ProbabilityTheory.cond_pi_categoricalMeasure_map_fiberOrderSample`,
  `ProbabilityTheory.iIndepFun_fiberOrderSample_cond_pi_categoricalMeasure`,
  `ProbabilityTheory.cond_pi_categoricalMeasure_map_categoricalItemCounts`,
  `ProbabilityTheory.iid_categorical_eq_grouped_multinomial`.
- `ProbabilityTheory.finThreeSeqBinomialWitness`,
  `ProbabilityTheory.finFourTwoGroupedWitness`,
  `ProbabilityTheory.finFourTwoZeroFiberWitness`.

## References

* Lilith Orion Hafner, Adriano Meligrana, *Exact and Efficient Sampling from Dynamic Discrete
  Distributions with Finite-Precision Weights*, arXiv:2506.14062 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Conditional probabilities and restricted simplices -/

namespace Convexity.StdSimplex

section SequentialSimplex

variable {N : ℕ}

/-- First cell probability `p.weights 0` of a simplex on `Fin (N + 1)`, in `unitInterval`. -/
def condHeadProb (p : StdSimplex ℝ≥0 (Fin (N + 1))) : unitInterval := p.multinomialCellProbability 0

/-- Definitional unfolding of `Convexity.StdSimplex.condHeadProb`. -/
theorem condHeadProb_def (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    p.condHeadProb = p.multinomialCellProbability 0 := rfl

@[simp] theorem coe_condHeadProb (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    (p.condHeadProb : ℝ) = p.weights 0 := coe_multinomialCellProbability p 0

@[simp] theorem condHeadProb_eq_zero_iff (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    p.condHeadProb = 0 ↔ p.weights 0 = 0 := multinomialCellProbability_eq_zero_iff

@[simp] theorem condHeadProb_eq_one_iff (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    p.condHeadProb = 1 ↔ p.weights 0 = 1 := multinomialCellProbability_eq_one_iff

/-- Conditional simplex on `Fin N` obtained by removing coordinate `0` and normalizing
`p.weights i.succ` by `1 - p.weights 0`, assuming `p.weights 0 < 1`. -/
def tailCondSimplex (p : StdSimplex ℝ≥0 (Fin (N + 1))) (hp : p.weights 0 < 1) :
    StdSimplex ℝ≥0 (Fin N) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin N ↦ p.weights i.succ / (1 - p.weights 0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
    have hsum : p.weights 0 + ∑ i : Fin N, p.weights i.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact p.total_of_fintype
    rw [eq_tsub_of_add_eq ((add_comm _ _).trans hsum)]
    exact div_self (ne_of_gt (tsub_pos_of_lt hp))

@[simp, grind =] theorem weights_tailCondSimplex_apply (p : StdSimplex ℝ≥0 (Fin (N + 1)))
    (hp : p.weights 0 < 1) (i : Fin N) :
    (p.tailCondSimplex hp).weights i = p.weights i.succ / (1 - p.weights 0) := by
  simp [tailCondSimplex]

theorem coe_weights_tailCondSimplex_apply (p : StdSimplex ℝ≥0 (Fin (N + 1)))
    (hp : p.weights 0 < 1) (i : Fin N) :
    ((p.tailCondSimplex hp).weights i : ℝ) =
      (p.weights i.succ : ℝ) / (1 - (p.weights 0 : ℝ)) := by
  rw [weights_tailCondSimplex_apply, NNReal.coe_div, NNReal.coe_sub (p.weights_apply_le_one 0),
    NNReal.coe_one]

private lemma prefix_sum_add_weight_le_one (p : StdSimplex ℝ≥0 (Fin N)) (k : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), p.weights j) + p.weights k ≤ 1 := by
  have hk : k ∉ Finset.univ.filter (fun j : Fin N ↦ j < k) := by simp
  calc (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), p.weights j) + p.weights k
      = p.weights k + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), p.weights j :=
        add_comm _ _
    _ = ∑ j ∈ insert k (Finset.univ.filter (fun j : Fin N ↦ j < k)), p.weights j :=
        (Finset.sum_insert hk).symm
    _ ≤ ∑ j : Fin N, p.weights j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 1 := p.total_of_fintype

/-- Sequential conditional probability `p_k / (1 - ∑_{j < k} p_j)` at stage `k : Fin N`, valued in
`unitInterval` (taking `0` via totalized division when `∑_{j < k} p_j = 1`). -/
def seqCondProb (p : StdSimplex ℝ≥0 (Fin N)) (k : Fin N) : unitInterval :=
  ⟨(p.weights k : ℝ) / (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k),
      (p.weights j : ℝ)), by
    have h : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (p.weights j : ℝ)) +
        (p.weights k : ℝ) ≤ 1 := by exact_mod_cast prefix_sum_add_weight_le_one p k
    exact div_nonneg (NNReal.coe_nonneg _) (by linarith [NNReal.coe_nonneg (p.weights k)]), by
    have h : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (p.weights j : ℝ)) +
        (p.weights k : ℝ) ≤ 1 := by exact_mod_cast prefix_sum_add_weight_le_one p k
    have hsub : 0 ≤ 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (p.weights j : ℝ) := by
      linarith [NNReal.coe_nonneg (p.weights k)]
    rcases eq_or_lt_of_le hsub with hzero | hpos
    · rw [← hzero, div_zero]; norm_num
    · exact (div_le_one hpos).mpr (by linarith)⟩

@[simp, grind =] theorem coe_seqCondProb (p : StdSimplex ℝ≥0 (Fin N)) (k : Fin N) :
    (p.seqCondProb k : ℝ) = (p.weights k : ℝ) /
      (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (p.weights j : ℝ)) := rfl

@[simp] theorem seqCondProb_zero (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    p.seqCondProb 0 = p.condHeadProb := by ext; simp [seqCondProb]

/-- Shifting `seqCondProb` to the tail conditional simplex advances the index by `Fin.succ`. -/
@[simp] theorem seqCondProb_tailCondSimplex (p : StdSimplex ℝ≥0 (Fin (N + 1)))
    (hp : p.weights 0 < 1) (k : Fin N) :
    (p.tailCondSimplex hp).seqCondProb k = p.seqCondProb k.succ := by
  ext; simp only [coe_seqCondProb, coe_weights_tailCondSimplex_apply]
  have h10_ne : (1 - (p.weights 0 : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hfilter : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j < k.succ), (p.weights j : ℝ) =
      (p.weights 0 : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k),
        (p.weights j.succ : ℝ) := by
    have hsplit : Finset.univ.filter (fun j : Fin (N + 1) ↦ j < k.succ) =
        insert 0 ((Finset.univ.filter (fun j : Fin N ↦ j < k)).map (Fin.succEmb N)) := by
      ext j; induction j using Fin.cases with | zero => simp | succ i => simp [Fin.succ_lt_succ_iff]
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]; rfl
  rw [hfilter, ← Finset.sum_div,
    show 1 - (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (p.weights j.succ : ℝ)) /
        (1 - (p.weights 0 : ℝ)) =
      (1 - ((p.weights 0 : ℝ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < k), (p.weights j.succ : ℝ))) /
        (1 - (p.weights 0 : ℝ)) by field_simp [h10_ne]; ring]
  rw [div_div_div_cancel_right₀ h10_ne]

end SequentialSimplex

section FiberSimplex

variable {J I : Type*} [Finite J]

/-- A fiber `{j : J // g j = i}` whose mapped simplex weight `(p.map g).weights i` is nonzero is
nonempty. -/
theorem nonempty_fiber_of_weights_map_ne_zero (p : StdSimplex ℝ≥0 J) (g : J → I) (i : I)
    (hi : (p.map g).weights i ≠ 0) : Nonempty {j : J // g j = i} := by
  classical
  let _ : Fintype J := Fintype.ofFinite J; rw [weights_map_apply] at hi; by_contra hne
  exact hi (Finset.sum_eq_zero fun j hj ↦ (hne ⟨j, (Finset.mem_filter.mp hj).2⟩).elim)

/-- Conditional probability simplex on `{j : J // g j = i}` normalizing `p.weights j` by
`(p.map g).weights i` whenever `(p.map g).weights i ≠ 0`. -/
def fiberCondSimplex (p : StdSimplex ℝ≥0 J) (g : J → I) (i : I)
    (hi : (p.map g).weights i ≠ 0) : StdSimplex ℝ≥0 {j : J // g j = i} where
  weights := let _ : Fintype {j : J // g j = i} := Fintype.ofFinite _
    Finsupp.equivFunOnFinite.symm fun j : {j : J // g j = i} ↦ p.weights j.val / (p.map g).weights i
  nonneg _ := bot_le
  total := by
    classical
    let _ : Fintype J := Fintype.ofFinite J; rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
    have hsub : (∑ j : {j : J // g j = i}, p.weights j.val) = (p.map g).weights i := by
      rw [weights_map_apply]
      convert (Finset.sum_subtype (p := fun j : J ↦ g j = i)
        (Finset.univ.filter fun j : J ↦ g j = i)
        (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
        (fun j ↦ p.weights j)).symm
    rw [hsub]; exact div_self hi

@[simp, grind =] theorem weights_fiberCondSimplex_apply (p : StdSimplex ℝ≥0 J) (g : J → I)
    (i : I) (hi : (p.map g).weights i ≠ 0) (j : {j : J // g j = i}) :
    (p.fiberCondSimplex g i hi).weights j = p.weights j.val / (p.map g).weights i := by
  classical simp [fiberCondSimplex]

theorem coe_weights_fiberCondSimplex_apply (p : StdSimplex ℝ≥0 J) (g : J → I) (i : I)
    (hi : (p.map g).weights i ≠ 0) (j : {j : J // g j = i}) :
    ((p.fiberCondSimplex g i hi).weights j : ℝ) =
      (p.weights j.val : ℝ) / ((p.map g).weights i : ℝ) := by
  rw [weights_fiberCondSimplex_apply, NNReal.coe_div]

end FiberSimplex

end Convexity.StdSimplex

open TauCeti.Probability

namespace ProbabilityTheory

/-! ### Sequential binomial construction of multinomial measures -/

section SequentialBinomial

private lemma binomial_one_eq_dirac (m : ℕ) :
    binomial m (1 : unitInterval) = Measure.dirac m := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [binomial_singleton, Measure.dirac_apply' _ (MeasurableSet.singleton k)]
  by_cases hkm : k = m
  · subst hkm; simp
  · rcases lt_or_gt_of_ne hkm with hlt | hgt
    · simp [Nat.sub_ne_zero_of_lt hlt, hkm]
    · simp [Nat.choose_eq_zero_of_lt hgt, hkm]

private lemma binomial_zero_eq_dirac (m : ℕ) :
    binomial m (0 : unitInterval) = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [binomial_singleton, Measure.dirac_apply' _ (MeasurableSet.singleton k)]
  by_cases hk0 : k = 0 <;> simp [hk0]

private lemma simplex_tail_zero_of_head_eq_one {N : ℕ} (p : StdSimplex ℝ≥0 (Fin (N + 1)))
    (hp : p.weights 0 = 1) (j : Fin N) : p.weights j.succ = 0 := by
  have hsum : p.weights 0 + ∑ i : Fin N, p.weights i.succ = 1 := by
    rw [← Fin.sum_univ_succ]; exact p.total_of_fintype
  have htail : ∑ i : Fin N, p.weights i.succ = 0 := by
    simpa [hp] using eq_tsub_of_add_eq ((add_comm _ _).trans hsum)
  exact Finset.sum_eq_zero_iff.mp htail j (Finset.mem_univ j)

/-- Sequential binomial realization of the `N`-category multinomial distribution with `m` trials
and cell probabilities `p : StdSimplex ℝ≥0 (Fin N)`. -/
def seqBinomialMeasure : (N : ℕ) → ℕ → StdSimplex ℝ≥0 (Fin N) → Measure (Fin N → ℕ)
  | 0, _, _ => Measure.dirac Fin.elim0
  | N + 1, m, p => (binomial m p.condHeadProb).bind fun c₀ ↦
      if hp : p.weights 0 = 1 then Measure.dirac (Fin.cons (α := fun _ ↦ ℕ) c₀ (fun _ ↦ 0))
      else (seqBinomialMeasure N (m - c₀)
          (p.tailCondSimplex (lt_of_le_of_ne (p.weights_apply_le_one 0) hp))).map (Fin.cons c₀)

@[simp] theorem seqBinomialMeasure_zero (m : ℕ) (p : StdSimplex ℝ≥0 (Fin 0)) :
    seqBinomialMeasure 0 m p = Measure.dirac Fin.elim0 := rfl

/-- Explicit one-step `Measure.bind` unfolding of `seqBinomialMeasure (N + 1) m p`. -/
theorem seqBinomialMeasure_succ_eq_bind (N m : ℕ) (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    seqBinomialMeasure (N + 1) m p =
      (binomial m (p.multinomialCellProbability 0)).bind fun c₀ ↦
        if hp : p.weights 0 = 1 then Measure.dirac (Fin.cons (α := fun _ ↦ ℕ) c₀ (fun _ ↦ 0))
        else (seqBinomialMeasure N (m - c₀)
            (p.tailCondSimplex (lt_of_le_of_ne (p.weights_apply_le_one 0) hp))).bind
            fun rest ↦ Measure.dirac (Fin.cons c₀ rest) := by
  change (binomial m p.condHeadProb).bind _ = _
  congr 1; funext c₀; split_ifs with hp
  · rfl
  · exact (Measure.bind_dirac_eq_map _ (measurable_of_countable _)).symm

@[simp] theorem seqBinomialMeasure_one (m : ℕ) (p : StdSimplex ℝ≥0 (Fin 1)) :
    seqBinomialMeasure 1 m p = Measure.dirac (fun _ ↦ m) := by
  have hp : p.weights 0 = 1 := StdSimplex.weights_apply_eq_one p 0
  rw [seqBinomialMeasure_succ_eq_bind, ← StdSimplex.condHeadProb_def,
    (StdSimplex.condHeadProb_eq_one_iff p).2 hp, binomial_one_eq_dirac]
  simp only [hp, ↓reduceDIte]; rw [Measure.dirac_bind (measurable_of_countable _)]
  congr 1; ext i; fin_cases i; simp

instance isProbabilityMeasure_seqBinomialMeasure (N m : ℕ) (p : StdSimplex ℝ≥0 (Fin N)) :
    IsProbabilityMeasure (seqBinomialMeasure N m p) := by
  induction N generalizing m with
  | zero => rw [seqBinomialMeasure_zero]; infer_instance
  | succ N ih =>
    rw [seqBinomialMeasure_succ_eq_bind]; refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
    have hprob : ∀ c₀, (if hp : p.weights 0 = 1 then
        Measure.dirac (Fin.cons (α := fun _ ↦ ℕ) c₀ (fun _ ↦ 0))
        else (seqBinomialMeasure N (m - c₀)
          (p.tailCondSimplex (lt_of_le_of_ne (p.weights_apply_le_one 0) hp))).bind
          fun rest ↦ Measure.dirac (Fin.cons c₀ rest)) Set.univ = 1 := fun c₀ ↦ by
      split_ifs with hp
      · simp
      · have _ := ih (m - c₀) (p.tailCondSimplex (lt_of_le_of_ne (p.weights_apply_le_one 0) hp))
        rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp
    simp_rw [hprob]; simp

/-- Iterative prefix measure drawing coordinates `0, 1, ..., r - 1` sequentially with binomial
trials `Bin(m - ∑_{j < k} c_j, p.seqCondProb k)`. -/
def seqBinomialPrefixMeasure {N : ℕ} (m : ℕ) (p : StdSimplex ℝ≥0 (Fin N)) :
    (r : ℕ) → r ≤ N → Measure (Fin r → ℕ)
  | 0, _ => Measure.dirac Fin.elim0
  | r + 1, hr => (seqBinomialPrefixMeasure m p r (Nat.le_of_succ_le hr)).bind fun c ↦
      (binomial (m - ∑ j : Fin r, c j) (p.seqCondProb ⟨r, hr⟩)).map
        (Fin.snoc (α := fun _ ↦ ℕ) c)

@[simp] theorem seqBinomialPrefixMeasure_zero {N : ℕ} (m : ℕ) (p : StdSimplex ℝ≥0 (Fin N))
    (h0 : 0 ≤ N) : seqBinomialPrefixMeasure m p 0 h0 = Measure.dirac Fin.elim0 := rfl

theorem seqBinomialPrefixMeasure_succ_eq_bind {N : ℕ} (m : ℕ) (p : StdSimplex ℝ≥0 (Fin N))
    (r : ℕ) (hr : r + 1 ≤ N) :
    seqBinomialPrefixMeasure m p (r + 1) hr =
      (seqBinomialPrefixMeasure m p r (Nat.le_of_succ_le hr)).bind fun c ↦
        (binomial (m - ∑ j : Fin r, c j) (p.seqCondProb ⟨r, hr⟩)).bind
          fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x) := by
  change (seqBinomialPrefixMeasure m p r (Nat.le_of_succ_le hr)).bind _ = _
  congr 1; funext c; exact (Measure.bind_dirac_eq_map _ (measurable_of_countable _)).symm

instance isProbabilityMeasure_seqBinomialPrefixMeasure {N : ℕ} (m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin N)) (r : ℕ) (hr : r ≤ N) :
    IsProbabilityMeasure (seqBinomialPrefixMeasure m p r hr) := by
  induction r with
  | zero => rw [seqBinomialPrefixMeasure_zero]; infer_instance
  | succ r ih =>
    rw [seqBinomialPrefixMeasure_succ_eq_bind]; have _ := ih (Nat.le_of_succ_le hr); refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
    have hinner : ∀ c, ((binomial (m - ∑ j : Fin r, c j)
        (p.seqCondProb ⟨r, hr⟩)).bind
        fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x)) Set.univ = 1 := fun c ↦ by
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp
    simp_rw [hinner]; simp

/-- Along `seqBinomialPrefixMeasure`, the prefix sum never exceeds `m` almost surely. -/
theorem ae_sum_le_seqBinomialPrefixMeasure {N : ℕ} (m : ℕ) (p : StdSimplex ℝ≥0 (Fin N))
    (r : ℕ) (hr : r ≤ N) :
    ∀ᵐ c : Fin r → ℕ ∂seqBinomialPrefixMeasure m p r hr, ∑ j : Fin r, c j ≤ m := by
  induction r with
  | zero => rw [seqBinomialPrefixMeasure_zero, ae_dirac_eq]; simp
  | succ r ih =>
    rw [seqBinomialPrefixMeasure_succ_eq_bind, ae_iff,
      Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable]
    have hzero : (fun c : Fin r → ℕ ↦ ((binomial (m - ∑ j : Fin r, c j)
        (p.seqCondProb ⟨r, hr⟩)).bind fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x))
        {c' | ¬ ∑ j, c' j ≤ m}) =ᵐ[seqBinomialPrefixMeasure m p r (Nat.le_of_succ_le hr)] 0 := by
      filter_upwards [ih (Nat.le_of_succ_le hr)] with c hc
      rw [Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable]
      have hae : ∀ᵐ x ∂binomial (m - ∑ j : Fin r, c j) (p.seqCondProb ⟨r, hr⟩),
          x ≤ m - ∑ j : Fin r, c j := ae_le_of_hasLaw_binomial HasLaw.id
      have hsub : (fun x : ℕ ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x)
          {c' | ¬ ∑ j, c' j ≤ m}) =ᵐ[
          binomial (m - ∑ j : Fin r, c j) (p.seqCondProb ⟨r, hr⟩)] 0 := by
        filter_upwards [hae] with x hx
        have hsum : ∑ j : Fin (r + 1), Fin.snoc (α := fun _ ↦ ℕ) c x j ≤ m := by
          rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact le_trans (Nat.add_le_add_left hx _) (Nat.add_sub_of_le hc).le
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (by simpa using hsum)]; rfl
      rw [lintegral_congr_ae hsub]; simp
    rw [lintegral_congr_ae hzero]; simp

private lemma fin_snoc_cons {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) a f) b =
      Fin.cons (α := fun _ ↦ α) a (Fin.snoc (α := fun _ ↦ α) f b) := by
  ext i; induction i using Fin.cases with
  | zero => simp
  | succ j => induction j using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast k => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ, ← Fin.succ_castSucc,
        Fin.cons_succ, Fin.snoc_castSucc]

private lemma fin_snoc_cons_zero {n : ℕ} (m : ℕ) :
    Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin n ↦ 0)) 0 =
      Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin (n + 1) ↦ 0) := by
  rw [fin_snoc_cons]; congr 1; ext i; induction i using Fin.lastCases <;> simp

private lemma seqBinomialPrefixMeasure_succ_of_weights_zero_lt_one {N : ℕ} (m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin (N + 1))) (hp : p.weights 0 < 1) (r : ℕ) (hr : r ≤ N) :
    seqBinomialPrefixMeasure m p (r + 1) (Nat.succ_le_succ hr) =
      (binomial m p.condHeadProb).bind fun c₀ ↦
        (seqBinomialPrefixMeasure (m - c₀) (p.tailCondSimplex hp) r hr).map (Fin.cons c₀) := by
  induction r with
  | zero =>
    rw [seqBinomialPrefixMeasure_succ_eq_bind, seqBinomialPrefixMeasure_zero,
      Measure.dirac_bind (measurable_of_countable _),
      show (⟨0, Nat.succ_le_succ hr⟩ : Fin (N + 1)) = 0 from rfl, StdSimplex.seqCondProb_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
    rw [Measure.bind_dirac_eq_map _ (measurable_of_countable _)]; symm
    have hcon : (fun c₀ : ℕ ↦ (seqBinomialPrefixMeasure (m - c₀) (p.tailCondSimplex hp) 0 hr).map
        (Fin.cons c₀)) = fun c₀ : ℕ ↦
          Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 c₀) := by
      funext c₀; rw [seqBinomialPrefixMeasure_zero, Measure.map_dirac' (measurable_of_countable _)]
      congr 1; ext i; rw [show i = Fin.last 0 from Fin.ext (by omega), Fin.snoc_last]; rfl
    rw [hcon, Measure.bind_dirac_eq_map _ (measurable_of_countable _)]
  | succ r ih =>
    rw [seqBinomialPrefixMeasure_succ_eq_bind, ih (Nat.le_of_succ_le hr),
      Measure.bind_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
    congr 1; funext c₀
    rw [Measure.bind_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    have hinner : (fun c : Fin r → ℕ ↦
          (binomial (m - ∑ j : Fin (r + 1), Fin.cons c₀ c j)
            (p.seqCondProb ⟨r + 1, Nat.succ_le_succ hr⟩)).bind
            fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons c₀ c) x)) =
        fun c : Fin r → ℕ ↦ ((binomial ((m - c₀) - ∑ j : Fin r, c j)
            ((p.tailCondSimplex hp).seqCondProb ⟨r, hr⟩)).bind
            fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x)).map (Fin.cons c₀) := by
      funext c
      have hsum : m - ∑ j : Fin (r + 1), Fin.cons c₀ c j = (m - c₀) - ∑ j : Fin r, c j := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rw [Nat.sub_add_eq]
      have hprob : p.seqCondProb ⟨r + 1, Nat.succ_le_succ hr⟩ =
          (p.tailCondSimplex hp).seqCondProb ⟨r, hr⟩ :=
        (StdSimplex.seqCondProb_tailCondSimplex p hp ⟨r, hr⟩).symm
      rw [hsum, hprob, Measure.map_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
      congr 1; funext x; rw [Measure.map_dirac' (measurable_of_countable _), fin_snoc_cons]
    rw [hinner, ← Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable, ← seqBinomialPrefixMeasure_succ_eq_bind]

private lemma seqBinomialPrefixMeasure_ae_eq_cons_of_weights_zero_eq_one {N : ℕ} (m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin (N + 1))) (hp : p.weights 0 = 1) (r : ℕ) (hr : r ≤ N) :
    ∀ᵐ c : Fin (r + 1) → ℕ ∂seqBinomialPrefixMeasure m p (r + 1) (Nat.succ_le_succ hr),
      c = Fin.cons (α := fun _ ↦ ℕ) m (fun _ ↦ 0) := by
  induction r with
  | zero =>
    rw [seqBinomialPrefixMeasure_succ_eq_bind, seqBinomialPrefixMeasure_zero,
      Measure.dirac_bind (measurable_of_countable _),
      show (⟨0, Nat.succ_le_succ hr⟩ : Fin (N + 1)) = 0 from rfl,
      StdSimplex.seqCondProb_zero, (StdSimplex.condHeadProb_eq_one_iff p).2 hp]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
    rw [binomial_one_eq_dirac, Measure.dirac_bind (measurable_of_countable _), ae_dirac_eq]
    ext i; rw [show i = Fin.last 0 from Fin.ext (by omega), Fin.snoc_last]; rfl
  | succ r ih =>
    have hprob : p.seqCondProb ⟨r + 1, Nat.succ_le_succ hr⟩ = 0 := by
      ext; change (p.weights ⟨r + 1, Nat.succ_le_succ hr⟩ : ℝ) / _ = 0
      rw [show p.weights ⟨r + 1, Nat.succ_le_succ hr⟩ = p.weights (⟨r, hr⟩ : Fin N).succ from rfl,
        simplex_tail_zero_of_head_eq_one p hp ⟨r, hr⟩]; simp
    rw [seqBinomialPrefixMeasure_succ_eq_bind, ae_iff,
      Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable]
    have hzero : (fun c : Fin (r + 1) → ℕ ↦ ((binomial
        (m - ∑ j : Fin (r + 1), c j) (p.seqCondProb ⟨r + 1, Nat.succ_le_succ hr⟩)).bind
        fun x ↦ Measure.dirac (Fin.snoc c x))
        {c' | ¬ c' = Fin.cons (α := fun _ ↦ ℕ) m (fun _ ↦ 0)}) =ᵐ[
        seqBinomialPrefixMeasure m p (r + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hr))] 0 := by
      filter_upwards [ih (Nat.le_of_succ_le hr)] with c hc; subst hc
      have hsum : ∑ j : Fin (r + 1), Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin r ↦ 0) j = m := by
        rw [Fin.sum_univ_succ]; simp
      rw [hsum, Nat.sub_self, hprob, binomial_zero_eq_dirac,
        Measure.dirac_bind (measurable_of_countable _)]; simp [fin_snoc_cons_zero]
    rw [lintegral_congr_ae hzero]; simp

/-- Equivalence between `seqBinomialMeasure (N + 1) m p` and the iterative prefix-sum
construction using `p.seqCondProb` followed by the deterministic residual `m - ∑ j, c j`. -/
theorem seqBinomialMeasure_succ_eq_prefix_map_snoc (N m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    seqBinomialMeasure (N + 1) m p =
      (seqBinomialPrefixMeasure m p N (Nat.le_succ N)).map
        fun c ↦ Fin.snoc (α := fun _ ↦ ℕ) c (m - ∑ j : Fin N, c j) := by
  induction N generalizing m with
  | zero =>
    rw [seqBinomialMeasure_one, seqBinomialPrefixMeasure_zero,
      Measure.map_dirac' (measurable_of_countable _)]; congr 1
  | succ N ih =>
    by_cases hp : p.weights 0 = 1
    · have hleft : seqBinomialMeasure (N + 2) m p =
          Measure.dirac (Fin.cons (α := fun _ ↦ ℕ) m (fun _ ↦ 0)) := by
        rw [seqBinomialMeasure_succ_eq_bind, ← StdSimplex.condHeadProb_def,
          (StdSimplex.condHeadProb_eq_one_iff p).2 hp, binomial_one_eq_dirac,
          Measure.dirac_bind (measurable_of_countable _)]; simp [hp]
      have hae : ∀ᵐ c : Fin (N + 1) → ℕ ∂seqBinomialPrefixMeasure m p (N + 1) (Nat.le_succ _),
          Fin.snoc (α := fun _ ↦ ℕ) c (m - ∑ j : Fin (N + 1), c j) =
            Fin.cons (α := fun _ ↦ ℕ) m (fun _ ↦ 0) := by
        filter_upwards [seqBinomialPrefixMeasure_ae_eq_cons_of_weights_zero_eq_one m p hp N
          (Nat.le_succ N)] with c hc; subst hc
        have hsum : ∑ j : Fin (N + 1), Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin N ↦ 0) j = m := by
          rw [Fin.sum_univ_succ]; simp
        rw [hsum, Nat.sub_self, fin_snoc_cons_zero]
      rw [hleft, Measure.map_congr hae, Measure.map_const]; simp
    · have hp_lt : p.weights 0 < 1 := lt_of_le_of_ne (p.weights_apply_le_one 0) hp
      rw [seqBinomialMeasure_succ_eq_bind, ← StdSimplex.condHeadProb_def,
        seqBinomialPrefixMeasure_succ_of_weights_zero_lt_one m p hp_lt N (Nat.le_succ N),
        Measure.map_bind (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable]
      congr 1; funext c₀; simp only [hp, ↓reduceDIte]
      rw [Measure.bind_dirac_eq_map _ (measurable_of_countable _),
        ih (m - c₀) (p.tailCondSimplex hp_lt),
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      congr 1; funext c; simp only [Function.comp_apply]
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [Nat.sub_add_eq, fin_snoc_cons]

private lemma multinomial_fin_succ (N : ℕ) (k : Fin (N + 1) → ℕ) :
    Nat.multinomial Finset.univ k =
      (∑ i : Fin (N + 1), k i).choose (k 0) * Nat.multinomial Finset.univ (Fin.tail k) := by
  have hpos : 0 < ∏ i : Fin (N + 1), Nat.factorial (k i) := by positivity
  refine Nat.mul_left_cancel hpos ?_
  calc (∏ i : Fin (N + 1), Nat.factorial (k i)) * Nat.multinomial Finset.univ k
      = Nat.factorial (∑ i : Fin (N + 1), k i) := Nat.multinomial_spec _ _
    _ = Nat.factorial ((∑ i : Fin N, Fin.tail k i) + k 0) := by
      congr 1; rw [Fin.sum_univ_succ, add_comm]; rfl
    _ = ((∑ i : Fin N, Fin.tail k i) + k 0).choose (k 0) *
        Nat.factorial (∑ i : Fin N, Fin.tail k i) * Nat.factorial (k 0) :=
      (Nat.add_choose_mul_factorial_mul_factorial _ _).symm
    _ = (∑ i : Fin (N + 1), k i).choose (k 0) * ((∏ i : Fin N, Nat.factorial (Fin.tail k i)) *
        Nat.multinomial Finset.univ (Fin.tail k)) * Nat.factorial (k 0) := by
      rw [Nat.multinomial_spec, Fin.sum_univ_succ, add_comm]; rfl
    _ = (∏ i : Fin (N + 1), Nat.factorial (k i)) * ((∑ i : Fin (N + 1), k i).choose (k 0) *
        Nat.multinomial Finset.univ (Fin.tail k)) := by
      have hpr := Fin.prod_univ_succ (fun i ↦ Nat.factorial (k i))
      rw [show (∏ i : Fin N, Nat.factorial (Fin.tail k i)) =
          ∏ i : Fin N, Nat.factorial (k i.succ) from rfl, ← mul_assoc, mul_comm _ (k 0).factorial]
      conv_rhs => rw [hpr]
      ring

private lemma seqBinomialMeasure_succ_singleton_of_weights_zero_eq_one {N : ℕ} (m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin (N + 1))) (hp : p.weights 0 = 1) (k : Fin (N + 1) → ℕ) :
    seqBinomialMeasure (N + 1) m p {k} = multinomialMeasure m p {k} := by
  rw [seqBinomialMeasure_succ_eq_bind, ← StdSimplex.condHeadProb_def,
    (StdSimplex.condHeadProb_eq_one_iff p).2 hp, binomial_one_eq_dirac,
    Measure.dirac_bind (measurable_of_countable _)]
  simp only [hp, ↓reduceDIte, multinomialMeasure_singleton]
  rw [Measure.dirac_apply' _ (MeasurableSet.singleton k)]
  by_cases hk : k = Fin.cons (α := fun _ ↦ ℕ) m (fun _ ↦ 0)
  · subst hk
    have hsum : ∑ i : Fin (N + 1), Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin N ↦ 0) i = m := by
      rw [Fin.sum_univ_succ]; simp
    rw [Set.indicator_of_mem (Set.mem_singleton _)]
    simp only [↓reduceIte, hsum, multinomialWeight_def]
    have hmn : Nat.multinomial (Finset.univ : Finset (Fin (N + 1)))
        (Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin N ↦ 0)) = 1 := by
      have hpos : 0 < ∏ i : Fin (N + 1),
          Nat.factorial (Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin N ↦ 0) i) := by positivity
      refine Nat.mul_left_cancel hpos ?_
      rw [Nat.multinomial_spec, Fin.sum_univ_succ, Fin.prod_univ_succ]; simp
    rw [hmn, Fin.prod_univ_succ, hp]; simp
  · rw [Set.indicator_of_notMem (by simp [Ne.symm hk])]; split_ifs with hsum
    · have hex : ∃ i : Fin N, k i.succ ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hk; ext j; induction j using Fin.cases with
        | zero => have hsum' := hsum; rw [Fin.sum_univ_succ] at hsum'; simp_all
        | succ i => rw [Fin.cons_succ]; exact hnone i
      obtain ⟨i, hi⟩ := hex; rw [multinomialWeight_def, Fin.prod_univ_succ]
      have hprod0 : (∏ j : Fin N, (p.weights j.succ : ℝ≥0∞) ^ k j.succ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [simplex_tail_zero_of_head_eq_one p hp i, ENNReal.coe_zero, zero_pow hi])
      simp [hprod0]
    · rfl

/-- Sequential binomial realization matches `TauCeti.Probability.multinomialMeasure` for all
nonempty finite index types `Fin (N + 1)`, sample sizes `m : ℕ`, and simplex parameters `p`. -/
theorem seqBinomialMeasure_succ_eq_multinomialMeasure (N m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin (N + 1))) :
    seqBinomialMeasure (N + 1) m p = multinomialMeasure m p := by
  induction N generalizing m with
  | zero =>
    rw [seqBinomialMeasure_one]; refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton k), multinomialMeasure_singleton]
    have hp : p.weights 0 = 1 := StdSimplex.weights_apply_eq_one (X := Fin 1) p 0
    by_cases hk : k = fun _ ↦ m
    · subst hk; simp [multinomialWeight_def]
    · have hk0 : k 0 ≠ m := fun h ↦ hk (by ext i; fin_cases i; exact h)
      simp [hk, hk0]
  | succ N ih =>
    refine Measure.ext_of_singleton fun k ↦ ?_
    by_cases hp : p.weights 0 = 1
    · exact seqBinomialMeasure_succ_singleton_of_weights_zero_eq_one m p hp k
    · have hp_lt : p.weights 0 < 1 := lt_of_le_of_ne (p.weights_apply_le_one 0) hp
      let q : StdSimplex ℝ≥0 (Fin (N + 1)) := p.tailCondSimplex hp_lt
      rw [seqBinomialMeasure_succ_eq_bind, ← StdSimplex.condHeadProb_def,
        Measure.bind_apply (MeasurableSet.singleton k) (measurable_of_countable _).aemeasurable]
      have hterm : ∀ c₀ : ℕ,
          (if hp' : p.weights 0 = 1 then Measure.dirac (Fin.cons (α := fun _ ↦ ℕ) c₀ (fun _ ↦ 0))
          else (seqBinomialMeasure (N + 1) (m - c₀) (p.tailCondSimplex
            (lt_of_le_of_ne (p.weights_apply_le_one 0) hp'))).bind
            fun rest ↦ Measure.dirac (Fin.cons c₀ rest)) {k} =
            if c₀ = k 0 then multinomialMeasure (m - k 0) q {Fin.tail k} else 0 := by
        intro c₀; simp only [hp, ↓reduceDIte]
        rw [Measure.bind_dirac_eq_map _ (measurable_of_countable _), ih (m - c₀) q,
          Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton k)]
        by_cases hc : c₀ = k 0
        · subst hc
          rw [show (Fin.cons (k 0)) ⁻¹' {k} = ({Fin.tail k} : Set (Fin (N + 1) → ℕ)) from by
            ext rest; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun h ↦ by rw [← h]; ext i; simp, fun h ↦ by rw [h]; exact Fin.cons_self_tail k⟩]
          simp
        · rw [show (Fin.cons c₀) ⁻¹' {k} = (∅ : Set (Fin (N + 1) → ℕ)) from by
            ext rest; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]; exact fun h ↦ hc (by simpa using congrFun h 0), measure_empty]
          simp [hc]
      simp_rw [hterm, lintegral_countable']
      rw [tsum_eq_single (k 0) (fun c₀ hc₀ ↦ by simp [hc₀])]
      simp only [↓reduceIte, mul_comm (multinomialMeasure (m - k 0) q {Fin.tail k})]
      by_cases hsum : ∑ i : Fin (N + 2), k i = m
      · have htail_sum : ∑ i : Fin (N + 1), Fin.tail k i = m - k 0 := by
          have hsplit := hsum; rw [Fin.sum_univ_succ] at hsplit
          change k 0 + ∑ i : Fin (N + 1), Fin.tail k i = m at hsplit; omega
        simp only [multinomialMeasure_singleton, hsum, ↓reduceIte, htail_sum]
        rw [binomial_singleton, ← ENNReal.toReal_eq_toReal_iff'
            (ENNReal.mul_ne_top (by simp) (multinomialWeight_ne_top _ _))
            (multinomialWeight_ne_top _ _),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
            have := p.condHeadProb.property.1; have :=
              sub_nonneg.mpr p.condHeadProb.property.2; positivity),
          multinomialWeight_toReal, multinomialWeight_toReal, multinomialWeightReal_def,
          multinomialWeightReal_def, multinomial_fin_succ (N + 1) k, hsum]
        simp only [StdSimplex.coe_condHeadProb, Nat.cast_mul]; conv_rhs => rw [Fin.prod_univ_succ]
        have h10_ne : 1 - (p.weights 0 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp_lt.ne')
        have hpow_tail : (∏ i : Fin (N + 1), (q.weights i : ℝ) ^ Fin.tail k i) =
            (∏ i : Fin (N + 1), (p.weights i.succ : ℝ) ^ k i.succ) /
              (1 - (p.weights 0 : ℝ)) ^ (m - k 0) := by
          have hq : ∀ i : Fin (N + 1), (q.weights i : ℝ) ^ Fin.tail k i =
              (p.weights i.succ : ℝ) ^ k i.succ / (1 - (p.weights 0 : ℝ)) ^ k i.succ := fun i ↦ by
            change ((p.tailCondSimplex hp_lt).weights i : ℝ) ^ k i.succ = _
            rw [StdSimplex.coe_weights_tailCondSimplex_apply, div_pow]
          simp_rw [hq, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; congr 2
        rw [hpow_tail]; field_simp [pow_ne_zero (m - k 0) h10_ne]
      · simp only [multinomialMeasure_singleton, hsum, ↓reduceIte]
        rcases le_or_gt (k 0) m with _ | hm_lt
        · have htail_sum : ∑ i : Fin (N + 1), Fin.tail k i ≠ m - k 0 := fun h ↦ hsum <| by
            rw [Fin.sum_univ_succ]; change k 0 + ∑ i : Fin (N + 1), Fin.tail k i = m; omega
          simp [htail_sum]
        · rw [show binomial m p.condHeadProb {k 0} = 0 from by
            rw [binomial_singleton, Nat.choose_eq_zero_of_lt hm_lt]; simp, zero_mul]

/-- **Sequential binomial decomposition of the multinomial distribution**: for every `N ≥ 1`,
`m : ℕ`, and `p : StdSimplex ℝ≥0 (Fin N)`, `seqBinomialMeasure N m p = multinomialMeasure m p`. -/
theorem seqBinomialMeasure_eq_multinomialMeasure {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (p : StdSimplex ℝ≥0 (Fin N)) : seqBinomialMeasure N m p = multinomialMeasure m p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact seqBinomialMeasure_succ_eq_multinomialMeasure n m p

end SequentialBinomial

/-! ### Grouped / hierarchical multinomial decomposition -/

section GroupedFiberDef

variable {J I : Type*} [Finite J]

/-- Conditional fiber multinomial distribution for group `i : I` given group count `c : ℕ`,
defaulting to `Measure.dirac 0` when the mapped group weight `(p.map g).weights i` vanishes. -/
def groupedFiberMeasure (p : StdSimplex ℝ≥0 J) (g : J → I) (i : I) (c : ℕ) :
    Measure ({j : J // g j = i} → ℕ) :=
  if hi : (p.map g).weights i = 0 then Measure.dirac 0
  else let _ : Fintype {j : J // g j = i} := Fintype.ofFinite _
    multinomialMeasure c (p.fiberCondSimplex g i hi)

theorem groupedFiberMeasure_of_weights_map_eq_zero (p : StdSimplex ℝ≥0 J) (g : J → I)
    {i : I} (hi : (p.map g).weights i = 0) (c : ℕ) :
    groupedFiberMeasure p g i c = Measure.dirac 0 := by rw [groupedFiberMeasure]; split_ifs; rfl

theorem groupedFiberMeasure_of_weights_map_ne_zero (p : StdSimplex ℝ≥0 J) (g : J → I)
    {i : I} (hi : (p.map g).weights i ≠ 0) (c : ℕ) [inst : Fintype {j : J // g j = i}] :
    groupedFiberMeasure p g i c = multinomialMeasure c (p.fiberCondSimplex g i hi) := by
  rw [groupedFiberMeasure]; split_ifs with h
  · exact absurd h hi
  · cases Subsingleton.elim (Fintype.ofFinite {j : J // g j = i}) inst; rfl

instance isProbabilityMeasure_groupedFiberMeasure (p : StdSimplex ℝ≥0 J) (g : J → I)
    (i : I) (c : ℕ) : IsProbabilityMeasure (groupedFiberMeasure p g i c) := by
  by_cases hi : (p.map g).weights i = 0
  · rw [groupedFiberMeasure_of_weights_map_eq_zero p g hi]; infer_instance
  · let _ : Fintype {j : J // g j = i} := Fintype.ofFinite _
    rw [groupedFiberMeasure_of_weights_map_ne_zero p g hi]
    exact isProbabilityMeasure_multinomialMeasure c (p.fiberCondSimplex g i hi)

end GroupedFiberDef

section GroupedMultinomial

variable {J I : Type*} [Fintype J] [Fintype I]

private lemma multinomial_fiberwise (g : J → I) (k : J → ℕ)
    [∀ i : I, Fintype {j : J // g j = i}] :
    Nat.multinomial Finset.univ k =
      Nat.multinomial Finset.univ (fun i : I ↦ ∑ j : {j : J // g j = i}, k j.val) *
        ∏ i : I, Nat.multinomial Finset.univ (fun j : {j : J // g j = i} ↦ k j.val) := by
  classical
  let c : I → ℕ := fun i ↦ ∑ j : {j : J // g j = i}, k j.val
  have hpos : 0 < ∏ j : J, Nat.factorial (k j) := by positivity
  refine Nat.mul_left_cancel hpos ?_
  let e : (Σ i : I, {j : J // g j = i}) ≃ J := Equiv.sigmaFiberEquiv g
  have hprod_fact : (∏ j : J, Nat.factorial (k j)) =
      ∏ i : I, ∏ j : {j : J // g j = i}, Nat.factorial (k j.val) := by
    rw [← Equiv.prod_comp e (fun j ↦ Nat.factorial (k j))]
    exact Fintype.prod_sigma (fun q : Σ i : I, {j : J // g j = i} ↦ Nat.factorial (k q.2.val))
  have hsum_eq : ∑ j : J, k j = ∑ i : I, c i := by
    rw [← Equiv.sum_comp e k]
    exact Fintype.sum_sigma (fun q : Σ i : I, {j : J // g j = i} ↦ k q.2.val)
  calc (∏ j : J, Nat.factorial (k j)) * Nat.multinomial Finset.univ k
      = Nat.factorial (∑ j : J, k j) := Nat.multinomial_spec _ _
    _ = Nat.factorial (∑ i : I, c i) := by rw [hsum_eq]
    _ = (∏ i : I, Nat.factorial (c i)) * Nat.multinomial Finset.univ c :=
      (Nat.multinomial_spec _ _).symm
    _ = (∏ i : I, ((∏ j : {j : J // g j = i}, Nat.factorial (k j.val)) *
          Nat.multinomial Finset.univ (fun j : {j : J // g j = i} ↦ k j.val))) *
        Nat.multinomial Finset.univ c := by
      congr 1; exact Finset.prod_congr rfl fun i _ ↦
        (Nat.multinomial_spec Finset.univ (fun j : {j : J // g j = i} ↦ k j.val)).symm
    _ = (∏ j : J, Nat.factorial (k j)) * (Nat.multinomial Finset.univ c *
        ∏ i : I, Nat.multinomial Finset.univ (fun j : {j : J // g j = i} ↦ k j.val)) := by
      rw [Finset.prod_mul_distrib, hprod_fact]; ring

/-- **Hierarchical (grouped) multinomial decomposition**: drawing coarse group counts
`C ~ multinomialMeasure m (p.map g)` and independently drawing fiber counts
`K_i ~ groupedFiberMeasure p g i (C i)` and reassembling into `J → ℕ` recovers
`multinomialMeasure m p`. -/
theorem multinomialMeasure_eq_grouped_bind (m : ℕ) (p : StdSimplex ℝ≥0 J) (g : J → I) :
    multinomialMeasure m p =
      (multinomialMeasure m (p.map g)).bind fun C ↦
        (Measure.pi fun i : I ↦ groupedFiberMeasure p g i (C i)).map
          (fun K j ↦ K (g j) ⟨j, rfl⟩) := by
  classical
  let _ : ∀ i : I, Fintype {j : J // g j = i} := fun i ↦ Fintype.ofFinite _
  let split : (J → ℕ) → (∀ i : I, {j : J // g j = i} → ℕ) := fun k i j ↦ k j.val
  let fiberSum : (J → ℕ) → (I → ℕ) := fun k i ↦ ∑ j : {j : J // g j = i}, k j.val
  refine Measure.ext_of_singleton fun k ↦ ?_; symm
  rw [Measure.bind_apply (MeasurableSet.singleton k) (measurable_of_countable _).aemeasurable]
  have hmap : ∀ C : I → ℕ, ((Measure.pi fun i : I ↦ groupedFiberMeasure p g i (C i)).map
        (fun K j ↦ K (g j) ⟨j, rfl⟩)) {k} =
      ∏ i : I, groupedFiberMeasure p g i (C i) {split k i} := fun C ↦ by
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton k),
      show (fun K : ∀ i : I, {j : J // g j = i} → ℕ ↦ fun j ↦ K (g j) ⟨j, rfl⟩) ⁻¹' {k} =
        ({split k} : Set (∀ i : I, {j : J // g j = i} → ℕ)) from by
        ext K; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by ext i j; rcases j with ⟨j, rfl⟩; exact congrFun h j,
          fun h ↦ by subst h; rfl⟩, Measure.pi_singleton]
  simp_rw [hmap, lintegral_countable']
  by_cases hzero_fib : ∃ j : J, k j ≠ 0 ∧ (p.map g).weights (g j) = 0
  · obtain ⟨j₀, hkj, hpg⟩ := hzero_fib
    have hprod_zero : ∀ C : I → ℕ, (∏ i : I, groupedFiberMeasure p g i (C i) {split k i}) = 0 :=
      fun C ↦ Finset.prod_eq_zero (Finset.mem_univ (g j₀)) <| by
        rw [groupedFiberMeasure_of_weights_map_eq_zero p g hpg,
          Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        simp [show split k (g j₀) ≠ 0 from fun h0 ↦ hkj (congrFun h0 ⟨j₀, rfl⟩)]
    simp_rw [hprod_zero, zero_mul, tsum_zero]
    have hpj : p.weights j₀ = 0 := by
      rw [StdSimplex.weights_map_apply] at hpg; exact Finset.sum_eq_zero_iff.mp hpg j₀ (by simp)
    rw [multinomialMeasure_singleton]; split_ifs
    · rw [multinomialWeight_def]
      have hprod0 : (∏ j : J, (p.weights j : ℝ≥0∞) ^ k j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hpj, ENNReal.coe_zero, zero_pow hkj])
      rw [hprod0]; simp
    · rfl
  · push Not at hzero_fib
    have hsplit_zero : ∀ i : I, (p.map g).weights i = 0 → split k i = 0 := fun i hi ↦ by
      ext j; by_contra hkj; exact hzero_fib j.val hkj (j.property.symm ▸ hi)
    have hzero_outside : ∀ C : I → ℕ, C ≠ fiberSum k →
        (∏ i : I, groupedFiberMeasure p g i (C i) {split k i}) *
          multinomialMeasure m (p.map g) {C} = 0 := by
      intro C hC; by_cases hC_supp : ∃ i : I, C i ≠ 0 ∧ (p.map g).weights i = 0
      · obtain ⟨i, hCi, hpi⟩ := hC_supp; rw [multinomialMeasure_singleton]; split_ifs
        · rw [multinomialWeight_def]
          have hprod0 : (∏ i' : I, ((p.map g).weights i' : ℝ≥0∞) ^ C i') = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hpi, ENNReal.coe_zero, zero_pow hCi])
          rw [hprod0]; simp
        · simp
      · push Not at hC_supp
        obtain ⟨i, hi_ne⟩ : ∃ i : I, C i ≠ fiberSum k i := by
          by_contra hall; push Not at hall; exact hC (funext hall)
        have hpi : (p.map g).weights i ≠ 0 := fun hzero ↦ hi_ne <|
          (by_contra fun h ↦ hC_supp i h hzero).trans <| by
            have hkj : ∀ j : {j : J // g j = i}, k j.val = 0 := fun j ↦
              congrFun (hsplit_zero i hzero) j
            simp [fiberSum, hkj]
        have hfac0 : groupedFiberMeasure p g i (C i) {split k i} = 0 := by
          rw [groupedFiberMeasure_of_weights_map_ne_zero p g hpi, multinomialMeasure_singleton]
          split_ifs with h
          · exact absurd h (fun h' ↦ hi_ne h'.symm)
          · rfl
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac0, zero_mul]
    rw [tsum_eq_single (fiberSum k) hzero_outside]
    have hsum_fiber : ∑ i : I, fiberSum k i = ∑ j : J, k j := by
      rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv g) k]
      exact (Fintype.sum_sigma (fun q : Σ i : I, {j : J // g j = i} ↦ k q.2.val)).symm
    by_cases hsum : ∑ j : J, k j = m
    · have hsum_c : ∑ i : I, fiberSum k i = m := hsum_fiber.trans hsum
      simp only [multinomialMeasure_singleton, hsum_c, ↓reduceIte, hsum]
      have hne_top_lhs : (∏ i : I, groupedFiberMeasure p g i (fiberSum k i) {split k i}) *
            multinomialWeight (p.map g).weights (fiberSum k) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)
          (multinomialWeight_ne_top _ _)
      rw [← ENNReal.toReal_eq_toReal_iff' hne_top_lhs (multinomialWeight_ne_top _ _),
        ENNReal.toReal_mul, multinomialWeight_toReal, multinomialWeight_toReal, ENNReal.toReal_prod]
      have hterm_eq : ∀ i : I, (groupedFiberMeasure p g i (fiberSum k i) {split k i}).toReal *
            (((p.map g).weights i : ℝ) ^ fiberSum k i) =
          (Nat.multinomial Finset.univ (split k i) : ℝ) *
            ∏ j : {j : J // g j = i}, (p.weights j.val : ℝ) ^ k j.val := by
        intro i; by_cases hpi : (p.map g).weights i = 0
        · have hkj0 : ∀ j : {j : J // g j = i}, k j.val = 0 := fun j ↦
            congrFun (hsplit_zero i hpi) j
          have hfib0 : fiberSum k i = 0 := by simp [fiberSum, hkj0]
          have hmn0 : Nat.multinomial Finset.univ (0 : {j : J // g j = i} → ℕ) = 1 := by
            simpa using Nat.multinomial_spec Finset.univ (0 : {j : J // g j = i} → ℕ)
          rw [groupedFiberMeasure_of_weights_map_eq_zero p g hpi,
            Measure.dirac_apply' _ (MeasurableSet.singleton _)]
          simp [hsplit_zero i hpi, hfib0, hmn0, hkj0]
        · rw [groupedFiberMeasure_of_weights_map_ne_zero p g hpi, multinomialMeasure_singleton]
          split_ifs with h
          swap
          · exact absurd rfl h
          · rw [multinomialWeight_toReal, multinomialWeightReal_def]
            have hpow : (∏ j : {j : J // g j = i},
                  ((p.fiberCondSimplex g i hpi).weights j : ℝ) ^ split k i j) =
                (∏ j : {j : J // g j = i}, (p.weights j.val : ℝ) ^ k j.val) /
                  ((p.map g).weights i : ℝ) ^ fiberSum k i := by
              have hfac : ∀ j : {j : J // g j = i},
                  ((p.fiberCondSimplex g i hpi).weights j : ℝ) ^ split k i j =
                    (p.weights j.val : ℝ) ^ k j.val / ((p.map g).weights i : ℝ) ^ k j.val :=
                      fun j ↦ by
                rw [StdSimplex.coe_weights_fiberCondSimplex_apply, div_pow]
              simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; congr 2
            rw [hpow]; field_simp [pow_ne_zero (fiberSum k i) (by exact_mod_cast hpi :
              ((p.map g).weights i : ℝ) ≠ 0)]
      rw [multinomialWeightReal_def, multinomialWeightReal_def, multinomial_fiberwise g k]
      push_cast
      have hprod_p : (∏ j : J, (p.weights j : ℝ) ^ k j) =
          ∏ i : I, ∏ j : {j : J // g j = i}, (p.weights j.val : ℝ) ^ k j.val := by
        rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv g) (fun j ↦ (p.weights j : ℝ) ^ k j)]
        exact Fintype.prod_sigma
          (fun q : Σ i : I, {j : J // g j = i} ↦ (p.weights q.2.val : ℝ) ^ k q.2.val)
      rw [hprod_p]
      calc (∏ i : I, (groupedFiberMeasure p g i (fiberSum k i) {split k i}).toReal) *
            ((Nat.multinomial Finset.univ (fiberSum k) : ℝ) *
              ∏ i : I, ((p.map g).weights i : ℝ) ^ fiberSum k i)
          = (Nat.multinomial Finset.univ (fiberSum k) : ℝ) *
              ∏ i : I, ((groupedFiberMeasure p g i (fiberSum k i) {split k i}).toReal *
                ((p.map g).weights i : ℝ) ^ fiberSum k i) := by rw [Finset.prod_mul_distrib]; ring
        _ = (Nat.multinomial Finset.univ (fiberSum k) : ℝ) *
              ∏ i : I, ((Nat.multinomial Finset.univ (split k i) : ℝ) *
                ∏ j : {j : J // g j = i}, (p.weights j.val : ℝ) ^ k j.val) := by
            congr 1; exact Finset.prod_congr rfl fun i _ ↦ hterm_eq i
        _ = _ := by dsimp only [split, fiberSum]; rw [Finset.prod_mul_distrib, mul_assoc]
    · have hsum_c : ∑ i : I, fiberSum k i ≠ m := fun h ↦ hsum (hsum_fiber.symm.trans h)
      simp [multinomialMeasure_singleton, hsum_c, hsum]

end GroupedMultinomial

/-! ### Bulk i.i.d. categorical sampling and conditional fiber independence -/

section CategoricalCountMaps

/-- Coarse group count vector of `ω : Fin m → J` along `g : J → I`. -/
def categoricalGroupCounts {J I : Type*} {m : ℕ} (g : J → I) (ω : Fin m → J) (i : I) : ℕ :=
  let _ := Classical.decEq I; (Finset.univ.filter fun t : Fin m ↦ g (ω t) = i).card

@[simp] theorem categoricalGroupCounts_apply {J I : Type*} [DecidableEq I] {m : ℕ} (g : J → I)
    (ω : Fin m → J) (i : I) :
    categoricalGroupCounts g ω i = (Finset.univ.filter fun t : Fin m ↦ g (ω t) = i).card := by
  simp only [categoricalGroupCounts]; congr 2

/-- Fine item count vector of `ω : Fin m → J`. -/
def categoricalItemCounts {J : Type*} {m : ℕ} (ω : Fin m → J) (j : J) : ℕ :=
  let _ := Classical.decEq J; (Finset.univ.filter fun t : Fin m ↦ ω t = j).card

@[simp] theorem categoricalItemCounts_apply {J : Type*} [DecidableEq J] {m : ℕ} (ω : Fin m → J)
    (j : J) :
    categoricalItemCounts ω j = (Finset.univ.filter fun t : Fin m ↦ ω t = j).card := by
  simp only [categoricalItemCounts]; congr 2

private lemma orderEmbOfFin_congr_set {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {k : ℕ} (h₁ : s₁.card = k) (h₂ : s₂.card = k) (r : Fin k) :
    s₁.orderEmbOfFin h₁ r = s₂.orderEmbOfFin h₂ r := by subst hs; rfl

private lemma orderEmbOfFin_val_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {k₁ k₂ : ℕ} (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂)
    {r₁ : Fin k₁} {r₂ : Fin k₂} (heq : s₁.orderEmbOfFin h₁ r₁ = s₂.orderEmbOfFin h₂ r₂) :
    r₁.val = r₂.val := by
  subst hs; have hk : k₁ = k₂ := h₁.symm.trans h₂; subst hk
  exact congrArg Fin.val ((s₁.orderEmbOfFin h₁).injective (by simpa using heq))

private lemma sigma_fin_ext {A : Type*} {C : A → ℕ} {a b : A} {ra : Fin (C a)} {rb : Fin (C b)}
    (hab : a = b) (hr : ra.val = rb.val) : (⟨a, ra⟩ : Σ x : A, Fin (C x)) = ⟨b, rb⟩ := by
  subst hab; congr 1; exact Fin.ext hr

/-- Ordered fiber tuple extracted at positions `{t | g (ω t) = i}` whenever
`categoricalGroupCounts g ω i = C i` (falling back to a fiber inhabitant otherwise). -/
def fiberOrderSample {J I : Type*} [Finite J] {m : ℕ} (p : StdSimplex ℝ≥0 J) (g : J → I)
    (C : I → ℕ) (i : I) (hi : (p.map g).weights i ≠ 0) (ω : Fin m → J) :
    Fin (C i) → {j : J // g j = i} :=
  let _ := Classical.decEq I
  let _ : Nonempty {j : J // g j = i} := StdSimplex.nonempty_fiber_of_weights_map_ne_zero p g i hi
  let s : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ g (ω t) = i
  if hcard : s.card = C i then
    fun r ↦ ⟨ω (s.orderEmbOfFin hcard r),
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem s hcard r)).2⟩
  else fun _ ↦ Classical.arbitrary {j : J // g j = i}

theorem fiberOrderSample_apply {J I : Type*} [Finite J] [DecidableEq I] {m : ℕ}
    (p : StdSimplex ℝ≥0 J) (g : J → I) (C : I → ℕ) (i : I) (hi : (p.map g).weights i ≠ 0)
    {ω : Fin m → J} (hcard : (Finset.univ.filter fun t : Fin m ↦ g (ω t) = i).card = C i)
    (r : Fin (C i)) :
    (fiberOrderSample p g C i hi ω r).val =
      ω ((Finset.univ.filter fun t : Fin m ↦ g (ω t) = i).orderEmbOfFin hcard r) := by
  classical
  have hcard' : (Finset.univ.filter (fun t : Fin m ↦ g (ω t) = i)).card = C i := by convert hcard
  simp only [fiberOrderSample]; split_ifs with h
  · exact congrArg ω (orderEmbOfFin_congr_set (by congr 2) h hcard r)
  · exfalso; apply h; convert hcard'

end CategoricalCountMaps

section CategoricalLaws

variable {J I : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Pushforward of `m` i.i.d. categorical draws along `categoricalItemCounts` has law
`multinomialMeasure m p`. -/
theorem map_categoricalItemCounts_pi_categoricalMeasure (m : ℕ) (p : StdSimplex ℝ≥0 J) :
    (Measure.pi fun _ : Fin m ↦ categoricalMeasure p).map categoricalItemCounts =
      multinomialMeasure m p := by
  classical
  have hfun : (categoricalItemCounts (J := J) (m := m)) =
      fun ω j ↦ (Finset.univ.filter fun t : Fin m ↦ ω t = j).card := by
    ext ω j; simp [categoricalItemCounts_apply]
  rw [hfun]; convert map_card_filter_pi_categoricalMeasure (J := Fin m) p; simp

/-- Pushforward of `m` i.i.d. categorical draws along `categoricalGroupCounts g` has law
`multinomialMeasure m (p.map g)`. -/
theorem map_categoricalGroupCounts_pi_categoricalMeasure [Fintype I] (m : ℕ)
    (p : StdSimplex ℝ≥0 J) (g : J → I) :
    (Measure.pi fun _ : Fin m ↦ categoricalMeasure p).map (categoricalGroupCounts g) =
      multinomialMeasure m (p.map g) := by
  classical
  let _ : MeasurableSpace I := ⊤; have _ : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have hcomp : categoricalGroupCounts g =
      (fun (γ : Fin m → I) i ↦ (Finset.univ.filter fun t : Fin m ↦ γ t = i).card) ∘
        fun (ω : Fin m → J) t ↦ g (ω t) := by ext ω i; simp [categoricalGroupCounts_apply]
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hpi : ((Measure.pi fun _ : Fin m ↦ categoricalMeasure p).map fun ω t ↦ g (ω t)) =
      Measure.pi fun _ : Fin m ↦ categoricalMeasure (p.map g) := by
    rw [Measure.pi_map_pi fun _ ↦ (measurable_of_finite _).aemeasurable]
    simp_rw [map_categoricalMeasure]
  rw [hpi]; convert map_card_filter_pi_categoricalMeasure (J := Fin m) (p.map g); simp

end CategoricalLaws

section GammaFiberEquivHelpers

variable {I : Type*} [DecidableEq I]

private def gammaFiberEquiv {m : ℕ} (γ : Fin m → I) (C : I → ℕ)
    (hcard : ∀ i : I, (Finset.univ.filter fun s : Fin m ↦ γ s = i).card = C i)
    (P : I → Prop) (hactive : ∀ t : Fin m, P (γ t)) :
    Fin m ≃ Σ i : {i : I // P i}, Fin (C i.val) where
  toFun t := ⟨⟨γ t, hactive t⟩, ((Finset.univ.filter fun s : Fin m ↦ γ s = γ t).orderIsoOfFin
    (hcard (γ t))).symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩⟩
  invFun x := (Finset.univ.filter fun s : Fin m ↦ γ s = x.1.val).orderEmbOfFin (hcard x.1.val) x.2
  left_inv t := congrArg Subtype.val
    ((Finset.univ.filter fun s : Fin m ↦ γ s = γ t).orderIsoOfFin (hcard (γ t))
      |>.apply_symm_apply ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩)
  right_inv x := by
    rcases x with ⟨i, r⟩
    let t := (Finset.univ.filter fun s : Fin m ↦ γ s = i.val).orderEmbOfFin (hcard i.val) r
    have ht : γ t = i.val := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hcard i.val) r)).2
    let fib_t := Finset.univ.filter fun s : Fin m ↦ γ s = γ t
    let fib_i := Finset.univ.filter fun s : Fin m ↦ γ s = i.val
    let r' := (fib_t.orderIsoOfFin (hcard (γ t))).symm
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
    exact sigma_fin_ext (C := fun x : {i : I // P i} ↦ C x.val) (Subtype.ext ht)
      (orderEmbOfFin_val_eq (by ext s; simp [fib_t, fib_i, ht] : fib_t = fib_i)
        (hcard (γ t)) (hcard i.val)
        (congrArg Subtype.val ((fib_t.orderIsoOfFin (hcard (γ t))).apply_symm_apply _)))

private lemma gammaFiberEquiv_fst {m : ℕ} (γ : Fin m → I) (C : I → ℕ)
    (hcard : ∀ i : I, (Finset.univ.filter fun s : Fin m ↦ γ s = i).card = C i)
    (P : I → Prop) (hactive : ∀ t : Fin m, P (γ t)) (t : Fin m) :
    ((gammaFiberEquiv γ C hcard P hactive t).1 : I) = γ t := rfl

private lemma gammaFiberEquiv_symm_apply {m : ℕ} (γ : Fin m → I) (C : I → ℕ)
    (hcard : ∀ i : I, (Finset.univ.filter fun s : Fin m ↦ γ s = i).card = C i)
    (P : I → Prop) (hactive : ∀ t : Fin m, P (γ t)) (i : {i : I // P i}) (r : Fin (C i.val)) :
    (gammaFiberEquiv γ C hcard P hactive).symm ⟨i, r⟩ =
      (Finset.univ.filter fun s : Fin m ↦ γ s = i.val).orderEmbOfFin (hcard i.val) r := rfl

end GammaFiberEquivHelpers

section CategoricalGroupedSampling

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Conditioned on `categoricalGroupCounts g ω = C`, the ordered fiber samples across active groups
are jointly independent and each carries `C i.1` independent draws from
`categoricalMeasure (p.fiberCondSimplex g i.1 i.2)`. -/
theorem cond_pi_categoricalMeasure_map_fiberOrderSample (m : ℕ) (p : StdSimplex ℝ≥0 J)
    (g : J → I) {C : I → ℕ} (hc : multinomialMeasure m (p.map g) {C} ≠ 0) :
    ((Measure.pi fun _ : Fin m ↦ categoricalMeasure p)[|
        {ω | categoricalGroupCounts g ω = C}]).map
        (fun ω (i : {i : I // (p.map g).weights i ≠
          0}) ↦ fiberOrderSample p g C i.val i.property ω) =
      Measure.pi fun i : {i : I // (p.map g).weights i ≠ 0} ↦
        Measure.pi fun _ : Fin (C i.val) ↦
          categoricalMeasure (p.fiberCondSimplex g i.val i.property) := by
  let _ : DecidableEq J := Classical.decEq J
  let _ : MeasurableSpace I := ⊤; have _ : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have _ := isProbabilityMeasure_multinomialMeasure m (p.map g)
  let P : Measure (Fin m → J) := Measure.pi fun _ : Fin m ↦ categoricalMeasure p
  let Q : Measure (Fin m → I) := Measure.pi fun _ : Fin m ↦ categoricalMeasure (p.map g)
  let A := {i : I // (p.map g).weights i ≠ 0}
  let extract : (Fin m → J) → (∀ i : A, Fin (C i.val) → {j : J // g j = i.val}) :=
    fun ω i ↦ fiberOrderSample p g C i.val i.property ω
  have hC_supp := (multinomialMeasure_singleton_ne_zero_iff m (p.map g) C).mp hc
  have hC_zero : ∀ i : I, (p.map g).weights i = 0 → C i = 0 := fun i hi ↦
    by_contra fun hCi ↦ hC_supp.2 i hCi hi
  have hQ_map : P.map (fun ω t ↦ g (ω t)) = Q := by
    dsimp only [Q]; rw [Measure.pi_map_pi fun _ ↦ (measurable_of_finite _).aemeasurable]
    simp_rw [map_categoricalMeasure]
  let S : Set (Fin m → I) := {γ | (fun i ↦ (Finset.univ.filter fun t : Fin m ↦ γ t = i).card) = C}
  have hP_cond_mass :
      P {ω | categoricalGroupCounts g ω = C} = multinomialMeasure m (p.map g) {C} := by
    change P (categoricalGroupCounts g ⁻¹' {C}) = _
    rw [← Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton C),
      map_categoricalGroupCounts_pi_categoricalMeasure]
  have hQ_S : Q S = multinomialMeasure m (p.map g) {C} := by
    have hpre : {ω : Fin m → J | categoricalGroupCounts g ω = C} = (fun ω t ↦ g (ω t)) ⁻¹' S := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      exact ⟨fun h ↦ by ext i; simpa [categoricalGroupCounts_apply] using congrFun h i,
        fun h ↦ by ext i; simpa [categoricalGroupCounts_apply] using congrFun h i⟩
    rw [← hQ_map, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← hpre,
      hP_cond_mass]
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton u),
    cond_apply MeasurableSet.of_discrete]
  have hR_singleton : (Measure.pi fun i : A ↦ Measure.pi fun _ : Fin (C i.val) ↦
        categoricalMeasure (p.fiberCondSimplex g i.val i.property)) {u} =
      ∏ i : A, ∏ r : Fin (C i.val),
        ((p.fiberCondSimplex g i.val i.property).weights (u i r) : ℝ≥0∞) := by
    rw [Measure.pi_singleton]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.pi_singleton]
    exact Finset.prod_congr rfl fun r _ ↦ categoricalMeasure_singleton _ _
  rw [hR_singleton]
  let E := {ω : Fin m → J | categoricalGroupCounts g ω = C} ∩ extract ⁻¹' {u}
  let Sfin : Finset (Fin m → I) := Finset.univ.filter (· ∈ S)
  have hactive_of : ∀ γ : Fin m → I,
      (∀ i, (Finset.univ.filter fun t : Fin m ↦ γ t = i).card = C i) →
      ∀ t : Fin m, (p.map g).weights (γ t) ≠ 0 := fun γ hcard_γ t ht ↦ by
    have hct0 := hC_zero (γ t) ht; have hcardt := hcard_γ (γ t)
    have hpos : 0 < (Finset.univ.filter fun s : Fin m ↦ γ s = γ t).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
    omega
  have hE_eq : ∀ γ ∈ Sfin, ∃! ω : Fin m → J, ω ∈ E ∧ (fun t ↦ g (ω t)) = γ := by
    intro γ hγ
    have hcard_γ : ∀ i : I, (Finset.univ.filter fun t : Fin m ↦ γ t = i).card = C i :=
      fun i ↦ congrFun (Finset.mem_filter.mp hγ).2 i
    have hγ_active := hactive_of γ hcard_γ
    let e := gammaFiberEquiv γ C hcard_γ (fun i ↦ (p.map g).weights i ≠ 0) hγ_active
    let ω₀ : Fin m → J := fun t ↦ (u (e t).1 (e t).2).val
    have hω₀_g : (fun t ↦ g (ω₀ t)) = γ := funext fun t ↦
      (u (e t).1 (e t).2).property.trans (gammaFiberEquiv_fst _ _ _ _ _ t)
    have hω₀_counts : categoricalGroupCounts g ω₀ = C := by
      ext i; rw [categoricalGroupCounts_apply]
      simp_rw [show ∀ t, g (ω₀ t) = γ t from fun t ↦ congrFun hω₀_g t]; exact hcard_γ i
    have hω₀_extract : extract ω₀ = u := by
      ext i r
      have hcard_i : (Finset.univ.filter fun t : Fin m ↦ g (ω₀ t) = i.val).card = C i.val := by
        simpa [categoricalGroupCounts_apply] using congrFun hω₀_counts i.val
      change (fiberOrderSample p g C i.val i.property ω₀ r).val = (u i r).val
      rw [fiberOrderSample_apply p g C i.val i.property hcard_i r]
      have hfib_eq : Finset.univ.filter (fun s : Fin m ↦ g (ω₀ s) = i.val) =
          Finset.univ.filter (fun s : Fin m ↦ γ s = i.val) := by ext s; simp [congrFun hω₀_g s]
      have hemb : (Finset.univ.filter fun s : Fin m ↦ g (ω₀ s) = i.val).orderEmbOfFin hcard_i r =
          e.symm ⟨i, r⟩ := by
        rw [gammaFiberEquiv_symm_apply]
        exact orderEmbOfFin_congr_set hfib_eq hcard_i (hcard_γ i.val) r
      rw [hemb]; change (u (e (e.symm ⟨i, r⟩)).1 (e (e.symm ⟨i, r⟩)).2).val = (u i r).val
      rw [e.apply_symm_apply]
    refine ⟨ω₀, ⟨⟨hω₀_counts, hω₀_extract⟩, hω₀_g⟩, fun ω' ⟨⟨hω'c, hω'u⟩, hω'g⟩ ↦ ?_⟩; ext t
    have hcard_t : (Finset.univ.filter fun s : Fin m ↦ g (ω' s) = (e t).1.val).card =
        C (e t).1.val := by simpa [categoricalGroupCounts_apply] using congrFun hω'c (e t).1.val
    have hfib_eq : Finset.univ.filter (fun s : Fin m ↦ g (ω' s) = (e t).1.val) =
        Finset.univ.filter (fun s : Fin m ↦ γ s = (e t).1.val) := by ext s; simp [congrFun hω'g s]
    have ht_eq : (Finset.univ.filter fun s : Fin m ↦ g (ω' s) = (e t).1.val).orderEmbOfFin
        hcard_t (e t).2 = t := by
      refine (orderEmbOfFin_congr_set hfib_eq hcard_t (hcard_γ (e t).1.val) (e t).2).trans ?_
      rw [← gammaFiberEquiv_symm_apply γ C hcard_γ (fun i ↦ (p.map g).weights i ≠ 0) hγ_active
        (e t).1 (e t).2]; exact e.symm_apply_apply t
    have hval := fiberOrderSample_apply p g C (e t).1.val (e t).1.property hcard_t (e t).2
    rw [ht_eq] at hval; rw [← hval]
    exact congrArg Subtype.val (congrFun (congrFun hω'u (e t).1) (e t).2)
  choose ω_of hω_prop hω_uniq using hE_eq
  have hE_set : E = Finset.image (fun γ : Sfin ↦ ω_of γ.val γ.property) Finset.univ := by
    ext ω; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Subtype.exists]; constructor
    · intro hω
      have hg_mem : (fun t ↦ g (ω t)) ∈ Sfin := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        ext i; simpa [S, categoricalGroupCounts_apply] using congrFun hω.1 i
      exact ⟨_, hg_mem, (hω_uniq _ hg_mem ω ⟨hω, rfl⟩).symm⟩
    · rintro ⟨γ, hγ, rfl⟩; exact (hω_prop γ hγ).1
  have hω_inj : Function.Injective (fun γ : Sfin ↦ ω_of γ.val γ.property) := by
    rintro ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ h; dsimp only at h
    exact Subtype.ext ((hω_prop γ₁ hγ₁).2.symm.trans (by rw [h]; exact (hω_prop γ₂ hγ₂).2))
  have hPE_sum : P E = ∑ γ : Sfin, P {ω_of γ.val γ.property} := by
    rw [hE_set, ← Finset.sum_image (f := fun ω ↦ P {ω}) (fun _ _ _ _ h ↦ hω_inj h),
      sum_measure_singleton]
  have hP_factor : ∀ γ : Sfin, P {ω_of γ.val γ.property} = Q {γ.val} * ∏ i : A, ∏ r : Fin (C i.val),
      ((p.fiberCondSimplex g i.val i.property).weights (u i r) : ℝ≥0∞) := by
    intro ⟨γ, hγ⟩
    have hcard_γ : ∀ i : I, (Finset.univ.filter fun t : Fin m ↦ γ t = i).card = C i :=
      fun i ↦ congrFun (Finset.mem_filter.mp hγ).2 i
    let e := gammaFiberEquiv γ C hcard_γ (fun i ↦ (p.map g).weights i ≠ 0) (hactive_of γ hcard_γ)
    let ω := ω_of γ hγ; have hωE : ω ∈ E := (hω_prop γ hγ).1
    have hωg : (fun t ↦ g (ω t)) = γ := (hω_prop γ hγ).2
    have hω_eval : ∀ i : A, ∀ r : Fin (C i.val), ω (e.symm ⟨i, r⟩) = (u i r).val := fun i r ↦ by
      have hcard_i : (Finset.univ.filter fun s : Fin m ↦ g (ω s) = i.val).card = C i.val := by
        simpa [categoricalGroupCounts_apply] using congrFun hωE.1 i.val
      have hfib_eq : Finset.univ.filter (fun s : Fin m ↦ γ s = i.val) =
          Finset.univ.filter (fun s : Fin m ↦ g (ω s) = i.val) := by ext s; simp [congrFun hωg s]
      have hemb : e.symm ⟨i, r⟩ =
          (Finset.univ.filter fun s : Fin m ↦ g (ω s) = i.val).orderEmbOfFin hcard_i r := by
        rw [gammaFiberEquiv_symm_apply]
        exact orderEmbOfFin_congr_set hfib_eq (hcard_γ i.val) hcard_i r
      rw [hemb, ← fiberOrderSample_apply p g C i.val i.property hcard_i r]
      exact congrArg Subtype.val (congrFun (congrFun hωE.2 i) r)
    have hP_re : (∏ t : Fin m, (p.weights (ω t) : ℝ≥0∞)) =
          ∏ i : A, ∏ r : Fin (C i.val), (p.weights (u i r).val : ℝ≥0∞) := by
      rw [← Equiv.prod_comp e.symm (fun t ↦ (p.weights (ω t) : ℝ≥0∞)),
        Fintype.prod_sigma (fun q : Σ i : A, Fin (C i.val) ↦ (p.weights (ω (e.symm q)) : ℝ≥0∞))]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r _ ↦ by rw [hω_eval i r]
    have hQ_re : (∏ t : Fin m, ((p.map g).weights (γ t) : ℝ≥0∞)) =
          ∏ i : A, ((p.map g).weights i.val : ℝ≥0∞) ^ (C i.val) := by
      rw [← Equiv.prod_comp e.symm (fun t ↦ ((p.map g).weights (γ t) : ℝ≥0∞)),
        Fintype.prod_sigma (fun q : Σ i : A, Fin (C i.val) ↦
          ((p.map g).weights (γ (e.symm q)) : ℝ≥0∞))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hconst : ∀ r : Fin (C i.val), ((p.map g).weights (γ (e.symm ⟨i, r⟩)) : ℝ≥0∞) =
          ((p.map g).weights i.val : ℝ≥0∞) := fun r ↦ by
        have hm := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem
          (Finset.univ.filter fun s : Fin m ↦ γ s = i.val) (hcard_γ i.val) r)).2
        rw [gammaFiberEquiv_symm_apply, hm]
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsplit_p : (∏ i : A, ∏ r : Fin (C i.val), (p.weights (u i r).val : ℝ≥0∞)) =
          (∏ i : A, ((p.map g).weights i.val : ℝ≥0∞) ^ (C i.val)) *
            ∏ i : A, ∏ r : Fin (C i.val),
              ((p.fiberCondSimplex g i.val i.property).weights (u i r) : ℝ≥0∞) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hfac : ∀ r : Fin (C i.val), (p.weights (u i r).val : ℝ≥0∞) =
        ((p.map g).weights i.val : ℝ≥0∞) *
          ((p.fiberCondSimplex g i.val i.property).weights (u i r) : ℝ≥0∞) := fun r ↦ by
        rw [← ENNReal.coe_mul]; congr 1
        rw [StdSimplex.weights_fiberCondSimplex_apply, mul_div_cancel₀ _ i.property]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Measure.pi_singleton, Measure.pi_singleton]
    simp_rw [categoricalMeasure_singleton]
    rw [hP_re, hsplit_p, ← hQ_re]
  have hP_E : P E = Q S * ∏ i : A, ∏ r : Fin (C i.val),
      ((p.fiberCondSimplex g i.val i.property).weights (u i r) : ℝ≥0∞) := by
    rw [hPE_sum]; simp_rw [hP_factor, ← Finset.sum_mul]; congr 1
    rw [Finset.sum_coe_sort Sfin (fun γ ↦ Q {γ}), sum_measure_singleton]
    congr 1; ext γ; simp [Sfin]
  change (P {ω | categoricalGroupCounts g ω = C})⁻¹ * P E = _
  rw [hP_E, hP_cond_mass, hQ_S, ← mul_assoc,
    ENNReal.inv_mul_cancel hc (measure_ne_top (multinomialMeasure m (p.map g)) {C}), one_mul]

/-- Under `P[| {ω | categoricalGroupCounts g ω = C}]`, the ordered fiber draws across active
groups are mutually independent with law
`Measure.pi (fun _ : Fin (C i.1) ↦ categoricalMeasure (p.fiberCondSimplex g i.1 i.2))`. -/
theorem iIndepFun_fiberOrderSample_cond_pi_categoricalMeasure (m : ℕ) (p : StdSimplex ℝ≥0 J)
    (g : J → I) {C : I → ℕ} (hc : multinomialMeasure m (p.map g) {C} ≠ 0) :
    iIndepFun
        (fun (i : {i : I // (p.map g).weights i ≠ 0}) (ω : Fin m → J) ↦
          fiberOrderSample p g C i.val i.property ω)
        ((Measure.pi fun _ : Fin m ↦ categoricalMeasure p)[|
          {ω | categoricalGroupCounts g ω = C}]) ∧
      ∀ i : {i : I // (p.map g).weights i ≠ 0},
        HasLaw (fiberOrderSample p g C i.val i.property)
          (Measure.pi fun _ : Fin (C i.val) ↦
            categoricalMeasure (p.fiberCondSimplex g i.val i.property))
          ((Measure.pi fun _ : Fin m ↦ categoricalMeasure p)[|
            {ω | categoricalGroupCounts g ω = C}]) := by
  let P : Measure (Fin m → J) := Measure.pi fun _ : Fin m ↦ categoricalMeasure p
  let μ : Measure (Fin m → J) := P[| {ω | categoricalGroupCounts g ω = C}]
  let extract : (Fin m → J) → ∀ i : {i : I // (p.map g).weights i ≠ 0},
      Fin (C i.val) → {j : J // g j = i.val} := fun ω j ↦ fiberOrderSample p g C j.val j.property ω
  have hmass : P {ω | categoricalGroupCounts g ω = C} ≠ 0 := by
    change P (categoricalGroupCounts g ⁻¹' {C}) ≠ 0
    rw [← Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton C),
      map_categoricalGroupCounts_pi_categoricalMeasure]; exact hc
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hmass
  have hjoint := cond_pi_categoricalMeasure_map_fiberOrderSample m p g hc
  have hlaw : ∀ i : {i : I // (p.map g).weights i ≠ 0},
      HasLaw (fiberOrderSample p g C i.val i.property)
        (Measure.pi fun _ : Fin (C i.val) ↦
          categoricalMeasure (p.fiberCondSimplex g i.val i.property)) μ := fun i ↦ by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    have heval : fiberOrderSample p g C i.val i.property = Function.eval i ∘ extract := rfl
    rw [heval, ← Measure.map_map (measurable_pi_apply i) Measurable.of_discrete]
    change (μ.map extract).map (Function.eval i) = _; rw [hjoint]
    exact (measurePreserving_eval _ i).map_eq
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ Measurable.of_discrete.aemeasurable).mpr ?_,
    hlaw⟩
  change μ.map extract = _; rw [hjoint]; congr 1; funext i; exact (hlaw i).map_eq.symm

end CategoricalGroupedSampling

section CategoricalConditionalItemCounts

variable {J I : Type*} [Fintype J] [Fintype I] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Conditioned on `categoricalGroupCounts g ω = C`, pushing
`Measure.pi (fun _ ↦ categoricalMeasure p)` forward along `categoricalItemCounts` yields the
reassembled independent per-fiber multinomial law
`(Measure.pi fun i ↦ groupedFiberMeasure p g i (C i)).map (fun K j ↦ K (g j) ⟨j, rfl⟩)`. -/
theorem cond_pi_categoricalMeasure_map_categoricalItemCounts (m : ℕ) (p : StdSimplex ℝ≥0 J)
    (g : J → I) {C : I → ℕ} (hc : multinomialMeasure m (p.map g) {C} ≠ 0) :
    ((Measure.pi fun _ : Fin m ↦ categoricalMeasure p)[|
        {ω | categoricalGroupCounts g ω = C}]).map categoricalItemCounts =
      (Measure.pi fun i : I ↦ groupedFiberMeasure p g i (C i)).map
        (fun K j ↦ K (g j) ⟨j, rfl⟩) := by
  classical
  let P : Measure (Fin m → J) := Measure.pi fun _ : Fin m ↦ categoricalMeasure p
  let μ : Measure (Fin m → J) := P[| {ω | categoricalGroupCounts g ω = C}]
  let A := {i : I // (p.map g).weights i ≠ 0}
  let extract : (Fin m → J) → (∀ i : A, Fin (C i.val) → {j : J // g j = i.val}) :=
    fun ω i ↦ fiberOrderSample p g C i.val i.property ω
  have hC_supp := (multinomialMeasure_singleton_ne_zero_iff m (p.map g) C).mp hc
  have hC_zero : ∀ i : I, (p.map g).weights i = 0 → C i = 0 := fun i hi ↦
    by_contra fun hCi ↦ hC_supp.2 i hCi hi
  let countByFiber : (∀ i : A, Fin (C i.val) → {j : J // g j = i.val}) →
      (∀ i : I, {j : J // g j = i} → ℕ) := fun z i j ↦
    if hi : (p.map g).weights i = 0 then 0
    else (Finset.univ.filter fun r : Fin (C i) ↦ z ⟨i, hi⟩ r = j).card
  let reassemble : (∀ i : I, {j : J // g j = i} → ℕ) → (J → ℕ) := fun K j ↦ K (g j) ⟨j, rfl⟩
  have hae : categoricalItemCounts =ᵐ[μ] (reassemble ∘ countByFiber) ∘ extract := by
    filter_upwards [ae_cond_mem (μ := P) MeasurableSet.of_discrete] with ω hω
    ext j; change categoricalItemCounts ω j = reassemble (countByFiber (extract ω)) j
    simp only [categoricalItemCounts_apply]; dsimp only [reassemble, countByFiber]
    by_cases hgj : (p.map g).weights (g j) = 0
    · rw [dite_eq_left_of_eq_true (eq_true hgj)]
      have hcard0 : (Finset.univ.filter fun t : Fin m ↦ g (ω t) = g j).card = 0 := by
        simpa [categoricalGroupCounts_apply] using (congrFun hω (g j)).trans (hC_zero (g j) hgj)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t _ ht
      have hmem : t ∈ Finset.univ.filter fun s : Fin m ↦ g (ω s) = g j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, congrArg g ht⟩
      rw [Finset.card_eq_zero.mp hcard0] at hmem; exact Finset.notMem_empty t hmem
    · rw [dite_eq_right_of_eq_false (eq_false hgj)]
      have hcard : (Finset.univ.filter fun t : Fin m ↦ g (ω t) = g j).card = C (g j) := by
        simpa [categoricalGroupCounts_apply] using congrFun hω (g j)
      let fib := Finset.univ.filter fun t : Fin m ↦ g (ω t) = g j
      refine Finset.card_bij
        (fun t ht ↦ (fib.orderIsoOfFin hcard).symm ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_univ t, congrArg g (Finset.mem_filter.mp ht).2⟩⟩)
        (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        change (fiberOrderSample p g C (g j) hgj ω _).val = j
        rw [fiberOrderSample_apply p g C (g j) hgj hcard]
        have hemb : fib.orderEmbOfFin hcard ((fib.orderIsoOfFin hcard).symm
            ⟨t, Finset.mem_filter.mpr
              ⟨Finset.mem_univ t, congrArg g (Finset.mem_filter.mp ht).2⟩⟩) = t :=
          congrArg Subtype.val ((fib.orderIsoOfFin hcard).apply_symm_apply _)
        rw [hemb]; exact (Finset.mem_filter.mp ht).2
      · exact congrArg Subtype.val ((fib.orderIsoOfFin hcard).symm.injective heq)
      · let t := fib.orderEmbOfFin hcard r
        have ht_mem : ω t = j := by
          have hval := congrArg Subtype.val (Finset.mem_filter.mp hr).2
          change (fiberOrderSample p g C (g j) hgj ω r).val = j at hval
          rwa [fiberOrderSample_apply p g C (g j) hgj hcard r] at hval
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_mem⟩,
          (fib.orderIsoOfFin hcard).injective (by simp [t]; rfl)⟩
  rw [Measure.map_congr hae, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    cond_pi_categoricalMeasure_map_fiberOrderSample m p g hc,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  dsimp only [reassemble]; congr 1
  refine Measure.ext_of_singleton fun K ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton K), Measure.pi_singleton]
  by_cases hex : ∃ i : I, (p.map g).weights i = 0 ∧ K i ≠ 0
  · obtain ⟨i₀, hi₀, hKi₀⟩ := hex
    rw [show countByFiber ⁻¹' {K} = ∅ from by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hz; apply hKi₀; have hzi := congrFun hz i₀; dsimp only [countByFiber] at hzi
      simp only [dite_eq_left_of_eq_true (eq_true hi₀)] at hzi; exact hzi.symm, measure_empty]
    symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [groupedFiberMeasure_of_weights_map_eq_zero p g hi₀,
      Measure.dirac_apply' _ (MeasurableSet.singleton _)]; simp [hKi₀]
  · push Not at hex
    have hpre : countByFiber ⁻¹' {K} = Set.pi Set.univ fun i : A ↦
          (fun z : Fin (C i.val) → {j : J // g j = i.val} ↦ fun j : {j : J // g j = i.val} ↦
            (Finset.univ.filter fun r : Fin (C i.val) ↦ z r = j).card) ⁻¹' {K i.val} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]; constructor
      · intro hz i; have hzi := congrFun hz i.val; dsimp only [countByFiber] at hzi
        simp only [dite_eq_right_of_eq_false (eq_false i.property)] at hzi; exact hzi
      · intro hz; ext i j; dsimp only [countByFiber]; by_cases hi : (p.map g).weights i = 0
        · rw [dite_eq_left_of_eq_true (eq_true hi)]; exact (congrFun (hex i hi) j).symm
        · rw [dite_eq_right_of_eq_false (eq_false hi)]; exact congrFun (hz ⟨i, hi⟩) j
    rw [hpre, Measure.pi_pi]
    have hactive : ∀ i : A,
        (Measure.pi fun _ : Fin (C i.val) ↦
          categoricalMeasure (p.fiberCondSimplex g i.val i.property))
          ((fun (z : Fin (C i.val) → {j : J // g j = i.val}) (j : {j : J // g j = i.val}) ↦
            (Finset.univ.filter fun r : Fin (C i.val) ↦ z r = j).card) ⁻¹' {K i.val}) =
          groupedFiberMeasure p g i.val (C i.val) {K i.val} := fun i ↦ by
      let _ : Fintype {j : J // g j = i.val} := Fintype.ofFinite _
      rw [← Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton (K i.val)),
        groupedFiberMeasure_of_weights_map_ne_zero p g i.property]
      convert congrFun (congrArg DFunLike.coe
        (map_card_filter_pi_categoricalMeasure (J := Fin (C i.val))
          (p.fiberCondSimplex g i.val i.property))) {K i.val}; simp
    rw [Finset.prod_congr rfl fun i _ ↦ hactive i]
    have hprod_split : (∏ i : I, groupedFiberMeasure p g i (C i) {K i}) =
        (∏ i : A, groupedFiberMeasure p g i.val (C i.val) {K i.val}) *
          ∏ i : {i : I // (p.map g).weights i = 0},
            groupedFiberMeasure p g i.val (C i.val) {K i.val} := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (p := fun i : I ↦ (p.map g).weights i ≠ 0)]
      congr 1
      · exact Finset.prod_subtype (Finset.univ.filter fun i : I ↦ (p.map g).weights i ≠ 0)
          (p := fun i : I ↦ (p.map g).weights i ≠ 0) (by simp)
          (fun i ↦ groupedFiberMeasure p g i (C i) {K i})
      · exact Finset.prod_subtype (Finset.univ.filter fun i : I ↦ ¬(p.map g).weights i ≠ 0)
          (p := fun i : I ↦ (p.map g).weights i = 0) (by simp)
          (fun i ↦ groupedFiberMeasure p g i (C i) {K i})
    rw [hprod_split, show (∏ i : {i : I // (p.map g).weights i = 0},
        groupedFiberMeasure p g i.val (C i.val) {K i.val}) = 1 from Finset.prod_eq_one fun i _ ↦ by
      rw [groupedFiberMeasure_of_weights_map_eq_zero p g i.property, hex i.val i.property,
        Measure.dirac_apply' _ (MeasurableSet.singleton 0)]; simp, mul_one]

/-- **Bulk i.i.d. categorical sampling and grouped multinomial equivalence**:
under `m` independent draws from `categoricalMeasure p`,
1. `categoricalGroupCounts g` has law `multinomialMeasure m (p.map g)`;
2. conditioned on any reachable `C`, the ordered fiber draws `fiberOrderSample p g C i.1 i.2`
   across active groups are mutually independent and have law
   `Measure.pi (fun _ : Fin (C i.1) ↦ categoricalMeasure (p.fiberCondSimplex g i.1 i.2))`;
3. `categoricalItemCounts` equals drawing `C ~ multinomialMeasure m (p.map g)`, drawing
   independent per-fiber count vectors `groupedFiberMeasure p g i (C i)`, and reassembling. -/
theorem iid_categorical_eq_grouped_multinomial [DecidableEq I] (m : ℕ) (p : StdSimplex ℝ≥0 J)
    (g : J → I) :
    (Measure.pi fun _ : Fin m ↦ categoricalMeasure p).map (categoricalGroupCounts g) =
        multinomialMeasure m (p.map g) ∧
      (∀ C : I → ℕ, multinomialMeasure m (p.map g) {C} ≠ 0 →
        ((Measure.pi fun _ : Fin m ↦ categoricalMeasure p)[|
            {ω | categoricalGroupCounts g ω = C}]).map
            (fun ω (i : {i : I // (p.map g).weights i ≠ 0}) ↦
              fiberOrderSample p g C i.val i.property ω) =
          Measure.pi fun i : {i : I // (p.map g).weights i ≠ 0} ↦
            Measure.pi fun _ : Fin (C i.val) ↦
              categoricalMeasure (p.fiberCondSimplex g i.val i.property)) ∧
      (Measure.pi fun _ : Fin m ↦ categoricalMeasure p).map categoricalItemCounts =
        (multinomialMeasure m (p.map g)).bind fun C ↦
          (Measure.pi fun i : I ↦ groupedFiberMeasure p g i (C i)).map
            (fun K j ↦ K (g j) ⟨j, rfl⟩) :=
  ⟨map_categoricalGroupCounts_pi_categoricalMeasure m p g,
    fun _ hc ↦ cond_pi_categoricalMeasure_map_fiberOrderSample m p g hc,
    (map_categoricalItemCounts_pi_categoricalMeasure m p).trans
      (multinomialMeasure_eq_grouped_bind m p g)⟩

end CategoricalConditionalItemCounts

/-! ### Concrete non-vacuity and boundary witnesses -/

section Witnesses

private def finThreeWitnessSimplex : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 3, 1 / 6]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three]; norm_num

/-- **Three-category sequential binomial witness**: on `Fin 3` with `m = 2` trials and
probabilities `(1 / 2, 1 / 3, 1 / 6)`, `condHeadProb = 1 / 2`, `tailCondSimplex` has weights
`(2 / 3, 1 / 3)`, `seqCondProb` gives `(1 / 2, 2 / 3, 1)`,
`seqBinomialMeasure 3 2 p = multinomialMeasure 2 p`, and the singleton masses at `![1, 1, 0]` and
`![0, 1, 1]` equal `1 / 3` and `1 / 9`. -/
theorem finThreeSeqBinomialWitness :
    ∃ p : StdSimplex ℝ≥0 (Fin 3), (p.condHeadProb : ℝ) = 1 / 2 ∧
      (∃ hp : p.weights 0 < 1, ((p.tailCondSimplex hp).weights 0 : ℝ) = 2 / 3 ∧
        ((p.tailCondSimplex hp).weights 1 : ℝ) = 1 / 3) ∧
      (p.seqCondProb 0 : ℝ) = 1 / 2 ∧ (p.seqCondProb 1 : ℝ) = 2 / 3 ∧
      (p.seqCondProb 2 : ℝ) = 1 ∧ seqBinomialMeasure 3 2 p = multinomialMeasure 2 p ∧
      (seqBinomialMeasure 3 2 p).real {![1, 1, 0]} = 1 / 3 ∧
      (seqBinomialMeasure 3 2 p).real {![0, 1, 1]} = 1 / 9 := by
  have hp : finThreeWitnessSimplex.weights 0 < 1 := by
    simp only [finThreeWitnessSimplex, Finsupp.coe_equivFunOnFinite_symm]; norm_num
  have hseq := seqBinomialMeasure_eq_multinomialMeasure (by omega : 1 ≤ 3) 2 finThreeWitnessSimplex
  refine ⟨finThreeWitnessSimplex, by simp [finThreeWitnessSimplex], ⟨hp, ?_, ?_⟩,
    by simp [finThreeWitnessSimplex], ?_, ?_, hseq, by
      rw [hseq, multinomialMeasure_real_singleton]
      simp [finThreeWitnessSimplex, Fin.sum_univ_three, Fin.prod_univ_three], by
      rw [hseq, multinomialMeasure_real_singleton]
      simp [finThreeWitnessSimplex, Fin.sum_univ_three, Fin.prod_univ_three]; norm_num⟩
  · rw [StdSimplex.coe_weights_tailCondSimplex_apply]; simp [finThreeWitnessSimplex]; norm_num
  · rw [StdSimplex.coe_weights_tailCondSimplex_apply]; simp [finThreeWitnessSimplex]; norm_num
  · simp only [StdSimplex.coe_seqCondProb]
    rw [show (Finset.univ.filter fun j : Fin 3 ↦ j < 1) = {0} from by decide, Finset.sum_singleton]
    simp [finThreeWitnessSimplex]; norm_num
  · simp only [StdSimplex.coe_seqCondProb]
    rw [show (Finset.univ.filter fun j : Fin 3 ↦ j < 2) = {0, 1} from by decide,
      Finset.sum_pair (by decide)]; simp [finThreeWitnessSimplex]; norm_num

private def finFourWitnessSimplex : StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 5, 2 / 5, 1 / 10, 3 / 10]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four]; norm_num

private def finFourToTwoGroup : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- **Asymmetric `Fin 4 → Fin 2` grouped multinomial witness**: with weights
`(1 / 5, 2 / 5, 1 / 10, 3 / 10)` grouped via `g = ![0, 0, 1, 1]`, the coarse simplex is
`(3 / 5, 2 / 5)`, the fiber conditional simplices are `(1 / 3, 2 / 3)` and `(1 / 4, 3 / 4)`, the
grouped bind holds, and at `m = 3` and `C = ![2, 1]` the coarse mass is `54 / 125 > 0`, the fine
singleton mass at `![1, 1, 0, 1]` is `18 / 125`, and the conditional fiber draws equal the
product of `(1 / 3, 2 / 3)^{\otimes 2}` and `(1 / 4, 3 / 4)^{\otimes 1}`. -/
theorem finFourTwoGroupedWitness :
    ∃ (p : StdSimplex ℝ≥0 (Fin 4)) (g : Fin 4 → Fin 2) (hg : g = ![0, 0, 1, 1]),
      ((p.map g).weights 0 : ℝ) = 3 / 5 ∧ ((p.map g).weights 1 : ℝ) = 2 / 5 ∧
      (∃ h0 : (p.map g).weights 0 ≠ 0,
        ((p.fiberCondSimplex g 0 h0).weights ⟨0, by simp [hg]⟩ : ℝ) = 1 / 3 ∧
        ((p.fiberCondSimplex g 0 h0).weights ⟨1, by simp [hg]⟩ : ℝ) = 2 / 3) ∧
      (∃ h1 : (p.map g).weights 1 ≠ 0,
        ((p.fiberCondSimplex g 1 h1).weights ⟨2, by simp [hg]⟩ : ℝ) = 1 / 4 ∧
        ((p.fiberCondSimplex g 1 h1).weights ⟨3, by simp [hg]⟩ : ℝ) = 3 / 4) ∧
      multinomialMeasure 3 p = (multinomialMeasure 3 (p.map g)).bind (fun C ↦
        (Measure.pi fun i : Fin 2 ↦ groupedFiberMeasure p g i (C i)).map
          (fun K j ↦ K (g j) ⟨j, rfl⟩)) ∧
      multinomialMeasure 3 (p.map g) {![2, 1]} ≠ 0 ∧
      (multinomialMeasure 3 (p.map g)).real {![2, 1]} = 54 / 125 ∧
      (multinomialMeasure 3 p).real {![1, 1, 0, 1]} = 18 / 125 ∧
      ((Measure.pi fun _ : Fin 3 ↦ categoricalMeasure p)[|
          {ω | categoricalGroupCounts g ω = ![2, 1]}]).map
          (fun ω (i : {i : Fin 2 // (p.map g).weights i ≠ 0}) ↦
            fiberOrderSample p g ![2, 1] i.val i.property ω) =
        Measure.pi fun i : {i : Fin 2 // (p.map g).weights i ≠ 0} ↦
          Measure.pi fun _ : Fin ((![2, 1] : Fin 2 → ℕ) i.val) ↦
            categoricalMeasure (p.fiberCondSimplex g i.val i.property) := by
  have hw0 : ((finFourWitnessSimplex.map finFourToTwoGroup).weights 0 : ℝ) = 3 / 5 := by
    rw [StdSimplex.weights_map_apply,
      show (Finset.univ.filter fun j : Fin 4 ↦ finFourToTwoGroup j = 0) = {0, 1} from by decide,
      Finset.sum_pair (by decide), NNReal.coe_add]; simp [finFourWitnessSimplex]; norm_num
  have hw1 : ((finFourWitnessSimplex.map finFourToTwoGroup).weights 1 : ℝ) = 2 / 5 := by
    rw [StdSimplex.weights_map_apply,
      show (Finset.univ.filter fun j : Fin 4 ↦ finFourToTwoGroup j = 1) = {2, 3} from by decide,
      Finset.sum_pair (by decide), NNReal.coe_add]; simp [finFourWitnessSimplex]; norm_num
  have h0_ne : (finFourWitnessSimplex.map finFourToTwoGroup).weights 0 ≠ 0 := fun h ↦ by
    have : ((finFourWitnessSimplex.map finFourToTwoGroup).weights 0 : ℝ) = 0 := by exact_mod_cast h
    linarith [hw0]
  have h1_ne : (finFourWitnessSimplex.map finFourToTwoGroup).weights 1 ≠ 0 := fun h ↦ by
    have : ((finFourWitnessSimplex.map finFourToTwoGroup).weights 1 : ℝ) = 0 := by exact_mod_cast h
    linarith [hw1]
  have hc_ne :
      multinomialMeasure 3 (finFourWitnessSimplex.map finFourToTwoGroup) {![2, 1]} ≠ 0 := by
    rw [multinomialMeasure_singleton_ne_zero_iff]
    refine ⟨by simp [Fin.sum_univ_two], fun i _ ↦ ?_⟩; fin_cases i <;> assumption
  refine ⟨finFourWitnessSimplex, finFourToTwoGroup, rfl, hw0, hw1, ⟨h0_ne, ?_, ?_⟩, ⟨h1_ne, ?_, ?_⟩,
    multinomialMeasure_eq_grouped_bind 3 finFourWitnessSimplex finFourToTwoGroup, hc_ne, by
      rw [multinomialMeasure_real_singleton]; split_ifs with h
      · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, pow_one]; rw [hw0, hw1]; norm_num [Nat.factorial]
      · exact absurd (by simp [Fin.sum_univ_two] : ∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i = 3) h,
    by rw [multinomialMeasure_real_singleton]
       simp [finFourWitnessSimplex, Fin.sum_univ_four, Fin.prod_univ_four]; norm_num,
    cond_pi_categoricalMeasure_map_fiberOrderSample 3 finFourWitnessSimplex
      finFourToTwoGroup hc_ne⟩
  · rw [StdSimplex.coe_weights_fiberCondSimplex_apply, hw0]; simp [finFourWitnessSimplex]; norm_num
  · rw [StdSimplex.coe_weights_fiberCondSimplex_apply, hw0]; simp [finFourWitnessSimplex]; norm_num
  · rw [StdSimplex.coe_weights_fiberCondSimplex_apply, hw1]; simp [finFourWitnessSimplex]; norm_num
  · rw [StdSimplex.coe_weights_fiberCondSimplex_apply, hw1]; simp [finFourWitnessSimplex]; norm_num

private def finFourZeroFiberSimplex : StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2, 0, 0]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four]; norm_num

/-- **Boundary zero-weight fiber witness**: on `Fin 4 → Fin 2` with weights `(1 / 2, 1 / 2, 0, 0)`
and grouping `(0, 0, 1, 1)`, group `1` has mapped weight `0`, `groupedFiberMeasure` defaults to
`Measure.dirac 0`, and `multinomialMeasure_eq_grouped_bind` holds without positive-weight
restrictions. -/
theorem finFourTwoZeroFiberWitness :
    ∃ (p : StdSimplex ℝ≥0 (Fin 4)) (g : Fin 4 → Fin 2),
      (p.map g).weights 1 = 0 ∧ (∀ c : ℕ, groupedFiberMeasure p g 1 c = Measure.dirac 0) ∧
      multinomialMeasure 2 p = (multinomialMeasure 2 (p.map g)).bind fun C ↦
        (Measure.pi fun i : Fin 2 ↦ groupedFiberMeasure p g i (C i)).map
          (fun K j ↦ K (g j) ⟨j, rfl⟩) := by
  have hw1 : (finFourZeroFiberSimplex.map finFourToTwoGroup).weights 1 = 0 := by
    rw [StdSimplex.weights_map_apply,
      show (Finset.univ.filter fun j : Fin 4 ↦ finFourToTwoGroup j = 1) = {2, 3} from by decide,
      Finset.sum_pair (by decide)]; simp [finFourZeroFiberSimplex]
  exact ⟨finFourZeroFiberSimplex, finFourToTwoGroup, hw1, fun c ↦
    groupedFiberMeasure_of_weights_map_eq_zero finFourZeroFiberSimplex finFourToTwoGroup hw1 c,
    multinomialMeasure_eq_grouped_bind 2 finFourZeroFiberSimplex finFourToTwoGroup⟩

end Witnesses

end ProbabilityTheory
