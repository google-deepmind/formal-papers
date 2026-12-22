module

public import PaperLib.Probability.Combinatorics.BallsAndBins.Asymptotics
public import PaperLib.Probability.Concentration.ChernoffKL
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Poissonized Balls-and-Bins Occupancy Model, Binomial KL Rate, and Multinomial Separation

This module develops the Poissonized balls-and-bins occupancy model in which `M` bins independently
receive `Poisson(N / M)` balls, establishes its exact binomial occupancy law and binary
Kullback–Leibler large-deviations rate function `ProbabilityTheory.poissonBallsBinsRate`, and proves
both the universal majorization `poissonBallsBinsRate c δ ≤ ballsBinsRate c δ` and the strict
low-occupancy separation as `δ → 0⁺`:

1. **Poissonized occupied-bin count and cumulative probability
   (`ProbabilityTheory.poissonOccupiedBinCount`, `ProbabilityTheory.poissonBallsBinsLeProb`)**:
   occupied-bin count `(Finset.univ.filter fun b : Fin M ↦ 0 < y b).card` on `Fin M → ℕ` and
   cumulative tail probability under `Measure.pi fun _ : Fin M ↦ poissonMeasure (toNNReal (N / M))`,
   with `[0, 1]` bounds and threshold monotonicity.
2. **Exact binomial law and cumulative sum formula**: for `0 ≤ N`,
   `HasLaw poissonOccupiedBinCount (binomial M (poissonOccProb hN M)) (Measure.pi ...)` and
   `poissonBallsBinsLeProb N M K` equals
   `∑ i ∈ Finset.range (min K M + 1), (M.choose i : ℝ) * (1 - exp (-N / M)) ^ i *`
   `exp (-(M - i : ℝ) * N / M)`.
3. **Poissonian rate function (`ProbabilityTheory.poissonBallsBinsRate`)**: defined as
   `binaryKLDiv δ (1 - exp (-c))` for `δ ≤ 1 - exp (-c)` and `0` above `1 - exp (-c)`, with
   complement symmetry `binaryKLDiv (1 - δ) (exp (-c))`, joint continuity on `(0, ∞) × (0, 1)`, and
   exact exponential rate `-(1 / M) * log (poissonBallsBinsLeProb (c * M) M (K M)) →`
   `poissonBallsBinsRate c δ` via Chebyshev's inequality above `1 - exp (-c)` and the binary-KL
   Chernoff / binomial-entropy sandwich below `1 - exp (-c)`.
4. **Multinomial comparison and low-occupancy separation**: conditional multinomial bridge from
   `TauCeti.Probability.cond_pi_poissonMeasure` + `iIndepFun.hasLaw_card_filter_multinomialMeasure`
   yielding `poissonBallsBinsRate c δ ≤ ballsBinsRate c δ` on `(0, ∞) × (0, 1)`, bounded limit
   `poissonBallsBinsRate c δ → c` as `δ → 0⁺`, and existence of `δ ∈ (0, 1)` with
   `poissonBallsBinsRate c δ < ballsBinsRate c δ` for every `0 < c`.

## Main declarations

- `ProbabilityTheory.poissonOccupiedBinCount`, `ProbabilityTheory.poissonOccupiedBinCount_def`,
  `ProbabilityTheory.poissonBallsBinsLeProb`, `ProbabilityTheory.poissonBallsBinsLeProb_def`,
  `ProbabilityTheory.poissonBallsBinsLeProb_nonneg`,
  `ProbabilityTheory.poissonBallsBinsLeProb_le_one`,
  `ProbabilityTheory.poissonBallsBinsLeProb_mono`
- `ProbabilityTheory.poissonOccProb`, `ProbabilityTheory.hasLaw_poissonOccupiedBinCount`,
  `ProbabilityTheory.poissonBallsBinsLeProb_eq_sum_choose`
- `ProbabilityTheory.poissonBallsBinsRate`, `ProbabilityTheory.poissonBallsBinsRate_def`,
  `ProbabilityTheory.poissonBallsBinsRate_of_le`, `ProbabilityTheory.poissonBallsBinsRate_of_gt`,
  `ProbabilityTheory.poissonBallsBinsRate_eq_one_sub`,
  `ProbabilityTheory.continuousOn_poissonBallsBinsRate`,
  `ProbabilityTheory.tendsto_neg_div_log_poissonBallsBinsLeProb`
- `ProbabilityTheory.poissonBallsBinsRate_le_ballsBinsRate`,
  `ProbabilityTheory.tendsto_poissonBallsBinsRate_low_occ`,
  `ProbabilityTheory.exists_poissonBallsBinsRate_lt_ballsBinsRate`

## References

* Yan Hao Ling, Jonathan Scarlett, *Exact Error Exponents of Concatenated Codes for DNA
  Storage*, arXiv:2409.01223 (2025) (source licensed under CC BY 4.0).
-/

public section

open Convexity Filter InformationTheory MeasureTheory Real Set Topology
open scoped BigOperators Finset NNReal ENNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Poissonized occupied-bin count and cumulative occupancy probability -/

section Defs

/-- The number of occupied (nonempty) bins for a bin-count vector `y : Fin M → ℕ`, defined as the
number of coordinates `b` with `0 < y b`. -/
def poissonOccupiedBinCount {M : ℕ} (y : Fin M → ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin M ↦ 0 < y b).card

/-- Definitional unfolding of `ProbabilityTheory.poissonOccupiedBinCount`. -/
theorem poissonOccupiedBinCount_def {M : ℕ} (y : Fin M → ℕ) :
    poissonOccupiedBinCount y = (Finset.univ.filter fun b : Fin M ↦ 0 < y b).card := by rfl

/-- `poissonOccupiedBinCount y` never exceeds `M`. -/
theorem poissonOccupiedBinCount_le_bins {M : ℕ} (y : Fin M → ℕ) :
    poissonOccupiedBinCount y ≤ M := by
  rw [poissonOccupiedBinCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

/-- Sum-of-indicators representation of `poissonOccupiedBinCount`. -/
theorem poissonOccupiedBinCount_eq_sum_ite {M : ℕ} (y : Fin M → ℕ) :
    poissonOccupiedBinCount y = ∑ b : Fin M, if 0 < y b then 1 else 0 := by
  rw [poissonOccupiedBinCount_def, Finset.card_filter]

/-- Cumulative probability `ℙ(poissonOccupiedBinCount y ≤ K)` under `M` independent
`Poisson(toNNReal (N / M))` bin counts. -/
noncomputable def poissonBallsBinsLeProb (N : ℝ) (M K : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal (N / M))).real
    {y | poissonOccupiedBinCount y ≤ K}

/-- Definitional unfolding of `ProbabilityTheory.poissonBallsBinsLeProb`. -/
theorem poissonBallsBinsLeProb_def (N : ℝ) (M K : ℕ) :
    poissonBallsBinsLeProb N M K =
      (Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal (N / M))).real
        {y | poissonOccupiedBinCount y ≤ K} := by rfl

/-- `poissonBallsBinsLeProb N M K` is nonnegative. -/
theorem poissonBallsBinsLeProb_nonneg (N : ℝ) (M K : ℕ) :
    0 ≤ poissonBallsBinsLeProb N M K := by
  rw [poissonBallsBinsLeProb_def]; exact measureReal_nonneg

/-- `poissonBallsBinsLeProb N M K` is at most `1`. -/
theorem poissonBallsBinsLeProb_le_one (N : ℝ) (M K : ℕ) :
    poissonBallsBinsLeProb N M K ≤ 1 := by
  rw [poissonBallsBinsLeProb_def]; exact measureReal_le_one

/-- `poissonBallsBinsLeProb N M K` is nondecreasing in the bin threshold `K`. -/
theorem poissonBallsBinsLeProb_mono (N : ℝ) (M : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    poissonBallsBinsLeProb N M K₁ ≤ poissonBallsBinsLeProb N M K₂ := by
  rw [poissonBallsBinsLeProb_def, poissonBallsBinsLeProb_def]
  exact measureReal_mono fun _ hy ↦ le_trans hy hK

end Defs

/-! ### 2. Exact binomial distribution and cumulative sum formula -/

section BinomialLaw

/-- Single-bin occupancy probability `1 - Real.exp (-N / M)` bundled in `unitInterval`
for `0 ≤ N`. -/
noncomputable def poissonOccProb {N : ℝ} (hN : 0 ≤ N) (M : ℕ) : unitInterval :=
  ⟨1 - Real.exp (-N / M),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN) (Nat.cast_nonneg M))),
    by linarith [Real.exp_pos (-N / (M : ℝ))]⟩

/-- Real coercion of `ProbabilityTheory.poissonOccProb`. -/
@[simp, grind =]
theorem coe_poissonOccProb {N : ℝ} (hN : 0 ≤ N) (M : ℕ) :
    (poissonOccProb hN M : ℝ) = 1 - Real.exp (-N / M) := by rfl

private lemma hasLaw_indicator_poissonMeasure (r : ℝ≥0) :
    HasLaw (fun k : ℕ ↦ if 0 < k then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, ⟨1 - Real.exp (-(r : ℝ)),
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)),
        by linarith [Real.exp_pos (-(r : ℝ))]⟩)
      (poissonMeasure r) := by
  set p : unitInterval := ⟨1 - Real.exp (-(r : ℝ)),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)),
    by linarith [Real.exp_pos (-(r : ℝ))]⟩
  refine ⟨Measurable.of_discrete.aemeasurable,
    Measure.ext_of_measureReal_singleton fun n ↦ ?_⟩
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton n)]
  match n with
  | 0 =>
    have hpre : (fun k : ℕ ↦ if 0 < k then (1 : ℕ) else 0) ⁻¹' {0} = {0} := by
      ext k; cases k <;> simp
    rw [hpre, TauCeti.Probability.poissonMeasure_real_singleton_zero,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl]
    simp [p]
  | 1 =>
    have hpre : (fun k : ℕ ↦ if 0 < k then (1 : ℕ) else 0) ⁻¹' {1} = ({0} : Set ℕ)ᶜ := by
      ext k; cases k <;> simp
    rw [hpre, probReal_compl_eq_one_sub (measurableSet_singleton 0),
      TauCeti.Probability.poissonMeasure_real_singleton_zero,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)]
  | m + 2 =>
    have hpre : (fun k : ℕ ↦ if 0 < k then (1 : ℕ) else 0) ⁻¹' {m + 2} = ∅ := by
      ext k; cases k <;> simp
    rw [hpre, measureReal_empty, bernoulliMeasure_real_apply_of_notMem_of_notMem p
      (measurableSet_singleton (m + 2)) (by simp) (by simp)]

/-- Under `M` independent `Poisson(N / M)` bin occupancies (`0 ≤ N`), the occupied-bin count
`poissonOccupiedBinCount` has the exact binomial distribution `Bin(M, 1 - Real.exp (-N / M))`. -/
theorem hasLaw_poissonOccupiedBinCount {N : ℝ} (hN : 0 ≤ N) (M : ℕ) :
    HasLaw (poissonOccupiedBinCount (M := M)) (binomial M (poissonOccProb hN M))
      (Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal (N / M))) := by
  let r : ℝ≥0 := Real.toNNReal (N / M)
  let μ : Fin M → Measure ℕ := fun _ ↦ poissonMeasure r
  have hr : (r : ℝ) = N / M := Real.coe_toNNReal _ (div_nonneg hN (Nat.cast_nonneg M))
  have hp_eq : (⟨1 - Real.exp (-(r : ℝ)),
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)),
      by linarith [Real.exp_pos (-(r : ℝ))]⟩ : unitInterval) = poissonOccProb hN M := by
    ext; simp [hr, neg_div]
  let X : Fin M → (Fin M → ℕ) → ℕ := fun b y ↦ if 0 < y b then 1 else 0
  have hindep : iIndepFun X (Measure.pi μ) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ k ↦ if 0 < k then 1 else 0) (fun _ ↦ Measurable.of_discrete)
  have hcoord : ∀ b : Fin M, HasLaw (X b) Ber((1 : ℕ), 0, poissonOccProb hN M) (Measure.pi μ) :=
    fun b ↦ hp_eq ▸ (hasLaw_indicator_poissonMeasure r).comp (measurePreserving_eval μ b).hasLaw
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hcoord
  rw [Fintype.card_fin] at hsum
  have hfun : (fun y : Fin M → ℕ ↦ ∑ b : Fin M, X b y) = poissonOccupiedBinCount := by
    funext y; exact (poissonOccupiedBinCount_eq_sum_ite y).symm
  rwa [hfun] at hsum

/-- Explicit cumulative binomial sum formula for `poissonBallsBinsLeProb N M K` (`0 ≤ N`). -/
theorem poissonBallsBinsLeProb_eq_sum_choose {N : ℝ} (hN : 0 ≤ N) (M K : ℕ) :
    poissonBallsBinsLeProb N M K =
      ∑ i ∈ Finset.range (min K M + 1),
        (M.choose i : ℝ) * (1 - Real.exp (-N / M)) ^ i * Real.exp (-(M - i : ℝ) * N / M) := by
  have hlaw := hasLaw_poissonOccupiedBinCount hN M
  let p := poissonOccProb hN M
  have hset : {y : Fin M → ℕ | poissonOccupiedBinCount y ≤ K} =
      {y : Fin M → ℕ | poissonOccupiedBinCount y ≤ min K M} := by
    ext y
    simp only [Set.mem_ofPred_eq, le_min_iff, and_iff_left (poissonOccupiedBinCount_le_bins y)]
  rw [poissonBallsBinsLeProb_def, hset,
    hlaw.measureReal_eq (p := fun k : ℕ ↦ k ≤ min K M) (.of_discrete)]
  have hunion : {k : ℕ | k ≤ min K M} = ⋃ i ∈ Finset.range (min K M + 1), ({i} : Set ℕ) := by
    ext k; simp
  rw [measureReal_def, hunion, measure_biUnion_finset
    (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij) (fun _ _ ↦ measurableSet_singleton _),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiM : i ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (min_le_right K M)
  rw [← measureReal_def, binomial_real_singleton]
  have h1p : 1 - (p : ℝ) = Real.exp (-N / M) := by simp [p]
  have hexp_pow : (Real.exp (-N / M)) ^ (M - i) = Real.exp (-(M - i : ℝ) * N / M) := by
    rw [← exp_natCast_mul, Nat.cast_sub hiM]; congr 1; ring
  rw [h1p, hexp_pow, coe_poissonOccProb]

end BinomialLaw

/-! ### 3. Poissonian rate function and exact exponential rate -/

section PoissonRate

/-- The Poissonian large-deviations rate function `f_Poi(c, δ)`: equal to
`InformationTheory.binaryKLDiv δ (1 - Real.exp (-c))` for `δ ≤ 1 - Real.exp (-c)` and `0` above
`1 - Real.exp (-c)`. -/
noncomputable def poissonBallsBinsRate (c δ : ℝ) : ℝ :=
  if δ ≤ 1 - Real.exp (-c) then InformationTheory.binaryKLDiv δ (1 - Real.exp (-c)) else 0

/-- Definitional unfolding of `ProbabilityTheory.poissonBallsBinsRate`. -/
theorem poissonBallsBinsRate_def (c δ : ℝ) :
    poissonBallsBinsRate c δ =
      if δ ≤ 1 - Real.exp (-c) then InformationTheory.binaryKLDiv δ (1 - Real.exp (-c))
      else 0 := by rfl

/-- Sub-threshold evaluation of `poissonBallsBinsRate c δ` (`δ ≤ 1 - Real.exp (-c)`). -/
theorem poissonBallsBinsRate_of_le {c δ : ℝ} (hδ : δ ≤ 1 - Real.exp (-c)) :
    poissonBallsBinsRate c δ = InformationTheory.binaryKLDiv δ (1 - Real.exp (-c)) := by
  rw [poissonBallsBinsRate_def, ite_eq_left hδ]

/-- Super-threshold evaluation of `poissonBallsBinsRate c δ` (`1 - Real.exp (-c) < δ`). -/
theorem poissonBallsBinsRate_of_gt {c δ : ℝ} (hδ : 1 - Real.exp (-c) < δ) :
    poissonBallsBinsRate c δ = 0 := by
  rw [poissonBallsBinsRate_def, ite_eq_right (not_le.mpr hδ)]

/-- At the threshold `δ = 1 - Real.exp (-c)`, `poissonBallsBinsRate c δ = 0`. -/
@[simp, grind =]
theorem poissonBallsBinsRate_at_threshold (c : ℝ) :
    poissonBallsBinsRate c (1 - Real.exp (-c)) = 0 := by
  rw [poissonBallsBinsRate_of_le le_rfl, InformationTheory.binaryKLDiv_self]

/-- Complement symmetry `binaryKLDiv δ (1 - exp (-c)) = binaryKLDiv (1 - δ) (exp (-c))` giving the
equivalent empty-bin form of `poissonBallsBinsRate`. -/
theorem poissonBallsBinsRate_eq_one_sub {c δ : ℝ} (hδ : δ ≤ 1 - Real.exp (-c)) :
    poissonBallsBinsRate c δ = InformationTheory.binaryKLDiv (1 - δ) (Real.exp (-c)) := by
  rw [poissonBallsBinsRate_of_le hδ, ← InformationTheory.binaryKLDiv_one_sub, sub_sub_cancel]

/-- Joint continuity of `(c, δ) ↦ poissonBallsBinsRate c δ` on `Set.Ioi 0 ×ˢ Set.Ioo 0 1`. -/
theorem continuousOn_poissonBallsBinsRate :
    ContinuousOn (Function.uncurry poissonBallsBinsRate)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ 1 - Real.exp (-p.1)}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 - Real.exp (-p.1) ≤ p.2}
  have hkl_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ InformationTheory.binaryKLDiv p.2 (1 - Real.exp (-p.1))) U := by
    refine InformationTheory.continuousOn_binaryKLDiv_prod.comp
      (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.2, 1 - Real.exp (-p.1)))
        (continuous_snd.prodMk (continuous_const.sub
          (Real.continuous_exp.comp continuous_fst.neg))))
      fun p hp ↦ ⟨trivial, ?_, ?_⟩
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp.1))
    · linarith [Real.exp_pos (-p.1)]
  have hf_on_A : ContinuousOn (Function.uncurry poissonBallsBinsRate) (U ∩ A) :=
    (hkl_cont.mono Set.inter_subset_left).congr fun _ hp ↦ poissonBallsBinsRate_of_le hp.2
  have hf_on_B : ContinuousOn (Function.uncurry poissonBallsBinsRate) (U ∩ B) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ by
      have hpB : 1 - Real.exp (-p.1) ≤ p.2 := hp.2
      rcases lt_or_eq_of_le hpB with hlt | heq
      · exact poissonBallsBinsRate_of_gt hlt
      · rw [Function.uncurry, ← heq, poissonBallsBinsRate_at_threshold]
  intro p hp
  rcases lt_trichotomy p.2 (1 - Real.exp (-p.1)) with hlt | heq | hgt
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < 1 - Real.exp (-q.1)} :=
      isOpen_lt continuous_snd (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg))
    refine (hf_on_A p ⟨hp, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨{q | q.2 < 1 - Real.exp (-q.1)}, hopen, hlt, fun q hq ↦ ?_⟩
    have hq1 : q.2 < 1 - Real.exp (-q.1) := hq.1
    exact ⟨hq.2, hq1.le⟩
  · have hcover : U = (U ∩ A) ∪ (U ∩ B) := by
      ext q
      simp only [Set.mem_union, Set.mem_inter_iff, A, B, Set.mem_ofPred_eq]
      exact ⟨fun hq ↦ (le_total q.2 (1 - Real.exp (-q.1))).imp (⟨hq, ·⟩) (⟨hq, ·⟩),
        by rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq⟩
    change ContinuousWithinAt (Function.uncurry poissonBallsBinsRate) U p
    rw [hcover]
    exact (hf_on_A p ⟨hp, heq.le⟩).union (hf_on_B p ⟨hp, heq.ge⟩)
  · have hopen : IsOpen {q : ℝ × ℝ | 1 - Real.exp (-q.1) < q.2} :=
      isOpen_lt (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg)) continuous_snd
    refine (hf_on_B p ⟨hp, hgt.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨{q | 1 - Real.exp (-q.1) < q.2}, hopen, hgt, fun q hq ↦ ?_⟩
    have hq1 : 1 - Real.exp (-q.1) < q.2 := hq.1
    exact ⟨hq.2, hq1.le⟩

private lemma binEntropy_add_logs_eq_neg_binaryKLDiv {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Real.binEntropy x + x * Real.log q + (1 - x) * Real.log (1 - q) =
      -InformationTheory.binaryKLDiv x q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [InformationTheory.binaryKLDiv_zero_left]
  · rcases hx1.eq_or_lt with rfl | hx_lt1
    · simp [InformationTheory.binaryKLDiv_one_left]
    · have h1x : 0 < 1 - x := sub_pos.mpr hx_lt1
      rw [InformationTheory.binaryKLDiv_def, Real.log_div hx_pos.ne' hq0.ne',
        Real.log_div h1x.ne' h1q.ne', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        Real.negMulLog, Real.negMulLog]
      ring

private lemma poissonBallsBinsLeProb_le_exp_neg_kl {c : ℝ} {M K : ℕ} (hc : 0 < c) (hM : 1 ≤ M)
    (hK : (K : ℝ) ≤ (M : ℝ) * (1 - Real.exp (-c))) :
    poissonBallsBinsLeProb (c * M) M K ≤
      Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv ((K : ℝ) / M) (1 - Real.exp (-c))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcM_nn : 0 ≤ c * (M : ℝ) := mul_nonneg hc.le hMpos.le
  set q : ℝ := 1 - Real.exp (-c)
  have hq0 : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hq1 : q < 1 := by linarith [Real.exp_pos (-c)]
  let pI : unitInterval := ⟨q, hq0.le, hq1.le⟩
  let ν : Measure (Fin M → ℕ) := Measure.pi fun _ : Fin M ↦ Ber((1 : ℕ), 0, pI)
  let X : Fin M → (Fin M → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hindep : iIndepFun X ν := by
    simpa [X, ν, Function.comp_def] using
      (iIndepFun_pi (μ := fun _ : Fin M ↦ Ber((1 : ℕ), 0, pI)) (fun _ ↦ aemeasurable_id)).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin M)), AEMeasurable (X i) ν := fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin M ↦ pI) i).aemeasurable
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin M)), ∀ᵐ ω ∂ν, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ by
      have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin M ↦ pI) i
      have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
        measurableSet_setOfPred.mp isClosed_Icc.measurableSet
      rw [hlaw.ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem pI isClosed_Icc.measurableSet.compl
        (by simp) (by simp)
  have hmean : ((Finset.univ : Finset (Fin M)).card : ℝ) * q ≤
      ∑ i ∈ (Finset.univ : Finset (Fin M)), ∫ ω, X i ω ∂ν := by
    have hcoord : ∀ i : Fin M, ∫ ω, X i ω ∂ν = q := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin M ↦ pI) i)
    simp [hcoord]
  have hKM_le : (K : ℝ) / M ≤ q := (div_le_iff₀' hMpos).mpr hK
  have hkl :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
      hindep (s := Finset.univ) (p := q) (q := (K : ℝ) / M) hmeas hbdd hq0 hq1 hmean
      (by positivity) hKM_le
  have hsum_law : HasLaw (fun ω : Fin M → ℕ ↦ ∑ i : Fin M, ω i) Bin(M, pI) ν := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (iIndepFun_pi (μ := fun _ : Fin M ↦ Ber((1 : ℕ), 0, pI)) (fun _ ↦ aemeasurable_id))
      fun i ↦ (measurePreserving_eval (fun _ : Fin M ↦ Ber((1 : ℕ), 0, pI)) i).hasLaw
  have hp_eq : poissonOccProb hcM_nn M = pI := by
    ext
    simp only [coe_poissonOccProb, pI, q]
    congr 2; field_simp [hMpos.ne']
  have hpoi_law := hasLaw_poissonOccupiedBinCount hcM_nn M
  rw [hp_eq] at hpoi_law
  have hlhs_eq : poissonBallsBinsLeProb (c * M) M K =
      ν.real {ω | ∑ i ∈ (Finset.univ : Finset (Fin M)), X i ω ≤ ((K : ℝ) / M) * (M : ℝ)} := by
    rw [poissonBallsBinsLeProb_def,
      hpoi_law.measureReal_eq (p := fun k : ℕ ↦ k ≤ K) (.of_discrete),
      ← hsum_law.measureReal_eq (p := fun k : ℕ ↦ k ≤ K) (.of_discrete)]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, X, ← Nat.cast_sum, div_mul_cancel₀ _ hMpos.ne', Nat.cast_le]
  rw [hlhs_eq]
  simpa [Finset.card_fin] using hkl

private lemma exp_neg_kl_div_le_poissonBallsBinsLeProb {c : ℝ} {M K : ℕ} (hc : 0 < c)
    (hM : 1 ≤ M) (hKM : K ≤ M) :
    Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv ((K : ℝ) / M) (1 - Real.exp (-c))) /
        ((M : ℝ) + 1) ≤
      poissonBallsBinsLeProb (c * M) M K := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcM_nn : 0 ≤ c * (M : ℝ) := mul_nonneg hc.le hMpos.le
  set q : ℝ := 1 - Real.exp (-c)
  have hq0 : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hq1 : q < 1 := by linarith [Real.exp_pos (-c)]
  have h1q : 1 - q = Real.exp (-c) := by dsimp only [q]; ring
  rw [poissonBallsBinsLeProb_eq_sum_choose hcM_nn M K, min_eq_left hKM]
  have hsingle : (M.choose K : ℝ) * (1 - Real.exp (-(c * (M : ℝ)) / M)) ^ K *
      Real.exp (-(M - K : ℝ) * (c * (M : ℝ)) / M) ≤
      ∑ i ∈ Finset.range (K + 1), (M.choose i : ℝ) *
        (1 - Real.exp (-(c * (M : ℝ)) / M)) ^ i *
        Real.exp (-(M - i : ℝ) * (c * (M : ℝ)) / M) := by
    refine Finset.single_le_sum
      (f := fun i ↦ (M.choose i : ℝ) * (1 - Real.exp (-(c * (M : ℝ)) / M)) ^ i *
        Real.exp (-(M - i : ℝ) * (c * (M : ℝ)) / M))
      (fun i _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_self K))
    have hbase : 0 ≤ 1 - Real.exp (-(c * (M : ℝ)) / M) := by
      have : -(c * (M : ℝ)) / (M : ℝ) = -c := by field_simp [hMpos.ne']
      rw [this]; exact hq0.le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase i)) (Real.exp_pos _).le
  refine le_trans ?_ hsingle
  have hdiv_c : -(c * (M : ℝ)) / (M : ℝ) = -c := by field_simp [hMpos.ne']
  have hexp_rem : Real.exp (-(M - K : ℝ) * (c * (M : ℝ)) / M) = (1 - q) ^ (M - K) := by
    rw [h1q, ← exp_natCast_mul, Nat.cast_sub hKM]; congr 1; field_simp [hMpos.ne']
  rw [hdiv_c, hexp_rem]
  have hchoose := Real.exp_mul_binEntropy_div_le_choose hM hKM
  have hq_pow : q ^ K * (1 - q) ^ (M - K) =
      Real.exp ((K : ℝ) * Real.log q + ((M : ℝ) - K) * Real.log (1 - q)) := by
    rw [Real.exp_add, exp_natCast_mul, Real.exp_log hq0, ← Nat.cast_sub hKM, exp_natCast_mul,
      Real.exp_log (sub_pos.mpr hq1)]
  have hkl_id := binEntropy_add_logs_eq_neg_binaryKLDiv (x := (K : ℝ) / M)
    (by positivity) ((div_le_one hMpos).mpr (Nat.cast_le.mpr hKM)) hq0 hq1
  have hexp_id : Real.exp ((M : ℝ) * Real.binEntropy ((K : ℝ) / M)) *
      (q ^ K * (1 - q) ^ (M - K)) =
      Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv ((K : ℝ) / M) q) := by
    rw [hq_pow, ← Real.exp_add]
    congr 1
    have hmul := congrArg (fun t ↦ (M : ℝ) * t) hkl_id
    have hlhs : (M : ℝ) * (Real.binEntropy ((K : ℝ) / M) + (K : ℝ) / M * Real.log q +
        (1 - (K : ℝ) / M) * Real.log (1 - q)) =
        (M : ℝ) * Real.binEntropy ((K : ℝ) / M) +
          ((K : ℝ) * Real.log q + ((M : ℝ) - K) * Real.log (1 - q)) := by
      field_simp [hMpos.ne']; ring
    have hrhs : (M : ℝ) * -InformationTheory.binaryKLDiv ((K : ℝ) / M) q =
        -(M : ℝ) * InformationTheory.binaryKLDiv ((K : ℝ) / M) q := by ring
    exact hlhs.symm.trans (hmul.trans hrhs)
  calc
    Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv ((K : ℝ) / M) q) / ((M : ℝ) + 1)
      = (Real.exp ((M : ℝ) * Real.binEntropy ((K : ℝ) / M)) / ((M : ℝ) + 1)) *
          (q ^ K * (1 - q) ^ (M - K)) := by rw [← hexp_id, div_mul_eq_mul_div]
    _ ≤ (M.choose K : ℝ) * (q ^ K * (1 - q) ^ (M - K)) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = (M.choose K : ℝ) * q ^ K * (1 - q) ^ (M - K) := by ring

private lemma tendsto_neg_div_log_poissonBallsBinsLeProb_of_lt {c δ : ℝ} {K : ℕ → ℕ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδq : δ < 1 - Real.exp (-c))
    (hK : Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M : ℝ)) atTop (𝓝 δ)) :
    Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (poissonBallsBinsLeProb (c * M) M (K M)))
      atTop (𝓝 (InformationTheory.binaryKLDiv δ (1 - Real.exp (-c)))) := by
  set q : ℝ := 1 - Real.exp (-c)
  have hq0 : 0 < q := hδ0.trans hδq
  have hq1 : q < 1 := by linarith [Real.exp_pos (-c)]
  have hkl_lim : Tendsto
      (fun M : ℕ ↦ InformationTheory.binaryKLDiv ((K M : ℝ) / (M : ℝ)) q)
      atTop (𝓝 (InformationTheory.binaryKLDiv δ q)) :=
    InformationTheory.tendsto_binaryKLDiv hK tendsto_const_nhds ⟨hq0, hq1⟩
  have hlogM_lim : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := h1.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h3 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 1) := by
      have h : Tendsto (fun M : ℕ ↦ 1 + 1 / (M : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      field_simp [hMpos.ne']
    simpa [mul_one] using (h2.mul h3).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M _
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      dsimp only [Function.comp_apply]; field_simp [hM1.ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hkl_lim
    (by simpa using hkl_lim.add hlogM_lim) ?_ ?_
  · filter_upwards [hK.eventually (Iio_mem_nhds hδq), eventually_ge_atTop (1 : ℕ)] with M hKM hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hK_le : (K M : ℝ) ≤ (M : ℝ) * q := by linarith [(div_lt_iff₀ hMpos).mp hKM]
    have hKM_le_M : K M ≤ M := by
      exact_mod_cast (hK_le.trans (mul_le_of_le_one_right hMpos.le hq1.le))
    have hp_pos : 0 < poissonBallsBinsLeProb (c * M) M (K M) :=
      lt_of_lt_of_le (by positivity) (exp_neg_kl_div_le_poissonBallsBinsLeProb hc hM1 hKM_le_M)
    have hlog := Real.log_le_log hp_pos (poissonBallsBinsLeProb_le_exp_neg_kl hc hM1 hK_le)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (by linarith [div_pos one_pos hMpos] :
      -(1 / (M : ℝ)) ≤ 0)
    have hrhs : -(1 / (M : ℝ)) * (-(M : ℝ) * InformationTheory.binaryKLDiv ((K M : ℝ) / M) q) =
        InformationTheory.binaryKLDiv ((K M : ℝ) / M) q := by field_simp [hMpos.ne']
    linarith
  · filter_upwards [hK.eventually (Iio_mem_nhds hδq), eventually_ge_atTop (1 : ℕ)] with M hKM hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hKM_le_M : K M ≤ M := by
      have hK_le : (K M : ℝ) ≤ (M : ℝ) * q := by linarith [(div_lt_iff₀ hMpos).mp hKM]
      exact_mod_cast (hK_le.trans (mul_le_of_le_one_right hMpos.le hq1.le))
    have hlb := exp_neg_kl_div_le_poissonBallsBinsLeProb hc hM1 hKM_le_M
    have hlog := Real.log_le_log (by positivity) hlb
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (by linarith [div_pos one_pos hMpos] :
      -(1 / (M : ℝ)) ≤ 0)
    have hrhs : -(1 / (M : ℝ)) *
        (-(M : ℝ) * InformationTheory.binaryKLDiv ((K M : ℝ) / M) q - Real.log ((M : ℝ) + 1)) =
        InformationTheory.binaryKLDiv ((K M : ℝ) / M) q + Real.log ((M : ℝ) + 1) / M := by
      field_simp [hMpos.ne']; ring
    linarith

/-- Exact Poissonian exponential rate: for `0 < c`, `δ ∈ Set.Ioo 0 1`, and `K M / M → δ`,
`-(1 / M) * Real.log (poissonBallsBinsLeProb (c * M) M (K M)) → poissonBallsBinsRate c δ`. -/
theorem tendsto_neg_div_log_poissonBallsBinsLeProb {c δ : ℝ} {K : ℕ → ℕ} (hc : 0 < c)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M : ℝ)) atTop (𝓝 δ)) :
    Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (poissonBallsBinsLeProb (c * M) M (K M)))
      atTop (𝓝 (poissonBallsBinsRate c δ)) := by
  set q : ℝ := 1 - Real.exp (-c)
  have hq0 : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hq1 : q < 1 := by linarith [Real.exp_pos (-c)]
  rcases lt_trichotomy δ q with hlt | rfl | hgt
  · rw [poissonBallsBinsRate_of_le hlt.le]
    exact tendsto_neg_div_log_poissonBallsBinsLeProb_of_lt hc hδ.1 hlt hK
  · rw [poissonBallsBinsRate_at_threshold, Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun x : ℝ ↦ InformationTheory.binaryKLDiv x q) q :=
      (InformationTheory.continuousOn_binaryKLDiv_prod.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, hq0, hq1⟩).continuousAt Filter.univ_mem
    have hlt_q : InformationTheory.binaryKLDiv q q < ε / 2 := by
      rw [InformationTheory.binaryKLDiv_self]; exact half_pos hε
    have hev_kl : ∀ᶠ x : ℝ in 𝓝 q, InformationTheory.binaryKLDiv x q < ε / 2 :=
      hcont.eventually (Iio_mem_nhds hlt_q)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev_kl
    set s : ℝ := q - min (q / 2) (η / 2)
    have hs_pos : 0 < s := by
      have : min (q / 2) (η / 2) ≤ q / 2 := min_le_left _ _
      linarith
    have hs_lt_q : s < q := sub_lt_self q (lt_min (half_pos hq0) (half_pos hη))
    have hkl_s : InformationTheory.binaryKLDiv s q < ε / 2 := by
      refine hball ?_
      rw [Real.dist_eq, show s - q = -min (q / 2) (η / 2) by ring, abs_neg,
        abs_of_pos (lt_min (half_pos hq0) (half_pos hη))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have hs_floor_lim : Tendsto (fun M : ℕ ↦ ((⌊s * (M : ℝ)⌋₊ : ℕ) : ℝ) / (M : ℝ))
        atTop (𝓝 s) := by
      have h_inv : Tendsto (fun M : ℕ ↦ s - 1 / (M : ℝ)) atTop (𝓝 s) := by
        simpa using (tendsto_const_nhds (x := s)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        rw [le_div_iff₀ hMpos]
        calc
          (s - 1 / (M : ℝ)) * (M : ℝ) = s * (M : ℝ) - 1 := by field_simp [hMpos.ne']
          _ ≤ (⌊s * (M : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (s * (M : ℝ))]
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hs_pos.le hMpos.le))
    have hlim_s := tendsto_neg_div_log_poissonBallsBinsLeProb_of_lt hc hs_pos hs_lt_q hs_floor_lim
    have hev_K : ∀ᶠ M : ℕ in atTop, ⌊s * (M : ℝ)⌋₊ ≤ K M := by
      filter_upwards [hK.eventually (Ioi_mem_nhds hs_lt_q), eventually_ge_atTop (1 : ℕ)]
        with M hM hM1
      exact Nat.floor_le_of_le ((lt_div_iff₀ (Nat.cast_pos.mpr hM1)).mp hM).le
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hev_K.and ((eventually_ge_atTop (1 : ℕ)).and
        (hlim_s.eventually (Iio_mem_nhds (by linarith : InformationTheory.binaryKLDiv s q < ε)))))
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨hKs, hM1, hrate_s⟩ := hM₀ M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hsM_le : ⌊s * (M : ℝ)⌋₊ ≤ M :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hMpos.le (hs_lt_q.trans hq1).le)
    have hps_pos : 0 < poissonBallsBinsLeProb (c * M) M ⌊s * (M : ℝ)⌋₊ :=
      lt_of_lt_of_le (by positivity) (exp_neg_kl_div_le_poissonBallsBinsLeProb hc hM1 hsM_le)
    have hlog_le := Real.log_le_log hps_pos (poissonBallsBinsLeProb_mono (c * M) M hKs)
    have hlog_np := Real.log_nonpos (poissonBallsBinsLeProb_nonneg (c * M) M (K M))
      (poissonBallsBinsLeProb_le_one (c * M) M (K M))
    have hnn : 0 ≤ -(1 / (M : ℝ)) * Real.log (poissonBallsBinsLeProb (c * M) M (K M)) := by
      nlinarith [div_pos one_pos hMpos]
    have hle_s : -(1 / (M : ℝ)) * Real.log (poissonBallsBinsLeProb (c * M) M (K M)) ≤
        -(1 / (M : ℝ)) * Real.log (poissonBallsBinsLeProb (c * M) M ⌊s * (M : ℝ)⌋₊) := by
      nlinarith [div_pos one_pos hMpos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hle_s.trans_lt hrate_s
  · rw [poissonBallsBinsRate_of_gt hgt]
    have hp_lim : Tendsto (fun M : ℕ ↦ poissonBallsBinsLeProb (c * M) M (K M)) atTop (𝓝 1) := by
      set γ : ℝ := (δ - q) / 2
      have hγ : 0 < γ := half_pos (sub_pos.mpr hgt)
      have hqγ : q + γ < δ := by dsimp only [γ]; linarith
      have hcheb_lim : Tendsto (fun M : ℕ ↦ 1 - q * (1 - q) / (γ ^ 2 * (M : ℝ))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun M : ℕ ↦ (q * (1 - q) / γ ^ 2) / (M : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := q * (1 - q) / γ ^ 2)).div_atTop tendsto_natCast_atTop_atTop
        simpa [div_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcheb_lim tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun M ↦ poissonBallsBinsLeProb_le_one (c * M) M (K M))
      filter_upwards [hK.eventually (Ioi_mem_nhds hqγ), eventually_ge_atTop (1 : ℕ)]
        with M hKM hM1
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      have hcM_nn : 0 ≤ c * (M : ℝ) := mul_nonneg hc.le hMpos.le
      have hgap : γ * (M : ℝ) < (K M : ℝ) - q * (M : ℝ) := by linarith [(lt_div_iff₀ hMpos).mp hKM]
      let pI : unitInterval := poissonOccProb hcM_nn M
      have hpI_coe : (pI : ℝ) = q := by
        simp only [pI, coe_poissonOccProb, q]
        congr 2; field_simp [hMpos.ne']
      have hlaw := hasLaw_poissonOccupiedBinCount hcM_nn M
      have hnatCast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, M, pI) Bin(M, pI) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      have hcast_law : HasLaw (fun y : Fin M → ℕ ↦ (poissonOccupiedBinCount y : ℝ))
          Bin(ℝ, M, pI)
          (Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal ((c * M) / M))) :=
        hnatCast.comp hlaw
      have hmem : MemLp (fun y : Fin M → ℕ ↦ (poissonOccupiedBinCount y : ℝ)) 2
          (Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal ((c * M) / M))) := by
        have hm2 : MemLp id 2 Bin(ℝ, M, pI) :=
          (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)
        exact (memLp_map_measure_iff aestronglyMeasurable_id
          hcast_law.aemeasurable).mp (hcast_law.map_eq.symm ▸ hm2)
      have hmean : (∫ y, (poissonOccupiedBinCount y : ℝ)
          ∂Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal ((c * M) / M))) =
          q * (M : ℝ) := by rw [integral_of_hasLaw_binomial hcast_law, hpI_coe]
      have hvar : Var[fun y : Fin M → ℕ ↦ (poissonOccupiedBinCount y : ℝ);
          Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal ((c * M) / M))] =
          q * (1 - q) * (M : ℝ) := by
        rw [TauCeti.Probability.variance_of_hasLaw_binomial hcast_law, hpI_coe]
      have hcheb := meas_ge_le_variance_div_sq hmem (mul_pos hγ hMpos)
      have hsub : {y : Fin M → ℕ | poissonOccupiedBinCount y ≤ K M}ᶜ ⊆
          {y : Fin M → ℕ | γ * (M : ℝ) ≤
            |(poissonOccupiedBinCount y : ℝ) -
              ∫ z, (poissonOccupiedBinCount z : ℝ)
                ∂Measure.pi fun _ : Fin M ↦ poissonMeasure (Real.toNNReal ((c * M) / M))|} := by
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
        simp only [Set.mem_ofPred_eq, hmean]
        have hyR : (K M : ℝ) < (poissonOccupiedBinCount y : ℝ) := Nat.cast_lt.mpr hy
        exact (le_abs_self _).trans' (by linarith)
      have hcompl_le : 1 - poissonBallsBinsLeProb (c * M) M (K M) ≤
          (q * (1 - q) * (M : ℝ)) / (γ * (M : ℝ)) ^ 2 := by
        rw [poissonBallsBinsLeProb_def, ← probReal_compl_eq_one_sub MeasurableSet.of_discrete,
          measureReal_def]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((measure_mono hsub).trans hcheb)).trans ?_
        rw [hvar, ENNReal.toReal_ofReal (by positivity)]
      have hsimp : (q * (1 - q) * (M : ℝ)) / (γ * (M : ℝ)) ^ 2 =
          q * (1 - q) / (γ ^ 2 * (M : ℝ)) := by field_simp [hMpos.ne']
      linarith
    have hlog0 : Tendsto (fun M : ℕ ↦ Real.log (poissonBallsBinsLeProb (c * M) M (K M)))
        atTop (𝓝 0) := by simpa [Real.log_one] using hp_lim.log one_ne_zero
    have hinv0 : Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).neg
    simpa using hinv0.mul hlog0

end PoissonRate

/-! ### 4. Multinomial comparison and low-occupancy separation -/

section Comparison

private lemma factorial_le_exp_one_mul_pow_div_exp {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
      rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hpow_ratio : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
        have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < k + 1))
          rw [Real.log_div hk_pos.ne' (by positivity)] at h
          have hdiff : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
          rw [Real.log_div (by positivity) hk_pos.ne']; linarith
        have hmul : 1 ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
          rwa [mul_one_div_cancel (by positivity)] at this
        calc
          Real.exp 1 ≤ Real.exp (((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ))) :=
            Real.exp_le_exp.mpr hmul
          _ = (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
            rw [← Nat.cast_one, ← Nat.cast_add, exp_natCast_mul,
              Real.exp_log (div_pos (by positivity) hk_pos)]
      have hpow_le : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
          (k : ℝ) * ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) * (Real.exp 1) ^ (k + 1)) := by
        rw [div_pow, pow_succ (Real.exp 1)]
        have h1 : (k : ℝ) * ((k : ℝ) ^ k / (Real.exp 1) ^ k) =
            (k : ℝ) ^ (k + 1) * Real.exp 1 / ((Real.exp 1) ^ k * Real.exp 1) := by
          rw [pow_succ' (k : ℝ)]; field_simp [(Real.exp_pos 1).ne']
        rw [h1]
        have hnum : (k : ℝ) ^ (k + 1) * Real.exp 1 ≤ ((k : ℝ) + 1) ^ (k + 1) := by
          rw [div_pow] at hpow_ratio
          linarith [(le_div_iff₀ (pow_pos hk_pos (k + 1))).mp hpow_ratio]
        calc
          (k : ℝ) ^ (k + 1) * Real.exp 1 / ((Real.exp 1) ^ k * Real.exp 1)
            ≤ ((k : ℝ) + 1) ^ (k + 1) / ((Real.exp 1) ^ k * Real.exp 1) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (k : ℝ) * ((k : ℝ) + 1) ^ (k + 1) /
                ((k : ℝ) * ((Real.exp 1) ^ k * Real.exp 1)) := by field_simp [hk_pos.ne']
      calc
        ((k : ℝ) + 1) * (k.factorial : ℝ)
          ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
            mul_le_mul_of_nonneg_left (ih hk) (by positivity)
        _ = ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by ring
        _ ≤ ((k : ℝ) + 1) * Real.exp 1 *
              ((k : ℝ) * ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) * (Real.exp 1) ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
            rw [div_pow]; field_simp [hk_pos.ne', (Real.exp_pos 1).ne']

private noncomputable def uniformSimplex {M : ℕ} (hM : 1 ≤ M) : StdSimplex ℝ≥0 (Fin M) :=
  { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (M : ℝ≥0)⁻¹
    nonneg := fun _ ↦ bot_le
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) }

private lemma multinomial_occupiedBin_eq_ballsBinsLeProb {n M K : ℕ} (hM : 1 ≤ M) :
    (TauCeti.Probability.multinomialMeasure n (uniformSimplex hM)).real
        {y | poissonOccupiedBinCount y ≤ K} =
      ballsBinsLeProb n M K := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let μ : Measure (Fin n → Fin M) := uniformOn Set.univ
  have hpi : μ = Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin M)) :=
    uniformOn_univ_fin_fun_eq_pi n M
  have hcat_eq : TauCeti.Probability.categoricalMeasure (uniformSimplex hM) =
      uniformOn (Set.univ : Set (Fin M)) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [TauCeti.Probability.categoricalMeasure_singleton, ← Finset.coe_univ,
      Finset.uniformOn_coe_finset_apply_singleton]
    have hM0 : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [uniformSimplex, Fintype.card_fin, ENNReal.coe_inv hM0]
  let X : Fin n → (Fin n → Fin M) → Fin M := fun j f ↦ f j
  have hindep : iIndepFun X μ := by rw [hpi]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ j : Fin n,
      HasLaw (X j) (TauCeti.Probability.categoricalMeasure (uniformSimplex hM)) μ := fun j ↦ by
    rw [hcat_eq, hpi]
    exact (measurePreserving_eval (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin M))) j).hasLaw
  have hmult := hindep.hasLaw_card_filter_multinomialMeasure hX Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hmult
  rw [← hmult.measureReal_eq (p := fun y : Fin M → ℕ ↦ poissonOccupiedBinCount y ≤ K)
    (.of_discrete), ballsBinsLeProb_def, ← measureReal_def]
  congr 1; ext f
  simp only [Set.mem_ofPred_eq, poissonOccupiedBinCount_def, occupiedBinCount_def]
  have hfset : (Finset.univ.filter fun b : Fin M ↦
      0 < (Finset.univ.filter fun j : Fin n ↦ X j f = b).card) = Finset.univ.image f := by
    ext b; simp [X, Finset.card_pos, Finset.Nonempty]
  rw [hfset]

private lemma poisson_mul_ballsBinsLeProb_le {c : ℝ} {M K : ℕ} (hc : 0 < c) (hM : 1 ≤ M) :
    (poissonMeasure (Real.toNNReal (c * M))).real {⌊c * (M : ℝ)⌋₊} *
        ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M K ≤
      poissonBallsBinsLeProb (c * M) M K := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let r_bin : ℝ≥0 := Real.toNNReal ((c * M) / M)
  let r_tot : ℝ≥0 := Real.toNNReal (c * M)
  have hr_bin_coe : (r_bin : ℝ) = (c * M) / M := Real.coe_toNNReal _ (by positivity)
  have hr_tot_coe : (r_tot : ℝ) = c * M := Real.coe_toNNReal _ (by positivity)
  have hr_tot_eq : ∑ _ : Fin M, r_bin = r_tot := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hr_bin_coe, hr_tot_coe, mul_div_cancel₀ _ hMpos.ne']
  have hr_bin_pos : 0 < r_bin := NNReal.coe_pos.mp (by rw [hr_bin_coe]; positivity)
  have hu_weights : ∀ i : Fin M, (uniformSimplex hM).weights i = r_bin / ∑ _ : Fin M, r_bin :=
    fun _ ↦ by
      apply NNReal.coe_injective
      simp only [uniformSimplex, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast,
        NNReal.coe_div, NNReal.coe_mul]
      field_simp [hMpos.ne', (NNReal.coe_pos.mpr hr_bin_pos).ne']
  let P := Measure.pi fun _ : Fin M ↦ poissonMeasure r_bin
  set n := ⌊c * (M : ℝ)⌋₊
  have hcond := TauCeti.Probability.cond_pi_poissonMeasure (r := fun _ : Fin M ↦ r_bin)
    (uniformSimplex hM) hu_weights n
  have hsum_law : P {k | ∑ i : Fin M, k i = n} = poissonMeasure r_tot {n} := by
    have hmap := TauCeti.Probability.map_sum_pi_poissonMeasure (fun _ : Fin M ↦ r_bin)
    rw [hr_tot_eq] at hmap
    rw [← hmap, Measure.map_apply Measurable.of_discrete (measurableSet_singleton n)]; rfl
  have htot_pos : 0 < r_tot := NNReal.coe_pos.mp (by rw [hr_tot_coe]; positivity)
  have hpn_ne0 : P {k | ∑ i : Fin M, k i = n} ≠ 0 := by
    rw [hsum_law]
    exact (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff r_tot n).mpr
      (Or.inl htot_pos.ne')
  let E : Set (Fin M → ℕ) := {y | poissonOccupiedBinCount y ≤ K}
  let A : Set (Fin M → ℕ) := {y | ∑ i : Fin M, y i = n}
  have hcond_apply : (cond P A) E = (P A)⁻¹ * P (A ∩ E) :=
    cond_apply (μ := P) MeasurableSet.of_discrete E
  have hprod_eq : P A * (cond P A) E = P (A ∩ E) := by
    rw [hcond_apply, ← mul_assoc, ENNReal.mul_inv_cancel hpn_ne0 (measure_ne_top _ _), one_mul]
  have hle_meas : P A * (cond P A) E ≤ P E :=
    hprod_eq.trans_le (measure_mono Set.inter_subset_right)
  have hle_real := ENNReal.toReal_mono (measure_ne_top P E) hle_meas
  rw [ENNReal.toReal_mul, hsum_law, hcond, ← measureReal_def, ← measureReal_def,
    ← measureReal_def] at hle_real
  rwa [multinomial_occupiedBin_eq_ballsBinsLeProb hM] at hle_real

/-- Universal comparison: for all `0 < c` and `δ ∈ Set.Ioo 0 1`, the Poissonian rate function
never exceeds the multinomial rate function (`poissonBallsBinsRate c δ ≤ ballsBinsRate c δ`). -/
theorem poissonBallsBinsRate_le_ballsBinsRate {c δ : ℝ} (hc : 0 < c)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    poissonBallsBinsRate c δ ≤ ballsBinsRate c δ := by
  have hK_lim : Tendsto (fun M : ℕ ↦ ((⌊δ * (M : ℝ)⌋₊ : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 δ) := by
    have h_inv : Tendsto (fun M : ℕ ↦ δ - 1 / (M : ℝ)) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x := δ)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      rw [le_div_iff₀ hMpos]
      calc
        (δ - 1 / (M : ℝ)) * (M : ℝ) = δ * (M : ℝ) - 1 := by field_simp [hMpos.ne']
        _ ≤ (⌊δ * (M : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (δ * (M : ℝ))]
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hδ.1.le hMpos.le))
  have hpoi_lim := tendsto_neg_div_log_poissonBallsBinsLeProb hc hδ hK_lim
  have hmult_lim := tendsto_neg_div_log_ballsBinsLeProb_floor hc hδ
  have herr_lim : Tendsto (fun M : ℕ ↦ Real.log (Real.exp 2 * c * (M : ℝ)) / (M : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hconst : Tendsto (fun M : ℕ ↦ Real.log (Real.exp 2 * c) / (M : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log (Real.exp 2 * c))).div_atTop tendsto_natCast_atTop_atTop
    have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    have hsum : Tendsto (fun M : ℕ ↦ Real.log (Real.exp 2 * c) / (M : ℝ) +
        Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by simpa using hconst.add hlogM
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    exact (by rw [Real.log_mul (by positivity) hMpos.ne', add_div])
  have hsum_lim : Tendsto
      (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊) +
        Real.log (Real.exp 2 * c * (M : ℝ)) / (M : ℝ))
      atTop (𝓝 (ballsBinsRate c δ)) := by simpa using hmult_lim.add herr_lim
  refine le_of_tendsto_of_tendsto hpoi_lim hsum_lim ?_
  have hev_N : ∀ᶠ M : ℕ in atTop, 1 ≤ ⌊c * (M : ℝ)⌋₊ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (((1 : ℕ) : ℝ) / c))] with M hM
    have hceil : ((1 : ℕ) : ℝ) / c ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    exact Nat.le_floor (by linarith [(div_le_iff₀ hc).mp hceil, mul_comm (M : ℝ) c])
  have hev_K : ∀ᶠ M : ℕ in atTop, 1 ≤ ⌊δ * (M : ℝ)⌋₊ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (((1 : ℕ) : ℝ) / δ))] with M hM
    have hceil : ((1 : ℕ) : ℝ) / δ ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    exact Nat.le_floor (by linarith [(div_le_iff₀ hδ.1).mp hceil, mul_comm (M : ℝ) δ])
  filter_upwards [hev_N, hev_K, eventually_ge_atTop (1 : ℕ)] with M hN1 hK1 hM1
  set N_M : ℕ := ⌊c * (M : ℝ)⌋₊
  set K_M : ℕ := ⌊δ * (M : ℝ)⌋₊
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hNpos : (0 : ℝ) < N_M := Nat.cast_pos.mpr hN1
  have hNM_le : (N_M : ℝ) ≤ c * (M : ℝ) := Nat.floor_le (mul_nonneg hc.le hMpos.le)
  have hNM_gt : c * (M : ℝ) - 1 ≤ (N_M : ℝ) := by linarith [Nat.lt_floor_add_one (c * (M : ℝ))]
  have hpoi_atom : 1 / (Real.exp 2 * c * (M : ℝ)) ≤
      (poissonMeasure (Real.toNNReal (c * M))).real {N_M} := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (by positivity)]
    have hfac := factorial_le_exp_one_mul_pow_div_exp hN1
    have hpow_ge : (N_M : ℝ) ^ N_M ≤ (c * (M : ℝ)) ^ N_M :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNM_le N_M
    have hexp_ge : Real.exp (-(N_M : ℝ) - 1) ≤ Real.exp (-(c * (M : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      1 / (Real.exp 2 * c * (M : ℝ))
        ≤ 1 / (Real.exp 2 * (N_M : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.exp_pos 2])
      _ = Real.exp (-(N_M : ℝ) - 1) * (N_M : ℝ) ^ N_M /
            (Real.exp 1 * (N_M : ℝ) * ((N_M : ℝ) / Real.exp 1) ^ N_M) := by
          have hexp_split : Real.exp (-(N_M : ℝ) - 1) = ((Real.exp 1) ^ N_M * Real.exp 1)⁻¹ := by
            rw [← exp_natCast_mul, mul_one, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [div_pow, hexp_split, h2]
          field_simp [hNpos.ne', (Real.exp_pos 1).ne']
      _ ≤ Real.exp (-(c * (M : ℝ))) * (c * (M : ℝ)) ^ N_M /
            (Real.exp 1 * (N_M : ℝ) * ((N_M : ℝ) / Real.exp 1) ^ N_M) :=
          div_le_div_of_nonneg_right (mul_le_mul hexp_ge hpow_ge (by positivity) (by positivity))
            (by positivity)
      _ ≤ Real.exp (-(c * (M : ℝ))) * (c * (M : ℝ)) ^ N_M / (N_M.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hp_mult_pos : 0 < ballsBinsLeProb N_M M K_M := by
    rw [ballsBinsLeProb_eq_card_div hM1]
    refine div_pos ?_ (pow_pos hMpos N_M)
    have hmem : (fun _ : Fin N_M ↦ (⟨0, hM1⟩ : Fin M)) ∈
        Finset.univ.filter (fun f : Fin N_M → Fin M ↦ occupiedBinCount f ≤ K_M) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [occupiedBinCount_def]
      have hsub : Finset.univ.image (fun _ : Fin N_M ↦ (⟨0, hM1⟩ : Fin M)) ⊆ {⟨0, hM1⟩} := by
        intro b hb; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb; exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp [hK1])
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  have hbridge := (mul_le_mul_of_nonneg_right hpoi_atom hp_mult_pos.le).trans
    (poisson_mul_ballsBinsLeProb_le hc hM1)
  have hlog := Real.log_le_log (by positivity) hbridge
  rw [Real.log_mul (by positivity) hp_mult_pos.ne',
    Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at hlog
  have hmul := mul_le_mul_of_nonpos_left hlog (by linarith [div_pos one_pos hMpos] :
    -(1 / (M : ℝ)) ≤ 0)
  have hrhs : -(1 / (M : ℝ)) * (-Real.log (Real.exp 2 * c * (M : ℝ)) +
      Real.log (ballsBinsLeProb N_M M K_M)) =
      -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb N_M M K_M) +
        Real.log (Real.exp 2 * c * (M : ℝ)) / M := by field_simp [hMpos.ne']; ring
  exact hmul.trans_eq hrhs

/-- In the low-occupancy limit `δ → 0⁺`, `poissonBallsBinsRate c δ` converges to the finite
limit `c` (for every `0 < c`), in sharp contrast with `ballsBinsRate c δ → +∞`. -/
theorem tendsto_poissonBallsBinsRate_low_occ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ poissonBallsBinsRate c δ) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  set q : ℝ := 1 - Real.exp (-c)
  have hq0 : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hq1 : q < 1 := by linarith [Real.exp_pos (-c)]
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hkl_lim : Tendsto (fun δ : ℝ ↦ InformationTheory.binaryKLDiv δ q) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have h := InformationTheory.tendsto_binaryKLDiv hid (tendsto_const_nhds (x := q)) ⟨hq0, hq1⟩
    have hval : InformationTheory.binaryKLDiv 0 q = c := by
      rw [InformationTheory.binaryKLDiv_zero_left, show 1 - q = Real.exp (-c) by dsimp [q]; ring,
        Real.log_exp, neg_neg]
    rwa [hval] at h
  refine hkl_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq0)] with δ hδq
  exact (poissonBallsBinsRate_of_le hδq.le).symm

/-- Low-occupancy separation: for every `0 < c`, there exists `δ ∈ Set.Ioo 0 1` at which the
Poissonized rate function strictly underestimates the multinomial rate function
(`poissonBallsBinsRate c δ < ballsBinsRate c δ`). -/
theorem exists_poissonBallsBinsRate_lt_ballsBinsRate {c : ℝ} (hc : 0 < c) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, poissonBallsBinsRate c δ < ballsBinsRate c δ := by
  have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), poissonBallsBinsRate c δ < c + 1 :=
    (tendsto_poissonBallsBinsRate_low_occ hc).eventually (Iio_mem_nhds (by linarith))
  have hev2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), c + 1 < ballsBinsRate c δ :=
    (tendsto_ballsBinsRate_atTop_low_occ hc).eventually (eventually_gt_atTop (c + 1))
  have hev3 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
  obtain ⟨δ, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  exact ⟨δ, h3, h1.trans h2⟩

end Comparison

end ProbabilityTheory
