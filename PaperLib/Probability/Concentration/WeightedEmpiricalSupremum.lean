/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.NestedIndicators
import PaperLib.Probability.FunctionalLimit.MaximalInequality
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weighted Empirical CDF Supremum Concentration and Maximal Inequalities

Reusable, distribution-free concentration and maximal inequalities for suprema of weighted centered
empirical indicator processes over `ℝ`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted empirical supremum `PaperLib.ProbabilityTheory.weightedEmpiricalSup`**:
   `⨆ u : ℝ, |∑ i : κ, w i * ((if X i ω ≤ u then 1 else 0) - cdf (P.map (X i)) u)|`,
   together with the unweighted prefix version `PaperLib.ProbabilityTheory.empiricalSumSup`.
2. **Right-continuity reduction & measurability**:
   `weightedEmpiricalSup_eq_iSup_rat` reduces the uncountable supremum over `ℝ` to `ℚ`,
   yielding Borel measurability `measurable_weightedEmpiricalSup`.
3. **Second-moment, first-moment, and McDiarmid exponential tail bounds**:
   Combining `integral_sq_iSup_nestedIndicator_le` (via the strictly monotone map
   `u ↦ ENNReal.ofReal (Real.exp u)`) with `HasBoundedDifferences` yields
   `∫ Z ^ 2 ≤ 16 * ∑ w_i ^ 2`, `∫ Z ≤ 4 * √(∑ w_i ^ 2)`, and
   `P.real {4 * √(∑ w_i ^ 2) + ε ≤ Z} ≤ exp (-2 * ε ^ 2 / ∑ w_i ^ 2)` for all `0 ≤ ε`.
4. **Ottaviani maximal inequality and dyadic peeling**:
   Applying `measureReal_exists_le_norm_sum_ge_two_mul_le` on finite rational exhaustions gives
   the Ottaviani maximal bound `measureReal_exists_le_weightedEmpiricalSup_ge_ottaviani` and the
   all-horizon dyadic peeling tail bound `measureReal_exists_ge_div_weightedEmpiricalSup_le`.

## Main definitions

* `PaperLib.ProbabilityTheory.weightedEmpiricalSup`
* `PaperLib.ProbabilityTheory.empiricalSumSup`

## Main results

* `PaperLib.ProbabilityTheory.weightedEmpiricalSup_nonneg`,
  `PaperLib.ProbabilityTheory.weightedEmpiricalSup_le_sum_abs`,
  `PaperLib.ProbabilityTheory.weightedEmpiricalSup_zero_weights`
* `PaperLib.ProbabilityTheory.weightedEmpiricalSup_eq_iSup_rat`,
  `PaperLib.ProbabilityTheory.measurable_weightedEmpiricalSup`
* `PaperLib.ProbabilityTheory.integral_sq_weightedEmpiricalSup_le`,
  `PaperLib.ProbabilityTheory.integral_weightedEmpiricalSup_le`
* `PaperLib.ProbabilityTheory.measureReal_weightedEmpiricalSup_ge_le`
* `PaperLib.ProbabilityTheory.empiricalSumSup_zero`,
  `PaperLib.ProbabilityTheory.empiricalSumSup_nonneg`,
  `PaperLib.ProbabilityTheory.empiricalSumSup_le`,
  `PaperLib.ProbabilityTheory.empiricalSumSup_eq_iSup_rat`,
  `PaperLib.ProbabilityTheory.measurable_empiricalSumSup`
* `PaperLib.ProbabilityTheory.measureReal_exists_le_weightedEmpiricalSup_ge_ottaviani`,
  `PaperLib.ProbabilityTheory.measureReal_exists_ge_div_weightedEmpiricalSup_le`

## References

* A. W. van der Vaart and J. A. Wellner (1996), *Weak Convergence and Empirical Processes*,
  Springer Series in Statistics, Springer, New York, doi:10.1007/978-1-4757-2545-2.
* G. R. Shorack and J. A. Wellner (2009), *Empirical Processes with Applications to Statistics*,
  Classics in Applied Mathematics **59**, Society for Industrial and Applied Mathematics,
  Philadelphia, PA, doi:10.1137/1.9780898719017.
* Andreas Anastasiou, Piotr Fryzlewicz, *Non-parametric multiple change-point detection*,
  arXiv:2504.21379 (2025) (source licensed under CC BY 4.0).

## Tags

empirical process, Dvoretzky-Kiefer-Wolfowitz, McDiarmid inequality, Ottaviani inequality,
dyadic peeling
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section WeightedEmpiricalSupDefs

variable {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]

/-- Weighted centered empirical CDF supremum over `u ∈ ℝ` for random variables `X : κ → Ω → ℝ`
and deterministic weights `w : κ → ℝ`. -/
@[expose]
def weightedEmpiricalSup (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) : ℝ :=
  ⨆ u : ℝ, |∑ i : κ, w i * ((if X i ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X i)) u)|

/-- Definitional unfolding of `weightedEmpiricalSup`. -/
theorem weightedEmpiricalSup_def (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) :
    weightedEmpiricalSup P X w ω =
      ⨆ u : ℝ,
        |∑ i : κ, w i * ((if X i ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X i)) u)| :=
  rfl

private def coordEmpiricalSum (μ : κ → Measure ℝ) (w : κ → ℝ) (x : κ → ℝ) (u : ℝ) : ℝ :=
  ∑ i : κ, w i * ((if x i ≤ u then (1 : ℝ) else 0) - cdf (μ i) u)

private def coordEmpiricalSup (μ : κ → Measure ℝ) (w : κ → ℝ) (x : κ → ℝ) : ℝ :=
  ⨆ u : ℝ, |coordEmpiricalSum μ w x u|

private lemma abs_indicator_sub_cdf_le_one (μ : Measure ℝ) (x u : ℝ) :
    |(if x ≤ u then (1 : ℝ) else 0) - cdf μ u| ≤ 1 := by
  have h0 : 0 ≤ cdf μ u := cdf_nonneg _ u
  have hle : cdf μ u ≤ 1 := cdf_le_one _ u
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma abs_coordEmpiricalSum_le (μ : κ → Measure ℝ) (w : κ → ℝ) (x : κ → ℝ) (u : ℝ) :
    |coordEmpiricalSum μ w x u| ≤ ∑ i : κ, |w i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_sub_cdf_le_one (μ i) (x i) u)

private lemma bddAbove_range_abs_coordEmpiricalSum (μ : κ → Measure ℝ) (w : κ → ℝ) (x : κ → ℝ) :
    BddAbove (Set.range fun u : ℝ ↦ |coordEmpiricalSum μ w x u|) := by
  refine ⟨∑ i : κ, |w i|, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact abs_coordEmpiricalSum_le μ w x u

private lemma continuousWithinAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ℝ} {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousWithinAt (f i) S a) :
    ContinuousWithinAt (fun u ↦ ∑ i ∈ s, f i u) S a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert i s hi ih =>
    have heq : (fun u ↦ ∑ j ∈ insert i s, f j u) = fun u ↦ f i u + ∑ j ∈ s, f j u := by
      ext u; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousWithinAt_indicator_Iic (a t : ℝ) :
    ContinuousWithinAt (fun u : ℝ ↦ if a ≤ u then (1 : ℝ) else 0) (Set.Ici t) t := by
  by_cases hat : a ≤ t
  · have hev : ∀ᶠ u in 𝓝[≥] t, (if a ≤ u then (1 : ℝ) else 0) = (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [hat.trans hu, ↓reduceIte]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp only [hat, ↓reduceIte])
  · have hlt : t < a := lt_of_not_ge hat
    have hev : ∀ᶠ u in 𝓝[≥] t, (if a ≤ u then (1 : ℝ) else 0) = (0 : ℝ) := by
      have hIio : Set.Iio a ∈ 𝓝[≥] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
      filter_upwards [hIio] with u hu
      simp only [not_le.mpr hu, ↓reduceIte]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp only [hat, ↓reduceIte])

private lemma continuousWithinAt_coordEmpiricalSum (μ : κ → Measure ℝ) (w : κ → ℝ) (x : κ → ℝ)
    (t : ℝ) : ContinuousWithinAt (coordEmpiricalSum μ w x) (Set.Ici t) t := by
  unfold coordEmpiricalSum
  refine continuousWithinAt_sum_finset Finset.univ fun i _ ↦ ?_
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  exact (continuousWithinAt_indicator_Iic (x i) t).sub ((cdf (μ i)).right_continuous t)

private lemma coordEmpiricalSup_eq_iSup_rat (μ : κ → Measure ℝ) (w : κ → ℝ) (x : κ → ℝ) :
    coordEmpiricalSup μ w x = ⨆ q : ℚ, |coordEmpiricalSum μ w x q| := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ |coordEmpiricalSum μ w x q|) := by
    refine ⟨∑ i : κ, |w i|, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact abs_coordEmpiricalSum_le μ w x q
  have hbddR := bddAbove_range_abs_coordEmpiricalSum μ w x
  apply le_antisymm
  · refine ciSup_le fun t ↦ ?_
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Filter.Tendsto (fun k ↦ (q k : ℝ)) Filter.atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Filter.Eventually.of_forall fun k ↦ (hq1 k).le)
    have hcont : ContinuousWithinAt (fun u : ℝ ↦ |coordEmpiricalSum μ w x u|) (Set.Ici t) t :=
      (continuousWithinAt_coordEmpiricalSum μ w x t).abs
    exact le_of_tendsto (hcont.tendsto.comp hq_lim)
      (Filter.Eventually.of_forall fun k ↦ le_ciSup hbddQ (q k))
  · refine ciSup_le fun q ↦ ?_
    exact le_ciSup hbddR (q : ℝ)

private lemma measurable_coordEmpiricalSup (μ : κ → Measure ℝ) (w : κ → ℝ) :
    Measurable (coordEmpiricalSup μ w) := by
  have hfun : coordEmpiricalSup μ w = fun x ↦ ⨆ q : ℚ, |coordEmpiricalSum μ w x q| := by
    ext x; exact coordEmpiricalSup_eq_iSup_rat μ w x
  rw [hfun]
  refine Measurable.iSup fun q : ℚ ↦ ?_
  refine continuous_abs.measurable.comp ?_
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine measurable_const.mul ?_
  refine Measurable.sub ?_ measurable_const
  have hind : (fun x : κ → ℝ ↦ if x i ≤ (q : ℝ) then (1 : ℝ) else 0) =
      (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) ∘ (fun x : κ → ℝ ↦ x i) := by
    ext x; by_cases h : x i ≤ (q : ℝ) <;> simp [h]
  rw [hind]
  exact (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

private lemma hasBoundedDifferences_coordEmpiricalSup (μ : κ → Measure ℝ) (w : κ → ℝ) :
    HasBoundedDifferences (coordEmpiricalSup μ w) (fun i ↦ |w i|) := by
  rw [hasBoundedDifferences_iff]
  intro i₀ x x' hagree
  have hpt (y y' : κ → ℝ) (hy : ∀ j, j ≠ i₀ → y j = y' j) (u : ℝ) :
      |coordEmpiricalSum μ w y u| ≤ |coordEmpiricalSum μ w y' u| + |w i₀| := by
    have hdiff : coordEmpiricalSum μ w y u - coordEmpiricalSum μ w y' u =
        w i₀ * ((if y i₀ ≤ u then (1 : ℝ) else 0) - (if y' i₀ ≤ u then (1 : ℝ) else 0)) := by
      unfold coordEmpiricalSum
      rw [← Finset.sum_sub_distrib]
      trans ∑ i : κ, w i *
          ((if y i ≤ u then (1 : ℝ) else 0) - (if y' i ≤ u then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      · exact Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) fun j _ hj ↦ by
          rw [hy j hj, sub_self, mul_zero]
    have hbound : |coordEmpiricalSum μ w y u - coordEmpiricalSum μ w y' u| ≤ |w i₀| := by
      rw [hdiff, abs_mul]
      have h1 : |(if y i₀ ≤ u then (1 : ℝ) else 0) - (if y' i₀ ≤ u then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    linarith [abs_sub_abs_le_abs_sub (coordEmpiricalSum μ w y u) (coordEmpiricalSum μ w y' u)]
  have h1 : coordEmpiricalSup μ w x ≤ coordEmpiricalSup μ w x' + |w i₀| :=
    ciSup_le fun u ↦ by
      have hle : |coordEmpiricalSum μ w x' u| ≤ coordEmpiricalSup μ w x' :=
        le_ciSup (bddAbove_range_abs_coordEmpiricalSum μ w x') u
      linarith [hpt x x' hagree u, hle]
  have h2 : coordEmpiricalSup μ w x' ≤ coordEmpiricalSup μ w x + |w i₀| :=
    ciSup_le fun u ↦ by
      have hle : |coordEmpiricalSum μ w x u| ≤ coordEmpiricalSup μ w x :=
        le_ciSup (bddAbove_range_abs_coordEmpiricalSum μ w x) u
      linarith [hpt x' x (fun j hj ↦ (hagree j hj).symm) u, hle]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise nonnegativity of `weightedEmpiricalSup`. -/
theorem weightedEmpiricalSup_nonneg (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) :
    0 ≤ weightedEmpiricalSup P X w ω :=
  le_ciSup_of_le
    (bddAbove_range_abs_coordEmpiricalSum (fun i ↦ P.map (X i)) w (fun i ↦ X i ω)) 0
    (abs_nonneg _)

/-- Uniform deterministic upper bound `weightedEmpiricalSup P X w ω ≤ ∑ i, |w i|`. -/
theorem weightedEmpiricalSup_le_sum_abs (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) :
    weightedEmpiricalSup P X w ω ≤ ∑ i : κ, |w i| :=
  ciSup_le fun u ↦ abs_coordEmpiricalSum_le (fun i ↦ P.map (X i)) w (fun i ↦ X i ω) u

/-- Vanishing of `weightedEmpiricalSup` when all weights are zero. -/
@[simp]
theorem weightedEmpiricalSup_zero_weights (P : Measure Ω) (X : κ → Ω → ℝ) (ω : Ω) :
    weightedEmpiricalSup P X 0 ω = 0 := by
  have hle : weightedEmpiricalSup P X 0 ω ≤ 0 := by
    simpa using weightedEmpiricalSup_le_sum_abs P X 0 ω
  exact le_antisymm hle (weightedEmpiricalSup_nonneg P X 0 ω)

/-- Countable rational supremum reduction for `weightedEmpiricalSup`. -/
theorem weightedEmpiricalSup_eq_iSup_rat (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) :
    weightedEmpiricalSup P X w ω =
      ⨆ q : ℚ,
        |∑ i : κ, w i * ((if X i ω ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X i)) q)| :=
  coordEmpiricalSup_eq_iSup_rat (fun i ↦ P.map (X i)) w (fun i ↦ X i ω)

/-- Borel measurability of `weightedEmpiricalSup P X w` whenever every coordinate `X i` is
measurable. -/
@[fun_prop]
theorem measurable_weightedEmpiricalSup {P : Measure Ω} {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (w : κ → ℝ) :
    Measurable (weightedEmpiricalSup P X w) :=
  (measurable_coordEmpiricalSup (fun i ↦ P.map (X i)) w).comp (measurable_pi_iff.mpr hX)

end WeightedEmpiricalSupDefs

section WeightedEmpiricalSupTail

variable {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]

private lemma phiExp_measurable : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp u)) :=
  ENNReal.measurable_ofReal.comp Real.measurable_exp

private lemma phiExp_le_iff (a b : ℝ) :
    ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp b) ↔ a ≤ b := by
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos b).le, Real.exp_le_exp]

private lemma iSup_nestedIndicatorSum_exp_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (w : κ → ℝ) (ω : Ω) :
    let m : ℕ := Fintype.card κ
    let e : Fin m ≃ κ := (Fintype.equivFin κ).symm
    let V : Fin m → Ω → ℝ≥0∞ := fun i ω' ↦ ENNReal.ofReal (Real.exp (X (e i) ω'))
    (⨆ t ∈ Set.Icc (0 : ℝ≥0∞) ⊤, |nestedIndicatorSum P V (fun i ↦ w (e i)) t ω|) =
      weightedEmpiricalSup P X w ω := by
  intro m e V
  let φ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp u)
  let v : Fin m → ℝ := fun i ↦ w (e i)
  have hcdf_eq (i : Fin m) (u : ℝ) : P.real {ω' | V i ω' ≤ φ u} = cdf (P.map (X (e i))) u := by
    have : IsProbabilityMeasure (P.map (X (e i))) :=
      ⟨by rw [Measure.map_apply (hX (e i)) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hset : {ω' | V i ω' ≤ φ u} = X (e i) ⁻¹' Set.Iic u := by
      ext ω'; exact phiExp_le_iff (X (e i) ω') u
    rw [hset, cdf_eq_real, map_measureReal_apply (hX (e i)) measurableSet_Iic]
  have hterm_eq (u : ℝ) :
      nestedIndicatorSum P V v (φ u) ω =
        ∑ i : κ, w i * ((if X i ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X i)) u) := by
    rw [nestedIndicatorSum_def]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [hcdf_eq i u]
    simp only [V, v, φ, phiExp_le_iff]
  have hbdd_Z :=
    bddAbove_range_abs_coordEmpiricalSum (fun i ↦ P.map (X i)) w (fun i ↦ X i ω)
  have hbdd_N : BddAbove (Set.range fun t : ℝ≥0∞ ↦
      ⨆ (_ : t ∈ Set.Icc (0 : ℝ≥0∞) ⊤), |nestedIndicatorSum P V v t ω|) := by
    refine ⟨∑ i : Fin m, 2 * |v i|, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ≥0∞) ⊤
    · dsimp only
      rw [ciSup_pos ht, nestedIndicatorSum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have h1 : P.real {ω' | V i ω' ≤ t} ≤ 1 := by
        calc P.real {ω' | V i ω' ≤ t} ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      have h0 : 0 ≤ P.real {ω' | V i ω' ≤ t} := measureReal_nonneg
      have h2 : |(if V i ω ≤ t then (1 : ℝ) else 0) - P.real {ω' | V i ω' ≤ t}| ≤ 2 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      nlinarith [abs_nonneg (v i)]
    · dsimp only
      rw [ciSup_neg ht, Real.sSup_empty]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
  apply le_antisymm
  · refine ciSup_le fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (0 : ℝ≥0∞) ⊤
    · rw [ciSup_pos ht]
      by_cases ht0 : t = 0
      · subst ht0
        have h0 : nestedIndicatorSum P V v 0 ω = 0 := by
          rw [nestedIndicatorSum_def]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne0 : ¬ V i ω ≤ 0 := not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
          have hemp : {ω' | V i ω' ≤ 0} = ∅ :=
            Set.eq_empty_of_forall_notMem fun ω' ↦
              not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
          have hzero : P.real {ω' | V i ω' ≤ 0} = 0 := by rw [hemp, measureReal_empty]
          simp only [hne0, ↓reduceIte, hzero, sub_zero, mul_zero]
        rw [h0, abs_zero]
        exact weightedEmpiricalSup_nonneg P X w ω
      · by_cases htTop : t = ⊤
        · subst htTop
          have htop : nestedIndicatorSum P V v ⊤ ω = 0 := by
            rw [nestedIndicatorSum_def]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp only [le_top, ↓reduceIte, Set.ofPred_true, probReal_univ, sub_self, mul_zero]
          rw [htop, abs_zero]
          exact weightedEmpiricalSup_nonneg P X w ω
        · have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0 htTop
          have hφ : φ (Real.log t.toReal) = t := by
            dsimp only [φ]
            rw [Real.exp_log ht_pos, ENNReal.ofReal_toReal htTop]
          rw [← hφ, hterm_eq]
          exact le_ciSup hbdd_Z (Real.log t.toReal)
    · rw [ciSup_neg ht, Real.sSup_empty]
      exact weightedEmpiricalSup_nonneg P X w ω
  · refine ciSup_le fun u ↦ ?_
    rw [← hterm_eq]
    exact le_ciSup_of_le hbdd_N (φ u) (by rw [ciSup_pos ⟨zero_le, le_top⟩])

/-- **Second-moment bound for weighted centered empirical suprema.**
For mutually independent `X : κ → Ω → ℝ` under a probability measure `P`,
`∫ ω, (weightedEmpiricalSup P X w ω) ^ 2 ∂P ≤ 16 * ∑ i, w i ^ 2`. -/
theorem integral_sq_weightedEmpiricalSup_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (w : κ → ℝ) :
    ∫ ω, (weightedEmpiricalSup P X w ω) ^ 2 ∂P ≤ 16 * ∑ i : κ, w i ^ 2 := by
  let m : ℕ := Fintype.card κ
  let e : Fin m ≃ κ := (Fintype.equivFin κ).symm
  let φ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp u)
  let V : Fin m → Ω → ℝ≥0∞ := fun i ω ↦ φ (X (e i) ω)
  let v : Fin m → ℝ := fun i ↦ w (e i)
  have hV : ∀ i, Measurable (V i) := fun i ↦ phiExp_measurable.comp (hX (e i))
  have hindV : iIndepFun V P :=
    (hind.precomp e.injective).comp (fun _ ↦ φ) (fun _ ↦ phiExp_measurable)
  have hnest := integral_sq_iSup_nestedIndicator_le hV hindV v ⊤
  have hsum_eq : ∑ i : Fin m, v i ^ 2 * P.real {ω | V i ω ≤ ⊤} = ∑ i : κ, w i ^ 2 := by
    have hprob : ∀ i : Fin m, P.real {ω | V i ω ≤ ⊤} = 1 := fun i ↦ by
      simp only [le_top, Set.ofPred_true, probReal_univ]
    simp_rw [hprob, mul_one]
    exact Fintype.sum_equiv e _ (fun i ↦ w i ^ 2) fun _ ↦ rfl
  have hNsup_eq (ω : Ω) :
      (⨆ t ∈ Set.Icc (0 : ℝ≥0∞) ⊤, |nestedIndicatorSum P V v t ω|) =
        weightedEmpiricalSup P X w ω :=
    iSup_nestedIndicatorSum_exp_eq hX w ω
  simp_rw [hNsup_eq, hsum_eq] at hnest
  exact hnest

/-- **First-moment bound for weighted centered empirical suprema.**
For mutually independent `X : κ → Ω → ℝ` under a probability measure `P`,
`∫ ω, weightedEmpiricalSup P X w ω ∂P ≤ 4 * √(∑ i, w i ^ 2)`. -/
theorem integral_weightedEmpiricalSup_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (w : κ → ℝ) :
    ∫ ω, weightedEmpiricalSup P X w ω ∂P ≤ 4 * √(∑ i : κ, w i ^ 2) := by
  let Z := weightedEmpiricalSup P X w
  have hZ_meas : Measurable Z := measurable_weightedEmpiricalSup hX w
  have hZ_int : Integrable Z P :=
    (integrable_const (∑ i : κ, |w i|)).mono' hZ_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (weightedEmpiricalSup_nonneg P X w ω)]
        exact weightedEmpiricalSup_le_sum_abs P X w ω)
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    (integrable_const ((∑ i : κ, |w i|) ^ 2)).mono'
      (hZ_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (weightedEmpiricalSup_nonneg _ _ _ _)
          (weightedEmpiricalSup_le_sum_abs _ _ _ _) 2)
  set c : ℝ := ∫ ω, Z ω ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun ω ↦ weightedEmpiricalSup_nonneg P X w ω
  have hvar : 0 ≤ ∫ ω, (Z ω - c) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hf1 : Integrable (fun ω ↦ (-2 * c) * Z ω) P := hZ_int.const_mul _
  have hf2 : Integrable (fun _ : Ω ↦ c ^ 2) P := integrable_const _
  have hlin_sum : Integrable (fun ω ↦ (-2 * c) * Z ω + c ^ 2) P := hf1.add hf2
  have hexp_pt (ω : Ω) : (Z ω - c) ^ 2 = Z ω ^ 2 + ((-2 * c) * Z ω + c ^ 2) := by ring
  have hlin : ∫ ω, (Z ω - c) ^ 2 ∂P = (∫ ω, Z ω ^ 2 ∂P) - c ^ 2 := by
    simp_rw [hexp_pt]
    rw [integral_add hZ_sq_int hlin_sum, integral_add hf1 hf2,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, Z ω ^ 2 ∂P) + ((-2 * c) * c + c ^ 2) = (∫ ω, Z ω ^ 2 ∂P) - c ^ 2
    ring
  have hc_sq : c ^ 2 ≤ 16 * ∑ i : κ, w i ^ 2 := by
    linarith [integral_sq_weightedEmpiricalSup_le hX hind w]
  have hsqrt : √(c ^ 2) ≤ √(16 * ∑ i : κ, w i ^ 2) := Real.sqrt_le_sqrt hc_sq
  rw [Real.sqrt_sq hc_nn, Real.sqrt_mul (by positivity),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
  exact hsqrt

/-- **McDiarmid-type exponential tail inequality for weighted centered empirical suprema.**
For mutually independent `X : κ → Ω → ℝ` under a probability measure `P`, deterministic weights
`w : κ → ℝ`, and every `ε ≥ 0`,
`P.real {4 √(∑ w_i^2) + ε ≤ weightedEmpiricalSup P X w} ≤ exp (-2 ε^2 / ∑ w_i^2)`. -/
theorem measureReal_weightedEmpiricalSup_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (w : κ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | 4 * √(∑ i : κ, w i ^ 2) + ε ≤ weightedEmpiricalSup P X w ω} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i : κ, w i ^ 2) := by
  let μ : κ → Measure ℝ := fun i ↦ P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Φ : Ω → (κ → ℝ) := fun ω i ↦ X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX
  have hmap_eq : P.map Φ = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp hind
  let f : (κ → ℝ) → ℝ := coordEmpiricalSup μ w
  have hf_meas : Measurable f := measurable_coordEmpiricalSup μ w
  have hbd : HasBoundedDifferences f (fun i ↦ |w i|) :=
    hasBoundedDifferences_coordEmpiricalSup μ w
  have hint_eq : ∫ y, f y ∂Measure.pi μ = ∫ ω, weightedEmpiricalSup P X w ω ∂P := by
    rw [← hmap_eq, integral_map hΦ_meas.aemeasurable hf_meas.aestronglyMeasurable]
    rfl
  have hint_le : ∫ y, f y ∂Measure.pi μ ≤ 4 * √(∑ i : κ, w i ^ 2) :=
    hint_eq ▸ integral_weightedEmpiricalSup_le hX hind w
  have hsub : {ω | 4 * √(∑ i : κ, w i ^ 2) + ε ≤ weightedEmpiricalSup P X w ω} ⊆
      {ω | (∫ y, f y ∂Measure.pi μ) + ε ≤ f (Φ ω)} := by
    intro ω hω
    change (∫ y, f y ∂Measure.pi μ) + ε ≤ weightedEmpiricalSup P X w ω
    linarith [show 4 * √(∑ i : κ, w i ^ 2) + ε ≤ weightedEmpiricalSup P X w ω from hω]
  have hmeas_set : MeasurableSet {x : κ → ℝ | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} :=
    measurableSet_le measurable_const (hf_meas.sub measurable_const)
  have hset_eq : {ω | (∫ y, f y ∂Measure.pi μ) + ε ≤ f (Φ ω)} =
      Φ ⁻¹' {x : κ → ℝ | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; constructor <;> intro h <;> linarith
  have hprob_eq : P.real {ω | (∫ y, f y ∂Measure.pi μ) + ε ≤ f (Φ ω)} =
      (Measure.pi μ).real {x : κ → ℝ | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
    rw [hset_eq, ← map_measureReal_apply hΦ_meas hmeas_set, hmap_eq]
  have htail := hbd.measureReal_sub_integral_ge_le μ hf_meas hε
  have hsum_sq : ∑ i : κ, |w i| ^ 2 = ∑ i : κ, w i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs (w i)
  rw [hsum_sq] at htail
  exact (measureReal_mono hsub).trans (hprob_eq ▸ htail)

end WeightedEmpiricalSupTail

section OttavianiAndPeeling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Unweighted empirical CDF discrepancy supremum on the first `m` observations `X 0, ..., X (m-1)`:
`⨆ u : ℝ, |∑ i ∈ Finset.range m, ((if X i ω ≤ u then 1 else 0) - cdf (P.map (X i)) u)|`. -/
@[expose]
def empiricalSumSup (P : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  weightedEmpiricalSup P (fun i : Fin m ↦ X i) (fun _ ↦ 1) ω

/-- Definitional unfolding of `empiricalSumSup`. -/
theorem empiricalSumSup_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    empiricalSumSup P X m ω =
      weightedEmpiricalSup P (fun i : Fin m ↦ X i) (fun _ ↦ 1) ω :=
  rfl

/-- Vanishing of `empiricalSumSup` at horizon `0`. -/
@[simp]
theorem empiricalSumSup_zero (P : Measure Ω) (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalSumSup P X 0 ω = 0 := by
  have hle : empiricalSumSup P X 0 ω ≤ 0 := by
    simpa [empiricalSumSup_def] using
      weightedEmpiricalSup_le_sum_abs P (fun i : Fin 0 ↦ X i) (fun _ ↦ 1) ω
  exact le_antisymm hle (weightedEmpiricalSup_nonneg P _ _ ω)

/-- Pointwise nonnegativity of `empiricalSumSup`. -/
theorem empiricalSumSup_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    0 ≤ empiricalSumSup P X m ω :=
  weightedEmpiricalSup_nonneg P (fun i : Fin m ↦ X i) (fun _ ↦ 1) ω

/-- Uniform deterministic upper bound `empiricalSumSup P X m ω ≤ m`. -/
theorem empiricalSumSup_le (P : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    empiricalSumSup P X m ω ≤ m := by
  simpa [empiricalSumSup_def] using
    weightedEmpiricalSup_le_sum_abs P (fun i : Fin m ↦ X i) (fun _ ↦ 1) ω

/-- Countable rational supremum reduction for `empiricalSumSup`. -/
theorem empiricalSumSup_eq_iSup_rat (P : Measure Ω) (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    empiricalSumSup P X m ω =
      ⨆ q : ℚ,
        |∑ j ∈ Finset.range m,
          ((if X j ω ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X j)) q)| := by
  rw [empiricalSumSup_def, weightedEmpiricalSup_eq_iSup_rat]
  refine iSup_congr fun q ↦ ?_
  simp only [one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if X j ω ≤ (q : ℝ) then (1 : ℝ) else 0) -
    cdf (P.map (X j)) q)]

/-- Borel measurability of `empiricalSumSup P X m` whenever `X j` is measurable for all
`j < m`. -/
@[fun_prop]
theorem measurable_empiricalSumSup {P : Measure Ω} {X : ℕ → Ω → ℝ} {m : ℕ}
    (hX : ∀ j < m, Measurable (X j)) :
    Measurable (empiricalSumSup P X m) :=
  measurable_weightedEmpiricalSup (fun i : Fin m ↦ hX i.val i.isLt) (fun _ ↦ 1)

private def ratExhaustion (n : ℕ) : Finset ℚ :=
  insert 0 ((Finset.range (n + 1)).biUnion fun k ↦ (Encodable.decode₂ ℚ k).toFinset)

private lemma ratExhaustion_mono : Monotone ratExhaustion := by
  intro a b hab q hq
  simp only [ratExhaustion, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
    Option.mem_toFinset] at hq ⊢
  rcases hq with rfl | ⟨k, hk, hdec⟩
  · left; rfl
  · right; exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.add_le_add_right hab 1), hdec⟩

private lemma exists_mem_ratExhaustion (q : ℚ) : ∃ n : ℕ, q ∈ ratExhaustion n := by
  refine ⟨Encodable.encode q, ?_⟩
  simp only [ratExhaustion, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
    Option.mem_toFinset]
  right
  exact ⟨Encodable.encode q, Nat.lt_succ_self _, Encodable.decode₂_encode q⟩

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2le

private lemma norm_sum_Ico_ratGrid_le_weightedEmpiricalSup (P : Measure Ω) (X : ℕ → Ω → ℝ)
    {Q : Finset ℚ} {k m : ℕ} (_hk : k ≤ m) (ω : Ω) :
    ‖∑ j ∈ Finset.Ico k m,
        (fun q : Q ↦ (if X j ω ≤ (q.val : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X j)) q.val)‖ ≤
      weightedEmpiricalSup P (fun i : Fin (m - k) ↦ X (k + i.val)) (fun _ ↦ 1) ω := by
  rw [pi_norm_le_iff_of_nonneg (weightedEmpiricalSup_nonneg _ _ _ _)]
  intro q
  have hsum_eq :
      (∑ j ∈ Finset.Ico k m,
        (fun q' : Q ↦ (if X j ω ≤ (q'.val : ℝ) then (1 : ℝ) else 0) -
          cdf (P.map (X j)) q'.val)) q =
        ∑ i : Fin (m - k), (1 : ℝ) *
          ((if X (k + i.val) ω ≤ (q.val : ℝ) then (1 : ℝ) else 0) -
            cdf (P.map (X (k + i.val))) q.val) := by
    rw [Finset.sum_apply, Finset.sum_Ico_eq_sum_range]
    have hfin := Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) *
      ((if X (k + j) ω ≤ (q.val : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X (k + j))) q.val))
      (m - k)
    rw [hfin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [one_mul]
  rw [Real.norm_eq_abs, hsum_eq]
  exact le_ciSup
    (bddAbove_range_abs_coordEmpiricalSum (fun i : Fin (m - k) ↦ P.map (X (k + i.val))) _ _)
    (q.val : ℝ)

/-- **Ottaviani maximal inequality for empirical CDF processes.**
For mutually independent measurable `X : ℕ → Ω → ℝ` under a probability measure `P`, horizon
`1 ≤ m`, and threshold `8 * √(m : ℝ) ≤ t`,
`P.real {ω | ∃ k ≤ m, 2 * t < empiricalSumSup P X k ω} ≤ 2 * Real.exp (-t ^ 2 / (2 * (m : ℝ)))`. -/
theorem measureReal_exists_le_weightedEmpiricalSup_ge_ottaviani {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 8 * √(m : ℝ) ≤ t) :
    P.real {ω | ∃ k ≤ m, 2 * t < empiricalSumSup P X k ω} ≤
      2 * Real.exp (-t ^ 2 / (2 * (m : ℝ))) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : 0 < t := by linarith [Real.sqrt_pos.mpr hm_pos]
  -- Step 1: Discretize the centered empirical process on the finite grid `ratExhaustion n`.
  let Y (n : ℕ) (j : ℕ) (ω : Ω) (q : ratExhaustion n) : ℝ :=
    (if X j ω ≤ (q.val : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X j)) q.val
  have hY_meas (n j : ℕ) : Measurable (Y n j) := by
    refine measurable_pi_iff.mpr fun q ↦ ?_
    have hind_q : (fun ω ↦ if X j ω ≤ (q.val : ℝ) then (1 : ℝ) else 0) =
        (Set.Iic (q.val : ℝ)).indicator (1 : ℝ → ℝ) ∘ X j := by
      ext ω; by_cases h : X j ω ≤ (q.val : ℝ) <;> simp [h]
    refine Measurable.sub ?_ measurable_const
    rw [hind_q]
    exact (measurable_const.indicator measurableSet_Iic).comp (hX j)
  have hindY (n : ℕ) : iIndepFun (Y n) P :=
    hind.comp (fun j x (q : ratExhaustion n) ↦
      (if x ≤ (q.val : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X j)) q.val)
      fun j ↦ measurable_pi_iff.mpr fun q ↦ by
        have hind_q : (fun x : ℝ ↦ if x ≤ (q.val : ℝ) then (1 : ℝ) else 0) =
            (Set.Iic (q.val : ℝ)).indicator (1 : ℝ → ℝ) := by
          ext x; by_cases h : x ≤ (q.val : ℝ) <;> simp [h]
        refine Measurable.sub ?_ measurable_const
        rw [hind_q]
        exact measurable_const.indicator measurableSet_Iic
  -- Step 2: Bound each tail block `Ico k m` probability by `1 / 2` via concentration.
  have htail_Ico (n k : ℕ) (hk : k ≤ m) :
      P.real {ω | t < ‖∑ j ∈ Finset.Ico k m, Y n j ω‖} ≤ 1 / 2 := by
    by_cases hkm : k = m
    · subst hkm
      simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
      have hemp : {_ω : Ω | t < 0} = ∅ := by
        ext _
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact ht_pos.le
      rw [hemp, measureReal_empty]
      norm_num
    · have hklt : k < m := lt_of_le_of_ne hk hkm
      let X' : Fin (m - k) → Ω → ℝ := fun i ↦ X (k + i.val)
      have hX' : ∀ i, Measurable (X' i) := fun i ↦ hX (k + i.val)
      have hind' : iIndepFun X' P := hind.precomp fun a b hab ↦ Fin.ext (by
        have := congrArg (· - k) hab
        simpa [Nat.add_sub_cancel_left] using this)
      have hnorm_le (ω : Ω) :
          ‖∑ j ∈ Finset.Ico k m, Y n j ω‖ ≤ weightedEmpiricalSup P X' (fun _ ↦ 1) ω :=
        norm_sum_Ico_ratGrid_le_weightedEmpiricalSup P X hk ω
      have hmk_le : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k)
      have hsum_sq : ∑ _ : Fin (m - k), (1 : ℝ) ^ 2 = ((m - k : ℕ) : ℝ) := by simp
      have hle_thr : 4 * √(∑ _ : Fin (m - k), (1 : ℝ) ^ 2) + t / 2 ≤ t := by
        rw [hsum_sq]
        have hs : √((m - k : ℕ) : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt hmk_le
        linarith
      have hsub : {ω | t < ‖∑ j ∈ Finset.Ico k m, Y n j ω‖} ⊆
          {ω | 4 * √(∑ _ : Fin (m - k), (1 : ℝ) ^ 2) + t / 2 ≤
            weightedEmpiricalSup P X' (fun _ ↦ 1) ω} := fun ω hω ↦
        hle_thr.trans ((le_of_lt hω).trans (hnorm_le ω))
      have hconc := measureReal_weightedEmpiricalSup_ge_le hX' hind' (fun _ ↦ 1)
        (ε := t / 2) (by linarith)
      rw [hsum_sq] at hconc hsub
      have hexp_le : Real.exp (-2 * (t / 2) ^ 2 / ((m - k : ℕ) : ℝ)) ≤ 1 / 2 := by
        have hmk_pos : 0 < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hklt)
        have harg1 : -2 * (t / 2) ^ 2 / ((m - k : ℕ) : ℝ) ≤ -32 := by
          rw [show -2 * (t / 2) ^ 2 / ((m - k : ℕ) : ℝ) = -(t ^ 2 / (2 * ((m - k : ℕ) : ℝ))) by
            ring]
          have ht2 : 64 * (m : ℝ) ≤ t ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) ht 2
            rwa [mul_pow, Real.sq_sqrt hm_pos.le, show (8 : ℝ) ^ 2 = 64 by norm_num] at this
          have hdiv : 32 ≤ t ^ 2 / (2 * ((m - k : ℕ) : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [hmk_le, ht2]
          linarith
        exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le_half
      exact (measureReal_mono hsub).trans (hconc.trans hexp_le)
  -- Step 3: Apply the Ottaviani maximal inequality on each finite grid `ratExhaustion n`.
  have hott (n : ℕ) :
      P.real {ω | ∃ k ≤ m, 2 * t ≤ ‖∑ j ∈ Finset.range k, Y n j ω‖} ≤
        2 * Real.exp (-t ^ 2 / (2 * (m : ℝ))) := by
    have hbase := measureReal_exists_le_norm_sum_ge_two_mul_le (hindY n)
      (fun k _ ↦ (hY_meas n k).aemeasurable) (htail_Ico n)
    have hnorm_m (ω : Ω) : ‖∑ j ∈ Finset.range m, Y n j ω‖ ≤ empiricalSumSup P X m ω := by
      rw [empiricalSumSup_def]
      have hbase_le := norm_sum_Ico_ratGrid_le_weightedEmpiricalSup P X (Q := ratExhaustion n)
        (Nat.zero_le m) ω
      simpa only [Nat.Ico_zero_eq_range, zero_add, Nat.sub_zero] using hbase_le
    have hsum_sq : ∑ _ : Fin m, (1 : ℝ) ^ 2 = (m : ℝ) := by simp
    have hle_thr : 4 * √(∑ _ : Fin m, (1 : ℝ) ^ 2) + t / 2 ≤ t := by
      rw [hsum_sq]; linarith
    have hsub_end : {ω | t ≤ ‖∑ j ∈ Finset.range m, Y n j ω‖} ⊆
        {ω | 4 * √(∑ _ : Fin m, (1 : ℝ) ^ 2) + t / 2 ≤
          weightedEmpiricalSup P (fun i : Fin m ↦ X i) (fun _ ↦ 1) ω} := fun ω hω ↦
      hle_thr.trans (hω.trans ((hnorm_m ω).trans_eq (empiricalSumSup_def P X m ω)))
    have hconc := measureReal_weightedEmpiricalSup_ge_le (fun i : Fin m ↦ hX i)
      (hind.precomp (Fin.val_injective)) (fun _ ↦ 1) (ε := t / 2) (by linarith)
    rw [hsum_sq] at hconc hsub_end
    have hexp_eq : Real.exp (-2 * (t / 2) ^ 2 / (m : ℝ)) = Real.exp (-t ^ 2 / (2 * (m : ℝ))) := by
      congr 1; ring
    rw [hexp_eq] at hconc
    exact hbase.trans (mul_le_mul_of_nonneg_left ((measureReal_mono hsub_end).trans hconc)
      (by norm_num))
  -- Step 4: Exhaust `ℚ` along `n ↦ ratExhaustion n` and pass to the monotone union limit.
  let E (n : ℕ) : Set Ω := {ω | ∃ k ≤ m, 2 * t ≤ ‖∑ j ∈ Finset.range k, Y n j ω‖}
  have hE_mono : Monotone E := by
    intro a b hab ω ⟨k, hk, hge⟩
    refine ⟨k, hk, hge.trans ?_⟩
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro q
    have hq_mem : q.val ∈ ratExhaustion b := ratExhaustion_mono hab q.property
    have heq : (∑ j ∈ Finset.range k, Y a j ω) q =
        (∑ j ∈ Finset.range k, Y b j ω) ⟨q.val, hq_mem⟩ := by
      simp only [Finset.sum_apply, Y]
    rw [heq]
    exact norm_le_pi_norm (∑ j ∈ Finset.range k, Y b j ω) ⟨q.val, hq_mem⟩
  have hE_eq : {ω | ∃ k ≤ m, 2 * t < empiricalSumSup P X k ω} ⊆ ⋃ n : ℕ, E n := by
    intro ω ⟨k, hk, hlt⟩
    rw [empiricalSumSup_eq_iSup_rat] at hlt
    have hnonempty : (Set.range fun q : ℚ ↦
        |∑ j ∈ Finset.range k, ((if X j ω ≤ (q : ℝ) then (1 : ℝ) else 0) -
          cdf (P.map (X j)) q)|).Nonempty := ⟨_, ⟨0, rfl⟩⟩
    obtain ⟨_, ⟨q, rfl⟩, hq_lt⟩ := exists_lt_of_lt_csSup hnonempty hlt
    obtain ⟨n, hn⟩ := exists_mem_ratExhaustion q
    refine Set.mem_iUnion.mpr ⟨n, k, hk, hq_lt.le.trans ?_⟩
    have heq : |∑ j ∈ Finset.range k,
        ((if X j ω ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf (P.map (X j)) q)| =
        ‖(∑ j ∈ Finset.range k, Y n j ω) ⟨q, hn⟩‖ := by
      rw [Real.norm_eq_abs, Finset.sum_apply]
    dsimp only at heq ⊢
    rw [heq]
    exact norm_le_pi_norm (∑ j ∈ Finset.range k, Y n j ω) ⟨q, hn⟩
  have htend : Filter.Tendsto (fun n ↦ P (E n)) Filter.atTop (𝓝 (P (⋃ n, E n))) :=
    tendsto_measure_iUnion_atTop hE_mono
  have htend_real : Filter.Tendsto (fun n ↦ P.real (E n)) Filter.atTop (𝓝 (P.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend
  have hbound_union : P.real (⋃ n, E n) ≤ 2 * Real.exp (-t ^ 2 / (2 * (m : ℝ))) :=
    le_of_tendsto htend_real (Filter.Eventually.of_forall hott)
  exact (measureReal_mono hE_eq).trans hbound_union

/-- **All-horizon empirical-process maximal tail bound via dyadic peeling.**
For mutually independent measurable `X : ℕ → Ω → ℝ` under a probability measure `P`, integer
`1 ≤ m₀`, and threshold `η > 0` satisfying `512 ≤ (m₀ : ℝ) * η ^ 2`,
`P.real {∃ m ≥ m₀, η < m⁻¹ * empiricalSumSup P X m} ≤ 4 * exp (-(m₀ * η ^ 2) / 16)`. -/
theorem measureReal_exists_ge_div_weightedEmpiricalSup_le {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {η : ℝ} (hη : 0 < η)
    (hcond : 512 ≤ (m₀ : ℝ) * η ^ 2) :
    P.real {ω | ∃ m : ℕ, m₀ ≤ m ∧ η < (m : ℝ)⁻¹ * empiricalSumSup P X m ω} ≤
      4 * Real.exp (-((m₀ : ℝ) * η ^ 2) / 16) := by
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  let a : ℝ := (m₀ : ℝ) * η ^ 2 / 16
  have ha_ge : 32 ≤ a := by dsimp only [a]; linarith
  -- Step 1: Partition horizons `m ≥ m₀` into dyadic blocks `2 ^ k * m₀ ≤ m ≤ 2 ^ (k + 1) * m₀`.
  let B (k : ℕ) : Set Ω :=
    {ω | ∃ m : ℕ, 2 ^ k * m₀ ≤ m ∧ m ≤ 2 ^ (k + 1) * m₀ ∧
      η < (m : ℝ)⁻¹ * empiricalSumSup P X m ω}
  have hcover : {ω | ∃ m : ℕ, m₀ ≤ m ∧ η < (m : ℝ)⁻¹ * empiricalSumSup P X m ω} ⊆
      ⋃ k : ℕ, B k := by
    intro ω ⟨m, hm_ge, hlt⟩
    let S : Set ℕ := {k : ℕ | 2 ^ k * m₀ ≤ m}
    have hS0 : 0 ∈ S := by simpa [S] using hm_ge
    have hSbdd : ∀ k ∈ S, k ≤ m := by
      intro k hk
      have hpow : k < 2 ^ k := Nat.lt_pow_self (by norm_num : 1 < 2)
      have hmul : 2 ^ k ≤ 2 ^ k * m₀ := Nat.le_mul_of_pos_right _ hm₀
      exact hpow.le.trans (hmul.trans hk)
    let k := sSup S
    have hk_mem : k ∈ S := Nat.sSup_mem ⟨0, hS0⟩ ⟨m, hSbdd⟩
    have hk1 : m < 2 ^ (k + 1) * m₀ := by
      by_contra hle
      have hmem1 : k + 1 ∈ S := not_lt.mp hle
      have hle_sup := le_csSup ⟨m, hSbdd⟩ hmem1
      omega
    exact Set.mem_iUnion.mpr ⟨k, m, hk_mem, hk1.le, hlt⟩
  -- Step 2: Bound each dyadic block by the empirical Ottaviani maximal inequality.
  have hblock (k : ℕ) : P.real (B k) ≤ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * a) := by
    let M : ℕ := 2 ^ (k + 1) * m₀
    have hM_pos : 1 ≤ M := Nat.mul_pos (by positivity) hm₀
    let t : ℝ := η * ((2 ^ k * m₀ : ℕ) : ℝ) / 2
    have ht_cond : 8 * √(M : ℝ) ≤ t := by
      have hsq : (8 * √(M : ℝ)) ^ 2 ≤ t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
        have hM_eq : (M : ℝ) = 2 * (2 : ℝ) ^ k * (m₀ : ℝ) := by
          simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
        have ht_sq : t ^ 2 = (m₀ : ℝ) * η ^ 2 * (2 : ℝ) ^ (2 * k) * (m₀ : ℝ) / 4 := by
          dsimp only [t]
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [mul_comm, pow_mul]]
          ring
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [hM_eq, ht_sq]
        have hlin : (8 : ℝ) ^ 2 * (2 * (2 : ℝ) ^ k * (m₀ : ℝ)) =
            128 * (2 : ℝ) ^ k * (m₀ : ℝ) := by ring
        rw [hlin]
        have h512 : 128 * (2 : ℝ) ^ k * (m₀ : ℝ) ≤
            512 * (2 : ℝ) ^ (2 * k) * (m₀ : ℝ) / 4 := by
          have hpow2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := by
            rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← pow_add, two_mul]]
            exact le_mul_of_one_le_right (by positivity) h2k
          nlinarith
        have hcond' : 512 * (2 : ℝ) ^ (2 * k) * (m₀ : ℝ) / 4 ≤
            (m₀ : ℝ) * η ^ 2 * (2 : ℝ) ^ (2 * k) * (m₀ : ℝ) / 4 := by
          have hmul : 0 ≤ (2 : ℝ) ^ (2 * k) * (m₀ : ℝ) / 4 := by positivity
          have hle := mul_le_mul_of_nonneg_right hcond hmul
          linarith
        exact h512.trans hcond'
      have ht_nn : 0 ≤ t := by positivity
      exact (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq ht_nn))
    have hsub : B k ⊆ {ω | ∃ m ≤ M, 2 * t < empiricalSumSup P X m ω} := by
      intro ω ⟨m, hm_ge, hm_le, hlt⟩
      refine ⟨m, hm_le, ?_⟩
      have hm_pos : 0 < (m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos (by positivity) hm₀) hm_ge)
      have hmul : η * (m : ℝ) < empiricalSumSup P X m ω := by
        rwa [inv_mul_eq_div, lt_div_iff₀ hm_pos] at hlt
      have h2t : 2 * t ≤ η * (m : ℝ) := by
        dsimp only [t]
        have hcast : ((2 ^ k * m₀ : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
        linarith [mul_le_mul_of_nonneg_left hcast hη.le]
      exact h2t.trans_lt hmul
    have hott := measureReal_exists_le_weightedEmpiricalSup_ge_ottaviani hX hind hM_pos ht_cond
    have hexp_eq : -t ^ 2 / (2 * (M : ℝ)) = -(2 : ℝ) ^ k * a := by
      have hM_eq : (M : ℝ) = 2 * (2 : ℝ) ^ k * (m₀ : ℝ) := by
        simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hm0_ne : (m₀ : ℝ) ≠ 0 := hm₀_pos.ne'
      dsimp only [t, a]
      rw [hM_eq]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2k_ne, hm0_ne]
      ring
    have hk_le_pow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2) (n := k))
    have hexp_mono : Real.exp (-t ^ 2 / (2 * (M : ℝ))) ≤
        Real.exp (-((k + 1 : ℕ) : ℝ) * a) := by
      rw [hexp_eq, Real.exp_le_exp]
      nlinarith
    exact (measureReal_mono hsub).trans (hott.trans (mul_le_mul_of_nonneg_left hexp_mono
      (by norm_num)))
  -- Step 3: Sum the geometric majorant across all dyadic blocks via countable subadditivity.
  let r : ℝ := Real.exp (-a)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 1 / 2 := (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le_half
  have hgeom : Summable (fun k : ℕ ↦ 2 * r * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn (by linarith)).mul_left (2 * r)
  have htsum_geom : (∑' k : ℕ, 2 * r * r ^ k) = 2 * r * (1 - r)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn (by linarith), inv_eq_one_div]
  have htsum_bound : (∑' k : ℕ, 2 * r * r ^ k) ≤ 4 * Real.exp (-((m₀ : ℝ) * η ^ 2) / 16) := by
    rw [htsum_geom]
    have hinv_le : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hr2 : 2 * r * (1 - r)⁻¹ ≤ 2 * r * 2 :=
      mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hr_eq : r = Real.exp (-((m₀ : ℝ) * η ^ 2) / 16) := by
      dsimp only [r, a]; congr 1; ring
    linarith [hr2, hr_eq]
  have hterm_eq (k : ℕ) : 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * a) = 2 * r * r ^ k := by
    have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * a) = r ^ (k + 1) := by
      dsimp only [r]
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hexp, pow_succ']
    ring
  have henn : P (⋃ k : ℕ, B k) ≤ ∑' k : ℕ, ENNReal.ofReal (2 * r * r ^ k) := by
    refine (measure_iUnion_le B).trans (tsum_le_tsum fun k ↦ ?_)
    have hbk := (hblock k).trans_eq (hterm_eq k)
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hbk
  have henn_eq : (∑' k : ℕ, ENNReal.ofReal (2 * r * r ^ k)) =
      ENNReal.ofReal (∑' k : ℕ, 2 * r * r ^ k) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom).symm
  have hreal_union : P.real (⋃ k : ℕ, B k) ≤ ∑' k : ℕ, 2 * r * r ^ k := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ by positivity)
      (henn_eq ▸ henn)
  exact (measureReal_mono hcover).trans (hreal_union.trans htsum_bound)

end OttavianiAndPeeling

section Witnesses

/-- Private non-vacuity check for `weightedEmpiricalSup` concentration under fair coin flips on
`ℕ → Bool` mapped to `{0, 1} ⊂ ℝ`. -/
private theorem exists_nontrivial_weightedEmpiricalSup_witness :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → Bool) → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
      (∫ ω, (weightedEmpiricalSup P (fun i : Fin 2 ↦ X i) ![1, -1] ω) ^ 2 ∂P ≤ 32) ∧
      (P.real {ω | 4 * √2 + 1 ≤ weightedEmpiricalSup P (fun i : Fin 2 ↦ X i) ![1, -1] ω} ≤
        Real.exp (-1)) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_two_add_inv_two]
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X (i : ℕ) (ω : ℕ → Bool) : ℝ := if ω i then 1 else 0
  have hX (i : ℕ) : Measurable (X i) :=
    Measurable.ite (measurableSet_eq.preimage (measurable_pi_apply i)) measurable_const
      measurable_const
  have hind : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.ite (measurableSet_eq) measurable_const measurable_const)
  have hind2 : iIndepFun (fun i : Fin 2 ↦ X i) P := hind.precomp Fin.val_injective
  have hsum : ∑ i : Fin 2, (![1, -1] i) ^ 2 = (2 : ℝ) := by norm_num [Fin.sum_univ_two]
  have hL2 := integral_sq_weightedEmpiricalSup_le (fun i : Fin 2 ↦ hX i) hind2 ![1, -1]
  rw [hsum] at hL2
  have htail := measureReal_weightedEmpiricalSup_ge_le (fun i : Fin 2 ↦ hX i) hind2 ![1, -1]
    (ε := 1) zero_le_one
  rw [hsum] at htail
  have hL2' : ∫ ω, (weightedEmpiricalSup P (fun i : Fin 2 ↦ X i) ![1, -1] ω) ^ 2 ∂P ≤ 32 :=
    hL2.trans (by norm_num)
  have htail' : P.real {ω | 4 * √2 + 1 ≤
      weightedEmpiricalSup P (fun i : Fin 2 ↦ X i) ![1, -1] ω} ≤ Real.exp (-1) := by
    simpa [show (-2 * (1 : ℝ) ^ 2 / 2 = -1) by norm_num] using htail
  exact ⟨P, inferInstance, X, hX, hind, hL2', htail'⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
