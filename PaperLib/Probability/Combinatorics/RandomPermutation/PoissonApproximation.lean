module

public import PaperLib.Probability.Combinatorics.RandomPermutation.AvoidCyclesAsymptotics
public import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonDomination
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Arratia--Tavaré Poisson Approximation for Permutation Cycle Counts

This module establishes the quantitative total-variation approximation of the joint law of the
first $k$ cycle counts $\bigl(N_1(\sigma), \dots, N_k(\sigma)\bigr)$ of a uniform random
permutation $\sigma \in \mathfrak{S}_n = \mathrm{Perm}(\mathrm{Fin}\ n)$ by a product of $k$
independent Poisson distributions $\mathrm{Po}(1/j)$ ($1 \le j \le k$), following the elementary
recurrence and generating-layer method of Arratia and Tavaré (1992).

## Main declarations

- `Equiv.Perm.cyclePrefixLaw`, `Equiv.Perm.cyclePrefixLaw_def`,
  `Equiv.Perm.instIsProbabilityMeasureCyclePrefixLaw`, `Equiv.Perm.cyclePrefixLaw_real_singleton`,
  `Equiv.Perm.cyclePrefixLaw_eq_map_uniformMeasure`.
- `Equiv.Perm.poissonCycleProduct`, `Equiv.Perm.poissonCycleProduct_def`,
  `Equiv.Perm.instIsProbabilityMeasurePoissonCycleProduct`,
  `Equiv.Perm.poissonCycleProduct_real_singleton_eq`.
- `Equiv.Perm.poissonCycleTvBound`, `Equiv.Perm.poissonCycleTvBound_def`,
  `Equiv.Perm.poissonCycleTvBound_pos`, `Equiv.Perm.poissonCycleTvBound_le_one`,
  `Equiv.Perm.antitone_poissonCycleTvBound`.
- `Equiv.Perm.probReal_poissonCycleProduct_ge_le`,
  `Equiv.Perm.sum_poissonCycleProduct_real_weight_Icc_le`.
- `Equiv.Perm.probTvDist_cyclePrefixLaw_poissonCycleProduct_le`,
  `Equiv.Perm.tendsto_log_poissonCycleTvBound_div`.
- `Equiv.Perm.poissonCycleTvBound_zero`, `Equiv.Perm.poissonCycleTvBound_ten_lt_one`,
  `Equiv.Perm.probTvDist_cyclePrefixLaw_two_one_pos`.

## References

* Vered Paslev, Wasim Huleihel, *Testing Dependency of Unlabeled Databases*, arXiv:2311.05874
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace Equiv.Perm

section CyclePrefixAndPoisson

private lemma summable_measureReal_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    Summable fun x : α ↦ μ.real {x} := by
  have hmeas : μ _root_.Set.univ = ∑' x : α, μ {x} := by
    have huniv : (_root_.Set.univ : _root_.Set α) = ⋃ x : α, {x} := by ext x; simp
    conv_lhs => rw [huniv]
    exact measure_iUnion (fun _ _ hxy ↦ _root_.Set.disjoint_singleton.mpr hxy)
      fun x ↦ measurableSet_singleton x
  exact ENNReal.summable_toReal (hmeas ▸ measure_ne_top μ _root_.Set.univ)

private lemma measureReal_eq_tsum_subtype_singleton {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : _root_.Set α) : μ.real s = ∑' x : s, μ.real {x.val} := by
  have hs : s = ⋃ x : s, ({x.val} : _root_.Set α) := by ext y; simp
  have hmeas : μ s = ∑' x : s, μ {x.val} := by
    conv_lhs => rw [hs]
    exact measure_iUnion
      (fun _ _ hxy ↦ _root_.Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy))
      fun x ↦ measurableSet_singleton x.val
  have htsum := ENNReal.tsum_toReal_eq (f :=
      fun x : s ↦ μ {x.val}) (fun x ↦ measure_ne_top μ {x.val})
  rw [measureReal_def, hmeas, htsum]
  simp_rw [measureReal_def]

/-- The joint distribution of the first $k$ cycle counts
$\sigma \mapsto \bigl(N_1(\sigma), \dots, N_k(\sigma)\bigr)$ under the uniform probability
measure on $\mathrm{Perm}(\mathrm{Fin}\ n)$. -/
@[expose] noncomputable def cyclePrefixLaw (n k : ℕ) [MeasurableSpace (Perm (Fin n))] :
    Measure (Fin k → ℕ) :=
  (uniformMeasure (Fin n)).map (cycleVec k)

/-- Definitional unfolding of `Equiv.Perm.cyclePrefixLaw`. -/
theorem cyclePrefixLaw_def (n k : ℕ) [MeasurableSpace (Perm (Fin n))] :
    cyclePrefixLaw n k =
      (uniformMeasure (Fin n)).map (fun σ (i : Fin k) ↦ σ.cycleCount (i.val + 1)) := by
  rw [cyclePrefixLaw]
  congr 1
  ext σ i
  exact cycleVec_apply k σ i

/-- `cyclePrefixLaw n k` is a probability measure whenever singletons in `Perm (Fin n)` are
measurable. -/
instance instIsProbabilityMeasureCyclePrefixLaw (n k : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] : IsProbabilityMeasure (cyclePrefixLaw n k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Exact singleton mass of `cyclePrefixLaw n k` at $c : \mathrm{Fin}\ k \to \mathbb{N}$. -/
@[simp, grind =]
theorem cyclePrefixLaw_real_singleton (n k : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (c : Fin k → ℕ) :
    (cyclePrefixLaw n k).real {c} =
      if ∑ i : Fin k, (i.val + 1) * c i ≤ n then
        (∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
          avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k
      else 0 := by
  have hpre : cycleVec k ⁻¹' {c} =
      {σ : Perm (Fin n) | ∀ i : Fin k, σ.cycleCount (i.val + 1) = c i} := by
    ext σ
    simp [funext_iff, cycleVec_apply]
  rw [cyclePrefixLaw, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton c),
    hpre, ← measureReal_def, uniformMeasure_real_cycleCount_fin_eq]

/-- Relabelling invariance of the cycle-prefix distribution: for any finite type $\alpha$ of
cardinality $n$ with measurable singletons, the pushforward of `uniformMeasure α` by the first $k$
cycle counts coincides with `cyclePrefixLaw n k`. -/
theorem cyclePrefixLaw_eq_map_uniformMeasure (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] (n : ℕ)
    (hα : Fintype.card α = n) (k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure α).map (fun σ (i : Fin k) ↦ σ.cycleCount (i.val + 1)) =
      cyclePrefixLaw n k := by
  have hfunα : (fun (σ : Perm α) (i : Fin k) ↦ σ.cycleCount (i.val + 1)) = cycleVec k := by
    ext σ i
    exact (cycleVec_apply k σ i).symm
  rw [hfunα, cyclePrefixLaw]
  have _ : IsProbabilityMeasure ((uniformMeasure α).map (cycleVec k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure ((uniformMeasure (Fin n)).map (cycleVec k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_singleton fun c ↦ ?_
  have hpreα : cycleVec k ⁻¹' {c} = {σ : Perm α | cycleVec k σ = c} := rfl
  have hpref : cycleVec k ⁻¹' {c} = {σ : Perm (Fin n) | cycleVec k σ = c} := rfl
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton c),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton c),
    hpreα, hpref, ← ENNReal.ofReal_toReal (measure_ne_top (uniformMeasure α) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (uniformMeasure (Fin n)) _),
    ← measureReal_def, ← measureReal_def]
  congr 1
  by_cases hr : ∑ j : Fin k, (j.val + 1) * c j ≤ n
  · rw [uniformMeasure_real_cycleVec_eq_of_le α (by omega),
      uniformMeasure_real_cycleVec_eq_of_le (Fin n) (by rwa [Fintype.card_fin]),
      hα, Fintype.card_fin]
  · rw [uniformMeasure_real_cycleVec_eq_zero_of_lt α (by omega),
      uniformMeasure_real_cycleVec_eq_zero_of_lt (Fin n) (by rw [Fintype.card_fin]; omega)]

/-- The product of $k$ independent Poisson distributions with rates $1 / (i + 1)$ for
$0 \le i < k$. -/
@[expose] noncomputable def poissonCycleProduct (k : ℕ) : Measure (Fin k → ℕ) :=
  poissonCycleMeasure k

/-- Definitional unfolding of `Equiv.Perm.poissonCycleProduct`. -/
theorem poissonCycleProduct_def (k : ℕ) :
    poissonCycleProduct k =
      Measure.pi fun i : Fin k ↦
        ProbabilityTheory.poissonMeasure ⟨((i.val : ℝ) + 1)⁻¹, by positivity⟩ := by
  rw [poissonCycleProduct, poissonCycleMeasure_def]
  congr 1

/-- `poissonCycleProduct k` is a probability measure on `Fin k → ℕ`. -/
instance instIsProbabilityMeasurePoissonCycleProduct (k : ℕ) :
    IsProbabilityMeasure (poissonCycleProduct k) := by
  rw [poissonCycleProduct]
  infer_instance

/-- Exact singleton mass of `poissonCycleProduct k` at $c : \mathrm{Fin}\ k \to \mathbb{N}$. -/
@[simp, grind =]
theorem poissonCycleProduct_real_singleton_eq (k : ℕ) (c : Fin k → ℕ) :
    (poissonCycleProduct k).real {c} =
      Real.exp (-(harmonic k : ℝ)) *
        ∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹ := by
  rw [poissonCycleProduct, poissonCycleMeasure_real_singleton]
  simp_rw [one_div]

/-- Explicit monotone decreasing envelope bounding the total-variation distance between
`cyclePrefixLaw n k` and `poissonCycleProduct k` as a function of $x = n / k$. -/
@[expose] noncomputable def poissonCycleTvBound (x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if Nat.floor x ≤ 3 then 1
  else min 1 (16 * (2 : ℝ) ^ (Nat.floor x - 2) / (((Nat.floor x - 2).factorial : ℝ)))

/-- Definitional unfolding of `Equiv.Perm.poissonCycleTvBound`. -/
theorem poissonCycleTvBound_def (x : ℝ) :
    poissonCycleTvBound x =
      if x ≤ 0 then 1
      else if Nat.floor x ≤ 3 then 1
      else min 1 (16 * (2 : ℝ) ^ (Nat.floor x - 2) / (((Nat.floor x - 2).factorial : ℝ))) :=
  rfl

end CyclePrefixAndPoisson

section TvBoundProperties

private noncomputable def tvBoundSeq (m : ℕ) : ℝ :=
  if m ≤ 3 then 1 else min 1 (16 * (2 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ))

private lemma tvBoundSeq_le_one (m : ℕ) : tvBoundSeq m ≤ 1 := by
  rw [tvBoundSeq]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma tvBoundSeq_succ_le {m : ℕ} (hm : 4 ≤ m) :
    16 * (2 : ℝ) ^ (m + 1 - 2) / (((m + 1 - 2).factorial : ℝ)) ≤
      16 * (2 : ℝ) ^ (m - 2) / ((m - 2).factorial : ℝ) := by
  have h1 : m + 1 - 2 = (m - 2) + 1 := by omega
  rw [h1, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hfac_pos : (0 : ℝ) < ((m - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hstep_pos : (0 : ℝ) < ((m - 2 + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hstep_pos hfac_pos) hfac_pos]
  have h2le : (2 : ℝ) ≤ ((m - 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - 2 + 1)
  have hpow_nonneg : (0 : ℝ) ≤ 16 * (2 : ℝ) ^ (m - 2) := by positivity
  calc
    16 * ((2 : ℝ) ^ (m - 2) * 2) * ((m - 2).factorial : ℝ)
        = (16 * (2 : ℝ) ^ (m - 2) * ((m - 2).factorial : ℝ)) * 2 := by ring
    _ ≤ (16 * (2 : ℝ) ^ (m - 2) * ((m - 2).factorial : ℝ)) * ((m - 2 + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h2le (mul_nonneg hpow_nonneg hfac_pos.le)
    _ = 16 * (2 : ℝ) ^ (m - 2) * (((m - 2 + 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ)) := by ring

private lemma antitone_tvBoundSeq : Antitone tvBoundSeq := by
  intro m₁ m₂ hle
  rcases le_or_gt m₁ 3 with hm₁ | hm₁
  · have h1 : tvBoundSeq m₁ = 1 := by rw [tvBoundSeq]; exact ite_eq_left_iff.mpr (by omega)
    rw [h1]
    exact tvBoundSeq_le_one m₂
  · have hmono :
        16 * (2 : ℝ) ^ (m₂ - 2) / ((m₂ - 2).factorial : ℝ) ≤
          16 * (2 : ℝ) ^ (m₁ - 2) / ((m₁ - 2).factorial : ℝ) := by
      induction m₂, hle using Nat.le_induction with
      | base => exact le_rfl
      | succ m₂ hm₂ ih => exact (tvBoundSeq_succ_le (by omega)).trans ih
    have h1 : tvBoundSeq m₁ =
        min 1 (16 * (2 : ℝ) ^ (m₁ - 2) / ((m₁ - 2).factorial : ℝ)) := by
      rw [tvBoundSeq]; exact ite_eq_right_iff.mpr (by omega)
    have h2 : tvBoundSeq m₂ =
        min 1 (16 * (2 : ℝ) ^ (m₂ - 2) / ((m₂ - 2).factorial : ℝ)) := by
      rw [tvBoundSeq]; exact ite_eq_right_iff.mpr (by omega)
    rw [h1, h2]
    exact min_le_min_left 1 hmono

/-- `poissonCycleTvBound x` is strictly positive for every $x \in \mathbb{R}$. -/
theorem poissonCycleTvBound_pos (x : ℝ) : 0 < poissonCycleTvBound x := by
  rw [poissonCycleTvBound_def]
  split_ifs
  · exact zero_lt_one
  · exact zero_lt_one
  · exact lt_min zero_lt_one (by positivity)

/-- `poissonCycleTvBound x` is at most $1$ for every $x \in \mathbb{R}$. -/
theorem poissonCycleTvBound_le_one (x : ℝ) : poissonCycleTvBound x ≤ 1 := by
  rw [poissonCycleTvBound_def]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact min_le_left _ _

/-- `poissonCycleTvBound` is antitone (monotone nonincreasing) on $\mathbb{R}$. -/
theorem antitone_poissonCycleTvBound : Antitone poissonCycleTvBound := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · have hx : x ≤ 0 := hxy.trans hy
    rw [poissonCycleTvBound_def, poissonCycleTvBound_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  · rcases le_or_gt x 0 with hx | hx
    · have hx_eq : poissonCycleTvBound x = 1 := by
        rw [poissonCycleTvBound_def]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
      rw [hx_eq]
      exact poissonCycleTvBound_le_one y
    · have hfl : Nat.floor x ≤ Nat.floor y := Nat.floor_mono hxy
      have hx' : poissonCycleTvBound x = tvBoundSeq (Nat.floor x) := by
        rw [poissonCycleTvBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)),
          tvBoundSeq]
      have hy' : poissonCycleTvBound y = tvBoundSeq (Nat.floor y) := by
        rw [poissonCycleTvBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy)),
          tvBoundSeq]
      rw [hx', hy']
      exact antitone_tvBoundSeq hfl

end TvBoundProperties

section PoissonWeightLayers

private lemma cycleSum_le_finset_finite (k b : ℕ) :
    ({c : Fin k → ℕ | cycleSum k c ≤ b} : _root_.Set (Fin k → ℕ)).Finite := by
  have hfin : Finite {c : Fin k → ℕ // cycleSum k c ≤ b} :=
    Finite.of_injective
      (fun (c : {c : Fin k → ℕ // cycleSum k c ≤ b}) (i : Fin k) ↦
        (⟨c.val i, by
          have hmem : (i.val + 1) * c.val i ≤ cycleSum k c.val := by
            rw [cycleSum_def]
            exact Finset.single_le_sum (f := fun j : Fin k ↦ (j.val + 1) * c.val j)
              (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h1 : c.val i ≤ (i.val + 1) * c.val i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          exact Nat.lt_succ_of_le (h1.trans (hmem.trans c.property))⟩ : Fin (b + 1)))
      fun c₁ c₂ h ↦ Subtype.ext <| funext fun i ↦ congrArg Fin.val (congrFun h i)
  exact _root_.Set.finite_coe_iff.mp hfin

private lemma cycleSum_eq_finite (k s : ℕ) :
    ({c : Fin k → ℕ | cycleSum k c = s} : _root_.Set (Fin k → ℕ)).Finite :=
  (cycleSum_le_finset_finite k s).subset fun _ hc ↦ le_of_eq hc

private lemma summable_layerProb_add (k a : ℕ) :
    Summable (fun t : ℕ ↦ (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = a + t}) ∧
      ∑' t : ℕ, (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = a + t} =
        (poissonCycleProduct k).real {c : Fin k → ℕ | a ≤ cycleSum k c} := by
  have hunion : {c : Fin k → ℕ | a ≤ cycleSum k c} =
      ⋃ t : ℕ, {c : Fin k → ℕ | cycleSum k c = a + t} := by
    ext c
    simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨cycleSum k c - a, by omega⟩, fun ⟨t, ht⟩ ↦ by omega⟩
  have hdisj : Pairwise (Function.onFun _root_.Disjoint fun t : ℕ ↦
      ({c : Fin k → ℕ | cycleSum k c = a + t} : _root_.Set (Fin k → ℕ))) := by
    intro t₁ t₂ hne
    rw [Function.onFun, _root_.Set.disjoint_left]
    intro c h1 h2
    simp only [_root_.Set.mem_ofPred_eq] at h1 h2
    exact hne (by omega)
  have hmeas_univ :
      (poissonCycleMeasure k) {c : Fin k → ℕ | a ≤ cycleSum k c} =
        ∑' t : ℕ, (poissonCycleMeasure k) {c : Fin k → ℕ | cycleSum k c = a + t} := by
    rw [hunion]
    exact measure_iUnion hdisj fun t ↦ (cycleSum_eq_finite k (a + t)).measurableSet
  have hsum : Summable
      (fun t : ℕ ↦ (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = a + t}) :=
    ENNReal.summable_toReal (hmeas_univ ▸ measure_ne_top _ _)
  refine ⟨hsum, ?_⟩
  have hreal := congrArg ENNReal.toReal hmeas_univ
  rw [← measureReal_def,
    ENNReal.tsum_toReal_eq (fun t ↦ measure_ne_top (poissonCycleMeasure k) _)] at hreal
  rw [poissonCycleProduct]
  exact hreal.symm

private lemma tsum_finset_sum_of_summable {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ j ∈ s, Summable (f j)) :
    (∑' t : ℕ, ∑ j ∈ s, f j t) = ∑ j ∈ s, ∑' t : ℕ, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j ∈ s, Summable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_s : Summable (fun t ↦ ∑ j ∈ s, f j t) := summable_sum hfs
    simp_rw [Finset.sum_insert ha]
    rw [hfa.tsum_add hsum_s, ih hfs]

private noncomputable def tailProb (k r : ℕ) : ℝ :=
  (poissonCycleProduct k).real {c : Fin k → ℕ | r ≤ cycleSum k c}

private lemma mul_tailProb_le {k r : ℕ} (hk : 1 ≤ k) (hr : k ≤ r) :
    (r : ℝ) * tailProb k r ≤ (k : ℝ) * tailProb k (r - k) := by
  have hsum_r := (summable_layerProb_add k r).1
  have htsum_r :
      tailProb k r =
        ∑' t : ℕ, (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t} :=
    (summable_layerProb_add k r).2.symm
  have hpoint : ∀ t : ℕ,
      (r : ℝ) * (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t} ≤
        ∑ j ∈ Finset.Icc 1 k,
          (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = (r - j) + t} := by
    intro t
    have hle1 :
        (r : ℝ) * (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t} ≤
          ((r + t : ℕ) : ℝ) *
            (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t} :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r + t)) measureReal_nonneg
    rw [mul_poissonCycleMeasure_real_cycleSum_eq k (r + t)] at hle1
    have hsub : Finset.Icc 1 (min k (r + t)) ⊆ Finset.Icc 1 k :=
      Finset.Icc_subset_Icc_right (min_le_left _ _)
    have hle2 :
        ∑ j ∈ Finset.Icc 1 (min k (r + t)),
            (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t - j} ≤
          ∑ j ∈ Finset.Icc 1 k,
            (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t - j} :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg
    have heq :
        ∑ j ∈ Finset.Icc 1 k,
            (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t - j} =
          ∑ j ∈ Finset.Icc 1 k,
            (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = (r - j) + t} := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_Icc.mp hj).2
      rw [show r + t - j = (r - j) + t by omega]
    exact (hle1.trans hle2).trans_eq heq
  have hsum_lhs : Summable fun t : ℕ ↦
      (r : ℝ) * (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = r + t} :=
    hsum_r.mul_left _
  have hsum_j : ∀ j ∈ Finset.Icc 1 k, Summable fun t : ℕ ↦
      (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = (r - j) + t} :=
    fun j _ ↦ (summable_layerProb_add k (r - j)).1
  have hsum_rhs : Summable fun t : ℕ ↦ ∑ j ∈ Finset.Icc 1 k,
      (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = (r - j) + t} :=
    summable_sum hsum_j
  have htsum_le : (r : ℝ) * tailProb k r ≤
      ∑ j ∈ Finset.Icc 1 k, tailProb k (r - j) := by
    rw [htsum_r, ← tsum_mul_left]
    refine (hsum_lhs.tsum_le_tsum hpoint hsum_rhs).trans_eq ?_
    rw [tsum_finset_sum_of_summable (Finset.Icc 1 k) _ hsum_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (summable_layerProb_add k (r - j)).2
  have hterm_le : ∀ j ∈ Finset.Icc 1 k, tailProb k (r - j) ≤ tailProb k (r - k) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact measureReal_mono (fun c hc ↦ by simp only [_root_.Set.mem_ofPred_eq] at hc ⊢; omega)
  calc
    (r : ℝ) * tailProb k r ≤ ∑ j ∈ Finset.Icc 1 k, tailProb k (r - j) := htsum_le
    _ ≤ ∑ _j ∈ Finset.Icc 1 k, tailProb k (r - k) := Finset.sum_le_sum hterm_le
    _ = (k : ℝ) * tailProb k (r - k) := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]

private lemma tailProb_mul_le_factorial_inv {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    tailProb k (m * k) ≤ (m.factorial : ℝ)⁻¹ := by
  induction m with
  | zero =>
    rw [zero_mul, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact measureReal_le_one
  | succ m ih =>
    have hkm_ge : k ≤ (m + 1) * k := by
      have := Nat.mul_le_mul_right k (Nat.succ_pos m)
      simpa using this
    have hmul := mul_tailProb_le hk hkm_ge
    have hsub : (m + 1) * k - k = m * k := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    rw [hsub] at hmul
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : tailProb k ((m + 1) * k) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * tailProb k (m * k) := by
      have hmul' : ((m + 1 : ℕ) : ℝ) * (k : ℝ) * tailProb k ((m + 1) * k) ≤
          (k : ℝ) * tailProb k (m * k) := by
        simpa [Nat.cast_mul, mul_assoc] using hmul
      rw [inv_mul_eq_div, le_div_iff₀' hm_pos]
      nlinarith
    calc
      tailProb k ((m + 1) * k)
          ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * tailProb k (m * k) := hstep
      _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (((m + 1).factorial : ℕ) : ℝ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]

/-- Stein--Chen factorial tail decay for the weighted cycle-count sum under
`poissonCycleProduct k`:
$\mathbb{P}\bigl(\sum_{i=0}^{k-1} (i + 1) C_i \ge a\bigr) \le \lfloor a / k \rfloor!^{-1}$. -/
theorem probReal_poissonCycleProduct_ge_le (a k : ℕ) :
    (poissonCycleProduct k).real {c : Fin k → ℕ | a ≤ ∑ i : Fin k, (i.val + 1) * c i} ≤
      ((a / k).factorial : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.div_zero, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact measureReal_le_one
  · have hmono : (poissonCycleProduct k).real {c : Fin k → ℕ | a ≤ ∑ i : Fin k, (i.val + 1) * c i} ≤
        tailProb k ((a / k) * k) := by
      refine measureReal_mono (fun c hc ↦ ?_)
      simp only [_root_.Set.mem_ofPred_eq] at hc ⊢
      rw [cycleSum_def]
      exact (Nat.div_mul_le_self a k).trans hc
    exact hmono.trans (tailProb_mul_le_factorial_inv hk (a / k))

/-- Layer-interval version of the Stein--Chen decay bound under `poissonCycleProduct k`. -/
theorem sum_poissonCycleProduct_real_weight_Icc_le (a b k : ℕ) :
    (poissonCycleProduct k).real
        {c : Fin k → ℕ |
          a ≤ ∑ i : Fin k, (i.val + 1) * c i ∧ ∑ i : Fin k, (i.val + 1) * c i ≤ b} ≤
      ((a / k).factorial : ℝ)⁻¹ := by
  have hmono : (poissonCycleProduct k).real
      {c : Fin k → ℕ | a ≤ ∑ i : Fin k, (i.val + 1) * c i ∧ ∑ i : Fin k, (i.val + 1) * c i ≤ b} ≤
      (poissonCycleProduct k).real {c : Fin k → ℕ | a ≤ ∑ i : Fin k, (i.val + 1) * c i} :=
    measureReal_mono (fun _ hc ↦ hc.1)
  exact hmono.trans (probReal_poissonCycleProduct_ge_le a k)

end PoissonWeightLayers

section ArratiaTavareTheorem

private lemma cyclePrefixLaw_real_singleton_eq_mul (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (c : Fin k → ℕ) :
    (cyclePrefixLaw n k).real {c} =
      (poissonCycleProduct k).real {c} *
        if ∑ i : Fin k, (i.val + 1) * c i ≤ n then
          Real.exp (harmonic k : ℝ) *
            avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k
        else 0 := by
  rw [cyclePrefixLaw_real_singleton, poissonCycleProduct_real_singleton_eq]
  split_ifs with hS
  · calc
      (∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
          avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k
          = (Real.exp (-(harmonic k : ℝ)) * Real.exp (harmonic k : ℝ)) *
              ((∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
                avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = _ := by ring
  · rw [mul_zero]

private lemma exp_harmonic_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (harmonic k : ℝ) ≤ 3 * (k : ℝ) := by
  have hharm : (harmonic k : ℝ) ≤ 1 + Real.log (k : ℝ) := harmonic_le_one_add_log k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  calc
    Real.exp (harmonic k : ℝ)
        ≤ Real.exp (1 + Real.log (k : ℝ)) := Real.exp_le_exp.mpr hharm
    _ = Real.exp 1 * Real.exp (Real.log (k : ℝ)) := Real.exp_add 1 _
    _ = Real.exp 1 * (k : ℝ) := by rw [Real.exp_log hk_pos]
    _ ≤ 3 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hk_pos.le

private lemma tvDist_cyclePrefixLaw_le_of_four_le {n k : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hk : 1 ≤ k) (hM : 4 ≤ n / k) :
    ∑' c : Fin k → ℕ, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}| ≤
      10 * (2 : ℝ) ^ (n / k - 2) / (((n / k - 2).factorial : ℝ)) := by
  set M := n / k
  have hM_mul : M * k ≤ n := Nat.div_mul_le_self n k
  have hn_lt : n < (M + 1) * k := by
    have h1 := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n hk
    rw [Nat.add_mul, one_mul, mul_comm k M] at *
    omega
  have hn_pos : 1 ≤ n := by
    have : 4 * k ≤ M * k := Nat.mul_le_mul_right k hM
    omega
  set F_n : Finset (Fin k → ℕ) := (cycleSum_le_finset_finite k n).toFinset
  have hmem_Fn : ∀ c : Fin k → ℕ, c ∈ F_n ↔ cycleSum k c ≤ n := fun c ↦ by simp [F_n]
  have hsum_diff :
      Summable (fun c : Fin k → ℕ ↦
        |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) :=
    ((summable_measureReal_singleton (cyclePrefixLaw n k)).sub
      (summable_measureReal_singleton (poissonCycleProduct k))).abs
  rw [← hsum_diff.sum_add_tsum_compl (s := F_n)]
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (M - 2) := by
    have : (1 : ℕ) ≤ 2 ^ (M - 2) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast this
  have hfac_pos : (0 : ℝ) < ((M - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hA3 :
      (∑' c : ↥(F_n : _root_.Set (Fin k → ℕ))ᶜ,
          |(cyclePrefixLaw n k).real {c.val} - (poissonCycleProduct k).real {c.val}|) ≤
        1 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
    have heq_p :
        (fun c : ↥(F_n : _root_.Set (Fin k → ℕ))ᶜ ↦
            |(cyclePrefixLaw n k).real {c.val} - (poissonCycleProduct k).real {c.val}|) =
          fun c : ↥(F_n : _root_.Set (Fin k → ℕ))ᶜ ↦ (poissonCycleProduct k).real {c.val} := by
      ext c
      have hc_not : ¬ cycleSum k c.val ≤ n := by
        simpa [F_n] using c.property
      rw [cyclePrefixLaw_real_singleton]
      simp_rw [← cycleSum_def]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc_not), zero_sub, abs_neg,
        abs_of_nonneg measureReal_nonneg]
    rw [heq_p]
    have hcompl_eq :
        (F_n : _root_.Set (Fin k → ℕ))ᶜ = {c : Fin k → ℕ | n + 1 ≤ cycleSum k c} := by
      ext c
      simp only [_root_.Set.mem_compl_iff, Finset.mem_coe, hmem_Fn, _root_.Set.mem_ofPred_eq]
      omega
    have hreal_compl :
        (∑' c : ↥(F_n : _root_.Set (Fin k → ℕ))ᶜ, (poissonCycleProduct k).real {c.val}) =
          (poissonCycleProduct k).real {c : Fin k → ℕ | n + 1 ≤ cycleSum k c} := by
      rw [← measureReal_eq_tsum_subtype_singleton, hcompl_eq]
    rw [hreal_compl]
    have hb := probReal_poissonCycleProduct_ge_le (n + 1) k
    simp_rw [← cycleSum_def] at hb
    have hdiv_ge : M ≤ (n + 1) / k := Nat.div_le_div_right (by omega)
    have hfac_ge' : ((M - 2).factorial : ℝ) ≤ (((n + 1) / k).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    calc
      (poissonCycleProduct k).real {c : Fin k → ℕ | n + 1 ≤ cycleSum k c}
          ≤ (((n + 1) / k).factorial : ℝ)⁻¹ := hb
      _ ≤ ((M - 2).factorial : ℝ)⁻¹ := inv_anti₀ hfac_pos hfac_ge'
      _ = 1 / ((M - 2).factorial : ℝ) := (one_div _).symm
      _ ≤ 1 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_right hpow_ge_one hfac_pos.le
  set F2 := F_n.filter (fun c ↦ cycleSum k c = n)
  set F1 := F_n.filter (fun c ↦ n - 2 * k ≤ cycleSum k c ∧ cycleSum k c < n)
  set F0 := F_n.filter (fun c ↦ cycleSum k c < n - 2 * k)
  have hsplit_Fn :
      (∑ c ∈ F_n, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) =
        (∑ c ∈ F0, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) +
          (∑ c ∈ F1, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) +
          (∑ c ∈ F2, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not F_n (fun c ↦ cycleSum k c = n)
      (fun c ↦ |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (F_n.filter (fun c ↦ ¬ cycleSum k c = n))
      (fun c ↦ n - 2 * k ≤ cycleSum k c)
      (fun c ↦ |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|)).symm
    have heq1 : (F_n.filter (fun c ↦ ¬ cycleSum k c = n)).filter
        (fun c ↦ n - 2 * k ≤ cycleSum k c) = F1 := by
      ext c
      simp only [Finset.mem_filter, hmem_Fn, F1]
      omega
    have heq0 : (F_n.filter (fun c ↦ ¬ cycleSum k c = n)).filter
        (fun c ↦ ¬ n - 2 * k ≤ cycleSum k c) = F0 := by
      ext c
      simp only [Finset.mem_filter, hmem_Fn, F0]
      omega
    rw [heq1, heq0] at h2
    linarith
  have hA2 :
      (∑ c ∈ F2, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) ≤
        1 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
    have hterm2 : ∀ c ∈ F2,
        |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}| ≤
          Real.exp (harmonic k : ℝ) * (poissonCycleProduct k).real {c} := by
      intro c hc
      have hcw : cycleSum k c = n := (Finset.mem_filter.mp hc).2
      rw [cyclePrefixLaw_real_singleton_eq_mul]
      simp_rw [← cycleSum_def]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcw.le h), hcw, Nat.sub_self, avoidCyclesProb_zero,
        mul_one]
      have hharm_nn : (0 : ℚ) ≤ harmonic k :=
        Nat.rec (motive := fun m ↦ (0 : ℚ) ≤ harmonic m) (by simp [harmonic_zero])
          (fun m ih ↦ by
            rw [harmonic_succ]
            exact add_nonneg ih (inv_nonneg.mpr (Nat.cast_nonneg _))) k
      have hexp1 : 1 ≤ Real.exp (harmonic k : ℝ) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (Rat.cast_nonneg.mpr hharm_nn)
      have hsub_nonneg : 0 ≤ Real.exp (harmonic k : ℝ) - 1 := sub_nonneg.mpr hexp1
      have hfact : (poissonCycleProduct k).real {c} * Real.exp (harmonic k : ℝ) -
            (poissonCycleProduct k).real {c} =
          (Real.exp (harmonic k : ℝ) - 1) * (poissonCycleProduct k).real {c} := by ring
      rw [hfact, abs_of_nonneg (mul_nonneg hsub_nonneg measureReal_nonneg)]
      exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have hF2_set : (F2 : _root_.Set (Fin k → ℕ)) = {c : Fin k → ℕ | cycleSum k c = n} := by
      ext c
      simp only [F2, Finset.mem_coe, Finset.mem_filter, hmem_Fn, _root_.Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
    have hsum_F2 : (∑ c ∈ F2, (poissonCycleProduct k).real {c}) =
        (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = n} := by
      rw [MeasureTheory.sum_measureReal_singleton (μ := poissonCycleProduct k) F2, hF2_set,
        poissonCycleProduct]
    have hlayer_n : (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = n} ≤
        (n : ℝ)⁻¹ * ((M - 1).factorial : ℝ)⁻¹ := by
      have hkn : k ≤ n := by
        have : 1 * k ≤ M * k := Nat.mul_le_mul_right k (by omega)
        omega
      have hrec := mul_poissonCycleMeasure_real_cycleSum_eq k n
      rw [min_eq_left hkn] at hrec
      have hdisj : (Finset.Icc 1 k : _root_.Set ℕ).PairwiseDisjoint
          fun j ↦ {c : Fin k → ℕ | cycleSum k c = n - j} := by
        intro j₁ hj₁ j₂ hj₂ hne
        rw [Function.onFun, _root_.Set.disjoint_left]
        intro c hc₁ hc₂
        have hj₁' := Finset.mem_Icc.mp hj₁
        have hj₂' := Finset.mem_Icc.mp hj₂
        simp only [_root_.Set.mem_ofPred_eq] at hc₁ hc₂
        omega
      have hbi :
          ∑ j ∈ Finset.Icc 1 k,
              (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = n - j} =
            (poissonCycleMeasure k).real (⋃ j ∈ Finset.Icc 1 k,
              {c : Fin k → ℕ | cycleSum k c = n - j}) := by
        refine (MeasureTheory.measureReal_biUnion_finset hdisj
          (fun j _ ↦ (cycleSum_eq_finite k (n - j)).measurableSet)).symm
      have hsub_nk :
          (⋃ j ∈ Finset.Icc 1 k, {c : Fin k → ℕ | cycleSum k c = n - j}) ⊆
            {c : Fin k → ℕ | n - k ≤ cycleSum k c} := by
        intro c hc
        simp only [_root_.Set.mem_iUnion, _root_.Set.mem_ofPred_eq] at hc ⊢
        obtain ⟨j, hj, hcw⟩ := hc
        have hj' := Finset.mem_Icc.mp hj
        omega
      have htail := probReal_poissonCycleProduct_ge_le (n - k) k
      rw [poissonCycleProduct] at htail
      have hdiv_nk : (n - k) / k = M - 1 := by
        refine Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr ?_))
          ((Nat.le_div_iff_mul_le hk).mpr ?_)
        · rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M)]
          have hn_lt' : n < M * k + k := by simpa [Nat.add_mul] using hn_lt
          omega
        · rw [Nat.sub_one_mul]
          omega
      rw [hdiv_nk] at htail
      have hsum_le :
          (n : ℝ) * (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = n} ≤
            ((M - 1).factorial : ℝ)⁻¹ := by
        rw [hrec, hbi]
        exact (measureReal_mono hsub_nk).trans (by simpa [cycleSum_def] using htail)
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      rw [inv_mul_eq_div, le_div_iff₀' hn0]
      nlinarith
    have hexp_le := exp_harmonic_le_three_mul hk
    have hkn_div : (k : ℝ) / (n : ℝ) ≤ (M : ℝ)⁻¹ := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
      rw [div_le_iff₀ hn0, inv_mul_eq_div, le_div_iff₀' hM0]
      exact_mod_cast hM_mul
    have hfac_M : (M.factorial : ℝ) = (M : ℝ) * ((M - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    have hM_mul_fac :
        (M.factorial : ℝ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2).factorial : ℝ) := by
      rw [hfac_M, show M - 1 = (M - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show M - 2 + 1 = M - 1 by omega]
      ring
    have h3_le : (3 : ℝ) ≤ (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM3 : (3 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ M - 1)
      nlinarith
    calc
      ∑ c ∈ F2, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|
          ≤ ∑ c ∈ F2, Real.exp (harmonic k : ℝ) * (poissonCycleProduct k).real {c} :=
            Finset.sum_le_sum hterm2
      _ = Real.exp (harmonic k : ℝ) *
            (poissonCycleMeasure k).real {c : Fin k → ℕ | cycleSum k c = n} := by
            rw [← Finset.mul_sum, hsum_F2]
      _ ≤ (3 * (k : ℝ)) * ((n : ℝ)⁻¹ * ((M - 1).factorial : ℝ)⁻¹) :=
            mul_le_mul hexp_le hlayer_n measureReal_nonneg (by positivity)
      _ = 3 * ((k : ℝ) / (n : ℝ)) * ((M - 1).factorial : ℝ)⁻¹ := by ring
      _ ≤ 3 * (M : ℝ)⁻¹ * ((M - 1).factorial : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkn_div (by positivity))
              (by positivity)
      _ = 3 / (M.factorial : ℝ) := by
            rw [hfac_M]
            have hM0 : (M : ℝ) ≠ 0 := by positivity
            have hf0 : ((M - 1).factorial : ℝ) ≠ 0 := by positivity
            field_simp
      _ ≤ 1 / ((M - 2).factorial : ℝ) := by
            rw [hM_mul_fac, div_le_div_iff₀ (by positivity) hfac_pos, one_mul]
            nlinarith
      _ ≤ 1 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
            rw [one_mul]
            exact div_le_div_of_nonneg_right hpow_ge_one hfac_pos.le
  have hA1 :
      (∑ c ∈ F1, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) ≤
        2 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
    have hterm1 : ∀ c ∈ F1,
        |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}| ≤
          2 * (poissonCycleProduct k).real {c} := by
      intro c hc
      obtain ⟨_, hc_lo, hc_hi⟩ := Finset.mem_filter.mp hc
      rw [cyclePrefixLaw_real_singleton_eq_mul]
      simp_rw [← cycleSum_def]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_hi.le h)]
      have hfactor : Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k ≤ 3 := by
        rcases le_or_gt (n - cycleSum k c) k with hle | hgt
        · rw [avoidCyclesProb_eq_zero_of_pos_of_le (by omega) hle, mul_zero]
          norm_num
        · rw [avoidCyclesProb_eq_inv_of_le_two_mul_add_one hgt (by omega)]
          have hexp_le := exp_harmonic_le_three_mul hk
          have hinv_le : ((n - cycleSum k c : ℕ) : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            exact_mod_cast (by omega : k + 1 ≤ n - cycleSum k c)
          calc
            Real.exp (harmonic k : ℝ) * ((n - cycleSum k c : ℕ) : ℝ)⁻¹
                ≤ (3 * (k : ℝ)) * ((k : ℝ) + 1)⁻¹ :=
                  mul_le_mul hexp_le hinv_le (by positivity) (by positivity)
            _ ≤ (3 * ((k : ℝ) + 1)) * ((k : ℝ) + 1)⁻¹ := by
                  refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 3 := by
                  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
                  field_simp
      have hpos_f : 0 ≤ Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k :=
        mul_nonneg (Real.exp_pos _).le (avoidCyclesProb_nonneg _ _)
      have habs_f : |Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k - 1| ≤ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hmul_abs :
          |(poissonCycleProduct k).real {c} *
              (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k) -
            (poissonCycleProduct k).real {c}| =
            (poissonCycleProduct k).real {c} *
              |Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k - 1| := by
        rw [show (poissonCycleProduct k).real {c} *
              (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k) -
            (poissonCycleProduct k).real {c} =
          (poissonCycleProduct k).real {c} *
            (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k - 1) by ring,
          abs_mul, abs_of_nonneg measureReal_nonneg]
      rw [hmul_abs, mul_comm 2 _]
      exact mul_le_mul_of_nonneg_left habs_f measureReal_nonneg
    have hsum_F1 : (∑ c ∈ F1, (poissonCycleProduct k).real {c}) ≤
        (poissonCycleProduct k).real {c : Fin k → ℕ | n - 2 * k ≤ cycleSum k c} := by
      rw [MeasureTheory.sum_measureReal_singleton (μ := poissonCycleProduct k) F1]
      refine measureReal_mono fun c hc ↦ ?_
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2.1
    have htail1 := probReal_poissonCycleProduct_ge_le (n - 2 * k) k
    simp_rw [← cycleSum_def] at htail1
    have hdiv_n2k : (n - 2 * k) / k = M - 2 := by
      have h2k_le_M : 2 * k ≤ M * k := Nat.mul_le_mul_right k (by omega : 2 ≤ M)
      refine Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr ?_))
        ((Nat.le_div_iff_mul_le hk).mpr ?_)
      · rw [Nat.succ_eq_add_one, show M - 2 + 1 = M - 1 by omega, Nat.sub_one_mul]
        have hn_lt' : n < M * k + k := by simpa [Nat.add_mul] using hn_lt
        have hk_le_M : k ≤ M * k := by simpa using Nat.mul_le_mul_right k (by omega : 1 ≤ M)
        omega
      · rw [Nat.sub_mul]
        omega
    rw [hdiv_n2k] at htail1
    calc
      ∑ c ∈ F1, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|
          ≤ ∑ c ∈ F1, 2 * (poissonCycleProduct k).real {c} := Finset.sum_le_sum hterm1
      _ = 2 * ∑ c ∈ F1, (poissonCycleProduct k).real {c} := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((M - 2).factorial : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (hsum_F1.trans htail1) (by positivity)
      _ = 2 / ((M - 2).factorial : ℝ) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hfac_pos.le
            nlinarith
  have hA0 :
      (∑ c ∈ F0, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) ≤
        6 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
    let J : ℕ → Finset (Fin k → ℕ) := fun j ↦
      F0.filter (fun c ↦ j * k ≤ cycleSum k c ∧ cycleSum k c ≤ (j + 1) * k - 1)
    have hF0_sub : F0 ⊆ (Finset.range (M - 1)).biUnion J := by
      intro c hc
      have hc_lt : cycleSum k c < n - 2 * k := (Finset.mem_filter.mp hc).2
      have hc_lt' : cycleSum k c < (M - 1) * k := by
        rw [Nat.sub_one_mul]
        have hn_lt' : n < M * k + k := by simpa [Nat.add_mul] using hn_lt
        have hk_le_M : k ≤ M * k := by simpa using Nat.mul_le_mul_right k (by omega : 1 ≤ M)
        omega
      have hj_lt : cycleSum k c / k < M - 1 := (Nat.div_lt_iff_lt_mul hk).mpr hc_lt'
      refine Finset.mem_biUnion.mpr ⟨cycleSum k c / k, Finset.mem_range.mpr hj_lt, ?_⟩
      refine Finset.mem_filter.mpr ⟨hc, Nat.div_mul_le_self _ _, ?_⟩
      have hhi : cycleSum k c < (cycleSum k c / k + 1) * k := by
        have h1 := Nat.div_add_mod (cycleSum k c) k
        have h2 := Nat.mod_lt (cycleSum k c) hk
        rw [Nat.add_mul, one_mul, mul_comm k _] at *
        omega
      have hpos_prod : 1 ≤ (cycleSum k c / k + 1) * k := by
        have : 1 * 1 ≤ (cycleSum k c / k + 1) * k := Nat.mul_le_mul (Nat.succ_pos _) hk
        omega
      omega
    have hJ_disj : (Finset.range (M - 1) : _root_.Set ℕ).PairwiseDisjoint J := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc₁ hc₂
      have hc₁' := (Finset.mem_filter.mp hc₁).2
      have hc₂' := (Finset.mem_filter.mp hc₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j₁ + 1) * k ≤ j₂ * k := Nat.mul_le_mul_right k hlt
        have hpos1 : 1 ≤ (j₁ + 1) * k := Nat.mul_pos (Nat.succ_pos j₁) hk
        omega
      · have hle : (j₂ + 1) * k ≤ j₁ * k := Nat.mul_le_mul_right k hgt
        have hpos2 : 1 ≤ (j₂ + 1) * k := Nat.mul_pos (Nat.succ_pos j₂) hk
        omega
    have hsum_A0_le :
        (∑ c ∈ F0, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) ≤
          ∑ j ∈ Finset.range (M - 1),
            ∑ c ∈ J j, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}| := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hF0_sub fun _ _ _ ↦ abs_nonneg _).trans_eq ?_
      exact Finset.sum_biUnion hJ_disj
    have hlayer_bound : ∀ j ∈ Finset.range (M - 1),
        (∑ c ∈ J j, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) ≤
          6 / ((j.factorial : ℝ) * ((M - 2 - j).factorial : ℝ)) := by
      intro j hj
      have hj_le : j ≤ M - 2 := by
        have := Finset.mem_range.mp hj
        omega
      have hterm0 : ∀ c ∈ J j,
          |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}| ≤
            (6 / ((M - 2 - j).factorial : ℝ)) * (poissonCycleProduct k).real {c} := by
        intro c hc
        obtain ⟨hc0, hclo, hchi⟩ := Finset.mem_filter.mp hc
        have hcw_lt : cycleSum k c < n - 2 * k := (Finset.mem_filter.mp hc0).2
        have hn_sub_pos : 1 ≤ n - cycleSum k c := by omega
        have hdiv_ge : M - 2 - j ≤ (n - cycleSum k c - 1) / k := by
          rw [Nat.le_div_iff_mul_le hk]
          have h1 : (j + 1) * k - 1 + 1 = (j + 1) * k := by
            have : 1 ≤ (j + 1) * k := Nat.mul_pos (Nat.succ_pos j) hk
            omega
          have h2 : (M - 2 - j) * k + (j + 1) * k = (M - 1) * k := by
            rw [← Nat.add_mul]
            congr 1
            omega
          have h3 : (M - 1) * k ≤ n - k := by
            rw [Nat.sub_one_mul]
            omega
          omega
        have hrate := abs_exp_harmonic_mul_avoidCyclesProb_sub_one_le (n := n - cycleSum k c)
          (k := k) hn_sub_pos
        have hfac_ge' :
            ((M - 2 - j).factorial : ℝ) ≤ (((n - cycleSum k c - 1) / k).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le hdiv_ge)
        have hrate' :
            |Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k - 1| ≤
              6 / ((M - 2 - j).factorial : ℝ) :=
          hrate.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac_ge')
        rw [cyclePrefixLaw_real_singleton_eq_mul]
        simp_rw [← cycleSum_def]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
        have hmul_abs :
            |(poissonCycleProduct k).real {c} *
                (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k) -
              (poissonCycleProduct k).real {c}| =
              (poissonCycleProduct k).real {c} *
                |Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k - 1| := by
          rw [show (poissonCycleProduct k).real {c} *
                (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k) -
              (poissonCycleProduct k).real {c} =
            (poissonCycleProduct k).real {c} *
              (Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - cycleSum k c) k - 1) by ring,
            abs_mul, abs_of_nonneg measureReal_nonneg]
        rw [hmul_abs, mul_comm (6 / _)]
        exact mul_le_mul_of_nonneg_left hrate' measureReal_nonneg
      have hJ_prob : ∑ c ∈ J j, (poissonCycleProduct k).real {c} ≤ (j.factorial : ℝ)⁻¹ := by
        rw [MeasureTheory.sum_measureReal_singleton (μ := poissonCycleProduct k) (J j)]
        have hmono : (poissonCycleProduct k).real (J j : _root_.Set (Fin k → ℕ)) ≤
            (poissonCycleProduct k).real
              {c : Fin k → ℕ | j * k ≤ cycleSum k c ∧ cycleSum k c ≤ (j + 1) * k - 1} := by
          refine measureReal_mono fun c hc ↦ ?_
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
        have hIcc := sum_poissonCycleProduct_real_weight_Icc_le (j * k) ((j + 1) * k - 1) k
        simp_rw [← cycleSum_def] at hIcc
        rw [Nat.mul_div_left j hk] at hIcc
        exact hmono.trans hIcc
      calc
        ∑ c ∈ J j, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|
            ≤ ∑ c ∈ J j, (6 / ((M - 2 - j).factorial : ℝ)) * (poissonCycleProduct k).real {c} :=
              Finset.sum_le_sum hterm0
        _ = (6 / ((M - 2 - j).factorial : ℝ)) * ∑ c ∈ J j, (poissonCycleProduct k).real {c} :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (6 / ((M - 2 - j).factorial : ℝ)) * (j.factorial : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hJ_prob (by positivity)
        _ = 6 / ((j.factorial : ℝ) * ((M - 2 - j).factorial : ℝ)) := by ring
    have hbinom_sum :
        ∑ j ∈ Finset.range (M - 1), 6 / ((j.factorial : ℝ) * ((M - 2 - j).factorial : ℝ)) =
          6 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
      have hterm_b : ∀ j ∈ Finset.range (M - 1),
          6 / ((j.factorial : ℝ) * ((M - 2 - j).factorial : ℝ)) =
            (6 / ((M - 2).factorial : ℝ)) * (((M - 2).choose j : ℕ) : ℝ) := by
        intro j hj
        have hj_le : j ≤ M - 2 := by
          have := Finset.mem_range.mp hj
          omega
        have hch : (((M - 2).choose j : ℕ) : ℝ) * (j.factorial : ℝ) *
            ((M - 2 - j).factorial : ℝ) = ((M - 2).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
        have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
        have h2 : ((M - 2 - j).factorial : ℝ) ≠ 0 := by positivity
        have h3 : ((M - 2).factorial : ℝ) ≠ 0 := by positivity
        field_simp
        nlinarith
      rw [Finset.sum_congr rfl hterm_b, ← Finset.mul_sum,
        show M - 1 = (M - 2) + 1 by omega]
      have h2pow : ∑ j ∈ Finset.range ((M - 2) + 1), (((M - 2).choose j : ℕ) : ℝ) =
          (2 : ℝ) ^ (M - 2) := by
        exact_mod_cast Nat.sum_range_choose (M - 2)
      rw [h2pow]
      ring
    exact (hsum_A0_le.trans (Finset.sum_le_sum hlayer_bound)).trans_eq hbinom_sum
  calc
    (∑ c ∈ F_n, |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|) +
        ∑' c : ↥(F_n : _root_.Set (Fin k → ℕ))ᶜ,
          |(cyclePrefixLaw n k).real {c.val} - (poissonCycleProduct k).real {c.val}|
        ≤ (6 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) +
            2 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) +
            1 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ)) +
          1 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by
          rw [hsplit_Fn]
          exact add_le_add (add_le_add (add_le_add hA0 hA1) hA2) hA3
    _ = 10 * (2 : ℝ) ^ (M - 2) / ((M - 2).factorial : ℝ) := by ring

/-- Arratia--Tavaré (1992) Theorem 2: the total-variation distance between the joint law of the
first $k$ cycle counts of a uniform random permutation of $n$ elements and the product of $k$
independent $\mathrm{Po}(1/j)$ marginals is bounded above by `poissonCycleTvBound (n / k)`. -/
theorem probTvDist_cyclePrefixLaw_poissonCycleProduct_le (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    probTvDist (cyclePrefixLaw n k) (poissonCycleProduct k) ≤
      poissonCycleTvBound ((n : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, div_zero, poissonCycleTvBound_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    exact probTvDist_le_one _ _
  · have hfloor : Nat.floor ((n : ℝ) / k) = n / k := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    rcases le_or_gt (n / k) 3 with hle | hgt
    · have hbound : poissonCycleTvBound ((n : ℝ) / k) = 1 := by
        rw [poissonCycleTvBound_def]
        split_ifs with h0 hfl
        · rfl
        · rfl
        · exact False.elim (hfl (hfloor ▸ hle))
      rw [hbound]
      exact probTvDist_le_one _ _
    · have hM : 4 ≤ n / k := hgt
      have hx_pos : 0 < (n : ℝ) / k := by
        have hn4 : 4 ≤ n := by
          have : 4 * 1 ≤ (n / k) * k := Nat.mul_le_mul hM hk
          exact this.trans (Nat.div_mul_le_self n k)
        positivity
      have hbound : poissonCycleTvBound ((n : ℝ) / k) =
          min 1 (16 * (2 : ℝ) ^ (n / k - 2) / (((n / k - 2).factorial : ℝ))) := by
        rw [poissonCycleTvBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx_pos)),
          ite_eq_right_iff.mpr (by rw [hfloor]; omega), hfloor]
      rw [hbound]
      refine le_min (probTvDist_le_one _ _) ?_
      rw [probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton]
      have htv := tvDist_cyclePrefixLaw_le_of_four_le hk hM
      calc
        (1 / 2 : ℝ) * ∑' c : Fin k → ℕ,
            |(cyclePrefixLaw n k).real {c} - (poissonCycleProduct k).real {c}|
            ≤ (1 / 2 : ℝ) * (10 * (2 : ℝ) ^ (n / k - 2) / (((n / k - 2).factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left htv (by norm_num)
        _ = 5 * (2 : ℝ) ^ (n / k - 2) / (((n / k - 2).factorial : ℝ)) := by ring
        _ ≤ 16 * (2 : ℝ) ^ (n / k - 2) / (((n / k - 2).factorial : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
              have hp : 0 ≤ (2 : ℝ) ^ (n / k - 2) := by positivity
              nlinarith

private lemma prod_Icc_one_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, j = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma factorial_ge_div_pow (m : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ((m : ℝ) / (K : ℝ)) ^ (m - m / K) ≤ (m.factorial : ℝ) := by
  have hsub : Finset.Icc (m / K + 1) m ⊆ Finset.Icc 1 m := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hj'.1), hj'.2⟩
  have hprod1 :
      ∏ _j ∈ Finset.Icc (m / K + 1) m, ((m : ℝ) / (K : ℝ)) ≤
        ∏ j ∈ Finset.Icc (m / K + 1) m, (j : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hm_lt : m < (m / K + 1) * K := by
      set q := m / K
      have h1 : K * q + m % K = m := Nat.div_add_mod m K
      have h2 : m % K < K := Nat.mod_lt m hK
      have h3 : q * K + K = (q + 1) * K := by ring
      have h4 : K * q = q * K := Nat.mul_comm K q
      omega
    have hm_ltR : (m : ℝ) < ((m / K + 1 : ℕ) : ℝ) * (K : ℝ) := by exact_mod_cast hm_lt
    have hdiv_lt : (m : ℝ) / (K : ℝ) ≤ ((m / K + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hm_ltR.le
    exact hdiv_lt.trans (by exact_mod_cast hj'.1)
  have hprod2_nat :
      ∏ j ∈ Finset.Icc (m / K + 1) m, j ≤ ∏ j ∈ Finset.Icc 1 m, j :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun j hj _ ↦ (Finset.mem_Icc.mp hj).1
  have hprod2 :
      ∏ j ∈ Finset.Icc (m / K + 1) m, (j : ℝ) ≤ (m.factorial : ℝ) := by
    rw [← prod_Icc_one_eq_factorial m, ← Nat.cast_prod]
    exact Nat.cast_le.mpr hprod2_nat
  rw [Finset.prod_const, Nat.card_Icc, show m + 1 - (m / K + 1) = m - m / K by omega] at hprod1
  exact hprod1.trans hprod2

private lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (by omega) m))

private lemma sixteen_mul_two_pow_lt_factorial {m : ℕ} (hm : 7 ≤ m) :
    16 * (2 : ℝ) ^ m < (m.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    have hnonneg : (0 : ℝ) ≤ 16 * (2 : ℝ) ^ m := by positivity
    nlinarith

/-- Logarithmic asymptotics of the Arratia--Tavaré total-variation bound:
$\lim_{x \to \infty} \frac{\log \mathrm{poissonCycleTvBound}(x)}{x \log x} = -1$. -/
theorem tendsto_log_poissonCycleTvBound_div :
    Tendsto (fun x : ℝ ↦ Real.log (poissonCycleTvBound x) / (x * Real.log x)) atTop (𝓝 (-1)) := by
  let m : ℝ → ℕ := fun x ↦ Nat.floor x - 2
  have hm_props : ∀ x : ℝ, 9 ≤ x →
      7 ≤ m x ∧ x / 2 ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ x ∧ x - 3 ≤ (m x : ℝ) := by
    intro x hx
    have hfl_ge : 9 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
    have hfl_lt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hm_eq : (m x : ℝ) = (Nat.floor x : ℝ) - 2 := by
      dsimp only [m]
      rw [Nat.cast_sub (by omega : 2 ≤ Nat.floor x)]
      norm_num
    refine ⟨by dsimp only [m]; omega, ?_, ?_, ?_⟩ <;> linarith
  have hm_ge : ∀ᶠ x : ℝ in atTop, 7 ≤ m x ∧ 9 ≤ x :=
    (eventually_ge_atTop (9 : ℝ)).mono fun x hx ↦ ⟨(hm_props x hx).1, hx⟩
  have hm_div_x : Tendsto (fun x : ℝ ↦ (m x : ℝ) / x) atTop (𝓝 1) := by
    have h_ev : ∀ᶠ x : ℝ in atTop, 1 - 3 / x ≤ (m x : ℝ) / x ∧ (m x : ℝ) / x ≤ 1 := by
      refine (eventually_ge_atTop (9 : ℝ)).mono fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith
      obtain ⟨_, _, hm_le, hm_sub⟩ := hm_props x hx
      refine ⟨?_, (div_le_one hx0).mpr hm_le⟩
      have hsub_div : 1 - 3 / x = (x - 3) / x := by field_simp [hx0.ne']
      rw [hsub_div]
      exact div_le_div_of_nonneg_right hm_sub hx0.le
    have hlo : Tendsto (fun x : ℝ ↦ 1 - 3 / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
  have hlog_m_div : Tendsto (fun x : ℝ ↦ Real.log (m x : ℝ) / Real.log x) atTop (𝓝 1) := by
    have h_ev : ∀ᶠ x : ℝ in atTop,
        1 - Real.log 2 / Real.log x ≤ Real.log (m x : ℝ) / Real.log x ∧
          Real.log (m x : ℝ) / Real.log x ≤ 1 := by
      refine (eventually_ge_atTop (9 : ℝ)).mono fun x hx ↦ ?_
      obtain ⟨hm7, hx_half, hm_le_x, _⟩ := hm_props x hx
      have hm_pos : (0 : ℝ) < (m x : ℝ) := by positivity
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hlog_lo : Real.log x - Real.log 2 ≤ Real.log (m x : ℝ) := by
        rw [← Real.log_div (by linarith) (by norm_num)]
        exact Real.log_le_log (by linarith) hx_half
      refine ⟨?_, (div_le_one hlogx_pos).mpr (Real.log_le_log hm_pos hm_le_x)⟩
      rw [← div_self hlogx_pos.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hlog_lo hlogx_pos.le
    have hlo : Tendsto (fun x : ℝ ↦ 1 - Real.log 2 / Real.log x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
  have hlog_fac :
      Tendsto (fun x : ℝ ↦ Real.log ((m x).factorial : ℝ) / (x * Real.log x)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
    let K := max K₀ 2
    have hK_pos : 1 ≤ K := by omega
    have hK_gt : 2 / ε < (K : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_left K₀ 2)
    have hinvK : (1 : ℝ) / (K : ℝ) < ε / 2 := by
      have h1 : 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlim_lo :
        Tendsto (fun x : ℝ ↦
            (1 - 1 / (K : ℝ)) * ((m x : ℝ) / x) *
              ((Real.log (m x : ℝ) - Real.log (K : ℝ)) / Real.log x))
          atTop (𝓝 (1 - 1 / (K : ℝ))) := by
      have hlogK_div : Tendsto (fun x : ℝ ↦ Real.log (K : ℝ) / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have hlog_ratio :
          Tendsto (fun x : ℝ ↦ (Real.log (m x : ℝ) - Real.log (K : ℝ)) / Real.log x)
            atTop (𝓝 1) := by
        have heq : (fun x : ℝ ↦ (Real.log (m x : ℝ) - Real.log (K : ℝ)) / Real.log x) =
            fun x ↦ Real.log (m x : ℝ) / Real.log x - Real.log (K : ℝ) / Real.log x := by
          ext x; ring
        rw [heq]
        simpa using hlog_m_div.sub hlogK_div
      simpa using ((tendsto_const_nhds.mul hm_div_x).mul hlog_ratio)
    have h_ev_lo := hlim_lo.eventually (lt_mem_nhds (by linarith : 1 - ε < 1 - 1 / (K : ℝ)))
    have h_ev_bound : ∀ᶠ x : ℝ in atTop, max 9 ((K : ℝ) + 3) ≤ x := eventually_ge_atTop _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_ev_lo.and h_ev_bound)
    refine ⟨N, fun x hx ↦ ?_⟩
    obtain ⟨hlo_x, hx_ge⟩ := hN x hx
    have hx9 : 9 ≤ x := (le_max_left _ _).trans hx_ge
    have hxK : (K : ℝ) + 3 ≤ x := (le_max_right _ _).trans hx_ge
    obtain ⟨hm7, _, hm_le_x, hm_sub⟩ := hm_props x hx9
    have hm_ge_K : K ≤ m x := by
      by_contra hlt
      have hlt' : (m x : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : m x < K)
      linarith
    have hm_pos : (0 : ℝ) < (m x : ℝ) := by positivity
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden_pos : 0 < x * Real.log x := mul_pos (by linarith) hlogx_pos
    have hfac_hi : Real.log ((m x).factorial : ℝ) / (x * Real.log x) ≤ 1 := by
      have hfac_pow : ((m x).factorial : ℝ) ≤ (m x : ℝ) ^ (m x) := by
        exact_mod_cast factorial_le_pow_self (m x)
      have hlog_le : Real.log ((m x).factorial : ℝ) ≤ (m x : ℝ) * Real.log (m x : ℝ) := by
        calc
          Real.log ((m x).factorial : ℝ)
              ≤ Real.log ((m x : ℝ) ^ (m x)) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac_pow
          _ = (m x : ℝ) * Real.log (m x : ℝ) := Real.log_pow _ _
      have hlog_m_le : Real.log (m x : ℝ) ≤ Real.log x := Real.log_le_log hm_pos hm_le_x
      have hm_ge_one : (1 : ℝ) ≤ (m x : ℝ) := by exact_mod_cast (by omega : 1 ≤ m x)
      have hprod_le : (m x : ℝ) * Real.log (m x : ℝ) ≤ x * Real.log x :=
        mul_le_mul hm_le_x hlog_m_le (Real.log_nonneg hm_ge_one) (by linarith)
      exact (div_le_one hden_pos).mpr (hlog_le.trans hprod_le)
    have hfac_lo : 1 - ε < Real.log ((m x).factorial : ℝ) / (x * Real.log x) := by
      have hpow_le := factorial_ge_div_pow (m x) hK_pos
      have hdiv_pos : 0 < (m x : ℝ) / (K : ℝ) := by positivity
      have hlog_ge : ((m x - m x / K : ℕ) : ℝ) * (Real.log (m x : ℝ) - Real.log (K : ℝ)) ≤
          Real.log ((m x).factorial : ℝ) := by
        have h1 := Real.log_le_log (pow_pos hdiv_pos _) hpow_le
        rw [Real.log_pow, Real.log_div hm_pos.ne' (by positivity)] at h1
        exact h1
      have hsub_ge : (1 - 1 / (K : ℝ)) * (m x : ℝ) ≤ ((m x - m x / K : ℕ) : ℝ) := by
        have hdiv_mul : (m x / K : ℕ) * K ≤ m x := Nat.div_mul_le_self _ _
        have hdiv_mulR : ((m x / K : ℕ) : ℝ) * (K : ℝ) ≤ (m x : ℝ) := by exact_mod_cast hdiv_mul
        have hdiv_leR : ((m x / K : ℕ) : ℝ) ≤ (m x : ℝ) / (K : ℝ) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < K)).mpr hdiv_mulR
        rw [Nat.cast_sub (Nat.div_le_self _ _)]
        linarith [show (1 - 1 / (K : ℝ)) * (m x : ℝ) = (m x : ℝ) - (m x : ℝ) / (K : ℝ) by ring]
      have hlog_diff_nonneg : 0 ≤ Real.log (m x : ℝ) - Real.log (K : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hm_ge_K))
      have hmul_lo :
          (1 - 1 / (K : ℝ)) * (m x : ℝ) * (Real.log (m x : ℝ) - Real.log (K : ℝ)) ≤
            Real.log ((m x).factorial : ℝ) :=
        (mul_le_mul_of_nonneg_right hsub_ge hlog_diff_nonneg).trans hlog_ge
      have hratio_eq :
          (1 - 1 / (K : ℝ)) * ((m x : ℝ) / x) *
              ((Real.log (m x : ℝ) - Real.log (K : ℝ)) / Real.log x) =
            ((1 - 1 / (K : ℝ)) * (m x : ℝ) * (Real.log (m x : ℝ) - Real.log (K : ℝ))) /
              (x * Real.log x) := by
        ring
      have hdiv_lo := div_le_div_of_nonneg_right hmul_lo hden_pos.le
      rw [← hratio_eq] at hdiv_lo
      exact hlo_x.trans_le hdiv_lo
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have h_ev_eq : ∀ᶠ x : ℝ in atTop,
      Real.log (poissonCycleTvBound x) / (x * Real.log x) =
        Real.log 16 / (x * Real.log x) +
          ((m x : ℝ) / x) * (Real.log 2 / Real.log x) -
          Real.log ((m x).factorial : ℝ) / (x * Real.log x) := by
    refine hm_ge.mono fun x ⟨hm7, hx9⟩ ↦ ?_
    have hfl_ge : 9 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
    have hx0 : ¬ x ≤ 0 := by linarith
    have hfl3 : ¬ Nat.floor x ≤ 3 := by omega
    have hlt1 : 16 * (2 : ℝ) ^ (m x) / ((m x).factorial : ℝ) ≤ 1 := by
      have h16 := (sixteen_mul_two_pow_lt_factorial hm7).le
      exact (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr h16
    have hbound_eq : poissonCycleTvBound x = 16 * (2 : ℝ) ^ (m x) / ((m x).factorial : ℝ) := by
      rw [poissonCycleTvBound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hfl3)]
      exact min_eq_right hlt1
    rw [hbound_eq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    ring
  have h16 : Tendsto (fun x : ℝ ↦ Real.log 16 / (x * Real.log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  have h2 : Tendsto (fun x : ℝ ↦ ((m x : ℝ) / x) * (Real.log 2 / Real.log x)) atTop (𝓝 0) := by
    simpa using hm_div_x.mul (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hlim : Tendsto
      (fun x : ℝ ↦
        Real.log 16 / (x * Real.log x) +
          ((m x : ℝ) / x) * (Real.log 2 / Real.log x) -
          Real.log ((m x).factorial : ℝ) / (x * Real.log x))
      atTop (𝓝 (-1)) := by
    simpa using (h16.add h2).sub hlog_fac
  exact Tendsto.congr' (EventuallyEq.symm h_ev_eq) hlim

end ArratiaTavareTheorem

section Witnesses

/-- At $x = 0$, the Arratia--Tavaré envelope equals $1$. -/
theorem poissonCycleTvBound_zero : poissonCycleTvBound 0 = 1 := by
  rw [poissonCycleTvBound_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]

/-- At $x = 10$, the Arratia--Tavaré envelope is strictly less than $1$. -/
theorem poissonCycleTvBound_ten_lt_one : poissonCycleTvBound 10 < 1 := by
  have hfl : Nat.floor (10 : ℝ) = 10 := Nat.floor_ofNat (n := 10)
  rw [poissonCycleTvBound_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
    ite_eq_right_iff.mpr (by rw [hfl]; norm_num), hfl]
  norm_num [Nat.factorial]

/-- For $n = 2$ and $k = 1$, `cyclePrefixLaw 2 1` (under the discrete $\sigma$-algebra on
`Perm (Fin 2)`) differs strictly from `poissonCycleProduct 1` in total variation distance. -/
theorem probTvDist_cyclePrefixLaw_two_one_pos :
    0 < probTvDist (@cyclePrefixLaw 2 1 ⊤) (poissonCycleProduct 1) := by
  let _ : MeasurableSpace (Perm (Fin 2)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  have hbound := abs_measureReal_sub_le_probTvDist (cyclePrefixLaw 2 1) (poissonCycleProduct 1)
    (measurableSet_singleton (0 : Fin 1 → ℕ))
  have hcyc : (cyclePrefixLaw 2 1).real {(0 : Fin 1 → ℕ)} = 1 / 2 := by
    rw [cyclePrefixLaw_real_singleton]
    have hS : ∑ i : Fin 1, (i.val + 1) * (0 : Fin 1 → ℕ) i = 0 := by simp
    rw [hS, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le 2) h), Nat.sub_zero,
      avoidCyclesProb_eq_inv_of_le_two_mul_add_one (m := 2) (k := 1) (by omega) (by omega)]
    norm_num
  have hpois : (poissonCycleProduct 1).real {(0 : Fin 1 → ℕ)} = Real.exp (-1) := by
    rw [poissonCycleProduct_real_singleton_eq]
    simp [harmonic_succ, harmonic_zero]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h2lt
  rw [hcyc, hpois] at hbound
  have hpos : 0 < 1 / 2 - Real.exp (-1) := sub_pos.mpr hexp_lt
  exact hpos.trans_le ((le_abs_self _).trans hbound)

end Witnesses

end Equiv.Perm
