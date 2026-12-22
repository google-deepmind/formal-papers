module

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Kernel.PMF

import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Embedded Departure-Epoch Markov Chain of the $M/D/1$ Queue with General Batch Wakeup

Discrete-time single-server $M/D/1$ queue on $\mathbb{N}$ with deterministic service duration,
Poisson arrivals per slot of mean $r \in \mathbb{R}_{\ge 0}$, and general initial batch-wakeup
distribution $\nu$ supported on $\mathbb{N}_{\ge 1}$ ($\nu(\{0\}) = 0$):

1. **Transition step, matrix, PMF, and Markov kernel**: `batchWakeupMD1Step`,
   `batchWakeupMD1Trans`, `batchWakeupMD1PMF`, `batchWakeupMD1Kernel`, and the product-measure
   pushforward representation `batchWakeupMD1Kernel_apply_eq_map_prod`.
2. **Irreducibility, Foster drift, and unique stationary law**: `isIrreducible_batchWakeupMD1Kernel`
   ($r > 0$), positive recurrence `isPositiveRecurrent_batchWakeupMD1Kernel`, and unique stationary
   probability measure `batchWakeupMD1Stationary` ($0 < r < 1$, finite first wakeup moment).
3. **PGF functional equation and empty-system probability**: `pgf_batchWakeupMD1Stationary_mul_eq`
   on $[-1, 1]$, integrability of the stationary queue length under finite second wakeup moment,
   `batchWakeupMD1Stationary_real_singleton_zero`, and `pgf_batchWakeupMD1Stationary_eq`.
4. **Stationary mean queue length**: `batchWakeupMD1MeanQueueLength` and its exact proof
   `integral_natCast_batchWakeupMD1Stationary` under finite third wakeup moment.

## Main declarations

- **Kernel & step**: `batchWakeupMD1Step`, `batchWakeupMD1Trans`, `batchWakeupMD1PMF`,
  `batchWakeupMD1Kernel`, `isMarkovKernel_batchWakeupMD1Kernel`,
  `batchWakeupMD1Kernel_apply_eq_map_prod`.
- **Ergodicity**: `isIrreducible_batchWakeupMD1Kernel`, `isPositiveRecurrent_batchWakeupMD1Kernel`,
  `existsUnique_invariant_probabilityMeasure_batchWakeupMD1Kernel`, `batchWakeupMD1Stationary`,
  `isProbabilityMeasure_batchWakeupMD1Stationary`, `invariant_batchWakeupMD1Stationary`,
  `eq_batchWakeupMD1Stationary_of_invariant`.
- **PGF & boundary mass**: `pgf_batchWakeupMD1Kernel_succ`, `mul_pgf_batchWakeupMD1Kernel_zero`,
  `pgf_batchWakeupMD1Stationary_mul_eq`, `integrable_natCast_batchWakeupMD1Stationary`,
  `batchWakeupMD1Stationary_real_singleton_zero`, `pgf_batchWakeupMD1Stationary_eq`.
- **Mean queue length**: `batchWakeupMD1MeanQueueLength`, `batchWakeupMD1MeanQueueLength_dirac_one`,
  `integrable_sq_natCast_batchWakeupMD1Stationary`, `integral_natCast_batchWakeupMD1Stationary`.

## References

* Zhengru Fang, Jingjing Wang, Yong Ren, Zhu Han, H. Vincent Poor, et al., *Age of Information
  in Energy Harvesting Aided Massive Multiple Access Networks*, arXiv:2112.12326 (2021) (source
  licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Transition Step, Transition Probabilities, PMF, and Markov Kernel -/

/-- One-step departure-epoch queue-length update: from state `n`, with wakeup batch size `b`
(used when `n = 0`) and `a` Poisson arrivals during service, the post-departure queue length is
`(if n = 0 then b - 1 else n - 1) + a`. -/
def batchWakeupMD1Step (n b a : ℕ) : ℕ := (if n = 0 then b - 1 else n - 1) + a

/-- Definitional expansion of `ProbabilityTheory.batchWakeupMD1Step`. -/
theorem batchWakeupMD1Step_def (n b a : ℕ) :
    batchWakeupMD1Step n b a = (if n = 0 then b - 1 else n - 1) + a := by rfl

/-- Evaluation of `batchWakeupMD1Step` from the empty state `0`. -/
@[simp, grind =]
theorem batchWakeupMD1Step_zero (b a : ℕ) : batchWakeupMD1Step 0 b a = b - 1 + a := by rfl

/-- Evaluation of `batchWakeupMD1Step` from a positive state `m + 1`. -/
@[simp, grind =]
theorem batchWakeupMD1Step_succ (m b a : ℕ) : batchWakeupMD1Step (m + 1) b a = m + a := by rfl

/-- One-step transition probabilities of the embedded departure-epoch $M/D/1$ Markov chain with
mean arrivals `r` per service slot and initial batch-wakeup measure `ν`. -/
noncomputable def batchWakeupMD1Trans (r : ℝ≥0) (ν : Measure ℕ) (n k : ℕ) : ℝ :=
  match n with
  | 0 => ∑ b ∈ Finset.Icc 1 (k + 1), ν.real {b} * (poissonMeasure r).real {k + 1 - b}
  | m + 1 => if k < m then 0 else (poissonMeasure r).real {k - m}

/-- Definitional expansion of `ProbabilityTheory.batchWakeupMD1Trans`. -/
theorem batchWakeupMD1Trans_def (r : ℝ≥0) (ν : Measure ℕ) (n k : ℕ) :
    batchWakeupMD1Trans r ν n k = match n with
      | 0 => ∑ b ∈ Finset.Icc 1 (k + 1), ν.real {b} * (poissonMeasure r).real {k + 1 - b}
      | m + 1 => if k < m then 0 else (poissonMeasure r).real {k - m} := by rfl

/-- Transition probability from state `0` to state `k`. -/
@[simp, grind =]
theorem batchWakeupMD1Trans_zero (r : ℝ≥0) (ν : Measure ℕ) (k : ℕ) :
    batchWakeupMD1Trans r ν 0 k =
      ∑ b ∈ Finset.Icc 1 (k + 1), ν.real {b} * (poissonMeasure r).real {k + 1 - b} := by rfl

/-- Transition probability from state `m + 1` to state `k`. -/
@[simp, grind =]
theorem batchWakeupMD1Trans_succ (r : ℝ≥0) (ν : Measure ℕ) (m k : ℕ) :
    batchWakeupMD1Trans r ν (m + 1) k =
      if k < m then 0 else (poissonMeasure r).real {k - m} := by rfl

/-- Every transition probability `batchWakeupMD1Trans r ν n k` is nonnegative. -/
theorem batchWakeupMD1Trans_nonneg (r : ℝ≥0) (ν : Measure ℕ) (n k : ℕ) :
    0 ≤ batchWakeupMD1Trans r ν n k := by
  cases n with
  | zero =>
    rw [batchWakeupMD1Trans_zero]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  | succ m =>
    rw [batchWakeupMD1Trans_succ]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

private lemma hasSum_poissonMeasure_real (r : ℝ≥0) :
    HasSum (fun a : ℕ ↦ (poissonMeasure r).real {a}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

private lemma tsum_singleton_eq_one (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∑' b : ℕ, ν {b} = 1 := by
  simpa only [Set.indicator_univ, measure_univ] using
    Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ

private lemma hasSum_succ_real_of_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) :
    HasSum (fun c : ℕ ↦ ν.real {c + 1}) 1 := by
  have h1 := tsum_singleton_eq_one ν
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  have hts : ∑' b : ℕ, ν.real {b} = 1 := by
    refine ENNReal.ofReal_eq_one.mp ?_; simp_rw [Measure.real_def]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hs]
    exact (tsum_congr fun b ↦ ENNReal.ofReal_toReal (measure_ne_top ν {b})).trans h1
  rw [hasSum_nat_add_iff (f := fun b : ℕ ↦ ν.real {b}) 1, Finset.sum_range_one]
  simpa [Measure.real_def, hν0] using (hts ▸ hs.hasSum : HasSum (fun b : ℕ ↦ ν.real {b}) 1)

private lemma hasSum_ennreal_ofReal {f : ℕ → ℝ} {a : ℝ} (hnn : ∀ n : ℕ, 0 ≤ f n) (hf : HasSum f a) :
    HasSum (fun n : ℕ ↦ ENNReal.ofReal (f n)) (ENNReal.ofReal a) := by
  simp_rw [ENNReal.ofReal]; rw [ENNReal.hasSum_coe, NNReal.hasSum_iff_tendsto_nat]
  have hsum_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (f n).toNNReal) =
      fun N : ℕ ↦ (∑ n ∈ Finset.range N, f n).toNNReal := by
    ext N; rw [← Real.toNNReal_sum_of_nonneg fun n _ ↦ hnn n]
  rw [hsum_eq]; exact continuous_real_toNNReal.continuousAt.tendsto.comp hf.tendsto_sum_nat

private lemma batchWakeupMD1Trans_zero_eq_antidiagonal (r : ℝ≥0) (ν : Measure ℕ) (k : ℕ) :
    batchWakeupMD1Trans r ν 0 k =
      ∑ p ∈ Finset.antidiagonal k, ν.real {p.1 + 1} * (poissonMeasure r).real {p.2} := by
  have himg : Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).image (· + 1) := by
    ext b; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨b - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [batchWakeupMD1Trans_zero, himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun c _ ↦ by congr 3; omega

/-- Each row `batchWakeupMD1Trans r ν n` sums to `1` when `ν` is a probability measure with
`ν {0} = 0`. -/
theorem hasSum_batchWakeupMD1Trans (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (n : ℕ) : HasSum (batchWakeupMD1Trans r ν n) 1 := by
  cases n with
  | zero =>
    rw [funext (batchWakeupMD1Trans_zero_eq_antidiagonal r ν), hasSum_iff_tendsto_nat_of_nonneg
      (f := fun k : ℕ ↦
        ∑ p ∈ Finset.antidiagonal k, ν.real {p.1 + 1} * (poissonMeasure r).real {p.2})
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    set u : ℕ → ℝ := fun b ↦ ν.real {b + 1}
    set v : ℕ → ℝ := fun a ↦ (poissonMeasure r).real {a}
    have hpart (N : ℕ) :
        (∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k, u p.1 * v p.2) =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N),
            u p.1 * v p.2 := by
      have hbi : (Finset.range N).biUnion Finset.antidiagonal =
          (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N) := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
          Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨_, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩, fun ⟨_, h⟩ ↦ ⟨p.1 + p.2, h, rfl⟩⟩
      rw [← hbi, Finset.sum_biUnion]
      intro _ _ _ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
      rw [Finset.mem_antidiagonal] at hp1 hp2; exact hne (hp1.symm.trans hp2)
    have hupper (N : ℕ) : (∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k, u p.1 * v p.2) ≤
        (∑ b ∈ Finset.range N, u b) * (∑ a ∈ Finset.range N, v a) := by
      rw [hpart N, Finset.sum_mul_sum, ← Finset.sum_product (f := fun p : ℕ × ℕ ↦ u p.1 * v p.2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hlower (N : ℕ) : (∑ b ∈ Finset.range (N / 2), u b) * (∑ a ∈ Finset.range (N / 2), v a) ≤
        ∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k, u p.1 * v p.2 := by
      rw [hpart N, Finset.sum_mul_sum, ← Finset.sum_product (f := fun p : ℕ × ℕ ↦ u p.1 * v p.2)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
        fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hlim_hi : Tendsto (fun N : ℕ ↦ (∑ b ∈ Finset.range N, u b) * (∑ a ∈ Finset.range N, v a))
        atTop (𝓝 1) := by
      simpa only [mul_one] using
        (hasSum_succ_real_of_zero hν0).tendsto_sum_nat.mul
          (hasSum_poissonMeasure_real r).tendsto_sum_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hlim_hi.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun _ hn ↦ by omega⟩))
      hlim_hi hlower hupper
  | succ m =>
    have hshift : HasSum (fun k : ℕ ↦ batchWakeupMD1Trans r ν (m + 1) (k + m)) 1 := by
      have heq : (fun k : ℕ ↦ batchWakeupMD1Trans r ν (m + 1) (k + m)) =
          fun k : ℕ ↦ (poissonMeasure r).real {k} := by
        ext k; rw [batchWakeupMD1Trans_succ, ite_eq_right (fun hlt ↦ by omega), Nat.add_sub_cancel]
      exact heq ▸ hasSum_poissonMeasure_real r
    have h1 := (hasSum_nat_add_iff (f := batchWakeupMD1Trans r ν (m + 1)) m).mp hshift
    have hpre : ∑ i ∈ Finset.range m, batchWakeupMD1Trans r ν (m + 1) i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_range] at hi; rw [batchWakeupMD1Trans_succ, ite_eq_left hi]
    rwa [hpre, add_zero] at h1

/-- Row probability mass function `batchWakeupMD1PMF r ν hν0 n : PMF ℕ` at state `n`. -/
noncomputable def batchWakeupMD1PMF (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (n : ℕ) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (batchWakeupMD1Trans r ν n k), by
    simpa only [ENNReal.ofReal_one] using
      hasSum_ennreal_ofReal (batchWakeupMD1Trans_nonneg r ν n)
        (hasSum_batchWakeupMD1Trans r ν hν0 n)⟩

/-- Definitional expansion of `ProbabilityTheory.batchWakeupMD1PMF`. -/
theorem batchWakeupMD1PMF_def (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (n : ℕ) :
    batchWakeupMD1PMF r ν hν0 n =
      ⟨fun k ↦ ENNReal.ofReal (batchWakeupMD1Trans r ν n k), by
        simpa only [ENNReal.ofReal_one] using
          hasSum_ennreal_ofReal (batchWakeupMD1Trans_nonneg r ν n)
            (hasSum_batchWakeupMD1Trans r ν hν0 n)⟩ := by rfl

/-- Evaluation of `batchWakeupMD1PMF` at `k`. -/
@[simp, grind =]
theorem batchWakeupMD1PMF_apply (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (n k : ℕ) :
    batchWakeupMD1PMF r ν hν0 n k = ENNReal.ofReal (batchWakeupMD1Trans r ν n k) := by rfl

/-- Embedded departure-epoch Markov kernel `batchWakeupMD1Kernel r ν : Kernel ℕ ℕ` constructed via
`ProbabilityTheory.Kernel.ofPMF` when `ν` is a probability measure with `ν {0} = 0` (and `0`
otherwise). -/
noncomputable def batchWakeupMD1Kernel (r : ℝ≥0) (ν : Measure ℕ) : Kernel ℕ ℕ := by
  classical
  exact if h : IsProbabilityMeasure ν ∧ ν {0} = 0 then
    Kernel.ofPMF (@batchWakeupMD1PMF r ν h.1 h.2)
  else 0

/-- Under `[IsProbabilityMeasure ν]` and `ν {0} = 0`, `batchWakeupMD1Kernel r ν` equals
`Kernel.ofPMF (batchWakeupMD1PMF r ν hν0)`. -/
theorem batchWakeupMD1Kernel_eq_ofPMF (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) :
    batchWakeupMD1Kernel r ν = Kernel.ofPMF (batchWakeupMD1PMF r ν hν0) := by
  classical
  have hcond : IsProbabilityMeasure ν ∧ ν {0} = 0 := ⟨‹_›, hν0⟩
  dsimp only [batchWakeupMD1Kernel]; split_ifs; rfl

/-- `batchWakeupMD1Kernel r ν` is a Markov kernel whenever `ν` is a probability measure with
`ν {0} = 0`. -/
theorem isMarkovKernel_batchWakeupMD1Kernel (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) :
    IsMarkovKernel (batchWakeupMD1Kernel r ν) := by
  rw [batchWakeupMD1Kernel_eq_ofPMF r ν hν0]; infer_instance

/-- Singleton transition mass of `batchWakeupMD1Kernel r ν` from state `n` to state `k`. -/
@[simp, grind =]
theorem batchWakeupMD1Kernel_apply_singleton (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (n k : ℕ) :
    batchWakeupMD1Kernel r ν n {k} = ENNReal.ofReal (batchWakeupMD1Trans r ν n k) := by
  rw [batchWakeupMD1Kernel_eq_ofPMF r ν hν0, Kernel.ofPMF_apply_singleton, batchWakeupMD1PMF_apply]

/-- Singleton transition mass of `batchWakeupMD1Kernel r ν` from state `0` to state `k`. -/
theorem batchWakeupMD1Kernel_apply_singleton_zero (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (k : ℕ) :
    batchWakeupMD1Kernel r ν 0 {k} =
      ENNReal.ofReal
        (∑ b ∈ Finset.Icc 1 (k + 1), ν.real {b} * (poissonMeasure r).real {k + 1 - b}) := by
  rw [batchWakeupMD1Kernel_apply_singleton r ν hν0, batchWakeupMD1Trans_zero]

/-- Singleton transition mass of `batchWakeupMD1Kernel r ν` from state `m + 1` to state `k`. -/
theorem batchWakeupMD1Kernel_apply_singleton_succ (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (m k : ℕ) :
    batchWakeupMD1Kernel r ν (m + 1) {k} =
      ENNReal.ofReal (if k < m then 0 else (poissonMeasure r).real {k - m}) := by
  rw [batchWakeupMD1Kernel_apply_singleton r ν hν0, batchWakeupMD1Trans_succ]

/-- **Product-measure pushforward law:** starting from state `n`, the one-step transition law
`batchWakeupMD1Kernel r ν n` coincides with the pushforward of `ν.prod (poissonMeasure r)` along
`(b, a) ↦ batchWakeupMD1Step n b a`. -/
theorem batchWakeupMD1Kernel_apply_eq_map_prod (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (n : ℕ) :
    batchWakeupMD1Kernel r ν n =
      (ν.prod (poissonMeasure r)).map (fun p ↦ batchWakeupMD1Step n p.1 p.2) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
    Measure.prod_apply ((measurableSet_singleton k).preimage (measurable_of_countable _)),
    lintegral_countable']
  simp_rw [mul_comm _ (ν _)]
  let pre (m b : ℕ) : Set ℕ :=
    (Prod.mk b) ⁻¹' ((fun p : ℕ × ℕ ↦ batchWakeupMD1Step m p.1 p.2) ⁻¹' {k})
  cases n with
  | zero =>
    rw [batchWakeupMD1Kernel_apply_singleton_zero r ν hν0 k,
      ENNReal.ofReal_sum_of_nonneg (s := Finset.Icc 1 (k + 1))
        (f := fun b ↦ ν.real {b} * (poissonMeasure r).real {k + 1 - b})
        fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    have hterm (b : ℕ) : ν {b} * poissonMeasure r (pre 0 b) =
        if b ∈ Finset.Icc 1 (k + 1) then
          ENNReal.ofReal (ν.real {b} * (poissonMeasure r).real {k + 1 - b})
        else 0 := by
      by_cases hb0 : b = 0
      · subst hb0; simp [hν0]
      · by_cases hbk : b ≤ k + 1
        · have hmem : b ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, hbk⟩
          have hpre : pre 0 b = {k + 1 - b} := by
            ext a; simp only [pre, Set.mem_preimage, batchWakeupMD1Step_zero, Set.mem_singleton_iff]
            omega
          rw [ite_eq_left hmem, hpre, Measure.real_def, Measure.real_def,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top ν {b}),
            ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) {k + 1 - b})]
        · have hnmem : b ∉ Finset.Icc 1 (k + 1) := by simp [hbk]
          have hpre : pre 0 b = ∅ := by
            ext a; simp only [pre, Set.mem_preimage, batchWakeupMD1Step_zero, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false]; omega
          rw [ite_eq_right hnmem, hpre, measure_empty, mul_zero]
    dsimp only [pre] at hterm
    simp_rw [hterm]
    rw [tsum_eq_sum fun b hb ↦ ite_eq_right hb]
    exact Finset.sum_congr rfl fun b hb ↦ (ite_eq_left hb).symm
  | succ m =>
    rw [batchWakeupMD1Kernel_apply_singleton_succ r ν hν0 m k]
    by_cases hkm : k < m
    · have hpre (b : ℕ) : pre (m + 1) b = ∅ := by
        ext a; simp only [pre, Set.mem_preimage, batchWakeupMD1Step_succ, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]; omega
      dsimp only [pre] at hpre; simp_rw [hpre]; simp [hkm]
    · have hpre (b : ℕ) : pre (m + 1) b = {k - m} := by
        ext a; simp only [pre, Set.mem_preimage, batchWakeupMD1Step_succ, Set.mem_singleton_iff]
        omega
      dsimp only [pre] at hpre; simp_rw [hpre, ENNReal.tsum_mul_right]
      rw [tsum_singleton_eq_one ν, one_mul, ite_eq_right (fun hlt ↦ False.elim (hkm hlt)),
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) {k - m})]

/-! ### 2. Irreducibility, Foster Drift, and Unique Stationary Probability Measure -/

/-- For any positive arrival rate `r > 0` and initial batch-wakeup law `ν` supported on
`ℕ \ {0}`, `batchWakeupMD1Kernel r ν` is irreducible on `ℕ` with respect to `Measure.count`. -/
theorem isIrreducible_batchWakeupMD1Kernel (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hr0 : 0 < (r : ℝ)) :
    (batchWakeupMD1Kernel r ν).IsIrreducible Measure.count := by
  have : IsMarkovKernel (batchWakeupMD1Kernel r ν) := isMarkovKernel_batchWakeupMD1Kernel r ν hν0
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hr_pos : 0 < r := NNReal.coe_pos.mp hr0
  have hpois_pos (a : ℕ) : 0 < ENNReal.ofReal ((poissonMeasure r).real {a}) :=
    ENNReal.ofReal_pos.mpr (poissonMeasure_real_singleton_pos a hr_pos)
  have hdown_one (m : ℕ) : (batchWakeupMD1Kernel r ν).Reaches (m + 1) m := by
    refine Kernel.reaches_of_pos ?_
    rw [batchWakeupMD1Kernel_apply_singleton_succ r ν hν0 m m,
      ite_eq_right (fun hlt ↦ by omega), Nat.sub_self]
    exact hpois_pos 0
  have hdown_to_one (x : ℕ) (hx : 1 ≤ x) : (batchWakeupMD1Kernel r ν).Reaches x 1 := by
    induction x, hx using Nat.le_induction with
    | base => exact Kernel.Reaches.refl 1
    | succ k _ ih => exact (hdown_one k).trans ih
  have hup_one (m : ℕ) : (batchWakeupMD1Kernel r ν).Reaches (m + 1) (m + 2) := by
    refine Kernel.reaches_of_pos ?_
    rw [batchWakeupMD1Kernel_apply_singleton_succ r ν hν0 m (m + 2),
      ite_eq_right (fun hlt ↦ by omega), show m + 2 - m = 2 by omega]
    exact hpois_pos 2
  have hup_from_one (y : ℕ) (hy : 1 ≤ y) : (batchWakeupMD1Kernel r ν).Reaches 1 y := by
    induction y, hy using Nat.le_induction with
    | base => exact Kernel.Reaches.refl 1
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ih.trans (hup_one m)
  obtain ⟨b, hb_ne⟩ : ∃ b : ℕ, ν {b} ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ν = 0 := Measure.ext_of_singleton hall
    exact absurd h0 (IsProbabilityMeasure.ne_zero ν)
  have hb0 : b ≠ 0 := fun h ↦ hb_ne (h ▸ hν0)
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
  have hzero_b : (batchWakeupMD1Kernel r ν).Reaches 0 b := by
    refine Kernel.reaches_of_pos ?_
    rw [batchWakeupMD1Kernel_apply_singleton_zero r ν hν0 b]
    refine ENNReal.ofReal_pos.mpr (lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun j ↦ ν.real {j} * (poissonMeasure r).real {b + 1 - j})
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_Icc.mpr ⟨hb1, Nat.le_succ b⟩)))
    rw [show b + 1 - b = 1 by omega]
    exact mul_pos (ENNReal.toReal_pos hb_ne (measure_ne_top ν {b}))
      (poissonMeasure_real_singleton_pos 1 hr_pos)
  intro x y
  refine (?_ : (batchWakeupMD1Kernel r ν).Reaches x 1).trans ?_
  · cases x with
    | zero => exact hzero_b.trans (hdown_to_one b hb1)
    | succ m => exact hdown_to_one (m + 1) (by omega)
  · cases y with
    | zero => exact hdown_one 0
    | succ m => exact hup_from_one (m + 1) (by omega)

private lemma ae_one_le_of_zero_eq {ν : Measure ℕ} (hν0 : ν {0} = 0) : ∀ᵐ b ∂ν, 1 ≤ b := by
  rw [ae_iff]; convert hν0 using 2; ext b; simp

private lemma ae_prod_one_le_of_zero_eq (r : ℝ≥0) {ν : Measure ℕ} (hν0 : ν {0} = 0) :
    ∀ᵐ p : ℕ × ℕ ∂(ν.prod (poissonMeasure r)), 1 ≤ p.1 := by
  rw [ae_iff]
  have hset : {p : ℕ × ℕ | ¬ 1 ≤ p.1} = ({0} : Set ℕ) ×ˢ Set.univ := by ext p; simp
  rw [hset, Measure.prod_prod, hν0, zero_mul]

private lemma integrable_pois_pow (r : ℝ≥0) (d : ℕ) :
    Integrable (fun a : ℕ ↦ (a : ℝ) ^ d) (poissonMeasure r) := by
  simpa using integrable_natCast_rpow_poissonMeasure r d

private lemma integrable_pois_id (r : ℝ≥0) :
    Integrable (fun a : ℕ ↦ (a : ℝ)) (poissonMeasure r) := by
  simpa only [pow_one] using integrable_pois_pow r 1

private lemma integrable_pois_add_one_pow (r : ℝ≥0) (d : ℕ) :
    Integrable (fun a : ℕ ↦ ((a : ℝ) + 1) ^ d) (poissonMeasure r) := by
  refine ((integrable_const ((2 : ℝ) ^ d)).add
    ((integrable_pois_pow r d).const_mul (2 ^ d))).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (by positivity) d), Pi.add_apply]
  rcases eq_or_ne a 0 with rfl | ha0
  · have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ 2 ^ d * (0 : ℝ) ^ d := by positivity
    simp only [CharP.cast_eq_zero, zero_add, one_pow]; linarith
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    calc ((a : ℝ) + 1) ^ d ≤ (2 * (a : ℝ)) ^ d := by gcongr; linarith
      _ = 2 ^ d * (a : ℝ) ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d + 2 ^ d * (a : ℝ) ^ d := by linarith

private lemma integrable_pow_succ_of_integrable_pow_add_two {ν : Measure ℕ} {d : ℕ}
    (hd : Integrable (fun b : ℕ ↦ (b : ℝ) ^ (d + 2)) ν) :
    Integrable (fun b : ℕ ↦ (b : ℝ) ^ (d + 1)) ν := by
  refine hd.mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun b ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg b) (d + 1))]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb0
    calc (b : ℝ) ^ (d + 1) = (b : ℝ) ^ (d + 1) * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ (d + 1) * (b : ℝ) := by gcongr
      _ = (b : ℝ) ^ (d + 2) := (pow_succ _ _).symm

private lemma integrable_natCast_of_sq {ν : Measure ℕ}
    (hν2 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 2) ν) : Integrable (fun b : ℕ ↦ (b : ℝ)) ν := by
  simpa only [zero_add, pow_one] using
    integrable_pow_succ_of_integrable_pow_add_two (d := 0) (by simpa only [zero_add] using hν2)

private lemma integral_const_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] (c : ℝ) :
    ∫ _ : ℕ, c ∂μ = c := by
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_prod_of_snd (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν] (g : ℕ → ℝ) :
    ∫ p : ℕ × ℕ, g p.2 ∂(ν.prod (poissonMeasure r)) = ∫ a : ℕ, g a ∂poissonMeasure r := by
  have heq : (fun p : ℕ × ℕ ↦ g p.2) = fun p : ℕ × ℕ ↦ (1 : ℝ) * g p.2 := by ext; ring
  rw [heq, integral_prod_mul (fun _ : ℕ ↦ (1 : ℝ)) g, integral_const_eq, one_mul]

private lemma integral_sq_pois (r : ℝ≥0) :
    ∫ a : ℕ, (a : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + (r : ℝ) := by
  have hmap : (poissonMeasure r).map (Nat.cast : ℕ → ℝ) = Po(ℝ, r) := rfl
  have h := integral_sq_map_cast_poissonMeasure r
  rwa [← hmap, integral_map (measurable_of_countable _).aemeasurable
    (continuous_pow 2).aestronglyMeasurable] at h

private lemma integral_pois_quad (r : ℝ≥0) (c0 c1 c2 : ℝ) :
    ∫ a : ℕ, (c0 + c1 * (a : ℝ) + c2 * (a : ℝ) ^ 2) ∂poissonMeasure r =
      c0 + c1 * (r : ℝ) + c2 * ((r : ℝ) ^ 2 + (r : ℝ)) := by
  rw [integral_add (f := fun a : ℕ ↦ c0 + c1 * (a : ℝ)) (g := fun a : ℕ ↦ c2 * (a : ℝ) ^ 2)
      ((integrable_const c0).add ((integrable_pois_id r).const_mul c1))
      ((integrable_pois_pow r 2).const_mul c2),
    integral_add (f := fun _ : ℕ ↦ c0) (g := fun a : ℕ ↦ c1 * (a : ℝ))
      (integrable_const c0) ((integrable_pois_id r).const_mul c1),
    integral_const_eq, integral_const_mul, integral_const_mul, integral_natCast_poissonMeasure,
    integral_sq_pois]

private lemma integrable_batchWakeupMD1Step_pow_succ (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (m d : ℕ) :
    Integrable (fun p : ℕ × ℕ ↦ (batchWakeupMD1Step (m + 1) p.1 p.2 : ℝ) ^ d)
      (ν.prod (poissonMeasure r)) := by
  refine ((integrable_const (((m : ℝ) + 1) ^ d)).mul_prod (integrable_pois_add_one_pow r d)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) d)]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have ha : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
  simp only [batchWakeupMD1Step_succ, Nat.cast_add]
  calc ((m : ℝ) + (p.2 : ℝ)) ^ d ≤ (((m : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ d := by gcongr; nlinarith
    _ = ((m : ℝ) + 1) ^ d * ((p.2 : ℝ) + 1) ^ d := mul_pow _ _ _

private lemma integrable_batchWakeupMD1Step_pow_zero (r : ℝ≥0) (ν : Measure ℕ)
    (hν0 : ν {0} = 0) (d : ℕ) (hνd : Integrable (fun b : ℕ ↦ (b : ℝ) ^ d) ν) :
    Integrable (fun p : ℕ × ℕ ↦ (batchWakeupMD1Step 0 p.1 p.2 : ℝ) ^ d)
      (ν.prod (poissonMeasure r)) := by
  refine (hνd.mul_prod (integrable_pois_add_one_pow r d)).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [ae_prod_one_le_of_zero_eq r hν0] with p hp
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) d)]
  have hb1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp
  have ha : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
  have hsub : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  simp only [batchWakeupMD1Step_zero, Nat.cast_add, hsub]
  calc ((p.1 : ℝ) - 1 + (p.2 : ℝ)) ^ d ≤ ((p.1 : ℝ) * ((p.2 : ℝ) + 1)) ^ d := by gcongr; nlinarith
    _ = (p.1 : ℝ) ^ d * ((p.2 : ℝ) + 1) ^ d := mul_pow _ _ _

/-- One-step expected queue length starting from a positive state `m + 1`. -/
theorem integral_natCast_batchWakeupMD1Kernel_succ (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂batchWakeupMD1Kernel r ν (m + 1) = (m : ℝ) + (r : ℝ) := by
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 (m + 1),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [batchWakeupMD1Step_succ, Nat.cast_add]
  rw [integral_prod_of_snd r ν (fun a : ℕ ↦ (m : ℝ) + (a : ℝ)),
    integral_add (f := fun _ : ℕ ↦ (m : ℝ)) (g := fun a : ℕ ↦ (a : ℝ))
      (integrable_const (m : ℝ)) (integrable_pois_id r),
    integral_const_eq, integral_natCast_poissonMeasure]

/-- One-step expected queue length starting from the empty state `0`. -/
theorem integral_natCast_batchWakeupMD1Kernel_zero (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν) :
    ∫ k : ℕ, (k : ℝ) ∂batchWakeupMD1Kernel r ν 0 = (∫ b : ℕ, (b : ℝ) ∂ν) - 1 + (r : ℝ) := by
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 0,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have hae : (fun p : ℕ × ℕ ↦ (batchWakeupMD1Step 0 p.1 p.2 : ℝ)) =ᵐ[ν.prod (poissonMeasure r)]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) - 1) * (1 : ℝ) + (1 : ℝ) * (p.2 : ℝ) := by
    filter_upwards [ae_prod_one_le_of_zero_eq r hν0] with p hp
    have hsub : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    simp only [batchWakeupMD1Step_zero, Nat.cast_add, hsub, mul_one, one_mul]
  rw [integral_congr_ae hae,
    integral_add (f := fun p : ℕ × ℕ ↦ ((p.1 : ℝ) - 1) * (1 : ℝ))
      (g := fun p : ℕ × ℕ ↦ (1 : ℝ) * (p.2 : ℝ))
      ((hν1.sub (integrable_const (1 : ℝ))).mul_prod (integrable_const (1 : ℝ)))
      ((integrable_const (1 : ℝ)).mul_prod (integrable_pois_id r)),
    integral_prod_mul (fun b : ℕ ↦ (b : ℝ) - 1) (fun _ : ℕ ↦ (1 : ℝ)),
    integral_prod_mul (fun _ : ℕ ↦ (1 : ℝ)) (fun a : ℕ ↦ (a : ℝ)),
    integral_sub hν1 (integrable_const (1 : ℝ)), integral_const_eq, integral_const_eq,
    integral_natCast_poissonMeasure]
  ring

private lemma measure_eq_sum_dirac (μ : Measure ℕ) :
    μ = Measure.sum fun k : ℕ ↦ μ {k} • Measure.dirac k := by
  ext s hs
  rw [Measure.sum_apply _ hs, ← Measure.tsum_indicator_apply_singleton μ s hs]
  exact tsum_congr fun k ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hk : k ∈ s <;> simp [hk]

private lemma summable_singleton_mul_iff_integrable {μ : Measure ℕ} [IsFiniteMeasure μ]
    {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) : Summable (fun k ↦ μ.real {k} * g k) ↔ Integrable g μ := by
  constructor
  · intro hs; rw [measure_eq_sum_dirac μ]
    exact integrable_sum_dirac (fun k ↦ measure_ne_top μ {k})
      (hs.congr fun k ↦ by rw [Real.norm_of_nonneg (hg0 k), Measure.real_def])
  · intro hi; rw [measure_eq_sum_dirac μ] at hi
    exact ((integrable_sum_dirac_iff (fun k ↦ measure_ne_top μ {k})).mp hi).congr fun k ↦ by
      rw [Real.norm_of_nonneg (hg0 k), Measure.real_def]

private lemma summable_singleton_mul_const (μ : Measure ℕ) [IsFiniteMeasure μ] (c : ℝ) :
    Summable fun x : ℕ ↦ μ.real {x} * c :=
  (((summable_singleton_mul_iff_integrable (μ := μ) (fun _ ↦ zero_le_one)).mpr
    (integrable_const (1 : ℝ))).mul_right c).congr fun _ ↦ by ring

private lemma tsum_singleton_mul_eq_integral {μ : Measure ℕ} [IsFiniteMeasure μ] (g : ℕ → ℝ) :
    ∑' k : ℕ, μ.real {k} * g k = ∫ k : ℕ, g k ∂μ := by
  conv_rhs => rw [measure_eq_sum_dirac μ]
  rw [integral_sum_dirac (fun k ↦ measure_ne_top μ {k})]; rfl

/-- **Positive recurrence of `batchWakeupMD1Kernel`:** in the subcritical regime `0 < r < 1` with
finite mean initial batch size, every state `n : ℕ` is positive recurrent. -/
theorem isPositiveRecurrent_batchWakeupMD1Kernel (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) (n : ℕ) :
    @Kernel.IsPositiveRecurrent ℕ _ (batchWakeupMD1Kernel r ν)
      (isMarkovKernel_batchWakeupMD1Kernel r ν hν0) n := by
  have : IsMarkovKernel (batchWakeupMD1Kernel r ν) := isMarkovKernel_batchWakeupMD1Kernel r ν hν0
  have : (batchWakeupMD1Kernel r ν).IsIrreducible Measure.count :=
    isIrreducible_batchWakeupMD1Kernel r ν hν0 hr0
  refine Kernel.isPositiveRecurrent_of_foster_real (batchWakeupMD1Kernel r ν) {0}
    (Set.finite_singleton 0) (Set.singleton_nonempty 0) (1 - (r : ℝ)) (sub_pos.mpr hr1)
    (fun k : ℕ ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg k) ?_ ?_ n
  · intro x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hx : x ≠ 0)
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (batchWakeupMD1Kernel r ν (m + 1)) := by
      rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 (m + 1)]
      exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mpr
        (by simpa only [Function.comp_def, pow_one] using
          integrable_batchWakeupMD1Step_pow_succ r ν m 1)
    refine ⟨(summable_singleton_mul_iff_integrable (fun k ↦ Nat.cast_nonneg k)).mpr hint, ?_⟩
    rw [tsum_singleton_mul_eq_integral, integral_natCast_batchWakeupMD1Kernel_succ r ν hν0 m]
    push_cast; linarith
  · intro a ha; rw [Set.mem_singleton_iff.mp ha]
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (batchWakeupMD1Kernel r ν 0) := by
      rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 0]
      exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mpr
        (by simpa only [Function.comp_def, pow_one] using
          integrable_batchWakeupMD1Step_pow_zero r ν hν0 1 (by simpa only [pow_one] using hν1))
    exact (summable_singleton_mul_iff_integrable (fun k ↦ Nat.cast_nonneg k)).mpr hint

/-- **Existence and uniqueness of the stationary probability measure:** for `0 < r < 1` and
finite mean initial batch size, `batchWakeupMD1Kernel r ν` admits a unique invariant probability
measure on `ℕ`. -/
theorem existsUnique_invariant_probabilityMeasure_batchWakeupMD1Kernel (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (batchWakeupMD1Kernel r ν).Invariant π := by
  have : IsMarkovKernel (batchWakeupMD1Kernel r ν) := isMarkovKernel_batchWakeupMD1Kernel r ν hν0
  have : (batchWakeupMD1Kernel r ν).IsIrreducible Measure.count :=
    isIrreducible_batchWakeupMD1Kernel r ν hν0 hr0
  have hpos := isPositiveRecurrent_batchWakeupMD1Kernel r ν hν0 hν1 hr0 hr1 0
  exact hpos.existsUnique_invariant_probability

/-- The unique stationary probability distribution `batchWakeupMD1Stationary r ν` of the embedded
departure-epoch $M/D/1$ Markov chain with batch wakeup when `0 < r < 1`, `[IsProbabilityMeasure ν]`,
`ν {0} = 0`, and `Integrable (fun b : ℕ ↦ (b : ℝ)) ν` (extended by `0` otherwise). -/
noncomputable def batchWakeupMD1Stationary (r : ℝ≥0) (ν : Measure ℕ) : Measure ℕ := by
  classical
  exact if h : 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ IsProbabilityMeasure ν ∧ ν {0} = 0 ∧
      Integrable (fun b : ℕ ↦ (b : ℝ)) ν then
    @Classical.choose _ _ (@existsUnique_invariant_probabilityMeasure_batchWakeupMD1Kernel
      r ν h.2.2.1 h.2.2.2.1 h.2.2.2.2 h.1 h.2.1).exists
  else 0

private lemma batchWakeupMD1Stationary_spec (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    IsProbabilityMeasure (batchWakeupMD1Stationary r ν) ∧
      (batchWakeupMD1Kernel r ν).Invariant (batchWakeupMD1Stationary r ν) := by
  classical
  have hcond : 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ IsProbabilityMeasure ν ∧ ν {0} = 0 ∧
      Integrable (fun b : ℕ ↦ (b : ℝ)) ν := ⟨hr0, hr1, ‹_›, hν0, hν1⟩
  have heq : batchWakeupMD1Stationary r ν =
      @Classical.choose _ _ (@existsUnique_invariant_probabilityMeasure_batchWakeupMD1Kernel
        r ν ‹_› hν0 hν1 hr0 hr1).exists := by dsimp only [batchWakeupMD1Stationary]; split_ifs; rfl
  rw [heq]; exact @Classical.choose_spec _ _
    (@existsUnique_invariant_probabilityMeasure_batchWakeupMD1Kernel
      r ν ‹_› hν0 hν1 hr0 hr1).exists

/-- `batchWakeupMD1Stationary r ν` is a probability measure in the subcritical regime. -/
theorem isProbabilityMeasure_batchWakeupMD1Stationary (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    IsProbabilityMeasure (batchWakeupMD1Stationary r ν) :=
  (batchWakeupMD1Stationary_spec r ν hν0 hν1 hr0 hr1).1

/-- `batchWakeupMD1Stationary r ν` is invariant under `batchWakeupMD1Kernel r ν`. -/
theorem invariant_batchWakeupMD1Stationary (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (batchWakeupMD1Kernel r ν).Invariant (batchWakeupMD1Stationary r ν) :=
  (batchWakeupMD1Stationary_spec r ν hν0 hν1 hr0 hr1).2

/-- Every `batchWakeupMD1Kernel r ν`-invariant probability measure equals
`batchWakeupMD1Stationary r ν`. -/
theorem eq_batchWakeupMD1Stationary_of_invariant (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : (batchWakeupMD1Kernel r ν).Invariant π) : π = batchWakeupMD1Stationary r ν :=
  (existsUnique_invariant_probabilityMeasure_batchWakeupMD1Kernel r ν hν0 hν1 hr0 hr1).unique
    ⟨‹_›, hπ⟩ (batchWakeupMD1Stationary_spec r ν hν0 hν1 hr0 hr1)

/-! ### 3. Closed-Form PGF Functional Equation and Empty-System Probability -/

/-- One-step PGF from a positive state `m + 1`: `pgf id (κ (m + 1)) z = z ^ m * exp (r * (z - 1))`
for all `z : ℝ`. -/
theorem pgf_batchWakeupMD1Kernel_succ (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (m : ℕ) (z : ℝ) :
    pgf id (batchWakeupMD1Kernel r ν (m + 1)) z = z ^ m * Real.exp ((r : ℝ) * (z - 1)) := by
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 (m + 1),
    pgf_map (measurable_of_countable _).aemeasurable, pgf_def]
  simp only [batchWakeupMD1Step_succ, pow_add]
  rw [integral_prod_mul (fun _ : ℕ ↦ z ^ m) (fun a : ℕ ↦ z ^ a), integral_const_eq]
  simpa only [pgf_def, id_eq] using congrArg (z ^ m * ·) (pgf_poissonMeasure r z)

/-- One-step PGF from state `0`, multiplied by `z`:
`z * pgf id (κ 0) z = pgf id ν z * exp (r * (z - 1))` for all `|z| ≤ 1`. -/
theorem mul_pgf_batchWakeupMD1Kernel_zero (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) {z : ℝ} (hz : |z| ≤ 1) :
    z * pgf id (batchWakeupMD1Kernel r ν 0) z = pgf id ν z * Real.exp ((r : ℝ) * (z - 1)) := by
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 0,
    pgf_map (measurable_of_countable _).aemeasurable, pgf_def, ← integral_const_mul]
  have hae : (fun p : ℕ × ℕ ↦ z * z ^ batchWakeupMD1Step 0 p.1 p.2) =ᵐ[ν.prod (poissonMeasure r)]
      fun p : ℕ × ℕ ↦ z ^ p.1 * z ^ p.2 := by
    filter_upwards [ae_prod_one_le_of_zero_eq r hν0] with p hp
    simp only [batchWakeupMD1Step_zero]
    rw [← pow_succ', show p.1 - 1 + p.2 + 1 = p.1 + p.2 by omega, pow_add]
  have hint_ν : Integrable (fun b : ℕ ↦ z ^ b) ν :=
    integrable_pow_of_abs_le_one aemeasurable_id hz
  have hint_p : Integrable (fun a : ℕ ↦ z ^ a) (poissonMeasure r) :=
    integrable_pow_of_abs_le_one aemeasurable_id hz
  rw [integral_congr_ae hae, integral_prod (fun p : ℕ × ℕ ↦ z ^ p.1 * z ^ p.2)
    (hint_ν.mul_prod hint_p)]
  simp_rw [integral_const_mul, integral_mul_const]
  simpa only [pgf_def, id_eq] using congrArg (pgf id ν z * ·) (pgf_poissonMeasure r z)

/-- **Departure-epoch PGF functional equation:** for any invariant probability measure `π` of
`batchWakeupMD1Kernel r ν` and any `|z| ≤ 1`,
`(exp (r * (z - 1)) - z) * pgf id π z = π.real {0} * (1 - pgf id ν z) * exp (r * (z - 1))`. -/
theorem pgf_batchWakeupMD1Stationary_mul_eq (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : (batchWakeupMD1Kernel r ν).Invariant π) {z : ℝ} (hz : |z| ≤ 1) :
    (Real.exp ((r : ℝ) * (z - 1)) - z) * pgf id π z =
      π.real {0} * (1 - pgf id ν z) * Real.exp ((r : ℝ) * (z - 1)) := by
  have : IsMarkovKernel (batchWakeupMD1Kernel r ν) := isMarkovKernel_batchWakeupMD1Kernel r ν hν0
  have hint_pow : Integrable (fun k : ℕ ↦ z ^ k) π :=
    integrable_pow_of_abs_le_one aemeasurable_id hz
  have hint_bind : Integrable (fun k : ℕ ↦ z ^ k) (batchWakeupMD1Kernel r ν ∘ₘ π) := by rwa [hπ.def]
  have hpgf_eq : z * pgf id π z = ∫ n : ℕ, z * pgf id (batchWakeupMD1Kernel r ν n) z ∂π := by
    conv_lhs =>
      rw [pgf_def]; simp only [id_eq]
      rw [← hπ.def, Measure.integral_bind (measurable_of_countable _).aemeasurable hint_bind]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun n ↦ by simp [pgf_def])
  let ind : ℕ → ℝ :=
    ({0} : Set ℕ).indicator (fun _ ↦ (pgf id ν z - 1) * Real.exp ((r : ℝ) * (z - 1)))
  have hpt (n : ℕ) :
      z * pgf id (batchWakeupMD1Kernel r ν n) z = z ^ n * Real.exp ((r : ℝ) * (z - 1)) + ind n := by
    cases n with
    | zero => dsimp only [ind]; rw [mul_pgf_batchWakeupMD1Kernel_zero r ν hν0 hz,
        Set.indicator_of_mem (Set.mem_singleton 0), pow_zero, one_mul]; ring
    | succ m => dsimp only [ind]; rw [pgf_batchWakeupMD1Kernel_succ r ν hν0 m z,
        Set.indicator_of_notMem (by simp : m + 1 ∉ ({0} : Set ℕ)), add_zero, pow_succ']; ring
  simp_rw [hpt] at hpgf_eq
  rw [integral_add (f := fun n : ℕ ↦ z ^ n * Real.exp ((r : ℝ) * (z - 1))) (g := ind)
      (hint_pow.mul_const _) ((integrable_const _).indicator (measurableSet_singleton 0)),
    integral_mul_const] at hpgf_eq
  have hind : ∫ n : ℕ, ind n ∂π =
      π.real {0} * ((pgf id ν z - 1) * Real.exp ((r : ℝ) * (z - 1))) := by
    dsimp only [ind]; rw [integral_indicator (measurableSet_singleton 0), setIntegral_const,
      Measure.real_def, smul_eq_mul]
  have hpgf_id : ∫ a : ℕ, z ^ a ∂π = pgf id π z := by simp only [pgf_def, id_eq]
  rw [hind, hpgf_id] at hpgf_eq; linarith

private lemma one_le_integral_natCast_of_zero_eq {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν) : 1 ≤ ∫ b : ℕ, (b : ℝ) ∂ν := by
  have hae : (fun _ : ℕ ↦ (1 : ℝ)) ≤ᵐ[ν] fun b : ℕ ↦ (b : ℝ) := by
    filter_upwards [ae_one_le_of_zero_eq hν0] with b hb; exact_mod_cast hb
  exact (integral_const_eq (1 : ℝ)).symm.trans_le (integral_mono_ae (integrable_const 1) hν1 hae)

private lemma integral_sq_natCast_batchWakeupMD1Kernel_succ (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂batchWakeupMD1Kernel r ν (m + 1) =
      (m : ℝ) ^ 2 + 2 * (m : ℝ) * (r : ℝ) + ((r : ℝ) ^ 2 + (r : ℝ)) := by
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 (m + 1),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have heq : (fun p : ℕ × ℕ ↦ (batchWakeupMD1Step (m + 1) p.1 p.2 : ℝ) ^ 2) =
      fun p : ℕ × ℕ ↦ (m : ℝ) ^ 2 + 2 * (m : ℝ) * (p.2 : ℝ) + 1 * (p.2 : ℝ) ^ 2 := by
    ext p; simp only [batchWakeupMD1Step_succ, Nat.cast_add]; ring
  rw [heq, integral_prod_of_snd r ν
      (fun a : ℕ ↦ (m : ℝ) ^ 2 + 2 * (m : ℝ) * (a : ℝ) + 1 * (a : ℝ) ^ 2),
    integral_pois_quad, one_mul]

private lemma integrable_pow_of_drift (r : ℝ≥0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (d : ℕ) (hν_succ : Integrable (fun b : ℕ ↦ (b : ℝ) ^ (d + 1)) ν)
    (hν1 : Integrable (fun b : ℕ ↦ (b : ℝ)) ν) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (C : ℝ) (hC_nn : 0 ≤ C)
    (hdrift : ∀ x : ℕ, 2 * (1 - (r : ℝ)) * (x : ℝ) ^ d +
      ∫ y : ℕ, (y : ℝ) ^ (d + 1) ∂batchWakeupMD1Kernel r ν x ≤ (x : ℝ) ^ (d + 1) + C) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ d) (batchWakeupMD1Stationary r ν) := by
  have : IsMarkovKernel (batchWakeupMD1Kernel r ν) := isMarkovKernel_batchWakeupMD1Kernel r ν hν0
  have : IsProbabilityMeasure (batchWakeupMD1Stationary r ν) :=
    isProbabilityMeasure_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1
  have hπ_inv := invariant_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1
  have hbound (x : ℕ) :
      Summable fun y : ℕ ↦ (batchWakeupMD1Kernel r ν x).real {y} * (y : ℝ) ^ (d + 1) := by
    refine (summable_singleton_mul_iff_integrable
      (fun y ↦ pow_nonneg (Nat.cast_nonneg y) (d + 1))).mpr ?_
    rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 x]
    refine (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr ?_
    cases x with
    | zero => exact integrable_batchWakeupMD1Step_pow_zero r ν hν0 (d + 1) hν_succ
    | succ m => exact integrable_batchWakeupMD1Step_pow_succ r ν m (d + 1)
  obtain ⟨hsumm, _⟩ := Kernel.tsum_mul_le_of_foster_invariant (batchWakeupMD1Kernel r ν) hπ_inv
    (f := fun x : ℕ ↦ 2 * (1 - (r : ℝ)) * (x : ℝ) ^ d) (c := fun _ ↦ C)
    (V := fun x : ℕ ↦ (x : ℝ) ^ (d + 1))
    (fun x ↦ mul_nonneg (by linarith) (pow_nonneg (Nat.cast_nonneg x) d)) (fun _ ↦ hC_nn)
    (fun x ↦ pow_nonneg (Nat.cast_nonneg x) (d + 1)) hbound
    (fun x ↦ by rw [tsum_singleton_mul_eq_integral]; exact hdrift x)
    (summable_singleton_mul_const (batchWakeupMD1Stationary r ν) C)
  have hpos : 0 < 2 * (1 - (r : ℝ)) := by linarith
  exact (summable_singleton_mul_iff_integrable (fun x ↦ pow_nonneg (Nat.cast_nonneg x) d)).mp
    ((hsumm.mul_left ((2 * (1 - (r : ℝ)))⁻¹)).congr fun x ↦ by field_simp [hpos.ne'])

/-- Under finite second wakeup moment `hν2`, the stationary queue length `k ↦ (k : ℝ)` is
integrable with respect to `batchWakeupMD1Stationary r ν`. -/
theorem integrable_natCast_batchWakeupMD1Stationary (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν2 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 2) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (batchWakeupMD1Stationary r ν) := by
  have hν1 := integrable_natCast_of_sq hν2
  set C0 : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂batchWakeupMD1Kernel r ν 0
  have hC0_nn : 0 ≤ C0 := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 1) (batchWakeupMD1Stationary r ν) := by
    refine integrable_pow_of_drift r ν hν0 1 hν2 hν1 hr0 hr1 (1 - (r : ℝ) + (r : ℝ) ^ 2 + C0)
      (by nlinarith) fun x ↦ ?_
    cases x with
    | zero =>
      simp only [Nat.cast_zero, pow_one, mul_zero, zero_add, zero_pow (by omega : 2 ≠ 0)]
      change C0 ≤ 1 - (r : ℝ) + (r : ℝ) ^ 2 + C0; nlinarith
    | succ m =>
      rw [integral_sq_natCast_batchWakeupMD1Kernel_succ r ν hν0 m]; push_cast; nlinarith
  simpa only [pow_one] using h1

private lemma tendsto_pgf_nhdsLT_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (pgf id μ) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 0) μ := by simp
  simpa [iteratedDeriv_zero, Nat.descFactorial_zero, integral_const, Measure.real_def,
    measure_univ] using
    tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast (ν := μ) (n := 0) h1

private lemma tendsto_deriv_pgf_nhdsLT_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Tendsto (deriv (pgf id μ)) (𝓝[<] (1 : ℝ)) (𝓝 (∫ k : ℕ, (k : ℝ) ∂μ)) := by
  simpa [iteratedDeriv_one, Nat.descFactorial_one] using
    tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast (ν := μ) (n := 1)
      (by simpa only [pow_one] using hμ1)

private lemma differentiableAt_pgf_of_mem_Ioo (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (pgf id μ) z :=
  ((analyticOnNhd_pgf μ) z hz).differentiableAt

/-- **Exact empty-system probability:** under `0 < r < 1` and finite second initial batch
moment, the stationary probability that a departing customer leaves an empty queue is
`(batchWakeupMD1Stationary r ν).real {0} = (1 - r) / ∫ b, (b : ℝ) ∂ν`. -/
theorem batchWakeupMD1Stationary_real_singleton_zero (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν2 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 2) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (batchWakeupMD1Stationary r ν).real {0} = (1 - (r : ℝ)) / ∫ b : ℕ, (b : ℝ) ∂ν := by
  have hν1 := integrable_natCast_of_sq hν2
  have : IsProbabilityMeasure (batchWakeupMD1Stationary r ν) :=
    isProbabilityMeasure_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1
  have hπ_inv := invariant_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1
  have hπ1 := integrable_natCast_batchWakeupMD1Stationary r ν hν0 hν2 hr0 hr1
  set π := batchWakeupMD1Stationary r ν
  let f : ℝ → ℝ := fun z ↦ (Real.exp ((r : ℝ) * (z - 1)) - z) * pgf id π z
  let g : ℝ → ℝ := fun z ↦ π.real {0} * (1 - pgf id ν z) * Real.exp ((r : ℝ) * (z - 1))
  have hd_exp (z : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp ((r : ℝ) * (x - 1)))
      ((r : ℝ) * Real.exp ((r : ℝ) * (z - 1))) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).sub_const (1 : ℝ) |>.const_mul (r : ℝ)).exp
  have h01 := Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  have hdfg : deriv f =ᶠ[𝓝[<] (1 : ℝ)] deriv g := by
    filter_upwards [h01] with z hz
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact pgf_batchWakeupMD1Stationary_mul_eq r ν hν0 hπ_inv
        (abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩)
  have hdf : ∀ᶠ z in 𝓝[<] (1 : ℝ),
      deriv f z = ((r : ℝ) * Real.exp ((r : ℝ) * (z - 1)) - 1) * pgf id π z +
        (Real.exp ((r : ℝ) * (z - 1)) - z) * deriv (pgf id π) z := by
    filter_upwards [h01] with z hz
    exact (((hd_exp z).sub (hasDerivAt_id z)).mul
      (differentiableAt_pgf_of_mem_Ioo π ⟨by linarith [hz.1], hz.2⟩).hasDerivAt).deriv
  have hdg : ∀ᶠ z in 𝓝[<] (1 : ℝ),
      deriv g z = π.real {0} * ((- deriv (pgf id ν) z) * Real.exp ((r : ℝ) * (z - 1)) +
        (1 - pgf id ν z) * ((r : ℝ) * Real.exp ((r : ℝ) * (z - 1)))) := by
    filter_upwards [h01] with z hz
    have hd_pgf :=
      (differentiableAt_pgf_of_mem_Ioo ν ⟨by linarith [hz.1], hz.2⟩).hasDerivAt.const_sub 1
    simpa [g, mul_assoc] using ((hd_pgf.mul (hd_exp z)).const_mul (π.real {0})).deriv
  have hexp_lim : Tendsto (fun z : ℝ ↦ Real.exp ((r : ℝ) * (z - 1))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hc : Continuous fun z : ℝ ↦ Real.exp ((r : ℝ) * (z - 1)) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim_f : Tendsto (deriv f) (𝓝[<] (1 : ℝ))
      (𝓝 (((r : ℝ) * 1 - 1) * 1 + (1 - 1) * ∫ k : ℕ, (k : ℝ) ∂π)) :=
    Tendsto.congr' (hdf.mono fun _ h ↦ h.symm)
      ((((tendsto_const_nhds.mul hexp_lim).sub tendsto_const_nhds).mul
        (tendsto_pgf_nhdsLT_one π)).add
        ((hexp_lim.sub nhdsWithin_le_nhds).mul (tendsto_deriv_pgf_nhdsLT_one π hπ1)))
  have hlim_g : Tendsto (deriv g) (𝓝[<] (1 : ℝ))
      (𝓝 (π.real {0} * ((-(∫ b : ℕ, (b : ℝ) ∂ν)) * 1 + (1 - 1) * ((r : ℝ) * 1)))) :=
    Tendsto.congr' (hdg.mono fun _ h ↦ h.symm)
      (tendsto_const_nhds.mul (((tendsto_deriv_pgf_nhdsLT_one ν hν1).neg.mul hexp_lim).add
        ((tendsto_const_nhds.sub (tendsto_pgf_nhdsLT_one ν)).mul
          (tendsto_const_nhds.mul hexp_lim))))
  have heq_lim := tendsto_nhds_unique (hlim_f.congr' hdfg) hlim_g
  have hb_pos : 0 < ∫ b : ℕ, (b : ℝ) ∂ν := by linarith [one_le_integral_natCast_of_zero_eq hν0 hν1]
  exact (eq_div_iff hb_pos.ne').mpr (by linarith)

/-- **Closed-form stationary probability generating function:** for `0 < r < 1`, finite second
initial batch moment, and `|z| ≤ 1` with `z ≠ 1`,
`pgf id (batchWakeupMD1Stationary r ν) z =`
`((1 - r) * (1 - pgf id ν z) * exp (r * (z - 1))) / ((∫ b, (b : ℝ) ∂ν) * (exp (r * (z - 1)) - z))`.
-/
theorem pgf_batchWakeupMD1Stationary_eq (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν2 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 2) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (batchWakeupMD1Stationary r ν) z =
      ((1 - (r : ℝ)) * (1 - pgf id ν z) * Real.exp ((r : ℝ) * (z - 1))) /
        ((∫ b : ℕ, (b : ℝ) ∂ν) * (Real.exp ((r : ℝ) * (z - 1)) - z)) := by
  have hν1 := integrable_natCast_of_sq hν2
  have : IsProbabilityMeasure (batchWakeupMD1Stationary r ν) :=
    isProbabilityMeasure_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1
  have hfe := pgf_batchWakeupMD1Stationary_mul_eq r ν hν0
    (invariant_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1) hz
  rw [batchWakeupMD1Stationary_real_singleton_zero r ν hν0 hν2 hr0 hr1] at hfe
  have hz_lt1 : z < 1 := lt_of_le_of_ne (abs_le.mp hz).2 hz1
  have hexp_gt : z < Real.exp ((r : ℝ) * (z - 1)) := by
    have h1 := Real.add_one_le_exp ((r : ℝ) * (z - 1)); nlinarith
  have hb_pos : 0 < ∫ b : ℕ, (b : ℝ) ∂ν := by linarith [one_le_integral_natCast_of_zero_eq hν0 hν1]
  rw [eq_div_iff (mul_ne_zero hb_pos.ne' (by linarith))]
  calc pgf id (batchWakeupMD1Stationary r ν) z *
        ((∫ b : ℕ, (b : ℝ) ∂ν) * (Real.exp ((r : ℝ) * (z - 1)) - z))
      = (∫ b : ℕ, (b : ℝ) ∂ν) *
          ((Real.exp ((r : ℝ) * (z - 1)) - z) * pgf id (batchWakeupMD1Stationary r ν) z) := by ring
    _ = (∫ b : ℕ, (b : ℝ) ∂ν) *
          (((1 - (r : ℝ)) / ∫ b : ℕ, (b : ℝ) ∂ν) * (1 - pgf id ν z) *
            Real.exp ((r : ℝ) * (z - 1))) := by rw [hfe]
    _ = (1 - (r : ℝ)) * (1 - pgf id ν z) * Real.exp ((r : ℝ) * (z - 1)) := by
        field_simp [hb_pos.ne']

/-! ### 4. Stationary Mean Queue Length -/

/-- Closed-form stationary expected departure-epoch queue length for the $M/D/1$ queue with
mean arrivals `r` per service slot and initial batch-wakeup measure `ν`:
`r + r ^ 2 / (2 * (1 - r)) + ((∫ b, (b : ℝ) ^ 2 ∂ν) - (∫ b, (b : ℝ) ∂ν)) / (2 * ∫ b, (b : ℝ) ∂ν)`.
-/
noncomputable def batchWakeupMD1MeanQueueLength (r : ℝ≥0) (ν : Measure ℕ) : ℝ :=
  (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) +
    ((∫ b : ℕ, (b : ℝ) ^ 2 ∂ν) - (∫ b : ℕ, (b : ℝ) ∂ν)) / (2 * (∫ b : ℕ, (b : ℝ) ∂ν))

/-- Definitional expansion of `ProbabilityTheory.batchWakeupMD1MeanQueueLength`. -/
theorem batchWakeupMD1MeanQueueLength_def (r : ℝ≥0) (ν : Measure ℕ) :
    batchWakeupMD1MeanQueueLength r ν =
      (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) +
        ((∫ b : ℕ, (b : ℝ) ^ 2 ∂ν) - (∫ b : ℕ, (b : ℝ) ∂ν)) / (2 * (∫ b : ℕ, (b : ℝ) ∂ν)) := by rfl

/-- Specialization to single-customer wakeups `ν = Measure.dirac 1` (classical Pollaczek–Khinchin
mean queue length `r + r ^ 2 / (2 * (1 - r))` for $M/D/1$). -/
theorem batchWakeupMD1MeanQueueLength_dirac_one (r : ℝ≥0) :
    batchWakeupMD1MeanQueueLength r (Measure.dirac 1) =
      (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) := by simp [batchWakeupMD1MeanQueueLength_def]

private lemma integral_cube_natCast_batchWakeupMD1Kernel_succ (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ 3 ∂batchWakeupMD1Kernel r ν (m + 1) =
      (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 * (r : ℝ) +
        3 * (m : ℝ) * ((r : ℝ) ^ 2 + (r : ℝ)) + ∫ a : ℕ, (a : ℝ) ^ 3 ∂poissonMeasure r := by
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 (m + 1),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  let q : ℕ → ℝ := fun a ↦ (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 * (a : ℝ) + 3 * (m : ℝ) * (a : ℝ) ^ 2
  have heq : (fun p : ℕ × ℕ ↦ (batchWakeupMD1Step (m + 1) p.1 p.2 : ℝ) ^ 3) =
      fun p : ℕ × ℕ ↦ q p.2 + (p.2 : ℝ) ^ 3 := by
    ext p; dsimp only [q]; simp only [batchWakeupMD1Step_succ, Nat.cast_add]; ring
  rw [heq, integral_prod_of_snd r ν (fun a : ℕ ↦ q a + (a : ℝ) ^ 3),
    integral_add (f := q) (g := fun a : ℕ ↦ (a : ℝ) ^ 3)
      (((integrable_const _).add ((integrable_pois_id r).const_mul _)).add
        ((integrable_pois_pow r 2).const_mul _)) (integrable_pois_pow r 3),
    integral_pois_quad]

/-- Under finite third wakeup moment `hν3`, the squared stationary queue length `k ↦ (k : ℝ) ^ 2`
is integrable with respect to `batchWakeupMD1Stationary r ν`. -/
theorem integrable_sq_natCast_batchWakeupMD1Stationary (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν3 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 3) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (batchWakeupMD1Stationary r ν) := by
  have hν2 := integrable_pow_succ_of_integrable_pow_add_two (d := 1) hν3
  have hν1 := integrable_natCast_of_sq hν2
  set M3 : ℝ := ∫ a : ℕ, (a : ℝ) ^ 3 ∂poissonMeasure r
  have hM3_nn : 0 ≤ M3 := integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) 3
  set C0 : ℝ := ∫ k : ℕ, (k : ℝ) ^ 3 ∂batchWakeupMD1Kernel r ν 0
  have hC0_nn : 0 ≤ C0 := integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) 3
  refine integrable_pow_of_drift r ν hν0 2 hν3 hν1 hr0 hr1 (9 / (4 * (1 - (r : ℝ))) + M3 + C0)
    (by positivity) fun x ↦ ?_
  cases x with
  | zero =>
    simp only [Nat.cast_zero, zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 2 + 1 ≠ 0),
      mul_zero, zero_add]
    change C0 ≤ 9 / (4 * (1 - (r : ℝ))) + M3 + C0
    have : 0 ≤ 9 / (4 * (1 - (r : ℝ))) := by positivity
    linarith
  | succ m =>
    rw [integral_cube_natCast_batchWakeupMD1Kernel_succ r ν hν0 m]
    have hquad :
        3 * ((m : ℝ) + 1) ≤ (1 - (r : ℝ)) * ((m : ℝ) + 1) ^ 2 + 9 / (4 * (1 - (r : ℝ))) := by
      have h1 : (1 - (r : ℝ)) * (3 / (2 * (1 - (r : ℝ)))) = 3 / 2 := by
        field_simp [show 1 - (r : ℝ) ≠ 0 by linarith]
      have h2 : (1 - (r : ℝ)) * (3 / (2 * (1 - (r : ℝ)))) ^ 2 = 9 / (4 * (1 - (r : ℝ))) := by
        field_simp [show 1 - (r : ℝ) ≠ 0 by linarith]; ring
      nlinarith [sq_nonneg ((m : ℝ) + 1 - 3 / (2 * (1 - (r : ℝ))))]
    have hmr : 0 ≤ (m : ℝ) * ((r : ℝ) - (r : ℝ) ^ 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by nlinarith)
    change 2 * (1 - (r : ℝ)) * (((m + 1 : ℕ) : ℝ)) ^ 2 +
        ((m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 * (r : ℝ) + 3 * (m : ℝ) * ((r : ℝ) ^ 2 + (r : ℝ)) + M3) ≤
      (((m + 1 : ℕ) : ℝ)) ^ 3 + (9 / (4 * (1 - (r : ℝ))) + M3 + C0)
    push_cast; linarith

private lemma integral_sq_natCast_batchWakeupMD1Kernel_zero (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν2 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 2) ν) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂batchWakeupMD1Kernel r ν 0 =
      (∫ b : ℕ, (b : ℝ) ^ 2 ∂ν) - 2 * (1 - (r : ℝ)) * (∫ b : ℕ, (b : ℝ) ∂ν) +
        (1 - (r : ℝ) + (r : ℝ) ^ 2) := by
  have hν1 := integrable_natCast_of_sq hν2
  rw [batchWakeupMD1Kernel_apply_eq_map_prod r ν hν0 0,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have h1ν : Integrable (fun _ : ℕ ↦ (1 : ℝ)) ν := integrable_const 1
  have h1p : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (poissonMeasure r) := integrable_const 1
  have hb_sq : Integrable (fun b : ℕ ↦ ((b : ℝ) - 1) ^ 2) ν := by
    have heq : (fun b : ℕ ↦ ((b : ℝ) - 1) ^ 2) = fun b : ℕ ↦ (b : ℝ) ^ 2 - 2 * (b : ℝ) + 1 := by
      ext b; ring
    exact heq ▸ ((hν2.sub (hν1.const_mul 2)).add h1ν)
  let g1 : ℕ × ℕ → ℝ := fun p ↦ ((p.1 : ℝ) - 1) ^ 2 * (1 : ℝ)
  let g2 : ℕ × ℕ → ℝ := fun p ↦ (2 * ((p.1 : ℝ) - 1)) * (p.2 : ℝ)
  let g3 : ℕ × ℕ → ℝ := fun p ↦ (1 : ℝ) * (p.2 : ℝ) ^ 2
  have hae : (fun p : ℕ × ℕ ↦ (batchWakeupMD1Step 0 p.1 p.2 : ℝ) ^ 2) =ᵐ[ν.prod (poissonMeasure r)]
      fun p : ℕ × ℕ ↦ g1 p + g2 p + g3 p := by
    filter_upwards [ae_prod_one_le_of_zero_eq r hν0] with p hp
    have hsub : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    dsimp only [g1, g2, g3]
    simp only [batchWakeupMD1Step_zero, Nat.cast_add, hsub, mul_one, one_mul]; ring
  rw [integral_congr_ae hae,
    integral_add (f := fun p ↦ g1 p + g2 p) (g := g3)
      ((hb_sq.mul_prod h1p).add (((hν1.sub h1ν).const_mul 2).mul_prod (integrable_pois_id r)))
      (h1ν.mul_prod (integrable_pois_pow r 2)),
    integral_add (f := g1) (g := g2)
      (hb_sq.mul_prod h1p) (((hν1.sub h1ν).const_mul 2).mul_prod (integrable_pois_id r)),
    integral_prod_mul (fun b : ℕ ↦ ((b : ℝ) - 1) ^ 2) (fun _ : ℕ ↦ (1 : ℝ)),
    integral_prod_mul (fun b : ℕ ↦ 2 * ((b : ℝ) - 1)) (fun a : ℕ ↦ (a : ℝ)),
    integral_prod_mul (fun _ : ℕ ↦ (1 : ℝ)) (fun a : ℕ ↦ (a : ℝ) ^ 2)]
  have hint_bsq : ∫ b : ℕ, ((b : ℝ) - 1) ^ 2 ∂ν =
      (∫ b : ℕ, (b : ℝ) ^ 2 ∂ν) - 2 * (∫ b : ℕ, (b : ℝ) ∂ν) + 1 := by
    have heq : (fun b : ℕ ↦ ((b : ℝ) - 1) ^ 2) = fun b : ℕ ↦ (b : ℝ) ^ 2 - 2 * (b : ℝ) + 1 := by
      ext b; ring
    rw [heq, integral_add (f := fun b : ℕ ↦ (b : ℝ) ^ 2 - 2 * (b : ℝ)) (g := fun _ : ℕ ↦ (1 : ℝ))
      (hν2.sub (hν1.const_mul 2)) h1ν,
      integral_sub hν2 (hν1.const_mul 2), integral_const_mul, integral_const_eq]
  rw [hint_bsq, integral_const_mul, integral_sub hν1 h1ν, integral_const_eq, integral_const_eq,
    integral_natCast_poissonMeasure, integral_sq_pois]; ring

/-- **Exact stationary mean departure-epoch queue length:** under `0 < r < 1` and finite third
initial batch-wakeup moment,
`∫ k : ℕ, (k : ℝ) ∂batchWakeupMD1Stationary r ν = batchWakeupMD1MeanQueueLength r ν`. -/
theorem integral_natCast_batchWakeupMD1Stationary (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν0 : ν {0} = 0) (hν3 : Integrable (fun b : ℕ ↦ (b : ℝ) ^ 3) ν)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∫ k : ℕ, (k : ℝ) ∂batchWakeupMD1Stationary r ν = batchWakeupMD1MeanQueueLength r ν := by
  have hν2 := integrable_pow_succ_of_integrable_pow_add_two (d := 1) hν3
  have hν1 := integrable_natCast_of_sq hν2
  have : IsProbabilityMeasure (batchWakeupMD1Stationary r ν) :=
    isProbabilityMeasure_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1
  have hπ1 := integrable_natCast_batchWakeupMD1Stationary r ν hν0 hν2 hr0 hr1
  have hπ2 := integrable_sq_natCast_batchWakeupMD1Stationary r ν hν0 hν3 hr0 hr1
  set π := batchWakeupMD1Stationary r ν
  set B1 : ℝ := ∫ b : ℕ, (b : ℝ) ∂ν
  set B2 : ℝ := ∫ b : ℕ, (b : ℝ) ^ 2 ∂ν
  have hdrift0 := Kernel.integral_sub_eq_zero_of_invariant (batchWakeupMD1Kernel r ν)
    (invariant_batchWakeupMD1Stationary r ν hν0 hν1 hr0 hr1) hπ2
  let fa : ℕ → ℝ := fun k ↦ -2 * (1 - (r : ℝ)) * (k : ℝ)
  let fb : ℕ → ℝ := fun _ ↦ 1 - (r : ℝ) + (r : ℝ) ^ 2
  let fc : ℕ → ℝ := fun k ↦ ({0} : Set ℕ).indicator (fun _ ↦ B2 - 2 * (1 - (r : ℝ)) * B1) k
  have hdiff (k : ℕ) :
      (∫ j : ℕ, (j : ℝ) ^ 2 ∂batchWakeupMD1Kernel r ν k) - (k : ℝ) ^ 2 = fa k + fb k + fc k := by
    cases k with
    | zero =>
      dsimp only [fa, fb, fc, B1, B2]
      rw [integral_sq_natCast_batchWakeupMD1Kernel_zero r ν hν0 hν2,
        Set.indicator_of_mem (Set.mem_singleton 0)]; push_cast; ring
    | succ m =>
      dsimp only [fa, fb, fc]; rw [integral_sq_natCast_batchWakeupMD1Kernel_succ r ν hν0 m,
        Set.indicator_of_notMem (by simp : m + 1 ∉ ({0} : Set ℕ))]; push_cast; ring
  simp_rw [hdiff] at hdrift0
  have hint_a : Integrable fa π := hπ1.const_mul _
  have hint_b : Integrable fb π := integrable_const _
  rw [integral_add (f := fun k ↦ fa k + fb k) (g := fc) (hint_a.add hint_b)
      ((integrable_const _).indicator (measurableSet_singleton 0)),
    integral_add (f := fa) (g := fb) hint_a hint_b] at hdrift0
  have hind : ∫ k : ℕ, fc k ∂π = π.real {0} * (B2 - 2 * (1 - (r : ℝ)) * B1) := by
    dsimp only [fc]; rw [integral_indicator (measurableSet_singleton 0), setIntegral_const,
      Measure.real_def, smul_eq_mul]
  have hfa : ∫ k : ℕ, fa k ∂π = -2 * (1 - (r : ℝ)) * ∫ k : ℕ, (k : ℝ) ∂π := by
    dsimp only [fa]; rw [integral_const_mul]
  have hfb : ∫ k : ℕ, fb k ∂π = 1 - (r : ℝ) + (r : ℝ) ^ 2 := integral_const_eq _
  rw [hfa, hfb, hind, batchWakeupMD1Stationary_real_singleton_zero r ν hν0 hν2 hr0 hr1] at hdrift0
  have hB1_pos : 0 < B1 := by linarith [one_le_integral_natCast_of_zero_eq hν0 hν1]
  have h1r_pos : 0 < 1 - (r : ℝ) := by linarith
  have hcancel : ((1 - (r : ℝ)) / B1) * (B2 - 2 * (1 - (r : ℝ)) * B1) =
      (1 - (r : ℝ)) * (B2 / B1) - 2 * (1 - (r : ℝ)) ^ 2 := by field_simp [hB1_pos.ne']
  rw [hcancel] at hdrift0; rw [batchWakeupMD1MeanQueueLength_def]
  change ∫ k : ℕ, (k : ℝ) ∂π = (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) + (B2 - B1) / (2 * B1)
  calc ∫ k : ℕ, (k : ℝ) ∂π
      = ((1 - (r : ℝ) + (r : ℝ) ^ 2) + (1 - (r : ℝ)) * (B2 / B1) - 2 * (1 - (r : ℝ)) ^ 2) /
          (2 * (1 - (r : ℝ))) := by rw [eq_div_iff (by positivity)]; linarith
    _ = (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) + (B2 - B1) / (2 * B1) := by
        field_simp [h1r_pos.ne', hB1_pos.ne']; ring

end ProbabilityTheory
