module

public import PaperLib.Probability.Combinatorics.RandomPermutation.CycleVector
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonDomination

/-!
# Cycle Counts, Short-Cycle Avoidance Probabilities, and Poisson Prefix Comparison

This module builds on the cycle-length multiplicity vector `Equiv.Perm.cycleCount` and the
truncated cycle-vector and short-cycle avoidance framework in
`PaperLib.Probability.Combinatorics.RandomPermutation.CycleVector` to expose the `Fin n`-indexed
short-cycle avoidance API (`Equiv.Perm.avoidCyclesCount`, `Equiv.Perm.avoidCyclesProb`),
orbit/point-length bridges, the cycle-contraction recurrence, and the exact joint cycle-prefix
law with comparison to independent Poisson marginals:

1. **Cycle counts and orbit/point-length bridges**: fixed-point count identification
   `Equiv.Perm.cycleCount_one_eq_fixedPointCount`, vanishing above `|α|`, identity and inversion
   laws, `Equiv.permCongr` relabelling invariance, and exact bridges to cycle orbits (`cycleOrbit`),
   point cycle lengths (`cycleLength`), `|α|`, and `totalCycleCount`.
2. **Short-cycle avoidance counts and recurrence**: `Equiv.Perm.avoidCyclesCount α k` and
   `Equiv.Perm.avoidCyclesProb n k` for permutations having no cycles of length $1 \le j \le k$,
   boundary evaluations at $n = 0$ and $k = 0$, vanishing for $1 \le n \le k$, and the combinatorial
   recurrence $m \cdot \mathrm{avoidCyclesProb}\ m\ k = \sum_{r=0}^{m-k-1}
   \mathrm{avoidCyclesProb}\ r\ k$ for $m \ge 1$.
3. **Exact joint cycle-prefix distribution and Poisson comparison**: exact formula for
   $\mathbb{P}_n(\forall i < k,\, N_{i+1}(\sigma) = c_i)$ in terms of $\prod_{i<k} ((i+1)^{c_i}
   c_i!)^{-1}$ and `avoidCyclesProb (n - ∑ i, (i + 1) * c i) k`, together with the product
   Poisson singleton mass and multiplicative comparison
   `uniformMeasure_real_cycleCount_fin_eq_poissonMeasure`.
4. **Concrete witnesses on `Fin 3` and `Fin 4`**: cycle-count separation on `Fin 3` and the exact
   evaluation `avoidCyclesProb 4 1 = 3 / 8`.

## Main declarations

- `Equiv.Perm.cycleCount_one_eq_fixedPointCount`,
  `Equiv.Perm.cycleCount_of_card_lt`, `Equiv.Perm.cycleCount_one_perm`,
  `Equiv.Perm.cycleCount_inv`, `Equiv.Perm.cycleCount_permCongr`,
  `Equiv.Perm.cycleCount_eq_card_filter_cycleOrbit`,
  `Equiv.Perm.mul_cycleCount_eq_card_filter_cycleLength`,
  `Equiv.Perm.sum_mul_cycleCount_eq_card`, `Equiv.Perm.sum_cycleCount_eq_totalCycleCount`,
  `Equiv.Perm.sum_cycleCount_le_card`, `Equiv.Perm.sum_mul_cycleCount_le_card`.
- `Equiv.Perm.avoidCyclesCount`, `Equiv.Perm.avoidCyclesCount_def`,
  `Equiv.Perm.avoidCyclesProb`, `Equiv.Perm.avoidCyclesProb_def`,
  `Equiv.Perm.avoidCyclesCount_zero_card`, `Equiv.Perm.avoidCyclesCount_zero_cutoff`,
  `Equiv.Perm.avoidCyclesProb_zero`, `Equiv.Perm.avoidCyclesProb_zero_cutoff`,
  `Equiv.Perm.avoidCyclesProb_eq_avoidCyclesCount`, `Equiv.Perm.avoidCyclesProb_of_card_eq`,
  `Equiv.Perm.avoidCyclesProb_nonneg`, `Equiv.Perm.avoidCyclesProb_le_one`,
  `Equiv.Perm.avoidCyclesProb_eq_zero_of_pos_of_le`, `Equiv.Perm.nat_mul_avoidCyclesProb`.
- `Equiv.Perm.uniformMeasure_real_cycleCount_fin_eq`,
  `Equiv.Perm.poissonCycleProduct_real_singleton`,
  `Equiv.Perm.uniformMeasure_real_cycleCount_fin_eq_poissonMeasure`.
- `Equiv.Perm.exists_cycleCount_ne_fin_three`, `Equiv.Perm.avoidCyclesProb_four_one`,
  `Equiv.Perm.exists_measurableSpace_perm_fin_four_cycleCount`.

## References

* Vered Paslev, Wasim Huleihel, *Testing Dependency of Unlabeled Databases*, arXiv:2311.05874
  (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Equiv.Perm

section CycleCountAPI

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of $1$-cycles of $\sigma$ equals its fixed-point count `σ.fixedPointCount`. -/
theorem cycleCount_one_eq_fixedPointCount (σ : Perm α) : σ.cycleCount 1 = σ.fixedPointCount := by
  rw [cycleCount_one, ← fixedPointCount_eq_card_sub_card_support]

/-- No permutation on $\alpha$ has cycles of length strictly exceeding $|\alpha|$. -/
theorem cycleCount_of_card_lt (σ : Perm α) {k : ℕ} (hk : Fintype.card α < k) :
    σ.cycleCount k = 0 :=
  cycleCount_eq_zero_of_lt σ hk

/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has $|\alpha|$ cycles of length $1$
and no cycles of any other length. -/
@[simp]
theorem cycleCount_one_perm (k : ℕ) :
    (1 : Perm α).cycleCount k = if k = 1 then Fintype.card α else 0 :=
  one_cycleCount k

/-- Group inversion preserves all cycle counts. -/
@[simp]
theorem cycleCount_inv (σ : Perm α) (k : ℕ) : σ⁻¹.cycleCount k = σ.cycleCount k := by
  rw [cycleCount_eq_count_parts_partition, cycleCount_eq_count_parts_partition, parts_partition,
    parts_partition, cycleType_inv, supportFinset_inv]

end CycleCountAPI

section OrbitAndCycleLengthBridges

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `σ.cycleCount k` equals the number of distinct cycle orbits of $\sigma$ of cardinality $k$. -/
theorem cycleCount_eq_card_filter_cycleOrbit (σ : Perm α) (k : ℕ) :
    σ.cycleCount k = #((Finset.univ.image σ.cycleOrbit).filter fun O ↦ #O = k) :=
  cycleCount_eq_card_cycleOrbit_filter σ k

/-- Counting points by cycle length: $k \cdot \sigma.\mathrm{cycleCount}\ k$ equals the number of
elements $x \in \alpha$ whose cycle under $\sigma$ has length $k$. -/
theorem mul_cycleCount_eq_card_filter_cycleLength (σ : Perm α) (k : ℕ) :
    k * σ.cycleCount k = #(Finset.univ.filter fun x : α ↦ σ.cycleLength x = k) :=
  mul_cycleCount_eq_card_filter σ k

/-- Partitioning $\alpha$ by cycle lengths yields
$\sum_{k=1}^{|\alpha|} k \cdot \sigma.\mathrm{cycleCount}\ k = |\alpha|$. -/
theorem sum_mul_cycleCount_eq_card (σ : Perm α) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card α), k * σ.cycleCount k = Fintype.card α :=
  sum_Icc_mul_cycleCount_eq_card σ

/-- Grouping cycle orbits by cardinality yields
$\sum_{k=1}^{|\alpha|} \sigma.\mathrm{cycleCount}\ k = \sigma.\mathrm{totalCycleCount}$. -/
theorem sum_cycleCount_eq_totalCycleCount (σ : Perm α) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card α), σ.cycleCount k = σ.totalCycleCount := by
  simp_rw [cycleCount_eq_card_filter_cycleOrbit]
  rw [totalCycleCount_def]
  refine (Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (s := Finset.univ.image σ.cycleOrbit) (t := Finset.Icc 1 (Fintype.card α)) ?_).symm
  intro O hO
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hO)
  rw [Finset.mem_coe, Finset.mem_Icc, card_cycleOrbit]
  exact ⟨σ.one_le_cycleLength x, σ.cycleLength_le_card x⟩

/-- Any initial cycle-length sum of weighted cycle counts is at most $|\alpha|$. -/
theorem sum_mul_cycleCount_le_card (σ : Perm α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, k * σ.cycleCount k ≤ Fintype.card α := by
  rw [← cycleSum_cycleVec_eq]
  exact cycleSum_cycleVec_le_card m σ

/-- Any initial sum of cycle counts $\sum_{k=1}^m \sigma.\mathrm{cycleCount}\ k$ is at most
$|\alpha|$. -/
theorem sum_cycleCount_le_card (σ : Perm α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, σ.cycleCount k ≤ Fintype.card α := by
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (σ.sum_mul_cycleCount_le_card m)
  exact Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hk).1

/-- Relabelling a finite type along a bijection preserves all cycle counts. -/
@[simp]
theorem cycleCount_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) (k : ℕ) : (e.permCongr σ).cycleCount k = σ.cycleCount k := by
  rcases k with _ | k
  · simp
  · have hlen (x : α) : (e.permCongr σ).cycleLength (e x) = σ.cycleLength x := by
      have hiff (m : ℕ) : (e.permCongr σ).cycleLength (e x) ∣ m ↔ σ.cycleLength x ∣ m := by
        rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd]
        have hpow : ∀ n : ℕ, ((e.permCongr σ) ^ n) (e x) = e ((σ ^ n) x) := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih => simp [pow_succ', ih]
        rw [hpow, e.injective.eq_iff]
      exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)
    have hlen' (y : β) : (e.permCongr σ).cycleLength y = σ.cycleLength (e.symm y) := by
      simpa using hlen (e.symm y)
    have hcard :
        #(Finset.univ.filter fun y : β ↦ (e.permCongr σ).cycleLength y = k + 1) =
          #(Finset.univ.filter fun x : α ↦ σ.cycleLength x = k + 1) := by
      refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ h ↦ e.symm.injective h) (fun x hx ↦ ?_)
      · rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hlen' y]
        exact hy.2
      · rw [Finset.mem_filter] at hx
        refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply x⟩
        rw [hlen x, hx.2]
    have hmul : (k + 1) * (e.permCongr σ).cycleCount (k + 1) = (k + 1) * σ.cycleCount (k + 1) := by
      rw [mul_cycleCount_eq_card_filter_cycleLength, mul_cycleCount_eq_card_filter_cycleLength,
        hcard]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

end OrbitAndCycleLengthBridges

section AvoidCycles

/-- The number of permutations in $\mathrm{Perm}(\alpha)$ having no cycles of length
$1 \le j \le k$. -/
@[expose] def avoidCyclesCount (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : ℕ :=
  #((Finset.univ : Finset (Perm α)).filter fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0)

/-- Definitional unfolding of `Equiv.Perm.avoidCyclesCount`. -/
theorem avoidCyclesCount_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    avoidCyclesCount α k =
      #((Finset.univ : Finset (Perm α)).filter fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) :=
  rfl

/-- The probability under the uniform measure on $\mathrm{Perm}(\mathrm{Fin}\ n)$ (equipped with
the discrete $\sigma$-algebra `⊤`) that a random permutation has no cycles of length
$1 \le j \le k$. -/
@[expose] noncomputable def avoidCyclesProb (n k : ℕ) : ℝ := noShortCyclesProb k n

/-- Definitional unfolding of `Equiv.Perm.avoidCyclesProb`. -/
theorem avoidCyclesProb_def (n k : ℕ) :
    avoidCyclesProb n k =
      let _ : MeasurableSpace (Perm (Fin n)) := ⊤
      (uniformMeasure (Fin n)).real
        {σ : Perm (Fin n) | ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0} := by
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [avoidCyclesProb, uniformMeasure_real_noShortCycles (Fin n) k, Fintype.card_fin]

/-- On an empty type $\alpha$, the unique permutation trivially avoids all cycles of length
$1 \le j \le k$, so `avoidCyclesCount α k = 1`. -/
@[simp]
theorem avoidCyclesCount_zero_card {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (k : ℕ) : avoidCyclesCount α k = 1 := by
  rw [avoidCyclesCount_def]
  have huniv :
      ((Finset.univ : Finset (Perm α)).filter fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) =
        {1} := by
    ext σ
    simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.card_singleton]

/-- With cutoff $k = 0$, every permutation in $\mathrm{Perm}(\alpha)$ vacuously avoids all cycles of
length $1 \le j \le 0$. -/
@[simp]
theorem avoidCyclesCount_zero_cutoff (α : Type*) [Fintype α] [DecidableEq α] :
    avoidCyclesCount α 0 = (Fintype.card α).factorial := by
  rw [avoidCyclesCount_def]
  simp [Fintype.card_perm]

/-- Expressing `avoidCyclesProb n k` as the ratio `avoidCyclesCount (Fin n) k / n!`. -/
theorem avoidCyclesProb_eq_avoidCyclesCount (n k : ℕ) :
    avoidCyclesProb n k = (avoidCyclesCount (Fin n) k : ℝ) / (n.factorial : ℝ) := by
  rw [avoidCyclesProb, noShortCyclesProb_def, avoidCyclesCount_def]
  congr 3
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleVec_eq_zero_iff]

/-- For any finite type $\alpha$ with $|\alpha| = n$ and any discrete-singleton measurable space
on $\mathrm{Perm}(\alpha)$, the uniform-measure probability of avoiding cycles of length
$1 \le j \le k$ equals `avoidCyclesProb n k`. -/
theorem avoidCyclesProb_of_card_eq (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] {n : ℕ}
    (hα : Fintype.card α = n) (k : ℕ) :
    (uniformMeasure α).real {σ : Perm α | ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0} =
      avoidCyclesProb n k := by
  rw [uniformMeasure_real_noShortCycles α k, hα, avoidCyclesProb]

/-- For $n = 0$, the avoidance probability equals $1$. -/
@[simp]
theorem avoidCyclesProb_zero (k : ℕ) : avoidCyclesProb 0 k = 1 :=
  noShortCyclesProb_zero k

/-- For cutoff $k = 0$, the avoidance probability equals $1$. -/
@[simp]
theorem avoidCyclesProb_zero_cutoff (n : ℕ) : avoidCyclesProb n 0 = 1 :=
  noShortCyclesProb_zero_left n

/-- Every short-cycle avoidance probability is nonnegative. -/
theorem avoidCyclesProb_nonneg (n k : ℕ) : 0 ≤ avoidCyclesProb n k :=
  noShortCyclesProb_nonneg k n

/-- Every short-cycle avoidance probability is at most $1$. -/
theorem avoidCyclesProb_le_one (n k : ℕ) : avoidCyclesProb n k ≤ 1 :=
  noShortCyclesProb_le_one k n

/-- When $1 \le n \le k$, no permutation on $\mathrm{Fin}\ n$ can avoid all cycles of length
$1 \le j \le k$, so `avoidCyclesProb n k = 0`. -/
theorem avoidCyclesProb_eq_zero_of_pos_of_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    avoidCyclesProb n k = 0 :=
  noShortCyclesProb_eq_zero_of_le hn hnk

/-- Combinatorial cycle-contraction recurrence for short-cycle avoidance: for $m \ge 1$ and
$k \in \mathbb{N}$, $m \cdot \mathrm{avoidCyclesProb}\ m\ k$ equals
$\sum_{r = 0}^{m - k - 1} \mathrm{avoidCyclesProb}\ r\ k$. -/
theorem nat_mul_avoidCyclesProb {m k : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * avoidCyclesProb m k = ∑ r ∈ Finset.range (m - k), avoidCyclesProb r k := by
  rcases le_or_gt m k with hmk | hkm
  · rw [avoidCyclesProb_eq_zero_of_pos_of_le hm hmk, mul_zero, Nat.sub_eq_zero_of_le hmk,
      Finset.range_zero, Finset.sum_empty]
  · exact mul_noShortCyclesProb_eq_sum hkm

end AvoidCycles

section JointCyclePrefixAndPoisson

/-- Exact joint cycle-prefix probability under the uniform measure on
$\mathrm{Perm}(\mathrm{Fin}\ n)$: the probability that the first $k$ cycle counts equal
$c : \mathrm{Fin}\ k \to \mathbb{N}$ vanishes if $\sum_{i < k} (i + 1) c_i > n$, and otherwise
equals $\bigl(\prod_{i < k} ((i + 1)^{c_i} c_i!)^{-1}\bigr) \cdot
\mathrm{avoidCyclesProb}\bigl(n - \sum_{i < k} (i + 1) c_i,\, k\bigr)$. -/
theorem uniformMeasure_real_cycleCount_fin_eq (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (c : Fin k → ℕ) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | ∀ i : Fin k, σ.cycleCount (i.val + 1) = c i} =
      if ∑ i : Fin k, (i.val + 1) * c i ≤ n then
        (∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
          avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k
      else 0 := by
  have heq : {σ : Perm (Fin n) | ∀ i : Fin k, σ.cycleCount (i.val + 1) = c i} =
      {σ : Perm (Fin n) | cycleVec k σ = c} := by
    ext σ
    simp [funext_iff, cycleVec_apply]
  rw [heq]
  split_ifs with hS
  · rw [uniformMeasure_real_cycleVec_eq_of_le (Fin n) (by rwa [Fintype.card_fin]),
      Fintype.card_fin, avoidCyclesProb]
    simp_rw [one_div]
  · exact uniformMeasure_real_cycleVec_eq_zero_of_lt (Fin n) (by rw [Fintype.card_fin]; omega)

/-- Exact singleton probability under the finite product of independent Poisson measures with
rates $1 / (i + 1)$ for $0 \le i < k$. -/
theorem poissonCycleProduct_real_singleton (k : ℕ) (c : Fin k → ℕ) :
    (Measure.pi fun i : Fin k ↦
        ProbabilityTheory.poissonMeasure ⟨((i.val : ℝ) + 1)⁻¹, by positivity⟩).real {c} =
      Real.exp (-(harmonic k : ℝ)) *
        ∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹ := by
  have hpi : (Measure.pi fun i : Fin k ↦
      ProbabilityTheory.poissonMeasure ⟨((i.val : ℝ) + 1)⁻¹, by positivity⟩) =
        poissonCycleMeasure k := by
    rw [poissonCycleMeasure_def]
    congr 1
  rw [hpi, poissonCycleMeasure_real_singleton]
  simp_rw [one_div]

/-- Exact multiplicative Poisson comparison for the joint law of the first $k$ cycle counts of a
uniform random permutation in $\mathrm{Perm}(\mathrm{Fin}\ n)$. -/
theorem uniformMeasure_real_cycleCount_fin_eq_poissonMeasure (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (c : Fin k → ℕ) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | ∀ i : Fin k, σ.cycleCount (i.val + 1) = c i} =
      (Measure.pi fun i : Fin k ↦
          ProbabilityTheory.poissonMeasure ⟨((i.val : ℝ) + 1)⁻¹, by positivity⟩).real {c} *
        (if ∑ i : Fin k, (i.val + 1) * c i ≤ n then
          Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k
        else 0) := by
  rw [uniformMeasure_real_cycleCount_fin_eq, poissonCycleProduct_real_singleton]
  split_ifs with hS
  · calc
      (∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
          avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k =
        (Real.exp (-(harmonic k : ℝ)) * Real.exp (harmonic k : ℝ)) *
          ((∏ i : Fin k, ((((i.val : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
            avoidCyclesProb (n - ∑ i : Fin k, (i.val + 1) * c i) k) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = _ := by ring
  · rw [mul_zero]

end JointCyclePrefixAndPoisson

section Witnesses

private lemma cycleCount_finRotate_three_eq {k : ℕ} (hk : 1 ≤ k) :
    k * (finRotate 3).cycleCount k = if k = 3 then 3 else 0 := by
  have hlen (x : Fin 3) : (finRotate 3).cycleLength x = 3 := by
    rw [cycleLength_eq_iff (by decide : 0 < 3)]
    refine ⟨?_, fun m hm0 hm3 ↦ ?_⟩
    · fin_cases x <;> decide
    · interval_cases m <;> fin_cases x <;> decide
  rw [mul_cycleCount_eq_card_filter_cycleLength]
  simp_rw [hlen]
  split_ifs with h3
  · subst h3
    simp
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ h3 (Finset.mem_filter.mp hx).2.symm

private lemma cycleCount_swap01_fin_three_eq {k : ℕ} (hk : 1 ≤ k) :
    k * (Equiv.swap (0 : Fin 3) 1).cycleCount k = if k = 1 then 1 else if k = 2 then 2 else 0 := by
  have h0 : (Equiv.swap (0 : Fin 3) 1).cycleLength 0 = 2 := by
    rw [cycleLength_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm0 hm2 ↦ ?_⟩
    have : m = 1 := by omega
    subst this
    decide
  have h1 : (Equiv.swap (0 : Fin 3) 1).cycleLength 1 = 2 := by
    rw [cycleLength_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm0 hm2 ↦ ?_⟩
    have : m = 1 := by omega
    subst this
    decide
  have h2 : (Equiv.swap (0 : Fin 3) 1).cycleLength 2 = 1 := by
    rw [cycleLength_eq_one_iff]
    decide
  have hlen (x : Fin 3) :
      (Equiv.swap (0 : Fin 3) 1).cycleLength x = if x = 2 then 1 else 2 := by
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
  rw [mul_cycleCount_eq_card_filter_cycleLength]
  simp_rw [hlen]
  have heq : (Finset.univ.filter fun x : Fin 3 ↦ (if x = 2 then 1 else 2) = k) =
      if k = 1 then {2} else if k = 2 then {0, 1} else ∅ := by
    split_ifs with h1' h2'
    · subst h1'; ext x; fin_cases x <;> decide
    · subst h2'; ext x; fin_cases x <;> decide
    · ext x; fin_cases x <;> simp [Ne.symm h1', Ne.symm h2']
  rw [heq]
  split_ifs with h1' h2'
  · simp
  · simp [Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  · simp

/-- Concrete cycle-count separation witness on `Fin 3`: `finRotate 3` avoids cycles of length
$1$ and $2$ while having one $3$-cycle, whereas `Equiv.swap 0 1` has one $1$-cycle and one
$2$-cycle and does not avoid cycles of length $1$ and $2$. -/
theorem exists_cycleCount_ne_fin_three :
    ∃ σ τ : Perm (Fin 3),
      (∀ j ∈ Finset.Icc 1 2, σ.cycleCount j = 0) ∧
      σ.cycleCount 3 = 1 ∧
      τ.cycleCount 1 = 1 ∧
      τ.cycleCount 2 = 1 ∧
      ¬ (∀ j ∈ Finset.Icc 1 2, τ.cycleCount j = 0) := by
  have hrot1 : (finRotate 3).cycleCount 1 = 0 := by
    have h := cycleCount_finRotate_three_eq (k := 1) le_rfl
    rw [one_mul] at h
    exact h
  have hrot2 : (finRotate 3).cycleCount 2 = 0 := by
    have h := cycleCount_finRotate_three_eq (k := 2) (by decide)
    rw [ite_eq_right (by decide)] at h
    omega
  have hrot3 : (finRotate 3).cycleCount 3 = 1 := by
    have h := cycleCount_finRotate_three_eq (k := 3) (by decide)
    rw [ite_eq_left rfl] at h
    omega
  have hsw1 : (Equiv.swap (0 : Fin 3) 1).cycleCount 1 = 1 := by
    have h := cycleCount_swap01_fin_three_eq (k := 1) le_rfl
    rw [one_mul] at h
    exact h
  have hsw2 : (Equiv.swap (0 : Fin 3) 1).cycleCount 2 = 1 := by
    have h := cycleCount_swap01_fin_three_eq (k := 2) (by decide)
    rw [ite_eq_right (by decide), ite_eq_left rfl] at h
    omega
  refine ⟨finRotate 3, Equiv.swap 0 1, ?_, hrot3, hsw1, hsw2, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> assumption
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    omega

/-- Concrete evaluation on `Fin 4`: the probability of avoiding $1$-cycles (derangements on four
elements) equals `3 / 8`. -/
theorem avoidCyclesProb_four_one : avoidCyclesProb 4 1 = 3 / 8 := by
  have h4 := nat_mul_avoidCyclesProb (m := 4) (k := 1) (by decide)
  have h3 := nat_mul_avoidCyclesProb (m := 3) (k := 1) (by decide)
  have h2 := nat_mul_avoidCyclesProb (m := 2) (k := 1) (by decide)
  have h1 : avoidCyclesProb 1 1 = 0 := avoidCyclesProb_eq_zero_of_pos_of_le le_rfl le_rfl
  rw [show (4 - 1 : ℕ) = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h4
  rw [show (3 - 1 : ℕ) = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at h3
  rw [show (2 - 1 : ℕ) = 1 by decide, Finset.sum_range_one] at h2
  simp only [avoidCyclesProb_zero] at h4 h3 h2
  norm_num at h4 h3 h2
  linarith

/-- Active probability-space witness on `Perm (Fin 4)` equipped with `⊤`, realizing
`avoidCyclesProb 4 1 = 3 / 8` and the exact cycle-prefix law at `c = ![1, 0]`. -/
theorem exists_measurableSpace_perm_fin_four_cycleCount :
    ∃ (m : MeasurableSpace (Perm (Fin 4))),
      @IsProbabilityMeasure (Perm (Fin 4)) m (@uniformMeasure (Fin 4) m) ∧
      (@uniformMeasure (Fin 4) m).real
        {σ : Perm (Fin 4) | ∀ j ∈ Finset.Icc 1 1, σ.cycleCount j = 0} = 3 / 8 ∧
      (@uniformMeasure (Fin 4) m).real
        {σ : Perm (Fin 4) | ∀ i : Fin 2, σ.cycleCount (i.val + 1) = ![1, 0] i} = 1 / 3 := by
  let _ : MeasurableSpace (Perm (Fin 4)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin 4)) := ⟨fun _ ↦ trivial⟩
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · rw [avoidCyclesProb_of_card_eq (Fin 4) (Fintype.card_fin 4) 1, avoidCyclesProb_four_one]
  · rw [uniformMeasure_real_cycleCount_fin_eq]
    have hS : ∑ i : Fin 2, (i.val + 1) * ![1, 0] i = 1 := by simp [Fin.sum_univ_two]
    have h3 : avoidCyclesProb 3 2 = 1 / 3 := by
      have h3' := nat_mul_avoidCyclesProb (m := 3) (k := 2) (by decide)
      rw [show (3 - 2 : ℕ) = 1 by decide, Finset.sum_range_one, avoidCyclesProb_zero] at h3'
      norm_num at h3'
      linarith
    rw [hS, ite_eq_left (by decide), show (4 - 1 : ℕ) = 3 by decide, h3]
    simp [Fin.prod_univ_two]

end Witnesses

end Equiv.Perm
