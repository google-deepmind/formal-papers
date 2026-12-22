module

public import PaperLib.Probability.BranchingProcess.ContinuousTime.Defs
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Continuous-Time Markov Branching Semigroups and Backward Kolmogorov Equations
This module constructs the minimal Feller–Duhamel transition semigroup of a continuous-time
monotype Markov branching process directly on canonical measures `MeasureTheory.Measure ℕ`,
additive convolution powers `MeasureTheory.Measure.convolutionPower`, and probability generating
functions `TauCeti.Probability.pgf`. Starting from discrete convolution powers and clamped Duhamel
iterates, we construct the single-ancestor measures $\nu_t$, $i$-ancestor transition laws
$P_i(t) = \nu_t^{\ast i}$, transition probabilities $P_{ij}(t)$, and generating functions
$F(t; s)$ and $\widehat{F}(t; s) = F(t; q s) / q$, establishing the backward Kolmogorov ODE,
Lipschitz Grönwall uniqueness, honesty under finite branching mean, extinction-root invariance,
functional semigroup composition, branching power laws, and Chapman–Kolmogorov equations.

## Main declarations
- `ProbabilityTheory.mbpConvPowSeq`, `ProbabilityTheory.mbpDuhamelSeq`,
  `ProbabilityTheory.mbpSingleProb`, `ProbabilityTheory.mbpSingleMeasure`,
  `ProbabilityTheory.mbpTransitionMeasure`, `ProbabilityTheory.mbpTransitionProb`,
  `ProbabilityTheory.mbpPGF`, `ProbabilityTheory.mbpScaledPGF`.
- `ProbabilityTheory.mbpSingleProb_eq_duhamel`,
  `ProbabilityTheory.mbpTransitionProb_one_eq_duhamel`, `ProbabilityTheory.mbpPGF_eq_duhamel`,
  `ProbabilityTheory.continuousOn_mbpPGF_Ici`, `ProbabilityTheory.hasDerivAt_mbpPGF`,
  `ProbabilityTheory.hasDerivWithinAt_mbpPGF_Ici`.
- `ProbabilityTheory.eq_mbpPGF_of_hasDerivWithinAt`, `ProbabilityTheory.mbpPGF_one`,
  `ProbabilityTheory.isProbabilityMeasure_mbpSingleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_mbpTransitionMeasure`,
  `ProbabilityTheory.tsum_mbpTransitionProb`, `ProbabilityTheory.mbpPGF_mbpExtinctionProb`,
  `ProbabilityTheory.mbpScaledPGF_one`, `ProbabilityTheory.hasDerivAt_mbpScaledPGF`,
  `ProbabilityTheory.hasDerivWithinAt_mbpScaledPGF_Ici`.
- `ProbabilityTheory.mbpPGF_add`, `ProbabilityTheory.mbpScaledPGF_add`,
  `ProbabilityTheory.pgf_mbpTransitionMeasure`,
  `ProbabilityTheory.tsum_mbpTransitionProb_mul_pow`,
  `ProbabilityTheory.mbpTransitionMeasure_add_ancestors`,
  `ProbabilityTheory.mbpTransitionProb_eq_sum_antidiagonalTuple`,
  `ProbabilityTheory.mbpTransitionMeasure_bind_sub`,
  `ProbabilityTheory.mbpTransitionMeasure_add_time`,
  `ProbabilityTheory.mbpTransitionProb_eq_tsum_mul`,
  `ProbabilityTheory.mbpTransitionProb_zero_ancestors`,
  `ProbabilityTheory.mbpTransitionProb_zero_left`.

## References
* Azam Imomov, *On conditioned limit structure of the Markov branching process without finite
  second moment*, arXiv:2201.01941 (2022) (source licensed under CC BY 4.0). -/

public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Discrete convolution powers and minimal Duhamel iterates -/

section DuhamelConstruction

/-- Discrete additive convolution power of a real sequence on `ℕ`. -/
@[expose] def mbpConvPowSeq (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => ∑ m ∈ Finset.range (j + 1), mbpConvPowSeq p k m * p (j - m)

/-- Zeroth discrete convolution power: `mbpConvPowSeq p 0 j = δ_{0, j}`. -/
@[simp, grind =]
theorem mbpConvPowSeq_zero (p : ℕ → ℝ) (j : ℕ) :
    mbpConvPowSeq p 0 j = if j = 0 then 1 else 0 := rfl

/-- Inductive step of discrete additive convolution powers on `ℕ`. -/
@[simp, grind =]
theorem mbpConvPowSeq_succ (p : ℕ → ℝ) (k j : ℕ) :
    mbpConvPowSeq p (k + 1) j = ∑ m ∈ Finset.range (j + 1), mbpConvPowSeq p k m * p (j - m) := rfl

private lemma norm_mul_pow_le {x s : ℝ} (hx : 0 ≤ x) (hs : |s| ≤ 1) (j : ℕ) :
    ‖x * s ^ j‖ ≤ x := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, abs_pow]
  exact mul_le_of_le_one_right hx (pow_le_one₀ (abs_nonneg s) hs)

private lemma summable_norm_mul_pow {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp : Summable p)
    {s : ℝ} (hs : |s| ≤ 1) : Summable (fun j : ℕ ↦ ‖p j * s ^ j‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ norm_mul_pow_le (hp0 j) hs j) hp

private lemma abs_tsum_mul_pow_le {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp : Summable p)
    {s : ℝ} (hs : |s| ≤ 1) : |∑' j : ℕ, p j * s ^ j| ≤ ∑' j : ℕ, p j := by
  have hnorm := summable_norm_mul_pow hp0 hp hs
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun j ↦ norm_mul_pow_le (hp0 j) hs j) hp)

private lemma mbpConvPowSeq_nonneg {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∀ k j, 0 ≤ mbpConvPowSeq p k j
  | 0, j => by rw [mbpConvPowSeq_zero]; split_ifs <;> norm_num
  | k + 1, j => Finset.sum_nonneg fun m _ ↦ mul_nonneg (mbpConvPowSeq_nonneg hp k m) (hp (j - m))

private lemma mbpConvPowSeq_mono {p q : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hpq : ∀ j, p j ≤ q j) :
    ∀ k j, mbpConvPowSeq p k j ≤ mbpConvPowSeq q k j
  | 0, _ => le_rfl
  | k + 1, j => Finset.sum_le_sum fun m _ ↦ mul_le_mul (mbpConvPowSeq_mono hp hpq k m)
      (hpq (j - m)) (hp (j - m)) ((mbpConvPowSeq_nonneg hp k m).trans
        (mbpConvPowSeq_mono hp hpq k m))

private lemma continuous_mbpConvPowSeq {X : Type*} [TopologicalSpace X] {p : X → ℕ → ℝ}
    (hp : ∀ j, Continuous (fun x ↦ p x j)) : ∀ k j, Continuous (fun x ↦ mbpConvPowSeq (p x) k j)
  | 0, _ => continuous_const
  | k + 1, _ => by
    simp only [mbpConvPowSeq_succ]; have ih := continuous_mbpConvPowSeq hp k; fun_prop

private lemma tendsto_mbpConvPowSeq_filter {α : Type*} {l : Filter α} {p : α → ℕ → ℝ} {q : ℕ → ℝ}
    (hp : ∀ j, Tendsto (fun x ↦ p x j) l (𝓝 (q j))) :
    ∀ k j, Tendsto (fun x ↦ mbpConvPowSeq (p x) k j) l (𝓝 (mbpConvPowSeq q k j))
  | 0, _ => tendsto_const_nhds
  | k + 1, j =>
    tendsto_finsetSum _ fun m _ ↦ (tendsto_mbpConvPowSeq_filter hp k m).mul (hp (j - m))

private lemma tendsto_mbpConvPowSeq {p : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (hp : ∀ j, Tendsto (fun n ↦ p n j) atTop (𝓝 (q j))) :
    ∀ k j, Tendsto (fun n ↦ mbpConvPowSeq (p n) k j) atTop (𝓝 (mbpConvPowSeq q k j)) :=
  tendsto_mbpConvPowSeq_filter hp

private lemma hasSum_mbpConvPowSeq_mul_pow {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    {s : ℝ} (hs : |s| ≤ 1) :
    ∀ k : ℕ, HasSum (fun j : ℕ ↦ mbpConvPowSeq p k j * s ^ j) ((∑' j : ℕ, p j * s ^ j) ^ k)
  | 0 => by
    rw [pow_zero]
    simpa using hasSum_single (f := fun j : ℕ ↦ mbpConvPowSeq p 0 j * s ^ j) 0 fun j hj ↦ by
      simp [hj]
  | k + 1 => by
    have hk := hasSum_mbpConvPowSeq_mul_pow hp0 hp_sum hs k
    have hk1 : Summable (mbpConvPowSeq p k) := by
      simpa using (hasSum_mbpConvPowSeq_mul_pow hp0 hp_sum (s := 1) (by norm_num) k).summable
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_mul_pow (mbpConvPowSeq_nonneg hp0 k) hk1 hs)
      (summable_norm_mul_pow hp0 hp_sum hs)
    rw [hk.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun j ↦ ?_
    rw [mbpConvPowSeq_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc mbpConvPowSeq p k m * p (j - m) * s ^ j
        = mbpConvPowSeq p k m * p (j - m) * (s ^ m * s ^ (j - m)) := by
          rw [← pow_add, Nat.add_sub_of_le hmj]
      _ = (mbpConvPowSeq p k m * s ^ m) * (p (j - m) * s ^ (j - m)) := by ring

private lemma mbpConvPowSeq_le_one {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    (hp_le : ∑' j : ℕ, p j ≤ 1) (k j : ℕ) : mbpConvPowSeq p k j ≤ 1 := by
  have hhs1 : HasSum (mbpConvPowSeq p k) ((∑' m : ℕ, p m) ^ k) := by
    simpa using hasSum_mbpConvPowSeq_mul_pow hp0 hp_sum (s := 1) (by norm_num) k
  exact (hhs1.summable.le_tsum j fun m _ ↦ mbpConvPowSeq_nonneg hp0 k m).trans
    (hhs1.tsum_eq.trans_le (pow_le_one₀ (tsum_nonneg hp0) hp_le))

private lemma mbpConvPowSeq_eq_sum_antidiagonalTuple (p : ℕ → ℝ) :
    ∀ i j : ℕ, mbpConvPowSeq p i j = ∑ x ∈ Finset.Nat.antidiagonalTuple i j, ∏ r : Fin i, p (x r)
  | 0, 0 => by simp
  | 0, n + 1 => by rw [mbpConvPowSeq_zero, Finset.Nat.antidiagonalTuple_zero_succ]; simp
  | i + 1, j => by
    rw [mbpConvPowSeq_succ]; simp_rw [mbpConvPowSeq_eq_sum_antidiagonalTuple p i, Finset.sum_mul]
    refine (Finset.sum_sigma (Finset.range (j + 1)) (Finset.Nat.antidiagonalTuple i)
      (fun z ↦ (∏ r : Fin i, p (z.2 r)) * p (j - z.1))).symm.trans ?_
    refine Finset.sum_bij (fun (z : Σ m : ℕ, Fin i → ℕ) _ ↦ Fin.snoc z.2 (j - z.1))
      (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_) (fun x hx ↦ ?_) (fun z _ ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
        Finset.Nat.mem_antidiagonalTuple] at hz ⊢
      rw [Fin.sum_univ_castSucc]; simp [hz.2, Nat.add_sub_of_le hz.1]
    · simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
        Finset.Nat.mem_antidiagonalTuple] at hz₁ hz₂
      have hinit : z₁.2 = z₂.2 := by simpa [Fin.init_snoc] using congrArg Fin.init heq
      have hm : z₁.1 = z₂.1 := by rw [← hz₁.2, ← hz₂.2, hinit]
      exact Sigma.ext hm (by simpa [hm] using hinit)
    · simp only [Finset.Nat.mem_antidiagonalTuple] at hx
      let m : ℕ := ∑ r : Fin i, x (Fin.castSucc r)
      have hsplit : m + x (Fin.last i) = j := by simpa [m, Fin.sum_univ_castSucc] using hx
      refine ⟨⟨m, Fin.init x⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
          Finset.Nat.mem_antidiagonalTuple]
        exact ⟨Nat.le.intro hsplit, rfl⟩
      · rw [show j - m = x (Fin.last i) by omega, Fin.snoc_init_self]
    · rw [Fin.prod_univ_castSucc]; simp

private lemma integral_neg_a_one_mul_exp (a : ℕ → ℝ) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, (-a 1) * Real.exp (a 1 * (T - u)) = 1 - Real.exp (a 1 * T) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) T, HasDerivAt (fun v : ℝ ↦ Real.exp (a 1 * (T - v)))
      ((-a 1) * Real.exp (a 1 * (T - u))) u := fun u _ ↦
    (((hasDerivAt_id' u).const_sub T).const_mul (a 1)).exp.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]; simp

private lemma exp_a_one_sub_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t u : ℝ}
    (hut : u ≤ t) : Real.exp (a 1 * (t - u)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha.a_one_lt_zero.le (sub_nonneg.mpr hut))

private lemma summable_rates_ge_two {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    Summable (fun k : ℕ ↦ if k < 2 then 0 else a k) :=
  Summable.of_norm_bounded ha.summable_abs fun k ↦ by
    split_ifs; exacts [by simp, by rw [Real.norm_eq_abs]]

private lemma a_zero_add_tsum_ge_two {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    a 0 + (∑' k : ℕ, if k < 2 then 0 else a k) = -a 1 := by
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then a 0 else 0) (a 0) := by
    convert hasSum_single (0 : ℕ) (f := fun k ↦ if k = 0 then a 0 else 0) fun k hk ↦
      ite_eq_right_iff.mpr (absurd · hk); simp
  have hsum := h0.add (summable_rates_ge_two ha).hasSum
  have heq : (fun k : ℕ ↦ (if k = 0 then a 0 else 0) + (if k < 2 then 0 else a k)) =
      fun k : ℕ ↦ if k = 1 then 0 else a k := by ext k; rcases k with _ | _ | k <;> simp
  rw [heq] at hsum; rw [← hsum.tsum_eq, ha.tsum_ite_ne_one]

private noncomputable def mbpBranchingKernel (a p : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a 0 else 0) + ∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq p k j

private lemma summable_mbpBranchingKernel_tail {a p : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (hp0 : ∀ j, 0 ≤ p j) (hp_sum : Summable p) (hp_le : ∑' j : ℕ, p j ≤ 1) (j : ℕ) :
    Summable (fun k : ℕ ↦ if k < 2 then 0 else a k * mbpConvPowSeq p k j) :=
  Summable.of_norm_bounded ha.summable_abs fun k ↦ by
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpConvPowSeq_nonneg hp0 k j)]
      exact mul_le_of_le_one_right (abs_nonneg _) (mbpConvPowSeq_le_one hp0 hp_sum hp_le k j)

private lemma mbpBranchingKernel_nonneg {a p : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (hp0 : ∀ j, 0 ≤ p j) (j : ℕ) : 0 ≤ mbpBranchingKernel a p j :=
  add_nonneg (by split_ifs; exacts [ha.a_zero_pos.le, le_rfl]) <| tsum_nonneg fun k ↦ by
    split_ifs with hk; exacts [le_rfl,
      mul_nonneg (ha.nonneg_of_ne_one (by omega)) (mbpConvPowSeq_nonneg hp0 k j)]

private lemma sum_mbpBranchingKernel_le {a p : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (hp0 : ∀ j, 0 ≤ p j) (hp_sum : Summable p) (hp_le : ∑' j : ℕ, p j ≤ 1) (S : Finset ℕ) :
    ∑ j ∈ S, mbpBranchingKernel a p j ≤ -a 1 := by
  simp only [mbpBranchingKernel, Finset.sum_add_distrib]
  have h0_le : (∑ j ∈ S, if j = 0 then a 0 else 0) ≤ a 0 := by
    rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, ha.a_zero_pos.le]
  have hswap : (∑ j ∈ S, ∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq p k j) =
      ∑' k : ℕ, ∑ j ∈ S, if k < 2 then 0 else a k * mbpConvPowSeq p k j :=
    (Summable.tsum_finsetSum fun j _ ↦
      summable_mbpBranchingKernel_tail ha hp0 hp_sum hp_le j).symm
  have htail_le : (∑' k : ℕ, ∑ j ∈ S, if k < 2 then 0 else a k * mbpConvPowSeq p k j) ≤
      ∑' k : ℕ, if k < 2 then 0 else a k := by
    refine (summable_sum fun j _ ↦
      summable_mbpBranchingKernel_tail ha hp0 hp_sum hp_le j).tsum_le_tsum (fun k ↦ ?_)
      (summable_rates_ge_two ha)
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte, Finset.sum_const_zero, le_rfl]
    · simp only [hk, ↓reduceIte, ← Finset.mul_sum]
      have hhs1 : HasSum (mbpConvPowSeq p k) ((∑' m : ℕ, p m) ^ k) := by
        simpa using hasSum_mbpConvPowSeq_mul_pow hp0 hp_sum (s := 1) (by norm_num) k
      exact mul_le_of_le_one_right (ha.nonneg_of_ne_one (by omega))
        ((hhs1.summable.sum_le_tsum S fun m _ ↦ mbpConvPowSeq_nonneg hp0 k m).trans
          (hhs1.tsum_eq.trans_le (pow_le_one₀ (tsum_nonneg hp0) hp_le)))
  linarith [a_zero_add_tsum_ge_two ha]

private lemma continuous_mbpBranchingKernel {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {p : ℝ → ℕ → ℝ} (hp0 : ∀ u j, 0 ≤ p u j) (hp_cont : ∀ j, Continuous (fun u ↦ p u j))
    (hp_sum : ∀ u, Summable (p u)) (hp_le : ∀ u, ∑' j : ℕ, p u j ≤ 1) (j : ℕ) :
    Continuous (fun u ↦ mbpBranchingKernel a (p u) j) := by
  refine continuous_const.add (continuous_tsum (fun k ↦ ?_) ha.summable_abs fun k u ↦ ?_)
  · by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]; exact continuous_const.mul (continuous_mbpConvPowSeq hp_cont k j)
  · split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpConvPowSeq_nonneg (hp0 u) k j)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (mbpConvPowSeq_le_one (hp0 u) (hp_sum u) (hp_le u) k j)

/-- Minimal Duhamel singleton-weight iterates `mbpDuhamelSeq a n t j` of a continuous-time Markov
branching intensity sequence `a` at step `n`, clamped at `max t 0`. -/
@[expose] noncomputable def mbpDuhamelSeq (a : ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, t, j => if j = 1 then Real.exp (a 1 * max t 0) else 0
  | n + 1, t, j =>
    (if j = 1 then Real.exp (a 1 * max t 0) else 0) +
      ∫ u in (0 : ℝ)..(max t 0), Real.exp (a 1 * (max t 0 - u)) *
        ((if j = 0 then a 0 else 0) +
          ∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq (mbpDuhamelSeq a n u) k j)

/-- Zeroth Duhamel iterate: `mbpDuhamelSeq a 0 t j = δ_{1, j} exp(a₁ max(t, 0))`. -/
@[simp, grind =]
theorem mbpDuhamelSeq_zero (a : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    mbpDuhamelSeq a 0 t j = if j = 1 then Real.exp (a 1 * max t 0) else 0 := by rfl

/-- Inductive Duhamel recurrence step for `mbpDuhamelSeq a (n + 1) t j`. -/
@[grind =]
theorem mbpDuhamelSeq_succ (a : ℕ → ℝ) (n : ℕ) (t : ℝ) (j : ℕ) :
    mbpDuhamelSeq a (n + 1) t j = (if j = 1 then Real.exp (a 1 * max t 0) else 0) +
      ∫ u in (0 : ℝ)..(max t 0), Real.exp (a 1 * (max t 0 - u)) * ((if j = 0 then a 0 else 0) +
        ∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq (mbpDuhamelSeq a n u) k j) := rfl

private lemma mbpDuhamelSeq_succ_eq_kernel (a : ℕ → ℝ) (n : ℕ) (t : ℝ) (j : ℕ) :
    mbpDuhamelSeq a (n + 1) t j = (if j = 1 then Real.exp (a 1 * max t 0) else 0) +
      ∫ u in (0 : ℝ)..(max t 0),
        Real.exp (a 1 * (max t 0 - u)) * mbpBranchingKernel a (mbpDuhamelSeq a n u) j := rfl

/-- For `t ≤ 0`, every Duhamel iterate evaluates to `δ_{1, j}` unconditionally. -/
theorem mbpDuhamelSeq_of_nonpos (a : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) (j : ℕ) :
    mbpDuhamelSeq a n t j = if j = 1 then 1 else 0 := by
  have hmax : max t 0 = 0 := max_eq_right ht
  cases n <;> simp [mbpDuhamelSeq_succ, hmax]

private lemma mbpDuhamelSeq_props {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    ∀ n : ℕ, (∀ t j, 0 ≤ mbpDuhamelSeq a n t j) ∧
      (∀ j, Continuous (fun t ↦ mbpDuhamelSeq a n t j)) ∧
      (∀ t, Summable (mbpDuhamelSeq a n t) ∧ ∑' j : ℕ, mbpDuhamelSeq a n t j ≤ 1)
  | 0 => by
    refine ⟨fun t j ↦ ?_, fun j ↦ ?_, fun t ↦ ?_⟩
    · rw [mbpDuhamelSeq_zero]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
    · by_cases hj : j = 1
      · subst hj; simpa only [mbpDuhamelSeq_zero, ↓reduceIte] using
          (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (a 1 * max t 0))
      · simpa only [mbpDuhamelSeq_zero, hj, ↓reduceIte] using continuous_const
    · have h1 : HasSum (mbpDuhamelSeq a 0 t) (Real.exp (a 1 * max t 0)) := by
        simpa using hasSum_single (f := mbpDuhamelSeq a 0 t) 1 fun j hj ↦ by simp [hj]
      exact ⟨h1.summable, h1.tsum_eq.trans_le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg ha.a_one_lt_zero.le (le_max_right t 0)))⟩
  | n + 1 => by
    obtain ⟨h_nonneg, h_cont, h_sum_le⟩ := mbpDuhamelSeq_props ha n
    have hg_cont := continuous_mbpBranchingKernel ha h_nonneg h_cont
      (fun u ↦ (h_sum_le u).1) (fun u ↦ (h_sum_le u).2)
    have hsucc_nonneg : ∀ t j, 0 ≤ mbpDuhamelSeq a (n + 1) t j := fun t j ↦
      add_nonneg (by split_ifs; exacts [(Real.exp_pos _).le, le_rfl])
        (intervalIntegral.integral_nonneg (le_max_right t 0) fun u _ ↦
          mul_nonneg (Real.exp_pos _).le (mbpBranchingKernel_nonneg ha (h_nonneg u) j))
    have hsucc_cont : ∀ j, Continuous (fun t ↦ mbpDuhamelSeq a (n + 1) t j) := fun j ↦ by
      have hfactor : ∀ t : ℝ, mbpDuhamelSeq a (n + 1) t j =
          (if j = 1 then Real.exp (a 1 * max t 0) else 0) + Real.exp (a 1 * max t 0) *
            ∫ u in (0 : ℝ)..(max t 0),
              Real.exp (-a 1 * u) * mbpBranchingKernel a (mbpDuhamelSeq a n u) j := fun t ↦ by
        rw [mbpDuhamelSeq_succ_eq_kernel, ← intervalIntegral.integral_const_mul]
        congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring
      simp_rw [hfactor]
      have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun b₁ b₂ ↦
        Continuous.intervalIntegrable ((by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-a 1 * u)).mul (hg_cont j)) b₁ b₂) 0
      have hfirst : Continuous (fun t : ℝ ↦ if j = 1 then Real.exp (a 1 * max t 0) else 0) := by
        by_cases hj : j = 1
        · subst hj; simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (a 1 * max t 0))
        · simp only [hj, ↓reduceIte]; exact continuous_const
      exact hfirst.add ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (a 1 * max t 0)).mul
        (hprim.comp (continuous_id.max continuous_const)))
    refine ⟨hsucc_nonneg, hsucc_cont, fun t ↦ ?_⟩
    have hfin : ∀ S : Finset ℕ, ∑ j ∈ S, mbpDuhamelSeq a (n + 1) t j ≤ 1 := fun S ↦ by
      simp only [mbpDuhamelSeq_succ_eq_kernel, Finset.sum_add_distrib]
      have h1_le : (∑ j ∈ S, if j = 1 then Real.exp (a 1 * max t 0) else 0) ≤
          Real.exp (a 1 * max t 0) := by
        rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
      have hint_j : ∀ j ∈ S, IntervalIntegrable (fun u : ℝ ↦ Real.exp (a 1 * (max t 0 - u)) *
          mbpBranchingKernel a (mbpDuhamelSeq a n u) j) volume 0 (max t 0) := fun j _ ↦
        Continuous.intervalIntegrable ((by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (a 1 * (max t 0 - u))).mul (hg_cont j)) 0 (max t 0)
      rw [← intervalIntegral.integral_finsetSum hint_j]
      have hint_le : (∫ u in (0 : ℝ)..(max t 0), ∑ j ∈ S, Real.exp (a 1 * (max t 0 - u)) *
          mbpBranchingKernel a (mbpDuhamelSeq a n u) j) ≤ 1 - Real.exp (a 1 * max t 0) := by
        rw [← integral_neg_a_one_mul_exp a (max t 0)]
        refine intervalIntegral.integral_mono_on (le_max_right t 0) (Continuous.intervalIntegrable
          (by fun_prop) 0 (max t 0)) (Continuous.intervalIntegrable (by fun_prop) 0 (max t 0))
          fun u _ ↦ ?_
        rw [← Finset.mul_sum, mul_comm (-a 1)]
        exact mul_le_mul_of_nonneg_left (sum_mbpBranchingKernel_le ha (h_nonneg u)
          (h_sum_le u).1 (h_sum_le u).2 S) (Real.exp_pos _).le
      linarith
    have hsum_succ := summable_of_sum_le (hsucc_nonneg t) hfin
    exact ⟨hsum_succ, hsum_succ.tsum_le_of_sum_le hfin⟩

/-- Nonnegativity of `mbpDuhamelSeq` under `IsMarkovBranchingRates a`. -/
theorem mbpDuhamelSeq_nonneg {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (n : ℕ) (t : ℝ)
    (j : ℕ) : 0 ≤ mbpDuhamelSeq a n t j := (mbpDuhamelSeq_props ha n).1 t j

/-- Time continuity of `mbpDuhamelSeq` under `IsMarkovBranchingRates a`. -/
theorem continuous_mbpDuhamelSeq {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (n j : ℕ) :
    Continuous (fun t ↦ mbpDuhamelSeq a n t j) := (mbpDuhamelSeq_props ha n).2.1 j

/-- Summability of `mbpDuhamelSeq a n t` over `j : ℕ` under `IsMarkovBranchingRates a`. -/
theorem summable_mbpDuhamelSeq {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (n : ℕ) (t : ℝ) :
    Summable (mbpDuhamelSeq a n t) := ((mbpDuhamelSeq_props ha n).2.2 t).1

/-- Sub-probability total mass bound `∑' j, mbpDuhamelSeq a n t j ≤ 1` under
`IsMarkovBranchingRates a`. -/
theorem tsum_mbpDuhamelSeq_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (n : ℕ) (t : ℝ) :
    ∑' j : ℕ, mbpDuhamelSeq a n t j ≤ 1 := ((mbpDuhamelSeq_props ha n).2.2 t).2

/-- Monotonicity of `mbpDuhamelSeq a n t j` in the iterate index `n` under
`IsMarkovBranchingRates a`. -/
theorem monotone_mbpDuhamelSeq {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) (j : ℕ) :
    Monotone (fun n ↦ mbpDuhamelSeq a n t j) := by
  have hstep : ∀ n : ℕ, ∀ u : ℝ, ∀ m : ℕ, mbpDuhamelSeq a n u m ≤ mbpDuhamelSeq a (n + 1) u m := by
    intro n; induction n with
    | zero =>
      intro u m; rw [mbpDuhamelSeq_succ_eq_kernel, mbpDuhamelSeq_zero]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (le_max_right u 0) fun v _ ↦
        mul_nonneg (Real.exp_pos _).le
          (mbpBranchingKernel_nonneg ha (mbpDuhamelSeq_nonneg ha 0 v) m))
    | succ n ih =>
      intro u m; rw [mbpDuhamelSeq_succ_eq_kernel, mbpDuhamelSeq_succ_eq_kernel]
      refine add_le_add le_rfl ?_
      have hg0 := continuous_mbpBranchingKernel ha (mbpDuhamelSeq_nonneg ha n)
        (continuous_mbpDuhamelSeq ha n) (summable_mbpDuhamelSeq ha n)
        (tsum_mbpDuhamelSeq_le_one ha n) m
      have hg1 := continuous_mbpBranchingKernel ha (mbpDuhamelSeq_nonneg ha (n + 1))
        (continuous_mbpDuhamelSeq ha (n + 1)) (summable_mbpDuhamelSeq ha (n + 1))
        (tsum_mbpDuhamelSeq_le_one ha (n + 1)) m
      refine intervalIntegral.integral_mono_on (le_max_right u 0)
        (Continuous.intervalIntegrable ((by fun_prop : Continuous fun v : ℝ ↦
          Real.exp (a 1 * (max u 0 - v))).mul hg0) 0 (max u 0))
        (Continuous.intervalIntegrable ((by fun_prop : Continuous fun v : ℝ ↦
          Real.exp (a 1 * (max u 0 - v))).mul hg1) 0 (max u 0)) fun v _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le
      refine (summable_mbpBranchingKernel_tail ha (mbpDuhamelSeq_nonneg ha n v)
        (summable_mbpDuhamelSeq ha n v) (tsum_mbpDuhamelSeq_le_one ha n v) m).tsum_le_tsum
        (fun k ↦ ?_) (summable_mbpBranchingKernel_tail ha (mbpDuhamelSeq_nonneg ha (n + 1) v)
          (summable_mbpDuhamelSeq ha (n + 1) v) (tsum_mbpDuhamelSeq_le_one ha (n + 1) v) m)
      split_ifs with hk; exacts [le_rfl, mul_le_mul_of_nonneg_left
        (mbpConvPowSeq_mono (mbpDuhamelSeq_nonneg ha n v) (ih v) k m)
        (ha.nonneg_of_ne_one (by omega))]
  exact monotone_nat_of_le_succ fun n ↦ hstep n t j

end DuhamelConstruction

/-! ### 2. Canonical transition measures, transition probabilities, and PGFs -/

section TransitionSemigroupDefs

/-- Minimal single-ancestor transition weight `mbpSingleProb a t j = ⨆ n, mbpDuhamelSeq a n t j`. -/
noncomputable def mbpSingleProb (a : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ := ⨆ n : ℕ, mbpDuhamelSeq a n t j

/-- Definitional unfolding of `ProbabilityTheory.mbpSingleProb`. -/
theorem mbpSingleProb_def (a : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    mbpSingleProb a t j = ⨆ n : ℕ, mbpDuhamelSeq a n t j := by rfl

/-- Single-ancestor transition measure `ν_t` on `ℕ` of a continuous-time MBP with rates `a`. -/
noncomputable def mbpSingleMeasure (a : ℕ → ℝ) (t : ℝ) : Measure ℕ :=
  Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (mbpSingleProb a t j) • Measure.dirac j)

/-- Definitional unfolding of `ProbabilityTheory.mbpSingleMeasure`. -/
theorem mbpSingleMeasure_def (a : ℕ → ℝ) (t : ℝ) :
    mbpSingleMeasure a t =
      Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (mbpSingleProb a t j) • Measure.dirac j) := by rfl

/-- The `i`-ancestor transition measure `P_i(t) = ν_t^{∗ i}` on `ℕ`. -/
noncomputable def mbpTransitionMeasure (a : ℕ → ℝ) (i : ℕ) (t : ℝ) : Measure ℕ :=
  (mbpSingleMeasure a t).convolutionPower i

/-- Definitional unfolding of `ProbabilityTheory.mbpTransitionMeasure`. -/
theorem mbpTransitionMeasure_def (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mbpTransitionMeasure a i t = (mbpSingleMeasure a t).convolutionPower i := by rfl

/-- Transition probability `P_{ij}(t) = P_i(t).real {j}` from `i` ancestors to `j` particles. -/
noncomputable def mbpTransitionProb (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) : ℝ :=
  (mbpTransitionMeasure a i t).real {j}

/-- Definitional unfolding of `ProbabilityTheory.mbpTransitionProb`. -/
theorem mbpTransitionProb_def (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) :
    mbpTransitionProb a i j t = (mbpTransitionMeasure a i t).real {j} := by rfl

/-- Single-ancestor probability generating function `F(t; s) = G_{ν_t}(s)`. -/
noncomputable def mbpPGF (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  TauCeti.Probability.pgf id (mbpSingleMeasure a t) s

/-- Definitional unfolding of `ProbabilityTheory.mbpPGF`. -/
theorem mbpPGF_def (a : ℕ → ℝ) (t s : ℝ) :
    mbpPGF a t s = TauCeti.Probability.pgf id (mbpSingleMeasure a t) s := by rfl

/-- Harris–Sevastyanov scaled generating function `F̂(t; s) = F(t; q s) / q`. -/
noncomputable def mbpScaledPGF (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  mbpPGF a t (mbpExtinctionProb a * s) / mbpExtinctionProb a

/-- Definitional unfolding of `ProbabilityTheory.mbpScaledPGF`. -/
theorem mbpScaledPGF_def (a : ℕ → ℝ) (t s : ℝ) :
    mbpScaledPGF a t s = mbpPGF a t (mbpExtinctionProb a * s) / mbpExtinctionProb a := by rfl

/-- Evaluation formula for `mbpScaledPGF` (alias of `mbpScaledPGF_def`). -/
@[grind =]
theorem mbpScaledPGF_apply (a : ℕ → ℝ) (t s : ℝ) :
    mbpScaledPGF a t s = mbpPGF a t (mbpExtinctionProb a * s) / mbpExtinctionProb a :=
  mbpScaledPGF_def a t s

/-- Every `mbpSingleMeasure a t` is s-finite on `ℕ`. -/
instance instSFiniteMbpSingleMeasure (a : ℕ → ℝ) (t : ℝ) : SFinite (mbpSingleMeasure a t) := by
  rw [mbpSingleMeasure_def]; infer_instance

/-- Every `mbpTransitionMeasure a i t` is s-finite on `ℕ`. -/
instance instSFiniteMbpTransitionMeasure (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    SFinite (mbpTransitionMeasure a i t) := by rw [mbpTransitionMeasure_def]; infer_instance

/-- Singleton mass of `mbpSingleMeasure a t` at `j`. -/
@[simp, grind =]
theorem mbpSingleMeasure_singleton (a : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    mbpSingleMeasure a t {j} = ENNReal.ofReal (mbpSingleProb a t j) := by
  rw [mbpSingleMeasure_def, Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
  · simp [Measure.dirac_apply_of_mem (mem_singleton j)]
  · intro m hmj; simp [Measure.dirac_apply' _ (measurableSet_singleton j), Ne.symm hmj]

/-- For `t ≤ 0`, `mbpSingleProb a t j` evaluates to `δ_{1, j}`. -/
theorem mbpSingleProb_of_nonpos (a : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) (j : ℕ) :
    mbpSingleProb a t j = if j = 1 then 1 else 0 := by
  simp_rw [mbpSingleProb_def, mbpDuhamelSeq_of_nonpos a _ ht, ciSup_const]

/-- At `t = 0`, `mbpSingleProb a 0 j` evaluates to `δ_{1, j}`. -/
@[simp, grind =]
theorem mbpSingleProb_zero (a : ℕ → ℝ) (j : ℕ) :
    mbpSingleProb a 0 j = if j = 1 then 1 else 0 := mbpSingleProb_of_nonpos a le_rfl j

/-- For `t ≤ 0`, `mbpSingleMeasure a t` equals `Measure.dirac 1`. -/
theorem mbpSingleMeasure_of_nonpos (a : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    mbpSingleMeasure a t = Measure.dirac 1 := by
  ext A hA; rw [mbpSingleMeasure_def, Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp [mbpSingleProb_of_nonpos a ht 1]
  · intro j hj1; simp [mbpSingleProb_of_nonpos a ht j, hj1]

/-- At `t = 0`, `mbpSingleMeasure a 0` is the unit point mass `Measure.dirac 1`. -/
@[simp, grind =]
theorem mbpSingleMeasure_zero (a : ℕ → ℝ) : mbpSingleMeasure a 0 = Measure.dirac 1 :=
  mbpSingleMeasure_of_nonpos a le_rfl

/-- Starting from `0` ancestors, `mbpTransitionMeasure a 0 t` is absorbed at `Measure.dirac 0`. -/
@[simp, grind =]
theorem mbpTransitionMeasure_zero_ancestors (a : ℕ → ℝ) (t : ℝ) :
    mbpTransitionMeasure a 0 t = Measure.dirac 0 := Measure.convolutionPower_zero _

/-- Starting from `1` ancestor, `mbpTransitionMeasure a 1 t` equals `mbpSingleMeasure a t`. -/
@[simp, grind =]
theorem mbpTransitionMeasure_one_ancestor (a : ℕ → ℝ) (t : ℝ) :
    mbpTransitionMeasure a 1 t = mbpSingleMeasure a t :=
  Measure.convolutionPower_one (mbpSingleMeasure a t)

/-- At `t = 0`, `mbpTransitionMeasure a i 0` equals `Measure.dirac i`. -/
@[simp, grind =]
theorem mbpTransitionMeasure_zero_time (a : ℕ → ℝ) (i : ℕ) :
    mbpTransitionMeasure a i 0 = Measure.dirac i := by
  rw [mbpTransitionMeasure_def, mbpSingleMeasure_zero]
  simpa using Measure.convolutionPower_dirac (1 : ℕ) i

/-- Additive branching convolution identity `P_{i₁ + i₂}(t) = P_{i₁}(t) ∗ P_{i₂}(t)`. -/
theorem mbpTransitionMeasure_add_ancestors (a : ℕ → ℝ) (i₁ i₂ : ℕ) (t : ℝ) :
    mbpTransitionMeasure a (i₁ + i₂) t =
      mbpTransitionMeasure a i₁ t ∗ mbpTransitionMeasure a i₂ t :=
  Measure.convolutionPower_add (mbpSingleMeasure a t) i₁ i₂

/-- Absorption at `0` ancestors: `P_{0j}(t) = δ_{0, j}`. -/
@[simp, grind =]
theorem mbpTransitionProb_zero_ancestors (a : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    mbpTransitionProb a 0 j t = if j = 0 then 1 else 0 := by
  rw [mbpTransitionProb_def, mbpTransitionMeasure_zero_ancestors, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases hj : j = 0 <;> simp [hj]

/-- Absorption of `mbpTransitionProb` at `0` initial particles
(alias of `mbpTransitionProb_zero_ancestors`). -/
theorem mbpTransitionProb_zero_left (a : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    mbpTransitionProb a 0 j t = if j = 0 then 1 else 0 := mbpTransitionProb_zero_ancestors a j t

/-- Initial condition `P_{ij}(0) = δ_{i, j}` at `t = 0`. -/
@[simp, grind =]
theorem mbpTransitionProb_zero_time (a : ℕ → ℝ) (i j : ℕ) :
    mbpTransitionProb a i j 0 = if i = j then 1 else 0 := by
  rw [mbpTransitionProb_def, mbpTransitionMeasure_zero_time, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases hij : i = j <;> simp [hij]

/-- Nonnegativity `0 ≤ P_{ij}(t)` of all transition probabilities. -/
theorem mbpTransitionProb_nonneg (a : ℕ → ℝ) (i j : ℕ) (t : ℝ) : 0 ≤ mbpTransitionProb a i j t :=
  measureReal_nonneg

/-- Initial condition `F(0; s) = s` at `t = 0`. -/
@[simp, grind =]
theorem mbpPGF_zero_time (a : ℕ → ℝ) (s : ℝ) : mbpPGF a 0 s = s := by
  rw [mbpPGF_def, mbpSingleMeasure_zero, TauCeti.Probability.pgf_def]; simp

/-- At `s = 0`, `F(t; 0)` recovers the single-ancestor extinction probability `P_{10}(t)`. -/
@[simp, grind =]
theorem mbpPGF_zero_right (a : ℕ → ℝ) (t : ℝ) : mbpPGF a t 0 = mbpTransitionProb a 1 0 t := by
  rw [mbpPGF_def, TauCeti.Probability.pgf_zero, mbpTransitionProb_def,
    mbpTransitionMeasure_one_ancestor]

private lemma bddAbove_mbpDuhamelSeq {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) (j : ℕ) :
    BddAbove (Set.range fun n ↦ mbpDuhamelSeq a n t j) :=
  ⟨1, forall_mem_range.mpr fun n ↦ ((summable_mbpDuhamelSeq ha n t).le_tsum j fun m _ ↦
    mbpDuhamelSeq_nonneg ha n t m).trans (tsum_mbpDuhamelSeq_le_one ha n t)⟩

private lemma tendsto_mbpDuhamelSeq_atTop {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ)
    (j : ℕ) : Tendsto (fun n ↦ mbpDuhamelSeq a n t j) atTop (𝓝 (mbpSingleProb a t j)) :=
  tendsto_atTop_ciSup (monotone_mbpDuhamelSeq ha t j) (bddAbove_mbpDuhamelSeq ha t j)

/-- Under `IsMarkovBranchingRates a`, each Duhamel iterate is bounded above by `mbpSingleProb`. -/
theorem mbpDuhamelSeq_le_mbpSingleProb {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (n : ℕ)
    (t : ℝ) (j : ℕ) : mbpDuhamelSeq a n t j ≤ mbpSingleProb a t j :=
  le_ciSup (bddAbove_mbpDuhamelSeq ha t j) n

/-- Nonnegativity of `mbpSingleProb` under `IsMarkovBranchingRates a`. -/
theorem mbpSingleProb_nonneg {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) (j : ℕ) :
    0 ≤ mbpSingleProb a t j :=
  (mbpDuhamelSeq_nonneg ha 0 t j).trans (mbpDuhamelSeq_le_mbpSingleProb ha 0 t j)

/-- Summability of `mbpSingleProb a t` under `IsMarkovBranchingRates a`. -/
theorem summable_mbpSingleProb {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) :
    Summable (mbpSingleProb a t) :=
  summable_of_sum_le (c := 1) (mbpSingleProb_nonneg ha t) fun S ↦
    le_of_tendsto (tendsto_finsetSum S fun j _ ↦ tendsto_mbpDuhamelSeq_atTop ha t j) <|
      Eventually.of_forall fun n ↦ ((summable_mbpDuhamelSeq ha n t).sum_le_tsum S fun m _ ↦
        mbpDuhamelSeq_nonneg ha n t m).trans (tsum_mbpDuhamelSeq_le_one ha n t)

/-- Sub-probability total mass bound `∑' j, mbpSingleProb a t j ≤ 1` under
`IsMarkovBranchingRates a`. -/
theorem tsum_mbpSingleProb_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) :
    ∑' j : ℕ, mbpSingleProb a t j ≤ 1 :=
  (summable_mbpSingleProb ha t).tsum_le_of_sum_le fun S ↦
    le_of_tendsto (tendsto_finsetSum S fun j _ ↦ tendsto_mbpDuhamelSeq_atTop ha t j) <|
      Eventually.of_forall fun n ↦ ((summable_mbpDuhamelSeq ha n t).sum_le_tsum S fun m _ ↦
        mbpDuhamelSeq_nonneg ha n t m).trans (tsum_mbpDuhamelSeq_le_one ha n t)

/-- Under `IsMarkovBranchingRates a`, `mbpSingleProb a t j ≤ 1`. -/
theorem mbpSingleProb_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) (j : ℕ) :
    mbpSingleProb a t j ≤ 1 :=
  ((summable_mbpSingleProb ha t).le_tsum j fun m _ ↦ mbpSingleProb_nonneg ha t m).trans
    (tsum_mbpSingleProb_le_one ha t)

/-- Under `IsMarkovBranchingRates a`, `mbpSingleMeasure a t` is a finite measure on `ℕ`. -/
theorem isFiniteMeasure_mbpSingleMeasure {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) :
    IsFiniteMeasure (mbpSingleMeasure a t) := ⟨by
  rw [mbpSingleMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg (mbpSingleProb_nonneg ha t) (summable_mbpSingleProb ha t)]
  exact ENNReal.ofReal_lt_top⟩

/-- Under `IsMarkovBranchingRates a`, `mbpTransitionMeasure a i t` is a finite measure on `ℕ`. -/
theorem isFiniteMeasure_mbpTransitionMeasure {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (i : ℕ)
    (t : ℝ) : IsFiniteMeasure (mbpTransitionMeasure a i t) := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  rw [mbpTransitionMeasure_def]; infer_instance

/-- Under `IsMarkovBranchingRates a`, `mbpTransitionProb a 1 j t = mbpSingleProb a t j`. -/
theorem mbpTransitionProb_one_ancestor {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (j : ℕ)
    (t : ℝ) : mbpTransitionProb a 1 j t = mbpSingleProb a t j := by
  rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor, measureReal_def,
    mbpSingleMeasure_singleton, ENNReal.toReal_ofReal (mbpSingleProb_nonneg ha t j)]

private lemma pgf_convolutionPower_finite (μ : Measure ℕ) [IsFiniteMeasure μ] (i : ℕ)
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (μ.convolutionPower i) s = (TauCeti.Probability.pgf id μ s) ^ i := by
  induction i with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ i ih =>
    rw [Measure.convolutionPower_succ, Measure.pgf_conv_of_abs_le_one _ _ hs, ih, pow_succ]

private lemma convolutionPower_real_singleton_eq_mbpConvPowSeq (μ : Measure ℕ) [IsFiniteMeasure μ]
    (i j : ℕ) : (μ.convolutionPower i).real {j} = mbpConvPowSeq (fun m ↦ μ.real {m}) i j := by
  have hsum_μ : Summable (fun m : ℕ ↦ μ.real {m}) := by
    simpa using (TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)).summable
  have hsum_i : Summable (mbpConvPowSeq (fun m ↦ μ.real {m}) i) := by
    simpa using (hasSum_mbpConvPowSeq_mul_pow (fun _ ↦ measureReal_nonneg) hsum_μ
      (s := 1) (by norm_num) i).summable
  have hnonneg_i := mbpConvPowSeq_nonneg (fun m ↦ (measureReal_nonneg : 0 ≤ μ.real {m})) i
  let ν : Measure ℕ := Measure.sum fun m : ℕ ↦
    ENNReal.ofReal (mbpConvPowSeq (fun n ↦ μ.real {n}) i m) • Measure.dirac m
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hnonneg_i hsum_i]
    exact ENNReal.ofReal_lt_top⟩
  have hν_real : ∀ m : ℕ, ν.real {m} = mbpConvPowSeq (fun n ↦ μ.real {n}) i m := fun m ↦ by
    rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton m), tsum_eq_single m]
    · simp [Measure.dirac_apply_of_mem (mem_singleton m), ENNReal.toReal_ofReal (hnonneg_i m)]
    · intro r hrm; simp [Measure.dirac_apply' _ (measurableSet_singleton m), Ne.symm hrm]
  have heq : μ.convolutionPower i = ν := TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ by
    have habs : |s| ≤ 1 := (abs_lt.mpr hs).le
    rw [pgf_convolutionPower_finite μ i habs, TauCeti.Probability.pgf_eq_tsum ν habs,
      TauCeti.Probability.pgf_eq_tsum μ habs]; simp_rw [hν_real]
    exact (hasSum_mbpConvPowSeq_mul_pow (fun _ ↦ measureReal_nonneg) hsum_μ habs i).tsum_eq.symm
  rw [heq, hν_real]

/-- Combinatorial branching convolution identity for `mbpTransitionProb` over
`Finset.Nat.antidiagonalTuple i j` under `IsMarkovBranchingRates a`. -/
theorem mbpTransitionProb_eq_sum_antidiagonalTuple {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (i j : ℕ) (t : ℝ) :
    mbpTransitionProb a i j t =
      ∑ x ∈ Finset.Nat.antidiagonalTuple i j, ∏ r : Fin i, mbpTransitionProb a 1 (x r) t := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  rw [mbpTransitionProb_def, mbpTransitionMeasure_def,
    convolutionPower_real_singleton_eq_mbpConvPowSeq (mbpSingleMeasure a t) i j,
    mbpConvPowSeq_eq_sum_antidiagonalTuple]
  simp_rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor]

/-- Power-series expansion of `mbpPGF` on `[-1, 1]` under `IsMarkovBranchingRates a`. -/
theorem mbpPGF_eq_tsum {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) : mbpPGF a t s = ∑' j : ℕ, mbpTransitionProb a 1 j t * s ^ j := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  rw [mbpPGF_def, TauCeti.Probability.pgf_eq_tsum (mbpSingleMeasure a t) hs]
  simp_rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor]

/-- Uniform bound `|mbpPGF a t s| ≤ 1` for `|s| ≤ 1` under `IsMarkovBranchingRates a`. -/
theorem abs_mbpPGF_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) : |mbpPGF a t s| ≤ 1 := by
  rw [mbpPGF_eq_tsum ha t hs]; simp_rw [mbpTransitionProb_one_ancestor ha]
  exact (abs_tsum_mul_pow_le (mbpSingleProb_nonneg ha t) (summable_mbpSingleProb ha t) hs).trans
    (tsum_mbpSingleProb_le_one ha t)

/-- Nonnegativity `0 ≤ mbpPGF a t s` for `s ∈ [0, 1]` under `IsMarkovBranchingRates a`. -/
theorem mbpPGF_nonneg {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ mbpPGF a t s := by
  rw [mbpPGF_eq_tsum ha t (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)]
  exact tsum_nonneg fun j ↦ mul_nonneg (mbpTransitionProb_nonneg a 1 j t) (pow_nonneg hs.1 j)

/-- Upper bound `mbpPGF a t s ≤ 1` for `s ∈ [0, 1]` under `IsMarkovBranchingRates a`. -/
theorem mbpPGF_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : mbpPGF a t s ≤ 1 :=
  (le_abs_self _).trans (abs_mbpPGF_le_one ha t (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))

/-- Monotonicity of `s ↦ mbpPGF a t s` on `[0, 1]` under `IsMarkovBranchingRates a`. -/
theorem monotoneOn_mbpPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) :
    MonotoneOn (mbpPGF a t) (Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have h1 : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have h2 : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  rw [mbpPGF_eq_tsum ha t h1, mbpPGF_eq_tsum ha t h2]
  have hsum1 := TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) h1
  have hsum2 := TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) h2
  simp_rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor]
  exact hsum1.summable.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.1 hs₁₂ j) measureReal_nonneg)
    hsum2.summable

end TransitionSemigroupDefs

/-! ### 3. Duhamel integral equations and backward Kolmogorov ODE -/

section BackwardKolmogorov

private lemma a_zero_add_tsum_ge_two_mul_pow {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {z : ℝ} (hz : |z| ≤ 1) :
    a 0 + (∑' k : ℕ, if k < 2 then 0 else a k * z ^ k) = mbpInfinitesimalPGF a z - a 1 * z := by
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then a 0 else 0) (a 0) := by
    convert hasSum_single (0 : ℕ) (f := fun k ↦ if k = 0 then a 0 else 0) fun k hk ↦
      ite_eq_right_iff.mpr (absurd · hk); simp
  have h1 : HasSum (fun k : ℕ ↦ if k = 1 then a 1 * z else 0) (a 1 * z) := by
    convert hasSum_single (1 : ℕ) (f := fun k ↦ if k = 1 then a 1 * z else 0) fun k hk ↦
      ite_eq_right_iff.mpr (absurd · hk); simp
  have h2 : Summable (fun k : ℕ ↦ if k < 2 then 0 else a k * z ^ k) :=
    Summable.of_norm_bounded ha.summable_abs fun k ↦ by
      split_ifs
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg z) hz)
  have hsum := (h0.add h1).add h2.hasSum
  have heq : (fun k : ℕ ↦ ((if k = 0 then a 0 else 0) + (if k = 1 then a 1 * z else 0)) +
      (if k < 2 then 0 else a k * z ^ k)) = fun k : ℕ ↦ a k * z ^ k := by
    ext k; rcases k with _ | _ | k <;> simp
  rw [heq] at hsum; rw [mbpInfinitesimalPGF_apply, hsum.tsum_eq]; ring

private lemma hasSum_mbpBranchingKernel_mul_pow {a p : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (hp0 : ∀ j, 0 ≤ p j) (hp_sum : Summable p) (hp_le : ∑' j : ℕ, p j ≤ 1) {s : ℝ}
    (hs : |s| ≤ 1) :
    HasSum (fun j : ℕ ↦ mbpBranchingKernel a p j * s ^ j)
      (mbpInfinitesimalPGF a (∑' j : ℕ, p j * s ^ j) - a 1 * (∑' j : ℕ, p j * s ^ j)) := by
  let z : ℝ := ∑' j : ℕ, p j * s ^ j
  have hz_abs : |z| ≤ 1 := (abs_tsum_mul_pow_le hp0 hp_sum hs).trans hp_le
  have hg_sum := summable_of_sum_le (mbpBranchingKernel_nonneg ha hp0)
    (sum_mbpBranchingKernel_le ha hp0 hp_sum hp_le)
  let tail : ℕ → ℝ := fun j ↦ (∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq p k j) * s ^ j
  have htail_sum : Summable tail := Summable.of_norm_bounded hg_sum fun j ↦ by
    dsimp [tail]
    have hnonneg : 0 ≤ ∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq p k j :=
      tsum_nonneg fun k ↦ by
        split_ifs with hk; exacts [le_rfl,
          mul_nonneg (ha.nonneg_of_ne_one (by omega)) (mbpConvPowSeq_nonneg hp0 k j)]
    rw [abs_mul, abs_of_nonneg hnonneg, abs_pow]
    exact (mul_le_of_le_one_right hnonneg (pow_le_one₀ (abs_nonneg s) hs)).trans
      (le_add_of_nonneg_left (by split_ifs; exacts [ha.a_zero_pos.le, le_rfl]))
  have htail_eq : ∑' j : ℕ, tail j = ∑' k : ℕ, if k < 2 then 0 else a k * z ^ k := by
    have hswapN : ∀ N : ℕ, ∑ j ∈ Finset.range N, tail j = ∑' k : ℕ, ∑ j ∈ Finset.range N,
        (if k < 2 then 0 else a k * mbpConvPowSeq p k j) * s ^ j := fun N ↦ by
      simp only [tail, ← tsum_mul_right]
      exact (Summable.tsum_finsetSum fun j _ ↦
        (summable_mbpBranchingKernel_tail ha hp0 hp_sum hp_le j).mul_right (s ^ j)).symm
    have htend_lhs := htail_sum.hasSum.tendsto_sum_nat
    have htend_rhs : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ∑ j ∈ Finset.range N,
          (if k < 2 then 0 else a k * mbpConvPowSeq p k j) * s ^ j) atTop
        (𝓝 (∑' k : ℕ, if k < 2 then 0 else a k * z ^ k)) := by
      refine tendsto_tsum_of_dominated_convergence ha.summable_abs (fun k ↦ ?_)
        (Eventually.of_forall fun N k ↦ ?_)
      · by_cases hk : k < 2
        · simp [hk]
        · simp only [hk, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
          exact ((hasSum_mbpConvPowSeq_mul_pow hp0 hp_sum hs k).tendsto_sum_nat).const_mul (a k)
      · by_cases hk : k < 2
        · simp [hk]
        · simp only [hk, ↓reduceIte, mul_assoc, ← Finset.mul_sum, Real.norm_eq_abs, abs_mul]
          have hhs1 : HasSum (mbpConvPowSeq p k) ((∑' m : ℕ, p m) ^ k) := by
            simpa using hasSum_mbpConvPowSeq_mul_pow hp0 hp_sum (s := 1) (by norm_num) k
          exact mul_le_of_le_one_right (abs_nonneg _) <|
            (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦
              norm_mul_pow_le (mbpConvPowSeq_nonneg hp0 k j) hs j).trans
              ((hhs1.summable.sum_le_tsum _ fun m _ ↦ mbpConvPowSeq_nonneg hp0 k m).trans
                (hhs1.tsum_eq.trans_le (pow_le_one₀ (tsum_nonneg hp0) hp_le)))
    rw [funext hswapN] at htend_lhs; exact tendsto_nhds_unique htend_lhs htend_rhs
  have h0 : HasSum (fun j : ℕ ↦ (if j = 0 then a 0 else 0) * s ^ j) (a 0) := by
    convert hasSum_single (0 : ℕ) (f := fun j : ℕ ↦ (if j = 0 then a 0 else 0) * s ^ j)
      fun j hj ↦ by simp [hj]
    simp
  have hcomb := h0.add htail_sum.hasSum
  rw [htail_eq, a_zero_add_tsum_ge_two_mul_pow ha hz_abs] at hcomb
  exact hcomb.congr_fun fun j ↦ by dsimp [mbpBranchingKernel, tail]; ring

/-- Exact Duhamel integral equation for `mbpSingleProb` on `[0, ∞)` under
`IsMarkovBranchingRates a`. -/
theorem mbpSingleProb_eq_duhamel {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t : ℝ}
    (ht : 0 ≤ t) (j : ℕ) :
    mbpSingleProb a t j = (if j = 1 then Real.exp (a 1 * t) else 0) +
      ∫ u in (0 : ℝ)..t, Real.exp (a 1 * (t - u)) *
        ((if j = 0 then a 0 else 0) +
          ∑' k : ℕ, if k < 2 then 0 else a k * mbpConvPowSeq (mbpSingleProb a u) k j) := by
  have htend_lhs := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_mbpDuhamelSeq_atTop ha t j)
  have hstep : ∀ n : ℕ, mbpDuhamelSeq a (n + 1) t j = (if j = 1 then Real.exp (a 1 * t) else 0) +
      ∫ u in (0 : ℝ)..t,
        Real.exp (a 1 * (t - u)) * mbpBranchingKernel a (mbpDuhamelSeq a n u) j := fun n ↦ by
    rw [mbpDuhamelSeq_succ_eq_kernel, max_eq_left ht]
  simp_rw [hstep] at htend_lhs
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..t,
        Real.exp (a 1 * (t - u)) * mbpBranchingKernel a (mbpDuhamelSeq a n u) j) atTop
      (𝓝 (∫ u in (0 : ℝ)..t,
        Real.exp (a 1 * (t - u)) * mbpBranchingKernel a (mbpSingleProb a u) j)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ -a 1)
      (Eventually.of_forall fun n ↦ ((by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (a 1 * (t - u))).mul (continuous_mbpBranchingKernel ha
          (mbpDuhamelSeq_nonneg ha n) (continuous_mbpDuhamelSeq ha n)
          (summable_mbpDuhamelSeq ha n) (tsum_mbpDuhamelSeq_le_one ha n) j)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun u hu ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun u _ ↦
        Tendsto.const_mul _ (tendsto_const_nhds.add ?_))
    · rw [uIoc_of_le ht] at hu
      have hg_le : mbpBranchingKernel a (mbpDuhamelSeq a n u) j ≤ -a 1 := by
        simpa using sum_mbpBranchingKernel_le ha (mbpDuhamelSeq_nonneg ha n u)
          (summable_mbpDuhamelSeq ha n u) (tsum_mbpDuhamelSeq_le_one ha n u) {j}
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (mbpBranchingKernel_nonneg ha (mbpDuhamelSeq_nonneg ha n u) j))]
      exact (mul_le_of_le_one_left (mbpBranchingKernel_nonneg ha (mbpDuhamelSeq_nonneg ha n u) j)
        (exp_a_one_sub_le_one ha hu.2)).trans hg_le
    · refine tendsto_tsum_of_dominated_convergence ha.summable_abs (fun k ↦ ?_)
        (Eventually.of_forall fun n k ↦ ?_)
      · by_cases hk : k < 2
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          exact (tendsto_mbpConvPowSeq (tendsto_mbpDuhamelSeq_atTop ha u) k j).const_mul (a k)
      · split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mbpConvPowSeq_nonneg (mbpDuhamelSeq_nonneg ha n u) k j)]
          exact mul_le_of_le_one_right (abs_nonneg _) (mbpConvPowSeq_le_one
            (mbpDuhamelSeq_nonneg ha n u) (summable_mbpDuhamelSeq ha n u)
            (tsum_mbpDuhamelSeq_le_one ha n u) k j)
  exact tendsto_nhds_unique htend_lhs (tendsto_const_nhds.add htend_int)

/-- Measure-level Duhamel integral identity for `P_{1j}(t)` on `[0, ∞)` under
`IsMarkovBranchingRates a`. -/
theorem mbpTransitionProb_one_eq_duhamel {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t : ℝ}
    (ht : 0 ≤ t) (j : ℕ) :
    mbpTransitionProb a 1 j t = (if j = 1 then Real.exp (a 1 * t) else 0) +
      ∫ u in (0 : ℝ)..t, Real.exp (a 1 * (t - u)) *
        ((if j = 0 then a 0 else 0) +
          ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k j u) := by
  rw [mbpTransitionProb_one_ancestor ha j t, mbpSingleProb_eq_duhamel ha ht j]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have : IsFiniteMeasure (mbpSingleMeasure a u) := isFiniteMeasure_mbpSingleMeasure ha u
  congr 2; refine tsum_congr fun k ↦ ?_
  rw [mbpTransitionProb_def, mbpTransitionMeasure_def,
    convolutionPower_real_singleton_eq_mbpConvPowSeq (mbpSingleMeasure a u) k j]
  have hreal : (fun m : ℕ ↦ (mbpSingleMeasure a u).real {m}) = mbpSingleProb a u := by
    ext m; rw [← mbpTransitionMeasure_one_ancestor, ← mbpTransitionProb_def,
      mbpTransitionProb_one_ancestor ha]
  rw [hreal]

private lemma measurable_mbpSingleProb {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (j : ℕ) :
    Measurable (fun t ↦ mbpSingleProb a t j) :=
  measurable_of_tendsto_metrizable (fun n ↦ (continuous_mbpDuhamelSeq ha n j).measurable)
    (tendsto_pi_nhds.mpr fun t ↦ tendsto_mbpDuhamelSeq_atTop ha t j)

private lemma measurable_mbpBranchingKernel_singleProb {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (j : ℕ) : Measurable (fun u ↦ mbpBranchingKernel a (mbpSingleProb a u) j) := by
  have hm_conv : ∀ k m, Measurable (fun u ↦ mbpConvPowSeq (mbpSingleProb a u) k m) := by
    intro k; induction k with
    | zero => intro _; exact measurable_const
    | succ k ih =>
      intro m; simp only [mbpConvPowSeq_succ]; have := measurable_mbpSingleProb ha; fun_prop
  refine measurable_const.add (measurable_of_tendsto_metrizable
    (f := fun N u ↦ ∑ k ∈ Finset.range N, if k < 2 then 0 else a k * mbpConvPowSeq
      (mbpSingleProb a u) k j)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ ?_) (tendsto_pi_nhds.mpr fun u ↦ ?_))
  · by_cases hk : k < 2; exacts [by simp only [hk, ↓reduceIte]; exact measurable_const,
      by simp only [hk, ↓reduceIte]; exact measurable_const.mul (hm_conv k j)]
  · exact (summable_mbpBranchingKernel_tail ha (mbpSingleProb_nonneg ha u)
      (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) j).hasSum.tendsto_sum_nat

private lemma summable_mbpSingleProb_mul_pow {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ)
    {s : ℝ} (hs : |s| ≤ 1) : Summable (fun j : ℕ ↦ mbpSingleProb a t j * s ^ j) :=
  (summable_norm_mul_pow (mbpSingleProb_nonneg ha t) (summable_mbpSingleProb ha t) hs).of_norm

private lemma measurable_mbpPGF_left {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {s : ℝ}
    (hs : |s| ≤ 1) : Measurable (fun t ↦ mbpPGF a t s) := by
  have heq : (fun t ↦ mbpPGF a t s) = fun t ↦ ∑' j : ℕ, mbpSingleProb a t j * s ^ j := by
    ext t; rw [mbpPGF_eq_tsum ha t hs]; simp_rw [mbpTransitionProb_one_ancestor ha]
  rw [heq]; have hm_sp := measurable_mbpSingleProb ha
  exact measurable_of_tendsto_metrizable
    (f := fun N t ↦ ∑ j ∈ Finset.range N, mbpSingleProb a t j * s ^ j) (fun _ ↦ by fun_prop)
    (tendsto_pi_nhds.mpr fun t ↦ (summable_mbpSingleProb_mul_pow ha t hs).hasSum.tendsto_sum_nat)

private lemma abs_mbpInfinitesimalPGF_sub_linear_le {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {z : ℝ} (hz : |z| ≤ 1) :
    |mbpInfinitesimalPGF a z - a 1 * z| ≤ (∑' k : ℕ, |a k|) + |a 1| := by
  have hsum := (summable_mbpInfinitesimalPGF ha hz).norm
  have hbound : ∀ k : ℕ, ‖a k * z ^ k‖ ≤ |a k| := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg z) hz)
  have hf_le : |mbpInfinitesimalPGF a z| ≤ ∑' k : ℕ, |a k| := by
    rw [mbpInfinitesimalPGF_apply, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hbound ha.summable_abs)
  exact (abs_sub _ _).trans (add_le_add hf_le
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz))

/-- Duhamel integral equation for `mbpPGF` on `[0, ∞)` and `s ∈ [-1, 1]` under
`IsMarkovBranchingRates a`. -/
theorem mbpPGF_eq_duhamel {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    mbpPGF a t s = s * Real.exp (a 1 * t) + ∫ u in (0 : ℝ)..t, Real.exp (a 1 * (t - u)) *
      (mbpInfinitesimalPGF a (mbpPGF a u s) - a 1 * mbpPGF a u s) := by
  have habs : |s| ≤ 1 := abs_le.mpr hs
  have hfull : HasSum (fun j : ℕ ↦ mbpSingleProb a t j * s ^ j) (mbpPGF a t s) := by
    rw [mbpPGF_eq_tsum ha t habs]; simp_rw [mbpTransitionProb_one_ancestor ha]
    exact (summable_mbpSingleProb_mul_pow ha t habs).hasSum
  have hfirst : HasSum (fun j : ℕ ↦ (if j = 1 then Real.exp (a 1 * t) else 0) * s ^ j)
      (s * Real.exp (a 1 * t)) := by
    convert hasSum_single (1 : ℕ)
      (f := fun j : ℕ ↦ (if j = 1 then Real.exp (a 1 * t) else 0) * s ^ j)
      (fun j hj ↦ by simp [hj]) using 1
    simp; ring
  let intTerm : ℕ → ℝ := fun j ↦ (∫ u in (0 : ℝ)..t,
    Real.exp (a 1 * (t - u)) * mbpBranchingKernel a (mbpSingleProb a u) j) * s ^ j
  have heq : (fun j : ℕ ↦ (if j = 1 then Real.exp (a 1 * t) else 0) * s ^ j + intTerm j) =
      fun j : ℕ ↦ mbpSingleProb a t j * s ^ j := by
    ext j; dsimp [intTerm]; rw [mbpSingleProb_eq_duhamel ha ht j]; dsimp [mbpBranchingKernel]; ring
  have hint_sum : Summable intTerm := by
    have hsub : intTerm = fun j ↦ mbpSingleProb a t j * s ^ j -
        (if j = 1 then Real.exp (a 1 * t) else 0) * s ^ j := by
      ext j; dsimp [intTerm]; rw [mbpSingleProb_eq_duhamel ha ht j]
      dsimp [mbpBranchingKernel]; ring
    rw [hsub]; exact hfull.summable.sub hfirst.summable
  have hint_j : ∀ j : ℕ, IntervalIntegrable
      (fun u : ℝ ↦ (Real.exp (a 1 * (t - u)) * mbpBranchingKernel a (mbpSingleProb a u) j) * s ^ j)
      volume 0 t := fun j ↦ intervalIntegrable_iff.mpr <|
    (integrableOn_const (C := -a 1) (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
      (((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (a 1 * (t - u))).mul
        (measurable_mbpBranchingKernel_singleProb ha j)).mul measurable_const).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        have hg_le : mbpBranchingKernel a (mbpSingleProb a u) j ≤ -a 1 := by
          simpa using sum_mbpBranchingKernel_le ha (mbpSingleProb_nonneg ha u)
            (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) {j}
        exact (norm_mul_pow_le (mul_nonneg (Real.exp_pos _).le
          (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) j)) habs j).trans
          ((mul_le_of_le_one_left (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) j)
            (exp_a_one_sub_le_one ha (hu.2.trans_eq (max_eq_right ht)))).trans hg_le))
  have hint_hasSum : HasSum intTerm (∫ u in (0 : ℝ)..t, Real.exp (a 1 * (t - u)) *
      (mbpInfinitesimalPGF a (mbpPGF a u s) - a 1 * mbpPGF a u s)) := by
    refine hint_sum.hasSum_iff_tendsto_nat.mpr ?_
    have hfinN : ∀ N : ℕ, ∑ j ∈ Finset.range N, intTerm j = ∫ u in (0 : ℝ)..t,
        Real.exp (a 1 * (t - u)) *
          (∑ j ∈ Finset.range N, mbpBranchingKernel a (mbpSingleProb a u) j * s ^ j) := fun N ↦ by
      dsimp [intTerm]; simp_rw [← intervalIntegral.integral_mul_const]
      rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hint_j j)]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hfinN]; have hm_ker := measurable_mbpBranchingKernel_singleProb ha
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ -a 1)
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun u hu ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun u _ ↦ Tendsto.const_mul _ ?_)
    · rw [uIoc_of_le ht] at hu; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_a_one_sub_le_one ha hu.2)).trans <|
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ norm_mul_pow_le
          (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) j) habs j).trans
          (sum_mbpBranchingKernel_le ha (mbpSingleProb_nonneg ha u)
            (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) _)
    · have htsum_pgf : (∑' j : ℕ, mbpSingleProb a u j * s ^ j) = mbpPGF a u s := by
        rw [mbpPGF_eq_tsum ha u habs]; simp_rw [mbpTransitionProb_one_ancestor ha]
      simpa [htsum_pgf] using (hasSum_mbpBranchingKernel_mul_pow ha (mbpSingleProb_nonneg ha u)
        (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) habs).tendsto_sum_nat
  have hcomb := hfirst.add hint_hasSum; rw [heq] at hcomb; exact hfull.unique hcomb

private noncomputable def mbpDuhamelAux (a : ℕ → ℝ) (s u : ℝ) : ℝ :=
  Real.exp (-a 1 * u) * (mbpInfinitesimalPGF a (mbpPGF a u s) - a 1 * mbpPGF a u s)

private lemma measurable_mbpDuhamelAux {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : Measurable (mbpDuhamelAux a s) := by
  have habs : |s| ≤ 1 := abs_le.mpr hs; have hm := measurable_mbpPGF_left ha habs
  have hfm : Measurable (fun u ↦ mbpInfinitesimalPGF a (mbpPGF a u s)) := by
    simp_rw [mbpInfinitesimalPGF_apply]
    exact measurable_of_tendsto_metrizable
      (f := fun N u ↦ ∑ k ∈ Finset.range N, a k * (mbpPGF a u s) ^ k) (fun _ ↦ by fun_prop)
      (tendsto_pi_nhds.mpr fun u ↦ (summable_mbpInfinitesimalPGF ha
        (abs_mbpPGF_le_one ha u habs)).hasSum.tendsto_sum_nat)
  exact (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-a 1 * u)).mul
    (hfm.sub (measurable_const.mul hm))

private lemma intervalIntegrable_mbpDuhamelAux {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (b₁ b₂ : ℝ) :
    IntervalIntegrable (mbpDuhamelAux a s) volume b₁ b₂ := by
  let M : ℝ := Real.exp (-a 1 * max b₁ b₂) * ((∑' k : ℕ, |a k|) + |a 1|)
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)
    (hC := ENNReal.coe_ne_top)).mono' (measurable_mbpDuhamelAux ha hs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [mbpDuhamelAux, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (uIoc_subset_uIcc hu).2 ha.neg_a_one_pos.le))
    (abs_mbpInfinitesimalPGF_sub_linear_le ha (abs_mbpPGF_le_one ha u (abs_le.mpr hs)))
    (abs_nonneg _) (Real.exp_pos _).le

private lemma mbpPGF_eq_exp_mul_duhamelAux {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Icc (-1 : ℝ) 1) :
    mbpPGF a t s = Real.exp (a 1 * t) * (s + ∫ u in (0 : ℝ)..t, mbpDuhamelAux a s u) := by
  rw [mbpPGF_eq_duhamel ha ht hs, mul_add, mul_comm (Real.exp (a 1 * t)) s,
    ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mbpDuhamelAux, mul_sub (a 1) t u, sub_eq_add_neg (a 1 * t), Real.exp_add, ← neg_mul]; ring

/-- Time continuity of `t ↦ mbpPGF a t s` on `[0, ∞)` for `s ∈ [-1, 1]` under
`IsMarkovBranchingRates a`. -/
theorem continuousOn_mbpPGF_Ici {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : ContinuousOn (fun t ↦ mbpPGF a t s) (Ici (0 : ℝ)) := by
  have hprim := intervalIntegral.continuous_primitive (intervalIntegrable_mbpDuhamelAux ha hs) 0
  exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (a 1 * t)).mul
    (continuous_const.add hprim)).continuousOn.congr
      fun t ht ↦ mbpPGF_eq_exp_mul_duhamelAux ha ht hs

private lemma continuousOn_mbpDuhamelAux_Ici {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : ContinuousOn (mbpDuhamelAux a s) (Ici (0 : ℝ)) := by
  have hmaps : MapsTo (fun u : ℝ ↦ mbpPGF a u s) (Ici (0 : ℝ)) (Icc (-1 : ℝ) 1) :=
    fun u _ ↦ abs_le.mp (abs_mbpPGF_le_one ha u (abs_le.mpr hs))
  exact (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-a 1 * u)).continuousOn.mul
    (((continuousOn_mbpInfinitesimalPGF ha).comp (continuousOn_mbpPGF_Ici ha hs) hmaps).sub
      (continuousOn_const.mul (continuousOn_mbpPGF_Ici ha hs)))

/-- Interior backward Kolmogorov differential equation for `mbpPGF` on `(0, ∞)` and `s ∈ [-1, 1]`
under `IsMarkovBranchingRates a`. -/
theorem hasDerivAt_mbpPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ mbpPGF a τ s) (mbpInfinitesimalPGF a (mbpPGF a t s)) t := by
  have hd_int : HasDerivAt (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, mbpDuhamelAux a s u)
      (mbpDuhamelAux a s t) t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mbpDuhamelAux ha hs 0 t)
      (measurable_mbpDuhamelAux ha hs).stronglyMeasurable.stronglyMeasurableAtFilter
      ((continuousOn_mbpDuhamelAux_Ici ha hs t ht.le).continuousAt (Ici_mem_nhds ht))
  have hd_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (a 1 * τ)) (a 1 * Real.exp (a 1 * t)) t :=
    (((hasDerivAt_id' t).const_mul (a 1)).exp).congr_deriv (by ring)
  have hd_prod := hd_exp.mul ((hasDerivAt_const t s).add hd_int)
  have hderiv_eq : a 1 * Real.exp (a 1 * t) * (s + ∫ u in (0 : ℝ)..t, mbpDuhamelAux a s u) +
      Real.exp (a 1 * t) * (0 + mbpDuhamelAux a s t) = mbpInfinitesimalPGF a (mbpPGF a t s) := by
    have hmul_exp : Real.exp (a 1 * t) * Real.exp (-a 1 * t) = 1 := by rw [← Real.exp_add]; simp
    have hval := (mbpPGF_eq_exp_mul_duhamelAux ha ht.le hs).symm
    calc a 1 * Real.exp (a 1 * t) * (s + ∫ u in (0 : ℝ)..t, mbpDuhamelAux a s u) +
          Real.exp (a 1 * t) * (0 + mbpDuhamelAux a s t)
        = a 1 * (Real.exp (a 1 * t) * (s + ∫ u in (0 : ℝ)..t, mbpDuhamelAux a s u)) +
          (Real.exp (a 1 * t) * Real.exp (-a 1 * t)) *
            (mbpInfinitesimalPGF a (mbpPGF a t s) - a 1 * mbpPGF a t s) := by
          dsimp [mbpDuhamelAux]; ring
      _ = mbpInfinitesimalPGF a (mbpPGF a t s) := by rw [hval, hmul_exp]; ring
  refine (hd_prod.congr_deriv hderiv_eq).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact mbpPGF_eq_exp_mul_duhamelAux ha hτ.le hs

/-- Backward Kolmogorov differential equation within `[0, ∞)` for `mbpPGF` for all `t ≥ 0` and
`s ∈ [-1, 1]` under `IsMarkovBranchingRates a`. -/
theorem hasDerivWithinAt_mbpPGF_Ici {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun τ ↦ mbpPGF a τ s) (mbpInfinitesimalPGF a (mbpPGF a t s))
      (Ici (0 : ℝ)) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hd_int : HasDerivWithinAt (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, mbpDuhamelAux a s u)
        (mbpDuhamelAux a s 0) (Ici (0 : ℝ)) 0 :=
      intervalIntegral.integral_hasDerivWithinAt_right (intervalIntegrable_mbpDuhamelAux ha hs 0 0)
        (measurable_mbpDuhamelAux ha hs).stronglyMeasurable.stronglyMeasurableAtFilter
        ((continuousOn_mbpDuhamelAux_Ici ha hs 0 le_rfl).mono Ioi_subset_Ici_self)
    have hd_exp : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (a 1 * τ)) (a 1) (Ici (0 : ℝ)) 0 := by
      simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul (a 1)).exp).congr_deriv
        (by simp)).hasDerivWithinAt
    have hd_prod := hd_exp.mul ((hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) s).add hd_int)
    exact (hd_prod.congr_deriv (by simp [mbpDuhamelAux, mbpPGF_zero_time])).congr
      (fun τ hτ ↦ mbpPGF_eq_exp_mul_duhamelAux ha hτ hs)
      (mbpPGF_eq_exp_mul_duhamelAux ha le_rfl hs)
  · exact (hasDerivAt_mbpPGF ha hpos hs).hasDerivWithinAt

private lemma mbpConvPowSeq_dirac_one :
    ∀ k j : ℕ, mbpConvPowSeq (fun m ↦ if m = 1 then (1 : ℝ) else 0) k j = if j = k then 1 else 0
  | 0, j => by simp [mbpConvPowSeq_zero]
  | k + 1, j => by
    rw [mbpConvPowSeq_succ]; simp_rw [mbpConvPowSeq_dirac_one k]
    by_cases hk : k ≤ j
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)]
      have : (j - k = 1) ↔ (j = k + 1) := by omega
      split_ifs <;> simp_all
    · rw [Finset.sum_eq_zero (fun m hm ↦ by
          have := Finset.mem_range.mp hm; simp [show m ≠ k by omega]),
        ite_eq_right_iff.mpr (by omega)]

private lemma mbpBranchingKernel_singleProb_zero (a : ℕ → ℝ) (j : ℕ) :
    mbpBranchingKernel a (mbpSingleProb a 0) j = if j = 1 then 0 else a j := by
  have hconv : ∀ k : ℕ, mbpConvPowSeq (mbpSingleProb a 0) k j = if j = k then 1 else 0 := fun k ↦ by
    rw [show mbpSingleProb a 0 = fun m ↦ if m = 1 then 1 else 0 from funext (mbpSingleProb_zero a),
      mbpConvPowSeq_dirac_one]
  simp only [mbpBranchingKernel, hconv]
  rcases lt_or_ge j 2 with hj | hj
  · have hterm (k : ℕ) : (if k < 2 then 0 else a k * if j = k then 1 else 0) = 0 := by
      split_ifs <;> first | rfl | omega | simp
    rw [tsum_congr hterm, tsum_zero, add_zero]
    rcases j with _ | _ <;> simp_all
  · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte, zero_add]
    exact (tsum_eq_single j fun k hkj ↦ by split_ifs <;> simp_all [eq_comm]).trans
      (by simp [not_lt.mpr hj])

private lemma intervalIntegrable_exp_neg_mul_mbpBranchingKernel {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) (j : ℕ) (b₁ b₂ : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ Real.exp (-a 1 * u) *
      mbpBranchingKernel a (mbpSingleProb a u) j) volume b₁ b₂ := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := Real.exp (-a 1 * max b₁ b₂) * (-a 1))
    (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
    (((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-a 1 * u)).mul
      (measurable_mbpBranchingKernel_singleProb ha j)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  have hg_le : mbpBranchingKernel a (mbpSingleProb a u) j ≤ -a 1 := by
    simpa using sum_mbpBranchingKernel_le ha (mbpSingleProb_nonneg ha u)
      (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) {j}
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) j)]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (uIoc_subset_uIcc hu).2
    ha.neg_a_one_pos.le)) hg_le (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) j)
    (Real.exp_pos _).le

private lemma continuousWithinAt_mbpSingleProb_zero {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (m : ℕ) : ContinuousWithinAt (fun t ↦ mbpSingleProb a t m) (Ici (0 : ℝ)) 0 := by
  rw [ContinuousWithinAt, mbpSingleProb_zero]
  let I : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t,
    Real.exp (a 1 * (t - u)) * mbpBranchingKernel a (mbpSingleProb a u) m
  have hI_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ I t := fun t ht ↦ intervalIntegral.integral_nonneg ht
    fun u _ ↦ mul_nonneg (Real.exp_pos _).le
      (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) m)
  have hI_le : ∀ t ∈ Ici (0 : ℝ), I t ≤ (-a 1) * t := fun t ht ↦ by
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (a 1 * (t - u)) *
        mbpBranchingKernel a (mbpSingleProb a u) m) volume 0 t := by
      have h := (intervalIntegrable_exp_neg_mul_mbpBranchingKernel ha m 0 t).const_mul
        (Real.exp (a 1 * t))
      rwa [show (fun u ↦ Real.exp (a 1 * t) * (Real.exp (-a 1 * u) *
          mbpBranchingKernel a (mbpSingleProb a u) m)) = fun u ↦ Real.exp (a 1 * (t - u)) *
          mbpBranchingKernel a (mbpSingleProb a u) m from funext fun u ↦ by
        rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring] at h
    have hmon := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun u hu ↦ by
      have hg : mbpBranchingKernel a (mbpSingleProb a u) m ≤ -a 1 :=
        (Finset.sum_singleton (mbpBranchingKernel a (mbpSingleProb a u)) m).symm.trans_le
          (sum_mbpBranchingKernel_le ha (mbpSingleProb_nonneg ha u)
            (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) {m})
      exact (mul_le_of_le_one_left (mbpBranchingKernel_nonneg ha (mbpSingleProb_nonneg ha u) m)
        (exp_a_one_sub_le_one ha hu.2)).trans hg
    simpa [I, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmon
  have hI_tend : Tendsto I (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := squeeze_zero'
    (eventually_mem_nhdsWithin.mono hI_nn) (eventually_mem_nhdsWithin.mono hI_le)
    (by simpa only [id_eq, mul_zero] using
      ((continuous_id.const_mul (-a 1)).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hfirst_tend : Tendsto (fun t : ℝ ↦ if m = 1 then Real.exp (a 1 * t) else 0)
      (𝓝[Ici (0 : ℝ)] 0) (𝓝 (if m = 1 then 1 else 0)) := by
    by_cases hm : m = 1
    · subst hm; simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (a 1 * t)).tendsto 0).mono_left nhdsWithin_le_nhds
    · simp only [hm, ↓reduceIte]; exact tendsto_const_nhds
  have hsum := hfirst_tend.add hI_tend; rw [add_zero] at hsum
  exact hsum.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 ≤ t) ↦
    (mbpSingleProb_eq_duhamel ha ht m).symm)

private lemma continuousWithinAt_mbpBranchingKernel_zero {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) (j : ℕ) :
    ContinuousWithinAt (fun u ↦ mbpBranchingKernel a (mbpSingleProb a u) j) (Ici (0 : ℝ)) 0 := by
  rw [ContinuousWithinAt]; simp only [mbpBranchingKernel]
  refine tendsto_const_nhds.add (tendsto_tsum_of_dominated_convergence ha.summable_abs
    (fun k ↦ ?_) (Eventually.of_forall fun u k ↦ ?_))
  · by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [hk, ↓reduceIte]; exact (tendsto_mbpConvPowSeq_filter
        (continuousWithinAt_mbpSingleProb_zero ha) k j).const_mul (a k)
  · split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mbpConvPowSeq_nonneg (mbpSingleProb_nonneg ha u) k j)]
      exact mul_le_of_le_one_right (abs_nonneg _) (mbpConvPowSeq_le_one (mbpSingleProb_nonneg ha u)
        (summable_mbpSingleProb ha u) (tsum_mbpSingleProb_le_one ha u) k j)

/-- Infinitesimal transition derivative `HasDerivWithinAt (fun t ↦ mbpTransitionProb a 1 j t) (a j)
(Ici 0) 0` for any `IsMarkovBranchingRates a`. -/
theorem hasDerivWithinAt_mbpTransitionProb_one_zero {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (j : ℕ) : HasDerivWithinAt (fun t : ℝ ↦ mbpTransitionProb a 1 j t) (a j) (Ici (0 : ℝ)) 0 := by
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ Real.exp (-a 1 * u) *
      mbpBranchingKernel a (mbpSingleProb a u) j) (Ici (0 : ℝ)) 0 :=
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-a 1 * u)).continuousWithinAt).mul
      (continuousWithinAt_mbpBranchingKernel_zero ha j)
  have hd_int : HasDerivWithinAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Real.exp (-a 1 * u) *
        mbpBranchingKernel a (mbpSingleProb a u) j)
      (Real.exp (-a 1 * 0) * mbpBranchingKernel a (mbpSingleProb a 0) j) (Ici (0 : ℝ)) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (intervalIntegrable_exp_neg_mul_mbpBranchingKernel ha j 0 0) (((by fun_prop : Measurable fun
        u : ℝ ↦ Real.exp (-a 1 * u)).mul (measurable_mbpBranchingKernel_singleProb ha j)
        ).stronglyMeasurable.stronglyMeasurableAtFilter) (hcont.mono Ioi_subset_Ici_self)
  have hd_exp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (a 1 * t)) (a 1) (Ici (0 : ℝ)) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul (a 1)).exp).congr_deriv
      (by simp)).hasDerivWithinAt
  have hd_first : HasDerivWithinAt (fun t : ℝ ↦ if j = 1 then Real.exp (a 1 * t) else 0)
      (if j = 1 then a 1 else 0) (Ici (0 : ℝ)) 0 := by
    split_ifs with hj
    · simpa only [hj] using hd_exp
    · exact hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) 0
  refine ((hd_first.add (hd_exp.mul hd_int)).congr_deriv (by
      simp [mbpBranchingKernel_singleProb_zero a j]; by_cases hj : j = 1 <;> simp [hj])).congr
    (fun t (ht : 0 ≤ t) ↦ ?_) ?_
  · rw [mbpTransitionProb_one_ancestor ha j t, mbpSingleProb_eq_duhamel ha ht j]
    change _ = (if j = 1 then Real.exp (a 1 * t) else 0) + Real.exp (a 1 * t) *
      ∫ u in (0 : ℝ)..t, Real.exp (-a 1 * u) * mbpBranchingKernel a (mbpSingleProb a u) j
    rw [← intervalIntegral.integral_const_mul]; congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]; dsimp [mbpBranchingKernel]; ring
  · simp [mbpTransitionProb_one_ancestor ha j 0, mbpSingleProb_zero]

end BackwardKolmogorov

/-! ### 4. Grönwall uniqueness, honesty, semigroup, branching, and Chapman–Kolmogorov -/

section UniquenessAndSemigroup

private lemma eq_of_hasDerivWithinAt_mbpInfinitesimalPGF_Ici {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {y₁ y₂ : ℝ → ℝ}
    (hy₁_mem : ∀ t ≥ 0, y₁ t ∈ Icc (-1 : ℝ) 1) (hy₂_mem : ∀ t ≥ 0, y₂ t ∈ Icc (-1 : ℝ) 1)
    (hy₁_deriv : ∀ t ≥ 0, HasDerivWithinAt y₁ (mbpInfinitesimalPGF a (y₁ t)) (Ici (0 : ℝ)) t)
    (hy₂_deriv : ∀ t ≥ 0, HasDerivWithinAt y₂ (mbpInfinitesimalPGF a (y₂ t)) (Ici (0 : ℝ)) t)
    (h0 : y₁ 0 = y₂ 0) : ∀ t ≥ 0, y₁ t = y₂ t := by
  let L : ℝ := ∑' j : ℕ, |(j : ℝ) * a j|
  let φ : ℝ → ℝ := fun t ↦ (y₁ t - y₂ t) * (y₁ t - y₂ t) * Real.exp (-2 * L * t)
  let φ' : ℝ → ℝ := fun t ↦ 2 * Real.exp (-2 * L * t) * ((y₁ t - y₂ t) *
    (mbpInfinitesimalPGF a (y₁ t) - mbpInfinitesimalPGF a (y₂ t)) -
    L * ((y₁ t - y₂ t) * (y₁ t - y₂ t)))
  have hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hd_exp : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (-2 * L * τ))
        (-2 * L * Real.exp (-2 * L * t)) (Ici (0 : ℝ)) t :=
      ((((hasDerivAt_id' t).const_mul (-2 * L)).exp).congr_deriv (by ring)).hasDerivWithinAt
    exact ((((hy₁_deriv t ht).sub (hy₂_deriv t ht)).mul ((hy₁_deriv t ht).sub
      (hy₂_deriv t ht))).mul hd_exp).congr_deriv (by dsimp [φ']; ring)
  have hφ_nonpos : ∀ t ∈ Ici (0 : ℝ), φ' t ≤ 0 := fun t ht ↦ by
    have hlip := abs_mbpInfinitesimalPGF_sub_le ha (hy₁_mem t ht) (hy₂_mem t ht)
    have hprod_le : (y₁ t - y₂ t) * (mbpInfinitesimalPGF a (y₁ t) - mbpInfinitesimalPGF a (y₂ t)) ≤
        L * ((y₁ t - y₂ t) * (y₁ t - y₂ t)) :=
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <| (mul_le_mul_of_nonneg_left hlip
        (abs_nonneg _)).trans_eq (by rw [← mul_assoc, mul_comm _ L, mul_assoc, abs_mul_abs_self])
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hprod_le)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hφ_deriv t ht).continuousWithinAt) (fun t ht ↦ (hφ_deriv t
      (interior_subset ht)).mono interior_subset) fun t ht ↦ hφ_nonpos t (interior_subset ht)
  intro t ht
  have hle0 : φ t ≤ 0 := by simpa [φ, h0] using hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hzero : (y₁ t - y₂ t) * (y₁ t - y₂ t) * Real.exp (-2 * L * t) = 0 :=
    le_antisymm hle0 (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_right (Real.exp_ne_zero _)))

/-- Initial-value uniqueness of the backward Kolmogorov differential equation on `[0, ∞)` for
trajectories valued in `[-1, 1]` under `HasFiniteBranchingMean a`. -/
theorem eq_mbpPGF_of_hasDerivWithinAt {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) {y : ℝ → ℝ} (hy_mem : ∀ t ≥ 0, y t ∈ Icc (-1 : ℝ) 1)
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (mbpInfinitesimalPGF a (y t)) (Ici (0 : ℝ)) t)
    (hy_zero : y 0 = s) : ∀ t ≥ 0, y t = mbpPGF a t s :=
  eq_of_hasDerivWithinAt_mbpInfinitesimalPGF_Ici ha hy_mem
    (fun t _ ↦ abs_le.mp (abs_mbpPGF_le_one ha.isMarkovBranchingRates t (abs_le.mpr hs)))
    hy_deriv (fun t ht ↦ hasDerivWithinAt_mbpPGF_Ici ha.isMarkovBranchingRates ht hs)
    (by rw [hy_zero, mbpPGF_zero_time])

/-- Honesty of the minimal continuous-time branching PGF: `mbpPGF a t 1 = 1` for `t ≥ 0` under
`HasFiniteBranchingMean a`. -/
theorem mbpPGF_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t : ℝ} (ht : 0 ≤ t) :
    mbpPGF a t 1 = 1 := by
  symm; refine eq_mbpPGF_of_hasDerivWithinAt ha (s := 1) (y := fun _ ↦ 1) (by norm_num)
    (fun _ _ ↦ by norm_num) (fun τ _ ↦ ?_) rfl t ht
  rw [mbpInfinitesimalPGF_one ha.isMarkovBranchingRates]; exact hasDerivWithinAt_const τ (Ici 0) 1

/-- Under `HasFiniteBranchingMean a`, `mbpSingleMeasure a t` is a probability measure on `ℕ` for
all `t ≥ 0`. -/
theorem isProbabilityMeasure_mbpSingleMeasure {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (mbpSingleMeasure a t) := ⟨by
  have := isFiniteMeasure_mbpSingleMeasure ha.isMarkovBranchingRates t
  have h1 := mbpPGF_one ha ht
  rw [mbpPGF_def, TauCeti.Probability.pgf_one, measureReal_def] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1⟩

/-- Under `HasFiniteBranchingMean a`, `mbpTransitionMeasure a i t` is a probability measure on `ℕ`
for all `i : ℕ` and `t ≥ 0`. -/
theorem isProbabilityMeasure_mbpTransitionMeasure {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (mbpTransitionMeasure a i t) := by
  have := isProbabilityMeasure_mbpSingleMeasure ha ht; rw [mbpTransitionMeasure_def]; infer_instance

/-- Conservation of total transition probability `∑' j, mbpTransitionProb a i j t = 1` for `t ≥ 0`
under `HasFiniteBranchingMean a`. -/
theorem tsum_mbpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ∑' j : ℕ, mbpTransitionProb a i j t = 1 := by
  have := isProbabilityMeasure_mbpTransitionMeasure ha i ht
  have h := TauCeti.Probability.pgf_eq_tsum (mbpTransitionMeasure a i t) (t := 1) (by norm_num)
  rw [TauCeti.Probability.pgf_one, probReal_univ] at h; simpa [mbpTransitionProb_def] using h.symm

/-- Fixed-point invariance `mbpPGF a t (mbpExtinctionProb a) = mbpExtinctionProb a` for `t ≥ 0`
under `HasFiniteBranchingMean a`. -/
theorem mbpPGF_mbpExtinctionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t : ℝ}
    (ht : 0 ≤ t) : mbpPGF a t (mbpExtinctionProb a) = mbpExtinctionProb a := by
  have hq0 := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hq_mem : mbpExtinctionProb a ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith, mbpExtinctionProb_le_one ha.isMarkovBranchingRates⟩
  symm; refine eq_mbpPGF_of_hasDerivWithinAt ha (y := fun _ ↦ mbpExtinctionProb a) hq_mem
    (fun _ _ ↦ hq_mem) (fun τ _ ↦ ?_) rfl t ht
  rw [mbpInfinitesimalPGF_mbpExtinctionProb ha.isMarkovBranchingRates]
  exact hasDerivWithinAt_const τ (Ici (0 : ℝ)) (mbpExtinctionProb a)

private lemma mbpExtinctionProb_mul_mem_Icc {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : mbpExtinctionProb a * s ∈ Icc (-1 : ℝ) 1 := by
  have hq_pos := mbpExtinctionProb_pos ha; refine abs_le.mp ?_; rw [abs_mul, abs_of_pos hq_pos]
  exact (mul_le_of_le_one_right hq_pos.le (abs_le.mpr hs)).trans (mbpExtinctionProb_le_one ha)

/-- Honesty of the scaled generating function `mbpScaledPGF a t 1 = 1` for `t ≥ 0` under
`HasFiniteBranchingMean a`. -/
theorem mbpScaledPGF_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t : ℝ} (ht : 0 ≤ t) :
    mbpScaledPGF a t 1 = 1 := by
  rw [mbpScaledPGF_apply, mul_one, mbpPGF_mbpExtinctionProb ha ht,
    div_self (mbpExtinctionProb_pos ha.isMarkovBranchingRates).ne']

/-- Uniform bound `|mbpScaledPGF a t s| ≤ 1` for `t ≥ 0` and `|s| ≤ 1` under
`HasFiniteBranchingMean a`. -/
theorem abs_mbpScaledPGF_le_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : |s| ≤ 1) : |mbpScaledPGF a t s| ≤ 1 := by
  have ha' := ha.isMarkovBranchingRates
  have hq_pos := mbpExtinctionProb_pos ha'
  have hqs_abs := abs_le.mpr (mbpExtinctionProb_mul_mem_Icc ha' (abs_le.mp hs))
  have hq_abs : |mbpExtinctionProb a| ≤ 1 := abs_le.mpr ⟨by linarith, mbpExtinctionProb_le_one ha'⟩
  have := isFiniteMeasure_mbpSingleMeasure ha' t
  have hsum_qs := (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) hqs_abs).summable.norm
  have hsum_q := (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) hq_abs).summable
  have hle_q : |mbpPGF a t (mbpExtinctionProb a * s)| ≤ mbpExtinctionProb a := by
    rw [mbpPGF_eq_tsum ha' t hqs_abs, ← Real.norm_eq_abs]
    conv_rhs => rw [← mbpPGF_mbpExtinctionProb ha ht, mbpPGF_eq_tsum ha' t hq_abs]
    simp_rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] at hsum_qs hsum_q ⊢
    refine (norm_tsum_le_tsum_norm hsum_qs).trans (hsum_qs.tsum_le_tsum (fun j ↦ ?_) hsum_q)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow, abs_mul,
      abs_of_pos hq_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hq_pos.le hs) j) measureReal_nonneg
  rw [mbpScaledPGF_apply, abs_div, abs_of_pos hq_pos]; exact (div_le_one hq_pos).mpr hle_q

/-- Nonnegativity `0 ≤ mbpScaledPGF a t s` for `s ∈ [0, 1]` under `IsMarkovBranchingRates a`. -/
theorem mbpScaledPGF_nonneg {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ mbpScaledPGF a t s := by
  have hq_pos := mbpExtinctionProb_pos ha
  rw [mbpScaledPGF_apply]
  exact div_nonneg (mbpPGF_nonneg ha t ⟨mul_nonneg hq_pos.le hs.1,
    (mul_le_of_le_one_right hq_pos.le hs.2).trans (mbpExtinctionProb_le_one ha)⟩) hq_pos.le

/-- Upper bound `mbpScaledPGF a t s ≤ 1` for `t ≥ 0` and `s ∈ [0, 1]` under
`HasFiniteBranchingMean a`. -/
theorem mbpScaledPGF_le_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) : mbpScaledPGF a t s ≤ 1 :=
  (le_abs_self _).trans (abs_mbpScaledPGF_le_one ha ht (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))

/-- Interior backward Kolmogorov ODE `∂_t F̂(t; s) = f̂(F̂(t; s))` for `t > 0` and `s ∈ [-1, 1]`
under `IsMarkovBranchingRates a`. -/
theorem hasDerivAt_mbpScaledPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t s : ℝ}
    (ht : 0 < t) (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ mbpScaledPGF a τ s)
      (mbpScaledInfinitesimalPGF a (mbpScaledPGF a t s)) t :=
  ((hasDerivAt_mbpPGF ha ht (mbpExtinctionProb_mul_mem_Icc ha hs)).div_const
    (mbpExtinctionProb a)).congr_deriv <| by
      rw [mbpScaledInfinitesimalPGF_apply, mbpScaledPGF_apply,
        mul_div_cancel₀ _ (mbpExtinctionProb_pos ha).ne']

/-- Right-hand backward Kolmogorov ODE for `mbpScaledPGF` within `[0, ∞)` for `t ≥ 0` and
`s ∈ [-1, 1]` under `IsMarkovBranchingRates a`. -/
theorem hasDerivWithinAt_mbpScaledPGF_Ici {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun τ ↦ mbpScaledPGF a τ s)
      (mbpScaledInfinitesimalPGF a (mbpScaledPGF a t s)) (Ici (0 : ℝ)) t :=
  ((hasDerivWithinAt_mbpPGF_Ici ha ht (mbpExtinctionProb_mul_mem_Icc ha hs)).div_const
    (mbpExtinctionProb a)).congr_deriv <| by
      rw [mbpScaledInfinitesimalPGF_apply, mbpScaledPGF_apply,
        mul_div_cancel₀ _ (mbpExtinctionProb_pos ha).ne']

/-- Functional semigroup equation `F(t + τ; s) = F(t; F(τ; s))` for `t, τ ≥ 0` and `s ∈ [-1, 1]`
under `HasFiniteBranchingMean a`. -/
theorem mbpPGF_add {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t τ s : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    mbpPGF a (t + τ) s = mbpPGF a t (mbpPGF a τ s) := by
  have habs : |s| ≤ 1 := abs_le.mpr hs
  refine eq_mbpPGF_of_hasDerivWithinAt ha
    (abs_le.mp (abs_mbpPGF_le_one ha.isMarkovBranchingRates τ habs))
    (fun u _ ↦ abs_le.mp (abs_mbpPGF_le_one ha.isMarkovBranchingRates (u + τ) habs))
    (fun u hu ↦ ?_) (by rw [zero_add]) t ht
  have hmaps : MapsTo (fun v : ℝ ↦ v + τ) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
    fun v hv ↦ add_nonneg hv hτ
  exact ((hasDerivWithinAt_mbpPGF_Ici ha.isMarkovBranchingRates (add_nonneg hu hτ) hs).comp u
    (((hasDerivAt_id' u).add_const τ).hasDerivWithinAt) hmaps).congr_deriv (mul_one _)

/-- Scaled functional semigroup equation `F̂(t + τ; s) = F̂(t; F̂(τ; s))` for `t, τ ≥ 0` and
`s ∈ [-1, 1]` under `HasFiniteBranchingMean a`. -/
theorem mbpScaledPGF_add {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t τ s : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    mbpScaledPGF a (t + τ) s = mbpScaledPGF a t (mbpScaledPGF a τ s) := by
  rw [mbpScaledPGF_apply, mbpScaledPGF_apply, mbpScaledPGF_apply,
    mul_div_cancel₀ _ (mbpExtinctionProb_pos ha.isMarkovBranchingRates).ne',
    mbpPGF_add ha ht hτ (mbpExtinctionProb_mul_mem_Icc ha.isMarkovBranchingRates hs)]

/-- Generating-function branching power law `G_{P_i(t)}(s) = (F(t; s))^i` for `t ≥ 0` and
`|s| ≤ 1` under `HasFiniteBranchingMean a`. -/
theorem pgf_mbpTransitionMeasure {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (mbpTransitionMeasure a i t) s = (mbpPGF a t s) ^ i := by
  have := isProbabilityMeasure_mbpSingleMeasure ha ht
  rw [mbpTransitionMeasure_def, pgf_convolutionPower_finite (mbpSingleMeasure a t) i hs, mbpPGF_def]

/-- Power-series branching identity `∑' j, P_{ij}(t) s^j = (F(t; s))^i` for `t ≥ 0` and `|s| ≤ 1`
under `HasFiniteBranchingMean a`. -/
theorem tsum_mbpTransitionProb_mul_pow {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    ∑' j : ℕ, mbpTransitionProb a i j t * s ^ j = (mbpPGF a t s) ^ i := by
  have := isProbabilityMeasure_mbpTransitionMeasure ha i ht
  rw [← pgf_mbpTransitionMeasure ha i ht hs, TauCeti.Probability.pgf_eq_tsum _ hs]; rfl

/-- Measure-level Chapman–Kolmogorov semigroup equation on `[0, ∞)`:
`(P_i(u)).bind (fun k ↦ P_k(t - u)) = P_i(t)` for `0 ≤ u ≤ t` under `HasFiniteBranchingMean a`. -/
theorem mbpTransitionMeasure_bind_sub {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    (mbpTransitionMeasure a i u).bind (fun k ↦ mbpTransitionMeasure a k (t - u)) =
      mbpTransitionMeasure a i t := by
  have ht : 0 ≤ t := hu.trans hut; have htu : 0 ≤ t - u := sub_nonneg.mpr hut
  have : IsProbabilityMeasure (mbpTransitionMeasure a i u) :=
    isProbabilityMeasure_mbpTransitionMeasure ha i hu
  have : IsProbabilityMeasure (mbpTransitionMeasure a i t) :=
    isProbabilityMeasure_mbpTransitionMeasure ha i ht
  have : IsProbabilityMeasure
      ((mbpTransitionMeasure a i u).bind (fun k ↦ mbpTransitionMeasure a k (t - u))) :=
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun k ↦ isProbabilityMeasure_mbpTransitionMeasure ha k htu)
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro s hs
  have habs : |s| ≤ 1 := (abs_lt.mpr hs).le
  rw [TauCeti.Probability.pgf_def, Measure.integral_bind (measurable_of_countable _).aemeasurable
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs)]
  have hinner (k : ℕ) : (∫ m : ℕ, s ^ (id m) ∂mbpTransitionMeasure a k (t - u)) =
      (mbpPGF a (t - u) s) ^ (id k) := by
    rw [← TauCeti.Probability.pgf_def, pgf_mbpTransitionMeasure ha k htu habs, id_eq]
  simp_rw [hinner, ← TauCeti.Probability.pgf_def]
  rw [pgf_mbpTransitionMeasure ha i hu (abs_mbpPGF_le_one ha.isMarkovBranchingRates (t - u) habs),
    pgf_mbpTransitionMeasure ha i ht habs, ← mbpPGF_add ha hu htu ⟨hs.1.le, hs.2.le⟩,
    add_sub_cancel]

/-- Additive-time measure-level Chapman–Kolmogorov equation:
`(P_i(t)).bind (fun k ↦ P_k(τ)) = P_i(t + τ)` for `t, τ ≥ 0` under `HasFiniteBranchingMean a`. -/
theorem mbpTransitionMeasure_add_time {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    (mbpTransitionMeasure a i t).bind (fun k ↦ mbpTransitionMeasure a k τ) =
      mbpTransitionMeasure a i (t + τ) := by
  simpa [add_sub_cancel_left] using
    mbpTransitionMeasure_bind_sub ha i ht (le_add_of_nonneg_right hτ)

/-- Transition-probability Chapman–Kolmogorov equation
`P_{ij}(t) = ∑' k, P_{ik}(u) * P_{kj}(t - u)` for `0 ≤ u ≤ t` under `HasFiniteBranchingMean a`. -/
theorem mbpTransitionProb_eq_tsum_mul {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i j : ℕ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    mbpTransitionProb a i j t =
      ∑' k : ℕ, mbpTransitionProb a i k u * mbpTransitionProb a k j (t - u) := by
  have htu : 0 ≤ t - u := sub_nonneg.mpr hut
  have : IsProbabilityMeasure (mbpTransitionMeasure a i u) :=
    isProbabilityMeasure_mbpTransitionMeasure ha i hu
  have hbind : ((mbpTransitionMeasure a i u).bind (fun k ↦ mbpTransitionMeasure a k (t - u))).real
      {j} = (mbpTransitionMeasure a i t).real {j} :=
    congrArg (fun μ : Measure ℕ ↦ μ.real {j}) (mbpTransitionMeasure_bind_sub ha i hu hut)
  rw [Measure.bind_apply_real (measurable_of_countable _).aemeasurable (measurableSet_singleton j)
      (Eventually.of_forall fun k ↦ by
        have := isProbabilityMeasure_mbpTransitionMeasure ha k htu; exact measure_ne_top _ _)]
    at hbind
  have hint_prod : Integrable (fun k : ℕ ↦ (mbpTransitionMeasure a k (t - u)).real {j})
      (mbpTransitionMeasure a i u) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        have := isProbabilityMeasure_mbpTransitionMeasure ha k htu
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  rw [integral_countable hint_prod] at hbind
  simpa only [smul_eq_mul, mbpTransitionProb_def] using hbind.symm

end UniquenessAndSemigroup

end ProbabilityTheory
