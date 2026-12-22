module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.GeneratingFunction

import PaperLib.Probability.Distributions.GeneralizedGammaConv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Cdf
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Stationary Discrete Immigration Distribution and Continuous-Time Convergence Bridges

Constructive stationary discrete distribution $\pi$ on $\mathbb{N}$ attached to a critical
non-degenerate offspring law $\nu$, nontrivial immigration law $\eta$, and branching rate $\mu > 0$,
together with continuous-time (`atTop : Filter ℝ`) weak, `cdf`, and conditional PMF convergence
bridges under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.stationaryImmigrationPMF`: stationary discrete distribution $\pi$ on
  $\mathbb{N}$ with $\pi(\{0\}) = 0$ and generating function $1 - \Delta(s) / Q$ on $[0, 1]$.
* `ProbabilityTheory.tendsto_probabilityMeasure_of_tendsto_laplace_atTop`: continuous-time weak
  convergence in `ProbabilityMeasure ℝ` from Laplace-transform convergence on $[0, \infty)$.
* `ProbabilityTheory.tendsto_cdf_of_tendsto_laplace_atTop`: continuous-time pointwise `cdf`
  convergence at continuity points of the limit `cdf`.
* `ProbabilityTheory.tendsto_condNormalizedLaw_and_cdf`,
  `ProbabilityTheory.tendsto_condNormalizedLaw_cdf_eventually`: continuous-time conditional
  normalized law and `cdf` convergence bridges from PGF ratios.
* `ProbabilityTheory.tendsto_condPMF_of_pgf`: continuous-time conditional singleton probability
  convergence from PGF ratios on $[0, 1)$.

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

namespace ProbabilityTheory

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### 1. Stationary Discrete Law -/

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  have h1 := (ENNReal.tendsto_nat_tsum f).comp (tendsto_add_atTop_nat 1)
  have h2 : (fun n ↦ ∑ i ∈ Finset.range (n + 1), f i) =
      fun n ↦ f 0 + ∑ i ∈ Finset.range n, f (i + 1) :=
    funext fun n ↦ by rw [Finset.sum_range_succ', add_comm]
  rw [Function.comp_def, h2] at h1
  exact tendsto_nhds_unique h1
    (tendsto_const_nhds.add (ENNReal.tendsto_nat_tsum (fun n ↦ f (n + 1))))

private lemma ennreal_tsum_eq_sum_add_tsum_add (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' m : ℕ, f m) = (∑ m ∈ Finset.range N, f m) + ∑' k : ℕ, f (N + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, ennreal_tsum_eq_zero_add (fun k ↦ f (N + k))]
    exact congrArg (Add.add _) (congrArg (Add.add _)
      (congrArg tsum (funext fun k ↦ congrArg f (by omega))))

private def pmfTailMass (ρ : PMF ℕ) (n : ℕ) : ℝ := ∑' k : ℕ, (ρ (n + 1 + k)).toReal

private lemma pmf_toReal_summable (ρ : PMF ℕ) : Summable (fun k : ℕ ↦ (ρ k).toReal) :=
  ENNReal.summable_toReal (by simp)

private lemma pmf_toReal_tsum (ρ : PMF ℕ) : ∑' k : ℕ, (ρ k).toReal = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun k ↦ ρ.apply_ne_top k)
  rw [ρ.tsum_coe, ENNReal.toReal_one] at h; exact h.symm

private lemma pmfTailMass_nonneg (ρ : PMF ℕ) (n : ℕ) : 0 ≤ pmfTailMass ρ n :=
  tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg

private lemma pmfTailMass_succ (ρ : PMF ℕ) (n : ℕ) :
    pmfTailMass ρ n = (ρ (n + 1)).toReal + pmfTailMass ρ (n + 1) := by
  have hs : Summable (fun k : ℕ ↦ (ρ (n + 1 + k)).toReal) :=
    (pmf_toReal_summable ρ).comp_injective (fun a b h ↦ by omega)
  rw [pmfTailMass, hs.tsum_eq_zero_add, add_zero, pmfTailMass]
  exact congrArg (Add.add _) (congrArg tsum (funext fun k ↦ by congr 2; omega))

private lemma pmfTailMass_zero (ρ : PMF ℕ) : pmfTailMass ρ 0 = 1 - (ρ 0).toReal := by
  have h := (pmf_toReal_summable ρ).tsum_eq_zero_add; rw [pmf_toReal_tsum] at h
  have h0 : pmfTailMass ρ 0 = ∑' k : ℕ, (ρ (k + 1)).toReal :=
    congrArg tsum (funext fun k ↦ by congr 2; omega)
  linarith

private lemma pmfTailMass_le_one (ρ : PMF ℕ) (n : ℕ) : pmfTailMass ρ n ≤ 1 := by
  have h := (pmf_toReal_summable ρ).sum_add_tsum_nat_add (n + 1)
  have h0 : (∑' i : ℕ, (ρ (i + (n + 1))).toReal) = pmfTailMass ρ n :=
    congrArg tsum (funext fun i ↦ by congr 2; omega)
  rw [pmf_toReal_tsum, h0] at h
  linarith [Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ ↦
    (ENNReal.toReal_nonneg : 0 ≤ (ρ k).toReal)]

private lemma summable_pmfTailMass_mul_pow (ρ : PMF ℕ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ pmfTailMass ρ n * u ^ n) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg u) (abs_lt.mpr hu))
    fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pmfTailMass_nonneg ρ n), abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) n) (pmfTailMass_le_one ρ n)

private lemma one_sub_mul_tsum_pmfTailMass (ρ : PMF ℕ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    (1 - u) * ∑' n : ℕ, pmfTailMass ρ n * u ^ n = 1 - pgf id ρ.toMeasure u := by
  have hs := summable_pmfTailMass_mul_pow ρ hu
  have hsu : Summable (fun n : ℕ ↦ pmfTailMass ρ n * u ^ (n + 1)) :=
    (hs.mul_left u).congr fun n ↦ by ring
  have hsu1 : Summable (fun n : ℕ ↦ pmfTailMass ρ (n + 1) * u ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hpgf : pgf id ρ.toMeasure u = ∑' k : ℕ, (ρ k).toReal * u ^ k := by
    rw [TauCeti.Probability.pgf_eq_tsum ρ.toMeasure (abs_lt.mpr hu).le]
    exact congrArg tsum (funext fun k ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton ρ k (measurableSet_singleton k)])
  have hp : Summable (fun k : ℕ ↦ (ρ k).toReal * u ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg u) (abs_lt.mpr hu))
      fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) k)
          (by simpa [measureReal_def, PMF.toMeasure_apply_singleton] using
            (measureReal_le_one (μ := ρ.toMeasure) (s := {k})))
  have hsub : (∑' n : ℕ, pmfTailMass ρ (n + 1) * u ^ (n + 1)) -
      (∑' n : ℕ, pmfTailMass ρ n * u ^ (n + 1)) =
      ∑' n : ℕ, -(ρ (n + 1)).toReal * u ^ (n + 1) := by
    rw [← hsu1.tsum_sub hsu]
    exact congrArg tsum (funext fun n ↦ by rw [pmfTailMass_succ ρ n]; ring)
  have hshift : u * ∑' n : ℕ, pmfTailMass ρ n * u ^ n =
      ∑' n : ℕ, pmfTailMass ρ n * u ^ (n + 1) := by
    rw [← tsum_mul_left]; exact congrArg tsum (funext fun n ↦ by ring)
  have hneg : (∑' n : ℕ, -(ρ (n + 1)).toReal * u ^ (n + 1)) =
      -∑' n : ℕ, (ρ (n + 1)).toReal * u ^ (n + 1) := by
    rw [show (fun n : ℕ ↦ -(ρ (n + 1)).toReal * u ^ (n + 1)) =
      fun n ↦ -((ρ (n + 1)).toReal * u ^ (n + 1)) from funext fun _ ↦ by ring, tsum_neg]
  have hsp : (∑' k : ℕ, (ρ k).toReal * u ^ k) =
      (ρ 0).toReal + ∑' n : ℕ, (ρ (n + 1)).toReal * u ^ (n + 1) := by
    simpa only [pow_zero, mul_one] using hp.tsum_eq_zero_add
  rw [sub_mul, one_mul, hshift, hs.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]; rw [add_sub_assoc, hsub, pmfTailMass_zero, hneg, hpgf, hsp]; ring

private lemma tsum_pmfTailMass_eq_one {ν : PMF ℕ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) : ∑' n : ℕ, pmfTailMass ν n = 1 := by
  have hcomm := tsum_comm (f := fun n m : ℕ ↦ if n < m then ν m else 0)
  have hleft : ∀ n : ℕ, (∑' m : ℕ, if n < m then ν m else 0) =
      ENNReal.ofReal (pmfTailMass ν n) := fun n ↦ by
    rw [ennreal_tsum_eq_sum_add_tsum_add (fun m ↦ if n < m then ν m else 0) (n + 1)]
    have hfin : ∑ m ∈ Finset.range (n + 1), (if n < m then ν m else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦
        ite_eq_right (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    have htail : (∑' k : ℕ, if n < n + 1 + k then ν (n + 1 + k) else 0) =
        ∑' k : ℕ, ν (n + 1 + k) := congrArg tsum (funext fun k ↦ ite_eq_left (by omega))
    have hsum_shift : Summable (fun k : ℕ ↦ (ν (n + 1 + k)).toReal) :=
      (pmf_toReal_summable ν).comp_injective (fun a b h ↦ by omega)
    rw [hfin, zero_add, htail, pmfTailMass,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_shift]
    exact congrArg tsum (funext fun k ↦ (ENNReal.ofReal_toReal (ν.apply_ne_top _)).symm)
  have hright : ∀ m : ℕ, (∑' n : ℕ, if n < m then ν m else 0) =
      ENNReal.ofReal ((m : ℝ) * (ν m).toReal) := fun m ↦ by
    have hsum : (∑' n : ℕ, if n < m then ν m else 0) = ∑ _ ∈ Finset.range m, ν m := by
      rw [tsum_eq_sum (s := Finset.range m)]
      · exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn)
      · exact fun n hn ↦ ite_eq_right (not_lt.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hn)))
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (ν.apply_ne_top m)]
  simp_rw [hleft, hright] at hcomm
  have hmean_summable : Summable (fun m : ℕ ↦ (m : ℝ) * (ν m).toReal) := by
    by_contra hnot; rw [tsum_eq_zero_of_not_summable hnot] at hν_mean; norm_num at hν_mean
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (Nat.cast_nonneg m) ENNReal.toReal_nonneg)
    hmean_summable, hν_mean, ENNReal.ofReal_one] at hcomm
  have htail_summable : Summable (pmfTailMass ν) :=
    (ENNReal.summable_toReal (by rw [hcomm]; exact ENNReal.one_ne_top)).congr
      fun n ↦ ENNReal.toReal_ofReal (pmfTailMass_nonneg ν n)
  rw [← ENNReal.ofReal_tsum_of_nonneg (pmfTailMass_nonneg ν) htail_summable] at hcomm
  exact ENNReal.ofReal_eq_one.mp hcomm

private lemma tsum_pmfTailMass_succ {ν : PMF ℕ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) :
    Summable (pmfTailMass ν) ∧ ∑' n : ℕ, pmfTailMass ν (n + 1) = (ν 0).toReal := by
  have hs : Summable (pmfTailMass ν) := by
    by_contra hnot; have h0 := tsum_pmfTailMass_eq_one hν_mean
    rw [tsum_eq_zero_of_not_summable hnot] at h0; norm_num at h0
  have hsp := hs.tsum_eq_zero_add
  rw [tsum_pmfTailMass_eq_one hν_mean, pmfTailMass_zero] at hsp; exact ⟨hs, by linarith⟩

private lemma pmf_zero_pos_of_critical {ν : PMF ℕ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) : 0 < (ν 0).toReal := by
  obtain ⟨hs, hsucc⟩ := tsum_pmfTailMass_succ hν_mean
  by_contra hle
  have hzero : (ν 0).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
  rw [hzero] at hsucc
  have h1 : pmfTailMass ν 1 = 0 := by
    have h1_le := ((summable_nat_add_iff 1).mpr hs).le_tsum 0
      fun n _ ↦ pmfTailMass_nonneg ν (n + 1)
    linarith [pmfTailMass_nonneg ν 1]
  have hnu1 : (ν 1).toReal = 1 := by
    have hs0 := pmfTailMass_succ ν 0; rw [pmfTailMass_zero, hzero, h1] at hs0; linarith
  exact hν1.ne (by rw [← ENNReal.ofReal_toReal (ν.apply_ne_top 1), hnu1, ENNReal.ofReal_one])

private def renewalSeq (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ k : Fin (m + 1), h k.val * renewalSeq h (m - k.val)

private lemma renewalSeq_nonneg_and_le_one {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n) (hh_sum : ∑' n : ℕ, h n = 1) (m : ℕ) :
    0 ≤ renewalSeq h m ∧ renewalSeq h m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp [renewalSeq]
    · rw [renewalSeq]
      refine ⟨Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hh_nonneg k.val) (ih (m -
            k.val) (Nat.lt_succ_of_le (Nat.sub_le m k.val))).1, ?_⟩
      calc ∑ k : Fin (m + 1), h k.val * renewalSeq h (m - k.val)
          ≤ ∑ k : Fin (m + 1), h k.val := Finset.sum_le_sum fun k _ ↦
            mul_le_of_le_one_right (hh_nonneg k.val)
              (ih (m - k.val) (Nat.lt_succ_of_le (Nat.sub_le m k.val))).2
        _ = ∑ k ∈ Finset.range (m + 1), h k := Fin.sum_univ_eq_sum_range h (m + 1)
        _ ≤ ∑' k : ℕ, h k := Summable.sum_le_tsum (Finset.range (m + 1)) (fun k _ ↦ hh_nonneg k)
            (by
              by_contra hnot; rw [tsum_eq_zero_of_not_summable hnot] at hh_sum
              norm_num at hh_sum)
        _ = 1 := hh_sum

private lemma summable_renewalSeq_mul_pow {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n) (hh_sum : ∑' n : ℕ, h n = 1) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    Summable (fun m : ℕ ↦ renewalSeq h m * u ^ m) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg u) (abs_lt.mpr hu))
    fun m ↦ by
      have hm := renewalSeq_nonneg_and_le_one hh_nonneg hh_sum m
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm.1, abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) m) hm.2

private lemma one_sub_mul_tsum_renewalSeq {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n) (hh_sum : ∑' n : ℕ, h n = 1) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    (1 - ∑' n : ℕ, h n * u ^ (n + 1)) * (∑' m : ℕ, renewalSeq h m * u ^ m) = 1 := by
  set h' : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | n + 1 => h n
  have hh'_le : ∀ k : ℕ, 0 ≤ h' k ∧ h' k ≤ 1 := fun k ↦ by
    rcases k with _ | n
    · simp [h']
    · refine ⟨hh_nonneg n, ?_⟩
      have hs : Summable h := by
        by_contra hnot; rw [tsum_eq_zero_of_not_summable hnot] at hh_sum; norm_num at hh_sum
      exact (hs.le_tsum n fun _ _ ↦ hh_nonneg _).trans_eq hh_sum
  have hs1 : Summable (fun k : ℕ ↦ ‖h' k * u ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh'_le k).1, abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) k) (hh'_le k).2)
      (summable_geometric_of_lt_one (abs_nonneg u) (abs_lt.mpr hu))
  have hs2 := (summable_renewalSeq_mul_pow hh_nonneg hh_sum hu).norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
  have hh'_tsum : (∑' k : ℕ, h' k * u ^ k) = ∑' n : ℕ, h n * u ^ (n + 1) := by
    simpa [h'] using hs1.of_norm.tsum_eq_zero_add
  have hanti : ∀ N : ℕ, (∑ pq ∈ Finset.antidiagonal N, (h' pq.1 * u ^ pq.1) *
      (renewalSeq h pq.2 * u ^ pq.2)) =
      (if N = 0 then 0 else renewalSeq h N) * u ^ N := fun N ↦ by
    have hpow : (∑ pq ∈ Finset.antidiagonal N, (h' pq.1 * u ^ pq.1) *
        (renewalSeq h pq.2 * u ^ pq.2)) =
        (∑ pq ∈ Finset.antidiagonal N, h' pq.1 * renewalSeq h pq.2) * u ^ N := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun pq hpq ↦ by
        rw [← Finset.mem_antidiagonal.mp hpq, pow_add]; ring
    rw [hpow]; congr 1
    rcases N with _ | m
    · simp [h']
    · rw [ite_eq_right (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ h' i * renewalSeq h j) (m + 1),
        Finset.sum_range_succ']
      simp only [h', zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
      rw [renewalSeq, Fin.sum_univ_eq_sum_range (fun k ↦ h k * renewalSeq h (m - k)) (m + 1)]
  rw [hh'_tsum] at hprod; simp_rw [hanti] at hprod
  have hsplit : (∑' N : ℕ, (if N = 0 then 0 else renewalSeq h N) * u ^ N) =
      (∑' m : ℕ, renewalSeq h m * u ^ m) - 1 := by
    have h0 := (summable_renewalSeq_mul_pow hh_nonneg hh_sum hu).tsum_eq_zero_add
    have h00 : renewalSeq h 0 = 1 := by simp [renewalSeq]
    rw [pow_zero, mul_one, h00] at h0
    have hs_if : Summable (fun N : ℕ ↦ (if N = 0 then 0 else renewalSeq h N) * u ^ N) := by
      refine (summable_renewalSeq_mul_pow hh_nonneg hh_sum hu).congr_cofinite ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop 1] with N hN; simp [Nat.ne_of_gt hN]
    have h1 : (∑' N : ℕ, (if N = 0 then 0 else renewalSeq h N) * u ^ N) =
        ∑' m : ℕ, renewalSeq h (m + 1) * u ^ (m + 1) := by simpa using hs_if.tsum_eq_zero_add
    rw [h1]; linarith
  rw [hsplit] at hprod; linarith

private def stationarySeriesCoeff (ν η : PMF ℕ) (m : ℕ) : ℝ :=
  (ν 0).toReal⁻¹ * ∑ pq ∈ Finset.antidiagonal m,
    pmfTailMass η pq.1 * renewalSeq (fun n ↦ pmfTailMass ν (n + 1) / (ν 0).toReal) pq.2

private lemma stationarySeriesCoeff_nonneg (ν η : PMF ℕ) (m : ℕ) :
    0 ≤ stationarySeriesCoeff ν η m := by
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun pq _ ↦ mul_nonneg (pmfTailMass_nonneg η pq.1) ?_)
  induction pq.2 using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp [renewalSeq]
    · rw [renewalSeq]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (div_nonneg (pmfTailMass_nonneg ν _) ENNReal.toReal_nonneg)
        (ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val)))

private lemma stationarySeriesCoeff_le {ν : PMF ℕ} (η : PMF ℕ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (m : ℕ) :
    stationarySeriesCoeff ν η m ≤ (ν 0).toReal⁻¹ * (m + 1) := by
  have h0_pos := pmf_zero_pos_of_critical hν_mean hν1
  set h : ℕ → ℝ := fun n ↦ pmfTailMass ν (n + 1) / (ν 0).toReal
  have hh_nonneg : ∀ n, 0 ≤ h n := fun n ↦ div_nonneg (pmfTailMass_nonneg ν _) h0_pos.le
  have hh_sum : ∑' n : ℕ, h n = 1 := by
    rw [tsum_div_const, (tsum_pmfTailMass_succ hν_mean).2, div_self h0_pos.ne']
  rw [stationarySeriesCoeff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h0_pos.le)
  calc ∑ pq ∈ Finset.antidiagonal m, pmfTailMass η pq.1 * renewalSeq h pq.2
      ≤ ∑ _ ∈ Finset.antidiagonal m, (1 : ℝ) := Finset.sum_le_sum fun pq _ ↦
        (mul_le_mul (pmfTailMass_le_one η pq.1)
          (renewalSeq_nonneg_and_le_one hh_nonneg hh_sum pq.2).2
          (renewalSeq_nonneg_and_le_one hh_nonneg hh_sum pq.2).1 zero_le_one).trans_eq (mul_one 1)
    _ = m + 1 := by simp

private lemma summable_stationarySeriesCoeff_mul_pow {ν : PMF ℕ} (η : PMF ℕ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1)
    {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    Summable (fun m : ℕ ↦ stationarySeriesCoeff ν η m * u ^ m) := by
  have hgeom : Summable (fun m : ℕ ↦ (ν 0).toReal⁻¹ * ((m : ℝ) ^ 1 * ‖u‖ ^ m + ‖u‖ ^ m)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using abs_lt.mpr hu)).add
      (summable_geometric_of_lt_one (abs_nonneg u) (abs_lt.mpr hu))).mul_left _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stationarySeriesCoeff_nonneg ν η m), abs_pow]
  calc stationarySeriesCoeff ν η m * |u| ^ m
      ≤ ((ν 0).toReal⁻¹ * (m + 1)) * |u| ^ m :=
        mul_le_mul_of_nonneg_right (stationarySeriesCoeff_le η hν_mean hν1 m)
          (pow_nonneg (abs_nonneg u) m)
    _ = (ν 0).toReal⁻¹ * ((m : ℝ) ^ 1 * ‖u‖ ^ m + ‖u‖ ^ m) := by
        rw [Real.norm_eq_abs, pow_one]; ring

private lemma tsum_stationarySeriesCoeff_eq {ν : PMF ℕ} (η : PMF ℕ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1)
    {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ∑' m : ℕ, stationarySeriesCoeff ν η m * u ^ m =
      (1 - pgf id η.toMeasure u) / (pgf id ν.toMeasure u - u) := by
  have h0_pos := pmf_zero_pos_of_critical hν_mean hν1
  set h : ℕ → ℝ := fun n ↦ pmfTailMass ν (n + 1) / (ν 0).toReal
  have hh_nonneg : ∀ n, 0 ≤ h n := fun n ↦ div_nonneg (pmfTailMass_nonneg ν _) h0_pos.le
  have hh_sum : ∑' n : ℕ, h n = 1 := by
    rw [tsum_div_const, (tsum_pmfTailMass_succ hν_mean).2, div_self h0_pos.ne']
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_pmfTailMass_mul_pow η hu).norm (summable_renewalSeq_mul_pow hh_nonneg hh_sum hu).norm
  have hterm : ∀ m : ℕ, (∑ pq ∈ Finset.antidiagonal m,
      (pmfTailMass η pq.1 * u ^ pq.1) * (renewalSeq h pq.2 * u ^ pq.2)) =
      (ν 0).toReal * (stationarySeriesCoeff ν η m * u ^ m) := fun m ↦ by
    rw [stationarySeriesCoeff]
    have hsum : (∑ pq ∈ Finset.antidiagonal m,
        (pmfTailMass η pq.1 * u ^ pq.1) * (renewalSeq h pq.2 * u ^ pq.2)) =
        (∑ pq ∈ Finset.antidiagonal m, pmfTailMass η pq.1 * renewalSeq h pq.2) * u ^ m := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun pq hpq ↦ by
        rw [← Finset.mem_antidiagonal.mp hpq, pow_add]; ring
    rw [hsum]; dsimp only [h]; field_simp [h0_pos.ne']
  simp_rw [hterm, tsum_mul_left] at hprod
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu.2)
  have hη_eq : ∑' n : ℕ, pmfTailMass η n * u ^ n = (1 - pgf id η.toMeasure u) / (1 - u) := by
    rw [← one_sub_mul_tsum_pmfTailMass η hu, mul_div_cancel_left₀ _ h1u]
  have hν_tail : pgf id ν.toMeasure u - u =
      (1 - u) * (ν 0).toReal * (1 - ∑' n : ℕ, h n * u ^ (n + 1)) := by
    have h1 := one_sub_mul_tsum_pmfTailMass ν hu
    have hsplit_u := (summable_pmfTailMass_mul_pow ν hu).tsum_eq_zero_add
    have hsum_h : (∑' n : ℕ, pmfTailMass ν (n + 1) * u ^ (n + 1)) =
        (ν 0).toReal * ∑' n : ℕ, h n * u ^ (n + 1) := by
      rw [← tsum_mul_left]
      exact congrArg tsum (funext fun n ↦ by dsimp only [h]; field_simp [h0_pos.ne'])
    rw [pmfTailMass_zero, pow_zero, mul_one, hsum_h] at hsplit_u
    rw [hsplit_u] at h1; linarith
  have hden_ne : (1 - ∑' n : ℕ, h n * u ^ (n + 1)) ≠ 0 := fun hzero ↦ by
    have hren := one_sub_mul_tsum_renewalSeq hh_nonneg hh_sum hu
    rw [hzero, zero_mul] at hren; exact zero_ne_one hren
  rw [hη_eq, eq_inv_of_mul_eq_one_right (one_sub_mul_tsum_renewalSeq hh_nonneg hh_sum hu)] at hprod
  have hS_eq : (∑' m : ℕ, stationarySeriesCoeff ν η m * u ^ m) =
      ((1 - pgf id η.toMeasure u) / (1 - u)) *
        ((ν 0).toReal * (1 - ∑' n : ℕ, h n * u ^ (n + 1)))⁻¹ := by
    calc (∑' m : ℕ, stationarySeriesCoeff ν η m * u ^ m)
        = (ν 0).toReal⁻¹ * ((ν 0).toReal * ∑' m : ℕ, stationarySeriesCoeff ν η m * u ^ m) := by
          field_simp [h0_pos.ne']
      _ = ((1 - pgf id η.toMeasure u) / (1 - u)) *
            ((ν 0).toReal * (1 - ∑' n : ℕ, h n * u ^ (n + 1)))⁻¹ := by
          rw [← hprod, mul_inv]; ring
  rw [hS_eq, hν_tail]; field_simp [h1u, h0_pos.ne', hden_ne]

private lemma integrand_eq_tsum_stationarySeriesCoeff {ν η : PMF ℕ} {μ : ℝ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hμ : 0 < μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) =
      ∑' m : ℕ, μ⁻¹ * stationarySeriesCoeff ν η m * u ^ m := by
  have hu_Ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have hdiv : (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) =
      μ⁻¹ * ((1 - pgf id η.toMeasure u) / (pgf id ν.toMeasure u - u)) := by field_simp
  rw [hdiv, ← tsum_stationarySeriesCoeff_eq η hν_mean hν1 hu_Ioo, ← tsum_mul_left]
  exact congrArg tsum (funext fun m ↦ by ring)

private lemma integrand_nonneg_on_Ioo {ν η : PMF ℕ} {μ : ℝ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hμ : 0 < μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) := by
  rw [integrand_eq_tsum_stationarySeriesCoeff hν_mean hν1 hμ hu]
  exact tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hμ.le)
    (stationarySeriesCoeff_nonneg ν η m)) (pow_nonneg hu.1.le m)

private lemma stationaryIntegral_pos {ν η : PMF ℕ} {μ : ℝ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hη0 : η 0 < 1)
    (hμ : 0 < μ)
    (hint : IntegrableOn (fun u ↦ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)))
      (Ioo 0 1)) :
    0 < ∫ u in (0 : ℝ)..1, (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) := by
  have h0_pos := pmf_zero_pos_of_critical hν_mean hν1
  have hη0_lt : (η 0).toReal < 1 := by
    by_contra hge
    have h1 : (1 : ℝ≥0∞) ≤ η 0 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (η.apply_ne_top 0)]
      exact ENNReal.ofReal_le_ofReal (not_lt.mp hge)
    exact hη0.ne (le_antisymm (PMF.coe_le_one η 0) h1)
  have hc0_pos : 0 < μ⁻¹ * stationarySeriesCoeff ν η 0 := by
    have hsc0 : 0 < stationarySeriesCoeff ν η 0 := by
      rw [stationarySeriesCoeff, show Finset.antidiagonal 0 = {(0, 0)} from rfl]
      simp only [Finset.sum_singleton, renewalSeq, mul_one]
      exact mul_pos (inv_pos.mpr h0_pos) (by rw [pmfTailMass_zero]; linarith)
    exact mul_pos (inv_pos.mpr hμ) hsc0
  have hmono : ∀ u ∈ Ioo (0 : ℝ) 1,
      μ⁻¹ * stationarySeriesCoeff ν η 0 ≤
        (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) := fun u hu ↦ by
    have hu_Ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    have hdiv : (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) =
        μ⁻¹ * ((1 - pgf id η.toMeasure u) / (pgf id ν.toMeasure u - u)) := by field_simp
    rw [hdiv, ← tsum_stationarySeriesCoeff_eq η hν_mean hν1 hu_Ioo]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ.le)
    simpa using (summable_stationarySeriesCoeff_mul_pow η hν_mean hν1 hu_Ioo).le_tsum 0
      fun m _ ↦ mul_nonneg (stationarySeriesCoeff_nonneg ν η m) (pow_nonneg hu.1.le m)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hle_int := setIntegral_mono_on (integrableOn_const (hs := by simp)) hint
    measurableSet_Ioo hmono
  simp at hle_int; linarith

private lemma stationarySeries_lintegral_eq {ν η : PMF ℕ} {μ : ℝ}
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hμ : 0 < μ)
    (hint : IntegrableOn (fun u ↦ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)))
      (Ioo 0 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (∫ u in s..1,
      (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))) =
      ∑' m : ℕ, ENNReal.ofReal
        ((stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ)) * (1 - s ^ (m + 1))) := by
  have hsub : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦ ⟨hs0.trans_lt hu.1, hu.2⟩
  rw [intervalIntegral.integral_of_le hs1, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        integrand_nonneg_on_Ioo hν_mean hν1 hμ (hsub hu))]
  have hfun : ∀ u ∈ Ioo s 1, ENNReal.ofReal
      ((1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))) =
      ∑' m : ℕ, ENNReal.ofReal (μ⁻¹ * stationarySeriesCoeff ν η m * u ^ m) := fun u hu ↦ by
    have hu0 := hsub hu
    have hs_mul : Summable (fun m : ℕ ↦ μ⁻¹ * stationarySeriesCoeff ν η m * u ^ m) := by
      have : (fun m : ℕ ↦ μ⁻¹ * stationarySeriesCoeff ν η m * u ^ m) =
          fun m : ℕ ↦ μ⁻¹ * (stationarySeriesCoeff ν η m * u ^ m) := funext fun _ ↦ by ring
      rw [this]
      exact (summable_stationarySeriesCoeff_mul_pow η hν_mean hν1
        ⟨by linarith [hu0.1], hu0.2⟩).mul_left μ⁻¹
    rw [integrand_eq_tsum_stationarySeriesCoeff hν_mean hν1 hμ hu0,
      ENNReal.ofReal_tsum_of_nonneg (fun m ↦
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hμ.le) (stationarySeriesCoeff_nonneg ν η m))
          (pow_nonneg hu0.1.le m)) hs_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hfun,
    lintegral_tsum (fun m ↦ (by fun_prop : Measurable _).aemeasurable)]
  refine congrArg tsum (funext fun m ↦ ?_)
  have hint_m : IntegrableOn (fun u : ℝ ↦ μ⁻¹ * stationarySeriesCoeff ν η m * u ^ m) (Ioo s 1) :=
    ((continuous_const.mul (continuous_pow m)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_m
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hμ.le) (stationarySeriesCoeff_nonneg ν η m))
        (pow_nonneg (hsub hu).1.le m)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs1,
    intervalIntegral.integral_const_mul, integral_pow]
  refine congrArg ENNReal.ofReal ?_
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [one_pow]; field_simp

private def stationaryImmigrationWeights (ν η : PMF ℕ) (μ : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | m + 1 =>
    let Q := ∫ u in (0 : ℝ)..1, (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))
    ENNReal.ofReal (stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ * Q))

private lemma stationaryImmigrationWeights_hasSum (ν η : PMF ℕ) (μ : ℝ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hη0 : η 0 < 1)
    (hμ : 0 < μ)
    (hint : IntegrableOn (fun u ↦ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)))
      (Ioo 0 1)) :
    HasSum (stationaryImmigrationWeights ν η μ) 1 := by
  refine (CompleteLattice.summable :
    Summable (stationaryImmigrationWeights ν η μ)).hasSum_iff.mpr ?_
  rw [ennreal_tsum_eq_zero_add]
  have h0 : stationaryImmigrationWeights ν η μ 0 = 0 := rfl
  rw [h0, zero_add]
  set Q := ∫ u in (0 : ℝ)..1, (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))
  have hQ_pos : 0 < Q := stationaryIntegral_pos hν_mean hν1 hη0 hμ hint
  have hser := stationarySeries_lintegral_eq hν_mean hν1 hμ hint le_rfl zero_le_one
  have hser' : ENNReal.ofReal Q =
      ∑' m : ℕ, ENNReal.ofReal (stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ)) := by
    simpa [Q] using hser
  have hterm : (fun m : ℕ ↦ stationaryImmigrationWeights ν η μ (m + 1)) =
      fun m : ℕ ↦ ENNReal.ofReal (stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ)) *
        ENNReal.ofReal Q⁻¹ := funext fun m ↦ by
    change ENNReal.ofReal (stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ * Q)) = _
    rw [← ENNReal.ofReal_mul (div_nonneg (stationarySeriesCoeff_nonneg ν η m) (by positivity)),
      ← div_div, div_eq_mul_inv]
  rw [hterm, ENNReal.tsum_mul_right, ← hser', ← ENNReal.ofReal_mul hQ_pos.le,
    mul_inv_cancel₀ hQ_pos.ne', ENNReal.ofReal_one]

/-- The stationary discrete distribution $\pi$ on $\mathbb{N}$ attached to a critical
non-degenerate offspring law $\nu$, nontrivial immigration law $\eta$, and branching rate $\mu > 0$,
with $\pi(\{0\}) = 0$ and generating function $1 - \Delta(s) / Q$ on $[0, 1]$. -/
def stationaryImmigrationPMF (ν η : PMF ℕ) (μ : ℝ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hη0 : η 0 < 1)
    (hμ : 0 < μ)
    (hint : IntegrableOn (fun u ↦ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)))
      (Ioo 0 1)) :
    PMF ℕ :=
  ⟨stationaryImmigrationWeights ν η μ,
    stationaryImmigrationWeights_hasSum ν η μ hν_mean hν1 hη0 hμ hint⟩

@[simp]
theorem stationaryImmigrationPMF_zero (ν η : PMF ℕ) (μ : ℝ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hη0 : η 0 < 1)
    (hμ : 0 < μ)
    (hint : IntegrableOn (fun u ↦ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)))
      (Ioo 0 1)) :
    stationaryImmigrationPMF ν η μ hν_mean hν1 hη0 hμ hint 0 = 0 := by
  dsimp [stationaryImmigrationPMF, stationaryImmigrationWeights]; rfl

theorem pgf_stationaryImmigrationPMF (ν η : PMF ℕ) (μ : ℝ)
    (hν_mean : ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1) (hν1 : ν 1 < 1) (hη0 : η 0 < 1)
    (hμ : 0 < μ)
    (hint : IntegrableOn (fun u ↦ (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)))
      (Ioo 0 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pgf id (stationaryImmigrationPMF ν η μ hν_mean hν1 hη0 hμ hint).toMeasure s =
      1 - (∫ u in s..1, (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))) /
        (∫ u in (0 : ℝ)..1, (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))) := by
  set ρ := stationaryImmigrationPMF ν η μ hν_mean hν1 hη0 hμ hint
  set Q := ∫ u in (0 : ℝ)..1, (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))
  have hQ_pos : 0 < Q := stationaryIntegral_pos hν_mean hν1 hη0 hμ hint
  set w : ℕ → ℝ := fun m ↦ stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ * Q)
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := fun m ↦
    div_nonneg (stationarySeriesCoeff_nonneg ν η m) (by positivity)
  have hw_tsum_enn : ∑' m : ℕ, ENNReal.ofReal (w m) = 1 := by
    have h1 := (stationaryImmigrationWeights_hasSum ν η μ hν_mean hν1 hη0 hμ hint).tsum_eq
    rw [ennreal_tsum_eq_zero_add] at h1
    have h0w : stationaryImmigrationWeights ν η μ 0 = 0 := rfl
    rw [h0w, zero_add] at h1; exact h1
  have hw_summable : Summable w :=
    (ENNReal.summable_toReal (by rw [hw_tsum_enn]; exact ENNReal.one_ne_top)).congr
      fun m ↦ ENNReal.toReal_ofReal (hw_nonneg m)
  have hw_tsum : ∑' m : ℕ, w m = 1 := ENNReal.ofReal_eq_one.mp
    (by rw [ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_summable]; exact hw_tsum_enn)
  have hws_summable : Summable (fun m : ℕ ↦ w m * s ^ (m + 1)) :=
    Summable.of_norm_bounded hw_summable fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg m), abs_pow, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_right (hw_nonneg m) (pow_le_one₀ hs.1 hs.2)
  have hpgf_eq : pgf id ρ.toMeasure s = ∑' m : ℕ, w m * s ^ (m + 1) := by
    rw [TauCeti.Probability.pgf_eq_tsum ρ.toMeasure (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)]
    have hp : Summable (fun k : ℕ ↦ (ρ.toMeasure).real {k} * s ^ k) :=
      Summable.of_norm_bounded (pmf_toReal_summable ρ) fun k ↦ by
        rw [measureReal_def, PMF.toMeasure_apply_singleton ρ k (measurableSet_singleton k),
          Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow,
          abs_of_nonneg hs.1]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2)
    rw [hp.tsum_eq_zero_add]
    have h0 : (ρ.toMeasure).real {0} * s ^ 0 = 0 := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton ρ 0 (measurableSet_singleton 0),
        stationaryImmigrationPMF_zero, ENNReal.toReal_zero, zero_mul]
    rw [h0, zero_add]
    refine congrArg tsum (funext fun m ↦ ?_)
    rw [measureReal_def, PMF.toMeasure_apply_singleton ρ (m + 1) (measurableSet_singleton (m + 1))]
    change (ENNReal.ofReal (w m)).toReal * s ^ (m + 1) = w m * s ^ (m + 1)
    rw [ENNReal.toReal_ofReal (hw_nonneg m)]
  have hsub_tsum : 1 - pgf id ρ.toMeasure s = ∑' m : ℕ, w m * (1 - s ^ (m + 1)) := by
    calc 1 - pgf id ρ.toMeasure s
        = (∑' m : ℕ, w m) - ∑' m : ℕ, w m * s ^ (m + 1) := by rw [hw_tsum, hpgf_eq]
      _ = ∑' m : ℕ, (w m - w m * s ^ (m + 1)) := (hw_summable.tsum_sub hws_summable).symm
      _ = ∑' m : ℕ, w m * (1 - s ^ (m + 1)) := congrArg tsum (funext fun m ↦ by ring)
  have hint_sub_nonneg : 0 ≤ ∫ u in s..1,
      (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u)) := by
    rw [intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      integrand_nonneg_on_Ioo hν_mean hν1 hμ ⟨hs.1.trans_lt hu.1, hu.2⟩
  have h_enn : ENNReal.ofReal (1 - pgf id ρ.toMeasure s) =
      ENNReal.ofReal ((∫ u in s..1,
        (1 - pgf id η.toMeasure u) / (μ * (pgf id ν.toMeasure u - u))) / Q) := by
    rw [hsub_tsum, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (hw_nonneg m) (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2)))
      ((hw_summable.sub hws_summable).congr fun m ↦ by ring)]
    have hterm : (fun m : ℕ ↦ ENNReal.ofReal (w m * (1 - s ^ (m + 1)))) =
        fun m : ℕ ↦ ENNReal.ofReal
          ((stationarySeriesCoeff ν η m / ((m + 1 : ℝ) * μ)) * (1 - s ^ (m + 1))) *
          ENNReal.ofReal Q⁻¹ := funext fun m ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg
        (div_nonneg (stationarySeriesCoeff_nonneg ν η m) (by positivity))
        (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2)))]
      refine congrArg ENNReal.ofReal ?_; dsimp only [w]; field_simp
    rw [hterm, ENNReal.tsum_mul_right,
      ← stationarySeries_lintegral_eq hν_mean hν1 hμ hint hs.1 hs.2,
      div_eq_mul_inv, ENNReal.ofReal_mul hint_sub_nonneg]
  have h_real := congrArg ENNReal.toReal h_enn
  have h1_nonneg : 0 ≤ 1 - pgf id ρ.toMeasure s := by
    rw [hsub_tsum]
    exact tsum_nonneg fun m ↦ mul_nonneg (hw_nonneg m) (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2))
  rw [ENNReal.toReal_ofReal h1_nonneg,
    ENNReal.toReal_ofReal (div_nonneg hint_sub_nonneg hQ_pos.le)] at h_real
  linarith

/-! ### 2. Continuous-Time Weak, CDF, and PMF Convergence Bridges -/

/-- Continuous-time (`atTop : Filter ℝ`) Laplace-transform continuity theorem for probability
measures supported on $[0, \infty)$. -/
theorem tendsto_probabilityMeasure_of_tendsto_laplace_atTop
    {ρ : ℝ → Measure ℝ} {μ : Measure ℝ}
    (hprob_t : ∀ t, IsProbabilityMeasure (ρ t)) (hprob : IsProbabilityMeasure μ)
    (hsupp_t : ∀ t, ρ t (Iio 0) = 0) (hsupp : μ (Iio 0) = 0)
    (hlap : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun t : ℝ ↦ ∫ x, Real.exp (-(s * x)) ∂(ρ t)) atTop
        (𝓝 (∫ x, Real.exp (-(s * x)) ∂μ))) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun t : ℝ ↦ ⟨ρ t, hprob_t t⟩) atTop
      (𝓝 ⟨μ, hprob⟩) :=
  tendsto_iff_seq_tendsto.mpr fun u hu ↦
    tendsto_probabilityMeasure_of_tendsto_laplace (fun n ↦ hprob_t (u n)) hprob
      (fun n ↦ hsupp_t (u n)) hsupp fun s hs ↦ (hlap s hs).comp hu

/-- Continuous-time (`atTop : Filter ℝ`) cumulative distribution convergence at every continuity
point of the limit `cdf` from Laplace-transform convergence on $[0, \infty)$. -/
theorem tendsto_cdf_of_tendsto_laplace_atTop
    {ρ : ℝ → Measure ℝ} {μ : Measure ℝ}
    (hprob_t : ∀ᶠ t in atTop, IsProbabilityMeasure (ρ t)) (hprob : IsProbabilityMeasure μ)
    (hsupp_t : ∀ᶠ t in atTop, ρ t (Iio 0) = 0) (hsupp : μ (Iio 0) = 0)
    (hlap : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun t : ℝ ↦ ∫ x, Real.exp (-(s * x)) ∂(ρ t)) atTop
        (𝓝 (∫ x, Real.exp (-(s * x)) ∂μ)))
    {x : ℝ} (hx : ContinuousAt (cdf μ) x) :
    Tendsto (fun t : ℝ ↦ cdf (ρ t) x) atTop (𝓝 (cdf μ x)) := by
  classical
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hprob_t.and hsupp_t)
  let ρ' : ℝ → Measure ℝ := fun t ↦ if T₀ ≤ t then ρ t else μ
  have hprob' : ∀ t, IsProbabilityMeasure (ρ' t) := fun t ↦
    if ht : T₀ ≤ t then (by simp only [ρ', ite_eq_left ht]; exact (hT₀ t ht).1)
    else (by simp only [ρ', ite_eq_right ht]; exact hprob)
  have hsupp' : ∀ t, ρ' t (Iio 0) = 0 := fun t ↦
    if ht : T₀ ≤ t then (by simp only [ρ', ite_eq_left ht]; exact (hT₀ t ht).2)
    else (by simp only [ρ', ite_eq_right ht]; exact hsupp)
  have hev : ρ' =ᶠ[atTop] ρ :=
    (eventually_ge_atTop T₀).mono fun t ht ↦ by simp [ρ', ite_eq_left ht]
  have hweak := tendsto_probabilityMeasure_of_tendsto_laplace_atTop hprob' hprob hsupp' hsupp
    fun s hs ↦ (hlap s hs).congr' (hev.symm.mono fun t ht ↦ by rw [ht])
  exact (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hx).congr'
    (hev.mono fun t ht ↦ by simp [ht])

private lemma cond_pos_pgf_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ) (hY : Measurable Y)
    (hpos : P {ω | 0 < Y ω} ≠ 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    1 - (1 - pgf Y P r) / (1 - pgf Y P 0) = pgf Y (P[| {ω | 0 < Y ω}]) r := by
  set A : Set Ω := {ω | 0 < Y ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hY
  have hA_top : P A ≠ ⊤ := measure_ne_top P A
  have hA_real_pos : 0 < P.real A := ENNReal.toReal_pos hpos hA_top
  have hpgf0 : pgf Y P 0 = 1 - P.real A := by
    rw [TauCeti.Probability.pgf_def]
    have hind : (fun ω : Ω ↦ (0 : ℝ) ^ Y ω) = Aᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ A
      · simp [Set.indicator_of_notMem (notMem_compl_iff.mpr hω), zero_pow (Nat.ne_of_gt hω)]
      · simp [Set.indicator_of_mem (mem_compl hω), Nat.eq_zero_of_not_pos hω]
    rw [hind, integral_indicator hA.compl, setIntegral_const, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub hA]
  have hint_r : Integrable (fun ω : Ω ↦ r ^ Y ω) P :=
    TauCeti.Probability.integrable_pow_of_abs_le_one hY.aemeasurable
      (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)
  have h1_sub : 1 - pgf Y P r = P.real A - ∫ ω in A, r ^ Y ω ∂P := by
    have hsplit := integral_add_compl hA ((integrable_const (1 : ℝ)).sub hint_r)
    have hcompl : (∫ ω in Aᶜ, (1 - r ^ Y ω) ∂P) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
        have h0 : Y ω = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hω hp
        simp [h0]
    have hsub_int : (∫ ω : Ω, (1 - r ^ Y ω) ∂P) = 1 - pgf Y P r := by
      rw [integral_sub (integrable_const 1) hint_r, integral_const, probReal_univ,
        smul_eq_mul, mul_one, TauCeti.Probability.pgf_def]
    have hsub_A : (∫ ω in A, (1 - r ^ Y ω) ∂P) = P.real A - ∫ ω in A, r ^ Y ω ∂P := by
      rw [integral_sub integrableOn_const hint_r.integrableOn,
        setIntegral_const, smul_eq_mul, mul_one]
    dsimp only [Pi.sub_apply] at hsplit; linarith
  have hcond_eq : pgf Y (P[| A]) r = (P.real A)⁻¹ * ∫ ω in A, r ^ Y ω ∂P := by
    rw [TauCeti.Probability.pgf_def, cond, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, measureReal_def]
  rw [hpgf0, show 1 - (1 - P.real A) = P.real A by ring, h1_sub, hcond_eq]; field_simp; ring

private lemma condNormalizedLaw_laplace_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ) (hY : Measurable Y) {a : ℝ} (ha : 0 < a)
    (Φ : ℝ → ℝ) (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, Φ s = pgf Y P s)
    (hpos : P {ω | 0 < Y ω} ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    ∫ x, Real.exp (-(u * x)) ∂((P[| {ω | 0 < Y ω}]).map (fun ω ↦ (Y ω : ℝ) / a)) =
      1 - (1 - Φ (Real.exp (-u / a))) / (1 - Φ 0) := by
  have hexp_mem : Real.exp (-u / a) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ha.le)⟩
  have hm : Measurable (fun ω : Ω ↦ (Y ω : ℝ) / a) := (measurable_from_top.comp hY).div_const a
  rw [hΦ _ hexp_mem, hΦ 0 ⟨le_rfl, zero_le_one⟩, cond_pos_pgf_eq P Y hY hpos hexp_mem,
    TauCeti.Probability.pgf_def, integral_map hm.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma condNormalizedLaw_Iio_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℕ) (hY : Measurable Y) {a : ℝ} (ha : 0 ≤ a) :
    ((P[| {ω | 0 < Y ω}]).map (fun ω ↦ (Y ω : ℝ) / a)) (Iio 0) = 0 := by
  have hm : Measurable (fun ω : Ω ↦ (Y ω : ℝ) / a) := (measurable_from_top.comp hY).div_const a
  rw [Measure.map_apply hm measurableSet_Iio]
  have hpre : (fun ω : Ω ↦ (Y ω : ℝ) / a) ⁻¹' Iio 0 = ∅ :=
    eq_empty_of_forall_notMem fun ω hω ↦ not_lt.mpr (div_nonneg (Nat.cast_nonneg _) ha) hω
  rw [hpre, measure_empty]

/-- Continuous-time (`atTop : Filter ℝ`) bridge from conditional Laplace-transform convergence
$1 - (1 - \Phi(t, e^{-\lambda / a(t)})) / (1 - \Phi(t, 0)) \to \int e^{-\lambda x}\,\mathrm{d}\mu$
to weak convergence in `ProbabilityMeasure ℝ` and pointwise `cdf` convergence at continuity
points of `cdf μ`. -/
theorem tendsto_condNormalizedLaw_and_cdf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℕ) (hY : ∀ t, Measurable (Y t))
    (a : ℝ → ℝ) (ha : ∀ t, 0 < a t)
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, Φ t s = pgf (Y t) P s)
    (hpos : ∀ t, P {ω | 0 < Y t ω} ≠ 0)
    (μ : Measure ℝ) (hprob : IsProbabilityMeasure μ) (hsupp : μ (Iio 0) = 0)
    (hlap : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun t : ℝ ↦ 1 - (1 - Φ t (Real.exp (-u / a t))) / (1 - Φ t 0))
        atTop (𝓝 (∫ x, Real.exp (-(u * x)) ∂μ))) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun t : ℝ ↦
        ⟨(P[| {ω | 0 < Y t ω}]).map (fun ω ↦ (Y t ω : ℝ) / a t),
          (Measure.isProbabilityMeasure_map_iff (f := fun ω ↦ (Y t ω : ℝ) / a t)
            ((measurable_from_top.comp (hY t)).div_const (a t)).aemeasurable).mpr
            (cond_isProbabilityMeasure (hpos t))⟩)
      atTop (𝓝 ⟨μ, hprob⟩) ∧
    ∀ x : ℝ, ContinuousAt (cdf μ) x →
      Tendsto (fun t : ℝ ↦ cdf ((P[| {ω | 0 < Y t ω}]).map (fun ω ↦ (Y t ω : ℝ) / a t)) x)
        atTop (𝓝 (cdf μ x)) := by
  have hweak := tendsto_probabilityMeasure_of_tendsto_laplace_atTop
    (fun t ↦ (Measure.isProbabilityMeasure_map_iff (f := fun ω ↦ (Y t ω : ℝ) / a t)
      ((measurable_from_top.comp (hY t)).div_const (a t)).aemeasurable).mpr
      (cond_isProbabilityMeasure (hpos t)))
    hprob (fun t ↦ condNormalizedLaw_Iio_zero P (Y t) (hY t) (ha t).le) hsupp
    fun u hu ↦ (hlap u hu).congr fun t ↦
      (condNormalizedLaw_laplace_eq P (Y t) (hY t) (ha t) (Φ t) (hΦ t) (hpos t) hu).symm
  exact ⟨hweak, fun x hx ↦ ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hx⟩

/-- Eventual continuous-time (`atTop : Filter ℝ`) bridge from conditional Laplace-transform
convergence to pointwise `cdf` convergence at continuity points of `cdf μ`, requiring positivity of
$a(t)$ and $\{Y(t) > 0\}$ only eventually as $t \to \infty$. -/
theorem tendsto_condNormalizedLaw_cdf_eventually
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℕ) (hY : ∀ t, Measurable (Y t))
    (a : ℝ → ℝ) (ha : ∀ᶠ t in atTop, 0 < a t)
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, Φ t s = pgf (Y t) P s)
    (hpos : ∀ᶠ t in atTop, P {ω | 0 < Y t ω} ≠ 0)
    (μ : Measure ℝ) (hprob : IsProbabilityMeasure μ) (hsupp : μ (Iio 0) = 0)
    (hlap : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun t : ℝ ↦ 1 - (1 - Φ t (Real.exp (-u / a t))) / (1 - Φ t 0))
        atTop (𝓝 (∫ x, Real.exp (-(u * x)) ∂μ)))
    {x : ℝ} (hx : ContinuousAt (cdf μ) x) :
    Tendsto (fun t : ℝ ↦ cdf ((P[| {ω | 0 < Y t ω}]).map (fun ω ↦ (Y t ω : ℝ) / a t)) x)
      atTop (𝓝 (cdf μ x)) :=
  tendsto_cdf_of_tendsto_laplace_atTop
    (hpos.mono fun t ht ↦ (Measure.isProbabilityMeasure_map_iff (f := fun ω ↦ (Y t ω : ℝ) / a t)
      ((measurable_from_top.comp (hY t)).div_const (a t)).aemeasurable).mpr
      (cond_isProbabilityMeasure ht))
    hprob (ha.mono fun t ht ↦ condNormalizedLaw_Iio_zero P (Y t) (hY t) ht.le) hsupp
    (fun u hu ↦ (hlap u hu).congr' (by
      filter_upwards [ha, hΦ, hpos] with t hta htΦ htpos
      exact (condNormalizedLaw_laplace_eq P (Y t) (hY t) hta (Φ t) htΦ htpos hu).symm))
    hx

private lemma tendsto_measureReal_singleton_of_tendsto_pgf
    {ν : ℝ → Measure ℕ} {μ : Measure ℕ}
    (hν_univ : ∀ᶠ t in atTop, ν t univ ≤ 1) (hμ_univ : μ univ ≤ 1)
    (hpgf : ∀ s ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ pgf id (ν t) s) atTop (𝓝 (pgf id μ s))) :
    ∀ k : ℕ, Tendsto (fun t : ℝ ↦ (ν t).real {k}) atTop (𝓝 (μ.real {k})) := by
  have htsum_real : ∀ (ρ : Measure ℕ) (hρ : ρ univ ≤ 1),
      Summable (fun m : ℕ ↦ ρ.real {m}) ∧ ∑' m : ℕ, ρ.real {m} = ρ.real univ := by
    intro ρ hρ
    have hdisj : (∑' m : ℕ, ρ {m}) = ρ univ := by
      have : (⋃ m : ℕ, ({m} : Set ℕ)) = univ := by ext m; simp
      rw [← this]
      exact (measure_iUnion (fun m n hmn ↦ disjoint_singleton.mpr hmn)
        fun m ↦ measurableSet_singleton m).symm
    have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ ENNReal.one_lt_top⟩
    have hsumm : Summable (fun m : ℕ ↦ ρ.real {m}) :=
      ENNReal.summable_toReal (by rw [hdisj]; exact (lt_of_le_of_lt hρ ENNReal.one_lt_top).ne)
    have hts := ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top ρ {m})
    rw [hdisj] at hts; exact ⟨hsumm, hts.symm⟩
  have hsub_rem : ∀ (ρ : Measure ℕ) [IsFiniteMeasure ρ] (hρ : ρ univ ≤ 1) (k : ℕ)
      {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1),
      0 ≤ s⁻¹ ^ k * (pgf id ρ s - ∑ j ∈ Finset.range k, ρ.real {j} * s ^ j) - ρ.real {k} ∧
      s⁻¹ ^ k * (pgf id ρ s - ∑ j ∈ Finset.range k, ρ.real {j} * s ^ j) - ρ.real {k} ≤ s := by
    intro ρ _ hρ k s hs0 hs1
    have hp : Summable (fun m : ℕ ↦ ρ.real {m} * s ^ m) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one hs0.le hs1) fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow,
          abs_of_nonneg hs0.le]
        exact mul_le_of_le_one_left (pow_nonneg hs0.le m)
          ((measureReal_mono (subset_univ _)).trans
            (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ)))
    have hsplit := hp.sum_add_tsum_nat_add (k + 1)
    rw [Finset.sum_range_succ,
      ← TauCeti.Probability.pgf_eq_tsum ρ (abs_le.mpr ⟨by linarith, hs1.le⟩)] at hsplit
    have htail_eq : (∑' i : ℕ, ρ.real {i + (k + 1)} * s ^ (i + (k + 1))) =
        s ^ k * ∑' m : ℕ, ρ.real {k + 1 + m} * s ^ (m + 1) := by
      rw [← tsum_mul_left]
      exact congrArg tsum (funext fun m ↦ by
        rw [Nat.add_comm m (k + 1), show k + 1 + m = k + (m + 1) by omega, pow_add]; ring)
    rw [htail_eq] at hsplit
    have hdiff_eq :
        s⁻¹ ^ k * (pgf id ρ s - ∑ j ∈ Finset.range k, ρ.real {j} * s ^ j) - ρ.real {k} =
        ∑' m : ℕ, ρ.real {k + 1 + m} * s ^ (m + 1) := by
      have h1 : pgf id ρ s - ∑ j ∈ Finset.range k, ρ.real {j} * s ^ j =
          s ^ k * (ρ.real {k} + ∑' m : ℕ, ρ.real {k + 1 + m} * s ^ (m + 1)) := by linarith
      rw [h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0.ne', one_pow, one_mul,
        add_sub_cancel_left]
    rw [hdiff_eq]
    obtain ⟨hp_real, hp_tsum⟩ := htsum_real ρ hρ
    refine ⟨tsum_nonneg fun m ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs0.le _), ?_⟩
    have hp_tail : Summable (fun m : ℕ ↦ ρ.real {k + 1 + m}) := by
      simpa [Nat.add_comm _ (k + 1)] using (summable_nat_add_iff (k + 1)).mpr hp_real
    have hsum1 : Summable (fun m : ℕ ↦ ρ.real {k + 1 + m} * s ^ (m + 1)) :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs0.le _))
        (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hs0.le hs1.le)) hp_tail
    have hsum2 : Summable (fun m : ℕ ↦ ρ.real {k + 1 + m} * s) := hp_tail.mul_right s
    have htsum_tail : (∑' m : ℕ, ρ.real {k + 1 + m}) ≤ ∑' m : ℕ, ρ.real {m} := by
      have hsp := hp_real.sum_add_tsum_nat_add (k + 1)
      simp_rw [Nat.add_comm _ (k + 1)] at hsp
      have hsn : 0 ≤ ∑ j ∈ Finset.range (k + 1), ρ.real {j} :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      linarith
    calc (∑' m : ℕ, ρ.real {k + 1 + m} * s ^ (m + 1))
        ≤ ∑' m : ℕ, ρ.real {k + 1 + m} * s :=
          hsum1.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
            (pow_le_of_le_one hs0.le hs1.le (Nat.succ_ne_zero m)) measureReal_nonneg) hsum2
      _ = (∑' m : ℕ, ρ.real {k + 1 + m}) * s := tsum_mul_right
      _ ≤ (∑' m : ℕ, ρ.real {m}) * s := mul_le_mul_of_nonneg_right htsum_tail hs0.le
      _ = ρ.real univ * s := by rw [hp_tsum]
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right
          (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ)) hs0.le
      _ = s := one_mul s
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [Metric.tendsto_atTop]; intro ε hε
    set s : ℝ := min (1 / 2) (ε / 4)
    have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set M : Measure ℕ → ℝ := fun ρ ↦
      s⁻¹ ^ k * (pgf id ρ s - ∑ j ∈ Finset.range k, ρ.real {j} * s ^ j)
    have hsum_fin : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range k, (ν t).real {j} * s ^ j)
        atTop (𝓝 (∑ j ∈ Finset.range k, μ.real {j} * s ^ j)) := by
      suffices ∀ s₀ : Finset ℕ, (∀ j ∈ s₀, j < k) →
          Tendsto (fun t : ℝ ↦ ∑ j ∈ s₀, (ν t).real {j} * s ^ j)
            atTop (𝓝 (∑ j ∈ s₀, μ.real {j} * s ^ j)) from
        this (Finset.range k) fun j hj ↦ Finset.mem_range.mp hj
      intro s₀
      induction s₀ using Finset.induction_on with
      | empty => intro _; simp
      | insert a s₀ ha ihs =>
        intro hlt; simp only [Finset.sum_insert ha]
        exact ((ih a (hlt a (Finset.mem_insert_self a s₀))).mul_const _).add
          (ihs fun j hj ↦ hlt j (Finset.mem_insert_of_mem hj))
    have hM_tendsto : Tendsto (fun t : ℝ ↦ M (ν t)) atTop (𝓝 (M μ)) :=
      tendsto_const_nhds.mul ((hpgf s ⟨hs0, hs1⟩).sub hsum_fin)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hν_univ
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hM_tendsto (ε / 2) (half_pos hε)
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : T₂ ≤ t := le_trans (le_max_right _ _) ht
    have _ : IsFiniteMeasure (ν t) := ⟨lt_of_le_of_lt (hT₁ t ht1) ENNReal.one_lt_top⟩
    have _ : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ_univ ENNReal.one_lt_top⟩
    have hrem_ν := hsub_rem (ν t) (hT₁ t ht1) k hs0 hs1
    have hrem_μ := hsub_rem μ hμ_univ k hs0 hs1
    have hM_dist : |M (ν t) - M μ| < ε / 2 := by simpa [Real.dist_eq] using hT₂ t ht2
    have hrem_diff : |(M (ν t) - (ν t).real {k}) - (M μ - μ.real {k})| ≤ s := by
      rw [abs_le]; constructor <;> linarith [hrem_ν.1, hrem_ν.2, hrem_μ.1, hrem_μ.2]
    rw [Real.dist_eq]
    calc |(ν t).real {k} - μ.real {k}|
        = |(M (ν t) - M μ) - ((M (ν t) - (ν t).real {k}) - (M μ - μ.real {k}))| := by
          congr 1; ring
      _ ≤ |M (ν t) - M μ| + |(M (ν t) - (ν t).real {k}) - (M μ - μ.real {k})| := abs_sub _ _
      _ < ε / 2 + s := add_lt_add_of_lt_of_le hM_dist hrem_diff
      _ ≤ ε / 2 + ε / 4 := by gcongr; exact min_le_right _ _
      _ < ε := by linarith

/-- Continuous-time (`atTop : Filter ℝ`) bridge from conditional probability-generating-function
convergence $1 - (1 - \Phi(t, s)) / (1 - \Phi(t, 0)) \to c \, \varphi_\rho(s)$ on $[0, 1)$ to
pointwise convergence of conditional singleton probabilities
$\mathbb{P}\{Y(t) = k \mid Y(t) > 0\} \to c \, \rho(\{k\})$ for every $k \in \mathbb{N}$ and
$c \in [0, 1]$. -/
theorem tendsto_condPMF_of_pgf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℕ) (hY : ∀ t, Measurable (Y t))
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ t, ∀ s ∈ Ico (0 : ℝ) 1, Φ t s = pgf (Y t) P s)
    (hpos : ∀ᶠ t in atTop, P {ω | 0 < Y t ω} ≠ 0)
    (ρ : PMF ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hpgf : ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ 1 - (1 - Φ t s) / (1 - Φ t 0))
        atTop (𝓝 (c * pgf id ρ.toMeasure s))) :
    ∀ k : ℕ,
      Tendsto (fun t : ℝ ↦ (P[| {ω | 0 < Y t ω}]).real {ω | Y t ω = k})
        atTop (𝓝 (c * (ρ k).toReal)) := by
  set ν : ℝ → Measure ℕ := fun t ↦ (P[| {ω | 0 < Y t ω}]).map (Y t)
  set μ : Measure ℕ := ENNReal.ofReal c • ρ.toMeasure
  have hν_univ : ∀ᶠ t in atTop, ν t univ ≤ 1 := by
    filter_upwards [hpos] with t ht
    have _ := cond_isProbabilityMeasure ht
    have hmap_prob : IsProbabilityMeasure ((P[| {ω | 0 < Y t ω}]).map (Y t)) :=
      (Measure.isProbabilityMeasure_map_iff (hY t).aemeasurable).mpr inferInstance
    simp [ν]
  have hμ_univ : μ univ ≤ 1 := by simp [μ, measure_univ, ENNReal.ofReal_le_one.mpr hc1]
  have hpgf_ν : ∀ s ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ pgf id (ν t) s) atTop (𝓝 (pgf id μ s)) := fun s hs ↦ by
    have hμ_pgf : pgf id μ s = c * pgf id ρ.toMeasure s := by
      have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ_univ ENNReal.one_lt_top⟩
      dsimp only [μ]
      rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, integral_smul_measure,
        smul_eq_mul, ENNReal.toReal_ofReal hc0]
    rw [hμ_pgf]
    refine (hpgf s ⟨hs.1.le, hs.2⟩).congr' ?_
    filter_upwards [hpos] with t ht
    have _ := cond_isProbabilityMeasure ht
    dsimp only [ν]
    rw [TauCeti.Probability.pgf_map (hY t).aemeasurable, hΦ t s ⟨hs.1.le, hs.2⟩,
      hΦ t 0 ⟨le_rfl, zero_lt_one⟩, cond_pos_pgf_eq P (Y t) (hY t) ht ⟨hs.1.le, hs.2.le⟩]
  have hsing := tendsto_measureReal_singleton_of_tendsto_pgf hν_univ hμ_univ hpgf_ν
  intro k
  have hμ_sing : μ.real {k} = c * (ρ k).toReal := by
    simp [μ, measureReal_def, PMF.toMeasure_apply_singleton, ENNReal.toReal_ofReal hc0]
  have hν_sing : ∀ t : ℝ, (ν t).real {k} =
      (P[| {ω | 0 < Y t ω}]).real {ω | Y t ω = k} := fun t ↦ by
    dsimp only [ν]; rw [map_measureReal_apply (hY t) (measurableSet_singleton k)]; rfl
  simpa [hμ_sing, hν_sing] using hsing k

end

end

end ProbabilityTheory
