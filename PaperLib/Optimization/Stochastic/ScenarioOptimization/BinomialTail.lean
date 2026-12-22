module

public import PaperLib.Optimization.Stochastic.ScenarioApproach.TailCalibration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Binomial Scenario Tails, Hypergeometric Counting, and Boolean Interval Partitions

Reusable combinatorial and analytic foundations for convex scenario optimization, factoring the
lower binomial tail `PaperLib.ChanceConstrained.scenarioBinomialTail`, explicit Chernoff-type
sample-complexity upper bounds `PaperLib.ChanceConstrained.scenarioSampleBound`, and hypergeometric
scenario tails `PaperLib.ChanceConstrained.hypergeomScenarioTail` onto
`PaperLib.Optimization.scenarioBinomialTail` (and its extensions in
`PaperLib.Optimization.Stochastic.ScenarioApproach.TailCalibration`), together with exact and
order-bounded Boolean-cube interval-partition counting on `Finset (Fin M)`.

## Main definitions

- `PaperLib.ChanceConstrained.scenarioBinomialTail`
- `PaperLib.ChanceConstrained.scenarioSampleBound`
- `PaperLib.ChanceConstrained.hypergeomScenarioTail`

## Main results

- `PaperLib.ChanceConstrained.scenarioBinomialTail_succ_left`
- `PaperLib.ChanceConstrained.antitoneOn_scenarioBinomialTail`
- `PaperLib.ChanceConstrained.antitone_scenarioBinomialTail_left`
- `PaperLib.ChanceConstrained.scenarioBinomialTail_lt_of_scenarioSampleBound_le`
- `PaperLib.ChanceConstrained.scenarioBinomialTail_le_of_scenarioSampleBound_le`
- `PaperLib.ChanceConstrained.hypergeomScenarioTail_eq_sum_Icc`
- `PaperLib.ChanceConstrained.card_powersetCard_compl_topSet_eq`
- `PaperLib.ChanceConstrained.card_powersetCard_compl_topSet_ge_le`
- `PaperLib.ChanceConstrained.tendsto_hypergeomScenarioTail_div_choose`

## References

- M. C. Campi and S. Garatti, *The Exact Feasibility of Randomized Solutions of Uncertain Convex
  Programs*, SIAM J. Optim. 19(3), 1211–1230 (2008), DOI: 10.1137/07069821x.
- M. C. Campi and S. Garatti, *A Sampling-and-Discarding Approach to Chance-Constrained
  Optimization: Feasibility and Optimality*, J. Optim. Theory Appl. 148, 257–280 (2010),
  DOI: 10.1007/s10957-010-9754-6.
* Francesco Micheli, John Lygeros, *Scenario-based Stochastic MPC for systems with uncertain
  dynamics*, arXiv:2207.12517 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Finset Topology

namespace PaperLib.ChanceConstrained

/-! ### Scenario binomial tail and monotonicity -/

/-- The lower binomial tail `∑ i ∈ range d, N.choose i * ε ^ i * (1 - ε) ^ (N - i)` bounding the
out-of-sample violation probability tail of a `d`-dimensional convex scenario program with `N`
independent scenarios at violation level `ε`. -/
@[expose] noncomputable def scenarioBinomialTail (N d : ℕ) (ε : ℝ) : ℝ :=
  PaperLib.Optimization.scenarioBinomialTail N d ε

theorem scenarioBinomialTail_def (N d : ℕ) (ε : ℝ) :
    scenarioBinomialTail N d ε =
      ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) :=
  PaperLib.Optimization.scenarioBinomialTail_def N d ε

@[simp, grind =]
theorem scenarioBinomialTail_zero_right (N : ℕ) (ε : ℝ) :
    scenarioBinomialTail N 0 ε = 0 :=
  PaperLib.Optimization.scenarioBinomialTail_zero_right N ε

/-- One-step recurrence of `scenarioBinomialTail` in the support-dimension parameter `d`. -/
theorem scenarioBinomialTail_succ_right (N d : ℕ) (ε : ℝ) :
    scenarioBinomialTail N (d + 1) ε =
      scenarioBinomialTail N d ε + (N.choose d : ℝ) * ε ^ d * (1 - ε) ^ (N - d) :=
  PaperLib.Optimization.scenarioBinomialTail_succ_right N d ε

/-- One-step downward recurrence of `scenarioBinomialTail` in the sample-size parameter `N`
whenever `1 ≤ d`. -/
theorem scenarioBinomialTail_succ_left {N d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    scenarioBinomialTail (N + 1) d ε =
      scenarioBinomialTail N d ε - (N.choose (d - 1) : ℝ) * ε ^ d * (1 - ε) ^ (N + 1 - d) := by
  rcases le_or_gt (d - 1) N with hN | hN
  · exact PaperLib.Optimization.scenarioBinomialTail_succ_left hd hN ε
  · have hNd : N < d := by omega
    have hN1d : N + 1 < d := by omega
    rw [scenarioBinomialTail, PaperLib.Optimization.scenarioBinomialTail_eq_one_of_lt hN1d,
      scenarioBinomialTail, PaperLib.Optimization.scenarioBinomialTail_eq_one_of_lt hNd,
      Nat.choose_eq_zero_of_lt hN]
    simp

/-- At violation level `ε = 0`, `scenarioBinomialTail N d 0 = 1` whenever `1 ≤ d`. -/
theorem scenarioBinomialTail_zero_eps {N d : ℕ} (hd : 1 ≤ d) :
    scenarioBinomialTail N d 0 = 1 :=
  PaperLib.Optimization.scenarioBinomialTail_zero_eps hd

/-- At violation level `ε = 1`, `scenarioBinomialTail N d 1 = 0` whenever `d ≤ N`. -/
theorem scenarioBinomialTail_one_eps {N d : ℕ} (hdN : d ≤ N) :
    scenarioBinomialTail N d 1 = 0 :=
  PaperLib.Optimization.scenarioBinomialTail_one_eps_of_le hdN

/-- When `N < d`, every binomial coefficient above `N` vanishes and `scenarioBinomialTail` equals
`1` for all `ε : ℝ`. -/
theorem scenarioBinomialTail_eq_one_of_lt {N d : ℕ} (hNd : N < d) (ε : ℝ) :
    scenarioBinomialTail N d ε = 1 :=
  PaperLib.Optimization.scenarioBinomialTail_eq_one_of_lt hNd ε

/-- For `ε ∈ [0, 1]`, `scenarioBinomialTail N d ε` is nonnegative. -/
theorem scenarioBinomialTail_nonneg {N d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ scenarioBinomialTail N d ε :=
  PaperLib.Optimization.scenarioBinomialTail_nonneg N d ⟨h0, h1⟩

/-- For `ε ∈ [0, 1]`, `scenarioBinomialTail N d ε ≤ 1`. -/
theorem scenarioBinomialTail_le_one {N d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ 1 :=
  PaperLib.Optimization.scenarioBinomialTail_le_one N d ⟨h0, h1⟩

/-- Monotonicity of `scenarioBinomialTail` in the support-dimension bound `d` for `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_mono_dimension {N d₁ d₂ : ℕ} {ε : ℝ}
    (hd : d₁ ≤ d₂) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    scenarioBinomialTail N d₁ ε ≤ scenarioBinomialTail N d₂ ε :=
  PaperLib.Optimization.scenarioBinomialTail_mono_right N hd ⟨h0, h1⟩

/-- Continuity of the polynomial `ε ↦ scenarioBinomialTail N d ε` on `ℝ`. -/
theorem continuous_scenarioBinomialTail (N d : ℕ) : Continuous (scenarioBinomialTail N d) :=
  PaperLib.Optimization.continuous_scenarioBinomialTail N d

/-- For all `N, d : ℕ`, `scenarioBinomialTail N d` is antitone on `[0, 1]`. -/
theorem antitoneOn_scenarioBinomialTail (N d : ℕ) :
    AntitoneOn (scenarioBinomialTail N d) (Icc 0 1) :=
  PaperLib.Optimization.antitoneOn_scenarioBinomialTail N d

/-- For `ε ∈ [0, 1]`, `N ↦ scenarioBinomialTail N d ε` is antitone on `ℕ`. -/
theorem antitone_scenarioBinomialTail_left {d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Antitone (fun N ↦ scenarioBinomialTail N d ε) :=
  fun _ _ hN ↦ PaperLib.Optimization.scenarioBinomialTail_anti_left hN d ⟨h0, h1⟩

/-! ### Explicit Chernoff-type sample-complexity bound -/

/-- Explicit upper bound `(2 / ε) * (d + log (1 / β))` on the number of scenarios required for
`scenarioBinomialTail N d ε ≤ β`. -/
@[expose] noncomputable def scenarioSampleBound (d : ℕ) (ε β : ℝ) : ℝ :=
  PaperLib.Optimization.scenarioSampleBound d ε β

theorem scenarioSampleBound_def (d : ℕ) (ε β : ℝ) :
    scenarioSampleBound d ε β = (2 / ε) * ((d : ℝ) + Real.log (1 / β)) :=
  PaperLib.Optimization.scenarioSampleBound_def d ε β

@[simp, grind =]
theorem scenarioSampleBound_one_right (d : ℕ) (ε : ℝ) :
    scenarioSampleBound d ε 1 = (2 / ε) * (d : ℝ) :=
  PaperLib.Optimization.scenarioSampleBound_one_right d ε

/-- Algebraic Chernoff-type upper bound `scenarioBinomialTail N d ε ≤ 2 ^ (d - 1) * (1 - ε / 2) ^ N`
for `1 ≤ d ≤ N` and `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow
    {N d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdN : d ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ (2 : ℝ) ^ (d - 1) * (1 - ε / 2) ^ N :=
  PaperLib.Optimization.scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow hd hdN hε0 hε1

/-- Exponential Chernoff-type upper bound on `scenarioBinomialTail N d ε` for `1 ≤ d ≤ N` and
`ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_le_exp
    {N d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdN : d ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2) :=
  PaperLib.Optimization.scenarioBinomialTail_le_exp hd hdN hε0 hε1

/-- Strict sample-complexity bound `scenarioBinomialTail N d ε < β` when `1 ≤ d`,
`ε, β ∈ (0, 1]`, and `scenarioSampleBound d ε β ≤ N`. -/
theorem scenarioBinomialTail_lt_of_scenarioSampleBound_le
    {N d : ℕ} {ε β : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    scenarioBinomialTail N d ε < β :=
  PaperLib.Optimization.scenarioBinomialTail_lt_of_scenarioSampleBound_le hd hε0 hε1 hβ0 hβ1 hN

/-- Explicit sample-complexity guarantee `scenarioBinomialTail N d ε ≤ β` whenever `ε, β ∈ (0, 1]`
and `scenarioSampleBound d ε β ≤ N`. -/
theorem scenarioBinomialTail_le_of_scenarioSampleBound_le
    {N d : ℕ} {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    scenarioBinomialTail N d ε ≤ β :=
  PaperLib.Optimization.scenarioBinomialTail_le_of_scenarioSampleBound_le hε0 hε1 hβ0 hβ1 hN

/-! ### Hypergeometric scenario tail and hockey-stick / Chu--Vandermonde identity -/

/-- The hypergeometric scenario tail
`∑ i ∈ range d, (k - 1 + i).choose i * (M - k - i).choose (N - i)` governing the finite-pool
violation count on `M` scenarios when sampling `N` scenarios in dimension `d` at threshold `k`. -/
@[expose] def hypergeomScenarioTail (M N d k : ℕ) : ℕ :=
  PaperLib.Optimization.hypergeomScenarioTail M N d k

theorem hypergeomScenarioTail_def (M N d k : ℕ) :
    hypergeomScenarioTail M N d k =
      ∑ i ∈ Finset.range d, (k - 1 + i).choose i * (M - k - i).choose (N - i) :=
  PaperLib.Optimization.hypergeomScenarioTail_def M N d k

@[simp, grind =]
theorem hypergeomScenarioTail_zero_right (M N k : ℕ) :
    hypergeomScenarioTail M N 0 k = 0 :=
  PaperLib.Optimization.hypergeomScenarioTail_zero_right M N k

/-- Hockey-stick / Chu--Vandermonde summation identity expressing `hypergeomScenarioTail M N d k`
as `∑ r ∈ Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d)`. -/
theorem hypergeomScenarioTail_eq_sum_Icc
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k) :
    hypergeomScenarioTail M N d k =
      ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) :=
  PaperLib.Optimization.hypergeomScenarioTail_eq_sum_Icc hd hdN hNM hk

/-! ### Boolean-cube interval partitions and violation counting -/

/-- Upper-unitriangular binomial system uniqueness on `0, ..., K`. -/
private lemma eq_of_sum_choose_sub_eq
    {K : ℕ} {f g : ℕ → ℕ}
    (hsys : ∀ j ≤ K,
      ∑ r ∈ Finset.range (K + 1), f r * (K - r).choose j =
        ∑ r ∈ Finset.range (K + 1), g r * (K - r).choose j) :
    ∀ s ≤ K, f s = g s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsK
    have hspec := hsys (K - s) (Nat.sub_le K s)
    have htrim : ∀ h : ℕ → ℕ,
        ∑ r ∈ Finset.range (K + 1), h r * (K - r).choose (K - s) =
          (∑ r ∈ Finset.range s, h r * (K - r).choose (K - s)) + h s := by
      intro h
      have hsub : Finset.range (s + 1) ⊆ Finset.range (K + 1) :=
        Finset.range_mono (Nat.succ_le_succ hsK)
      rw [← Finset.sum_subset (M := ℕ) hsub]
      · rw [Finset.sum_range_succ, Nat.choose_self, mul_one]
      · intro r hr hrs
        rw [Finset.mem_range] at hr hrs
        have hlt : K - r < K - s := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [htrim f, htrim g] at hspec
    have hpre :
        ∑ r ∈ Finset.range s, f r * (K - r).choose (K - s) =
          ∑ r ∈ Finset.range s, g r * (K - r).choose (K - s) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [ih r hr (by omega)]
    rw [hpre] at hspec
    exact Nat.add_left_cancel hspec

/-- Complete binomial identity `∑ r ∈ range (M - d + 1), (r + d - 1).choose (d - 1) *
(M - d - r).choose (m - d) = M.choose m` for `1 ≤ d ≤ m ≤ M`. -/
private lemma sum_range_choose_mul_choose_eq_choose
    {M m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hmM : m ≤ M) :
    ∑ r ∈ Finset.range (M - d + 1), (r + d - 1).choose (d - 1) * (M - d - r).choose (m - d) =
      M.choose m := by
  have hsub : Finset.range (M - m + 1) ⊆ Finset.range (M - d + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset (M := ℕ) hsub]
  · rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.sub_zero, Nat.choose_self, one_mul]
    have hIcc :
        ∑ k ∈ Finset.range (M - m), (k + 1 + d - 1).choose (d - 1) *
            (M - d - (k + 1)).choose (m - d) =
          ∑ r ∈ Finset.Icc 1 (M - m), (r + d - 1).choose (d - 1) * (M - d - r).choose (m - d) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        rfl
    rw [hIcc, ← hypergeomScenarioTail_eq_sum_Icc hd hdm hmM le_rfl, hypergeomScenarioTail_def]
    simp only [Nat.sub_self, zero_add, Nat.choose_self, one_mul]
    clear hsub hIcc
    induction d, hd using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      have hM : M = (M - 1) + 1 := by omega
      have hm : m = (m - 1) + 1 := by omega
      nth_rw 3 [hM]
      nth_rw 3 [hm]
      rw [Nat.choose_succ_succ', ← hm, add_comm]
    | succ s hs ih =>
      rw [Finset.sum_range_succ]
      have hstep :
          (M - (s + 1)).choose (m - (s + 1)) + (M - 1 - s).choose (m - s) =
            (M - s).choose (m - s) := by
        have hM1 : M - 1 - s = M - (s + 1) := by omega
        have hM2 : M - s = (M - (s + 1)) + 1 := by omega
        have hm2 : m - s = (m - (s + 1)) + 1 := by omega
        rw [hM1, hM2]
        nth_rw 2 [hm2]
        rw [Nat.choose_succ_succ', ← hm2, add_comm]
      have rearr :
          (∑ x ∈ Finset.range s, (M - 1 - x).choose (m - x) + (M - 1 - s).choose (m - s)) +
              (M - (s + 1)).choose (m - (s + 1)) =
            (∑ x ∈ Finset.range s, (M - 1 - x).choose (m - x)) +
              ((M - (s + 1)).choose (m - (s + 1)) + (M - 1 - s).choose (m - s)) := by
        omega
      rw [rearr, hstep]
      exact ih (by omega)
  · intro r hr hrm
    rw [Finset.mem_range] at hr hrm
    have hlt : M - d - r < m - d := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Cardinality of `m`-subsets lying in a Boolean interval `[B, S]` with `#B = d`. -/
private lemma card_powersetCard_interval
    {M m d : ℕ} (hdm : d ≤ m) {B S : Finset (Fin M)} (hBS : B ⊆ S) (hB : #B = d) :
    #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | B ⊆ W ∧ W ⊆ S} =
      (M - d - (M - #S)).choose (m - d) := by
  have hSM : #S ≤ M := by
    simpa using Finset.card_le_univ S
  have hSB : #(S \ B) = M - d - (M - #S) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBS, hB]
    omega
  rw [← hSB, ← Finset.card_powersetCard (m - d) (S \ B)]
  refine Finset.card_bij (fun W _ ↦ W \ B) ?_ ?_ ?_
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hW ⊢
    refine ⟨Finset.sdiff_subset_sdiff hW.2.2 Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW.2.1, hW.1, hB]
  · intro W₁ hW₁ W₂ hW₂ heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW₁ hW₂
    rw [← Finset.sdiff_union_of_subset hW₁.2.1, ← Finset.sdiff_union_of_subset hW₂.2.1, heq]
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hdisj : Disjoint E B :=
      Finset.disjoint_of_subset_left hE.1 Finset.sdiff_disjoint
    refine ⟨E ∪ B, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right,
        Finset.union_subset (hE.1.trans Finset.sdiff_subset) hBS⟩
      rw [Finset.card_union_of_disjoint hdisj, hE.2, hB]
      omega
    · exact Finset.union_sdiff_cancel_right hdisj

/-- Fiber cardinality and root-count formula `c r = (r + d - 1).choose (d - 1)` for exact
order-`d` Boolean interval partitions above cardinality `d`. -/
private lemma card_roots_compl_topSet_eq
    {M d : ℕ} (hd : 1 ≤ d) (hdM : d ≤ M)
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_exact : ∀ W, d ≤ #W → #(botSet W) = d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W) :
    let roots := {B ∈ (Finset.univ : Finset (Fin M)).powersetCard d | botSet B = B}
    (∀ {W : Finset (Fin M)}, d ≤ #W → botSet W ∈ roots ∧ topSet (botSet W) = topSet W) ∧
    (∀ {m : ℕ}, d ≤ m → ∀ B ∈ roots,
      #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | botSet W = B} =
        (M - d - (M - #(topSet B))).choose (m - d)) ∧
    (∀ r ≤ M - d, #{B ∈ roots | M - #(topSet B) = r} = (r + d - 1).choose (d - 1)) := by
  let roots : Finset (Finset (Fin M)) :=
    {B ∈ (Finset.univ : Finset (Fin M)).powersetCard d | botSet B = B}
  have hroot_mem : ∀ {W : Finset (Fin M)}, d ≤ #W →
      botSet W ∈ roots ∧ topSet (botSet W) = topSet W := by
    intro W hW
    have hid := h_interval (botSet W) W Subset.rfl ((h_mem W).1.trans (h_mem W).2)
    exact ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h_exact W hW⟩, hid.1⟩, hid.2⟩
  have hfiber : ∀ {m : ℕ} (hdm : d ≤ m) (B : Finset (Fin M)), B ∈ roots →
      #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | botSet W = B} =
        (M - d - (M - #(topSet B))).choose (m - d) := by
    intro m hdm B hB
    simp only [roots, Finset.mem_filter, Finset.mem_powersetCard] at hB
    have hfilt :
        {W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | botSet W = B} =
          {W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | B ⊆ W ∧ W ⊆ topSet B} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · rintro ⟨hWm, rfl⟩
        exact ⟨hWm, (h_mem W).1, (hroot_mem (hdm.trans_eq hWm.2.symm)).2.symm ▸ (h_mem W).2⟩
      · rintro ⟨hWm, hBW, hWS⟩
        exact ⟨hWm, (h_interval W B (hB.2.symm ▸ hBW) hWS).1.trans hB.2⟩
    rw [hfilt]
    exact card_powersetCard_interval hdm (h_mem B).2 hB.1.2
  have h_r_bound : ∀ B ∈ roots, M - #(topSet B) ∈ Finset.range (M - d + 1) := by
    intro B hB
    simp only [roots, Finset.mem_filter, Finset.mem_powersetCard] at hB
    have hcard : d ≤ #(topSet B) := hB.1.2 ▸ Finset.card_le_card (h_mem B).2
    rw [Finset.mem_range]
    omega
  refine ⟨hroot_mem, hfiber, eq_of_sum_choose_sub_eq fun j hj ↦ ?_⟩
  have hmM : d + j ≤ M := by omega
  have hc_sum :
      ∑ r ∈ Finset.range (M - d + 1),
        #{B ∈ roots | M - #(topSet B) = r} * (M - d - r).choose j = M.choose (d + j) := by
    calc
      ∑ r ∈ Finset.range (M - d + 1), #{B ∈ roots | M - #(topSet B) = r} * (M - d - r).choose j
        = ∑ r ∈ Finset.range (M - d + 1),
            ∑ B ∈ roots with M - #(topSet B) = r, (M - d - (M - #(topSet B))).choose j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
      _ = ∑ B ∈ roots, (M - d - (M - #(topSet B))).choose j :=
          Finset.sum_fiberwise_of_maps_to h_r_bound _
      _ = ∑ B ∈ roots,
            #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard (d + j) | botSet W = B} := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          simpa [Nat.add_sub_cancel_left] using (hfiber (Nat.le_add_right d j) B hB).symm
      _ = #((Finset.univ : Finset (Fin M)).powersetCard (d + j)) := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext W
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨fun ⟨_, _, hW, _⟩ ↦ hW, fun hW ↦ ?_⟩
            have hWm := (Finset.mem_powersetCard.mp hW).2
            exact ⟨botSet W, (hroot_mem ((Nat.le_add_right d j).trans_eq hWm.symm)).1, hW, rfl⟩
          · exact fun _ _ _ _ hne ↦
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      _ = M.choose (d + j) := by simp
  have h2 := sum_range_choose_mul_choose_eq_choose hd (Nat.le_add_right d j) hmM
  simpa [Nat.add_sub_cancel_left] using hc_sum.trans h2.symm

/-- Exact Boolean-cube interval-partition counting theorem: when every subset of cardinality at
least `d` has `#(botSet W) = d`, the number of `N`-subsets `A` with `k ≤ M - #(topSet A)` equals
`hypergeomScenarioTail M N d k`. -/
theorem card_powersetCard_compl_topSet_eq
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_exact : ∀ W, d ≤ #W → #(botSet W) = d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W) :
    #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} =
      hypergeomScenarioTail M N d k := by
  obtain ⟨hroot_mem, hfiber, hc_eq⟩ :=
    card_roots_compl_topSet_eq hd (hdN.trans hNM) h_mem h_exact h_interval
  let roots : Finset (Finset (Fin M)) :=
    {B ∈ (Finset.univ : Finset (Fin M)).powersetCard d | botSet B = B}
  have hmaps :
      ∀ B ∈ {B ∈ roots | k ≤ M - #(topSet B)}, M - #(topSet B) ∈ Finset.Icc k (M - d) := by
    intro B hB
    obtain ⟨hBr, hkB⟩ := Finset.mem_filter.mp hB
    have hBcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hBr).1).2
    have hcard : d ≤ #(topSet B) := hBcard ▸ Finset.card_le_card (h_mem B).2
    exact Finset.mem_Icc.mpr ⟨hkB, by omega⟩
  rw [hypergeomScenarioTail_eq_sum_Icc hd hdN hNM hk]
  calc
    #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)}
      = ∑ B ∈ {B ∈ roots | k ≤ M - #(topSet B)},
          #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | botSet A = B} := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext A
          constructor
          · intro hA
            obtain ⟨hAN, hkA⟩ := Finset.mem_filter.mp hA
            have hr := hroot_mem (hdN.trans_eq (Finset.mem_powersetCard.mp hAN).2.symm)
            exact Finset.mem_biUnion.mpr
              ⟨botSet A, Finset.mem_filter.mpr ⟨hr.1, hr.2.symm ▸ hkA⟩,
                Finset.mem_filter.mpr ⟨hAN, rfl⟩⟩
          · intro hA
            obtain ⟨B, hBs, hAf⟩ := Finset.mem_biUnion.mp hA
            obtain ⟨_, hkB⟩ := Finset.mem_filter.mp hBs
            obtain ⟨hAN, hBA⟩ := Finset.mem_filter.mp hAf
            have htop := (hroot_mem (hdN.trans_eq (Finset.mem_powersetCard.mp hAN).2.symm)).2
            exact Finset.mem_filter.mpr ⟨hAN, (hBA ▸ htop) ▸ hkB⟩
        · exact fun _ _ _ _ hne ↦
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    _ = ∑ B ∈ {B ∈ roots | k ≤ M - #(topSet B)},
          (M - d - (M - #(topSet B))).choose (N - d) :=
        Finset.sum_congr rfl fun B hB ↦ hfiber hdN B (Finset.mem_filter.mp hB).1
    _ = ∑ r ∈ Finset.Icc k (M - d),
          ∑ B ∈ roots with M - #(topSet B) = r, (M - d - (M - #(topSet B))).choose (N - d) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        congr 1
        ext B
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ (Finset.mem_Icc.mp hr).1⟩, h.2⟩⟩
    _ = ∑ r ∈ Finset.Icc k (M - d),
          #{B ∈ roots | M - #(topSet B) = r} * (M - d - r).choose (N - d) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
    _ = ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) := by
        symm
        refine (Finset.sum_subset (M := ℕ)
            (Finset.Icc_subset_Icc_right (Nat.sub_le_sub_left hdN M)) ?_).trans
          (Finset.sum_congr rfl fun r hr ↦ by rw [hc_eq r (Finset.mem_Icc.mp hr).2])
        intro r hr hrN
        rw [Finset.mem_Icc] at hr hrN
        simp [Nat.choose_eq_zero_of_lt (by omega : M - d - r < N - d)]

/-- Single interval-splitting step along an element `x ∈ topSet W₀ \ botSet W₀` when
`#(botSet W₀) < d ≤ #W₀`, strictly decreasing `∑ U, (#(topSet U) - #(botSet U))` without decreasing
`M - #(topSet A)` for any `A`. -/
private lemma exists_split_interval_partition
    {M d : ℕ}
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_card : ∀ W, #(botSet W) ≤ d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W)
    {W₀ : Finset (Fin M)} (hW₀_ge : d ≤ #W₀) (hW₀_lt : #(botSet W₀) < d) :
    ∃ botSet' topSet' : Finset (Fin M) → Finset (Fin M),
      (∀ W, botSet' W ⊆ W ∧ W ⊆ topSet' W) ∧
      (∀ W, #(botSet' W) ≤ d) ∧
      (∀ U W, botSet' W ⊆ U → U ⊆ topSet' W →
        botSet' U = botSet' W ∧ topSet' U = topSet' W) ∧
      (∀ A, topSet' A ⊆ topSet A) ∧
      (∑ U : Finset (Fin M), (#(topSet' U) - #(botSet' U))) <
        ∑ U : Finset (Fin M), (#(topSet U) - #(botSet U)) := by
  let B₀ := botSet W₀
  let S₀ := topSet W₀
  have hB₀_lt : #B₀ < d := hW₀_lt
  have hBS₀ : B₀ ⊆ S₀ := (h_mem W₀).1.trans (h_mem W₀).2
  have hcard_lt : #B₀ < #S₀ :=
    lt_of_lt_of_le hB₀_lt (hW₀_ge.trans (Finset.card_le_card (h_mem W₀).2))
  have hsdiff_ne : (S₀ \ B₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hBS₀]
    omega
  obtain ⟨x, hx⟩ := hsdiff_ne
  rw [Finset.mem_sdiff] at hx
  let inI : Finset (Fin M) → Prop := fun U ↦ B₀ ⊆ U ∧ U ⊆ S₀
  classical
  let botSet' : Finset (Fin M) → Finset (Fin M) :=
    fun U ↦ if inI U then (if x ∈ U then insert x B₀ else B₀) else botSet U
  let topSet' : Finset (Fin M) → Finset (Fin M) :=
    fun U ↦ if inI U then (if x ∈ U then S₀ else S₀.erase x) else topSet U
  refine ⟨botSet', topSet', ?_, ?_, ?_, ?_, ?_⟩
  · intro U
    by_cases hU : inI U
    · by_cases hxU : x ∈ U
      · simp [botSet', topSet', hU, hxU, Finset.insert_subset_iff, hU.1, hU.2]
      · simp [botSet', topSet', hU, hxU, hU.1, Finset.subset_erase, hU.2]
    · simp [botSet', topSet', hU, h_mem U]
  · intro U
    by_cases hU : inI U
    · by_cases hxU : x ∈ U
      · simp only [botSet', hU, hxU, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hx.2]
        omega
      · simp only [botSet', hU, hxU, ↓reduceIte]
        omega
    · simp [botSet', hU, h_card U]
  · intro U W hBU hUS
    by_cases hW : inI W
    · by_cases hxW : x ∈ W
      · simp only [botSet', topSet', hW, hxW, ↓reduceIte] at hBU hUS ⊢
        have hxU : x ∈ U := hBU (Finset.mem_insert_self x B₀)
        have hU : inI U := ⟨(Finset.subset_insert x B₀).trans hBU, hUS⟩
        simp [hU, hxU]
      · simp only [botSet', topSet', hW, hxW, ↓reduceIte] at hBU hUS ⊢
        have hxU : x ∉ U := fun h ↦ Finset.notMem_erase x S₀ (hUS h)
        have hU : inI U := ⟨hBU, hUS.trans (Finset.erase_subset x S₀)⟩
        simp [hU, hxU]
    · simp only [botSet', topSet', hW, ↓reduceIte] at hBU hUS ⊢
      have hid := h_interval U W hBU hUS
      have hU : ¬ inI U := by
        intro hU_in
        have hid₀ := h_interval U W₀ hU_in.1 hU_in.2
        have hBW_eq : botSet W = B₀ := hid.1.symm.trans hid₀.1
        have hSW_eq : topSet W = S₀ := hid.2.symm.trans hid₀.2
        exact hW ⟨hBW_eq ▸ (h_mem W).1, hSW_eq ▸ (h_mem W).2⟩
      simp [hU, hid.1, hid.2]
  · intro A
    by_cases hA : inI A
    · have hSA : topSet A = S₀ := (h_interval A W₀ hA.1 hA.2).2
      by_cases hxA : x ∈ A
      · simp [topSet', hA, hxA, hSA]
      · simp [topSet', hA, hxA, hSA, Finset.erase_subset]
    · simp [topSet', hA]
  · refine Finset.sum_lt_sum ?_ ⟨W₀, Finset.mem_univ W₀, ?_⟩
    · intro U _
      by_cases hU : inI U
      · have hid := h_interval U W₀ hU.1 hU.2
        by_cases hxU : x ∈ U
        · simp only [botSet', topSet', hU, hxU, ↓reduceIte, hid.1, hid.2]
          rw [Finset.card_insert_of_notMem hx.2]
          change #S₀ - (#B₀ + 1) ≤ #S₀ - #B₀
          omega
        · simp only [botSet', topSet', hU, hxU, ↓reduceIte, hid.1, hid.2]
          rw [Finset.card_erase_of_mem hx.1]
          change (#S₀ - 1) - #B₀ ≤ #S₀ - #B₀
          omega
      · simp [botSet', topSet', hU]
    · have hW₀_in : inI W₀ := h_mem W₀
      by_cases hxW₀ : x ∈ W₀
      · simp only [botSet', topSet', hW₀_in, hxW₀, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hx.2]
        change #S₀ - (#B₀ + 1) < #S₀ - #B₀
        omega
      · simp only [botSet', topSet', hW₀_in, hxW₀, ↓reduceIte]
        rw [Finset.card_erase_of_mem hx.1]
        change (#S₀ - 1) - #B₀ < #S₀ - #B₀
        omega

/-- Boolean-cube interval-partition upper bound: for any interval partition `(botSet, topSet)` of
`Finset (Fin M)` of order `#(botSet W) ≤ d`, the number of `N`-subsets `A` with
`k ≤ M - #(topSet A)` is at most `hypergeomScenarioTail M N d k`. -/
theorem card_powersetCard_compl_topSet_ge_le
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_card : ∀ W, #(botSet W) ≤ d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W) :
    #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} ≤
      hypergeomScenarioTail M N d k := by
  suffices ∀ (P : ℕ) (botSet topSet : Finset (Fin M) → Finset (Fin M)),
      (∀ W, botSet W ⊆ W ∧ W ⊆ topSet W) →
      (∀ W, #(botSet W) ≤ d) →
      (∀ U W, botSet W ⊆ U → U ⊆ topSet W → botSet U = botSet W ∧ topSet U = topSet W) →
      (∑ U : Finset (Fin M), (#(topSet U) - #(botSet U))) = P →
      #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} ≤
        hypergeomScenarioTail M N d k by
    exact this _ botSet topSet h_mem h_card h_interval rfl
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro botSet topSet h_mem h_card h_interval hP
    by_cases hexact : ∀ W : Finset (Fin M), d ≤ #W → #(botSet W) = d
    · exact (card_powersetCard_compl_topSet_eq hd hdN hNM hk h_mem hexact h_interval).le
    · push Not at hexact
      obtain ⟨W₀, hW₀_ge, hW₀_ne⟩ := hexact
      have hW₀_lt : #(botSet W₀) < d := lt_of_le_of_ne (h_card W₀) hW₀_ne
      obtain ⟨botSet', topSet', h_mem', h_card', h_int', h_sub, h_lt⟩ :=
        exists_split_interval_partition h_mem h_card h_interval hW₀_ge hW₀_lt
      rw [hP] at h_lt
      have hmono :
          #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} ≤
            #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet' A)} := by
        refine Finset.card_le_card fun A hA ↦ ?_
        simp only [Finset.mem_filter] at hA ⊢
        have hle : #(topSet' A) ≤ #(topSet A) := Finset.card_le_card (h_sub A)
        exact ⟨hA.1, le_trans hA.2 (Nat.sub_le_sub_left hle M)⟩
      exact hmono.trans (ih _ h_lt botSet' topSet' h_mem' h_card' h_int' rfl)

/-! ### Asymptotic convergence of hypergeometric scenario tails to binomial scenario tails -/

/-- Asymptotic convergence `hypergeomScenarioTail M N d (k M) / M.choose N →
scenarioBinomialTail N d ε` as `M → ∞` whenever `1 ≤ k M ≤ M` eventually and
`k M / M → ε ∈ [0, 1]`. -/
theorem tendsto_hypergeomScenarioTail_div_choose
    {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {k : ℕ → ℕ} (hk1 : ∀ᶠ M in Filter.atTop, 1 ≤ k M ∧ k M ≤ M)
    (hk_lim : Filter.Tendsto (fun M ↦ (k M : ℝ) / (M : ℝ)) Filter.atTop (nhds ε)) :
    Filter.Tendsto
      (fun M ↦ (hypergeomScenarioTail M N d (k M) : ℝ) / (M.choose N : ℝ))
      Filter.atTop (nhds (scenarioBinomialTail N d ε)) :=
  PaperLib.Optimization.tendsto_hypergeomScenarioTail_div_choose hd hdN hε0 hε1 hk1 hk_lim

end PaperLib.ChanceConstrained
