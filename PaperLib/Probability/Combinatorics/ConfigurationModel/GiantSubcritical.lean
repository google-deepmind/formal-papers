module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.StubOrder
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdMartingale
import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdPairing
import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdUniformity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite-Sample Non-Supercritical Vanishing Bound for the Configuration Model

Finite-sample upper bound on the probability that a random configuration model with a
non-supercritical limiting degree distribution contains a linear-sized connected component,
proved under standard Lean axioms.

## Main results

- `not_supercritical_pgf_bound`: explicit quadratic-in-`(1 - s)` negative upper bound on the
  limiting exploration drift curve $\mu s^2 - \sum_j j p_j s^j$ for non-supercritical `p`.
- `configProb_largestComp_ge_le_of_not_supercritical`: finite-sample vanishing of linear-sized
  connected components for regular degree sequences approximating a non-supercritical `p`.
- `eventually_regular_fin_approx`: eventual finite-index reindexing and maximum-degree vanishing
  for regular degree sequences converging to a finite-mean distribution `p`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open scoped ENNReal
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. Drift Curve Upper Bound in the Non-Supercritical Regime -/

private theorem one_sub_pow_le_mul_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ k : ℕ, 1 - s ^ k ≤ (k : ℝ) * (1 - s)
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_le_mul_one_sub hs0 hs1 k
    have hpow : s ^ k ≤ 1 := pow_le_one₀ hs0 hs1
    have hstep : s ^ k * (1 - s) ≤ 1 * (1 - s) :=
      mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hs1)
    push_cast
    linarith [show 1 - s ^ (k + 1) = (1 - s ^ k) + s ^ k * (1 - s) by ring]

/-- For a non-supercritical degree distribution `p` with finite mean and `0 < p 1`, the limit
drift curve $\mu s^2 - \sum_j j p_j s^j$ satisfies the explicit upper bound
$-s (1 - s)^2 (p 1).\mathrm{toReal}$ on $[0, 1]$. -/
theorem not_supercritical_pgf_bound (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hp1 : 0 < p 1)
    (hnsup : ¬ (p 1 <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
      ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j ≤
      -(s * (1 - s) ^ 2 * (p 1).toReal) := by
  let g : ℕ → ℝ≥0∞ := fun j ↦ if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0
  have hgle : ∑' j : ℕ, g j ≤ p 1 := le_of_not_gt hnsup
  have hg_ne_top : ∑' j : ℕ, g j ≠ ⊤ := ne_top_of_le_ne_top (p.apply_ne_top 1) hgle
  have hg_summable : Summable (fun j : ℕ ↦ (g j).toReal) := ENNReal.summable_toReal hg_ne_top
  have hg_tsum_le : ∑' j : ℕ, (g j).toReal ≤ (p 1).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun j ↦ ne_top_of_le_ne_top hg_ne_top (le_tsum g j))]
    exact ENNReal.toReal_mono (p.apply_ne_top 1) hgle
  have hg_eq : ∀ j : ℕ,
      (g j).toReal = if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ) * (p j).toReal else 0 := by
    intro j
    dsimp only [g]
    split_ifs
    · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    · simp
  let h : ℕ → ℝ := fun j ↦ if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ) * (p j).toReal else 0
  have hh_summable : Summable h := by
    convert hg_summable using 1; ext j; exact (hg_eq j).symm
  have hh_tsum_le : ∑' j : ℕ, h j ≤ (p 1).toReal := by
    convert hg_tsum_le using 1; congr 1; ext j; exact (hg_eq j).symm
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) * (p j).toReal * s ^ 2
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) * (p j).toReal * s ^ j
  have ha : Summable a := hmean.mul_right (s ^ 2)
  have hb : Summable b := Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ by
    dsimp only [b]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0 hs1)) hmean
  let c₁ : ℕ → ℝ := fun j ↦ if j = 1 then -((p 1).toReal * s * (1 - s)) else 0
  let c₂ : ℕ → ℝ := fun j ↦ h j * (s ^ 2 * (1 - s))
  have hc₁ : Summable c₁ := (hasSum_ite_eq 1 _).summable
  have hc₂ : Summable c₂ := hh_summable.mul_right _
  have hterm : ∀ j : ℕ, a j - b j ≤ c₁ j + c₂ j := by
    intro j
    match j with
    | 0 => dsimp only [a, b, c₁, c₂, h]; simp
    | 1 => dsimp only [a, b, c₁, c₂, h]; simp; ring_nf; linarith
    | 2 => dsimp only [a, b, c₁, c₂, h]; simp
    | j + 3 =>
      have hj : 3 ≤ j + 3 := by omega
      have hj1 : j + 3 ≠ 1 := by omega
      have hpow : 1 - s ^ (j + 3 - 2) ≤ ((j + 3 - 2 : ℕ) : ℝ) * (1 - s) :=
        one_sub_pow_le_mul_one_sub hs0 hs1 (j + 3 - 2)
      have hsub : s ^ 2 - s ^ (j + 3) = s ^ 2 * (1 - s ^ (j + 3 - 2)) := by
        have hj_eq : j + 3 = 2 + (j + 3 - 2) := by omega
        conv_lhs => rw [hj_eq, pow_add]
        ring
      have hfac_nonneg : 0 ≤ ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ 2 := by positivity
      have hmul : ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ 2 * (1 - s ^ (j + 3 - 2)) ≤
          ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ 2 * (((j + 3 - 2 : ℕ) : ℝ) * (1 - s)) :=
        mul_le_mul_of_nonneg_left hpow hfac_nonneg
      dsimp only [a, b, c₁, c₂, h]
      simp only [hj1, ↓reduceIte, hj, Nat.cast_mul, zero_add]
      calc ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ 2 -
            ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ (j + 3)
          = ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * (s ^ 2 - s ^ (j + 3)) := by ring
        _ = ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ 2 * (1 - s ^ (j + 3 - 2)) := by
            rw [hsub]; ring
        _ ≤ ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ 2 *
            (((j + 3 - 2 : ℕ) : ℝ) * (1 - s)) := hmul
        _ = ((j + 3 : ℕ) : ℝ) * ((j + 3 - 2 : ℕ) : ℝ) * (p (j + 3)).toReal *
            (s ^ 2 * (1 - s)) := by ring
  have hp1_pos : 0 < (p 1).toReal := ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)
  have hratio : (∑' j : ℕ, h j) / (p 1).toReal ≤ 1 := (div_le_one hp1_pos).mpr hh_tsum_le
  have hsum_le : ∑' j : ℕ, (a j - b j) ≤ ∑' j : ℕ, (c₁ j + c₂ j) :=
    (ha.sub hb).tsum_le_tsum hterm (hc₁.add hc₂)
  rw [← tsum_mul_right, ← ha.tsum_sub hb]
  calc ∑' j : ℕ, (a j - b j)
      ≤ ∑' j : ℕ, (c₁ j + c₂ j) := hsum_le
    _ = (∑' j : ℕ, c₁ j) + (∑' j : ℕ, c₂ j) := hc₁.tsum_add hc₂
    _ = -((p 1).toReal * s * (1 - s)) + (∑' j : ℕ, h j) * (s ^ 2 * (1 - s)) := by
        rw [(hasSum_ite_eq 1 _).tsum_eq, tsum_mul_right]
    _ = (p 1).toReal * (s * (1 - s)) * (s * ((∑' j : ℕ, h j) / (p 1).toReal) - 1) := by
        have hne : (p 1).toReal ≠ 0 := hp1_pos.ne'
        field_simp [hne]
        ring
    _ ≤ (p 1).toReal * (s * (1 - s)) * (s * 1 - 1) := by
        have hfac : 0 ≤ (p 1).toReal * (s * (1 - s)) :=
          mul_nonneg hp1_pos.le (mul_nonneg hs0 (sub_nonneg.mpr hs1))
        have hinner : s * ((∑' j : ℕ, h j) / (p 1).toReal) - 1 ≤ s * 1 - 1 := by
          linarith [mul_le_mul_of_nonneg_left hratio hs0]
        exact mul_le_mul_of_nonneg_left hinner hfac
    _ = -(s * (1 - s) ^ 2 * (p 1).toReal) := by ring

/-! ### 2. Exploration and Double-Counting Helpers -/

private theorem two_mul_sub_nRem_le {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m) :
    ∀ u : ℕ, 2 * m - nRem (runExplore d v₀ ord u) ≤ 2 * u
  | 0 => by rw [nRem_zero hm v₀ ord]; omega
  | u + 1 => by
    have ih := two_mul_sub_nRem_le hm v₀ ord u
    by_cases hu : u < 2 * m
    · have hstep := nRem_step v₀ ord hu
      split_ifs at hstep <;> omega
    · rw [runExplore_succ_of_le d v₀ ord (Nat.le_of_not_lt hu)]
      omega

private theorem configProb_exists_comp_ge_le_avg {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) {t : ℝ} (ht : 0 < t) :
    @configProb V _ _ d
      (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
        t ≤ (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ))
      (Classical.decPred _) ≤
      (∑ v₀ : V,
        @configProb V _ _ d
          (fun C ↦
            t ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀) (Classical.decPred _) univ) : ℝ))
          (Classical.decPred _)) / t := by
  classical
  let P : Configuration d → Prop :=
    fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
      t ≤ (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ)
  let Q : V → Configuration d → Prop :=
    fun v₀ C ↦
      t ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀) (Classical.decPred _) univ) : ℝ)
  have hpoint : ∀ C : Configuration d,
      (if P C then t else 0) ≤ ∑ v₀ : V, if Q v₀ C then (1 : ℝ) else 0 := by
    intro C
    split_ifs with hPC
    · obtain ⟨K, hK⟩ := hPC
      have hsub : ∀ v₀ ∈ univ.filter (· ∈ K.supp), Q v₀ C := by
        intro v₀ hv₀
        have hv₀K : v₀ ∈ K.supp := (mem_filter.mp hv₀).2
        have hEq : univ.filter (C.toSimpleGraph.Reachable v₀) = univ.filter (· ∈ K.supp) := by
          ext w
          simp only [mem_filter, mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff]
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₀K
          rw [← SimpleGraph.ConnectedComponent.eq, hv₀K, eq_comm]
        dsimp only [Q]
        convert hK using 3
      calc t ≤ (#(univ.filter (· ∈ K.supp)) : ℝ) := by convert hK
        _ = ∑ _v₀ ∈ univ.filter (· ∈ K.supp), (1 : ℝ) := by simp
        _ = ∑ v₀ ∈ univ.filter (· ∈ K.supp), if Q v₀ C then (1 : ℝ) else 0 :=
            sum_congr rfl fun v₀ hv₀ ↦ by simp [hsub v₀ hv₀]
        _ ≤ ∑ v₀ : V, if Q v₀ C then (1 : ℝ) else 0 :=
            sum_le_univ_sum_of_nonneg fun v₀ ↦ by split_ifs <;> norm_num
    · exact sum_nonneg fun v₀ _ ↦ by split_ifs <;> norm_num
  have hsum :
      t * (#(univ.filter P) : ℝ) ≤ ∑ v₀ : V, (#(univ.filter (Q v₀)) : ℝ) := by
    calc t * (#(univ.filter P) : ℝ)
        = ∑ C : Configuration d, if P C then t else 0 := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ C : Configuration d, ∑ v₀ : V, if Q v₀ C then (1 : ℝ) else 0 :=
            sum_le_sum fun C _ ↦ hpoint C
      _ = ∑ v₀ : V, ∑ C : Configuration d, if Q v₀ C then (1 : ℝ) else 0 := sum_comm
      _ = ∑ v₀ : V, (#(univ.filter (Q v₀)) : ℝ) := by
            refine sum_congr rfl fun v₀ _ ↦ ?_
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Configuration d) : ℝ) := by
    rw [card_configuration_eq_pairingCount hm]
    exact Nat.cast_pos.mpr (pairingCount_pos m)
  rw [le_div_iff₀ ht]
  have hLHS : configProb d P = (#(univ.filter P) : ℝ) / (Fintype.card (Configuration d) : ℝ) := by
    rw [configProb_def]
  have hRHS : (∑ v₀ : V, configProb d (Q v₀)) =
      (∑ v₀ : V, (#(univ.filter (Q v₀)) : ℝ)) / (Fintype.card (Configuration d) : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun v₀ _ ↦ ?_
    rw [configProb_def]
  calc @configProb V _ _ d P (Classical.decPred _) * t
      = configProb d P * t := by congr 1
    _ = (t * (#(univ.filter P) : ℝ)) / (Fintype.card (Configuration d) : ℝ) := by
          rw [hLHS]; ring
    _ ≤ (∑ v₀ : V, (#(univ.filter (Q v₀)) : ℝ)) / (Fintype.card (Configuration d) : ℝ) :=
          div_le_div_of_nonneg_right hsum hcard_pos.le
    _ = ∑ v₀ : V, configProb d (Q v₀) := hRHS.symm
    _ = ∑ v₀ : V, @configProb V _ _ d (Q v₀) (Classical.decPred _) := by
          refine sum_congr rfl fun v₀ _ ↦ ?_; congr 1

private theorem deg_pos_of_one_lt_card_reachable {V : Type*} [Fintype V]
    {d : V → ℕ} (C : Configuration d) (v₀ : V)
    (hcard : 1 < #(@Finset.filter _ (C.toSimpleGraph.Reachable v₀) (Classical.decPred _) univ)) :
    0 < d v₀ := by
  classical
  have hcard' : 1 < #(univ.filter (C.toSimpleGraph.Reachable v₀)) := by convert hcard
  have hex : ∃ w ∈ univ.filter (C.toSimpleGraph.Reachable v₀), w ≠ v₀ := by
    by_contra h
    push Not at h
    have hsub : univ.filter (C.toSimpleGraph.Reachable v₀) ⊆ {v₀} := by
      intro w hw
      exact mem_singleton.mpr (h w hw)
    have hle : #(univ.filter (C.toSimpleGraph.Reachable v₀)) ≤ 1 :=
      (card_le_card hsub).trans (by simp)
    omega
  obtain ⟨w, hw, hne⟩ := hex
  have hreach : C.toSimpleGraph.Reachable v₀ w := (mem_filter.mp hw).2
  obtain ⟨walk⟩ := hreach
  cases walk with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj _ =>
    obtain ⟨_, s, _⟩ := (Configuration.toSimpleGraph_adj C v₀ u).mp hadj
    have hs := s.isLt
    omega

/-! ### 3. Finite-Sample Non-Supercritical Vanishing Theorem -/

/-- Finite-sample non-supercritical vanishing bound: for any non-supercritical `p` with finite
mean and `0 < p 1`, and any `ε > 0`, `δ > 0`, every sufficiently large regular finite degree
sequence `(V, d)` approximating `p` has configuration-model probability `< δ` of containing any
connected component of size at least `ε * |V|`. -/
theorem configProb_largestComp_ge_le_of_not_supercritical (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hp1 : 0 < p 1)
    (hnsup : ¬ (p 1 <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (M : ℕ) (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m →
        (∀ j < M,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        |(degreeSequenceSum d : ℝ) / (Fintype.card V : ℝ) -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal| < η →
        (maxDeg d : ℝ) / (Fintype.card V : ℝ) < η →
        @configProb V _ _ d
          (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
            ε * (Fintype.card V : ℝ) ≤
              (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ))
          (Classical.decPred _) < δ := by
  classical
  let μ : ℝ := ∑' j : ℕ, (j : ℝ) * (p j).toReal
  let p1 : ℝ := (p 1).toReal
  have hp1_pos : 0 < p1 := ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)
  have hμ_pos : 0 < μ :=
    (by simpa [p1] using hp1_pos : 0 < (1 : ℕ) * (p 1).toReal).trans_le
      (hmean.le_tsum 1 fun _ _ ↦ by positivity)
  let c₀ : ℝ := min (ε / (16 * μ)) (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_le_eps : c₀ ≤ ε / (16 * μ) := min_le_left _ _
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_right _ _
  let γ : ℝ := (1 / 16) * (c₀ / 2) ^ 2 * p1
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨M, η₁, N₁, hη₁, hunif⟩ :=
    ordProb_uniform_unpertActive p hmean hp1 (ε := γ) (δ := ε * δ) hγ_pos (mul_pos hε hδ)
  let η : ℝ := min η₁ (min (μ / 2) γ)
  have hη_pos : 0 < η := lt_min hη₁ (lt_min (by positivity) hγ_pos)
  let N₀ : ℕ := max N₁ (max (Nat.ceil (4 / ε) + 2) (Nat.ceil (8 / (c₀ * μ)) + 2))
  refine ⟨M, η, N₀, hη_pos, fun {V} _ _ {d} {m} hN hm hdeg hsum hmax ↦ ?_⟩
  have hN₁ : N₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hN
  have hN_eps : Nat.ceil (4 / ε) + 2 ≤ Fintype.card V :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_c : Nat.ceil (8 / (c₀ * μ)) + 2 ≤ Fintype.card V :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hV_ge2 : 2 ≤ Fintype.card V := by omega
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hη_le₁ : η ≤ η₁ := min_le_left _ _
  have hη_le_μ : η ≤ μ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_γ : η ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  have hhm : (degreeSequenceSum d : ℝ) = (2 * m : ℝ) := by exact_mod_cast hm
  have h2m_lb : (μ / 2) * n < (2 * m : ℝ) :=
    (lt_div_iff₀ hn_pos).mp (by rw [← hhm]; linarith [(abs_lt.mp (hsum.trans_le hη_le_μ)).1])
  have h2m_ub : (2 * m : ℝ) < 2 * μ * n :=
    (div_lt_iff₀ hn_pos).mp (by rw [← hhm]; linarith [(abs_lt.mp (hsum.trans_le hη_le_μ)).2])
  have hn_ge_eps : 4 / ε ≤ n :=
    (Nat.le_ceil (4 / ε)).trans (Nat.cast_le.mpr (by omega))
  have hn_ge_c : 8 / (c₀ * μ) ≤ n :=
    (Nat.le_ceil (8 / (c₀ * μ))).trans (Nat.cast_le.mpr (by omega))
  have hεn_ge4 : 4 ≤ ε * n := by
    have := mul_le_mul_of_nonneg_left hn_ge_eps hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have h2m_gt_4divc : 4 / c₀ < (2 * m : ℝ) := by
    have hmul : (μ / 2) * (8 / (c₀ * μ)) ≤ (μ / 2) * n :=
      mul_le_mul_of_nonneg_left hn_ge_c (by positivity)
    have hsimp : (μ / 2) * (8 / (c₀ * μ)) = 4 / c₀ := by field_simp; ring
    linarith
  have h2m_gt_8 : (8 : ℝ) < (2 * m : ℝ) := by
    have h8 : (8 : ℝ) ≤ 4 / c₀ := by
      rw [le_div_iff₀ hc₀_pos]; linarith
    linarith
  have hm_pos : 1 ≤ m := by
    have : (8 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast h2m_gt_8
    have : 8 < 2 * m := by exact_mod_cast this
    omega
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  let r₀ : ℕ := Nat.floor (c₀ * (2 * m : ℝ))
  have hr₀_le_real : (r₀ : ℝ) ≤ c₀ * (2 * m : ℝ) := Nat.floor_le (by positivity)
  have hr₀_gt_real : c₀ * (2 * m : ℝ) - 1 < (r₀ : ℝ) := Nat.sub_one_lt_floor _
  have hr₀_le_m : r₀ ≤ m := by
    apply Nat.floor_le_of_le
    calc c₀ * (2 * m : ℝ) ≤ (1 / 2) * (2 * m : ℝ) :=
          mul_le_mul_of_nonneg_right hc₀_le_half h2m_pos.le
      _ = (m : ℝ) := by ring
  have hr₀_le_2m : r₀ ≤ 2 * m := by omega
  let s₀ : ℝ := ((2 * m - r₀ : ℕ) : ℝ) / (2 * m : ℝ)
  have hs₀_eq : s₀ = 1 - (r₀ : ℝ) / (2 * m : ℝ) := by
    dsimp only [s₀]
    rw [Nat.cast_sub hr₀_le_2m, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self h2m_pos.ne']
  have hs₀_ge_half : (1 / 2 : ℝ) ≤ s₀ := by
    rw [hs₀_eq]
    have hdiv : (r₀ : ℝ) / (2 * m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2m_pos]
      have : (r₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr₀_le_m
      linarith
    linarith
  have hs₀_le_sub : s₀ ≤ 1 - c₀ / 2 := by
    rw [hs₀_eq]
    have hdiv : c₀ / 2 ≤ (r₀ : ℝ) / (2 * m : ℝ) := by
      rw [le_div_iff₀ h2m_pos]
      have h1 : (2 : ℝ) < (c₀ / 2) * (2 * m : ℝ) := by
        have := mul_lt_mul_of_pos_left h2m_gt_4divc hc₀_pos
        rw [mul_div_cancel₀ _ hc₀_pos.ne'] at this
        linarith
      linarith
    linarith
  have hs₀_0 : 0 ≤ s₀ := by linarith
  have hs₀_1 : s₀ ≤ 1 := by linarith
  have hPhi_le :
      μ * s₀ ^ 2 - ∑' j : ℕ, (j : ℝ) * (p j).toReal * s₀ ^ j ≤ -(4 * γ) := by
    have hpgf := not_supercritical_pgf_bound p hmean hp1 hnsup hs₀_0 hs₀_1
    have h1ms : c₀ / 2 ≤ 1 - s₀ := by linarith
    have hsq : (c₀ / 2) ^ 2 ≤ (1 - s₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1ms 2
    have hmul : (1 / 2) * (c₀ / 2) ^ 2 * p1 ≤ s₀ * (1 - s₀) ^ 2 * p1 := by
      have h1 : (1 / 2) * (c₀ / 2) ^ 2 ≤ s₀ * (1 - s₀) ^ 2 :=
        mul_le_mul hs₀_ge_half hsq (by positivity) hs₀_0
      exact mul_le_mul_of_nonneg_right h1 hp1_pos.le
    have h4γ : 4 * γ ≤ (1 / 2) * (c₀ / 2) ^ 2 * p1 := by
      dsimp only [γ]; nlinarith [sq_nonneg (c₀ / 2), hp1_pos]
    dsimp only [μ, p1] at hpgf hmul h4γ ⊢
    linarith
  have h2r₀_lt : 2 * ((r₀ : ℝ) + 1) < ε * n := by
    have hr₀_ub : (r₀ : ℝ) ≤ (ε / 8) * n := by
      calc (r₀ : ℝ) ≤ c₀ * (2 * m : ℝ) := hr₀_le_real
        _ ≤ (ε / (16 * μ)) * (2 * μ * n) :=
            mul_le_mul hc₀_le_eps h2m_ub.le h2m_pos.le (by positivity)
        _ = (ε / 8) * n := by field_simp; ring
    linarith
  have hv₀_bound : ∀ v₀ : V,
      @configProb V _ _ d
        (fun C ↦
          ε * n ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀)
            (Classical.decPred _) univ) : ℝ))
        (Classical.decPred _) < ε * δ := by
    intro v₀
    let Pv : Configuration d → Prop := fun C ↦
      ε * n ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀) (Classical.decPred _) univ) : ℝ)
    let Bad : StubOrder d m → Prop := fun ord ↦
      ∃ r ≤ 2 * m,
        γ ≤ |(unpertActive v₀ ord r : ℝ) / n -
          (μ * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
            ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)|
    have himp : ∀ ord : StubOrder d m, Pv (configOfOrd hm v₀ ord) → Bad ord := by
      intro ord hPv
      have hcard_gt1 :
          1 < #(@Finset.filter _ ((configOfOrd hm v₀ ord).toSimpleGraph.Reachable v₀)
            (Classical.decPred _) univ) := by
        have h1 : (1 : ℝ) <
            (#(@Finset.filter _ ((configOfOrd hm v₀ ord).toSimpleGraph.Reachable v₀)
              (Classical.decPred _) univ) : ℝ) := by linarith
        exact_mod_cast h1
      have hv₀ : 0 < d v₀ := deg_pos_of_one_lt_card_reachable (configOfOrd hm v₀ ord) v₀ hcard_gt1
      obtain ⟨v₁, hv₁, _, hinit⟩ := initState_of_pos d v₀ ⟨v₀, hv₀⟩
      have hact0 : (runExplore d v₀ ord 0).inHand.isSome := by
        rw [runExplore_zero, hinit]; simp
      have hsome := firstCompEndFrom_isSome v₀ ord (by omega : 0 < 2 * m) hact0
      obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.mp hsome
      have ⟨_, hce, hfirst⟩ := (firstCompEndFrom_eq_some_iff v₀ ord 0 r₁).mp hr₁
      have hfirst' : ∀ u < r₁.val, ¬ isCompEnd v₀ ord u := fun u hu ↦ hfirst u (Nat.zero_le u) hu
      have ⟨hreach_iff, hcard_awake⟩ :=
        first_comp_subset_of_compEnd hm v₀ ord hv₀ r₁.isLt hce hfirst'
      have hfilter_eq :
          @Finset.filter _ ((configOfOrd hm v₀ ord).toSimpleGraph.Reachable v₀)
            (Classical.decPred _) univ = awakeMid v₀ ord r₁.val := by
        ext w
        simp only [mem_filter, mem_univ, true_and]
        exact hreach_iff w
      have hcard_le_2r₁ :
          #(@Finset.filter _ ((configOfOrd hm v₀ ord).toSimpleGraph.Reachable v₀)
            (Classical.decPred _) univ) ≤ 2 * (r₁.val + 1) := by
        rw [hfilter_eq]
        exact hcard_awake.trans (two_mul_sub_nRem_le hm v₀ ord (r₁.val + 1))
      have hr₀_lt_r₁ : r₀ < r₁.val := by
        have h1 : ε * n ≤ 2 * ((r₁.val : ℝ) + 1) := by
          have h2 :
              (#(@Finset.filter _ ((configOfOrd hm v₀ ord).toSimpleGraph.Reachable v₀)
                (Classical.decPred _) univ) : ℝ) ≤ 2 * ((r₁.val : ℝ) + 1) := by
            exact_mod_cast hcard_le_2r₁
          linarith
        have h2 : (r₀ : ℝ) < (r₁.val : ℝ) := by linarith
        exact_mod_cast h2
      have hno : ∀ u < r₀, ¬ isCompEnd v₀ ord u :=
        fun u hu ↦ hfirst' u (lt_trans hu hr₀_lt_r₁)
      have hexcess : excessStubs v₀ ord r₀ ≤ maxDeg d :=
        excessStubs_first_comp v₀ ord hr₀_le_2m hno
      have hact_eq : (activeCount (runExplore d v₀ ord r₀) : ℤ) =
          unpertActive v₀ ord r₀ + (excessStubs v₀ ord r₀ : ℤ) :=
        active_eq_unpertActive_add_excess v₀ ord hr₀_le_2m
      have hunpert_lb : -(maxDeg d : ℝ) ≤ (unpertActive v₀ ord r₀ : ℝ) := by
        have h1 : -(maxDeg d : ℤ) ≤ unpertActive v₀ ord r₀ := by omega
        exact_mod_cast h1
      have hunpert_div_gt : -γ < (unpertActive v₀ ord r₀ : ℝ) / n := by
        have hdiv : -((maxDeg d : ℝ) / n) ≤ (unpertActive v₀ ord r₀ : ℝ) / n := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hunpert_lb hn_pos.le
        have hmax_lt : (maxDeg d : ℝ) / n < γ := hmax.trans_le hη_le_γ
        linarith
      refine ⟨r₀, hr₀_le_2m, ?_⟩
      have hdiff : γ ≤ (unpertActive v₀ ord r₀ : ℝ) / n -
          (μ * s₀ ^ 2 - ∑' j : ℕ, (j : ℝ) * (p j).toReal * s₀ ^ j) := by
        linarith
      exact hdiff.trans (le_abs_self _)
    have hprob_eq : @configProb V _ _ d Pv (Classical.decPred _) =
        ordProb (d := d) (m := m) (fun ord ↦ Pv (configOfOrd hm v₀ ord)) := by
      have h := ordProb_configOfOrd hm v₀ Pv
      rw [← h]
    have hmono : ordProb (d := d) (m := m) (fun ord ↦ Pv (configOfOrd hm v₀ ord)) ≤
        ordProb (d := d) (m := m) Bad := ordProb_mono himp
    have hunif_lt : ordProb (d := d) (m := m) Bad < ε * δ :=
      hunif hN₁ hm (fun j hj ↦ (hdeg j hj).trans_le hη_le₁)
        (hsum.trans_le hη_le₁) (hmax.trans_le hη_le₁) v₀
    linarith
  have havg := configProb_exists_comp_ge_le_avg hm (mul_pos hε hn_pos)
  have hV_nonempty : (univ : Finset V).Nonempty := by
    have : 0 < Fintype.card V := by omega
    exact Fintype.card_pos_iff.mp this |>.elim fun v ↦ ⟨v, mem_univ v⟩
  have hsum_lt : (∑ v₀ : V,
      @configProb V _ _ d
        (fun C ↦
          ε * n ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀)
            (Classical.decPred _) univ) : ℝ))
        (Classical.decPred _)) < n * (ε * δ) := by
    calc (∑ v₀ : V,
          @configProb V _ _ d
            (fun C ↦
              ε * n ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀)
                (Classical.decPred _) univ) : ℝ))
            (Classical.decPred _))
        < ∑ _v₀ : V, (ε * δ) := sum_lt_sum_of_nonempty hV_nonempty fun v₀ _ ↦ hv₀_bound v₀
      _ = n * (ε * δ) := by simp [n]
  calc @configProb V _ _ d
        (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
          ε * n ≤ (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ))
        (Classical.decPred _)
      ≤ (∑ v₀ : V,
          @configProb V _ _ d
            (fun C ↦
              ε * n ≤ (#(@Finset.filter _ (C.toSimpleGraph.Reachable v₀)
                (Classical.decPred _) univ) : ℝ))
            (Classical.decPred _)) / (ε * n) := havg
    _ < (n * (ε * δ)) / (ε * n) := div_lt_div_of_pos_right hsum_lt (mul_pos hε hn_pos)
    _ = δ := by field_simp

/-! ### 4. Eventual Finite-Index Reindexing and Maximum-Degree Vanishing -/

/-- Any sequence of finite degree sequences $(V_n, d_n)$ whose size diverges, whose total degree
sum is eventually even, whose empirical degree proportions converge pointwise to a finite-mean
distribution $p$, and whose empirical mean degree converges to $\sum_j j p(j)$ eventually admits
a canonical reindexing onto $\mathrm{Fin}\,|V_n|$ satisfying all finite-sample approximation
hypotheses (including $\max d_n / |V_n| < \eta$). -/
theorem eventually_regular_fin_approx {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ}
    (hcard : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (heven : ∀ᶠ n in Filter.atTop, Even (degreeSequenceSum (d n)))
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hprop : ∀ j : ℕ, Filter.Tendsto
      (fun n ↦ (#(univ.filter (d n · = j)) : ℝ) / (Fintype.card (V n) : ℝ))
      Filter.atTop (nhds (p j).toReal))
    (hsum : Filter.Tendsto
      (fun n ↦ (degreeSequenceSum (d n) : ℝ) / (Fintype.card (V n) : ℝ))
      Filter.atTop (nhds (∑' j : ℕ, (j : ℝ) * (p j).toReal)))
    (M : ℕ) {η : ℝ} (hη : 0 < η) (N₀ : ℕ) :
    ∀ᶠ n in Filter.atTop, ∃ (e : V n ≃ Fin (Fintype.card (V n))) (m : ℕ),
      let d' := d n ∘ e.symm
      max N₀ 1 ≤ Fintype.card (V n) ∧ degreeSequenceSum d' = 2 * m ∧
      (∀ j < M, |(#(univ.filter (d' · = j)) : ℝ) / (Fintype.card (V n) : ℝ) - (p j).toReal| < η) ∧
      |(degreeSequenceSum d' : ℝ) / (Fintype.card (V n) : ℝ) -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal| < η ∧ (maxDeg d' : ℝ) / (Fintype.card (V n) : ℝ) < η := by
  classical
  obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.mp hmean.hasSum.tendsto_sum_nat)
    (η / 2) (half_pos hη)).exists
  rw [Real.dist_eq] at hK
  have htl : (∑' j : ℕ, (j : ℝ) * (p j).toReal) - ∑ j ∈ range K, (j : ℝ) * (p j).toReal < η := by
    linarith [(abs_lt.mp hK).1]
  have hsum_range : Filter.Tendsto (fun n ↦ ∑ j ∈ range K,
      (j : ℝ) * ((#(univ.filter (d n · = j)) : ℝ) / (Fintype.card (V n) : ℝ)))
      Filter.atTop (nhds (∑ j ∈ range K, (j : ℝ) * (p j).toReal)) := by
    have haux : ∀ s : Finset ℕ, Filter.Tendsto (fun n ↦ ∑ j ∈ s,
        (j : ℝ) * ((#(univ.filter (d n · = j)) : ℝ) / (Fintype.card (V n) : ℝ)))
        Filter.atTop (nhds (∑ j ∈ s, (j : ℝ) * (p j).toReal)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [sum_insert ha]; exact ((hprop a).const_mul (a : ℝ)).add ih
    exact haux (range K)
  have htt := hsum.sub hsum_range
  have hdeg_ev := (Filter.eventually_all_finset (range M)).mpr fun j _ ↦ by
    filter_upwards [(Metric.tendsto_nhds.mp (hprop j)) η hη] with n hn
    simpa [Real.dist_eq] using hn
  filter_upwards [hcard.eventually (Filter.eventually_ge_atTop (max (max N₀ 1)
      (Nat.ceil ((K : ℝ) / η) + 1))), heven, hdeg_ev,
    (Metric.tendsto_nhds.mp hsum) η hη, htt.eventually (gt_mem_nhds htl)] with n
    hcard_n ⟨m, hm⟩ hdeg_n hsum_n htail
  have hV1 : 1 ≤ Fintype.card (V n) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcard_n
  have hVpos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := Nat.cast_pos.mpr hV1
  have hKlt : (K : ℝ) < η * (Fintype.card (V n) : ℝ) := by
    have h1 : (K : ℝ) / η < (Fintype.card (V n) : ℝ) := (Nat.le_ceil _).trans_lt (by
      exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hcard_n))
    rwa [div_lt_iff₀ hη, mul_comm] at h1
  have hmax : (maxDeg (d n) : ℝ) / (Fintype.card (V n) : ℝ) < η := by
    rw [div_lt_iff₀ hVpos]
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup univ
      (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hV1)) (d n)
    rw [maxDeg_def, hv]; by_cases hdv : d n v < K; · exact (Nat.cast_lt.mpr hdv).trans hKlt
    have hlt_sum : ∑ w ∈ univ.filter (d n · < K), d n w =
        ∑ j ∈ range K, j * #(univ.filter (d n · = j)) := by
      rw [← sum_fiberwise_of_maps_to (g := d n) (t := range K)
        (fun _ hw ↦ mem_range.mpr (mem_filter.mp hw).2)]
      refine sum_congr rfl fun j hj ↦ ?_
      have hf : (univ.filter (d n · < K)).filter (d n · = j) = univ.filter (d n · = j) := by
        ext w; simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨h ▸ mem_range.mp hj, h⟩⟩
      rw [hf, sum_congr rfl (fun _ hw ↦ (mem_filter.mp hw).2), sum_const, smul_eq_mul, mul_comm]
    have hle : (d n v : ℝ) + ∑ j ∈ range K, (j : ℝ) * (#(univ.filter (d n · = j)) : ℝ) ≤
        (degreeSequenceSum (d n) : ℝ) := by
      exact_mod_cast
        (show d n v + ∑ j ∈ range K, j * #(univ.filter (d n · = j)) ≤ degreeSequenceSum (d n) by
          rw [← hlt_sum, ← sum_insert (by simp [hdv] : v ∉ univ.filter (d n · < K)),
            degreeSequenceSum_def]; exact sum_le_sum_of_subset (subset_univ _))
    simp_rw [← mul_div_assoc, ← sum_div, ← sub_div, div_lt_iff₀ hVpos] at htail; linarith
  have e : V n ≃ Fin (Fintype.card (V n)) := Fintype.equivFin (V n); let d' := d n ∘ e.symm
  have hsum_e : degreeSequenceSum d' = degreeSequenceSum (d n) := by
    rw [degreeSequenceSum_def, degreeSequenceSum_def]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hdeg_e (j : ℕ) : #(univ.filter (d' · = j)) = #(univ.filter (d n · = j)) :=
    card_bij (fun i _ ↦ e.symm i) (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun v h ↦ ⟨e v, mem_filter.mpr
        ⟨mem_univ _, by simpa [d'] using (mem_filter.mp h).2⟩, e.symm_apply_apply v⟩)
  have hmax_e : maxDeg d' = maxDeg (d n) :=
    le_antisymm ((maxDeg_le_iff _ _).mpr fun i ↦ le_maxDeg (d n) (e.symm i))
      ((maxDeg_le_iff _ _).mpr fun v ↦ by simpa [d'] using le_maxDeg d' (e v))
  exact ⟨e, m, le_trans (le_max_left _ _) hcard_n, by rw [hsum_e, hm]; ring,
    fun j hj ↦ by rw [hdeg_e]; exact hdeg_n j (mem_range.mpr hj),
    by rw [hsum_e]; simpa [Real.dist_eq] using hsum_n, by rw [hmax_e]; exact hmax⟩

end PaperLib.ProbabilityTheory.ConfigurationModel
