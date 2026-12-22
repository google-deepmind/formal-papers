/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Chains, Chain Mixing, Average Shadowing, and Almost Specification

Discrete-time chains, chain mixing, pseudo-orbits, shadowing, average shadowing (ASP), asymptotic
average shadowing (AASP), and almost specification on pseudometric spaces, together with Cesàro,
Markov, uniform-continuity, and stagewise Cesàro approximation lemmas, proved under standard Lean
axioms.

## Main declarations

- `PaperLib.Dynamics.IsDeltaChain`, `PaperLib.Dynamics.IsFiniteDeltaChain`,
  `PaperLib.Dynamics.IsFiniteDeltaChain.append`, `PaperLib.Dynamics.IsChainMixing`,
  `PaperLib.Dynamics.IsDeltaPseudoOrbit`, `PaperLib.Dynamics.HasShadowing`,
  `PaperLib.Dynamics.IsDeltaAvgPseudoOrbit`,
  `PaperLib.Dynamics.IsDeltaPseudoOrbit.isDeltaAvgPseudoOrbit`,
  `PaperLib.Dynamics.HasAvgShadowing`, `PaperLib.Dynamics.IsAsymptoticAvgPseudoOrbit`,
  `PaperLib.Dynamics.HasAsymptoticAvgShadowing`, `PaperLib.Dynamics.HasAlmostSpecification`.
- `PaperLib.Dynamics.avg_dist_nonneg`, `PaperLib.Dynamics.avg_dist_le_diam`,
  `PaperLib.Dynamics.avg_dist_isBoundedUnder`,
  `PaperLib.Dynamics.markov_filter_card_mul_le_sum`,
  `PaperLib.Dynamics.avg_dist_lt_of_bad_ratio`,
  `PaperLib.Dynamics.avg_dist_lt_of_uniformContinuous`,
  `PaperLib.Dynamics.tendsto_cesaro_of_uniformContinuous`,
  `PaperLib.Dynamics.exists_delta_iterate_lt_of_compact`,
  `PaperLib.Dynamics.exists_stage_cesaro_tendsto_zero`.

## References

- M. L. Blank, *Metric properties of ε-trajectories of dynamical systems with stochastic
  behaviour*, Ergodic Theory and Dynamical Systems (1988), DOI:10.1017/s014338570000451x.
- R. Gu, *The asymptotic average shadowing property and transitivity*, Nonlinear Analysis (2007),
  DOI:10.1016/j.na.2006.07.040.
- M. Kulczycki, D. Kwietniak, and P. Oprocha, *On almost specification and average shadowing
  properties*, Fundamenta Mathematicae (2014), DOI:10.4064/fm224-3-4.
- C.-E. Pfister and W. G. Sullivan, *Large deviations estimates for dynamical systems without the
  specification property. Application to the β-shifts*, Nonlinearity (2005),
  DOI:10.1088/0951-7715/18/1/013.
* Zhengyu Yin, *Finite type as fundamental objects even non-single-valued and non-continuous*,
  arXiv:2412.11675 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter
open scoped Topology

/-! ### Chains and chain mixing -/

section ChainsAndMixing

variable {X : Type*} [PseudoMetricSpace X]

/-- A bi-infinite sequence `x : ℤ → X` is a `δ`-chain for `T : X → X` if
`dist (T (x k)) (x (k + 1)) ≤ δ` for every `k : ℤ`. -/
@[expose]
def IsDeltaChain (T : X → X) (δ : ℝ) (x : ℤ → X) : Prop :=
  ∀ k : ℤ, dist (T (x k)) (x (k + 1)) ≤ δ

lemma isDeltaChain_iff {T : X → X} {δ : ℝ} {x : ℤ → X} :
    IsDeltaChain T δ x ↔ ∀ k : ℤ, dist (T (x k)) (x (k + 1)) ≤ δ := Iff.rfl

/-- A sequence `x : ℕ → X` is a finite `δ`-chain of length `M` for `T : X → X` if
`dist (T (x k)) (x (k + 1)) ≤ δ` for all `k < M`. -/
@[expose]
def IsFiniteDeltaChain (T : X → X) (δ : ℝ) (M : ℕ) (x : ℕ → X) : Prop :=
  ∀ k < M, dist (T (x k)) (x (k + 1)) ≤ δ

lemma isFiniteDeltaChain_iff {T : X → X} {δ : ℝ} {M : ℕ} {x : ℕ → X} :
    IsFiniteDeltaChain T δ M x ↔ ∀ k < M, dist (T (x k)) (x (k + 1)) ≤ δ := Iff.rfl

@[simp]
lemma isFiniteDeltaChain_zero {T : X → X} {δ : ℝ} {x : ℕ → X} :
    IsFiniteDeltaChain T δ 0 x := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Shifting a bi-infinite `δ`-chain to `ℕ` yields a finite `δ`-chain of any length `M`. -/
lemma IsDeltaChain.isFiniteDeltaChain {T : X → X} {δ : ℝ} {x : ℤ → X}
    (hx : IsDeltaChain T δ x) (m : ℤ) (M : ℕ) :
    IsFiniteDeltaChain T δ M (fun k ↦ x (m + k)) := fun k _ ↦ by
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hx (m + k)

/-- Concatenating two finite `δ`-chains `z₁` of length `m₁` and `z₂` of length `m₂` with
`z₁ m₁ = z₂ 0` produces a finite `δ`-chain of length `m₁ + m₂` from `z₁ 0` to `z₂ m₂`. -/
lemma IsFiniteDeltaChain.append {T : X → X} {δ : ℝ} {m₁ m₂ : ℕ} {z₁ z₂ : ℕ → X}
    (h₁ : IsFiniteDeltaChain T δ m₁ z₁) (h₂ : IsFiniteDeltaChain T δ m₂ z₂)
    (hjoin : z₁ m₁ = z₂ 0) :
    let z : ℕ → X := fun k ↦ if k ≤ m₁ then z₁ k else z₂ (k - m₁)
    z 0 = z₁ 0 ∧ z (m₁ + m₂) = z₂ m₂ ∧ IsFiniteDeltaChain T δ (m₁ + m₂) z := by
  intro z
  refine ⟨ite_eq_left (Nat.zero_le m₁), ?_, fun k hk ↦ ?_⟩
  · by_cases hm₂ : m₂ = 0
    · subst hm₂; simp [z, hjoin]
    · simp only [z, ite_eq_right (show ¬m₁ + m₂ ≤ m₁ by omega), Nat.add_sub_cancel_left]
  · by_cases hk1 : k < m₁
    · simp only [z, ite_eq_left (show k ≤ m₁ by omega), ite_eq_left (show k + 1 ≤ m₁ by omega)]
      exact h₁ k hk1
    · have hzk : z k = z₂ (k - m₁) := by
        by_cases heq : k = m₁
        · subst heq; simp only [z, ite_eq_left le_rfl, Nat.sub_self, hjoin]
        · exact ite_eq_right (show ¬k ≤ m₁ by omega)
      have hzk1 : z (k + 1) = z₂ (k - m₁ + 1) := by
        rw [show z (k + 1) = z₂ (k + 1 - m₁) from ite_eq_right (show ¬k + 1 ≤ m₁ by omega)]
        congr 1; omega
      rw [hzk, hzk1]
      exact h₂ (k - m₁) (by omega)

/-- Chain mixing for `T : X → X`: for every `δ > 0` there exists `M ≥ 1` such that any two points
`x, y : X` are joined by a finite `δ`-chain of every length `n ≥ M`. -/
@[expose]
def IsChainMixing (T : X → X) : Prop :=
  ∀ δ > 0, ∃ M ≥ 1, ∀ x y : X, ∀ n ≥ M, ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ IsFiniteDeltaChain T δ n z

lemma isChainMixing_iff {T : X → X} :
    IsChainMixing T ↔ ∀ δ > 0, ∃ M ≥ 1, ∀ x y : X, ∀ n ≥ M,
      ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ IsFiniteDeltaChain T δ n z := Iff.rfl

end ChainsAndMixing

/-! ### Pseudo-orbits, average shadowing, asymptotic average shadowing, and almost specification -/

section ShadowingDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `x : ℕ → X` is a `δ`-pseudo-orbit for `T : X → X` if
`dist (T (x j)) (x (j + 1)) < δ` for all `j : ℕ`. -/
@[expose]
def IsDeltaPseudoOrbit (T : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∀ j : ℕ, dist (T (x j)) (x (j + 1)) < δ

lemma isDeltaPseudoOrbit_iff {T : X → X} {δ : ℝ} {x : ℕ → X} :
    IsDeltaPseudoOrbit T δ x ↔ ∀ j : ℕ, dist (T (x j)) (x (j + 1)) < δ := Iff.rfl

/-- The shadowing property (pseudo-orbit tracing property) for `T : X → X`. -/
@[expose]
def HasShadowing (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit T δ x →
    ∃ z : X, ∀ j : ℕ, dist (T^[j] z) (x j) < ε

lemma hasShadowing_iff {T : X → X} :
    HasShadowing T ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit T δ x →
      ∃ z : X, ∀ j : ℕ, dist (T^[j] z) (x j) < ε := Iff.rfl

/-- A sequence `x : ℕ → X` is a `δ`-average pseudo-orbit for `T : X → X` if there exists `N ≥ 1`
such that every window of length `n ≥ N` has average step error strictly less than `δ`. -/
@[expose]
def IsDeltaAvgPseudoOrbit (T : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∃ N ≥ 1, ∀ n ≥ N, ∀ k : ℕ,
    ((∑ j ∈ Finset.range n, dist (T (x (j + k))) (x (j + k + 1))) / (n : ℝ)) < δ

lemma isDeltaAvgPseudoOrbit_iff {T : X → X} {δ : ℝ} {x : ℕ → X} :
    IsDeltaAvgPseudoOrbit T δ x ↔ ∃ N ≥ 1, ∀ n ≥ N, ∀ k : ℕ,
      ((∑ j ∈ Finset.range n, dist (T (x (j + k))) (x (j + k + 1))) / (n : ℝ)) < δ := Iff.rfl

/-- Every `δ`-pseudo-orbit is a `δ`-average pseudo-orbit with threshold `N = 1`. -/
theorem IsDeltaPseudoOrbit.isDeltaAvgPseudoOrbit {T : X → X} {δ : ℝ} {x : ℕ → X}
    (hx : IsDeltaPseudoOrbit T δ x) : IsDeltaAvgPseudoOrbit T δ x := by
  refine ⟨1, le_rfl, fun n hn k ↦ ?_⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
  calc ∑ j ∈ Finset.range n, dist (T (x (j + k))) (x (j + k + 1))
      < ∑ _j ∈ Finset.range n, δ :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j _ ↦ hx (j + k)
    _ = δ * n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- The average shadowing property (ASP) for `T : X → X`: for every `ε > 0`, there exists `δ > 0`
such that every `δ`-average pseudo-orbit `x` admits a point `z : X` whose Cesàro tracking error
averages are bounded above along `atTop` with `limsup` strictly less than `ε`. -/
@[expose]
def HasAvgShadowing (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaAvgPseudoOrbit T δ x →
    ∃ z : X,
      atTop.IsBoundedUnder (· ≤ ·)
        (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ)) ∧
      limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ))
        atTop < ε

lemma hasAvgShadowing_iff {T : X → X} :
    HasAvgShadowing T ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaAvgPseudoOrbit T δ x →
      ∃ z : X,
        atTop.IsBoundedUnder (· ≤ ·)
          (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ)) ∧
        limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ))
          atTop < ε :=
  Iff.rfl

/-- A sequence `x : ℕ → X` is an asymptotic average pseudo-orbit for `T : X → X` if its Cesaro
mean one-step defect tends to `0`. -/
@[expose]
def IsAsymptoticAvgPseudoOrbit (T : X → X) (x : ℕ → X) : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T (x j)) (x (j + 1))) / (n : ℝ)) atTop (𝓝 0)

lemma isAsymptoticAvgPseudoOrbit_iff {T : X → X} {x : ℕ → X} :
    IsAsymptoticAvgPseudoOrbit T x ↔ Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T (x j)) (x (j + 1))) / (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- The asymptotic average shadowing property (AASP) for `T : X → X`. -/
@[expose]
def HasAsymptoticAvgShadowing (T : X → X) : Prop :=
  ∀ x : ℕ → X, IsAsymptoticAvgPseudoOrbit T x →
    ∃ z : X, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ))
      atTop (𝓝 0)

lemma hasAsymptoticAvgShadowing_iff {T : X → X} :
    HasAsymptoticAvgShadowing T ↔ ∀ x : ℕ → X, IsAsymptoticAvgPseudoOrbit T x → ∃ z : X,
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] z) (x j)) / (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- The almost specification property (Pfister–Sullivan) for `T : X → X`: existence of a
sublinear mistake bound `g : ℝ → ℕ → ℕ` and minimum block length `N : ℝ → ℕ` such that any
finite sequence of orbit segments of lengths `n j ≥ N (εv j)` can be shadowed consecutively by a
single orbit up to at most `g (εv j) (n j)` mistakes in each block. -/
@[expose]
def HasAlmostSpecification (T : X → X) : Prop :=
  ∃ g : ℝ → ℕ → ℕ, (∀ ε > 0, Tendsto (fun n : ℕ ↦ (g ε n : ℝ) / (n : ℝ)) atTop (𝓝 0)) ∧
    ∃ N : ℝ → ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (εv : Fin k → ℝ),
      (∀ j, 0 < εv j) → ∀ (n : Fin k → ℕ), (∀ j, N (εv j) ≤ n j) →
      ∃ y : X, ∀ j : Fin k,
        {r : ℕ | r < n j ∧
          εv j ≤ dist (T^[r] (T^[∑ i : Fin j.val, n ⟨i.val, by omega⟩] y))
            (T^[r] (x j))}.ncard ≤ g (εv j) (n j)

lemma hasAlmostSpecification_iff {T : X → X} :
    HasAlmostSpecification T ↔
      ∃ g : ℝ → ℕ → ℕ, (∀ ε > 0, Tendsto (fun n : ℕ ↦ (g ε n : ℝ) / (n : ℝ)) atTop (𝓝 0)) ∧
        ∃ N : ℝ → ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (εv : Fin k → ℝ),
          (∀ j, 0 < εv j) → ∀ (n : Fin k → ℕ), (∀ j, N (εv j) ≤ n j) →
          ∃ y : X, ∀ j : Fin k,
            {r : ℕ | r < n j ∧
              εv j ≤ dist (T^[r] (T^[∑ i : Fin j.val, n ⟨i.val, by omega⟩] y))
                (T^[r] (x j))}.ncard ≤ g (εv j) (n j) :=
  Iff.rfl

end ShadowingDefs

example :
    ¬ (atTop.IsBoundedUnder (· ≤ ·)
          (fun n : ℕ ↦
            (∑ j ∈ Finset.range n,
              dist ((fun y : ℝ ↦ 2 * y)^[j] 1) ((fun _ : ℕ ↦ (0 : ℝ)) j)) / (n : ℝ)) ∧
        limsup
          (fun n : ℕ ↦
            (∑ j ∈ Finset.range n,
              dist ((fun y : ℝ ↦ 2 * y)^[j] 1) ((fun _ : ℕ ↦ (0 : ℝ)) j)) / (n : ℝ))
          atTop < 1) := by
  rintro ⟨⟨B, hB⟩, _⟩
  rw [eventually_map, eventually_atTop] at hB
  obtain ⟨N, hN⟩ := hB
  have hpow : ∀ j : ℕ, ((fun y : ℝ ↦ 2 * y)^[j] 1) = (2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have hquad : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hstep : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (pow_succ' 4 k).symm)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * B) (N : ℝ))
  have hkB : 2 * B < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkN : N ≤ 2 * k + 1 := by
    have hkN_real : (N : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hNk : N < k := Nat.cast_lt.mp hkN_real
    omega
  have hle := hN (2 * k + 1) hkN
  have hmem : 2 * k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  have hterm : (4 : ℝ) ^ k ≤
      ∑ j ∈ Finset.range (2 * k + 1),
        dist ((fun y : ℝ ↦ 2 * y)^[j] 1) ((fun _ : ℕ ↦ (0 : ℝ)) j) := by
    have h2k :
        dist ((fun y : ℝ ↦ 2 * y)^[2 * k] 1) ((fun _ : ℕ ↦ (0 : ℝ)) (2 * k)) =
          (4 : ℝ) ^ k := by
      rw [hpow (2 * k), Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ 2) ^ k := pow_mul 2 2 k
        _ = (4 : ℝ) ^ k := by norm_num
    exact h2k.symm.trans_le (Finset.single_le_sum
      (f := fun j ↦ dist ((fun y : ℝ ↦ 2 * y)^[j] 1) ((fun _ : ℕ ↦ (0 : ℝ)) j))
      (fun _ _ ↦ dist_nonneg) hmem)
  have hdiv : B <
      (∑ j ∈ Finset.range (2 * k + 1),
        dist ((fun y : ℝ ↦ 2 * y)^[j] 1) ((fun _ : ℕ ↦ (0 : ℝ)) j)) /
        ((2 * k + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hpos]
    have hk1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range (2 * k + 1),
          dist ((fun y : ℝ ↦ 2 * y)^[j] 1) ((fun _ : ℕ ↦ (0 : ℝ)) j) :=
      (hquad k).trans hterm
    have hpos_prod : 0 < ((k : ℝ) - 2 * B) * (2 * (k : ℝ) + 1) :=
      mul_pos (by linarith) (by positivity)
    have hmul : B * ((2 * k + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact hmul.trans_le hk1
  linarith

/-! ### Cesaro and uniform-continuity helpers -/

section Helpers


/-- Nonnegativity of finite-horizon Cesàro distance averages. -/
lemma avg_dist_nonneg {X : Type*} [PseudoMetricSpace X] (u v : ℕ → X) (n : ℕ) :
    0 ≤ (∑ j ∈ Finset.range n, dist (u j) (v j)) / (n : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n)

private lemma avg_dist_le_diam_of_mem {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : Bornology.IsBounded s) (u v : ℕ → X) (hu : ∀ j, u j ∈ s) (hv : ∀ j, v j ∈ s) (n : ℕ) :
    (∑ j ∈ Finset.range n, dist (u j) (v j)) / (n : ℝ) ≤ Metric.diam s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Metric.diam_nonneg
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    calc ∑ j ∈ Finset.range n, dist (u j) (v j)
        ≤ ∑ _j ∈ Finset.range n, Metric.diam s :=
          Finset.sum_le_sum fun j _ ↦ Metric.dist_le_diam_of_mem hs (hu j) (hv j)
      _ = Metric.diam s * n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Finite-horizon Cesàro distance averages are bounded above by `Metric.diam Set.univ` on any
bounded pseudometric space. -/
lemma avg_dist_le_diam {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (u v : ℕ → X) (n : ℕ) :
    (∑ j ∈ Finset.range n, dist (u j) (v j)) / (n : ℝ) ≤ Metric.diam (Set.univ : Set X) :=
  avg_dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) u v
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) n

/-- Finite-horizon Cesàro distance averages are bounded above along `atTop` on any bounded
pseudometric space. -/
lemma avg_dist_isBoundedUnder {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (u v : ℕ → X) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (u j) (v j)) / (n : ℝ)) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), avg_dist_le_diam u v⟩

/-- Markov inequality on `Finset.range n` for a nonnegative sequence `u : ℕ → ℝ`. -/
lemma markov_filter_card_mul_le_sum {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (δ : ℝ) (n : ℕ)
    [DecidablePred (fun j ↦ δ ≤ u j)] :
    (((Finset.range n).filter (fun j ↦ δ ≤ u j)).card : ℝ) * δ ≤
      ∑ j ∈ Finset.range n, u j := by
  let s := (Finset.range n).filter (fun j ↦ δ ≤ u j)
  calc (s.card : ℝ) * δ
      = ∑ _j ∈ s, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, u j := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j ∈ Finset.range n, u j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hu j

private lemma sum_dist_bad_set_le {X : Type*} [PseudoMetricSpace X] (u v : ℕ → X)
    (n : ℕ) (bad : Finset ℕ) (D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hbd : ∀ j < n, dist (u j) (v j) ≤ D)
    (hgood : ∀ j < n, j ∉ bad → dist (u j) (v j) ≤ η) :
    ∑ j ∈ Finset.range n, dist (u j) (v j) ≤ (bad.card : ℝ) * D + (n : ℝ) * η := by
  classical
  calc ∑ j ∈ Finset.range n, dist (u j) (v j)
      ≤ ∑ j ∈ Finset.range n, ((if j ∈ bad then D else 0) + η) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        by_cases hm : j ∈ bad
        · rw [ite_eq_left hm]; exact (hbd j hj').trans (le_add_of_nonneg_right hη)
        · rw [ite_eq_right hm, zero_add]; exact hgood j hj' hm
    _ = ((Finset.range n).filter (· ∈ bad)).card * D + (n : ℝ) * η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (bad.card : ℝ) * D + (n : ℝ) * η :=
        add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (Finset.card_le_card fun _ h ↦ (Finset.mem_filter.mp h).2)) hD) le_rfl

/-- Upper bound on a Cesàro distance average obtained by splitting `Finset.range n` into an
exceptional set `bad` of density `≤ r` (where distances are `≤ D`) and its complement (`≤ η`). -/
lemma avg_dist_lt_of_bad_ratio {X : Type*} [PseudoMetricSpace X] (u v : ℕ → X)
    {n : ℕ} (hn : 0 < n) (bad : Finset ℕ) {D η r θ : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hbd : ∀ j < n, dist (u j) (v j) ≤ D) (hgood : ∀ j < n, j ∉ bad → dist (u j) (v j) ≤ η)
    (hr : (bad.card : ℝ) / (n : ℝ) ≤ r) (hθ : r * D + η < θ) :
    (∑ j ∈ Finset.range n, dist (u j) (v j)) / (n : ℝ) < θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum := sum_dist_bad_set_le u v n bad D η hD hη hbd hgood
  have hbad : (bad.card : ℝ) ≤ r * n := (div_le_iff₀ hn_pos).mp hr
  calc (∑ j ∈ Finset.range n, dist (u j) (v j)) / (n : ℝ)
      ≤ ((bad.card : ℝ) * D + (n : ℝ) * η) / (n : ℝ) := div_le_div_of_nonneg_right hsum hn_pos.le
    _ ≤ (r * n * D + (n : ℝ) * η) / (n : ℝ) :=
        div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hbad hD) le_rfl)
          hn_pos.le
    _ = r * D + η := by field_simp [hn_pos.ne']
    _ < θ := hθ

/-- For any uniformly continuous map `φ : Z → X` into a bounded pseudometric space `X` and any
`θ > 0`, there exists `δ > 0` such that any finite-horizon Cesàro average `< δ` maps under `φ`
to a Cesàro average `< θ`. -/
lemma avg_dist_lt_of_uniformContinuous {Z X : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace X] [BoundedSpace X] {φ : Z → X} (hφ : UniformContinuous φ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ (a b : ℕ → Z) (n : ℕ), 0 < n →
      (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ) < δ →
      (∑ j ∈ Finset.range n, dist (φ (a j)) (φ (b j))) / (n : ℝ) < θ := by
  classical
  obtain ⟨δ₀, hδ₀, hmap⟩ := Metric.uniformContinuous_iff.mp hφ (θ / 2) (half_pos hθ)
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  refine ⟨θ * δ₀ / (4 * (D + 1)), by positivity, fun a b n hn_pos havg ↦ ?_⟩
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let bad := (Finset.range n).filter (fun j ↦ δ₀ ≤ dist (a j) (b j))
  have hcard : (bad.card : ℝ) / (n : ℝ) ≤ θ / (4 * (D + 1)) := by
    have hm := (markov_filter_card_mul_le_sum (fun _ ↦ dist_nonneg) δ₀ n).trans
      ((div_lt_iff₀ hn_real).mp havg).le
    rw [div_le_iff₀ hn_real]
    calc (bad.card : ℝ) ≤ ((θ * δ₀ / (4 * (D + 1))) * (n : ℝ)) / δ₀ := (le_div_iff₀ hδ₀).mpr hm
      _ = (θ / (4 * (D + 1))) * (n : ℝ) := by field_simp [hδ₀.ne']
  refine avg_dist_lt_of_bad_ratio (fun j ↦ φ (a j)) (fun j ↦ φ (b j)) hn_pos bad hD
    (half_pos hθ).le
    (fun j _ ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _))
    (fun j hj hnot ↦ (hmap (lt_of_not_ge fun hge ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hge⟩))).le)
    hcard ?_
  have hD1 : D / (D + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc (θ / (4 * (D + 1))) * D + θ / 2
      = (θ / 4) * (D / (D + 1)) + θ / 2 := by field_simp
    _ ≤ (θ / 4) * 1 + θ / 2 := add_le_add (mul_le_mul_of_nonneg_left hD1 (by positivity)) le_rfl
    _ < θ := by linarith

/-- A uniformly continuous map `φ : Z → X` into a bounded pseudometric space preserves Cesàro
convergence to `0` of finite-horizon distance averages. -/
lemma tendsto_cesaro_of_uniformContinuous {Z X : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace X] [BoundedSpace X] {φ : Z → X} (hφ : UniformContinuous φ) {a b : ℕ → Z}
    (h : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (a j) (b j)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (φ (a j)) (φ (b j))) / (n : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := avg_dist_lt_of_uniformContinuous hφ hε
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (avg_dist_nonneg (fun j ↦ φ (a j)) (fun j ↦ φ (b j)) n)]
  have hn' := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg a b n)] at hn'
  exact hmap a b n (by omega) hn'

/-- Uniform continuity of `T` on a compact pseudometric space controls `L`-step pseudo-orbit drift
`dist (T^[r] (x s)) (x (s + r)) < ε` for all `r ≤ L` from single-step errors `< δ`. -/
lemma exists_delta_iterate_lt_of_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ δ > 0, ∀ (x : ℕ → X) (s : ℕ),
      (∀ r < L, dist (T (x (s + r))) (x (s + r + 1)) < δ) →
      ∀ r ≤ L, dist (T^[r] (x s)) (x (s + r)) < ε := by
  induction L generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, fun x s _ r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    simpa only [Function.iterate_zero_apply, add_zero, dist_self] using hε
  | succ L ih =>
    have huc : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous hT
    obtain ⟨η, hη, hmap⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    obtain ⟨δ₀, hδ₀, hprev⟩ := ih (lt_min hη (half_pos hε))
    refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (half_pos hε), fun x s hstep r hr ↦ ?_⟩
    have hprev' : ∀ k ≤ L, dist (T^[k] (x s)) (x (s + k)) < min η (ε / 2) :=
      hprev x s fun k hk ↦ lt_of_lt_of_le (hstep k (Nat.lt_succ_of_lt hk)) (min_le_left _ _)
    by_cases hrL : r ≤ L
    · linarith [hprev' r hrL, min_le_right η (ε / 2)]
    · obtain rfl : r = L + 1 := by omega
      have hL := lt_of_lt_of_le (hprev' L le_rfl) (min_le_left _ _)
      have h1 : dist (T^[L + 1] (x s)) (T (x (s + L))) < ε / 2 := by
        rw [Function.iterate_succ_apply']; exact hmap hL
      have h2 : dist (T (x (s + L))) (x (s + (L + 1))) < ε / 2 := by
        simpa only [add_assoc] using
          lt_of_lt_of_le (hstep L (Nat.lt_succ_self L)) (min_le_right _ _)
      linarith [dist_triangle (T^[L + 1] (x s)) (T (x (s + L))) (x (s + (L + 1)))]

private def stageCount (B : ℕ → ℕ) (need : ℕ → ℕ → ℕ) (m prev : ℕ) : ℕ :=
  max 1 (need m prev / B m + 1)

private def stageStart (B : ℕ → ℕ) (need : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageStart B need m + stageCount B need m (stageStart B need m) * B m

private lemma stageStart_strictMono {B : ℕ → ℕ} {need : ℕ → ℕ → ℕ} (hB : ∀ m, 1 ≤ B m) :
    StrictMono (stageStart B need) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hpos : 0 < stageCount B need m (stageStart B need m) * B m :=
    Nat.mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (hB m)
  change stageStart B need m < stageStart B need m + stageCount B need m (stageStart B need m) * B m
  omega

private lemma need_le_stageStart_succ {B : ℕ → ℕ} {need : ℕ → ℕ → ℕ} (hB : ∀ m, 1 ≤ B m) (m : ℕ) :
    need m (stageStart B need m) ≤ stageStart B need (m + 1) := by
  have hdiv : need m (stageStart B need m) <
      (need m (stageStart B need m) / B m + 1) * B m := by
    have := Nat.div_add_mod (need m (stageStart B need m)) (B m)
    have := Nat.mod_lt (need m (stageStart B need m)) (hB m)
    nlinarith
  have hle : (need m (stageStart B need m) / B m + 1) * B m ≤
      stageCount B need m (stageStart B need m) * B m :=
    Nat.mul_le_mul_right _ (le_max_right _ _)
  change need m (stageStart B need m) ≤
    stageStart B need m + stageCount B need m (stageStart B need m) * B m
  omega

private lemma exists_stage_mem {B : ℕ → ℕ} {need : ℕ → ℕ → ℕ} (hB : ∀ m, 1 ≤ B m) (n : ℕ) :
    ∃ m : ℕ, stageStart B need m ≤ n ∧ n < stageStart B need (m + 1) := by
  classical
  have hmono := stageStart_strictMono (need := need) hB
  have hex : ∃ m : ℕ, n < stageStart B need (m + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩
  have hspec := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero => exact ⟨0, Nat.zero_le n, by simpa only [hfind] using hspec⟩
  | succ m' =>
    have hnot : ¬ n < stageStart B need (m' + 1) :=
      Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self m')
    exact ⟨m' + 1, Nat.le_of_not_lt hnot, by simpa only [hfind] using hspec⟩

private lemma stage_mem_unique {B : ℕ → ℕ} {need : ℕ → ℕ → ℕ} (hB : ∀ m, 1 ≤ B m)
    {n m₁ m₂ : ℕ} (h₁ : stageStart B need m₁ ≤ n ∧ n < stageStart B need (m₁ + 1))
    (h₂ : stageStart B need m₂ ≤ n ∧ n < stageStart B need (m₂ + 1)) : m₁ = m₂ := by
  have hmono := stageStart_strictMono (need := need) hB
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact absurd (lt_of_lt_of_le h₁.2 (hmono.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h₂.1)
  · rfl
  · exact absurd (lt_of_lt_of_le h₂.2 (hmono.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h₁.1)

private lemma cesaro_bad_block_card_le {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : ℕ → X)
    (A N' G L : ℕ) (hL : 1 ≤ L) (δ : ℝ)
    [DecidablePred (fun i ↦ δ ≤ dist (T (x i)) (x (i + 1)))] :
    let B := G + L
    let badSteps := (Finset.range N').filter (fun i ↦ δ ≤ dist (T (x i)) (x (i + 1)))
    let gaps := (Finset.Ico A N').filter (fun j ↦ (j - A) % B < G)
    let bad := badSteps.biUnion (fun i ↦ Finset.Icc (i - L) (i + L)) ∪ Finset.Ico (N' - B) N' ∪ gaps
    bad.card ≤ badSteps.card * (2 * L + 1) + B + (N' / B + 1) * G ∧
      ∀ j ∈ Finset.Ico A N', j ∉ bad →
        let s := A + ((j - A) / B) * B + G
        let r := (j - A) % B - G
        s + r = j ∧ r < L ∧ s + L ≤ N' ∧
          ∀ t < L, dist (T (x (s + t))) (x (s + t + 1)) < δ := by
  intro B badSteps gaps bad
  have hB : 1 ≤ B := by dsimp only [B]; omega
  refine ⟨?_, fun j hj hnot ↦ ?_⟩
  · have h1 : (badSteps.biUnion (fun i ↦ Finset.Icc (i - L) (i + L))).card ≤
        badSteps.card * (2 * L + 1) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul _ _ (2 * L + 1) fun i _ ↦ ?_)
      rw [Nat.card_Icc]; omega
    have h2 : (Finset.Ico (N' - B) N').card ≤ B := by rw [Nat.card_Ico]; omega
    have h3 : gaps.card ≤ (N' / B + 1) * G := by
      rw [← Finset.card_range (N' / B + 1), ← Finset.card_range G, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun j ↦ ((j - A) / B, (j - A) % B)) (fun j hj ↦ ?_)
        fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (by omega))), Finset.mem_range.mpr hj.2⟩)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
        have d1 := Nat.div_add_mod (j₁ - A) B; have d2 := Nat.div_add_mod (j₂ - A) B
        have he1 : (j₁ - A) / B = (j₂ - A) / B := congrArg Prod.fst heq
        have he2 : (j₁ - A) % B = (j₂ - A) % B := congrArg Prod.snd heq
        rw [he1, he2] at d1; omega
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add h1 h2)) h3)
  · rw [Finset.mem_Ico] at hj
    have hgap : ¬ (j - A) % B < G := fun hlt ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hj, hlt⟩))
    have hmod_lt : (j - A) % B < G + L := Nat.mod_lt _ hB
    have hsr : A + (j - A) / B * B + G + ((j - A) % B - G) = j := by
      have := Nat.div_add_mod (j - A) B; rw [mul_comm] at this; omega
    have hsB : A + (j - A) / B * B + (G + L) ≤ N' := by
      by_contra! hgt
      apply hnot
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, hj.2⟩))
      have := Nat.div_add_mod (j - A) B; rw [mul_comm] at this; dsimp only [B] at *; omega
    refine ⟨hsr, by omega, by omega, fun t ht ↦ ?_⟩
    by_contra! hbad_t
    apply hnot
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨A + (j - A) / B * B + G + t, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hbad_t⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))

private lemma badSteps_card_mul_le {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : ℕ → X)
    (N' L : ℕ) {δ ε D : ℝ} [DecidablePred (fun i ↦ δ ≤ dist (T (x i)) (x (i + 1)))]
    (hδ : 0 < δ) (hD : 0 ≤ D) (hN' : 0 < N')
    (havg : (∑ i ∈ Finset.range N', dist (T (x i)) (x (i + 1))) / (N' : ℝ) <
      ε * δ / ((2 * L + 1) * (D + 1))) :
    (((Finset.range N').filter (fun i ↦ δ ≤ dist (T (x i)) (x (i + 1)))).card : ℝ) *
        (2 * L + 1) ≤
      (N' : ℝ) * ε / (D + 1) := by
  have hN'_pos : (0 : ℝ) < N' := Nat.cast_pos.mpr hN'
  have hmarkov := markov_filter_card_mul_le_sum (u := fun i ↦ dist (T (x i)) (x (i + 1)))
    (fun _ ↦ dist_nonneg) δ N'
  have hcard :
      (((Finset.range N').filter (fun i ↦ δ ≤ dist (T (x i)) (x (i + 1)))).card : ℝ) ≤
        (N' : ℝ) * (ε * δ / ((2 * L + 1) * (D + 1))) / δ := by
    rw [le_div_iff₀ hδ]
    exact hmarkov.trans ((div_lt_iff₀ hN'_pos).mp havg).le |>.trans (by ring_nf; rfl)
  calc (((Finset.range N').filter (fun i ↦ δ ≤ dist (T (x i)) (x (i + 1)))).card : ℝ) *
          (2 * L + 1)
      ≤ ((N' : ℝ) * (ε * δ / ((2 * L + 1) * (D + 1))) / δ) * (2 * L + 1) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (N' : ℝ) * ε / (D + 1) := by
        have hne : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
        have hD1 : D + 1 ≠ 0 := by linarith
        field_simp [hδ.ne', hne, hD1]

private abbrev stageBlock (G L : ℕ → ℕ) (m : ℕ) : ℕ := G m + L m

private lemma stage_cesaro_tendsto_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {x : ℕ → X} (hx : IsAsymptoticAvgPseudoOrbit T x)
    (G L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m)
    (hG : ∀ m, (G m : ℝ) / (L m : ℝ) ≤
      1 / (((m : ℝ) + 1) * (Metric.diam (Set.univ : Set X) + 1))) :
    ∃ need : ℕ → ℕ → ℕ,
      (∀ m, (m + 2) * (stageBlock G L (m + 1) + stageBlock G L m +
        stageStart (stageBlock G L) need m) ≤ stageStart (stageBlock G L) need (m + 1)) ∧
        ∀ (u : ℕ → X) (c : ℝ),
          (∀ m, 1 ≤ m → ∀ n, stageStart (stageBlock G L) need m ≤ n →
            n < stageStart (stageBlock G L) need (m + 1) →
            ∃ E : Finset ℕ, (E.card : ℝ) ≤
                c * (n : ℝ) / ((m : ℝ) * (Metric.diam (Set.univ : Set X) + 1)) ∧
              ∀ k : ℕ, k ∈ ({m - 1, m} : Finset ℕ) →
                ∀ q < stageCount (stageBlock G L) need k (stageStart (stageBlock G L) need k),
                  let s := stageStart (stageBlock G L) need k + q * stageBlock G L k + G k
                  s < n → ∀ r < L k, s + r < n → s + r ∉ E →
                    dist (u (s + r)) (T^[r] (x s)) ≤ 3 / (m : ℝ)) →
          Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (u j) (x j)) / (n : ℝ)) atTop (𝓝 0) := by
  classical
  let DX : ℝ := Metric.diam (Set.univ : Set X)
  have hDX : 0 ≤ DX := Metric.diam_nonneg
  let B : ℕ → ℕ := stageBlock G L
  have hB : ∀ m, 1 ≤ B m := fun m ↦ Nat.le_add_left_of_le (hL m)
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε : ∀ m, 0 < ε m := fun m ↦ by positivity
  choose δ hδpos hδspec using fun m ↦ exists_delta_iterate_lt_of_compact hT (hε m) (L m)
  have hKex : ∀ m : ℕ, ∃ K : ℕ, ∀ n ≥ K,
      (∑ j ∈ Finset.range n, dist (T (x j)) (x (j + 1))) / (n : ℝ) <
        ε m * δ m / ((2 * L m + 1) * (DX + 1)) := fun m ↦ by
    have hη : 0 < ε m * δ m / ((2 * L m + 1) * (DX + 1)) := by
      have := hδpos m; have := hε m; positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hx) _ hη
    exact ⟨max K 1, fun n hn ↦ by
      have hn' := hK n (le_trans (le_max_left _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)] at hn'⟩
  choose K hKspec using hKex
  let need : ℕ → ℕ → ℕ := fun m prev ↦
    max (max (K m) (K (m + 1))) ((m + 2) * (B (m + 1) + B m + prev))
  let M : ℕ → ℕ := stageStart B need
  have hMmono : StrictMono M := stageStart_strictMono hB
  refine ⟨need, fun m ↦ le_trans (le_max_right _ _)
      (need_le_stageStart_succ (B := B) (need := need) hB m),
    fun u c hu ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  let C : ℝ := (max c 0 + 6) * (DX + 1) + 4
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < η / C by positivity)
  refine ⟨M (max m₀ 1 + 1), fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (hMmono (Nat.succ_pos _)) hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_dist_nonneg _ _ n)]
  obtain ⟨m, hm1, hm2⟩ := exists_stage_mem (need := need) hB n
  have hm_ge : max m₀ 1 + 1 ≤ m := by
    by_contra! hlt
    exact absurd (lt_of_le_of_lt hn (lt_of_lt_of_le hm2 (hMmono.monotone hlt))) (lt_irrefl _)
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hneed_prev : need (m - 1) (M (m - 1)) ≤ M m := by
    simpa only [M, Nat.sub_add_cancel (by omega : 1 ≤ m)] using
      need_le_stageStart_succ (B := B) (need := need) hB (m - 1)
  have hMm_eq : M (m - 1 + 1) = M m := congrArg M (Nat.sub_add_cancel (by omega))
  have hK_prev : K (m - 1) ≤ M m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hneed_prev
  have hK_curr : K m ≤ M m := by
    have : K (m - 1 + 1) ≤ M m :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hneed_prev
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hprev_le : (m + 1) * (B m + B (m - 1) + M (m - 1)) ≤ n := by
    have hm_eq2 : m - 1 + 2 = m + 1 := by omega
    have h1 : (m + 1) * (B m + B (m - 1) + M (m - 1)) ≤ M m := by
      simpa only [hm_eq2, Nat.sub_add_cancel (by omega : 1 ≤ m)] using
        le_trans (le_max_right _ _) hneed_prev
    exact le_trans h1 hm1
  obtain ⟨E, hE_card, hE_good⟩ := hu m (by omega) n hm1 hm2
  have hbad1 :=
    cesaro_bad_block_card_le T x (M (m - 1)) (M m) (G (m - 1)) (L (m - 1)) (hL _) (δ (m - 1))
  have hbad2 := cesaro_bad_block_card_le T x (M m) n (G m) (L m) (hL m) (δ m)
  let badSteps₁ := (Finset.range (M m)).filter (fun i ↦ δ (m - 1) ≤ dist (T (x i)) (x (i + 1)))
  let bad₁ := badSteps₁.biUnion (fun i ↦ Finset.Icc (i - L (m - 1)) (i + L (m - 1))) ∪
    Finset.Ico (M m - B (m - 1)) (M m) ∪
    (Finset.Ico (M (m - 1)) (M m)).filter (fun j ↦ (j - M (m - 1)) % B (m - 1) < G (m - 1))
  let badSteps₂ := (Finset.range n).filter (fun i ↦ δ m ≤ dist (T (x i)) (x (i + 1)))
  let bad₂ := badSteps₂.biUnion (fun i ↦ Finset.Icc (i - L m) (i + L m)) ∪
    Finset.Ico (n - B m) n ∪ (Finset.Ico (M m) n).filter (fun j ↦ (j - M m) % B m < G m)
  let bad := Finset.range (M (m - 1)) ∪ bad₁ ∪ bad₂ ∪ E
  have hcard_steps₁ : (badSteps₁.card : ℝ) * (2 * L (m - 1) + 1) ≤
      (M m : ℝ) * ε (m - 1) / (DX + 1) :=
    badSteps_card_mul_le T x (M m) (L (m - 1)) (hδpos _) hDX
      (lt_of_le_of_lt (Nat.zero_le _) (hMmono hm_pos)) (hKspec (m - 1) (M m) hK_prev)
  have hcard_steps₂ : (badSteps₂.card : ℝ) * (2 * L m + 1) ≤ (n : ℝ) * ε m / (DX + 1) :=
    badSteps_card_mul_le T x n (L m) (hδpos m) hDX hn_pos (hKspec m n (le_trans hK_curr hm1))
  have hε1 : ε (m - 1) = 1 / (m : ℝ) := by
    dsimp only [ε]; norm_cast; rw [Nat.sub_add_cancel (by omega)]
  have hε2 : ε m ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_real (by linarith)
  have hgap_bound : ∀ (N' k : ℕ), N' ≤ n → m - 1 ≤ k →
      (((N' / B k + 1) * G k : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) + (B k : ℝ) := fun N' k hN' hk ↦ by
    have h1 : ((N' / B k : ℕ) : ℝ) * (G k : ℝ) ≤ (n : ℝ) * ((G k : ℝ) / (L k : ℝ)) := by
      have hdiv : ((N' / B k : ℕ) : ℝ) * (L k : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left (N' / B k) (Nat.le_add_left (L k) (G k))).trans
          ((Nat.div_mul_le_self N' (B k)).trans hN')
      rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr (hL k))]
      calc ((N' / B k : ℕ) : ℝ) * (G k : ℝ) * (L k : ℝ)
          = (((N' / B k : ℕ) : ℝ) * (L k : ℝ)) * (G k : ℝ) := by ring
        _ ≤ (n : ℝ) * (G k : ℝ) := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
    have h2 : (G k : ℝ) / (L k : ℝ) ≤ 1 / (m : ℝ) :=
      (hG k).trans (one_div_le_one_div_of_le hm_real
        ((show (m : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast (show m ≤ k + 1 by omega)).trans
          (le_mul_of_one_le_right (by positivity) (by linarith))))
    have h3 : (G k : ℝ) ≤ (B k : ℝ) := by exact_mod_cast Nat.le_add_right (G k) (L k)
    push_cast
    calc (((N' / B k : ℕ) : ℝ) + 1) * (G k : ℝ)
        ≤ (n : ℝ) * (1 / (m : ℝ)) + (B k : ℝ) := by
          rw [add_mul, one_mul]
          exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hn_real.le)) h3
      _ = (n : ℝ) / (m : ℝ) + (B k : ℝ) := by ring
  have hbad_div : (bad.card : ℝ) / (n : ℝ) ≤ (max c 0 + 6) / (m : ℝ) := by
    have hnat : bad.card ≤ M (m - 1) + bad₁.card + bad₂.card + E.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (by rw [Finset.card_range])) _)) _)
    have hc1 : (bad₁.card : ℝ) ≤ (badSteps₁.card : ℝ) * (2 * L (m - 1) + 1) +
        2 * (B (m - 1) : ℝ) + (n : ℝ) / (m : ℝ) := by
      have : (bad₁.card : ℝ) ≤ (badSteps₁.card : ℝ) * (2 * L (m - 1) + 1) + (B (m - 1) : ℝ) +
          (((M m / B (m - 1) + 1) * G (m - 1) : ℕ) : ℝ) := by exact_mod_cast hbad1.1
      linarith [hgap_bound (M m) (m - 1) hm1 le_rfl]
    have hc2 : (bad₂.card : ℝ) ≤ (badSteps₂.card : ℝ) * (2 * L m + 1) +
        2 * (B m : ℝ) + (n : ℝ) / (m : ℝ) := by
      have : (bad₂.card : ℝ) ≤ (badSteps₂.card : ℝ) * (2 * L m + 1) + (B m : ℝ) +
          (((n / B m + 1) * G m : ℕ) : ℝ) := by exact_mod_cast hbad2.1
      linarith [hgap_bound n m le_rfl (by omega)]
    have hBsum : 2 * ((B m + B (m - 1) + M (m - 1) : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by
      rw [mul_le_mul_iff_right₀ (by norm_num), le_div_iff₀ hm_real]
      exact_mod_cast le_trans (by nlinarith) hprev_le
    have hst1 : (badSteps₁.card : ℝ) * (2 * L (m - 1) + 1) ≤ (n : ℝ) / (m : ℝ) := by
      have hMmn : (M m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm1
      refine hcard_steps₁.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      rw [hε1]
      exact (mul_le_mul_of_nonneg_right hMmn (by positivity)).trans
        (by rw [mul_one_div]; exact le_mul_of_one_le_right (by positivity) (by linarith))
    have hst2 : (badSteps₂.card : ℝ) * (2 * L m + 1) ≤ (n : ℝ) / (m : ℝ) := by
      refine hcard_steps₂.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      exact (mul_le_mul_of_nonneg_left hε2 hn_real.le).trans
        (by rw [mul_one_div]; exact le_mul_of_one_le_right (by positivity) (by linarith))
    have hE' : (E.card : ℝ) ≤ max c 0 * ((n : ℝ) / (m : ℝ)) := by
      refine hE_card.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      calc c * (n : ℝ) ≤ max c 0 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left c 0) hn_real.le
        _ ≤ max c 0 * (n : ℝ) * (DX + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = max c 0 * ((n : ℝ) / (m : ℝ)) * ((m : ℝ) * (DX + 1)) := by field_simp [hm_real.ne']
    rw [div_le_iff₀ hn_real]
    have hnat' : (bad.card : ℝ) ≤
        (M (m - 1) : ℝ) + (bad₁.card : ℝ) + (bad₂.card : ℝ) + (E.card : ℝ) := by
      exact_mod_cast hnat
    push_cast at hBsum
    calc (bad.card : ℝ) ≤ (max c 0 + 6) * ((n : ℝ) / (m : ℝ)) := by linarith
      _ = (max c 0 + 6) / (m : ℝ) * (n : ℝ) := by ring
  refine avg_dist_lt_of_bad_ratio u x hn_pos bad hDX (by positivity : (0 : ℝ) ≤ 4 / m)
    (fun j _ ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _))
    (fun j hj hnot ↦ ?_) hbad_div ?_
  · have hnotE : j ∉ E := fun hm ↦ hnot (Finset.mem_union_right _ hm)
    have hnot' : j ∉ Finset.range (M (m - 1)) ∪ bad₁ ∪ bad₂ :=
      fun hm ↦ hnot (Finset.mem_union_left _ hm)
    have hnot_pre : ¬ j < M (m - 1) := fun hlt ↦
      hnot' (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hlt)))
    have hnot1 : j ∉ bad₁ := fun hm ↦ hnot' (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hnot2 : j ∉ bad₂ := fun hm ↦ hnot' (Finset.mem_union_right _ hm)
    rcases lt_or_ge j (M m) with hlt | hge
    · obtain ⟨hsr, hr, hsL, hgood⟩ :=
        hbad1.2 j (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hnot_pre, hlt⟩) hnot1
      have hq : (j - M (m - 1)) / B (m - 1) < stageCount B need (m - 1) (M (m - 1)) := by
        rw [Nat.div_lt_iff_lt_mul (hB _)]
        have : M m = M (m - 1) + stageCount B need (m - 1) (M (m - 1)) * B (m - 1) := by
          rw [← hMm_eq]; rfl
        omega
      have hs_lt : M (m - 1) + (j - M (m - 1)) / B (m - 1) * B (m - 1) + G (m - 1) < n := by
        dsimp only [B, stageBlock] at hsr ⊢; omega
      have hu_step := hE_good (m - 1) (by simp) _ hq hs_lt _ hr (by rw [hsr]; exact hj)
        (by rwa [hsr])
      have hx_step : dist (T^[(j - M (m - 1)) % B (m - 1) - G (m - 1)]
          (x (M (m - 1) + (j - M (m - 1)) / B (m - 1) * B (m - 1) + G (m - 1)))) (x j) ≤
          1 / (m : ℝ) := by
        rw [← hε1]; simpa only [hsr] using (hδspec (m - 1) x _ hgood _ hr.le).le
      rw [hsr] at hu_step
      calc dist (u j) (x j) ≤ 3 / (m : ℝ) + 1 / (m : ℝ) :=
            (dist_triangle (u j) _ (x j)).trans (add_le_add hu_step hx_step)
        _ = 4 / (m : ℝ) := by ring
    · obtain ⟨hsr, hr, hsL, hgood⟩ := hbad2.2 j (Finset.mem_Ico.mpr ⟨hge, hj⟩) hnot2
      have hq : (j - M m) / B m < stageCount B need m (M m) := by
        rw [Nat.div_lt_iff_lt_mul (hB m)]
        have hM_succ : M (m + 1) = M m + stageCount B need m (M m) * B m := rfl
        dsimp only [M] at hm2 hM_succ ⊢
        omega
      have hs_lt : M m + (j - M m) / B m * B m + G m < n := by
        dsimp only [B, stageBlock] at hsr ⊢; omega
      have hu_step := hE_good m (by simp) _ hq hs_lt _ hr (by rw [hsr]; exact hj)
        (by rwa [hsr])
      have hx_step : dist (T^[(j - M m) % B m - G m]
          (x (M m + (j - M m) / B m * B m + G m))) (x j) ≤ 1 / (m : ℝ) := by
        refine (show dist _ (x j) ≤ ε m by
          simpa only [hsr] using (hδspec m x _ hgood _ hr.le).le).trans hε2
      rw [hsr] at hu_step
      calc dist (u j) (x j) ≤ 3 / (m : ℝ) + 1 / (m : ℝ) :=
            (dist_triangle (u j) _ (x j)).trans (add_le_add hu_step hx_step)
        _ = 4 / (m : ℝ) := by ring
  · have hm_ge' : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by
      have : m₀ + 1 ≤ m := le_trans (Nat.add_le_add_right (le_max_left _ _) 1) hm_ge
      exact_mod_cast this
    have hm_lt : (1 : ℝ) / (m : ℝ) < η / C :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hm_ge') hm₀
    calc (max c 0 + 6) / (m : ℝ) * DX + 4 / (m : ℝ)
        = ((max c 0 + 6) * DX + 4) * (1 / (m : ℝ)) := by ring
      _ ≤ C * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [show (0 : ℝ) ≤ max c 0 + 6 by positivity])
          (by positivity)
      _ < C * (η / C) := mul_lt_mul_of_pos_left hm_lt (by dsimp only [C]; positivity)
      _ = η := mul_div_cancel₀ η (by dsimp only [C]; positivity)

/-- Stagewise Cesàro approximation lemma for asymptotic average pseudo-orbits on compact
pseudometric spaces: given block lengths `L m ≥ 1` and sublinear gap ratios `G m / L m`, produces
strictly increasing stage boundaries `M : ℕ → ℕ` and block counts `C_cnt : ℕ → ℕ` reducing Cesàro
convergence `dist (u j) (x j) → 0` to blockwise shadowing outside a small mistake set `E`. -/
theorem exists_stage_cesaro_tendsto_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {x : ℕ → X} (hx : IsAsymptoticAvgPseudoOrbit T x)
    (G L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m)
    (hG : ∀ m, (G m : ℝ) / (L m : ℝ) ≤
      1 / (((m : ℝ) + 1) * (Metric.diam (Set.univ : Set X) + 1))) :
    ∃ (M C_cnt : ℕ → ℕ),
      M 0 = 0 ∧ StrictMono M ∧ (∀ k, 1 ≤ C_cnt k) ∧
        (∀ k, M (k + 1) = M k + C_cnt k * (G k + L k)) ∧
        (∀ m, (m + 2) * (G (m + 1) + L (m + 1) + (G m + L m) + M m) ≤ M (m + 1)) ∧
        ∀ (u : ℕ → X) (c : ℝ),
          (∀ m, 1 ≤ m → ∀ n, M m ≤ n → n < M (m + 1) →
            ∃ E : Finset ℕ, (E.card : ℝ) ≤
                c * (n : ℝ) / ((m : ℝ) * (Metric.diam (Set.univ : Set X) + 1)) ∧
              ∀ k : ℕ, k ∈ ({m - 1, m} : Finset ℕ) →
                ∀ q < C_cnt k,
                  let s := M k + q * (G k + L k) + G k
                  s < n → ∀ r < L k, s + r < n → s + r ∉ E →
                    dist (u (s + r)) (T^[r] (x s)) ≤ 3 / (m : ℝ)) →
          Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (u j) (x j)) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨need, hgrowth, hces⟩ := stage_cesaro_tendsto_zero hT hx G L hL hG
  exact ⟨stageStart (stageBlock G L) need,
    fun k ↦ stageCount (stageBlock G L) need k (stageStart (stageBlock G L) need k),
    rfl, stageStart_strictMono fun m ↦ Nat.le_add_left_of_le (hL m),
    fun _ ↦ le_max_left _ _, fun _ ↦ rfl, hgrowth, hces⟩

end Helpers

end PaperLib.Dynamics
