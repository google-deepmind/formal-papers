module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.Convex.FiniteMean

import TauCeti.Probability.Moments.Variance

/-!
# Sample Average Approximation, Combinatorial Unbiasedness, and Optimality Bias

This module develops the finite-population combinatorial theory and measure-theoretic stochastic
programming bounds for Sample Average Approximation (SAA):

1. **SAA empirical objectives, subsample expectations, and sample-size rules**: indexed SAA
   empirical objectives `ProbabilityTheory.saaIndexedObjective` (bridged to
   `TauCeti.finiteMean` and `Finset.expect`), finite-decision SAA optimal values
   `ProbabilityTheory.saaOptimalValue`, finite-subsample empirical expectations
   `ProbabilityTheory.saaSubsampleExpectation` (bridged to `Finset.expect`), two-stage recourse
   total costs `ProbabilityTheory.saaTwoStageCost`, and fractional ceiling sample counts
   `ProbabilityTheory.saaSampleCount`.
2. **Linearity, monotonicity, and $k$-subset double-sum identities**: algebraic linearity,
   monotonicity, constant preservation, single-average rewrite of two-stage costs on nonempty
   subsamples, element-containment counts in `Finset.powersetCard`, and both $k$-subset double-sum
   factorization identities over `Finset.powersetCard`.
3. **Sample-size bounds and combinatorial unbiasedness**: sharp bounds
   $1 \le N_{\mathrm{SAA}}(\rho, N) \le N$ and exact unbiasedness of both
   `ProbabilityTheory.saaSubsampleExpectation` and `ProbabilityTheory.saaTwoStageCost` when
   averaged uniformly over `S.powersetCard k` ($1 \le k \le |S|$), specialized to fractional sample
   counts $k = N_{\mathrm{SAA}}(\rho, |S|)$.
4. **Mak–Morton–Wood optimality bias, optimal-value stability, and finite-decision sample
   complexity**: pointwise unbiasedness and Bienaymé $L^2(\mu)$ variance $\sigma^2 / |\iota|$,
   Bochner integrability and Mak–Morton–Wood downward optimality bias
   $\mathbb{E}[\min_{x \in D} \widehat{f}(x)] \le \min_{x \in D} \mathbb{E}[\widehat{f}(x)]$ with
   an explicit strict-inequality witness (`<`) on a two-element decision set under
   `ProbabilityTheory.bernoulliMeasure`, uniform optimal-value Lipschitz stability, and Chebyshev
   finite-decision sample-complexity tail bounds.

## Main declarations

* `ProbabilityTheory.saaIndexedObjective`, `ProbabilityTheory.saaOptimalValue`,
  `ProbabilityTheory.saaSubsampleExpectation`, `ProbabilityTheory.saaTwoStageCost`,
  `ProbabilityTheory.saaSampleCount`, `ProbabilityTheory.saaIndexedObjective_eq_finiteMean`,
  `ProbabilityTheory.saaSubsampleExpectation_eq_expect`.
* `ProbabilityTheory.saaTwoStageCost_eq_saaSubsampleExpectation`,
  `ProbabilityTheory.card_filter_mem_powersetCard`,
  `ProbabilityTheory.sum_powersetCard_sum_eq_choose_pred`,
  `ProbabilityTheory.card_mul_sum_powersetCard_sum_eq`.
* `ProbabilityTheory.one_le_saaSampleCount`, `ProbabilityTheory.saaSampleCount_le`,
  `ProbabilityTheory.saaSubsampleExpectation_powersetCard_eq`,
  `ProbabilityTheory.saaTwoStageCost_powersetCard_eq`,
  `ProbabilityTheory.saaSubsampleExpectation_powersetCard_saaSampleCount_eq`,
  `ProbabilityTheory.saaTwoStageCost_powersetCard_saaSampleCount_eq`.
* `ProbabilityTheory.integral_saaIndexedObjective_eq`,
  `ProbabilityTheory.variance_saaIndexedObjective_eq`,
  `ProbabilityTheory.integrable_saaOptimalValue`,
  `ProbabilityTheory.integral_saaOptimalValue_le_inf'_integral`,
  `ProbabilityTheory.strict_mak_morton_wood_bias_bernoulli`,
  `ProbabilityTheory.exists_strict_mak_morton_wood_bias`,
  `ProbabilityTheory.abs_inf'_sub_inf'_le_sup'_abs`,
  `ProbabilityTheory.measureReal_abs_saaOptimalValue_sub_gt_le`.
-/

@[expose] public section

section DefinitionsAndAlgebra

open Finset

namespace ProbabilityTheory

section IndexedObjective

variable {X Ξ ι : Type*} [Fintype ι]

/-- Given a scenario cost integrand $F : X \to \Xi \to \mathbb{R}$ and an indexed sample
$\xi : \iota \to \Xi$, the *indexed SAA empirical objective* at decision $x \in X$ is
$\widehat{f}_{\mathrm{SAA}}(F, \xi)(x) = |\iota|^{-1} \sum_{i \in \iota} F(x, \xi(i))$
(vanishing when $\iota$ is empty). -/
noncomputable def saaIndexedObjective (F : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, F x (ξ i)

/-- Definitional evaluation formula for `ProbabilityTheory.saaIndexedObjective`. -/
@[simp, grind =]
theorem saaIndexedObjective_apply (F : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective F ξ x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, F x (ξ i) := rfl

/-- Bridge from `ProbabilityTheory.saaIndexedObjective` to `TauCeti.finiteMean`. -/
theorem saaIndexedObjective_eq_finiteMean (F : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective F ξ x = TauCeti.finiteMean ℝ (fun i : ι ↦ F x (ξ i)) := by
  rw [saaIndexedObjective_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]

/-- Bridge from `ProbabilityTheory.saaIndexedObjective` to `Finset.expect` over `Finset.univ`. -/
theorem saaIndexedObjective_eq_expect (F : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective F ξ x = univ.expect (fun i : ι ↦ F x (ξ i)) := by
  simp [saaIndexedObjective_apply, Finset.expect, NNRat.smul_def, card_univ]

/-- Over an empty sample index type $\iota$, `ProbabilityTheory.saaIndexedObjective` vanishes. -/
theorem saaIndexedObjective_of_isEmpty [IsEmpty ι] (F : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective F ξ x = 0 := by simp [saaIndexedObjective_apply]

/-- Linearity of `ProbabilityTheory.saaIndexedObjective` under addition of integrands. -/
theorem saaIndexedObjective_add (F₁ F₂ : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective (fun x s ↦ F₁ x s + F₂ x s) ξ x =
      saaIndexedObjective F₁ ξ x + saaIndexedObjective F₂ ξ x := by
  simp only [saaIndexedObjective_apply, sum_add_distrib, mul_add]

/-- Homogeneous scalar multiplication for `ProbabilityTheory.saaIndexedObjective`. -/
theorem saaIndexedObjective_const_mul (c : ℝ) (F : X → Ξ → ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective (fun x s ↦ c * F x s) ξ x = c * saaIndexedObjective F ξ x := by
  simp only [saaIndexedObjective_apply, ← mul_sum]; ring

/-- Monotonicity of `ProbabilityTheory.saaIndexedObjective` across sample scenarios. -/
theorem saaIndexedObjective_mono {F₁ F₂ : X → Ξ → ℝ} {ξ : ι → Ξ} {x : X}
    (h : ∀ i : ι, F₁ x (ξ i) ≤ F₂ x (ξ i)) :
    saaIndexedObjective F₁ ξ x ≤ saaIndexedObjective F₂ ξ x := by
  rw [saaIndexedObjective_apply, saaIndexedObjective_apply]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ h i) (by positivity)

/-- On a nonempty sample index type $\iota$, `ProbabilityTheory.saaIndexedObjective` preserves
constants. -/
theorem saaIndexedObjective_const [Nonempty ι] (c : ℝ) (ξ : ι → Ξ) (x : X) :
    saaIndexedObjective (fun _ _ ↦ c) ξ x = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [saaIndexedObjective_apply, hcard]

/-- Given a nonempty finite decision subset $D \subseteq X$, the *finite-decision SAA optimal value*
is $\widehat{v}_D(F, \xi) = \min_{x \in D} \widehat{f}_{\mathrm{SAA}}(F, \xi)(x)$. -/
noncomputable def saaOptimalValue (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ)
    (ξ : ι → Ξ) : ℝ :=
  D.inf' hD (saaIndexedObjective F ξ)

/-- Definitional expansion of `ProbabilityTheory.saaOptimalValue` via `Finset.inf'`. -/
theorem saaOptimalValue_def (D : Finset X) (hD : D.Nonempty) (F : X → Ξ → ℝ) (ξ : ι → Ξ) :
    saaOptimalValue D hD F ξ = D.inf' hD (saaIndexedObjective F ξ) := rfl

/-- Over a singleton decision set $\{x\}$, `ProbabilityTheory.saaOptimalValue` evaluates to the
empirical objective at $x$. -/
@[simp, grind =]
theorem saaOptimalValue_singleton (x : X) (F : X → Ξ → ℝ) (ξ : ι → Ξ) :
    saaOptimalValue {x} (singleton_nonempty x) F ξ = saaIndexedObjective F ξ x := by
  simp [saaOptimalValue_def]

/-- For every $x \in D$, `ProbabilityTheory.saaOptimalValue` is bounded above by the empirical
objective at $x$. -/
theorem saaOptimalValue_le {D : Finset X} (hD : D.Nonempty) (F : X → Ξ → ℝ) (ξ : ι → Ξ)
    {x : X} (hx : x ∈ D) :
    saaOptimalValue D hD F ξ ≤ saaIndexedObjective F ξ x :=
  inf'_le (saaIndexedObjective F ξ) hx

/-- Lower-bound characterization of `ProbabilityTheory.saaOptimalValue`: $c \le \widehat{v}_D(F,
\xi)$ iff $c \le \widehat{f}_{\mathrm{SAA}}(F, \xi)(x)$ for every $x \in D$. -/
theorem le_saaOptimalValue_iff {D : Finset X} (hD : D.Nonempty) (F : X → Ξ → ℝ) (ξ : ι → Ξ)
    {c : ℝ} :
    c ≤ saaOptimalValue D hD F ξ ↔ ∀ x ∈ D, c ≤ saaIndexedObjective F ξ x :=
  le_inf'_iff (H := hD) (f := saaIndexedObjective F ξ)

end IndexedObjective

section SubsampleAndSampleCount

variable {X₁ X₂ S : Type*}

/-- For a finite scenario subset $S_{\mathrm{sub}} \subseteq S$ and $g : S \to \mathbb{R}$, the
*subsample SAA empirical expectation* is
$\widehat{\mathrm{E}}_{s \in S_{\mathrm{sub}}}[g(s)] =
|S_{\mathrm{sub}}|^{-1} \sum_{s \in S_{\mathrm{sub}}} g(s)$ (with $0^{-1} = 0$ on $\emptyset$). -/
noncomputable def saaSubsampleExpectation (S_sub : Finset S) (g : S → ℝ) : ℝ :=
  (S_sub.card : ℝ)⁻¹ * ∑ s ∈ S_sub, g s

/-- Definitional evaluation formula for `ProbabilityTheory.saaSubsampleExpectation`. -/
@[simp, grind =]
theorem saaSubsampleExpectation_apply (S_sub : Finset S) (g : S → ℝ) :
    saaSubsampleExpectation S_sub g = (S_sub.card : ℝ)⁻¹ * ∑ s ∈ S_sub, g s := rfl

/-- Bridge from `ProbabilityTheory.saaSubsampleExpectation` to `Finset.expect`. -/
theorem saaSubsampleExpectation_eq_expect (S_sub : Finset S) (g : S → ℝ) :
    saaSubsampleExpectation S_sub g = S_sub.expect g := by
  simp [saaSubsampleExpectation_apply, Finset.expect, NNRat.smul_def]

/-- Over the empty subsample $\emptyset$, `ProbabilityTheory.saaSubsampleExpectation` vanishes. -/
@[grind =]
theorem saaSubsampleExpectation_empty (g : S → ℝ) :
    saaSubsampleExpectation (∅ : Finset S) g = 0 := by simp [saaSubsampleExpectation_apply]

/-- Over a singleton subsample $\{s\}$, `ProbabilityTheory.saaSubsampleExpectation` equals
$g(s)$. -/
@[grind =]
theorem saaSubsampleExpectation_singleton (s : S) (g : S → ℝ) :
    saaSubsampleExpectation {s} g = g s := by simp [saaSubsampleExpectation_apply]

/-- Additivity of `ProbabilityTheory.saaSubsampleExpectation`. -/
theorem saaSubsampleExpectation_add (S_sub : Finset S) (g₁ g₂ : S → ℝ) :
    saaSubsampleExpectation S_sub (fun s ↦ g₁ s + g₂ s) =
      saaSubsampleExpectation S_sub g₁ + saaSubsampleExpectation S_sub g₂ := by
  simp only [saaSubsampleExpectation_apply, sum_add_distrib, mul_add]

/-- Homogeneous scalar multiplication for `ProbabilityTheory.saaSubsampleExpectation`. -/
theorem saaSubsampleExpectation_const_mul (S_sub : Finset S) (c : ℝ) (g : S → ℝ) :
    saaSubsampleExpectation S_sub (fun s ↦ c * g s) = c * saaSubsampleExpectation S_sub g := by
  simp only [saaSubsampleExpectation_apply, ← mul_sum]; ring

/-- Monotonicity of `ProbabilityTheory.saaSubsampleExpectation` on $S_{\mathrm{sub}}$. -/
theorem saaSubsampleExpectation_mono {S_sub : Finset S} {g₁ g₂ : S → ℝ}
    (h : ∀ s ∈ S_sub, g₁ s ≤ g₂ s) :
    saaSubsampleExpectation S_sub g₁ ≤ saaSubsampleExpectation S_sub g₂ := by
  rw [saaSubsampleExpectation_apply, saaSubsampleExpectation_apply]
  exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

/-- On any nonempty subsample $S_{\mathrm{sub}}$, `ProbabilityTheory.saaSubsampleExpectation` of a
constant equals that constant. -/
theorem saaSubsampleExpectation_const {S_sub : Finset S} (hS : S_sub.Nonempty) (c : ℝ) :
    saaSubsampleExpectation S_sub (fun _ ↦ c) = c := by
  have hcard : (S_sub.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp [saaSubsampleExpectation_apply, hcard]

/-- Given a first-stage cost $c_1 : X_1 \to \mathbb{R}$ and second-stage recourse cost
$c_2 : X_1 \to X_2 \to S \to \mathbb{R}$, the *two-stage SAA total cost* of $(x_1, x_2)$ over
subsample $S_{\mathrm{sub}}$ is
$\widehat{C}_{S_{\mathrm{sub}}}(c_1, c_2; x_1, x_2) =
c_1(x_1) + \widehat{\mathrm{E}}_{s \in S_{\mathrm{sub}}}[c_2(x_1, x_2(s), s)]$. -/
noncomputable def saaTwoStageCost (S_sub : Finset S) (c₁ : X₁ → ℝ)
    (c₂ : X₁ → X₂ → S → ℝ) (x₁ : X₁) (x₂ : S → X₂) : ℝ :=
  c₁ x₁ + saaSubsampleExpectation S_sub (fun s ↦ c₂ x₁ (x₂ s) s)

/-- Definitional evaluation formula for `ProbabilityTheory.saaTwoStageCost`. -/
@[simp, grind =]
theorem saaTwoStageCost_apply (S_sub : Finset S) (c₁ : X₁ → ℝ) (c₂ : X₁ → X₂ → S → ℝ)
    (x₁ : X₁) (x₂ : S → X₂) :
    saaTwoStageCost S_sub c₁ c₂ x₁ x₂ =
      c₁ x₁ + saaSubsampleExpectation S_sub (fun s ↦ c₂ x₁ (x₂ s) s) := rfl

/-- Over the empty subsample $\emptyset$, `ProbabilityTheory.saaTwoStageCost` reduces to the
first-stage cost $c_1(x_1)$. -/
theorem saaTwoStageCost_empty (c₁ : X₁ → ℝ) (c₂ : X₁ → X₂ → S → ℝ) (x₁ : X₁) (x₂ : S → X₂) :
    saaTwoStageCost (∅ : Finset S) c₁ c₂ x₁ x₂ = c₁ x₁ := by simp

/-- On any nonempty subsample $S_{\mathrm{sub}}$, `ProbabilityTheory.saaTwoStageCost` rewrites as a
single subsample average of $s \mapsto c_1(x_1) + c_2(x_1, x_2(s), s)$. -/
theorem saaTwoStageCost_eq_saaSubsampleExpectation {S_sub : Finset S} (hS : S_sub.Nonempty)
    (c₁ : X₁ → ℝ) (c₂ : X₁ → X₂ → S → ℝ) (x₁ : X₁) (x₂ : S → X₂) :
    saaTwoStageCost S_sub c₁ c₂ x₁ x₂ =
      saaSubsampleExpectation S_sub (fun s ↦ c₁ x₁ + c₂ x₁ (x₂ s) s) := by
  rw [saaSubsampleExpectation_add, saaSubsampleExpectation_const hS, saaTwoStageCost_apply]

/-- For a sampling fraction $\rho \in \mathbb{R}$ and population size $N \in \mathbb{N}$, the
*fractional SAA sample count* is $N_{\mathrm{SAA}}(\rho, N) = \max(\lceil \rho N \rceil, 0) \in
\mathbb{N}$, modeled by `Int.toNat ⌈ρ * (N : ℝ)⌉`. -/
noncomputable def saaSampleCount (ρ : ℝ) (N : ℕ) : ℕ :=
  Int.toNat ⌈ρ * (N : ℝ)⌉

/-- Definitional expansion of `ProbabilityTheory.saaSampleCount`. -/
theorem saaSampleCount_def (ρ : ℝ) (N : ℕ) :
    saaSampleCount ρ N = Int.toNat ⌈ρ * (N : ℝ)⌉ := rfl

/-- For population size $N = 0$, `ProbabilityTheory.saaSampleCount` equals $0$. -/
@[simp, grind =]
theorem saaSampleCount_zero_right (ρ : ℝ) : saaSampleCount ρ 0 = 0 := by
  simp [saaSampleCount_def]

/-- For sampling fraction $\rho = 0$, `ProbabilityTheory.saaSampleCount` equals $0$. -/
@[simp, grind =]
theorem saaSampleCount_zero_left (N : ℕ) : saaSampleCount 0 N = 0 := by
  simp [saaSampleCount_def]

/-- Identification of `ProbabilityTheory.saaSampleCount` with `Nat.ceil`. -/
theorem saaSampleCount_eq_natCeil (ρ : ℝ) (N : ℕ) :
    saaSampleCount ρ N = ⌈ρ * (N : ℝ)⌉₊ :=
  Int.ceil_toNat (ρ * (N : ℝ))

end SubsampleAndSampleCount

section PowersetDoubleSum

variable {α : Type*}

/-- For $k \ge 1$ and $s \in S$, exactly $\binom{|S| - 1}{k - 1}$ subsets in `S.powersetCard k`
contain $s$. -/
theorem card_filter_mem_powersetCard [DecidableEq α] {S : Finset α} {s : α} (hs : s ∈ S)
    {k : ℕ} (hk : 1 ≤ k) :
    #((S.powersetCard k).filter (s ∈ ·)) = Nat.choose (#S - 1) (k - 1) := by
  have hfilt : (S.powersetCard k).filter (s ∈ ·) = (S.powersetCard k).filter ({s} ⊆ ·) := by
    ext T; simp [singleton_subset_iff]
  rw [hfilt, card_filter_powersetCard_subset {s} S k (singleton_subset_iff.mpr hs) (by simpa),
    card_singleton]

/-- For any finite set $S$ and $k \ge 1$, summing $\sum_{s \in S_{\mathrm{sub}}} g(s)$ over all
$k$-element subsets $S_{\mathrm{sub}} \in \mathcal{P}_k(S)$ equals
$\binom{|S| - 1}{k - 1} \sum_{s \in S} g(s)$. -/
theorem sum_powersetCard_sum_eq_choose_pred (S : Finset α) {k : ℕ} (hk : 1 ≤ k) (g : α → ℝ) :
    ∑ S_sub ∈ S.powersetCard k, ∑ s ∈ S_sub, g s =
      (Nat.choose (#S - 1) (k - 1) : ℝ) * ∑ s ∈ S, g s := by
  classical
  have hsub : ∀ S_sub ∈ S.powersetCard k,
      ∑ s ∈ S_sub, g s = ∑ s ∈ S, if s ∈ S_sub then g s else 0 := fun S_sub hmem ↦ by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hmem).1]
  rw [sum_congr rfl hsub, sum_comm, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← sum_filter, sum_const, card_filter_mem_powersetCard hs hk, nsmul_eq_mul]

/-- Unconditional $k$-subset double-sum identity: for every finite set $S$, $k \in \mathbb{N}$, and
$g : \alpha \to \mathbb{R}$,
$|S| \sum_{S_{\mathrm{sub}} \in \mathcal{P}_k(S)} \sum_{s \in S_{\mathrm{sub}}} g(s) =
k \binom{|S|}{k} \sum_{s \in S} g(s)$. -/
theorem card_mul_sum_powersetCard_sum_eq (S : Finset α) (k : ℕ) (g : α → ℝ) :
    (#S : ℝ) * ∑ S_sub ∈ S.powersetCard k, ∑ s ∈ S_sub, g s =
      (k : ℝ) * (Nat.choose #S k : ℝ) * ∑ s ∈ S, g s := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rcases eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hk1 : 1 ≤ k := hk_pos
      have hS1 : 1 ≤ #S := hS.card_pos
      have hchoose : #S * Nat.choose (#S - 1) (k - 1) = k * Nat.choose #S k := by
        have h := Nat.add_one_mul_choose_eq (#S - 1) (k - 1)
        rw [Nat.sub_add_cancel hS1, Nat.sub_add_cancel hk1] at h
        linarith
      have hchooseR : (#S : ℝ) * (Nat.choose (#S - 1) (k - 1) : ℝ) =
          (k : ℝ) * (Nat.choose #S k : ℝ) := by exact_mod_cast hchoose
      rw [sum_powersetCard_sum_eq_choose_pred S hk1 g, ← mul_assoc, hchooseR]

end PowersetDoubleSum

section CombinatorialUnbiasedness

variable {X₁ X₂ α : Type*}

/-- If $\rho > 0$ and $N \ge 1$, then $N_{\mathrm{SAA}}(\rho, N) \ge 1$. -/
theorem one_le_saaSampleCount {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) :
    1 ≤ saaSampleCount ρ N := by
  rw [saaSampleCount_eq_natCeil]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact Nat.ceil_pos.mpr (mul_pos hρ hNpos)

/-- If $1 \le \rho N$, then $N_{\mathrm{SAA}}(\rho, N) \ge 1$. -/
theorem one_le_saaSampleCount_of_one_le_mul {ρ : ℝ} {N : ℕ} (h : 1 ≤ ρ * (N : ℝ)) :
    1 ≤ saaSampleCount ρ N := by
  rw [saaSampleCount_eq_natCeil]
  exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one h)

/-- If $\rho \le 1$, then $N_{\mathrm{SAA}}(\rho, N) \le N$. -/
theorem saaSampleCount_le {ρ : ℝ} (hρ : ρ ≤ 1) (N : ℕ) :
    saaSampleCount ρ N ≤ N := by
  rw [saaSampleCount_eq_natCeil]
  refine Nat.ceil_le.mpr ?_
  calc ρ * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg N)
    _ = (N : ℝ) := one_mul _

/-- Combinatorial unbiasedness of SAA subsample expectations: for any $1 \le k \le |S|$, averaging
`ProbabilityTheory.saaSubsampleExpectation` over all $k$-element subsets `S.powersetCard k`
recovers the exact full-population average `saaSubsampleExpectation S g`. -/
theorem saaSubsampleExpectation_powersetCard_eq {S : Finset α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkS : k ≤ #S) (g : α → ℝ) :
    saaSubsampleExpectation (S.powersetCard k) (fun S_sub ↦ saaSubsampleExpectation S_sub g) =
      saaSubsampleExpectation S g := by
  have hS1 : 1 ≤ #S := hk1.trans hkS
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose #S k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkS).ne'
  have hcard_eq : ∀ S_sub ∈ S.powersetCard k,
      saaSubsampleExpectation S_sub g = (k : ℝ)⁻¹ * ∑ s ∈ S_sub, g s := fun S_sub hmem ↦ by
    rw [saaSubsampleExpectation_apply, (mem_powersetCard.mp hmem).2]
  rw [saaSubsampleExpectation_apply, card_powersetCard, sum_congr rfl hcard_eq, ← mul_sum]
  have hdbl := card_mul_sum_powersetCard_sum_eq S k g
  have hsum : ∑ S_sub ∈ S.powersetCard k, ∑ s ∈ S_sub, g s =
      ((k : ℝ) * (Nat.choose #S k : ℝ) / (#S : ℝ)) * ∑ s ∈ S, g s := by
    rw [div_mul_eq_mul_div, eq_div_iff hS_ne]
    linarith
  rw [hsum, saaSubsampleExpectation_apply]
  field_simp [hk_ne, hS_ne, hch_ne]

/-- Combinatorial unbiasedness of two-stage SAA recourse costs: for $1 \le k \le |S|$, averaging
`ProbabilityTheory.saaTwoStageCost` over `S.powersetCard k` recovers the full-population two-stage
cost `saaTwoStageCost S c₁ c₂ x₁ x₂`. -/
theorem saaTwoStageCost_powersetCard_eq {S : Finset α} {k : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ #S)
    (c₁ : X₁ → ℝ) (c₂ : X₁ → X₂ → α → ℝ) (x₁ : X₁) (x₂ : α → X₂) :
    saaSubsampleExpectation (S.powersetCard k)
        (fun S_sub ↦ saaTwoStageCost S_sub c₁ c₂ x₁ x₂) =
      saaTwoStageCost S c₁ c₂ x₁ x₂ := by
  have hne : (S.powersetCard k).Nonempty := powersetCard_nonempty.mpr hkS
  simp only [saaTwoStageCost_apply]
  rw [saaSubsampleExpectation_add, saaSubsampleExpectation_const hne,
    saaSubsampleExpectation_powersetCard_eq hk1 hkS]

/-- Fractional sample-count specialization: whenever $1 \le \rho |S|$ and $\rho \le 1$, averaging
`ProbabilityTheory.saaSubsampleExpectation` over subsets of size $N_{\mathrm{SAA}}(\rho, |S|)$
is exactly unbiased. -/
theorem saaSubsampleExpectation_powersetCard_saaSampleCount_eq {S : Finset α} {ρ : ℝ}
    (h1 : 1 ≤ ρ * (#S : ℝ)) (hρ : ρ ≤ 1) (g : α → ℝ) :
    saaSubsampleExpectation (S.powersetCard (saaSampleCount ρ #S))
        (fun S_sub ↦ saaSubsampleExpectation S_sub g) =
      saaSubsampleExpectation S g :=
  saaSubsampleExpectation_powersetCard_eq (one_le_saaSampleCount_of_one_le_mul h1)
    (saaSampleCount_le hρ #S) g

/-- Fractional sample-count specialization for two-stage SAA recourse costs. -/
theorem saaTwoStageCost_powersetCard_saaSampleCount_eq {S : Finset α} {ρ : ℝ}
    (h1 : 1 ≤ ρ * (#S : ℝ)) (hρ : ρ ≤ 1)
    (c₁ : X₁ → ℝ) (c₂ : X₁ → X₂ → α → ℝ) (x₁ : X₁) (x₂ : α → X₂) :
    saaSubsampleExpectation (S.powersetCard (saaSampleCount ρ #S))
        (fun S_sub ↦ saaTwoStageCost S_sub c₁ c₂ x₁ x₂) =
      saaTwoStageCost S c₁ c₂ x₁ x₂ :=
  saaTwoStageCost_powersetCard_eq (one_le_saaSampleCount_of_one_le_mul h1)
    (saaSampleCount_le hρ #S) c₁ c₂ x₁ x₂

end CombinatorialUnbiasedness

end ProbabilityTheory

end DefinitionsAndAlgebra

section MakMortonWoodAndComplexity

open Finset MeasureTheory Set unitInterval
open scoped ENNReal

namespace ProbabilityTheory

section MomentsAndBias

variable {Ω X Ξ ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]

/-- If $\omega \mapsto F(x, \xi_i(\omega))$ is $\mu$-integrable for every $i \in \iota$, then
$\omega \mapsto \widehat{f}_{\mathrm{SAA}}(F, \xi(\omega))(x)$ is $\mu$-integrable. -/
theorem integrable_saaIndexedObjective {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ} {x : X}
    (hint : ∀ i : ι, Integrable (fun ω ↦ F x (ξ i ω)) μ) :
    Integrable (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) μ := by
  simp only [saaIndexedObjective_apply]
  exact (integrable_finsetSum univ fun i _ ↦ hint i).const_mul _

/-- If $\omega \mapsto F(x, \xi_i(\omega))$ belongs to $L^2(\mu)$ for every $i \in \iota$, then
$\omega \mapsto \widehat{f}_{\mathrm{SAA}}(F, \xi(\omega))(x)$ belongs to $L^2(\mu)$. -/
theorem memLp_saaIndexedObjective {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ} {x : X}
    (hL2 : ∀ i : ι, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ) :
    MemLp (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) 2 μ := by
  have hsum := (memLp_finsetSum' (univ : Finset ι) fun i _ ↦ hL2 i).const_mul
    (Fintype.card ι : ℝ)⁻¹
  have heq : (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ *
      (∑ i ∈ (univ : Finset ι), fun ω' ↦ F x (ξ i ω')) ω) =
      fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x := by
    ext ω; simp [saaIndexedObjective_apply]
  rwa [heq] at hsum

/-- Pointwise unbiasedness of `ProbabilityTheory.saaIndexedObjective`: over a nonempty finite index
type $\iota$, if each $\omega \mapsto F(x, \xi_i(\omega))$ is $\mu$-integrable with expectation
$f(x)$, then $\mathbb{E}_\mu[\widehat{f}_{\mathrm{SAA}}(F, \xi(\cdot))(x)] = f(x)$. -/
theorem integral_saaIndexedObjective_eq [Nonempty ι] {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ}
    {f : X → ℝ} {x : X} (hint : ∀ i : ι, Integrable (fun ω ↦ F x (ξ i ω)) μ)
    (hmean : ∀ i : ι, ∫ ω, F x (ξ i ω) ∂μ = f x) :
    ∫ ω, saaIndexedObjective F (fun i ↦ ξ i ω) x ∂μ = f x := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [saaIndexedObjective_apply]
  rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hint i]
  simp [hmean, hcard]

private lemma variance_saaIndexedObjective_eq_sum {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ}
    {x : X} (hL2 : ∀ i : ι, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ F x (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ F x (ξ j ω))) :
    variance (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) μ =
      ∑ i : ι, ((Fintype.card ι : ℝ)⁻¹) ^ 2 * variance (fun ω ↦ F x (ξ i ω)) μ := by
  have heq : (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) =
      fun ω ↦ ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * F x (ξ i ω) := by
    ext ω; simp [saaIndexedObjective_apply, mul_sum]
  rw [heq, TauCeti.Probability.variance_weighted_coordinate_sum (s := univ) _
    (fun i _ ↦ hL2 i) (hindep.set_pairwise _)]

/-- Pointwise variance of `ProbabilityTheory.saaIndexedObjective` under pairwise $\mu$-independence:
over a nonempty finite index type $\iota$, if $(\omega \mapsto F(x, \xi_i(\omega)))_{i \in \iota}$
are pairwise $\mu$-independent in $L^2(\mu)$ with common variance $\sigma^2$, then
$\mathrm{Var}_\mu(\widehat{f}_{\mathrm{SAA}}(F, \xi(\cdot))(x)) = \sigma^2 / |\iota|$. -/
theorem variance_saaIndexedObjective_eq [Nonempty ι] {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ}
    {x : X} {σSq : ℝ} (hL2 : ∀ i : ι, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ F x (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ F x (ξ j ω)))
    (hvar : ∀ i : ι, variance (fun ω ↦ F x (ξ i ω)) μ = σSq) :
    variance (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) μ = σSq / Fintype.card ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [variance_saaIndexedObjective_eq_sum hL2 hindep]
  simp only [hvar, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Variance upper bound $\mathrm{Var}_\mu(\widehat{f}_{\mathrm{SAA}}(F, \xi(\cdot))(x)) \le
\sigma^2 / |\iota|$ when each per-sample variance is at most $\sigma^2$. -/
theorem variance_saaIndexedObjective_le [Nonempty ι] {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ}
    {x : X} {σSq : ℝ} (hL2 : ∀ i : ι, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ F x (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ F x (ξ j ω)))
    (hvar : ∀ i : ι, variance (fun ω ↦ F x (ξ i ω)) μ ≤ σSq) :
    variance (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) μ ≤ σSq / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [variance_saaIndexedObjective_eq_sum hL2 hindep]
  calc ∑ i : ι, ((Fintype.card ι : ℝ)⁻¹) ^ 2 * variance (fun ω ↦ F x (ξ i ω)) μ
    _ ≤ ∑ _i : ι, ((Fintype.card ι : ℝ)⁻¹) ^ 2 * σSq := by
        gcongr with i; exact hvar i
    _ = σSq / Fintype.card ι := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hcard.ne']

private lemma integrable_finset_inf' {D : Finset X} (hD : D.Nonempty) {g : X → Ω → ℝ}
    (hg : ∀ x ∈ D, Integrable (g x) μ) :
    Integrable (fun ω ↦ D.inf' hD (fun x ↦ g x ω)) μ := by
  have heq : (fun ω ↦ D.inf' hD (fun x ↦ g x ω)) = D.inf' hD g := by
    ext ω; rw [Finset.inf'_apply]
  rw [heq]
  exact inf'_induction hD g (p := fun h ↦ Integrable h μ) (fun _ h₁ _ h₂ ↦ h₁.inf h₂) hg

/-- Bochner integrability of the finite-decision SAA optimal value
$\omega \mapsto \widehat{v}_D(F, \xi(\omega))$ whenever $\omega \mapsto F(x, \xi_i(\omega))$ is
$\mu$-integrable for all $x \in D$ and $i \in \iota$. -/
theorem integrable_saaOptimalValue {D : Finset X} (hD : D.Nonempty) {F : X → Ξ → ℝ}
    {ξ : ι → Ω → Ξ} (hint : ∀ x ∈ D, ∀ i : ι, Integrable (fun ω ↦ F x (ξ i ω)) μ) :
    Integrable (fun ω ↦ saaOptimalValue D hD F (fun i ↦ ξ i ω)) μ :=
  integrable_finset_inf' hD fun x hx ↦ integrable_saaIndexedObjective (hint x hx)

/-- **Mak–Morton–Wood downward optimality bias**: for any finite nonempty decision set $D \subseteq
X$ and integrable scenario payoffs,
$\int_\Omega \widehat{v}_D(F, \xi(\omega))\,\mu(\mathrm{d}\omega) \le
\min_{x \in D} \int_\Omega \widehat{f}_{\mathrm{SAA}}(F, \xi(\omega))(x)\,\mu(\mathrm{d}\omega)$. -/
theorem integral_saaOptimalValue_le_inf'_integral {D : Finset X} (hD : D.Nonempty)
    {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ}
    (hint : ∀ x ∈ D, ∀ i : ι, Integrable (fun ω ↦ F x (ξ i ω)) μ) :
    ∫ ω, saaOptimalValue D hD F (fun i ↦ ξ i ω) ∂μ ≤
      D.inf' hD (fun x ↦ ∫ ω, saaIndexedObjective F (fun i ↦ ξ i ω) x ∂μ) := by
  rw [le_inf'_iff]
  intro x hx
  exact integral_mono (integrable_saaOptimalValue hD hint)
    (integrable_saaIndexedObjective (hint x hx)) fun ω ↦ saaOptimalValue_le hD F _ hx

end MomentsAndBias

section StrictBiasWitness

/-- Two-decision opposite-payoff integrand on `Bool × Bool`: pays $+1$ when decision matches
scenario and $-1$ when decision opposes scenario. -/
def saaOppositePayoff (x s : Bool) : ℝ :=
  if x == s then 1 else -1

/-- Explicit strict Mak–Morton–Wood optimality-bias witness (`<`) on the 2-element decision set
`(univ : Finset Bool)` under the symmetric two-point probability space
`ProbabilityTheory.bernoulliMeasure true false (1/2)`:
$\mathbb{E}[\min_{x \in \{\mathrm{true}, \mathrm{false}\}} \widehat{f}(x)] = -1 < 0 =
\min_{x \in \{\mathrm{true}, \mathrm{false}\}} \mathbb{E}[\widehat{f}(x)]$. -/
theorem strict_mak_morton_wood_bias_bernoulli :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let μHalf : Measure Bool := bernoulliMeasure true false pHalf
    (∫ ω, saaOptimalValue (univ : Finset Bool) univ_nonempty saaOppositePayoff
        (fun _ : Fin 1 ↦ ω) ∂μHalf) <
      (univ : Finset Bool).inf' univ_nonempty
        (fun x ↦ ∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) x ∂μHalf) := by
  intro pHalf μHalf
  have huniv : (univ : Finset Bool) = insert true {false} := by decide
  have hobj_true : ∀ ω : Bool,
      saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) true =
        if ω then 1 else -1 := by
    intro ω; cases ω <;> simp [saaIndexedObjective_apply, saaOppositePayoff]
  have hobj_false : ∀ ω : Bool,
      saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) false =
        if ω then -1 else 1 := by
    intro ω; cases ω <;> simp [saaIndexedObjective_apply, saaOppositePayoff]
  have hopt : ∀ ω : Bool,
      saaOptimalValue (univ : Finset Bool) univ_nonempty saaOppositePayoff
        (fun _ : Fin 1 ↦ ω) = -1 := by
    intro ω
    have hval : saaOptimalValue (univ : Finset Bool) univ_nonempty saaOppositePayoff
        (fun _ : Fin 1 ↦ ω) =
        min (saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) true)
          (saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) false) := by
      simp only [saaOptimalValue_def, huniv, inf'_insert (singleton_nonempty false),
        inf'_singleton]
    rw [hval, hobj_true, hobj_false]
    cases ω <;> norm_num
  have hint_const : ∫ ω, saaOptimalValue (univ : Finset Bool) univ_nonempty saaOppositePayoff
      (fun _ : Fin 1 ↦ ω) ∂μHalf = -1 := by
    rw [integral_bernoulliMeasure, hopt true, hopt false]
    simp [pHalf]; norm_num
  have hint_true : ∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) true ∂μHalf =
      0 := by
    rw [integral_bernoulliMeasure, hobj_true true, hobj_true false]
    simp [pHalf]; norm_num
  have hint_false : ∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) false ∂μHalf =
      0 := by
    rw [integral_bernoulliMeasure, hobj_false true, hobj_false false]
    simp [pHalf]; norm_num
  have hmin : (univ : Finset Bool).inf' univ_nonempty
      (fun x ↦ ∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) x ∂μHalf) = 0 := by
    have hmin_eq : (univ : Finset Bool).inf' univ_nonempty
        (fun x ↦ ∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) x ∂μHalf) =
        min (∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) true ∂μHalf)
          (∫ ω, saaIndexedObjective saaOppositePayoff (fun _ : Fin 1 ↦ ω) false ∂μHalf) := by
      simp only [huniv, inf'_insert (singleton_nonempty false), inf'_singleton]
    rw [hmin_eq, hint_true, hint_false, min_self]
  rw [hint_const, hmin]
  norm_num

/-- Existential strict-inequality witness for Mak–Morton–Wood downward optimality bias on a
two-element decision set under a symmetric two-point probability measure. -/
theorem exists_strict_mak_morton_wood_bias :
    ∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧
      ∃ (D : Finset Bool) (hD : D.Nonempty) (F : Bool → Bool → ℝ),
        #D = 2 ∧
        (∫ ω, saaOptimalValue D hD F (fun _ : Fin 1 ↦ ω) ∂μ) <
          D.inf' hD (fun x ↦ ∫ ω, saaIndexedObjective F (fun _ : Fin 1 ↦ ω) x ∂μ) := by
  let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨bernoulliMeasure true false pHalf, inferInstance, univ, univ_nonempty,
    saaOppositePayoff, by decide, strict_mak_morton_wood_bias_bernoulli⟩

end StrictBiasWitness

section StabilityAndSampleComplexity

variable {Ω X Ξ ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]

/-- **Uniform optimal-value Lipschitz stability**: for any nonempty finite decision set $D \subseteq
X$ and functions $u, v : X \to \mathbb{R}$,
$\bigl|\min_{x \in D} u(x) - \min_{x \in D} v(x)\bigr| \le \max_{x \in D} |u(x) - v(x)|$. -/
theorem abs_inf'_sub_inf'_le_sup'_abs {D : Finset X} (hD : D.Nonempty) (u v : X → ℝ) :
    |D.inf' hD u - D.inf' hD v| ≤ D.sup' hD (fun x ↦ |u x - v x|) := by
  have hhalf : ∀ a b : X → ℝ,
      D.inf' hD a - D.inf' hD b ≤ D.sup' hD (fun x ↦ |a x - b x|) := fun a b ↦ by
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, le_inf'_iff]
    intro x hx
    rw [sub_le_iff_le_add]
    calc D.inf' hD a ≤ a x := inf'_le a hx
      _ = b x + (a x - b x) := by ring
      _ ≤ b x + |a x - b x| := add_le_add_right (le_abs_self _) (b x)
      _ ≤ b x + D.sup' hD (fun y ↦ |a y - b y|) :=
          add_le_add_right (le_sup' (fun y ↦ |a y - b y|) hx) (b x)
  refine abs_sub_le_iff.mpr ⟨hhalf u v, ?_⟩
  calc D.inf' hD v - D.inf' hD u
    _ ≤ D.sup' hD (fun x ↦ |v x - u x|) := hhalf v u
    _ = D.sup' hD (fun x ↦ |u x - v x|) := by
        refine sup'_congr hD rfl fun x _ ↦ abs_sub_comm (v x) (u x)

/-- **Chebyshev finite-decision SAA sample-complexity bound**: on a probability space
$(\Omega, \mu)$ with nonempty finite sample index $\iota$ and nonempty finite decision set
$D \subseteq X$, if for every $x \in D$ the scenario payoffs
$(\omega \mapsto F(x, \xi_i(\omega)))_{i \in \iota}$ are pairwise $\mu$-independent in $L^2(\mu)$
with common mean $f(x)$ and variance at most $\sigma^2 \ge 0$, then for every $\varepsilon > 0$,
$\mu_{\mathbb{R}}\bigl(\{\omega \mid |\widehat{v}_D(F, \xi(\omega)) - \min_{x \in D} f(x)| >
\varepsilon\}\bigr) \le \frac{|D|\,\sigma^2}{|\iota|\,\varepsilon^2}$. -/
theorem measureReal_abs_saaOptimalValue_sub_gt_le [IsProbabilityMeasure μ] [Nonempty ι]
    {D : Finset X} (hD : D.Nonempty) {F : X → Ξ → ℝ} {ξ : ι → Ω → Ξ} {f : X → ℝ}
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hL2 : ∀ x ∈ D, ∀ i : ι, MemLp (fun ω ↦ F x (ξ i ω)) 2 μ)
    (hindep : ∀ x ∈ D,
      Pairwise fun i j ↦ (fun ω ↦ F x (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ F x (ξ j ω)))
    (hmean : ∀ x ∈ D, ∀ i : ι, ∫ ω, F x (ξ i ω) ∂μ = f x)
    (hvar : ∀ x ∈ D, ∀ i : ι, variance (fun ω ↦ F x (ξ i ω)) μ ≤ σSq)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |saaOptimalValue D hD F (fun i ↦ ξ i ω) - D.inf' hD f|} ≤
      (#D : ℝ) * σSq / ((Fintype.card ι : ℝ) * ε ^ 2) := by
  have hsub : {ω | ε < |saaOptimalValue D hD F (fun i ↦ ξ i ω) - D.inf' hD f|} ⊆
      ⋃ x ∈ D, {ω | ε ≤ |saaIndexedObjective F (fun i ↦ ξ i ω) x - f x|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hlt : ε < D.sup' hD
        (fun x ↦ |saaIndexedObjective F (fun i ↦ ξ i ω) x - f x|) :=
      hω.trans_le (abs_inf'_sub_inf'_le_sup'_abs hD _ f)
    obtain ⟨x, hxD, hxlt⟩ := (lt_sup'_iff hD).mp hlt
    exact mem_biUnion hxD (le_of_lt hxlt)
  have hterm : ∀ x ∈ D,
      μ.real {ω | ε ≤ |saaIndexedObjective F (fun i ↦ ξ i ω) x - f x|} ≤
        σSq / ((Fintype.card ι : ℝ) * ε ^ 2) := by
    intro x hx
    have hmem : MemLp (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) 2 μ :=
      memLp_saaIndexedObjective (hL2 x hx)
    have hExp : ∫ ω, saaIndexedObjective F (fun i ↦ ξ i ω) x ∂μ = f x :=
      integral_saaIndexedObjective_eq
        (fun i ↦ (hL2 x hx i).integrable one_le_two) (hmean x hx)
    have hcheb := meas_ge_le_variance_div_sq hmem hε
    rw [hExp] at hcheb
    have hvle : variance (fun ω ↦ saaIndexedObjective F (fun i ↦ ξ i ω) x) μ / ε ^ 2 ≤
        σSq / ((Fintype.card ι : ℝ) * ε ^ 2) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right
        (variance_saaIndexedObjective_le (hL2 x hx) (hindep x hx) (hvar x hx)) (sq_nonneg ε)
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hσ (by positivity))
      (hcheb.trans (ENNReal.ofReal_le_ofReal hvle))
  calc μ.real {ω | ε < |saaOptimalValue D hD F (fun i ↦ ξ i ω) - D.inf' hD f|}
    _ ≤ μ.real (⋃ x ∈ D, {ω | ε ≤ |saaIndexedObjective F (fun i ↦ ξ i ω) x - f x|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ x ∈ D, μ.real {ω | ε ≤ |saaIndexedObjective F (fun i ↦ ξ i ω) x - f x|} :=
        measureReal_biUnion_finset_le D _
    _ ≤ ∑ _x ∈ D, σSq / ((Fintype.card ι : ℝ) * ε ^ 2) := sum_le_sum hterm
    _ = (#D : ℝ) * σSq / ((Fintype.card ι : ℝ) * ε ^ 2) := by
        rw [sum_const, nsmul_eq_mul, mul_div_assoc]

end StabilityAndSampleComplexity

end ProbabilityTheory

end MakMortonWoodAndComplexity
