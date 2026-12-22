/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Top-$d$ Coordinate Energies, Variational Threshold Duality, and the Mallat–Zeitouni Conjecture

This module develops coordinatewise order-statistic energies on $\mathbb{R}^p$ using the
decreasing rearrangement `TauCeti.decSort`, establishes the variational threshold duality and
deterministic layer-cake identity for top-$d$ energy, evaluates weighted square moments under the
standard product Gaussian measure `PaperLib.Analysis.stdGaussianPiMeasure`, and formulates the
open Mallat–Zeitouni conjecture (Mallat and Zeitouni, 2011) in both reconstruction-error and
retained-energy forms together with their equivalence:

1. **Top-$d$ and tail coordinate energies**: `ProbabilityTheory.topEnergy`
   ($\mathrm{Top}_d(a) := \sum_{j=0}^{d-1} a_{[j]}$) and `ProbabilityTheory.tailEnergy`
   ($\sum_{j \ge d} a_{[j]}$), permutation invariance, prefix/sum bounds, $d$-element subset
   maximization (`ProbabilityTheory.topEnergy_eq_sup'_powersetCard`), and continuity of
   `topEnergy`, `tailEnergy`, and `TauCeti.decSort`.
2. **Variational threshold duality and deterministic layer-cake identity**:
   `ProbabilityTheory.topThresholdObj` ($d\tau + \sum_{i=1}^p (a_i - \tau)_+$), lower bound and
   attainment on $\tau \ge 0$, `sInf`/`iInf` threshold duality
   (`ProbabilityTheory.topEnergy_eq_sInf_topThresholdObj`,
   `ProbabilityTheory.topEnergy_eq_ciInf_topThresholdObj`), and the deterministic layer-cake
   representation `ProbabilityTheory.topEnergy_eq_setIntegral_Ioi_min_card`
   ($\mathrm{Top}_d(b) = \int_0^\infty \min(d, \#\{i : b_i > t\})\,dt$ for $b \ge 0$).
3. **Standard product Gaussian square moments**: integrability and exact expectations
   $\mathbb{E}[Z_i^2] = 1$ and $\mathbb{E}[\sum_{i=1}^p \lambda_i Z_i^2] = \sum_{i=1}^p \lambda_i$
   under `PaperLib.Analysis.stdGaussianPiMeasure p`.
4. **The Mallat–Zeitouni conjecture (Mallat and Zeitouni, 2011)**: canonical `Prop` predicates
   `ProbabilityTheory.MallatZeitouniConjecture` and
   `ProbabilityTheory.MallatZeitouniRetainedEnergyConjecture` (without axioms) and their equivalence
   `ProbabilityTheory.mallatZeitouniConjecture_iff_retainedEnergy` via orthogonal Parseval
   invariance $\|U X\|_2^2 = \|X\|_2^2$.

## Main declarations

* `ProbabilityTheory.topEnergy`, `ProbabilityTheory.tailEnergy`,
  `ProbabilityTheory.topEnergy_eq_sup'_powersetCard`, `ProbabilityTheory.continuous_topEnergy`,
  `ProbabilityTheory.continuous_tailEnergy`, `ProbabilityTheory.continuous_decSort_apply`
* `ProbabilityTheory.topThresholdObj`, `ProbabilityTheory.topEnergy_le_topThresholdObj`,
  `ProbabilityTheory.topEnergy_le_topThresholdObj_of_nonneg`,
  `ProbabilityTheory.exists_nonneg_topThresholdObj_eq_topEnergy`,
  `ProbabilityTheory.topEnergy_eq_sInf_topThresholdObj`,
  `ProbabilityTheory.topEnergy_eq_ciInf_topThresholdObj`
* `ProbabilityTheory.min_card_gt_eq_sum_indicator_Iio_decSort`,
  `ProbabilityTheory.topEnergy_eq_setIntegral_Ioi_min_card`
* `ProbabilityTheory.integrable_sq_eval_stdGaussianPiMeasure`,
  `ProbabilityTheory.integral_sq_eval_stdGaussianPiMeasure`,
  `ProbabilityTheory.integrable_sum_mul_sq_stdGaussianPiMeasure`,
  `ProbabilityTheory.integral_sum_mul_sq_stdGaussianPiMeasure`
* `ProbabilityTheory.MallatZeitouniConjecture`,
  `ProbabilityTheory.MallatZeitouniRetainedEnergyConjecture`,
  `ProbabilityTheory.mallatZeitouniConjecture_iff_retainedEnergy`

## References

* Minbo Gao, Zhengfeng Ji, Chenghua Liu, *A Correlation-Gap Bound for Nonlinear Gaussian PCA*,
  arXiv:2607.15035 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Matrix Finset Function

namespace ProbabilityTheory

/-! ### 1. Top-$d$ and tail coordinate energies -/

/-- The top-$d$ coordinate energy $\mathrm{Top}_d(a) := \sum_{j=0}^{d-1} a_{[j]}$, summing
the $d$ largest coordinates of $a : \mathrm{Fin}\,p \to \mathbb{R}$. -/
noncomputable def topEnergy {p : ℕ} (d : ℕ) (a : Fin p → ℝ) : ℝ :=
  TauCeti.prefixSum d (TauCeti.decSort a)

/-- The tail coordinate energy $\sum_{j \ge d} a_{[j]}$, summing the remaining $p - d$ smallest
coordinates of $a : \mathrm{Fin}\,p \to \mathbb{R}$. -/
noncomputable def tailEnergy {p : ℕ} (d : ℕ) (a : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p with d ≤ j.val, TauCeti.decSort a j

/-- Defining equation for `topEnergy`. -/
theorem topEnergy_def {p : ℕ} (d : ℕ) (a : Fin p → ℝ) :
    topEnergy d a = TauCeti.prefixSum d (TauCeti.decSort a) := by rw [topEnergy]

/-- Defining equation for `tailEnergy`. -/
theorem tailEnergy_def {p : ℕ} (d : ℕ) (a : Fin p → ℝ) :
    tailEnergy d a = ∑ j : Fin p with d ≤ j.val, TauCeti.decSort a j := by rw [tailEnergy]

/-- Retaining zero coordinates captures zero energy. -/
@[simp]
theorem topEnergy_zero {p : ℕ} (a : Fin p → ℝ) : topEnergy 0 a = 0 := by
  rw [topEnergy_def, TauCeti.prefixSum_zero]

/-- When $p \le d$, `topEnergy d a` equals the total coordinate sum $\sum_{i=1}^p a_i$. -/
theorem topEnergy_of_le {p d : ℕ} (hd : p ≤ d) (a : Fin p → ℝ) :
    topEnergy d a = ∑ i : Fin p, a i := by
  rw [topEnergy_def, TauCeti.prefixSum_of_le hd, TauCeti.sum_decSort]

/-- The top-$d$ energy and the tail energy partition the total coordinate sum
$\sum_{i=1}^p a_i$. -/
theorem topEnergy_add_tailEnergy {p : ℕ} (d : ℕ) (a : Fin p → ℝ) :
    topEnergy d a + tailEnergy d a = ∑ i : Fin p, a i := by
  rw [topEnergy_def, TauCeti.prefixSum_def, tailEnergy_def]
  have hfilter : (univ.filter fun j : Fin p ↦ d ≤ j.val) =
      univ.filter (fun j : Fin p ↦ ¬ j.val < d) := by
    ext j
    simp
  rw [hfilter, sum_filter_add_sum_filter_not, TauCeti.sum_decSort]

/-- Permuting the coordinates of `a` leaves `topEnergy d a` unchanged. -/
@[simp]
theorem topEnergy_comp_perm {p : ℕ} (d : ℕ) (a : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    topEnergy d (a ∘ σ) = topEnergy d a := by
  rw [topEnergy_def, TauCeti.decSort_comp_perm, ← topEnergy_def]

/-- Permuting the coordinates of `a` leaves `tailEnergy d a` unchanged. -/
@[simp]
theorem tailEnergy_comp_perm {p : ℕ} (d : ℕ) (a : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    tailEnergy d (a ∘ σ) = tailEnergy d a := by
  rw [tailEnergy_def, TauCeti.decSort_comp_perm, ← tailEnergy_def]

/-- For a nonnegative tuple $a$, $\mathrm{Top}_d(a) \ge 0$. -/
theorem topEnergy_nonneg {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ topEnergy d a := by
  rw [topEnergy_def, TauCeti.prefixSum_def]
  refine sum_nonneg fun j _ ↦ ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact ha _

/-- For a nonnegative tuple $a$, $\mathrm{Top}_d(a) \le \sum_{i=1}^p a_i$. -/
theorem topEnergy_le_sum {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    topEnergy d a ≤ ∑ i : Fin p, a i := by
  rw [topEnergy_def, TauCeti.prefixSum_def, ← TauCeti.sum_decSort a]
  refine sum_le_univ_sum_of_nonneg fun j ↦ ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact ha _

/-- For a nonnegative tuple $a$, $d \mapsto \mathrm{Top}_d(a)$ is monotone. -/
theorem topEnergy_mono_left {p : ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {a : Fin p → ℝ}
    (ha : ∀ i, 0 ≤ a i) : topEnergy d₁ a ≤ topEnergy d₂ a := by
  refine TauCeti.monotone_prefixSum (fun j ↦ ?_) hd
  rw [Pi.zero_apply, TauCeti.decSort_eq_comp_sortDesc]
  exact ha _

/-- For an antitone tuple $a$, `topEnergy d a` equals the prefix sum of length $d$. -/
theorem topEnergy_eq_prefixSum_of_antitone {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : Antitone a) :
    topEnergy d a = TauCeti.prefixSum d a := by
  rw [topEnergy_def, TauCeti.decSort_eq_self_of_antitone ha]

private theorem card_filter_val_lt {p d : ℕ} (hd : d ≤ p) :
    #{j : Fin p | j.val < d} = d := by
  have hmap : (univ.filter fun j : Fin p ↦ j.val < d) =
      (univ : Finset (Fin d)).map (Fin.castLEEmb hd) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hmap, card_map, card_fin]

/-- The sum of $a$ over any $d$-element subset $S \subseteq \mathrm{Fin}\,p$ is at most
`topEnergy d a`. -/
theorem sum_finset_le_topEnergy {p d : ℕ} (a : Fin p → ℝ) (S : Finset (Fin p)) (hS : S.card = d) :
    ∑ i ∈ S, a i ≤ topEnergy d a := by
  rw [topEnergy_def, ← hS]
  exact TauCeti.sum_le_prefixSum_decSort a S

/-- For $d \le p$, there exists a $d$-element subset $S \subseteq \mathrm{Fin}\,p$ attaining
$\mathrm{Top}_d(a) = \sum_{i \in S} a_i$. -/
theorem exists_finset_card_eq_sum_eq_topEnergy {p d : ℕ} (hd : d ≤ p) (a : Fin p → ℝ) :
    ∃ S : Finset (Fin p), S.card = d ∧ ∑ i ∈ S, a i = topEnergy d a := by
  refine ⟨(univ.filter fun j : Fin p ↦ j.val < d).map (Tuple.sortDesc a).toEmbedding,
    by rw [card_map, card_filter_val_lt hd], ?_⟩
  rw [sum_map, topEnergy_def, TauCeti.prefixSum_def]
  exact sum_congr rfl fun j _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

/-- Variational characterization of `topEnergy d a` over $d$-element subsets: for $d \le p$,
$\mathrm{Top}_d(a) = \max_{S \subseteq \mathrm{Fin}\,p,\, |S| = d} \sum_{i \in S} a_i$. -/
theorem topEnergy_eq_sup'_powersetCard {p d : ℕ} (hd : d ≤ p) (a : Fin p → ℝ) :
    topEnergy d a =
      (Finset.powersetCard d (Finset.univ : Finset (Fin p))).sup'
        (Finset.powersetCard_nonempty.2 (by simpa using hd)) (fun S ↦ ∑ i ∈ S, a i) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSsum⟩ := exists_finset_card_eq_sum_eq_topEnergy hd a
    rw [← hSsum]
    exact le_sup' (fun T : Finset (Fin p) ↦ ∑ i ∈ T, a i)
      (mem_powersetCard.2 ⟨subset_univ S, hScard⟩)
  · refine sup'_le _ _ fun S hS ↦ ?_
    exact sum_finset_le_topEnergy a S (mem_powersetCard.1 hS).2

/-- `topEnergy d` is continuous on `Fin p → ℝ`. -/
theorem continuous_topEnergy {p : ℕ} (d : ℕ) :
    Continuous (topEnergy d : (Fin p → ℝ) → ℝ) := by
  rcases le_total d p with hd | hd
  · have hfun : (topEnergy d : (Fin p → ℝ) → ℝ) = fun a ↦
        (Finset.powersetCard d (Finset.univ : Finset (Fin p))).sup'
          (Finset.powersetCard_nonempty.2 (by simpa using hd)) (fun S ↦ ∑ i ∈ S, a i) := by
      ext a
      exact topEnergy_eq_sup'_powersetCard hd a
    rw [hfun]
    exact Continuous.finset_sup'_apply _ fun S _ ↦ by fun_prop
  · have hfun : (topEnergy d : (Fin p → ℝ) → ℝ) = fun a ↦ ∑ i : Fin p, a i := by
      ext a
      exact topEnergy_of_le hd a
    rw [hfun]
    fun_prop

/-- `tailEnergy d` is continuous on `Fin p → ℝ`. -/
theorem continuous_tailEnergy {p : ℕ} (d : ℕ) :
    Continuous (tailEnergy d : (Fin p → ℝ) → ℝ) := by
  have hfun : (tailEnergy d : (Fin p → ℝ) → ℝ) = fun a ↦ (∑ i : Fin p, a i) - topEnergy d a := by
    ext a
    linarith [topEnergy_add_tailEnergy d a]
  rw [hfun]
  exact Continuous.sub (by fun_prop) (continuous_topEnergy d)

/-- Each order-statistic coordinate map $a \mapsto \mathrm{decSort}\,a\,j$ is continuous on
`Fin p → ℝ`. -/
theorem continuous_decSort_apply {p : ℕ} (j : Fin p) :
    Continuous (fun a : Fin p → ℝ ↦ TauCeti.decSort a j) := by
  have hEq : (fun a : Fin p → ℝ ↦ TauCeti.decSort a j) =
      fun a ↦ topEnergy (j.val + 1) a - topEnergy j.val a := by
    ext a
    rw [topEnergy_def, topEnergy_def, TauCeti.prefixSum_succ j.isLt (TauCeti.decSort a),
      add_sub_cancel_left]
  rw [hEq]
  exact (continuous_topEnergy (j.val + 1)).sub (continuous_topEnergy j.val)

/-! ### 2. Variational threshold duality and deterministic layer-cake identity -/

/-- The pointwise threshold objective $F(\tau) := d\tau + \sum_{i=1}^p (a_i - \tau)_+$ for a
tuple $a : \mathrm{Fin}\,p \to \mathbb{R}$. -/
noncomputable def topThresholdObj {p : ℕ} (d : ℕ) (a : Fin p → ℝ) (τ : ℝ) : ℝ :=
  (d : ℝ) * τ + ∑ i : Fin p, (a i - τ)⁺

/-- Defining equation for `topThresholdObj`. -/
theorem topThresholdObj_def {p : ℕ} (d : ℕ) (a : Fin p → ℝ) (τ : ℝ) :
    topThresholdObj d a τ = (d : ℝ) * τ + ∑ i : Fin p, (a i - τ)⁺ := by
  rw [topThresholdObj]

/-- Simp evaluation of `topThresholdObj`. -/
@[simp, grind =]
theorem topThresholdObj_apply {p : ℕ} (d : ℕ) (a : Fin p → ℝ) (τ : ℝ) :
    topThresholdObj d a τ = (d : ℝ) * τ + ∑ i : Fin p, (a i - τ)⁺ := by
  rw [topThresholdObj]

private theorem sum_posPart_decSort_sub {p : ℕ} (a : Fin p → ℝ) (τ : ℝ) :
    ∑ j : Fin p, (TauCeti.decSort a j - τ)⁺ = ∑ i : Fin p, (a i - τ)⁺ := by
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact Equiv.sum_comp (Tuple.sortDesc a) (fun i : Fin p ↦ (a i - τ)⁺)

/-- For every $d \le p$, $a : \mathrm{Fin}\,p \to \mathbb{R}$, and $\tau \ge 0$,
$\mathrm{Top}_d(a) \le d\tau + \sum_{i=1}^p (a_i - \tau)_+$. -/
theorem topEnergy_le_topThresholdObj {p d : ℕ} (hd : d ≤ p) (a : Fin p → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : topEnergy d a ≤ topThresholdObj d a τ := by
  rw [topEnergy_eq_sup'_powersetCard hd a, topThresholdObj_def]
  refine sup'_le _ _ fun S hS ↦ ?_
  have hScard : S.card ≤ d := (mem_powersetCard.1 hS).2.le
  calc ∑ i ∈ S, a i
      = ∑ i ∈ S, (τ + (a i - τ)) := sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ S, (τ + (a i - τ)⁺) :=
        sum_le_sum fun i _ ↦ add_le_add_right (le_posPart (a i - τ)) τ
    _ = (S.card : ℝ) * τ + ∑ i ∈ S, (a i - τ)⁺ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * τ + ∑ i : Fin p, (a i - τ)⁺ :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hτ)
          (sum_le_univ_sum_of_nonneg fun i ↦ posPart_nonneg (a i - τ))

/-- For every $d : \mathbb{N}$ (without assuming $d \le p$), $a : \mathrm{Fin}\,p \to \mathbb{R}$,
and $\tau \ge 0$, $\mathrm{Top}_d(a) \le d\tau + \sum_{i=1}^p (a_i - \tau)_+$. -/
theorem topEnergy_le_topThresholdObj_of_nonneg {p : ℕ} (d : ℕ) (a : Fin p → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : topEnergy d a ≤ topThresholdObj d a τ := by
  rcases le_total d p with hd | hd
  · exact topEnergy_le_topThresholdObj hd a hτ
  · calc topEnergy d a
        = topEnergy p a := by rw [topEnergy_of_le hd, topEnergy_of_le le_rfl]
      _ ≤ topThresholdObj p a τ := topEnergy_le_topThresholdObj le_rfl a hτ
      _ ≤ topThresholdObj d a τ := by
          rw [topThresholdObj_def, topThresholdObj_def]
          exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd) hτ) _

/-- The image of $[0, \infty)$ under `topThresholdObj d a` is bounded below by `topEnergy d a`. -/
theorem bddBelow_image_topThresholdObj {p : ℕ} (d : ℕ) (a : Fin p → ℝ) :
    BddBelow (topThresholdObj d a '' Set.Ici 0) := by
  refine ⟨topEnergy d a, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact topEnergy_le_topThresholdObj_of_nonneg d a hτ

private theorem topThresholdObj_eq_topEnergy_of_mem_Icc {p d : ℕ} (hdp : d < p)
    (a : Fin p → ℝ) {τ : ℝ} (hτ_low : TauCeti.decSort a ⟨d, hdp⟩ ≤ τ)
    (hτ_high : ∀ j : Fin p, j.val < d → τ ≤ TauCeti.decSort a j) :
    topThresholdObj d a τ = topEnergy d a := by
  rw [topThresholdObj_def, ← sum_posPart_decSort_sub a τ,
    ← sum_filter_add_sum_filter_not univ (fun j : Fin p ↦ j.val < d)]
  have htail : ∑ j : Fin p with ¬ j.val < d, (TauCeti.decSort a j - τ)⁺ = 0 := by
    refine sum_eq_zero fun j hj ↦ posPart_eq_zero.2 ?_
    have hdj : d ≤ j.val := not_lt.1 (mem_filter.1 hj).2
    have hle : TauCeti.decSort a j ≤ TauCeti.decSort a ⟨d, hdp⟩ :=
      TauCeti.decSort_antitone a (Fin.le_def.2 hdj)
    linarith
  have hhead : ∑ j : Fin p with j.val < d, (TauCeti.decSort a j - τ)⁺ =
      topEnergy d a - (d : ℝ) * τ := by
    have hcongr : ∑ j : Fin p with j.val < d, (TauCeti.decSort a j - τ)⁺ =
        ∑ j : Fin p with j.val < d, (TauCeti.decSort a j - τ) := by
      refine sum_congr rfl fun j hj ↦ posPart_eq_self.2 ?_
      linarith [hτ_high j (mem_filter.1 hj).2]
    have hconst : ∑ j : Fin p with j.val < d, τ = (d : ℝ) * τ := by
      rw [← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hdp.le]
      simp
    rw [hcongr, sum_sub_distrib, ← TauCeti.prefixSum_def, ← topEnergy_def, hconst]
  rw [htail, add_zero, hhead]
  ring

/-- For every $d : \mathbb{N}$ and nonnegative tuple $a : \mathrm{Fin}\,p \to \mathbb{R}$,
there exists $\tau \ge 0$ attaining `topThresholdObj d a τ = topEnergy d a`. -/
theorem exists_nonneg_topThresholdObj_eq_topEnergy {p : ℕ} (d : ℕ) {a : Fin p → ℝ}
    (ha : ∀ i, 0 ≤ a i) : ∃ τ ≥ 0, topThresholdObj d a τ = topEnergy d a := by
  rcases lt_or_ge d p with hdp | hpd
  · set j₀ : Fin p := ⟨d, hdp⟩
    have hj₀ : 0 ≤ TauCeti.decSort a j₀ := by
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact ha _
    refine ⟨TauCeti.decSort a j₀, hj₀, ?_⟩
    exact topThresholdObj_eq_topEnergy_of_mem_Icc hdp a le_rfl fun j hj ↦
      TauCeti.decSort_antitone a (Fin.le_def.2 hj.le)
  · refine ⟨0, le_rfl, ?_⟩
    rw [topThresholdObj_def, mul_zero, zero_add, topEnergy_of_le hpd]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sub_zero, posPart_eq_self.2 (ha i)]

/-- Variational threshold duality (`sInf` form): for every nonnegative tuple
$a : \mathrm{Fin}\,p \to \mathbb{R}$ and every $d : \mathbb{N}$,
$\mathrm{Top}_d(a) = \inf_{\tau \ge 0} \bigl\{ d\tau + \sum_{i=1}^p (a_i - \tau)_+ \bigr\}$. -/
theorem topEnergy_eq_sInf_topThresholdObj {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    topEnergy d a = sInf (topThresholdObj d a '' Set.Ici 0) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ((Set.nonempty_Ici (a := (0 : ℝ))).image (topThresholdObj d a)) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact topEnergy_le_topThresholdObj_of_nonneg d a hτ
  · obtain ⟨τ, hτ, hEq⟩ := exists_nonneg_topThresholdObj_eq_topEnergy d ha
    rw [← hEq]
    exact csInf_le (bddBelow_image_topThresholdObj d a) ⟨τ, hτ, rfl⟩

/-- Variational threshold duality (`iInf` form): for every nonnegative tuple
$a : \mathrm{Fin}\,p \to \mathbb{R}$ and every $d : \mathbb{N}$,
$\mathrm{Top}_d(a) = \inf_{\tau \ge 0} \bigl\{ d\tau + \sum_{i=1}^p (a_i - \tau)_+ \bigr\}$. -/
theorem topEnergy_eq_ciInf_topThresholdObj {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    topEnergy d a = ⨅ τ : {τ : ℝ // 0 ≤ τ}, topThresholdObj d a τ.val := by
  rw [topEnergy_eq_sInf_topThresholdObj d ha, iInf]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_range, Subtype.exists, exists_prop]

private theorem card_filter_lt_decSort {r : ℕ} (b : Fin r → ℝ) (t : ℝ) :
    #{j : Fin r | t < TauCeti.decSort b j} = #{i : Fin r | t < b i} := by
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact Finset.card_equiv (Tuple.sortDesc b) fun _ ↦ by simp

/-- Pointwise decomposition of the truncated exceedance count $\min(d, \#\{i : b_i > t\})$ into
indicators of the top-$d$ order statistics of $b$ under `TauCeti.decSort`. -/
theorem min_card_gt_eq_sum_indicator_Iio_decSort {r : ℕ} (d : ℕ) (b : Fin r → ℝ) (t : ℝ) :
    (min d #{i : Fin r | t < b i} : ℝ) =
      ∑ j : Fin r with j.val < d, (Set.Iio (TauCeti.decSort b j)).indicator (1 : ℝ → ℝ) t := by
  have hanti := TauCeti.decSort_antitone b
  have hcard_eq := card_filter_lt_decSort b t
  set m : ℕ := min d #{i : Fin r | t < b i}
  have hmr : m ≤ r :=
    (min_le_right d _).trans ((card_le_univ _).trans_eq (Fintype.card_fin r))
  have hm_card : #{j : Fin r | j.val < m} = m := card_filter_val_lt hmr
  have hfilter :
      (univ.filter fun j : Fin r ↦ j.val < d).filter (fun j : Fin r ↦ t < TauCeti.decSort b j) =
        univ.filter fun j : Fin r ↦ j.val < m := by
    ext j
    simp only [mem_filter, mem_univ, true_and, m, lt_min_iff]
    rw [← hcard_eq, Tuple.lt_card_gt_iff_apply_gt_of_antitone hanti]
  have hcongr :
      ∑ j : Fin r with j.val < d, (Set.Iio (TauCeti.decSort b j)).indicator (1 : ℝ → ℝ) t =
        ∑ j : Fin r with j.val < d, if t < TauCeti.decSort b j then (1 : ℝ) else 0 :=
    sum_congr rfl fun j _ ↦ by simp [Set.indicator, Set.mem_Iio]
  rw [hcongr, ← sum_filter, hfilter, sum_const, hm_card, nsmul_eq_mul, mul_one]
  exact_mod_cast rfl

private theorem integrableOn_Ioi_indicator_Iio (c : ℝ) :
    IntegrableOn ((Set.Iio c).indicator (1 : ℝ → ℝ)) (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hEq : (Set.Ioi (0 : ℝ)).indicator ((Set.Iio c).indicator (1 : ℝ → ℝ)) =
      (Set.Ioo (0 : ℝ) c).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases ht0 : 0 < t <;> by_cases htc : t < c <;>
      simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, ht0, htc]
  rw [hEq]
  exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo

private theorem setIntegral_Ioi_indicator_Iio {c : ℝ} (hc : 0 ≤ c) :
    (∫ t in Set.Ioi (0 : ℝ), (Set.Iio c).indicator (1 : ℝ → ℝ) t) = c := by
  rw [← integral_indicator measurableSet_Ioi]
  have hEq : (Set.Ioi (0 : ℝ)).indicator ((Set.Iio c).indicator (1 : ℝ → ℝ)) =
      (Set.Ioo (0 : ℝ) c).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases ht0 : 0 < t <;> by_cases htc : t < c <;>
      simp [Set.indicator, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, ht0, htc]
  rw [hEq, integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, sub_zero, max_eq_left hc]

/-- Deterministic layer-cake identity for `topEnergy`: for every nonnegative tuple
$b : \mathrm{Fin}\,r \to \mathbb{R}$,
$\mathrm{Top}_d(b) = \int_0^\infty \min(d, \#\{i : b_i > t\})\,dt$. -/
theorem topEnergy_eq_setIntegral_Ioi_min_card {r : ℕ} (d : ℕ) {b : Fin r → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    topEnergy d b = ∫ t in Set.Ioi (0 : ℝ), (min d #{i : Fin r | t < b i} : ℝ) := by
  simp_rw [min_card_gt_eq_sum_indicator_Iio_decSort d b]
  rw [integral_finsetSum _ fun j _ ↦ integrableOn_Ioi_indicator_Iio (TauCeti.decSort b j),
    topEnergy_def, TauCeti.prefixSum_def]
  refine sum_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ TauCeti.decSort b j := by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hb _
  exact (setIntegral_Ioi_indicator_Iio hnn).symm

/-! ### 3. Standard product Gaussian square moments -/

private theorem integral_sq_gaussianReal_zero_one :
    ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, NNReal.coe_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  exact h.symm

/-- Each coordinate $z \mapsto z_i^2$ is integrable under
`PaperLib.Analysis.stdGaussianPiMeasure p`. -/
theorem integrable_sq_eval_stdGaussianPiMeasure (p : ℕ) (i : Fin p) :
    Integrable (fun z : Fin p → ℝ ↦ z i ^ 2) (PaperLib.Analysis.stdGaussianPiMeasure p) := by
  have hmp := measurePreserving_eval (fun _ : Fin p ↦ gaussianReal 0 1) i
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [← hmp.map_eq] at hint
  rw [PaperLib.Analysis.stdGaussianPiMeasure_def]
  exact hint.comp_measurable hmp.measurable

/-- Under `PaperLib.Analysis.stdGaussianPiMeasure p`, $\mathbb{E}[Z_i^2] = 1$. -/
@[simp]
theorem integral_sq_eval_stdGaussianPiMeasure (p : ℕ) (i : Fin p) :
    ∫ z : Fin p → ℝ, z i ^ 2 ∂PaperLib.Analysis.stdGaussianPiMeasure p = 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin p ↦ gaussianReal 0 1) i
  have hmap := integral_map (μ := PaperLib.Analysis.stdGaussianPiMeasure p) (φ := eval i)
    hmp.measurable.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  dsimp only [eval] at hmap
  have hpush : (PaperLib.Analysis.stdGaussianPiMeasure p).map (eval i) = gaussianReal 0 1 := by
    rw [PaperLib.Analysis.stdGaussianPiMeasure_def]
    exact hmp.map_eq
  rw [← hmap, hpush, integral_sq_gaussianReal_zero_one]

/-- Under `PaperLib.Analysis.stdGaussianPiMeasure p`, the weighted sum of squares
$\sum_{i=1}^p \lambda_i Z_i^2$ is integrable. -/
theorem integrable_sum_mul_sq_stdGaussianPiMeasure {p : ℕ} (lam : Fin p → ℝ) :
    Integrable (fun z : Fin p → ℝ ↦ ∑ i : Fin p, lam i * z i ^ 2)
      (PaperLib.Analysis.stdGaussianPiMeasure p) :=
  integrable_finsetSum univ fun i _ ↦
    (integrable_sq_eval_stdGaussianPiMeasure p i).const_mul (lam i)

/-- Under `PaperLib.Analysis.stdGaussianPiMeasure p`,
$\mathbb{E}\bigl[\sum_{i=1}^p \lambda_i Z_i^2\bigr] = \sum_{i=1}^p \lambda_i$. -/
theorem integral_sum_mul_sq_stdGaussianPiMeasure {p : ℕ} (lam : Fin p → ℝ) :
    (∫ z : Fin p → ℝ, (∑ i : Fin p, lam i * z i ^ 2)
        ∂PaperLib.Analysis.stdGaussianPiMeasure p) =
      ∑ i : Fin p, lam i := by
  rw [integral_finsetSum univ fun i _ ↦
    (integrable_sq_eval_stdGaussianPiMeasure p i).const_mul (lam i)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_sq_eval_stdGaussianPiMeasure, mul_one]

/-! ### 4. The Mallat–Zeitouni conjecture predicates and equivalence -/

private theorem sum_sq_mulVec_of_mem_orthogonalGroup {p : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) (x : Fin p → ℝ) :
    ∑ i : Fin p, ((U *ᵥ x) i) ^ 2 = ∑ i : Fin p, x i ^ 2 := by
  have hdot : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose U x, Matrix.vecMul_vecMul,
      (Matrix.mem_orthogonalGroup_iff' _ _).1 hU, Matrix.vecMul_one]
  simpa only [dotProduct, sq] using hdot

/-- **Mallat–Zeitouni conjecture (Mallat and Zeitouni, 2011), reconstruction-error form**:
for every $1 \le d < p$, non-increasing variances $\lambda_1 \ge \cdots \ge \lambda_p \ge 0$, and
$U \in O(p)$, with $X = (\sqrt{\lambda_1} Z_1, \ldots, \sqrt{\lambda_p} Z_p)$ and
$Z \sim N(0, I_p)$,
$\mathbb{E}\sum_{j=d+1}^p X_{[j]}^2 \le \mathbb{E}\sum_{j=d+1}^p (U X)_{[j]}^2$. -/
def MallatZeitouniConjecture : Prop :=
  ∀ (p d : ℕ), 1 ≤ d → d < p →
    ∀ (lam : Fin p → ℝ), Antitone lam → (∀ i, 0 ≤ lam i) →
      ∀ U ∈ Matrix.orthogonalGroup (Fin p) ℝ,
        (∫ z, tailEnergy d (fun i ↦ lam i * z i ^ 2)
            ∂PaperLib.Analysis.stdGaussianPiMeasure p) ≤
          ∫ z, tailEnergy d (fun i ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2)
            ∂PaperLib.Analysis.stdGaussianPiMeasure p

/-- Defining equation for `MallatZeitouniConjecture`. -/
theorem mallatZeitouniConjecture_def :
    MallatZeitouniConjecture =
      (∀ (p d : ℕ), 1 ≤ d → d < p →
        ∀ (lam : Fin p → ℝ), Antitone lam → (∀ i, 0 ≤ lam i) →
          ∀ U ∈ Matrix.orthogonalGroup (Fin p) ℝ,
            (∫ z, tailEnergy d (fun i ↦ lam i * z i ^ 2)
                ∂PaperLib.Analysis.stdGaussianPiMeasure p) ≤
              ∫ z, tailEnergy d (fun i ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2)
                ∂PaperLib.Analysis.stdGaussianPiMeasure p) := by
  rw [MallatZeitouniConjecture]

/-- **Mallat–Zeitouni conjecture (Mallat and Zeitouni, 2011), retained-energy form**:
for every $1 \le d < p$, non-increasing variances $\lambda_1 \ge \cdots \ge \lambda_p \ge 0$, and
$U \in O(p)$, with $X = (\sqrt{\lambda_1} Z_1, \ldots, \sqrt{\lambda_p} Z_p)$ and
$Z \sim N(0, I_p)$,
$\mathbb{E}\sum_{j=1}^d (U X)_{[j]}^2 \le \mathbb{E}\sum_{j=1}^d X_{[j]}^2$. -/
def MallatZeitouniRetainedEnergyConjecture : Prop :=
  ∀ (p d : ℕ), 1 ≤ d → d < p →
    ∀ (lam : Fin p → ℝ), Antitone lam → (∀ i, 0 ≤ lam i) →
      ∀ U ∈ Matrix.orthogonalGroup (Fin p) ℝ,
        (∫ z, topEnergy d (fun i ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2)
            ∂PaperLib.Analysis.stdGaussianPiMeasure p) ≤
          ∫ z, topEnergy d (fun i ↦ lam i * z i ^ 2) ∂PaperLib.Analysis.stdGaussianPiMeasure p

/-- Defining equation for `MallatZeitouniRetainedEnergyConjecture`. -/
theorem mallatZeitouniRetainedEnergyConjecture_def :
    MallatZeitouniRetainedEnergyConjecture =
      (∀ (p d : ℕ), 1 ≤ d → d < p →
        ∀ (lam : Fin p → ℝ), Antitone lam → (∀ i, 0 ≤ lam i) →
          ∀ U ∈ Matrix.orthogonalGroup (Fin p) ℝ,
            (∫ z, topEnergy d (fun i ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2)
                ∂PaperLib.Analysis.stdGaussianPiMeasure p) ≤
              ∫ z, topEnergy d (fun i ↦ lam i * z i ^ 2)
                ∂PaperLib.Analysis.stdGaussianPiMeasure p) := by
  rw [MallatZeitouniRetainedEnergyConjecture]

/-- Equivalence of the reconstruction-error and retained-energy forms of the Mallat–Zeitouni
conjecture via orthogonal norm preservation $\|U X\|_2^2 = \|X\|_2^2$. -/
theorem mallatZeitouniConjecture_iff_retainedEnergy :
    MallatZeitouniConjecture ↔ MallatZeitouniRetainedEnergyConjecture := by
  have hint_split {p : ℕ} (d : ℕ) {f : (Fin p → ℝ) → Fin p → ℝ} (hf_cont : Continuous f)
      (hf_nn : ∀ z i, 0 ≤ f z i)
      (hf_int : Integrable (fun z ↦ ∑ i : Fin p, f z i)
        (PaperLib.Analysis.stdGaussianPiMeasure p)) :
      (∫ z, topEnergy d (f z) ∂PaperLib.Analysis.stdGaussianPiMeasure p) +
          (∫ z, tailEnergy d (f z) ∂PaperLib.Analysis.stdGaussianPiMeasure p) =
        ∫ z, (∑ i : Fin p, f z i) ∂PaperLib.Analysis.stdGaussianPiMeasure p := by
    have htop : Integrable (fun z ↦ topEnergy d (f z))
        (PaperLib.Analysis.stdGaussianPiMeasure p) := by
      refine hf_int.mono' (((continuous_topEnergy d).comp hf_cont).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (topEnergy_nonneg d (hf_nn z))]
      exact topEnergy_le_sum d (hf_nn z)
    have htail : Integrable (fun z ↦ tailEnergy d (f z))
        (PaperLib.Analysis.stdGaussianPiMeasure p) := by
      have hsub : (fun z ↦ tailEnergy d (f z)) =
          fun z ↦ (∑ i : Fin p, f z i) - topEnergy d (f z) := by
        ext z
        linarith [topEnergy_add_tailEnergy d (f z)]
      rw [hsub]
      exact hf_int.sub htop
    rw [← integral_add htop htail]
    exact integral_congr_ae (.of_forall fun z ↦ topEnergy_add_tailEnergy d (f z))
  have hsum_eq {p : ℕ} (d : ℕ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
      {U : Matrix (Fin p) (Fin p) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
      (∫ z, topEnergy d (fun i ↦ lam i * z i ^ 2) ∂PaperLib.Analysis.stdGaussianPiMeasure p) +
        (∫ z, tailEnergy d (fun i ↦ lam i * z i ^ 2) ∂PaperLib.Analysis.stdGaussianPiMeasure p) =
      (∫ z, topEnergy d (fun i ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2)
          ∂PaperLib.Analysis.stdGaussianPiMeasure p) +
        (∫ z, tailEnergy d (fun i ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2)
          ∂PaperLib.Analysis.stdGaussianPiMeasure p) := by
    have hpt (z : Fin p → ℝ) :
        ∑ i : Fin p, ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2 = ∑ i : Fin p, lam i * z i ^ 2 := by
      rw [sum_sq_mulVec_of_mem_orthogonalGroup hU]
      exact sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam i)]
    have hrot_cont : Continuous
        (fun z : Fin p → ℝ ↦ fun i : Fin p ↦ ((U *ᵥ fun j ↦ √(lam j) * z j) i) ^ 2) := by
      refine continuous_pi fun i ↦ ?_
      simp only [mulVec, dotProduct]
      fun_prop
    rw [hint_split d (by fun_prop) (fun z i ↦ mul_nonneg (hlam i) (sq_nonneg _))
        (integrable_sum_mul_sq_stdGaussianPiMeasure lam),
      hint_split d hrot_cont (fun _ _ ↦ sq_nonneg _)
        (by simpa only [hpt] using integrable_sum_mul_sq_stdGaussianPiMeasure lam)]
    simp_rw [hpt]
  refine ⟨fun h p d hd1 hdp lam hanti hlam U hU ↦ ?_,
    fun h p d hd1 hdp lam hanti hlam U hU ↦ ?_⟩
  · linarith [h p d hd1 hdp lam hanti hlam U hU, hsum_eq d hlam hU]
  · linarith [h p d hd1 hdp lam hanti hlam U hU, hsum_eq d hlam hU]

end ProbabilityTheory
