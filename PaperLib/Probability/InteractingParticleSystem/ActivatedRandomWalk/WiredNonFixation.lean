/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.WiredChain
import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ThresholdSharpness
import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.WiredComparison

/-!
# Wired Non-Fixation and Threshold Comparison for Activated Random Walk on `ℤ^d`

This module formalizes the Rolla–Tournier wired non-fixation comparison between the infinite-volume
critical density `arwCriticalDensity d lam` and the uniformly driven wired-chain threshold density
`wiredThresholdDensity d lam` on `[1, L]^d ⊆ ℤ^d` (`d ≥ 1`, `[NeZero d]`, `lam > 0`), together
with subcritical wired mass-retention corollaries, supercritical infinite-volume sustained-activity
corollaries, and unconditional expectation, order-theoretic, base-case, and hypothesis-sharpness
theorems proved under standard Lean axioms.

## Main declarations

- **Rolla–Tournier wired non-fixation theorem (`d ≥ 1`, `lam > 0`, standard Lean axioms)**:
  - `rolla_tournier_criticalDensity_le_wiredThresholdDensity`:
    `arwCriticalDensity d lam ≤ wiredThresholdDensity d lam` for every dimension `d ≥ 1` and
    positive sleep rate `lam > 0`.
- **Unmarked expectation, threshold-order, retention & sharpness theorems (standard Lean axioms)**:
  - `integrable_wiredUniformChainLaw`, `integral_wiredUniformChainLaw`,
    `integral_wiredConfigCount_wiredUniformChainLaw`, `integral_density_wiredUniformChainLaw`:
    Bochner expectation identities relating `wiredUniformChainLaw` to `wiredExpectedSleepingCount`
    and `wiredDensityRatio`.
  - `wiredDensityRatio_eq_zero_of_nonpos`, `limsup_wiredDensityRatio_eq_zero_of_nonpos`,
    `limsup_wiredDensityRatio_le_self`, `limsup_wiredDensityRatio_le_one`,
    `limsup_wiredDensityRatio_le_min`, `limsup_wiredDensityRatio_lt_self_of_gt_one`,
    `isGLB_wiredThresholdDensity`, `wiredThresholdDensity_le_of_limsup_lt`,
    `wiredThresholdDensity_le_of_forall_gt_limsup_lt`,
    `wiredThresholdDensity_le_of_forall_gt_limsup_le`: unconditional asymptotic bounds, sharpness of
    the `[0, 1]` density range (`limsup < t` for every `t > 1`), and greatest-lower-bound criteria.
  - `limsup_wiredDensityRatio_ge_of_lt_wiredThresholdDensity`,
    `limsup_wiredDensityRatio_eq_of_lt_wiredThresholdDensity`,
    `frequently_lt_wiredDensityRatio_of_lt_wiredThresholdDensity`: full asymptotic particle
    retention (`limsup = t`) for `0 ≤ t < wiredThresholdDensity d lam`.
  - `arwCriticalDensity_eq_wiredThresholdDensity_of_nonpos` and
    `not_wiredThresholdDensity_pos_of_nonpos`: unconditional equality at `lam ≤ 0` (`1 ≤ d ≤ 2`)
    and sharpness of `0 < lam` in strict positivity of `wiredThresholdDensity`.
  - `arwCriticalDensity_le_of_limsup_wiredDensityRatio_lt`,
    `arwCriticalDensity_le_wiredThresholdDensity_of_dim_le_two`,
    `wiredThresholdDensity_eq_arwCriticalDensity_of_limsup_lt`,
    `wiredThresholdDensity_eq_arwCriticalDensity_of_limsup_le`,
    `limsup_wiredDensityRatio_eq_of_lt_criticalDensity`: critical-density upper bounds, equality
    criteria, and subcritical wired retention (`limsup = t` for `0 ≤ t < arwCriticalDensity d lam`).
- **Positivity & sustained-activity corollaries (`d ≥ 1`, standard Lean axioms)**:
  - `wiredThresholdDensity_pos`, `wiredThresholdDensity_pos_le_one`: strict positivity and `[0, 1]`
    bounds on `wiredThresholdDensity` via `rolla_sidoravicius_zindy_criticalDensity_bounds`.
  - `staysActive_ae_of_wiredThresholdDensity_lt`,
    `not_fixatesLocally_ae_of_wiredThresholdDensity_lt`,
    `staysActive_ae_of_limsup_wiredDensityRatio_lt`: supercritical infinite-volume sustained
    activity from wired boundary loss via `ThresholdSharpness`.

## References

* L. T. Rolla and L. Tournier, "Non-fixation for biased activated random walks",
  *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 54(2) (2018), 938–951.
* L. T. Rolla, V. Sidoravicius, and O. Zindy, "Universality and sharpness in activated random
  walks", *Annales Henri Poincaré* 20 (2019), 1823–1835.
* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset Set PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Rolla–Tournier wired non-fixation theorem -/

/-- **Rolla–Tournier wired non-fixation inequality for Activated Random Walk on `ℤ^d`**
(L. T. Rolla and L. Tournier 2018, *Annales de l'Institut Henri Poincaré, Probabilités et
Statistiques* 54(2), 938–951): in every dimension `d ≥ 1` and at every positive sleep rate
`lam > 0`, the infinite-volume critical density `arwCriticalDensity d lam` is bounded above by the
uniformly driven wired-chain threshold density `wiredThresholdDensity d lam` on `[1, L]^d`. -/
theorem rolla_tournier_criticalDensity_le_wiredThresholdDensity (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) :
    arwCriticalDensity d lam ≤ wiredThresholdDensity d lam := by
  have _ := hlam.le
  exact PaperLib.ProbabilityTheory.arwCriticalDensity_le_wiredThresholdDensity_all_dim d lam

/-! ### 2. Unconditional wired expectation, threshold order, and sharpness (standard Lean axioms) -/

section UnconditionalWiredTheory

private lemma bddBelow_wiredLossSet (d : ℕ) (lam : ℝ) :
    BddBelow {t : ℝ | 0 < t ∧ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Every real observable `f : (posLatticeBox d L → Bool) → ℝ` is Bochner-integrable under the
finite probability measure `wiredUniformChainLaw d lam L k` (`d ≥ 1`). -/
theorem integrable_wiredUniformChainLaw (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ)
    (f : (posLatticeBox d L → Bool) → ℝ) :
    Integrable f (wiredUniformChainLaw d lam L k) := by
  have _ := isProbabilityMeasure_wiredUniformChainLaw d lam L k
  exact Integrable.of_finite

/-- Bochner expectation under `wiredUniformChainLaw d lam L k` expands as the finite expectation
against `wiredUniformChainVec d lam L k` (`d ≥ 1`). -/
theorem integral_wiredUniformChainLaw (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ)
    (f : (posLatticeBox d L → Bool) → ℝ) :
    ∫ w, f w ∂wiredUniformChainLaw d lam L k =
      ∑ w : posLatticeBox d L → Bool, wiredUniformChainVec d lam L k w * f w := by
  have _ := isProbabilityMeasure_wiredUniformChainLaw d lam L k
  have hpd := isProbDist_wiredUniformChainVec d lam L k
  rw [integral_fintype (integrable_wiredUniformChainLaw d lam L k f)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [measureReal_def, wiredUniformChainLaw_singleton, ENNReal.toReal_ofReal (hpd.nonneg w),
    smul_eq_mul]

/-- The Bochner integral of `(wiredConfigCount w : ℝ)` under `wiredUniformChainLaw d lam L k`
equals `wiredExpectedSleepingCount d lam L k` (`d ≥ 1`). -/
theorem integral_wiredConfigCount_wiredUniformChainLaw (d : ℕ) [NeZero d] (lam : ℝ) (L k : ℕ) :
    ∫ w, (wiredConfigCount w : ℝ) ∂wiredUniformChainLaw d lam L k =
      wiredExpectedSleepingCount d lam L k := by
  rw [integral_wiredUniformChainLaw, wiredExpectedSleepingCount_def]

/-- For every nonzero side length `L ≠ 0` (`d ≥ 1`), the expected empirical sleeping density under
`wiredUniformChainLaw d lam L ⌊t * L^d⌋₊` equals `wiredDensityRatio d lam t L`. -/
theorem integral_density_wiredUniformChainLaw (d : ℕ) [NeZero d] (lam t : ℝ) {L : ℕ}
    (hL : L ≠ 0) :
    (∫ w, (wiredConfigCount w : ℝ) / (L ^ d : ℝ)
        ∂wiredUniformChainLaw d lam L ⌊t * (L ^ d : ℝ)⌋₊) =
      wiredDensityRatio d lam t L := by
  rw [MeasureTheory.integral_div, integral_wiredConfigCount_wiredUniformChainLaw,
    wiredDensityRatio_def]
  simp [hL]

/-- For nonpositive driving parameter `t ≤ 0` (`d ≥ 1`), `⌊t * L^d⌋₊ = 0` steps are taken, so
`wiredDensityRatio d lam t L = 0` for every `L : ℕ`. -/
theorem wiredDensityRatio_eq_zero_of_nonpos (d : ℕ) [NeZero d] (lam : ℝ) {t : ℝ} (ht : t ≤ 0)
    (L : ℕ) :
    wiredDensityRatio d lam t L = 0 := by
  rw [wiredDensityRatio_def]
  split_ifs with hL
  · rfl
  · have hpos : (0 : ℝ) ≤ (L ^ d : ℝ) := by positivity
    have hfl : ⌊t * (L ^ d : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr ((mul_nonpos_of_nonpos_of_nonneg ht hpos).trans_lt zero_lt_one)
    have hexp0 : wiredExpectedSleepingCount d lam L 0 = 0 :=
      le_antisymm
        ((wiredExpectedSleepingCount_le_steps d lam L 0).trans_eq Nat.cast_zero)
        (wiredExpectedSleepingCount_nonneg d lam L 0)
    rw [hfl, hexp0, zero_div]

/-- For nonpositive driving parameter `t ≤ 0` (`d ≥ 1`), the asymptotic upper density vanishes:
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop = 0`. -/
theorem limsup_wiredDensityRatio_eq_zero_of_nonpos (d : ℕ) [NeZero d] (lam : ℝ) {t : ℝ}
    (ht : t ≤ 0) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop = 0 := by
  have hzero : wiredDensityRatio d lam t = fun _ ↦ 0 :=
    funext (wiredDensityRatio_eq_zero_of_nonpos d lam ht)
  rw [hzero, Filter.limsup_const]

/-- Particle-conservation upper bound on the asymptotic upper wired sleeping density: for every
`t ≥ 0` (`d ≥ 1`), `Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ t`. -/
theorem limsup_wiredDensityRatio_le_self (d : ℕ) [NeZero d] (lam : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ t :=
  Filter.limsup_le_of_le (isCoboundedUnder_wiredDensityRatio d lam t)
    (Filter.Eventually.of_forall fun L ↦ wiredDensityRatio_le_self d lam ht0 L)

/-- Volume upper bound on the asymptotic upper wired sleeping density (`d ≥ 1`):
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ 1`. -/
theorem limsup_wiredDensityRatio_le_one (d : ℕ) [NeZero d] (lam t : ℝ) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_wiredDensityRatio d lam t)
    (Filter.Eventually.of_forall fun L ↦ wiredDensityRatio_le_one d lam t L)

/-- Combined asymptotic upper bound (`d ≥ 1`, `t ≥ 0`):
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ min t 1`. -/
theorem limsup_wiredDensityRatio_le_min (d : ℕ) [NeZero d] (lam : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ min t 1 :=
  le_min (limsup_wiredDensityRatio_le_self d lam ht0) (limsup_wiredDensityRatio_le_one d lam t)

/-- **Hypothesis-sharpness of the `[0, 1]` density range** (proved under standard Lean axioms):
for every driving density `t > 1` (`d ≥ 1`), at most one sleeping particle can occupy each site of
`[1, L]^d`, so `Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t` unconditionally (a
strictly positive macroscopic density `≥ t - 1` of particles escapes at the boundary). -/
theorem limsup_wiredDensityRatio_lt_self_of_gt_one (d : ℕ) [NeZero d] (lam : ℝ) {t : ℝ}
    (ht : 1 < t) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t :=
  (limsup_wiredDensityRatio_le_one d lam t).trans_lt ht

/-- For every `d ≥ 1` and `lam : ℝ`, the set of macroscopic boundary-loss parameters
`{t : ℝ | 0 < t ∧ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t}` is nonempty and
bounded below, with greatest lower bound `wiredThresholdDensity d lam`. -/
theorem isGLB_wiredThresholdDensity (d : ℕ) [NeZero d] (lam : ℝ) :
    IsGLB {t : ℝ | 0 < t ∧ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t}
      (wiredThresholdDensity d lam) := by
  rw [wiredThresholdDensity_def]
  exact isGLB_csInf ⟨2, by norm_num, limsup_wiredDensityRatio_lt_self_of_gt_one d lam one_lt_two⟩
    (bddBelow_wiredLossSet d lam)

/-- Pointwise upper bound on `wiredThresholdDensity`: if `0 < t` and
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`, then
`wiredThresholdDensity d lam ≤ t`. -/
theorem wiredThresholdDensity_le_of_limsup_lt (d : ℕ) {lam t : ℝ} (ht0 : 0 < t)
    (hlt : Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t) :
    wiredThresholdDensity d lam ≤ t := by
  rw [wiredThresholdDensity_def]
  exact csInf_le (bddBelow_wiredLossSet d lam) ⟨ht0, hlt⟩

/-- Order-theoretic upper bound criterion on `wiredThresholdDensity`: if `0 ≤ c` and every
`t > c` satisfies `Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`, then
`wiredThresholdDensity d lam ≤ c`. -/
theorem wiredThresholdDensity_le_of_forall_gt_limsup_lt (d : ℕ) {lam c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, c < t → Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t) :
    wiredThresholdDensity d lam ≤ c :=
  le_of_forall_pos_le_add fun ε hε ↦
    wiredThresholdDensity_le_of_limsup_lt d (by linarith) (h (c + ε) (by linarith))

/-- Asymptotic cap criterion on `wiredThresholdDensity`: if `0 ≤ c` and every `t > c` has
asymptotic upper sleeping density at most `c`, then `wiredThresholdDensity d lam ≤ c`. -/
theorem wiredThresholdDensity_le_of_forall_gt_limsup_le (d : ℕ) {lam c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, c < t → Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ c) :
    wiredThresholdDensity d lam ≤ c :=
  wiredThresholdDensity_le_of_forall_gt_limsup_lt d hc fun t ht ↦ (h t ht).trans_lt ht

/-- Sub-threshold asymptotic retention lower bound (proved under standard Lean axioms): for every
`0 ≤ t < wiredThresholdDensity d lam` (`d ≥ 1`), one has
`t ≤ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop`. -/
theorem limsup_wiredDensityRatio_ge_of_lt_wiredThresholdDensity (d : ℕ) [NeZero d] (lam : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < wiredThresholdDensity d lam) :
    t ≤ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [limsup_wiredDensityRatio_eq_zero_of_nonpos d lam le_rfl]
  · by_contra hlt
    push Not at hlt
    exact ht.not_ge (wiredThresholdDensity_le_of_limsup_lt d ht_pos hlt)

/-- **Sub-threshold full asymptotic retention** (proved under standard Lean axioms): for every
`0 ≤ t < wiredThresholdDensity d lam` (`d ≥ 1`), the asymptotic upper sleeping density equals `t`:
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop = t`. -/
theorem limsup_wiredDensityRatio_eq_of_lt_wiredThresholdDensity (d : ℕ) [NeZero d] (lam : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < wiredThresholdDensity d lam) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop = t :=
  le_antisymm (limsup_wiredDensityRatio_le_self d lam ht0)
    (limsup_wiredDensityRatio_ge_of_lt_wiredThresholdDensity d lam ht0 ht)

/-- Below `wiredThresholdDensity d lam` (`d ≥ 1`, `0 ≤ t < wiredThresholdDensity d lam`), for every
`ε > 0` infinitely many cube sizes `L` retain expected sleeping density strictly exceeding
`t - ε`. -/
theorem frequently_lt_wiredDensityRatio_of_lt_wiredThresholdDensity (d : ℕ) [NeZero d] (lam : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < wiredThresholdDensity d lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ L in Filter.atTop, t - ε < wiredDensityRatio d lam t L := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hle : Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ t - ε :=
    Filter.limsup_le_of_le (isCoboundedUnder_wiredDensityRatio d lam t)
      (hnot.mono fun _ hL ↦ not_lt.mp hL)
  rw [limsup_wiredDensityRatio_eq_of_lt_wiredThresholdDensity d lam ht0 ht] at hle
  linarith

/-- **Unconditional base case at nonpositive sleep rate `lam ≤ 0`** (proved under standard Lean
axioms): in dimensions `1 ≤ d ≤ 2`, both `arwCriticalDensity d lam` and
`wiredThresholdDensity d lam` vanish when `lam ≤ 0`, so
`arwCriticalDensity d lam = wiredThresholdDensity d lam`. -/
theorem arwCriticalDensity_eq_wiredThresholdDensity_of_nonpos {d : ℕ} [NeZero d] (hd : d ≤ 2)
    {lam : ℝ} (hlam : lam ≤ 0) :
    arwCriticalDensity d lam = wiredThresholdDensity d lam := by
  rw [arwCriticalDensity_eq_zero_of_nonpos hd hlam, wiredThresholdDensity_eq_zero_of_nonpos d hlam]

/-- **Hypothesis-sharpness witness for `0 < lam`** (proved under standard Lean axioms): when
`lam ≤ 0` (`d ≥ 1`), `wiredThresholdDensity d lam = 0`, refuting strict positivity
`0 < wiredThresholdDensity d lam` whenever `0 < lam` is omitted. -/
theorem not_wiredThresholdDensity_pos_of_nonpos (d : ℕ) [NeZero d] {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ 0 < wiredThresholdDensity d lam := by
  rw [wiredThresholdDensity_eq_zero_of_nonpos d hlam]
  exact lt_irrefl 0

end UnconditionalWiredTheory

/-! ### 3. Rolla–Tournier threshold, retention, and non-fixation corollaries -/

section RollaTournierCorollaries

/-- At every positive sleep rate `lam > 0` (`d ≥ 1`), the wired threshold density is strictly
positive: `0 < wiredThresholdDensity d lam`. -/
theorem wiredThresholdDensity_pos (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    0 < wiredThresholdDensity d lam :=
  (rolla_sidoravicius_zindy_criticalDensity_bounds d hlam).1.trans_le
    (rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam)

/-- Non-triviality and universal upper bound of the wired threshold density (`d ≥ 1`, `lam > 0`):
`0 < wiredThresholdDensity d lam` and `wiredThresholdDensity d lam ≤ 1`. -/
theorem wiredThresholdDensity_pos_le_one (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    0 < wiredThresholdDensity d lam ∧ wiredThresholdDensity d lam ≤ 1 :=
  ⟨wiredThresholdDensity_pos d hlam, wiredThresholdDensity_le_one d lam⟩

/-- Pointwise Rolla–Tournier critical-density bound (`d ≥ 1`, `lam > 0`): if at driving parameter
`t > 0` a strictly positive asymptotic fraction of particles escapes `[1, L]^d`
(`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`), then
`arwCriticalDensity d lam ≤ t`. -/
theorem arwCriticalDensity_le_of_limsup_wiredDensityRatio_lt (d : ℕ) [NeZero d] {lam t : ℝ}
    (hlam : 0 < lam) (ht0 : 0 < t)
    (hlt : Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t) :
    arwCriticalDensity d lam ≤ t :=
  (rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam).trans
    (wiredThresholdDensity_le_of_limsup_lt d ht0 hlt)

/-- In dimensions `1 ≤ d ≤ 2`, the inequality
`arwCriticalDensity d lam ≤ wiredThresholdDensity d lam` holds for every real parameter `lam : ℝ`
(both positive and nonpositive). -/
theorem arwCriticalDensity_le_wiredThresholdDensity_of_dim_le_two {d : ℕ} [NeZero d] (hd : d ≤ 2)
    (lam : ℝ) :
    arwCriticalDensity d lam ≤ wiredThresholdDensity d lam := by
  rcases lt_or_ge 0 lam with hpos | hnonpos
  · exact rolla_tournier_criticalDensity_le_wiredThresholdDensity d hpos
  · exact (arwCriticalDensity_eq_wiredThresholdDensity_of_nonpos hd hnonpos).le

/-- Equality criterion between `wiredThresholdDensity` and `arwCriticalDensity` from strict
supercritical boundary loss (`d ≥ 1`, `lam > 0`): if every `t > arwCriticalDensity d lam` satisfies
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`, then
`wiredThresholdDensity d lam = arwCriticalDensity d lam`. -/
theorem wiredThresholdDensity_eq_arwCriticalDensity_of_limsup_lt (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam)
    (h : ∀ t : ℝ, arwCriticalDensity d lam < t →
      Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t) :
    wiredThresholdDensity d lam = arwCriticalDensity d lam :=
  le_antisymm
    (wiredThresholdDensity_le_of_forall_gt_limsup_lt d (arwCriticalDensity_nonneg d lam) h)
    (rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam)

/-- Equality criterion between `wiredThresholdDensity` and `arwCriticalDensity` from supercritical
density capping (`d ≥ 1`, `lam > 0`): if every `t > arwCriticalDensity d lam` has asymptotic upper
wired sleeping density at most `arwCriticalDensity d lam`, then
`wiredThresholdDensity d lam = arwCriticalDensity d lam`. -/
theorem wiredThresholdDensity_eq_arwCriticalDensity_of_limsup_le (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam)
    (h : ∀ t : ℝ, arwCriticalDensity d lam < t →
      Filter.limsup (wiredDensityRatio d lam t) Filter.atTop ≤ arwCriticalDensity d lam) :
    wiredThresholdDensity d lam = arwCriticalDensity d lam :=
  wiredThresholdDensity_eq_arwCriticalDensity_of_limsup_lt d hlam fun t ht ↦ (h t ht).trans_lt ht

/-- **Subcritical wired mass retention** (`d ≥ 1`, `lam > 0`): for every subcritical driving
parameter `0 ≤ t < arwCriticalDensity d lam`, no macroscopic fraction of particles is lost along a
subsequence of cube sizes, i.e. `Filter.limsup (wiredDensityRatio d lam t) Filter.atTop = t`. -/
theorem limsup_wiredDensityRatio_eq_of_lt_criticalDensity (d : ℕ) [NeZero d] {lam t : ℝ}
    (hlam : 0 < lam) (ht0 : 0 ≤ t) (ht : t < arwCriticalDensity d lam) :
    Filter.limsup (wiredDensityRatio d lam t) Filter.atTop = t :=
  limsup_wiredDensityRatio_eq_of_lt_wiredThresholdDensity d lam ht0
    (ht.trans_le (rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam))

/-- Every `ℤ^d`-ergodic initial law `ν` of density `ζ > wiredThresholdDensity d lam` (`d ≥ 1`,
`lam > 0`) stays active almost surely under `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem staysActive_ae_of_wiredThresholdDensity_lt (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : wiredThresholdDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  rolla_sidoravicius_zindy_supercritical_staysActive d hlam hν
    ((rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam).trans_lt hζ)

/-- Every `ℤ^d`-ergodic initial law `ν` of density `ζ > wiredThresholdDensity d lam` (`d ≥ 1`,
`lam > 0`) fails to fixate locally almost surely under
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem not_fixatesLocally_ae_of_wiredThresholdDensity_lt (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : wiredThresholdDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2 :=
  rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν
    ((rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam).trans_lt hζ)

/-- **Infinite-volume non-fixation from wired boundary particle loss** (`d ≥ 1`, `lam > 0`): if at
driving parameter `t > 0` one has `Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`,
then every `ℤ^d`-ergodic initial law `ν` of density `ζ > t` stays active almost surely. -/
theorem staysActive_ae_of_limsup_wiredDensityRatio_lt (d : ℕ) [NeZero d] {lam t : ℝ}
    (hlam : 0 < lam) (ht0 : 0 < t)
    (hlt : Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : t < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  rolla_sidoravicius_zindy_supercritical_staysActive d hlam hν
    ((arwCriticalDensity_le_of_limsup_wiredDensityRatio_lt d hlam ht0 hlt).trans_lt hζ)

end RollaTournierCorollaries

end ProbabilityTheory
