module

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Probability.BorelCantelli.AdjacentDiff
import PaperLib.Probability.BorelCantelli.FatouSet
import PaperLib.Probability.BorelCantelli.KochenStone
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage

/-!
# Partial Maxima, Hewitt–Savage Zero–One Dichotomy, and Robbins–Siegmund–Klass Series Criteria

Pathwise partial maxima `ProbabilityTheory.prefixSupMax` of real-valued stochastic sequences and
the complete almost-sure lower-envelope zero–one series criterion of Barndorff-Nielsen,
Robbins–Siegmund, Kiefer, and Klass for independent and identically distributed real random
variables (`ProbabilityTheory.IsIIDSample`):

- `prefixSupMax ξ n ω` (`0` at `n = 0` and `(Finset.range n).sup' _ (fun i ↦ ξ i ω)` for `n ≥ 1`),
  recurrence, monotonicity on `Set.Ici 1`, measurability, sublevel and adjacent-exit probabilities
  under `IsIIDSample`, and the unconditional Hewitt–Savage zero–one law
  `μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 ∨ ... = 1`.
- Non-vanishing tail (`ν.real (Set.Ioi (u n)) → c > 0`) and bounded normalized-tail
  (`liminf (n * ν.real (Set.Ioi (u n))) < ⊤`) regimes without monotonicity on `u`.
- The Robbins–Siegmund–Klass criterion for `MonotoneOn u (Set.Ici 1)`: backward Barndorff-Nielsen
  convergence (`= 0`), greedy-thinning + dyadic-shell Kochen–Stone divergence (`= 1`), and the
  complete necessary and sufficient dichotomy (`measure_limsup_prefixSupMax_le_eq_zero_iff`).
- Canonical `expMeasure 1` envelope witnesses (`u_n = log n` and `u_n = (1 / 2) * log n`) and a
  comonotonic `expMeasure 1` witness achieving measure `1 - Real.exp (-1) ∈ (0, 1)`.

## Main declarations

- `ProbabilityTheory.prefixSupMax`, `ProbabilityTheory.prefixSupMax_def`,
  `ProbabilityTheory.prefixSupMax_apply`, `ProbabilityTheory.prefixSupMax_zero`,
  `ProbabilityTheory.prefixSupMax_one`, `ProbabilityTheory.prefixSupMax_succ`,
  `ProbabilityTheory.measurable_prefixSupMax`, `ProbabilityTheory.prefixSupMax_mono`,
  `ProbabilityTheory.prefixSupMax_le_iff`,
  `ProbabilityTheory.measureReal_prefixSupMax_le_of_isIIDSample`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample`.
- `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_of_eventually_le_tail`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_of_tendsto_pos`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_liminf_lt_top`.
- `ProbabilityTheory.measureReal_prefixSupMax_sdiff_succ_eq_of_isIIDSample`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_of_summable`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_tendsto_of_not_summable`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_of_not_summable`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_zero_iff`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_eq_one_iff`,
  `ProbabilityTheory.ae_eventually_lt_prefixSupMax_iff`.
- `ProbabilityTheory.measure_limsup_prefixSupMax_le_log_expMeasure_eq_one`,
  `ProbabilityTheory.measure_limsup_prefixSupMax_le_half_log_expMeasure_eq_zero`,
  `ProbabilityTheory.measureReal_limsup_prefixSupMax_comonotonic_expMeasure_eq`.

## References

* Kateryna Akbash, Ivan Matsak, *On asymptotic behavior of almost surely extreme values of
  independent random variables*, arXiv:2503.20487 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Partial Maxima, Sample Factorization, and Hewitt–Savage Zero–One Law -/

section PrefixSupMaxBasic

/-- Partial maximum of the first `n` coordinates of a real-valued sequence `ξ : ℕ → Ω → ℝ`, equal
to `0` at horizon `n = 0` and `(Finset.range n).sup' _ (fun i ↦ ξ i ω)` for `n ≥ 1`. -/
noncomputable def prefixSupMax {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : n = 0 then 0
  else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) (fun i ↦ ξ i ω)

/-- Function-level definitional unfolding of `ProbabilityTheory.prefixSupMax`. -/
lemma prefixSupMax_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) :
    prefixSupMax ξ n = fun ω ↦
      if hn : n = 0 then 0
      else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) (fun i ↦ ξ i ω) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.prefixSupMax`. -/
lemma prefixSupMax_apply {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prefixSupMax ξ n ω =
      if hn : n = 0 then 0
      else (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn) (fun i ↦ ξ i ω) := by rfl

/-- Unfolding of `ProbabilityTheory.prefixSupMax` as `Finset.sup'` for positive horizon `1 ≤ n`. -/
lemma prefixSupMax_of_one_le {Ω : Type*} (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    prefixSupMax ξ n ω =
      (Finset.range n).sup'
        (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hn)) (fun i ↦ ξ i ω) := by
  rw [prefixSupMax_apply, dite_eq_right (Nat.one_le_iff_ne_zero.mp hn)]

/-- At horizon `0`, `prefixSupMax ξ 0 ω` equals `0`. -/
@[simp, grind =]
lemma prefixSupMax_zero {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) : prefixSupMax ξ 0 ω = 0 := by rfl

/-- At horizon `1`, `prefixSupMax ξ 1 ω` equals `ξ 0 ω`. -/
@[simp, grind =]
lemma prefixSupMax_one {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) : prefixSupMax ξ 1 ω = ξ 0 ω := by
  simp [prefixSupMax_apply]

/-- One-step recurrence `prefixSupMax ξ (n + 1) ω = max (prefixSupMax ξ n ω) (ξ n ω)` for `1 ≤ n`.
-/
theorem prefixSupMax_succ {Ω : Type*} (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    prefixSupMax ξ (n + 1) ω = max (prefixSupMax ξ n ω) (ξ n ω) := by
  have hne : (Finset.range n).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [prefixSupMax_of_one_le ξ (Nat.le_add_right_of_le hn) ω, prefixSupMax_of_one_le ξ hn ω]
  simp only [Finset.range_add_one, Finset.sup'_insert hne, max_comm]

/-- Unconditional two-step recurrence
`prefixSupMax ξ (n + 2) ω = max (prefixSupMax ξ (n + 1) ω) (ξ (n + 1) ω)`. -/
@[simp, grind =]
lemma prefixSupMax_add_two {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prefixSupMax ξ (n + 2) ω = max (prefixSupMax ξ (n + 1) ω) (ξ (n + 1) ω) :=
  prefixSupMax_succ ξ (Nat.succ_pos n) ω

/-- Upper-bound property `ξ i ω ≤ prefixSupMax ξ n ω` for every `i < n`. -/
theorem le_prefixSupMax {Ω : Type*} (ξ : ℕ → Ω → ℝ) {i n : ℕ} (hi : i < n) (ω : Ω) :
    ξ i ω ≤ prefixSupMax ξ n ω := by
  rw [prefixSupMax_of_one_le ξ (Nat.one_le_of_lt hi) ω]
  exact Finset.le_sup' (fun j ↦ ξ j ω) (Finset.mem_range.mpr hi)

/-- Sublevel characterization `prefixSupMax ξ n ω ≤ u ↔ ∀ i < n, ξ i ω ≤ u` for `1 ≤ n`. -/
theorem prefixSupMax_le_iff {Ω : Type*} {ξ : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) {u : ℝ} {ω : Ω} :
    prefixSupMax ξ n ω ≤ u ↔ ∀ i < n, ξ i ω ≤ u := by
  rw [prefixSupMax_of_one_le ξ hn ω, Finset.sup'_le_iff]
  simp only [Finset.mem_range]

/-- Horizon monotonicity `prefixSupMax ξ m ω ≤ prefixSupMax ξ n ω` whenever `1 ≤ m` and `m ≤ n`. -/
theorem prefixSupMax_mono {Ω : Type*} (ξ : ℕ → Ω → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ω : Ω) : prefixSupMax ξ m ω ≤ prefixSupMax ξ n ω :=
  (prefixSupMax_le_iff hm).mpr fun _i hi ↦ le_prefixSupMax ξ (hi.trans_le hmn) ω

/-- `n ↦ prefixSupMax ξ n ω` is monotone on `Set.Ici 1` for every `ω : Ω`. -/
theorem monotoneOn_prefixSupMax {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    MonotoneOn (fun n ↦ prefixSupMax ξ n ω) (Set.Ici 1) :=
  fun _ hm _ _ hmn ↦ prefixSupMax_mono ξ hm hmn ω

/-- Sublevel event representation `{ω | prefixSupMax ξ n ω ≤ u} = ⋂ i < n, ξ i ⁻¹' (Set.Ioi u)ᶜ`
for `1 ≤ n`. -/
theorem setOf_prefixSupMax_le_eq_biInter {Ω : Type*} (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (u : ℝ) : {ω : Ω | prefixSupMax ξ n ω ≤ u} = ⋂ i < n, ξ i ⁻¹' (Set.Ioi u)ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, prefixSupMax_le_iff hn, Set.mem_iInter, Set.mem_preimage,
    Set.mem_compl_iff, Set.mem_Ioi, not_lt]

/-- Measurability of `prefixSupMax ξ n` assuming measurability of `ξ i` for `i < n`. -/
theorem measurable_prefixSupMax_of_lt {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {n : ℕ}
    (hξ : ∀ i < n, Measurable (ξ i)) : Measurable (prefixSupMax ξ n) := by
  induction n with
  | zero =>
    change Measurable (fun _ : Ω ↦ (0 : ℝ))
    exact measurable_const
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · change Measurable (ξ 0)
      exact hξ 0 Nat.zero_lt_one
    · have hrec : prefixSupMax ξ (m + 1) = fun ω ↦ max (prefixSupMax ξ m ω) (ξ m ω) :=
        funext (prefixSupMax_succ ξ hm)
      rw [hrec]
      exact (ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi)).max (hξ m (Nat.lt_succ_self m))

/-- Measurability of `prefixSupMax ξ n` for a sequence of measurable random variables `ξ`. -/
theorem measurable_prefixSupMax {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i : ℕ, Measurable (ξ i)) (n : ℕ) : Measurable (prefixSupMax ξ n) :=
  measurable_prefixSupMax_of_lt fun i _ ↦ hξ i

/-- Exact `ℝ≥0∞`-probability formula `μ {ω | prefixSupMax ξ n ω ≤ u} = (1 - ν (Set.Ioi u)) ^ n`
for `1 ≤ n` and `IsIIDSample ξ ν μ`. -/
theorem measure_prefixSupMax_le_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω} (hξ : IsIIDSample ξ ν μ) {n : ℕ}
    (hn : 1 ≤ n) (u : ℝ) : μ {ω | prefixSupMax ξ n ω ≤ u} = (1 - ν (Set.Ioi u)) ^ n := by
  rw [setOf_prefixSupMax_le_eq_biInter ξ hn u]
  exact hξ.measure_iInter_preimage_compl_eq measurableSet_Ioi n

/-- Exact real-probability formula
`μ.real {ω | prefixSupMax ξ n ω ≤ u} = (1 - ν.real (Set.Ioi u)) ^ n` for `1 ≤ n` and
`IsIIDSample ξ ν μ`. -/
theorem measureReal_prefixSupMax_le_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω} (hξ : IsIIDSample ξ ν μ) {n : ℕ}
    (hn : 1 ≤ n) (u : ℝ) :
    μ.real {ω | prefixSupMax ξ n ω ≤ u} = (1 - ν.real (Set.Ioi u)) ^ n := by
  rw [setOf_prefixSupMax_le_eq_biInter ξ hn u]
  exact hξ.measureReal_iInter_preimage_compl_eq measurableSet_Ioi n

/-- Exponential upper bound
`μ.real {ω | prefixSupMax ξ n ω ≤ u} ≤ Real.exp (-(n : ℝ) * ν.real (Set.Ioi u))` for `1 ≤ n` and
`IsIIDSample ξ ν μ`. -/
theorem measureReal_prefixSupMax_le_le_exp_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω} (hξ : IsIIDSample ξ ν μ) {n : ℕ}
    (hn : 1 ≤ n) (u : ℝ) :
    μ.real {ω | prefixSupMax ξ n ω ≤ u} ≤ Real.exp (-(n : ℝ) * ν.real (Set.Ioi u)) := by
  rw [setOf_prefixSupMax_le_eq_biInter ξ hn u]
  exact hξ.measureReal_iInter_preimage_compl_le_exp measurableSet_Ioi n

/-- Exact adjacent exit probability formula for `1 ≤ n` and `u₁ ≤ u₂`:
`μ.real ({ω | prefixSupMax ξ n ω ≤ u₁} \ {ω | prefixSupMax ξ (n + 1) ω ≤ u₂})` equals
`(1 - ν.real (Set.Ioi u₁)) ^ n * ν.real (Set.Ioi u₂)`. -/
theorem measureReal_prefixSupMax_sdiff_succ_eq_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω} (hξ : IsIIDSample ξ ν μ) {n : ℕ}
    (hn : 1 ≤ n) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    μ.real ({ω | prefixSupMax ξ n ω ≤ u₁} \ {ω | prefixSupMax ξ (n + 1) ω ≤ u₂}) =
      (1 - ν.real (Set.Ioi u₁)) ^ n * ν.real (Set.Ioi u₂) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let A : ℕ → Set ℝ := fun i ↦ if i = n then Set.Ioi u₂ else (Set.Ioi u₁)ᶜ
  have hsdiff :
      {ω | prefixSupMax ξ n ω ≤ u₁} \ {ω | prefixSupMax ξ (n + 1) ω ≤ u₂} =
        ⋂ i ∈ Finset.range (n + 1), ξ i ⁻¹' A i := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, prefixSupMax_succ ξ hn ω, max_le_iff, not_and_or,
      not_le, Finset.mem_range, Set.mem_iInter, Set.mem_preimage, A]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact False.elim ((h1.trans hu).not_gt h2)
      · intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
        · simp [h2]
        · simp only [hilt.ne, ↓reduceIte, Set.mem_compl_iff, Set.mem_Ioi, not_lt]
          exact (prefixSupMax_le_iff hn).mp h1 i hilt
    · intro hall
      refine ⟨(prefixSupMax_le_iff hn).mpr fun i hi ↦ ?_, Or.inr ?_⟩
      · have hmem := hall i (Nat.lt_succ_of_lt hi)
        simp only [hi.ne, ↓reduceIte, Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hmem
        exact hmem
      · simpa using hall n (Nat.lt_succ_self n)
  have hA_meas : ∀ i ∈ Finset.range (n + 1), MeasurableSet (A i) := fun i _ ↦ by
    dsimp only [A]; split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Ioi.compl]
  rw [hsdiff, measureReal_def, hξ.measure_biInter_preimage_eq_prod (Finset.range (n + 1)) hA_meas,
    ENNReal.toReal_prod, Finset.prod_range_succ]
  have hprod : (∏ x ∈ Finset.range n, (ν (A x)).toReal) = (1 - ν.real (Set.Ioi u₁)) ^ n := by
    calc (∏ x ∈ Finset.range n, (ν (A x)).toReal)
        = ∏ _x ∈ Finset.range n, (1 - ν.real (Set.Ioi u₁)) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hine : i ≠ n := (Finset.mem_range.mp hi).ne
            simp only [A, hine, ↓reduceIte, prob_compl_eq_one_sub measurableSet_Ioi,
              ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top,
              ENNReal.toReal_one, measureReal_def]
      _ = (1 - ν.real (Set.Ioi u₁)) ^ n := by rw [Finset.prod_const, Finset.card_range]
  rw [hprod]
  simp [A, measureReal_def]

private lemma prefixSupMax_coord_permReindex_eq {π : Equiv.Perm ℕ} {N n : ℕ}
    (hπ : ∀ k : ℕ, N ≤ k → π k = k) (hn : N ≤ n) (q : ℕ → ℝ) :
    prefixSupMax (fun i (p : ℕ → ℝ) ↦ p i) n (TauCeti.Probability.permReindex π q) =
      prefixSupMax (fun i (p : ℕ → ℝ) ↦ p i) n q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rfl
  · have hπ_lt : ∀ i < n, π i < n := fun i hi ↦ by
      by_contra hge
      have hge' : n ≤ π i := not_lt.mp hge
      exact hi.not_ge (π.injective (hπ (π i) (hn.trans hge')) ▸ hge')
    have hsymm_lt : ∀ j < n, π.symm j < n := fun j hj ↦ by
      by_contra hge
      have hge' : n ≤ π.symm j := not_lt.mp hge
      have hfix : π (π.symm j) = π.symm j := hπ (π.symm j) (hn.trans hge')
      rw [Equiv.apply_symm_apply] at hfix
      exact hj.not_ge (hfix ▸ hge')
    refine le_antisymm ((prefixSupMax_le_iff hn_pos).mpr fun i hi ↦
      le_prefixSupMax (fun k (p : ℕ → ℝ) ↦ p k) (hπ_lt i hi) q)
      ((prefixSupMax_le_iff hn_pos).mpr fun j hj ↦ ?_)
    simpa [TauCeti.Probability.permReindex_apply] using
      le_prefixSupMax (fun k (p : ℕ → ℝ) ↦ p k) (hsymm_lt j hj)
        (TauCeti.Probability.permReindex π q)

private lemma measurableSet_exchangeableSigma_limsup_coord (u : ℕ → ℝ) :
    MeasurableSet[TauCeti.Probability.exchangeableSigma ℝ]
      (Filter.limsup
        (fun n : ℕ ↦ {q : ℕ → ℝ | prefixSupMax (fun i (p : ℕ → ℝ) ↦ p i) n q ≤ u n})
        Filter.atTop) := by
  let S : Set (ℕ → ℝ) :=
    Filter.limsup
      (fun n : ℕ ↦ {q : ℕ → ℝ | prefixSupMax (fun i (p : ℕ → ℝ) ↦ p i) n q ≤ u n})
      Filter.atTop
  have hmeas_step : ∀ n : ℕ,
      MeasurableSet {q : ℕ → ℝ | prefixSupMax (fun i (p : ℕ → ℝ) ↦ p i) n q ≤ u n} := fun n ↦
    measurableSet_Iic.preimage (measurable_prefixSupMax (fun i ↦ measurable_pi_apply i) n)
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hmeas_step n
  refine TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex hS_meas
    fun π hπ ↦ ?_
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy hπ
  ext q
  simp only [Set.mem_preimage, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
  refine frequently_congr ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [prefixSupMax_coord_permReindex_eq hN hn q]

/-- **Hewitt–Savage zero–one law for partial maxima**: for any `IsIIDSample ξ ν μ` and *any*
deterministic sequence `u : ℕ → ℝ`, the limsup event
`Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop` has measure `0` or `1`. -/
theorem measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) (u : ℕ → ℝ) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 ∨
      μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 := by
  let S : Set (ℕ → ℝ) := Filter.limsup
    (fun n : ℕ ↦ {q : ℕ → ℝ | prefixSupMax (fun i (p : ℕ → ℝ) ↦ p i) n q ≤ u n}) Filter.atTop
  have hS_exch := measurableSet_exchangeableSigma_limsup_coord u
  have hS_meas : MeasurableSet S := TauCeti.Probability.exchangeableSigma_le S hS_exch
  have hΦ : Measurable (fun ω : Ω ↦ fun i : ℕ ↦ ξ i ω) := Measurable.of_eval hξ.measurable
  have hpre : (fun ω : Ω ↦ fun i : ℕ ↦ ξ i ω) ⁻¹' S =
      Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop := by
    ext ω; simp only [S, Set.mem_preimage, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]; rfl
  have h01 := TauCeti.Probability.hewittSavage_trivial_of_iIndep hξ.iIndepFun
    (fun i ↦ hξ.identDistrib i 0) hS_exch
  rwa [TauCeti.Probability.pathLaw_def, Measure.map_apply hΦ hS_meas, hpre] at h01

/-- Real-measure form of the Hewitt–Savage zero–one law for partial maxima. -/
theorem measureReal_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) (u : ℕ → ℝ) :
    μ.real (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 ∨
      μ.real (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 := by
  rcases measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample hξ u with h0 | h1
  · exact Or.inl (by simp [measureReal_def, h0])
  · exact Or.inr (by simp [measureReal_def, h1])

end PrefixSupMaxBasic

/-! ### 2. Elementary Exponential Inequalities and Boundary Regimes -/

section BoundaryRegimes

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le zero_lt_two h2
  have harg : (2 * x) * (-1 : ℝ) = -2 * x := by ring
  rw [harg] at hconv; nlinarith

private lemma exp_neg_sub_two_mul_sq_le_one_sub {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have hpoly : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by
    have hdiff : (1 - x) * (1 + (x + 2 * x ^ 2)) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    linarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 - 2 * x)]
  have hexp : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have hmul : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hprod := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-x - 2 * x ^ 2))
  have hcancel : Real.exp (-x - 2 * x ^ 2) * ((1 - x) * Real.exp (x + 2 * x ^ 2)) = 1 - x := by
    calc Real.exp (-x - 2 * x ^ 2) * ((1 - x) * Real.exp (x + 2 * x ^ 2))
        = (1 - x) * (Real.exp (-x - 2 * x ^ 2) * Real.exp (x + 2 * x ^ 2)) := by ring
      _ = (1 - x) * Real.exp ((-x - 2 * x ^ 2) + (x + 2 * x ^ 2)) := by rw [← Real.exp_add]
      _ = 1 - x := by simp
  simpa [hcancel] using hprod

/-- Relative exponential comparison `1 - a ≤ (1 - b) * Real.exp (-(a - b))` for `0 ≤ b ≤ a`. -/
private lemma one_sub_le_one_sub_mul_exp_neg_sub {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hb1 : b ≤ 1) : 1 - a ≤ (1 - b) * Real.exp (-(a - b)) := by
  have hpoly : 1 - a ≤ (1 - b) * (1 - (a - b)) := by
    have hdiff : (1 - b) * (1 - (a - b)) - (1 - a) = b * (a - b) := by ring
    linarith [mul_nonneg hb0 (sub_nonneg.mpr hba)]
  exact hpoly.trans
    (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (a - b)) (sub_nonneg.mpr hb1))

/-- If the tail probabilities `ν.real (Set.Ioi (u n))` are eventually bounded below by `c > 0`,
then `μ (limsup {prefixSupMax ξ n ≤ u n}) = 0` without any monotonicity hypothesis on `u`. -/
theorem measure_limsup_prefixSupMax_le_eq_zero_of_eventually_le_tail {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ n in atTop, c ≤ ν.real (Set.Ioi (u n))) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  set δ : ℝ := min c (1 / 2)
  have hδ_pos : 0 < δ := lt_min hc (by norm_num)
  have hδ_nn : 0 ≤ 1 - δ := by linarith [min_le_right c (1 / 2)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hgeom : Summable (fun k : ℕ ↦ (1 - δ) ^ (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hδ_nn (by linarith))
  have hsum_shift :
      Summable (fun k : ℕ ↦ μ.real {ω | prefixSupMax ξ (k + N) ω ≤ u (k + N)}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hgeom
    obtain ⟨hc_le, h1_le⟩ := hN (k + N) (Nat.le_add_left N k)
    rw [setOf_prefixSupMax_le_eq_biInter ξ h1_le (u (k + N))]
    exact hξ.measureReal_iInter_preimage_compl_le_pow measurableSet_Ioi
      ((min_le_left c (1 / 2)).trans hc_le) (k + N)
  exact measure_limsup_eq_zero_of_summable_measureReal ((summable_nat_add_iff N).mp hsum_shift)

/-- Non-vanishing tail regime: if `ν.real (Set.Ioi (u n)) → c` with `0 < c`, then
`μ (limsup {prefixSupMax ξ n ≤ u n}) = 0` without any monotonicity hypothesis on `u`. -/
theorem measure_limsup_prefixSupMax_le_eq_zero_of_tendsto_pos {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (htend : Tendsto (fun n ↦ ν.real (Set.Ioi (u n))) atTop (𝓝 c)) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 :=
  measure_limsup_prefixSupMax_le_eq_zero_of_eventually_le_tail hξ (half_pos hc)
    (htend.eventually (Ici_mem_nhds (half_lt_self hc)))

/-- Bounded normalized-tail subsequence regime: if `(n : ℝ) * ν.real (Set.Ioi (u n)) ≤ M` for
infinitely many `n`, then `μ (limsup {prefixSupMax ξ n ≤ u n}) = 1`. -/
theorem measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} {M : ℝ}
    (hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) * ν.real (Set.Ioi (u n)) ≤ M) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let E : ℕ → Set Ω := fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}
  set K : ℝ := max M 1
  have hE_null : ∀ n : ℕ, NullMeasurableSet (E n) μ := fun n ↦
    (measurableSet_Iic.preimage (measurable_prefixSupMax hξ.measurable n)).nullMeasurableSet
  have hfreq' : ∃ᶠ n : ℕ in atTop, Real.exp (-2 * K) ≤ μ.real (E n) := by
    refine (hfreq.and_eventually (eventually_ge_atTop (max 1 ⌈2 * K⌉₊))).mono ?_
    rintro n ⟨hM, hn_ge⟩
    have hn1 : 1 ≤ n := (le_max_left 1 ⌈2 * K⌉₊).trans hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn2K : 2 * K ≤ (n : ℝ) :=
      (Nat.le_ceil (2 * K)).trans (Nat.cast_le.mpr ((le_max_right 1 ⌈2 * K⌉₊).trans hn_ge))
    have hnp_le : (n : ℝ) * ν.real (Set.Ioi (u n)) ≤ K := hM.trans (le_max_left M 1)
    have hp_half : ν.real (Set.Ioi (u n)) ≤ 1 / 2 := by nlinarith
    rw [measureReal_prefixSupMax_le_of_isIIDSample hξ hn1 (u n)]
    calc Real.exp (-2 * K)
        ≤ Real.exp (-2 * ((n : ℝ) * ν.real (Set.Ioi (u n)))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-2 * ν.real (Set.Ioi (u n)))) ^ n := by
          rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring)
      _ ≤ (1 - ν.real (Set.Ioi (u n))) ^ n :=
          pow_le_pow_left₀ (Real.exp_nonneg _)
            (exp_neg_two_mul_le_one_sub measureReal_nonneg hp_half) n
  have hpos_real : 0 < μ.real (Filter.limsup E Filter.atTop) :=
    (Real.exp_pos (-2 * K)).trans_le (le_measureReal_limsup_of_frequently_le hE_null hfreq')
  rcases measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample hξ u with h0 | h1
  · exfalso; simp [E, measureReal_def, h0] at hpos_real
  · exact h1

/-- Bounded normalized-tail `liminf` regime: if
`Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * ν.real (Set.Ioi (u n))) : EReal)) atTop < ⊤`, then
`μ (limsup {prefixSupMax ξ n ≤ u n}) = 1` without any monotonicity hypothesis on `u`. -/
theorem measure_limsup_prefixSupMax_le_eq_one_of_liminf_lt_top {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ}
    (hliminf :
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * ν.real (Set.Ioi (u n))) : EReal)) atTop < ⊤) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 := by
  have hex_M : ∃ M : ℝ,
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * ν.real (Set.Ioi (u n))) : EReal)) atTop <
        (M : EReal) := by
    generalize hL :
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * ν.real (Set.Ioi (u n))) : EReal)) atTop = L
      at hliminf ⊢
    induction L using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact False.elim (lt_irrefl ⊤ hliminf)
  obtain ⟨M, hM⟩ := hex_M
  have hfreq_lt := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hM
  exact measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le hξ
    (hfreq_lt.mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)

end BoundaryRegimes

/-! ### 3. Convergent Robbins–Siegmund–Klass Series via Backward Barndorff-Nielsen -/

section ConvergentCriterion

private lemma antitoneOn_measureReal_Ioi_of_monotoneOn {ν : Measure ℝ} [IsFiniteMeasure ν]
    {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1)) :
    AntitoneOn (fun n ↦ ν.real (Set.Ioi (u n))) (Set.Ici 1) :=
  fun _ hm _ hn hmn ↦
    measureReal_mono (Set.Ioi_subset_Ioi (hu hm hn hmn)) (measure_ne_top ν _)

/-- Convergent Robbins–Siegmund–Klass criterion: if `u` is nondecreasing on `Set.Ici 1`,
`(n : ℝ) * ν.real (Set.Ioi (u n)) → ∞`, and
`fun n ↦ ν.real (Set.Ioi (u (n + 1))) * Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1)))))`
is summable, then `μ (limsup {prefixSupMax ξ n ≤ u n}) = 0`. -/
theorem measure_limsup_prefixSupMax_le_eq_zero_of_summable {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop)
    (hsum : Summable (fun n : ℕ ↦
      ν.real (Set.Ioi (u (n + 1))) *
        Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))))) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let E : ℕ → Set Ω := fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}
  have hanti : AntitoneOn (fun n ↦ ν.real (Set.Ioi (u n))) (Set.Ici 1) :=
    antitoneOn_measureReal_Ioi_of_monotoneOn hu
  have hexp_zero :
      Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ν.real (Set.Ioi (u n)))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hnp)).congr fun _ ↦ by
      simp [Function.comp_apply, neg_mul]
  have hreal_zero : Tendsto (fun n : ℕ ↦ μ.real (E n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact measureReal_prefixSupMax_le_le_exp_of_isIIDSample hξ hn (u n)
  have hμ_zero : Tendsto (fun n : ℕ ↦ μ (E n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ((ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero).congr fun _ ↦ by
      simp [Function.comp_apply, ofReal_measureReal]
  have hdiff_sum_shift : Summable (fun n : ℕ ↦ μ.real (E (n + 1) \ E (n + 2))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hn2 : 1 ≤ n + 2 := Nat.succ_le_succ (Nat.zero_le (n + 1))
    have hu_step : u (n + 1) ≤ u (n + 2) := hu hn1 hn2 (Nat.le_succ (n + 1))
    have hp_step : ν.real (Set.Ioi (u (n + 2))) ≤ ν.real (Set.Ioi (u (n + 1))) :=
      hanti hn1 hn2 (Nat.le_succ (n + 1))
    have hexp : (1 - ν.real (Set.Ioi (u (n + 1)))) ^ (n + 1) ≤
        Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))) :=
      (hξ.pow_one_sub_le_exp_of_le (U := Set.Ioi (u (n + 1))) le_rfl (n + 1)).trans_eq
        (congrArg Real.exp (by push_cast; ring))
    rw [measureReal_prefixSupMax_sdiff_succ_eq_of_isIIDSample hξ hn1 hu_step, mul_comm]
    exact mul_le_mul hp_step hexp (pow_nonneg (sub_nonneg.mpr measureReal_le_one) _)
      measureReal_nonneg
  have hdiff_sum : Summable (fun k : ℕ ↦ μ.real (E k \ E (k + 1))) :=
    (summable_nat_add_iff 1).mp hdiff_sum_shift
  exact measure_limsup_eq_zero_of_tendsto_zero_of_tsum_diff_pred_ne_top hμ_zero
    ((tsum_measure_ne_top_iff_summable_measureReal (fun k ↦ E k \ E (k + 1))).mpr hdiff_sum)

end ConvergentCriterion

/-! ### 4. Divergent Robbins–Siegmund–Klass Series via Greedy Thinning and Kochen–Stone -/

section DivergentCriterion

/-- For nondecreasing `u` on `Set.Ici 1` on a finite measure space, divergence of the
Robbins–Siegmund–Klass series forces `ν.real (Set.Ioi (u n)) → 0`. -/
theorem tendsto_measureReal_Ioi_zero_of_monotoneOn_of_not_summable {ν : Measure ℝ}
    [IsFiniteMeasure ν] {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ν.real (Set.Ioi (u (n + 1))) *
        Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))))) :
    Tendsto (fun n : ℕ ↦ ν.real (Set.Ioi (u n))) atTop (𝓝 0) := by
  by_contra hnot
  have hanti : AntitoneOn (fun n ↦ ν.real (Set.Ioi (u n))) (Set.Ici 1) :=
    antitoneOn_measureReal_Ioi_of_monotoneOn hu
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have h_all : ∀ n : ℕ, 1 ≤ n → ε ≤ ν.real (Set.Ioi (u n)) := fun n hn ↦ by
    obtain ⟨m, hm, hdist⟩ := hfreq n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist.trans (hanti hn (hn.trans hm) hm)
  have hgeom : Summable (fun n : ℕ ↦ ν.real Set.univ * (Real.exp (-ε)) ^ (n + 1)) := by
    have hlt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt)).mul_left (ν.real Set.univ)
  refine hdiv (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom)
  have hε_le : ε ≤ ν.real (Set.Ioi (u (n + 1))) := h_all (n + 1) (Nat.succ_pos n)
  have hp_le : ν.real (Set.Ioi (u (n + 1))) ≤ ν.real Set.univ :=
    measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)
  have hexp_le :
      Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))) ≤ (Real.exp (-ε)) ^ (n + 1) := by
    rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
    have hmul : ((n + 1 : ℕ) : ℝ) * ε ≤ (n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))) := by
      push_cast; exact mul_le_mul_of_nonneg_left hε_le (by positivity)
    push_cast at hmul ⊢; linarith
  exact mul_le_mul hp_le hexp_le (Real.exp_nonneg _) measureReal_nonneg

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hlog; linarith

private lemma two_mul_sq_le_sixty_two_of_mul_le_log {x p : ℝ} (hx : 1 ≤ x)
    (hxp0 : 0 ≤ x * p) (hxp : x * p ≤ 2 * Real.log x + 3 / 2) : 2 * x * p ^ 2 ≤ 62 := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h1_sqrt : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hub : x * p ≤ (11 / 2) * Real.sqrt x := by linarith [log_le_two_mul_sqrt hx_pos]
  have hsq : (x * p) ^ 2 ≤ (121 / 4) * x := by
    calc (x * p) ^ 2 ≤ ((11 / 2) * Real.sqrt x) ^ 2 := pow_le_pow_left₀ hxp0 hub 2
      _ = (121 / 4) * (Real.sqrt x) ^ 2 := by ring
      _ = (121 / 4) * x := by rw [Real.sq_sqrt hx_pos.le]
  have hident : 2 * x * (x * p ^ 2) = 2 * (x * p) ^ 2 := by ring
  nlinarith

private lemma not_summable_indicator_goodSet {p : ℕ → ℝ} {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hp_nn : ∀ n, 0 ≤ p n) (hp_le1 : ∀ n, p n ≤ 1)
    (hdiv : ¬ Summable (fun n : ℕ ↦ p (n + 1) * Real.exp (-((n + 1 : ℝ) * p (n + 1))))) :
    ¬ Summable (fun n : ℕ ↦
      if N₀ < n ∧ (n : ℝ) * p n ≤ 2 * Real.log (n : ℝ)
      then p n * Real.exp (-((n : ℝ) * p n)) else 0) := by
  classical
  let f : ℕ → ℝ := fun n ↦ p n * Real.exp (-((n : ℝ) * p n))
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ mul_nonneg (hp_nn n) (Real.exp_nonneg _)
  have hf_not : ¬ Summable f := fun hf_sum ↦ hdiv <|
    ((summable_nat_add_iff 1).mpr hf_sum).congr fun n ↦ by dsimp only [f]; push_cast; rfl
  let g_good : ℕ → ℝ := fun n ↦
    if N₀ < n ∧ (n : ℝ) * p n ≤ 2 * Real.log (n : ℝ) then f n else 0
  let g_bad : ℕ → ℝ := fun n ↦
    if N₀ < n ∧ ¬ ((n : ℝ) * p n ≤ 2 * Real.log (n : ℝ)) then f n else 0
  have hbad_sum : Summable g_bad := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by dsimp only [g_bad]; split_ifs; exacts [hf_nn n, le_rfl])
      (fun n ↦ ?_) (Real.summable_one_div_nat_pow.mpr one_lt_two)
    dsimp only [g_bad, f]; split_ifs with h
    · obtain ⟨hn_gt, hgt_log⟩ := h
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp_le : Real.exp (-((n : ℝ) * p n)) ≤ 1 / (n : ℝ) ^ 2 := by
        have hlog_eq : -2 * Real.log (n : ℝ) = Real.log (1 / (n : ℝ) ^ 2) := by
          rw [one_div, Real.log_inv, Real.log_pow]; ring
        calc Real.exp (-((n : ℝ) * p n))
            ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (n : ℝ) ^ 2 := by
                rw [hlog_eq, Real.exp_log (one_div_pos.mpr (sq_pos_of_pos hn_pos))]
      exact (mul_le_mul (hp_le1 n) hexp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)
    · positivity
  intro hgood_sum
  have hshift : Summable (fun k : ℕ ↦ f (k + (N₀ + 1))) := by
    refine ((hgood_sum.add hbad_sum).comp_injective (add_left_injective (N₀ + 1))).congr fun k ↦ ?_
    set m : ℕ := k + (N₀ + 1)
    have hm_gt : N₀ < m := by omega
    change g_good m + g_bad m = f m; dsimp only [g_good, g_bad]
    by_cases hle : (m : ℝ) * p m ≤ 2 * Real.log (m : ℝ)
    · rw [ite_eq_left ⟨hm_gt, hle⟩, ite_eq_right (fun h ↦ h.2 hle), add_zero]
    · rw [ite_eq_right (fun h ↦ hle h.2), ite_eq_left ⟨hm_gt, hle⟩, zero_add]
  exact hf_not ((summable_nat_add_iff (N₀ + 1)).mp hshift)

private lemma exists_greedy_schedule {p : ℕ → ℝ} {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hp_anti : AntitoneOn p (Set.Ici 1)) (hp_quarter : ∀ n, N₀ ≤ n → p n ≤ 1 / 4)
    (hp0 : Tendsto p atTop (𝓝 0)) (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop atTop) :
    ∃ k : ℕ → ℕ, k 0 = N₀ ∧ StrictMono k ∧
      (∀ r : ℕ, 1 ≤ ∑ j ∈ Finset.Ioc (k r) (k (r + 1)), p j) ∧
      (∀ r : ℕ, ∑ j ∈ Finset.Ioc (k r) (k (r + 1)), p j ≤ 3 / 2) := by
  classical
  have hex : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m < n ∧ 1 ≤ ∑ j ∈ Finset.Ioc m n, p j := fun m hm ↦ by
    have hm0 : Tendsto (fun n : ℕ ↦ -((m : ℝ) * p n)) atTop (𝓝 0) := by
      simpa using (hp0.const_mul (m : ℝ)).neg
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n - (m : ℝ) * p n) atTop atTop := by
      simpa [sub_eq_add_neg] using hnp.atTop_add hm0
    obtain ⟨n, hmn, hge1⟩ := ((eventually_gt_atTop m).and (hdiff.eventually_ge_atTop 1)).exists
    refine ⟨n, hmn, hge1.trans ?_⟩
    have hconst : (n : ℝ) * p n - (m : ℝ) * p n = ∑ _j ∈ Finset.Ioc m n, p n := by
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hmn.le]; ring
    rw [hconst]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases Finset.mem_Ioc.mp hj with ⟨hmj, hjn⟩
    exact hp_anti (hm.trans hmj.le) (hm.trans hmn.le) hjn
  let step : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m then Nat.find (hex m hm) else m + 1
  let k : ℕ → ℕ := fun r ↦ step^[r] N₀
  have hk_step : ∀ r : ℕ, k (r + 1) = step (k r) := fun r ↦ Function.iterate_succ_apply' step r N₀
  have hk_lt_succ : ∀ r : ℕ, k r < k (r + 1) := fun r ↦ by
    rw [hk_step r]; dsimp only [step]
    split_ifs with hm; exacts [(Nat.find_spec (hex (k r) hm)).1, by omega]
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ hk_lt_succ
  have hk_ge_N₀ : ∀ r : ℕ, N₀ ≤ k r := fun r ↦ by simpa [k] using hk_strict.monotone (Nat.zero_le r)
  have hk_ge_one : ∀ r : ℕ, 1 ≤ k r := fun r ↦ (by omega : 1 ≤ N₀).trans (hk_ge_N₀ r)
  refine ⟨k, rfl, hk_strict, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hk_step r]; dsimp only [step]; rw [dite_eq_left (hk_ge_one r)]
    exact (Nat.find_spec (hex (k r) (hk_ge_one r))).2
  · have hlt : k r < k (r + 1) := hk_lt_succ r
    have hpred_lt : k (r + 1) - 1 < k (r + 1) :=
      Nat.sub_lt (Nat.one_le_of_lt hlt) Nat.zero_lt_one
    have hprev_sum : ∑ j ∈ Finset.Ioc (k r) (k (r + 1) - 1), p j < 1 := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with heq | hgt
      · rw [← heq, Finset.Ioc_self, Finset.sum_empty]; exact zero_lt_one
      · have hfind_eq : k (r + 1) = Nat.find (hex (k r) (hk_ge_one r)) := by
          rw [hk_step r]; dsimp only [step]; rw [dite_eq_left (hk_ge_one r)]
        have hmin := Nat.find_min (hex (k r) (hk_ge_one r)) (hpred_lt.trans_eq hfind_eq)
        exact lt_of_not_ge fun hge ↦ hmin ⟨hgt, hge⟩
    have hIoc_ins : Finset.Ioc (k r) (k (r + 1)) =
        insert (k (r + 1)) (Finset.Ioc (k r) (k (r + 1) - 1)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_mem : k (r + 1) ∉ Finset.Ioc (k r) (k (r + 1) - 1) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hIoc_ins, Finset.sum_insert hnot_mem]
    linarith [hp_quarter (k (r + 1)) (hk_ge_N₀ (r + 1))]

private lemma sum_Ioc_telescope {α : Type*} [AddCommMonoid α] (f : ℕ → α) {k : ℕ → ℕ}
    (hk : Monotone k) (R : ℕ) :
    ∑ n ∈ Finset.Ioc (k 0) (k R), f n =
      ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ioc (k r) (k (r + 1)), f n := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union,
      Finset.Ioc_union_Ioc_eq_Ioc (hk (Nat.zero_le R)) (hk (Nat.le_succ R))]
    rw [Finset.disjoint_left]
    exact fun _ hj1 hj2 ↦ (Finset.mem_Ioc.mp hj1).2.not_gt (Finset.mem_Ioc.mp hj2).1

private lemma sub_le_sum_Ioc_of_block_ge_one {p : ℕ → ℝ} {k : ℕ → ℕ} (hk : Monotone k)
    (hlo : ∀ t : ℕ, 1 ≤ ∑ j ∈ Finset.Ioc (k t) (k (t + 1)), p j) {r s : ℕ} (hrs : r ≤ s) :
    ((s - r : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Ioc (k r) (k s), p j := by
  have htel := sum_Ioc_telescope p (fun a b hab ↦ hk (Nat.add_le_add_left hab r)) (s - r)
  simp only [Nat.add_zero, Nat.add_sub_of_le hrs] at htel; rw [htel]
  calc ((s - r : ℕ) : ℝ)
      = ∑ _d ∈ Finset.range (s - r), (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ Finset.range (s - r), ∑ j ∈ Finset.Ioc (k (r + d)) (k (r + (d + 1))), p j :=
        Finset.sum_le_sum fun d _ ↦ by simpa [Nat.add_assoc] using hlo (r + d)

private lemma measureReal_prefixSupMax_inter_eq_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω} (hξ : IsIIDSample ξ ν μ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    μ.real ({ω | prefixSupMax ξ m ω ≤ u₁} ∩ {ω | prefixSupMax ξ n ω ≤ u₂}) =
      (1 - ν.real (Set.Ioi u₁)) ^ m * (1 - ν.real (Set.Ioi u₂)) ^ (n - m) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hn : 1 ≤ n := hm.trans hmn
  let B : ℕ → Set ℝ := fun i ↦ if i < m then (Set.Ioi u₁)ᶜ else (Set.Ioi u₂)ᶜ
  have hinter : {ω | prefixSupMax ξ m ω ≤ u₁} ∩ {ω | prefixSupMax ξ n ω ≤ u₂} =
      ⋂ i ∈ Finset.range n, ξ i ⁻¹' B i := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, prefixSupMax_le_iff hm,
      prefixSupMax_le_iff hn, Finset.mem_range, Set.mem_iInter, Set.mem_preimage, B]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun hall ↦ ⟨fun i him ↦ ?_, fun i hi ↦ ?_⟩⟩
    · split_ifs with him; exacts [not_lt.mpr (h1 i him), not_lt.mpr (h2 i hi)]
    · simpa [him] using hall i (him.trans_le hmn)
    · have h := hall i hi; split_ifs at h with him; exacts [(not_lt.mp h).trans hu, not_lt.mp h]
  have hB_meas : ∀ i ∈ Finset.range n, MeasurableSet (B i) := fun i _ ↦ by
    dsimp only [B]; split_ifs <;> exact measurableSet_Ioi.compl
  rw [hinter, measureReal_def, hξ.measure_biInter_preimage_eq_prod (Finset.range n) hB_meas,
    ENNReal.toReal_prod, ← Finset.prod_range_mul_prod_Ico _ hmn]
  have hleft : (∏ i ∈ Finset.range m, (ν (B i)).toReal) = (1 - ν.real (Set.Ioi u₁)) ^ m := by
    calc (∏ i ∈ Finset.range m, (ν (B i)).toReal)
        = ∏ _i ∈ Finset.range m, (1 - ν.real (Set.Ioi u₁)) := Finset.prod_congr rfl fun i hi ↦ by
            simp only [B, Finset.mem_range.mp hi, ↓reduceIte,
              prob_compl_eq_one_sub measurableSet_Ioi,
              ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top,
              ENNReal.toReal_one, measureReal_def]
      _ = (1 - ν.real (Set.Ioi u₁)) ^ m := by rw [Finset.prod_const, Finset.card_range]
  have hright : (∏ i ∈ Finset.Ico m n, (ν (B i)).toReal) = (1 - ν.real (Set.Ioi u₂)) ^ (n - m) := by
    calc (∏ i ∈ Finset.Ico m n, (ν (B i)).toReal)
        = ∏ _i ∈ Finset.Ico m n, (1 - ν.real (Set.Ioi u₂)) := Finset.prod_congr rfl fun i hi ↦ by
            simp only [B, not_lt.mpr (Finset.mem_Ico.mp hi).1, ↓reduceIte,
              prob_compl_eq_one_sub measurableSet_Ioi,
              ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top,
              ENNReal.toReal_one, measureReal_def]
      _ = (1 - ν.real (Set.Ioi u₂)) ^ (n - m) := by rw [Finset.prod_const, Nat.card_Ico]
  rw [hleft, hright]

private lemma sum_dyadic_shells_le {p : ℕ → ℝ} {k : ℕ → ℕ}
    (hk : StrictMono k) (hk1 : ∀ r, 1 ≤ k r) (hp_anti : AntitoneOn p (Set.Ici 1))
    (hlo : ∀ t : ℕ, 1 ≤ ∑ j ∈ Finset.Ioc (k t) (k (t + 1)), p j)
    (s : ℕ) (hps_pos : 0 < p (k s)) :
    ∑ r ∈ (Finset.range s).filter (fun r ↦ 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r)),
        Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) ≤
      (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-1 / 4))⁻¹ := by
  classical
  set T : Finset ℕ :=
    (Finset.range s).filter (fun r ↦ 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r))
  have hex_shell : ∀ r : ℕ, ∃ m : ℕ, p (k r) ≤ (2 : ℝ) ^ (m + 2) * p (k s) := fun r ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt (p (k r) / p (k s))
    have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      exact_mod_cast (Nat.lt_pow_self (n := m) one_lt_two).le.trans
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right m 2))
    exact ⟨m, (div_le_iff₀ hps_pos).mp (hm.le.trans hm_pow)⟩
  let sh : ℕ → ℕ := fun r ↦ Nat.find (hex_shell r)
  have hsh_hi : ∀ r : ℕ, p (k r) ≤ (2 : ℝ) ^ (sh r + 2) * p (k s) :=
    fun r ↦ Nat.find_spec (hex_shell r)
  have hsh_lo : ∀ r ∈ T, (2 : ℝ) ^ (sh r + 1) * p (k s) < p (k r) := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos (sh r) with h0 | hpos
    · simpa [h0] using (Finset.mem_filter.mp hr).2.2
    · have hmin := Nat.find_min (hex_shell r) (Nat.sub_lt hpos Nat.zero_lt_one)
      have hidx : sh r - 1 + 2 = sh r + 1 := by omega
      exact lt_of_not_ge (hidx ▸ hmin)
  have hexp4_lt : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom4 := summable_geometric_of_lt_one (Real.exp_nonneg _) hexp4_lt
  have hgeom1 := summable_geometric_of_lt_one (Real.exp_nonneg _) hexp1_lt
  have hfiber_le : ∀ m ∈ T.image sh,
      ∑ r ∈ T.filter (fun r ↦ sh r = m), Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) ≤
        (Real.exp (-1)) ^ m * (1 - Real.exp (-1 / 4))⁻¹ := fun m hm ↦ by
    set F : Finset ℕ := T.filter (fun r ↦ sh r = m)
    rcases Finset.mem_image.mp hm with ⟨r₀, hr₀T, rfl⟩
    have hF_ne : F.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀T, rfl⟩⟩
    let r₁ : ℕ := F.min' hF_ne
    have hr₁_mem : r₁ ∈ F := Finset.min'_mem F hF_ne
    have hr₁_kp : 1 < (k r₁ : ℝ) * p (k s) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁_mem).1).2.1
    have hr₁_hi : p (k r₁) ≤ (2 : ℝ) ^ (sh r₀ + 2) * p (k s) :=
      (Finset.mem_filter.mp hr₁_mem).2 ▸ hsh_hi r₁
    have hterm_le : ∀ r ∈ F, Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) ≤
        (Real.exp (-1)) ^ (sh r₀) * (Real.exp (-1 / 4)) ^ (r - r₁) := fun r hrF ↦ by
      have hr_T : r ∈ T := (Finset.mem_filter.mp hrF).1
      have hr_sh : sh r = sh r₀ := (Finset.mem_filter.mp hrF).2
      have hr₁_le : r₁ ≤ r := Finset.min'_le F r hrF
      have hkr₁_le : k r₁ ≤ k r := hk.monotone hr₁_le
      have hsum_lo := sub_le_sum_Ioc_of_block_ge_one hk.monotone hlo hr₁_le
      have hsum_hi : ∑ j ∈ Finset.Ioc (k r₁) (k r), p j ≤
          ((k r - k r₁ : ℕ) : ℝ) * ((2 : ℝ) ^ (sh r₀ + 2) * p (k s)) := by
        calc ∑ j ∈ Finset.Ioc (k r₁) (k r), p j
            ≤ ∑ _j ∈ Finset.Ioc (k r₁) (k r), ((2 : ℝ) ^ (sh r₀ + 2) * p (k s)) :=
              Finset.sum_le_sum fun j hj ↦
                (hp_anti (hk1 r₁) ((hk1 r₁).trans (Finset.mem_Ioc.mp hj).1.le)
                  (Finset.mem_Ioc.mp hj).1.le).trans hr₁_hi
          _ = ((k r - k r₁ : ℕ) : ℝ) * ((2 : ℝ) ^ (sh r₀ + 2) * p (k s)) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have hdiff_kp : ((r - r₁ : ℕ) : ℝ) / (2 : ℝ) ^ (sh r₀ + 2) ≤
          (k r : ℝ) * p (k s) - (k r₁ : ℝ) * p (k s) := by
        rw [div_le_iff₀ (by positivity)]
        have hcomb := hsum_lo.trans hsum_hi
        rw [Nat.cast_sub hkr₁_le] at hcomb; linarith
      have hkr_ps : 1 + ((r - r₁ : ℕ) : ℝ) / (2 : ℝ) ^ (sh r₀ + 2) ≤ (k r : ℝ) * p (k s) := by
        linarith
      have hp_diff : (2 : ℝ) ^ (sh r₀) * p (k s) ≤ p (k r) - p (k s) := by
        have hlo_r : (2 : ℝ) ^ (sh r₀ + 1) * p (k s) < p (k r) := hr_sh ▸ hsh_lo r hr_T
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (sh r₀) := one_le_pow₀ one_le_two
        have hpow_succ : (2 : ℝ) ^ (sh r₀ + 1) = 2 * (2 : ℝ) ^ (sh r₀) := by ring
        rw [hpow_succ] at hlo_r; nlinarith
      have hprod_lo :
          (2 : ℝ) ^ (sh r₀) + ((r - r₁ : ℕ) : ℝ) / 4 ≤ (k r : ℝ) * (p (k r) - p (k s)) := by
        have h1 : (2 : ℝ) ^ (sh r₀) * ((k r : ℝ) * p (k s)) ≤
            (k r : ℝ) * (p (k r) - p (k s)) := by
          linarith [mul_le_mul_of_nonneg_left hp_diff (Nat.cast_nonneg (k r))]
        have h2 : (2 : ℝ) ^ (sh r₀) + ((r - r₁ : ℕ) : ℝ) / 4 =
            (2 : ℝ) ^ (sh r₀) * (1 + ((r - r₁ : ℕ) : ℝ) / (2 : ℝ) ^ (sh r₀ + 2)) := by
          have hpow4 : (2 : ℝ) ^ (sh r₀ + 2) = (2 : ℝ) ^ (sh r₀) * 4 := by ring
          have hne : (2 : ℝ) ^ (sh r₀) ≠ 0 := by positivity
          rw [hpow4]; field_simp [hne]
        exact (h2.trans_le (mul_le_mul_of_nonneg_left hkr_ps (by positivity))).trans h1
      have hm_le_pow : (sh r₀ : ℝ) ≤ (2 : ℝ) ^ (sh r₀) := by
        exact_mod_cast (Nat.lt_pow_self (n := sh r₀) one_lt_two).le
      calc Real.exp (-((k r : ℝ) * (p (k r) - p (k s))))
          ≤ Real.exp (-((sh r₀ : ℝ) + ((r - r₁ : ℕ) : ℝ) / 4)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-(sh r₀ : ℝ)) * Real.exp (-(((r - r₁ : ℕ) : ℝ) / 4)) := by
            rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        _ = (Real.exp (-1)) ^ (sh r₀) * (Real.exp (-1 / 4)) ^ (r - r₁) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
            exact congrArg₂ (· * ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
    calc ∑ r ∈ F, Real.exp (-((k r : ℝ) * (p (k r) - p (k s))))
        ≤ ∑ r ∈ F, (Real.exp (-1)) ^ (sh r₀) * (Real.exp (-1 / 4)) ^ (r - r₁) :=
          Finset.sum_le_sum hterm_le
      _ = (Real.exp (-1)) ^ (sh r₀) * ∑ r ∈ F, (Real.exp (-1 / 4)) ^ (r - r₁) := by
          rw [Finset.mul_sum]
      _ = (Real.exp (-1)) ^ (sh r₀) * ∑ d ∈ F.image (fun r ↦ r - r₁), (Real.exp (-1 / 4)) ^ d := by
          congr 1
          refine (Finset.sum_image fun a ha b hb hab ↦ ?_).symm
          have := Finset.min'_le F a ha; have := Finset.min'_le F b hb; omega
      _ ≤ (Real.exp (-1)) ^ (sh r₀) * (1 - Real.exp (-1 / 4))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hexp4_lt]
          exact hgeom4.sum_le_tsum _ fun _ _ ↦ by positivity
  rw [← Finset.sum_fiberwise_of_maps_to (g := sh) (t := T.image sh)
    (fun r hr ↦ Finset.mem_image_of_mem sh hr)]
  calc ∑ m ∈ T.image sh,
        ∑ r ∈ T.filter (fun r ↦ sh r = m), Real.exp (-((k r : ℝ) * (p (k r) - p (k s))))
      ≤ (∑ m ∈ T.image sh, (Real.exp (-1)) ^ m) * (1 - Real.exp (-1 / 4))⁻¹ := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hfiber_le
    _ ≤ (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-1 / 4))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by linarith))
          rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hexp1_lt]
          exact hgeom1.sum_le_tsum _ fun _ _ ↦ by positivity

private lemma sum_swap_lt_eq_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (R : ℕ) :
    ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s, f r s =
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.Ico (r + 1) R, f r s := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun r ↦
      ∑ s ∈ Finset.Ico (r + 1) (n + 1), f r s), Finset.Ico_self, Finset.sum_empty, add_zero,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr ↦
      (Finset.sum_Ico_succ_top (Finset.mem_range.mp hr) (fun s ↦ f r s)).symm

/-- Divergent Robbins–Siegmund–Klass criterion in the critical regime (`p_n → 0`, `n p_n → ∞`):
if `u` is nondecreasing on `Set.Ici 1`, `ν.real (Set.Ioi (u n)) → 0`,
`(n : ℝ) * ν.real (Set.Ioi (u n)) → ∞`, and the series
`fun n ↦ ν.real (Set.Ioi (u (n + 1))) * Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1)))))`
is not summable, then `μ (limsup {prefixSupMax ξ n ≤ u n}) = 1`. -/
theorem measure_limsup_prefixSupMax_le_eq_one_of_tendsto_of_not_summable {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hp0 : Tendsto (fun n : ℕ ↦ ν.real (Set.Ioi (u n))) atTop (𝓝 0))
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ν.real (Set.Ioi (u (n + 1))) *
        Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))))) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 := by
  classical
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let p : ℕ → ℝ := fun n ↦ ν.real (Set.Ioi (u n))
  let E : ℕ → Set Ω := fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}
  have hp_nn : ∀ n, 0 ≤ p n := fun _ ↦ measureReal_nonneg
  have hp_le1 : ∀ n, p n ≤ 1 := fun _ ↦ measureReal_le_one
  have hp_anti : AntitoneOn p (Set.Ici 1) := antitoneOn_measureReal_Ioi_of_monotoneOn hu
  obtain ⟨N₀, hN₀_spec⟩ := eventually_atTop.mp <| (eventually_ge_atTop 2).and <|
    (hp0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (hnp.eventually_ge_atTop 2)
  have hN₀ : 2 ≤ N₀ := (hN₀_spec N₀ le_rfl).1
  have hp_quarter : ∀ n, N₀ ≤ n → p n ≤ 1 / 4 := fun n hn ↦ (hN₀_spec n hn).2.1
  have hp_pos : ∀ n, N₀ ≤ n → 0 < p n := fun n hn ↦
    pos_of_mul_pos_right (by linarith [(hN₀_spec n hn).2.2]) (Nat.cast_nonneg n)
  have hdiv_S := not_summable_indicator_goodSet hN₀ hp_nn hp_le1 hdiv
  obtain ⟨k, hk0, hk_strict, hk_lo, hk_hi⟩ :=
    exists_greedy_schedule hN₀ hp_anti hp_quarter hp0 hnp
  have hk_ge_N₀ : ∀ r : ℕ, N₀ ≤ k r := fun r ↦ hk0 ▸ hk_strict.monotone (Nat.zero_le r)
  have hk_ge1 : ∀ r : ℕ, 1 ≤ k r := fun r ↦ (by omega : 1 ≤ N₀).trans (hk_ge_N₀ r)
  let A : ℕ → Set Ω := fun r ↦ E (k r)
  have hA_meas : ∀ r : ℕ, MeasurableSet (A r) := fun r ↦
    measurableSet_Iic.preimage (measurable_prefixSupMax hξ.measurable (k r))
  have hA_div : ¬ Summable (fun r : ℕ ↦ μ.real (A r)) := by
    intro hA_sum
    have hA1_sum : Summable (fun r : ℕ ↦ μ.real (A (r + 1))) :=
      (summable_nat_add_iff 1).mpr hA_sum
    let gS : ℕ → ℝ := fun n ↦
      if N₀ < n ∧ (n : ℝ) * p n ≤ 2 * Real.log (n : ℝ)
      then p n * Real.exp (-((n : ℝ) * p n)) else 0
    have hgS_nn : ∀ n, 0 ≤ gS n := fun n ↦ by
      dsimp only [gS]; split_ifs; exacts [mul_nonneg (hp_nn n) (Real.exp_nonneg _), le_rfl]
    set C₀ : ℝ := (3 / 2) * Real.exp (3 / 2) * Real.exp 62
    have hblock_le : ∀ r : ℕ, ∑ n ∈ Finset.Ioc (k r) (k (r + 1)), gS n ≤ C₀ * μ.real (A (r + 1)) :=
      fun r ↦ by
        have hstep_kp : ∀ n ∈ Finset.Ioc (k r) (k (r + 1)),
            (k (r + 1) : ℝ) * p (k (r + 1)) ≤ (n : ℝ) * p n + 3 / 2 := fun n hn ↦ by
          rcases Finset.mem_Ioc.mp hn with ⟨hkr_lt, hn_le⟩
          have hn1 : 1 ≤ n := (hk_ge1 r).trans hkr_lt.le
          have h1 := mul_le_mul_of_nonneg_left
            (hp_anti hn1 (hk_ge1 (r + 1)) hn_le) (Nat.cast_nonneg n)
          have h2 : ((k (r + 1) - n : ℕ) : ℝ) * p (k (r + 1)) ≤ 3 / 2 := by
            calc ((k (r + 1) - n : ℕ) : ℝ) * p (k (r + 1))
                = ∑ _j ∈ Finset.Ioc n (k (r + 1)), p (k (r + 1)) := by
                    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
              _ ≤ ∑ j ∈ Finset.Ioc n (k (r + 1)), p j := Finset.sum_le_sum fun j hj ↦ by
                    rcases Finset.mem_Ioc.mp hj with ⟨hnj, hjk⟩
                    exact hp_anti (hn1.trans hnj.le) (hk_ge1 (r + 1)) hjk
              _ ≤ ∑ j ∈ Finset.Ioc (k r) (k (r + 1)), p j :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.Ioc_subset_Ioc_left hkr_lt.le) fun _ _ _ ↦ hp_nn _
              _ ≤ 3 / 2 := hk_hi r
          have hcast : (k (r + 1) : ℝ) = (n : ℝ) + ((k (r + 1) - n : ℕ) : ℝ) := by
            rw [Nat.cast_sub hn_le]; ring
          linarith [show (k (r + 1) : ℝ) * p (k (r + 1)) =
            (n : ℝ) * p (k (r + 1)) + ((k (r + 1) - n : ℕ) : ℝ) * p (k (r + 1)) by
              rw [hcast]; ring]
        by_cases hex_n : ∃ n₀ ∈ Finset.Ioc (k r) (k (r + 1)),
            N₀ < n₀ ∧ (n₀ : ℝ) * p n₀ ≤ 2 * Real.log (n₀ : ℝ)
        · obtain ⟨n₀, hn₀_mem, _, hn₀_log⟩ := hex_n
          have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) :=
            Nat.cast_pos.mpr ((hk_ge1 r).trans (Finset.mem_Ioc.mp hn₀_mem).1.le)
          have hlog_mono := Real.log_le_log hn₀_pos (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₀_mem).2)
          have hsq62 : 2 * (k (r + 1) : ℝ) * p (k (r + 1)) ^ 2 ≤ 62 :=
            two_mul_sq_le_sixty_two_of_mul_le_log (Nat.one_le_cast.mpr (hk_ge1 (r + 1)))
              (mul_nonneg (Nat.cast_nonneg _) (hp_nn _)) (by linarith [hstep_kp n₀ hn₀_mem])
          have hp_half : p (k (r + 1)) ≤ 1 / 2 :=
            (hp_quarter _ (hk_ge_N₀ (r + 1))).trans (by norm_num)
          have hA_lo : Real.exp (-62) * Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1)))) ≤
              μ.real (A (r + 1)) := by
            rw [show μ.real (A (r + 1)) = (1 - p (k (r + 1))) ^ (k (r + 1)) from
              measureReal_prefixSupMax_le_of_isIIDSample hξ (hk_ge1 (r + 1)) (u (k (r + 1)))]
            calc Real.exp (-62) * Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1))))
                = Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1))) - 62) := by
                    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
              _ ≤ Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1))) -
                    2 * (k (r + 1) : ℝ) * p (k (r + 1)) ^ 2) := Real.exp_le_exp.mpr (by linarith)
              _ = (Real.exp (-p (k (r + 1)) - 2 * p (k (r + 1)) ^ 2)) ^ (k (r + 1)) := by
                    rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring)
              _ ≤ (1 - p (k (r + 1))) ^ (k (r + 1)) :=
                    pow_le_pow_left₀ (Real.exp_nonneg _)
                      (exp_neg_sub_two_mul_sq_le_one_sub hp_half) (k (r + 1))
          have hsum_blk : ∑ n ∈ Finset.Ioc (k r) (k (r + 1)), gS n ≤
              (3 / 2) * Real.exp (3 / 2) * Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1)))) := by
            calc ∑ n ∈ Finset.Ioc (k r) (k (r + 1)), gS n
                ≤ ∑ n ∈ Finset.Ioc (k r) (k (r + 1)),
                    p n * (Real.exp (3 / 2) * Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1))))) :=
                  Finset.sum_le_sum fun n hn ↦ by
                    dsimp only [gS]; split_ifs with hgood
                    · refine mul_le_mul_of_nonneg_left ?_ (hp_nn n)
                      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hstep_kp n hn])
                    · positivity
              _ = (∑ n ∈ Finset.Ioc (k r) (k (r + 1)), p n) *
                    (Real.exp (3 / 2) * Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1))))) := by
                    rw [Finset.sum_mul]
              _ ≤ (3 / 2) * Real.exp (3 / 2) * Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1)))) :=
                    (mul_le_mul_of_nonneg_right (hk_hi r) (by positivity)).trans_eq (by ring)
          have hexp_inv : Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1)))) ≤
              Real.exp 62 * μ.real (A (r + 1)) := by
            have hmul := mul_le_mul_of_nonneg_left hA_lo (Real.exp_nonneg 62)
            have h1 : Real.exp 62 * (Real.exp (-62) *
                Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1))))) =
                Real.exp (-((k (r + 1) : ℝ) * p (k (r + 1)))) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
            linarith
          exact (hsum_blk.trans (mul_le_mul_of_nonneg_left hexp_inv (by positivity))).trans_eq
            (by ring)
        · push Not at hex_n
          have hzero : ∑ n ∈ Finset.Ioc (k r) (k (r + 1)), gS n = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              dsimp only [gS]; split_ifs with hgood
              · exact False.elim ((hex_n n hn hgood.1).not_ge hgood.2)
              · rfl
          rw [hzero]; exact mul_nonneg (by positivity) measureReal_nonneg
    refine hdiv_S (summable_of_sum_range_le hgS_nn
      (c := C₀ * ∑' r : ℕ, μ.real (A (r + 1))) fun R ↦ ?_)
    have hsub_sum : ∑ n ∈ Finset.range R, gS n ≤ ∑ n ∈ Finset.Ioc (k 0) (k R), gS n := by
      calc ∑ n ∈ Finset.range R, gS n
          = ∑ n ∈ (Finset.range R).filter (fun n ↦ N₀ < n), gS n := by
              rw [Finset.sum_filter_of_ne]
              exact fun n _ hn_ne ↦ by_contra fun hle ↦ hn_ne (by simp [gS, hle])
        _ ≤ ∑ n ∈ Finset.Ioc (k 0) (k R), gS n := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ hgS_nn n
              rcases Finset.mem_filter.mp hn with ⟨hnR, hn_gt⟩
              rw [hk0, Finset.mem_Ioc]
              exact ⟨hn_gt, (Finset.mem_range.mp hnR).le.trans (hk_strict.id_le R)⟩
    calc ∑ n ∈ Finset.range R, gS n
        ≤ ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ioc (k r) (k (r + 1)), gS n :=
          hsub_sum.trans_eq (sum_Ioc_telescope gS hk_strict.monotone R)
      _ ≤ ∑ r ∈ Finset.range R, C₀ * μ.real (A (r + 1)) := Finset.sum_le_sum fun r _ ↦ hblock_le r
      _ ≤ C₀ * ∑' r : ℕ, μ.real (A (r + 1)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hA1_sum.sum_le_tsum _ fun _ _ ↦ measureReal_nonneg) (by positivity)
  have hexp2_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp4_lt : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set C₂ : ℝ := (1 - Real.exp (-1 / 2))⁻¹
  set C₃ : ℝ := (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-1 / 4))⁻¹
  set C_lin : ℝ := 1 + 2 * C₂ + 2 * C₃
  set C_quad : ℝ := 2 * Real.exp 2
  have hC₂_nn : 0 ≤ C₂ := inv_nonneg.mpr (by linarith)
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
  have hC_tot_pos : 0 < C_lin + C_quad := by positivity
  have hpair_bound : ∀ R : ℕ,
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, μ.real (A r ∩ A s) ≤
        C_lin * (∑ r ∈ Finset.range R, μ.real (A r)) +
          C_quad * (∑ r ∈ Finset.range R, μ.real (A r)) ^ 2 := fun R ↦ by
    set M_R : ℝ := ∑ r ∈ Finset.range R, μ.real (A r)
    have hsymm_split : ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, μ.real (A r ∩ A s) =
        M_R + 2 * ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s, μ.real (A r ∩ A s) := by
      induction R with
      | zero => simp [M_R]
      | succ n ih =>
        simp only [M_R] at ih ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun r ↦ μ.real (A r)),
          Finset.sum_range_succ (f := fun s ↦ ∑ r ∈ Finset.range s, μ.real (A r ∩ A s))]
        have hprev : ∑ x ∈ Finset.range n, ∑ s ∈ Finset.range (n + 1), μ.real (A x ∩ A s) =
            (∑ x ∈ Finset.range n, ∑ s ∈ Finset.range n, μ.real (A x ∩ A s)) +
              ∑ x ∈ Finset.range n, μ.real (A x ∩ A n) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_range_succ _ n
        have hlast : ∑ s ∈ Finset.range (n + 1), μ.real (A n ∩ A s) =
            (∑ s ∈ Finset.range n, μ.real (A s ∩ A n)) + μ.real (A n) := by
          rw [Finset.sum_range_succ, Set.inter_self]
          exact congrArg (· + μ.real (A n)) (Finset.sum_congr rfl fun _ _ ↦ by rw [Set.inter_comm])
        rw [hprev, hlast, ih]; ring
    have htri_term : ∀ s ∈ Finset.range R, ∀ r ∈ Finset.range s,
        μ.real (A r ∩ A s) ≤ Real.exp 2 * μ.real (A r) * μ.real (A s) +
          (if p (k r) ≤ 2 * p (k s)
            then μ.real (A r) * Real.exp (-(((s - r : ℕ) : ℝ) / 2)) else 0) +
          (if 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r)
            then μ.real (A s) * Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) else 0) :=
      fun s _ r hrs ↦ by
        have hr_lt_s : r < s := Finset.mem_range.mp hrs
        have hkr_le_ks : k r ≤ k s := (hk_strict hr_lt_s).le
        have hinter_eq : μ.real (A r ∩ A s) =
            (1 - p (k r)) ^ (k r) * (1 - p (k s)) ^ (k s - k r) :=
          measureReal_prefixSupMax_inter_eq_of_isIIDSample hξ (hk_ge1 r) hkr_le_ks
            (hu (hk_ge1 r) (hk_ge1 s) hkr_le_ks)
        have hAr_eq := measureReal_prefixSupMax_le_of_isIIDSample hξ (hk_ge1 r) (u (k r))
        have hAs_eq := measureReal_prefixSupMax_le_of_isIIDSample hξ (hk_ge1 s) (u (k s))
        have hterm1_nn : 0 ≤ Real.exp 2 * μ.real (A r) * μ.real (A s) := by positivity
        have hterm2_nn : 0 ≤ (if p (k r) ≤ 2 * p (k s)
            then μ.real (A r) * Real.exp (-(((s - r : ℕ) : ℝ) / 2)) else 0) := by
          split_ifs <;> positivity
        have hterm3_nn : 0 ≤ (if 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r)
            then μ.real (A s) * Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) else 0) := by
          split_ifs <;> positivity
        by_cases hc1 : (k r : ℝ) * p (k s) ≤ 1
        · have hps_half : p (k s) ≤ 1 / 2 := (hp_quarter _ (hk_ge_N₀ s)).trans (by norm_num)
          have hpow_lo : Real.exp (-2) ≤ (1 - p (k s)) ^ (k r) := by
            calc Real.exp (-2)
                ≤ Real.exp (-2 * ((k r : ℝ) * p (k s))) := Real.exp_le_exp.mpr (by linarith)
              _ = (Real.exp (-2 * p (k s))) ^ (k r) := by
                    rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring)
              _ ≤ (1 - p (k s)) ^ (k r) := pow_le_pow_left₀ (Real.exp_nonneg _)
                    (exp_neg_two_mul_le_one_sub (hp_nn _) hps_half) (k r)
          have hprod_As : (1 - p (k s)) ^ (k r) * (1 - p (k s)) ^ (k s - k r) = μ.real (A s) := by
            rw [hAs_eq, ← pow_add, Nat.add_sub_of_le hkr_le_ks]
          have hc1_bound : μ.real (A r ∩ A s) ≤ Real.exp 2 * μ.real (A r) * μ.real (A s) := by
            have hmul := mul_le_mul_of_nonneg_left hpow_lo
              (mul_nonneg (Real.exp_nonneg 2) (measureReal_nonneg (μ := μ) (s := A r ∩ A s)))
            have h1 : Real.exp 2 * μ.real (A r ∩ A s) * Real.exp (-2) = μ.real (A r ∩ A s) := by
              calc Real.exp 2 * μ.real (A r ∩ A s) * Real.exp (-2)
                  = (Real.exp 2 * Real.exp (-2)) * μ.real (A r ∩ A s) := by ring
                _ = μ.real (A r ∩ A s) := by rw [← Real.exp_add]; simp
            have h2 : Real.exp 2 * μ.real (A r ∩ A s) * (1 - p (k s)) ^ (k r) =
                Real.exp 2 * μ.real (A r) * μ.real (A s) := by
              rw [hinter_eq, hAr_eq, ← hprod_As]; ring
            linarith
          linarith
        · push Not at hc1
          by_cases hc2 : p (k r) ≤ 2 * p (k s)
          · have hsum_lo := sub_le_sum_Ioc_of_block_ge_one hk_strict.monotone hk_lo hr_lt_s.le
            have hsum_hi : ∑ j ∈ Finset.Ioc (k r) (k s), p j ≤
                ((k s - k r : ℕ) : ℝ) * (2 * p (k s)) := by
              calc ∑ j ∈ Finset.Ioc (k r) (k s), p j
                  ≤ ∑ _j ∈ Finset.Ioc (k r) (k s), (2 * p (k s)) := Finset.sum_le_sum fun j hj ↦
                      (hp_anti (hk_ge1 r) ((hk_ge1 r).trans (Finset.mem_Ioc.mp hj).1.le)
                        (Finset.mem_Ioc.mp hj).1.le).trans hc2
                _ = ((k s - k r : ℕ) : ℝ) * (2 * p (k s)) := by
                    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
            have hc2_bound :
                μ.real (A r ∩ A s) ≤ μ.real (A r) * Real.exp (-(((s - r : ℕ) : ℝ) / 2)) := by
              rw [hinter_eq, ← hAr_eq]
              refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
              calc (1 - p (k s)) ^ (k s - k r)
                  ≤ (Real.exp (-p (k s))) ^ (k s - k r) :=
                    pow_le_pow_left₀ (sub_nonneg.mpr (hp_le1 _))
                      (Real.one_sub_le_exp_neg (p (k s))) (k s - k r)
                _ = Real.exp (-(((k s - k r : ℕ) : ℝ) * p (k s))) := by
                    rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring)
                _ ≤ Real.exp (-(((s - r : ℕ) : ℝ) / 2)) :=
                    Real.exp_le_exp.mpr (by linarith [hsum_lo.trans hsum_hi])
            simp only [hc2, ↓reduceIte]; linarith
          · have hc2' : 2 * p (k s) < p (k r) := lt_of_not_ge hc2
            have hbase := one_sub_le_one_sub_mul_exp_neg_sub (hp_nn _)
              (hp_anti (hk_ge1 r) (hk_ge1 s) hkr_le_ks) (hp_le1 _)
            have hc3_bound : μ.real (A r ∩ A s) ≤
                μ.real (A s) * Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) := by
              rw [hinter_eq, hAs_eq]
              calc (1 - p (k r)) ^ (k r) * (1 - p (k s)) ^ (k s - k r)
                  ≤ ((1 - p (k s)) * Real.exp (-(p (k r) - p (k s)))) ^ (k r) *
                      (1 - p (k s)) ^ (k s - k r) := mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (sub_nonneg.mpr (hp_le1 _)) hbase (k r))
                      (pow_nonneg (sub_nonneg.mpr (hp_le1 _)) _)
                _ = ((1 - p (k s)) ^ (k r) * (1 - p (k s)) ^ (k s - k r)) *
                      (Real.exp (-(p (k r) - p (k s)))) ^ (k r) := by rw [mul_pow]; ring
                _ = (1 - p (k s)) ^ (k s) * Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) := by
                    rw [← pow_add, Nat.add_sub_of_le hkr_le_ks, ← Real.exp_natCast_mul]
                    exact congrArg₂ (· * ·) rfl (congrArg Real.exp (by ring))
            simp only [hc1, hc2', and_self, ↓reduceIte]; linarith
    have hsum1 : ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s,
        Real.exp 2 * μ.real (A r) * μ.real (A s) ≤ Real.exp 2 * M_R ^ 2 := by
      calc ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s, Real.exp 2 * μ.real (A r) * μ.real (A s)
          ≤ ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range R, Real.exp 2 * μ.real (A r) * μ.real (A s) :=
            Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Finset.mem_range.mp hs).le) fun _ _ _ ↦ by positivity
        _ = Real.exp 2 * M_R ^ 2 := by
            dsimp only [M_R]; rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hsum2 : ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s,
        (if p (k r) ≤ 2 * p (k s)
          then μ.real (A r) * Real.exp (-(((s - r : ℕ) : ℝ) / 2)) else 0) ≤ C₂ * M_R := by
      have hgeom2 := summable_geometric_of_lt_one (Real.exp_nonneg _) hexp2_lt
      calc ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s,
              (if p (k r) ≤ 2 * p (k s)
                then μ.real (A r) * Real.exp (-(((s - r : ℕ) : ℝ) / 2)) else 0)
          ≤ ∑ r ∈ Finset.range R, ∑ s ∈ Finset.Ico (r + 1) R,
              μ.real (A r) * (Real.exp (-1 / 2)) ^ (s - r) := by
            rw [← sum_swap_lt_eq_Ico (fun r s ↦ μ.real (A r) * (Real.exp (-1 / 2)) ^ (s - r)) R]
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
            split_ifs
            · refine le_of_eq (congrArg (μ.real (A r) * ·) ?_)
              rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring)
            · positivity
        _ ≤ ∑ r ∈ Finset.range R, μ.real (A r) * C₂ := Finset.sum_le_sum fun r _ ↦ by
            rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            have hinj : ∑ s ∈ Finset.Ico (r + 1) R, (Real.exp (-1 / 2)) ^ (s - r) =
                ∑ d ∈ (Finset.Ico (r + 1) R).image (fun s ↦ s - r), (Real.exp (-1 / 2)) ^ d :=
              (Finset.sum_image fun a ha b hb hab ↦ by
                have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega).symm
            rw [hinj]; dsimp only [C₂]
            rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hexp2_lt]
            exact hgeom2.sum_le_tsum _ fun _ _ ↦ by positivity
        _ = C₂ * M_R := by
            dsimp only [M_R]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsum3 : ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s,
        (if 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r)
          then μ.real (A s) * Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) else 0) ≤ C₃ * M_R := by
      calc ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s,
              (if 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r)
                then μ.real (A s) * Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) else 0)
          = ∑ s ∈ Finset.range R, μ.real (A s) *
              ∑ r ∈ (Finset.range s).filter
                (fun r ↦ 1 < (k r : ℝ) * p (k s) ∧ 2 * p (k s) < p (k r)),
                Real.exp (-((k r : ℝ) * (p (k r) - p (k s)))) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [Finset.sum_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
        _ ≤ ∑ s ∈ Finset.range R, μ.real (A s) * C₃ :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (sum_dyadic_shells_le hk_strict hk_ge1 hp_anti hk_lo s
                (hp_pos (k s) (hk_ge_N₀ s))) measureReal_nonneg
        _ = C₃ * M_R := by
            dsimp only [M_R]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have htri_sum : ∑ s ∈ Finset.range R, ∑ r ∈ Finset.range s, μ.real (A r ∩ A s) ≤
        Real.exp 2 * M_R ^ 2 + C₂ * M_R + C₃ * M_R := by
      refine (Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum (htri_term s hs)).trans ?_
      simp only [Finset.sum_add_distrib]; linarith
    rw [hsymm_split]; dsimp only [C_lin, C_quad]; linarith
  have hM_top : Tendsto (fun R : ℕ ↦ ∑ r ∈ Finset.range R, μ.real (A r)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hA_div
  have hratio_ev : ∀ᶠ R : ℕ in atTop, (C_lin + C_quad)⁻¹ ≤ prefixCorrelationRatio μ A R := by
    filter_upwards [hM_top.eventually_ge_atTop 1] with R hMR_ge1
    set M_R : ℝ := ∑ r ∈ Finset.range R, μ.real (A r)
    set V_R : ℝ := ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, μ.real (A r ∩ A s)
    have hVR_le : V_R ≤ (C_lin + C_quad) * M_R ^ 2 := by
      have h1 : M_R ≤ M_R ^ 2 := by nlinarith
      linarith [hpair_bound R, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C_lin)]
    have hVR_pos : 0 < V_R := by
      have hdiag : M_R ≤ V_R := Finset.sum_le_sum fun r hr ↦ by
        simpa [Set.inter_self] using Finset.single_le_sum
          (f := fun s ↦ μ.real (A r ∩ A s)) (fun _ _ ↦ measureReal_nonneg) hr
      linarith
    rw [prefixCorrelationRatio_def, inv_eq_one_div, div_le_div_iff₀ hC_tot_pos hVR_pos]; linarith
  have hKS_pos : 0 < μ.real (Filter.limsup A Filter.atTop) :=
    (inv_pos.mpr hC_tot_pos).trans_le
      ((le_limsup_of_frequently_le hratio_ev.frequently
        (isBoundedUnder_le_prefixCorrelationRatio μ hA_meas)).trans
        (limsup_prefixCorrelationRatio_le_measureReal_limsup hA_meas hA_div))
  have hsub_limsup : Filter.limsup A Filter.atTop ⊆ Filter.limsup E Filter.atTop := fun ω hω ↦ by
    rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω ⊢
    exact fun m ↦ let ⟨r, hmr, hωr⟩ := hω m; ⟨k r, hmr.trans (hk_strict.id_le r), hωr⟩
  have hE_pos : 0 < μ.real (Filter.limsup E Filter.atTop) :=
    hKS_pos.trans_le (measureReal_mono hsub_limsup (measure_ne_top μ _))
  rcases measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample hξ u with h0 | h1
  · exfalso; simp [E, measureReal_def, h0] at hE_pos
  · exact h1

/-- **Divergent Robbins–Siegmund–Klass partial-maximum theorem**: if `IsIIDSample ξ ν μ`,
`MonotoneOn u (Set.Ici 1)`, and the series
`fun n ↦ ν.real (Set.Ioi (u (n + 1))) * Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1)))))`
is not summable, then `μ (limsup {prefixSupMax ξ n ≤ u n}) = 1` (requiring neither `p_n → 0` nor
`n * p_n → ∞` as separate assumptions). -/
theorem measure_limsup_prefixSupMax_le_eq_one_of_not_summable {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ν.real (Set.Ioi (u (n + 1))) *
        Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))))) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  by_cases hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop
  · exact measure_limsup_prefixSupMax_le_eq_one_of_tendsto_of_not_summable hξ hu
      (tendsto_measureReal_Ioi_zero_of_monotoneOn_of_not_summable hu hdiv) hnp hdiv
  · rw [Filter.tendsto_atTop_atTop] at hnp; push Not at hnp
    obtain ⟨M, hM⟩ := hnp
    exact measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le hξ (M := M)
      (Filter.frequently_atTop.mpr fun N ↦ let ⟨n, hn, hlt⟩ := hM N; ⟨n, hn, hlt.le⟩)

/-- **Complete Robbins–Siegmund–Klass zero–one equivalence (zero-probability form)**: for any
`IsIIDSample ξ ν μ` and any sequence `u : ℕ → ℝ` nondecreasing on `Set.Ici 1`,
`μ (limsup {prefixSupMax ξ n ≤ u n}) = 0` holds if and only if `(n : ℝ) * ν.real (Set.Ioi (u n))`
diverges to `+∞` and the Robbins–Siegmund–Klass series is summable. -/
theorem measure_limsup_prefixSupMax_le_eq_zero_iff {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1)) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 0 ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop ∧
        Summable (fun n : ℕ ↦
          ν.real (Set.Ioi (u (n + 1))) *
            Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1)))))) := by
  refine ⟨fun h0 ↦ ⟨?_, ?_⟩, fun ⟨hnp, hsum⟩ ↦
    measure_limsup_prefixSupMax_le_eq_zero_of_summable hξ hu hnp hsum⟩
  · by_contra hnp
    rw [Filter.tendsto_atTop_atTop] at hnp; push Not at hnp
    obtain ⟨M, hM⟩ := hnp
    have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) * ν.real (Set.Ioi (u n)) ≤ M :=
      Filter.frequently_atTop.mpr fun N ↦ let ⟨n, hn, hlt⟩ := hM N; ⟨n, hn, hlt.le⟩
    exact zero_ne_one (h0 ▸ measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le hξ hfreq)
  · by_contra hdiv
    exact zero_ne_one (h0 ▸ measure_limsup_prefixSupMax_le_eq_one_of_not_summable hξ hu hdiv)

/-- **Complete Robbins–Siegmund–Klass zero–one equivalence (unit-probability form)**: for any
`IsIIDSample ξ ν μ` and any sequence `u : ℕ → ℝ` nondecreasing on `Set.Ici 1`,
`μ (limsup {prefixSupMax ξ n ≤ u n}) = 1` holds if and only if either
`(n : ℝ) * ν.real (Set.Ioi (u n))` fails to diverge to `+∞` or the Robbins–Siegmund–Klass series
diverges. -/
theorem measure_limsup_prefixSupMax_le_eq_one_iff {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1)) :
    μ (Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop) = 1 ↔
      ¬ (Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop ∧
        Summable (fun n : ℕ ↦
          ν.real (Set.Ioi (u (n + 1))) *
            Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1))))))) := by
  rw [← measure_limsup_prefixSupMax_le_eq_zero_iff hξ hu]
  rcases measure_limsup_prefixSupMax_le_zero_or_one_of_isIIDSample hξ u with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Almost-everywhere eventual strict exceedance characterization for nondecreasing `u` on
`Set.Ici 1`: `(∀ᵐ ω ∂μ, ∀ᶠ n in atTop, u n < prefixSupMax ξ n ω)` holds iff `n * p_n → +∞` and the
Robbins–Siegmund–Klass series is summable. -/
theorem ae_eventually_lt_prefixSupMax_iff {Ω : Type*}
    [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Ici 1)) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, u n < prefixSupMax ξ n ω) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop ∧
        Summable (fun n : ℕ ↦
          ν.real (Set.Ioi (u (n + 1))) *
            Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1)))))) := by
  rw [← measure_limsup_prefixSupMax_le_eq_zero_iff hξ hu, ae_iff]
  have hset : {ω : Ω | ¬ ∀ᶠ n in atTop, u n < prefixSupMax ξ n ω} =
      Filter.limsup (fun n ↦ {ω | prefixSupMax ξ n ω ≤ u n}) Filter.atTop := by
    ext ω; simp only [Set.mem_ofPred_eq, not_eventually, not_lt, mem_limsup_iff_frequently_mem]
  rw [hset]

end DivergentCriterion

/-! ### 5. Exponential Envelope Witnesses and Necessity of Mutual Independence -/

section ExponentialWitnesses

/-- Canonical unit-rate exponential i.i.d. witness at `u n = Real.log n`: the normalized tail
satisfies `(n : ℝ) * (expMeasure 1).real (Set.Ioi (Real.log n)) = 1` for `n ≥ 1`, and the partial
maximum falls below `Real.log n` infinitely often with probability `1`. -/
theorem measure_limsup_prefixSupMax_le_log_expMeasure_eq_one :
    let ν : Measure ℝ := expMeasure 1
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ ν)
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * ν.real (Set.Ioi (Real.log (n : ℝ))) = 1) ∧
      μ (Filter.limsup
        (fun n : ℕ ↦ {ω : ℕ → ℝ | prefixSupMax (fun i q ↦ q i) n ω ≤ Real.log (n : ℝ)})
        Filter.atTop) = 1 := by
  dsimp only
  have hν : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hiid : IsIIDSample (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (expMeasure 1)
      (Measure.infinitePi (Function.const ℕ (expMeasure 1))) :=
    isIIDSample_eval_infinitePi (expMeasure 1)
  have htail : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (expMeasure 1).real (Set.Ioi (Real.log (n : ℝ))) = 1 :=
    fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
      rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (Real.log (n : ℝ)),
        ite_eq_left (Real.log_nonneg hn1), one_mul, Real.exp_neg, Real.exp_log hn_pos,
        mul_inv_cancel₀ hn_pos.ne']
  exact ⟨htail, measure_limsup_prefixSupMax_le_eq_one_of_frequently_mul_le hiid (M := 1)
    (((eventually_ge_atTop 1).mono fun n hn ↦ (htail n hn).le).frequently)⟩

/-- Canonical unit-rate exponential i.i.d. witness at `u n = (1 / 2) * Real.log n`: `u` is
nondecreasing on `Set.Ici 1`, `(n : ℝ) * ν.real (Set.Ioi (u n)) = Real.sqrt n → +∞`, the
Robbins–Siegmund–Klass series converges, and the partial maximum falls below `(1 / 2) * Real.log n`
infinitely often with probability `0`. -/
theorem measure_limsup_prefixSupMax_le_half_log_expMeasure_eq_zero :
    let ν : Measure ℝ := expMeasure 1
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ ν)
    let u : ℕ → ℝ := fun n ↦ (1 / 2) * Real.log (n : ℝ)
    MonotoneOn u (Set.Ici 1) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ν.real (Set.Ioi (u n))) atTop atTop ∧
      Summable (fun n : ℕ ↦
        ν.real (Set.Ioi (u (n + 1))) *
          Real.exp (-((n + 1 : ℝ) * ν.real (Set.Ioi (u (n + 1)))))) ∧
      μ (Filter.limsup
        (fun n : ℕ ↦ {ω : ℕ → ℝ | prefixSupMax (fun i q ↦ q i) n ω ≤ u n})
        Filter.atTop) = 0 := by
  dsimp only
  have hν : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hiid : IsIIDSample (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (expMeasure 1)
      (Measure.infinitePi (Function.const ℕ (expMeasure 1))) :=
    isIIDSample_eval_infinitePi (expMeasure 1)
  let u : ℕ → ℝ := fun n ↦ (1 / 2) * Real.log (n : ℝ)
  have hu_mono : MonotoneOn u (Set.Ici 1) := fun a ha b _ hab ↦
    mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab))
      (by norm_num)
  have htail : ∀ n : ℕ, 1 ≤ n →
      (expMeasure 1).real (Set.Ioi (u n)) = (Real.sqrt (n : ℝ))⁻¹ ∧
        (n : ℝ) * (expMeasure 1).real (Set.Ioi (u n)) = Real.sqrt (n : ℝ) := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    have hlog_sqrt : u n = Real.log (Real.sqrt (n : ℝ)) := by
      dsimp only [u]; rw [Real.log_sqrt hn_pos.le]; ring
    have hp : (expMeasure 1).real (Set.Ioi (u n)) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (u n),
        ite_eq_left (mul_nonneg (by norm_num) (Real.log_nonneg hn1)),
        one_mul, hlog_sqrt, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hn_pos)]
    refine ⟨hp, ?_⟩
    rw [hp]
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    calc (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹
        = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) := by
            rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt (n : ℝ) := by rw [mul_inv_cancel₀ hsq_ne, mul_one]
  have hnp_top :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (expMeasure 1).real (Set.Ioi (u n))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ (htail n hn).2.symm)
  have hsum : Summable (fun n : ℕ ↦ (expMeasure 1).real (Set.Ioi (u (n + 1))) *
      Real.exp (-((n + 1 : ℝ) * (expMeasure 1).real (Set.Ioi (u (n + 1)))))) := by
    have hdom : Summable (fun n : ℕ ↦ 256 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 256
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    obtain ⟨hp_eq, hnp_eq⟩ := htail (n + 1) (Nat.succ_pos n)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hp_le1 : (expMeasure 1).real (Set.Ioi (u (n + 1))) ≤ 1 := by
      rw [hp_eq]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.succ_pos n)))
    set t : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have hpow4 : ((n + 1 : ℕ) : ℝ) ^ 2 / 256 ≤ Real.exp t := by
      have h1 : (t / 4) ^ 4 = ((n + 1 : ℕ) : ℝ) ^ 2 / 256 := by
        calc (t / 4) ^ 4 = (t ^ 2) ^ 2 / 256 := by ring
          _ = ((n + 1 : ℕ) : ℝ) ^ 2 / 256 := by rw [Real.sq_sqrt hn_pos.le]
      have h2 : (t / 4) ^ 4 ≤ (1 + t / 4) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h3 : (1 + t / 4) ^ 4 ≤ (Real.exp (t / 4)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 4)]) 4
      have h4 : (Real.exp (t / 4)) ^ 4 = Real.exp t := by
        rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring)
      linarith
    have hexp_neg : Real.exp (-t) ≤ 256 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by positivity) hpow4).trans_eq (by field_simp [hn_pos.ne'])
    have hcast_eq : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast_eq, hnp_eq]
    exact (mul_le_mul hp_le1 hexp_neg (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ⟨hu_mono, hnp_top, hsum,
    measure_limsup_prefixSupMax_le_eq_zero_of_summable hiid hu_mono hnp_top hsum⟩

/-- Necessity of mutual independence: for the comonotonic sequence `Y k x = x` on
`(ℝ, expMeasure 1)`, every coordinate has law `expMeasure 1` and `(expMeasure 1).real (Ioi 1) =
Real.exp (-1) > 0`, yet `limsup (fun n ↦ {x | prefixSupMax Y n x ≤ 1}) atTop` has probability
`1 - Real.exp (-1) ∈ (0, 1)`, violating both the Hewitt–Savage zero–one dichotomy and the
non-vanishing tail vanishing criterion when independence is omitted. -/
theorem measureReal_limsup_prefixSupMax_comonotonic_expMeasure_eq :
    let ν : Measure ℝ := expMeasure 1
    let Y : ℕ → ℝ → ℝ := Function.const ℕ id
    (∀ k : ℕ, Measurable (Y k) ∧ Measure.map (Y k) ν = ν) ∧
      0 < ν.real (Set.Ioi 1) ∧
      ν.real (Filter.limsup (fun n : ℕ ↦ {x : ℝ | prefixSupMax Y n x ≤ 1}) Filter.atTop) =
        1 - Real.exp (-1) ∧
      0 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 1 := by
  dsimp only
  have hν : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have htail1 : (expMeasure 1).real (Set.Ioi 1) = Real.exp (-1) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 1, ite_eq_left zero_le_one]; simp
  have hlimsup_eq : Filter.limsup
      (fun n : ℕ ↦ {x : ℝ | prefixSupMax (Function.const ℕ (id : ℝ → ℝ)) n x ≤ 1})
      Filter.atTop = (Set.Ioi (1 : ℝ))ᶜ := by
    ext x
    have hval : ∀ n : ℕ, 1 ≤ n → prefixSupMax (Function.const ℕ (id : ℝ → ℝ)) n x = x :=
      fun n hn ↦ le_antisymm ((prefixSupMax_le_iff hn).mpr fun _ _ ↦ le_rfl)
        (le_prefixSupMax (Function.const ℕ (id : ℝ → ℝ))
          (Nat.zero_lt_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)) x)
    simp only [mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_Ioi, not_lt]
    refine ⟨fun hfreq ↦ ?_, fun hx1 ↦ ?_⟩
    · obtain ⟨n, hle, hn1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
      rwa [hval n hn1] at hle
    · exact ((eventually_ge_atTop 1).mono fun n hn ↦ by rwa [hval n hn]).frequently
  refine ⟨fun _ ↦ ⟨measurable_id, Measure.map_id⟩, htail1 ▸ Real.exp_pos (-1), ?_, ?_, ?_⟩
  · rw [hlimsup_eq, measureReal_compl measurableSet_Ioi, probReal_univ, htail1]
  · have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · linarith [Real.exp_pos (-1)]

end ExponentialWitnesses

end ProbabilityTheory
