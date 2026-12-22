module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Dyadic Herz Spaces: Shells, Extended Quasi-Seminorms, Completeness, and Embeddings

This module develops the foundational theory of homogeneous and inhomogeneous dyadic Herz spaces
on pseudometric and normed measure spaces: dyadic balls and annular shells, extended sequence and
Herz quasi-seminorms, membership predicates, submodule structures, quasi-triangle and Minkowski
inequalities, Banach completeness, scale coincidences, power-weighted $L^p$ equivalence, the
$\dot{K}_p^{\alpha,q} \cap L^p = K_p^{\alpha,q}$ intersection identity, and monotonicity
embeddings in the secondary exponent $q$ and radial weight $\alpha$.

## Main declarations

* `MeasureTheory.herzBall`, `MeasureTheory.herzShell`, `MeasureTheory.inhomHerzShell`,
  `MeasureTheory.herzContShell`: dyadic balls, homogeneous/inhomogeneous dyadic shells, and
  continuous-scale shells, with measurability, pairwise disjointness, covering, and Haar volume
  bounds.
* `MeasureTheory.eFamLpNorm`, `MeasureTheory.eSeqLpNorm`, `MeasureTheory.eHomHerzNorm`,
  `MeasureTheory.eInhomHerzNorm`, `MeasureTheory.eInhomHerzShellNorm`, `MeasureTheory.MemHomHerz`,
  `MeasureTheory.MemInhomHerz`, `MeasureTheory.homHerzSubmodule`,
  `MeasureTheory.inhomHerzSubmodule`: extended sequence and Herz quasi-seminorms, membership
  predicates, domain-indicator restriction bridges, quasi-triangle and Minkowski inequalities, and
  submodule structures.
* `MeasureTheory.cauchy_complete_eHomHerzNorm`, `MeasureTheory.cauchy_complete_eInhomHerzNorm`:
  Banach completeness of homogeneous and inhomogeneous Herz spaces (`1 ≤ p, q ≤ ∞`).
* `MeasureTheory.eHomHerzNorm_zero_weight_eq_eLpNorm_compl_zero`,
  `MeasureTheory.eHomHerzNorm_zero_weight_eq_eLpNorm`,
  `MeasureTheory.eInhomHerzShellNorm_zero_weight_eq_eLpNorm`,
  `MeasureTheory.memHomHerz_zero_weight_iff_memLp`,
  `MeasureTheory.memInhomHerz_zero_weight_iff_memLp`,
  `MeasureTheory.mul_eHomHerzNorm_rpow_le_lintegral`,
  `MeasureTheory.lintegral_le_mul_eHomHerzNorm_rpow`,
  `MeasureTheory.memInhomHerz_iff_memHomHerz_and_memLp`,
  `MeasureTheory.eHomHerzNorm_le_of_exponent_le`, `MeasureTheory.eInhomHerzNorm_le_of_exponent_le`,
  `MeasureTheory.eInhomHerzNorm_le_of_weight_le`: coincidences, power-weighted $L^p$ equivalence,
  intersection identity, and parameter embeddings.
* `MeasureTheory.exists_memHomHerz_and_not_memHomHerz_volume`: non-vacuity and non-tautology
  witnesses for `MemHomHerz` and `MemInhomHerz`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Dyadic Balls and Shells (`def:herz-space`) -/

section DyadicShells

variable {E : Type*}

section PseudoMetricSpace

/-- The centered open dyadic ball `B_k = B(0, 2 ^ k)` of integer scale `k : ℤ`. -/
noncomputable def herzBall (E : Type*) [PseudoMetricSpace E] [Zero E] (k : ℤ) : Set E :=
  Metric.ball (0 : E) ((2 : ℝ) ^ k)

/-- The homogeneous dyadic shell `R_k = B_k \ B_{k - 1}` of integer scale `k : ℤ`. -/
noncomputable def herzShell (E : Type*) [PseudoMetricSpace E] [Zero E] (k : ℤ) : Set E :=
  herzBall E k \ herzBall E (k - 1)

/-- The inhomogeneous dyadic shell `R̂_k`, equal to `B_0` at `k = 0` and `R_k` for `k ≥ 1`. -/
noncomputable def inhomHerzShell (E : Type*) [PseudoMetricSpace E] [Zero E] : ℕ → Set E
  | 0 => herzBall E 0
  | k + 1 => herzShell E ((k : ℤ) + 1)

variable [PseudoMetricSpace E] [Zero E]

theorem herzBall_def (k : ℤ) : herzBall E k = Metric.ball (0 : E) ((2 : ℝ) ^ k) := rfl
theorem herzShell_def (k : ℤ) : herzShell E k = herzBall E k \ herzBall E (k - 1) := rfl

theorem inhomHerzShell_def :
    inhomHerzShell E = fun k : ℕ ↦
      match k with
      | 0 => herzBall E 0
      | k + 1 => herzShell E ((k : ℤ) + 1) := rfl

@[simp, grind =] theorem mem_herzBall_iff {x : E} {k : ℤ} :
    x ∈ herzBall E k ↔ dist x 0 < (2 : ℝ) ^ k := Metric.mem_ball
@[simp, grind =] theorem mem_herzShell_iff {x : E} {k : ℤ} :
    x ∈ herzShell E k ↔ (2 : ℝ) ^ (k - 1) ≤ dist x 0 ∧ dist x 0 < (2 : ℝ) ^ k := by
  simp only [herzShell_def, Set.mem_sdiff, mem_herzBall_iff, not_lt, and_comm]
@[simp, grind =] theorem inhomHerzShell_zero : inhomHerzShell E 0 = herzBall E 0 := rfl
@[simp, grind =] theorem inhomHerzShell_succ (k : ℕ) :
    inhomHerzShell E (k + 1) = herzShell E ((k : ℤ) + 1) := rfl
theorem herzBall_mono : Monotone (herzBall E) := fun _ _ hkl ↦
  Metric.ball_subset_ball (zpow_le_zpow_right₀ one_le_two hkl)
theorem herzShell_subset_herzBall (k : ℤ) : herzShell E k ⊆ herzBall E k := sdiff_subset

/-- The homogeneous dyadic shells `(herzShell E k)_{k : ℤ}` are pairwise disjoint. -/
theorem pairwiseDisjoint_herzShell : (univ : Set ℤ).PairwiseDisjoint (herzShell E) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_left]; intro x hxj hxk
  rw [mem_herzShell_iff] at hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · linarith [hxj.2, hxk.1, zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : j ≤ k - 1)]
  · linarith [hxk.2, hxj.1, zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : k ≤ j - 1)]

/-- The inhomogeneous dyadic shells `(inhomHerzShell E k)_{k : ℕ}` are pairwise disjoint. -/
theorem pairwiseDisjoint_inhomHerzShell : (univ : Set ℕ).PairwiseDisjoint (inhomHerzShell E) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_left]; intro x hxj hxk
  cases j with
  | zero =>
    cases k with
    | zero => exact hjk rfl
    | succ k' =>
      rw [inhomHerzShell_zero, mem_herzBall_iff, zpow_zero] at hxj
      rw [inhomHerzShell_succ, mem_herzShell_iff] at hxk
      linarith [hxk.1, one_le_zpow₀ (a := (2 : ℝ)) one_le_two (by omega : 0 ≤ (k' : ℤ) + 1 - 1)]
  | succ j' =>
    cases k with
    | zero =>
      rw [inhomHerzShell_zero, mem_herzBall_iff, zpow_zero] at hxk
      rw [inhomHerzShell_succ, mem_herzShell_iff] at hxj
      linarith [hxj.1, one_le_zpow₀ (a := (2 : ℝ)) one_le_two (by omega : 0 ≤ (j' : ℤ) + 1 - 1)]
    | succ k' =>
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_herzShell trivial trivial (by omega : (j' : ℤ) + 1 ≠ (k' : ℤ) + 1))
        hxj hxk

/-- The inhomogeneous dyadic shells cover the entire space `E`. -/
theorem iUnion_inhomHerzShell_eq_univ : ⋃ k : ℕ, inhomHerzShell E k = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx0 : dist x 0 < 1
  · exact ⟨0, by simpa [mem_herzBall_iff] using hx0⟩
  · push Not at hx0
    have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop (dist x 0)).exists
    set ex : ∃ k : ℕ, dist x 0 < (2 : ℝ) ^ (k + 1) := ⟨n, hn⟩
    refine ⟨Nat.find ex + 1, ?_⟩
    rw [inhomHerzShell_succ, mem_herzShell_iff]
    refine ⟨?_, by exact_mod_cast Nat.find_spec ex⟩
    rcases eq_or_ne (Nat.find ex) 0 with hm0 | hm0
    · simpa [hm0] using hx0
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hmin := Nat.find_min ex (hk' ▸ Nat.lt_succ_self k')
      push Not at hmin; rw [hk', Nat.cast_succ, add_sub_cancel_right]; exact_mod_cast hmin

/-- The positive-scale dyadic shells cover `(herzBall E 0)ᶜ`. -/
theorem iUnion_herzShell_succ_eq_compl_herzBall_zero :
    ⋃ k : ℕ, herzShell E ((k : ℤ) + 1) = (herzBall E 0)ᶜ := by
  ext x; simp only [mem_iUnion, mem_compl_iff]
  refine ⟨fun ⟨k, hxk⟩ hx0 ↦ Set.disjoint_left.mp
    (pairwiseDisjoint_inhomHerzShell (E := E) trivial trivial (Nat.succ_ne_zero k)) hxk hx0,
    fun hx0 ↦ ?_⟩
  rcases mem_iUnion.mp (iUnion_inhomHerzShell_eq_univ (E := E) ▸ mem_univ x) with ⟨m, hm⟩
  cases m with | zero => exact (hx0 hm).elim | succ k => exact ⟨k, hm⟩

section Measurable

variable [MeasurableSpace E] [OpensMeasurableSpace E]

@[measurability]
theorem measurableSet_herzBall (k : ℤ) : MeasurableSet (herzBall E k) := measurableSet_ball

@[measurability]
theorem measurableSet_herzShell (k : ℤ) : MeasurableSet (herzShell E k) :=
  (measurableSet_herzBall k).diff (measurableSet_herzBall (k - 1))

@[measurability]
theorem measurableSet_inhomHerzShell (k : ℕ) : MeasurableSet (inhomHerzShell E k) := by
  cases k with
  | zero => exact measurableSet_herzBall 0
  | succ k' => exact measurableSet_herzShell ((k' : ℤ) + 1)

end Measurable

end PseudoMetricSpace

section SeminormedAddCommGroup

/-- The continuous-scale shell `R(u) = {x : E | u / 2 ≤ ‖x‖ ∧ ‖x‖ < u}` for `u : ℝ`. -/
def herzContShell (E : Type*) [SeminormedAddCommGroup E] (u : ℝ) : Set E :=
  {x : E | u / 2 ≤ ‖x‖ ∧ ‖x‖ < u}

variable [SeminormedAddCommGroup E]

theorem herzContShell_def (u : ℝ) : herzContShell E u = {x : E | u / 2 ≤ ‖x‖ ∧ ‖x‖ < u} := rfl

@[simp, grind =]
theorem mem_herzContShell_iff {x : E} {u : ℝ} :
    x ∈ herzContShell E u ↔ u / 2 ≤ ‖x‖ ∧ ‖x‖ < u := Iff.rfl

theorem herzShell_eq_herzContShell (k : ℤ) :
    herzShell E k = herzContShell E ((2 : ℝ) ^ k) := by
  ext x; simp only [mem_herzShell_iff, mem_herzContShell_iff, dist_zero_right]
  rw [zpow_sub₀ two_ne_zero, zpow_one]

@[measurability]
theorem measurableSet_herzContShell [MeasurableSpace E] [OpensMeasurableSpace E] (u : ℝ) :
    MeasurableSet (herzContShell E u) := by
  have heq : herzContShell E u = Metric.ball (0 : E) u \ Metric.ball (0 : E) (u / 2) := by
    ext x; simp [herzContShell_def, dist_zero_right, and_comm]
  exact heq ▸ measurableSet_ball.diff measurableSet_ball

end SeminormedAddCommGroup

section NormedAddCommGroup

variable [NormedAddCommGroup E]

/-- In a normed additive commutative group, the homogeneous dyadic shells cover `{0}ᶜ`. -/
theorem iUnion_herzShell_eq_compl_zero : ⋃ k : ℤ, herzShell E k = ({0} : Set E)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_herzShell_iff, dist_zero_right, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun ⟨k, hk, _⟩ hx ↦ ?_, fun hx0 ↦ ?_⟩
  · subst hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos (k - 1)
    rw [norm_zero] at hk; linarith
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let t : ℝ := Real.log ‖x‖ / Real.log 2
    have h2t : (2 : ℝ) ^ t = ‖x‖ := by
      rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
        Real.exp_log hpos]
    refine ⟨⌊t⌋ + 1, ?_, ?_⟩
    · calc (2 : ℝ) ^ (⌊t⌋ + 1 - 1)
        _ = (2 : ℝ) ^ ((⌊t⌋ : ℤ) : ℝ) := by rw [add_sub_cancel_right, Real.rpow_intCast]
        _ ≤ (2 : ℝ) ^ t := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le t)
        _ = ‖x‖ := h2t
    · calc ‖x‖ = (2 : ℝ) ^ t := h2t.symm
        _ < (2 : ℝ) ^ ((⌊t⌋ + 1 : ℤ) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by simp [Int.lt_floor_add_one])
        _ = (2 : ℝ) ^ (⌊t⌋ + 1) := Real.rpow_intCast 2 _

end NormedAddCommGroup

section HaarVolume

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact additive Haar measure of the dyadic ball `herzBall E k`. -/
theorem measure_herzBall_eq (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ (herzBall E k) =
      ENNReal.ofReal ((2 : ℝ) ^ (k * (finrank ℝ E : ℤ))) * μ (Metric.ball (0 : E) 1) := by
  rw [herzBall_def, μ.addHaar_ball_of_pos 0 (zpow_pos two_pos k), ← zpow_natCast, ← zpow_mul]

/-- Additive Haar measure upper bound for the dyadic shell `herzShell E k`. -/
theorem measure_herzShell_le (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ (herzShell E k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k * (finrank ℝ E : ℤ))) * μ (Metric.ball (0 : E) 1) :=
  (measure_mono (herzShell_subset_herzBall k)).trans_eq (measure_herzBall_eq μ k)

end HaarVolume

end DyadicShells

/-! ### 2. Extended Sequence and Herz Quasi-Seminorms and Membership (`def:herz-space`) -/

section HerzNorms

/-- The extended $\ell^q(\iota)$ quasi-norm on `ι → ℝ≥0∞` for an arbitrary index type `ι`
and `q : ℝ≥0∞`. -/
noncomputable def eFamLpNorm {ι : Type*} (q : ℝ≥0∞) (u : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if q = 0 then 0 else if q = ∞ then ⨆ i : ι, u i
  else (∑' i : ι, u i ^ q.toReal) ^ (1 / q.toReal)

/-- The extended $\ell^q(\mathbb{Z})$ quasi-norm on `ℤ → ℝ≥0∞` for `q : ℝ≥0∞`. -/
noncomputable def eSeqLpNorm (q : ℝ≥0∞) (u : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  if q = 0 then 0 else if q = ∞ then ⨆ k : ℤ, u k
  else (∑' k : ℤ, u k ^ q.toReal) ^ (1 / q.toReal)

theorem eFamLpNorm_def {ι : Type*} (q : ℝ≥0∞) (u : ι → ℝ≥0∞) :
    eFamLpNorm q u =
      if q = 0 then 0 else if q = ∞ then ⨆ i : ι, u i
      else (∑' i : ι, u i ^ q.toReal) ^ (1 / q.toReal) := rfl

theorem eSeqLpNorm_def (q : ℝ≥0∞) (u : ℤ → ℝ≥0∞) :
    eSeqLpNorm q u =
      if q = 0 then 0 else if q = ∞ then ⨆ k : ℤ, u k
      else (∑' k : ℤ, u k ^ q.toReal) ^ (1 / q.toReal) := rfl

@[simp, grind =] theorem eFamLpNorm_exponent_zero {ι : Type*} (u : ι → ℝ≥0∞) :
    eFamLpNorm 0 u = 0 := by simp [eFamLpNorm_def]
@[simp, grind =] theorem eFamLpNorm_exponent_top {ι : Type*} (u : ι → ℝ≥0∞) :
    eFamLpNorm ∞ u = ⨆ i : ι, u i := by simp [eFamLpNorm_def]
theorem eFamLpNorm_eq_tsum {ι : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (u : ι → ℝ≥0∞) :
    eFamLpNorm q u = (∑' i : ι, u i ^ q.toReal) ^ (1 / q.toReal) := by
  simp [eFamLpNorm_def, hq0, hq]
@[simp, grind =] theorem eSeqLpNorm_exponent_zero (u : ℤ → ℝ≥0∞) : eSeqLpNorm 0 u = 0 := by
  simp [eSeqLpNorm_def]
@[simp, grind =] theorem eSeqLpNorm_exponent_top (u : ℤ → ℝ≥0∞) :
    eSeqLpNorm ∞ u = ⨆ k : ℤ, u k := by simp [eSeqLpNorm_def]
theorem eSeqLpNorm_eq_tsum {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (u : ℤ → ℝ≥0∞) :
    eSeqLpNorm q u = (∑' k : ℤ, u k ^ q.toReal) ^ (1 / q.toReal) := by
  simp [eSeqLpNorm_def, hq0, hq]

/-- Bridge identifying `eFamLpNorm q u` with `eLpNorm u q Measure.count`. -/
theorem eFamLpNorm_eq_eLpNorm_count {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] (q : ℝ≥0∞) (u : ι → ℝ≥0∞) :
    eFamLpNorm q u = eLpNorm u q Measure.count := by
  by_cases hq0 : q = 0
  · subst hq0; rw [eFamLpNorm_exponent_zero, eLpNorm_exponent_zero .of_discrete]
  by_cases hq_top : q = ∞; · simp [eFamLpNorm_def, hq_top, eLpNorm_count_top]
  simp [eFamLpNorm_def, hq0, hq_top, eLpNorm_count_eq_tsum hq0 hq_top]

/-- Bridge identifying `eSeqLpNorm q u` with `eLpNorm u q Measure.count`. -/
theorem eSeqLpNorm_eq_eLpNorm_count (q : ℝ≥0∞) (u : ℤ → ℝ≥0∞) :
    eSeqLpNorm q u = eLpNorm u q Measure.count := eFamLpNorm_eq_eLpNorm_count q u

theorem eFamLpNorm_mono {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ℝ≥0∞} {u v : ι → ℝ≥0∞} (h : ∀ i, u i ≤ v i) :
    eFamLpNorm q u ≤ eFamLpNorm q v := by
  simp_rw [eFamLpNorm_eq_eLpNorm_count]; exact eLpNorm_mono_eNorm .of_discrete h

theorem le_eFamLpNorm {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ℝ≥0∞} (hq : 0 < q) (u : ι → ℝ≥0∞) (i : ι) :
    u i ≤ eFamLpNorm q u := by
  simpa [eFamLpNorm_eq_eLpNorm_count] using eNorm_le_eLpNorm_count u i hq.ne'

theorem eFamLpNorm_const_mul {ι : Type*} (q c : ℝ≥0∞) (u : ι → ℝ≥0∞) :
    eFamLpNorm q (fun i ↦ c * u i) = (if q = 0 then 0 else c) * eFamLpNorm q u := by
  by_cases hq0 : q = 0; · simp [eFamLpNorm_def, hq0]
  by_cases hq_top : q = ∞; · simp [eFamLpNorm_def, hq_top, ENNReal.mul_iSup]
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  simp only [eFamLpNorm_def, hq0, hq_top, ↓reduceIte]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

theorem eFamLpNorm_add_le {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : ι → ℝ≥0∞) :
    eFamLpNorm q (fun i ↦ u i + v i) ≤ eFamLpNorm q u + eFamLpNorm q v := by
  simp_rw [eFamLpNorm_eq_eLpNorm_count]; exact eLpNorm_add_le hq

theorem eFamLpNorm_add_le' {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (q : ℝ≥0∞) (u v : ι → ℝ≥0∞) :
    eFamLpNorm q (fun i ↦ u i + v i) ≤
      ENNReal.LpAddConst q * (eFamLpNorm q u + eFamLpNorm q v) := by
  simp_rw [eFamLpNorm_eq_eLpNorm_count]; exact eLpNorm_add_le' q

theorem eFamLpNorm_le_of_le {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (u : ι → ℝ≥0∞) :
    eFamLpNorm q₂ u ≤ eFamLpNorm q₁ u := by
  have hq₁0 : q₁ ≠ 0 := hq₁.ne'
  have hq₂0 : q₂ ≠ 0 := (hq₁.trans_le hq).ne'
  rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
  · obtain rfl : q₂ = ∞ := top_unique hq; rfl
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · simp only [eFamLpNorm_exponent_top]; exact iSup_le (le_eFamLpNorm hq₁ u)
  · simp only [eFamLpNorm_eq_tsum hq₁0 hq₁_top, eFamLpNorm_eq_tsum hq₂0 hq₂_top]
    exact ENNReal.Lq_le_Lp_tsum u (ENNReal.toReal_pos hq₁0 hq₁_top) (ENNReal.toReal_mono hq₂_top hq)

theorem eFamLpNorm_comp_injective_le {ι κ : Type*} {f : ι → κ} (hf : Function.Injective f)
    (q : ℝ≥0∞) (u : κ → ℝ≥0∞) : eFamLpNorm q (u ∘ f) ≤ eFamLpNorm q u := by
  by_cases hq0 : q = 0; · subst hq0; simp
  by_cases hq_top : q = ∞
  · subst hq_top; simp only [eFamLpNorm_exponent_top]; exact iSup_le fun i ↦ le_iSup u (f i)
  simp only [eFamLpNorm_eq_tsum hq0 hq_top]
  exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective hf fun k ↦ u k ^ q.toReal)
    (by positivity)

theorem eFamLpNorm_comp_equiv {ι κ : Type*} (e : ι ≃ κ) (q : ℝ≥0∞) (u : κ → ℝ≥0∞) :
    eFamLpNorm q (u ∘ e) = eFamLpNorm q u :=
  le_antisymm (eFamLpNorm_comp_injective_le e.injective q u) <| by
    simpa [Function.comp_def] using eFamLpNorm_comp_injective_le e.symm.injective q (u ∘ e)

theorem eFamLpNorm_support_subset_le {ι κ : Type*} {f : ι → κ} (hf : Function.Injective f)
    {q : ℝ≥0∞} {u : κ → ℝ≥0∞} {v : ι → ℝ≥0∞}
    (hsupp : ∀ k, k ∉ Set.range f → u k = 0) (hle : ∀ i, u (f i) ≤ v i) :
    eFamLpNorm q u ≤ eFamLpNorm q v := by
  by_cases hq0 : q = 0; · simp [eFamLpNorm_def, hq0]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [eFamLpNorm_exponent_top]
    refine iSup_le fun k ↦ ?_
    by_cases hk : k ∈ Set.range f
    · rcases hk with ⟨i, rfl⟩; exact (hle i).trans (le_iSup v i)
    · simp [hsupp k hk]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    simp only [eFamLpNorm_eq_tsum hq0 hq_top]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range f)]
    · let emb : ι ≃ Set.range f := Equiv.ofInjective f hf
      rw [← emb.tsum_eq]
      exact tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (hle i) hqr.le
    · intro k hk; by_contra hnot
      exact hk (by simp [hsupp k hnot, ENNReal.zero_rpow_of_pos hqr])

variable {E F F' : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]

section TopologicalCodomain

variable [TopologicalSpace F] [ENorm F] [TopologicalSpace F'] [ENorm F']

/-- The extended homogeneous Herz quasi-seminorm `‖f‖_{K̇_p^{α, q}(μ)}` over dyadic shells
`(herzShell E k)_{k : ℤ}` for `α : ℝ` and `p, q : ℝ≥0∞`. -/
noncomputable def eHomHerzNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  if q = 0 then 0
  else if q = ∞ then
    ⨆ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k))
  else
    (∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (herzShell E k))) ^ q.toReal) ^ (1 / q.toReal)

/-- The extended inhomogeneous Herz quasi-seminorm `‖f‖_{K_p^{α, q}(μ)}`: the `L^p` seminorm on
`herzBall E 0` plus the weighted `ℓ^q` norm over `(herzShell E (k + 1))_{k : ℕ}`. -/
noncomputable def eInhomHerzNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  eLpNorm f p (μ.restrict (herzBall E 0)) +
    if q = 0 then 0
    else if q = ∞ then
      ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
    else
      (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))) ^ q.toReal) ^ (1 / q.toReal)

/-- The shell-sequence inhomogeneous Herz quasi-seminorm over `(inhomHerzShell E k)_{k : ℕ}`. -/
noncomputable def eInhomHerzShellNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  if q = 0 then 0
  else if q = ∞ then
    ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (inhomHerzShell E k))
  else
    (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (inhomHerzShell E k))) ^ q.toReal) ^ (1 / q.toReal)

theorem eHomHerzNorm_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eHomHerzNorm μ α p q f =
      if q = 0 then 0 else if q = ∞ then
        ⨆ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k))
      else (∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E k))) ^ q.toReal) ^ (1 / q.toReal) := rfl
theorem eInhomHerzNorm_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzNorm μ α p q f =
      eLpNorm f p (μ.restrict (herzBall E 0)) +
        if q = 0 then 0 else if q = ∞ then
          ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
        else (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))) ^ q.toReal) ^
              (1 / q.toReal) := rfl
theorem eInhomHerzShellNorm_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzShellNorm μ α p q f =
      if q = 0 then 0 else if q = ∞ then
        ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (inhomHerzShell E k))
      else (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (inhomHerzShell E k))) ^ q.toReal) ^ (1 / q.toReal) := rfl
theorem eHomHerzNorm_eq_eFamLpNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eHomHerzNorm μ α p q f =
      eFamLpNorm q fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E k)) := rfl
theorem eInhomHerzNorm_eq_add_eFamLpNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzNorm μ α p q f =
      eLpNorm f p (μ.restrict (herzBall E 0)) +
        eFamLpNorm q fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1))) := rfl
theorem eInhomHerzShellNorm_eq_eFamLpNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzShellNorm μ α p q f =
      eFamLpNorm q fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (inhomHerzShell E k)) := rfl

@[simp, grind =] theorem eHomHerzNorm_exponent_zero (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzNorm μ α p 0 f = 0 := by simp [eHomHerzNorm_def]
@[simp, grind =] theorem eHomHerzNorm_exponent_top (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzNorm μ α p ∞ f =
      ⨆ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E k)) := by simp [eHomHerzNorm_def]
theorem eHomHerzNorm_eq_tsum {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzNorm μ α p q f =
      (∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E k))) ^ q.toReal) ^ (1 / q.toReal) := by
  simp [eHomHerzNorm_def, hq0, hq]
@[simp, grind =] theorem eInhomHerzShellNorm_exponent_zero (μ : Measure E) (α : ℝ) (p : ℝ≥0∞)
    (f : E → F) : eInhomHerzShellNorm μ α p 0 f = 0 := by simp [eInhomHerzShellNorm_def]
@[simp, grind =] theorem eInhomHerzShellNorm_exponent_top (μ : Measure E) (α : ℝ) (p : ℝ≥0∞)
    (f : E → F) : eInhomHerzShellNorm μ α p ∞ f =
      ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (inhomHerzShell E k)) := by simp [eInhomHerzShellNorm_def]
theorem eInhomHerzShellNorm_eq_tsum {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzShellNorm μ α p q f =
      (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (inhomHerzShell E k))) ^ q.toReal) ^ (1 / q.toReal) := by
  simp [eInhomHerzShellNorm_def, hq0, hq]
theorem eHomHerzNorm_congr_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ] f₂) : eHomHerzNorm μ α p q f₁ = eHomHerzNorm μ α p q f₂ := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm, eLpNorm_congr_ae (ae_restrict_of_ae h)]
theorem eInhomHerzNorm_congr_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ] f₂) : eInhomHerzNorm μ α p q f₁ = eInhomHerzNorm μ α p q f₂ := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm, eLpNorm_congr_ae (ae_restrict_of_ae h)]
theorem eInhomHerzShellNorm_congr_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ] f₂) : eInhomHerzShellNorm μ α p q f₁ = eInhomHerzShellNorm μ α p q f₂ := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm, eLpNorm_congr_ae (ae_restrict_of_ae h)]
theorem eHomHerzNorm_mono_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → F} {g : E → F'}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eHomHerzNorm μ α p q f ≤ eHomHerzNorm μ α p q g :=
  eFamLpNorm_mono fun _ ↦ mul_le_mul_right
    (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)) _
theorem eInhomHerzNorm_mono_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → F} {g : E → F'}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eInhomHerzNorm μ α p q f ≤ eInhomHerzNorm μ α p q g :=
  add_le_add (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h))
    (eFamLpNorm_mono fun _ ↦ mul_le_mul_right
      (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)) _)
theorem eInhomHerzShellNorm_mono_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → F} {g : E → F'}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eInhomHerzShellNorm μ α p q f ≤ eInhomHerzShellNorm μ α p q g :=
  eFamLpNorm_mono fun _ ↦ mul_le_mul_right
    (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)) _

end TopologicalCodomain

section AddMonoidCodomain

variable [TopologicalSpace F] [ESeminormedAddMonoid F]

@[simp, grind =] theorem eHomHerzNorm_zero (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) :
    eHomHerzNorm μ α p q (0 : E → F) = 0 := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm, eLpNorm_zero, mul_zero, eFamLpNorm_eq_eLpNorm_count]
  exact eLpNorm_zero
@[simp, grind =] theorem eInhomHerzNorm_zero (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) :
    eInhomHerzNorm μ α p q (0 : E → F) = 0 := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm, eLpNorm_zero, mul_zero, eFamLpNorm_eq_eLpNorm_count]
  simp
@[simp, grind =] theorem eInhomHerzShellNorm_zero (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) :
    eInhomHerzShellNorm μ α p q (0 : E → F) = 0 := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm, eLpNorm_zero, mul_zero, eFamLpNorm_eq_eLpNorm_count]
  exact eLpNorm_zero

/-- Domain-indicator bridge for `eHomHerzNorm`: `‖f · 1_Ω‖_{K̇_p^{α, q}(μ)} =
‖f‖_{K̇_p^{α, q}(μ.restrict Ω)}` for measurable `Ω`. -/
theorem eHomHerzNorm_indicator_eq_restrict [OpensMeasurableSpace E] (μ : Measure E) (α : ℝ)
    (p q : ℝ≥0∞) {Ω : Set E} (hΩ : MeasurableSet Ω) (f : E → F) :
    eHomHerzNorm μ α p q (Ω.indicator f) = eHomHerzNorm (μ.restrict Ω) α p q f := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm]; congr 1; ext k; congr 1
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet,
    Measure.restrict_comm (measurableSet_herzShell k)]

/-- Domain-indicator bridge for `eInhomHerzNorm`: `‖f · 1_Ω‖_{K_p^{α, q}(μ)} =
‖f‖_{K_p^{α, q}(μ.restrict Ω)}` for measurable `Ω`. -/
theorem eInhomHerzNorm_indicator_eq_restrict [OpensMeasurableSpace E] (μ : Measure E) (α : ℝ)
    (p q : ℝ≥0∞) {Ω : Set E} (hΩ : MeasurableSet Ω) (f : E → F) :
    eInhomHerzNorm μ α p q (Ω.indicator f) = eInhomHerzNorm (μ.restrict Ω) α p q f := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm]; congr 1
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet,
      Measure.restrict_comm (measurableSet_herzBall 0)]
  · congr 1; ext k; congr 1
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet,
      Measure.restrict_comm (measurableSet_herzShell ((k : ℤ) + 1))]

/-- Domain-indicator bridge for `eInhomHerzShellNorm`: `‖f · 1_Ω‖_{K_p^{α, q}(μ)} =
‖f‖_{K_p^{α, q}(μ.restrict Ω)}` for measurable `Ω`. -/
theorem eInhomHerzShellNorm_indicator_eq_restrict [OpensMeasurableSpace E] (μ : Measure E) (α : ℝ)
    (p q : ℝ≥0∞) {Ω : Set E} (hΩ : MeasurableSet Ω) (f : E → F) :
    eInhomHerzShellNorm μ α p q (Ω.indicator f) = eInhomHerzShellNorm (μ.restrict Ω) α p q f := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm]; congr 1; ext k; congr 1
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet,
    Measure.restrict_comm (measurableSet_inhomHerzShell k)]

section TriangleInequality

variable [ContinuousAdd F]

/-- Minkowski triangle inequality for `eHomHerzNorm` (`1 ≤ p`, `1 ≤ q`). -/
theorem eHomHerzNorm_add_le {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f g : E → F) :
    eHomHerzNorm μ α p q (f + g) ≤ eHomHerzNorm μ α p q f + eHomHerzNorm μ α p q g := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm]
  refine (eFamLpNorm_mono fun k ↦ ?_).trans (eFamLpNorm_add_le hq _ _)
  rw [← mul_add]; exact mul_le_mul_right (eLpNorm_add_le hp) _

/-- Quasi-triangle inequality for `eHomHerzNorm` (`0 ≤ p, q ≤ ∞`). -/
theorem eHomHerzNorm_add_le' (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f g : E → F) :
    eHomHerzNorm μ α p q (f + g) ≤
      ENNReal.LpAddConst q * ENNReal.LpAddConst p *
        (eHomHerzNorm μ α p q f + eHomHerzNorm μ α p q g) := by
  by_cases hq0 : q = 0; · simp [hq0]
  let uf : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k))
  let ug : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm g p (μ.restrict (herzShell E k))
  simp_rw [eHomHerzNorm_eq_eFamLpNorm]
  calc eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (f + g) p (μ.restrict (herzShell E k)))
    _ ≤ eFamLpNorm q (fun k : ℤ ↦ ENNReal.LpAddConst p * (uf k + ug k)) := by
        refine eFamLpNorm_mono fun k ↦ ?_
        calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              eLpNorm (f + g) p (μ.restrict (herzShell E k))
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                (ENNReal.LpAddConst p * (eLpNorm f p (μ.restrict (herzShell E k)) +
                  eLpNorm g p (μ.restrict (herzShell E k)))) :=
              mul_le_mul_right (eLpNorm_add_le' p) _
          _ = ENNReal.LpAddConst p * (uf k + ug k) := by dsimp only [uf, ug]; ring
    _ = ENNReal.LpAddConst p * eFamLpNorm q (fun k : ℤ ↦ uf k + ug k) := by
        rw [eFamLpNorm_const_mul, ite_eq_right hq0]
    _ ≤ ENNReal.LpAddConst p * (ENNReal.LpAddConst q * (eFamLpNorm q uf + eFamLpNorm q ug)) :=
        mul_le_mul_right (eFamLpNorm_add_le' q uf ug) _
    _ = _ := by ring

/-- Minkowski triangle inequality for `eInhomHerzNorm` (`1 ≤ p`, `1 ≤ q`). -/
theorem eInhomHerzNorm_add_le {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f g : E → F) :
    eInhomHerzNorm μ α p q (f + g) ≤ eInhomHerzNorm μ α p q f + eInhomHerzNorm μ α p q g := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  calc eLpNorm (f + g) p (μ.restrict (herzBall E 0)) + _
    _ ≤ (eLpNorm f p (μ.restrict (herzBall E 0)) + eLpNorm g p (μ.restrict (herzBall E 0))) + _ :=
        add_le_add (eLpNorm_add_le hp)
          ((eFamLpNorm_mono fun k ↦ by rw [← mul_add]; exact mul_le_mul_right (eLpNorm_add_le hp) _)
            |>.trans (eFamLpNorm_add_le hq _ _))
    _ = _ := add_add_add_comm _ _ _ _

/-- Quasi-triangle inequality for `eInhomHerzNorm` (`0 ≤ p, q ≤ ∞`). -/
theorem eInhomHerzNorm_add_le' (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f g : E → F) :
    eInhomHerzNorm μ α p q (f + g) ≤
      ENNReal.LpAddConst q * ENNReal.LpAddConst p *
        (eInhomHerzNorm μ α p q f + eInhomHerzNorm μ α p q g) := by
  have hCq_ge : 1 ≤ ENNReal.LpAddConst q := by
    rcases le_or_gt 1 q with hq1 | hq1
    · rw [ENNReal.LpAddConst_of_one_le hq1]
    · by_cases hq0 : q = 0
      · rw [hq0, ENNReal.LpAddConst_zero]
      · simp only [ENNReal.LpAddConst, Set.mem_Ioo, pos_iff_ne_zero.mpr hq0, hq1, and_self,
          ↓reduceIte]
        have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 (hq1.trans ENNReal.one_lt_top).ne
        have hqr1 : q.toReal < 1 := by
          simpa using (ENNReal.toReal_lt_toReal (hq1.trans ENNReal.one_lt_top).ne
            ENNReal.one_ne_top).mpr hq1
        have hexp : 0 < 1 / q.toReal - 1 := by rw [one_div]; linarith [(one_lt_inv₀ hqr).mpr hqr1]
        exact ENNReal.one_le_rpow one_le_two hexp
  let uf : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
  let ug : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm g p (μ.restrict (herzShell E ((k : ℤ) + 1)))
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  have h1 : eLpNorm (f + g) p (μ.restrict (herzBall E 0)) ≤
      ENNReal.LpAddConst q * ENNReal.LpAddConst p *
        (eLpNorm f p (μ.restrict (herzBall E 0)) + eLpNorm g p (μ.restrict (herzBall E 0))) := by
    calc eLpNorm (f + g) p (μ.restrict (herzBall E 0))
      _ ≤ 1 * (ENNReal.LpAddConst p * (eLpNorm f p (μ.restrict (herzBall E 0)) +
            eLpNorm g p (μ.restrict (herzBall E 0)))) := by rw [one_mul]; exact eLpNorm_add_le' p
      _ ≤ ENNReal.LpAddConst q * (ENNReal.LpAddConst p * _) := mul_le_mul_left hCq_ge _
      _ = _ := (mul_assoc _ _ _).symm
  have h2 : eFamLpNorm q (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (f + g) p (μ.restrict (herzShell E ((k : ℤ) + 1)))) ≤
      ENNReal.LpAddConst q * ENNReal.LpAddConst p * (eFamLpNorm q uf + eFamLpNorm q ug) := by
    by_cases hq0 : q = 0; · subst hq0; simp
    calc eFamLpNorm q (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm (f + g) p (μ.restrict (herzShell E ((k : ℤ) + 1))))
      _ ≤ eFamLpNorm q (fun k : ℕ ↦ ENNReal.LpAddConst p * (uf k + ug k)) := by
          refine eFamLpNorm_mono fun k ↦ ?_
          calc ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                eLpNorm (f + g) p (μ.restrict (herzShell E ((k : ℤ) + 1)))
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                  (ENNReal.LpAddConst p * (eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1))) +
                    eLpNorm g p (μ.restrict (herzShell E ((k : ℤ) + 1))))) :=
                mul_le_mul_right (eLpNorm_add_le' p) _
            _ = ENNReal.LpAddConst p * (uf k + ug k) := by dsimp only [uf, ug]; ring
      _ = ENNReal.LpAddConst p * eFamLpNorm q (fun k : ℕ ↦ uf k + ug k) := by
          rw [eFamLpNorm_const_mul, ite_eq_right hq0]
      _ ≤ ENNReal.LpAddConst p * (ENNReal.LpAddConst q * (eFamLpNorm q uf + eFamLpNorm q ug)) :=
          mul_le_mul_right (eFamLpNorm_add_le' q uf ug) _
      _ = _ := by ring
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Minkowski triangle inequality for `eInhomHerzShellNorm` (`1 ≤ p`, `1 ≤ q`). -/
theorem eInhomHerzShellNorm_add_le {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f g : E → F) :
    eInhomHerzShellNorm μ α p q (f + g) ≤
      eInhomHerzShellNorm μ α p q f + eInhomHerzShellNorm μ α p q g := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm]
  refine (eFamLpNorm_mono fun k ↦ ?_).trans (eFamLpNorm_add_le hq _ _)
  rw [← mul_add]; exact mul_le_mul_right (eLpNorm_add_le hp) _

end TriangleInequality

end AddMonoidCodomain

section NormedGroupCodomain

variable {G : Type*} [NormedAddCommGroup G]

@[simp, grind =] theorem eHomHerzNorm_neg (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    eHomHerzNorm μ α p q (-f) = eHomHerzNorm μ α p q f := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm, eLpNorm_neg]
@[simp, grind =] theorem eInhomHerzNorm_neg (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    eInhomHerzNorm μ α p q (-f) = eInhomHerzNorm μ α p q f := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm, eLpNorm_neg]
@[simp, grind =] theorem eInhomHerzShellNorm_neg (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    eInhomHerzShellNorm μ α p q (-f) = eInhomHerzShellNorm μ α p q f := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm, eLpNorm_neg]
@[simp, grind =] theorem eHomHerzNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eHomHerzNorm μ α p q (c • f) = ‖c‖ₑ * eHomHerzNorm μ α p q f := by
  by_cases hq0 : q = 0; · simp [hq0]
  simp_rw [eHomHerzNorm_eq_eFamLpNorm, eLpNorm_const_smul, mul_left_comm _ ‖c‖ₑ]
  rw [eFamLpNorm_const_mul, ite_eq_right hq0]
@[simp, grind =] theorem eInhomHerzNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] {q : ℝ≥0∞} (hq : q ≠ 0) (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (c : 𝕜)
    (f : E → G) : eInhomHerzNorm μ α p q (c • f) = ‖c‖ₑ * eInhomHerzNorm μ α p q f := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm, eLpNorm_const_smul, mul_left_comm _ ‖c‖ₑ]
  rw [eFamLpNorm_const_mul, ite_eq_right hq, mul_add]
@[simp, grind =] theorem eInhomHerzShellNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 G] [NormSMulClass 𝕜 G] (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eInhomHerzShellNorm μ α p q (c • f) = ‖c‖ₑ * eInhomHerzShellNorm μ α p q f := by
  by_cases hq0 : q = 0; · simp [hq0]
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm, eLpNorm_const_smul, mul_left_comm _ ‖c‖ₑ]
  rw [eFamLpNorm_const_mul, ite_eq_right hq0]
theorem eHomHerzNorm_const_smul_le {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eHomHerzNorm μ α p q (c • f) ≤ ‖c‖ₑ * eHomHerzNorm μ α p q f := by
  by_cases hq0 : q = 0; · simp [hq0]
  simp_rw [eHomHerzNorm_eq_eFamLpNorm]
  refine (eFamLpNorm_mono fun _ ↦ (mul_le_mul_right eLpNorm_const_smul_le _).trans_eq
    (mul_left_comm _ _ _)).trans_eq ?_
  rw [eFamLpNorm_const_mul, ite_eq_right hq0]
theorem eInhomHerzNorm_const_smul_le {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eInhomHerzNorm μ α p q (c • f) ≤ ‖c‖ₑ * eInhomHerzNorm μ α p q f := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm]; rw [mul_add]
  refine add_le_add eLpNorm_const_smul_le ?_
  by_cases hq0 : q = 0; · simp [eFamLpNorm_def, hq0]
  refine (eFamLpNorm_mono fun _ ↦ (mul_le_mul_right eLpNorm_const_smul_le _).trans_eq
    (mul_left_comm _ _ _)).trans_eq ?_
  rw [eFamLpNorm_const_mul, ite_eq_right hq0]

/-- Membership in the homogeneous Herz space `K̇_p^{α, q}(E, G; μ)`: `f` is `μ`-almost everywhere
strongly measurable and `eHomHerzNorm μ α p q f < ∞`. -/
def MemHomHerz (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) : Prop :=
  AEStronglyMeasurable f μ ∧ eHomHerzNorm μ α p q f < ∞
/-- Membership in the inhomogeneous Herz space `K_p^{α, q}(E, G; μ)`: `f` is `μ`-almost everywhere
strongly measurable and `eInhomHerzNorm μ α p q f < ∞`. -/
def MemInhomHerz (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) : Prop :=
  AEStronglyMeasurable f μ ∧ eInhomHerzNorm μ α p q f < ∞
theorem memHomHerz_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    MemHomHerz μ α p q f = (AEStronglyMeasurable f μ ∧ eHomHerzNorm μ α p q f < ∞) := rfl
theorem memInhomHerz_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    MemInhomHerz μ α p q f = (AEStronglyMeasurable f μ ∧ eInhomHerzNorm μ α p q f < ∞) := rfl
@[simp, grind =] theorem memHomHerz_iff {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G} :
    MemHomHerz μ α p q f ↔ AEStronglyMeasurable f μ ∧ eHomHerzNorm μ α p q f < ∞ := Iff.rfl
@[simp, grind =] theorem memInhomHerz_iff {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G} :
    MemInhomHerz μ α p q f ↔ AEStronglyMeasurable f μ ∧ eInhomHerzNorm μ α p q f < ∞ := Iff.rfl

theorem MemHomHerz.aestronglyMeasurable {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemHomHerz μ α p q f) : AEStronglyMeasurable f μ := hf.1
theorem MemHomHerz.eHomHerzNorm_lt_top {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemHomHerz μ α p q f) : eHomHerzNorm μ α p q f < ∞ := hf.2
theorem MemHomHerz.congr_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → G}
    (hf₁ : MemHomHerz μ α p q f₁) (h : f₁ =ᵐ[μ] f₂) : MemHomHerz μ α p q f₂ :=
  ⟨hf₁.1.congr h, eHomHerzNorm_congr_ae h ▸ hf₁.2⟩
theorem MemHomHerz.zero (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) :
    MemHomHerz μ α p q (0 : E → G) := ⟨aestronglyMeasurable_zero, by simp⟩
theorem MemHomHerz.neg {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemHomHerz μ α p q f) : MemHomHerz μ α p q (-f) := ⟨hf.1.neg, by simpa using hf.2⟩
theorem MemHomHerz.const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G} (hf : MemHomHerz μ α p q f) (c : 𝕜) :
    MemHomHerz μ α p q (c • f) :=
  ⟨hf.1.const_smul c, (eHomHerzNorm_const_smul_le μ α p q c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩
theorem MemHomHerz.add {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f₁ f₂ : E → G} (hf₁ : MemHomHerz μ α p q f₁) (hf₂ : MemHomHerz μ α p q f₂) :
    MemHomHerz μ α p q (f₁ + f₂) :=
  ⟨hf₁.1.add hf₂.1,
    (eHomHerzNorm_add_le hp hq f₁ f₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁.2, hf₂.2⟩)⟩
theorem MemHomHerz.sub {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f₁ f₂ : E → G} (hf₁ : MemHomHerz μ α p q f₁) (hf₂ : MemHomHerz μ α p q f₂) :
    MemHomHerz μ α p q (f₁ - f₂) := by simpa [sub_eq_add_neg] using hf₁.add hp hq hf₂.neg

theorem MemInhomHerz.aestronglyMeasurable {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemInhomHerz μ α p q f) : AEStronglyMeasurable f μ := hf.1
theorem MemInhomHerz.eInhomHerzNorm_lt_top {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemInhomHerz μ α p q f) : eInhomHerzNorm μ α p q f < ∞ := hf.2
theorem MemInhomHerz.congr_ae {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → G}
    (hf₁ : MemInhomHerz μ α p q f₁) (h : f₁ =ᵐ[μ] f₂) : MemInhomHerz μ α p q f₂ :=
  ⟨hf₁.1.congr h, eInhomHerzNorm_congr_ae h ▸ hf₁.2⟩
theorem MemInhomHerz.zero (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) :
    MemInhomHerz μ α p q (0 : E → G) := ⟨aestronglyMeasurable_zero, by simp⟩
theorem MemInhomHerz.neg {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemInhomHerz μ α p q f) : MemInhomHerz μ α p q (-f) := ⟨hf.1.neg, by simpa using hf.2⟩
theorem MemInhomHerz.const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} {f : E → G} (hf : MemInhomHerz μ α p q f) (c : 𝕜) :
    MemInhomHerz μ α p q (c • f) :=
  ⟨hf.1.const_smul c, (eInhomHerzNorm_const_smul_le μ α p q c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩
theorem MemInhomHerz.add {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f₁ f₂ : E → G} (hf₁ : MemInhomHerz μ α p q f₁) (hf₂ : MemInhomHerz μ α p q f₂) :
    MemInhomHerz μ α p q (f₁ + f₂) :=
  ⟨hf₁.1.add hf₂.1,
    (eInhomHerzNorm_add_le hp hq f₁ f₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁.2, hf₂.2⟩)⟩
theorem MemInhomHerz.sub {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f₁ f₂ : E → G} (hf₁ : MemInhomHerz μ α p q f₁) (hf₂ : MemInhomHerz μ α p q f₂) :
    MemInhomHerz μ α p q (f₁ - f₂) := by simpa [sub_eq_add_neg] using hf₁.add hp hq hf₂.neg

/-- The homogeneous Herz space `K̇_p^{α, q}(E, G; μ)` as a `𝕜`-submodule of `E → G` (`1 ≤ p, q`). -/
def homHerzSubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure E) (α : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) : Submodule 𝕜 (E → G) where
  carrier := {f | MemHomHerz μ α p q f}
  zero_mem' := MemHomHerz.zero μ α p q
  add_mem' hf₁ hf₂ := hf₁.add hp hq hf₂
  smul_mem' c _ hf := hf.const_smul c

/-- The inhomogeneous Herz space `K_p^{α, q}(E, G; μ)` as a `𝕜`-submodule of `E → G`
(`1 ≤ p, q`). -/
def inhomHerzSubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure E) (α : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) : Submodule 𝕜 (E → G) where
  carrier := {f | MemInhomHerz μ α p q f}
  zero_mem' := MemInhomHerz.zero μ α p q
  add_mem' hf₁ hf₂ := hf₁.add hp hq hf₂
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =] theorem mem_homHerzSubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure E) (α : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : E → G} : f ∈ homHerzSubmodule 𝕜 μ α hp hq ↔ MemHomHerz μ α p q f := Iff.rfl
@[simp, grind =] theorem mem_inhomHerzSubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure E) (α : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : E → G} : f ∈ inhomHerzSubmodule 𝕜 μ α hp hq ↔ MemInhomHerz μ α p q f := Iff.rfl

end NormedGroupCodomain

end HerzNorms

/-! ### 3. Coincidences, Completeness, and Parameter Embeddings
(`prop:herz-coincidences`, `prop:herz-embeddings`) -/

section CoincidencesAndEmbeddings

private lemma eFamLpNorm_nat_split (q : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    eFamLpNorm q u ≤ ENNReal.LpAddConst q * (u 0 + eFamLpNorm q fun k ↦ u (k + 1)) := by
  by_cases hq0 : q = 0; · subst hq0; simp
  by_cases hq_top : q = ∞
  · subst hq_top; simp only [eFamLpNorm_exponent_top, ENNReal.LpAddConst_of_one_le le_top, one_mul]
    exact iSup_le fun k ↦ by
      cases k with
      | zero => exact le_self_add
      | succ m => exact (le_iSup (fun n ↦ u (n + 1)) m).trans le_add_self
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  simp only [eFamLpNorm_eq_tsum hq0 hq_top]
  rw [tsum_eq_zero_add' (CompleteLattice.summable (f := fun i : ℕ ↦ u (i + 1) ^ q.toReal)), one_div]
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow'' _ _).trans ?_
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hqr.ne', ENNReal.rpow_one, ← one_div]

private lemma add_tail_le_two_mul_eFamLpNorm {q : ℝ≥0∞} (hq : 0 < q) (u : ℕ → ℝ≥0∞) :
    u 0 + eFamLpNorm q (fun k ↦ u (k + 1)) ≤ 2 * eFamLpNorm q u := by
  rw [two_mul]
  exact add_le_add (le_eFamLpNorm hq u 0) (eFamLpNorm_comp_injective_le Nat.succ_injective q u)

private lemma eLpNorm_restrict_iUnion_disjoint {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {S : ι → Set α} (hS : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (Function.onFun Disjoint S)) {p : ℝ≥0∞} (hp : 0 < p)
    (μ : Measure α) (f : α → ε) :
    eFamLpNorm p (fun i ↦ eLpNorm f p (μ.restrict (S i))) =
      eLpNorm f p (μ.restrict (⋃ i, S i)) := by
  have hp0 : p ≠ 0 := hp.ne'
  by_cases hf : AEStronglyMeasurable f (μ.restrict (⋃ i, S i))
  · have hfi : ∀ i, AEStronglyMeasurable f (μ.restrict (S i)) :=
      aestronglyMeasurable_iUnion_iff.mp hf
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp only [eFamLpNorm_exponent_top, eLpNorm_exponent_top hf]
      simp_rw [eLpNorm_exponent_top (hfi _)]
      refine le_antisymm (iSup_le fun i ↦ eLpNormEssSup_mono_measure f
        (Measure.restrict_mono (subset_iUnion S i) le_rfl).absolutelyContinuous) ?_
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      rw [ae_restrict_iUnion_iff]
      exact fun i ↦ (eNorm_ae_le_eLpNormEssSup f _).mono fun _ hx ↦
        hx.trans (le_iSup (fun j ↦ eLpNormEssSup f (μ.restrict (S j))) i)
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      simp only [eFamLpNorm_eq_tsum hp0 hp_top,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf]
      simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hfi _),
        ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
      rw [lintegral_iUnion hS hdisj]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ AEStronglyMeasurable f (μ.restrict (S i)) := by
      contrapose! hf; exact aestronglyMeasurable_iUnion_iff.mpr hf
    rw [eLpNorm_of_not_aestronglyMeasurable hf]; refine top_unique ?_
    calc ∞ = eLpNorm f p (μ.restrict (S i₀)) := (eLpNorm_of_not_aestronglyMeasurable hi₀).symm
      _ ≤ eFamLpNorm p (fun i ↦ eLpNorm f p (μ.restrict (S i))) :=
          le_eFamLpNorm hp (fun i ↦ eLpNorm f p (μ.restrict (S i))) i₀

/-- Subadditivity of `eLpNorm` under addition of two measures for all `0 < p ≤ ∞`. -/
theorem eLpNorm_add_measure_le_mul {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} (hp : 0 < p)
    (μ ν : Measure α) (f : α → ε) :
    eLpNorm f p (μ + ν) ≤ ENNReal.LpAddConst p * (eLpNorm f p μ + eLpNorm f p ν) := by
  rcases le_or_gt 1 p with hp1 | hp1
  · simpa [ENNReal.LpAddConst_of_one_le hp1] using eLpNorm_add_measure_le f hp1
  · have hp0 : p ≠ 0 := hp.ne'
    have hp_top : p ≠ ∞ := (hp1.trans ENNReal.one_lt_top).ne
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hrpow := eLpNorm_add_measure_rpow_le (p := p) f μ ν
    have h1 := (ENNReal.rpow_le_rpow hrpow (inv_nonneg.mpr hpr.le)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow'' (p := p)
        (eLpNorm f p μ ^ p.toReal) (eLpNorm f p ν ^ p.toReal))
    simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hpr.ne'] using h1

section GeneralMetric

variable {E F G : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
  [TopologicalSpace F] [ENorm F] [NormedAddCommGroup G]

/-- Upper bound of `eInhomHerzShellNorm` by `eInhomHerzNorm` (`0 ≤ q ≤ ∞`). -/
theorem eInhomHerzShellNorm_le_mul_eInhomHerzNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞)
    (f : E → F) :
    eInhomHerzShellNorm μ α p q f ≤ ENNReal.LpAddConst q * eInhomHerzNorm μ α p q f := by
  by_cases hq0 : q = 0; · simp [hq0]
  rw [eInhomHerzShellNorm_eq_eFamLpNorm, eInhomHerzNorm_eq_add_eFamLpNorm]
  refine (eFamLpNorm_nat_split q _).trans ?_; simp [inhomHerzShell_zero, inhomHerzShell_succ]

/-- Upper bound of `eInhomHerzNorm` by `2 * eInhomHerzShellNorm` (`0 < q ≤ ∞`). -/
theorem eInhomHerzNorm_le_two_mul_eInhomHerzShellNorm {q : ℝ≥0∞} (hq : 0 < q)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzNorm μ α p q f ≤ 2 * eInhomHerzShellNorm μ α p q f := by
  rw [eInhomHerzShellNorm_eq_eFamLpNorm, eInhomHerzNorm_eq_add_eFamLpNorm]
  simpa [inhomHerzShell_zero, inhomHerzShell_succ] using
    add_tail_le_two_mul_eFamLpNorm hq fun k : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (inhomHerzShell E k))

/-- Equivalence of finiteness between `eInhomHerzShellNorm` and `eInhomHerzNorm` (`0 < q ≤ ∞`). -/
theorem eInhomHerzShellNorm_lt_top_iff {q : ℝ≥0∞} (hq : 0 < q)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzShellNorm μ α p q f < ∞ ↔ eInhomHerzNorm μ α p q f < ∞ :=
  ⟨fun h ↦ (eInhomHerzNorm_le_two_mul_eInhomHerzShellNorm hq μ α p f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top h),
   fun h ↦ (eInhomHerzShellNorm_le_mul_eInhomHerzNorm μ α p q f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top q) h)⟩

/-- Characterization of `MemInhomHerz` via `eInhomHerzShellNorm` (`0 < q ≤ ∞`). -/
theorem memInhomHerz_iff_eInhomHerzShellNorm_lt_top {q : ℝ≥0∞} (hq : 0 < q)
    {μ : Measure E} {α : ℝ} {p : ℝ≥0∞} {f : E → G} :
    MemInhomHerz μ α p q f ↔ AEStronglyMeasurable f μ ∧ eInhomHerzShellNorm μ α p q f < ∞ := by
  rw [memInhomHerz_iff, eInhomHerzShellNorm_lt_top_iff hq]

/-- Coincidence `eInhomHerzShellNorm μ 0 p p f = eLpNorm f p μ` at `α = 0, p = q` (`0 < p`). -/
theorem eInhomHerzShellNorm_zero_weight_eq_eLpNorm [OpensMeasurableSpace E]
    [TopologicalSpace.PseudoMetrizableSpace F] {p : ℝ≥0∞} (hp : 0 < p)
    (μ : Measure E) (f : E → F) :
    eInhomHerzShellNorm μ 0 p p f = eLpNorm f p μ := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [eLpNorm_restrict_iUnion_disjoint measurableSet_inhomHerzShell
    (fun j k hjk ↦ pairwiseDisjoint_inhomHerzShell trivial trivial hjk) hp,
    iUnion_inhomHerzShell_eq_univ, Measure.restrict_univ]

/-- Coincidence `MemInhomHerz μ 0 p p f ↔ MemLp f p μ` for `0 < p ≤ ∞`. -/
theorem memInhomHerz_zero_weight_iff_memLp [OpensMeasurableSpace E] {p : ℝ≥0∞} (hp : 0 < p)
    {μ : Measure E} {f : E → G} :
    MemInhomHerz μ 0 p p f ↔ MemLp f p μ := by
  rw [memInhomHerz_iff_eInhomHerzShellNorm_lt_top hp,
    eInhomHerzShellNorm_zero_weight_eq_eLpNorm hp]
  exact ⟨fun h ↦ (memLp_iff_eLpNorm_of_pos hp).mpr h.2,
    fun h ↦ ⟨h.aestronglyMeasurable, (memLp_iff_eLpNorm_of_pos hp).mp h⟩⟩

/-- Exponent embedding for `eHomHerzNorm`: `0 < q₁ ≤ q₂` implies `‖f‖_{q₂} ≤ ‖f‖_{q₁}`. -/
theorem eHomHerzNorm_le_of_exponent_le {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzNorm μ α p q₂ f ≤ eHomHerzNorm μ α p q₁ f := eFamLpNorm_le_of_le hq₁ hq _
/-- Exponent embedding for `eInhomHerzNorm`: `0 < q₁ ≤ q₂` implies `‖f‖_{q₂} ≤ ‖f‖_{q₁}`. -/
theorem eInhomHerzNorm_le_of_exponent_le {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzNorm μ α p q₂ f ≤ eInhomHerzNorm μ α p q₁ f :=
  add_le_add le_rfl (eFamLpNorm_le_of_le hq₁ hq _)
/-- Exponent embedding for `eInhomHerzShellNorm`: `0 < q₁ ≤ q₂` implies `‖f‖_{q₂} ≤ ‖f‖_{q₁}`. -/
theorem eInhomHerzShellNorm_le_of_exponent_le {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzShellNorm μ α p q₂ f ≤ eInhomHerzShellNorm μ α p q₁ f := eFamLpNorm_le_of_le hq₁ hq _
theorem MemHomHerz.mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    {μ : Measure E} {α : ℝ} {p : ℝ≥0∞} {f : E → G} (hf : MemHomHerz μ α p q₁ f) :
    MemHomHerz μ α p q₂ f :=
  ⟨hf.1, (eHomHerzNorm_le_of_exponent_le hq₁ hq μ α p f).trans_lt hf.2⟩
theorem MemInhomHerz.mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    {μ : Measure E} {α : ℝ} {p : ℝ≥0∞} {f : E → G} (hf : MemInhomHerz μ α p q₁ f) :
    MemInhomHerz μ α p q₂ f :=
  ⟨hf.1, (eInhomHerzNorm_le_of_exponent_le hq₁ hq μ α p f).trans_lt hf.2⟩
/-- Weight embedding for `eInhomHerzNorm`: `α₂ ≤ α₁` implies `‖f‖_{α₂} ≤ ‖f‖_{α₁}`. -/
theorem eInhomHerzNorm_le_of_weight_le {α₁ α₂ : ℝ} (hα : α₂ ≤ α₁)
    (μ : Measure E) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzNorm μ α₂ p q f ≤ eInhomHerzNorm μ α₁ p q f :=
  add_le_add le_rfl <| eFamLpNorm_mono fun _ ↦ mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg _)))) _
/-- Weight embedding for `eInhomHerzShellNorm`: `α₂ ≤ α₁` implies `‖f‖_{α₂} ≤ ‖f‖_{α₁}`. -/
theorem eInhomHerzShellNorm_le_of_weight_le {α₁ α₂ : ℝ} (hα : α₂ ≤ α₁)
    (μ : Measure E) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzShellNorm μ α₂ p q f ≤ eInhomHerzShellNorm μ α₁ p q f :=
  eFamLpNorm_mono fun _ ↦ mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg _)))) _
theorem MemInhomHerz.mono_weight {α₁ α₂ : ℝ} (hα : α₂ ≤ α₁)
    {μ : Measure E} {p q : ℝ≥0∞} {f : E → G} (hf : MemInhomHerz μ α₁ p q f) :
    MemInhomHerz μ α₂ p q f :=
  ⟨hf.1, (eInhomHerzNorm_le_of_weight_le hα μ p q f).trans_lt hf.2⟩

/-- Upper bound `eInhomHerzNorm μ α p q f ≤ eLpNorm f p μ + eHomHerzNorm μ α p q f`. -/
theorem eInhomHerzNorm_le_eLpNorm_add_eHomHerzNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞)
    (f : E → F) :
    eInhomHerzNorm μ α p q f ≤ eLpNorm f p μ + eHomHerzNorm μ α p q f := by
  rw [eInhomHerzNorm_eq_add_eFamLpNorm, eHomHerzNorm_eq_eFamLpNorm]
  refine add_le_add (eLpNorm_mono_measure f Measure.restrict_le_self) ?_
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) :=
    fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  exact (eFamLpNorm_mono fun _ ↦ by simp).trans (eFamLpNorm_comp_injective_le hinj q _)

end GeneralMetric

section Completeness

private lemma eFamLpNorm_le_liminf {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ℝ≥0∞} {u : ι → ℝ≥0∞} {v : ℕ → ι → ℝ≥0∞}
    (hlim : ∀ i, u i ≤ atTop.liminf fun m ↦ v m i) :
    eFamLpNorm q u ≤ atTop.liminf fun m ↦ eFamLpNorm q (v m) := by
  by_cases hq0 : q = 0; · subst hq0; simp
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [eFamLpNorm_exponent_top]
    exact iSup_le fun i ↦ (hlim i).trans (liminf_le_liminf (.of_forall fun m ↦ le_iSup (v m) i))
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpow_liminf {r : ℝ} (hr : 0 < r) (w : ℕ → ℝ≥0∞) :
        (atTop.liminf w) ^ r = atTop.liminf fun m ↦ w m ^ r := by
      have hmono := ENNReal.strictMono_rpow_of_pos hr
      have hsurj := (ENNReal.rpow_left_bijective hr.ne').2
      exact (hmono.orderIsoOfSurjective _ hsurj).liminf_apply (f := atTop) (u := w)
        (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)
    simp only [eFamLpNorm_eq_tsum hq0 hq_top]
    have hpow : ∑' i : ι, u i ^ q.toReal ≤ atTop.liminf fun m ↦ ∑' i : ι, v m i ^ q.toReal := by
      simp_rw [← lintegral_count (α := ι)]
      calc ∫⁻ i, u i ^ q.toReal ∂Measure.count
        _ ≤ ∫⁻ i, atTop.liminf (fun m ↦ v m i ^ q.toReal) ∂Measure.count :=
            lintegral_mono fun i ↦
              (ENNReal.rpow_le_rpow (hlim i) hqr.le).trans_eq (hpow_liminf hqr _)
        _ ≤ atTop.liminf fun m ↦ ∫⁻ i, v m i ^ q.toReal ∂Measure.count :=
            lintegral_liminf_le fun _ ↦ Measurable.of_discrete
    exact (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq
      (hpow_liminf (one_div_pos.mpr hqr) _)

private lemma cauchy_complete_eFamLpNorm_shells {E G ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup G] [CompleteSpace G] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {S : ι → Set E}
    {w : ι → ℝ≥0∞} (hw_pos : ∀ i, 0 < w i) (hw_top : ∀ i, w i ≠ ∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {μ : Measure E} {f : ℕ → E → G}
    (hmeas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfin : ∀ n, eFamLpNorm q (fun i ↦ w i * eLpNorm (f n) p (μ.restrict (S i))) < ∞)
    {B : ℕ → ℝ≥0∞} (hB : ∑' i, B i ≠ ∞)
    (h_cau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eFamLpNorm q (fun i ↦ w i * eLpNorm (f n - f m) p (μ.restrict (S i))) < B N) :
    ∃ f_lim : E → G, AEStronglyMeasurable f_lim (μ.restrict (⋃ i, S i)) ∧
      eFamLpNorm q (fun i ↦ w i * eLpNorm f_lim p (μ.restrict (S i))) < ∞ ∧
      Tendsto (fun n ↦ eFamLpNorm q (fun i ↦ w i * eLpNorm (f n - f_lim) p (μ.restrict (S i))))
        atTop (𝓝 0) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hae_i (i : ι) : ∀ᵐ x ∂μ.restrict (S i), ∃ l : G, Tendsto (fun n ↦ f n x) atTop (𝓝 l) := by
    have hBi : ∑' n, (w i)⁻¹ * B n ≠ ∞ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hw_pos i).ne') hB
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (fun n ↦ (hmeas n).restrict) hp hBi
      fun N n m hn hm ↦ ?_
    have hle : w i * eLpNorm (f n - f m) p (μ.restrict (S i)) < B N :=
      (le_eFamLpNorm hq0 _ i).trans_lt (h_cau N n m hn hm)
    calc eLpNorm (f n - f m) p (μ.restrict (S i))
      _ = (w i)⁻¹ * (w i * eLpNorm (f n - f m) p (μ.restrict (S i))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (hw_pos i).ne' (hw_top i), one_mul]
      _ < (w i)⁻¹ * B N := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr (hw_top i))
          (ENNReal.inv_ne_top.mpr (hw_pos i).ne') hle
  have hae : ∀ᵐ x ∂μ.restrict (⋃ i, S i), ∃ l : G, Tendsto (fun n ↦ f n x) atTop (𝓝 l) :=
    (ae_restrict_iUnion_iff S _).mpr hae_i
  obtain ⟨f_lim, hf_meas, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ (hmeas n).restrict) hae
  have hlim_i (i : ι) : ∀ᵐ x ∂μ.restrict (S i), Tendsto (fun n ↦ f n x) atTop (𝓝 (f_lim x)) :=
    (ae_restrict_iUnion_iff S _).mp hlim i
  have htendsto : Tendsto
      (fun n ↦ eFamLpNorm q (fun i ↦ w i * eLpNorm (f n - f_lim) p (μ.restrict (S i))))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]; intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hB)
      ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hstep (i : ι) : w i * eLpNorm (f n - f_lim) p (μ.restrict (S i)) ≤
        atTop.liminf fun m ↦ w i * eLpNorm (f n - f m) p (μ.restrict (S i)) := by
      have hfatou : eLpNorm (f n - f_lim) p (μ.restrict (S i)) ≤
          atTop.liminf fun m ↦ eLpNorm (f n - f m) p (μ.restrict (S i)) := by
        refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m ↦ ((hmeas n).sub (hmeas m)).restrict)
          (f n - f_lim) ((hmeas n).restrict.sub hf_meas.aestronglyMeasurable.restrict) ?_
        filter_upwards [hlim_i i] with x hx
        simpa only [Pi.sub_apply, sub_eq_add_neg] using tendsto_const_nhds.add hx.neg
      calc w i * eLpNorm (f n - f_lim) p (μ.restrict (S i))
        _ ≤ w i * atTop.liminf fun m ↦ eLpNorm (f n - f m) p (μ.restrict (S i)) :=
            mul_le_mul_right hfatou _
        _ = atTop.liminf fun m ↦ w i * eLpNorm (f n - f m) p (μ.restrict (S i)) :=
            (ENNReal.liminf_const_mul_of_ne_top (hw_top i)).symm
    exact (eFamLpNorm_le_liminf hstep).trans <|
      liminf_le_of_frequently_le' (frequently_atTop.mpr fun N₁ ↦ ⟨max N N₁, le_max_right _ _,
        (h_cau N n (max N N₁) hn (le_max_left _ _)).le.trans (hN N le_rfl)⟩)
  have hf_fin : eFamLpNorm q (fun i ↦ w i * eLpNorm f_lim p (μ.restrict (S i))) < ∞ := by
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htendsto 1 zero_lt_one
    have hadd : f_lim = -(f N - f_lim) + f N := by abel
    calc eFamLpNorm q (fun i ↦ w i * eLpNorm f_lim p (μ.restrict (S i)))
      _ ≤ eFamLpNorm q (fun i ↦ w i * eLpNorm (f N - f_lim) p (μ.restrict (S i)) +
            w i * eLpNorm (f N) p (μ.restrict (S i))) := by
          refine eFamLpNorm_mono fun i ↦ ?_
          rw [← mul_add]; refine mul_le_mul_right ?_ _
          conv_lhs => rw [hadd]
          exact (eLpNorm_add_le hp).trans_eq (by rw [eLpNorm_neg])
      _ ≤ eFamLpNorm q (fun i ↦ w i * eLpNorm (f N - f_lim) p (μ.restrict (S i))) +
            eFamLpNorm q (fun i ↦ w i * eLpNorm (f N) p (μ.restrict (S i))) :=
          eFamLpNorm_add_le hq _ _
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨(hN N le_rfl).trans_lt ENNReal.one_lt_top, hfin N⟩
  exact ⟨f_lim, hf_meas.aestronglyMeasurable, hf_fin, htendsto⟩

/-- **Banach completeness of `eHomHerzNorm`** (`1 ≤ p, q ≤ ∞`):
every rapidly Cauchy sequence in `K̇_p^{α, q}(E, G; μ)` with complete codomain `G` converges in
`eHomHerzNorm` to an element of `MemHomHerz μ α p q`. -/
theorem cauchy_complete_eHomHerzNorm {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup G] [CompleteSpace G] {μ : Measure E} {α : ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℕ → E → G}
    (hf : ∀ n, MemHomHerz μ α p q (f n)) {B : ℕ → ℝ≥0∞} (hB : ∑' i, B i ≠ ∞)
    (h_cau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eHomHerzNorm μ α p q (f n - f m) < B N) :
    ∃ f_lim : E → G, MemHomHerz μ α p q f_lim ∧
      Tendsto (fun n ↦ eHomHerzNorm μ α p q (f n - f_lim)) atTop (𝓝 0) := by
  have hw_pos (k : ℤ) : 0 < ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  obtain ⟨g, hg_meas, hg_fin, hg_tend⟩ := cauchy_complete_eFamLpNorm_shells
    (S := herzShell E) hw_pos (fun _ ↦ ENNReal.ofReal_ne_top)
    hp hq (fun n ↦ (hf n).1) (fun n ↦ (hf n).2) hB h_cau
  let U : Set E := ⋃ k : ℤ, herzShell E k
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion measurableSet_herzShell
  let f_lim : E → G := U.indicator g
  have hf_meas : AEStronglyMeasurable f_lim μ :=
    (aestronglyMeasurable_indicator_iff hU_meas).mpr hg_meas
  have hcongr (k : ℤ) : f_lim =ᵐ[μ.restrict (herzShell E k)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
    exact Set.indicator_of_mem (subset_iUnion (herzShell E) k hx) g
  have hnorm_eq : eHomHerzNorm μ α p q f_lim =
      eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm g p (μ.restrict (herzShell E k))) := by
    rw [eHomHerzNorm_eq_eFamLpNorm]; congr 1; ext k; congr 1; exact eLpNorm_congr_ae (hcongr k)
  have hdiff_eq (n : ℕ) : eHomHerzNorm μ α p q (f n - f_lim) =
      eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (f n - g) p (μ.restrict (herzShell E k))) := by
    rw [eHomHerzNorm_eq_eFamLpNorm]; congr 1; ext k; congr 1
    exact eLpNorm_congr_ae ((EventuallyEq.refl _ (f n)).sub (hcongr k))
  exact ⟨f_lim, ⟨hf_meas, hnorm_eq ▸ hg_fin⟩, by simpa only [hdiff_eq] using hg_tend⟩

/-- **Banach completeness of `eInhomHerzNorm`** (`1 ≤ p, q ≤ ∞`):
every rapidly Cauchy sequence in `K_p^{α, q}(E, G; μ)` with complete codomain `G` converges in
`eInhomHerzNorm` to an element of `MemInhomHerz μ α p q`. -/
theorem cauchy_complete_eInhomHerzNorm {E G : Type*} [PseudoMetricSpace E] [Zero E]
    [MeasurableSpace E] [NormedAddCommGroup G] [CompleteSpace G]
    {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℕ → E → G}
    (hf : ∀ n, MemInhomHerz μ α p q (f n)) {B : ℕ → ℝ≥0∞} (hB : ∑' i, B i ≠ ∞)
    (h_cau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eInhomHerzNorm μ α p q (f n - f m) < B N) :
    ∃ f_lim : E → G, MemInhomHerz μ α p q f_lim ∧
      Tendsto (fun n ↦ eInhomHerzNorm μ α p q (f n - f_lim)) atTop (𝓝 0) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hw_pos (k : ℕ) : 0 < ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  have hsh_le (h : E → G) : eInhomHerzShellNorm μ α p q h ≤ eInhomHerzNorm μ α p q h := by
    simpa [ENNReal.LpAddConst_of_one_le hq] using
      eInhomHerzShellNorm_le_mul_eInhomHerzNorm μ α p q h
  obtain ⟨f_lim, hf_meas_u, hf_sh_fin, hf_sh_tend⟩ := cauchy_complete_eFamLpNorm_shells
    (S := inhomHerzShell E) hw_pos (fun _ ↦ ENNReal.ofReal_ne_top)
    hp hq (fun n ↦ (hf n).1) (fun n ↦ (hsh_le (f n)).trans_lt (hf n).2) hB
    (fun N n m hn hm ↦ (hsh_le (f n - f m)).trans_lt (h_cau N n m hn hm))
  rw [iUnion_inhomHerzShell_eq_univ, Measure.restrict_univ] at hf_meas_u
  have hfin : MemInhomHerz μ α p q f_lim :=
    (memInhomHerz_iff_eInhomHerzShellNorm_lt_top hq0).mpr ⟨hf_meas_u, hf_sh_fin⟩
  have h2_tend : Tendsto (fun n ↦ 2 * eInhomHerzShellNorm μ α p q (f n - f_lim)) atTop (𝓝 0) := by
    simpa only [eInhomHerzShellNorm_eq_eFamLpNorm, mul_zero] using
      ENNReal.Tendsto.const_mul hf_sh_tend (Or.inr ENNReal.ofNat_ne_top)
  exact ⟨f_lim, hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2_tend
    (fun _ ↦ zero_le) fun n ↦ eInhomHerzNorm_le_two_mul_eInhomHerzShellNorm hq0 μ α p _⟩

end Completeness

section NormedDomain

variable {E F G : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [TopologicalSpace F] [ContinuousENorm F] [NormedAddCommGroup G]

/-- Coincidence `eHomHerzNorm μ 0 p p f = eLpNorm f p (μ.restrict {0}ᶜ)` (`0 < p ≤ ∞`). -/
theorem eHomHerzNorm_zero_weight_eq_eLpNorm_compl_zero [TopologicalSpace.PseudoMetrizableSpace F]
    {p : ℝ≥0∞} (hp : 0 < p) (μ : Measure E) (f : E → F) :
    eHomHerzNorm μ 0 p p f = eLpNorm f p (μ.restrict ({0} : Set E)ᶜ) := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [eLpNorm_restrict_iUnion_disjoint measurableSet_herzShell
    (fun j k hjk ↦ pairwiseDisjoint_herzShell trivial trivial hjk) hp,
    iUnion_herzShell_eq_compl_zero]

/-- Coincidence `eHomHerzNorm μ 0 p p f = eLpNorm f p μ` on atomless measures (`0 < p ≤ ∞`). -/
theorem eHomHerzNorm_zero_weight_eq_eLpNorm [TopologicalSpace.PseudoMetrizableSpace F]
    (μ : Measure E) [NullSingletonClass μ] {p : ℝ≥0∞} (hp : 0 < p) (f : E → F) :
    eHomHerzNorm μ 0 p p f = eLpNorm f p μ := by
  rw [eHomHerzNorm_zero_weight_eq_eLpNorm_compl_zero hp, restrict_compl_singleton]

/-- Coincidence `MemHomHerz μ 0 p p f ↔ MemLp f p μ` on atomless measures (`0 < p ≤ ∞`). -/
theorem memHomHerz_zero_weight_iff_memLp {μ : Measure E} [NullSingletonClass μ]
    {p : ℝ≥0∞} (hp : 0 < p) {f : E → G} :
    MemHomHerz μ 0 p p f ↔ MemLp f p μ := by
  rw [memHomHerz_iff, eHomHerzNorm_zero_weight_eq_eLpNorm μ hp]
  exact ⟨fun h ↦ (memLp_iff_eLpNorm_of_pos hp).mpr h.2,
    fun h ↦ ⟨h.aestronglyMeasurable, (memLp_iff_eLpNorm_of_pos hp).mp h⟩⟩

/-- Power-weighted $L^p$ lower bound for `eHomHerzNorm μ α p p f ^ p.toReal` (`0 < p < ∞`). -/
theorem mul_eHomHerzNorm_rpow_le_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {μ : Measure E} (α : ℝ) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal (min 1 ((2 : ℝ) ^ (-α * p.toReal))) * eHomHerzNorm μ α p p f ^ p.toReal ≤
      ∫⁻ x in ({0} : Set E)ᶜ, ‖f x‖ₑ ^ p.toReal *
        ENNReal.ofReal (‖x‖ ^ (α * p.toReal)) ∂μ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eHomHerzNorm_eq_tsum hp0 hp_top, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne',
    ENNReal.rpow_one, ← ENNReal.tsum_mul_left, ← iUnion_herzShell_eq_compl_zero,
    lintegral_iUnion measurableSet_herzShell
      (fun j k hjk ↦ pairwiseDisjoint_herzShell trivial trivial hjk)]
  refine tsum_le_tsum fun k ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.restrict,
    ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
    ← Real.rpow_mul two_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul'' _ (hf.restrict.eNorm.pow_const _)]
  refine setLIntegral_mono_ae' (measurableSet_herzShell k) (.of_forall fun x hx ↦ ?_)
  rw [mem_herzShell_iff, dist_zero_right] at hx; rw [mul_comm]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have hx0 : 0 < ‖x‖ := (zpow_pos two_pos (k - 1)).trans_le hx.1
  rcases le_or_gt 0 (α * p.toReal) with hαp | hαp
  · calc min 1 ((2 : ℝ) ^ (-α * p.toReal)) * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal)
      _ ≤ (2 : ℝ) ^ (-α * p.toReal) * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((2 : ℝ) ^ (k - 1)) ^ (α * p.toReal) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
          push_cast; ring_nf
      _ ≤ ‖x‖ ^ (α * p.toReal) := Real.rpow_le_rpow (by positivity) hx.1 hαp
  · calc min 1 ((2 : ℝ) ^ (-α * p.toReal)) * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal)
      _ ≤ 1 * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ((2 : ℝ) ^ k) ^ (α * p.toReal) := by
          rw [one_mul, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, mul_assoc]
      _ ≤ ‖x‖ ^ (α * p.toReal) := Real.rpow_le_rpow_of_nonpos hx0 hx.2.le hαp.le

/-- Power-weighted $L^p$ upper bound for `∫⁻ x in {0}ᶜ, ‖f x‖ₑ ^ p * ‖x‖ ^ (α p)` (`0 < p < ∞`). -/
theorem lintegral_le_mul_eHomHerzNorm_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {μ : Measure E} (α : ℝ) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x in ({0} : Set E)ᶜ, ‖f x‖ₑ ^ p.toReal *
        ENNReal.ofReal (‖x‖ ^ (α * p.toReal)) ∂μ ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-α * p.toReal))) * eHomHerzNorm μ α p p f ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eHomHerzNorm_eq_tsum hp0 hp_top, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne',
    ENNReal.rpow_one, ← ENNReal.tsum_mul_left, ← iUnion_herzShell_eq_compl_zero,
    lintegral_iUnion measurableSet_herzShell
      (fun j k hjk ↦ pairwiseDisjoint_herzShell trivial trivial hjk)]
  refine tsum_le_tsum fun k ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.restrict,
    ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
    ← Real.rpow_mul two_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul'' _ (hf.restrict.eNorm.pow_const _)]
  refine setLIntegral_mono_ae' (measurableSet_herzShell k) (.of_forall fun x hx ↦ ?_)
  rw [mem_herzShell_iff, dist_zero_right] at hx; rw [mul_comm (‖f x‖ₑ ^ p.toReal)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos (k - 1)
  have hx0 : 0 < ‖x‖ := h2k.trans_le hx.1
  rcases le_or_gt 0 (α * p.toReal) with hαp | hαp
  · calc ‖x‖ ^ (α * p.toReal)
      _ ≤ ((2 : ℝ) ^ k) ^ (α * p.toReal) := Real.rpow_le_rpow hx0.le hx.2.le hαp
      _ = 1 * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal) := by
          rw [one_mul, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, mul_assoc]
      _ ≤ max 1 ((2 : ℝ) ^ (-α * p.toReal)) * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc ‖x‖ ^ (α * p.toReal)
      _ ≤ ((2 : ℝ) ^ (k - 1)) ^ (α * p.toReal) := Real.rpow_le_rpow_of_nonpos h2k hx.1 hαp.le
      _ = (2 : ℝ) ^ (-α * p.toReal) * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
          push_cast; ring_nf
      _ ≤ max 1 ((2 : ℝ) ^ (-α * p.toReal)) * (2 : ℝ) ^ ((k : ℝ) * α * p.toReal) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma eFamLpNorm_geom_lt_top {r : ℝ≥0∞} (hr : r < 1) {q : ℝ≥0∞} (hq : 0 < q) :
    eFamLpNorm q (fun m : ℕ ↦ r ^ m) < ∞ := by
  have hq0 : q ≠ 0 := hq.ne'
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [eFamLpNorm_exponent_top]
    exact (iSup_le fun m ↦ pow_le_one₀ zero_le hr.le).trans_lt ENNReal.one_lt_top
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    simp only [eFamLpNorm_eq_tsum hq0 hq_top]
    have hrq : r ^ q.toReal < 1 := by simpa using ENNReal.rpow_lt_rpow hr hqr
    have heq : (fun m : ℕ ↦ (r ^ m) ^ q.toReal) = fun m : ℕ ↦ (r ^ q.toReal) ^ m := by
      ext m; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
        ENNReal.rpow_natCast]
    rw [heq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (tsum_geometric_lt_top.mpr hrq).ne

omit [OpensMeasurableSpace E] in
/-- Uniform norm bound witnessing `K_p^{α, q}(μ) ⊆ K̇_p^{α, q}(μ)` when `0 < α` and `0 < q ≤ ∞`. -/
theorem eHomHerzNorm_le_mul_eInhomHerzNorm
    {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (μ : Measure E) (f : E → F),
      eHomHerzNorm μ α p q f ≤ C * eInhomHerzNorm μ α p q f := by
  set r : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-α))
  have hr_lt : r < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα))
  have hG_lt := eFamLpNorm_geom_lt_top hr_lt hq
  have hCq_lt := ENNReal.LpAddConst_lt_top q
  let C : ℝ≥0 := (ENNReal.LpAddConst q).toNNReal * (1 + (eFamLpNorm q fun m : ℕ ↦ r ^ m).toNNReal)
  refine ⟨C, by have := ENNReal.toNNReal_pos (ENNReal.LpAddConst_ne_zero q) hCq_lt.ne; positivity,
    fun μ f ↦ ?_⟩
  let u : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E k))
  let uL : ℤ → ℝ≥0∞ := fun k ↦ if k ≤ 0 then u k else 0
  let uR : ℤ → ℝ≥0∞ := fun k ↦ if k ≤ 0 then 0 else u k
  let b : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))
  have hu_le : ∀ k, u k ≤ uL k + uR k := fun k ↦ by by_cases hk : k ≤ 0 <;> simp [uL, uR, hk]
  have hL : eFamLpNorm q uL ≤
      eLpNorm f p (μ.restrict (herzBall E 0)) * eFamLpNorm q (fun m : ℕ ↦ r ^ m) := by
    rw [← eFamLpNorm_comp_equiv (Equiv.neg ℤ) q uL]
    refine (eFamLpNorm_support_subset_le Nat.cast_injective
      (v := fun m : ℕ ↦ eLpNorm f p (μ.restrict (herzBall E 0)) * r ^ m)
      (fun k hk ↦ ?_) (fun m ↦ ?_)).trans_eq ?_
    · have hk0 : ¬ 0 ≤ k := fun h0 ↦ by
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0; exact hk ⟨m, rfl⟩
      simp [uL, show ¬ -k ≤ 0 by omega]
    · simp only [Function.comp_def, Equiv.neg_apply, uL, show -(m : ℤ) ≤ 0 by omega, ↓reduceIte, u]
      have hsub : herzShell E (-(m : ℤ)) ⊆ herzBall E 0 :=
        (herzShell_subset_herzBall _).trans (herzBall_mono (by omega))
      have hpow : ENNReal.ofReal ((2 : ℝ) ^ (((-(m : ℤ) : ℤ) : ℝ) * α)) = r ^ m := by
        dsimp [r]; rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le]; congr 2; push_cast; ring
      rw [hpow, mul_comm]
      exact mul_le_mul_left (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)) _
    · rw [eFamLpNorm_const_mul, ite_eq_right hq.ne']
  have hR : eFamLpNorm q uR ≤ eFamLpNorm q b := by
    refine eFamLpNorm_support_subset_le (f := fun m : ℕ ↦ (m : ℤ) + 1)
      (fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)) (fun k hk ↦ ?_) (fun m ↦ ?_)
    · have hk0 : k ≤ 0 := by
        by_contra hnot; obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
        exact hk ⟨m, by dsimp; omega⟩
      simp [uR, hk0]
    · simp only [uR, show ¬ ((m : ℤ) + 1 ≤ 0) by omega, ↓reduceIte, u, b]; push_cast; exact le_rfl
  rw [eHomHerzNorm_eq_eFamLpNorm, eInhomHerzNorm_eq_add_eFamLpNorm]
  change eFamLpNorm q u ≤ (C : ℝ≥0∞) * (eLpNorm f p (μ.restrict (herzBall E 0)) + eFamLpNorm q b)
  set X := eLpNorm f p (μ.restrict (herzBall E 0))
  set Y := eFamLpNorm q b
  set G := eFamLpNorm q fun m : ℕ ↦ r ^ m
  calc eFamLpNorm q u
    _ ≤ ENNReal.LpAddConst q * (eFamLpNorm q uL + eFamLpNorm q uR) :=
        (eFamLpNorm_mono hu_le).trans (eFamLpNorm_add_le' q uL uR)
    _ ≤ ENNReal.LpAddConst q * (X * G + Y) := mul_le_mul_right (add_le_add hL hR) _
    _ ≤ ENNReal.LpAddConst q * ((1 + G) * X + (1 + G) * Y) := by
        refine mul_le_mul_right (add_le_add ?_ ?_) _
        · rw [add_mul, one_mul, mul_comm G X]; exact le_add_self
        · nth_rw 1 [← one_mul Y]; exact mul_le_mul_left le_self_add Y
    _ = ENNReal.LpAddConst q * (1 + G) * (X + Y) := by ring
    _ = (C : ℝ≥0∞) * (X + Y) := by
        push_cast [C]; rw [ENNReal.coe_toNNReal hCq_lt.ne, ENNReal.coe_toNNReal hG_lt.ne]

/-- Uniform norm bound witnessing `K_p^{α, q}(μ) ⊆ L^p(μ)` when `0 < α` and `0 < p, q ≤ ∞`. -/
theorem eLpNorm_le_mul_eInhomHerzNorm [TopologicalSpace.PseudoMetrizableSpace F]
    {α : ℝ} (hα : 0 < α) {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (μ : Measure E) (f : E → F),
      eLpNorm f p μ ≤ C * eInhomHerzNorm μ α p q f := by
  set r : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-α))
  have hr_lt : r < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα))
  have hG_lt := eFamLpNorm_geom_lt_top hr_lt hp; have hCp_lt := ENNReal.LpAddConst_lt_top p
  let C : ℝ≥0 := (ENNReal.LpAddConst p).toNNReal * (1 + (eFamLpNorm p fun k : ℕ ↦ r ^ k).toNNReal)
  refine ⟨C, by have := ENNReal.toNNReal_pos (ENNReal.LpAddConst_ne_zero p) hCp_lt.ne; positivity,
    fun μ f ↦ ?_⟩
  have hsplit : eLpNorm f p μ ≤ ENNReal.LpAddConst p *
      (eLpNorm f p (μ.restrict (herzBall E 0)) + eLpNorm f p (μ.restrict (herzBall E 0)ᶜ)) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_herzBall 0)]
    exact eLpNorm_add_measure_le_mul hp _ _ f
  let b : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
  set B := eFamLpNorm q b
  have hcompl : eLpNorm f p (μ.restrict (herzBall E 0)ᶜ) ≤
      B * eFamLpNorm p (fun k : ℕ ↦ r ^ k) := by
    rw [← iUnion_herzShell_succ_eq_compl_herzBall_zero,
      ← eLpNorm_restrict_iUnion_disjoint (S := fun k : ℕ ↦ herzShell E ((k : ℤ) + 1))
        (fun _ ↦ measurableSet_herzShell _)
        (fun j k hjk ↦ pairwiseDisjoint_herzShell trivial trivial (by omega)) hp]
    calc _ ≤ eFamLpNorm p fun k : ℕ ↦ B * r ^ k := by
          refine eFamLpNorm_mono fun k ↦ ?_
          have hpow : r ^ (k + 1) * ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) = 1 := by
            dsimp [r]; rw [← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
            rw [show -α * ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * α = 0 by ring,
              Real.rpow_zero, ENNReal.ofReal_one]
          calc eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
            _ = r ^ (k + 1) * b k := by dsimp only [b]; rw [← mul_assoc, hpow, one_mul]
            _ ≤ r ^ (k + 1) * B := mul_le_mul_right (le_eFamLpNorm hq b k) _
            _ ≤ B * r ^ k := by
                rw [pow_succ, mul_comm _ B, ← mul_assoc]
                exact mul_le_of_le_one_right zero_le hr_lt.le
      _ = _ := by rw [eFamLpNorm_const_mul, ite_eq_right hp.ne']
  rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  change eLpNorm f p μ ≤ (C : ℝ≥0∞) * (eLpNorm f p (μ.restrict (herzBall E 0)) + B)
  set X := eLpNorm f p (μ.restrict (herzBall E 0))
  set G := eFamLpNorm p fun k : ℕ ↦ r ^ k
  calc eLpNorm f p μ
    _ ≤ ENNReal.LpAddConst p * (X + B * G) :=
        hsplit.trans (mul_le_mul_right (add_le_add le_rfl hcompl) _)
    _ ≤ ENNReal.LpAddConst p * ((1 + G) * X + (1 + G) * B) := by
        refine mul_le_mul_right (add_le_add ?_ ?_) _
        · nth_rw 1 [← one_mul X]; exact mul_le_mul_left le_self_add X
        · rw [add_mul, one_mul, mul_comm B G]; exact le_add_self
    _ = ENNReal.LpAddConst p * (1 + G) * (X + B) := by ring
    _ = (C : ℝ≥0∞) * (X + B) := by
        push_cast [C]; rw [ENNReal.coe_toNNReal hCp_lt.ne, ENNReal.coe_toNNReal hG_lt.ne]

/-- Intersection identity (`0 < α`, `0 < p, q ≤ ∞`):
`K_p^{α, q}(μ) = K̇_p^{α, q}(μ) ∩ L^p(μ)` at the level of membership predicates. -/
theorem memInhomHerz_iff_memHomHerz_and_memLp {μ : Measure E}
    {α : ℝ} (hα : 0 < α) {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) {f : E → G} :
    MemInhomHerz μ α p q f ↔ MemHomHerz μ α p q f ∧ MemLp f p μ := by
  rw [memLp_iff_eLpNorm_of_pos hp]
  refine ⟨fun ⟨hmeas, hfin⟩ ↦ ?_, fun ⟨hf_hom, hf_lp⟩ ↦ ⟨hf_hom.1,
    (eInhomHerzNorm_le_eLpNorm_add_eHomHerzNorm μ α p q f).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf_lp, hf_hom.2⟩)⟩⟩
  obtain ⟨C₁, _, hC₁⟩ := eHomHerzNorm_le_mul_eInhomHerzNorm (E := E) (F := G) hα p hq
  obtain ⟨C₂, _, hC₂⟩ := eLpNorm_le_mul_eInhomHerzNorm (E := E) (F := G) hα hp hq
  exact ⟨⟨hmeas, (hC₁ μ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)⟩,
    (hC₂ μ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)⟩

end NormedDomain

end CoincidencesAndEmbeddings

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses on `(ℝ, volume)`: the indicator of `Ico (1 / 2) 1`
belongs to both `K̇_1^{0, 1}(ℝ)` and `K_1^{0, 1}(ℝ)` with strictly positive norm, whereas the
constant function `1` belongs to neither. -/
theorem exists_memHomHerz_and_not_memHomHerz_volume :
    (∃ f : ℝ → ℝ, MemHomHerz volume 0 1 1 f ∧ 0 < eHomHerzNorm volume 0 1 1 f) ∧
    (∃ g : ℝ → ℝ, ¬ MemHomHerz volume 0 1 1 g) ∧
    (∃ f : ℝ → ℝ, MemInhomHerz volume 0 1 1 f ∧ 0 < eInhomHerzNorm volume 0 1 1 f) ∧
    (∃ g : ℝ → ℝ, ¬ MemInhomHerz volume 0 1 1 g) := by
  let s : Set ℝ := Ico (1 / 2 : ℝ) 1
  have hs_meas : MeasurableSet s := measurableSet_Ico
  have hs_vol : volume s = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Ico]; norm_num
  have hs_pos : 0 < volume s := by rw [hs_vol]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hs_lt : volume s < ∞ := by rw [hs_vol]; exact ENNReal.ofReal_lt_top
  let f : ℝ → ℝ := s.indicator fun _ ↦ 1
  have hf_lp : MemLp f 1 volume :=
    memLp_indicator_const 1 hs_meas.nullMeasurableSet 1 (Or.inr hs_lt.ne)
  have hf_pos : 0 < eLpNorm f 1 volume := by
    have hne : volume.restrict s ≠ 0 := by
      intro h0
      have : volume s = 0 := by simpa using congrArg (fun m : Measure ℝ ↦ m univ) h0
      exact hs_pos.ne' this
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs_meas.nullMeasurableSet,
      eLpNorm_const (1 : ℝ) one_ne_zero hne, eNorm_one, one_mul, ENNReal.toReal_one,
      one_div_one, ENNReal.rpow_one, Measure.restrict_apply_univ]
    exact hs_pos
  have hg_not_lp : ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 volume := by
    intro h
    have hvol : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 1 volume = ∞ := by
      rw [eLpNorm_const (1 : ℝ) one_ne_zero (NeZero.ne volume), eNorm_one, one_mul,
        ENNReal.toReal_one, one_div_one, ENNReal.rpow_one, Real.volume_univ]
    exact h.eLpNorm_lt_top.ne hvol
  refine ⟨⟨f, (memHomHerz_zero_weight_iff_memLp zero_lt_one).mpr hf_lp,
      by rwa [eHomHerzNorm_zero_weight_eq_eLpNorm volume zero_lt_one]⟩,
    ⟨fun _ ↦ 1, fun h ↦ hg_not_lp ((memHomHerz_zero_weight_iff_memLp zero_lt_one).mp h)⟩,
    ⟨f, (memInhomHerz_zero_weight_iff_memLp zero_lt_one).mpr hf_lp, ?_⟩,
    ⟨fun _ ↦ 1, fun h ↦ hg_not_lp ((memInhomHerz_zero_weight_iff_memLp zero_lt_one).mp h)⟩⟩
  have hpos_sh : 0 < eInhomHerzShellNorm volume 0 1 1 f := by
    rwa [eInhomHerzShellNorm_zero_weight_eq_eLpNorm zero_lt_one]
  have hle : eInhomHerzShellNorm volume 0 1 1 f ≤ eInhomHerzNorm volume 0 1 1 f := by
    simpa [ENNReal.LpAddConst_of_one_le le_rfl] using
      eInhomHerzShellNorm_le_mul_eInhomHerzNorm volume 0 1 1 f
  exact hpos_sh.trans_le hle

end Witnesses

end MeasureTheory
