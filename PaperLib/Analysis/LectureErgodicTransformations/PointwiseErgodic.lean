module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Ergodic.BirkhoffLp
import TauCeti.Probability.Ergodic.InvariantSigma

/-!
# Hopf's Maximal Ergodic Theorem and Birkhoff's Pointwise Ergodic Theorem

This module develops running nonnegative maximal Birkhoff sums, maximal exceedance sets, Garsia's
pointwise telescoping inequality, Hopf's maximal ergodic theorem, weak-type $(1, 1)$ maximal
inequalities for Birkhoff time averages, and Birkhoff's pointwise ergodic theorem:

- Nonnegative running maximal Birkhoff sums (`MeasureTheory.maximalBirkhoffSumPos`) and the strict
  positivity exceedance set (`MeasureTheory.maximalExceedanceSet`), together with monotonicity,
  positivity characterizations, measurability, and $L^1$ integrability under measure-preserving
  dynamics.
- Garsia's pointwise telescoping inequality
  (`MeasureTheory.birkhoffSum_le_add_maximalBirkhoffSumPos_comp`,
  `MeasureTheory.maximalBirkhoffSumPos_sub_comp_le_of_pos`).
- Hopf's maximal ergodic theorem on arbitrary measure spaces
  (`MeasureTheory.MeasurePreserving.setIntegral_maximalBirkhoffSumPos_pos_nonneg`,
  `MeasureTheory.MeasurePreserving.setIntegral_maximalExceedanceSet_nonneg`) and weak-type $(1, 1)$
  level-set bounds on finite measure spaces
  (`MeasureTheory.MeasurePreserving.mul_measureReal_birkhoffAverage_gt_le_setIntegral`,
  `MeasureTheory.MeasurePreserving.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs`).
- Birkhoff's pointwise ergodic theorem on finite measure spaces
  (`MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`), together with ergodic
  specializations to the space average (`Ergodic.ae_tendsto_birkhoffAverage_average`),
  the integral on a probability space (`Ergodic.ae_tendsto_birkhoffAverage_integral`), and
  asymptotic occupation frequencies (`Ergodic.ae_tendsto_birkhoffAverage_indicator_prob`).
- Swap-orbit, constant-observable, and $\mathbb{Z}$-shift separation witnesses for
  `MeasureTheory.maximalExceedanceSet`.

## Main declarations

- `MeasureTheory.maximalBirkhoffSumPos`: nonnegative running maximal Birkhoff sum
  $\max_{0 \le k \le N} S_k f(x)$.
- `MeasureTheory.maximalExceedanceSet`: strict positivity exceedance set
  $\{x \mid \exists n \ge 1,\, S_n f(x) > 0\}$.
- `MeasureTheory.birkhoffSum_le_add_maximalBirkhoffSumPos_comp`,
  `MeasureTheory.maximalBirkhoffSumPos_sub_comp_le_of_pos`: Garsia's pointwise telescoping bounds.
- `MeasureTheory.MeasurePreserving.setIntegral_maximalExceedanceSet_nonneg`: Hopf's maximal ergodic
  theorem on an arbitrary measure space.
- `MeasureTheory.MeasurePreserving.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs`:
  weak-type $(1, 1)$ maximal inequality for Birkhoff averages on a finite measure space.
- `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`: Birkhoff's pointwise
  ergodic theorem identifying the almost-everywhere limit with conditional expectation given
  `MeasurableSpace.invariants T`.
- `Ergodic.ae_tendsto_birkhoffAverage_average`, `Ergodic.ae_tendsto_birkhoffAverage_integral`,
  `Ergodic.ae_tendsto_birkhoffAverage_indicator_prob`: ergodic specializations.
- `MeasureTheory.swapExceedanceMap`, `MeasureTheory.swapExceedanceObs`,
  `MeasureTheory.mem_maximalExceedanceSet_swapExceedance`,
  `MeasureTheory.notMem_maximalExceedanceSet_swapExceedance`,
  `MeasureTheory.maximalExceedanceSet_const_one`,
  `MeasureTheory.maximalExceedanceSet_const_neg_one`,
  `MeasureTheory.exists_nontrivial_mem_maximalExceedanceSet`,
  `MeasureTheory.exists_nontrivial_notMem_maximalExceedanceSet`: nontrivial separation witnesses.

## Source correspondence

- module overview of maximal inequalities and pointwise ergodic
  convergence.
-:
  `MeasureTheory.maximalBirkhoffSumPos`, `MeasureTheory.maximalBirkhoffSumPos_def`,
  `MeasureTheory.maximalBirkhoffSumPos_zero`, `MeasureTheory.maximalBirkhoffSumPos_nonneg`,
  `MeasureTheory.birkhoffSum_le_maximalBirkhoffSumPos`,
  `MeasureTheory.maximalBirkhoffSumPos_mono`, `MeasureTheory.maximalBirkhoffSumPos_pos_iff`,
  `MeasureTheory.measurable_maximalBirkhoffSumPos`,
  `MeasureTheory.Integrable.maximalBirkhoffSumPos`, `MeasureTheory.maximalExceedanceSet`,
  `MeasureTheory.maximalExceedanceSet_def`, `MeasureTheory.mem_maximalExceedanceSet_iff`,
  `MeasureTheory.iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet`.
-
  `MeasureTheory.birkhoffSum_le_add_maximalBirkhoffSumPos_comp`,
  `MeasureTheory.maximalBirkhoffSumPos_sub_comp_le_of_pos`.
-:
  `MeasureTheory.MeasurePreserving.setIntegral_maximalBirkhoffSumPos_pos_nonneg`,
  `MeasureTheory.MeasurePreserving.setIntegral_maximalExceedanceSet_nonneg`,
  `MeasureTheory.MeasurePreserving.mul_measureReal_birkhoffAverage_gt_le_setIntegral`,
  `MeasureTheory.MeasurePreserving.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs`.
-
  `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`,
  `Ergodic.ae_tendsto_birkhoffAverage_average`, `Ergodic.ae_tendsto_birkhoffAverage_integral`,
  `Ergodic.ae_tendsto_birkhoffAverage_indicator_prob`.
-
  `MeasureTheory.swapExceedanceMap`, `MeasureTheory.swapExceedanceMap_def`,
  `MeasureTheory.swapExceedanceMap_apply_left`, `MeasureTheory.swapExceedanceMap_apply_right`,
  `MeasureTheory.swapExceedanceMap_apply_of_ne`, `MeasureTheory.swapExceedanceObs`,
  `MeasureTheory.swapExceedanceObs_def`, `MeasureTheory.swapExceedanceObs_apply_left`,
  `MeasureTheory.swapExceedanceObs_apply_right`, `MeasureTheory.swapExceedanceObs_apply_of_ne`,
  `MeasureTheory.mem_maximalExceedanceSet_swapExceedance`,
  `MeasureTheory.notMem_maximalExceedanceSet_swapExceedance`,
  `MeasureTheory.maximalExceedanceSet_const_one`,
  `MeasureTheory.maximalExceedanceSet_const_neg_one`,
  `MeasureTheory.mem_maximalExceedanceSet_int_sub_one`,
  `MeasureTheory.notMem_maximalExceedanceSet_int_sub_one`,
  `MeasureTheory.exists_nontrivial_mem_maximalExceedanceSet`,
  `MeasureTheory.exists_nontrivial_notMem_maximalExceedanceSet`.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section MaximalBirkhoffSum

variable {X : Type*}

/-- The nonnegative running maximal Birkhoff sum
$M_N^+ f(x) = \max_{0 \le k \le N} \sum_{j=0}^{k-1} f(T^j x)$ of a real-valued observable
$f : X \to \mathbb{R}$ along the forward orbit of $x$ under $T : X \to X$. Including $k = 0$
forces $M_N^+ f(x) \ge S_0 f(x) = 0$. -/
def maximalBirkhoffSumPos (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ birkhoffSum T f k x)

/-- Definitional equality for `MeasureTheory.maximalBirkhoffSumPos`. -/
lemma maximalBirkhoffSumPos_def (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    maximalBirkhoffSumPos T f N x =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ birkhoffSum T f k x) := rfl

/-- At horizon $N = 0$, the running maximal Birkhoff sum vanishes identically. -/
@[simp, grind =]
lemma maximalBirkhoffSumPos_zero (T : X → X) (f : X → ℝ) (x : X) :
    maximalBirkhoffSumPos T f 0 x = 0 := by simp [maximalBirkhoffSumPos]

/-- Every Birkhoff sum up to horizon $N$ is bounded above by `maximalBirkhoffSumPos T f N x`. -/
lemma birkhoffSum_le_maximalBirkhoffSumPos (T : X → X) (f : X → ℝ) {k N : ℕ} (hk : k ≤ N)
    (x : X) : birkhoffSum T f k x ≤ maximalBirkhoffSumPos T f N x :=
  Finset.le_sup' (fun j ↦ birkhoffSum T f j x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The running maximal Birkhoff sum `maximalBirkhoffSumPos T f N x` is everywhere nonnegative. -/
lemma maximalBirkhoffSumPos_nonneg (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    0 ≤ maximalBirkhoffSumPos T f N x := by
  simpa [birkhoffSum_zero_apply] using birkhoffSum_le_maximalBirkhoffSumPos T f (Nat.zero_le N) x

/-- Monotonicity of `maximalBirkhoffSumPos` in the horizon parameter $N$. -/
lemma maximalBirkhoffSumPos_mono (T : X → X) (f : X → ℝ) {M N : ℕ} (hMN : M ≤ N) (x : X) :
    maximalBirkhoffSumPos T f M x ≤ maximalBirkhoffSumPos T f N x :=
  Finset.sup'_mono (fun k ↦ birkhoffSum T f k x) (Finset.range_mono (Nat.add_le_add_right hMN 1))
    Finset.nonempty_range_add_one

/-- Strict positivity of `maximalBirkhoffSumPos T f N x` holds if and only if some nonempty orbit
segment of length $1 \le k \le N$ has strictly positive Birkhoff sum. -/
lemma maximalBirkhoffSumPos_pos_iff {T : X → X} {f : X → ℝ} {N : ℕ} {x : X} :
    0 < maximalBirkhoffSumPos T f N x ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 0 < birkhoffSum T f k x := by
  rw [maximalBirkhoffSumPos, Finset.lt_sup'_iff]
  constructor
  · rintro ⟨k, hk, hpos⟩
    have hk_ne : k ≠ 0 := by rintro rfl; simp at hpos
    exact ⟨k, Nat.one_le_iff_ne_zero.mpr hk_ne, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hpos⟩
  · rintro ⟨k, _, hkN, hpos⟩
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hpos⟩

/-- The maximal exceedance set $\{x \in X \mid \exists n \ge 1,\, S_n f(x) > 0\}$ where at least
one positive-length Birkhoff sum of $f$ under $T$ is strictly positive. -/
def maximalExceedanceSet (T : X → X) (f : X → ℝ) : Set X :=
  {x : X | ∃ n : ℕ, 1 ≤ n ∧ 0 < birkhoffSum T f n x}

/-- Definitional equality for `MeasureTheory.maximalExceedanceSet`. -/
lemma maximalExceedanceSet_def (T : X → X) (f : X → ℝ) :
    maximalExceedanceSet T f = {x : X | ∃ n : ℕ, 1 ≤ n ∧ 0 < birkhoffSum T f n x} := rfl

/-- Membership characterization for `MeasureTheory.maximalExceedanceSet`. -/
@[simp, grind =]
lemma mem_maximalExceedanceSet_iff {T : X → X} {f : X → ℝ} {x : X} :
    x ∈ maximalExceedanceSet T f ↔ ∃ n : ℕ, 1 ≤ n ∧ 0 < birkhoffSum T f n x := Iff.rfl

/-- The union over all horizons $N \in \mathbb{N}$ of the finite-horizon positivity sets
$\{x \mid M_N^+ f(x) > 0\}$ equals `maximalExceedanceSet T f`. -/
lemma iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet (T : X → X) (f : X → ℝ) :
    (⋃ N : ℕ, {x : X | 0 < maximalBirkhoffSumPos T f N x}) = maximalExceedanceSet T f := by
  ext x; simp only [mem_iUnion, Set.mem_ofPred_eq, maximalBirkhoffSumPos_pos_iff,
    mem_maximalExceedanceSet_iff]
  exact ⟨fun ⟨_, k, hk1, _, hp⟩ ↦ ⟨k, hk1, hp⟩, fun ⟨k, hk1, hp⟩ ↦ ⟨k, k, hk1, le_rfl, hp⟩⟩

/-- **Garsia's pointwise step bound**: for every $1 \le k \le N$ and $x \in X$,
$S_k f(x) \le f(x) + M_N^+ f(T x)$. -/
theorem birkhoffSum_le_add_maximalBirkhoffSumPos_comp (T : X → X) (f : X → ℝ) {k N : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (x : X) :
    birkhoffSum T f k x ≤ f x + maximalBirkhoffSumPos T f N (T x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [birkhoffSum_succ_apply']
  gcongr; exact birkhoffSum_le_maximalBirkhoffSumPos T f (Nat.le_of_succ_le hkN) (T x)

/-- **Garsia's pointwise telescoping inequality**: at every point $x \in X$ where
$M_N^+ f(x) > 0$, one has $M_N^+ f(x) - M_N^+ f(T x) \le f(x)$. -/
theorem maximalBirkhoffSumPos_sub_comp_le_of_pos {T : X → X} {f : X → ℝ} {N : ℕ} {x : X}
    (hpos : 0 < maximalBirkhoffSumPos T f N x) :
    maximalBirkhoffSumPos T f N x - maximalBirkhoffSumPos T f N (T x) ≤ f x := by
  rw [sub_le_iff_le_add, add_comm (f x), maximalBirkhoffSumPos, Finset.sup'_le_iff]
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [birkhoffSum_zero_apply]
    obtain ⟨m, hm1, hmN, hm_pos⟩ := maximalBirkhoffSumPos_pos_iff.mp hpos
    exact hm_pos.le.trans ((birkhoffSum_le_add_maximalBirkhoffSumPos_comp T f hm1 hmN x).trans_eq
      (add_comm _ _))
  · exact (birkhoffSum_le_add_maximalBirkhoffSumPos_comp T f (Nat.one_le_iff_ne_zero.mpr hk0)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x).trans_eq (add_comm _ _)

end MaximalBirkhoffSum

section HopfMaximalErgodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {f : X → ℝ}

/-- Measurability of `maximalBirkhoffSumPos T f N` for measurable $T$ and $f$. -/
lemma measurable_maximalBirkhoffSumPos (hT : Measurable T) (hf : Measurable f) (N : ℕ) :
    Measurable (maximalBirkhoffSumPos T f N) := by
  have hsum : ∀ k : ℕ, Measurable (birkhoffSum T f k) := fun k ↦ by
    induction k with
    | zero => rw [birkhoffSum_zero]; exact measurable_zero
    | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hf.comp (hT.iterate k))
  have hfn : maximalBirkhoffSumPos T f N = (Finset.range (N + 1)).sup'
      Finset.nonempty_range_add_one (fun k x ↦ birkhoffSum T f k x) := by
    ext x; simp [maximalBirkhoffSumPos]
  rw [hfn]
  exact Finset.measurable_sup' Finset.nonempty_range_add_one fun k _ ↦ hsum k

/-- Integrability of `maximalBirkhoffSumPos T f N` for an integrable observable $f$ under a
measure-preserving map $T$ on an arbitrary measure space. -/
lemma Integrable.maximalBirkhoffSumPos (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (N : ℕ) : Integrable (MeasureTheory.maximalBirkhoffSumPos T f N) μ := by
  have hint_sum : ∀ k : ℕ, Integrable (birkhoffSum T f k) μ := fun k ↦ by
    induction k with
    | zero => rw [birkhoffSum_zero]; exact integrable_zero X ℝ μ
    | succ k ih =>
      rw [birkhoffSum_succ]; exact ih.add ((hT.iterate k).integrable_comp_of_integrable hf)
  have hmeas : AEStronglyMeasurable (MeasureTheory.maximalBirkhoffSumPos T f N) μ := by
    let g := hf.aestronglyMeasurable.mk f
    have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg_ae : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
    have hall_ae : ∀ᵐ x ∂μ, ∀ k : ℕ, birkhoffSum T f k x = birkhoffSum T g k x :=
      ae_all_iff.mpr fun k ↦ hT.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hg_ae k
    refine (measurable_maximalBirkhoffSumPos hT.measurable hg_meas N).aestronglyMeasurable.congr ?_
    filter_upwards [hall_ae] with x hx using by simp only [MeasureTheory.maximalBirkhoffSumPos, hx]
  refine Integrable.mono' (integrable_finsetSum (Finset.range (N + 1))
    fun k _ ↦ (hint_sum k).norm) hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maximalBirkhoffSumPos_nonneg T f N x),
    MeasureTheory.maximalBirkhoffSumPos, Finset.sup'_le_iff]
  intro k hk
  refine ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans ?_
  exact Finset.single_le_sum (f := fun j ↦ ‖birkhoffSum T f j x‖) (fun j _ ↦ norm_nonneg _) hk

private lemma integral_comp_measurePreserving (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  have hg_map : AEStronglyMeasurable g (μ.map T) := by rwa [hT.map_eq]
  rw [← integral_map hT.aemeasurable hg_map, hT.map_eq]

/-- **Finite-horizon Hopf maximal ergodic inequality**: for a measure-preserving map $T$ on an
arbitrary measure space and an integrable observable $f : X \to \mathbb{R}$, the integral of $f$
over $\{x \mid M_N^+ f(x) > 0\}$ is nonnegative for every $N \in \mathbb{N}$. -/
theorem MeasurePreserving.setIntegral_maximalBirkhoffSumPos_pos_nonneg
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (N : ℕ) :
    0 ≤ ∫ x in {x : X | 0 < maximalBirkhoffSumPos T f N x}, f x ∂μ := by
  set M : X → ℝ := maximalBirkhoffSumPos T f N
  set E : Set X := {x : X | 0 < M x}
  have hM_int : Integrable M μ := hf.maximalBirkhoffSumPos hT N
  have hMT_int : Integrable (fun x ↦ M (T x)) μ := hT.integrable_comp_of_integrable hM_int
  have hE_null : NullMeasurableSet E μ :=
    hM_int.aestronglyMeasurable.aemeasurable.nullMeasurable (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hind_int : Integrable (E.indicator f) μ := hf.integrableOn.integrable_indicator₀ hE_null
  rw [← integral_indicator₀ hE_null]
  have h_pt : ∀ x, M x - M (T x) ≤ E.indicator f x := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]; exact maximalBirkhoffSumPos_sub_comp_le_of_pos hx
    · rw [indicator_of_notMem hx]
      have hMx : M x = 0 := le_antisymm (not_lt.mp hx) (maximalBirkhoffSumPos_nonneg T f N x)
      rw [hMx, zero_sub, neg_nonpos]; exact maximalBirkhoffSumPos_nonneg T f N (T x)
  calc (0 : ℝ)
      = ∫ x, M x ∂μ - ∫ x, M (T x) ∂μ := by
        rw [integral_comp_measurePreserving hT hM_int.aestronglyMeasurable, sub_self]
    _ = ∫ x, (M x - M (T x)) ∂μ := (integral_sub hM_int hMT_int).symm
    _ ≤ ∫ x, E.indicator f x ∂μ := integral_mono (hM_int.sub hMT_int) hind_int h_pt

/-- **Hopf's Maximal Ergodic Theorem**: for a measure-preserving map $T$ on an arbitrary measure
space and an integrable observable $f : X \to \mathbb{R}$,
$\int_{\{x \mid \exists n \ge 1,\, S_n f(x) > 0\}} f\,d\mu \ge 0$. -/
theorem MeasurePreserving.setIntegral_maximalExceedanceSet_nonneg
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    0 ≤ ∫ x in maximalExceedanceSet T f, f x ∂μ := by
  let E : ℕ → Set X := fun N ↦ {x : X | 0 < maximalBirkhoffSumPos T f N x}
  have hE_null : ∀ N, NullMeasurableSet (E N) μ := fun N ↦
    (hf.maximalBirkhoffSumPos hT N).aestronglyMeasurable.aemeasurable.nullMeasurable
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hUnion_null : NullMeasurableSet (maximalExceedanceSet T f) μ :=
    iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet T f ▸ NullMeasurableSet.iUnion hE_null
  rw [← integral_indicator₀ hUnion_null]
  have h_tendsto : Tendsto (fun N ↦ ∫ x, (E N).indicator f x ∂μ) atTop
      (𝓝 (∫ x, (maximalExceedanceSet T f).indicator f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun N ↦ (hf.integrableOn.integrable_indicator₀ (hE_null N)).aestronglyMeasurable)
      hf.norm (fun N ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ maximalExceedanceSet T f
    · rw [indicator_of_mem hx]
      obtain ⟨N₀, hN₀⟩ : ∃ N₀, x ∈ E N₀ := by
        rwa [← mem_iUnion, iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet T f]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hxN : x ∈ E N :=
        lt_of_lt_of_le (show 0 < maximalBirkhoffSumPos T f N₀ x from hN₀)
          (maximalBirkhoffSumPos_mono T f hN x)
      exact (indicator_of_mem hxN f).symm
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
      have hxN : x ∉ E N := fun h ↦ hx <|
        iUnion_maximalBirkhoffSumPos_pos_eq_maximalExceedanceSet T f ▸ mem_iUnion.mpr ⟨N, h⟩
      exact (indicator_of_notMem hxN f).symm
  refine ge_of_tendsto' h_tendsto fun N ↦ ?_
  rw [integral_indicator₀ (hE_null N)]; exact hT.setIntegral_maximalBirkhoffSumPos_pos_nonneg hf N

section WeakType

variable [IsFiniteMeasure μ]

/-- **Maximal level-set inequality for Birkhoff averages**: on a finite measure space, for every
measure-preserving map $T$, integrable observable $f : X \to \mathbb{R}$, and threshold
$c \in \mathbb{R}$,
$c \cdot \mu(\{x \mid \exists n \ge 1,\, A_n f(x) > c\}) \le
\int_{\{x \mid \exists n \ge 1,\, A_n f(x) > c\}} f\,d\mu$. -/
theorem MeasurePreserving.mul_measureReal_birkhoffAverage_gt_le_setIntegral
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (c : ℝ) :
    c * μ.real {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T f n x} ≤
      ∫ x in {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T f n x}, f x ∂μ := by
  set S : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T f n x}
  have hS_eq : S = maximalExceedanceSet T (fun y ↦ f y - c) := by
    ext x; simp only [S, Set.mem_ofPred_eq, mem_maximalExceedanceSet_iff]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : birkhoffSum T (fun y ↦ f y - c) n x = birkhoffSum T f n x - n * c := by
      have hsub : (fun y : X ↦ f y - c) = f - fun _ ↦ c := rfl
      have hconst : ((fun _ : X ↦ c) ∘ T) = fun _ : X ↦ c := rfl
      rw [hsub, birkhoffSum_sub_apply, birkhoffSum_apply_of_comp_eq hconst n x, nsmul_eq_mul]
    rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn_pos, hsum, sub_pos, mul_comm]
  have hhopf : 0 ≤ ∫ x in maximalExceedanceSet T (fun y ↦ f y - c), (f x - c) ∂μ :=
    hT.setIntegral_maximalExceedanceSet_nonneg (hf.sub (integrable_const c))
  rw [← hS_eq, integral_sub hf.integrableOn (integrable_const c).integrableOn,
    setIntegral_const, smul_eq_mul, sub_nonneg] at hhopf
  rwa [mul_comm] at hhopf

/-- **Weak-type $(1, 1)$ maximal inequality for Birkhoff averages**: on a finite measure space,
for every measure-preserving map $T$, integrable observable $f : X \to \mathbb{R}$, and threshold
$c \ge 0$,
$c \cdot \mu(\{x \mid \exists n \ge 1,\, |A_n f(x)| > c\}) \le \int_X |f|\,d\mu$. -/
theorem MeasurePreserving.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) {c : ℝ} (hc : 0 ≤ c) :
    c * μ.real {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < |birkhoffAverage ℝ T f n x|} ≤
      ∫ x, |f x| ∂μ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_mul]; exact integral_nonneg fun x ↦ abs_nonneg (f x)
  · set S_abs : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < |birkhoffAverage ℝ T f n x|}
    set S_mod : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ c < birkhoffAverage ℝ T (fun y ↦ |f y|) n x}
    have hsub : S_abs ⊆ S_mod := by
      rintro x ⟨n, hn, hgt⟩
      refine ⟨n, hn, hgt.trans_le ?_⟩
      rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      gcongr; clear hn hgt
      induction n with
      | zero => simp [birkhoffSum_zero_apply]
      | succ k ih =>
        rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply]
        exact (abs_add_le _ _).trans (add_le_add ih le_rfl)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (h₂ := measure_ne_top μ _))
      hc_pos.le).trans ((hT.mul_measureReal_birkhoffAverage_gt_le_setIntegral hf.abs c).trans
      (setIntegral_le_integral hf.abs (Eventually.of_forall fun x ↦ abs_nonneg (f x))))

end WeakType

end HopfMaximalErgodic

section BirkhoffPointwiseErgodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma mul_measureReal_le_integral_of_nonneg {u : X → ℝ} (hu : Integrable u μ)
    (hu0 : ∀ x, 0 ≤ u x) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * μ.real {x | ε ≤ u x} ≤ ∫ x, u x ∂μ := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (u x)) μ :=
    hu.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal ε)
  have hset : {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (u x)} = {x | ε ≤ u x} :=
    Set.ext fun x ↦ ENNReal.ofReal_le_ofReal_iff (hu0 x)
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hu0)] at hmarkov
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← measureReal_def,
    ENNReal.toReal_ofReal (integral_nonneg hu0)] at htr

private lemma simpleFunc_norm_le (s : SimpleFunc X ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖s x‖ ≤ M := by
  classical
  refine ⟨↑(s.range.sup fun y ↦ ‖y‖₊), NNReal.coe_nonneg _, fun x ↦ ?_⟩
  exact_mod_cast Finset.le_sup (f := fun y ↦ ‖y‖₊) (s.mem_range_self x)

private lemma simpleFunc_isBounded_range (s : SimpleFunc X ℝ) :
    Bornology.IsBounded (Set.range (s : X → ℝ)) := by
  obtain ⟨M, _, hM⟩ := simpleFunc_norm_le s
  exact Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M, Set.forall_mem_range.mpr fun x ↦
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hM x⟩

section FiniteMeasure

variable [IsFiniteMeasure μ]

private lemma simpleFunc_memLp (s : SimpleFunc X ℝ) (p : ℝ≥0∞) :
    MemLp (s : X → ℝ) p μ := by
  obtain ⟨M, _, hM⟩ := simpleFunc_norm_le s
  exact MemLp.of_bound s.aestronglyMeasurable M (Eventually.of_forall hM)

private lemma condExp_comp_sub_ae_eq_zero (hT : MeasurePreserving T μ μ) {h : X → ℝ}
    (hh : Integrable h μ) :
    μ[(fun x ↦ h (T x) - h x) | MeasurableSpace.invariants T] =ᵐ[μ] 0 := by
  have hhT : Integrable (fun x ↦ h (T x)) μ := hT.integrable_comp_of_integrable hh
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T)
    (hhT.sub hh) (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    aestronglyMeasurable_zero).symm
  rw [integral_zero]; change 0 = ∫ x in s, (h (T x) - h x) ∂μ
  rw [integral_sub hhT.integrableOn hh.integrableOn]
  obtain ⟨hs_meas, hs_inv⟩ := hs
  have hh_map : AEStronglyMeasurable h (μ.map T) := hT.map_eq.symm ▸ hh.aestronglyMeasurable
  have hcomp : ∫ x in s, h (T x) ∂μ = ∫ x in s, h x ∂μ := by
    calc ∫ x in s, h (T x) ∂μ
        = ∫ x in T ⁻¹' s, h (T x) ∂μ := by rw [hs_inv]
      _ = ∫ y in s, h y ∂(μ.map T) := (setIntegral_map hs_meas hh_map hT.aemeasurable).symm
      _ = ∫ y in s, h y ∂μ := by rw [hT.map_eq]
  rw [hcomp, sub_self]

private lemma integral_abs_le_of_memLp_two {u : X → ℝ} (hu : MemLp u 2 μ) :
    ∫ x, |u x| ∂μ ≤ ‖hu.toLp u‖ * (μ.real Set.univ) ^ (1 / (2 : ℝ)) := by
  have h1 : eLpNorm u 1 μ ≤
      eLpNorm u 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two one_pos
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / (2 : ℝ) := by norm_num
  rw [hexp] at h1
  have h_int : ∫ x, |u x| ∂μ = (eLpNorm u 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  rw [h_int, Lp.norm_toLp]
  have hfin : eLpNorm u 2 μ * μ Set.univ ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
  calc (eLpNorm u 1 μ).toReal
      ≤ (eLpNorm u 2 μ * μ Set.univ ^ (1 / (2 : ℝ))).toReal := ENNReal.toReal_mono hfin h1
    _ = (eLpNorm u 2 μ).toReal * (μ.real Set.univ) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def]

private lemma exists_invariants_add_coboundary_approx (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : X → ℝ) (h : SimpleFunc X ℝ),
      Measurable[MeasurableSpace.invariants T] g ∧
      Integrable g μ ∧
      ∫ x, |f x - (g x + (h (T x) - h x))| ∂μ < δ := by
  let Uᵢ : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := Uᵢ.toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 := Uᵢ.norm_toContinuousLinearMap_le
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hδ3_pos : 0 < δ / 3 := by positivity
  obtain ⟨s₀, hs₀_dist, _⟩ :=
    hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
      (ENNReal.ofReal_ne_zero_iff.mpr hδ3_pos)
  have hs₀_mem2 : MemLp (s₀ : X → ℝ) 2 μ := simpleFunc_memLp s₀ 2
  let v₀ : Lp ℝ 2 μ := hs₀_mem2.toLp s₀
  let K : Submodule ℝ (Lp ℝ 2 μ) :=
    TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT ⊔
      LinearMap.range (U.toLinearMap - 1)
  have hK_dense : Dense (K : Set (Lp ℝ 2 μ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hx_fixed : ∀ y ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
        inner ℝ y x = 0 := fun y hy ↦ hx y (Submodule.mem_sup_left hy)
    have hx_in_fixed : x ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT := by
      rw [TauCeti.Probability.fixedSpace_eq_eqLocus]
      change U x = x
      refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
        (by simpa using U.le_of_opNorm_le hU_norm x) ?_
      have h1 : inner ℝ (U x - x) x = 0 := hx (U x - x) (Submodule.mem_sup_right ⟨x, rfl⟩)
      rw [inner_sub_left, sub_eq_zero] at h1
      simp [h1]
    exact inner_self_eq_zero.mp (hx_fixed x hx_in_fixed)
  let M_univ : ℝ := (μ.real Set.univ) ^ (1 / (2 : ℝ))
  have hM_nonneg : 0 ≤ M_univ := by positivity
  let C : ℝ := M_univ + 1
  have hC_pos : 0 < C := by linarith
  obtain ⟨w, hw_ball, hwK⟩ := Metric.dense_iff.mp hK_dense v₀ (δ / (3 * C)) (by positivity)
  obtain ⟨g₂, hg₂, u₂, ⟨z₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hwK
  have hz₂_mem2 : MemLp (z₂ : X → ℝ) 2 μ := Lp.memLp z₂
  have hδz_pos : 0 < δ / (6 * C) := by positivity
  obtain ⟨h, hh_dist, _⟩ :=
    hz₂_mem2.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
      (ENNReal.ofReal_ne_zero_iff.mpr hδz_pos)
  have hh_mem2 : MemLp (h : X → ℝ) 2 μ := simpleFunc_memLp h 2
  let h₂ : Lp ℝ 2 μ := hh_mem2.toLp h
  have hg₂_inv : AEStronglyMeasurable[MeasurableSpace.invariants T] (g₂ : X → ℝ) μ :=
    (TauCeti.Probability.mem_fixedSpace_iff_aestronglyMeasurable_invariants hT g₂).mp hg₂
  let g : X → ℝ := hg₂_inv.mk g₂
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    hg₂_inv.stronglyMeasurable_mk.measurable
  have hg_ae : (g₂ : X → ℝ) =ᵐ[μ] g := hg₂_inv.ae_eq_mk
  have hg_int : Integrable g μ := ((Lp.memLp g₂).integrable one_le_two).congr hg_ae
  refine ⟨g, h, hg_meas, hg_int, ?_⟩
  have h_z2_h2 : ‖z₂ - h₂‖ ≤ δ / (6 * C) := by
    have hae : (z₂ - h₂ : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ (z₂ : X → ℝ) x - h x) :=
      (Lp.coeFn_sub z₂ h₂).trans (EventuallyEq.rfl.sub hh_mem2.coeFn_toLp)
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact ENNReal.toReal_le_of_le_ofReal hδz_pos.le hh_dist.le
  have h_U_diff : ‖(U.toLinearMap - 1) z₂ - (U h₂ - h₂)‖ ≤ 2 * ‖z₂ - h₂‖ := by
    have heq : (U.toLinearMap - 1) z₂ - (U h₂ - h₂) = U (z₂ - h₂) - (z₂ - h₂) := by
      simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, one_apply_eq_self, map_sub]
      abel
    rw [heq]
    calc ‖U (z₂ - h₂) - (z₂ - h₂)‖
        ≤ ‖U (z₂ - h₂)‖ + ‖z₂ - h₂‖ := norm_sub_le _ _
      _ ≤ 1 * ‖z₂ - h₂‖ + ‖z₂ - h₂‖ := by gcongr; exact U.le_of_opNorm_le hU_norm _
      _ = 2 * ‖z₂ - h₂‖ := by ring
  have h_v0_approx : ‖v₀ - (g₂ + (U h₂ - h₂))‖ < 2 * δ / (3 * C) := by
    have hv0_w : ‖v₀ - (g₂ + (U.toLinearMap - 1) z₂)‖ < δ / (3 * C) := by
      rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hw_ball
    calc ‖v₀ - (g₂ + (U h₂ - h₂))‖
        = ‖(v₀ - (g₂ + (U.toLinearMap - 1) z₂)) + ((U.toLinearMap - 1) z₂ - (U h₂ - h₂))‖ := by
          congr 1; abel
      _ ≤ ‖v₀ - (g₂ + (U.toLinearMap - 1) z₂)‖ + ‖(U.toLinearMap - 1) z₂ - (U h₂ - h₂)‖ :=
          norm_add_le _ _
      _ < δ / (3 * C) + 2 * (δ / (6 * C)) := by linarith
      _ = 2 * δ / (3 * C) := by have hC_ne : C ≠ 0 := hC_pos.ne'; field_simp; ring
  have h_uh2_ae : (U h₂ : X → ℝ) =ᵐ[μ] fun x ↦ h (T x) := by
    have h1 : (U h₂ : X → ℝ) =ᵐ[μ] (h₂ : X → ℝ) ∘ T := by
      exact Lp.coeFn_compMeasurePreserving h₂ hT
    exact h1.trans (hT.quasiMeasurePreserving.ae_eq_comp hh_mem2.coeFn_toLp)
  let q : X → ℝ := fun x ↦ s₀ x - (g x + (h (T x) - h x))
  have hq_ae : ((v₀ - (g₂ + (U h₂ - h₂)) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] q := by
    filter_upwards [Lp.coeFn_sub v₀ (g₂ + (U h₂ - h₂)), hs₀_mem2.coeFn_toLp,
      Lp.coeFn_add g₂ (U h₂ - h₂), hg_ae, Lp.coeFn_sub (U h₂) h₂, h_uh2_ae,
      hh_mem2.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
    simp only [q, Pi.sub_apply, Pi.add_apply] at h1 h3 h5 ⊢
    rw [h1, h2, h3, h4, h5, h6, h7]
  have hq_mem2 : MemLp q 2 μ := (Lp.memLp (v₀ - (g₂ + (U h₂ - h₂)))).ae_eq hq_ae
  have hq_toLp : hq_mem2.toLp q = v₀ - (g₂ + (U h₂ - h₂)) :=
    (MemLp.toLp_congr hq_mem2 _ hq_ae.symm).trans (Lp.toLp_coeFn _ (Lp.memLp _))
  have hq_int_bound : ∫ x, |q x| ∂μ ≤ 2 * δ / 3 := by
    calc ∫ x, |q x| ∂μ
        ≤ ‖hq_mem2.toLp q‖ * M_univ := integral_abs_le_of_memLp_two hq_mem2
      _ = ‖v₀ - (g₂ + (U h₂ - h₂))‖ * M_univ := by rw [hq_toLp]
      _ ≤ (2 * δ / (3 * C)) * C :=
          mul_le_mul h_v0_approx.le (by linarith) hM_nonneg (by positivity)
      _ = 2 * δ / 3 := by have hC_ne : C ≠ 0 := hC_pos.ne'; field_simp
  have hf_s0_int : Integrable (f - ⇑s₀) μ :=
    hf.sub ((simpleFunc_memLp s₀ 1).integrable le_rfl)
  have hf_s0_bound : ∫ x, |f x - s₀ x| ∂μ < δ / 3 := by
    have h_eq : ∫ x, |f x - s₀ x| ∂μ = (eLpNorm (f - ⇑s₀) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf_s0_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hf_s0_int.aestronglyMeasurable]
      simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [h_eq, ← ENNReal.toReal_ofReal hδ3_pos.le]
    exact (ENNReal.toReal_lt_toReal (hs₀_dist.trans_le le_top).ne
      ENNReal.ofReal_ne_top).mpr hs₀_dist
  have hq_int : Integrable q μ := hq_mem2.integrable one_le_two
  calc ∫ x, |f x - (g x + (h (T x) - h x))| ∂μ
      ≤ ∫ x, (|f x - s₀ x| + |q x|) ∂μ := by
        refine integral_mono (hf.sub (hg_int.add ((hT.integrable_comp_of_integrable
          ((simpleFunc_memLp h 1).integrable le_rfl)).sub
          ((simpleFunc_memLp h 1).integrable le_rfl)))).abs
          (hf_s0_int.abs.add hq_int.abs) fun x ↦ ?_
        dsimp only [q, Pi.sub_apply]
        have : f x - (g x + (h (T x) - h x)) =
            (f x - s₀ x) + (s₀ x - (g x + (h (T x) - h x))) := by ring
        rw [this]; exact abs_add_le _ _
    _ = (∫ x, |f x - s₀ x| ∂μ) + ∫ x, |q x| ∂μ := integral_add hf_s0_int.abs hq_int.abs
    _ < δ / 3 + 2 * δ / 3 := by linarith
    _ = δ := by ring

/-- **Birkhoff's Pointwise Ergodic Theorem**: for a measure-preserving transformation $T$ of a
finite measure space $(X, \mathcal{B}, \mu)$ and an integrable observable $f : X \to \mathbb{R}$,
the Birkhoff time averages $A_n f(x) = \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$ converge
$\mu$-almost everywhere to the conditional expectation $\mu[f \mid \mathcal{I}_T](x)$ with respect
to the $\sigma$-algebra `MeasurableSpace.invariants T` of $T$-invariant measurable sets. -/
theorem MeasurePreserving.ae_tendsto_birkhoffAverage_condExp
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  set φ : X → ℝ := μ[f | MeasurableSpace.invariants T]
  suffices h_null : ∀ k : ℕ,
      μ {x : X | ∃ᶠ n in atTop, (1 / ((k : ℝ) + 1)) ≤ |birkhoffAverage ℝ T f n x - φ x|} = 0 by
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
        ∀ᶠ n in atTop, |birkhoffAverage ℝ T f n x - φ x| < 1 / ((k : ℝ) + 1) := by
      rw [ae_all_iff]; intro k
      have hk := h_null k; rw [← compl_compl {x : X | _}, ← mem_ae_iff] at hk
      filter_upwards [hk] with x hx
      simpa only [mem_compl_iff, Set.mem_ofPred_eq, not_frequently, not_le] using hx
    filter_upwards [hall] with x hx
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx k)
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn).trans hk⟩
  intro k; set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  set B : Set X := {x : X | ∃ᶠ n in atTop, ε ≤ |birkhoffAverage ℝ T f n x - φ x|}
  have hB_real_zero : μ.real B = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) measureReal_nonneg
    rw [zero_add]
    have hδ : 0 < (ε / 3) * (η / 2) := by positivity
    obtain ⟨g, h, hg_meas, hg_int, h_rem_lt⟩ := exists_invariants_add_coboundary_approx hT hf hδ
    let cob : X → ℝ := fun x ↦ h (T x) - h x
    let r : X → ℝ := fun x ↦ f x - (g x + cob x)
    have hh_int : Integrable (h : X → ℝ) μ := (simpleFunc_memLp h 1).integrable le_rfl
    have hcob_int : Integrable cob μ := (hT.integrable_comp_of_integrable hh_int).sub hh_int
    have hr_int : Integrable r μ := hf.sub (hg_int.add hcob_int)
    have h_cond_eq : φ =ᵐ[μ] fun x ↦ g x + μ[r | MeasurableSpace.invariants T] x := by
      have hf_eq : f = (g + cob) + r := by ext x; simp [cob, r]
      have h1 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
          μ[g + cob | MeasurableSpace.invariants T] + μ[r | MeasurableSpace.invariants T] :=
        hf_eq ▸ condExp_add (hg_int.add hcob_int) hr_int _
      have h2 : μ[g + cob | MeasurableSpace.invariants T] =ᵐ[μ]
          μ[g | MeasurableSpace.invariants T] + μ[cob | MeasurableSpace.invariants T] :=
        condExp_add hg_int hcob_int _
      have hg_ce : μ[g | MeasurableSpace.invariants T] = g :=
        condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le T)
          hg_meas.stronglyMeasurable hg_int
      have hcob_ce : μ[cob | MeasurableSpace.invariants T] =ᵐ[μ] 0 :=
        condExp_comp_sub_ae_eq_zero hT hh_int
      filter_upwards [h1, h2, hcob_ce] with x hx1 hx2 hx3
      simp only [φ, Pi.add_apply, Pi.zero_apply] at hx1 hx2 hx3 ⊢
      rw [hx1, hx2, hg_ce, hx3, add_zero]
    have hg_inv : g ∘ T = g := MeasurableSpace.comp_eq_of_measurable_invariants hg_meas
    have hcob_tendsto : ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T cob n x) atTop (𝓝 0) :=
      fun x ↦ by
        have h_eq : ∀ n : ℕ, birkhoffAverage ℝ T cob n x =
            birkhoffAverage ℝ T (h : X → ℝ) n (T x) - birkhoffAverage ℝ T (h : X → ℝ) n x :=
          fun n ↦ by
            change birkhoffAverage ℝ T ((h : X → ℝ) ∘ T - (h : X → ℝ)) n x = _
            rw [birkhoffAverage_sub_apply, birkhoffAverage_comp_apply]
        simp_rw [h_eq]
        exact tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ
          (simpleFunc_isBounded_range h) T x
    let N₀ : Set X := {x : X | φ x ≠ g x + μ[r | MeasurableSpace.invariants T] x}
    have hN₀_zero : μ N₀ = 0 := h_cond_eq
    let E₁ : Set X := {x : X | ∃ n : ℕ, 1 ≤ n ∧ ε / 3 < |birkhoffAverage ℝ T r n x|}
    let E₂ : Set X := {x : X | ε / 3 ≤ |μ[r | MeasurableSpace.invariants T] x|}
    have hB_sub : B ⊆ N₀ ∪ (E₁ ∪ E₂) := by
      intro x hx
      by_cases hx0 : x ∈ N₀
      · exact Or.inl hx0
      · refine Or.inr (by_contra fun h_not ↦ ?_)
        have hφx : φ x = g x + μ[r | MeasurableSpace.invariants T] x := not_ne_iff.mp hx0
        have hnot1 : ∀ n : ℕ, 1 ≤ n → |birkhoffAverage ℝ T r n x| ≤ ε / 3 := fun n hn1 ↦
          not_lt.mp fun hgt ↦ h_not (Or.inl ⟨n, hn1, hgt⟩)
        have hnot2 : |μ[r | MeasurableSpace.invariants T] x| < ε / 3 :=
          not_le.mp fun hge ↦ h_not (Or.inr hge)
        have hcob_ev : ∀ᶠ n in atTop, |birkhoffAverage ℝ T cob n x| < ε / 3 := by
          filter_upwards [(hcob_tendsto x).eventually
            (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))] with n hn
          simpa [Real.dist_eq] using hn
        have h_ev_lt : ∀ᶠ n in atTop, |birkhoffAverage ℝ T f n x - φ x| < ε := by
          filter_upwards [eventually_ge_atTop 1, hcob_ev] with n hn1 hcob_n
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hAn_g : birkhoffAverage ℝ T g n x = g x :=
            birkhoffAverage_apply_of_comp_eq ℝ hg_inv hn_ne x
          have hf_decomp : f = (g + cob) + r := by ext y; simp [cob, r]
          have hAn_f : birkhoffAverage ℝ T f n x =
              g x + birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x := by
            rw [hf_decomp, birkhoffAverage_add_apply, birkhoffAverage_add_apply, hAn_g]
          have h_diff : birkhoffAverage ℝ T f n x - φ x =
              birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x -
                μ[r | MeasurableSpace.invariants T] x := by
            rw [hAn_f, hφx]; ring
          have hr_n : |birkhoffAverage ℝ T r n x| ≤ ε / 3 := hnot1 n hn1
          calc |birkhoffAverage ℝ T f n x - φ x|
              = |(birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x) -
                  μ[r | MeasurableSpace.invariants T] x| := by rw [h_diff]
            _ ≤ |birkhoffAverage ℝ T cob n x + birkhoffAverage ℝ T r n x| +
                  |μ[r | MeasurableSpace.invariants T] x| := abs_sub _ _
            _ ≤ |birkhoffAverage ℝ T cob n x| + |birkhoffAverage ℝ T r n x| +
                  |μ[r | MeasurableSpace.invariants T] x| := by
                gcongr; exact abs_add_le _ _
            _ < ε / 3 + ε / 3 + ε / 3 := by linarith
            _ = ε := by ring
        refine (not_frequently.mpr ?_) hx
        filter_upwards [h_ev_lt] with n hn using not_le.mpr hn
    have hE₁_bound : μ.real E₁ ≤ η / 2 := by
      have hw := hT.mul_measureReal_abs_birkhoffAverage_gt_le_integral_abs hr_int
        (c := ε / 3) (by positivity)
      exact le_of_mul_le_mul_left (hw.trans h_rem_lt.le) (by positivity)
    have hE₂_bound : μ.real E₂ ≤ η / 2 := by
      have hm := mul_measureReal_le_integral_of_nonneg (μ := μ)
        (integrable_condExp (m := MeasurableSpace.invariants T) (f := r)).abs
        (fun x ↦ abs_nonneg _) (ε := ε / 3) (by positivity)
      have h_ce_le : ∫ x, |μ[r | MeasurableSpace.invariants T] x| ∂μ ≤ ∫ x, |r x| ∂μ :=
        integral_abs_condExp_le r
      exact le_of_mul_le_mul_left (hm.trans (h_ce_le.trans h_rem_lt.le)) (by positivity)
    have hN₀_real : μ.real N₀ = 0 := by simp [measureReal_def, hN₀_zero]
    calc μ.real B
        ≤ μ.real (N₀ ∪ (E₁ ∪ E₂)) := measureReal_mono hB_sub (h₂ := measure_ne_top μ _)
      _ ≤ μ.real N₀ + μ.real (E₁ ∪ E₂) := measureReal_union_le _ _
      _ ≤ 0 + (μ.real E₁ + μ.real E₂) := by
          rw [hN₀_real]; gcongr; exact measureReal_union_le _ _
      _ ≤ η / 2 + η / 2 := by linarith
      _ = η := by ring
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB_real_zero
  exact hB_real_zero.resolve_right (measure_ne_top μ B)

private lemma condExp_invariants_ae_eq_average (hT : Ergodic T μ) {f : X → ℝ} :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] const X (⨍ y, f y ∂μ) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [EventuallyEq, ae_zero]
  · have hsm : StronglyMeasurable[MeasurableSpace.invariants T]
        (μ[f | MeasurableSpace.invariants T]) := stronglyMeasurable_condExp
    have hinv : (μ[f | MeasurableSpace.invariants T]) ∘ T = μ[f | MeasurableSpace.invariants T] :=
      MeasurableSpace.comp_eq_of_measurable_invariants hsm.measurable
    have haesm : AEStronglyMeasurable (μ[f | MeasurableSpace.invariants T]) μ :=
      (hsm.mono (MeasurableSpace.invariants_le T)).aestronglyMeasurable
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae haesm (EventuallyEq.of_eq hinv)
    have hint_eq : ∫ y, f y ∂μ = μ.real univ * c := by
      calc ∫ y, f y ∂μ
          = ∫ y, (μ[f | MeasurableSpace.invariants T]) y ∂μ :=
            (integral_condExp (MeasurableSpace.invariants_le T)).symm
        _ = ∫ y, c ∂μ := integral_congr_ae hc
        _ = μ.real univ * c := by rw [integral_const, smul_eq_mul]
    have hμ_pos : μ.real univ ≠ 0 := by
      rw [Ne, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨NeZero.ne _, measure_ne_top μ univ⟩
    rwa [show c = ⨍ y, f y ∂μ by
      rw [average_eq, smul_eq_mul, hint_eq, inv_mul_cancel_left₀ hμ_pos]] at hc

/-- **Birkhoff's Pointwise Ergodic Theorem (Ergodic Finite-Measure Form)**: for an ergodic
measure-preserving transformation $T$ of a finite measure space $(X, \mathcal{B}, \mu)$ and an
integrable observable $f : X \to \mathbb{R}$, the Birkhoff time averages $A_n f(x)$ converge
$\mu$-almost everywhere to the space average $\fint_X f\,d\mu$. -/
theorem _root_.Ergodic.ae_tendsto_birkhoffAverage_average (hT : Ergodic T μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (⨍ y, f y ∂μ)) := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hf,
    condExp_invariants_ae_eq_average hT (f := f)] with x hx hce
  rwa [hce, const_apply] at hx

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure μ]

/-- **Birkhoff's Pointwise Ergodic Theorem (Probability-Space Form)**: for an ergodic
transformation $T$ of a probability space $(X, \mathcal{B}, \mu)$ and an integrable observable
$f : X \to \mathbb{R}$, the Birkhoff time averages $A_n f(x)$ converge $\mu$-almost everywhere to
$\int_X f\,d\mu$. -/
theorem _root_.Ergodic.ae_tendsto_birkhoffAverage_integral (hT : Ergodic T μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  simpa only [average_eq_integral] using hT.ae_tendsto_birkhoffAverage_average hf

/-- **Asymptotic Occupation Frequency for Ergodic Probability Systems**: for an ergodic
transformation $T$ of a probability space $(X, \mathcal{B}, \mu)$ and a measurable event
$A \subseteq X$, the empirical visit frequencies
$\frac{1}{n} \sum_{k=0}^{n-1} \mathbf{1}_A(T^k x)$ converge $\mu$-almost everywhere to
$\mu(A) \in \mathbb{R}$. -/
theorem _root_.Ergodic.ae_tendsto_birkhoffAverage_indicator_prob (hT : Ergodic T μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T (A.indicator 1) n x) atTop (𝓝 (μ.real A)) := by
  have hint : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have h_eq : ∫ y, A.indicator (1 : X → ℝ) y ∂μ = μ.real A := by
    rw [integral_indicator hA]; change ∫ y in A, (1 : ℝ) ∂μ = μ.real A
    rw [setIntegral_const, smul_eq_mul, mul_one]
  simpa only [h_eq] using hT.ae_tendsto_birkhoffAverage_integral hint

end ProbabilityMeasure

end BirkhoffPointwiseErgodic

section SeparationWitnesses

section SwapAndConstant

variable {X : Type*}

/-- The involution on $X$ exchanging $x_0 \leftrightarrow x_1$ and fixing
$X \setminus \{x_0, x_1\}$, witnessing nontrivial separation of `maximalExceedanceSet`. -/
noncomputable def swapExceedanceMap (x₀ x₁ : X) : X → X := by
  classical exact ⇑(Equiv.swap x₀ x₁)

/-- Definitional characterization of `MeasureTheory.swapExceedanceMap` in terms of `Equiv.swap`. -/
lemma swapExceedanceMap_def [DecidableEq X] (x₀ x₁ : X) :
    swapExceedanceMap x₀ x₁ = ⇑(Equiv.swap x₀ x₁) := by
  ext x; simp only [swapExceedanceMap, Equiv.swap_apply_def]; split_ifs <;> rfl

/-- `swapExceedanceMap x₀ x₁` sends $x_0$ to $x_1$. -/
@[simp, grind =]
lemma swapExceedanceMap_apply_left (x₀ x₁ : X) : swapExceedanceMap x₀ x₁ x₀ = x₁ := by
  classical simp [swapExceedanceMap]

/-- `swapExceedanceMap x₀ x₁` sends $x_1$ to $x_0$. -/
@[simp, grind =]
lemma swapExceedanceMap_apply_right (x₀ x₁ : X) : swapExceedanceMap x₀ x₁ x₁ = x₀ := by
  classical simp [swapExceedanceMap]

/-- `swapExceedanceMap x₀ x₁` fixes every point outside $\{x_0, x_1\}$. -/
lemma swapExceedanceMap_apply_of_ne {x₀ x₁ x : X} (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) :
    swapExceedanceMap x₀ x₁ x = x := by
  classical exact Equiv.swap_apply_of_ne_of_ne hx₀ hx₁

/-- The real-valued observable on $X$ taking value $1$ at $x_0$, $-2$ at $x_1$ (for $x_1 \ne x_0$),
and $-1$ outside $\{x_0, x_1\}$. -/
noncomputable def swapExceedanceObs (x₀ x₁ : X) (x : X) : ℝ := by
  classical exact if x = x₀ then 1 else if x = x₁ then -2 else -1

/-- Definitional characterization of `MeasureTheory.swapExceedanceObs`. -/
lemma swapExceedanceObs_def [DecidableEq X] (x₀ x₁ x : X) :
    swapExceedanceObs x₀ x₁ x = if x = x₀ then 1 else if x = x₁ then -2 else -1 := by
  simp only [swapExceedanceObs]; split_ifs <;> rfl

/-- At $x_0$, `swapExceedanceObs x₀ x₁` takes value $1$. -/
@[simp, grind =]
lemma swapExceedanceObs_apply_left (x₀ x₁ : X) : swapExceedanceObs x₀ x₁ x₀ = 1 := by
  classical simp [swapExceedanceObs]

/-- For $x_0 \ne x_1$, `swapExceedanceObs x₀ x₁` takes value $-2$ at $x_1$. -/
lemma swapExceedanceObs_apply_right {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    swapExceedanceObs x₀ x₁ x₁ = -2 := by
  classical simp [swapExceedanceObs, hne.symm]

/-- Outside $\{x_0, x_1\}$, `swapExceedanceObs x₀ x₁` takes value $-1$. -/
lemma swapExceedanceObs_apply_of_ne {x₀ x₁ x : X} (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) :
    swapExceedanceObs x₀ x₁ x = -1 := by
  classical simp [swapExceedanceObs, hx₀, hx₁]

private lemma iterate_two_mul_swapExceedanceMap (x₀ x₁ : X) (k : ℕ) :
    ((swapExceedanceMap x₀ x₁)^[2 * k]) x₁ = x₁ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : ((swapExceedanceMap x₀ x₁)^[2]) x₁ = x₁ := by simp [Function.iterate_succ_apply']
    rw [Nat.mul_succ, Function.iterate_add_apply, h2, ih]

private lemma birkhoffSum_swapExceedance_even {x₀ x₁ : X} (hne : x₀ ≠ x₁) (m : ℕ) :
    birkhoffSum (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) (2 * m) x₁ = -(m : ℝ) := by
  induction m with
  | zero => simp [birkhoffSum_zero_apply]
  | succ m ih =>
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih,
      iterate_two_mul_swapExceedanceMap x₀ x₁ m,
      birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one,
      swapExceedanceMap_apply_right, swapExceedanceObs_apply_right hne,
      swapExceedanceObs_apply_left]
    push_cast; ring

/-- Under `swapExceedanceMap x₀ x₁` and `swapExceedanceObs x₀ x₁`, the point $x_0$ belongs to
`maximalExceedanceSet` (witnessed at $n = 1$ where $S_1 f(x_0) = 1 > 0$). -/
theorem mem_maximalExceedanceSet_swapExceedance (x₀ x₁ : X) :
    x₀ ∈ maximalExceedanceSet (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) :=
  ⟨1, le_rfl, by simp [birkhoffSum_one_apply]⟩

/-- For distinct points $x_0 \ne x_1$ in $X$, the point $x_1$ does not belong to
`maximalExceedanceSet (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁)` because every
positive-length Birkhoff sum along its alternating orbit is strictly negative. -/
theorem notMem_maximalExceedanceSet_swapExceedance {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    x₁ ∉ maximalExceedanceSet (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) := by
  rintro ⟨n, hn1, hpos⟩
  have hneg : birkhoffSum (swapExceedanceMap x₀ x₁) (swapExceedanceObs x₀ x₁) n x₁ < 0 := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rw [birkhoffSum_swapExceedance_even hne m]
      linarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm1]
    · rw [birkhoffSum_succ_apply, birkhoffSum_swapExceedance_even hne m,
        iterate_two_mul_swapExceedanceMap x₀ x₁ m, swapExceedanceObs_apply_right hne]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith

/-- For the constant observable $f_+ \equiv 1$ under any self-map $T : X \to X$, the maximal
exceedance set equals `Set.univ`. -/
@[simp, grind =]
theorem maximalExceedanceSet_const_one (T : X → X) :
    maximalExceedanceSet T (fun _ ↦ (1 : ℝ)) = Set.univ := by
  ext x; simp only [mem_maximalExceedanceSet_iff, mem_univ, iff_true]
  exact ⟨1, le_rfl, by simp [birkhoffSum_one_apply]⟩

/-- For the constant observable $f_- \equiv -1$ under any self-map $T : X \to X$, the maximal
exceedance set is empty. -/
@[simp, grind =]
theorem maximalExceedanceSet_const_neg_one (T : X → X) :
    maximalExceedanceSet T (fun _ ↦ (-1 : ℝ)) = ∅ := by
  ext x; simp only [mem_maximalExceedanceSet_iff, mem_empty_iff_false, iff_false, not_exists,
    not_and]; intro n hn1
  have hconst : ((fun _ : X ↦ (-1 : ℝ)) ∘ T) = fun _ : X ↦ (-1 : ℝ) := rfl
  rw [birkhoffSum_apply_of_comp_eq hconst n x, nsmul_eq_mul]
  linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn1]

end SwapAndConstant

private lemma iterate_int_sub_one (k : ℕ) (z : ℤ) :
    ((fun w : ℤ ↦ w - 1)^[k]) z = z - k := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; push_cast; ring

/-- Positive separation witness on $\mathbb{Z}$: under the unit backward shift $z \mapsto z - 1$
and observable $z \mapsto (z : \mathbb{R})$, the point $1 \in \mathbb{Z}$ belongs to
`maximalExceedanceSet` (attained at $n = 1$). -/
theorem mem_maximalExceedanceSet_int_sub_one :
    (1 : ℤ) ∈ maximalExceedanceSet (fun z : ℤ ↦ z - 1) (fun z : ℤ ↦ (z : ℝ)) :=
  ⟨1, le_rfl, by simp [birkhoffSum_one_apply]⟩

/-- Negative separation witness on $\mathbb{Z}$: under the unit backward shift $z \mapsto z - 1$
and observable $z \mapsto (z : \mathbb{R})$, the point $0 \in \mathbb{Z}$ does not belong to
`maximalExceedanceSet` since its forward orbit stays nonpositive. -/
theorem notMem_maximalExceedanceSet_int_sub_one :
    (0 : ℤ) ∉ maximalExceedanceSet (fun z : ℤ ↦ z - 1) (fun z : ℤ ↦ (z : ℝ)) := by
  rintro ⟨n, -, hn⟩
  have hle : birkhoffSum (fun z : ℤ ↦ z - 1) (fun z : ℤ ↦ (z : ℝ)) n 0 ≤ 0 := by
    clear hn; induction n with
    | zero => simp [birkhoffSum_zero_apply]
    | succ k ih =>
      rw [birkhoffSum_succ_apply, iterate_int_sub_one]
      linarith [show ((0 - (k : ℤ) : ℤ) : ℝ) ≤ 0 by simp]
  linarith

/-- Nontrivial positive existential witness for `maximalExceedanceSet` on $\mathbb{Z}$. -/
theorem exists_nontrivial_mem_maximalExceedanceSet :
    ∃ (T : ℤ → ℤ) (f : ℤ → ℝ) (x : ℤ), Nontrivial ℤ ∧ x ∈ maximalExceedanceSet T f :=
  ⟨fun z ↦ z - 1, fun z ↦ (z : ℝ), 1, inferInstance, mem_maximalExceedanceSet_int_sub_one⟩

/-- Nontrivial negative existential witness for `maximalExceedanceSet` on $\mathbb{Z}$. -/
theorem exists_nontrivial_notMem_maximalExceedanceSet :
    ∃ (T : ℤ → ℤ) (f : ℤ → ℝ) (x : ℤ), Nontrivial ℤ ∧ x ∉ maximalExceedanceSet T f :=
  ⟨fun z ↦ z - 1, fun z ↦ (z : ℝ), 0, inferInstance, notMem_maximalExceedanceSet_int_sub_one⟩

end SeparationWitnesses

end MeasureTheory
