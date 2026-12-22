/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Poisson Tail Bounds, Normal Limit, and Tauberian Compactness Bridge

Poisson cumulative tail Chebyshev bounds, discrete total-variation sublevel-set representation,
canonical piecewise-linear interpolation (`PaperLib.ProbabilityTheory.natLinInterp`) and interval
clamping (`PaperLib.ProbabilityTheory.linInterpClamp`), Gaussian shift convolution injectivity on
bounded continuous functions via moment generating functions, the standardized Poisson-to-Gaussian
convergence-in-distribution limit, and Arzelà–Ascoli diagonal subsequence extraction on compact
subsets of $\mathbb{R}$, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.poissonMeasure_Iio_real_eq_sum`,
  `PaperLib.ProbabilityTheory.poissonMeasure_Iio_real_le_chebyshev`,
  `PaperLib.ProbabilityTheory.poissonMeasure_abs_sub_ge_le`: Poisson lower-tail and Chebyshev
  bounds.
* `PaperLib.ProbabilityTheory.tvDistVec_eq_sum_filter_le`,
  `PaperLib.ProbabilityTheory.integral_abs_le_add_indicator_nat`: total-variation sublevel-set
  sum identity and integral truncation bound on $\mathbb{N}$.
* `PaperLib.ProbabilityTheory.natLinInterp`, `PaperLib.ProbabilityTheory.natLinInterp_def`,
  `PaperLib.ProbabilityTheory.natLinInterp_of_nonpos`,
  `PaperLib.ProbabilityTheory.natLinInterp_natCast`,
  `PaperLib.ProbabilityTheory.abs_natLinInterp_le`,
  `PaperLib.ProbabilityTheory.lipschitzOnWith_natLinInterp_Icc`,
  `PaperLib.ProbabilityTheory.lipschitzWith_natLinInterp`: canonical piecewise-linear extension
  of discrete sequences `ℕ → ℝ`.
* `PaperLib.ProbabilityTheory.linInterpClamp`, `PaperLib.ProbabilityTheory.linInterpClamp_def`,
  `PaperLib.ProbabilityTheory.abs_linInterpClamp_le`,
  `PaperLib.ProbabilityTheory.linInterpClamp_eq_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.lipschitzWith_linInterpClamp`: horizontally and vertically clamped
  piecewise-linear interpolation on `[a, b]` and `[-M, M]`.
* `PaperLib.ProbabilityTheory.gaussianPDFReal_shift_integral_eq_zero_implies_zero`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_poisson_standardize`,
  `PaperLib.ProbabilityTheory.exists_subseq_tendstoUniformlyOn_isCompact`,
  `PaperLib.ProbabilityTheory.exists_subseq_tendstoUniformlyOn_Icc`: Gaussian convolution
  injectivity, standardized Poisson central limit theorem, and compact-set / compact-interval
  diagonal subsequence extraction.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
  Society, Providence, RI, 2017 (`doi:10.1090/mbk/107`).
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, New York, 1999
  (`doi:10.1002/9780470316962`).
* G.-Y. Chen and L. Saloff-Coste, *Comparison of cutoffs between lazy walks and Markovian
  semigroups*, J. Appl. Probab. **50** (2013), no. 4, 943–959 (`doi:10.1239/jap/1389370092`).
* Kazuki Okamura, *Cutoff on non-negatively curved chains without symmetric support condition*,
  arXiv:2609.28518 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Poisson tail bounds and discrete sublevel integral estimates -/

section PoissonTailAndTV

/-- Real lower-tail probability `(poissonMeasure ⟨u, hu⟩).real {m | m < N}` equals the finite
Poisson partial sum $\sum_{m < N} e^{-u} u^m / m!$. -/
theorem poissonMeasure_Iio_real_eq_sum (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    (poissonMeasure ⟨u, hu⟩).real {m : ℕ | m < N} =
      ∑ m ∈ Finset.range N, Real.exp (-u) * (u ^ m / (m.factorial : ℝ)) := by
  have haux (r : ℝ≥0) : (poissonMeasure r).real {m : ℕ | m < N} =
      ∑ m ∈ Finset.range N, Real.exp (-(r : ℝ)) * ((r : ℝ) ^ m / (m.factorial : ℝ)) := by
    have hset : ({m : ℕ | m < N} : Set ℕ) = ⋃ m ∈ Finset.range N, ({m} : Set ℕ) := by
      ext m; simp
    rw [measureReal_def, hset, measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun m _ ↦ MeasurableSet.singleton m)]
    rw [ENNReal.toReal_sum fun m _ ↦ measure_ne_top _ _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (poissonMeasure r).real {m} = Real.exp (-(r : ℝ)) * ((r : ℝ) ^ m / (m.factorial : ℝ))
    rw [poissonMeasure_real_singleton]
    ring
  exact haux ⟨u, hu⟩

/-- Chebyshev lower-tail bound for the Poisson distribution: when $0 \le u$ and $N < u$,
`(poissonMeasure ⟨u, hu⟩).real {m | m < N} ≤ u / (u - N) ^ 2`. -/
theorem poissonMeasure_Iio_real_le_chebyshev {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : (N : ℝ) < u) :
    (poissonMeasure ⟨u, hu⟩).real {m : ℕ | m < N} ≤ u / (u - N) ^ 2 := by
  let r : ℝ≥0 := ⟨u, hu⟩
  let X : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hmem2 : MemLp X 2 (poissonMeasure r) := by
    have hmap := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mp hmap
  have hmean : (poissonMeasure r)[X] = u := TauCeti.Probability.integral_natCast_poissonMeasure r
  have hvar : variance X (poissonMeasure r) = u :=
    TauCeti.Probability.variance_natCast_poissonMeasure r
  have hc : 0 < u - N := sub_pos.mpr hN
  have hsub : {m : ℕ | m < N} ⊆ {m : ℕ | u - N ≤ |X m - (poissonMeasure r)[X]|} := by
    intro m hm
    rw [Set.mem_ofPred_eq, hmean]
    have hm' : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm
    have hlt : X m - u < 0 := by dsimp only [X]; linarith
    rw [abs_of_neg hlt]
    dsimp only [X]
    linarith
  have hcheb := meas_ge_le_variance_div_sq hmem2 hc
  rw [hvar] at hcheb
  calc (poissonMeasure r).real {m : ℕ | m < N}
      ≤ (poissonMeasure r).real {m : ℕ | u - N ≤ |X m - (poissonMeasure r)[X]|} :=
        measureReal_mono hsub
    _ ≤ (ENNReal.ofReal (u / (u - N) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hcheb
    _ = u / (u - N) ^ 2 := ENNReal.toReal_ofReal (by positivity)

/-- Two-sided Chebyshev deviation bound for the Poisson distribution: for `0 ≤ u` and `0 < c`,
`(poissonMeasure ⟨u, hu⟩).real {m | c ≤ |(m : ℝ) - u|} ≤ u / c ^ 2`. -/
theorem poissonMeasure_abs_sub_ge_le {u : ℝ} (hu : 0 ≤ u) {c : ℝ} (hc : 0 < c) :
    (poissonMeasure ⟨u, hu⟩).real {m : ℕ | c ≤ |(m : ℝ) - u|} ≤ u / c ^ 2 := by
  let r : ℝ≥0 := ⟨u, hu⟩
  let X : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hmem2 : MemLp X 2 (poissonMeasure r) := by
    have hmap := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mp hmap
  have hmean : (poissonMeasure r)[X] = u := TauCeti.Probability.integral_natCast_poissonMeasure r
  have hvar : variance X (poissonMeasure r) = u :=
    TauCeti.Probability.variance_natCast_poissonMeasure r
  have hcheb := meas_ge_le_variance_div_sq hmem2 hc
  rw [hmean, hvar] at hcheb
  calc (poissonMeasure r).real {m : ℕ | c ≤ |X m - u|}
      ≤ (ENNReal.ofReal (u / c ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hcheb
    _ = u / c ^ 2 := ENNReal.toReal_ofReal (by positivity)

/-- Sublevel-set representation of `tvDistVec μ ν` when `∑ x, μ x = ∑ x, ν x`:
`tvDistVec μ ν = ∑ x ∈ univ.filter (fun x ↦ ν x ≤ μ x), (μ x - ν x)`. -/
theorem tvDistVec_eq_sum_filter_le {α : Type*} [Fintype α]
    {μ ν : α → ℝ} (heq : ∑ x : α, μ x = ∑ x : α, ν x) :
    tvDistVec μ ν = ∑ x ∈ Finset.univ.filter (fun x ↦ ν x ≤ μ x), (μ x - ν x) := by
  classical
  set A : Finset α := Finset.univ.filter (fun x ↦ ν x ≤ μ x)
  have hpos : ∑ x ∈ A, |μ x - ν x| = ∑ x ∈ A, (μ x - ν x) :=
    Finset.sum_congr rfl fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
  have hneg : ∑ x ∈ Aᶜ, |μ x - ν x| = -∑ x ∈ Aᶜ, (μ x - ν x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx ↦
      abs_of_neg (sub_neg.mpr (not_le.mp fun h ↦
        (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)))
  have hzero : ∑ x : α, (μ x - ν x) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  have hsum : ∑ x : α, |μ x - ν x| = 2 * ∑ x ∈ A, (μ x - ν x) := by
    rw [← Finset.sum_add_sum_compl A (fun x ↦ |μ x - ν x|), hpos, hneg]
    linarith [Finset.sum_add_sum_compl A (fun x ↦ μ x - ν x)]
  rw [tvDistVec_apply, hsum]
  ring

/-- Expectation bound for a function `h : ℕ → ℝ` satisfying `|h m| ≤ a + 1_S(m) * b` with
respect to a probability measure `μ` on `ℕ`. -/
theorem integral_abs_le_add_indicator_nat (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {h : ℕ → ℝ} {a b : ℝ} (S : Set ℕ)
    (hh_le : ∀ m, |h m| ≤ a + S.indicator (fun _ ↦ b) m) :
    |∫ m : ℕ, h m ∂μ| ≤ a + b * μ.real S := by
  have hh_bdd : ∀ m, ‖h m‖ ≤ a + |b| := fun m ↦ by
    rw [Real.norm_eq_abs]
    refine (hh_le m).trans (add_le_add_right ?_ a)
    by_cases hm : m ∈ S
    · simp [hm, le_abs_self]
    · simp [hm, abs_nonneg]
  have hh_int : Integrable h μ :=
    Integrable.of_bound (measurable_of_countable h).aestronglyMeasurable (a + |b|)
      (ae_of_all _ hh_bdd)
  have hS_meas : MeasurableSet S := .of_discrete
  have hind_int : Integrable (fun m ↦ S.indicator (fun _ ↦ b) m) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable |b|
      (ae_of_all _ fun m ↦ by by_cases hm : m ∈ S <;> simp [hm, Real.norm_eq_abs])
  have hrhs_int : Integrable (fun m ↦ a + S.indicator (fun _ ↦ b) m) μ :=
    (integrable_const a).add hind_int
  calc |∫ m : ℕ, h m ∂μ|
      ≤ ∫ m : ℕ, |h m| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
    _ ≤ ∫ m : ℕ, (a + S.indicator (fun _ ↦ b) m) ∂μ :=
        integral_mono hh_int.norm hrhs_int hh_le
    _ = (∫ _ : ℕ, a ∂μ) + ∫ m : ℕ, S.indicator (fun _ ↦ b) m ∂μ :=
        integral_add (integrable_const a) hind_int
    _ = a + b * μ.real S := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
          integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm b (μ.real S)]

end PoissonTailAndTV

/-! ### 2. Piecewise-linear interpolation, clamping, and Gaussian–Poisson bridge -/

section LinInterpAndTauberian

/-- Canonical piecewise-linear interpolation of a sequence `f : ℕ → ℝ` on `[0, ∞)`, extended
constantly by `f 0` on `(-∞, 0]`. -/
def natLinInterp (f : ℕ → ℝ) (u : ℝ) : ℝ :=
  let v := max 0 u
  let j := ⌊v⌋₊
  let θ := v - (j : ℝ)
  (1 - θ) * f j + θ * f (j + 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.natLinInterp`. -/
lemma natLinInterp_def (f : ℕ → ℝ) (u : ℝ) :
    natLinInterp f u =
      let v := max 0 u
      let j := ⌊v⌋₊
      let θ := v - (j : ℝ)
      (1 - θ) * f j + θ * f (j + 1) := by rfl

/-- On `(-∞, 0]`, `PaperLib.ProbabilityTheory.natLinInterp f` equals `f 0`. -/
theorem natLinInterp_of_nonpos {f : ℕ → ℝ} {u : ℝ} (hu : u ≤ 0) :
    natLinInterp f u = f 0 := by
  dsimp only [natLinInterp]
  rw [max_eq_left hu, Nat.floor_zero]
  norm_num

/-- Node evaluation of `PaperLib.ProbabilityTheory.natLinInterp` at `m : ℕ`. -/
@[simp]
theorem natLinInterp_natCast (f : ℕ → ℝ) (m : ℕ) :
    natLinInterp f m = f m := by
  dsimp only [natLinInterp]
  rw [max_eq_right (Nat.cast_nonneg m), Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul,
    add_zero]

/-- Uniform bound for `PaperLib.ProbabilityTheory.natLinInterp f` whenever `|f m| ≤ M` for all
`m : ℕ`. -/
theorem abs_natLinInterp_le {f : ℕ → ℝ} {M : ℝ} (hf : ∀ m, |f m| ≤ M) (u : ℝ) :
    |natLinInterp f u| ≤ M := by
  dsimp only [natLinInterp]
  set v := max 0 u
  set j := ⌊v⌋₊
  set θ := v - (j : ℝ)
  have hv : 0 ≤ v := le_max_left 0 u
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hv)
  have hθ₁ : θ ≤ 1 := by
    have hlt := Nat.lt_floor_add_one v
    dsimp only [θ, j]
    linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  calc |(1 - θ) * f j + θ * f (j + 1)|
      ≤ |(1 - θ) * f j| + |θ * f (j + 1)| := abs_add_le _ _
    _ = (1 - θ) * |f j| + θ * |f (j + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ₀]
    _ ≤ (1 - θ) * M + θ * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hf j) h1θ)
          (mul_le_mul_of_nonneg_left (hf (j + 1)) hθ₀)
    _ = M := by ring

private lemma lipschitzWith_piecewise_nat {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ j, |f (j + 1) - f j| ≤ C) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |((1 - (u - (⌊u⌋₊ : ℝ))) * f ⌊u⌋₊ + (u - (⌊u⌋₊ : ℝ)) * f (⌊u⌋₊ + 1)) -
      ((1 - (v - (⌊v⌋₊ : ℝ))) * f ⌊v⌋₊ + (v - (⌊v⌋₊ : ℝ)) * f (⌊v⌋₊ + 1))| ≤ C * |u - v| := by
  let g : ℝ → ℝ := fun x ↦ (1 - (x - (⌊x⌋₊ : ℝ))) * f ⌊x⌋₊ + (x - (⌊x⌋₊ : ℝ)) * f (⌊x⌋₊ + 1)
  have hg_step : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |g y - g x| ≤ C * (y - x) := by
    intro x y hx hxy
    have hsame : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ⌊a⌋₊ = ⌊b⌋₊ → |g b - g a| ≤ C * (b - a) := by
      intro a b ha hab heq
      have hdiff : g b - g a = (b - a) * (f (⌊a⌋₊ + 1) - f ⌊a⌋₊) := by
        dsimp only [g]; rw [heq]; ring
      rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_le_mul_of_nonneg_left (hf ⌊a⌋₊) (sub_nonneg.mpr hab)).trans_eq (mul_comm _ _)
    have hind : ∀ d : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → ⌊b⌋₊ = ⌊a⌋₊ + d →
        |g b - g a| ≤ C * (b - a) := by
      intro d
      induction d with
      | zero =>
        intro a b ha hab h0
        exact hsame a b ha hab (by omega)
      | succ d ih =>
        intro a b ha hab hd
        let m : ℕ := ⌊a⌋₊ + 1
        have ham : a ≤ (m : ℝ) := by exact_mod_cast (Nat.lt_floor_add_one a).le
        have hmb : (m : ℝ) ≤ b := by
          have : m ≤ ⌊b⌋₊ := by omega
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le (ha.trans hab))
        have h1 : |g (m : ℝ) - g a| ≤ C * ((m : ℝ) - a) := by
          have hdiff : g (m : ℝ) - g a = ((m : ℝ) - a) * (f (⌊a⌋₊ + 1) - f ⌊a⌋₊) := by
            dsimp only [g]; rw [Nat.floor_natCast]; push_cast [m]; ring
          rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr ham)]
          exact (mul_le_mul_of_nonneg_left (hf ⌊a⌋₊) (sub_nonneg.mpr ham)).trans_eq (mul_comm _ _)
        have h2 : |g b - g (m : ℝ)| ≤ C * (b - (m : ℝ)) := by
          refine ih (m : ℝ) b (Nat.cast_nonneg _) hmb ?_
          rw [Nat.floor_natCast]; omega
        calc |g b - g a| = |(g b - g (m : ℝ)) + (g (m : ℝ) - g a)| := by ring_nf
          _ ≤ |g b - g (m : ℝ)| + |g (m : ℝ) - g a| := abs_add_le _ _
          _ ≤ C * (b - (m : ℝ)) + C * ((m : ℝ) - a) := add_le_add h2 h1
          _ = C * (b - a) := by ring
    exact hind (⌊y⌋₊ - ⌊x⌋₊) x y hx hxy (Nat.add_sub_of_le (Nat.floor_mono hxy)).symm
  rcases le_total u v with huv | hvu
  · change |g u - g v| ≤ C * |u - v|
    rw [abs_sub_comm (g u), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hg_step u v hu huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hg_step v u hv hvu

/-- Global `L`-Lipschitz bound for `PaperLib.ProbabilityTheory.natLinInterp f` whenever
`|f (j + 1) - f j| ≤ L` for all `j : ℕ`. -/
theorem lipschitzWith_natLinInterp {L : ℝ} (hL : 0 ≤ L) (f : ℕ → ℝ)
    (hf_step : ∀ j : ℕ, |f (j + 1) - f j| ≤ L) :
    LipschitzWith ⟨L, hL⟩ (natLinInterp f) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.dist_eq]
  have hmax : |max (0 : ℝ) u₁ - max 0 u₂| ≤ |u₁ - u₂| := by
    simpa [Real.dist_eq] using (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul u₁ u₂
  have hpiece := lipschitzWith_piecewise_nat hf_step
    (max 0 u₁) (max 0 u₂) (le_max_left 0 u₁) (le_max_left 0 u₂)
  exact hpiece.trans (mul_le_mul_of_nonneg_left hmax hL)

/-- Local `L`-Lipschitz bound for `PaperLib.ProbabilityTheory.natLinInterp f` on `Set.Icc a b`
whenever `|f (j + 1) - f j| ≤ L` for all `j : ℕ` with `a < (j : ℝ) + 1` and `(j : ℝ) < b`. -/
theorem lipschitzOnWith_natLinInterp_Icc {L : ℝ} (hL : 0 ≤ L) (f : ℕ → ℝ) (a b : ℝ)
    (hf_step : ∀ j : ℕ, a < (j : ℝ) + 1 → (j : ℝ) < b → |f (j + 1) - f j| ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ (natLinInterp f) (Set.Icc a b) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
  rcases le_or_gt b 0 with hb0 | hb0
  · rw [natLinInterp_of_nonpos (hu.2.trans hb0), natLinInterp_of_nonpos (hv.2.trans hb0),
      dist_self]
    exact mul_nonneg hL dist_nonneg
  · let lo : ℕ := ⌊max 0 a⌋₊
    let hi : ℕ := ⌈b⌉₊
    have hlo_le : lo ≤ hi := by
      have hab : a ≤ b := hu.1.trans hu.2
      have ha' : max 0 a ≤ b := max_le hb0.le hab
      have h1 : (lo : ℝ) ≤ max 0 a := Nat.floor_le (le_max_left 0 a)
      have h2 : b ≤ (hi : ℝ) := Nat.le_ceil b
      exact_mod_cast (h1.trans ha' |>.trans h2)
    let f' : ℕ → ℝ := fun j ↦ f (min (max j lo) hi)
    have hf'_step : ∀ j : ℕ, |f' (j + 1) - f' j| ≤ L := by
      intro j
      by_cases h1 : j + 1 ≤ lo
      · have h0 : j ≤ lo := by omega
        simp [f', max_eq_right h1, max_eq_right h0, hL]
      · by_cases h2 : hi ≤ j
        · have h21 : hi ≤ j + 1 := by omega
          have hlo1 : lo ≤ j := le_trans hlo_le h2
          have hlo2 : lo ≤ j + 1 := le_trans hlo_le h21
          simp [f', max_eq_left hlo1, max_eq_left hlo2, min_eq_right h2, min_eq_right h21, hL]
        · have hlo_j : lo ≤ j := by omega
          have hlo_j1 : lo ≤ j + 1 := by omega
          have hj_hi : j < hi := by omega
          have hj1_hi : j + 1 ≤ hi := by omega
          have hmin_j : min (max j lo) hi = j := by rw [max_eq_left hlo_j, min_eq_left hj_hi.le]
          have hmin_j1 : min (max (j + 1) lo) hi = j + 1 := by
            rw [max_eq_left hlo_j1, min_eq_left hj1_hi]
          dsimp only [f']
          rw [hmin_j, hmin_j1]
          have ha_lt : a < (j : ℝ) + 1 := by
            have hlt_a : max 0 a < (lo : ℝ) + 1 := Nat.lt_floor_add_one (max 0 a)
            have hlo_r : (lo : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlo_j
            have ha_le : a ≤ max 0 a := le_max_right 0 a
            linarith
          have hj_lt_b : (j : ℝ) < b := Nat.lt_ceil.mp hj_hi
          exact hf_step j ha_lt hj_lt_b
    have heq_f' : ∀ x ∈ Set.Icc a b, natLinInterp f x = natLinInterp f' x := by
      intro x hx
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [natLinInterp_of_nonpos hx0, natLinInterp_of_nonpos hx0]
        have hlo0 : lo = 0 := by
          have : a ≤ 0 := hx.1.trans hx0
          simp [lo, max_eq_left this]
        dsimp only [f']
        simp [hlo0]
      · have hlo_x : lo ≤ ⌊x⌋₊ := Nat.floor_mono (max_le hx0.le hx.1)
        by_cases hxb : ⌊x⌋₊ < hi
        · have hx1 : ⌊x⌋₊ + 1 ≤ hi := hxb
          dsimp only [natLinInterp]
          rw [max_eq_right hx0.le]
          have hf1 : f' ⌊x⌋₊ = f ⌊x⌋₊ := by
            dsimp only [f']
            rw [max_eq_left hlo_x, min_eq_left hxb.le]
          have hf2 : f' (⌊x⌋₊ + 1) = f (⌊x⌋₊ + 1) := by
            dsimp only [f']
            rw [max_eq_left (hlo_x.trans (Nat.le_succ _)), min_eq_left hx1]
          rw [hf1, hf2]
        · have hge_hi : (hi : ℝ) ≤ x :=
            (Nat.cast_le.mpr (not_lt.mp hxb)).trans (Nat.floor_le hx0.le)
          have hxb_eq : x = (hi : ℝ) :=
            le_antisymm (hx.2.trans (Nat.le_ceil b)) hge_hi
          rw [hxb_eq, natLinInterp_natCast, natLinInterp_natCast]
          dsimp only [f']
          rw [max_eq_left hlo_le, min_self hi]
    rw [heq_f' u hu, heq_f' v hv]
    exact (lipschitzWith_natLinInterp hL f' hf'_step).dist_le_mul u v

/-- Clamped piecewise-linear interpolation of `f : ℕ → ℝ`: clamps the argument horizontally to
`[a, b]`, applies `PaperLib.ProbabilityTheory.natLinInterp f`, and clamps the output vertically to
`[-M, M]`. -/
def linInterpClamp (f : ℕ → ℝ) (a b M u : ℝ) : ℝ :=
  max (-M) (min M (natLinInterp f (max a (min b u))))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.linInterpClamp`. -/
lemma linInterpClamp_def (f : ℕ → ℝ) (a b M u : ℝ) :
    linInterpClamp f a b M u = max (-M) (min M (natLinInterp f (max a (min b u)))) := by rfl

/-- Uniform `[-M, M]` bound for `PaperLib.ProbabilityTheory.linInterpClamp f a b M` whenever
`0 ≤ M`. -/
theorem abs_linInterpClamp_le (f : ℕ → ℝ) (a b : ℝ) {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    |linInterpClamp f a b M u| ≤ M := by
  dsimp only [linInterpClamp]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Exact node evaluation of `PaperLib.ProbabilityTheory.linInterpClamp` whenever `|f m| ≤ M`
and `(m : ℝ) ∈ Set.Icc a b`. -/
theorem linInterpClamp_eq_of_mem_Icc {f : ℕ → ℝ} {a b M : ℝ} {m : ℕ}
    (hf : |f m| ≤ M) (hm_lo : a ≤ m) (hm_hi : (m : ℝ) ≤ b) :
    linInterpClamp f a b M m = f m := by
  rw [linInterpClamp_def, min_eq_right hm_hi, max_eq_right hm_lo, natLinInterp_natCast]
  have hbm := abs_le.mp hf
  rw [min_eq_right hbm.2, max_eq_right hbm.1]

/-- Global `L`-Lipschitz bound for `PaperLib.ProbabilityTheory.linInterpClamp f a b M` whenever
`|f (j + 1) - f j| ≤ L` for all `j : ℕ` with `a < (j : ℝ) + 1` and `(j : ℝ) < b`. -/
theorem lipschitzWith_linInterpClamp {L : ℝ} (hL : 0 ≤ L) (f : ℕ → ℝ) (a b M : ℝ)
    (hf_step : ∀ j : ℕ, a < (j : ℝ) + 1 → (j : ℝ) < b → |f (j + 1) - f j| ≤ L) :
    LipschitzWith ⟨L, hL⟩ (linInterpClamp f a b M) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rcases le_or_gt b a with hba | hab
  · have hconst : ∀ u : ℝ, max a (min b u) = a :=
      fun u ↦ max_eq_left ((min_le_left b u).trans hba)
    simp only [linInterpClamp_def, hconst, dist_self]
    exact mul_nonneg hL dist_nonneg
  · have hclamp_v : LipschitzWith 1 (fun y : ℝ ↦ max (-M) (min M y)) := by
      simpa only [Function.comp_def, id_eq, one_mul] using
        (LipschitzWith.id.const_max (-M)).comp (LipschitzWith.id.const_min M)
    have hclamp_h : LipschitzWith 1 (fun u : ℝ ↦ max a (min b u)) := by
      simpa only [Function.comp_def, id_eq, one_mul] using
        (LipschitzWith.id.const_max a).comp (LipschitzWith.id.const_min b)
    have hmem : ∀ u : ℝ, max a (min b u) ∈ Set.Icc a b := fun u ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have h1 := hclamp_v.dist_le_mul
      (natLinInterp f (max a (min b u₁))) (natLinInterp f (max a (min b u₂)))
    have h2 := (lipschitzOnWith_iff_dist_le_mul.mp
      (lipschitzOnWith_natLinInterp_Icc hL f a b hf_step))
      _ (hmem u₁) _ (hmem u₂)
    have h3 := hclamp_h.dist_le_mul u₁ u₂
    simp only [NNReal.coe_one, one_mul] at h1 h3
    change dist (linInterpClamp f a b M u₁) (linInterpClamp f a b M u₂) ≤ L * dist u₁ u₂
    rw [linInterpClamp_def, linInterpClamp_def]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hL))

private lemma gaussianPDFReal_continuous (μ : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal μ v) := by
  simp only [gaussianPDFReal_def]
  fun_prop

/-- **Gaussian convolution injectivity on bounded continuous functions**: if $G \in C(\mathbb{R},
\mathbb{R})$ is bounded ($\exists M, \forall x, |G(x)| \le M$) and
$\int_\mathbb{R} G(z)\,\varphi(z - w)\,dz = 0$ for all $w \in \mathbb{R}$, where $\varphi$ is
the standard normal density, then $G(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem gaussianPDFReal_shift_integral_eq_zero_implies_zero (G : C(ℝ, ℝ))
    (hG_bdd : ∃ M : ℝ, ∀ x, |G x| ≤ M)
    (hint : ∀ w : ℝ, ∫ z : ℝ, G z * gaussianPDFReal 0 1 (z - w) = 0) :
    ∀ x : ℝ, G x = 0 := by
  obtain ⟨M, hM⟩ := hG_bdd
  let C : ℝ := 2 * max M 1
  have hC_pos : 0 < C := by positivity
  have hGC : ∀ z : ℝ, |G z / C| ≤ 1 / 2 := fun z ↦ by
    rw [abs_div, abs_of_pos hC_pos, div_le_iff₀ hC_pos]
    have hle : |G z| ≤ max M 1 := (hM z).trans (le_max_left M 1)
    dsimp only [C]
    linarith
  let p_pos : ℝ → ℝ := fun z ↦ (1 + G z / C) * gaussianPDFReal 0 1 z
  let p_neg : ℝ → ℝ := fun z ↦ (1 - G z / C) * gaussianPDFReal 0 1 z
  have hpos_nn : ∀ z, 0 ≤ p_pos z := fun z ↦
    mul_nonneg (by linarith [abs_le.mp (hGC z)]) (gaussianPDFReal_nonneg _ _ _)
  have hneg_nn : ∀ z, 0 ≤ p_neg z := fun z ↦
    mul_nonneg (by linarith [abs_le.mp (hGC z)]) (gaussianPDFReal_nonneg _ _ _)
  have hc_pos : Continuous p_pos :=
    (G.continuous.div_const C |>.const_add 1).mul (gaussianPDFReal_continuous 0 1)
  have hc_neg : Continuous p_neg :=
    (continuous_const.sub (G.continuous.div_const C)).mul (gaussianPDFReal_continuous 0 1)
  have hint_pos : Integrable p_pos volume := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul (3 / 2 : ℝ)).mono
      hc_pos.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hb := abs_le.mp (hGC z)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos_nn z), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right (by linarith) (gaussianPDFReal_nonneg _ _ _)
  have hint_neg : Integrable p_neg volume := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul (3 / 2 : ℝ)).mono
      hc_neg.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hb := abs_le.mp (hGC z)
    rw [Real.norm_eq_abs, abs_of_nonneg (hneg_nn z), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right (by linarith) (gaussianPDFReal_nonneg _ _ _)
  have hbase_exp (t : ℝ) :
      Integrable (fun z ↦ gaussianPDFReal 0 1 z * Real.exp (t * z)) volume := by
    have hi : Integrable (fun z ↦ Real.exp (t * z)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal t
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi
    refine hi.congr (ae_of_all _ fun z ↦ ?_)
    simp [gaussianPDF, mul_comm, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  have hmgf_pos (t : ℝ) : Integrable (fun z ↦ Real.exp (t * z) * p_pos z) volume := by
    refine ((hbase_exp t).const_mul (3 / 2 : ℝ)).mono
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hc_pos).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    have hb := abs_le.mp (hGC z)
    have hgnn : 0 ≤ gaussianPDFReal 0 1 z * Real.exp (t * z) :=
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpos_nn z)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hgnn)]
    have hmul : (1 + G z / C) * (gaussianPDFReal 0 1 z * Real.exp (t * z)) ≤
        (3 / 2 : ℝ) * (gaussianPDFReal 0 1 z * Real.exp (t * z)) :=
      mul_le_mul_of_nonneg_right (by linarith) hgnn
    dsimp only [p_pos]; linarith
  have hmgf_neg (t : ℝ) : Integrable (fun z ↦ Real.exp (t * z) * p_neg z) volume := by
    refine ((hbase_exp t).const_mul (3 / 2 : ℝ)).mono
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hc_neg).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    have hb := abs_le.mp (hGC z)
    have hgnn : 0 ≤ gaussianPDFReal 0 1 z * Real.exp (t * z) :=
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hneg_nn z)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hgnn)]
    have hmul : (1 - G z / C) * (gaussianPDFReal 0 1 z * Real.exp (t * z)) ≤
        (3 / 2 : ℝ) * (gaussianPDFReal 0 1 z * Real.exp (t * z)) :=
      mul_le_mul_of_nonneg_right (by linarith) hgnn
    dsimp only [p_neg]; linarith
  have hG_exp_zero (t : ℝ) :
      ∫ z : ℝ, Real.exp (t * z) * (G z * gaussianPDFReal 0 1 z) = 0 := by
    have hfactor : ∀ z : ℝ,
        Real.exp (t * z) * (G z * gaussianPDFReal 0 1 z) =
          Real.exp (t ^ 2 / 2) * (G z * gaussianPDFReal 0 1 (z - t)) := by
      intro z
      simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
      have hexp : Real.exp (t * z) * Real.exp (-z ^ 2 / 2) =
          Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (t * z) * (G z * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)))
          = (G z * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.exp (t * z) * Real.exp (-z ^ 2 / 2)) := by
            ring
        _ = (G z * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (t ^ 2 / 2) * Real.exp (-(z - t) ^ 2 / 2)) := by rw [hexp]
        _ = Real.exp (t ^ 2 / 2) *
              (G z * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z - t) ^ 2 / 2))) := by ring
    simp_rw [hfactor, integral_const_mul, hint t, mul_zero]
  let μ_pos : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (p_pos z))
  let μ_neg : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (p_neg z))
  have hμ_pos_fin : IsFiniteMeasure μ_pos :=
    isFiniteMeasure_withDensity_ofReal hint_pos.hasFiniteIntegral
  have hμ_neg_fin : IsFiniteMeasure μ_neg :=
    isFiniteMeasure_withDensity_ofReal hint_neg.hasFiniteIntegral
  have hmgf_eq (t : ℝ) : mgf id μ_pos t = mgf id μ_neg t := by
    have hm1 : mgf id μ_pos t = ∫ z : ℝ, Real.exp (t * z) * p_pos z := by
      simp only [mgf, id_eq]
      rw [integral_withDensity_eq_integral_toReal_smul hc_pos.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal (hpos_nn z), smul_eq_mul, mul_comm]
    have hm2 : mgf id μ_neg t = ∫ z : ℝ, Real.exp (t * z) * p_neg z := by
      simp only [mgf, id_eq]
      rw [integral_withDensity_eq_integral_toReal_smul hc_neg.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal (hneg_nn z), smul_eq_mul, mul_comm]
    rw [hm1, hm2, ← sub_eq_zero, ← integral_sub (hmgf_pos t) (hmgf_neg t)]
    have hdiff_eq : (fun z ↦ Real.exp (t * z) * p_pos z - Real.exp (t * z) * p_neg z) =
        fun z ↦ (2 / C) * (Real.exp (t * z) * (G z * gaussianPDFReal 0 1 z)) := by
      ext z; dsimp only [p_pos, p_neg]; ring
    rw [hdiff_eq, integral_const_mul, hG_exp_zero t, mul_zero]
  have hμ_pos_exp : (0 : ℝ) ∈ interior (integrableExpSet id μ_pos) := by
    have huniv : integrableExpSet id μ_pos = Set.univ := by
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
      rw [integrable_withDensity_iff hc_pos.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hmgf_pos t).congr (ae_of_all _ fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal (hpos_nn z)]
    rw [huniv, interior_univ]; trivial
  have hμ_eq : μ_pos = μ_neg :=
    TauCeti.Measure.ext_of_mgf hμ_pos_exp (Eventually.of_forall hmgf_eq)
  have hp_ae : p_pos =ᵐ[volume] p_neg := by
    have hset (s : Set ℝ) (hs : MeasurableSet s) (_ : volume s < ∞) :
        ∫ z in s, p_pos z = ∫ z in s, p_neg z := by
      have h1 : ENNReal.ofReal (∫ z in s, p_pos z) = μ_pos s := by
        rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hint_pos.restrict
          (ae_of_all _ fun z ↦ hpos_nn z)]
      have h2 : ENNReal.ofReal (∫ z in s, p_neg z) = μ_neg s := by
        rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hint_neg.restrict
          (ae_of_all _ fun z ↦ hneg_nn z)]
      have heq := congrArg (fun m : Measure ℝ ↦ m s) hμ_eq
      rw [← h1, ← h2] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z ↦ hpos_nn z)
        (integral_nonneg fun z ↦ hneg_nn z)).mp heq
    exact Integrable.ae_eq_of_forall_setIntegral_eq p_pos p_neg hint_pos hint_neg hset
  have hp_eq := Continuous.ae_eq_iff_eq volume hc_pos hc_neg |>.mp hp_ae
  intro x
  have hx := congrFun hp_eq x
  have hgx : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  dsimp only [p_pos, p_neg] at hx
  have hdiv : G x / C = 0 := by nlinarith
  exact (div_eq_zero_iff.mp hdiv).resolve_right hC_pos.ne'

/-- **Standardized Poisson central limit theorem**: if $k_\ell \to \infty$ and
$(u_\ell - k_\ell) / \sqrt{k_\ell} \to w$ as $\ell \to \infty$, then
$(M_\ell - k_\ell) / \sqrt{k_\ell}$ with $M_\ell \sim \mathrm{Pois}(\max(u_\ell, 0))$ converges
in distribution to $\mathcal{N}(w, 1)$. -/
theorem tendstoInDistribution_poisson_standardize {u k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (w : ℝ)
    (huk : Tendsto (fun ℓ ↦ (u ℓ - k ℓ) / Real.sqrt (k ℓ)) atTop (𝓝 w)) :
    TendstoInDistribution (fun ℓ (m : ℕ) ↦ ((m : ℝ) - k ℓ) / Real.sqrt (k ℓ)) atTop id
      (fun ℓ ↦ poissonMeasure (Real.toNNReal (u ℓ))) (gaussianReal w 1) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ (measurable_of_countable (α := ℕ) _).aemeasurable) aemeasurable_id fun t ↦ ?_
  have hk_pos : ∀ᶠ ℓ in atTop, 0 < k ℓ := hk.eventually (eventually_gt_atTop 0)
  have hsqrt_top : Tendsto (fun ℓ ↦ Real.sqrt (k ℓ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hk
  have hu_pos : ∀ᶠ ℓ in atTop, 0 < u ℓ := by
    have hw_lo : ∀ᶠ ℓ in atTop, w - 1 < (u ℓ - k ℓ) / Real.sqrt (k ℓ) :=
      huk.eventually (Ioi_mem_nhds (sub_one_lt w))
    have hs_big : ∀ᶠ ℓ in atTop, |w - 1| + 1 ≤ Real.sqrt (k ℓ) :=
      hsqrt_top.eventually (eventually_ge_atTop (|w - 1| + 1))
    filter_upwards [hk_pos, hw_lo, hs_big] with ℓ hℓk hlo hs
    have hsqrt_pos : 0 < Real.sqrt (k ℓ) := Real.sqrt_pos.mpr hℓk
    have hmul := mul_lt_mul_of_pos_right hlo hsqrt_pos
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    have h_pos_fac : 0 < Real.sqrt (k ℓ) + (w - 1) := by
      have := abs_le.mp (le_rfl : |w - 1| ≤ |w - 1|)
      linarith
    have hsq : Real.sqrt (k ℓ) * Real.sqrt (k ℓ) = k ℓ := Real.mul_self_sqrt hℓk.le
    nlinarith
  have hu_div_k : Tendsto (fun ℓ ↦ u ℓ / k ℓ) atTop (𝓝 1) := by
    have hlim : Tendsto (fun ℓ ↦ 1 + ((u ℓ - k ℓ) / Real.sqrt (k ℓ)) / Real.sqrt (k ℓ))
        atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (huk.div_atTop hsqrt_top)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hk_pos] with ℓ hℓk
    have hs_pos : 0 < Real.sqrt (k ℓ) := Real.sqrt_pos.mpr hℓk
    have hsq : Real.sqrt (k ℓ) ^ 2 = k ℓ := Real.sq_sqrt hℓk.le
    field_simp [hs_pos.ne', hℓk.ne']
    rw [hsq]
    ring
  have hcf_eq : ∀ᶠ ℓ in atTop,
      charFun ((poissonMeasure (Real.toNNReal (u ℓ))).map
          fun m : ℕ ↦ ((m : ℝ) - k ℓ) / Real.sqrt (k ℓ)) t =
        Complex.exp (-(((t * k ℓ / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I) +
          (u ℓ : ℂ) * (Complex.exp (((t / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I) - 1)) := by
    filter_upwards [hu_pos, hk_pos] with ℓ hℓu hℓk
    have hr : (Real.toNNReal (u ℓ) : ℝ) = u ℓ := Real.coe_toNNReal _ hℓu.le
    rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
    have hshift :
        (fun m : ℕ ↦
          Complex.exp ((t : ℂ) * ((((m : ℝ) - k ℓ) / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I)) =
          fun m : ℕ ↦
            Complex.exp (-(((t * k ℓ / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((t / Real.sqrt (k ℓ) : ℝ) : ℂ) * ((m : ℝ) : ℂ) * Complex.I) := by
      ext m
      rw [← Complex.exp_add]
      congr 1
      push_cast
      have hs : (Real.sqrt (k ℓ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hℓk).ne'
      field_simp [hs]
      ring
    rw [hshift, integral_const_mul]
    have hcf_po :
        (∫ m : ℕ, Complex.exp (((t / Real.sqrt (k ℓ) : ℝ) : ℂ) * ((m : ℝ) : ℂ) * Complex.I)
          ∂poissonMeasure (Real.toNNReal (u ℓ))) =
        Complex.exp ((Real.toNNReal (u ℓ) : ℂ) *
          (Complex.exp (((t / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I) - 1)) := by
      have h := charFun_map_cast_poissonMeasure (Real.toNNReal (u ℓ)) (t / Real.sqrt (k ℓ))
      rw [charFun_apply_real, integral_map (measurable_of_countable (α := ℕ) _).aemeasurable
        (by fun_prop)] at h
      exact h
    rw [hcf_po, hr, ← Complex.exp_add]
  let z : ℕ → ℂ := fun ℓ ↦ ((t / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I
  have hz_small : ∀ᶠ ℓ in atTop, ‖z ℓ‖ ≤ 1 := by
    have hdiv : Tendsto (fun ℓ ↦ |t| / Real.sqrt (k ℓ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    filter_upwards [hk_pos, hdiv.eventually (Iio_mem_nhds zero_lt_one)] with ℓ hℓk hlt
    dsimp only [z]
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_div, abs_of_pos (Real.sqrt_pos.mpr hℓk)]
    exact hlt.le
  have hrem_norm : Tendsto (fun ℓ ↦
      ‖(u ℓ : ℂ) * (Complex.exp (z ℓ) - 1 - z ℓ - z ℓ ^ 2 / 2)‖) atTop (𝓝 0) := by
    have hbound : ∀ᶠ ℓ in atTop,
        ‖(u ℓ : ℂ) * (Complex.exp (z ℓ) - 1 - z ℓ - z ℓ ^ 2 / 2)‖ ≤
          (u ℓ / k ℓ) * (|t| ^ 3 / Real.sqrt (k ℓ)) := by
      filter_upwards [hu_pos, hk_pos, hz_small] with ℓ hℓu hℓk hz1
      have hsum3 : ∑ m ∈ Finset.range 3, (z ℓ) ^ m / (m.factorial : ℂ) =
          1 + z ℓ + (z ℓ) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      have hexp3 := Complex.exp_bound hz1 (n := 3) (by norm_num)
      rw [hsum3] at hexp3
      have hexp3' : ‖Complex.exp (z ℓ) - 1 - z ℓ - (z ℓ) ^ 2 / 2‖ ≤ ‖z ℓ‖ ^ 3 := by
        have hsub : Complex.exp (z ℓ) - 1 - z ℓ - (z ℓ) ^ 2 / 2 =
            Complex.exp (z ℓ) - (1 + z ℓ + (z ℓ) ^ 2 / 2) := by ring
        rw [hsub]
        refine hexp3.trans (mul_le_of_le_one_right (by positivity) ?_)
        norm_num [Nat.factorial]
      have hnorm_z : ‖z ℓ‖ = |t| / Real.sqrt (k ℓ) := by
        dsimp only [z]
        rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_div, abs_of_pos (Real.sqrt_pos.mpr hℓk)]
      have hsq : Real.sqrt (k ℓ) ^ 2 = k ℓ := Real.sq_sqrt hℓk.le
      have hsqrt_pos : 0 < Real.sqrt (k ℓ) := Real.sqrt_pos.mpr hℓk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓu]
      calc u ℓ * ‖Complex.exp (z ℓ) - 1 - z ℓ - (z ℓ) ^ 2 / 2‖
          ≤ u ℓ * ‖z ℓ‖ ^ 3 := mul_le_mul_of_nonneg_left hexp3' hℓu.le
        _ = (u ℓ / k ℓ) * (|t| ^ 3 / Real.sqrt (k ℓ)) := by
            rw [hnorm_z]
            have hpow3 : (|t| / Real.sqrt (k ℓ)) ^ 3 =
                |t| ^ 3 / (k ℓ * Real.sqrt (k ℓ)) := by
              calc (|t| / Real.sqrt (k ℓ)) ^ 3
                  = |t| ^ 3 / (Real.sqrt (k ℓ) ^ 2 * Real.sqrt (k ℓ)) := by ring
                _ = |t| ^ 3 / (k ℓ * Real.sqrt (k ℓ)) := by rw [hsq]
            rw [hpow3]
            field_simp [hℓk.ne', hsqrt_pos.ne']
    have h_lim : Tendsto (fun ℓ ↦ (u ℓ / k ℓ) * (|t| ^ 3 / Real.sqrt (k ℓ)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun ℓ ↦ |t| ^ 3 / Real.sqrt (k ℓ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      simpa using hu_div_k.mul h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  have hrem : Tendsto (fun ℓ ↦ (u ℓ : ℂ) * (Complex.exp (z ℓ) - 1 - z ℓ - z ℓ ^ 2 / 2))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hrem_norm
  have hmain : Tendsto (fun ℓ ↦
      (t : ℂ) * (((u ℓ - k ℓ) / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I -
        ((u ℓ / k ℓ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
      atTop (𝓝 ((t : ℂ) * (w : ℂ) * Complex.I - (1 : ℝ≥0) * (t : ℂ) ^ 2 / 2)) := by
    have hwc : Tendsto (fun ℓ ↦ (((u ℓ - k ℓ) / Real.sqrt (k ℓ) : ℝ) : ℂ)) atTop (𝓝 (w : ℂ)) :=
      (Complex.continuous_ofReal.tendsto w).comp huk
    have hukc : Tendsto (fun ℓ ↦ ((u ℓ / k ℓ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hu_div_k
    have hterm1 : Tendsto (fun ℓ ↦
        (t : ℂ) * (((u ℓ - k ℓ) / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 ((t : ℂ) * (w : ℂ) * Complex.I)) :=
      (tendsto_const_nhds.mul hwc).mul tendsto_const_nhds
    have hterm2 : Tendsto (fun ℓ ↦ ((u ℓ / k ℓ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
        atTop (𝓝 ((1 : ℝ≥0) * (t : ℂ) ^ 2 / 2)) := by
      simpa using (hukc.mul tendsto_const_nhds).div_const 2
    exact hterm1.sub hterm2
  have harg : Tendsto (fun ℓ ↦ -(((t * k ℓ / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I) +
      (u ℓ : ℂ) * (Complex.exp (z ℓ) - 1)) atTop
      (𝓝 ((t : ℂ) * (w : ℂ) * Complex.I - (1 : ℝ≥0) * (t : ℂ) ^ 2 / 2)) := by
    have hsum : Tendsto (fun ℓ ↦
        (u ℓ : ℂ) * (Complex.exp (z ℓ) - 1 - z ℓ - z ℓ ^ 2 / 2) +
          ((t : ℂ) * (((u ℓ - k ℓ) / Real.sqrt (k ℓ) : ℝ) : ℂ) * Complex.I -
            ((u ℓ / k ℓ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
        (𝓝 (0 + ((t : ℂ) * (w : ℂ) * Complex.I - (1 : ℝ≥0) * (t : ℂ) ^ 2 / 2))) :=
      hrem.add hmain
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hk_pos] with ℓ hℓk
    have hs_ne : Real.sqrt (k ℓ) ≠ 0 := (Real.sqrt_pos.mpr hℓk).ne'
    have hsq : Real.sqrt (k ℓ) ^ 2 = k ℓ := Real.sq_sqrt hℓk.le
    dsimp only [z]
    push_cast
    have hs_c : (Real.sqrt (k ℓ) : ℂ) ≠ 0 := by exact_mod_cast hs_ne
    have hk_c : (k ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓk.ne'
    have hsq_c : (Real.sqrt (k ℓ) : ℂ) ^ 2 = (k ℓ : ℂ) := by exact_mod_cast hsq
    have h2 : ((t : ℂ) / (Real.sqrt (k ℓ) : ℂ) * Complex.I) ^ 2 =
        -(t : ℂ) ^ 2 / (k ℓ : ℂ) := by
      calc ((t : ℂ) / (Real.sqrt (k ℓ) : ℂ) * Complex.I) ^ 2
          = (t : ℂ) ^ 2 / (Real.sqrt (k ℓ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = -(t : ℂ) ^ 2 / (k ℓ : ℂ) := by rw [hsq_c, Complex.I_sq]; ring
    rw [h2]
    field_simp [hs_c, hk_c]
    ring
  rw [Measure.map_id, charFun_gaussianReal]
  exact ((Complex.continuous_exp.tendsto _).comp harg).congr' (hcf_eq.mono fun _ h ↦ h.symm)

/-- **Arzelà–Ascoli diagonal subsequence extraction on compact sets**: every uniformly bounded
(`|g n z| ≤ M`), uniformly `L`-Lipschitz sequence `g : ℕ → ℝ → ℝ` admits a strictly increasing
subsequence `ψ` converging uniformly on every compact set `K ⊆ ℝ` to an `M`-bounded, `L`-Lipschitz
continuous function `G : C(ℝ, ℝ)`. -/
theorem exists_subseq_tendstoUniformlyOn_isCompact {g : ℕ → ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ n, LipschitzWith ⟨L, hL⟩ (g n)) (hg_bdd : ∀ n z, |g n z| ≤ M) :
    ∃ (ψ : ℕ → ℕ) (G : C(ℝ, ℝ)), StrictMono ψ ∧ (∀ z, |G z| ≤ M) ∧
      LipschitzWith ⟨L, hL⟩ G ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun ℓ ↦ g (ψ ℓ)) G atTop K) := by
  let K (N : ℕ) : Set ℝ := Set.Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)
  have hK_comp (N : ℕ) : CompactSpace (K N) := isCompact_iff_compactSpace.mp isCompact_Icc
  let restr (N : ℕ) (n : ℕ) : C(K N, ℝ) :=
    ⟨fun x : K N ↦ g n (x : ℝ), (hg_lip n).continuous.comp continuous_subtypeVal⟩
  have hextract : ∀ (N : ℕ) (a : ℕ → ℕ),
      ∃ b : ℕ → ℕ, StrictMono b ∧ ∃ F : C(K N, ℝ),
        Tendsto (fun j ↦ restr N (a (b j))) atTop (𝓝 F) := by
    intro N a
    have : CompactSpace (K N) := hK_comp N
    let u : ℕ → C(K N, ℝ) := fun j ↦ restr N (a j)
    have hequi : Equicontinuous (fun j ↦ ⇑(u j)) := by
      have hmod : Tendsto (fun r : ℝ ↦ L * r) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ ↦ L * r) := continuous_const.mul continuous_id
        simpa only [mul_zero] using hcont.tendsto 0
      refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r) hmod
        (fun j ↦ ⇑(u j)) fun x y j ↦ ?_
      change dist (g (a j) (x : ℝ)) (g (a j) (y : ℝ)) ≤ L * dist x y
      rw [Subtype.dist_eq]
      exact ((hg_lip (a j)).dist_le_mul (x : ℝ) (y : ℝ)).trans_eq (by congr 1)
    have hcomp : IsCompact (closure (Set.range u)) :=
      ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun x ↦
        ⟨Set.Icc (-M) M, isCompact_Icc, fun j ↦ abs_le.mp (hg_bdd (a j) (x : ℝ))⟩
    obtain ⟨F, _, b, hb_mono, hconv⟩ :=
      hcomp.isSeqCompact (fun j ↦ subset_closure (Set.mem_range_self j))
    exact ⟨b, hb_mono, F, hconv⟩
  let step (N : ℕ) (a : ℕ → ℕ) : ℕ → ℕ := (hextract N a).choose
  have step_mono (N : ℕ) (a : ℕ → ℕ) : StrictMono (step N a) := (hextract N a).choose_spec.1
  have step_conv (N : ℕ) (a : ℕ → ℕ) :
      ∃ F : C(K N, ℝ), Tendsto (fun j ↦ restr N (a (step N a j))) atTop (𝓝 F) :=
    (hextract N a).choose_spec.2
  let seq : ℕ → ℕ → ℕ := Nat.rec (step 0 id) (fun N prev ↦ prev ∘ step (N + 1) prev)
  have hseq_mono : ∀ N, StrictMono (seq N) := by
    intro N
    induction N with
    | zero => exact step_mono 0 id
    | succ N ih => exact ih.comp (step_mono (N + 1) (seq N))
  have hseq_comp : ∀ N d : ℕ, ∃ γ : ℕ → ℕ, StrictMono γ ∧ seq (N + d) = seq N ∘ γ := by
    intro N d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨γ, hγ, hEq⟩ := ih
      refine ⟨γ ∘ step (N + d + 1) (seq (N + d)),
        hγ.comp (step_mono (N + d + 1) (seq (N + d))), ?_⟩
      change seq (N + d) ∘ step (N + d + 1) (seq (N + d)) = _
      rw [hEq, Function.comp_assoc]
  have hseq_conv : ∀ N : ℕ, ∃ F : C(K N, ℝ), Tendsto (fun j ↦ restr N (seq N j)) atTop (𝓝 F) := by
    intro N
    cases N with
    | zero => exact step_conv 0 id
    | succ N => exact step_conv (N + 1) (seq N)
  choose F hF_conv using hseq_conv
  let ψ : ℕ → ℕ := fun ℓ ↦ seq ℓ ℓ
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
    change seq ℓ ℓ < (seq ℓ ∘ step (ℓ + 1) (seq ℓ)) (ℓ + 1)
    exact hseq_mono ℓ (lt_of_lt_of_le (Nat.lt_succ_self ℓ)
      ((step_mono (ℓ + 1) (seq ℓ)).id_le (ℓ + 1)))
  have hconv_diag (N : ℕ) : Tendsto (fun ℓ ↦ restr N (ψ ℓ)) atTop (𝓝 (F N)) := by
    have : CompactSpace (K N) := hK_comp N
    refine Metric.tendsto_atTop.mpr fun τ hτ ↦ ?_
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (hF_conv N) τ hτ
    refine ⟨max N M₀, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨γ, hγ, hEq⟩ := hseq_comp N (ℓ - N)
    have hℓ_eq : N + (ℓ - N) = ℓ := Nat.add_sub_of_le (le_trans (le_max_left N M₀) hℓ)
    have hψ_eq : ψ ℓ = seq N (γ ℓ) := by
      change seq ℓ ℓ = seq N (γ ℓ)
      rw [← hℓ_eq, hEq]
      rfl
    have hM₀_le : M₀ ≤ γ ℓ := le_trans (le_trans (le_max_right N M₀) hℓ) (hγ.id_le ℓ)
    simpa only [hψ_eq] using hM₀ (γ ℓ) hM₀_le
  let G_fun : ℝ → ℝ := fun z ↦ limUnder atTop (fun ℓ ↦ g (ψ ℓ) z)
  have hz_mem (z : ℝ) : z ∈ K ⌈|z|⌉₊ := by
    have h := Nat.le_ceil |z|
    obtain ⟨h1, h2⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  have hpt_conv (N : ℕ) (z : ℝ) (hz : z ∈ K N) :
      Tendsto (fun ℓ ↦ g (ψ ℓ) z) atTop (𝓝 (F N ⟨z, hz⟩)) := by
    refine Metric.tendsto_atTop.mpr fun τ hτ ↦ ?_
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (hconv_diag N) τ hτ
    refine ⟨M₀, fun ℓ hℓ ↦ ?_⟩
    exact (ContinuousMap.dist_apply_le_dist ⟨z, hz⟩).trans_lt (hM₀ ℓ hℓ)
  have hG_eq (N : ℕ) (z : ℝ) (hz : z ∈ K N) : G_fun z = F N ⟨z, hz⟩ :=
    (hpt_conv N z hz).limUnder_eq
  have hG_conv (z : ℝ) : Tendsto (fun ℓ ↦ g (ψ ℓ) z) atTop (𝓝 (G_fun z)) := by
    rw [hG_eq ⌈|z|⌉₊ z (hz_mem z)]
    exact hpt_conv ⌈|z|⌉₊ z (hz_mem z)
  have hG_lip : LipschitzWith ⟨L, hL⟩ G_fun := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq]
    have h12 : Tendsto (fun ℓ ↦ |g (ψ ℓ) z₁ - g (ψ ℓ) z₂|) atTop (𝓝 |G_fun z₁ - G_fun z₂|) :=
      ((hG_conv z₁).sub (hG_conv z₂)).abs
    refine le_of_tendsto h12 (Eventually.of_forall fun ℓ ↦ ?_)
    simpa only [Real.dist_eq] using (hg_lip (ψ ℓ)).dist_le_mul z₁ z₂
  have hG_bdd : ∀ z, |G_fun z| ≤ M := fun z ↦
    le_of_tendsto (hG_conv z).abs (Eventually.of_forall fun ℓ ↦ hg_bdd (ψ ℓ) z)
  let G : C(ℝ, ℝ) := ⟨G_fun, hG_lip.continuous⟩
  refine ⟨ψ, G, hψ_mono, hG_bdd, hG_lip, fun S hS ↦ ?_⟩
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  let N : ℕ := ⌈max R 0⌉₊
  have hsub : S ⊆ K N := fun z hz ↦ by
    have hz_le : |z| ≤ R := by simpa [Real.norm_eq_abs] using hR z hz
    have hz_abs : |z| ≤ (N : ℝ) :=
      hz_le.trans ((le_max_left R 0).trans (Nat.le_ceil (max R 0)))
    obtain ⟨h1, h2⟩ := abs_le.mp hz_abs
    exact ⟨by linarith, by linarith⟩
  have hK_unif : TendstoUniformlyOn (fun ℓ ↦ g (ψ ℓ)) G atTop (K N) := by
    have : CompactSpace (K N) := hK_comp N
    rw [Metric.tendstoUniformlyOn_iff]
    intro τ hτ
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp (hconv_diag N) τ hτ)] with
      ℓ hℓ z hz
    have hdist : dist (F N ⟨z, hz⟩) (restr N (ψ ℓ) ⟨z, hz⟩) ≤ dist (F N) (restr N (ψ ℓ)) := by
      rw [dist_comm, dist_comm (F N)]
      exact ContinuousMap.dist_apply_le_dist (f := restr N (ψ ℓ)) (g := F N) ⟨z, hz⟩
    have hpt : dist (F N ⟨z, hz⟩) (restr N (ψ ℓ) ⟨z, hz⟩) = dist (G z) (g (ψ ℓ) z) := by
      simp only [G, restr, ContinuousMap.coe_mk, hG_eq N z hz]
    rw [dist_comm (restr N (ψ ℓ))] at hℓ
    exact hpt ▸ hdist.trans_lt hℓ
  exact hK_unif.mono hsub

/-- **Arzelà–Ascoli diagonal subsequence extraction on compact intervals**: specialization of
`PaperLib.ProbabilityTheory.exists_subseq_tendstoUniformlyOn_isCompact` to every closed bounded
interval `Set.Icc a b`. -/
theorem exists_subseq_tendstoUniformlyOn_Icc {g : ℕ → ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ n, LipschitzWith ⟨L, hL⟩ (g n)) (hg_bdd : ∀ n z, |g n z| ≤ M) :
    ∃ (ψ : ℕ → ℕ) (G : C(ℝ, ℝ)), StrictMono ψ ∧ (∀ z, |G z| ≤ M) ∧
      LipschitzWith ⟨L, hL⟩ G ∧
      (∀ a b : ℝ, TendstoUniformlyOn (fun ℓ ↦ g (ψ ℓ)) G atTop (Set.Icc a b)) := by
  obtain ⟨ψ, G, hψ, hG_bdd, hG_lip, hK⟩ :=
    exists_subseq_tendstoUniformlyOn_isCompact hL hg_lip hg_bdd
  exact ⟨ψ, G, hψ, hG_bdd, hG_lip, fun a b ↦ hK (Set.Icc a b) isCompact_Icc⟩

end LinInterpAndTauberian

end PaperLib.ProbabilityTheory

end
