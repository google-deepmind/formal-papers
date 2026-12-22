module

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.StochasticApproximation.AsynchronousContraction
import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Delayed Asynchronous Stochastic Approximation and Sup-Norm Contractions

This module develops Tsitsiklis's delayed asynchronous stochastic approximation convergence theory
for unweighted sup-norm contractions on finite product spaces, together with non-vacuity and
sharpness witnesses:

1. **Sup-norm contractions and delayed asynchronous recursions**
   (`ProbabilityTheory.IsMaxContraction`, `ProbabilityTheory.isMaxContraction_def`,
   `ProbabilityTheory.isMaxContraction_iff`, `ProbabilityTheory.delayedAsyncMatrix`,
   `ProbabilityTheory.delayedAsyncIter`):
   componentwise sup-norm contraction operators $F_i : \mathbb{R}^{\iota \times L} \to \mathbb{R}$
   around a fixed point $x^\star \in \mathbb{R}^\iota$ with contraction modulus $\beta \in [0, 1)$,
   delayed history matrices $X_k^i(u, v) = x_{\tau_k(i, u, v)}(u)$, and recursive trajectories
   $x_{k+1}(i) = x_k(i) + \alpha_k(i)(F_i(X_k^i) - x_k(i) + w_k(i))$.
2. **Weighted scalar martingale-difference contraction**
   (`ProbabilityTheory.scalarWeightedNoiseIter`,
   `ProbabilityTheory.tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar`,
   `ProbabilityTheory.tendsto_scalarWeightedNoiseIterFrom_zero_of_bounded_condVar`):
   Robbins–Siegmund almost-sure decay $W_k \to 0$ for scalar recursions
   $W_{k+1} = (1 - \alpha_k) W_k + \alpha_k w_k$ with $\alpha_k \in [0, 1]$,
   $\sum_k \alpha_k = \infty$, $\sum_k \alpha_k^2 < \infty$, and uniformly bounded conditional
   variance $\mathbb{E}[w_k^2 \mid \mathcal{F}_k] \le K$.
3. **Tsitsiklis delayed asynchronous boundedness and convergence**
   (`ProbabilityTheory.ae_bddAbove_norm_delayedAsync`,
   `ProbabilityTheory.ae_bddAbove_norm_delayedAsync_of_linear_condVar`,
   `ProbabilityTheory.ae_tendsto_delayedAsync`,
   `ProbabilityTheory.ae_tendsto_delayedAsync_of_linear_condVar`):
   almost-sure uniform boundedness $\sup_k \|x_k\|_\infty < \infty$ via running-maximum rescaling
   and almost-sure convergence $x_k \to x^\star$ under unboundedly growing delays
   $\tau_k(i, u, v) \to \infty$ and quadratic or linear conditional-variance bounds.
4. **Nontrivial positive and negative witnesses**
   (`ProbabilityTheory.exists_nontrivial_delayedAsync_ae_tendsto`,
   `ProbabilityTheory.exists_delayedAsync_not_tendsto_of_summable_step`,
   `ProbabilityTheory.not_isMaxContraction_id`):
   concrete two-component (`Fin 2`) delayed asynchronous contraction converging almost surely to
   `0`, sharpness of non-summable step sizes, and non-contraction of the identity operator.

## Main declarations

* `ProbabilityTheory.IsMaxContraction`, `ProbabilityTheory.isMaxContraction_def`,
  `ProbabilityTheory.isMaxContraction_iff`: sup-norm contraction predicate for delayed matrix
  operators.
* `ProbabilityTheory.delayedAsyncMatrix`, `ProbabilityTheory.delayedAsyncIter`,
  `ProbabilityTheory.delayedAsyncIter_zero`, `ProbabilityTheory.delayedAsyncIter_succ`:
  delayed history matrix and recursive trajectory.
* `ProbabilityTheory.scalarWeightedNoiseIter`,
  `ProbabilityTheory.tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar`,
  `ProbabilityTheory.tendsto_scalarWeightedNoiseIterFrom_zero_of_bounded_condVar`:
  Robbins–Siegmund convergence of scalar step-weighted martingale-difference averages.
* `ProbabilityTheory.ae_bddAbove_norm_delayedAsync`,
  `ProbabilityTheory.ae_bddAbove_norm_delayedAsync_of_linear_condVar`,
  `ProbabilityTheory.ae_tendsto_delayedAsync`,
  `ProbabilityTheory.ae_tendsto_delayedAsync_of_linear_condVar`:
  Tsitsiklis almost-sure boundedness and convergence theorems for delayed asynchronous stochastic
  approximation.
* `ProbabilityTheory.exists_nontrivial_delayedAsync_ae_tendsto`,
  `ProbabilityTheory.exists_delayedAsync_not_tendsto_of_summable_step`,
  `ProbabilityTheory.not_isMaxContraction_id`: positive and negative witnesses.

## References

* Zhizuo Chen, Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision
  Processes for Reinforcement Learning*, arXiv:2511.17598 (2025) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Finset Set
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Sup-norm contractions and delayed asynchronous recursions -/

section Definitions

variable {ι L : Type*}

/-- Componentwise sup-norm contraction of a family of delayed matrix operators
`F : ι → (ι → L → ℝ) → ℝ` around a fixed point `xStar : ι → ℝ` with modulus
`β ∈ [0, 1)`. -/
@[expose] def IsMaxContraction [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    (F : ι → (ι → L → ℝ) → ℝ) (xStar : ι → ℝ) (β : ℝ) : Prop :=
  0 ≤ β ∧ β < 1 ∧
    ∀ (i : ι) (X : ι → L → ℝ),
      |F i X - xStar i| ≤
        β * Finset.univ.sup' Finset.univ_nonempty (fun p : ι × L ↦ |X p.1 p.2 - xStar p.1|)

/-- Definitional unfolding of `ProbabilityTheory.IsMaxContraction`. -/
lemma isMaxContraction_def [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    (F : ι → (ι → L → ℝ) → ℝ) (xStar : ι → ℝ) (β : ℝ) :
    IsMaxContraction F xStar β =
      (0 ≤ β ∧ β < 1 ∧
        ∀ (i : ι) (X : ι → L → ℝ),
          |F i X - xStar i| ≤
            β * Finset.univ.sup' Finset.univ_nonempty
              (fun p : ι × L ↦ |X p.1 p.2 - xStar p.1|)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsMaxContraction` in terms of entrywise bounds. -/
lemma isMaxContraction_iff [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {F : ι → (ι → L → ℝ) → ℝ} {xStar : ι → ℝ} {β : ℝ} :
    IsMaxContraction F xStar β ↔
      0 ≤ β ∧ β < 1 ∧
        ∀ (i : ι) (X : ι → L → ℝ),
          |F i X - xStar i| ≤
            β * Finset.univ.sup' Finset.univ_nonempty
              (fun p : ι × L ↦ |X p.1 p.2 - xStar p.1|) :=
  Iff.rfl

/-- Delayed history matrix `X_k^i(u, v) = x_{τ(i, u, v)}(u)` assembled from past iterates
`x : ℕ → ι → ℝ` and delay indices `τ : ι → ι → L → ℕ`. -/
@[expose] def delayedAsyncMatrix (x : ℕ → ι → ℝ) (τ : ι → ι → L → ℕ) (i : ι) :
    ι → L → ℝ :=
  fun u v ↦ x (τ i u v) u

/-- Definitional unfolding of `ProbabilityTheory.delayedAsyncMatrix`. -/
lemma delayedAsyncMatrix_def (x : ℕ → ι → ℝ) (τ : ι → ι → L → ℕ) (i : ι) :
    delayedAsyncMatrix x τ i = fun u v ↦ x (τ i u v) u :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.delayedAsyncMatrix`. -/
@[simp, grind =]
lemma delayedAsyncMatrix_apply (x : ℕ → ι → ℝ) (τ : ι → ι → L → ℕ)
    (i u : ι) (v : L) :
    delayedAsyncMatrix x τ i u v = x (τ i u v) u :=
  rfl

/-- Constructive trajectory of a delayed asynchronous stochastic approximation recursion starting
from `x₀ : ι → ℝ` (clamping out-of-range delay indices `τ k i u v > k` to `k`). -/
@[expose] def delayedAsyncIter (F : ι → (ι → L → ℝ) → ℝ) (α : ℕ → ι → ℝ)
    (τ : ℕ → ι → ι → L → ℕ) (w : ℕ → ι → ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    ι → ℝ :=
  (Nat.rec (motive := fun _ ↦ ℕ → ι → ℝ) (fun _ ↦ x₀) (fun n hist m ↦
    if m ≤ n then hist m
    else fun i ↦
      hist n i + α n i * (F i (delayedAsyncMatrix hist (τ n) i) - hist n i + w n i)) k) k

/-- At step `0`, `ProbabilityTheory.delayedAsyncIter` equals the initial vector `x₀`. -/
@[simp, grind =]
lemma delayedAsyncIter_zero (F : ι → (ι → L → ℝ) → ℝ) (α : ℕ → ι → ℝ)
    (τ : ℕ → ι → ι → L → ℕ) (w : ℕ → ι → ℝ) (x₀ : ι → ℝ) :
    delayedAsyncIter F α τ w x₀ 0 = x₀ :=
  rfl

/-- One-step update equation for `ProbabilityTheory.delayedAsyncIter` when delays satisfy
`τ k i u v ≤ k`. -/
lemma delayedAsyncIter_succ (F : ι → (ι → L → ℝ) → ℝ) (α : ℕ → ι → ℝ)
    (τ : ℕ → ι → ι → L → ℕ) (w : ℕ → ι → ℝ) (x₀ : ι → ℝ) (k : ℕ)
    (i : ι) (hτ : ∀ u v, τ k i u v ≤ k) :
    delayedAsyncIter F α τ w x₀ (k + 1) i =
      delayedAsyncIter F α τ w x₀ k i +
        α k i * (F i (delayedAsyncMatrix (delayedAsyncIter F α τ w x₀) (τ k) i) -
          delayedAsyncIter F α τ w x₀ k i + w k i) := by
  let hist : ℕ → ℕ → ι → ℝ :=
    Nat.rec (motive := fun _ ↦ ℕ → ι → ℝ) (fun _ ↦ x₀) fun n h m ↦
      if m ≤ n then h m
      else fun j ↦
        h n j + α n j * (F j (delayedAsyncMatrix h (τ n) j) - h n j + w n j)
  have h_eq : ∀ n m, m ≤ n → hist n m = delayedAsyncIter F α τ w x₀ m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rfl
    | succ n ih =>
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · have hm_le : m ≤ n := Nat.lt_succ_iff.mp hlt
        change (if m ≤ n then hist n m else _) = _
        split_ifs
        exact ih m hm_le
  have hmat : delayedAsyncMatrix (hist k) (τ k) i =
      delayedAsyncMatrix (delayedAsyncIter F α τ w x₀) (τ k) i := by
    ext u v
    simp only [delayedAsyncMatrix_apply]
    exact congrFun (h_eq k (τ k i u v) (hτ u v)) u
  change (if k + 1 ≤ k then hist k (k + 1)
    else fun j ↦ hist k k j +
      α k j * (F j (delayedAsyncMatrix (hist k) (τ k) j) - hist k k j + w k j)) i = _
  split_ifs with hle
  · exact absurd hle (Nat.not_succ_le_self k)
  · change hist k k i + α k i * (F i (delayedAsyncMatrix (hist k) (τ k) i) -
      hist k k i + w k i) = _
    rw [hmat]
    rfl

end Definitions

/-! ### Weighted scalar martingale-difference contraction -/

section ScalarWeightedNoise

private lemma memLp_mul_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {φ f : Ω → ℝ} {C : ℝ} (hφ : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ φ ω * f ω) 2 μ :=
  (hf.norm.const_mul C).mono' (hφ.mul hf.aestronglyMeasurable) (by
    filter_upwards [hφ_bdd] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg (f ω)))

private lemma stronglyMeasurable_finset_sup' {Ω α : Type*} {m : MeasurableSpace Ω}
    (s : Finset α) (hs : s.Nonempty) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).sup
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Scalar step-weighted noise recursion `W_0 = 0`, `W_{k+1} = (1 - α_k) W_k + α_k w_k`. -/
@[expose] def scalarWeightedNoiseIter (α w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - α k) * scalarWeightedNoiseIter α w k + α k * w k

/-- At `k = 0`, `ProbabilityTheory.scalarWeightedNoiseIter` vanishes. -/
@[simp, grind =]
lemma scalarWeightedNoiseIter_zero (α w : ℕ → ℝ) :
    scalarWeightedNoiseIter α w 0 = 0 :=
  rfl

/-- One-step recurrence for `ProbabilityTheory.scalarWeightedNoiseIter`. -/
@[simp, grind =]
lemma scalarWeightedNoiseIter_succ (α w : ℕ → ℝ) (k : ℕ) :
    scalarWeightedNoiseIter α w (k + 1) =
      (1 - α k) * scalarWeightedNoiseIter α w k + α k * w k :=
  rfl

/-- Shifted scalar step-weighted noise recursion starting at `0` at index `k₀` and satisfying the
same one-step recurrence as `scalarWeightedNoiseIter` for `k ≥ k₀`. -/
@[expose] def scalarWeightedNoiseIterFrom (α w : ℕ → ℝ) (k₀ : ℕ) (k : ℕ) : ℝ :=
  scalarWeightedNoiseIter α w k -
    (∏ m ∈ Finset.Ico k₀ k, (1 - α m)) * scalarWeightedNoiseIter α w k₀

/-- At the anchor index `k₀`, `ProbabilityTheory.scalarWeightedNoiseIterFrom` vanishes. -/
@[simp, grind =]
lemma scalarWeightedNoiseIterFrom_self (α w : ℕ → ℝ) (k₀ : ℕ) :
    scalarWeightedNoiseIterFrom α w k₀ k₀ = 0 := by
  simp [scalarWeightedNoiseIterFrom]

/-- One-step recurrence for `ProbabilityTheory.scalarWeightedNoiseIterFrom` for `k ≥ k₀`. -/
lemma scalarWeightedNoiseIterFrom_succ (α w : ℕ → ℝ) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    scalarWeightedNoiseIterFrom α w k₀ (k + 1) =
      (1 - α k) * scalarWeightedNoiseIterFrom α w k₀ k + α k * w k := by
  simp only [scalarWeightedNoiseIterFrom, scalarWeightedNoiseIter_succ,
    Finset.prod_Ico_succ_top hk]
  ring

/-- **Robbins–Siegmund convergence of scalar step-weighted martingale-difference averages**:
on a finite measure space, if `α_k ∈ [0, 1]` is `ℱ_k`-adapted, `w_k ∈ L^2(μ)` is
`ℱ_{k+1}`-measurable with `𝔼[w_k | ℱ_k] = 0` and `𝔼[w_k^2 | ℱ_k] ≤ K` a.s., then
on `{∑_k α_k = ∞} ∩ {∑_k α_k^2 < ∞}`, the recursion
`W_{k+1} = (1 - α_k) W_k + α_k w_k` converges to `0` almost everywhere. -/
theorem tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {α w : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hα_meas : StronglyAdapted ℱ α) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hw_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (w k))
    (hw_L2 : ∀ k, MemLp (w k) 2 μ)
    (hw_zero : ∀ k, μ[w k | ℱ k] =ᵐ[μ] 0)
    (hw_var : ∀ k, μ[fun ω ↦ w k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ K) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω) → Summable (fun k ↦ α k ω ^ 2) →
      Tendsto (fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω) (fun n ↦ w n ω) k)
        atTop (𝓝 0) := by
  exact ae_tendsto_zero_noise_accumulator_on_event
    (W := fun k ω ↦ scalarWeightedNoiseIter (fun n ↦ α n ω) (fun n ↦ w n ω) k)
    hK hα_meas (fun k ↦ ae_of_all _ (hα_bnd k)) hw_meas hw_L2 hw_zero hw_var
    stronglyMeasurable_const MemLp.zero (fun _ ↦ EventuallyEq.rfl)

/-- Shifted version of `tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar` starting from an
arbitrary deterministic index `k₀ : ℕ`. -/
theorem tendsto_scalarWeightedNoiseIterFrom_zero_of_bounded_condVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {α w : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hα_meas : StronglyAdapted ℱ α) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hw_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (w k))
    (hw_L2 : ∀ k, MemLp (w k) 2 μ)
    (hw_zero : ∀ k, μ[w k | ℱ k] =ᵐ[μ] 0)
    (hw_var : ∀ k, μ[fun ω ↦ w k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ K) (k₀ : ℕ) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω) → Summable (fun k ↦ α k ω ^ 2) →
      Tendsto (fun k ↦ scalarWeightedNoiseIterFrom (fun n ↦ α n ω) (fun n ↦ w n ω) k₀ k)
        atTop (𝓝 0) := by
  filter_upwards [tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar hK hα_meas hα_bnd
    hw_meas hw_L2 hw_zero hw_var] with ω hω hα_not_sum hα_sq_sum
  have hbase := hω hα_not_sum hα_sq_sum
  have hprod : Tendsto (fun k ↦ ∏ m ∈ Finset.Ico k₀ k, (1 - α m ω)) atTop (𝓝 0) := by
    have hzero := tendsto_prod_one_sub_mul_zero (a := fun m ↦ α m ω)
      (fun m ↦ (hα_bnd m ω).1) hα_not_sum (c := 1) zero_lt_one (m := k₀)
      (fun k _ ↦ by simpa using (hα_bnd k ω).2)
    simpa only [one_mul] using hzero
  have hsub :
      (fun k ↦ scalarWeightedNoiseIterFrom (fun n ↦ α n ω) (fun n ↦ w n ω) k₀ k) =
      fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω) (fun n ↦ w n ω) k -
        (∏ m ∈ Finset.Ico k₀ k, (1 - α m ω)) *
          scalarWeightedNoiseIter (fun n ↦ α n ω) (fun n ↦ w n ω) k₀ := rfl
  rw [hsub]
  simpa using hbase.sub (hprod.mul_const _)

end ScalarWeightedNoise

/-! ### Tsitsiklis delayed asynchronous boundedness and convergence -/

section TsitsiklisDelayedAsync

private def vecSupAbs {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)

private lemma abs_le_vecSupAbs {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ vecSupAbs x :=
  Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)

private lemma vecSupAbs_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    0 ≤ vecSupAbs x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (abs_nonneg (x i)).trans (abs_le_vecSupAbs x i)

private lemma vecSupAbs_le {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {M : ℝ}
    (h : ∀ i, |x i| ≤ M) : vecSupAbs x ≤ M :=
  Finset.sup'_le _ _ fun i _ ↦ h i

private def runningBound {ι : Type*} [Fintype ι] [Nonempty ι]
    (G₀ : ℝ) (x : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  max G₀ ((Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
    (fun m ↦ vecSupAbs (x m)))

private lemma runningBound_ge_G₀ {ι : Type*} [Fintype ι] [Nonempty ι]
    (G₀ : ℝ) (x : ℕ → ι → ℝ) (k : ℕ) : G₀ ≤ runningBound G₀ x k :=
  le_max_left _ _

private lemma runningBound_ge_abs {ι : Type*} [Fintype ι] [Nonempty ι]
    (G₀ : ℝ) (x : ℕ → ι → ℝ) {m k : ℕ} (hmk : m ≤ k) (i : ι) :
    |x m i| ≤ runningBound G₀ x k := by
  refine (abs_le_vecSupAbs (x m) i).trans ?_
  refine (Finset.le_sup' (fun n ↦ vecSupAbs (x n)) (Finset.mem_Iic.mpr hmk)).trans ?_
  exact le_max_right _ _

private lemma runningBound_mono {ι : Type*} [Fintype ι] [Nonempty ι]
    (G₀ : ℝ) (x : ℕ → ι → ℝ) : Monotone (runningBound G₀ x) := by
  intro a b hab
  refine max_le_max_left G₀ ?_
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  rw [Finset.mem_Iic] at hm
  exact Finset.le_sup' (fun n ↦ vecSupAbs (x n)) (Finset.mem_Iic.mpr (hm.trans hab))

private lemma stronglyMeasurable_delayedAsyncMatrix
    {Ω ι L : Type*} [MeasurableSpace Ω] [Finite ι] [Finite L]
    {x : ℕ → Ω → ι → ℝ} {τ : Ω → ι → ι → L → ℕ} {k : ℕ}
    (hx : ∀ n ≤ k, ∀ u, StronglyMeasurable (fun ω ↦ x n ω u))
    (hτ : ∀ i u v, Measurable (fun ω ↦ τ ω i u v))
    (hτ_le : ∀ ω i u v, τ ω i u v ≤ k) (i : ι) :
    StronglyMeasurable (fun ω ↦ delayedAsyncMatrix (fun n ↦ x n ω) (τ ω) i) := by
  refine Measurable.stronglyMeasurable ?_
  rw [measurable_pi_iff]
  intro u
  rw [measurable_pi_iff]
  intro v
  have heq : (fun ω ↦ delayedAsyncMatrix (fun n ↦ x n ω) (τ ω) i u v) =
      fun ω ↦ ∑ n ∈ Finset.Iic k, if τ ω i u v = n then x n ω u else 0 := by
    ext ω
    rw [delayedAsyncMatrix_apply,
      Finset.sum_ite_eq (Finset.Iic k) (τ ω i u v) (fun n ↦ x n ω u)]
    split_ifs with hmem
    · rfl
    · exact absurd (Finset.mem_Iic.mpr (hτ_le ω i u v)) hmem
  rw [heq]
  refine Finset.measurable_sum _ fun n hn ↦ ?_
  exact Measurable.ite ((hτ i u v) (measurableSet_singleton n))
    (hx n (Finset.mem_Iic.mp hn) u).measurable measurable_const

private lemma contraction_envelope_bound {ι L : Type*} [Fintype ι] [Nonempty ι]
    [Fintype L] [Nonempty L] {F : ι → (ι → L → ℝ) → ℝ} {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β) :
    let γ := (1 + β) / 2
    let D := (1 + β) * vecSupAbs xStar
    let G₀ := max 1 (D / (γ - β))
    0 < γ ∧ γ < 1 ∧ 0 < G₀ ∧
      ∀ (x : ℕ → ι → ℝ) (τ : ι → ι → L → ℕ) (k : ℕ),
        (∀ i u v, τ i u v ≤ k) →
        ∀ i, |F i (delayedAsyncMatrix x τ i)| ≤ γ * runningBound G₀ x k := by
  intro γ D G₀
  have hβ0 : 0 ≤ β := hF.1
  have hβ1 : β < 1 := hF.2.1
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  have hγ_sub : 0 < γ - β := by dsimp [γ]; linarith
  have hD_nn : 0 ≤ D := mul_nonneg (by linarith) (vecSupAbs_nonneg xStar)
  have hG₀_pos : 0 < G₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hγ_pos, hγ_lt, hG₀_pos, fun x τ k hτ i ↦ ?_⟩
  have h1 : |F i (delayedAsyncMatrix x τ i) - xStar i| ≤
      β * Finset.univ.sup' Finset.univ_nonempty
        (fun p : ι × L ↦ |x (τ i p.1 p.2) p.1 - xStar p.1|) := hF.2.2 i _
  have h2 : Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × L ↦ |x (τ i p.1 p.2) p.1 - xStar p.1|) ≤
      runningBound G₀ x k + vecSupAbs xStar := by
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    calc |x (τ i p.1 p.2) p.1 - xStar p.1|
        ≤ |x (τ i p.1 p.2) p.1| + |xStar p.1| := abs_sub _ _
      _ ≤ runningBound G₀ x k + vecSupAbs xStar :=
          add_le_add (runningBound_ge_abs G₀ x (hτ i p.1 p.2) p.1) (abs_le_vecSupAbs xStar p.1)
  have h3 :
      |F i (delayedAsyncMatrix x τ i)| ≤ γ * runningBound G₀ x k + (β - γ) * G₀ + D := by
    have htri : |F i (delayedAsyncMatrix x τ i)| ≤
        |F i (delayedAsyncMatrix x τ i) - xStar i| + |xStar i| := by
      have : F i (delayedAsyncMatrix x τ i) =
          (F i (delayedAsyncMatrix x τ i) - xStar i) + xStar i := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have hle1 : |F i (delayedAsyncMatrix x τ i)| ≤ β * runningBound G₀ x k + D := by
      calc |F i (delayedAsyncMatrix x τ i)|
          ≤ β * (runningBound G₀ x k + vecSupAbs xStar) + vecSupAbs xStar :=
            htri.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hβ0))
              (abs_le_vecSupAbs xStar i))
        _ = β * runningBound G₀ x k + D := by dsimp [D]; ring
    have hM_ge : G₀ ≤ runningBound G₀ x k := runningBound_ge_G₀ G₀ x k
    nlinarith
  have hG₀_ge : D / (γ - β) ≤ G₀ := le_max_right _ _
  have hDG : (β - γ) * G₀ + D ≤ 0 := by
    have := (div_le_iff₀ hγ_sub).mp hG₀_ge
    linarith
  linarith

/-- **Tsitsiklis delayed asynchronous boundedness theorem**: under componentwise sup-norm
contraction, step sizes `α_k(i) ∈ [0, 1]` with `∑_k α_k(i) = ∞` and `∑_k α_k(i)^2 < ∞`
a.s., delays `τ_k(i, u, v) ≤ k`, and `L^2` martingale-difference noise with quadratic
history-norm conditional variance bound, the iterates `(x_k)_{k ∈ ℕ}` are almost surely
uniformly bounded. -/
theorem ae_bddAbove_norm_delayedAsync
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ}
    {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i =
      x k ω i + α k ω i *
        (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ k i, |x k ω i| ≤ M := by
  let γ : ℝ := (1 + β) / 2
  let D : ℝ := (1 + β) * vecSupAbs xStar
  let G₀ : ℝ := max 1 (D / (γ - β))
  obtain ⟨hγ_pos, hγ_lt, hG₀_pos, hF_env⟩ := contraction_envelope_bound hF
  let M : ℕ → Ω → ℝ := fun k ω ↦ runningBound G₀ (fun m ↦ x m ω) k
  have hx_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ x k ω i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact hx₀_meas
      | succ m =>
        intro i
        have hαm : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ α m ω i) :=
          (hα_meas m i).mono (ℱ.mono (Nat.le_succ m))
        have hxm : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ x m ω i) :=
          (ih m (Nat.lt_succ_self m) i).mono (ℱ.mono (Nat.le_succ m))
        have hX_meas : StronglyMeasurable[ℱ m]
            (fun ω : Ω ↦ delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) :=
          @stronglyMeasurable_delayedAsyncMatrix Ω ι L (ℱ m) _ _ x (τ m) m
            (fun n hn u ↦ (ih n (Nat.lt_succ_of_le hn) u).mono (ℱ.mono hn))
            (hτ_meas m) (hτ_le m) i
        have hFm : StronglyMeasurable[ℱ (m + 1)]
            (fun ω ↦ F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i)) :=
          (((hF_meas i).comp hX_meas.measurable).stronglyMeasurable).mono
            (ℱ.mono (Nat.le_succ m))
        have hbody : StronglyMeasurable[ℱ (m + 1)]
            (fun ω ↦ x m ω i + α m ω i *
              (F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) - x m ω i + w m ω i)) :=
          hxm.add (hαm.mul ((hFm.sub hxm).add (hw_meas m i)))
        have h_eq : (fun ω ↦ x m ω i + α m ω i *
            (F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) - x m ω i + w m ω i)) =
            fun ω ↦ x (m + 1) ω i :=
          funext fun ω ↦ (hrec m ω i).symm
        rwa [← h_eq]
  have hM_meas : ∀ k, StronglyMeasurable[ℱ k] (M k) := fun k ↦ by
    let _ : MeasurableSpace Ω := ℱ k
    exact stronglyMeasurable_const.sup
      (stronglyMeasurable_finset_sup' (Finset.Iic k)
        ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩ (fun m ω ↦ vecSupAbs (x m ω))
        fun m hm ↦ stronglyMeasurable_finset_sup' Finset.univ Finset.univ_nonempty
          (fun u ω ↦ |x m ω u|)
          fun u _ ↦ ((hx_meas m u).mono (ℱ.mono (Finset.mem_Iic.mp hm))).norm)
  let K_tilde : ℝ := A / G₀ ^ 2 + B
  have hK_tilde_nn : 0 ≤ K_tilde := by positivity
  have hW_conv : ∀ i : ι, ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω i)
        (fun n ↦ w n ω i / M n ω) k) atTop (𝓝 0) := by
    intro i
    let w_tilde : ℕ → Ω → ℝ := fun k ω ↦ w k ω i / M k ω
    have hw_tilde_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (w_tilde k) := fun k ↦
      (hw_meas k i).div ((hM_meas k).mono (ℱ.mono (Nat.le_succ k)))
    have hw_tilde_L2 : ∀ k, MemLp (w_tilde k) 2 μ := fun k ↦ by
      have hinv_meas : AEStronglyMeasurable (fun ω ↦ (M k ω)⁻¹) μ :=
        ((hM_meas k).mono (ℱ.le k)).measurable.inv.stronglyMeasurable.aestronglyMeasurable
      have hinv_bdd : ∀ ω, ‖(M k ω)⁻¹‖ ≤ G₀⁻¹ := fun ω ↦ by
        have hM_ge : G₀ ≤ M k ω := runningBound_ge_G₀ G₀ (fun m ↦ x m ω) k
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hG₀_pos hM_ge))]
        exact inv_anti₀ hG₀_pos hM_ge
      simpa only [w_tilde, div_eq_inv_mul] using
        memLp_mul_of_bdd (C := G₀⁻¹) hinv_meas (ae_of_all _ hinv_bdd) (hw_L2 k i)
    have hw_tilde_zero : ∀ k, μ[w_tilde k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
      have hpull : μ[fun ω ↦ (M k ω)⁻¹ * w k ω i | ℱ k] =ᵐ[μ]
          fun ω ↦ (M k ω)⁻¹ * μ[fun ω' ↦ w k ω' i | ℱ k] ω :=
        condExp_mul_of_stronglyMeasurable_left (hM_meas k).measurable.inv.stronglyMeasurable
          ((hw_tilde_L2 k).integrable one_le_two |>.congr
            (ae_of_all _ fun ω ↦ by dsimp [w_tilde]; rw [div_eq_inv_mul]))
          ((hw_L2 k i).integrable one_le_two)
      have hce : μ[w_tilde k | ℱ k] =ᵐ[μ] μ[fun ω ↦ (M k ω)⁻¹ * w k ω i | ℱ k] :=
        condExp_congr_ae (ae_of_all _ fun ω ↦ by dsimp [w_tilde]; rw [div_eq_inv_mul])
      filter_upwards [hce, hpull, hw_zero k i] with ω h1 h2 h3
      rw [Pi.zero_apply, h1, h2, h3, Pi.zero_apply, mul_zero]
    have hw_tilde_var :
        ∀ k, μ[fun ω ↦ w_tilde k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ K_tilde := fun k ↦ by
      have hw_sq_int : Integrable (fun ω ↦ w k ω i ^ 2) μ := by
        simpa using (hw_L2 k i).integrable_norm_pow (by norm_num)
      have hwt_sq_int : Integrable (fun ω ↦ w_tilde k ω ^ 2) μ := by
        simpa using (hw_tilde_L2 k).integrable_norm_pow (by norm_num)
      have heq_fn :
          (fun ω ↦ w_tilde k ω ^ 2) = fun ω ↦ (M k ω)⁻¹ ^ 2 * w k ω i ^ 2 := by
        ext ω; dsimp [w_tilde]; rw [div_eq_inv_mul, mul_pow]
      have hpull : μ[fun ω ↦ (M k ω)⁻¹ ^ 2 * w k ω i ^ 2 | ℱ k] =ᵐ[μ]
          fun ω ↦ (M k ω)⁻¹ ^ 2 * μ[fun ω' ↦ w k ω' i ^ 2 | ℱ k] ω :=
        condExp_mul_of_stronglyMeasurable_left
          ((hM_meas k).measurable.inv.stronglyMeasurable.pow 2)
          (hwt_sq_int.congr (ae_of_all _ fun ω ↦ congrFun heq_fn ω)) hw_sq_int
      filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun heq_fn ω), hpull,
        hw_var k i] with ω h1 h2 h3
      rw [h1, h2]
      have hM_ge_G : G₀ ≤ M k ω := runningBound_ge_G₀ G₀ (fun m ↦ x m ω) k
      have hM_pos : 0 < M k ω := lt_of_lt_of_le hG₀_pos hM_ge_G
      have hsup_le : (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
          (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2) ≤
          M k ω ^ 2 := by
        refine Finset.sup'_le _ _ fun m hm ↦ ?_
        have h1' : Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|) ≤ M k ω :=
          Finset.sup'_le _ _ fun u _ ↦
            runningBound_ge_abs G₀ (fun n ↦ x n ω) (Finset.mem_Iic.mp hm) u
        exact pow_le_pow_left₀ (vecSupAbs_nonneg _) h1' 2
      have hvar_le : μ[fun ω' ↦ w k ω' i ^ 2 | ℱ k] ω ≤ A + B * M k ω ^ 2 :=
        h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsup_le hB) A)
      calc (M k ω)⁻¹ ^ 2 * μ[fun ω' ↦ w k ω' i ^ 2 | ℱ k] ω
          ≤ (M k ω)⁻¹ ^ 2 * (A + B * M k ω ^ 2) :=
            mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = A / M k ω ^ 2 + B := by field_simp
        _ ≤ A / G₀ ^ 2 + B := add_le_add_left
            (div_le_div_of_nonneg_left hA (sq_pos_of_pos hG₀_pos)
              (pow_le_pow_left₀ hG₀_pos.le hM_ge_G 2)) B
    filter_upwards [tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar hK_tilde_nn
      (fun k ↦ hα_meas k i) (fun k ω ↦ hα_bnd k ω i) hw_tilde_meas hw_tilde_L2
      hw_tilde_zero hw_tilde_var, hα_div i, hα_sq i] with ω hω hdiv hsq
    exact hω hdiv hsq
  filter_upwards [ae_all_iff.mpr hW_conv] with ω hWω
  let ε : ℝ := (1 - γ) / 4
  have hε_pos : 0 < ε := by dsimp [ε, γ]; linarith
  have hk₀_ex : ∀ i : ι, ∃ Kᵢ : ℕ, ∀ k ≥ Kᵢ,
      |scalarWeightedNoiseIter (fun n ↦ α n ω i) (fun n ↦ w n ω i / M n ω) k| ≤
        ε / 2 := by
    intro i
    obtain ⟨Kᵢ, hKᵢ⟩ := eventually_atTop.mp
      ((hWω i).eventually (Metric.closedBall_mem_nhds 0 (half_pos hε_pos)))
    exact ⟨Kᵢ, fun k hk ↦ by simpa [Real.dist_eq] using hKᵢ k hk⟩
  choose K_map hK_map using hk₀_ex
  let k₀ : ℕ := Finset.univ.sup K_map
  have hW_small : ∀ i : ι, ∀ k ≥ k₀,
      |scalarWeightedNoiseIterFrom (fun n ↦ α n ω i)
        (fun n ↦ w n ω i / M n ω) k₀ k| ≤ ε := by
    intro i k hk
    have hk₀_ge : K_map i ≤ k₀ := Finset.le_sup (Finset.mem_univ i)
    have h1 := hK_map i k (hk₀_ge.trans hk)
    have h2 := hK_map i k₀ hk₀_ge
    have hprod_le : |∏ m ∈ Finset.Ico k₀ k, (1 - α m ω i)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun m _ ↦ by linarith [(hα_bnd m ω i).2])]
      exact Finset.prod_le_one₀
        (fun m _ ↦ by linarith [(hα_bnd m ω i).2])
        (fun m _ ↦ by linarith [(hα_bnd m ω i).1])
    dsimp [scalarWeightedNoiseIterFrom]
    calc |scalarWeightedNoiseIter (fun n ↦ α n ω i) (fun n ↦ w n ω i / M n ω) k -
            (∏ m ∈ Finset.Ico k₀ k, (1 - α m ω i)) *
              scalarWeightedNoiseIter (fun n ↦ α n ω i) (fun n ↦ w n ω i / M n ω) k₀|
        ≤ |scalarWeightedNoiseIter (fun n ↦ α n ω i) (fun n ↦ w n ω i / M n ω) k| +
            |∏ m ∈ Finset.Ico k₀ k, (1 - α m ω i)| *
              |scalarWeightedNoiseIter (fun n ↦ α n ω i)
                (fun n ↦ w n ω i / M n ω) k₀| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ε / 2 + 1 * (ε / 2) :=
          add_le_add h1 (mul_le_mul hprod_le h2 (abs_nonneg _) zero_le_one)
      _ = ε := by ring
  let Wf : ℕ → ι → ℝ := fun k i ↦
    scalarWeightedNoiseIterFrom (fun n ↦ α n ω i) (fun n ↦ w n ω i / M n ω) k₀ k
  let R : ℕ → ℝ := fun m ↦ (γ + ε) * M m ω + (1 - γ - ε) * M k₀ ω
  have h1ge : 0 < 1 - γ - ε := by dsimp [ε, γ]; linarith
  have hM_mono : Monotone (fun m ↦ M m ω) := runningBound_mono G₀ (fun m ↦ x m ω)
  have hF_bd : ∀ m i, |F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i)| ≤ γ * M m ω :=
    fun m i ↦ hF_env (fun n ↦ x n ω) (τ m ω) m (fun i' u v ↦ hτ_le m ω i' u v) i
  have hz_ind : ∀ d : ℕ, ∀ i : ι,
      |x (k₀ + d) ω i - M (k₀ + d) ω * Wf (k₀ + d) i| ≤ R (k₀ + d) := by
    intro d
    induction d with
    | zero =>
      intro i
      simp only [Nat.add_zero, Wf, scalarWeightedNoiseIterFrom_self, mul_zero, sub_zero]
      have hx_le : |x k₀ ω i| ≤ M k₀ ω :=
        runningBound_ge_abs G₀ (fun n ↦ x n ω) le_rfl i
      dsimp [R]; linarith
    | succ d ih =>
      intro i
      let m := k₀ + d
      have hm_ge : k₀ ≤ m := Nat.le_add_right k₀ d
      have hM_pos : 0 < M m ω :=
        lt_of_lt_of_le hG₀_pos (runningBound_ge_G₀ G₀ (fun n ↦ x n ω) m)
      have hWf_succ : Wf (m + 1) i = (1 - α m ω i) * Wf m i + α m ω i * (w m ω i / M m ω) :=
        scalarWeightedNoiseIterFrom_succ _ _ hm_ge
      have hMW_succ : M m ω * Wf (m + 1) i =
          (1 - α m ω i) * (M m ω * Wf m i) + α m ω i * w m ω i := by
        rw [hWf_succ]
        have : M m ω * (w m ω i / M m ω) = w m ω i := mul_div_cancel₀ _ hM_pos.ne'
        calc M m ω * ((1 - α m ω i) * Wf m i + α m ω i * (w m ω i / M m ω))
            = (1 - α m ω i) * (M m ω * Wf m i) +
                α m ω i * (M m ω * (w m ω i / M m ω)) := by ring
          _ = (1 - α m ω i) * (M m ω * Wf m i) + α m ω i * w m ω i := by rw [this]
      have hz_eq : x (m + 1) ω i - M (m + 1) ω * Wf (m + 1) i =
          (1 - α m ω i) * (x m ω i - M m ω * Wf m i) +
            α m ω i * F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) -
            (M (m + 1) ω - M m ω) * Wf (m + 1) i := by
        rw [hrec m ω i]
        linear_combination -hMW_succ
      have hRm_ge : γ * M m ω ≤ R m := by
        have hMk₀_nn : 0 ≤ M k₀ ω :=
          hG₀_pos.le.trans (runningBound_ge_G₀ G₀ (fun n ↦ x n ω) k₀)
        dsimp [R, ε, γ]
        nlinarith [hM_pos, hMk₀_nn, hF.2.1]
      have hα0 : 0 ≤ α m ω i := (hα_bnd m ω i).1
      have h1mα0 : 0 ≤ 1 - α m ω i := by linarith [(hα_bnd m ω i).2]
      have hMd : 0 ≤ M (m + 1) ω - M m ω := sub_nonneg.mpr (hM_mono (Nat.le_succ m))
      have hWf_bd : |Wf (m + 1) i| ≤ ε := hW_small i (m + 1) (hm_ge.trans (Nat.le_succ m))
      change |x (m + 1) ω i - M (m + 1) ω * Wf (m + 1) i| ≤ R (m + 1)
      calc |x (m + 1) ω i - M (m + 1) ω * Wf (m + 1) i|
          ≤ |(1 - α m ω i) * (x m ω i - M m ω * Wf m i) +
              α m ω i * F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i)| +
              |(M (m + 1) ω - M m ω) * Wf (m + 1) i| := by
            rw [hz_eq]; exact abs_sub _ _
        _ ≤ (1 - α m ω i) * |x m ω i - M m ω * Wf m i| +
              α m ω i * |F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i)| +
              (M (m + 1) ω - M m ω) * |Wf (m + 1) i| := by
            refine add_le_add ((abs_add_le _ _).trans ?_) ?_
            · rw [abs_mul, abs_mul, abs_of_nonneg h1mα0, abs_of_nonneg hα0]
            · rw [abs_mul, abs_of_nonneg hMd]
        _ ≤ (1 - α m ω i) * R m + α m ω i * R m + (M (m + 1) ω - M m ω) * ε := by
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (ih i) h1mα0)
              (mul_le_mul_of_nonneg_left ((hF_bd m i).trans hRm_ge) hα0))
              (mul_le_mul_of_nonneg_left hWf_bd hMd)
        _ = γ * M m ω + ε * M (m + 1) ω + (1 - γ - ε) * M k₀ ω := by
            dsimp [R]; ring
        _ ≤ γ * M (m + 1) ω + ε * M (m + 1) ω + (1 - γ - ε) * M k₀ ω := by
            dsimp [ε, γ]
            nlinarith [hM_mono (Nat.le_succ m)]
        _ = R (m + 1) := by dsimp [R]; ring
  have hM_bound : ∀ k ≥ k₀, M k ω ≤ (3 / 2 : ℝ) * M k₀ ω := by
    intro k hk
    have hM_le_rhs : M k ω ≤ (γ + 2 * ε) * M k ω + (1 - γ - ε) * M k₀ ω := by
      have hG₀_le : G₀ ≤ (γ + 2 * ε) * M k ω + (1 - γ - ε) * M k₀ ω := by
        have h1 : G₀ ≤ M k₀ ω := runningBound_ge_G₀ G₀ (fun m ↦ x m ω) k₀
        have h2 : M k₀ ω ≤ M k ω := hM_mono hk
        have hM_nn : 0 ≤ M k ω := (hG₀_pos.le.trans h1).trans h2
        dsimp [ε, γ]
        nlinarith
      refine max_le hG₀_le (Finset.sup'_le _ _ fun m hm ↦ ?_)
      rw [Finset.mem_Iic] at hm
      refine vecSupAbs_le fun i ↦ ?_
      by_cases hmk₀ : k₀ ≤ m
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk₀
        have hz := hz_ind d i
        have hWf_bd := hW_small i (k₀ + d) hmk₀
        have hM_nn : 0 ≤ M (k₀ + d) ω :=
          hG₀_pos.le.trans (runningBound_ge_G₀ G₀ (fun n ↦ x n ω) (k₀ + d))
        have htri : |x (k₀ + d) ω i| ≤
            |x (k₀ + d) ω i - M (k₀ + d) ω * Wf (k₀ + d) i| +
              M (k₀ + d) ω * |Wf (k₀ + d) i| := by
          have : x (k₀ + d) ω i =
              (x (k₀ + d) ω i - M (k₀ + d) ω * Wf (k₀ + d) i) +
                M (k₀ + d) ω * Wf (k₀ + d) i := by
            ring
          conv_lhs => rw [this]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hM_nn])
        have hMm_le_Mk : M (k₀ + d) ω ≤ M k ω := hM_mono hm
        calc |x (k₀ + d) ω i|
            ≤ R (k₀ + d) + M (k₀ + d) ω * ε :=
              htri.trans (add_le_add hz (mul_le_mul_of_nonneg_left hWf_bd hM_nn))
          _ = (γ + 2 * ε) * M (k₀ + d) ω + (1 - γ - ε) * M k₀ ω := by dsimp [R]; ring
          _ ≤ (γ + 2 * ε) * M k ω + (1 - γ - ε) * M k₀ ω := by
              dsimp [ε, γ]
              nlinarith
      · push Not at hmk₀
        have hx_le : |x m ω i| ≤ M k₀ ω :=
          runningBound_ge_abs G₀ (fun n ↦ x n ω) hmk₀.le i
        have h2 : M k₀ ω ≤ M k ω := hM_mono hk
        have hM_nn : 0 ≤ M k ω :=
          hG₀_pos.le.trans (runningBound_ge_G₀ G₀ (fun n ↦ x n ω) k)
        dsimp [ε, γ]
        nlinarith
    have hcoeff : 1 - (γ + 2 * ε) = (1 - γ) / 2 := by dsimp [ε]; ring
    have hcoeff2 : 1 - γ - ε = 3 * (1 - γ) / 4 := by dsimp [ε]; ring
    have h1mγ : 0 < 1 - γ := by dsimp [γ]; linarith
    dsimp [ε, γ] at hM_le_rhs ⊢
    nlinarith
  refine ⟨(3 / 2 : ℝ) * M k₀ ω, fun k i ↦ ?_⟩
  by_cases hk : k₀ ≤ k
  · exact (runningBound_ge_abs G₀ (fun m ↦ x m ω) le_rfl i).trans (hM_bound k hk)
  · push Not at hk
    have hM_nn : 0 ≤ M k₀ ω :=
      hG₀_pos.le.trans (runningBound_ge_G₀ G₀ (fun m ↦ x m ω) k₀)
    exact (runningBound_ge_abs G₀ (fun m ↦ x m ω) hk.le i).trans (by linarith)

/-- Corollary of `ae_bddAbove_norm_delayedAsync` under a linear conditional-variance bound
`𝔼[w_k(i)^2 | ℱ_k] ≤ A + B max_{m ≤ k} ‖x_m‖_∞`. -/
theorem ae_bddAbove_norm_delayedAsync_of_linear_condVar
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ}
    {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i =
      x k ω i + α k ω i *
        (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|))) :
    ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ k i, |x k ω i| ≤ M := by
  refine ae_bddAbove_norm_delayedAsync hF hrec hτ_le hα_bnd hα_div hα_sq hx₀_meas hw_meas
    hα_meas hτ_meas hF_meas hw_L2 hw_zero (A := A + B) (B := B) (by positivity) hB fun k i ↦ ?_
  filter_upwards [hw_var k i] with ω hω
  refine hω.trans ?_
  have hsup_le : (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
      (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ≤
      1 + (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2) := by
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    let s := Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)
    have hs_nn : 0 ≤ s := vecSupAbs_nonneg (x m ω)
    have hs_le : s ≤ 1 + s ^ 2 := by nlinarith
    exact hs_le.trans (add_le_add_right
      (Finset.le_sup'
        (fun n ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x n ω u|)) ^ 2) hm) 1)
  nlinarith

/-- **Tsitsiklis delayed asynchronous convergence theorem**: under the hypotheses of
`ae_bddAbove_norm_delayedAsync` together with almost-sure divergence of the delayed indices
`τ_k(i, u, v) → ∞`, the iterates `x_k` converge almost surely to the unique fixed point
`xStar`. -/
theorem ae_tendsto_delayedAsync
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ}
    {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i =
      x k ω i + α k ω i *
        (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hτ_tendsto : ∀ i u v, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ τ k ω i u v) atTop atTop)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  have hx_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ x k ω i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact hx₀_meas
      | succ m =>
        intro i
        have hαm : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ α m ω i) :=
          (hα_meas m i).mono (ℱ.mono (Nat.le_succ m))
        have hxm : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ x m ω i) :=
          (ih m (Nat.lt_succ_self m) i).mono (ℱ.mono (Nat.le_succ m))
        have hX_meas : StronglyMeasurable[ℱ m]
            (fun ω : Ω ↦ delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) :=
          @stronglyMeasurable_delayedAsyncMatrix Ω ι L (ℱ m) _ _ x (τ m) m
            (fun n hn u ↦ (ih n (Nat.lt_succ_of_le hn) u).mono (ℱ.mono hn))
            (hτ_meas m) (hτ_le m) i
        have hFm : StronglyMeasurable[ℱ (m + 1)]
            (fun ω ↦ F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i)) :=
          (((hF_meas i).comp hX_meas.measurable).stronglyMeasurable).mono
            (ℱ.mono (Nat.le_succ m))
        have hbody : StronglyMeasurable[ℱ (m + 1)]
            (fun ω ↦ x m ω i + α m ω i *
              (F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) - x m ω i + w m ω i)) :=
          hxm.add (hαm.mul ((hFm.sub hxm).add (hw_meas m i)))
        have h_eq : (fun ω ↦ x m ω i + α m ω i *
            (F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) - x m ω i + w m ω i)) =
            fun ω ↦ x (m + 1) ω i :=
          funext fun ω ↦ (hrec m ω i).symm
        rwa [← h_eq]
  let M₀ : ℕ → Ω → ℝ := fun k ω ↦ runningBound 1 (fun m ↦ x m ω) k
  have hM₀_meas : ∀ k, StronglyMeasurable[ℱ k] (M₀ k) := fun k ↦ by
    let _ : MeasurableSpace Ω := ℱ k
    exact stronglyMeasurable_const.sup
      (stronglyMeasurable_finset_sup' (Finset.Iic k)
        ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩ (fun m ω ↦ vecSupAbs (x m ω))
        fun m hm ↦ stronglyMeasurable_finset_sup' Finset.univ Finset.univ_nonempty
          (fun u ω ↦ |x m ω u|)
          fun u _ ↦ ((hx_meas m u).mono (ℱ.mono (Finset.mem_Iic.mp hm))).norm)
  have hW_trunc_conv : ∀ (N : ℕ) (i : ι), ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω i)
        (fun n ↦ {ω' | M₀ n ω' ≤ (N : ℝ)}.indicator (fun ω' ↦ w n ω' i) ω) k)
        atTop (𝓝 0) := by
    intro N i
    let E : ℕ → Set Ω := fun k ↦ {ω' | M₀ k ω' ≤ (N : ℝ)}
    have hE_meas : ∀ k, MeasurableSet[ℱ k] (E k) := fun k ↦
      (hM₀_meas k).measurableSet_le stronglyMeasurable_const
    let wN : ℕ → Ω → ℝ := fun k ω ↦ (E k).indicator (fun ω' ↦ w k ω' i) ω
    have hwN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (wN k) := fun k ↦
      (hw_meas k i).indicator ((ℱ.mono (Nat.le_succ k)) _ (hE_meas k))
    have hwN_L2 : ∀ k, MemLp (wN k) 2 μ := fun k ↦
      (hw_L2 k i).indicator ((ℱ.le k) _ (hE_meas k)).nullMeasurableSet
    have hwN_zero : ∀ k, μ[wN k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
      have hpull : μ[(E k).indicator (fun ω' ↦ w k ω' i) | ℱ k] =ᵐ[μ]
          (E k).indicator μ[fun ω' ↦ w k ω' i | ℱ k] :=
        condExp_indicator ((hw_L2 k i).integrable one_le_two) (hE_meas k)
      filter_upwards [hpull, hw_zero k i] with ω hp hz
      rw [Pi.zero_apply, hp]
      by_cases hωE : ω ∈ E k
      · simp [hωE, hz]
      · simp [hωE]
    have hwN_var :
        ∀ k, μ[fun ω ↦ wN k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ A + B * (N : ℝ) ^ 2 := by
      intro k
      have hw_sq_int : Integrable (fun ω ↦ w k ω i ^ 2) μ := by
        simpa using (hw_L2 k i).integrable_norm_pow (by norm_num)
      have heq_ind : (fun ω ↦ wN k ω ^ 2) = (E k).indicator (fun ω ↦ w k ω i ^ 2) := by
        ext ω; dsimp [wN]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
      have hpull : μ[(E k).indicator (fun ω ↦ w k ω i ^ 2) | ℱ k] =ᵐ[μ]
          (E k).indicator μ[fun ω ↦ w k ω i ^ 2 | ℱ k] :=
        condExp_indicator hw_sq_int (hE_meas k)
      filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun heq_ind ω), hpull,
        hw_var k i] with ω h1 h2 h3
      rw [h1, h2]
      by_cases hωE : ω ∈ E k
      · rw [Set.indicator_of_mem hωE]
        have hMN : M₀ k ω ≤ (N : ℝ) := hωE
        have hsup_le : (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
            (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2) ≤
            (N : ℝ) ^ 2 := by
          refine Finset.sup'_le _ _ fun m hm ↦ ?_
          have h1' : Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|) ≤ M₀ k ω :=
            Finset.sup'_le _ _ fun u _ ↦
              runningBound_ge_abs 1 (fun n ↦ x n ω) (Finset.mem_Iic.mp hm) u
          exact pow_le_pow_left₀ (vecSupAbs_nonneg _) (h1'.trans hMN) 2
        exact h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsup_le hB) A)
      · rw [Set.indicator_of_notMem hωE]
        positivity
    filter_upwards [tendsto_scalarWeightedNoiseIter_zero_of_bounded_condVar (by positivity)
      (fun k ↦ hα_meas k i) (fun k ω ↦ hα_bnd k ω i) hwN_meas hwN_L2 hwN_zero hwN_var,
      hα_div i, hα_sq i] with ω hω hdiv hsq
    exact hω hdiv hsq
  have hτ_all : ∀ᵐ ω ∂μ, ∀ i u v, Tendsto (fun k ↦ τ k ω i u v) atTop atTop :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hτ_tendsto i u v
  filter_upwards [ae_bddAbove_norm_delayedAsync hF hrec hτ_le hα_bnd hα_div hα_sq hx₀_meas
    hw_meas hα_meas hτ_meas hF_meas hw_L2 hw_zero hA hB hw_var,
    ae_all_iff.mpr (fun N ↦ ae_all_iff.mpr (hW_trunc_conv N)),
    hτ_all, ae_all_iff.mpr hα_div, ae_all_iff.mpr hα_sq]
    with ω ⟨M_bd, hM_bd⟩ hWN hτω hdivω hsqω
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 M_bd)
  have hM₀_le_N : ∀ k, M₀ k ω ≤ (N : ℝ) := fun k ↦ by
    refine max_le ((le_max_left 1 M_bd).trans hN) (Finset.sup'_le _ _ fun m _ ↦ ?_)
    exact (vecSupAbs_le fun i ↦ hM_bd m i).trans ((le_max_right 1 M_bd).trans hN)
  have hW_zero : ∀ i : ι, Tendsto
      (fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω i) (fun n ↦ w n ω i) k)
      atTop (𝓝 0) := by
    intro i
    have heq : (fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω i) (fun n ↦ w n ω i) k) =
        fun k ↦ scalarWeightedNoiseIter (fun n ↦ α n ω i)
          (fun n ↦ {ω' | M₀ n ω' ≤ (N : ℝ)}.indicator (fun ω' ↦ w n ω' i) ω) k := by
      ext k
      induction k with
      | zero => rfl
      | succ m ih =>
        simp only [scalarWeightedNoiseIter_succ, ih]
        rw [Set.indicator_of_mem (hM₀_le_N m)]
    rw [heq]
    exact hWN N i
  have hWf_zero : ∀ (i : ι) (k₀ : ℕ), Tendsto
      (fun k ↦ scalarWeightedNoiseIterFrom (fun n ↦ α n ω i) (fun n ↦ w n ω i) k₀ k)
      atTop (𝓝 0) := by
    intro i k₀
    have hprod :
        Tendsto (fun k ↦ ∏ m ∈ Finset.Ico k₀ k, (1 - α m ω i)) atTop (𝓝 0) := by
      have hz := tendsto_prod_one_sub_mul_zero (a := fun m ↦ α m ω i)
        (fun m ↦ (hα_bnd m ω i).1) (hdivω i) (c := 1) zero_lt_one (m := k₀)
        (fun k _ ↦ by simpa using (hα_bnd k ω i).2)
      simpa only [one_mul] using hz
    simpa [scalarWeightedNoiseIterFrom] using (hW_zero i).sub (hprod.mul_const _)
  let D₀ : ℝ := max 1 (M_bd + vecSupAbs xStar)
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD₀_init : ∀ k, vecSupAbs (fun i ↦ x k ω i - xStar i) ≤ D₀ := fun k ↦ by
    refine vecSupAbs_le fun i ↦ ?_
    calc |x k ω i - xStar i|
        ≤ |x k ω i| + |xStar i| := abs_sub _ _
      _ ≤ M_bd + vecSupAbs xStar := add_le_add (hM_bd k i) (abs_le_vecSupAbs xStar i)
      _ ≤ D₀ := le_max_right _ _
  let q : ℝ := (1 + β) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith [hF.1]
  have hq_lt : q < 1 := by dsimp [q]; linarith [hF.2.1]
  have hstep_shrink : ∀ (ks : ℕ) (Ds : ℝ), 0 < Ds →
      (∀ k ≥ ks, vecSupAbs (fun i ↦ x k ω i - xStar i) ≤ Ds) →
      ∃ ks1 ≥ ks, ∀ k ≥ ks1, vecSupAbs (fun i ↦ x k ω i - xStar i) ≤ q * Ds := by
    intro ks Ds hDs hDs_bd
    have hτ_ex : ∀ (i u : ι) (v : L), ∃ K_iuv : ℕ, ∀ k ≥ K_iuv, ks ≤ τ k ω i u v :=
      fun i u v ↦ eventually_atTop.mp ((hτω i u v).eventually (eventually_ge_atTop ks))
    choose K_tau hK_tau using hτ_ex
    let τs : ℕ := max ks (Finset.univ.sup (fun p : ι × ι × L ↦ K_tau p.1 p.2.1 p.2.2))
    have hτs_ge : ks ≤ τs := le_max_left _ _
    have hτ_ge_ks : ∀ k ≥ τs, ∀ i u v, ks ≤ τ k ω i u v := fun k hk i u v ↦
      hK_tau i u v k
        ((Finset.le_sup (Finset.mem_univ (i, u, v))).trans ((le_max_right _ _).trans hk))
    let Y : ℕ → ι → ℝ := fun k i ↦
      (∏ m ∈ Finset.Ico τs k, (1 - α m ω i)) * (Ds - β * Ds) + β * Ds
    have hY_self : ∀ i, Y τs i = Ds := fun i ↦ by simp [Y]
    have hY_succ : ∀ k ≥ τs, ∀ i,
        Y (k + 1) i = (1 - α k ω i) * Y k i + α k ω i * (β * Ds) := by
      intro k hk i
      dsimp [Y]
      rw [Finset.prod_Ico_succ_top hk]
      ring
    have hY_tendsto : ∀ i, Tendsto (fun k ↦ Y k i) atTop (𝓝 (β * Ds)) := by
      intro i
      have hprod :
          Tendsto (fun k ↦ ∏ m ∈ Finset.Ico τs k, (1 - α m ω i)) atTop (𝓝 0) := by
        have hz := tendsto_prod_one_sub_mul_zero (a := fun m ↦ α m ω i)
          (fun m ↦ (hα_bnd m ω i).1) (hdivω i) (c := 1) zero_lt_one (m := τs)
          (fun k _ ↦ by simpa using (hα_bnd k ω i).2)
        simpa only [one_mul] using hz
      simpa [Y] using (hprod.mul_const (Ds - β * Ds)).add tendsto_const_nhds
    let Wf_τ : ℕ → ι → ℝ := fun k i ↦
      scalarWeightedNoiseIterFrom (fun n ↦ α n ω i) (fun n ↦ w n ω i) τs k
    have hsqueeze : ∀ d : ℕ, ∀ i,
        -Y (τs + d) i + Wf_τ (τs + d) i ≤ x (τs + d) ω i - xStar i ∧
          x (τs + d) ω i - xStar i ≤ Y (τs + d) i + Wf_τ (τs + d) i := by
      intro d
      induction d with
      | zero =>
        intro i
        simp only [hY_self, Wf_τ, scalarWeightedNoiseIterFrom_self, add_zero]
        have habs : |x τs ω i - xStar i| ≤ Ds :=
          (abs_le_vecSupAbs (fun j ↦ x τs ω j - xStar j) i).trans (hDs_bd τs hτs_ge)
        exact abs_le.mp habs
      | succ d ih =>
        intro i
        let m := τs + d
        have hm_ge : τs ≤ m := Nat.le_add_right τs d
        have hF_bd :
            |F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) - xStar i| ≤ β * Ds := by
          refine (hF.2.2 i _).trans (mul_le_mul_of_nonneg_left ?_ hF.1)
          refine Finset.sup'_le _ _ fun p _ ↦ ?_
          exact (abs_le_vecSupAbs (fun j ↦ x (τ m ω i p.1 p.2) ω j - xStar j) p.1).trans
            (hDs_bd _ (hτ_ge_ks m hm_ge i p.1 p.2))
        obtain ⟨hF_lo, hF_hi⟩ := abs_le.mp hF_bd
        have hα0 : 0 ≤ α m ω i := (hα_bnd m ω i).1
        have h1mα0 : 0 ≤ 1 - α m ω i := by linarith [(hα_bnd m ω i).2]
        have hdiff_eq : x (m + 1) ω i - xStar i =
            (1 - α m ω i) * (x m ω i - xStar i) +
              α m ω i * (F i (delayedAsyncMatrix (fun n ↦ x n ω) (τ m ω) i) - xStar i) +
              α m ω i * w m ω i := by
          rw [hrec m ω i]; ring
        have hY_m := hY_succ m hm_ge i
        have hW_m : Wf_τ (m + 1) i = (1 - α m ω i) * Wf_τ m i + α m ω i * w m ω i :=
          scalarWeightedNoiseIterFrom_succ _ _ hm_ge
        obtain ⟨ih_lo, ih_hi⟩ := ih i
        change -Y (m + 1) i + Wf_τ (m + 1) i ≤ x (m + 1) ω i - xStar i ∧
          x (m + 1) ω i - xStar i ≤ Y (m + 1) i + Wf_τ (m + 1) i
        constructor
        · rw [hdiff_eq, hY_m, hW_m]
          nlinarith
        · rw [hdiff_eq, hY_m, hW_m]
          nlinarith
    let δ : ℝ := (1 - β) / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hF.2.1]
    have hK_ex : ∀ i : ι, ∃ Kᵢ : ℕ, ∀ k ≥ Kᵢ,
        Y k i ≤ (β + δ) * Ds ∧ |Wf_τ k i| ≤ δ * Ds := by
      intro i
      have hY_lt : β * Ds < (β + δ) * Ds :=
        mul_lt_mul_of_pos_right (by dsimp [δ]; linarith [hF.2.1]) hDs
      have hY_ev := (hY_tendsto i).eventually (Iio_mem_nhds hY_lt)
      have hW_ev := (hWf_zero i τs).eventually (Metric.ball_mem_nhds 0 (mul_pos hδ_pos hDs))
      obtain ⟨Kᵢ, hKᵢ⟩ := eventually_atTop.mp (hY_ev.and hW_ev)
      exact ⟨Kᵢ, fun k hk ↦
        ⟨(hKᵢ k hk).1.le, by simpa [Real.dist_eq] using (hKᵢ k hk).2.le⟩⟩
    choose K_step hK_step using hK_ex
    refine ⟨max τs (Finset.univ.sup K_step),
      le_trans hτs_ge (le_max_left _ _), fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left _ _).trans hk)
    refine vecSupAbs_le fun i ↦ ?_
    have hk_ge_Ki : K_step i ≤ τs + d :=
      (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans hk)
    obtain ⟨hY_le, hW_le⟩ := hK_step i (τs + d) hk_ge_Ki
    obtain ⟨hlo, hhi⟩ := hsqueeze d i
    have hW_abs := abs_le.mp hW_le
    have hq_eq : β + 2 * δ = q := by dsimp [δ, q]; ring
    rw [abs_le]
    dsimp [δ, q] at *
    constructor <;> nlinarith
  have hgeom : ∀ s : ℕ, ∃ ks : ℕ,
      ∀ k ≥ ks, vecSupAbs (fun i ↦ x k ω i - xStar i) ≤ q ^ s * D₀ := by
    intro s
    induction s with
    | zero => exact ⟨0, fun k _ ↦ by simpa using hD₀_init k⟩
    | succ s ih =>
      obtain ⟨ks, hks⟩ := ih
      obtain ⟨ks1, _, hks1⟩ :=
        hstep_shrink ks (q ^ s * D₀) (mul_pos (pow_pos hq_pos s) hD₀_pos) hks
      exact ⟨ks1, fun k hk ↦ by simpa [pow_succ', mul_assoc] using hks1 k hk⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos hε hD₀_pos) hq_lt
  obtain ⟨ks, hks⟩ := hgeom s
  refine ⟨ks, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  calc |x k ω i - xStar i|
      ≤ vecSupAbs (fun j ↦ x k ω j - xStar j) :=
        abs_le_vecSupAbs (fun j ↦ x k ω j - xStar j) i
    _ ≤ q ^ s * D₀ := hks k hk
    _ < (ε / D₀) * D₀ := mul_lt_mul_of_pos_right hs hD₀_pos
    _ = ε := div_mul_cancel₀ ε hD₀_pos.ne'

/-- Corollary of `ae_tendsto_delayedAsync` under a linear conditional-variance bound. -/
theorem ae_tendsto_delayedAsync_of_linear_condVar
    {Ω ι L : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] [Nonempty ι] [Fintype L] [Nonempty L]
    {ℱ : Filtration ℕ mΩ} {F : ι → (ι → L → ℝ) → ℝ}
    {xStar : ι → ℝ} {β : ℝ}
    (hF : IsMaxContraction F xStar β)
    {x : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → L → ℕ} {w : ℕ → Ω → ι → ℝ}
    (hrec : ∀ k ω i, x (k + 1) ω i =
      x k ω i + α k ω i *
        (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i))
    (hτ_le : ∀ k ω i u v, τ k ω i u v ≤ k)
    (hτ_tendsto : ∀ i u v, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ τ k ω i u v) atTop atTop)
    (hα_bnd : ∀ k ω i, 0 ≤ α k ω i ∧ α k ω i ≤ 1)
    (hα_div : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω i ^ 2))
    (hx₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ x 0 ω i))
    (hw_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w k ω i))
    (hα_meas : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω i))
    (hτ_meas : ∀ k i u v, Measurable[ℱ k] (fun ω ↦ τ k ω i u v))
    (hF_meas : ∀ i, Measurable (F i))
    (hw_L2 : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hw_zero : ∀ k i, μ[fun ω ↦ w k ω i | ℱ k] =ᵐ[μ] 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_var : ∀ k i, μ[fun ω ↦ w k ω i ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A + B * (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|))) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  refine ae_tendsto_delayedAsync hF hrec hτ_le hτ_tendsto hα_bnd hα_div hα_sq hx₀_meas
    hw_meas hα_meas hτ_meas hF_meas hw_L2 hw_zero (A := A + B) (B := B)
    (by positivity) hB fun k i ↦ ?_
  filter_upwards [hw_var k i] with ω hω
  refine hω.trans ?_
  have hsup_le : (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
      (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ≤
      1 + (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
        (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2) := by
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    let s := Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)
    have hs_nn : 0 ≤ s := vecSupAbs_nonneg (x m ω)
    have hs_le : s ≤ 1 + s ^ 2 := by nlinarith
    exact hs_le.trans (add_le_add_right
      (Finset.le_sup'
        (fun n ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x n ω u|)) ^ 2) hm) 1)
  nlinarith

end TsitsiklisDelayedAsync

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_fairCoinBoolMeasure :
    IsProbabilityMeasure fairCoinBoolMeasure := by
  constructor
  simp only [fairCoinBoolMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- Negative witness: the identity operator `F i X = X i 0` fails `IsMaxContraction` for every
`β : ℝ` on `Fin 2`. -/
theorem not_isMaxContraction_id :
    ¬ ∃ (xStar : Fin 2 → ℝ) (β : ℝ),
      IsMaxContraction (fun (i : Fin 2) (X : Fin 2 → Fin 1 → ℝ) ↦ X i 0) xStar β := by
  rintro ⟨xStar, β, _, hβ1, hcontr⟩
  let X : Fin 2 → Fin 1 → ℝ := fun i _ ↦ xStar i + 1
  have h0 := hcontr 0 X
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin 2 × Fin 1 ↦ |X p.1 p.2 - xStar p.1|) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      simp [X]
    · have hmem : (0, 0) ∈ (Finset.univ : Finset (Fin 2 × Fin 1)) := Finset.mem_univ _
      simp [X]
  rw [hsup] at h0
  simp [X] at h0
  linarith

/-- Sharpness witness for non-summable step sizes: with `α_k = 2^{-(k+1)}` (summable, hence
failing `¬ Summable α_k`), the noiseless deterministic delayed contraction `F(X) = (1/2) X`
starting from `x₀ = 1` stays bounded away from the fixed point `xStar = 0`. -/
theorem exists_delayedAsync_not_tendsto_of_summable_step :
    ∃ (F : Fin 2 → (Fin 2 → Fin 1 → ℝ) → ℝ) (xStar : Fin 2 → ℝ) (β : ℝ)
      (α : ℕ → Fin 2 → ℝ) (τ : ℕ → Fin 2 → Fin 2 → Fin 1 → ℕ)
      (x₀ : Fin 2 → ℝ),
      IsMaxContraction F xStar β ∧
      (∀ k i, 0 ≤ α k i ∧ α k i ≤ 1) ∧
      (∀ k i u v, τ k i u v ≤ k) ∧
      ¬ Tendsto (delayedAsyncIter F α τ 0 x₀) atTop (𝓝 xStar) := by
  let F : Fin 2 → (Fin 2 → Fin 1 → ℝ) → ℝ := fun i X ↦ (1 / 2 : ℝ) * X i 0
  let xStar : Fin 2 → ℝ := 0
  let α : ℕ → Fin 2 → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1)
  let τ : ℕ → Fin 2 → Fin 2 → Fin 1 → ℕ := fun k _ _ _ ↦ k
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨F, xStar, 1 / 2, α, τ, x₀, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun i X ↦ ?_⟩
    simp only [F, xStar, Pi.zero_apply, sub_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Finset.le_sup' (fun p : Fin 2 × Fin 1 ↦ |X p.1 p.2|) (Finset.mem_univ (i, 0))
  · intro k _
    exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · intro k _ _ _
    exact le_rfl
  · have hge : ∀ k : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) ≤
        delayedAsyncIter F α τ 0 x₀ k 0 := by
      intro k
      induction k with
      | zero => simp [x₀]; norm_num
      | succ k ih =>
        have hstep : delayedAsyncIter F α τ 0 x₀ (k + 1) 0 =
            (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) *
              delayedAsyncIter F α τ 0 x₀ k 0 := by
          rw [delayedAsyncIter_succ _ _ _ _ _ _ _ (fun _ _ ↦ le_rfl)]
          simp only [F, α, τ, delayedAsyncMatrix_apply, Pi.zero_apply, add_zero]
          ring
        rw [hstep]
        have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        have hp_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
          rw [pow_succ']
          nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
        have hfac_nn : 0 ≤ 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_left ih hfac_nn
        have hpow2 : (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) :=
          pow_succ' _ _
        nlinarith
    intro htend
    have h0 := (tendsto_pi_nhds.mp htend) 0
    simp only [xStar, Pi.zero_apply] at h0
    have hev := h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨k, hk⟩ := eventually_atTop.mp hev
    have hk_ge : (1 / 2 : ℝ) ≤ delayedAsyncIter F α τ 0 x₀ k 0 := by
      linarith [hge k, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
    linarith [hk_ge, hk k le_rfl]

/-- Positive non-vacuity witness on a nontrivial probability space (`Bool`) and two-component
vector space (`Fin 2`): a delayed asynchronous contraction `F(X) = (1/2) X` with harmonic step
size `α_k = 1 / (k + 1)` and delayed index `τ_k = k / 2` converges to `0` almost surely. -/
theorem exists_nontrivial_delayedAsync_ae_tendsto :
    ∃ (μ : Measure Bool) (_ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (F : Fin 2 → (Fin 2 → Fin 1 → ℝ) → ℝ) (xStar : Fin 2 → ℝ) (β : ℝ)
      (x α w : ℕ → Bool → Fin 2 → ℝ)
      (τ : ℕ → Bool → Fin 2 → Fin 2 → Fin 1 → ℕ),
      IsProbabilityMeasure μ ∧
      IsMaxContraction F xStar β ∧
      (∀ k ω i, x (k + 1) ω i =
        x k ω i + α k ω i *
          (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  let μ : Measure Bool := fairCoinBoolMeasure
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let F : Fin 2 → (Fin 2 → Fin 1 → ℝ) → ℝ := fun i X ↦ (1 / 2 : ℝ) * X i 0
  let xStar : Fin 2 → ℝ := 0
  let α : ℕ → Bool → Fin 2 → ℝ := fun k _ _ ↦ (1 : ℝ) / ((k : ℝ) + 1)
  let τ : ℕ → Bool → Fin 2 → Fin 2 → Fin 1 → ℕ := fun k _ _ _ _ ↦ k / 2
  let w : ℕ → Bool → Fin 2 → ℝ := 0
  let x : ℕ → Bool → Fin 2 → ℝ := fun k _ ↦
    delayedAsyncIter F (fun n i ↦ α n true i) (fun n i u v ↦ τ n true i u v) 0 (fun _ ↦ 1) k
  have hsm : ∀ f : Bool → ℝ, StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
    fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  have hF : IsMaxContraction F xStar (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun i X ↦ ?_⟩
    simp only [F, xStar, Pi.zero_apply, sub_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Finset.le_sup' (fun p : Fin 2 × Fin 1 ↦ |X p.1 p.2|) (Finset.mem_univ (i, 0))
  have hrec : ∀ k ω i, x (k + 1) ω i =
      x k ω i + α k ω i *
        (F i (delayedAsyncMatrix (fun m ↦ x m ω) (τ k ω) i) - x k ω i + w k ω i) := by
    intro k ω i
    dsimp only [x]
    rw [delayedAsyncIter_succ _ _ _ _ _ _ _ (fun _ _ ↦ Nat.div_le_self k 2)]
    simp [w, α, τ]
  refine ⟨μ, ℱ, F, xStar, 1 / 2, x, α, w, τ, inferInstance, hF, hrec, ?_⟩
  refine ae_tendsto_delayedAsync (ℱ := ℱ) hF hrec (fun k _ _ _ _ ↦ Nat.div_le_self k 2)
    (fun _ _ _ ↦ ae_of_all _ fun _ ↦ by
      have h := Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop
      rw [tendsto_atTop_atTop] at h ⊢
      intro b
      obtain ⟨N, hN⟩ := h (b : ℝ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 : (b : ℝ) ≤ (k : ℝ) / 2 := hN k hk
      have h2 : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      have h3 : 2 * b ≤ k := by exact_mod_cast h2
      dsimp only [τ]
      omega)
    (fun k _ _ ↦ ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      simpa [α] using (isRobbinsMonroStepSize_iff.mp isRobbinsMonroStepSize_one_div_succ).2.1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      simpa [α] using (isRobbinsMonroStepSize_iff.mp isRobbinsMonroStepSize_one_div_succ).2.2)
    (fun _ ↦ hsm _) (fun _ _ ↦ hsm _) (fun _ _ ↦ hsm _)
    (fun _ _ _ _ ↦ @Measurable.of_discrete Bool ℕ ⊤ _ _ _)
    (fun i ↦ measurable_const.mul
      ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply i)))
    (fun _ _ ↦ memLp_const 0)
    (fun k i ↦ by
      have hw0 : (fun ω : Bool ↦ w k ω i) = fun _ ↦ 0 := by
        ext ω
        simp [w]
      rw [hw0, condExp_const (ℱ.le k) (0 : ℝ)]
      exact EventuallyEq.rfl)
    zero_le_one zero_le_one
    (fun k i ↦ by
      have hw0 : (fun ω : Bool ↦ w k ω i ^ 2) = fun _ ↦ 0 := by
        ext ω
        simp [w]
      rw [hw0, condExp_const (ℱ.le k) (0 : ℝ)]
      refine ae_of_all _ fun ω ↦ ?_
      have hsup_nn : 0 ≤ (Finset.Iic k).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
          (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2) :=
        (sq_nonneg _).trans (Finset.le_sup'
          (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |x m ω u|)) ^ 2)
          (Finset.mem_Iic.mpr (Nat.zero_le k)))
      linarith)

end Witnesses

end ProbabilityTheory
