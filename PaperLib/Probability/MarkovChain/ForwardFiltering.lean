module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Forward Markov Chain Filtering, Path-Integral Aggregation, and KL Dominance

Finite-state forward exponential Bayes filtering, exact path-integral state aggregation, and
Kullback–Leibler posterior mix-loss dominance on finite state spaces $S$ (`S : Type*`,
`[Fintype S]`), built on `Matrix.vecMul`, `ProbabilityTheory.IsStochasticMatrix`,
`ProbabilityTheory.IsProbDist`, `PMF S`, and `InformationTheory.discreteKLDiv`.

## Main declarations

* `ProbabilityTheory.forwardExpEvidence`, `ProbabilityTheory.forwardExpPosterior`,
  `ProbabilityTheory.forwardExpPosteriorPMF`, `ProbabilityTheory.isProbDist_forwardExpPosterior`,
  `ProbabilityTheory.forwardExpPosterior_pos_of_pos`:
  single-step exponential Bayes normalizing constant, normalized posterior, and `PMF S` bridge.
* `ProbabilityTheory.forwardPriorPropagate`, `ProbabilityTheory.isProbDist_forwardPriorPropagate`,
  `ProbabilityTheory.forwardPriorSeq`, `ProbabilityTheory.forwardPosteriorSeq`,
  `ProbabilityTheory.isProbDist_forwardPriorSeq`,
  `ProbabilityTheory.isProbDist_forwardPosteriorSeq`: Markov prior propagation `Matrix.vecMul μ K`
  and sequential predictive prior / filtered posterior recursion.
* `ProbabilityTheory.markovPathWeight`, `ProbabilityTheory.isProbDist_markovPathWeight`,
  `ProbabilityTheory.IsAdmissiblePath`,
  `ProbabilityTheory.prod_forwardExpEvidence_eq_sum_markovPathWeight`,
  `ProbabilityTheory.prod_forwardExpEvidence_eq_sum_admissible`: trajectory cylinder weights and
  exact path-integral state aggregation over all and graph-admissible trajectories.
* `ProbabilityTheory.stepMixLoss`, `ProbabilityTheory.posteriorExpectedStepLoss`,
  `ProbabilityTheory.posteriorExpectedStepLoss_eq_stepMixLoss_sub_discreteKLDiv`,
  `ProbabilityTheory.posteriorExpectedStepLoss_le_stepMixLoss`,
  `ProbabilityTheory.sum_stepMixLoss_eq_neg_inv_mul_log_sum_markovPathWeight`,
  `ProbabilityTheory.sum_posteriorExpectedStepLoss_le_neg_inv_mul_log_sum_markovPathWeight`:
  single-step and cumulative posterior mix-loss KL dominance via `InformationTheory.discreteKLDiv`.

## References

* Manan Mittal, Kanad Sarkar, Ryan M. Corey, John R. Buck, Andrew C. Singer, *Universal
  Short-Time Fourier Transform: Data-Adaptive Window-Length Selection for Time-Frequency
  Analysis*, arXiv:2610.37795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open Finset InformationTheory

namespace ProbabilityTheory

section SingleStepBayes

variable {S : Type*}

/-- Exponential Bayes normalizing constant $\sum_{s \in S} \pi(s) \exp(-\beta \ell(s))$. -/
@[expose] def forwardExpEvidence [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) : ℝ :=
  ∑ s : S, π s * Real.exp (-β * ℓ s)

/-- Unfolding formula for `ProbabilityTheory.forwardExpEvidence`. -/
lemma forwardExpEvidence_def [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) :
    forwardExpEvidence π β ℓ = ∑ s : S, π s * Real.exp (-β * ℓ s) := rfl

/-- For any finite probability distribution $\pi$, `forwardExpEvidence π β ℓ` is positive. -/
theorem forwardExpEvidence_pos [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (β : ℝ) (ℓ : S → ℝ) :
    0 < forwardExpEvidence π β ℓ := by
  obtain ⟨s₀, hs₀⟩ := hπ.exists_pos
  rw [forwardExpEvidence_def]
  exact lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos _))
    (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hπ.nonneg s) (Real.exp_pos _).le)
      (Finset.mem_univ s₀))

/-- Exponential Bayes posterior $\pi(s) \exp(-\beta \ell(s)) / Z(\pi, \beta, \ell)$ on $S$. -/
@[expose] def forwardExpPosterior [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) (s : S) : ℝ :=
  (π s * Real.exp (-β * ℓ s)) / forwardExpEvidence π β ℓ

/-- Unfolding formula for `ProbabilityTheory.forwardExpPosterior`. -/
lemma forwardExpPosterior_def [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) :
    forwardExpPosterior π β ℓ =
      fun s ↦ (π s * Real.exp (-β * ℓ s)) / forwardExpEvidence π β ℓ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.forwardExpPosterior`. -/
@[simp, grind =]
lemma forwardExpPosterior_apply [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) (s : S) :
    forwardExpPosterior π β ℓ s =
      (π s * Real.exp (-β * ℓ s)) / forwardExpEvidence π β ℓ := rfl

/-- When `forwardExpEvidence π β ℓ ≠ 0`, the exponential Bayes posterior sums to $1$. -/
theorem sum_forwardExpPosterior [Fintype S] {π : S → ℝ} {β : ℝ} {ℓ : S → ℝ}
    (hZ : forwardExpEvidence π β ℓ ≠ 0) : ∑ s : S, forwardExpPosterior π β ℓ s = 1 := by
  simp only [forwardExpPosterior_apply, ← Finset.sum_div, ← forwardExpEvidence_def]
  exact div_self hZ

/-- For `hπ : IsProbDist π`, `forwardExpPosterior π β ℓ` is a probability distribution. -/
theorem isProbDist_forwardExpPosterior [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (β : ℝ)
    (ℓ : S → ℝ) : IsProbDist (forwardExpPosterior π β ℓ) := by
  have hZ := forwardExpEvidence_pos hπ β ℓ
  exact isProbDist_iff.mpr ⟨fun s ↦ div_nonneg (mul_nonneg (hπ.nonneg s) (Real.exp_pos _).le) hZ.le,
    sum_forwardExpPosterior hZ.ne'⟩

/-- Any state with $\pi(s) = 0$ has zero exponential Bayes posterior mass. -/
lemma forwardExpPosterior_eq_zero_of_eq_zero [Fintype S] {π : S → ℝ} (β : ℝ) (ℓ : S → ℝ)
    {s : S} (hs : π s = 0) : forwardExpPosterior π β ℓ s = 0 := by
  simp [forwardExpPosterior_apply, hs]

/-- Any state with $\pi(s) > 0$ has strictly positive exponential Bayes posterior mass. -/
lemma forwardExpPosterior_pos_of_pos [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (β : ℝ)
    (ℓ : S → ℝ) {s : S} (hs : 0 < π s) : 0 < forwardExpPosterior π β ℓ s :=
  div_pos (mul_pos hs (Real.exp_pos _)) (forwardExpEvidence_pos hπ β ℓ)

/-- Canonical `PMF S` associated to `forwardExpPosterior π β ℓ` for `hπ : IsProbDist π`. -/
@[expose] def forwardExpPosteriorPMF [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (β : ℝ)
    (ℓ : S → ℝ) : PMF S :=
  (isProbDist_forwardExpPosterior hπ β ℓ).toPMF

/-- Unfolding formula for `ProbabilityTheory.forwardExpPosteriorPMF`. -/
lemma forwardExpPosteriorPMF_def [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (β : ℝ) (ℓ : S → ℝ) :
    forwardExpPosteriorPMF hπ β ℓ = (isProbDist_forwardExpPosterior hπ β ℓ).toPMF := rfl

/-- Pointwise evaluation of `ProbabilityTheory.forwardExpPosteriorPMF`. -/
@[simp, grind =]
lemma forwardExpPosteriorPMF_apply [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (β : ℝ)
    (ℓ : S → ℝ) (s : S) :
    forwardExpPosteriorPMF hπ β ℓ s = ENNReal.ofReal (forwardExpPosterior π β ℓ s) := rfl

private lemma forwardExpEvidence_mul_forwardExpPosterior [Fintype S] {π : S → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (β : ℝ) (ℓ : S → ℝ) (s : S) :
    forwardExpEvidence π β ℓ * forwardExpPosterior π β ℓ s = π s * Real.exp (-β * ℓ s) := by
  rw [forwardExpPosterior_apply]
  rcases eq_or_ne (forwardExpEvidence π β ℓ) 0 with hZ | hZ
  · rw [hZ, zero_mul]
    have hnn : ∀ x ∈ (Finset.univ : Finset S), 0 ≤ π x * Real.exp (-β * ℓ x) :=
      fun x _ ↦ mul_nonneg (hπ x) (Real.exp_pos _).le
    exact ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hZ s (Finset.mem_univ s)).symm
  · exact mul_div_cancel₀ _ hZ

end SingleStepBayes

section SequentialFiltering

variable {S : Type*}

/-- One-step Markov prior propagation $\mu K$ on $S$, defined via `Matrix.vecMul μ K`. -/
@[expose] def forwardPriorPropagate [Fintype S] (K : Matrix S S ℝ) (μ : S → ℝ) : S → ℝ :=
  Matrix.vecMul μ K

/-- Unfolding formula for `ProbabilityTheory.forwardPriorPropagate`. -/
lemma forwardPriorPropagate_def [Fintype S] (K : Matrix S S ℝ) (μ : S → ℝ) :
    forwardPriorPropagate K μ = Matrix.vecMul μ K := rfl

/-- Coordinate evaluation of `ProbabilityTheory.forwardPriorPropagate`. -/
@[simp, grind =]
lemma forwardPriorPropagate_apply [Fintype S] (K : Matrix S S ℝ) (μ : S → ℝ) (s' : S) :
    forwardPriorPropagate K μ s' = ∑ s : S, μ s * K s s' := rfl

/-- If every row of $K$ sums to $1$, then `forwardPriorPropagate K` preserves total mass. -/
theorem sum_forwardPriorPropagate [Fintype S] {K : Matrix S S ℝ} (hK : ∀ s, ∑ s', K s s' = 1)
    (μ : S → ℝ) : ∑ s' : S, forwardPriorPropagate K μ s' = ∑ s : S, μ s := by
  simp only [forwardPriorPropagate_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, hK s, mul_one]

/-- Pushing `hμ : IsProbDist μ` through `hK : IsStochasticMatrix K` yields `IsProbDist`. -/
theorem isProbDist_forwardPriorPropagate [Fintype S] {K : Matrix S S ℝ} (hK : IsStochasticMatrix K)
    {μ : S → ℝ} (hμ : IsProbDist μ) : IsProbDist (forwardPriorPropagate K μ) :=
  isProbDist_iff.mpr ⟨fun _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ.nonneg s) (hK.nonneg s _),
    (sum_forwardPriorPropagate hK.row_sum μ).trans hμ.sum_eq_one⟩

/-- Sequential predictive priors $\pi_m$ ($m \in \mathbb{N}$) along $d : \mathrm{Fin}\,M \to S
\to \mathbb{R}$ and transition matrix $K$. -/
@[expose] def forwardPriorSeq [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) : ℕ → S → ℝ
  | 0 => π₀
  | m + 1 =>
      let dm : S → ℝ := if h : m < M then d ⟨m, h⟩ else 0
      forwardPriorPropagate K (forwardExpPosterior (forwardPriorSeq K π₀ β d m) β dm)

/-- At step $0$, `forwardPriorSeq K π₀ β d 0 = π₀`. -/
@[simp, grind =]
lemma forwardPriorSeq_zero [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) : forwardPriorSeq K π₀ β d 0 = π₀ := rfl

/-- Sequential filtered posteriors $\hat{\pi}_m$ ($m \in \mathbb{N}$) updating $\pi_m$ with
$d_m$ (or $0$ for $m \ge M$). -/
@[expose] def forwardPosteriorSeq [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) (m : ℕ) : S → ℝ :=
  let dm : S → ℝ := if h : m < M then d ⟨m, h⟩ else 0
  forwardExpPosterior (forwardPriorSeq K π₀ β d m) β dm

/-- Unfolding formula for `ProbabilityTheory.forwardPosteriorSeq`. -/
lemma forwardPosteriorSeq_def [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) :
    forwardPosteriorSeq K π₀ β d = fun m ↦
      let dm : S → ℝ := if h : m < M then d ⟨m, h⟩ else 0
      forwardExpPosterior (forwardPriorSeq K π₀ β d m) β dm := rfl

/-- Predictive prior recursion step $\pi_{m+1} = \hat{\pi}_m K$. -/
@[simp, grind =]
lemma forwardPriorSeq_succ [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) (m : ℕ) :
    forwardPriorSeq K π₀ β d (m + 1) = forwardPriorPropagate K (forwardPosteriorSeq K π₀ β d m) :=
  rfl

/-- Evaluation of `ProbabilityTheory.forwardPosteriorSeq` at an index $m < M$. -/
@[simp, grind =]
lemma forwardPosteriorSeq_apply_lt [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) (m : ℕ) (hm : m < M) :
    forwardPosteriorSeq K π₀ β d m =
      forwardExpPosterior (forwardPriorSeq K π₀ β d m) β (d ⟨m, hm⟩) := by
  simp [forwardPosteriorSeq, hm]

/-- Evaluation of `ProbabilityTheory.forwardPosteriorSeq` at $m : \mathrm{Fin}\,M$. -/
@[grind =]
lemma forwardPosteriorSeq_apply_fin [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (β : ℝ)
    (d : Fin M → S → ℝ) (m : Fin M) :
    forwardPosteriorSeq K π₀ β d m.val =
      forwardExpPosterior (forwardPriorSeq K π₀ β d m.val) β (d m) :=
  forwardPosteriorSeq_apply_lt K π₀ β d m.val m.isLt

/-- Every sequential predictive prior $\pi_m$ ($m \in \mathbb{N}$) is a probability distribution.
-/
theorem isProbDist_forwardPriorSeq [Fintype S] {M : ℕ} {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) (β : ℝ)
    (d : Fin M → S → ℝ) (m : ℕ) : IsProbDist (forwardPriorSeq K π₀ β d m) := by
  induction m with
  | zero => exact hπ₀
  | succ m ih =>
      rw [forwardPriorSeq_succ]
      exact isProbDist_forwardPriorPropagate hK (isProbDist_forwardExpPosterior ih β _)

/-- Every sequential filtered posterior $\hat{\pi}_m$ ($m \in \mathbb{N}$) is a probability
distribution. -/
theorem isProbDist_forwardPosteriorSeq [Fintype S] {M : ℕ} {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) (β : ℝ)
    (d : Fin M → S → ℝ) (m : ℕ) : IsProbDist (forwardPosteriorSeq K π₀ β d m) :=
  isProbDist_forwardExpPosterior (isProbDist_forwardPriorSeq hK hπ₀ β d m) β _

end SequentialFiltering

section PathIntegralAggregation

variable {S : Type*}

/-- Markov cylinder weight $\pi_0(\tau_0) \prod_{i=0}^{M-2} K(\tau_i, \tau_{i+1})$ ($M > 0$, and
$1$ for $M = 0$) of a trajectory $\tau : \mathrm{Fin}\,M \to S$. -/
@[expose] def markovPathWeight {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (τ : Fin M → S) : ℝ :=
  if hM : 0 < M then
    π₀ (τ ⟨0, hM⟩) *
      ∏ i : Fin (M - 1), K (τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le M 1)⟩)
        (τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
  else 1

/-- Unfolding formula for `ProbabilityTheory.markovPathWeight`. -/
lemma markovPathWeight_def {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (τ : Fin M → S) :
    markovPathWeight K π₀ τ =
      if hM : 0 < M then
        π₀ (τ ⟨0, hM⟩) *
          ∏ i : Fin (M - 1), K (τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le M 1)⟩)
            (τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
      else 1 := rfl

/-- For horizon $M = 0$, `markovPathWeight K π₀ τ = 1`. -/
@[simp, grind =]
lemma markovPathWeight_zero (K : Matrix S S ℝ) (π₀ : S → ℝ) (τ : Fin 0 → S) :
    markovPathWeight K π₀ τ = 1 := dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl 0)

/-- For horizon $M = 1$, `markovPathWeight K π₀ τ = π₀ (τ 0)`. -/
@[simp, grind =]
lemma markovPathWeight_one (K : Matrix S S ℝ) (π₀ : S → ℝ) (τ : Fin 1 → S) :
    markovPathWeight K π₀ τ = π₀ (τ 0) := by simp [markovPathWeight]

/-- Step decomposition of `markovPathWeight` for trajectories of length $n + 2$ via `Fin.init τ`.
-/
lemma markovPathWeight_succ_succ {n : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ) (τ : Fin (n + 2) → S) :
    markovPathWeight K π₀ τ =
      markovPathWeight K π₀ (Fin.init τ) *
        K (τ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) (τ (Fin.last (n + 1))) := by
  rw [markovPathWeight_def, markovPathWeight_def]
  split_ifs with h1 h2
  all_goals try omega
  let e : Fin (n + 1) ≃ Fin (n + 2 - 1) := finCongr (Nat.add_sub_cancel (n + 1) 1).symm
  have hprod :
      (∏ i : Fin (n + 2 - 1),
        K (τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (n + 2) 1)⟩)
          (τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) =
      (∏ i : Fin (n + 1 - 1),
        K (Fin.init τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (n + 1) 1)⟩)
          (Fin.init τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) *
      K (τ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) (τ (Fin.last (n + 1))) := by
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]; rfl
  rw [hprod, ← mul_assoc]; rfl

private noncomputable def forwardAlpha [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ)
    (β : ℝ) (d : Fin M → S → ℝ) (n : ℕ) (hn : n < M) (s : S) : ℝ :=
  by classical
  exact ∑ τ : Fin (n + 1) → S with τ (Fin.last n) = s,
    markovPathWeight K π₀ τ *
      Real.exp (-β * ∑ j : Fin n, d ⟨j.val, Nat.lt_trans j.isLt hn⟩ (τ j.castSucc))

private lemma forwardAlpha_zero [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ)
    (β : ℝ) (d : Fin M → S → ℝ) (h0 : 0 < M) (s : S) :
    forwardAlpha K π₀ β d 0 h0 s = π₀ s := by
  classical
  have hfilt : (Finset.univ.filter (fun τ : Fin 1 → S ↦ τ (Fin.last 0) = s)) = {fun _ ↦ s} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_one]
    rfl
  dsimp only [forwardAlpha]; rw [hfilt, Finset.sum_singleton]; simp

private lemma forwardAlpha_succ [Fintype S] {M : ℕ} (K : Matrix S S ℝ) (π₀ : S → ℝ)
    (β : ℝ) (d : Fin M → S → ℝ) (n : ℕ) (hn1 : n + 1 < M) (s' : S) :
    forwardAlpha K π₀ β d (n + 1) hn1 s' =
      ∑ s : S, forwardAlpha K π₀ β d n (Nat.lt_of_succ_lt hn1) s *
        Real.exp (-β * d ⟨n, Nat.lt_of_succ_lt hn1⟩ s) * K s s' := by
  classical
  let hn : n < M := Nat.lt_of_succ_lt hn1
  let snocS (σ : Fin (n + 1) → S) : Fin (n + 2) → S := Fin.snoc σ s'
  let f : (Fin (n + 1) → S) → ℝ := fun σ ↦
    markovPathWeight K π₀ σ *
      Real.exp (-β * ∑ j : Fin n, d ⟨j.val, Nat.lt_trans j.isLt hn⟩ (σ j.castSucc)) *
      Real.exp (-β * d ⟨n, hn⟩ (σ (Fin.last n))) * K (σ (Fin.last n)) s'
  have hbij : forwardAlpha K π₀ β d (n + 1) hn1 s' = ∑ σ : Fin (n + 1) → S, f σ := by
    dsimp only [forwardAlpha]
    refine (Finset.sum_bij (fun (σ : Fin (n + 1) → S) _ ↦ snocS σ)
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [snocS]⟩)
      (fun σ₁ _ σ₂ _ h ↦ by simpa [snocS] using congrArg Fin.init h)
      (fun τ hτ ↦ ⟨Fin.init τ, Finset.mem_univ _, by
        have hlast : τ (Fin.last (n + 1)) = s' := (Finset.mem_filter.mp hτ).2
        dsimp only [snocS]; rw [← hlast, Fin.snoc_init_self]⟩)
      (fun σ _ ↦ ?_)).symm
    dsimp only [f, snocS]
    rw [markovPathWeight_succ_succ, Fin.init_snoc, Fin.snoc_last, Fin.sum_univ_castSucc,
      mul_add, Real.exp_add]
    have hlast : (Fin.snoc σ s' : Fin (n + 2) → S) (Fin.last n).castSucc = σ (Fin.last n) := by
      simp
    have hcast : ∀ j : Fin n,
        (Fin.snoc σ s' : Fin (n + 2) → S) j.castSucc.castSucc = σ j.castSucc := fun j ↦ by simp
    change markovPathWeight K π₀ σ * Real.exp (-β * ∑ j : Fin n, d ⟨j.val, _⟩ (σ j.castSucc)) *
        Real.exp (-β * d ⟨n, hn⟩ (σ (Fin.last n))) * K (σ (Fin.last n)) s' =
      markovPathWeight K π₀ σ *
        K ((Fin.snoc σ s' : Fin (n + 2) → S) (Fin.last n).castSucc) s' *
        (Real.exp (-β * ∑ j : Fin n, d ⟨j.val, _⟩ ((Fin.snoc σ s' : Fin (n + 2) → S)
          j.castSucc.castSucc)) *
        Real.exp (-β * d ⟨n, hn⟩ ((Fin.snoc σ s' : Fin (n + 2) → S) (Fin.last n).castSucc)))
    simp only [hlast, hcast]; ring
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin (n + 1) → S ↦ σ (Fin.last n))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [forwardAlpha]; rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hlast : σ (Fin.last n) = s := (Finset.mem_filter.mp hσ).2
  dsimp only [f]; rw [hlast]

private lemma prod_forwardExpEvidence_mul_forwardPriorSeq [Fintype S] {M : ℕ}
    {K : Matrix S S ℝ} (hK : ∀ s s', 0 ≤ K s s') {π₀ : S → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s)
    (β : ℝ) (d : Fin M → S → ℝ) (n : ℕ) (hn : n < M) (s : S) :
    (∏ j : Fin n,
        forwardExpEvidence (forwardPriorSeq K π₀ β d j.val) β
          (d ⟨j.val, Nat.lt_trans j.isLt hn⟩)) *
      forwardPriorSeq K π₀ β d n s = forwardAlpha K π₀ β d n hn s := by
  have hnn : ∀ m u, 0 ≤ forwardPriorSeq K π₀ β d m u := fun m ↦ by
    induction m with
    | zero => exact hπ₀
    | succ m ih =>
        intro u; rw [forwardPriorSeq_succ, forwardPriorPropagate_apply]
        refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (div_nonneg (mul_nonneg (ih v)
          (Real.exp_pos _).le) (Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih w)
          (Real.exp_pos _).le)) (hK v u)
  induction n generalizing s with
  | zero => simp [forwardAlpha_zero]
  | succ n ih =>
      let hn' : n < M := Nat.lt_of_succ_lt hn
      rw [Fin.prod_univ_castSucc, forwardPriorSeq_succ, forwardPriorPropagate_apply,
        forwardPosteriorSeq_apply_lt K π₀ β d n hn', Finset.mul_sum, forwardAlpha_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcancel := forwardExpEvidence_mul_forwardExpPosterior (hnn n) β (d ⟨n, hn'⟩) u
      simp only [← mul_assoc]; rw [← ih hn' u]
      have hassoc :
          (∏ j : Fin n, forwardExpEvidence (forwardPriorSeq K π₀ β d j.val) β
              (d ⟨j.val, Nat.lt_trans j.isLt hn'⟩)) *
            forwardExpEvidence (forwardPriorSeq K π₀ β d n) β (d ⟨n, hn'⟩) *
            forwardExpPosterior (forwardPriorSeq K π₀ β d n) β (d ⟨n, hn'⟩) u * K u s =
          (∏ j : Fin n, forwardExpEvidence (forwardPriorSeq K π₀ β d j.val) β
              (d ⟨j.val, Nat.lt_trans j.isLt hn'⟩)) *
            (forwardExpEvidence (forwardPriorSeq K π₀ β d n) β (d ⟨n, hn'⟩) *
              forwardExpPosterior (forwardPriorSeq K π₀ β d n) β (d ⟨n, hn'⟩) u) * K u s := by
        ring
      rw [hassoc, hcancel]; ring

/-- **Exact Forward Filtering State Aggregation Theorem** (under entrywise nonnegativity). -/
theorem prod_forwardExpEvidence_eq_sum_markovPathWeight_of_nonneg [Fintype S] {M : ℕ}
    {K : Matrix S S ℝ} (hK : ∀ s s', 0 ≤ K s s') {π₀ : S → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s)
    (β : ℝ) (d : Fin M → S → ℝ) :
    ∏ m : Fin M, forwardExpEvidence (forwardPriorSeq K π₀ β d m.val) β (d m) =
      ∑ τ : Fin M → S, markovPathWeight K π₀ τ * Real.exp (-β * ∑ m : Fin M, d m (τ m)) := by
  cases M with
  | zero => simp
  | succ n =>
      classical
      rw [Fin.prod_univ_castSucc, forwardExpEvidence_def, Finset.mul_sum]
      have hstep :
          (∑ s : S,
            (∏ j : Fin n,
              forwardExpEvidence (forwardPriorSeq K π₀ β d j.val) β (d j.castSucc)) *
            (forwardPriorSeq K π₀ β d n s * Real.exp (-β * d (Fin.last n) s))) =
          ∑ s : S, ∑ τ : Fin (n + 1) → S with τ (Fin.last n) = s,
            markovPathWeight K π₀ τ * Real.exp (-β * ∑ m : Fin (n + 1), d m (τ m)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← mul_assoc]
        have hα :
            (∏ j : Fin n,
              forwardExpEvidence (forwardPriorSeq K π₀ β d j.val) β (d j.castSucc)) *
              forwardPriorSeq K π₀ β d n s =
            forwardAlpha K π₀ β d n (Nat.lt_succ_self n) s :=
          prod_forwardExpEvidence_mul_forwardPriorSeq hK hπ₀ β d n (Nat.lt_succ_self n) s
        rw [hα]; dsimp only [forwardAlpha]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hlast : τ (Fin.last n) = s := (Finset.mem_filter.mp hτ).2
        rw [← hlast, mul_assoc, ← Real.exp_add, ← mul_add]; congr 2
        rw [Fin.sum_univ_castSucc]; rfl
      change (∑ s : S,
        (∏ j : Fin n,
          forwardExpEvidence (forwardPriorSeq K π₀ β d j.val) β (d j.castSucc)) *
        (forwardPriorSeq K π₀ β d n s * Real.exp (-β * d (Fin.last n) s))) = _
      rw [hstep, Finset.sum_fiberwise_of_maps_to
        (g := fun τ : Fin (n + 1) → S ↦ τ (Fin.last n))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

/-- **Exact Forward Filtering State Aggregation Theorem**: for `IsStochasticMatrix K` and
`IsProbDist π₀`, the product of step evidences equals the trajectory Boltzmann expectation. -/
theorem prod_forwardExpEvidence_eq_sum_markovPathWeight [Fintype S] {M : ℕ}
    {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀)
    (β : ℝ) (d : Fin M → S → ℝ) :
    ∏ m : Fin M, forwardExpEvidence (forwardPriorSeq K π₀ β d m.val) β (d m) =
      ∑ τ : Fin M → S, markovPathWeight K π₀ τ * Real.exp (-β * ∑ m : Fin M, d m (τ m)) :=
  prod_forwardExpEvidence_eq_sum_markovPathWeight_of_nonneg hK.nonneg hπ₀.nonneg β d

/-- For `IsStochasticMatrix K` and `IsProbDist π₀`, `markovPathWeight K π₀` sums to $1$. -/
theorem sum_markovPathWeight [Fintype S] {M : ℕ} {K : Matrix S S ℝ} (hK : IsStochasticMatrix K)
    {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) : ∑ τ : Fin M → S, markovPathWeight K π₀ τ = 1 := by
  have h := prod_forwardExpEvidence_eq_sum_markovPathWeight (M := M) hK hπ₀ 0 (fun _ _ ↦ 0)
  simp only [neg_zero, zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one] at h
  rw [← h]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  have hm := isProbDist_forwardPriorSeq (M := M) hK hπ₀ 0 (fun _ _ ↦ (0 : ℝ)) m.val
  simpa [forwardExpEvidence_def] using hm.sum_eq_one

/-- `markovPathWeight K π₀` is a probability distribution on $\mathrm{Fin}\,M \to S$. -/
theorem isProbDist_markovPathWeight [Fintype S] {M : ℕ} {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) :
    IsProbDist (markovPathWeight K π₀ : (Fin M → S) → ℝ) := by
  refine isProbDist_iff.mpr ⟨fun τ ↦ ?_, sum_markovPathWeight hK hπ₀⟩
  rw [markovPathWeight_def]; split_ifs
  · exact mul_nonneg (hπ₀.nonneg _) (Finset.prod_nonneg fun i _ ↦ hK.nonneg _ _)
  · exact zero_le_one

/-- If $K(\tau_i, \tau_{i+1}) = 0$ for some $i$, then `markovPathWeight K π₀ τ = 0`. -/
lemma markovPathWeight_eq_zero_of_edge_zero {M : ℕ} {K : Matrix S S ℝ} (π₀ : S → ℝ)
    {τ : Fin M → S} (hM : 0 < M)
    (hi : ∃ i : Fin (M - 1),
      K (τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le M 1)⟩)
        (τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) = 0) :
    markovPathWeight K π₀ τ = 0 := by
  obtain ⟨i, hi0⟩ := hi
  rw [markovPathWeight_def]; split_ifs
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero]

/-- Admissibility of $\tau : \mathrm{Fin}\,M \to S$ along a transition relation `Adj`. -/
@[expose] def IsAdmissiblePath {M : ℕ} (Adj : S → S → Prop) (τ : Fin M → S) : Prop :=
  ∀ i : Fin (M - 1),
    Adj (τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le M 1)⟩)
      (τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)

/-- Unfolding equivalence for `ProbabilityTheory.IsAdmissiblePath`. -/
lemma isAdmissiblePath_iff {M : ℕ} (Adj : S → S → Prop) (τ : Fin M → S) :
    IsAdmissiblePath Adj τ ↔
      ∀ i : Fin (M - 1),
        Adj (τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le M 1)⟩)
          (τ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := Iff.rfl

/-- **Admissible-Path Forward Filtering Aggregation**: when $K(s, s') = 0$ on non-adjacent pairs,
the exact forward filtering state aggregation sum restricts to admissible paths. -/
theorem prod_forwardExpEvidence_eq_sum_admissible [Fintype S] {M : ℕ}
    {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀)
    (β : ℝ) (d : Fin M → S → ℝ) (Adj : S → S → Prop)
    [DecidablePred (IsAdmissiblePath Adj (M := M))]
    (hAdj : ∀ s s', ¬ Adj s s' → K s s' = 0) :
    ∏ m : Fin M, forwardExpEvidence (forwardPriorSeq K π₀ β d m.val) β (d m) =
      ∑ τ ∈ Finset.univ.filter (IsAdmissiblePath Adj),
        markovPathWeight K π₀ τ * Real.exp (-β * ∑ m : Fin M, d m (τ m)) := by
  rw [prod_forwardExpEvidence_eq_sum_markovPathWeight hK hπ₀ β d, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  split_ifs with hadm
  · rfl
  · rw [isAdmissiblePath_iff, not_forall] at hadm
    obtain ⟨i, hi⟩ := hadm
    have hM : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    rw [markovPathWeight_eq_zero_of_edge_zero π₀ hM ⟨i, hAdj _ _ hi⟩, zero_mul]

end PathIntegralAggregation

section MixLossAndKLDominance

variable {S : Type*}

/-- Single-step exponential mix-loss $m(\pi, \beta, \ell) = -\beta^{-1} \log Z(\pi, \beta, \ell)$.
-/
@[expose] def stepMixLoss [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) : ℝ :=
  -β⁻¹ * Real.log (forwardExpEvidence π β ℓ)

/-- Unfolding formula for `ProbabilityTheory.stepMixLoss`. -/
lemma stepMixLoss_def [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) :
    stepMixLoss π β ℓ = -β⁻¹ * Real.log (forwardExpEvidence π β ℓ) := rfl

/-- Expected step loss $\sum_{s \in S} \hat{\pi}(s) \ell(s)$ under the posterior $\hat{\pi}$. -/
@[expose] def posteriorExpectedStepLoss [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) : ℝ :=
  ∑ s : S, forwardExpPosterior π β ℓ s * ℓ s

/-- Unfolding formula for `ProbabilityTheory.posteriorExpectedStepLoss`. -/
lemma posteriorExpectedStepLoss_def [Fintype S] (π : S → ℝ) (β : ℝ) (ℓ : S → ℝ) :
    posteriorExpectedStepLoss π β ℓ = ∑ s : S, forwardExpPosterior π β ℓ s * ℓ s := rfl

/-- **Exact Posterior Mix-Loss Identity**: for `IsProbDist π` and `β ≠ 0`,
`posteriorExpectedStepLoss π β ℓ = stepMixLoss π β ℓ - β⁻¹ * discreteKLDiv ... π`. -/
theorem posteriorExpectedStepLoss_eq_stepMixLoss_sub_discreteKLDiv [Fintype S]
    {π : S → ℝ} (hπ : IsProbDist π) {β : ℝ} (hβ : β ≠ 0) (ℓ : S → ℝ) :
    posteriorExpectedStepLoss π β ℓ =
      stepMixLoss π β ℓ -
        β⁻¹ * InformationTheory.discreteKLDiv (forwardExpPosterior π β ℓ) π := by
  have hZ_pos : 0 < forwardExpEvidence π β ℓ := forwardExpEvidence_pos hπ β ℓ
  have hsum_post : ∑ s : S, forwardExpPosterior π β ℓ s = 1 := sum_forwardExpPosterior hZ_pos.ne'
  have hkl :
      InformationTheory.discreteKLDiv (forwardExpPosterior π β ℓ) π =
        -β * posteriorExpectedStepLoss π β ℓ - Real.log (forwardExpEvidence π β ℓ) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, posteriorExpectedStepLoss_def, Finset.mul_sum,
      ← one_mul (Real.log (forwardExpEvidence π β ℓ)), ← hsum_post, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases eq_or_lt_of_le (hπ.nonneg s) with hs0 | hs_pos
    · rw [forwardExpPosterior_eq_zero_of_eq_zero β ℓ hs0.symm, ← hs0]; simp
    · have hratio :
          forwardExpPosterior π β ℓ s / π s =
            Real.exp (-β * ℓ s) / forwardExpEvidence π β ℓ := by
        rw [forwardExpPosterior_apply, div_div, mul_comm (forwardExpEvidence π β ℓ) (π s),
          mul_div_mul_left _ _ hs_pos.ne']
      rw [hratio, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
  rw [hkl, stepMixLoss_def]; field_simp [hβ]; ring

/-- **Posterior Mix-Loss KL Dominance Theorem** ($\beta > 0$): for `IsProbDist π` and `0 < β`,
`posteriorExpectedStepLoss π β ℓ ≤ stepMixLoss π β ℓ`. -/
theorem posteriorExpectedStepLoss_le_stepMixLoss [Fintype S] {π : S → ℝ} (hπ : IsProbDist π)
    {β : ℝ} (hβ : 0 < β) (ℓ : S → ℝ) :
    posteriorExpectedStepLoss π β ℓ ≤ stepMixLoss π β ℓ := by
  have hpost : IsProbDist (forwardExpPosterior π β ℓ) := isProbDist_forwardExpPosterior hπ β ℓ
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv (forwardExpPosterior π β ℓ) π :=
    InformationTheory.discreteKLDiv_nonneg hpost.nonneg hπ.nonneg hpost.sum_eq_one hπ.sum_eq_one
      fun s hs ↦ forwardExpPosterior_eq_zero_of_eq_zero β ℓ hs
  have hterm_nn : 0 ≤ β⁻¹ * InformationTheory.discreteKLDiv (forwardExpPosterior π β ℓ) π :=
    mul_nonneg (inv_nonneg.mpr hβ.le) hkl_nn
  linarith [posteriorExpectedStepLoss_eq_stepMixLoss_sub_discreteKLDiv hπ hβ.ne' ℓ]

/-- **Cumulative Mix-Loss Telescoping Identity**: for `IsStochasticMatrix K` and `IsProbDist π₀`,
the sum of single-step mix-losses equals the trajectory log-partition mix-loss. -/
theorem sum_stepMixLoss_eq_neg_inv_mul_log_sum_markovPathWeight [Fintype S] {M : ℕ}
    {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀)
    (β : ℝ) (d : Fin M → S → ℝ) :
    ∑ m : Fin M, stepMixLoss (forwardPriorSeq K π₀ β d m.val) β (d m) =
      -β⁻¹ * Real.log (∑ τ : Fin M → S,
        markovPathWeight K π₀ τ * Real.exp (-β * ∑ m : Fin M, d m (τ m))) := by
  have hpos : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      forwardExpEvidence (forwardPriorSeq K π₀ β d m.val) β (d m) ≠ 0 :=
    fun m _ ↦
      (forwardExpEvidence_pos (isProbDist_forwardPriorSeq hK hπ₀ β d m.val) β (d m)).ne'
  have hlog := Real.log_prod (s := Finset.univ)
    (f := fun m : Fin M ↦ forwardExpEvidence (forwardPriorSeq K π₀ β d m.val) β (d m)) hpos
  simp only [stepMixLoss_def, ← Finset.mul_sum, ← hlog,
    prod_forwardExpEvidence_eq_sum_markovPathWeight hK hπ₀ β d]

/-- **Cumulative Posterior Loss Bound**: for `IsStochasticMatrix K`, `IsProbDist π₀`, and
`0 < β`, cumulative posterior expected loss is bounded by the trajectory mix-loss. -/
theorem sum_posteriorExpectedStepLoss_le_neg_inv_mul_log_sum_markovPathWeight [Fintype S]
    {M : ℕ} {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀)
    {β : ℝ} (hβ : 0 < β) (d : Fin M → S → ℝ) :
    ∑ m : Fin M, posteriorExpectedStepLoss (forwardPriorSeq K π₀ β d m.val) β (d m) ≤
      -β⁻¹ * Real.log (∑ τ : Fin M → S,
        markovPathWeight K π₀ τ * Real.exp (-β * ∑ m : Fin M, d m (τ m))) := by
  rw [← sum_stepMixLoss_eq_neg_inv_mul_log_sum_markovPathWeight hK hπ₀ β d]
  exact Finset.sum_le_sum fun m _ ↦ posteriorExpectedStepLoss_le_stepMixLoss
    (isProbDist_forwardPriorSeq hK hπ₀ β d m.val) hβ (d m)

/-- Non-vacuity witness: there exists a nontrivial finite state space carrying a row-stochastic
transition matrix and an initial probability distribution. -/
lemma exists_forwardFiltering_witness :
    ∃ (S : Type) (_ : Fintype S) (_ : Nontrivial S) (K : Matrix S S ℝ) (π₀ : S → ℝ),
      IsStochasticMatrix K ∧ IsProbDist π₀ :=
  ⟨Fin 2, inferInstance, inferInstance, swapMatrixFinTwo, binaryPrior (1 / 2),
    isStochasticMatrix_swapMatrixFinTwo, isProbDist_binaryPrior (by norm_num) (by norm_num)⟩

end MixLossAndKLDominance

end ProbabilityTheory

end
