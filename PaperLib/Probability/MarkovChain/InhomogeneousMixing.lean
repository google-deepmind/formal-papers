/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable
public import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Time-Inhomogeneous Markov Chains: Dobrushin Coefficient, Target Laws, and Mixing Times

This module develops finite-state discrete-time inhomogeneous Markov chains governed by a
two-sided sequence of row-stochastic matrices $P = (P_s)_{s \in \mathbb{Z}}$ on a finite state
space $V$:

1. **Inhomogeneous transition propagators** (`ProbabilityTheory.inhomogTransition`):
   multi-step matrix products $P^{s, t} = P_{s+1} P_{s+2} \cdots P_t$ for $s \le t$, semigroup
   composition $P^{r, s} P^{s, t} = P^{r, t}$, row-stochasticity preservation, and lazy diagonal
   lower bounds $(1/2)^{t - s} \le P^{s, t}(x, x)$.
2. **Dobrushin's ergodic coefficient** (`Matrix.dobrushinErgodicCoeff`):
   $\delta(M) = \sup_{x, y \in V} \|M(x, \cdot) - M(y, \cdot)\|_{\mathrm{TV}}$, total-variation
   contraction $\|\mu M - \nu M\|_{\mathrm{TV}} \le \delta(M)\,\|\mu - \nu\|_{\mathrm{TV}}$,
   variational attainment over probability distributions, and submultiplicativity
   $\delta(M N) \le \delta(M)\,\delta(N)$.
3. **Backward weak-to-strong ergodicity and time-dependent target distributions**
   (`ProbabilityTheory.HasRankOneLimitAt`): criteria $\lim_{s \to -\infty} \delta(P^{s, t}) = 0$
   and block-contraction sequences ensuring existence and uniqueness of rank-1 limiting row
   distributions $\pi_t$, the invariance identity $\pi_t = \pi_r P^{r, t}$ for $r \le t$, and
   strict positivity $\pi_t(x) > 0$ for lazy chains.
4. **Two-sided stationary chain law** (`ProbabilityTheory.inhomogStationaryLaw`):
   Kolmogorov projective-limit realization on $\mathbb{Z} \to V$ with marginals $\pi_t$ and
   one-step transition weights $\pi_t(x)\,P_{t+1}(x, y)$.
5. **Time-inhomogeneous mixing distance and mixing time**
   (`ProbabilityTheory.inhomogMixingDist`, `ProbabilityTheory.inhomogMixingTime`):
   monotonicity in both time arguments and the comparison bounds
   $d(s, t) \le \delta(P^{s, t}) \le 2\,d(s, t)$.

## Main declarations

* `ProbabilityTheory.inhomogTransition`: $P^{s, t} = P_{s+1} \cdots P_t$ for $s \le t$.
* `Matrix.dobrushinErgodicCoeff`, `Matrix.tvDistVec_vecMul_sub_vecMul_le`,
  `Matrix.dobrushinErgodicCoeff_eq_sSup_tvDistVec`, `Matrix.dobrushinErgodicCoeff_mul_le`:
  Dobrushin's ergodic coefficient, TV contraction, variational attainment, and submultiplicativity.
* `ProbabilityTheory.HasRankOneLimitAt`,
  `ProbabilityTheory.exists_hasRankOneLimitAt_of_tendsto_dobrushin`,
  `ProbabilityTheory.exists_hasRankOneLimitAt_of_block_dobrushin`,
  `ProbabilityTheory.hasRankOneLimitAt_vecMul_inhomogTransition`:
  backward ergodicity criteria and time-dependent invariance $\pi_t = \pi_r P^{r, t}$.
* `ProbabilityTheory.inhomogStationaryLaw`,
  `ProbabilityTheory.inhomogStationaryLaw_eval_singleton`,
  `ProbabilityTheory.inhomogStationaryLaw_pair_singleton`:
  Kolmogorov extension law of the stationary chain on $\mathbb{Z} \to V$.
* `ProbabilityTheory.inhomogMixingDist`, `ProbabilityTheory.inhomogMixingTime`,
  `ProbabilityTheory.inhomogMixingDist_antitone_right`,
  `ProbabilityTheory.inhomogMixingDist_antitone_left`,
  `ProbabilityTheory.inhomogMixingDist_le_dobrushinErgodicCoeff`,
  `ProbabilityTheory.dobrushinErgodicCoeff_le_two_mul_inhomogMixingDist`:
  inhomogeneous mixing distance, mixing time, monotonicity, and Dobrushin comparison.
* `ProbabilityTheory.exists_inhomogLazyTwoState_witness`: non-vacuity witness on `Fin 2`.

## References

* Raphael Erb, *Bounds on Mixing Time for Time-Inhomogeneous Markov Chains*, arXiv:2309.14790
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Time-Inhomogeneous Transition Propagators -/

section Propagator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multi-step transition matrix $P^{s, t} = P_{s+1} P_{s+2} \cdots P_t$ for $s \le t$ (and
the identity matrix $1$ when $t \le s$). -/
noncomputable def inhomogTransition (P : ℤ → Matrix V V ℝ) (s t : ℤ) : Matrix V V ℝ :=
  if s ≤ t then (List.ofFn fun k : Fin (t - s).toNat ↦ P (s + (k : ℤ) + 1)).prod else 1

/-- Definitional unfolding of `ProbabilityTheory.inhomogTransition`. -/
theorem inhomogTransition_def (P : ℤ → Matrix V V ℝ) (s t : ℤ) :
    inhomogTransition P s t =
      if s ≤ t then (List.ofFn fun k : Fin (t - s).toNat ↦ P (s + (k : ℤ) + 1)).prod else 1 :=
  rfl

private lemma list_ofFn_congr {α : Type*} {m n : ℕ} (h : m = n)
    (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i : Fin m, f i = g (Fin.cast h i)) :
    List.ofFn f = List.ofFn g := by
  subst h; congr 1; exact funext hfg

/-- Evaluation of `inhomogTransition` when `s ≤ t`. -/
theorem inhomogTransition_of_le (P : ℤ → Matrix V V ℝ) {s t : ℤ} (hst : s ≤ t) :
    inhomogTransition P s t =
      (List.ofFn fun k : Fin (t - s).toNat ↦ P (s + (k : ℤ) + 1)).prod := by
  rw [inhomogTransition_def]; split_ifs; rfl

/-- Zero-step transition propagator $P^{s, s} = 1$. -/
@[simp, grind =]
theorem inhomogTransition_self (P : ℤ → Matrix V V ℝ) (s : ℤ) :
    inhomogTransition P s s = 1 := by
  simp [inhomogTransition_def]

/-- Right one-step recurrence $P^{s, t + 1} = P^{s, t} P_{t + 1}$ for $s \le t$. -/
theorem inhomogTransition_succ_right (P : ℤ → Matrix V V ℝ) {s t : ℤ} (hst : s ≤ t) :
    inhomogTransition P s (t + 1) = inhomogTransition P s t * P (t + 1) := by
  rw [inhomogTransition_of_le P (by omega), inhomogTransition_of_le P hst]
  let f : Fin ((t - s).toNat + 1) → Matrix V V ℝ := fun k ↦ P (s + (k : ℤ) + 1)
  have hlist :
      List.ofFn (fun k : Fin (t + 1 - s).toNat ↦ P (s + (k : ℤ) + 1)) = List.ofFn f :=
    list_ofFn_congr (by omega) _ f fun _ ↦ rfl
  rw [hlist, List.ofFn_succ' f, List.prod_concat]
  congr 1; simp [f]; congr 1; omega

/-- Left one-step recurrence $P^{s - 1, t} = P_s P^{s, t}$ for $s \le t$. -/
theorem inhomogTransition_succ_left (P : ℤ → Matrix V V ℝ) {s t : ℤ} (hst : s ≤ t) :
    inhomogTransition P (s - 1) t = P s * inhomogTransition P s t := by
  rw [inhomogTransition_of_le P (by omega), inhomogTransition_of_le P hst]
  let f : Fin ((t - s).toNat + 1) → Matrix V V ℝ := fun k ↦ P (s - 1 + (k : ℤ) + 1)
  have hlist :
      List.ofFn (fun k : Fin (t - (s - 1)).toNat ↦ P (s - 1 + (k : ℤ) + 1)) = List.ofFn f :=
    list_ofFn_congr (by omega) _ f fun _ ↦ rfl
  rw [hlist, List.ofFn_succ, List.prod_cons]
  have hhead : f 0 = P s := by simp [f]
  have htail : (fun i : Fin (t - s).toNat ↦ f i.succ) =
      fun k : Fin (t - s).toNat ↦ P (s + (k : ℤ) + 1) := by
    ext i; simp only [f, Fin.val_succ]; congr 1; omega
  rw [hhead, htail]

/-- Single-step transition propagator $P^{s, s + 1} = P_{s + 1}$. -/
@[simp, grind =]
theorem inhomogTransition_add_one (P : ℤ → Matrix V V ℝ) (s : ℤ) :
    inhomogTransition P s (s + 1) = P (s + 1) := by
  rw [inhomogTransition_succ_right P le_rfl, inhomogTransition_self, Matrix.one_mul]

/-- Chapman–Kolmogorov semigroup law $P^{r, s} P^{s, t} = P^{r, t}$ for $r \le s \le t$. -/
theorem inhomogTransition_mul (P : ℤ → Matrix V V ℝ) {r s t : ℤ} (hrs : r ≤ s) (hst : s ≤ t) :
    inhomogTransition P r s * inhomogTransition P s t = inhomogTransition P r t := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : s ≤ s + k := by omega
    rw [show s + ((k + 1 : ℕ) : ℤ) = (s + k) + 1 by omega,
      inhomogTransition_succ_right P (hrs.trans hsk),
      inhomogTransition_succ_right P hsk, ← Matrix.mul_assoc, ih hsk]

/-- Every multi-step propagator $P^{s, t}$ of row-stochastic matrices is row-stochastic. -/
theorem isStochasticMatrix_inhomogTransition {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) (s t : ℤ) :
    IsStochasticMatrix (inhomogTransition P s t) := by
  by_cases hst : s ≤ t
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simpa using isStochasticMatrix_one
    | succ k ih =>
      have hsk : s ≤ s + k := by omega
      rw [show s + ((k + 1 : ℕ) : ℤ) = (s + k) + 1 by omega,
        inhomogTransition_succ_right P hsk]
      exact (isStochasticMatrix_iff_mem_rowStochastic _).mpr
        (Submonoid.mul_mem (Matrix.rowStochastic ℝ V)
          ((isStochasticMatrix_iff_mem_rowStochastic _).mp (ih hsk))
          ((isStochasticMatrix_iff_mem_rowStochastic _).mp (hP _)))
  · rw [inhomogTransition_def]; split_ifs
    exact isStochasticMatrix_one

/-- For a lazy sequence of transition matrices ($P_u(x, x) \ge 1/2$), the diagonal stay
probability satisfies $(1/2)^{(t - s)_+} \le P^{s, t}(x, x)$ for $s \le t$. -/
theorem inhomogTransition_self_pow_half_le {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) (hlazy : ∀ u x, (1 / 2 : ℝ) ≤ P u x x)
    {s t : ℤ} (hst : s ≤ t) (x : V) :
    (1 / 2 : ℝ) ^ (t - s).toNat ≤ inhomogTransition P s t x x := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : s ≤ s + k := by omega
    have ih' := ih hsk
    rw [show (s + (k : ℤ) - s).toNat = k by omega] at ih'
    rw [show (s + ((k + 1 : ℕ) : ℤ) - s).toNat = k + 1 by omega,
      show s + ((k + 1 : ℕ) : ℤ) = (s + k) + 1 by omega,
      inhomogTransition_succ_right P hsk, Matrix.mul_apply, pow_succ]
    have hterm :
        inhomogTransition P s (s + k) x x * P (s + k + 1) x x ≤
          ∑ z : V, inhomogTransition P s (s + k) x z * P (s + k + 1) z x :=
      Finset.single_le_sum (fun z _ ↦ mul_nonneg
        ((isStochasticMatrix_inhomogTransition hP s (s + k)).nonneg x z)
        ((hP (s + k + 1)).nonneg z x)) (Finset.mem_univ x)
    have hprod :
        (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ≤
          inhomogTransition P s (s + k) x x * P (s + k + 1) x x :=
      mul_le_mul ih' (hlazy (s + k + 1) x) (by norm_num)
        ((isStochasticMatrix_inhomogTransition hP s (s + k)).nonneg x x)
    exact hprod.trans hterm

end Propagator

end ProbabilityTheory

/-! ### 2. Dobrushin's Ergodic Coefficient and Submultiplicativity -/

namespace Matrix

section Dobrushin

variable {V : Type*} [Fintype V]

/-- Dobrushin's ergodic coefficient of a finite matrix $M$:
$\delta(M) = \sup_{x, y \in V} \|M(x, \cdot) - M(y, \cdot)\|_{\mathrm{TV}}$. -/
noncomputable def dobrushinErgodicCoeff (M : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : V, r = ProbabilityTheory.tvDistVec (M x) (M y)}

/-- Definitional unfolding of `Matrix.dobrushinErgodicCoeff`. -/
theorem dobrushinErgodicCoeff_def (M : Matrix V V ℝ) :
    M.dobrushinErgodicCoeff =
      sSup {r : ℝ | ∃ x y : V, r = ProbabilityTheory.tvDistVec (M x) (M y)} :=
  rfl

/-- Dobrushin's ergodic coefficient is nonnegative. -/
lemma dobrushinErgodicCoeff_nonneg (M : Matrix V V ℝ) : 0 ≤ M.dobrushinErgodicCoeff :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ProbabilityTheory.tvDistVec_nonneg _ _

private lemma dobrushinErgodicCoeff_bddAbove (M : Matrix V V ℝ) :
    BddAbove {r : ℝ | ∃ x y : V, r = ProbabilityTheory.tvDistVec (M x) (M y)} := by
  by_cases hE : IsEmpty V
  · exact ⟨0, fun _ ⟨x, _⟩ ↦ (hE.false x).elim⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    let hne : (Finset.univ (α := V)).Nonempty := ⟨x₀, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne (fun x ↦ Finset.univ.sup' hne
      (fun y ↦ ProbabilityTheory.tvDistVec (M x) (M y))), ?_⟩
    rintro _ ⟨x, y, rfl⟩
    exact (Finset.le_sup' (fun z ↦ ProbabilityTheory.tvDistVec (M x) (M z))
      (Finset.mem_univ y)).trans
      (Finset.le_sup' (fun u ↦ Finset.univ.sup' hne
        (fun z ↦ ProbabilityTheory.tvDistVec (M u) (M z))) (Finset.mem_univ x))

/-- Every pairwise row total-variation distance is bounded by `M.dobrushinErgodicCoeff`. -/
lemma tvDistVec_row_le_dobrushinErgodicCoeff (M : Matrix V V ℝ) (x y : V) :
    ProbabilityTheory.tvDistVec (M x) (M y) ≤ M.dobrushinErgodicCoeff :=
  le_csSup (dobrushinErgodicCoeff_bddAbove M) ⟨x, y, rfl⟩

/-- Upper-bound characterization of `M.dobrushinErgodicCoeff` for `0 ≤ c`. -/
theorem dobrushinErgodicCoeff_le_iff (M : Matrix V V ℝ) {c : ℝ} (hc : 0 ≤ c) :
    M.dobrushinErgodicCoeff ≤ c ↔ ∀ x y : V, ProbabilityTheory.tvDistVec (M x) (M y) ≤ c :=
  ⟨fun h x y ↦ (tvDistVec_row_le_dobrushinErgodicCoeff M x y).trans h,
    fun h ↦ Real.sSup_le (fun _ ⟨x, y, hr⟩ ↦ hr ▸ h x y) hc⟩

/-- On a nonempty finite state space, `M.dobrushinErgodicCoeff` is attained by a pair of rows. -/
theorem exists_row_tvDistVec_eq_dobrushinErgodicCoeff [Nonempty V] (M : Matrix V V ℝ) :
    ∃ x y : V, ProbabilityTheory.tvDistVec (M x) (M y) = M.dobrushinErgodicCoeff := by
  have hne : (Finset.univ (α := V × V)).Nonempty :=
    ⟨(Classical.arbitrary V, Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨⟨x, y⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun p : V × V ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2))
  refine ⟨x, y, le_antisymm (tvDistVec_row_le_dobrushinErgodicCoeff M x y) ?_⟩
  refine (dobrushinErgodicCoeff_le_iff M (ProbabilityTheory.tvDistVec_nonneg (M x) (M y))).mpr
    fun u v ↦ ?_
  rw [← hmax]
  exact Finset.le_sup' (fun p : V × V ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2))
    (Finset.mem_univ (u, v))

/-- Every row-stochastic matrix has Dobrushin coefficient at most $1$. -/
theorem dobrushinErgodicCoeff_le_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    M.dobrushinErgodicCoeff ≤ 1 :=
  (dobrushinErgodicCoeff_le_iff M zero_le_one).mpr fun x y ↦
    ProbabilityTheory.tvDistVec_le_one ⟨hM.nonneg x, hM.row_sum x⟩ ⟨hM.nonneg y, hM.row_sum y⟩

/-- A matrix has Dobrushin coefficient $0$ if and only if all of its rows are identical. -/
@[simp, grind =]
theorem dobrushinErgodicCoeff_eq_zero_iff (M : Matrix V V ℝ) :
    M.dobrushinErgodicCoeff = 0 ↔ ∀ x y : V, M x = M y := by
  constructor
  · intro h x y
    have hle := (dobrushinErgodicCoeff_le_iff M le_rfl).mp h.le x y
    exact ProbabilityTheory.tvDistVec_eq_zero_iff.mp
      (le_antisymm hle (ProbabilityTheory.tvDistVec_nonneg (M x) (M y)))
  · intro h
    refine le_antisymm ((dobrushinErgodicCoeff_le_iff M le_rfl).mpr fun x y ↦ ?_)
      (dobrushinErgodicCoeff_nonneg M)
    rw [h x y, ProbabilityTheory.tvDistVec_self]

private lemma sum_posPart_sub_eq_tvDistVec {μ ν : V → ℝ} (hsum : ∑ x : V, μ x = ∑ x : V, ν x) :
    ∑ x : V, max (μ x - ν x) 0 = ProbabilityTheory.tvDistVec μ ν ∧
      ∑ x : V, max (ν x - μ x) 0 = ProbabilityTheory.tvDistVec μ ν := by
  have h1 : ∑ x : V, (max (μ x - ν x) 0 - max (ν x - μ x) 0) = 0 := by
    have heq : ∑ x : V, (max (μ x - ν x) 0 - max (ν x - μ x) 0) = ∑ x : V, (μ x - ν x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases le_total (μ x) (ν x) with h | h <;>
        simp [sub_nonpos.mpr h, sub_nonneg.mpr h]
    rw [heq, Finset.sum_sub_distrib, hsum, sub_self]
  have h2 : ∑ x : V, (max (μ x - ν x) 0 + max (ν x - μ x) 0) =
      2 * ProbabilityTheory.tvDistVec μ ν := by
    rw [ProbabilityTheory.tvDistVec_apply, ← mul_assoc, mul_one_div_cancel (by norm_num), one_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases le_total (μ x) (ν x) with h | h
    · simp [sub_nonpos.mpr h, sub_nonneg.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [sub_nonpos.mpr h, sub_nonneg.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [Finset.sum_sub_distrib] at h1
  rw [Finset.sum_add_distrib] at h2
  exact ⟨by linarith, by linarith⟩

/-- **Dobrushin total-variation contraction**: for any two probability distributions $\mu, \nu$ on
$V$ and any matrix $M$,
$\|\mu M - \nu M\|_{\mathrm{TV}} \le \delta(M)\,\|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem tvDistVec_vecMul_sub_vecMul_le (M : Matrix V V ℝ)
    {μ ν : V → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    (hν : ProbabilityTheory.IsProbDist ν) :
    ProbabilityTheory.tvDistVec (μ ᵥ* M) (ν ᵥ* M) ≤
      M.dobrushinErgodicCoeff * ProbabilityTheory.tvDistVec μ ν := by
  let dp : V → ℝ := fun x ↦ max (μ x - ν x) 0
  let dm : V → ℝ := fun y ↦ max (ν y - μ y) 0
  have hdp_nonneg : ∀ x, 0 ≤ dp x := fun x ↦ le_max_right _ _
  have hdm_nonneg : ∀ y, 0 ≤ dm y := fun y ↦ le_max_right _ _
  have hdecomp : ∀ x, μ x - ν x = dp x - dm x := fun x ↦ by
    rcases le_total (μ x) (ν x) with h | h <;> simp [dp, dm, sub_nonpos.mpr h, sub_nonneg.mpr h]
  let S : ℝ := ∑ x : V, dp x
  obtain ⟨hS_pos_eq, hS_neg_eq⟩ :=
    sum_posPart_sub_eq_tvDistVec (hμ.sum_eq_one.trans hν.sum_eq_one.symm)
  change S = ProbabilityTheory.tvDistVec μ ν at hS_pos_eq
  have hS_neg : ∑ y : V, dm y = S := hS_neg_eq.trans hS_pos_eq.symm
  by_cases hS0 : S = 0
  · have hμν : μ = ν :=
      ProbabilityTheory.tvDistVec_eq_zero_iff.mp (hS_pos_eq.symm.trans hS0)
    subst hμν; simp
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ hdp_nonneg x) (Ne.symm hS0)
    have hdiff (z : V) :
        (μ ᵥ* M) z - (ν ᵥ* M) z =
          S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * (M x z - M y z) := by
      have h1 : (μ ᵥ* M) z - (ν ᵥ* M) z =
          ∑ x : V, dp x * M x z - ∑ y : V, dm y * M y z := by
        simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [← sub_mul, hdecomp x, sub_mul]
      have hA : ∑ x : V, ∑ y : V, dp x * dm y * M x z = S * ∑ x : V, dp x * M x z := by
        calc ∑ x : V, ∑ y : V, dp x * dm y * M x z
            = ∑ x : V, (∑ y : V, dm y) * (dp x * M x z) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
          _ = S * ∑ x : V, dp x * M x z := by simp_rw [hS_neg, ← Finset.mul_sum]
      have hB : ∑ x : V, ∑ y : V, dp x * dm y * M y z = S * ∑ y : V, dm y * M y z := by
        rw [Finset.sum_comm]
        calc ∑ y : V, ∑ x : V, dp x * dm y * M y z
            = ∑ y : V, (∑ x : V, dp x) * (dm y * M y z) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
          _ = S * ∑ y : V, dm y * M y z := by simp_rw [← Finset.mul_sum, S]
      have h2 : ∑ x : V, ∑ y : V, dp x * dm y * (M x z - M y z) =
          S * (∑ x : V, dp x * M x z - ∑ y : V, dm y * M y z) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hA, hB]
      rw [h1, h2, inv_mul_cancel_left₀ hS_pos.ne']
    have hsum :
        ∑ z : V, |(μ ᵥ* M) z - (ν ᵥ* M) z| ≤
          S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * ∑ z : V, |M x z - M y z| := by
      calc ∑ z : V, |(μ ᵥ* M) z - (ν ᵥ* M) z|
          = ∑ z : V, |S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * (M x z - M y z)| :=
            Finset.sum_congr rfl fun z _ ↦ by rw [hdiff z]
        _ ≤ ∑ z : V, S⁻¹ * ∑ x : V, ∑ y : V, |dp x * dm y * (M x z - M y z)| :=
            Finset.sum_le_sum fun z _ ↦ by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
              exact mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _))
                (inv_nonneg.mpr hS_pos.le)
        _ = S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * ∑ z : V, |M x z - M y z| := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hdp_nonneg x) (hdm_nonneg y))]
    have hprod : ∑ x : V, ∑ y : V, dp x * dm y = S * S := by
      calc ∑ x : V, ∑ y : V, dp x * dm y
          = ∑ x : V, dp x * ∑ y : V, dm y := Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
        _ = S * S := by simp_rw [hS_neg, ← Finset.sum_mul, S]
    calc ProbabilityTheory.tvDistVec (μ ᵥ* M) (ν ᵥ* M)
        = (1 / 2 : ℝ) * ∑ z : V, |(μ ᵥ* M) z - (ν ᵥ* M) z| := rfl
      _ ≤ (1 / 2 : ℝ) * (S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * ∑ z : V, |M x z - M y z|) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * ProbabilityTheory.tvDistVec (M x) (M y) := by
          rw [mul_left_comm, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [ProbabilityTheory.tvDistVec_apply]; ring
      _ ≤ S⁻¹ * ∑ x : V, ∑ y : V, dp x * dm y * M.dobrushinErgodicCoeff :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              (tvDistVec_row_le_dobrushinErgodicCoeff M x y)
              (mul_nonneg (hdp_nonneg x) (hdm_nonneg y))) (inv_nonneg.mpr hS_pos.le)
      _ = M.dobrushinErgodicCoeff * S := by
          have hpull : ∑ x : V, ∑ y : V, dp x * dm y * M.dobrushinErgodicCoeff =
              (∑ x : V, ∑ y : V, dp x * dm y) * M.dobrushinErgodicCoeff := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul ..).symm
          rw [hpull, hprod]
          field_simp [hS_pos.ne']
      _ = M.dobrushinErgodicCoeff * ProbabilityTheory.tvDistVec μ ν := by rw [hS_pos_eq]

/-- Total-variation contraction bound without the `tvDistVec μ ν` factor. -/
theorem tvDistVec_vecMul_sub_vecMul_le_dobrushinErgodicCoeff (M : Matrix V V ℝ)
    {μ ν : V → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    (hν : ProbabilityTheory.IsProbDist ν) :
    ProbabilityTheory.tvDistVec (μ ᵥ* M) (ν ᵥ* M) ≤ M.dobrushinErgodicCoeff :=
  (tvDistVec_vecMul_sub_vecMul_le M hμ hν).trans
    (mul_le_of_le_one_right (dobrushinErgodicCoeff_nonneg M)
      (ProbabilityTheory.tvDistVec_le_one hμ hν))

/-- On a nonempty finite state space, $\sup_{\mu, \nu} \|\mu M - \nu M\|_{\mathrm{TV}}$ is
attained by a pair of probability distributions and equals $\delta(M)$. -/
theorem exists_isProbDist_tvDistVec_vecMul_eq_dobrushinErgodicCoeff [Nonempty V]
    (M : Matrix V V ℝ) :
    ∃ μ ν : V → ℝ, ProbabilityTheory.IsProbDist μ ∧ ProbabilityTheory.IsProbDist ν ∧
      ProbabilityTheory.tvDistVec (μ ᵥ* M) (ν ᵥ* M) = M.dobrushinErgodicCoeff := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_row_tvDistVec_eq_dobrushinErgodicCoeff M
  refine ⟨Pi.single x (1 : ℝ), Pi.single y (1 : ℝ),
    ProbabilityTheory.isProbDist_pi_single x, ProbabilityTheory.isProbDist_pi_single y, ?_⟩
  have hx : Pi.single x (1 : ℝ) ᵥ* M = M x := by
    ext z; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hy : Pi.single y (1 : ℝ) ᵥ* M = M y := by
    ext z; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hx, hy, hxy]

/-- Variational characterization of Dobrushin's ergodic coefficient:
$\delta(M) = \sup_{\mu, \nu} \|\mu M - \nu M\|_{\mathrm{TV}}$ over probability distributions. -/
theorem dobrushinErgodicCoeff_eq_sSup_tvDistVec (M : Matrix V V ℝ) :
    M.dobrushinErgodicCoeff =
      sSup {r : ℝ | ∃ μ ν : V → ℝ,
        ProbabilityTheory.IsProbDist μ ∧ ProbabilityTheory.IsProbDist ν ∧
          r = ProbabilityTheory.tvDistVec (μ ᵥ* M) (ν ᵥ* M)} := by
  refine le_antisymm ?_ (Real.sSup_le
    (fun _ ⟨μ, ν, hμ, hν, hr⟩ ↦ hr ▸ tvDistVec_vecMul_sub_vecMul_le_dobrushinErgodicCoeff M hμ hν)
    (dobrushinErgodicCoeff_nonneg M))
  by_cases hE : IsEmpty V
  · have hzero : M.dobrushinErgodicCoeff = 0 :=
      (dobrushinErgodicCoeff_eq_zero_iff M).mpr fun x _ ↦ (hE.false x).elim
    rw [hzero]
    exact Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ ProbabilityTheory.tvDistVec_nonneg _ _
  · have := not_isEmpty_iff.mp hE
    obtain ⟨μ, ν, hμ, hν, hEq⟩ := exists_isProbDist_tvDistVec_vecMul_eq_dobrushinErgodicCoeff M
    rw [← hEq]
    exact le_csSup ⟨M.dobrushinErgodicCoeff,
      fun _ ⟨μ', ν', hμ', hν', hr⟩ ↦
        hr ▸ tvDistVec_vecMul_sub_vecMul_le_dobrushinErgodicCoeff M hμ' hν'⟩
      ⟨μ, ν, hμ, hν, rfl⟩

/-- **Submultiplicativity of Dobrushin's ergodic coefficient**:
$\delta(M N) \le \delta(M)\,\delta(N)$ when $M$ is row-stochastic. -/
theorem dobrushinErgodicCoeff_mul_le {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (N : Matrix V V ℝ) :
    (M * N).dobrushinErgodicCoeff ≤ M.dobrushinErgodicCoeff * N.dobrushinErgodicCoeff := by
  refine (dobrushinErgodicCoeff_le_iff (M * N)
    (mul_nonneg (dobrushinErgodicCoeff_nonneg M) (dobrushinErgodicCoeff_nonneg N))).mpr fun x y ↦ ?_
  have hx : (M * N) x = M x ᵥ* N := by
    ext z; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hy : (M * N) y = M y ᵥ* N := by
    ext z; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hx, hy, mul_comm M.dobrushinErgodicCoeff N.dobrushinErgodicCoeff]
  exact (tvDistVec_vecMul_sub_vecMul_le N ⟨hM.nonneg x, hM.row_sum x⟩
    ⟨hM.nonneg y, hM.row_sum y⟩).trans
    (mul_le_mul_of_nonneg_left (tvDistVec_row_le_dobrushinErgodicCoeff M x y)
      (dobrushinErgodicCoeff_nonneg N))

end Dobrushin

end Matrix

namespace ProbabilityTheory

/-! ### 3. Backward Weak-to-Strong Ergodicity and Target Distributions -/

section TargetDist

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Monotonicity of Dobrushin's coefficient under extending the left time endpoint:
$\delta(P^{r, t}) \le \delta(P^{s, t})$ for $r \le s \le t$. -/
theorem dobrushinErgodicCoeff_inhomogTransition_anti_left {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) {r s t : ℤ} (hrs : r ≤ s) (hst : s ≤ t) :
    (inhomogTransition P r t).dobrushinErgodicCoeff ≤
      (inhomogTransition P s t).dobrushinErgodicCoeff := by
  rw [← inhomogTransition_mul P hrs hst]
  exact (Matrix.dobrushinErgodicCoeff_mul_le (isStochasticMatrix_inhomogTransition hP r s)
    (inhomogTransition P s t)).trans
    (mul_le_of_le_one_left (Matrix.dobrushinErgodicCoeff_nonneg _)
      (Matrix.dobrushinErgodicCoeff_le_one (isStochasticMatrix_inhomogTransition hP r s)))

/-- A probability vector $\pi$ on $V$ is the backward rank-1 limiting target distribution of $P$
at time $t \in \mathbb{Z}$ if $\lim_{k \to \infty} P^{t - k, t}(x, y) = \pi(y)$ for all
$x, y \in V$. -/
def HasRankOneLimitAt (P : ℤ → Matrix V V ℝ) (t : ℤ) (π : V → ℝ) : Prop :=
  IsProbDist π ∧
    ∀ x y : V, Tendsto (fun k : ℕ ↦ inhomogTransition P (t - k) t x y) atTop (𝓝 (π y))

/-- Definitional unfolding of `ProbabilityTheory.HasRankOneLimitAt`. -/
theorem hasRankOneLimitAt_def (P : ℤ → Matrix V V ℝ) (t : ℤ) (π : V → ℝ) :
    HasRankOneLimitAt P t π ↔
      IsProbDist π ∧
        ∀ x y : V, Tendsto (fun k : ℕ ↦ inhomogTransition P (t - k) t x y) atTop (𝓝 (π y)) :=
  Iff.rfl

/-- Uniqueness of the backward rank-1 limiting target distribution at time $t$ on a nonempty
state space. -/
theorem hasRankOneLimitAt_unique [Nonempty V] {P : ℤ → Matrix V V ℝ} {t : ℤ}
    {π₁ π₂ : V → ℝ} (h₁ : HasRankOneLimitAt P t π₁) (h₂ : HasRankOneLimitAt P t π₂) :
    π₁ = π₂ := by
  ext y
  obtain ⟨x⟩ := ‹Nonempty V›
  exact tendsto_nhds_unique (h₁.2 x y) (h₂.2 x y)

/-- If $\lim_{k \to \infty} \delta(P^{t - k, t}) = 0$, then a unique rank-1 limiting target
distribution $\pi_t$ exists at time $t$. -/
theorem exists_hasRankOneLimitAt_of_tendsto_dobrushin [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u)) (t : ℤ)
    (hlim : Tendsto (fun k : ℕ ↦ (inhomogTransition P (t - k) t).dobrushinErgodicCoeff)
      atTop (𝓝 0)) :
    ∃! π : V → ℝ, HasRankOneLimitAt P t π := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hdiff_bound : ∀ {k m n : ℕ}, k ≤ m → k ≤ n → ∀ x x' y : V,
      |inhomogTransition P (t - m) t x y - inhomogTransition P (t - n) t x' y| ≤
        2 * (inhomogTransition P (t - k) t).dobrushinErgodicCoeff := by
    intro k m n hkm hkn x x' y
    have htm : t - (m : ℤ) ≤ t - (k : ℤ) := by omega
    have htn : t - (n : ℤ) ≤ t - (k : ℤ) := by omega
    have htk : t - (k : ℤ) ≤ t := by omega
    have hm_row : inhomogTransition P (t - m) t x =
        inhomogTransition P (t - m) (t - k) x ᵥ* inhomogTransition P (t - k) t := by
      rw [← inhomogTransition_mul P htm htk]
      ext z; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hn_row : inhomogTransition P (t - n) t x' =
        inhomogTransition P (t - n) (t - k) x' ᵥ* inhomogTransition P (t - k) t := by
      rw [← inhomogTransition_mul P htn htk]
      ext z; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hPm := isStochasticMatrix_inhomogTransition hP (t - m) (t - k)
    have hPn := isStochasticMatrix_inhomogTransition hP (t - n) (t - k)
    have htv := Matrix.tvDistVec_vecMul_sub_vecMul_le_dobrushinErgodicCoeff
      (inhomogTransition P (t - k) t)
      ⟨hPm.nonneg x, hPm.row_sum x⟩ ⟨hPn.nonneg x', hPn.row_sum x'⟩
    rw [← hm_row, ← hn_row, tvDistVec_apply] at htv
    have hsingle :
        |inhomogTransition P (t - m) t x y - inhomogTransition P (t - n) t x' y| ≤
          ∑ z : V, |inhomogTransition P (t - m) t x z - inhomogTransition P (t - n) t x' z| :=
      Finset.single_le_sum
        (f := fun z ↦ |inhomogTransition P (t - m) t x z - inhomogTransition P (t - n) t x' z|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
    linarith
  have hcauchy : ∀ x y : V,
      CauchySeq (fun k : ℕ ↦ inhomogTransition P (t - k) t x y) := by
    intro x y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hKb : (inhomogTransition P (t - K) t).dobrushinErgodicCoeff < ε / 2 := by
      have h := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.dobrushinErgodicCoeff_nonneg _)] at h
      exact h
    linarith [hdiff_bound hm hn x x y]
  choose Q hQ using fun x y ↦ cauchySeq_tendsto_of_complete (hcauchy x y)
  have hQ_const : ∀ x x' y : V, Q x y = Q x' y := by
    intro x x' y
    refine eq_of_abs_sub_nonpos (le_of_tendsto_of_tendsto'
      ((hQ x y).sub (hQ x' y)).abs ((hlim.const_mul 2).trans_eq (by norm_num)) fun k ↦ ?_)
    exact hdiff_bound le_rfl le_rfl x x' y
  let π : V → ℝ := fun y ↦ Q x₀ y
  have hπ_tendsto : ∀ x y : V,
      Tendsto (fun k : ℕ ↦ inhomogTransition P (t - k) t x y) atTop (𝓝 (π y)) := by
    intro x y
    simpa [π, hQ_const x x₀ y] using hQ x y
  have hπ_prob : IsProbDist π := by
    refine ⟨fun y ↦ ge_of_tendsto (hπ_tendsto x₀ y) (Eventually.of_forall fun k ↦
      (isStochasticMatrix_inhomogTransition hP (t - k) t).nonneg x₀ y), ?_⟩
    have hsum1 : (fun k : ℕ ↦ ∑ y : V, inhomogTransition P (t - k) t x₀ y) = fun _ ↦ 1 :=
      funext fun k ↦ (isStochasticMatrix_inhomogTransition hP (t - k) t).row_sum x₀
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun y _ ↦ hπ_tendsto x₀ y)
      (hsum1 ▸ tendsto_const_nhds)
  exact ⟨π, ⟨hπ_prob, hπ_tendsto⟩, fun π' hπ' ↦ hasRankOneLimitAt_unique hπ' ⟨hπ_prob, hπ_tendsto⟩⟩

/-- **Block-contraction existence criterion**: if for some $\varepsilon > 0$ there is a strictly
decreasing integer sequence $(t_k)_{k \ge 0}$ with $t_0 = t$ and
$\delta(P^{t_{k+1}, t_k}) \le 1 - \varepsilon$ for all $k$, then
$\lim_{s \to -\infty} \delta(P^{s, t}) = 0$ and a unique rank-1 limiting distribution $\pi_t$
exists. -/
theorem exists_hasRankOneLimitAt_of_block_dobrushin [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u)) (t : ℤ)
    {ε : ℝ} (hε : 0 < ε) (tSeq : ℕ → ℤ) (ht0 : tSeq 0 = t)
    (ht_strict : ∀ k, tSeq (k + 1) < tSeq k)
    (hblock : ∀ k, (inhomogTransition P (tSeq (k + 1)) (tSeq k)).dobrushinErgodicCoeff ≤ 1 - ε) :
    Tendsto (fun k : ℕ ↦ (inhomogTransition P (t - k) t).dobrushinErgodicCoeff) atTop (𝓝 0) ∧
      ∃! π : V → ℝ, HasRankOneLimitAt P t π := by
  have ht_le : ∀ k : ℕ, tSeq k ≤ t := by
    intro k
    induction k with
    | zero => exact ht0.le
    | succ k ih => exact (ht_strict k).le.trans ih
  have hpow : ∀ k : ℕ,
      (inhomogTransition P (tSeq k) t).dobrushinErgodicCoeff ≤ (1 - ε) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [ht0, inhomogTransition_self, pow_zero]
      exact Matrix.dobrushinErgodicCoeff_le_one isStochasticMatrix_one
    | succ k ih =>
      rw [← inhomogTransition_mul P (ht_strict k).le (ht_le k), pow_succ']
      exact (Matrix.dobrushinErgodicCoeff_mul_le
        (isStochasticMatrix_inhomogTransition hP (tSeq (k + 1)) (tSeq k))
        (inhomogTransition P (tSeq k) t)).trans
        (mul_le_mul (hblock k) ih (Matrix.dobrushinErgodicCoeff_nonneg _)
          ((Matrix.dobrushinErgodicCoeff_nonneg _).trans (hblock k)))
  have h1ε_lt_one : 1 - ε < 1 := by linarith
  have hlim : Tendsto (fun k : ℕ ↦ (inhomogTransition P (t - k) t).dobrushinErgodicCoeff)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hη h1ε_lt_one
    refine ⟨(t - tSeq m).toNat, fun n hn ↦ ?_⟩
    have hn_le : t - (n : ℤ) ≤ tSeq m := by omega
    have hle : (inhomogTransition P (t - n) t).dobrushinErgodicCoeff ≤ (1 - ε) ^ m :=
      (dobrushinErgodicCoeff_inhomogTransition_anti_left hP hn_le (ht_le m)).trans (hpow m)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.dobrushinErgodicCoeff_nonneg _)]
    exact hle.trans_lt hm
  exact ⟨hlim, exists_hasRankOneLimitAt_of_tendsto_dobrushin hP t hlim⟩

/-- **Time-dependent invariance**: if $P$ admits rank-1 limiting distributions $\pi_r$ at $r$
and $\pi_t$ at $t$ with $r \le t$, then $\pi_t = \pi_r P^{r, t}$. -/
theorem hasRankOneLimitAt_vecMul_inhomogTransition {P : ℤ → Matrix V V ℝ}
    {r t : ℤ} (hrt : r ≤ t) {πr πt : V → ℝ}
    (hr : HasRankOneLimitAt P r πr) (ht : HasRankOneLimitAt P t πt) :
    πt = πr ᵥ* inhomogTransition P r t := by
  by_cases hE : IsEmpty V
  · ext y; exact (hE.false y).elim
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    ext y
    have hleft :
        Tendsto (fun k : ℕ ↦ inhomogTransition P (r - k) t x₀ y) atTop (𝓝 (πt y)) := by
      have hshift :
          (fun k : ℕ ↦ inhomogTransition P (r - k) t x₀ y) =
            fun k : ℕ ↦ inhomogTransition P (t - (k + (t - r).toNat : ℕ)) t x₀ y := by
        ext k
        rw [show r - (k : ℤ) = t - ((k + (t - r).toNat : ℕ) : ℤ) by omega]
      rw [hshift]
      exact (ht.2 x₀ y).comp (tendsto_add_atTop_nat (t - r).toNat)
    have hright :
        Tendsto (fun k : ℕ ↦ inhomogTransition P (r - k) t x₀ y) atTop
          (𝓝 ((πr ᵥ* inhomogTransition P r t) y)) := by
      have hmul :
          (fun k : ℕ ↦ inhomogTransition P (r - k) t x₀ y) =
            fun k : ℕ ↦ ∑ z : V,
              inhomogTransition P (r - k) r x₀ z * inhomogTransition P r t z y := by
        ext k
        rw [← inhomogTransition_mul P (by omega : r - (k : ℤ) ≤ r) hrt, Matrix.mul_apply]
      rw [hmul, Matrix.vecMul, dotProduct]
      exact tendsto_finsetSum Finset.univ fun z _ ↦
        (hr.2 x₀ z).mul_const (inhomogTransition P r t z y)
    exact tendsto_nhds_unique hleft hright

/-- **Positivity from laziness and past positivity**: if $P$ is lazy ($P_u(x, x) \ge 1/2$) and
for every $x \in V$ there exists $s < t_0$ with $\pi_s(x) > 0$, then $\pi_t(x) > 0$ for all
$t \ge t_0$ and all $x \in V$. -/
theorem hasRankOneLimitAt_pos_of_lazy {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) (hlazy : ∀ u x, (1 / 2 : ℝ) ≤ P u x x)
    {π : ℤ → V → ℝ} (hπ : ∀ s, HasRankOneLimitAt P s (π s)) (t₀ : ℤ)
    (hsupp : ∀ x : V, ∃ s < t₀, 0 < π s x) {t : ℤ} (ht : t₀ ≤ t) (x : V) :
    0 < π t x := by
  obtain ⟨s, hst₀, hsx⟩ := hsupp x
  have hst : s ≤ t := hst₀.le.trans ht
  have hinv := hasRankOneLimitAt_vecMul_inhomogTransition hst (hπ s) (hπ t)
  rw [hinv, Matrix.vecMul, dotProduct]
  have hterm : π s x * inhomogTransition P s t x x ≤
      ∑ z : V, π s z * inhomogTransition P s t z x :=
    Finset.single_le_sum (fun z _ ↦ mul_nonneg ((hπ s).1.nonneg z)
      ((isStochasticMatrix_inhomogTransition hP s t).nonneg z x)) (Finset.mem_univ x)
  have hpos : 0 < π s x * inhomogTransition P s t x x :=
    mul_pos hsx (lt_of_lt_of_le (by positivity)
      (inhomogTransition_self_pow_half_le hP hlazy hst x))
  exact hpos.trans_le hterm

end TargetDist

/-! ### 4. Law of the Stationary Chain on `ℤ → V` -/

section StationaryLaw

private def finSnocEquiv (α : Type*) (k : ℕ) :
    (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun x := (Fin.init x, x (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Fin.snoc_castSucc (α := fun _ ↦ α) (x (Fin.last k)) (Fin.init x) j
    · exact Fin.snoc_last (α := fun _ ↦ α) (x (Fin.last k)) (Fin.init x)
  right_inv p := by ext <;> simp

private def finConsEquiv (α : Type*) (k : ℕ) :
    (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl
  right_inv p := by ext <;> simp

private noncomputable def chainWindowWeight {V : Type*} (P : ℤ → Matrix V V ℝ)
    (π : ℤ → V → ℝ) (a : ℤ) (k : ℕ) (x : Fin (k + 1) → V) : ℝ :=
  π a (x 0) * ∏ j : Fin k, P (a + (j : ℤ) + 1) (x j.castSucc) (x j.succ)

private lemma chainWindowWeight_nonneg {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (a : ℤ) (k : ℕ) (x : Fin (k + 1) → V) :
    0 ≤ chainWindowWeight P π a k x :=
  mul_nonneg ((hπ a).nonneg (x 0)) (Finset.prod_nonneg fun _ _ ↦ (hP _).nonneg _ _)

private lemma chainWindowWeight_snoc {V : Type*} (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (a : ℤ) (k : ℕ) (y : Fin (k + 1) → V) (v : V) :
    chainWindowWeight P π a (k + 1) (Fin.snoc (α := fun _ ↦ V) y v) =
      chainWindowWeight P π a k y * P (a + (k : ℤ) + 1) (y (Fin.last k)) v := by
  have hcast : ∀ j : Fin (k + 1), Fin.snoc (α := fun _ ↦ V) y v j.castSucc = y j :=
    fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ V) v y j
  have hlast : Fin.snoc (α := fun _ ↦ V) y v (Fin.last (k + 1)) = v :=
    Fin.snoc_last (α := fun _ ↦ V) v y
  unfold chainWindowWeight
  rw [Fin.prod_univ_castSucc, show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
    hcast 0, show (Fin.last k).succ = Fin.last (k + 1) from rfl, hlast, hcast (Fin.last k)]
  have hprod :
      (∏ x : Fin k, P (a + ((x.castSucc : Fin (k + 1)) : ℤ) + 1)
        (Fin.snoc (α := fun _ ↦ V) y v x.castSucc.castSucc)
        (Fin.snoc (α := fun _ ↦ V) y v x.castSucc.succ)) =
        ∏ x : Fin k, P (a + (x : ℤ) + 1) (y x.castSucc) (y x.succ) := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [hcast x.castSucc, show x.castSucc.succ = x.succ.castSucc from rfl, hcast x.succ,
      Fin.val_castSucc]
  rw [hprod, Fin.val_last]
  ring

private lemma chainWindowWeight_cons {V : Type*} (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (a : ℤ) (k : ℕ) (v : V) (y : Fin (k + 1) → V) :
    chainWindowWeight P π a (k + 1) (Fin.cons (α := fun _ ↦ V) v y) =
      π a v * P (a + 1) v (y 0) *
        ∏ j : Fin k, P ((a + 1) + (j : ℤ) + 1) (y j.castSucc) (y j.succ) := by
  have hzero : Fin.cons (α := fun _ ↦ V) v y 0 = v := Fin.cons_zero (α := fun _ ↦ V) v y
  have hsucc : ∀ j : Fin (k + 1), Fin.cons (α := fun _ ↦ V) v y j.succ = y j :=
    fun j ↦ Fin.cons_succ (α := fun _ ↦ V) v y j
  unfold chainWindowWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.castSucc_zero,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [hzero, show (0 : Fin (k + 1)).succ = Fin.succ (0 : Fin (k + 1)) from rfl, hsucc 0]
  have hprod :
      (∏ x : Fin k, P (a + ((x : ℤ) + 1) + 1)
        (Fin.cons (α := fun _ ↦ V) v y x.succ.castSucc)
        (Fin.cons (α := fun _ ↦ V) v y x.succ.succ)) =
        ∏ x : Fin k, P (a + 1 + (x : ℤ) + 1) (y x.castSucc) (y x.succ) := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [show x.succ.castSucc = x.castSucc.succ from rfl, hsucc x.castSucc, hsucc x.succ]
    congr 1; ring
  rw [hprod]
  ring

private lemma sum_chainWindowWeight {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (a : ℤ) (k : ℕ) :
    ∑ x : Fin (k + 1) → V, chainWindowWeight P π a k x = 1 := by
  induction k with
  | zero =>
    have heq : ∑ x : Fin 1 → V, chainWindowWeight P π a 0 x = ∑ v : V, π a v :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun x ↦ by simp [chainWindowWeight]
    rw [heq, (hπ a).sum_eq_one]
  | succ k ih =>
    have heq :
        ∑ x : Fin (k + 2) → V, chainWindowWeight P π a (k + 1) x =
          ∑ p : (Fin (k + 1) → V) × V,
            chainWindowWeight P π a k p.1 * P (a + (k : ℤ) + 1) (p.1 (Fin.last k)) p.2 :=
      (Fintype.sum_equiv (finSnocEquiv V (k + 1)).symm _ _ fun p ↦
        (chainWindowWeight_snoc P π a k p.1 p.2).symm).symm
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hP _).row_sum, mul_one, ih]

private noncomputable def chainWindowPMF {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (a : ℤ) (k : ℕ) :
    PMF (Fin (k + 1) → V) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (chainWindowWeight P π a k x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun x _ ↦ chainWindowWeight_nonneg hP hπ a k x),
      sum_chainWindowWeight hP hπ a k, ENNReal.ofReal_one])

private lemma chainWindowPMF_apply {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (a : ℤ) (k : ℕ) (x : Fin (k + 1) → V) :
    chainWindowPMF hP hπ a k x = ENNReal.ofReal (chainWindowWeight P π a k x) :=
  rfl

private lemma chainWindowPMF_map_init {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (a : ℤ) (k : ℕ) :
    (chainWindowPMF hP hπ a (k + 1)).map Fin.init = chainWindowPMF hP hπ a k := by
  classical
  ext y
  simp_rw [PMF.map_apply, tsum_fintype, chainWindowPMF_apply]
  trans ∑ p : (Fin (k + 1) → V) × V,
      (@ite _ (y = p.1) (Classical.propDecidable _) (ENNReal.ofReal
        (chainWindowWeight P π a (k + 1) (Fin.snoc (α := fun _ ↦ V) p.1 p.2))) 0)
  · refine (Fintype.sum_equiv (finSnocEquiv V (k + 1)).symm _ _ fun p ↦ ?_).symm
    change (@ite _ (y = p.1) (Classical.propDecidable _) _ 0) =
      @ite _ (y = Fin.init (Fin.snoc (α := fun _ ↦ V) p.1 p.2)) (Classical.propDecidable _) _ 0
    have hinit : Fin.init (Fin.snoc (α := fun _ ↦ V) p.1 p.2) = p.1 :=
      Fin.init_snoc (α := fun _ ↦ V) p.2 p.1
    by_cases hp : y = p.1
    · rw [ite_eq_left hp, ite_eq_left (hp.trans hinit.symm)]; rfl
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (h.trans hinit))]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    have hinner : ∀ v : V,
        (∑ x : Fin (k + 1) → V,
          @ite _ (y = x) (Classical.propDecidable _) (ENNReal.ofReal
            (chainWindowWeight P π a (k + 1) (Fin.snoc (α := fun _ ↦ V) x v))) 0) =
          ENNReal.ofReal (chainWindowWeight P π a (k + 1) (Fin.snoc (α := fun _ ↦ V) y v)) := by
      intro v
      rw [Finset.sum_eq_single y]
      · exact ite_eq_left rfl
      · intro x _ hxy; exact ite_eq_right hxy.symm
      · simp
    simp_rw [hinner, chainWindowWeight_snoc]
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun v _ ↦ mul_nonneg
      (chainWindowWeight_nonneg hP hπ a k y) ((hP _).nonneg _ _)),
      ← Finset.mul_sum, (hP _).row_sum, mul_one]

private lemma chainWindowPMF_map_tail {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    (hπ_step : ∀ u, π (u + 1) = π u ᵥ* P (u + 1)) (a : ℤ) (k : ℕ) :
    (chainWindowPMF hP hπ a (k + 1)).map Fin.tail = chainWindowPMF hP hπ (a + 1) k := by
  classical
  ext y
  simp_rw [PMF.map_apply, tsum_fintype, chainWindowPMF_apply]
  trans ∑ p : V × (Fin (k + 1) → V),
      (@ite _ (y = p.2) (Classical.propDecidable _) (ENNReal.ofReal
        (chainWindowWeight P π a (k + 1) (Fin.cons (α := fun _ ↦ V) p.1 p.2))) 0)
  · refine (Fintype.sum_equiv (finConsEquiv V (k + 1)).symm _ _ fun p ↦ ?_).symm
    change (@ite _ (y = p.2) (Classical.propDecidable _) _ 0) =
      @ite _ (y = Fin.tail (Fin.cons (α := fun _ ↦ V) p.1 p.2)) (Classical.propDecidable _) _ 0
    have htail : Fin.tail (Fin.cons (α := fun _ ↦ V) p.1 p.2) = p.2 := rfl
    by_cases hp : y = p.2
    · rw [ite_eq_left hp, ite_eq_left (hp.trans htail.symm)]; rfl
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (h.trans htail))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ v : V,
        (∑ x : Fin (k + 1) → V,
          @ite _ (y = x) (Classical.propDecidable _) (ENNReal.ofReal
            (chainWindowWeight P π a (k + 1) (Fin.cons (α := fun _ ↦ V) v x))) 0) =
          ENNReal.ofReal (chainWindowWeight P π a (k + 1) (Fin.cons (α := fun _ ↦ V) v y)) := by
      intro v
      rw [Finset.sum_eq_single y]
      · exact ite_eq_left rfl
      · intro x _ hxy; exact ite_eq_right hxy.symm
      · simp
    simp_rw [hinner, chainWindowWeight_cons]
    have hnonneg : ∀ v : V, 0 ≤ π a v * P (a + 1) v (y 0) *
        ∏ j : Fin k, P ((a + 1) + (j : ℤ) + 1) (y j.castSucc) (y j.succ) :=
      fun v ↦ mul_nonneg (mul_nonneg ((hπ a).nonneg v) ((hP _).nonneg _ _))
        (Finset.prod_nonneg fun _ _ ↦ (hP _).nonneg _ _)
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun v _ ↦ hnonneg v), ← Finset.sum_mul,
      show ∑ v : V, π a v * P (a + 1) v (y 0) = π (a + 1) (y 0) by
        rw [hπ_step a, Matrix.vecMul, dotProduct]]
    rfl

private lemma chainWindowPMF_cast {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    {a b : ℤ} (hab : a = b) {m n : ℕ} (hmn : m = n) :
    (chainWindowPMF hP hπ a m).map
        (fun (x : Fin (m + 1) → V) (i : Fin (n + 1)) ↦ x ⟨i.val, by omega⟩) =
      chainWindowPMF hP hπ b n := by
  subst hab hmn; exact PMF.map_id _

private lemma chainWindowPMF_map_right {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (a : ℤ) (m r : ℕ) :
    (chainWindowPMF hP hπ a (m + r)).map
        (fun (x : Fin (m + r + 1) → V) (i : Fin (m + 1)) ↦ x ⟨i.val, by omega⟩) =
      chainWindowPMF hP hπ a m := by
  induction r with
  | zero => exact PMF.map_id _
  | succ r ih =>
    let castF : (Fin (m + (r + 1) + 1) → V) → (Fin (m + r + 1 + 1) → V) :=
      fun x i ↦ x ⟨i.val, by omega⟩
    have hsplit :
        (fun (x : Fin (m + (r + 1) + 1) → V) (i : Fin (m + 1)) ↦ x ⟨i.val, by omega⟩) =
          (fun (y : Fin (m + r + 1) → V) (i : Fin (m + 1)) ↦ y ⟨i.val, by omega⟩) ∘
            (Fin.init ∘ castF) := rfl
    rw [hsplit, ← PMF.map_comp, ← PMF.map_comp, chainWindowPMF_cast hP hπ rfl (by omega),
      chainWindowPMF_map_init hP hπ, ih]

private lemma chainWindowPMF_map_left {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    (hπ_step : ∀ u, π (u + 1) = π u ᵥ* P (u + 1)) (a : ℤ) (l k : ℕ) :
    (chainWindowPMF hP hπ (a - l) (l + k)).map
        (fun (x : Fin (l + k + 1) → V) (i : Fin (k + 1)) ↦ x ⟨l + i.val, by omega⟩) =
      chainWindowPMF hP hπ a k := by
  induction l generalizing a with
  | zero =>
    simpa using chainWindowPMF_cast hP hπ (a := a - (0 : ℕ)) (b := a) (by omega)
      (m := 0 + k) (n := k) (by omega)
  | succ l ih =>
    let castF : (Fin (l + 1 + k + 1) → V) → (Fin ((l + k) + 1 + 1) → V) :=
      fun x i ↦ x ⟨i.val, by omega⟩
    have hsplit :
        (fun (x : Fin (l + 1 + k + 1) → V) (i : Fin (k + 1)) ↦ x ⟨l + 1 + i.val, by omega⟩) =
          (fun (y : Fin (l + k + 1) → V) (i : Fin (k + 1)) ↦ y ⟨l + i.val, by omega⟩) ∘
            (Fin.tail ∘ castF) := by
      ext x i; simp only [Function.comp_apply, Fin.tail, castF]; congr 1; ext; dsimp; omega
    rw [hsplit, ← PMF.map_comp, ← PMF.map_comp, chainWindowPMF_cast hP hπ rfl (by omega),
      chainWindowPMF_map_tail hP hπ hπ_step,
      show a - ((l + 1 : ℕ) : ℤ) + 1 = a - (l : ℤ) by omega]
    exact ih a

private lemma chainWindowPMF_map_subwindow {V : Type*} [Fintype V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    (hπ_step : ∀ u, π (u + 1) = π u ᵥ* P (u + 1)) (a : ℤ) (l k r : ℕ) :
    (chainWindowPMF hP hπ (a - l) (l + k + r)).map
        (fun (x : Fin (l + k + r + 1) → V) (i : Fin (k + 1)) ↦ x ⟨l + i.val, by omega⟩) =
      chainWindowPMF hP hπ a k := by
  have hsplit :
      (fun (x : Fin (l + k + r + 1) → V) (i : Fin (k + 1)) ↦ x ⟨l + i.val, by omega⟩) =
        (fun (y : Fin (l + k + 1) → V) (i : Fin (k + 1)) ↦ y ⟨l + i.val, by omega⟩) ∘
          (fun (x : Fin (l + k + r + 1) → V) (i : Fin (l + k + 1)) ↦ x ⟨i.val, by omega⟩) := rfl
  rw [hsplit, ← PMF.map_comp, chainWindowPMF_map_right hP hπ (a - l) (l + k) r,
    chainWindowPMF_map_left hP hπ hπ_step a l k]

private noncomputable def windowLower (I : Finset ℤ) : ℤ :=
  if h : I.Nonempty then I.min' h else 0

private noncomputable def windowUpper (I : Finset ℤ) : ℤ :=
  if h : I.Nonempty then I.max' h else 0

private lemma windowLower_le_mem {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) : windowLower I ≤ i := by
  have hne : I.Nonempty := ⟨i, hi⟩; simp [windowLower, hne, I.min'_le i hi]

private lemma mem_le_windowUpper {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) : i ≤ windowUpper I := by
  have hne : I.Nonempty := ⟨i, hi⟩; simp [windowUpper, hne, I.le_max' i hi]

private lemma windowLower_le_windowUpper (I : Finset ℤ) : windowLower I ≤ windowUpper I := by
  by_cases h : I.Nonempty
  · obtain ⟨i, hi⟩ := h; exact (windowLower_le_mem hi).trans (mem_le_windowUpper hi)
  · simp [windowLower, windowUpper, h]

private lemma windowLower_anti {J I : Finset ℤ} (hJI : J ⊆ I) (hJ : J.Nonempty) :
    windowLower I ≤ windowLower J := by
  have hI : I.Nonempty := hJ.mono hJI
  simp [windowLower, hI, hJ, I.min'_le _ (hJI (J.min'_mem hJ))]

private lemma windowUpper_mono {J I : Finset ℤ} (hJI : J ⊆ I) (hJ : J.Nonempty) :
    windowUpper J ≤ windowUpper I := by
  have hI : I.Nonempty := hJ.mono hJI
  simp [windowUpper, hI, hJ, I.le_max' _ (hJI (J.max'_mem hJ))]

private noncomputable def inhomogProjFamily {V : Type*} [Fintype V] [MeasurableSpace V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (I : Finset ℤ) : Measure (∀ _ : I, V) :=
  (chainWindowPMF hP hπ (windowLower I) (windowUpper I - windowLower I).toNat).toMeasure.map
    (fun x (i : I) ↦ x ⟨(i.val - windowLower I).toNat, by
      have _ := windowLower_le_mem i.property; have _ := mem_le_windowUpper i.property; omega⟩)

private instance instIsProbabilityMeasureInhomogProjFamily
    {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t)) (I : Finset ℤ) :
    IsProbabilityMeasure (inhomogProjFamily hP hπ I) := by
  rw [inhomogProjFamily]
  have : AEMeasurable
      (fun (x : Fin ((windowUpper I - windowLower I).toNat + 1) → V) (i : I) ↦
        x ⟨(i.val - windowLower I).toNat, by
          have _ := windowLower_le_mem i.property; have _ := mem_le_windowUpper i.property; omega⟩)
      (chainWindowPMF hP hπ (windowLower I) (windowUpper I - windowLower I).toNat).toMeasure :=
    (measurable_of_countable _).aemeasurable
  infer_instance

private lemma isProjectiveMeasureFamily_inhomogProjFamily
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    (hπ_inv : ∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ V) (inhomogProjFamily hP hπ) := by
  have hπ_step : ∀ u, π (u + 1) = π u ᵥ* P (u + 1) := fun u ↦ by
    simpa using hπ_inv u (u + 1) (by omega)
  intro I J hJI
  by_cases hJ : J.Nonempty
  · set aI := windowLower I; set bI := windowUpper I
    set aJ := windowLower J; set bJ := windowUpper J
    set l := (aJ - aI).toNat; set k := (bJ - aJ).toNat; set r := (bI - bJ).toNat
    have haIJ : aI ≤ aJ := windowLower_anti hJI hJ
    have haJbJ : aJ ≤ bJ := windowLower_le_windowUpper J
    have hbJI : bJ ≤ bI := windowUpper_mono hJI hJ
    have haI_eq : aJ - (l : ℤ) = aI := by omega
    have hbI_eq : (bI - aI).toNat = l + k + r := by omega
    have hcast := chainWindowPMF_cast hP hπ haI_eq.symm hbI_eq
    have hsub :
        (chainWindowPMF hP hπ aI (bI - aI).toNat).map
            (fun (x : Fin ((bI - aI).toNat + 1) → V) (i : Fin (k + 1)) ↦
              x ⟨l + i.val, by omega⟩) =
          chainWindowPMF hP hπ aJ k := by
      have hcomp0 :
          (fun (x : Fin ((bI - aI).toNat + 1) → V) (i : Fin (k + 1)) ↦
            x ⟨l + i.val, by omega⟩) =
          (fun (y : Fin (l + k + r + 1) → V) (i : Fin (k + 1)) ↦ y ⟨l + i.val, by omega⟩) ∘
            (fun (x : Fin ((bI - aI).toNat + 1) → V) (i : Fin (l + k + r + 1)) ↦
              x ⟨i.val, by omega⟩) := rfl
      rw [hcomp0, ← PMF.map_comp, hcast, chainWindowPMF_map_subwindow hP hπ hπ_step aJ l k r]
    have hmeas_sub := congrArg PMF.toMeasure hsub
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)] at hmeas_sub
    let fI : (Fin ((bI - aI).toNat + 1) → V) → (∀ _ : I, V) :=
      fun x i ↦ x ⟨(i.val - aI).toNat, by
        have _ := windowLower_le_mem i.property; have _ := mem_le_windowUpper i.property; omega⟩
    let fJ : (Fin ((bJ - aJ).toNat + 1) → V) → (∀ _ : J, V) :=
      fun y j ↦ y ⟨(j.val - aJ).toNat, by
        have _ := windowLower_le_mem j.property; have _ := mem_le_windowUpper j.property; omega⟩
    let gSub : (Fin ((bI - aI).toNat + 1) → V) → (Fin (k + 1) → V) :=
      fun x i ↦ x ⟨l + i.val, by omega⟩
    have hcomp : (Finset.restrict₂ (π := fun _ ↦ V) hJI) ∘ fI = fJ ∘ gSub := by
      ext x j; simp only [Function.comp_apply, Finset.restrict₂_def, fI, fJ, gSub]
      have _ := windowLower_le_mem j.property; congr 1; ext; dsimp [l]; omega
    have hmap1 :
        Measure.map (Finset.restrict₂ (π := fun _ ↦ V) hJI)
            ((chainWindowPMF hP hπ aI (bI - aI).toNat).toMeasure.map fI) =
          (chainWindowPMF hP hπ aI (bI - aI).toNat).toMeasure.map
            ((Finset.restrict₂ (π := fun _ ↦ V) hJI) ∘ fI) :=
      Measure.map_map (Finset.measurable_restrict₂ (X := fun _ ↦ V) hJI)
        (measurable_of_countable fI)
    have hmap2 :
        ((chainWindowPMF hP hπ aI (bI - aI).toNat).toMeasure.map gSub).map fJ =
          (chainWindowPMF hP hπ aI (bI - aI).toNat).toMeasure.map (fJ ∘ gSub) :=
      Measure.map_map (measurable_of_countable fJ) (measurable_of_countable gSub)
    rw [inhomogProjFamily, inhomogProjFamily, hmap1, hcomp, ← hmap2, hmeas_sub]
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ; subst hJ
    have hsub : Subsingleton ((j : ↥(∅ : Finset ℤ)) → V) := ⟨fun f g ↦ funext fun j ↦
      False.elim (Finset.notMem_empty j.val j.property)⟩
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ hsub.elim x y ▸ hx
      rw [huniv, measure_univ, measure_univ]

private lemma measureReal_inhomogProjFamily_eq
    {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    (I : Finset ℤ) (S : Set (∀ _ : I, V))
    (w : Fin ((windowUpper I - windowLower I).toNat + 1) → V)
    (hw : (fun (x : Fin ((windowUpper I - windowLower I).toNat + 1) → V) (i : I) ↦
        x ⟨(i.val - windowLower I).toNat, by
          have _ := windowLower_le_mem i.property; have _ :=
              mem_le_windowUpper i.property; omega⟩) ⁻¹' S =
      {w}) :
    (inhomogProjFamily hP hπ I).real S =
      chainWindowWeight P π (windowLower I) (windowUpper I - windowLower I).toNat w := by
  classical
  rw [measureReal_def, inhomogProjFamily,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite S).measurableSet,
    hw, PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w), chainWindowPMF_apply,
    ENNReal.toReal_ofReal (chainWindowWeight_nonneg hP hπ _ _ _)]

/-- Existence of a two-sided probability measure realizing the time-inhomogeneous Markov chain
with time-$t$ marginals $\pi_t$ and one-step transition weights $\pi_t(x)\,P_{t+1}(x, y)$. -/
public theorem exists_inhomogStationaryLaw
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
    (hπ_inv : ∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t) :
    ∃ μ : Measure (ℤ → V), IsProbabilityMeasure μ ∧
      (∀ t y, μ.real {ω : ℤ → V | ω t = y} = π t y) ∧
      (∀ t x y, μ.real {ω : ℤ → V | ω t = x ∧ ω (t + 1) = y} = π t x * P (t + 1) x y) := by
  classical
  have : ∀ I : Finset ℤ, IsProbabilityMeasure (inhomogProjFamily hP hπ I) :=
    instIsProbabilityMeasureInhomogProjFamily hP hπ
  obtain ⟨μ, hprob, hlim⟩ := TauCeti.Measure.exists_isProjectiveLimit_of_countable
    (X := fun _ : ℤ ↦ V) (inhomogProjFamily hP hπ)
    (isProjectiveMeasureFamily_inhomogProjFamily hP hπ hπ_inv)
  refine ⟨μ, hprob, fun t y ↦ ?_, fun t x y ↦ ?_⟩
  · let I : Finset ℤ := {t}
    let S : Set (∀ _ : I, V) := {f | f ⟨t, Finset.mem_singleton_self t⟩ = y}
    have ha : windowLower I = t := by simp [windowLower, I]
    have hb : windowUpper I = t := by simp [windowUpper, I]
    have hzero : (windowUpper I - windowLower I).toNat = 0 := by omega
    rw [measureReal_def, show {ω : ℤ → V | ω t = y} = I.restrict ⁻¹' S from rfl,
      ← Measure.map_apply (Finset.measurable_restrict I) (Set.toFinite S).measurableSet,
      hlim I, ← measureReal_def, measureReal_inhomogProjFamily_eq hP hπ I S (fun _ ↦ y)]
    · have hfn : ∀ (m : ℕ) (hm : m = 0) (g : Fin (m + 1) → V),
          chainWindowWeight P π t m g = π t (g ⟨0, by omega⟩) := by
        rintro m rfl g; simp [chainWindowWeight]
      rw [ha]; exact hfn _ hzero _
    · ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, S, Set.mem_ofPred_eq]
      have h0 : (⟨(t - windowLower I).toNat, by omega⟩ :
          Fin ((windowUpper I - windowLower I).toNat + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨fun hf i ↦ ?_, fun hf ↦ ?_⟩
      · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi, ← h0]; exact hf
      · rw [h0]; exact hf ⟨0, by omega⟩
  · let I : Finset ℤ := {t, t + 1}
    have ht_mem : t ∈ I := Finset.mem_insert_self t {t + 1}
    have ht1_mem : t + 1 ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self (t + 1))
    let S : Set (∀ _ : I, V) := {f | f ⟨t, ht_mem⟩ = x ∧ f ⟨t + 1, ht1_mem⟩ = y}
    have ha : windowLower I = t := by
      simp only [windowLower, I, Finset.insert_nonempty, ↓reduceDIte]
      exact le_antisymm (Finset.min'_le I t ht_mem)
        (Finset.le_min' I (Finset.insert_nonempty t {t + 1}) t fun z hz ↦ by
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz; omega)
    have hb : windowUpper I = t + 1 := by
      simp only [windowUpper, I, Finset.insert_nonempty, ↓reduceDIte]
      exact le_antisymm
        (Finset.max'_le I (Finset.insert_nonempty t {t + 1}) (t + 1) fun z hz ↦ by
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hz; omega)
        (Finset.le_max' I (t + 1) ht1_mem)
    have hone : (windowUpper I - windowLower I).toNat = 1 := by omega
    let w : Fin ((windowUpper I - windowLower I).toNat + 1) → V :=
        fun i ↦ if i.val = 0 then x else y
    rw [measureReal_def, show {ω : ℤ → V | ω t = x ∧ ω (t + 1) = y} = I.restrict ⁻¹' S from rfl,
      ← Measure.map_apply (Finset.measurable_restrict I) (Set.toFinite S).measurableSet,
      hlim I, ← measureReal_def, measureReal_inhomogProjFamily_eq hP hπ I S w]
    · have hfn : ∀ (a : ℤ) (ha' : a = t) (m : ℕ) (hm : m = 1) (g : Fin (m + 1) → V)
          (hg0 : (g ⟨0, by omega⟩) = x) (hg1 : (g ⟨1, by omega⟩) = y),
          chainWindowWeight P π a m g = π t x * P (t + 1) x y := by
        rintro a rfl m rfl g hg0 hg1
        unfold chainWindowWeight
        rw [Fintype.prod_unique, show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
          show ((default : Fin 1) : ℤ) = 0 from rfl, add_zero,
          show (default : Fin 1).castSucc = ⟨0, by omega⟩ from rfl,
          show (default : Fin 1).succ = ⟨1, by omega⟩ from rfl, hg0, hg1]
      exact hfn (windowLower I) ha _ hone w rfl rfl
    · ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, S, w, Set.mem_ofPred_eq]
      have h0 : (⟨(t - windowLower I).toNat, by omega⟩ :
          Fin ((windowUpper I - windowLower I).toNat + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h1 : (⟨(t + 1 - windowLower I).toNat, by omega⟩ :
          Fin ((windowUpper I - windowLower I).toNat + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨fun ⟨hz0, hz1⟩ i ↦ ?_, fun hz ↦ ⟨?_, ?_⟩⟩
      · rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          have hw0 : (if (⟨0, by omega⟩ :
              Fin ((windowUpper I - windowLower I).toNat + 1)).val = 0 then x else y) = x := rfl
          rw [hi0, hw0, ← h0]; exact hz0
        · have hi1 : i = ⟨1, by omega⟩ := Fin.ext hi
          have hw1 : (if (⟨1, by omega⟩ :
              Fin ((windowUpper I - windowLower I).toNat + 1)).val = 0 then x else y) = y := rfl
          rw [hi1, hw1, ← h1]; exact hz1
      · simpa [h0] using hz ⟨0, by omega⟩
      · simpa [h1] using hz ⟨1, by omega⟩

public section

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
  {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
  (hπ_inv : ∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t)

/-- The law of the stationary time-inhomogeneous Markov chain on $\mathbb{Z} \to V$ constructed via
Kolmogorov's projective-limit extension theorem. -/
noncomputable def inhomogStationaryLaw : Measure (ℤ → V) :=
  (exists_inhomogStationaryLaw hP hπ hπ_inv).choose

/-- The stationary chain law `inhomogStationaryLaw` is a probability measure. -/
instance instIsProbabilityMeasureInhomogStationaryLaw :
    IsProbabilityMeasure (inhomogStationaryLaw hP hπ hπ_inv) :=
  (exists_inhomogStationaryLaw hP hπ hπ_inv).choose_spec.1

/-- Time-$t$ marginal distribution of `inhomogStationaryLaw`:
$\mathbb{P}^P(X_t = y) = \pi_t(y)$ for every $t \in \mathbb{Z}$ and $y \in V$. -/
theorem inhomogStationaryLaw_eval_singleton (t : ℤ) (y : V) :
    (inhomogStationaryLaw hP hπ hπ_inv).real {ω : ℤ → V | ω t = y} = π t y :=
  (exists_inhomogStationaryLaw hP hπ hπ_inv).choose_spec.2.1 t y

/-- Two-time consecutive joint mass under `inhomogStationaryLaw`:
$\mathbb{P}^P(X_t = x, X_{t+1} = y) = \pi_t(x)\,P_{t+1}(x, y)$. -/
theorem inhomogStationaryLaw_pair_singleton (t : ℤ) (x y : V) :
    (inhomogStationaryLaw hP hπ hπ_inv).real {ω : ℤ → V | ω t = x ∧ ω (t + 1) = y} =
      π t x * P (t + 1) x y :=
  (exists_inhomogStationaryLaw hP hπ hπ_inv).choose_spec.2.2 t x y

/-- Stationary flow identity:
$\mathbb{P}^P(X_t \in A, X_{t+1} = y) = \sum_{x \in A} \pi_t(x)\,P_{t+1}(x, y)$. -/
theorem inhomogStationaryLaw_mem_pair_singleton (t : ℤ) (A : Finset V) (y : V) :
    (inhomogStationaryLaw hP hπ hπ_inv).real {ω : ℤ → V | ω t ∈ A ∧ ω (t + 1) = y} =
      ∑ x ∈ A, π t x * P (t + 1) x y := by
  have hunion :
      {ω : ℤ → V | ω t ∈ A ∧ ω (t + 1) = y} =
        ⋃ x ∈ A, {ω : ℤ → V | ω t = x ∧ ω (t + 1) = y} := by ext ω; simp
  have hmeas : ∀ x : V, MeasurableSet {ω : ℤ → V | ω t = x ∧ ω (t + 1) = y} := fun x ↦
    ((measurable_pi_apply (X := fun _ : ℤ ↦ V) t) (MeasurableSet.singleton x)).inter
      ((measurable_pi_apply (X := fun _ : ℤ ↦ V) (t + 1)) (MeasurableSet.singleton y))
  rw [hunion, measureReal_biUnion_finset (fun x _ x' _ hxx' ↦ Set.disjoint_left.mpr
    fun ω h1 h2 ↦ by
      dsimp only [Set.mem_ofPred_eq] at h1 h2
      exact hxx' (h1.1.symm.trans h2.1)) (fun x _ ↦ hmeas x)]
  exact Finset.sum_congr rfl fun x _ ↦ inhomogStationaryLaw_pair_singleton hP hπ hπ_inv t x y

end

end StationaryLaw

@[expose] public section

/-! ### 5. Time-Inhomogeneous Mixing Distance and Mixing Time -/

section MixingTime

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Worst-case total-variation distance at time $t$ from starting time $s \le t$:
$d(s, t) = \sup_{x \in V} \|P^{s, t}(x, \cdot) - \pi_t(\cdot)\|_{\mathrm{TV}}$. -/
noncomputable def inhomogMixingDist (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (s t : ℤ) : ℝ :=
  sSup {r : ℝ | ∃ x : V, r = tvDistVec (inhomogTransition P s t x) (π t)}

/-- Definitional unfolding of `ProbabilityTheory.inhomogMixingDist`. -/
theorem inhomogMixingDist_def (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (s t : ℤ) :
    inhomogMixingDist P π s t =
      sSup {r : ℝ | ∃ x : V, r = tvDistVec (inhomogTransition P s t x) (π t)} :=
  rfl

/-- `inhomogMixingDist` is nonnegative. -/
lemma inhomogMixingDist_nonneg (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (s t : ℤ) :
    0 ≤ inhomogMixingDist P π s t :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ tvDistVec_nonneg _ _

private lemma inhomogMixingDist_bddAbove (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (s t : ℤ) :
    BddAbove {r : ℝ | ∃ x : V, r = tvDistVec (inhomogTransition P s t x) (π t)} := by
  by_cases hE : IsEmpty V
  · exact ⟨0, fun _ ⟨x, _⟩ ↦ (hE.false x).elim⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    let hne : (Finset.univ (α := V)).Nonempty := ⟨x₀, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne (fun x ↦ tvDistVec (inhomogTransition P s t x) (π t)), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Finset.le_sup' (fun z ↦ tvDistVec (inhomogTransition P s t z) (π t)) (Finset.mem_univ x)

/-- Pointwise starting-state TV distance is bounded by `inhomogMixingDist`. -/
lemma tvDistVec_inhomogTransition_le_inhomogMixingDist (P : ℤ → Matrix V V ℝ)
    (π : ℤ → V → ℝ) (s t : ℤ) (x : V) :
    tvDistVec (inhomogTransition P s t x) (π t) ≤ inhomogMixingDist P π s t :=
  le_csSup (inhomogMixingDist_bddAbove P π s t) ⟨x, rfl⟩

/-- Upper-bound characterization of `inhomogMixingDist P π s t` for `0 ≤ c`. -/
theorem inhomogMixingDist_le_iff (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (s t : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    inhomogMixingDist P π s t ≤ c ↔ ∀ x : V, tvDistVec (inhomogTransition P s t x) (π t) ≤ c :=
  ⟨fun h x ↦ (tvDistVec_inhomogTransition_le_inhomogMixingDist P π s t x).trans h,
    fun h ↦ Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ h x) hc⟩

/-- Right monotonicity: $d(u, t) \le d(u, s)$ for $u \le s \le t$. -/
theorem inhomogMixingDist_antitone_right {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) {π : ℤ → V → ℝ} (hπ_prob : ∀ v, IsProbDist (π v))
    (hπ_inv : ∀ r v, r ≤ v → π v = π r ᵥ* inhomogTransition P r v)
    {u s t : ℤ} (hus : u ≤ s) (hst : s ≤ t) :
    inhomogMixingDist P π u t ≤ inhomogMixingDist P π u s := by
  refine (inhomogMixingDist_le_iff P π u t (inhomogMixingDist_nonneg P π u s)).mpr fun x ↦ ?_
  have hrow : inhomogTransition P u t x =
      inhomogTransition P u s x ᵥ* inhomogTransition P s t := by
    rw [← inhomogTransition_mul P hus hst]
    ext z; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hPu := isStochasticMatrix_inhomogTransition hP u s
  have hPs := isStochasticMatrix_inhomogTransition hP s t
  rw [hrow, hπ_inv s t hst]
  exact (Matrix.tvDistVec_vecMul_sub_vecMul_le (inhomogTransition P s t)
    ⟨hPu.nonneg x, hPu.row_sum x⟩ (hπ_prob s)).trans
    ((mul_le_of_le_one_left (tvDistVec_nonneg _ _) (Matrix.dobrushinErgodicCoeff_le_one hPs)).trans
      (tvDistVec_inhomogTransition_le_inhomogMixingDist P π u s x))

omit [DecidableEq V] in
private lemma tvDistVec_vecMul_le {ν : V → ℝ} (M : Matrix V V ℝ) (π : V → ℝ) (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* M) π ≤ ∑ x : V, ν x * tvDistVec (M x) π := by
  rw [tvDistVec_apply]
  have hdiff (z : V) : (ν ᵥ* M) z - π z = ∑ x : V, ν x * (M x z - π z) := by
    simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hν.sum_eq_one, one_mul]
  have habs (z : V) : |(ν ᵥ* M) z - π z| ≤ ∑ x : V, ν x * |M x z - π z| := by
    rw [hdiff z]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hν.nonneg x)]
  calc (1 / 2 : ℝ) * ∑ z : V, |(ν ᵥ* M) z - π z|
      ≤ (1 / 2 : ℝ) * ∑ z : V, ∑ x : V, ν x * |M x z - π z| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ habs z) (by norm_num)
    _ = ∑ x : V, ν x * tvDistVec (M x) π := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [tvDistVec_apply, ← Finset.mul_sum]; ring

/-- Left monotonicity: $d(u, t) \le d(s, t)$ for $u \le s \le t$. -/
theorem inhomogMixingDist_antitone_left {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) (π : ℤ → V → ℝ)
    {u s t : ℤ} (hus : u ≤ s) (hst : s ≤ t) :
    inhomogMixingDist P π u t ≤ inhomogMixingDist P π s t := by
  refine (inhomogMixingDist_le_iff P π u t (inhomogMixingDist_nonneg P π s t)).mpr fun x ↦ ?_
  have hrow : inhomogTransition P u t x =
      inhomogTransition P u s x ᵥ* inhomogTransition P s t := by
    rw [← inhomogTransition_mul P hus hst]
    ext z; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hPu := isStochasticMatrix_inhomogTransition hP u s
  have hxprob : IsProbDist (inhomogTransition P u s x) := ⟨hPu.nonneg x, hPu.row_sum x⟩
  rw [hrow]
  refine (tvDistVec_vecMul_le (inhomogTransition P s t) (π t) hxprob).trans ?_
  calc ∑ z : V, inhomogTransition P u s x z * tvDistVec (inhomogTransition P s t z) (π t)
      ≤ ∑ z : V, inhomogTransition P u s x z * inhomogMixingDist P π s t :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_inhomogTransition_le_inhomogMixingDist P π s t z) (hxprob.nonneg z)
    _ = inhomogMixingDist P π s t := by rw [← Finset.sum_mul, hxprob.sum_eq_one, one_mul]

/-- Comparison $d(s, t) \le \delta(P^{s, t})$ for $s \le t$. -/
theorem inhomogMixingDist_le_dobrushinErgodicCoeff {P : ℤ → Matrix V V ℝ}
    {π : ℤ → V → ℝ} (hπ_prob : ∀ v, IsProbDist (π v))
    (hπ_inv : ∀ r v, r ≤ v → π v = π r ᵥ* inhomogTransition P r v) {s t : ℤ} (hst : s ≤ t) :
    inhomogMixingDist P π s t ≤ (inhomogTransition P s t).dobrushinErgodicCoeff := by
  refine (inhomogMixingDist_le_iff P π s t (Matrix.dobrushinErgodicCoeff_nonneg _)).mpr fun x ↦ ?_
  rw [hπ_inv s t hst, tvDistVec_comm]
  calc tvDistVec (π s ᵥ* inhomogTransition P s t) (inhomogTransition P s t x)
      ≤ ∑ y : V, π s y * tvDistVec (inhomogTransition P s t y) (inhomogTransition P s t x) :=
        tvDistVec_vecMul_le (inhomogTransition P s t) (inhomogTransition P s t x) (hπ_prob s)
    _ ≤ ∑ y : V, π s y * (inhomogTransition P s t).dobrushinErgodicCoeff :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (Matrix.tvDistVec_row_le_dobrushinErgodicCoeff _ y x) ((hπ_prob s).nonneg y)
    _ = (inhomogTransition P s t).dobrushinErgodicCoeff := by
        rw [← Finset.sum_mul, (hπ_prob s).sum_eq_one, one_mul]

/-- Comparison $\delta(P^{s, t}) \le 2\,d(s, t)$ for $s \le t$. -/
theorem dobrushinErgodicCoeff_le_two_mul_inhomogMixingDist (P : ℤ → Matrix V V ℝ)
    (π : ℤ → V → ℝ) (s t : ℤ) :
    (inhomogTransition P s t).dobrushinErgodicCoeff ≤ 2 * inhomogMixingDist P π s t := by
  refine (Matrix.dobrushinErgodicCoeff_le_iff _
    (mul_nonneg (by norm_num) (inhomogMixingDist_nonneg P π s t))).mpr fun x y ↦ ?_
  calc tvDistVec (inhomogTransition P s t x) (inhomogTransition P s t y)
      ≤ tvDistVec (inhomogTransition P s t x) (π t) +
          tvDistVec (π t) (inhomogTransition P s t y) := tvDistVec_triangle _ _ _
    _ = tvDistVec (inhomogTransition P s t x) (π t) +
          tvDistVec (inhomogTransition P s t y) (π t) := by rw [tvDistVec_comm (π t)]
    _ ≤ inhomogMixingDist P π s t + inhomogMixingDist P π s t :=
        add_le_add (tvDistVec_inhomogTransition_le_inhomogMixingDist P π s t x)
          (tvDistVec_inhomogTransition_le_inhomogMixingDist P π s t y)
    _ = 2 * inhomogMixingDist P π s t := by ring

/-- Time-inhomogeneous $\varepsilon$-mixing time at starting time $s \in \mathbb{Z}$:
$t_{\mathrm{mix}}^P(\varepsilon, s) = \inf \{t \ge 0 : d(s, s + t) \le \varepsilon\}$. -/
noncomputable def inhomogMixingTime (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (ε : ℝ) (s : ℤ) : ℕ :=
  sInf {t : ℕ | inhomogMixingDist P π s (s + (t : ℤ)) ≤ ε}

/-- Definitional unfolding of `ProbabilityTheory.inhomogMixingTime`. -/
theorem inhomogMixingTime_def (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (ε : ℝ) (s : ℤ) :
    inhomogMixingTime P π ε s = sInf {t : ℕ | inhomogMixingDist P π s (s + (t : ℤ)) ≤ ε} :=
  rfl

/-- Upper bound on `inhomogMixingTime` from an explicit mixing time $t \in \mathbb{N}$. -/
theorem inhomogMixingTime_le_of_le (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    {ε : ℝ} {s : ℤ} {t : ℕ} (ht : inhomogMixingDist P π s (s + (t : ℤ)) ≤ ε) :
    inhomogMixingTime P π ε s ≤ t :=
  Nat.sInf_le ht

/-- Guarded attainment of the threshold $\varepsilon$ at `inhomogMixingTime`. -/
theorem inhomogMixingDist_inhomogMixingTime_le (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    {ε : ℝ} {s : ℤ} (h : ∃ t : ℕ, inhomogMixingDist P π s (s + (t : ℤ)) ≤ ε) :
    inhomogMixingDist P π s (s + (inhomogMixingTime P π ε s : ℤ)) ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | inhomogMixingDist P π s (s + (t : ℤ)) ≤ ε}.Nonempty from h)

end MixingTime

/-! ### 6. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witness

private noncomputable def swapTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma isStochasticMatrix_swapTwo : IsStochasticMatrix swapTwo :=
  ⟨fun i j ↦ by simp only [swapTwo, Matrix.of_apply]; split_ifs <;> norm_num,
   fun i ↦ by fin_cases i <;> norm_num [swapTwo, Fin.sum_univ_two]⟩

private noncomputable def alternatingLazyTwoState (s : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even s then swapTwo.lazyChain else Matrix.flipChainFinTwo

private lemma isStochasticMatrix_alternatingLazyTwoState (s : ℤ) :
    IsStochasticMatrix (alternatingLazyTwoState s) := by
  unfold alternatingLazyTwoState
  split_ifs
  · exact Matrix.isStochasticMatrix_lazyChain isStochasticMatrix_swapTwo
  · exact Matrix.isStochasticMatrix_flipChainFinTwo

/-- Concrete non-vacuity witness: an alternating time-inhomogeneous lazy Markov chain on `Fin 2`
admitting the uniform rank-1 limiting distribution at every time, the stationary law on
$\mathbb{Z} \to \mathrm{Fin}\,2$, and explicit mixing time bounds. -/
theorem exists_inhomogLazyTwoState_witness :
    ∃ (P : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (π : ℤ → Fin 2 → ℝ),
      (∀ s, IsStochasticMatrix (P s)) ∧
      (∀ s x, (1 / 2 : ℝ) ≤ P s x x) ∧
      (∀ t, HasRankOneLimitAt P t (π t)) ∧
      (∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t) ∧
      (∀ s, inhomogMixingTime P π (1 / 4) s ≤ 2) := by
  let P := alternatingLazyTwoState
  let π : ℤ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hP := isStochasticMatrix_alternatingLazyTwoState
  have hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x := fun s x ↦ by
    unfold P alternatingLazyTwoState; split_ifs <;> fin_cases x <;>
      norm_num [Matrix.lazyChain_apply, Matrix.flipChainFinTwo_apply, swapTwo]
  have hπ_prob : ∀ t, IsProbDist (π t) := fun t ↦
    ⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩
  have hstep : ∀ u, π u ᵥ* P u = π (u + 1) := fun u ↦ by
    ext y; unfold P alternatingLazyTwoState; split_ifs <;> fin_cases y <;>
      norm_num [π, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.lazyChain_apply,
        Matrix.flipChainFinTwo_apply, swapTwo]
  have hinv : ∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t := by
    intro r t hrt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, t = r + k := ⟨(t - r).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simp [π]
    | succ k ih =>
      have hrk : r ≤ r + k := by omega
      rw [show r + ((k + 1 : ℕ) : ℤ) = (r + k) + 1 by omega,
        inhomogTransition_succ_right P hrk, ← Matrix.vecMul_vecMul, ← ih hrk]
      exact (hstep (r + k + 1)).symm
  have hdob : ∀ u, (P u).dobrushinErgodicCoeff ≤ 1 / 2 := fun u ↦ by
    refine (Matrix.dobrushinErgodicCoeff_le_iff (P u) (by norm_num)).mpr fun x y ↦ ?_
    unfold P alternatingLazyTwoState; split_ifs <;> fin_cases x <;> fin_cases y <;>
      norm_num [tvDistVec_apply, Fin.sum_univ_two, Matrix.lazyChain_apply,
        Matrix.flipChainFinTwo_apply, swapTwo]
  have hpow (t : ℤ) : ∀ k : ℕ,
      (inhomogTransition P (t - k) t).dobrushinErgodicCoeff ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [Matrix.dobrushinErgodicCoeff_le_one isStochasticMatrix_one]
    | succ k ih =>
      rw [show t - ((k + 1 : ℕ) : ℤ) = (t - k) - 1 by omega,
        inhomogTransition_succ_left P (by omega : t - (k : ℤ) ≤ t), pow_succ']
      exact (Matrix.dobrushinErgodicCoeff_mul_le (hP (t - k)) (inhomogTransition P (t - k) t)).trans
        (mul_le_mul (hdob (t - k)) ih (Matrix.dobrushinErgodicCoeff_nonneg _) (by norm_num))
  have hlim : ∀ t, HasRankOneLimitAt P t (π t) := by
    refine fun t ↦ ⟨hπ_prob t, fun x y ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have htv := tvDistVec_inhomogTransition_le_inhomogMixingDist P π (t - k) t x
    have hmix := (inhomogMixingDist_le_dobrushinErgodicCoeff hπ_prob hinv
      (by omega : t - (k : ℤ) ≤ t)).trans (hpow t k)
    have hsingle : |inhomogTransition P (t - k) t x y - π t y| ≤
        2 * tvDistVec (inhomogTransition P (t - k) t x) (π t) := by
      rw [tvDistVec_apply]
      have h1 := Finset.single_le_sum
        (f := fun z : Fin 2 ↦ |inhomogTransition P (t - k) t x z - π t z|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    rw [Real.dist_eq]; linarith
  refine ⟨P, π, hP, hlazy, hlim, hinv, fun s ↦ inhomogMixingTime_le_of_le P π ?_⟩
  have h2 : inhomogMixingDist P π s (s + (2 : ℕ)) ≤ (1 / 2 : ℝ) ^ 2 := by
    have hpow2 := hpow (s + (2 : ℕ)) 2
    rw [show (s + (2 : ℕ) : ℤ) - (2 : ℕ) = s by omega] at hpow2
    exact (inhomogMixingDist_le_dobrushinErgodicCoeff hπ_prob hinv (by omega)).trans hpow2
  exact h2.trans (by norm_num)

end Witness

end

end ProbabilityTheory
