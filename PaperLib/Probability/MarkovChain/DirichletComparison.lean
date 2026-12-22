module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.Unichain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Two-Measure Dirichlet Comparison, Markov Lumping, and Induced Chains

Reusable finite-state Markov-chain comparison infrastructure under standard Lean axioms:

1. **Two-measure Dirichlet comparison**:
   * `ProbabilityTheory.l2Var_le_l2Inner_sub`: centering upper bound
     $\mathrm{Var}_\pi(f) \le \langle f - c, f - c \rangle_\pi$ for any constant $c \in \mathbb{R}$.
   * `Matrix.spectralGap_le_of_dirichletEnergy_le` and
     `Matrix.spectralGap_le_sup'_div_mul_of_dirichletEnergy_le`: two-measure Dirichlet comparison
     $\gamma(Q) \le C\,\alpha\,\gamma(P)$ when $\pi_P \le C\,\pi_Q$ and
     $\mathcal{E}_{Q,\pi_Q}(f) \le \alpha\,\mathcal{E}_{P,\pi_P}(f)$.

2. **Strong Markov lumping and equivalence conjugacy**:
   * `ProbabilityTheory.pushforwardDist` and `ProbabilityTheory.IsMarkovLumping`: pushforward
     distributions along $q : S \to T$ and Dynkin's lumping condition
     $\sum_{y : q(y) = b} P(x, y) = Q(q(x), b)$.
   * Propagation of row-vector evolution (`pushforwardDist_vecMul_of_isMarkovLumping`), matrix
     powers (`IsMarkovLumping.pow`), stationary distributions
     (`IsMarkovLumping.isStationaryMeasure`), total-variation contraction
     (`tvDistVec_pushforwardDist_le`), and worst-case TV / mixing-time domination
     (`IsMarkovLumping.maxTvDist_le`, `IsMarkovLumping.mixingTime_le`).
   * Transport of Markov lumping, row-stochasticity, detailed balance, primitivity, worst-case
     total-variation distance, and mixing times across state-space equivalences $e : S \simeq T$.

3. **Matrix hitting times, mixing-time hitting bound, and induced Markov chains**:
   * `Matrix.meanSetHittingTime`: matrix entrance-time expectation bridged to
     `ProbabilityTheory.Kernel.meanSetHittingTime` (`meanSetHittingTime_eq_kernel`), Poisson
     boundary and one-step identities (`meanSetHittingTime_eq_zero_of_mem`,
     `meanSetHittingTime_eq_one_add_sum`), and superharmonic upper bounds
     (`meanSetHittingTime_le_of_superharmonic`, `toReal_meanSetHittingTime_le_of_superharmonic`).
   * `Matrix.meanSetHittingTime_le_of_maxTvDist`: uniform mixing-time hitting bound
     $\mathbb{E}_x[H_A] \le 2\,\max(t, 1) / \alpha$ when $\pi(A) \ge \alpha > 0$ and
     $d(t) \le \alpha / 2$.
   * `Matrix.inducedChain`: censored transition matrix
     $P_M = P_{MM} + P_{MN}(I - P_{NN})^{-1}P_{NM}$ on $M \subseteq S$, with invertibility,
     entrywise nonnegativity, and $1 / p_0$ exit-time bounds on $N = S \setminus M$, stochasticity,
     entrywise domination $P_{MM} \le P_M$, lazy-diagonal preservation, reversibility, primitivity,
     and the superharmonic hitting-time comparison
     `Matrix.toReal_meanSetHittingTime_le_inducedChain`.

## Main declarations

* `ProbabilityTheory.l2Var_le_l2Inner_sub`, `Matrix.spectralGap_le_of_dirichletEnergy_le`,
  `Matrix.spectralGap_le_sup'_div_mul_of_dirichletEnergy_le`.
* `ProbabilityTheory.pushforwardDist`, `ProbabilityTheory.IsMarkovLumping`,
  `ProbabilityTheory.pushforwardDist_vecMul_of_isMarkovLumping`,
  `ProbabilityTheory.IsMarkovLumping.pow`,
  `ProbabilityTheory.IsMarkovLumping.isStationaryMeasure`,
  `ProbabilityTheory.tvDistVec_pushforwardDist_le`,
  `ProbabilityTheory.IsMarkovLumping.maxTvDist_le`,
  `ProbabilityTheory.IsMarkovLumping.mixingTime_le`,
  `ProbabilityTheory.isMarkovLumping_of_equiv`, `ProbabilityTheory.isStochasticMatrix_of_equiv`,
  `ProbabilityTheory.isReversibleMeasure_of_equiv`, `Matrix.isPrimitive_of_equiv`,
  `Matrix.maxTvDist_eq_of_equiv`, `Matrix.mixingTime_eq_of_equiv`.
* `Matrix.meanSetHittingTime`, `Matrix.meanSetHittingTime_eq_kernel`,
  `Matrix.meanSetHittingTime_eq_zero_of_mem`, `Matrix.meanSetHittingTime_eq_one_add_sum`,
  `Matrix.meanSetHittingTime_le_of_superharmonic`,
  `Matrix.toReal_meanSetHittingTime_le_of_superharmonic`,
  `Matrix.meanSetHittingTime_le_of_maxTvDist`.
* `Matrix.inducedChain`, `Matrix.inducedChain_eq_of_subsingleton_compl`,
  `Matrix.isUnit_one_sub_compl`, `Matrix.inv_one_sub_compl_nonneg`, `Matrix.exitTime_compl_le`,
  `Matrix.isStochasticMatrix_inducedChain`, `Matrix.le_inducedChain`,
  `Matrix.half_le_diag_inducedChain`, `Matrix.isReversibleMeasure_inducedChain`,
  `Matrix.isPrimitive_inducedChain`, `Matrix.toReal_meanSetHittingTime_le_inducedChain`.

## References

* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Two-measure Dirichlet comparison -/

namespace ProbabilityTheory

section TwoMeasureVar

variable {S : Type*} [Fintype S]

/-- For any probability distribution $\pi$, the stationary variance $\mathrm{Var}_\pi(f)$ is
bounded above by the centered $\ell^2(\pi)$ norm $\langle f - c, f - c \rangle_\pi$ for every
constant $c \in \mathbb{R}$. -/
theorem l2Var_le_l2Inner_sub {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) (c : ℝ) :
    l2Var π f ≤ l2Inner π (fun x ↦ f x - c) (fun x ↦ f x - c) := by
  rw [← l2Var_sub_const hπ f c, l2Var_def]
  linarith [sq_nonneg (l2Inner π (fun x ↦ f x - c) (fun _ ↦ 1))]

end TwoMeasureVar

end ProbabilityTheory

namespace Matrix

section TwoMeasureDirichlet

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Two-measure Dirichlet comparison for reversible spectral gaps.** If $P, Q$ are
row-stochastic matrices on a nontrivial finite state space $S$ that are reversible with respect to
strictly positive probability distributions $\pi_P, \pi_Q$ satisfying
$\pi_P(x) \le C\,\pi_Q(x)$ for all $x$ and
$\mathcal{E}_{Q, \pi_Q}(f) \le \alpha\,\mathcal{E}_{P, \pi_P}(f)$ for all $f$ with
$C, \alpha \ge 0$, then $\gamma(Q) \le C\,\alpha\,\gamma(P)$. -/
theorem spectralGap_le_of_dirichletEnergy_le [Nontrivial S]
    {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hP : IsStochasticMatrix P) (hPrev : IsReversibleMeasure P πP)
    (hπP_prob : IsProbDist πP) (hπP : ∀ x, 0 < πP x)
    (hQ : IsStochasticMatrix Q) (hQrev : IsReversibleMeasure Q πQ)
    (hπQ_prob : IsProbDist πQ) (hπQ : ∀ x, 0 < πQ x)
    (hπ_le : ∀ x, πP x ≤ C * πQ x)
    (hdir : ∀ f : S → ℝ, Q.dirichletEnergy πQ f ≤ α * P.dirichletEnergy πP f) :
    Q.spectralGap ≤ C * α * P.spectralGap := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    have hle := hπ_le x₀
    rw [zero_mul] at hle
    exact False.elim ((hπP x₀).not_ge hle)
  · rcases hα.eq_or_lt with rfl | hα_pos
    · obtain ⟨f, _, hdirQ⟩ :=
        exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hQ hQrev hπQ_prob hπQ
      have hf := hdir f
      rw [zero_mul, hdirQ] at hf
      simpa using hf
    · have hCA_pos : 0 < C * α := mul_pos hC_pos hα_pos
      have hdiv : ∀ f : S → ℝ,
          (Q.spectralGap / (C * α)) * l2Var πP f ≤ P.dirichletEnergy πP f := by
        intro f
        set c : ℝ := l2Inner πQ f (fun _ ↦ 1)
        have hvar_le : l2Var πP f ≤ C * l2Var πQ f := by
          calc l2Var πP f
              ≤ l2Inner πP (fun x ↦ f x - c) (fun x ↦ f x - c) :=
                l2Var_le_l2Inner_sub hπP_prob f c
            _ = ∑ x : S, πP x * ((f x - c) * (f x - c)) := l2Inner_def _ _ _
            _ ≤ ∑ x : S, (C * πQ x) * ((f x - c) * (f x - c)) :=
                Finset.sum_le_sum fun x _ ↦
                  mul_le_mul_of_nonneg_right (hπ_le x) (mul_self_nonneg _)
            _ = C * ∑ x : S, πQ x * ((f x - c) * (f x - c)) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ ↦ by ring
            _ = C * l2Inner πQ (fun x ↦ f x - c) (fun x ↦ f x - c) := by
                rw [l2Inner_def]
            _ = C * l2Var πQ f := by
                rw [← l2Var_eq_l2Inner_sub_mean hπQ_prob f]
        have hQ_gap : Q.spectralGap * l2Var πQ f ≤ Q.dirichletEnergy πQ f :=
          spectralGap_mul_l2Var_le_dirichletEnergy hQ hQrev hπQ_prob hπQ f
        have hnum : Q.spectralGap * l2Var πP f ≤ (C * α) * P.dirichletEnergy πP f := by
          calc Q.spectralGap * l2Var πP f
              ≤ Q.spectralGap * (C * l2Var πQ f) :=
                mul_le_mul_of_nonneg_left hvar_le (spectralGap_nonneg hQ)
            _ = C * (Q.spectralGap * l2Var πQ f) := by ring
            _ ≤ C * Q.dirichletEnergy πQ f :=
                mul_le_mul_of_nonneg_left hQ_gap hC_pos.le
            _ ≤ C * (α * P.dirichletEnergy πP f) :=
                mul_le_mul_of_nonneg_left (hdir f) hC_pos.le
            _ = (C * α) * P.dirichletEnergy πP f := by ring
        rw [div_mul_eq_mul_div, div_le_iff₀ hCA_pos]
        exact hnum.trans_eq (mul_comm _ _)
      exact ((div_le_iff₀ hCA_pos).mp
        ((le_spectralGap_iff_forall_mul_l2Var_le hP hPrev hπP_prob hπP).mpr hdiv)).trans_eq
        (mul_comm _ _)

/-- **Two-measure Dirichlet comparison with explicit density ratio supremum.** -/
theorem spectralGap_le_sup'_div_mul_of_dirichletEnergy_le [Nontrivial S]
    {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hP : IsStochasticMatrix P) (hPrev : IsReversibleMeasure P πP)
    (hπP_prob : IsProbDist πP) (hπP : ∀ x, 0 < πP x)
    (hQ : IsStochasticMatrix Q) (hQrev : IsReversibleMeasure Q πQ)
    (hπQ_prob : IsProbDist πQ) (hπQ : ∀ x, 0 < πQ x)
    (hdir : ∀ f : S → ℝ, Q.dirichletEnergy πQ f ≤ α * P.dirichletEnergy πP f) :
    Q.spectralGap ≤
      (Finset.univ.sup' Finset.univ_nonempty fun x : S ↦ πP x / πQ x) * α * P.spectralGap := by
  set C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x : S ↦ πP x / πQ x
  have hC : 0 ≤ C := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    exact (div_nonneg (hπP x₀).le (hπQ x₀).le).trans
      (Finset.le_sup' (fun x : S ↦ πP x / πQ x) (Finset.mem_univ x₀))
  have hπ_le : ∀ x : S, πP x ≤ C * πQ x := fun x ↦
    (div_le_iff₀ (hπQ x)).mp (Finset.le_sup' (fun y : S ↦ πP y / πQ y) (Finset.mem_univ x))
  exact spectralGap_le_of_dirichletEnergy_le hC hα hP hPrev hπP_prob hπP hQ hQrev hπQ_prob hπQ
    hπ_le hdir

end TwoMeasureDirichlet

end Matrix

/-! ### 2. Strong Markov lumping and equivalence conjugacy -/

namespace ProbabilityTheory

section MarkovLumping

/-- Pushforward of a weight function $\mu : S \to \mathbb{R}$ along a map $q : S \to T$:
$(q_* \mu)(b) = \sum_{x \in S} \mathbf{1}_{q(x) = b}\,\mu(x)$. -/
def pushforwardDist {S T : Type*} [Fintype S] [DecidableEq T]
    (q : S → T) (μ : S → ℝ) (b : T) : ℝ :=
  ∑ x : S, if q x = b then μ x else 0

/-- Definitional equality for `ProbabilityTheory.pushforwardDist`. -/
lemma pushforwardDist_def {S T : Type*} [Fintype S] [DecidableEq T]
    (q : S → T) (μ : S → ℝ) (b : T) :
    pushforwardDist q μ b = ∑ x : S, if q x = b then μ x else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.pushforwardDist`. -/
@[simp, grind =]
lemma pushforwardDist_apply {S T : Type*} [Fintype S] [DecidableEq T]
    (q : S → T) (μ : S → ℝ) (b : T) :
    pushforwardDist q μ b = ∑ x : S, if q x = b then μ x else 0 := rfl

/-- Pushing forward a finite probability distribution yields a finite probability distribution. -/
theorem isProbDist_pushforwardDist {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (q : S → T) {μ : S → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (pushforwardDist q μ) := by
  refine ⟨fun b ↦ Finset.sum_nonneg fun x _ ↦ ?_, ?_⟩
  · split_ifs
    · exact hμ.nonneg x
    · exact le_rfl
  · simp only [pushforwardDist_apply]
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite_eq] using hμ.sum_eq_one

/-- Strong Markov lumping (Dynkin's condition): a map $q : S \to T$ lumps $P \in M_S(\mathbb{R})$
into $Q \in M_T(\mathbb{R})$ when $\sum_{y : q(y) = b} P(x, y) = Q(q(x), b)$ for all
$x \in S$ and $b \in T$. -/
def IsMarkovLumping {S T : Type*} [Fintype S] [DecidableEq T]
    (P : Matrix S S ℝ) (Q : Matrix T T ℝ) (q : S → T) : Prop :=
  ∀ (x : S) (b : T), (∑ y : S, if q y = b then P x y else 0) = Q (q x) b

/-- Definitional equality for `ProbabilityTheory.IsMarkovLumping`. -/
lemma isMarkovLumping_def {S T : Type*} [Fintype S] [DecidableEq T]
    (P : Matrix S S ℝ) (Q : Matrix T T ℝ) (q : S → T) :
    IsMarkovLumping P Q q =
      ∀ (x : S) (b : T), (∑ y : S, if q y = b then P x y else 0) = Q (q x) b := rfl

/-- Unfolding equivalence for `ProbabilityTheory.IsMarkovLumping`. -/
@[simp, grind =]
lemma isMarkovLumping_iff {S T : Type*} [Fintype S] [DecidableEq T]
    (P : Matrix S S ℝ) (Q : Matrix T T ℝ) (q : S → T) :
    IsMarkovLumping P Q q ↔
      ∀ (x : S) (b : T), (∑ y : S, if q y = b then P x y else 0) = Q (q x) b := Iff.rfl

/-- Row-vector evolution commutes with pushforward under a strong Markov lumping:
$q_*(\mu P) = (q_* \mu) Q$. -/
theorem pushforwardDist_vecMul_of_isMarkovLumping {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] {P : Matrix S S ℝ} {Q : Matrix T T ℝ} {q : S → T}
    (h : IsMarkovLumping P Q q) (μ : S → ℝ) :
    pushforwardDist q (μ ᵥ* P) = (pushforwardDist q μ) ᵥ* Q := by
  ext b
  simp only [pushforwardDist_apply, Matrix.vecMul, dotProduct]
  calc ∑ y : S, (if q y = b then ∑ x : S, μ x * P x y else 0)
      = ∑ y : S, ∑ x : S, (if q y = b then μ x * P x y else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    _ = ∑ x : S, μ x * ∑ y : S, (if q y = b then P x y else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    _ = ∑ x : S, μ x * Q (q x) b :=
        Finset.sum_congr rfl fun x _ ↦ by rw [h x b]
    _ = ∑ x : S, ∑ a : T, (if q x = a then μ x * Q a b else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by simp
    _ = ∑ a : T, (∑ x : S, if q x = a then μ x else 0) * Q a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- Strong Markov lumping is preserved by all natural-number matrix powers $P^t$ and $Q^t$. -/
theorem IsMarkovLumping.pow {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {P : Matrix S S ℝ} {Q : Matrix T T ℝ} {q : S → T}
    (h : IsMarkovLumping P Q q) (t : ℕ) :
    IsMarkovLumping (P ^ t) (Q ^ t) q := by
  induction t with
  | zero =>
    intro x b
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp [eq_comm]
    · intro y _ hy
      simp [hy.symm]
    · intro hmem
      exact absurd (Finset.mem_univ x) hmem
  | succ t ih =>
    intro x b
    have hrow : pushforwardDist q (((P ^ t) x) ᵥ* P) = (pushforwardDist q ((P ^ t) x)) ᵥ* Q :=
      pushforwardDist_vecMul_of_isMarkovLumping h ((P ^ t) x)
    have hid : pushforwardDist q ((P ^ t) x) = (Q ^ t) (q x) :=
      funext fun a ↦ ih x a
    have hstep : ((P ^ (t + 1)) x) = ((P ^ t) x) ᵥ* P := by
      ext y
      simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hstepQ : ((Q ^ (t + 1)) (q x)) = ((Q ^ t) (q x)) ᵥ* Q := by
      ext a
      simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hb := congrFun (hstep ▸ hstepQ ▸ hid ▸ hrow) b
    simpa [pushforwardDist_apply] using hb

/-- Strong Markov lumping pushes forward stationary measures:
if $\pi P = \pi$, then $(q_* \pi) Q = q_* \pi$. -/
theorem IsMarkovLumping.isStationaryMeasure {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] {P : Matrix S S ℝ} {Q : Matrix T T ℝ} {q : S → T}
    (h : IsMarkovLumping P Q q) {π : S → ℝ} (hπ : IsStationaryMeasure P π) :
    IsStationaryMeasure Q (pushforwardDist q π) := by
  rw [isStationaryMeasure_iff, ← pushforwardDist_vecMul_of_isMarkovLumping h π,
    (isStationaryMeasure_iff P π).mp hπ]

/-- Pushforward contraction for finite-state total-variation distance:
$d_{\mathrm{TV}}(q_* \mu, q_* \nu) \le d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem tvDistVec_pushforwardDist_le {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (q : S → T) (μ ν : S → ℝ) :
    tvDistVec (pushforwardDist q μ) (pushforwardDist q ν) ≤ tvDistVec μ ν := by
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : T, |pushforwardDist q μ b - pushforwardDist q ν b|
      = ∑ b : T, |∑ x : S, if q x = b then μ x - ν x else 0| := by
        refine Finset.sum_congr rfl fun b _ ↦ congrArg abs ?_
        simp only [pushforwardDist_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ ≤ ∑ b : T, ∑ x : S, |if q x = b then μ x - ν x else 0| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : S, ∑ b : T, (if q x = b then |μ x - ν x| else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          split_ifs <;> simp
    _ = ∑ x : S, |μ x - ν x| := Finset.sum_congr rfl fun x _ ↦ by simp

/-- Surjective strong Markov lumping cannot increase worst-case total-variation distance:
$d_Q(t) \le d_P(t)$. -/
theorem IsMarkovLumping.maxTvDist_le {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {P : Matrix S S ℝ} {Q : Matrix T T ℝ} {q : S → T}
    (h : IsMarkovLumping P Q q) (hq : Function.Surjective q) (π : S → ℝ) (t : ℕ) :
    Q.maxTvDist (pushforwardDist q π) t ≤ P.maxTvDist π t := by
  classical
  refine Real.sSup_le (fun r ⟨νT, hνT, hr⟩ ↦ ?_) (Matrix.maxTvDist_nonneg P π t)
  choose s hs using hq
  let νS : S → ℝ := fun x ↦ if x = s (q x) then νT (q x) else 0
  have hpush : pushforwardDist q νS = νT := by
    ext b
    rw [pushforwardDist_apply, Finset.sum_eq_single (s b)]
    · simp [νS, hs b]
    · intro x _ hx
      by_cases hqxb : q x = b
      · simp [νS, hqxb, hx]
      · simp [hqxb]
    · intro hmem
      exact absurd (Finset.mem_univ (s b)) hmem
  have hνS : IsProbDist νS := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only [νS]
      split_ifs
      · exact hνT.nonneg (q x)
      · exact le_rfl
    · have hsum : ∑ b : T, pushforwardDist q νS b = ∑ x : S, νS x := by
        simp only [pushforwardDist_apply]
        rw [Finset.sum_comm]
        simp
      rw [← hsum, hpush, hνT.sum_eq_one]
  rw [hr, ← hpush, ← pushforwardDist_vecMul_of_isMarkovLumping (h.pow t) νS]
  exact (tvDistVec_pushforwardDist_le q (νS ᵥ* P ^ t) π).trans
    (Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π t hνS)

/-- Surjective strong Markov lumping cannot increase $\varepsilon$-mixing time when the upstairs
chain reaches distance $\le \varepsilon$ in finite time. -/
theorem IsMarkovLumping.mixingTime_le {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {P : Matrix S S ℝ} {Q : Matrix T T ℝ} {q : S → T}
    (h : IsMarkovLumping P Q q) (hq : Function.Surjective q) (π : S → ℝ) {ε : ℝ}
    (hex : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    Q.mixingTime (pushforwardDist q π) ε ≤ P.mixingTime π ε :=
  csInf_le_csInf (OrderBot.bddBelow _) hex fun t ht ↦ (h.maxTvDist_le hq π t).trans ht

end MarkovLumping

section EquivConjugacy

/-- Pushforward of a weight vector along an equivalence $e : S \simeq T$ equals precomposition
with $e^{-1}$. -/
lemma pushforwardDist_equiv_apply {S T : Type*} [Fintype S] [DecidableEq T]
    (e : S ≃ T) (π : S → ℝ) (b : T) :
    pushforwardDist e π b = π (e.symm b) := by
  rw [pushforwardDist_apply, Finset.sum_eq_single (e.symm b)]
  · simp
  · intro x _ hx
    have hne : e x ≠ b := fun h ↦ hx (e.eq_symm_apply.mpr h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (e.symm b)) hmem

/-- Pushforward of a weight vector along an equivalence $e : S \simeq T$ equals `π ∘ e.symm`. -/
lemma pushforwardDist_equiv {S T : Type*} [Fintype S] [DecidableEq T]
    (e : S ≃ T) (π : S → ℝ) :
    pushforwardDist e π = π ∘ e.symm :=
  funext fun b ↦ pushforwardDist_equiv_apply e π b

/-- Any equivalence conjugacy $Q(e(x), e(y)) = P(x, y)$ defines a strong Markov lumping along $e$.
-/
theorem isMarkovLumping_of_equiv {S T : Type*} [Fintype S] [DecidableEq T]
    (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) :
    IsMarkovLumping P Q e := by
  intro x b
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [← hPQ x (e.symm b)]
  · intro y _ hy
    have hne : e y ≠ b := fun h ↦ hy (e.eq_symm_apply.mpr h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (e.symm b)) hmem

/-- Row-stochasticity is preserved under state-space equivalence conjugacy. -/
theorem isStochasticMatrix_of_equiv {S T : Type*} [Fintype S] [Fintype T]
    (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) (hP : IsStochasticMatrix P) :
    IsStochasticMatrix Q := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have h := hP.nonneg (e.symm u) (e.symm v)
    simpa [← hPQ (e.symm u) (e.symm v)] using h
  · rw [← e.sum_comp (Q u)]
    have hrow := hP.row_sum (e.symm u)
    simpa [← hPQ (e.symm u)] using hrow

/-- Detailed balance is preserved under state-space equivalence conjugacy. -/
theorem isReversibleMeasure_of_equiv {S T : Type*}
    (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) :
    IsReversibleMeasure Q (π ∘ e.symm) := by
  intro u v
  have h := hrev (e.symm u) (e.symm v)
  simpa [Function.comp_apply, ← hPQ (e.symm u) (e.symm v), ← hPQ (e.symm v) (e.symm u)] using h

/-- Detailed balance with respect to `pushforwardDist e π` under equivalence conjugacy. -/
theorem isReversibleMeasure_pushforwardDist_of_equiv {S T : Type*} [Fintype S] [DecidableEq T]
    (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) :
    IsReversibleMeasure Q (pushforwardDist e π) := by
  rw [pushforwardDist_equiv]
  exact isReversibleMeasure_of_equiv e hPQ hrev

end EquivConjugacy

end ProbabilityTheory

namespace Matrix

section EquivConjugacy

open ProbabilityTheory

private lemma pow_apply_of_equiv {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) (k : ℕ) (x y : S) :
    (Q ^ k) (e x) (e y) = (P ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    simp [Matrix.one_apply, e.apply_eq_iff_eq]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [ih x z, hPQ z y]

/-- Primitivity is preserved under state-space equivalence conjugacy. -/
theorem isPrimitive_of_equiv {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) (hP : P.IsPrimitive) :
    Q.IsPrimitive := by
  obtain ⟨hnn, k, hk0, hk⟩ := hP
  refine ⟨fun u v ↦ ?_, k, hk0, fun u v ↦ ?_⟩
  · simpa [← hPQ (e.symm u) (e.symm v)] using hnn (e.symm u) (e.symm v)
  · simpa [← pow_apply_of_equiv e hPQ k (e.symm u) (e.symm v)] using hk (e.symm u) (e.symm v)

private lemma symm_equiv_conj {S T : Type*} (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) (u v : T) :
    P (e.symm u) (e.symm v) = Q u v := by
  simpa using (hPQ (e.symm u) (e.symm v)).symm

/-- Worst-case total-variation distance is invariant under state-space equivalence conjugacy. -/
theorem maxTvDist_eq_of_equiv {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) (π : S → ℝ) (t : ℕ) :
    Q.maxTvDist (π ∘ e.symm) t = P.maxTvDist π t := by
  have hl1 : IsMarkovLumping P Q e := isMarkovLumping_of_equiv e hPQ
  have hl2 : IsMarkovLumping Q P e.symm := isMarkovLumping_of_equiv e.symm (symm_equiv_conj e hPQ)
  have hpi : pushforwardDist e.symm (pushforwardDist e π) = π := by
    ext x
    rw [pushforwardDist_equiv_apply, pushforwardDist_equiv_apply, e.symm_symm, e.symm_apply_apply]
  rw [← pushforwardDist_equiv e π]
  refine le_antisymm (hl1.maxTvDist_le e.surjective π t) ?_
  calc P.maxTvDist π t
      = P.maxTvDist (pushforwardDist e.symm (pushforwardDist e π)) t := by rw [hpi]
    _ ≤ Q.maxTvDist (pushforwardDist e π) t := hl2.maxTvDist_le e.symm.surjective _ t

/-- Mixing time is invariant under state-space equivalence conjugacy. -/
theorem mixingTime_eq_of_equiv {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (e : S ≃ T) {P : Matrix S S ℝ} {Q : Matrix T T ℝ}
    (hPQ : ∀ x y : S, Q (e x) (e y) = P x y) (π : S → ℝ) (ε : ℝ) :
    Q.mixingTime (π ∘ e.symm) ε = P.mixingTime π ε := by
  simp only [mixingTime_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, maxTvDist_eq_of_equiv e hPQ π t]

end EquivConjugacy

end Matrix

/-! ### 3. Matrix hitting times, mixing-time hitting bound, and induced Markov chains -/

namespace Matrix

section MatrixMeanSetHittingTime

/-- Mean entrance time (allowing time zero) of a finite-state row-stochastic matrix $P$ into a
target set $A \subseteq S$ started from $x \in S$, valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def meanSetHittingTime {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (A : Set S) (x : S) : ℝ≥0∞ := by
  classical
  let _ : MeasurableSpace S := ⊤
  exact (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).meanSetHittingTime A x

/-- Bridge equating `Matrix.meanSetHittingTime` with `Kernel.meanSetHittingTime` on any discrete
measurable space. -/
theorem meanSetHittingTime_eq_kernel {S : Type*} [Fintype S] [DecidableEq S]
    [mS : MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (A : Set S) (x : S) :
    P.meanSetHittingTime hP A x =
      (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).meanSetHittingTime A x := by
  have hm : mS = ⊤ := MeasurableSpace.ext fun _ ↦ iff_of_true MeasurableSet.of_discrete trivial
  subst hm
  obtain rfl : Classical.decEq S = ‹DecidableEq S› := Subsingleton.elim _ _
  rfl

/-- Starting inside $A$, the matrix mean entrance time into $A$ is $0$. -/
theorem meanSetHittingTime_eq_zero_of_mem {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {A : Set S} {x : S} (hx : x ∈ A) :
    P.meanSetHittingTime hP A x = 0 := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  rw [meanSetHittingTime_eq_kernel]
  exact Kernel.meanSetHittingTime_eq_zero_of_mem _ MeasurableSet.of_discrete hx

/-- First-step Poisson equation for `Matrix.meanSetHittingTime` outside $A$:
$\mathbb{E}_x[H_A] = 1 + \sum_y P(x, y)\,\mathbb{E}_y[H_A]$. -/
theorem meanSetHittingTime_eq_one_add_sum {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {A : Set S} {x : S} (hx : x ∉ A) :
    P.meanSetHittingTime hP A x =
      1 + ∑ y : S, ENNReal.ofReal (P x y) * P.meanSetHittingTime hP A y := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  rw [meanSetHittingTime_eq_kernel,
    Kernel.meanSetHittingTime_eq_one_add_lintegral κ hAm hx, lintegral_fintype]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hκy : (κ x) {y} = ENNReal.ofReal (P x y) := by
    rw [rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
      IsStochasticMatrix.coe_toRowStochastic_apply]
  rw [hκy, meanSetHittingTime_eq_kernel, mul_comm]

/-- Minimal nonnegative $\mathbb{R}_{\ge 0}^\infty$-valued superharmonic bound for
`Matrix.meanSetHittingTime`. -/
theorem meanSetHittingTime_le_of_superharmonic {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {A : Set S} {g : S → ℝ≥0∞}
    (hstep : ∀ x ∉ A, 1 + ∑ y : S, ENNReal.ofReal (P x y) * g y ≤ g x) (x : S) :
    P.meanSetHittingTime hP A x ≤ g x := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  rw [meanSetHittingTime_eq_kernel]
  refine Kernel.meanSetHittingTime_le_of_superharmonic κ MeasurableSet.of_discrete
    (measurable_of_finite g) (fun z hz ↦ ?_) x
  rw [lintegral_fintype]
  have hsum : ∑ y : S, g y * (κ z) {y} = ∑ y : S, ENNReal.ofReal (P z y) * g y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hκy : (κ z) {y} = ENNReal.ofReal (P z y) := by
      rw [rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
        IsStochasticMatrix.coe_toRowStochastic_apply]
    rw [hκy, mul_comm]
  rw [hsum]
  exact hstep z hz

/-- Real superharmonic comparison for `Matrix.meanSetHittingTime`: if $g : S \to \mathbb{R}_{\ge 0}$
satisfies $1 + \sum_y P(x, y)\,g(y) \le g(x)$ outside $A$, then $\mathbb{E}_x[H_A] < \infty$ and
$\mathbb{E}_x[H_A] \le g(x)$. -/
theorem toReal_meanSetHittingTime_le_of_superharmonic {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {A : Set S} {g : S → ℝ}
    (hg : ∀ x : S, 0 ≤ g x)
    (hstep : ∀ x ∉ A, 1 + ∑ y : S, P x y * g y ≤ g x) (x : S) :
    P.meanSetHittingTime hP A x ≠ ⊤ ∧ (P.meanSetHittingTime hP A x).toReal ≤ g x := by
  let G : S → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
  have hG : ∀ z ∉ A, 1 + ∑ y : S, ENNReal.ofReal (P z y) * G y ≤ G z := by
    intro z hz
    have hprod (y : S) : ENNReal.ofReal (P z y) * G y = ENNReal.ofReal (P z y * g y) :=
      (ENNReal.ofReal_mul (hP.nonneg z y)).symm
    simp_rw [hprod]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (hP.nonneg z y) (hg y)),
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one
        (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg z y) (hg y))]
    exact ENNReal.ofReal_le_ofReal (hstep z hz)
  have hle : P.meanSetHittingTime hP A x ≤ ENNReal.ofReal (g x) :=
    meanSetHittingTime_le_of_superharmonic hP hG x
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle,
    ENNReal.toReal_le_of_le_ofReal (hg x) hle⟩

/-- **Mixing-time upper bound on mean hitting times.** If $P$ is row-stochastic with stationary
distribution $\pi$, $\sum_{x \in A} \pi(x) \ge \alpha > 0$, and $d_P(t) \le \alpha / 2$, then from
every starting state $x \in S$, $\mathbb{E}_x[H_A] < \infty$ and
$\mathbb{E}_x[H_A] \le 2\,\max(t, 1) / \alpha$. -/
theorem meanSetHittingTime_le_of_maxTvDist {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {A : Set S} {α : ℝ} (hα : 0 < α) (hA : α ≤ ∑ x : S, A.indicator π x)
    {t : ℕ} (ht : P.maxTvDist π t ≤ α / 2) (x : S) :
    P.meanSetHittingTime hP A x ≠ ⊤ ∧
      (P.meanSetHittingTime hP A x).toReal ≤ 2 * ((max t 1 : ℕ) : ℝ) / α := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ : Kernel S S := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  set m : ℕ := max t 1
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right t 1)
  have hmax_m : P.maxTvDist π m ≤ α / 2 :=
    (maxTvDist_antitone hP hstat (le_max_left t 1)).trans ht
  have hα_le_one : α ≤ 1 := by
    calc α ≤ ∑ y : S, A.indicator π y := hA
      _ ≤ ∑ y : S, π y := Finset.sum_le_sum fun y _ ↦ by
          by_cases hy : y ∈ A <;> simp [hy, hπ.nonneg y]
      _ = 1 := hπ.sum_eq_one
  set q : ℝ := 1 - α / 2
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; linarith
  have hq_lt : q < 1 := by dsimp only [q]; linarith
  have hstep_bound : ∀ z : S, ((κ ^ m) z) Aᶜ ≤ ENNReal.ofReal q := by
    intro z
    classical
    let Afin : Finset S := Finset.univ.filter (· ∈ A)
    let ν : S → ℝ := Pi.single z 1
    have hν : IsProbDist ν := isProbDist_pi_single z
    have hν_row : ∀ y : S, (ν ᵥ* P ^ m) y = (P ^ m) z y := fun y ↦ by
      simp [ν, Matrix.vecMul, dotProduct, Pi.single_apply]
    have hsum_eq : ∑ y : S, (ν ᵥ* P ^ m) y = ∑ y : S, π y := by
      rw [((hP.pow m).vecMul_isProbDist hν).sum_eq_one, hπ.sum_eq_one]
    have habs : |∑ y ∈ Afin, ((ν ᵥ* P ^ m) y - π y)| ≤ α / 2 :=
      (abs_sum_sub_le_tvDistVec hsum_eq Afin).trans
        ((tvDistVec_vecMul_pow_le_maxTvDist P π m hν).trans hmax_m)
    have hpi_fin : ∑ y ∈ Afin, π y = ∑ y : S, A.indicator π y := by
      dsimp only [Afin]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ A <;> simp [hy]
    have hPm_fin : ∑ y ∈ Afin, (ν ᵥ* P ^ m) y = ∑ y : S, A.indicator ((P ^ m) z) y := by
      dsimp only [Afin]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ A <;> simp [hy, hν_row y]
    rw [Finset.sum_sub_distrib, hPm_fin, hpi_fin] at habs
    have hhit_ge : α / 2 ≤ ∑ y : S, A.indicator ((P ^ m) z) y := by
      linarith [neg_le_abs ((∑ y : S, A.indicator ((P ^ m) z) y) - ∑ y : S, A.indicator π y)]
    have hκA_eq : ((κ ^ m) z) A = ENNReal.ofReal (∑ y : S, A.indicator ((P ^ m) z) y) := by
      rw [← lintegral_indicator_one hAm, lintegral_fintype]
      have hterm (y : S) : A.indicator (1 : S → ℝ≥0∞) y * ((κ ^ m) z) {y} =
          ENNReal.ofReal (A.indicator ((P ^ m) z) y) := by
        have hκy : ((κ ^ m) z) {y} = ENNReal.ofReal ((P ^ m) z y) := by
          rw [← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
            SubmonoidClass.coe_pow, ← ENNReal.ofReal_coe_nnreal,
            IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]
        rw [hκy]
        by_cases hy : y ∈ A <;> simp [hy]
      simp_rw [hterm]
      exact (ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by
        by_cases hy : y ∈ A <;> simp [hy, (hP.pow m).nonneg z y]).symm
    have hκA_ge : ENNReal.ofReal (α / 2) ≤ ((κ ^ m) z) A :=
      hκA_eq ▸ ENNReal.ofReal_le_ofReal hhit_ge
    have hcompl : ((κ ^ m) z) A + ((κ ^ m) z) Aᶜ =
        ENNReal.ofReal (α / 2) + ENNReal.ofReal q := by
      rw [measure_add_measure_compl hAm, measure_univ,
        ← ENNReal.ofReal_add (by positivity) hq_nonneg,
        show α / 2 + q = 1 by dsimp only [q]; ring, ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      ((add_le_add hκA_ge le_rfl).trans_eq hcompl)
  let H : ℕ → Set (ℕ → S) := fun k ↦ {ω | ∀ i ≤ k * m, ω i ∉ A}
  have hH_eq (k : ℕ) :
      H k = (fun ω (i : Fin (k * m + 1)) ↦ ω i.val) ⁻¹' Set.univ.pi (fun _ ↦ Aᶜ) := by
    ext ω
    simp only [H, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_compl_iff]
    exact ⟨fun h i ↦ h i.val (Nat.lt_succ_iff.mp i.isLt),
      fun h i hi ↦ h ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩
  have hH_bound : ∀ (k : ℕ) (z : S),
      markovChainLaw (Measure.dirac z) κ (H k) ≤ ENNReal.ofReal (q ^ k) := by
    intro k
    induction k with
    | zero =>
      intro z
      simp only [pow_zero, ENNReal.ofReal_one]
      exact prob_le_one
    | succ k ih =>
      intro z
      let B : Set (ℕ → S) := (fun ω' : ℕ → S ↦ ω' m) ⁻¹' Aᶜ
      have hBm : MeasurableSet B := hAm.compl.preimage (measurable_pi_apply m)
      have hsub : H (k + 1) ⊆ H k ∩ (shift S)^[k * m] ⁻¹' B := by
        intro ω hω
        refine ⟨fun i hi ↦ hω i (hi.trans (by nlinarith)), ?_⟩
        simp only [B, Set.mem_preimage, Set.mem_compl_iff, shift_iterate_apply]
        exact hω (m + k * m) (Nat.le_of_eq (by ring))
      let P_z := markovChainLaw (Measure.dirac z) κ
      let μ := (P_z.restrict (H k)).map fun ω ↦ ω (k * m)
      have hshift_eq : (P_z.restrict (H k)).map (shift S)^[k * m] = markovChainLaw μ κ := by
        dsimp only [P_z, μ]
        rw [hH_eq k]
        exact Measure.markovChainLaw_restrict_map_shift_iterate
          (Measure.dirac z) κ (k * m) (MeasurableSet.univ_pi fun _ ↦ hAm.compl)
      have hμ_univ : μ Set.univ ≤ ENNReal.ofReal (q ^ k) := by
        rw [Measure.map_apply (measurable_pi_apply (k * m)) MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply_univ]
        exact ih z
      calc P_z (H (k + 1))
          ≤ P_z (H k ∩ (shift S)^[k * m] ⁻¹' B) := measure_mono hsub
        _ = (P_z.restrict (H k)) ((shift S)^[k * m] ⁻¹' B) := by
            rw [Measure.restrict_apply (hBm.preimage (measurable_shift_iterate (k * m))),
              Set.inter_comm]
        _ = ((P_z.restrict (H k)).map (shift S)^[k * m]) B :=
            (Measure.map_apply (measurable_shift_iterate (k * m)) hBm).symm
        _ = (markovChainLaw μ κ) B := by rw [hshift_eq]
        _ = ∫⁻ w, κ.markovChainKernel w B ∂μ := by
            rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hBm (Kernel.aemeasurable _)]
        _ ≤ ∫⁻ _, ENNReal.ofReal q ∂μ := lintegral_mono fun w ↦ by
            rw [Kernel.markovChainKernel_apply]
            change (markovChainLaw (Measure.dirac w) κ) ((fun ω' : ℕ → S ↦ ω' m) ⁻¹' Aᶜ) ≤ _
            rw [← Measure.map_apply (measurable_pi_apply m) hAm.compl,
              Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
            exact hstep_bound w
        _ = ENNReal.ofReal q * μ Set.univ := MeasureTheory.lintegral_const (ENNReal.ofReal q)
        _ ≤ ENNReal.ofReal q * ENNReal.ofReal (q ^ k) := mul_le_mul_of_nonneg_left hμ_univ bot_le
        _ = ENNReal.ofReal (q ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul hq_nonneg, pow_succ']
  let τ : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω A 0
  have hτ : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hAm).measurable'
  let P_x := markovChainLaw (Measure.dirac x) κ
  let e : ℕ × Fin m ≃ ℕ :=
    { toFun := fun p ↦ p.1 * m + p.2.val
      invFun := fun n ↦ (n / m, ⟨n % m, Nat.mod_lt n hm_pos⟩)
      left_inv := fun ⟨k, r, hr⟩ ↦ by
        have hmul : k * m + r = r + m * k := by rw [Nat.mul_comm, Nat.add_comm]
        ext
        · simp [hmul, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hr]
        · simp [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      right_inv := fun n ↦ by simpa [Nat.mul_comm] using Nat.div_add_mod n m }
  have hblock (k : ℕ) (r : Fin m) :
      P_x {ω | ((e (k, r) + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ≤ ENNReal.ofReal (q ^ k) := by
    refine (measure_mono fun ω hω ↦ show ω ∈ H k from fun i hi ↦ ?_).trans (hH_bound k x)
    intro hiA
    have h1 : τ ω ≤ (i : WithTop ℕ) := Function.hittingAfter_le_of_mem (Nat.zero_le i) hiA
    have hr := r.isLt
    have h2 : (i : WithTop ℕ) < ((e (k, r) + 1 : ℕ) : WithTop ℕ) :=
      Nat.cast_lt.mpr (by change i < k * m + r.val + 1; omega)
    exact not_le_of_gt (lt_of_lt_of_le h2 hω) h1
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (q ^ k) = ENNReal.ofReal (2 / α) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq_nonneg k)
      (summable_geometric_of_lt_one hq_nonneg hq_lt),
      tsum_geometric_of_lt_one hq_nonneg hq_lt,
      show (1 - q)⁻¹ = 2 / α by dsimp only [q]; ring]
  have hmean_le : P.meanSetHittingTime hP A x ≤ ENNReal.ofReal (2 * (m : ℝ) / α) := by
    rw [meanSetHittingTime_eq_kernel, Kernel.meanSetHittingTime_def]
    change ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_x ≤ _
    rw [lintegral_toENNReal_eq_tsum_measure_ge_succ P_x hτ,
      ← e.tsum_eq (f := fun n ↦ P_x {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω}), tsum_prod']
    calc ∑' k : ℕ, ∑' r : Fin m, P_x {ω | ((e (k, r) + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
        = ∑' k : ℕ, ∑ r : Fin m, P_x {ω | ((e (k, r) + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
          tsum_congr fun k ↦ tsum_fintype _
      _ ≤ ∑' k : ℕ, ∑ _r : Fin m, ENNReal.ofReal (q ^ k) :=
          tsum_le_tsum fun k ↦ Finset.sum_le_sum fun r _ ↦ hblock k r
      _ = ∑' k : ℕ, (m : ℝ≥0∞) * ENNReal.ofReal (q ^ k) := by simp
      _ = (m : ℝ≥0∞) * ∑' k : ℕ, ENNReal.ofReal (q ^ k) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (2 * (m : ℝ) / α) := by
          rw [hgeom, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
            show (m : ℝ) * (2 / α) = 2 * (m : ℝ) / α by ring]
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmean_le,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hmean_le⟩

end MatrixMeanSetHittingTime

section InducedChain

/-- Censored (induced) transition matrix $P_M = P_{MM} + P_{MN}(I - P_{NN})^{-1}P_{NM}$ on
$M \subseteq S$, where $N = \{z \in S \mid z \notin M\}$. -/
noncomputable def inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (M : Finset S) : Matrix M M ℝ :=
  P.submatrix Subtype.val Subtype.val +
    P.submatrix (Subtype.val : M → S) (Subtype.val : {z : S // z ∉ M} → S) *
      (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ *
      P.submatrix (Subtype.val : {z : S // z ∉ M} → S) (Subtype.val : M → S)

/-- Definitional equality for `Matrix.inducedChain`. -/
lemma inducedChain_def {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (M : Finset S) :
    P.inducedChain M =
      P.submatrix Subtype.val Subtype.val +
        P.submatrix (Subtype.val : M → S) (Subtype.val : {z : S // z ∉ M} → S) *
          (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ *
          P.submatrix (Subtype.val : {z : S // z ∉ M} → S) (Subtype.val : M → S) := rfl

/-- Entrywise evaluation of `Matrix.inducedChain`. -/
@[simp, grind =]
lemma inducedChain_apply {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (M : Finset S) (x y : M) :
    P.inducedChain M x y =
      P x.val y.val +
        ∑ z : {z : S // z ∉ M}, ∑ w : {z : S // z ∉ M},
          P x.val z.val *
            (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ z w *
            P w.val y.val := by
  simp only [inducedChain_def, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- When the complement $S \setminus M$ has at most one element (`Subsingleton`), `inducedChain`
reduces to a scalar-reciprocal formula without matrix inversion. -/
theorem inducedChain_eq_of_subsingleton_compl {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (M : Finset S) [Subsingleton {z : S // z ∉ M}] :
    P.inducedChain M =
      P.submatrix Subtype.val Subtype.val +
        Matrix.of fun x y : M ↦
          ∑ z : {z : S // z ∉ M}, P x.val z.val * (1 - P z.val z.val)⁻¹ * P z.val y.val := by
  have hdiag : (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val) =
      Matrix.diagonal (fun z : {z : S // z ∉ M} ↦ 1 - P z.val z.val) := by
    ext z w
    obtain rfl : z = w := Subsingleton.elim z w
    simp
  have hinv_eq : (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ =
      Matrix.diagonal (fun z : {z : S // z ∉ M} ↦ (1 - P z.val z.val)⁻¹) := by
    rw [hdiag, Matrix.inv_diagonal]
    congr 1
    ext z
    by_cases hz : 1 - P z.val z.val = 0
    · have h0 : (fun w : {z : S // z ∉ M} ↦ 1 - P w.val w.val) = 0 :=
        funext fun w ↦ by rw [Subsingleton.elim w z, hz]; rfl
      simp [h0, hz]
    · let u : ({z : S // z ∉ M} → ℝ)ˣ :=
        ⟨fun w ↦ 1 - P w.val w.val, fun w ↦ (1 - P w.val w.val)⁻¹,
          funext fun w ↦ mul_inv_cancel₀ (by rw [Subsingleton.elim w z]; exact hz),
          funext fun w ↦ inv_mul_cancel₀ (by rw [Subsingleton.elim w z]; exact hz)⟩
      exact congrFun (Ring.inverse_unit u) z
  ext x y
  rw [inducedChain_apply, hinv_eq]
  simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single z (fun w _ hwz ↦ by simp [hwz.symm])
    (fun hz ↦ absurd (Finset.mem_univ z) hz)]
  simp

private lemma sum_univ_eq_sum_mem_add_sum_compl {S : Type*} [Fintype S] [DecidableEq S]
    (M : Finset S) (f : S → ℝ) :
    ∑ x : S, f x = (∑ x : M, f x.val) + ∑ z : {z : S // z ∉ M}, f z.val := by
  convert (Fintype.sum_subtype_add_sum_subtype (· ∈ M) f).symm

private lemma sum_compl_row_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y) (z : {z : S // z ∉ M}) :
    ∑ w : {z : S // z ∉ M}, P z.val w.val ≤ 1 - p₀ := by
  have hrow := hP.row_sum z.val
  rw [sum_univ_eq_sum_mem_add_sum_compl M (P z.val), Finset.sum_coe_sort M (P z.val)] at hrow
  linarith [hp₀ z.val z.property]

/-- Under uniform exit probability $\ge p_0 > 0$ from $N = S \setminus M$, $I - P_{NN}$ is
invertible. -/
theorem isUnit_one_sub_compl {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y) :
    IsUnit ((1 : Matrix {z : S // z ∉ M} {z : S // z ∉ M} ℝ) -
      P.submatrix Subtype.val Subtype.val) := by
  let N := {z : S // z ∉ M}
  let Q : Matrix N N ℝ := P.submatrix Subtype.val Subtype.val
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  rw [← sub_eq_zero]
  set v : N → ℝ := v₁ - v₂
  have hvQ : Q *ᵥ v = v := by
    have hsub : ((1 : Matrix N N ℝ) - Q) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  cases isEmpty_or_nonempty N with
  | inl _ =>
    ext z
    exact isEmptyElim z
  | inr _ =>
    obtain ⟨z₀, _, hz₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun z : N ↦ |v z|) Finset.univ_nonempty
    set Mv : ℝ := |v z₀|
    have hMv_nn : 0 ≤ Mv := abs_nonneg _
    have hle : Mv ≤ (1 - p₀) * Mv := by
      calc Mv = |(Q *ᵥ v) z₀| := by rw [hvQ]
        _ = |∑ w : N, Q z₀ w * v w| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ w : N, |Q z₀ w * v w| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w : N, Q z₀ w * |v w| := Finset.sum_congr rfl fun w _ ↦ by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ Q z₀ w from hP.nonneg z₀.val w.val)]
        _ ≤ ∑ w : N, Q z₀ w * Mv := Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_left (hz₀_max w (Finset.mem_univ w)) (hP.nonneg z₀.val w.val)
        _ = (∑ w : N, Q z₀ w) * Mv := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - p₀) * Mv :=
            mul_le_mul_of_nonneg_right (sum_compl_row_le hP hp₀ z₀) hMv_nn
    have hMv_zero : Mv = 0 := by nlinarith
    ext z
    have hz : |v z| ≤ 0 := hMv_zero ▸ hz₀_max z (Finset.mem_univ z)
    exact abs_nonpos_iff.mp hz

/-- Entrywise nonnegativity of the fundamental matrix $(I - P_{NN})^{-1}$ on $N = S \setminus M$.
-/
theorem inv_one_sub_compl_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    (z w : {z : S // z ∉ M}) :
    0 ≤ (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ z w := by
  let N := {z : S // z ∉ M}
  let Q : Matrix N N ℝ := P.submatrix Subtype.val Subtype.val
  let B : Matrix N N ℝ := (1 - Q)⁻¹
  have hmul : (1 - Q) * B = 1 := Matrix.mul_nonsing_inv (1 - Q)
    ((Matrix.isUnit_iff_isUnit_det (1 - Q)).mp (isUnit_one_sub_compl hP hp₀_pos hp₀))
  let u : N → ℝ := fun y ↦ B y w
  have hu_eq : ∀ y : N, u y = (Pi.single w (1 : ℝ) : N → ℝ) y + ∑ y' : N, Q y y' * u y' := by
    intro y
    have h1 := congrFun (congrFun hmul y) w
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsplit : ∑ x : N, ((1 - Q) y x) * B x w = u y - ∑ x : N, Q y x * u x := by
      simp_rw [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq]
      simp [u]
    rw [hsplit] at h1
    have hsing : (Pi.single w (1 : ℝ) : N → ℝ) y = if y = w then 1 else 0 := by
      simp [Pi.single_apply]
    linarith
  by_contra! hneg
  obtain ⟨z₀, _, hz₀_min⟩ :=
    Finset.exists_min_image Finset.univ u (⟨z, Finset.mem_univ z⟩ : Finset.Nonempty Finset.univ)
  have hz₀_lt : u z₀ < 0 := (hz₀_min z (Finset.mem_univ z)).trans_lt hneg
  have hsing_nn : 0 ≤ (Pi.single w (1 : ℝ) : N → ℝ) z₀ := by
    by_cases hzw : z₀ = w <;> simp [hzw]
  have hsum_ge : (1 - p₀) * u z₀ ≤ ∑ y' : N, Q z₀ y' * u y' := by
    calc (1 - p₀) * u z₀
        ≤ (∑ y' : N, Q z₀ y') * u z₀ :=
          mul_le_mul_of_nonpos_right (sum_compl_row_le hP hp₀ z₀) hz₀_lt.le
      _ = ∑ y' : N, Q z₀ y' * u z₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ y' : N, Q z₀ y' * u y' := Finset.sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_left (hz₀_min y' (Finset.mem_univ y')) (hP.nonneg z₀.val y'.val)
  have hlt : u z₀ < (1 - p₀) * u z₀ := by
    have hp : 0 < (-p₀) * u z₀ := mul_pos_of_neg_of_neg (neg_neg_of_pos hp₀_pos) hz₀_lt
    linarith
  linarith [hu_eq z₀]

/-- Expected exit time from $N = S \setminus M$ into $M$ is at most $1 / p_0$. -/
theorem exitTime_compl_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    (z : {z : S // z ∉ M}) :
    ((1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ *ᵥ
      (1 : {z : S // z ∉ M} → ℝ)) z ≤ 1 / p₀ := by
  let N := {z : S // z ∉ M}
  let Q : Matrix N N ℝ := P.submatrix Subtype.val Subtype.val
  let e : N → ℝ := (1 - Q)⁻¹ *ᵥ (1 : N → ℝ)
  have he_nn : ∀ w : N, 0 ≤ e w := fun w ↦ by
    simp only [e, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun u _ ↦ inv_one_sub_compl_nonneg hP hp₀_pos hp₀ w u
  have hmul : (1 - Q) * (1 - Q)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - Q)
    ((Matrix.isUnit_iff_isUnit_det (1 - Q)).mp (isUnit_one_sub_compl hP hp₀_pos hp₀))
  have he_eq : ∀ w : N, e w = 1 + ∑ u : N, Q w u * e u := fun w ↦ by
    have h1 : ((1 - Q) *ᵥ e) w = 1 := by
      simp only [e, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Pi.one_apply]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
    have hQw : (Q *ᵥ e) w = ∑ u : N, Q w u * e u := rfl
    linarith
  obtain ⟨z₀, _, hz₀_max⟩ :=
    Finset.exists_max_image Finset.univ e (⟨z, Finset.mem_univ z⟩ : Finset.Nonempty Finset.univ)
  have hle : e z₀ ≤ 1 + (1 - p₀) * e z₀ := by
    calc e z₀
        = 1 + ∑ u : N, Q z₀ u * e u := he_eq z₀
      _ ≤ 1 + ∑ u : N, Q z₀ u * e z₀ := add_le_add le_rfl
          (Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (hz₀_max u (Finset.mem_univ u)) (hP.nonneg z₀.val u.val))
      _ = 1 + (∑ u : N, Q z₀ u) * e z₀ := by rw [Finset.sum_mul]
      _ ≤ 1 + (1 - p₀) * e z₀ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (sum_compl_row_le hP hp₀ z₀) (he_nn z₀))
  have hz₀_le : e z₀ ≤ 1 / p₀ := by
    rw [le_div_iff₀ hp₀_pos]
    linarith
  exact (hz₀_max z (Finset.mem_univ z)).trans hz₀_le

/-- Entrywise lower bound $P(x, y) \le P_M(x, y)$ for all $x, y \in M$. -/
theorem le_inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y) (x y : M) :
    P x.val y.val ≤ P.inducedChain M x y := by
  rw [inducedChain_apply]
  have hsum_nn : 0 ≤ ∑ z : {z : S // z ∉ M}, ∑ w : {z : S // z ∉ M},
      P x.val z.val *
        (1 - P.submatrix (Subtype.val : {z : S // z ∉ M} → S) Subtype.val)⁻¹ z w *
        P w.val y.val :=
    Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (mul_nonneg (hP.nonneg x.val z.val) (inv_one_sub_compl_nonneg hP hp₀_pos hp₀ z w))
        (hP.nonneg w.val y.val)
  linarith

/-- The induced chain `P.inducedChain M` is row-stochastic. -/
theorem isStochasticMatrix_inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y) :
    IsStochasticMatrix (P.inducedChain M) := by
  let N := {z : S // z ∉ M}
  let Q : Matrix N N ℝ := P.submatrix Subtype.val Subtype.val
  let B : Matrix N N ℝ := (1 - Q)⁻¹
  have hinv_mul : B * (1 - Q) = 1 := Matrix.nonsing_inv_mul (1 - Q)
    ((Matrix.isUnit_iff_isUnit_det (1 - Q)).mp (isUnit_one_sub_compl hP hp₀_pos hp₀))
  refine ⟨fun x y ↦ (hP.nonneg x.val y.val).trans (le_inducedChain hP hp₀_pos hp₀ x y), fun x ↦ ?_⟩
  simp_rw [inducedChain_apply]
  rw [Finset.sum_add_distrib]
  have hinner (w : N) : ∑ y : M, P w.val y.val = ∑ u : N, (1 - Q) w u := by
    have hrow := hP.row_sum w.val
    rw [sum_univ_eq_sum_mem_add_sum_compl M (P w.val)] at hrow
    have h1 : ∑ u : N, (1 - Q) w u = 1 - ∑ u : N, P w.val u.val := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Q, Matrix.submatrix_apply,
        Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    change ∑ y : M, P w.val y.val = ∑ u : N, (1 - Q) w u
    linarith
  have hcompl : (∑ y : M, ∑ z : N, ∑ w : N, P x.val z.val * B z w * P w.val y.val) =
      ∑ z : N, P x.val z.val := by
    calc ∑ y : M, ∑ z : N, ∑ w : N, P x.val z.val * B z w * P w.val y.val
        = ∑ z : N, ∑ w : N, ∑ y : M, P x.val z.val * B z w * P w.val y.val := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z : N, P x.val z.val * ∑ w : N, B z w * ∑ y : M, P w.val y.val := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = ∑ z : N, P x.val z.val * ∑ u : N, (B * (1 - Q)) z u := by
          refine Finset.sum_congr rfl fun z _ ↦ congrArg (P x.val z.val * ·) ?_
          simp_rw [hinner, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ z : N, P x.val z.val := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have h1 : ∑ u : N, (B * (1 - Q)) z u = 1 := by
            simp [hinv_mul, Matrix.one_apply]
          rw [h1, mul_one]
  rw [hcompl, ← sum_univ_eq_sum_mem_add_sum_compl M (P x.val), hP.row_sum x.val]

/-- Lazy diagonal bound $1 / 2 \le P(x, x)$ on $M$ descends to `P.inducedChain M`. -/
theorem half_le_diag_inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    (hdiag : ∀ x ∈ M, 1 / 2 ≤ P x x) (x : M) :
    1 / 2 ≤ P.inducedChain M x x :=
  (hdiag x.val x.property).trans (le_inducedChain hP hp₀_pos hp₀ x x)

/-- Normalized restriction of a nonnegative weight vector $\pi$ to $M$ is a probability
distribution when $\sum_{y \in M} \pi(y) > 0$. -/
theorem isProbDist_inducedDist {S : Type*}
    {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) {M : Finset S} (hπM : 0 < ∑ y ∈ M, π y) :
    IsProbDist (fun x : M ↦ π x.val / ∑ y ∈ M, π y) := by
  refine ⟨fun x ↦ div_nonneg (hπ x.val) hπM.le, ?_⟩
  rw [← Finset.sum_div, Finset.sum_coe_sort M π, div_self hπM.ne']

/-- Detailed balance of $P$ with respect to $\pi$ descends to `P.inducedChain M` with respect to
the conditional distribution $x \mapsto \pi(x) / \sum_{y \in M} \pi(y)$. -/
theorem isReversibleMeasure_inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    {π : S → ℝ} (hrev : IsReversibleMeasure P π) (hπM : 0 < ∑ y ∈ M, π y) :
    IsReversibleMeasure (P.inducedChain M) (fun x : M ↦ π x.val / ∑ y ∈ M, π y) := by
  let N := {z : S // z ∉ M}
  let Q : Matrix N N ℝ := P.submatrix Subtype.val Subtype.val
  let A : Matrix N N ℝ := 1 - Q
  let B : Matrix N N ℝ := A⁻¹
  let D : Matrix N N ℝ := Matrix.diagonal (fun z : N ↦ π z.val)
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_sub_compl hP hp₀_pos hp₀)
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hdet
  have hDA_symm : (D * A)ᵀ = D * A := by
    ext z w
    dsimp only [D, A, Q]
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.sub_apply,
      Matrix.one_apply, Matrix.submatrix_apply]
    by_cases hzw : z = w
    · subst hzw; rfl
    · have hwz : w ≠ z := Ne.symm hzw
      simp [hzw, hwz, hrev w.val z.val]
  have hATD : Aᵀ * D = D * A := by
    have hD_symm : Dᵀ = D := Matrix.diagonal_transpose _
    calc Aᵀ * D = Aᵀ * Dᵀ := by rw [hD_symm]
      _ = (D * A)ᵀ := (Matrix.transpose_mul D A).symm
      _ = D * A := hDA_symm
  have hDB : D * B = Bᵀ * D := by
    calc D * B = 1 * (D * B) := (Matrix.one_mul _).symm
      _ = (A * B)ᵀ * (D * B) := by rw [hAB, Matrix.transpose_one]
      _ = (Bᵀ * Aᵀ) * (D * B) := by rw [Matrix.transpose_mul]
      _ = Bᵀ * (Aᵀ * D) * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (D * A) * B := by rw [hATD]
      _ = Bᵀ * D * (A * B) := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * D := by rw [hAB, Matrix.mul_one]
  have hB_rev (z w : N) : π z.val * B z w = π w.val * B w z := by
    have hzw := congrFun (congrFun hDB z) w
    dsimp only [D] at hzw
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] at hzw
    exact hzw.trans (mul_comm _ _)
  intro x y
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff hπM.ne' hπM.ne']
  congr 1
  simp only [inducedChain_apply, mul_add, Finset.mul_sum]
  congr 1
  · exact hrev x.val y.val
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    calc π x.val * (P x.val z.val * B z w * P w.val y.val)
        = (π x.val * P x.val z.val) * B z w * P w.val y.val := by ring
      _ = P z.val x.val * (π z.val * B z w) * P w.val y.val := by rw [hrev x.val z.val]; ring
      _ = P z.val x.val * (π w.val * B w z) * P w.val y.val := by rw [hB_rev z w]
      _ = B w z * (π w.val * P w.val y.val) * P z.val x.val := by ring
      _ = B w z * (π y.val * P y.val w.val) * P z.val x.val := by rw [hrev w.val y.val]
      _ = π y.val * (P y.val w.val * B w z * P z.val x.val) := by ring

/-- When $P$ has strictly positive diagonal on $M$ and `P.inducedChain M` communicates between all
pairs in $M$, `P.inducedChain M` is primitive. -/
theorem isPrimitive_inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    (hdiag : ∀ x ∈ M, 0 < P x x)
    (hreach : ∀ x y : M, ∃ t : ℕ, 0 < ((P.inducedChain M) ^ t) x y) :
    (P.inducedChain M).IsPrimitive := by
  let Q := P.inducedChain M
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_inducedChain hP hp₀_pos hp₀
  have hQ_diag : ∀ x : M, 0 < Q x x := fun x ↦
    (hdiag x.val x.property).trans_le (le_inducedChain hP hp₀_pos hp₀ x x)
  have hQ_irr : Q.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hQ.nonneg]
    intro x y
    obtain ⟨t, ht⟩ := hreach x y
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [pow_zero, Matrix.one_apply] at ht
      by_cases hxy : x = y
      · subst hxy
        exact ⟨1, Nat.one_pos, by simpa using hQ_diag x⟩
      · simp [hxy] at ht
    · exact ⟨t, ht_pos, ht⟩
  have hQ_ap : Q.IsAperiodic := by
    intro x
    have hpow : ∀ k : ℕ, 0 < (Q ^ k) x x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos ih (hQ_diag x))
          (Finset.single_le_sum (fun z _ ↦ mul_nonneg ((hQ.pow k).nonneg x z) (hQ.nonneg z x))
            (Finset.mem_univ x))
    exact ⟨0, fun k _ ↦ hpow k⟩
  exact (isPrimitive_iff_isIrreducible_and_isAperiodic Q).mpr ⟨hQ_irr, hQ_ap⟩

/-- Lazy-diagonal corollary: when $1 / 2 \le P(x, x)$ on $M$ and `P.inducedChain M` communicates
between all pairs in $M$, `P.inducedChain M` is primitive. -/
theorem isPrimitive_inducedChain_of_half_le_diag {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    (hdiag : ∀ x ∈ M, 1 / 2 ≤ P x x)
    (hreach : ∀ x y : M, ∃ t : ℕ, 0 < ((P.inducedChain M) ^ t) x y) :
    (P.inducedChain M).IsPrimitive :=
  isPrimitive_inducedChain hP hp₀_pos hp₀
    (fun x hx ↦ lt_of_lt_of_le (by norm_num) (hdiag x hx)) hreach

/-- **Superharmonic hitting-time comparison for the induced chain.** For any subset
$A \subseteq M$, let $A_S = \{x \in M \mid x \in A\}$. If every state in $M$ hits $A$ with finite
mean time under `P.inducedChain M`, then every state $a \in S$ hits $A_S$ with finite mean time
under $P$ and satisfies
$\mathbb{E}_a^P[H_{A_S}] \le \frac{1}{p_0} + \left(1 + \frac{1}{p_0}\right)
\max_{y \in M} \mathbb{E}_y^{P_M}[H_A]$. -/
theorem toReal_meanSetHittingTime_le_inducedChain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {M : Finset S} (hM : M.Nonempty)
    {p₀ : ℝ} (hp₀_pos : 0 < p₀) (hp₀ : ∀ z ∉ M, p₀ ≤ ∑ y ∈ M, P z y)
    {A : Set M}
    (hfin : ∀ y : M,
      (P.inducedChain M).meanSetHittingTime
        (isStochasticMatrix_inducedChain hP hp₀_pos hp₀) A y ≠ ⊤)
    (a : S) :
    let A_S : Set S := {x : S | ∃ h : x ∈ M, (⟨x, h⟩ : M) ∈ A}
    P.meanSetHittingTime hP A_S a ≠ ⊤ ∧
      (P.meanSetHittingTime hP A_S a).toReal ≤
        1 / p₀ + (1 + 1 / p₀) *
          (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hM.to_subtype) fun y : M ↦
            ((P.inducedChain M).meanSetHittingTime
              (isStochasticMatrix_inducedChain hP hp₀_pos hp₀) A y).toReal) := by
  let N := {z : S // z ∉ M}
  let Q : Matrix N N ℝ := P.submatrix Subtype.val Subtype.val
  let B : Matrix N N ℝ := (1 - Q)⁻¹
  have hB_nn : ∀ z w : N, 0 ≤ B z w := inv_one_sub_compl_nonneg hP hp₀_pos hp₀
  have hdet : IsUnit (1 - Q).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - Q)).mp (isUnit_one_sub_compl hP hp₀_pos hp₀)
  have hmul_inv : (1 - Q) * B = 1 := Matrix.mul_nonsing_inv (1 - Q) hdet
  have hinv_mul : B * (1 - Q) = 1 := Matrix.nonsing_inv_mul (1 - Q) hdet
  let e : N → ℝ := B *ᵥ (1 : N → ℝ)
  have he_nn : ∀ z : N, 0 ≤ e z := fun z ↦
    Finset.sum_nonneg fun w _ ↦ by simpa [e, Matrix.mulVec, dotProduct] using hB_nn z w
  have he_le : ∀ z : N, e z ≤ 1 / p₀ := exitTime_compl_le hP hp₀_pos hp₀
  have he_eq : ∀ z : N, e z = 1 + ∑ w : N, Q z w * e w := fun z ↦ by
    have h1 : ((1 - Q) *ᵥ e) z = 1 := by
      simp only [e, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, Pi.one_apply]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
    have hQz : (Q *ᵥ e) z = ∑ w : N, Q z w * e w := rfl
    linarith
  let P_M := P.inducedChain M
  let hP_M := isStochasticMatrix_inducedChain hP hp₀_pos hp₀
  let hM_fn : M → ℝ := fun y ↦ (P_M.meanSetHittingTime hP_M A y).toReal
  let Hmax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hM.to_subtype) hM_fn
  let c : ℝ := 1 + 1 / p₀
  have hc_pos : 0 < c := by positivity
  let φ : M → ℝ := fun y ↦ c * hM_fn y
  have hφ_nn : ∀ y : M, 0 ≤ φ y := fun y ↦ mul_nonneg hc_pos.le ENNReal.toReal_nonneg
  let ψ : N → ℝ := fun z ↦ e z + ∑ y : M, (∑ w : N, B z w * P w.val y.val) * φ y
  have hψ_nn : ∀ z : N, 0 ≤ ψ z := fun z ↦
    add_nonneg (he_nn z) (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Finset.sum_nonneg fun w _ ↦ mul_nonneg (hB_nn z w) (hP.nonneg w.val y.val))
        (hφ_nn y))
  let g : S → ℝ := fun s ↦ if hs : s ∈ M then φ ⟨s, hs⟩ else ψ ⟨s, hs⟩
  have hg_mem (s : S) (hs : s ∈ M) : g s = φ ⟨s, hs⟩ := by
    dsimp only [g]
    split_ifs
    rfl
  have hg_not (s : S) (hs : s ∉ M) : g s = ψ ⟨s, hs⟩ := by
    dsimp only [g]
    split_ifs
    rfl
  have hg_nn : ∀ s : S, 0 ≤ g s := fun s ↦ by
    by_cases hs : s ∈ M
    · rw [hg_mem s hs]; exact hφ_nn _
    · rw [hg_not s hs]; exact hψ_nn _
  have hinner_M (w : N) : ∑ y : M, P w.val y.val = ∑ u : N, (1 - Q) w u := by
    have hrow := hP.row_sum w.val
    rw [sum_univ_eq_sum_mem_add_sum_compl M (P w.val)] at hrow
    have h1 : ∑ u : N, (1 - Q) w u = 1 - ∑ u : N, P w.val u.val := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Q, Matrix.submatrix_apply,
        Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    change ∑ y : M, P w.val y.val = ∑ u : N, (1 - Q) w u
    linarith
  have hweight_sum (z : N) : (∑ y : M, ∑ w : N, B z w * P w.val y.val) = 1 := by
    calc ∑ y : M, ∑ w : N, B z w * P w.val y.val
        = ∑ w : N, B z w * ∑ y : M, P w.val y.val := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ u : N, (B * (1 - Q)) z u := by
          simp_rw [hinner_M, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
      _ = 1 := by simp [hinv_mul, Matrix.one_apply]
  have hg_bound : ∀ s : S, g s ≤ 1 / p₀ + c * Hmax := fun s ↦ by
    by_cases hs : s ∈ M
    · rw [hg_mem s hs]
      dsimp only [φ]
      have h1 : c * hM_fn ⟨s, hs⟩ ≤ c * Hmax :=
        mul_le_mul_of_nonneg_left (Finset.le_sup' hM_fn (Finset.mem_univ ⟨s, hs⟩)) hc_pos.le
      linarith [show (0 : ℝ) ≤ 1 / p₀ by positivity]
    · rw [hg_not s hs]
      dsimp only [ψ]
      have hsum : ∑ y : M, (∑ w : N, B ⟨s, hs⟩ w * P w.val y.val) * φ y ≤ c * Hmax := by
        calc ∑ y : M, (∑ w : N, B ⟨s, hs⟩ w * P w.val y.val) * φ y
            ≤ ∑ y : M, (∑ w : N, B ⟨s, hs⟩ w * P w.val y.val) * (c * Hmax) := by
              refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Finset.le_sup' hM_fn (Finset.mem_univ y)) hc_pos.le)
                (Finset.sum_nonneg fun w _ ↦ mul_nonneg (hB_nn ⟨s, hs⟩ w) (hP.nonneg w.val y.val))
          _ = (∑ y : M, ∑ w : N, B ⟨s, hs⟩ w * P w.val y.val) * (c * Hmax) :=
              (Finset.sum_mul _ _ _).symm
          _ = c * Hmax := by rw [hweight_sum ⟨s, hs⟩, one_mul]
      linarith [he_le ⟨s, hs⟩]
  let A_S : Set S := {x : S | ∃ h : x ∈ M, (⟨x, h⟩ : M) ∈ A}
  have hsuper : ∀ s ∉ A_S, 1 + ∑ b : S, P s b * g b ≤ g s := by
    intro s hs_not
    rw [sum_univ_eq_sum_mem_add_sum_compl M (fun b ↦ P s b * g b)]
    simp_rw [fun y : M ↦ hg_mem y.val y.property, fun z : N ↦ hg_not z.val z.property]
    by_cases hs : s ∈ M
    · have hx_not : (⟨s, hs⟩ : M) ∉ A := fun hxA ↦ hs_not ⟨hs, hxA⟩
      have hpoisson : hM_fn ⟨s, hs⟩ = 1 + ∑ y : M, P_M ⟨s, hs⟩ y * hM_fn y := by
        have h1 := meanSetHittingTime_eq_one_add_sum hP_M hx_not
        have hterm_fin : ∀ y : M,
            ENNReal.ofReal (P_M ⟨s, hs⟩ y) * P_M.meanSetHittingTime hP_M A y ≠ ⊤ :=
          fun y ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)
        have hsum_fin : (∑ y : M,
            ENNReal.ofReal (P_M ⟨s, hs⟩ y) * P_M.meanSetHittingTime hP_M A y) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun y _ ↦ hterm_fin y
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add ENNReal.one_ne_top hsum_fin, ENNReal.toReal_one,
          ENNReal.toReal_sum (fun y _ ↦ hterm_fin y)] at h2
        refine h2.trans (congrArg (1 + ·) (Finset.sum_congr rfl fun y _ ↦ ?_))
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP_M.nonneg ⟨s, hs⟩ y)]
      have hPM_sum : (∑ y : M, P s y.val * φ y) + (∑ z : N, P s z.val * ψ z) =
          (∑ z : N, P s z.val * e z) + ∑ y : M, P_M ⟨s, hs⟩ y * φ y := by
        have hsplit (z : N) : P s z.val * ψ z =
            P s z.val * e z + ∑ y : M, (∑ w : N, P s z.val * B z w * P w.val y.val) * φ y := by
          simp only [ψ, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hswap : (∑ z : N, ∑ y : M, (∑ w : N, P s z.val * B z w * P w.val y.val) * φ y) =
            ∑ y : M, (∑ z : N, ∑ w : N, P s z.val * B z w * P w.val y.val) * φ y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
        rw [hswap, add_left_comm (∑ y : M, P s y.val * φ y)]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← add_mul]
        exact congrArg (· * φ y) (inducedChain_apply P M ⟨s, hs⟩ y).symm
      have he_exit : ∑ z : N, P s z.val * e z ≤ 1 / p₀ := by
        calc ∑ z : N, P s z.val * e z
            ≤ ∑ z : N, P s z.val * (1 / p₀) := Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (he_le z) (hP.nonneg s z.val)
          _ = (∑ z : N, P s z.val) * (1 / p₀) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (1 / p₀) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hrow := hP.row_sum s
              rw [sum_univ_eq_sum_mem_add_sum_compl M (P s)] at hrow
              have hM_nn : 0 ≤ ∑ y : M, P s y.val :=
                Finset.sum_nonneg fun y _ ↦ hP.nonneg s y.val
              linarith
          _ = 1 / p₀ := one_mul _
      have hφ_sum : ∑ y : M, P_M ⟨s, hs⟩ y * φ y = c * hM_fn ⟨s, hs⟩ - c := by
        have hmul_eq : c * ∑ y : M, P_M ⟨s, hs⟩ y * hM_fn y = c * (hM_fn ⟨s, hs⟩ - 1) :=
          congrArg (c * ·) (by linarith [hpoisson])
        calc ∑ y : M, P_M ⟨s, hs⟩ y * (c * hM_fn y)
            = c * ∑ y : M, P_M ⟨s, hs⟩ y * hM_fn y := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
          _ = c * (hM_fn ⟨s, hs⟩ - 1) := hmul_eq
          _ = c * hM_fn ⟨s, hs⟩ - c := by ring
      rw [hPM_sum, hφ_sum, hg_mem s hs]
      dsimp only [c]
      linarith
    · let z₀ : N := ⟨s, hs⟩
      have hB_step (y : M) : P z₀.val y.val + ∑ w : N, Q z₀ w * ∑ u : N, B w u * P u.val y.val =
          ∑ u : N, B z₀ u * P u.val y.val := by
        have hQB : (1 : Matrix N N ℝ) + Q * B = B := by
          have h1 : (1 - Q) * B = 1 := hmul_inv
          rw [Matrix.sub_mul, Matrix.one_mul] at h1
          exact ((eq_add_of_sub_eq' h1).trans (add_comm _ _)).symm
        have hQB_entry (u : N) : (if z₀ = u then (1 : ℝ) else 0) + ∑ w : N, Q z₀ w * B w u =
            B z₀ u := by
          have h := congrFun (congrFun hQB z₀) u
          simpa [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply] using h
        calc P z₀.val y.val + ∑ w : N, Q z₀ w * ∑ u : N, B w u * P u.val y.val
            = (∑ u : N, (if z₀ = u then (1 : ℝ) else 0) * P u.val y.val) +
                ∑ u : N, (∑ w : N, Q z₀ w * B w u) * P u.val y.val := by
              congr 1
              · simp
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ ↦ by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun w _ ↦ by ring
          _ = ∑ u : N, ((if z₀ = u then (1 : ℝ) else 0) + ∑ w : N, Q z₀ w * B w u) *
                P u.val y.val := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ (add_mul _ _ _).symm
          _ = ∑ u : N, B z₀ u * P u.val y.val :=
              Finset.sum_congr rfl fun u _ ↦ by rw [hQB_entry u]
      have hsplit (w : N) : P z₀.val w.val * ψ w =
          Q z₀ w * e w + ∑ y : M, (Q z₀ w * ∑ u : N, B w u * P u.val y.val) * φ y := by
        simp only [ψ, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc, Q, Matrix.submatrix_apply]
      change 1 + ((∑ y : M, P z₀.val y.val * φ y) + (∑ w : N, P z₀.val w.val * ψ w)) ≤ g s
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : (∑ w : N, ∑ y : M, (Q z₀ w * ∑ u : N, B w u * P u.val y.val) * φ y) =
          ∑ y : M, (∑ w : N, Q z₀ w * ∑ u : N, B w u * P u.val y.val) * φ y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hswap]
      have hcombine : (∑ y : M, P z₀.val y.val * φ y) +
          ((∑ w : N, Q z₀ w * e w) +
            ∑ y : M, (∑ w : N, Q z₀ w * ∑ u : N, B w u * P u.val y.val) * φ y) =
          (∑ w : N, Q z₀ w * e w) +
            ∑ y : M, (∑ u : N, B z₀ u * P u.val y.val) * φ y := by
        rw [add_left_comm (∑ y : M, P z₀.val y.val * φ y), ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← add_mul, hB_step y]
      rw [hcombine, ← add_assoc, ← he_eq z₀, hg_not s hs]
  obtain ⟨hfin_a, hle_a⟩ := toReal_meanSetHittingTime_le_of_superharmonic hP hg_nn hsuper a
  exact ⟨hfin_a, hle_a.trans (hg_bound a)⟩

end InducedChain

end Matrix

/-! ### 4. Concrete `Fin 2` and `Fin 3` comparison and induced-chain witnesses -/

namespace ProbabilityTheory
section Witnesses

/-- Asymmetric 2-state chain on `Fin 2` (`0 ↔ 1` prob `1/2`; `1 → 0` prob `1/4`, `1 → 1` `3/4`). -/
noncomputable def asymFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (1 / 2 : ℝ) else if j = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.asymFinTwo`. -/
lemma asymFinTwo_def : asymFinTwo = Matrix.of fun i j ↦
    if i = 0 then (1 / 2 : ℝ) else if j = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.asymFinTwo`. -/
@[simp, grind =]
lemma asymFinTwo_apply (i j : Fin 2) : asymFinTwo i j =
    if i = 0 then (1 / 2 : ℝ) else if j = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := rfl

/-- Concrete `Fin 2` two-measure Dirichlet comparison witness between `swapMatrixFinTwo` and
`asymFinTwo`. -/
theorem witness_dirichletComparison_fin_two :
    asymFinTwo.spectralGap ≤
      (Finset.univ.sup' Finset.univ_nonempty fun x : Fin 2 ↦
        (1 / 2 : ℝ) / (if x = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ))) *
        (3 / 2 : ℝ) * swapMatrixFinTwo.spectralGap := by
  have hQ : IsStochasticMatrix asymFinTwo :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i ↦ by rw [Fin.sum_univ_two]; fin_cases i <;> norm_num⟩
  have hQrev : IsReversibleMeasure asymFinTwo
      (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)) :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  refine Matrix.spectralGap_le_sup'_div_mul_of_dirichletEnergy_le (by norm_num)
    isStochasticMatrix_swapMatrixFinTwo isReversibleMeasure_swapMatrixFinTwo
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩ (fun _ ↦ by norm_num)
    hQ hQrev ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    (fun i ↦ by fin_cases i <;> norm_num) fun f ↦ ?_
  rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub hQ (hQrev.isStationaryMeasure hQ),
    Matrix.dirichletEnergy_eq_half_sum_sq_sub isStochasticMatrix_swapMatrixFinTwo
      (isReversibleMeasure_swapMatrixFinTwo.isStationaryMeasure
        isStochasticMatrix_swapMatrixFinTwo)]
  simp only [Fin.sum_univ_two, asymFinTwo_apply, swapMatrixFinTwo_apply]
  norm_num; nlinarith [sq_nonneg (f 0 - f 1)]

/-- Concrete `Fin 3` induced-chain witness on `M = {0, 1} ⊆ Fin 3`, eliminating state `2`. -/
noncomputable def triangleWithHoldFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 2 then (if j = 2 then (1 / 2 : ℝ) else (1 / 4 : ℝ))
    else if j = 2 then (1 / 4 : ℝ) else (3 / 8 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.triangleWithHoldFinThree`. -/
lemma triangleWithHoldFinThree_def : triangleWithHoldFinThree = Matrix.of fun i j : Fin 3 ↦
    if i = 2 then (if j = 2 then (1 / 2 : ℝ) else (1 / 4 : ℝ))
    else if j = 2 then (1 / 4 : ℝ) else (3 / 8 : ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.triangleWithHoldFinThree`. -/
@[simp, grind =]
lemma triangleWithHoldFinThree_apply (i j : Fin 3) : triangleWithHoldFinThree i j =
    if i = 2 then (if j = 2 then (1 / 2 : ℝ) else (1 / 4 : ℝ))
    else if j = 2 then (1 / 4 : ℝ) else (3 / 8 : ℝ) := rfl

/-- Eliminating state `2` from `triangleWithHoldFinThree` produces the uniform `1/2` chain on
`M = {0, 1}`. -/
theorem inducedChain_triangleWithHoldFinThree_apply (x y : ({0, 1} : Finset (Fin 3))) :
    triangleWithHoldFinThree.inducedChain {0, 1} x y = 1 / 2 := by
  let M : Finset (Fin 3) := {0, 1}
  have hsub : Subsingleton {z : Fin 3 // z ∉ M} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by fin_cases a <;> fin_cases b <;> revert ha hb <;> decide)⟩
  have hxy := congrFun (congrFun
    (Matrix.inducedChain_eq_of_subsingleton_compl triangleWithHoldFinThree M) x) y
  simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.of_apply] at hxy
  have huniv : (Finset.univ : Finset {z : Fin 3 // z ∉ M}) = {⟨2, by decide⟩} := by
    ext ⟨z, hz⟩; fin_cases z <;> revert hz <;> decide
  rw [hxy, huniv, Finset.sum_singleton]
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;>
    first | exact absurd hx (by decide) | exact absurd hy (by decide) | norm_num

end Witnesses
end ProbabilityTheory
