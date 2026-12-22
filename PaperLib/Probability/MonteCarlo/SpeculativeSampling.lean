module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Discrete Speculative Sampling Kernels and Maximal Coupling Optimality

This module develops discrete single-draft speculative sampling transition kernels on finite state
spaces (Leviathan, Kalman, and Matias, *ICML* 2023):

1. **Speculative acceptance probability and residual distribution**
   (`ProbabilityTheory.speculativeAcceptProb`, `ProbabilityTheory.speculativeResidualMass`,
   `ProbabilityTheory.speculativeResidualDist`): given a proposal distribution `p` and target
   distribution `q` on a finite type `Ω`, a proposed state `y` is accepted with probability
   `min 1 (q y / p y)` (taken to be `1` when `p y = 0`) and otherwise resampled from the normalized
   positive residual `(q - min p q) / (1 - ∑ x, min (p x) (q x))`, whose denominator equals
   `ProbabilityTheory.finTvDist p q`.
2. **Exact target preservation and diagonal identity** (`ProbabilityTheory.speculativeKernel`,
   `ProbabilityTheory.speculativeKernel_diag_eq_speculativeAcceptProb`,
   `ProbabilityTheory.sum_mul_speculativeKernel_eq`,
   `ProbabilityTheory.speculativeAcceptRate_eq_one_sub_finTvDist`): pushing `p` forward through
   `speculativeKernel p q` recovers `q` identically, the diagonal retention probability at every `y`
   equals `speculativeAcceptProb p q y` (since a rejected proposal `q y < p y` has zero residual
   density), and the overall acceptance rate equals `1 - finTvDist p q`.
3. **Maximal coupling optimality and `PMF` bridge**
   (`ProbabilityTheory.sum_diag_speculativeKernel_eq_speculativeAcceptRate`,
   `ProbabilityTheory.sum_diag_le_speculativeAcceptRate`,
   `ProbabilityTheory.bind_toPMF_speculativeKernel`): among all Markov transition kernels pushing
   `p` forward to `q`, `speculativeKernel p q` maximizes the state-retention probability
   `∑ y, p y * M y y`, and its `PMF.bind` pushforward recovers `hq.toPMF`.

## Main declarations

* `ProbabilityTheory.speculativeAcceptProb`, `ProbabilityTheory.speculativeResidualMass`,
  `ProbabilityTheory.speculativeResidualDist`, `ProbabilityTheory.speculativeKernel`.
* `ProbabilityTheory.speculativeResidualMass_eq_finTvDist`,
  `ProbabilityTheory.isProbDist_speculativeResidualDist`,
  `ProbabilityTheory.speculativeResidualDist_eq_zero_of_lt`,
  `ProbabilityTheory.speculativeKernel_diag_eq_speculativeAcceptProb`,
  `ProbabilityTheory.isProbDist_speculativeKernel`,
  `ProbabilityTheory.sum_mul_speculativeKernel_eq`,
  `ProbabilityTheory.speculativeAcceptRate_eq_sum_min`,
  `ProbabilityTheory.speculativeAcceptRate_eq_one_sub_finTvDist`,
  `ProbabilityTheory.speculativeAcceptRate_eq_one_iff`.
* `ProbabilityTheory.sum_diag_speculativeKernel_eq_speculativeAcceptRate`,
  `ProbabilityTheory.sum_diag_le_speculativeAcceptRate`,
  `ProbabilityTheory.bind_toPMF_speculativeKernel`,
  `ProbabilityTheory.exists_nontrivial_speculativeAcceptRate_eq_one`,
  `ProbabilityTheory.exists_nontrivial_speculativeAcceptRate_lt_one`.

## References

* Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, et al.,
  *Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits*,
  arXiv:2410.18234 (2024) (source licensed under CC BY 4.0).
-/

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Acceptance probability and residual distribution -/

section AcceptanceAndResidual

variable {Ω : Type*}

/-- State-dependent acceptance probability $\min(1, q(y)/p(y))$ (taken to be $1$ when $p(y) = 0$)
for single-draft speculative sampling from proposal $p$ toward target $q$. -/
@[expose] public noncomputable def speculativeAcceptProb (p q : Ω → ℝ) (y : Ω) : ℝ :=
  if p y = 0 then 1 else min 1 (q y / p y)

public lemma speculativeAcceptProb_def (p q : Ω → ℝ) (y : Ω) :
    speculativeAcceptProb p q y = if p y = 0 then 1 else min 1 (q y / p y) :=
  rfl

public lemma speculativeAcceptProb_apply (p q : Ω → ℝ) (y : Ω) :
    speculativeAcceptProb p q y = if p y = 0 then 1 else min 1 (q y / p y) :=
  rfl

/-- For nonnegative $p$ and $q$, the speculative acceptance probability at $y$ is nonnegative. -/
public lemma speculativeAcceptProb_nonneg {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (y : Ω) : 0 ≤ speculativeAcceptProb p q y := by
  rw [speculativeAcceptProb_apply]
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg (hq y) (hp y))

/-- The speculative acceptance probability at any state is at most $1$. -/
public lemma speculativeAcceptProb_le_one (p q : Ω → ℝ) (y : Ω) :
    speculativeAcceptProb p q y ≤ 1 := by
  rw [speculativeAcceptProb_apply]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

/-- Whenever $0 \le p(y) \le q(y)$, the speculative acceptance probability at $y$ equals $1$. -/
public lemma speculativeAcceptProb_eq_one_of_le {p q : Ω → ℝ} {y : Ω} (hp : 0 ≤ p y)
    (hpq : p y ≤ q y) : speculativeAcceptProb p q y = 1 := by
  rw [speculativeAcceptProb_apply]
  split_ifs with hp0
  · rfl
  · exact min_eq_left ((one_le_div (lt_of_le_of_ne hp (Ne.symm hp0))).2 hpq)

/-- Multiplying $p(y)$ by `speculativeAcceptProb p q y` yields $\min(p(y), q(y))$ whenever
$p(y) \ge 0$ and $q(y) \ge 0$. -/
public lemma mul_speculativeAcceptProb_eq_min {p q : Ω → ℝ} {y : Ω}
    (hp : 0 ≤ p y) (hq : 0 ≤ q y) :
    p y * speculativeAcceptProb p q y = min (p y) (q y) := by
  rw [speculativeAcceptProb_apply]
  split_ifs with hp0
  · simp [hp0, hq]
  · have hppos : 0 < p y := lt_of_le_of_ne hp (Ne.symm hp0)
    rcases le_total (p y) (q y) with hpq | hqp
    · rw [min_eq_left ((one_le_div hppos).2 hpq), mul_one, min_eq_left hpq]
    · rw [min_eq_right ((div_le_one hppos).2 hqp), mul_div_cancel₀ _ hp0, min_eq_right hqp]

variable [Fintype Ω]

/-- Speculative residual rejection mass $1 - \sum_{x \in \Omega} \min(p(x), q(x))$. -/
@[expose] public noncomputable def speculativeResidualMass (p q : Ω → ℝ) : ℝ :=
  1 - ∑ x : Ω, min (p x) (q x)

public lemma speculativeResidualMass_def (p q : Ω → ℝ) :
    speculativeResidualMass p q = 1 - ∑ x : Ω, min (p x) (q x) :=
  rfl

public lemma speculativeResidualMass_apply (p q : Ω → ℝ) :
    speculativeResidualMass p q = 1 - ∑ x : Ω, min (p x) (q x) :=
  rfl

/-- For probability distributions $p$ and $q$, `speculativeResidualMass p q` coincides with the
normalized total variation distance `finTvDist p q`. -/
public lemma speculativeResidualMass_eq_finTvDist {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    speculativeResidualMass p q = finTvDist p q := by
  rw [speculativeResidualMass_apply, finTvDist_apply]
  have hmin : ∀ x : Ω, min (p x) (q x) = (p x + q x - |p x - q x|) / 2 := fun x ↦ by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  simp_rw [hmin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hp.sum_eq_one, hq.sum_eq_one]
  ring

/-- The speculative residual mass of two probability distributions is nonnegative. -/
public lemma speculativeResidualMass_nonneg {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    0 ≤ speculativeResidualMass p q := by
  rw [speculativeResidualMass_eq_finTvDist hp hq]
  exact finTvDist_nonneg p q

/-- When $p$ and $q$ are nonnegative, the speculative residual mass is at most $1$. -/
public lemma speculativeResidualMass_le_one {p q : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    speculativeResidualMass p q ≤ 1 := by
  rw [speculativeResidualMass_apply]
  exact sub_le_self 1 (Finset.sum_nonneg fun x _ ↦ le_min (hp x) (hq x))

/-- For probability distributions $p$ and $q$, the speculative residual mass vanishes if and only if
$p = q$. -/
public lemma speculativeResidualMass_eq_zero_iff {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    speculativeResidualMass p q = 0 ↔ p = q := by
  rw [speculativeResidualMass_eq_finTvDist hp hq, finTvDist_eq_zero_iff]

/-- Normalized residual distribution $(q - \min(p, q)) / (1 - \sum_x \min(p(x), q(x)))$ (taken to
be $q$ when the residual mass vanishes). -/
@[expose] public noncomputable def speculativeResidualDist (p q : Ω → ℝ) (x : Ω) : ℝ :=
  if speculativeResidualMass p q = 0 then q x
  else (q x - min (p x) (q x)) / speculativeResidualMass p q

public lemma speculativeResidualDist_def (p q : Ω → ℝ) :
    speculativeResidualDist p q = fun x ↦
      if speculativeResidualMass p q = 0 then q x
      else (q x - min (p x) (q x)) / speculativeResidualMass p q :=
  rfl

public lemma speculativeResidualDist_apply (p q : Ω → ℝ) (x : Ω) :
    speculativeResidualDist p q x =
      if speculativeResidualMass p q = 0 then q x
      else (q x - min (p x) (q x)) / speculativeResidualMass p q :=
  rfl

/-- Every coordinate of `speculativeResidualDist p q` is nonnegative when $p$ and $q$ are
probability distributions. -/
public lemma speculativeResidualDist_nonneg {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (x : Ω) :
    0 ≤ speculativeResidualDist p q x := by
  rw [speculativeResidualDist_apply]
  split_ifs
  · exact hq.nonneg x
  · exact div_nonneg (sub_nonneg.2 (min_le_right _ _)) (speculativeResidualMass_nonneg hp hq)

/-- Multiplying `speculativeResidualMass p q` by `speculativeResidualDist p q x` recovers
$q(x) - \min(p(x), q(x))$ for every $x \in \Omega$. -/
public lemma speculativeResidualMass_mul_speculativeResidualDist (p : Ω → ℝ) {q : Ω → ℝ}
    (hq : IsProbDist q) (x : Ω) :
    speculativeResidualMass p q * speculativeResidualDist p q x = q x - min (p x) (q x) := by
  rw [speculativeResidualDist_apply]
  split_ifs with h0
  · rw [h0, zero_mul]
    have hsum : ∑ y : Ω, (q y - min (p y) (q y)) = 0 := by
      rw [Finset.sum_sub_distrib, hq.sum_eq_one]
      simpa [speculativeResidualMass_apply] using h0
    have hnonneg : ∀ y ∈ Finset.univ, 0 ≤ q y - min (p y) (q y) := fun y _ ↦
      sub_nonneg.2 (min_le_right (p y) (q y))
    exact ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum x (Finset.mem_univ x)).symm
  · exact mul_div_cancel₀ _ h0

/-- The speculative residual distribution of two probability distributions is a probability
distribution on $\Omega$. -/
public lemma isProbDist_speculativeResidualDist {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    IsProbDist (speculativeResidualDist p q) := by
  rw [isProbDist_iff]
  refine ⟨speculativeResidualDist_nonneg hp hq, ?_⟩
  simp_rw [speculativeResidualDist_apply]
  split_ifs with h0
  · exact hq.sum_eq_one
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, hq.sum_eq_one]
    exact div_self h0

/-- At any state $y$ with $q(y) < p(y)$, the speculative residual distribution assigns mass $0$. -/
public lemma speculativeResidualDist_eq_zero_of_lt {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {y : Ω} (hy : q y < p y) :
    speculativeResidualDist p q y = 0 := by
  have hne : p ≠ q := fun heq ↦ hy.ne (congr_fun heq y).symm
  have hmass : speculativeResidualMass p q ≠ 0 :=
    mt (speculativeResidualMass_eq_zero_iff hp hq).1 hne
  rw [speculativeResidualDist_apply, ite_eq_right hmass, min_eq_right hy.le, sub_self, zero_div]

/-- The overall acceptance probability of single-draft speculative sampling equals
$\sum_{y \in \Omega} \min(p(y), q(y))$. -/
public theorem speculativeAcceptRate_eq_sum_min {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ y : Ω, p y * speculativeAcceptProb p q y = ∑ y : Ω, min (p y) (q y) :=
  Finset.sum_congr rfl fun y _ ↦ mul_speculativeAcceptProb_eq_min (hp.nonneg y) (hq.nonneg y)

/-- The overall acceptance probability of single-draft speculative sampling equals
$1 - d_{\mathrm{TV}}(p, q)$. -/
public theorem speculativeAcceptRate_eq_one_sub_finTvDist {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ y : Ω, p y * speculativeAcceptProb p q y = 1 - finTvDist p q := by
  rw [speculativeAcceptRate_eq_sum_min hp hq, ← speculativeResidualMass_eq_finTvDist hp hq,
    speculativeResidualMass_apply]
  ring

/-- Single-draft speculative sampling achieves acceptance probability $1$ if and only if $p = q$. -/
public theorem speculativeAcceptRate_eq_one_iff {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    (∑ y : Ω, p y * speculativeAcceptProb p q y = 1) ↔ p = q := by
  rw [speculativeAcceptRate_eq_one_sub_finTvDist hp hq, sub_eq_self, finTvDist_eq_zero_iff]

end AcceptanceAndResidual

/-! ### Speculative sampling Markov kernel, maximal coupling optimality, and `PMF` bridge -/

section SpeculativeKernel

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Single-draft speculative sampling Markov transition kernel from proposal $p$ to target $q$. -/
noncomputable def speculativeKernel (p q : Ω → ℝ) (y z : Ω) : ℝ :=
  (if z = y then speculativeAcceptProb p q y else 0) +
    (1 - speculativeAcceptProb p q y) * speculativeResidualDist p q z

lemma speculativeKernel_def (p q : Ω → ℝ) :
    speculativeKernel p q = fun y z ↦
      (if z = y then speculativeAcceptProb p q y else 0) +
        (1 - speculativeAcceptProb p q y) * speculativeResidualDist p q z :=
  rfl

@[simp, grind =]
lemma speculativeKernel_apply (p q : Ω → ℝ) (y z : Ω) :
    speculativeKernel p q y z =
      (if z = y then speculativeAcceptProb p q y else 0) +
        (1 - speculativeAcceptProb p q y) * speculativeResidualDist p q z :=
  rfl

/-- Every entry of `speculativeKernel p q` is nonnegative for probability distributions $p$ and
$q$. -/
lemma speculativeKernel_nonneg {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (y z : Ω) : 0 ≤ speculativeKernel p q y z := by
  rw [speculativeKernel_apply]
  refine add_nonneg ?_ (mul_nonneg (sub_nonneg.2 (speculativeAcceptProb_le_one p q y))
    (speculativeResidualDist_nonneg hp hq z))
  split_ifs
  · exact speculativeAcceptProb_nonneg hp.nonneg hq.nonneg y
  · exact le_rfl

/-- On the diagonal $z = y$, `speculativeKernel p q y y` equals `speculativeAcceptProb p q y`
because a rejected state ($q(y) < p(y)$) receives zero mass under the residual distribution. -/
lemma speculativeKernel_diag_eq_speculativeAcceptProb {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (y : Ω) :
    speculativeKernel p q y y = speculativeAcceptProb p q y := by
  rw [speculativeKernel_apply, ite_eq_left rfl]
  rcases le_or_gt (p y) (q y) with hpq | hqp
  · rw [speculativeAcceptProb_eq_one_of_le (hp.nonneg y) hpq]
    ring
  · rw [speculativeResidualDist_eq_zero_of_lt hp hq hqp]
    ring

/-- Every row of `speculativeKernel p q` is a probability distribution on $\Omega$. -/
lemma isProbDist_speculativeKernel {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (y : Ω) : IsProbDist (speculativeKernel p q y) := by
  have hres := isProbDist_speculativeResidualDist hp hq
  rw [isProbDist_iff]
  refine ⟨speculativeKernel_nonneg hp hq y, ?_⟩
  simp_rw [speculativeKernel_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum, hres.sum_eq_one, mul_one]
  ring

/-- Pushing proposal $p$ forward through `speculativeKernel p q` recovers the target distribution
$q$ identically. -/
theorem sum_mul_speculativeKernel_eq {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (z : Ω) : ∑ y : Ω, p y * speculativeKernel p q y z = q z := by
  have hmul : ∀ y : Ω, p y * speculativeKernel p q y z =
      (if y = z then min (p z) (q z) else 0) +
        (p y - min (p y) (q y)) * speculativeResidualDist p q z := fun y ↦ by
    rw [speculativeKernel_apply, mul_add]
    congr 1
    · by_cases hyz : y = z
      · subst hyz
        simp only [ite_true]
        exact mul_speculativeAcceptProb_eq_min (hp.nonneg y) (hq.nonneg y)
      · simp only [Ne.symm hyz, hyz, ite_false, mul_zero]
    · have hsub : p y * (1 - speculativeAcceptProb p q y) = p y - min (p y) (q y) := by
        rw [mul_sub, mul_one, mul_speculativeAcceptProb_eq_min (hp.nonneg y) (hq.nonneg y)]
      rw [← mul_assoc, hsub]
  simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, Finset.sum_sub_distrib, hp.sum_eq_one]
  rw [← speculativeResidualMass_apply,
    speculativeResidualMass_mul_speculativeResidualDist p hq z, add_sub_cancel]

/-- The diagonal state-retention probability of `speculativeKernel p q` under $p$ equals the
speculative acceptance rate $\sum_{y \in \Omega} p(y)\,\alpha_{p, q}(y)$. -/
theorem sum_diag_speculativeKernel_eq_speculativeAcceptRate {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ y : Ω, p y * speculativeKernel p q y y = ∑ y : Ω, p y * speculativeAcceptProb p q y := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [speculativeKernel_diag_eq_speculativeAcceptProb hp hq y]

omit [DecidableEq Ω] in
/-- Maximal coupling optimality of single-draft speculative sampling: for any Markov transition
kernel $M : \Omega \to \Omega \to \mathbb{R}$ pushing $p$ forward to $q$, the state-retention
probability $\sum_{y \in \Omega} p(y)\,M(y, y)$ is at most the speculative acceptance rate
$\sum_{y \in \Omega} p(y)\,\alpha_{p, q}(y) = 1 - d_{\mathrm{TV}}(p, q)$. -/
theorem sum_diag_le_speculativeAcceptRate {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {M : Ω → Ω → ℝ} (hM_row : ∀ y, IsProbDist (M y))
    (hM_marg : ∀ z, ∑ y : Ω, p y * M y z = q z) :
    ∑ y : Ω, p y * M y y ≤ ∑ y : Ω, p y * speculativeAcceptProb p q y := by
  rw [speculativeAcceptRate_eq_sum_min hp hq]
  refine Finset.sum_le_sum fun y _ ↦ le_min ?_ ?_
  · exact mul_le_of_le_one_right (hp.nonneg y) ((hM_row y).le_one y)
  · rw [← hM_marg y]
    exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hp.nonneg x) ((hM_row x).nonneg y))
      (Finset.mem_univ y)

/-- Monadic `PMF.bind` pushforward of `hp.toPMF` through the speculative sampling kernel rows
recovers `hq.toPMF`. -/
theorem bind_toPMF_speculativeKernel {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    hp.toPMF.bind (fun y ↦ (isProbDist_speculativeKernel hp hq y).toPMF) = hq.toPMF := by
  ext z
  rw [PMF.bind_apply, tsum_fintype]
  simp only [IsProbDist.toPMF_apply]
  have hmul : ∀ y : Ω,
      ENNReal.ofReal (p y) * ENNReal.ofReal (speculativeKernel p q y z) =
        ENNReal.ofReal (p y * speculativeKernel p q y z) := fun y ↦
    (ENNReal.ofReal_mul (hp.nonneg y)).symm
  simp_rw [hmul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
    mul_nonneg (hp.nonneg y) (speculativeKernel_nonneg hp hq y z),
    sum_mul_speculativeKernel_eq hp hq z]

end SpeculativeKernel

/-! ### Nontrivial unit-acceptance and strict-rejection witnesses -/

section Witnesses

/-- Non-uniform positive witness on `Fin 2`: $p = q = (1/4, 3/4)$ achieves speculative acceptance
rate $1$. -/
theorem exists_nontrivial_speculativeAcceptRate_eq_one :
    ∃ (p q : Fin 2 → ℝ), IsProbDist p ∧ IsProbDist q ∧ p 0 ≠ p 1 ∧
      ∑ y : Fin 2, p y * speculativeAcceptProb p q y = 1 := by
  let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num,
      by simp [p]; norm_num⟩
  refine ⟨p, p, hp, hp, by simp [p]; norm_num, (speculativeAcceptRate_eq_one_iff hp hp).2 rfl⟩

/-- Non-uniform negative witness on `Fin 2`: $p = (3/4, 1/4)$ and $q = (1/4, 3/4)$ satisfy $p \ne q$
and achieve speculative acceptance rate $1/2 < 1$. -/
theorem exists_nontrivial_speculativeAcceptRate_lt_one :
    ∃ (p q : Fin 2 → ℝ), IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧
      ∑ y : Fin 2, p y * speculativeAcceptProb p q y = 1 / 2 ∧
      ∑ y : Fin 2, p y * speculativeAcceptProb p q y < 1 := by
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num,
      by simp [p]; norm_num⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num,
      by simp [q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by
    have h0 := congr_fun h 0
    simp [p, q] at h0
    norm_num at h0
  have hrate : ∑ y : Fin 2, p y * speculativeAcceptProb p q y = 1 / 2 := by
    rw [speculativeAcceptRate_eq_sum_min hp hq]
    simp [p, q]
    norm_num
  exact ⟨p, q, hp, hq, hpq, hrate, by linarith⟩

end Witnesses

end ProbabilityTheory
