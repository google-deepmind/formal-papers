module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Countable-State Pure-Jump Stationary Drift, Exponential Moments, and Foster–Lyapunov Bounds

This module develops stationary generator calculus and Lyapunov stability theory for bounded-rate
continuous-time pure-jump Markov kernels on general (typically countable) state spaces:

1. **Bounded jump kernels, pure-jump generators, and global balance**
   (`ProbabilityTheory.countableExitRate`, `ProbabilityTheory.IsBoundedJumpKernel`,
   `ProbabilityTheory.countableJumpGen`, `ProbabilityTheory.IsCountableJumpStationary`):
   off-diagonal jump rate kernels with uniformly bounded exit rates, countable-sum pure-jump
   generators, finite-support reduction, linearity, and global-balance stationary distributions.
2. **Glynn–Zeevi stationary drift identity** (`ProbabilityTheory.summable_mul_abs_countableJumpGen`,
   `ProbabilityTheory.tsum_mul_countableJumpGen_eq_zero`): for any bounded jump kernel $q$ and
   stationary distribution $\pi$, every $\pi$-integrable observable $f$ has $\pi$-integrable
   generator drift $Lf$ with $\sum_x \pi(x) (Lf)(x) = 0$.
3. **Hajek exponential moment bound and polynomial integrability**
   (`ProbabilityTheory.exists_pos_summable_mul_exp_of_lyapunov`,
   `ProbabilityTheory.summable_mul_abs_of_poly_bound_lyapunov`): negative drift outside a bounded
   sublevel set together with two-sided bounded jumps yields an exponential stationary moment
   $\sum_x \pi(x) e^{\theta V(x)} < \infty$ ($\theta > 0$) and stationary integrability of all
   polynomially $V$-bounded observables.
4. **Sharpness of the two-sided jump bound** (`ProbabilityTheory.resetBirthRate`,
   `ProbabilityTheory.resetBirthDist`, `ProbabilityTheory.not_summable_resetBirthDist_mul_id`,
   `ProbabilityTheory.not_summable_resetBirthDist_mul_exp`): a bounded-rate birth-with-reset kernel
   on $\mathbb{N}$ whose linear Lyapunov function $V(n) = n$ has uniform negative drift for
   $n \ge 3$ and one-sided bounded upward jumps $V(y) - V(x) \le 1$, yet infinite stationary first
   and exponential moments.
5. **Foster–Lyapunov stationary existence and irreducible uniqueness**
   (`ProbabilityTheory.exists_isCountableJumpStationary_of_lyapunov`,
   `ProbabilityTheory.IsCountableJumpStationary.pos_of_irreducible`,
   `ProbabilityTheory.existsUnique_isCountableJumpStationary_of_irreducible`): existence of a
   stationary distribution on locally finite graphs under a coercive norm-like Foster–Lyapunov
   inequality via uniformized Cesàro tightness, strict positivity under irreducibility, and
   uniqueness on irreducible state spaces.

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.countableExitRate`, `ProbabilityTheory.IsBoundedJumpKernel`,
  `ProbabilityTheory.countableJumpGen`, `ProbabilityTheory.IsCountableJumpStationary`
* `ProbabilityTheory.summable_mul_abs_countableJumpGen`,
  `ProbabilityTheory.summable_mul_countableJumpGen`,
  `ProbabilityTheory.tsum_mul_countableJumpGen_eq_zero`
* `ProbabilityTheory.exists_pos_summable_mul_exp_of_lyapunov`,
  `ProbabilityTheory.summable_mul_abs_of_poly_bound_lyapunov`
* `ProbabilityTheory.resetBirthRate`, `ProbabilityTheory.resetBirthDist`,
  `ProbabilityTheory.isBoundedJumpKernel_resetBirthRate`,
  `ProbabilityTheory.isCountableJumpStationary_resetBirthRate`,
  `ProbabilityTheory.not_summable_resetBirthDist_mul_id`,
  `ProbabilityTheory.not_summable_resetBirthDist_mul_exp`
* `ProbabilityTheory.exists_isCountableJumpStationary_of_lyapunov`,
  `ProbabilityTheory.IsCountableJumpStationary.pos_of_irreducible`,
  `ProbabilityTheory.existsUnique_isCountableJumpStationary_of_irreducible`,
  `ProbabilityTheory.existsUnique_isCountableJumpStationary_of_lyapunov_of_irreducible`

## Source correspondence

* Literature: P. W. Glynn and A. Zeevi, *IMS Collections* 4 (2008), 63–72; B. Hajek,
  *Adv. in Appl. Probab.* 14 (1982), 502–525; S. P. Meyn and R. L. Tweedie,
  *Markov Chains and Stochastic Stability*, Springer (1993).

## References

* Isaac Grosof, Yige Hong, Mor Harchol-Balter, *Analysis of Markovian Arrivals and Service with
  Applications to Intermittent Overload*, arXiv:2405.04102 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace ProbabilityTheory

/-! ### 1. Bounded jump kernels, pure-jump generators, and stationary distributions -/

section Defs

variable {S : Type*}

/-- Total outgoing jump rate $\sum_{y \in S} q(x, y)$ from state $x$ for a jump rate kernel
$q : S \to S \to \mathbb{R}$. This expression is an actual outgoing rate when the row is
summable; an unsummable row is totalized to zero by Lean's `tsum`. -/
noncomputable def countableExitRate (q : S → S → ℝ) (x : S) : ℝ := ∑' y, q x y

theorem countableExitRate_def (q : S → S → ℝ) :
    countableExitRate q = fun x ↦ ∑' y, q x y := by rfl

@[simp, grind =] theorem countableExitRate_apply (q : S → S → ℝ) (x : S) :
    countableExitRate q x = ∑' y, q x y := by rfl

/-- An off-diagonal jump rate kernel $q : S \to S \to \mathbb{R}$ is uniformly bounded by
$\Lambda \ge 0$ if all jump rates are nonnegative, diagonal self-rates vanish, every row is
summable, and every outgoing exit rate is at most $\Lambda$. -/
structure IsBoundedJumpKernel (q : S → S → ℝ) (Λ : ℝ) : Prop where
  /-- Nonnegativity of the uniform exit-rate bound. -/
  bound_nonneg : 0 ≤ Λ
  /-- Entrywise nonnegativity of transition rates. -/
  nonneg : ∀ x y, 0 ≤ q x y
  /-- Zero diagonal convention for off-diagonal jump rate kernels. -/
  diag_zero : ∀ x, q x x = 0
  /-- Summability of outgoing jump rates from each state. -/
  summable_row : ∀ x, Summable (q x)
  /-- Uniform upper bound on total exit rates. -/
  exitRate_le : ∀ x, countableExitRate q x ≤ Λ

@[simp, grind =] theorem isBoundedJumpKernel_iff (q : S → S → ℝ) (Λ : ℝ) :
    IsBoundedJumpKernel q Λ ↔ 0 ≤ Λ ∧ (∀ x y, 0 ≤ q x y) ∧ (∀ x, q x x = 0) ∧
      (∀ x, Summable (q x)) ∧ ∀ x, countableExitRate q x ≤ Λ :=
  ⟨fun h ↦ ⟨h.bound_nonneg, h.nonneg, h.diag_zero, h.summable_row, h.exitRate_le⟩,
    fun ⟨hΛ, hnn, hdiag, hsum, hex⟩ ↦ ⟨hΛ, hnn, hdiag, hsum, hex⟩⟩

/-- Every outgoing exit rate of a bounded jump kernel is nonnegative. -/
theorem IsBoundedJumpKernel.exitRate_nonneg {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedJumpKernel q Λ) (x : S) : 0 ≤ countableExitRate q x :=
  tsum_nonneg (hq.nonneg x)

/-- Row sum characterization of `ProbabilityTheory.countableExitRate`. -/
theorem IsBoundedJumpKernel.hasSum_exitRate {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedJumpKernel q Λ) (x : S) : HasSum (q x) (countableExitRate q x) :=
  (hq.summable_row x).hasSum

/-- Each individual jump rate is bounded by the outgoing exit rate from its source state. -/
theorem IsBoundedJumpKernel.entry_le_exitRate {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedJumpKernel q Λ) (x y : S) : q x y ≤ countableExitRate q x :=
  (hq.summable_row x).le_tsum y fun z _ ↦ hq.nonneg x z

/-- Each individual jump rate is bounded by the uniform exit-rate bound $\Lambda$. -/
theorem IsBoundedJumpKernel.entry_le {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedJumpKernel q Λ) (x y : S) : q x y ≤ Λ :=
  (hq.entry_le_exitRate x y).trans (hq.exitRate_le x)

/-- Monotonicity of `ProbabilityTheory.IsBoundedJumpKernel` in the uniform upper bound. -/
theorem IsBoundedJumpKernel.mono {q : S → S → ℝ} {Λ Λ' : ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hΛ : Λ ≤ Λ') : IsBoundedJumpKernel q Λ' :=
  ⟨hq.bound_nonneg.trans hΛ, hq.nonneg, hq.diag_zero, hq.summable_row,
    fun x ↦ (hq.exitRate_le x).trans hΛ⟩

/-- Pure-jump Markov generator $(Lf)(x) = \sum_{y \in S} q(x, y)(f(y) - f(x))$ associated with a
jump rate kernel $q : S \to S \to \mathbb{R}$. -/
noncomputable def countableJumpGen (q : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑' y, q x y * (f y - f x)

theorem countableJumpGen_def (q : S → S → ℝ) (f : S → ℝ) :
    countableJumpGen q f = fun x ↦ ∑' y, q x y * (f y - f x) := by rfl

@[simp, grind =] theorem countableJumpGen_apply (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    countableJumpGen q f x = ∑' y, q x y * (f y - f x) := by rfl

/-- `ProbabilityTheory.countableJumpGen` annihilates constant observables. -/
theorem countableJumpGen_const (q : S → S → ℝ) (c : ℝ) (x : S) :
    countableJumpGen q (fun _ ↦ c) x = 0 := by simp

/-- Adding a constant to an observable leaves `ProbabilityTheory.countableJumpGen` unchanged. -/
theorem countableJumpGen_add_const (q : S → S → ℝ) (f : S → ℝ) (c : ℝ) (x : S) :
    countableJumpGen q (fun y ↦ f y + c) x = countableJumpGen q f x := by
  simp [add_sub_add_right_eq_sub]

/-- When all outgoing jumps from $x$ lie in a finite set $s$, `ProbabilityTheory.countableJumpGen`
reduces to a finite sum over $s$. -/
theorem countableJumpGen_eq_sum (q : S → S → ℝ) (f : S → ℝ) (x : S) (s : Finset S)
    (hs : ∀ y ∉ s, q x y = 0) :
    countableJumpGen q f x = ∑ y ∈ s, q x y * (f y - f x) := by
  rw [countableJumpGen_apply]
  exact tsum_eq_sum fun y hy ↦ by simp [hs y hy]

/-- Scalar homogeneity of `ProbabilityTheory.countableJumpGen`. -/
theorem countableJumpGen_smul (q : S → S → ℝ) (c : ℝ) (f : S → ℝ) (x : S) :
    countableJumpGen q (fun y ↦ c * f y) x = c * countableJumpGen q f x := by
  simp only [countableJumpGen_apply, ← mul_sub, ← tsum_mul_left]
  congr 1; ext y; ring

/-- Negation equivariance of `ProbabilityTheory.countableJumpGen`. -/
theorem countableJumpGen_neg (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    countableJumpGen q (fun y ↦ -f y) x = -countableJumpGen q f x := by
  simpa using countableJumpGen_smul q (-1) f x

/-- Pointwise additivity of `ProbabilityTheory.countableJumpGen` under row summability. -/
theorem countableJumpGen_add {q : S → S → ℝ} {f g : S → ℝ} {x : S}
    (hf : Summable (fun y ↦ q x y * (f y - f x)))
    (hg : Summable (fun y ↦ q x y * (g y - g x))) :
    countableJumpGen q (fun y ↦ f y + g y) x = countableJumpGen q f x + countableJumpGen q g x := by
  simp only [countableJumpGen_apply, ← hf.tsum_add hg]
  congr 1; ext y; ring

/-- Pointwise subtractivity of `ProbabilityTheory.countableJumpGen` under row summability. -/
theorem countableJumpGen_sub {q : S → S → ℝ} {f g : S → ℝ} {x : S}
    (hf : Summable (fun y ↦ q x y * (f y - f x)))
    (hg : Summable (fun y ↦ q x y * (g y - g x))) :
    countableJumpGen q (fun y ↦ f y - g y) x = countableJumpGen q f x - countableJumpGen q g x := by
  simp only [countableJumpGen_apply, ← hf.tsum_sub hg]
  congr 1; ext y; ring

/-- Every uniformly bounded observable has summable generator increments at each state under a
bounded jump kernel. -/
theorem IsBoundedJumpKernel.summable_mul_sub_of_bdd {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedJumpKernel q Λ) {f : S → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M) (x : S) :
    Summable (fun y ↦ q x y * (f y - f x)) := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf x)
  refine Summable.of_norm_bounded ((hq.summable_row x).mul_left (2 * M)) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x y)]
  have hsub : |f y - f x| ≤ 2 * M :=
    (abs_sub (f y) (f x)).trans (by linarith [hf y, hf x])
  nlinarith [hq.nonneg x y]

/-- Global-balance stationarity of a probability mass function $\pi : S \to \mathbb{R}$ for an
off-diagonal jump rate kernel $q : S \to S \to \mathbb{R}$ with finite outgoing rates at
every state, including states of zero stationary mass. Row summability prevents a divergent
outgoing rate from being treated as zero by the totalized infinite sum. -/
structure IsCountableJumpStationary (q : S → S → ℝ) (π : S → ℝ) : Prop where
  /-- Nonnegativity of stationary weights. -/
  nonneg : ∀ x, 0 ≤ π x
  /-- Normalization $\sum_{x \in S} \pi(x) = 1$. -/
  hasSum_one : HasSum π 1
  /-- Outgoing jump rates from every state form a summable row. -/
  summable_row : ∀ y, Summable (q y)
  /-- Global balance: incoming flux into $y$ equals outgoing flux $\pi(y)\sum_z q(y, z)$. -/
  global_balance : ∀ y, HasSum (fun x ↦ π x * q x y) (π y * countableExitRate q y)

@[simp, grind =]
theorem isCountableJumpStationary_iff (q : S → S → ℝ) (π : S → ℝ) :
    IsCountableJumpStationary q π ↔ (∀ x, 0 ≤ π x) ∧ HasSum π 1 ∧
      (∀ y, Summable (q y)) ∧
      ∀ y, HasSum (fun x ↦ π x * q x y) (π y * countableExitRate q y) :=
  ⟨fun h ↦ ⟨h.nonneg, h.hasSum_one, h.summable_row, h.global_balance⟩,
    fun ⟨hnn, h1, hrow, hgb⟩ ↦ ⟨hnn, h1, hrow, hgb⟩⟩

/-- A stationary distribution is summable. -/
theorem IsCountableJumpStationary.summable {q : S → S → ℝ} {π : S → ℝ}
    (hπ : IsCountableJumpStationary q π) : Summable π :=
  hπ.hasSum_one.summable

/-- Total mass identity $\sum_{x \in S} \pi(x) = 1$ for a stationary distribution. -/
theorem IsCountableJumpStationary.tsum_eq_one {q : S → S → ℝ} {π : S → ℝ}
    (hπ : IsCountableJumpStationary q π) : ∑' x, π x = 1 :=
  hπ.hasSum_one.tsum_eq

/-- Every stationary weight is at most $1$. -/
theorem IsCountableJumpStationary.le_one {q : S → S → ℝ} {π : S → ℝ}
    (hπ : IsCountableJumpStationary q π) (x : S) : π x ≤ 1 := by
  rw [← hπ.tsum_eq_one]
  exact hπ.summable.le_tsum x fun z _ ↦ hπ.nonneg z

/-- `tsum` form of global balance at state $y$. -/
theorem IsCountableJumpStationary.tsum_mul_eq {q : S → S → ℝ} {π : S → ℝ}
    (hπ : IsCountableJumpStationary q π) (y : S) :
    ∑' x, π x * q x y = π y * countableExitRate q y :=
  (hπ.global_balance y).tsum_eq

end Defs

/-! ### 2. Glynn–Zeevi stationary drift identity -/

section StationaryDrift

variable {S : Type*}

private lemma summable_prod_source_abs {q : S → S → ℝ} {Λ : ℝ} {π f : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hf : Summable (fun x ↦ π x * |f x|)) :
    Summable (fun p : S × S ↦ π p.1 * q p.1 p.2 * |f p.1|) := by
  refine (summable_prod_of_nonneg fun p ↦ ?_).mpr ⟨fun x ↦ ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (hπ.nonneg p.1) (hq.nonneg p.1 p.2)) (abs_nonneg (f p.1))
  · have hrow : (fun y ↦ π x * q x y * |f x|) = fun y ↦ (π x * |f x|) * q x y := by
      ext y; ring
    rw [hrow]
    exact (hq.summable_row x).mul_left (π x * |f x|)
  · refine Summable.of_nonneg_of_le (fun x ↦ tsum_nonneg fun y ↦
      mul_nonneg (mul_nonneg (hπ.nonneg x) (hq.nonneg x y)) (abs_nonneg (f x))) (fun x ↦ ?_)
      (hf.mul_left Λ)
    have htsum : (∑' y, π x * q x y * |f x|) = (π x * |f x|) * countableExitRate q x := by
      calc
        (∑' y, π x * q x y * |f x|) = ∑' y, (π x * |f x|) * q x y := by
          congr 1; ext y; ring
        _ = (π x * |f x|) * countableExitRate q x := tsum_mul_left
    rw [htsum, mul_comm Λ]
    exact mul_le_mul_of_nonneg_left (hq.exitRate_le x)
      (mul_nonneg (hπ.nonneg x) (abs_nonneg (f x)))

private lemma summable_prod_target_abs {q : S → S → ℝ} {Λ : ℝ} {π f : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hf : Summable (fun x ↦ π x * |f x|)) :
    Summable (fun p : S × S ↦ π p.1 * q p.1 p.2 * |f p.2|) := by
  rw [← (Equiv.prodComm S S).summable_iff]
  refine (summable_prod_of_nonneg fun p ↦ ?_).mpr ⟨fun y ↦ ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (hπ.nonneg p.2) (hq.nonneg p.2 p.1)) (abs_nonneg (f p.1))
  · exact ((hπ.global_balance y).summable).mul_right |f y|
  · refine Summable.of_nonneg_of_le (fun y ↦ tsum_nonneg fun x ↦
      mul_nonneg (mul_nonneg (hπ.nonneg x) (hq.nonneg x y)) (abs_nonneg (f y))) (fun y ↦ ?_)
      (hf.mul_left Λ)
    change (∑' x, π x * q x y * |f y|) ≤ Λ * (π y * |f y|)
    rw [tsum_mul_right, hπ.tsum_mul_eq y]
    have hnn : 0 ≤ π y * |f y| := mul_nonneg (hπ.nonneg y) (abs_nonneg (f y))
    nlinarith [hq.exitRate_le y]

private lemma summable_prod_jump_diff_abs {q : S → S → ℝ} {Λ : ℝ} {π f : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hf : Summable (fun x ↦ π x * |f x|)) :
    Summable (fun p : S × S ↦ |π p.1 * (q p.1 p.2 * (f p.2 - f p.1))|) := by
  have h1 := summable_prod_source_abs hq hπ hf
  have h2 := summable_prod_target_abs hq hπ hf
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) (h2.add h1)
  rw [abs_mul, abs_mul, abs_of_nonneg (hπ.nonneg p.1), abs_of_nonneg (hq.nonneg p.1 p.2)]
  have hsub := abs_sub (f p.2) (f p.1)
  nlinarith [mul_nonneg (hπ.nonneg p.1) (hq.nonneg p.1 p.2)]

/-- Under global balance and bounded exit rates, every $\pi$-integrable observable $f$ has
$\pi$-integrable pure-jump generator $|Lf|$. -/
theorem summable_mul_abs_countableJumpGen {q : S → S → ℝ} {Λ : ℝ} {π f : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hf : Summable (fun x ↦ π x * |f x|)) :
    Summable (fun x ↦ π x * |countableJumpGen q f x|) := by
  have hprod := summable_prod_jump_diff_abs hq hπ hf
  have hpair := (summable_prod_of_nonneg (f := fun p : S × S ↦
    |π p.1 * (q p.1 p.2 * (f p.2 - f p.1))|) fun _ ↦ abs_nonneg _).mp hprod
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (hπ.nonneg x) (abs_nonneg _)) (fun x ↦ ?_) hpair.2
  calc
    π x * |countableJumpGen q f x|
      = |π x * ∑' y, q x y * (f y - f x)| := by
        rw [countableJumpGen_apply, abs_mul, abs_of_nonneg (hπ.nonneg x)]
    _ = |∑' y, π x * (q x y * (f y - f x))| := by rw [tsum_mul_left]
    _ ≤ ∑' y, |π x * (q x y * (f y - f x))| := by
        have hnorm := norm_tsum_le_tsum_norm (f := fun y ↦ π x * (q x y * (f y - f x)))
          (by simpa only [← Real.norm_eq_abs] using hpair.1 x)
        simpa only [Real.norm_eq_abs] using hnorm

/-- Signed summability of $\pi(x)(Lf)(x)$ for any $\pi$-integrable observable $f$. -/
theorem summable_mul_countableJumpGen {q : S → S → ℝ} {Λ : ℝ} {π f : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hf : Summable (fun x ↦ π x * |f x|)) :
    Summable (fun x ↦ π x * countableJumpGen q f x) := by
  refine Summable.of_norm_bounded (summable_mul_abs_countableJumpGen hq hπ hf) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ.nonneg x)]

/-- Glynn–Zeevi stationary drift identity: for a bounded jump kernel $q$ and stationary
distribution $\pi$, every $\pi$-integrable observable $f$ satisfies
$\sum_{x \in S} \pi(x) (Lf)(x) = 0$. -/
theorem tsum_mul_countableJumpGen_eq_zero {q : S → S → ℝ} {Λ : ℝ} {π f : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hf : Summable (fun x ↦ π x * |f x|)) :
    ∑' x, π x * countableJumpGen q f x = 0 := by
  have h1_abs := summable_prod_source_abs hq hπ hf
  have h2_abs := summable_prod_target_abs hq hπ hf
  have h1 : Summable (fun p : S × S ↦ π p.1 * q p.1 p.2 * f p.1) :=
    Summable.of_norm_bounded h1_abs fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hπ.nonneg p.1),
        abs_of_nonneg (hq.nonneg p.1 p.2)]
  have h2 : Summable (fun p : S × S ↦ π p.1 * q p.1 p.2 * f p.2) :=
    Summable.of_norm_bounded h2_abs fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hπ.nonneg p.1),
        abs_of_nonneg (hq.nonneg p.1 p.2)]
  have hdiff : Summable (fun p : S × S ↦ π p.1 * (q p.1 p.2 * (f p.2 - f p.1))) := by
    convert h2.sub h1 using 1; ext p; ring
  have hdiff_row : ∀ x, Summable (fun y ↦ π x * (q x y * (f y - f x))) := fun x ↦ by
    have hpair := (summable_prod_of_nonneg (f := fun p : S × S ↦
      |π p.1 * (q p.1 p.2 * (f p.2 - f p.1))|) fun _ ↦ abs_nonneg _).mp
      (summable_prod_jump_diff_abs hq hπ hf)
    exact Summable.of_norm_bounded (hpair.1 x) fun y ↦ by rw [Real.norm_eq_abs]
  have htsum_gen : (∑' x, π x * countableJumpGen q f x) =
      ∑' p : S × S, π p.1 * (q p.1 p.2 * (f p.2 - f p.1)) := by
    rw [hdiff.tsum_prod' hdiff_row]
    congr 1; ext x; dsimp only
    rw [countableJumpGen_apply, ← tsum_mul_left]
  have htsum_1 : (∑' p : S × S, π p.1 * q p.1 p.2 * f p.1) =
      ∑' z, π z * countableExitRate q z * f z := by
    rw [h1.tsum_prod' fun x ↦ by
      have hrow : (fun y ↦ π x * q x y * f x) = fun y ↦ (π x * f x) * q x y := by ext y; ring
      rw [hrow]; exact (hq.summable_row x).mul_left (π x * f x)]
    congr 1; ext z
    calc
      (∑' y, π z * q z y * f z) = ∑' y, (π z * f z) * q z y := by congr 1; ext y; ring
      _ = (π z * f z) * countableExitRate q z := tsum_mul_left
      _ = π z * countableExitRate q z * f z := by ring
  have htsum_2 : (∑' p : S × S, π p.1 * q p.1 p.2 * f p.2) =
      ∑' z, π z * countableExitRate q z * f z := by
    rw [← (Equiv.prodComm S S).tsum_eq]
    have h2_swap : Summable (fun p : S × S ↦ π p.2 * q p.2 p.1 * f p.1) :=
      (Equiv.prodComm S S).summable_iff.mpr h2
    have hswap_eq : (fun c : S × S ↦
        π ((Equiv.prodComm S S) c).1 * q ((Equiv.prodComm S S) c).1 ((Equiv.prodComm S S) c).2 *
          f ((Equiv.prodComm S S) c).2) = fun p : S × S ↦ π p.2 * q p.2 p.1 * f p.1 := rfl
    rw [hswap_eq, h2_swap.tsum_prod' fun z ↦ ((hπ.global_balance z).summable).mul_right (f z)]
    congr 1; ext z; dsimp only
    rw [tsum_mul_right, hπ.tsum_mul_eq z]
  rw [htsum_gen]
  have heq : (fun p : S × S ↦ π p.1 * (q p.1 p.2 * (f p.2 - f p.1))) =
      fun p : S × S ↦ π p.1 * q p.1 p.2 * f p.2 - π p.1 * q p.1 p.2 * f p.1 := by
    ext p; ring
  rw [heq, h2.tsum_sub h1, htsum_2, htsum_1, sub_self]

end StationaryDrift

/-! ### 3. Hajek exponential moment bound and polynomial integrability -/

section HajekMoment

variable {S : Type*}

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2]

private lemma summable_mul_sub_of_jump_bdd {q : S → S → ℝ} {Λ : ℝ} {V : S → ℝ} {d : ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hjump : ∀ x y, 0 < q x y → |V y - V x| ≤ d) (x : S) :
    Summable (fun y ↦ q x y * (V y - V x)) := by
  refine Summable.of_norm_bounded ((hq.summable_row x).mul_left d) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x y)]
  rcases eq_or_lt_of_le (hq.nonneg x y) with hy0 | hypos
  · rw [← hy0]; simp
  · exact (mul_comm _ _).le.trans' (mul_le_mul_of_nonneg_left (hjump x y hypos) hypos.le)

/-- Hajek exponential stationary moment bound: if a nonnegative Lyapunov function $V$ has uniform
negative pure-jump drift outside $\{V < b\}$ and two-sided bounded jumps $|V(y) - V(x)| \le d$ on
all active transitions $q(x, y) > 0$, then $\sum_{x \in S} \pi(x) e^{\theta V(x)} < \infty$ for
some $\theta > 0$. -/
theorem exists_pos_summable_mul_exp_of_lyapunov {q : S → S → ℝ} {Λ : ℝ} {π V : S → ℝ}
    {b γ d : ℝ} (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hV_nn : ∀ x, 0 ≤ V x) (hb : 0 < b) (hγ : 0 < γ) (hd : 0 < d)
    (hdrift : ∀ x, b ≤ V x → countableJumpGen q V x ≤ -γ)
    (hjump : ∀ x y, 0 < q x y → |V y - V x| ≤ d) :
    ∃ θ > 0, Summable (fun x ↦ π x * Real.exp (θ * V x)) := by
  let Λ₁ : ℝ := Λ + 1
  have hΛ₁_pos : 0 < Λ₁ := by linarith [hq.bound_nonneg]
  have hq₁ : IsBoundedJumpKernel q Λ₁ := hq.mono (by linarith)
  let θ : ℝ := min (1 / d) (γ / (2 * Λ₁ * d ^ 2))
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθd : θ * d ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le).trans_eq (one_div_mul_cancel hd.ne')
  have hθ_quad : θ * Λ₁ * d ^ 2 ≤ γ / 2 := by
    have hle : θ ≤ γ / (2 * Λ₁ * d ^ 2) := min_le_right _ _
    calc
      θ * Λ₁ * d ^ 2 = θ * (Λ₁ * d ^ 2) := by ring
      _ ≤ (γ / (2 * Λ₁ * d ^ 2)) * (Λ₁ * d ^ 2) := by gcongr
      _ = γ / 2 := by field_simp
  refine ⟨θ, hθ_pos, ?_⟩
  let K₀ : ℝ := Λ₁ * Real.exp (θ * (b + d)) + (θ * γ / 2) * Real.exp (θ * b)
  refine summable_of_sum_le (fun x ↦ mul_nonneg (hπ.nonneg x) (Real.exp_pos _).le)
    (c := K₀ / (θ * γ / 2)) fun F ↦ ?_
  let M : ℝ := b + ∑ z ∈ F, V z
  let W : S → ℝ := fun x ↦ Real.exp (θ * min (V x) M)
  have hW_bdd : ∀ x, |W x| ≤ Real.exp (θ * M) := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ_pos.le)
  have hW_int : Summable (fun x ↦ π x * |W x|) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hπ.nonneg x) (abs_nonneg _))
      (fun x ↦ by nlinarith [hπ.nonneg x, hW_bdd x])
      (hπ.summable.mul_left (Real.exp (θ * M)))
  have hzero : ∑' x, π x * countableJumpGen q W x = 0 :=
    tsum_mul_countableJumpGen_eq_zero hq₁ hπ hW_int
  have hpt : ∀ x,
      (if V x ≤ M then (θ * γ / 2) * Real.exp (θ * V x) else 0) ≤
        K₀ - countableJumpGen q W x := by
    intro x
    by_cases hxM : V x ≤ M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxM h]
      by_cases hxb : b ≤ V x
      · have hWx : W x = Real.exp (θ * V x) := by simp [W, min_eq_left hxM]
        have hterm : ∀ y, q x y * (W y - W x) ≤
            Real.exp (θ * V x) * (θ * (q x y * (V y - V x)) + θ ^ 2 * d ^ 2 * q x y) := by
          intro y
          rcases eq_or_lt_of_le (hq₁.nonneg x y) with hy0 | hypos
          · simp [← hy0]
          · have hWy_le : W y ≤ Real.exp (θ * V y) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ_pos.le)
            have hu_abs : |θ * (V y - V x)| ≤ 1 := by
              rw [abs_mul, abs_of_pos hθ_pos]
              exact (mul_le_mul_of_nonneg_left (hjump x y hypos) hθ_pos.le).trans hθd
            have hexp := exp_le_one_add_add_sq hu_abs
            have hratio : Real.exp (θ * V y) =
                Real.exp (θ * V x) * Real.exp (θ * (V y - V x)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hsq : (θ * (V y - V x)) ^ 2 ≤ θ ^ 2 * d ^ 2 := by
              have h2 : (V y - V x) ^ 2 ≤ d ^ 2 :=
                sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hjump x y hypos)
              nlinarith [sq_nonneg θ]
            have hdiff : W y - W x ≤
                Real.exp (θ * V x) * (θ * (V y - V x) + θ ^ 2 * d ^ 2) := by
              calc
                W y - W x ≤ Real.exp (θ * V y) - Real.exp (θ * V x) := by linarith [hWx]
                _ = Real.exp (θ * V x) * (Real.exp (θ * (V y - V x)) - 1) := by
                    rw [hratio]; ring
                _ ≤ Real.exp (θ * V x) * (θ * (V y - V x) + θ ^ 2 * d ^ 2) :=
                    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            calc
              q x y * (W y - W x)
                ≤ q x y * (Real.exp (θ * V x) * (θ * (V y - V x) + θ ^ 2 * d ^ 2)) :=
                  mul_le_mul_of_nonneg_left hdiff hypos.le
              _ = Real.exp (θ * V x) *
                    (θ * (q x y * (V y - V x)) + θ ^ 2 * d ^ 2 * q x y) := by ring
        have hV_sum : Summable (fun y ↦ q x y * (V y - V x)) :=
          summable_mul_sub_of_jump_bdd hq₁ hjump x
        have hrhs_sum : Summable (fun y ↦
            Real.exp (θ * V x) * (θ * (q x y * (V y - V x)) + θ ^ 2 * d ^ 2 * q x y)) :=
          ((hV_sum.mul_left θ).add ((hq₁.summable_row x).mul_left (θ ^ 2 * d ^ 2))).mul_left _
        have hgen_le : countableJumpGen q W x ≤
            Real.exp (θ * V x) * (θ * countableJumpGen q V x +
              θ ^ 2 * d ^ 2 * countableExitRate q x) := by
          rw [countableJumpGen_apply]
          refine ((hq₁.summable_mul_sub_of_bdd hW_bdd x).tsum_le_tsum hterm hrhs_sum).trans ?_
          rw [tsum_mul_left,
            (hV_sum.mul_left θ).tsum_add ((hq₁.summable_row x).mul_left (θ ^ 2 * d ^ 2)),
            tsum_mul_left, tsum_mul_left, ← countableJumpGen_apply, ← countableExitRate_apply]
        have hrate_bound : θ * countableJumpGen q V x + θ ^ 2 * d ^ 2 * countableExitRate q x ≤
            -(θ * γ / 2) := by
          have h1 : θ * countableJumpGen q V x ≤ -θ * γ := by nlinarith [hdrift x hxb]
          have h2 : θ ^ 2 * d ^ 2 * countableExitRate q x ≤ θ * (γ / 2) := by
            calc
              θ ^ 2 * d ^ 2 * countableExitRate q x ≤ θ ^ 2 * d ^ 2 * Λ₁ :=
                mul_le_mul_of_nonneg_left (hq₁.exitRate_le x) (by positivity)
              _ = θ * (θ * Λ₁ * d ^ 2) := by ring
              _ ≤ θ * (γ / 2) := mul_le_mul_of_nonneg_left hθ_quad hθ_pos.le
          linarith
        have hfin_le : countableJumpGen q W x ≤ -(θ * γ / 2) * Real.exp (θ * V x) := by
          calc
            countableJumpGen q W x ≤ Real.exp (θ * V x) * (-(θ * γ / 2)) :=
                hgen_le.trans (mul_le_mul_of_nonneg_left hrate_bound (Real.exp_pos _).le)
            _ = -(θ * γ / 2) * Real.exp (θ * V x) := by ring
        have hK₀_nn : 0 ≤ K₀ := by positivity
        linarith
      · push Not at hxb
        have hterm : ∀ y, q x y * (W y - W x) ≤ q x y * Real.exp (θ * (b + d)) := fun y ↦ by
          rcases eq_or_lt_of_le (hq₁.nonneg x y) with hy0 | hypos
          · simp [← hy0]
          · have hVy : V y ≤ b + d := by linarith [(abs_le.mp (hjump x y hypos)).2]
            have hWy : W y ≤ Real.exp (θ * (b + d)) :=
              Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hVy) hθ_pos.le)
            exact mul_le_mul_of_nonneg_left (by linarith [(Real.exp_pos (θ * min (V x) M)).le])
              hypos.le
        have hgen_le : countableJumpGen q W x ≤ Λ₁ * Real.exp (θ * (b + d)) := by
          rw [countableJumpGen_apply]
          have h1 := (hq₁.summable_mul_sub_of_bdd hW_bdd x).tsum_le_tsum hterm
            ((hq₁.summable_row x).mul_right _)
          rw [tsum_mul_right, ← countableExitRate_apply] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (hq₁.exitRate_le x) (Real.exp_pos _).le)
        have hexp_le : Real.exp (θ * V x) ≤ Real.exp (θ * b) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxb.le hθ_pos.le)
        have hprod_le : (θ * γ / 2) * Real.exp (θ * V x) ≤ (θ * γ / 2) * Real.exp (θ * b) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        dsimp only [K₀]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxM]
      have hWx : W x = Real.exp (θ * M) := by simp [W, min_eq_right (le_of_not_ge hxM)]
      have hgen_nonpos : countableJumpGen q W x ≤ 0 := by
        rw [countableJumpGen_apply]
        refine tsum_nonpos fun y ↦
          mul_nonpos_of_nonneg_of_nonpos (hq₁.nonneg x y) (sub_nonpos.mpr ?_)
        rw [hWx]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ_pos.le)
      have hK₀_nn : 0 ≤ K₀ := by positivity
      linarith
  let g : S → ℝ := fun x ↦ π x * (K₀ - countableJumpGen q W x)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    refine mul_nonneg (hπ.nonneg x) (le_trans ?_ (hpt x))
    split_ifs <;> positivity
  have hs1 : Summable (fun x ↦ π x * K₀) := hπ.summable.mul_right K₀
  have hs2 : Summable (fun x ↦ π x * countableJumpGen q W x) :=
    summable_mul_countableJumpGen hq₁ hπ hW_int
  have hg_sum : Summable g := by convert hs1.sub hs2 using 1; ext x; ring
  have hg_tsum : ∑' x, g x = K₀ := by
    have heq : g = fun x ↦ π x * K₀ - π x * countableJumpGen q W x := by ext x; ring
    rw [heq, hs1.tsum_sub hs2, tsum_mul_right, hπ.tsum_eq_one, hzero]; ring
  have hF_le : (θ * γ / 2) * ∑ x ∈ F, π x * Real.exp (θ * V x) ≤ K₀ := by
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ F, (θ * γ / 2) * (π x * Real.exp (θ * V x)) ≤ ∑ x ∈ F, g x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hxM : V x ≤ M := by
            linarith [Finset.single_le_sum (fun z _ ↦ hV_nn z) hx, hb]
          have h1 := mul_le_mul_of_nonneg_left (hpt x) (hπ.nonneg x)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hxM h] at h1
          linarith
      _ ≤ ∑' x, g x := hg_sum.sum_le_tsum F fun x _ ↦ hg_nn x
      _ = K₀ := hg_tsum
  exact (le_div_iff₀' (by positivity)).mpr hF_le

/-- Under the hypotheses of `ProbabilityTheory.exists_pos_summable_mul_exp_of_lyapunov`, every
observable $f$ satisfying a polynomial growth bound $|f(x)| \le C(1 + V(x)^k)$ is
$\pi$-integrable. -/
theorem summable_mul_abs_of_poly_bound_lyapunov {q : S → S → ℝ} {Λ : ℝ} {π V f : S → ℝ}
    {b γ d C : ℝ} {k : ℕ} (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hV_nn : ∀ x, 0 ≤ V x) (hb : 0 < b) (hγ : 0 < γ) (hd : 0 < d)
    (hdrift : ∀ x, b ≤ V x → countableJumpGen q V x ≤ -γ)
    (hjump : ∀ x y, 0 < q x y → |V y - V x| ≤ d)
    (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C * (1 + V x ^ k)) :
    Summable (fun x ↦ π x * |f x|) := by
  obtain ⟨θ, hθ, hexp⟩ :=
    exists_pos_summable_mul_exp_of_lyapunov hq hπ hV_nn hb hγ hd hdrift hjump
  let A : ℝ := C * (1 + (k.factorial : ℝ) / θ ^ k)
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hπ.nonneg x) (abs_nonneg _))
    (fun x ↦ ?_) (hexp.mul_left A)
  have hθV : 0 ≤ θ * V x := mul_nonneg hθ.le (hV_nn x)
  have hpow : V x ^ k ≤ ((k.factorial : ℝ) / θ ^ k) * Real.exp (θ * V x) := by
    have hfac := Real.pow_div_factorial_le_exp (θ * V x) hθV k
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hfac
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hθ k)]; linarith
  have hfx : |f x| ≤ A * Real.exp (θ * V x) := by
    calc
      |f x| ≤ C * (1 + V x ^ k) := hf x
      _ ≤ C * (Real.exp (θ * V x) + ((k.factorial : ℝ) / θ ^ k) * Real.exp (θ * V x)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.one_le_exp hθV]) hC
      _ = A * Real.exp (θ * V x) := by dsimp only [A]; ring
  calc
    π x * |f x| ≤ π x * (A * Real.exp (θ * V x)) :=
      mul_le_mul_of_nonneg_left hfx (hπ.nonneg x)
    _ = A * (π x * Real.exp (θ * V x)) := by ring

end HajekMoment

/-! ### 4. Sharpness counterexample for one-sided jump bounds -/

section Sharpness

/-- Off-diagonal birth-with-reset jump rate kernel on $\mathbb{N}$: state $0$ jumps to $1$ at rate
$1$, and each state $n \ge 1$ jumps to $n + 1$ at rate $1$ and resets to $0$ at rate
$2 / (n + 1)$. -/
noncomputable def resetBirthRate : ℕ → ℕ → ℝ
  | 0, 1 => 1
  | 0, _ => 0
  | n + 1, 0 => 2 / ((n : ℝ) + 2)
  | n + 1, m => if m = n + 2 then 1 else 0

@[simp, grind =]
theorem resetBirthRate_zero_one : resetBirthRate 0 1 = 1 := by rfl

@[simp, grind =]
theorem resetBirthRate_succ_zero (n : ℕ) :
    resetBirthRate (n + 1) 0 = 2 / ((n : ℝ) + 2) := by rfl

@[simp, grind =]
theorem resetBirthRate_succ_succ (n : ℕ) :
    resetBirthRate (n + 1) (n + 2) = 1 := by
  simp [resetBirthRate]

private lemma resetBirthRate_zero_eq (m : ℕ) :
    resetBirthRate 0 m = if m = 1 then 1 else 0 := by
  rcases m with _ | _ | m <;> simp [resetBirthRate]

private lemma resetBirthRate_succ_eq (n m : ℕ) :
    resetBirthRate (n + 1) m =
      (if m = 0 then 2 / ((n : ℝ) + 2) else 0) + (if m = n + 2 then 1 else 0) := by
  rcases m with _ | m <;> simp [resetBirthRate]

private lemma hasSum_resetBirthRate_zero : HasSum (resetBirthRate 0) 1 := by
  have heq : resetBirthRate 0 = fun m ↦ if m = 1 then (1 : ℝ) else 0 :=
    funext resetBirthRate_zero_eq
  rw [heq]; exact hasSum_ite_eq 1 1

private lemma hasSum_resetBirthRate_succ (n : ℕ) :
    HasSum (resetBirthRate (n + 1)) (2 / ((n : ℝ) + 2) + 1) := by
  have heq : resetBirthRate (n + 1) = fun m ↦
      (if m = 0 then 2 / ((n : ℝ) + 2) else 0) + (if m = n + 2 then (1 : ℝ) else 0) :=
    funext (resetBirthRate_succ_eq n)
  rw [heq]; exact (hasSum_ite_eq 0 _).add (hasSum_ite_eq (n + 2) 1)

/-- Explicit stationary probability mass function
$\pi(n) = 2 / ((n + 2)(n + 3))$ for `ProbabilityTheory.resetBirthRate`. -/
noncomputable def resetBirthDist (n : ℕ) : ℝ :=
  2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))

theorem resetBirthDist_def :
    resetBirthDist = fun n : ℕ ↦ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by rfl

@[simp, grind =]
theorem resetBirthDist_apply (n : ℕ) :
    resetBirthDist n = 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by rfl

/-- `ProbabilityTheory.resetBirthRate` is a bounded jump kernel with uniform exit-rate bound $2$. -/
theorem isBoundedJumpKernel_resetBirthRate : IsBoundedJumpKernel resetBirthRate 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rintro (_ | n) m
    · rw [resetBirthRate_zero_eq]; split_ifs <;> positivity
    · rw [resetBirthRate_succ_eq]; refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  · rintro (_ | n)
    · simp [resetBirthRate_zero_eq]
    · simp [resetBirthRate_succ_eq]
  · rintro (_ | n)
    · exact hasSum_resetBirthRate_zero.summable
    · exact (hasSum_resetBirthRate_succ n).summable
  · rintro (_ | n)
    · rw [countableExitRate_apply, hasSum_resetBirthRate_zero.tsum_eq]; norm_num
    · rw [countableExitRate_apply, (hasSum_resetBirthRate_succ n).tsum_eq]
      have hle : 2 / ((n : ℝ) + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      linarith

private lemma tendsto_const_div_add_atTop (c a : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / ((N : ℝ) + a)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + a) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop a tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop h1

/-- `ProbabilityTheory.resetBirthDist` satisfies global-balance stationarity for
`ProbabilityTheory.resetBirthRate`. -/
theorem isCountableJumpStationary_resetBirthRate :
    IsCountableJumpStationary resetBirthRate resetBirthDist := by
  have hnn : ∀ n, 0 ≤ resetBirthDist n := fun n ↦ by rw [resetBirthDist_apply]; positivity
  refine ⟨hnn, ?_, isBoundedJumpKernel_resetBirthRate.summable_row, ?_⟩
  · rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have htele : ∀ N : ℕ, ∑ n ∈ Finset.range N, resetBirthDist n = 1 - 2 / ((N : ℝ) + 2) := by
      intro N
      have hterm : ∀ n : ℕ, resetBirthDist n =
          2 / ((n : ℝ) + 2) - 2 / (((n + 1 : ℕ) : ℝ) + 2) := fun n ↦ by
        rw [resetBirthDist_apply]; push_cast; field_simp; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun n : ℕ ↦ 2 / ((n : ℝ) + 2)) N]
      norm_num
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub (tendsto_const_div_add_atTop 2 2)
  · intro y
    rcases y with _ | _ | m
    · rw [countableExitRate_apply, hasSum_resetBirthRate_zero.tsum_eq, resetBirthDist_apply]
      have hval : 2 / (((0 : ℕ) : ℝ) + 2) / (((0 : ℕ) : ℝ) + 3) = (1 / 3 : ℝ) := by norm_num
      rw [hasSum_iff_tendsto_nat_of_nonneg fun x ↦
        mul_nonneg (hnn x) (isBoundedJumpKernel_resetBirthRate.nonneg x 0)]
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have htele : ∀ N : ℕ,
          ∑ x ∈ Finset.range (N + 1), resetBirthDist x * resetBirthRate x 0 =
            1 / 3 - 2 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        intro N
        rw [Finset.sum_range_succ']
        have h0 : resetBirthDist 0 * resetBirthRate 0 0 = 0 := by simp [resetBirthRate_zero_eq]
        have hterm : ∀ k : ℕ, resetBirthDist (k + 1) * resetBirthRate (k + 1) 0 =
            2 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) -
              2 / ((((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 3)) := fun k ↦ by
          rw [resetBirthDist_apply, resetBirthRate_succ_zero]; push_cast; field_simp; ring
        simp_rw [hterm, h0, add_zero]
        rw [Finset.sum_range_sub' (fun k : ℕ ↦ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) N]
        norm_num
      simp_rw [htele]
      have hrhs : 2 / (((0 : ℕ) : ℝ) + 2 * (((0 : ℕ) : ℝ) + 3)) = (1 / 3 : ℝ) := by norm_num
      have htarget : (2 / ((((0 : ℕ) : ℝ) + 2) * (((0 : ℕ) : ℝ) + 3))) * 1 = (1 / 3 : ℝ) := by
        norm_num
      rw [htarget]
      have hlim : Filter.Tendsto (fun N : ℕ ↦ 2 / (((N : ℝ) + 2) * ((N : ℝ) + 3)))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun N ↦ by positivity)
          (fun N ↦ (div_le_div_iff_of_pos_left (by norm_num) (by positivity)
            (by positivity)).mpr ?_)
          (tendsto_const_div_add_atTop 2 2)
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      simpa using tendsto_const_nhds.sub hlim
    · rw [countableExitRate_apply, (hasSum_resetBirthRate_succ 0).tsum_eq, resetBirthDist_apply]
      have heq : (fun x ↦ resetBirthDist x * resetBirthRate x 1) =
          fun x ↦ if x = 0 then (1 / 3 : ℝ) else 0 := by
        ext x; rcases x with _ | x
        · simp [resetBirthDist_apply]; norm_num
        · simp [resetBirthRate_succ_eq]
      rw [heq]
      convert hasSum_ite_eq (0 : ℕ) (1 / 3 : ℝ) using 1
      norm_num
    · rw [countableExitRate_apply, (hasSum_resetBirthRate_succ (m + 1)).tsum_eq,
        resetBirthDist_apply]
      have heq : (fun x ↦ resetBirthDist x * resetBirthRate x (m + 2)) =
          fun x ↦ if x = m + 1 then resetBirthDist (m + 1) else 0 := by
        ext x; rcases x with _ | x
        · simp [resetBirthRate_zero_eq]
        · rw [resetBirthRate_succ_eq]
          by_cases hx : x = m
          · subst hx; simp
          · have hxm : m ≠ x := Ne.symm hx
            simp [hx, hxm]
      rw [heq]
      convert hasSum_ite_eq (m + 1) (resetBirthDist (m + 1)) using 1
      rw [resetBirthDist_apply]; push_cast; field_simp; ring

/-- Uniform negative drift $(LV)(n) \le -1/2$ for $V(n) = n$ on $\{n \ge 3\}$ under
`ProbabilityTheory.resetBirthRate`. -/
theorem countableJumpGen_resetBirthRate_id_le {n : ℕ} (hn : 3 ≤ (n : ℝ)) :
    countableJumpGen resetBirthRate (fun k : ℕ ↦ (k : ℝ)) n ≤ -(1 / 2 : ℝ) := by
  rcases n with _ | k
  · norm_num at hn
  · have heq : (fun y : ℕ ↦ resetBirthRate (k + 1) y * ((y : ℝ) - ((k + 1 : ℕ) : ℝ))) =
        fun y : ℕ ↦ (if y = 0 then (2 / ((k : ℝ) + 2)) * (-((k : ℝ) + 1)) else 0) +
          (if y = k + 2 then (1 : ℝ) else 0) := by
      ext y; rw [resetBirthRate_succ_eq]
      by_cases hy0 : y = 0
      · subst hy0; simp
      · by_cases hy2 : y = k + 2
        · subst hy2; simp; norm_num
        · simp [hy0, hy2]
    have hsum : HasSum (fun y : ℕ ↦ resetBirthRate (k + 1) y * ((y : ℝ) - ((k + 1 : ℕ) : ℝ)))
        ((2 / ((k : ℝ) + 2)) * (-((k : ℝ) + 1)) + 1) := by
      rw [heq]; exact (hasSum_ite_eq 0 _).add (hasSum_ite_eq (k + 2) 1)
    rw [countableJumpGen_apply, hsum.tsum_eq]
    push_cast at hn
    have hden : 0 < (k : ℝ) + 2 := by positivity
    rw [le_neg, ← sub_nonneg]
    have halg : -((2 / ((k : ℝ) + 2)) * (-((k : ℝ) + 1)) + 1) - 1 / 2 =
        ((k : ℝ) - 2) / (2 * ((k : ℝ) + 2)) := by field_simp; ring
    rw [halg]
    exact div_nonneg (by linarith) (by positivity)

/-- One-sided upward jump bound $y - x \le 1$ on all active transitions of
`ProbabilityTheory.resetBirthRate`. -/
theorem resetBirthRate_jump_upper_le {x y : ℕ} (hxy : 0 < resetBirthRate x y) :
    (y : ℝ) - (x : ℝ) ≤ 1 := by
  rcases x with _ | k
  · rw [resetBirthRate_zero_eq] at hxy
    split_ifs at hxy with hy
    · subst hy; norm_num
    · linarith
  · rw [resetBirthRate_succ_eq] at hxy
    by_cases hy0 : y = 0
    · subst hy0; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · by_cases hy2 : y = k + 2
      · subst hy2; push_cast; ring_nf; rfl
      · simp [hy0, hy2] at hxy

private lemma exp_sum_harmonic_shift_ge (N : ℕ) :
    ((N : ℝ) + 4) / 4 ≤ Real.exp (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 4)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Real.exp_add]
    have hstep : 1 + 1 / ((N : ℝ) + 4) ≤ Real.exp (1 / ((N : ℝ) + 4)) := by
      linarith [Real.add_one_le_exp (1 / ((N : ℝ) + 4))]
    have hmul : (((N : ℝ) + 4) / 4) * (1 + 1 / ((N : ℝ) + 4)) = (((N + 1 : ℕ) : ℝ) + 4) / 4 := by
      push_cast; field_simp; ring
    rw [← hmul]
    exact mul_le_mul ih hstep (by positivity) (Real.exp_pos _).le

/-- Stationary first moment divergence $\sum_{n=0}^\infty \pi(n) n = \infty$ for
`ProbabilityTheory.resetBirthDist`, showing that one-sided jump bounds cannot replace two-sided
jump bounds. -/
theorem not_summable_resetBirthDist_mul_id :
    ¬ Summable (fun n : ℕ ↦ resetBirthDist n * (n : ℝ)) := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ resetBirthDist (k + 1) * ((k + 1 : ℕ) : ℝ)) :=
    hsum.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  have hdom : ∀ k : ℕ, 1 / ((k : ℝ) + 4) ≤ 2 * (resetBirthDist (k + 1) * ((k + 1 : ℕ) : ℝ)) := by
    intro k
    rw [resetBirthDist_apply]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have hcalc : 2 * (2 / ((k : ℝ) + 1 + 2) / ((k : ℝ) + 1 + 3) * ((k : ℝ) + 1)) * ((k : ℝ) + 4) =
        4 * ((k : ℝ) + 1) / ((k : ℝ) + 3) := by field_simp; ring
    have hcalc2 : 2 * (2 / (((k : ℝ) + 1 + 2) * ((k : ℝ) + 1 + 3)) * ((k : ℝ) + 1)) *
        ((k : ℝ) + 4) = 4 * ((k : ℝ) + 1) / ((k : ℝ) + 3) := by field_simp; ring
    rw [hcalc2, le_div_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hharm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hdom (hshift.mul_left 2)
  let S : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 4)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.exp S)
  have hle : ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 4) ≤ S :=
    hharm.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
  have hexp : ((N : ℝ) + 4) / 4 ≤ Real.exp S :=
    (exp_sum_harmonic_shift_ge N).trans (Real.exp_le_exp.mpr hle)
  linarith

/-- Stationary exponential moment divergence $\sum_{n=0}^\infty \pi(n) e^{\theta n} = \infty$ for
every $\theta > 0$ under `ProbabilityTheory.resetBirthDist`. -/
theorem not_summable_resetBirthDist_mul_exp {θ : ℝ} (hθ : 0 < θ) :
    ¬ Summable (fun n : ℕ ↦ resetBirthDist n * Real.exp (θ * (n : ℝ))) := by
  intro hexp
  refine not_summable_resetBirthDist_mul_id ?_
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by rw [resetBirthDist_apply]; positivity) (Nat.cast_nonneg n))
    (fun n ↦ ?_) (hexp.mul_left θ⁻¹)
  have h1 : θ * (n : ℝ) ≤ Real.exp (θ * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (θ * (n : ℝ))]
  have h2 : (n : ℝ) ≤ θ⁻¹ * Real.exp (θ * (n : ℝ)) := by
    rwa [← le_div_iff₀' hθ, div_eq_inv_mul] at h1
  have hdist : 0 ≤ resetBirthDist n := by rw [resetBirthDist_apply]; positivity
  calc
    resetBirthDist n * (n : ℝ)
      ≤ resetBirthDist n * (θ⁻¹ * Real.exp (θ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 hdist
    _ = θ⁻¹ * (resetBirthDist n * Real.exp (θ * (n : ℝ))) := by ring

end Sharpness

/-! ### 5. Foster–Lyapunov stationary existence and irreducible uniqueness -/

section FosterLyapunov

variable {S : Type*}

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    {l : Filter ℕ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Foster–Lyapunov stationary distribution existence: if a bounded jump kernel $q$ on a nonempty
state space has locally finite outgoing and incoming jump sets and admits a bounded-below function
$U$ whose pure-jump drift satisfies $(LU)(x) \le -\gamma W(x) + C$ ($\gamma > 0$) for a nonnegative
coercive function $W$ with finite sublevel sets, then $q$ admits a stationary distribution. -/
theorem exists_isCountableJumpStationary_of_lyapunov [Nonempty S] {q : S → S → ℝ} {Λ : ℝ}
    {W U : S → ℝ} {γ C : ℝ} (hq : IsBoundedJumpKernel q Λ)
    (hout : ∀ x, {y | 0 < q x y}.Finite) (hin : ∀ y, {x | 0 < q x y}.Finite)
    (hW_nn : ∀ x, 0 ≤ W x) (hW_fin : ∀ R : ℝ, {x | W x ≤ R}.Finite)
    (hU_bdd : ∃ B : ℝ, ∀ x, B ≤ U x) (hγ : 0 < γ)
    (hdrift : ∀ x, countableJumpGen q U x ≤ -γ * W x + C) :
    ∃ π : S → ℝ, IsCountableJumpStationary q π := by
  classical
  obtain ⟨B, hB⟩ := hU_bdd
  let Λ₁ : ℝ := Λ + 1
  have hΛ₁ : 0 < Λ₁ := by linarith [hq.bound_nonneg]
  have hq_le : ∀ x, countableExitRate q x ≤ Λ₁ := fun x ↦ by linarith [hq.exitRate_le x]
  let P : S → S → ℝ := fun x y ↦
    (if x = y then 1 - countableExitRate q x / Λ₁ else 0) + q x y / Λ₁
  have hP_nn : ∀ x y, 0 ≤ P x y := fun x y ↦ by
    refine add_nonneg ?_ (div_nonneg (hq.nonneg x y) hΛ₁.le)
    split_ifs
    · exact sub_nonneg.mpr ((div_le_one hΛ₁).mpr (hq_le x))
    · rfl
  let outSet : S → Finset S := fun x ↦ insert x (hout x).toFinset
  have hq_out : ∀ x y, y ∉ outSet x → q x y = 0 := fun x y hy ↦ by
    have hy' : ¬ 0 < q x y := fun hpos ↦
      hy (Finset.mem_insert_of_mem ((hout x).mem_toFinset.mpr hpos))
    linarith [hq.nonneg x y]
  have hP_out : ∀ x y, y ∉ outSet x → P x y = 0 := fun x y hy ↦ by
    have hne : x ≠ y := fun hxy ↦ hy (hxy ▸ Finset.mem_insert_self x _)
    simp [P, hne, hq_out x y hy]
  have hP_row : ∀ x, ∑ y ∈ outSet x, P x y = 1 := fun x ↦ by
    simp only [P, Finset.sum_add_distrib, ← Finset.sum_div]
    have h1 : (∑ y ∈ outSet x, if x = y then 1 - countableExitRate q x / Λ₁ else 0) =
        1 - countableExitRate q x / Λ₁ := by
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy.symm])
        (fun hx ↦ absurd (Finset.mem_insert_self x _) hx)]
      simp
    have h2 : ∑ y ∈ outSet x, q x y = countableExitRate q x :=
      (tsum_eq_sum (hq_out x)).symm
    rw [h1, h2]; ring
  have hP_drift : ∀ x, (γ / Λ₁) * W x + ∑ y ∈ outSet x, P x y * U y ≤ U x + C / Λ₁ := fun x ↦ by
    have hdiff : (∑ y ∈ outSet x, P x y * U y) - U x =
        (countableJumpGen q U x) / Λ₁ := by
      have hux : U x = ∑ y ∈ outSet x, P x y * U x := by
        rw [← Finset.sum_mul, hP_row x, one_mul]
      calc
        (∑ y ∈ outSet x, P x y * U y) - U x
          = ∑ y ∈ outSet x, P x y * (U y - U x) := by
            conv_lhs => rw [hux]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (∑ y ∈ outSet x, q x y * (U y - U x)) / Λ₁ := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            dsimp only [P]
            by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]; ring
        _ = (countableJumpGen q U x) / Λ₁ := by
            rw [countableJumpGen_eq_sum q U x (outSet x) (hq_out x)]
    have hdr := (div_le_div_iff_of_pos_right hΛ₁).mpr (hdrift x)
    linarith [show (-γ * W x + C) / Λ₁ = -(γ / Λ₁) * W x + C / Λ₁ by ring]
  let inSet : S → Finset S := fun y ↦ insert y (hin y).toFinset
  have hq_in : ∀ x y, x ∉ inSet y → q x y = 0 := fun x y hx ↦ by
    have hx' : ¬ 0 < q x y := fun hpos ↦
      hx (Finset.mem_insert_of_mem ((hin y).mem_toFinset.mpr hpos))
    linarith [hq.nonneg x y]
  have hP_in : ∀ x y, x ∉ inSet y → P x y = 0 := fun x y hx ↦ by
    have hne : x ≠ y := fun hxy ↦ hx (hxy.symm ▸ Finset.mem_insert_self y _)
    simp [P, hne, hq_in x y hx]
  let x₀ : S := Classical.arbitrary S
  let supp : ℕ → Finset S := Nat.rec {x₀} fun _ s ↦ s.biUnion outSet
  let p : ℕ → S → ℝ := Nat.rec (fun y ↦ if y = x₀ then 1 else 0)
    fun n pn y ↦ ∑ x ∈ supp n, pn x * P x y
  have hp_nn : ∀ n y, 0 ≤ p n y := by
    intro n; induction n with
    | zero => intro y; dsimp [p]; split_ifs <;> positivity
    | succ n ih =>
      intro y; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x) (hP_nn x y)
  have hp_out : ∀ n y, y ∉ supp n → p n y = 0 := by
    intro n; induction n with
    | zero => intro y hy; simpa [p, supp] using hy
    | succ n _ =>
      intro y hy
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hyx : y ∉ outSet x := fun hyo ↦ hy (Finset.mem_biUnion.mpr ⟨x, hx, hyo⟩)
      simp [hP_out x y hyx]
  have hp_sum : ∀ n, ∑ y ∈ supp n, p n y = 1 := by
    intro n; induction n with
    | zero => simp [p, supp]
    | succ n ih =>
      change ∑ y ∈ (supp n).biUnion outSet, ∑ x ∈ supp n, p n x * P x y = 1
      rw [Finset.sum_comm]
      calc
        ∑ x ∈ supp n, ∑ y ∈ (supp n).biUnion outSet, p n x * P x y
          = ∑ x ∈ supp n, p n x * ∑ y ∈ outSet x, P x y := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            exact (Finset.sum_subset (Finset.subset_biUnion_of_mem outSet hx)
              fun y _ hy ↦ hP_out x y hy).symm
        _ = ∑ x ∈ supp n, p n x := by simp_rw [hP_row, mul_one]
        _ = 1 := ih
  have hp_le_one : ∀ n y, p n y ≤ 1 := fun n y ↦ by
    by_cases hy : y ∈ supp n
    · exact (Finset.single_le_sum (fun z _ ↦ hp_nn n z) hy).trans_eq (hp_sum n)
    · rw [hp_out n y hy]; norm_num
  have hp_step_in : ∀ n y, p (n + 1) y = ∑ x ∈ inSet y, p n x * P x y := fun n y ↦ by
    change ∑ x ∈ supp n, p n x * P x y = ∑ x ∈ inSet y, p n x * P x y
    have h1 : ∑ x ∈ supp n, p n x * P x y = ∑ x ∈ supp n ∪ inSet y, p n x * P x y :=
      Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by simp [hp_out n x hx]
    have h2 : ∑ x ∈ inSet y, p n x * P x y = ∑ x ∈ supp n ∪ inSet y, p n x * P x y :=
      Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by simp [hP_in x y hx]
    exact h1.trans h2.symm
  let uSeq : ℕ → ℝ := fun n ↦ ∑ x ∈ supp n, p n x * U x
  have hu_step : ∀ n, (γ / Λ₁) * (∑ x ∈ supp n, p n x * W x) + uSeq (n + 1) ≤
      uSeq n + C / Λ₁ := fun n ↦ by
    have hu_succ : uSeq (n + 1) = ∑ x ∈ supp n, p n x * ∑ y ∈ outSet x, P x y * U y := by
      dsimp only [uSeq]
      change ∑ y ∈ (supp n).biUnion outSet, (∑ x ∈ supp n, p n x * P x y) * U y = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact (Finset.sum_subset (Finset.subset_biUnion_of_mem outSet hx)
        fun y _ hy ↦ by simp [hP_out x y hy]).symm
    rw [hu_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      ∑ x ∈ supp n, ((γ / Λ₁) * (p n x * W x) + p n x * ∑ y ∈ outSet x, P x y * U y)
        = ∑ x ∈ supp n, p n x * ((γ / Λ₁) * W x + ∑ y ∈ outSet x, P x y * U y) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x ∈ supp n, p n x * (U x + C / Λ₁) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hP_drift x) (hp_nn n x)
      _ = uSeq n + (∑ x ∈ supp n, p n x) * (C / Λ₁) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ = uSeq n + C / Λ₁ := by rw [hp_sum n, one_mul]
  have hu_tele : ∀ N, (γ / Λ₁) * ∑ n ∈ Finset.range N, (∑ x ∈ supp n, p n x * W x) ≤
      uSeq 0 - B + (N : ℝ) * (C / Λ₁) := by
    intro N
    have hsum_step : (γ / Λ₁) * ∑ n ∈ Finset.range N, (∑ x ∈ supp n, p n x * W x) + uSeq N ≤
        uSeq 0 + (N : ℝ) * (C / Λ₁) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        linarith [hu_step N]
    have huB : B ≤ uSeq N := by
      calc
        B = (∑ x ∈ supp N, p N x) * B := by rw [hp_sum N, one_mul]
        _ = ∑ x ∈ supp N, p N x * B := Finset.sum_mul _ _ _
        _ ≤ ∑ x ∈ supp N, p N x * U x :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hB x) (hp_nn N x)
    linarith
  let μ : ℕ → S → ℝ := fun N y ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, p n y
  let K : ℝ := (|uSeq 0 - B| + |C| / Λ₁) / (γ / Λ₁)
  have hK_nn : 0 ≤ K := by positivity
  have hμ_W_le : ∀ {N : ℕ}, 1 ≤ N → ∀ F : Finset S, ∑ y ∈ F, μ N y * W y ≤ K := by
    intro N hN F
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hF_step : ∀ n, ∑ y ∈ F, p n y * W y ≤ ∑ x ∈ supp n, p n x * W x := fun n ↦ by
      calc
        ∑ y ∈ F, p n y * W y
          ≤ ∑ y ∈ supp n ∪ F, p n y * W y :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
              fun y _ _ ↦ mul_nonneg (hp_nn n y) (hW_nn y)
        _ = ∑ x ∈ supp n, p n x * W x :=
            (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by simp [hp_out n x hx]).symm
    have hsum_μ : ∑ y ∈ F, μ N y * W y ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∑ x ∈ supp n, p n x * W x := by
      dsimp only [μ]
      simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hF_step n) (by positivity)
    have hcoef_pos : 0 < γ / Λ₁ := by positivity
    rw [le_div_iff₀' hcoef_pos]
    calc
      (γ / Λ₁) * ∑ y ∈ F, μ N y * W y
        ≤ (N : ℝ)⁻¹ * ((γ / Λ₁) * ∑ n ∈ Finset.range N, ∑ x ∈ supp n, p n x * W x) := by
          linarith [mul_le_mul_of_nonneg_left hsum_μ hcoef_pos.le]
      _ ≤ (N : ℝ)⁻¹ * (uSeq 0 - B + (N : ℝ) * (C / Λ₁)) :=
          mul_le_mul_of_nonneg_left (hu_tele N) (by positivity)
      _ = (uSeq 0 - B) / (N : ℝ) + C / Λ₁ := by field_simp
      _ ≤ |uSeq 0 - B| + |C| / Λ₁ := by
          have h1 : (uSeq 0 - B) / (N : ℝ) ≤ |uSeq 0 - B| := by
            have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
            calc
              (uSeq 0 - B) / (N : ℝ) ≤ |uSeq 0 - B| / (N : ℝ) :=
                div_le_div_of_nonneg_right (le_abs_self _) hN_pos.le
              _ ≤ |uSeq 0 - B| / 1 :=
                div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hN1
              _ = |uSeq 0 - B| := div_one _
          have h2 : C / Λ₁ ≤ |C| / Λ₁ := div_le_div_of_nonneg_right (le_abs_self C) hΛ₁.le
          linarith
  have hμ_tight : ∀ {R : ℝ}, 0 < R → ∀ {N : ℕ}, 1 ≤ N →
      1 - K / R ≤ ∑ y ∈ (hW_fin R).toFinset, μ N y := by
    intro R hR N hN
    let FR : Finset S := (hW_fin R).toFinset
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hp_tail : ∀ n, 1 - ∑ y ∈ FR, p n y ≤ (∑ y ∈ supp n \ FR, p n y * W y) / R := fun n ↦ by
      have hpart : 1 - ∑ y ∈ FR, p n y ≤ ∑ y ∈ supp n \ FR, p n y := by
        have hsub := Finset.sum_sdiff (f := p n) (Finset.inter_subset_left : supp n ∩ FR ⊆ supp n)
        rw [Finset.sdiff_inter_self_left] at hsub
        have hinter : ∑ y ∈ supp n ∩ FR, p n y ≤ ∑ y ∈ FR, p n y :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ ↦ hp_nn n y
        linarith [hp_sum n]
      refine hpart.trans ((le_div_iff₀ hR).mpr ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hyR : R ≤ W y := by
        have hnot : y ∉ FR := (Finset.mem_sdiff.mp hy).2
        have hnot' : ¬ W y ≤ R := fun hle ↦ hnot ((hW_fin R).mem_toFinset.mpr hle)
        linarith
      exact mul_le_mul_of_nonneg_left hyR (hp_nn n y)
    have havg : 1 - ∑ y ∈ FR, μ N y ≤
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∑ y ∈ supp n \ FR, p n y * W y) / R := by
      have h1 : 1 - ∑ y ∈ FR, μ N y = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (1 - ∑ y ∈ FR, p n y) := by
        dsimp only [μ]
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        field_simp
      rw [h1, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun n _ ↦ hp_tail n
    have hW_tot : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∑ y ∈ supp n \ FR, p n y * W y ≤ K := by
      let Fall : Finset S := (Finset.range N).biUnion supp
      calc
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∑ y ∈ supp n \ FR, p n y * W y
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∑ y ∈ Fall, p n y * W y := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_) (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem supp hn))
              fun y _ _ ↦ mul_nonneg (hp_nn n y) (hW_nn y)
        _ = ∑ y ∈ Fall, μ N y * W y := by
            dsimp only [μ]
            simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ K := hμ_W_le hN Fall
    linarith [div_le_div_of_nonneg_right hW_tot hR.le]
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hμ_mem : ∀ y : S, ∀ᶠ N in (𝒰 : Filter ℕ), μ N y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    refine h𝒰_le (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ⟨?_, ?_⟩⟩)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ hp_nn n y)
    · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [inv_mul_le_iff₀ hN_pos, mul_one]
      calc
        ∑ n ∈ Finset.range N, p n y ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ hp_le_one n y
        _ = N := by simp
  have hlim_ex : ∀ y : S, ∃ c ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun N ↦ μ N y) (𝒰 : Filter ℕ) (nhds c) := fun y ↦ by
    have hle_prin : ((Ultrafilter.map (fun N ↦ μ N y) 𝒰 : Ultrafilter ℝ) : Filter ℝ) ≤
        Filter.principal (Set.Icc (0 : ℝ) 1) :=
      Filter.le_principal_iff.mpr (hμ_mem y)
    exact isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map (fun N ↦ μ N y) 𝒰) hle_prin
  let π : S → ℝ := fun y ↦ Classical.choose (hlim_ex y)
  have hπ_mem : ∀ y, π y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ (Classical.choose_spec (hlim_ex y)).1
  have hπ_lim : ∀ y, Filter.Tendsto (fun N ↦ μ N y) (𝒰 : Filter ℕ) (nhds (π y)) :=
    fun y ↦ (Classical.choose_spec (hlim_ex y)).2
  have hπ_nn : ∀ y, 0 ≤ π y := fun y ↦ (hπ_mem y).1
  have hπ_sum_le : ∀ F : Finset S, ∑ y ∈ F, π y ≤ 1 := fun F ↦ by
    refine le_of_tendsto (tendsto_sum_finset F fun y _ ↦ hπ_lim y) ?_
    refine h𝒰_le (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [μ]
    rw [← Finset.mul_sum, Finset.sum_comm, inv_mul_le_iff₀ hN_pos, mul_one]
    calc
      ∑ n ∈ Finset.range N, ∑ y ∈ F, p n y
        ≤ ∑ n ∈ Finset.range N, ∑ y ∈ supp n ∪ F, p n y :=
          Finset.sum_le_sum fun n _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun y _ _ ↦ hp_nn n y
      _ = ∑ n ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ hp_out n y hy, hp_sum n]
      _ = N := by simp
  have hπ_summable : Summable π := summable_of_sum_le hπ_nn hπ_sum_le
  have hπ_tsum_one : ∑' y, π y = 1 := by
    refine le_antisymm (hπ_summable.tsum_le_of_sum_le hπ_sum_le) ?_
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (1 - ∑' y, π y) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let R : ℝ := (K + 1) / ε
    have hR : 0 < R := by positivity
    have hFR_ge : 1 - K / R ≤ ∑ y ∈ (hW_fin R).toFinset, π y := by
      refine ge_of_tendsto (tendsto_sum_finset _ fun y _ ↦ hπ_lim y) ?_
      exact h𝒰_le (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hμ_tight hR hN⟩)
    have hFR_le : ∑ y ∈ (hW_fin R).toFinset, π y ≤ ∑' y, π y :=
      hπ_summable.sum_le_tsum _ fun y _ ↦ hπ_nn y
    have hKR : K / R < ε := by
      have h1 : K / R = K * ε / (K + 1) := by dsimp [R]; field_simp
      rw [h1, div_lt_iff₀ (by positivity)]
      linarith
    dsimp [ε] at hKR
    linarith
  have hπ_bal : ∀ y, HasSum (fun x ↦ π x * q x y) (π y * countableExitRate q y) := fun y ↦ by
    have hdiff_lim : Filter.Tendsto (fun N ↦ (∑ x ∈ inSet y, μ N x * P x y) - μ N y)
        (𝒰 : Filter ℕ) (nhds 0) := by
      refine Filter.Tendsto.mono_left ?_ h𝒰_le
      have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa [one_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hinv
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have htele : (∑ x ∈ inSet y, μ N x * P x y) - μ N y =
          (N : ℝ)⁻¹ * (p N y - p 0 y) := by
        dsimp only [μ]
        simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← hp_step_in]
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun n ↦ p n y) N]
      rw [htele, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      have habs : |p N y - p 0 y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hp_nn N y, hp_le_one 0 y], by linarith [hp_le_one N y, hp_nn 0 y]⟩
      exact mul_le_of_le_one_right (inv_pos.mpr hN_pos).le habs
    have hlim_lhs : Filter.Tendsto (fun N ↦ (∑ x ∈ inSet y, μ N x * P x y) - μ N y)
        (𝒰 : Filter ℕ) (nhds ((∑ x ∈ inSet y, π x * P x y) - π y)) :=
      (tendsto_sum_finset (inSet y) fun x _ ↦ (hπ_lim x).mul_const (P x y)).sub (hπ_lim y)
    have hinv_eq : (∑ x ∈ inSet y, π x * P x y) - π y = 0 :=
      tendsto_nhds_unique hlim_lhs hdiff_lim
    have hsum_in : ∑ x ∈ inSet y, π x * q x y = π y * countableExitRate q y := by
      have hexpand : ∑ x ∈ inSet y, π x * P x y =
          π y * (1 - countableExitRate q y / Λ₁) + (∑ x ∈ inSet y, π x * q x y) / Λ₁ := by
        dsimp only [P]
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [hxy])
          (fun hy ↦ absurd (Finset.mem_insert_self y _) hy)]
        simp
      have h1 :
          π y * (1 - countableExitRate q y / Λ₁) + (∑ x ∈ inSet y, π x * q x y) / Λ₁ = π y := by
        linarith
      have h2 : (∑ x ∈ inSet y, π x * q x y) / Λ₁ = π y * countableExitRate q y / Λ₁ := by
        linarith [show π y * (1 - countableExitRate q y / Λ₁) =
          π y - π y * countableExitRate q y / Λ₁ by ring]
      exact (div_left_inj₀ hΛ₁.ne').mp h2
    rw [← hsum_in]
    exact hasSum_sum_of_ne_finset_zero fun x hx ↦ by simp [hq_in x y hx]
  exact ⟨π, hπ_nn, hπ_tsum_one ▸ hπ_summable.hasSum, hq.summable_row, hπ_bal⟩

/-- Every stationary distribution of an irreducible bounded jump kernel assigns strictly positive
mass to every state. -/
theorem IsCountableJumpStationary.pos_of_irreducible {q : S → S → ℝ} {Λ : ℝ} {π : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ : IsCountableJumpStationary q π)
    (hirr : ∀ x y : S, Relation.ReflTransGen (fun u v ↦ 0 < q u v) x y) (x : S) :
    0 < π x := by
  have hstep : ∀ {u v : S}, 0 < π u → 0 < q u v → 0 < π v := by
    intro u v hu huv
    by_contra hv
    have hv0 : π v = 0 := le_antisymm (not_lt.mp hv) (hπ.nonneg v)
    have htsum : ∑' z, π z * q z v = 0 := by rw [hπ.tsum_mul_eq v, hv0, zero_mul]
    have hle : π u * q u v ≤ ∑' z, π z * q z v :=
      (hπ.global_balance v).summable.le_tsum u fun z _ ↦ mul_nonneg (hπ.nonneg z) (hq.nonneg z v)
    linarith [mul_pos hu huv]
  have hpath : ∀ {u v : S}, 0 < π u → Relation.ReflTransGen (fun a b ↦ 0 < q a b) u v →
      0 < π v := by
    intro u v hu huv
    induction huv with
    | refl => exact hu
    | tail _ hbc ih => exact hstep ih hbc
  have hex : ∃ x₀ : S, 0 < π x₀ := by
    by_contra hall
    push Not at hall
    have hzero : π = 0 := funext fun z ↦ le_antisymm (hall z) (hπ.nonneg z)
    have htsum := hπ.tsum_eq_one
    simp [hzero] at htsum
  obtain ⟨x₀, hx₀⟩ := hex
  exact hpath hx₀ (hirr x₀ x)

private lemma global_balance_posPart_sub {q : S → S → ℝ} {Λ : ℝ} {π₁ π₂ : S → ℝ}
    (hq : IsBoundedJumpKernel q Λ) (hπ₁ : IsCountableJumpStationary q π₁)
    (hπ₂ : IsCountableJumpStationary q π₂) (y : S) :
    HasSum (fun x ↦ max (π₁ x - π₂ x) 0 * q x y)
      (max (π₁ y - π₂ y) 0 * countableExitRate q y) := by
  classical
  let Λ₁ : ℝ := Λ + 1
  have hΛ₁ : 0 < Λ₁ := by linarith [hq.bound_nonneg]
  let P : S → S → ℝ := fun x z ↦
    (if x = z then 1 - countableExitRate q x / Λ₁ else 0) + q x z / Λ₁
  have hP_nn : ∀ x z, 0 ≤ P x z := fun x z ↦ by
    refine add_nonneg ?_ (div_nonneg (hq.nonneg x z) hΛ₁.le)
    split_ifs
    · exact sub_nonneg.mpr ((div_le_one hΛ₁).mpr (by linarith [hq.exitRate_le x]))
    · rfl
  have hP_row : ∀ x, HasSum (P x) 1 := fun x ↦ by
    have h1 := hasSum_ite_eq x (1 - countableExitRate q x / Λ₁)
    have h1' : HasSum (fun z ↦ if x = z then 1 - countableExitRate q x / Λ₁ else 0)
        (1 - countableExitRate q x / Λ₁) := by
      refine h1.congr_fun fun z ↦ ?_
      by_cases hxz : x = z <;> simp [hxz, eq_comm]
    have h2 := (hq.hasSum_exitRate x).div_const Λ₁
    convert h1'.add h2 using 1
    ring
  have hP_stat : ∀ {π : S → ℝ}, IsCountableJumpStationary q π → ∀ z,
      HasSum (fun x ↦ π x * P x z) (π z) := by
    intro π hπ z
    have h1 : HasSum (fun x ↦ if x = z then π z * (1 - countableExitRate q z / Λ₁) else 0)
        (π z * (1 - countableExitRate q z / Λ₁)) := hasSum_ite_eq z _
    have h1' : HasSum (fun x ↦ π x * if x = z then 1 - countableExitRate q x / Λ₁ else 0)
        (π z * (1 - countableExitRate q z / Λ₁)) := by
      refine h1.congr_fun fun x ↦ ?_
      split_ifs with hxz <;> subst_vars <;> ring
    have h2 : HasSum (fun x ↦ π x * (q x z / Λ₁)) (π z * countableExitRate q z / Λ₁) := by
      simpa [mul_div_assoc] using (hπ.global_balance z).div_const Λ₁
    convert h1'.add h2 using 1
    · ext x; dsimp only [P]; ring
    · ring
  let u : S → ℝ := fun x ↦ max (π₁ x - π₂ x) 0
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ le_max_right _ _
  have hu_le : ∀ x, u x ≤ π₁ x := fun x ↦ max_le (by linarith [hπ₂.nonneg x]) (hπ₁.nonneg x)
  have hu_sum : Summable u := Summable.of_nonneg_of_le hu_nn hu_le hπ₁.summable
  have hprod : Summable (fun p : S × S ↦ u p.1 * P p.1 p.2) := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hu_nn p.1) (hP_nn p.1 p.2)).mpr
      ⟨fun x ↦ (hP_row x).summable.mul_left (u x), ?_⟩
    have heq : (fun x ↦ ∑' z, u x * P x z) = u := by
      ext x; rw [tsum_mul_left, (hP_row x).tsum_eq, mul_one]
    rwa [heq]
  have hprod_swap : Summable (fun p : S × S ↦ u p.2 * P p.2 p.1) :=
    (Equiv.prodComm S S).summable_iff.mpr hprod
  have hcol_pair := (summable_prod_of_nonneg (f := fun p : S × S ↦ u p.2 * P p.2 p.1)
    fun p ↦ mul_nonneg (hu_nn p.2) (hP_nn p.2 p.1)).mp hprod_swap
  have hu_sub : ∀ z, u z ≤ ∑' x, u x * P x z := fun z ↦ by
    have hdiff : HasSum (fun x ↦ (π₁ x - π₂ x) * P x z) (π₁ z - π₂ z) := by
      simpa [sub_mul] using (hP_stat hπ₁ z).sub (hP_stat hπ₂ z)
    refine max_le ?_ (tsum_nonneg fun x ↦ mul_nonneg (hu_nn x) (hP_nn x z))
    rw [← hdiff.tsum_eq]
    exact hdiff.summable.tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hP_nn x z)) (hcol_pair.1 z)
  have htsum_eq : ∑' z, (∑' x, u x * P x z) = ∑' z, u z := by
    rw [← hprod_swap.tsum_prod' hcol_pair.1]
    have hswap := (Equiv.prodComm S S).tsum_eq (fun p : S × S ↦ u p.1 * P p.1 p.2)
    dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hswap
    rw [hswap, hprod.tsum_prod' fun x ↦ (hP_row x).summable.mul_left (u x)]
    congr 1; ext x; dsimp only; rw [tsum_mul_left, (hP_row x).tsum_eq, mul_one]
  have hu_inv : ∑' x, u x * P x y = u y := by
    have hdiff_sum : Summable (fun z ↦ (∑' x, u x * P x z) - u z) := hcol_pair.2.sub hu_sum
    have hdiff_tsum : ∑' z, ((∑' x, u x * P x z) - u z) = 0 := by
      rw [hcol_pair.2.tsum_sub hu_sum, htsum_eq, sub_self]
    have hle : (∑' x, u x * P x y) - u y ≤ 0 := by
      rw [← hdiff_tsum]
      exact hdiff_sum.le_tsum y fun z _ ↦ sub_nonneg.mpr (hu_sub z)
    linarith [hu_sub y]
  have h1 : HasSum (fun x ↦ u x * if x = y then 1 - countableExitRate q x / Λ₁ else 0)
      (u y * (1 - countableExitRate q y / Λ₁)) := by
    refine (hasSum_ite_eq y (u y * (1 - countableExitRate q y / Λ₁))).congr_fun fun x ↦ ?_
    split_ifs with hxy <;> subst_vars <;> ring
  have h2_sum : Summable (fun x ↦ u x * (q x y / Λ₁)) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hu_nn x) (div_nonneg (hq.nonneg x y) hΛ₁.le))
      (fun x ↦ mul_le_mul_of_nonneg_right (hu_le x) (div_nonneg (hq.nonneg x y) hΛ₁.le))
      (by simpa [mul_div_assoc] using ((hπ₁.global_balance y).div_const Λ₁).summable)
  have htot : HasSum (fun x ↦ u x * P x y)
      (u y * (1 - countableExitRate q y / Λ₁) + ∑' x, u x * (q x y / Λ₁)) := by
    convert h1.add h2_sum.hasSum using 1; ext x; dsimp only [P]; ring
  have hval : u y * (1 - countableExitRate q y / Λ₁) + ∑' x, u x * (q x y / Λ₁) = u y :=
    htot.tsum_eq.symm.trans hu_inv
  have hq_sum : Summable (fun x ↦ u x * q x y) := by
    convert h2_sum.mul_right Λ₁ using 1; ext x; field_simp
  have hq_val : ∑' x, u x * q x y = u y * countableExitRate q y := by
    have hdiv : (∑' x, u x * q x y) / Λ₁ = u y * countableExitRate q y / Λ₁ := by
      have htsum_div : ∑' x, u x * (q x y / Λ₁) = (∑' x, u x * q x y) / Λ₁ := by
        simp_rw [← mul_div_assoc, tsum_div_const]
      linarith [show u y * (1 - countableExitRate q y / Λ₁) =
        u y - u y * countableExitRate q y / Λ₁ by ring]
    exact (div_left_inj₀ hΛ₁.ne').mp hdiv
  exact hq_val ▸ hq_sum.hasSum

/-- On an irreducible state space, any stationary distribution of a bounded jump kernel is unique.
-/
theorem existsUnique_isCountableJumpStationary_of_irreducible {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedJumpKernel q Λ)
    (hirr : ∀ x y : S, Relation.ReflTransGen (fun u v ↦ 0 < q u v) x y)
    (hex : ∃ π : S → ℝ, IsCountableJumpStationary q π) :
    ∃! π : S → ℝ, IsCountableJumpStationary q π := by
  obtain ⟨π₀, hπ₀⟩ := hex
  refine ⟨π₀, hπ₀, fun π hπ ↦ ?_⟩
  by_contra hne
  have hex_ne : ∃ x₀, π x₀ ≠ π₀ x₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex_ne
  let u : S → ℝ := fun x ↦ max (π x - π₀ x) 0
  let v : S → ℝ := fun x ↦ max (π₀ x - π x) 0
  have hu_sum : Summable u := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le (by linarith [hπ₀.nonneg x]) (hπ.nonneg x)) hπ.summable
  have hv_sum : Summable v := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le (by linarith [hπ.nonneg x]) (hπ₀.nonneg x)) hπ₀.summable
  have huv_sub : u - v = π - π₀ := by
    ext x; dsimp [u, v]
    rcases le_total (π x) (π₀ x) with hle | hge
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hZ_eq : ∑' x, u x = ∑' x, v x := by
    have h1 : ∑' x, (u x - v x) = ∑' x, (π x - π₀ x) := congrArg tsum huv_sub
    rw [hu_sum.tsum_sub hv_sum, hπ.summable.tsum_sub hπ₀.summable,
      hπ.tsum_eq_one, hπ₀.tsum_eq_one, sub_self] at h1
    linarith
  let Z : ℝ := ∑' x, u x
  have hZ_pos : 0 < Z := by
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · have hvx : 0 < v x₀ := lt_max_of_lt_left (by linarith)
      have hvZ : v x₀ ≤ ∑' x, v x := hv_sum.le_tsum x₀ fun z _ ↦ le_max_right _ _
      linarith
    · have hux : 0 < u x₀ := lt_max_of_lt_left (by linarith)
      exact hux.trans_le (hu_sum.le_tsum x₀ fun z _ ↦ le_max_right _ _)
  have hu_stat : IsCountableJumpStationary q (fun x ↦ u x / Z) := by
    refine ⟨fun x ↦ div_nonneg (le_max_right _ _) hZ_pos.le, ?_, hq.summable_row, fun y ↦ ?_⟩
    · have h1 := hu_sum.hasSum.div_const Z
      change HasSum (fun x ↦ u x / Z) (Z / Z) at h1
      rwa [div_self hZ_pos.ne'] at h1
    · simpa [div_mul_eq_mul_div] using (global_balance_posPart_sub hq hπ hπ₀ y).div_const Z
  have hv_stat : IsCountableJumpStationary q (fun x ↦ v x / Z) := by
    refine ⟨fun x ↦ div_nonneg (le_max_right _ _) hZ_pos.le, ?_, hq.summable_row, fun y ↦ ?_⟩
    · have h1 := hv_sum.hasSum.div_const Z
      rw [← hZ_eq] at h1
      change HasSum (fun x ↦ v x / Z) (Z / Z) at h1
      rwa [div_self hZ_pos.ne'] at h1
    · simpa [div_mul_eq_mul_div] using (global_balance_posPart_sub hq hπ₀ hπ y).div_const Z
  have hu_pos : 0 < u x₀ := by
    have := hu_stat.pos_of_irreducible hq hirr x₀
    exact (div_pos_iff_of_pos_right hZ_pos).mp this
  have hv_pos : 0 < v x₀ := by
    have := hv_stat.pos_of_irreducible hq hirr x₀
    exact (div_pos_iff_of_pos_right hZ_pos).mp this
  have hlt1 : π₀ x₀ < π x₀ := by
    by_contra hle; push Not at hle
    have : u x₀ = 0 := max_eq_right (by linarith)
    linarith
  have hlt2 : π x₀ < π₀ x₀ := by
    by_contra hle; push Not at hle
    have : v x₀ = 0 := max_eq_right (by linarith)
    linarith
  linarith

/-- Combined Foster–Lyapunov existence and uniqueness for irreducible locally finite bounded jump
kernels. -/
theorem existsUnique_isCountableJumpStationary_of_lyapunov_of_irreducible [Nonempty S]
    {q : S → S → ℝ} {Λ : ℝ} {W U : S → ℝ} {γ C : ℝ} (hq : IsBoundedJumpKernel q Λ)
    (hout : ∀ x, {y | 0 < q x y}.Finite) (hin : ∀ y, {x | 0 < q x y}.Finite)
    (hW_nn : ∀ x, 0 ≤ W x) (hW_fin : ∀ R : ℝ, {x | W x ≤ R}.Finite)
    (hU_bdd : ∃ B : ℝ, ∀ x, B ≤ U x) (hγ : 0 < γ)
    (hdrift : ∀ x, countableJumpGen q U x ≤ -γ * W x + C)
    (hirr : ∀ x y : S, Relation.ReflTransGen (fun u v ↦ 0 < q u v) x y) :
    ∃! π : S → ℝ, IsCountableJumpStationary q π :=
  existsUnique_isCountableJumpStationary_of_irreducible hq hirr
    (exists_isCountableJumpStationary_of_lyapunov hq hout hin hW_nn hW_fin hU_bdd hγ hdrift)

end FosterLyapunov

/-- Every transition rate out of state zero, including destinations other than `1`.
This pointwise equation makes the entire zero row available without unfolding `resetBirthRate`. -/
theorem resetBirthRate_zero_apply (m : ℕ) :
    resetBirthRate 0 m = if m = 1 then 1 else 0 :=
  resetBirthRate_zero_eq m

/-- Every transition rate out of a positive state, including the reset, the birth, and
zero rates to all remaining destinations. -/
theorem resetBirthRate_succ_apply (n m : ℕ) :
    resetBirthRate (n + 1) m =
      (if m = 0 then 2 / ((n : ℝ) + 2) else 0) + (if m = n + 2 then 1 else 0) :=
  resetBirthRate_succ_eq n m

end ProbabilityTheory
