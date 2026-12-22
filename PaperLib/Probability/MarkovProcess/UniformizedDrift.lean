module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import TauCeti.Probability.MarkovChain.Period

import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Uniformizable Countable-State CTMCs: Drift, Foster–Lyapunov, and Steady-State Zero Drift

Reusable, universe-polymorphic theory of uniformizable continuous-time Markov chains (CTMCs) on
countable state spaces:

1. **Exit rates, uniformizability, and the uniformized kernel**: `exitRate`,
   `IsUniformizableRate`, `unifMatrix`, `unifKernel`, Markovity, self-loop aperiodicity, and
   rate-scaling invariance.
2. **CTMC semigroup, kernel, and generator drift**: `ctmcSemigroup`, `ctmcKernel`, `ctmcDrift`,
   and the step-expectation bridge `(unifKernel q Λ)` to `ctmcDrift q V x / Λ`.
3. **Foster–Lyapunov positive recurrence and steady-state zero drift**:
   `isPositiveRecurrent_unifKernel_of_drift`, `existsUnique_invariant_unifKernel_of_drift`,
   `tsum_ctmcDrift_eq_zero_of_invariant`, `tsum_ctmcDrift_eq_zero_of_invariant_of_summable`.

## References

* Weina Wang, Qiaomin Xie, Mor Harchol-Balter, *Zero Queueing for Multi-Server Jobs*,
  arXiv:2011.10521 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Exit rate, uniformizability, and uniformized kernel -/

section ExitRateAndUniformization

variable {S : Type*}

/-- Total outgoing exit rate $d_q(x) = \sum_{y \ne x} q(x, y)$ of a rate kernel $q$ at $x$. -/
def exitRate (q : S → S → ℝ) (x : S) : ℝ := by
  classical exact ∑' y, if y = x then 0 else q x y

/-- Definitional expansion of `ProbabilityTheory.exitRate`. -/
theorem exitRate_def [DecidableEq S] (q : S → S → ℝ) :
    exitRate q = fun x ↦ ∑' y, if y = x then 0 else q x y := by
  ext x; simp only [exitRate]; congr 1; ext y; split_ifs <;> rfl

/-- Pointwise evaluation of `ProbabilityTheory.exitRate`. -/
@[simp, grind =] theorem exitRate_apply [DecidableEq S] (q : S → S → ℝ) (x : S) :
    exitRate q x = ∑' y, if y = x then 0 else q x y := by
  simp only [exitRate]; congr 1; ext y; split_ifs <;> rfl

/-- Indicator representation of `ProbabilityTheory.exitRate` without decidable equality. -/
theorem exitRate_eq_tsum_indicator (q : S → S → ℝ) (x : S) :
    exitRate q x = ∑' y, ({x}ᶜ : Set S).indicator (q x) y := by
  classical rw [exitRate_apply]; exact tsum_congr fun y ↦ by by_cases h : y = x <;> simp [h]

/-- Nonnegativity of `exitRate q x` when $q$ has nonnegative off-diagonal entries. -/
theorem exitRate_nonneg {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (x : S) : 0 ≤ exitRate q x := by
  classical rw [exitRate_apply]
  exact tsum_nonneg fun y ↦ by by_cases h : y = x <;> [simp [h]; simp [h, hq (Ne.symm h)]]

/-- Two rate kernels agreeing off the diagonal have identical exit rates. -/
theorem exitRate_congr_offDiag {q₁ q₂ : S → S → ℝ}
    (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) : exitRate q₁ = exitRate q₂ := by
  classical ext x; simp only [exitRate_apply]
  exact tsum_congr fun y ↦ by by_cases h : y = x <;> [simp [h]; simp [h, hq (Ne.symm h)]]

/-- The zero rate kernel has zero exit rate everywhere. -/
@[simp] theorem exitRate_zero (x : S) : exitRate (0 : S → S → ℝ) x = 0 := by
  classical simp [exitRate_apply]

/-- Scaling a rate kernel scales its exit rate linearly. -/
theorem exitRate_smul (c : ℝ) (q : S → S → ℝ) (x : S) :
    exitRate (c • q) x = c * exitRate q x := by
  classical simp only [exitRate_apply, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun y ↦ by split_ifs <;> simp

/-- Every off-diagonal rate $q(x, y)$ ($y \ne x$) is bounded above by `exitRate q x`. -/
theorem le_exitRate_of_ne {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {x y : S}
    [DecidableEq S] (hs : Summable fun z ↦ if z = x then 0 else q x z) (hyx : y ≠ x) :
    q x y ≤ exitRate q x := by
  rw [exitRate_apply, show q x y = if y = x then 0 else q x y by simp [hyx]]
  exact hs.le_tsum y fun z _ ↦ by by_cases hz : z = x <;> [simp [hz]; simp [hz, hq (Ne.symm hz)]]

/-- A rate kernel $q$ is uniformizable at clock rate $\Lambda > 0$ if $q$ has nonnegative
off-diagonal entries and every state $x$ has summable outgoing rates with `exitRate q x ≤ Λ`. -/
def IsUniformizableRate (q : S → S → ℝ) (Λ : ℝ) : Prop := by
  classical exact 0 < Λ ∧ HasNonnegOffDiag q ∧
    ∀ x, Summable (fun y ↦ if y = x then 0 else q x y) ∧ exitRate q x ≤ Λ

/-- Definitional expansion of `ProbabilityTheory.IsUniformizableRate`. -/
theorem isUniformizableRate_def [DecidableEq S] (q : S → S → ℝ) (Λ : ℝ) :
    IsUniformizableRate q Λ = (0 < Λ ∧ HasNonnegOffDiag q ∧
      ∀ x, Summable (fun y ↦ if y = x then 0 else q x y) ∧ exitRate q x ≤ Λ) := by
  simp only [IsUniformizableRate]
  refine congrArg (0 < Λ ∧ HasNonnegOffDiag q ∧ ·) (propext ?_)
  exact forall_congr' fun x ↦ and_congr_left fun _ ↦ summable_congr fun y ↦ by split_ifs <;> rfl

/-- Characterization of `ProbabilityTheory.IsUniformizableRate`. -/
@[simp, grind =] theorem isUniformizableRate_iff [DecidableEq S] {q : S → S → ℝ} {Λ : ℝ} :
    IsUniformizableRate q Λ ↔ 0 < Λ ∧ HasNonnegOffDiag q ∧
      ∀ x, Summable (fun y ↦ if y = x then 0 else q x y) ∧ exitRate q x ≤ Λ := by
  rw [isUniformizableRate_def]

/-- Positivity of the uniformization rate $\Lambda$. -/
theorem IsUniformizableRate.pos {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) :
    0 < Λ := by classical exact (isUniformizableRate_iff.mp hq).1

/-- Nonzeroness of the uniformization rate $\Lambda$. -/
theorem IsUniformizableRate.ne_zero {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) :
    Λ ≠ 0 := hq.pos.ne'

/-- Off-diagonal nonnegativity of a uniformizable rate kernel. -/
theorem IsUniformizableRate.hasNonnegOffDiag {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) : HasNonnegOffDiag q := by
  classical exact (isUniformizableRate_iff.mp hq).2.1

/-- Pointwise off-diagonal nonnegativity extracted from `IsUniformizableRate`. -/
theorem IsUniformizableRate.offDiag_nonneg {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {x y : S} (hxy : x ≠ y) : 0 ≤ q x y :=
  hq.hasNonnegOffDiag hxy

/-- Summability of outgoing off-diagonal rates at each state $x$. -/
theorem IsUniformizableRate.summable_offDiag [DecidableEq S] {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (x : S) : Summable fun y ↦ if y = x then 0 else q x y :=
  ((isUniformizableRate_iff.mp hq).2.2 x).1

/-- Uniform exit-rate bound `exitRate q x ≤ Λ`. -/
theorem IsUniformizableRate.exitRate_le {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (x : S) : exitRate q x ≤ Λ := by
  classical exact ((isUniformizableRate_iff.mp hq).2.2 x).2

/-- Monotonicity of uniformizability in the clock rate $\Lambda$. -/
theorem IsUniformizableRate.mono {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) : IsUniformizableRate q Λ₂ := by
  classical
  rw [isUniformizableRate_iff]
  exact ⟨hq.pos.trans_le hΛ, hq.hasNonnegOffDiag,
    fun x ↦ ⟨hq.summable_offDiag x, (hq.exitRate_le x).trans hΛ⟩⟩

/-- Uniformizability depends only on the off-diagonal values of $q$. -/
theorem IsUniformizableRate.congr_offDiag {q₁ q₂ : S → S → ℝ} {Λ : ℝ}
    (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) (h1 : IsUniformizableRate q₁ Λ) :
    IsUniformizableRate q₂ Λ := by
  classical
  rw [isUniformizableRate_iff]
  refine ⟨h1.pos, fun x y hxy ↦ (hq hxy).symm ▸ h1.offDiag_nonneg hxy, fun x ↦ ?_⟩
  have hsum : (fun y ↦ if y = x then 0 else q₂ x y) = fun y ↦ if y = x then 0 else q₁ x y := by
    ext y; by_cases h : y = x <;> [simp [h]; simp [h, hq (Ne.symm h)]]
  exact ⟨hsum ▸ h1.summable_offDiag x, by rw [← exitRate_congr_offDiag hq]; exact h1.exitRate_le x⟩

/-- Uniformized discrete-time transition matrix $P_\Lambda(x, y)$ at clock rate $\Lambda$. -/
def unifMatrix (q : S → S → ℝ) (Λ : ℝ) (x y : S) : ℝ := by
  classical exact if y = x then 1 - exitRate q x / Λ else q x y / Λ

/-- Definitional expansion of `ProbabilityTheory.unifMatrix`. -/
theorem unifMatrix_def [DecidableEq S] (q : S → S → ℝ) (Λ : ℝ) :
    unifMatrix q Λ = fun x y ↦ if y = x then 1 - exitRate q x / Λ else q x y / Λ := by
  ext x y; simp only [unifMatrix]; split_ifs <;> rfl

/-- Pointwise evaluation of `ProbabilityTheory.unifMatrix`. -/
@[simp, grind =] theorem unifMatrix_apply [DecidableEq S] (q : S → S → ℝ) (Λ : ℝ) (x y : S) :
    unifMatrix q Λ x y = if y = x then 1 - exitRate q x / Λ else q x y / Λ := by
  simp only [unifMatrix]; split_ifs <;> rfl

/-- Diagonal entry of `unifMatrix`. -/
@[simp, grind =] theorem unifMatrix_diag (q : S → S → ℝ) (Λ : ℝ) (x : S) :
    unifMatrix q Λ x x = 1 - exitRate q x / Λ := by classical simp [unifMatrix_apply]

/-- Off-diagonal entry of `unifMatrix`. -/
@[simp, grind =] theorem unifMatrix_of_ne (q : S → S → ℝ) (Λ : ℝ) {x y : S} (hyx : y ≠ x) :
    unifMatrix q Λ x y = q x y / Λ := by classical simp [unifMatrix_apply, hyx]

/-- Nonnegativity of every entry of `unifMatrix q Λ` when $q$ is $\Lambda$-uniformizable. -/
theorem unifMatrix_nonneg {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) (x y : S) :
    0 ≤ unifMatrix q Λ x y := by
  rcases eq_or_ne y x with rfl | hyx
  · rw [unifMatrix_diag, sub_nonneg, div_le_one hq.pos]; exact hq.exitRate_le y
  · rw [unifMatrix_of_ne q Λ hyx]; exact div_nonneg (hq.offDiag_nonneg (Ne.symm hyx)) hq.pos.le

/-- Summability of every row of `unifMatrix q Λ`. -/
theorem summable_unifMatrix {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) (x : S) :
    Summable (unifMatrix q Λ x) := by
  classical
  refine (((hq.summable_offDiag x).div_const Λ).add
    (hasSum_ite_eq x (1 - exitRate q x / Λ)).summable).congr fun y ↦ ?_
  by_cases hyx : y = x <;> simp [hyx, unifMatrix_apply]

/-- Row sum of `unifMatrix q Λ` equals $1$ at every state $x$. -/
theorem tsum_unifMatrix {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) (x : S) :
    ∑' y, unifMatrix q Λ x y = 1 := by
  classical
  have h1 := (hq.summable_offDiag x).div_const Λ
  have h2 := hasSum_ite_eq x (1 - exitRate q x / Λ)
  have heq : unifMatrix q Λ x = fun y ↦
      (if y = x then 0 else q x y) / Λ + (if y = x then 1 - exitRate q x / Λ else 0) := by
    ext y; by_cases hyx : y = x <;> simp [hyx, unifMatrix_apply]
  rw [heq, h1.tsum_add h2.summable, tsum_div_const, ← exitRate_apply, h2.tsum_eq]; ring

/-- `unifMatrix q Λ` is row-stochastic whenever `IsUniformizableRate q Λ`. -/
theorem isStochasticMatrix_unifMatrix {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) : Kernel.IsStochasticMatrix (unifMatrix q Λ) :=
  ⟨unifMatrix_nonneg hq, fun x ↦ ⟨summable_unifMatrix hq x, tsum_unifMatrix hq x⟩⟩

/-- Strict self-loop positivity at $x$ whenever `exitRate q x < Λ`. -/
theorem unifMatrix_diag_pos {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    {x : S} (hlt : exitRate q x < Λ) : 0 < unifMatrix q Λ x x := by
  rw [unifMatrix_diag, sub_pos, div_lt_one hq.pos]; exact hlt

/-- Lazy convex-combination identity relating `unifMatrix` at clock rates $\Lambda_1, \Lambda_2$.
-/
theorem unifMatrix_scale_eq [DecidableEq S] {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂) (x y : S) :
    unifMatrix q Λ₂ x y =
      (1 - Λ₁ / Λ₂) * (if y = x then 1 else 0) + (Λ₁ / Λ₂) * unifMatrix q Λ₁ x y := by
  rcases eq_or_ne y x with rfl | hyx
  · simp only [unifMatrix_diag, ↓reduceIte, mul_one]; field_simp [hΛ₁.ne', hΛ₂.ne']; ring
  · simp only [unifMatrix_of_ne q _ hyx, hyx, ↓reduceIte, mul_zero, zero_add]
    field_simp [hΛ₁.ne', hΛ₂.ne']

end ExitRateAndUniformization

section UnifKernel

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Uniformized discrete-time transition kernel associated to rate matrix $q$ at clock rate
$\Lambda$. -/
def unifKernel (q : S → S → ℝ) (Λ : ℝ) : Kernel S S :=
  Kernel.transitionKernelOfMatrix (unifMatrix q Λ)

/-- Definitional expansion of `ProbabilityTheory.unifKernel`. -/
theorem unifKernel_def (q : S → S → ℝ) (Λ : ℝ) :
    unifKernel q Λ = Kernel.transitionKernelOfMatrix (unifMatrix q Λ) := by simp only [unifKernel]

/-- `unifKernel q Λ` is a Markov kernel whenever `IsUniformizableRate q Λ`. -/
theorem isMarkovKernel_unifKernel {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ) :
    IsMarkovKernel (unifKernel q Λ) :=
  unifKernel_def q Λ ▸
    Kernel.isMarkovKernel_transitionKernelOfMatrix (isStochasticMatrix_unifMatrix hq)

/-- Singleton transition mass of `unifKernel q Λ` in $\mathbb{R}_{\ge 0}^\infty$. -/
@[simp, grind =] theorem unifKernel_apply_singleton (q : S → S → ℝ) (Λ : ℝ) (x y : S) :
    unifKernel q Λ x {y} = ENNReal.ofReal (unifMatrix q Λ x y) :=
  unifKernel_def q Λ ▸ Kernel.transitionKernelOfMatrix_apply_singleton (unifMatrix q Λ) x y

/-- Real-valued singleton transition probability of `unifKernel q Λ`. -/
theorem unifKernel_apply_singleton_real {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (x y : S) :
    (unifKernel q Λ x).real {y} = unifMatrix q Λ x y := by
  rw [Measure.real_def, unifKernel_apply_singleton,
    ENNReal.toReal_ofReal (unifMatrix_nonneg hq x y)]

/-- Strict self-loop positivity in `unifKernel q Λ` when `exitRate q x < Λ`. -/
theorem unifKernel_apply_singleton_self_pos {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {x : S} (hlt : exitRate q x < Λ) :
    0 < unifKernel q Λ x {x} :=
  (unifKernel_apply_singleton q Λ x x).symm ▸ ENNReal.ofReal_pos.mpr (unifMatrix_diag_pos hq hlt)

/-- A state with `exitRate q x < Λ` has period $1$ under `unifKernel q Λ`. -/
theorem period_unifKernel_eq_one {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    {x : S} (hlt : exitRate q x < Λ) : (unifKernel q Λ).period x = 1 :=
  Kernel.period_eq_one_of_pos_apply (unifKernel_apply_singleton_self_pos hq hlt)

/-- If `exitRate q x < Λ` for every state $x$, then `unifKernel q Λ` is aperiodic. -/
theorem isAperiodic_unifKernel_of_forall_exitRate_lt {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (hlt : ∀ x, exitRate q x < Λ) : (unifKernel q Λ).IsAperiodic :=
  Kernel.isAperiodic_iff.mpr fun x ↦ period_unifKernel_eq_one hq (hlt x)

/-- Doubling the uniformization rate (`2 * Λ`) always yields an aperiodic uniformized kernel. -/
theorem isAperiodic_unifKernel_two_mul {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) : (unifKernel q (2 * Λ)).IsAperiodic :=
  isAperiodic_unifKernel_of_forall_exitRate_lt (hq.mono (by linarith [hq.pos]))
    fun x ↦ (hq.exitRate_le x).trans_lt (by linarith [hq.pos])

/-- For an irreducible uniformized kernel, a single strict slack state `exitRate q x < Λ` implies
global aperiodicity. -/
theorem isAperiodic_unifKernel_of_exists_exitRate_lt {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    (hx : ∃ x, exitRate q x < Λ) : (unifKernel q Λ).IsAperiodic :=
  let ⟨x, hx⟩ := hx; (Kernel.isAperiodic_iff_period_eq_one x).mpr (period_unifKernel_eq_one hq hx)

private lemma reaches_of_offDiag_le {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hq₂ : IsUniformizableRate q Λ₂)
    {x y : S} (h : (unifKernel q Λ₁).Reaches x y) : (unifKernel q Λ₂).Reaches x y := by
  rw [Kernel.reaches_def] at h; obtain ⟨n, hn⟩ := h
  induction n generalizing x y with
  | zero =>
    have hxy : x = y := by_contra fun hne ↦ by
      rw [show ((unifKernel q Λ₁) ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hn
      exact lt_irrefl 0 hn
    subst hxy; exact Kernel.Reaches.refl x
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add_apply_eq_tsum _ 1 n, pow_one] at hn
    obtain ⟨z, hz⟩ : ∃ z, 0 < unifKernel q Λ₁ x {z} * ((unifKernel q Λ₁) ^ n) z {y} := by
      by_contra hall; push Not at hall; simp only [nonpos_iff_eq_zero] at hall
      rw [tsum_eq_zero_iff.mpr hall] at hn; exact lt_irrefl 0 hn
    have hz1 : 0 < unifKernel q Λ₁ x {z} := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hz
    have hzn : 0 < ((unifKernel q Λ₁) ^ n) z {y} :=
      pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hz
    have hxz : (unifKernel q Λ₂).Reaches x z := by
      rcases eq_or_ne z x with rfl | heq; · exact Kernel.Reaches.refl z
      refine Kernel.reaches_of_pos ?_
      rw [unifKernel_apply_singleton, ENNReal.ofReal_pos, unifMatrix_of_ne q Λ₂ heq]
      rw [unifKernel_apply_singleton, ENNReal.ofReal_pos, unifMatrix_of_ne q Λ₁ heq] at hz1
      exact div_pos ((div_pos_iff.mp hz1).elim (·.1) fun h ↦ absurd h.2 hq₁.pos.not_gt) hq₂.pos
    exact hxz.trans (ih hzn)

/-- Reachability for `unifKernel q Λ` is independent of the clock rate $\Lambda_1 \le \Lambda_2$.
-/
theorem reaches_unifKernel_iff_of_le {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) (x y : S) :
    (unifKernel q Λ₁).Reaches x y ↔ (unifKernel q Λ₂).Reaches x y :=
  let hq₂ := hq₁.mono hΛ
  ⟨reaches_of_offDiag_le hq₁ hq₂, reaches_of_offDiag_le hq₂ hq₁⟩

/-- Irreducibility of `unifKernel q Λ` is invariant under scaling the clock rate
$\Lambda_1 \le \Lambda_2$. -/
theorem isIrreducible_unifKernel_iff_of_le {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) :
    (unifKernel q Λ₁).IsIrreducible Measure.count ↔
      (unifKernel q Λ₂).IsIrreducible Measure.count := by
  simp only [Kernel.isIrreducible_count_iff_forall_reaches, reaches_unifKernel_iff_of_le hq₁ hΛ]

private lemma tsum_unifKernel_scale_eq {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) (π : Measure S) (y : S) :
    ∑' x, π {x} * unifKernel q Λ₂ x {y} =
      ENNReal.ofReal (1 - Λ₁ / Λ₂) * π {y} +
        ENNReal.ofReal (Λ₁ / Λ₂) * ∑' x, π {x} * unifKernel q Λ₁ x {y} := by
  classical
  have hΛ₂ : 0 < Λ₂ := hq₁.pos.trans_le hΛ
  have h1r : 0 ≤ 1 - Λ₁ / Λ₂ := sub_nonneg.mpr ((div_le_one hΛ₂).mpr hΛ)
  have hr : 0 ≤ Λ₁ / Λ₂ := div_nonneg hq₁.pos.le hΛ₂.le
  have heq : (fun x ↦ π {x} * unifKernel q Λ₂ x {y}) = fun x ↦
      (if x = y then ENNReal.ofReal (1 - Λ₁ / Λ₂) * π {y} else 0) +
        ENNReal.ofReal (Λ₁ / Λ₂) * (π {x} * unifKernel q Λ₁ x {y}) := by
    ext x
    rw [unifKernel_apply_singleton, unifKernel_apply_singleton, unifMatrix_scale_eq hq₁.pos hΛ₂]
    rcases eq_or_ne x y with rfl | hne
    · have hnn : 0 ≤ Λ₁ / Λ₂ * unifMatrix q Λ₁ x x := mul_nonneg hr (unifMatrix_nonneg hq₁ _ _)
      simp only [↓reduceIte, mul_one, ENNReal.ofReal_add h1r hnn, ENNReal.ofReal_mul hr]; ring
    · simp only [hne, Ne.symm hne, ↓reduceIte, mul_zero, zero_add, ENNReal.ofReal_mul hr]; ring
  rw [heq, CompleteLattice.summable.tsum_add CompleteLattice.summable, tsum_ite_eq,
    ENNReal.tsum_mul_left]

private lemma ofReal_sub_add_div_eq_one {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) :
    ENNReal.ofReal (1 - Λ₁ / Λ₂) + ENNReal.ofReal (Λ₁ / Λ₂) = 1 := by
  have hΛ₂ : 0 < Λ₂ := hΛ₁.trans_le hΛ
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one hΛ₂).mpr hΛ))
    (div_nonneg hΛ₁.le hΛ₂.le), sub_add_cancel, ENNReal.ofReal_one]

/-- Increasing the uniformization clock rate preserves every invariant measure. -/
theorem invariant_unifKernel_of_le {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) {π : Measure S}
    (hπ : (unifKernel q Λ₁).Invariant π) : (unifKernel q Λ₂).Invariant π := by
  rw [Kernel.invariant_iff_singleton] at hπ ⊢; intro y
  rw [tsum_unifKernel_scale_eq hq₁ hΛ π y, hπ y, ← add_mul,
    ofReal_sub_add_div_eq_one hq₁.pos hΛ, one_mul]

/-- Scale invariance of invariant measures across uniformization rates $\Lambda_1 \le \Lambda_2$
for any measure finite on singletons. -/
theorem invariant_unifKernel_iff_of_ne_top {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) {π : Measure S} (hπ_fin : ∀ y, π {y} ≠ ∞) :
    (unifKernel q Λ₁).Invariant π ↔ (unifKernel q Λ₂).Invariant π := by
  refine ⟨invariant_unifKernel_of_le hq₁ hΛ, fun hπ₂ ↦ ?_⟩
  have hΛ₂ : 0 < Λ₂ := hq₁.pos.trans_le hΛ
  rw [Kernel.invariant_iff_singleton] at hπ₂ ⊢; intro y
  have hy := hπ₂ y; rw [tsum_unifKernel_scale_eq hq₁ hΛ π y] at hy
  have hy' : ENNReal.ofReal (1 - Λ₁ / Λ₂) * π {y} +
      ENNReal.ofReal (Λ₁ / Λ₂) * ∑' x, π {x} * unifKernel q Λ₁ x {y} =
      ENNReal.ofReal (1 - Λ₁ / Λ₂) * π {y} + ENNReal.ofReal (Λ₁ / Λ₂) * π {y} := by
    rw [hy, ← add_mul, ofReal_sub_add_div_eq_one hq₁.pos hΛ, one_mul]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (div_pos hq₁.pos hΛ₂)).ne'
    ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hπ_fin y))).mp hy')

/-- Scale invariance of invariant measures across uniformization rates $\Lambda_1 \le \Lambda_2$
for every $\sigma$-finite (in particular, finite or probability) measure $\pi$. -/
theorem invariant_unifKernel_iff {q : S → S → ℝ} {Λ₁ Λ₂ : ℝ}
    (hq₁ : IsUniformizableRate q Λ₁) (hΛ : Λ₁ ≤ Λ₂) {π : Measure S} [SigmaFinite π] :
    (unifKernel q Λ₁).Invariant π ↔ (unifKernel q Λ₂).Invariant π :=
  invariant_unifKernel_iff_of_ne_top hq₁ hΛ fun y ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets π).symm ▸ Set.mem_univ y)
    exact ((measure_mono (Set.singleton_subset_iff.mpr hn)).trans_lt
      (measure_spanningSets_lt_top π n)).ne

end UnifKernel

/-! ### 2. CTMC semigroup, continuous-time kernel, and generator drift -/

section DriftAndSemigroup

variable {S : Type*}

/-- Generator drift $(L_q V)(x) = \sum_y q(x, y)(V(y) - V(x))$ for a rate kernel $q$ and
potential $V : S \to \mathbb{R}$. -/
def ctmcDrift (q : S → S → ℝ) (V : S → ℝ) (x : S) : ℝ := ∑' y, q x y * (V y - V x)

/-- Definitional expansion of `ProbabilityTheory.ctmcDrift`. -/
theorem ctmcDrift_def (q : S → S → ℝ) (V : S → ℝ) :
    ctmcDrift q V = fun x ↦ ∑' y, q x y * (V y - V x) := by ext x; simp only [ctmcDrift]

/-- Pointwise evaluation of `ProbabilityTheory.ctmcDrift`. -/
@[grind =]
theorem ctmcDrift_apply (q : S → S → ℝ) (V : S → ℝ) (x : S) :
    ctmcDrift q V x = ∑' y, q x y * (V y - V x) := by simp only [ctmcDrift]

/-- Generator drift vanishes identically on constant functions. -/
@[simp] theorem ctmcDrift_const (q : S → S → ℝ) (c : ℝ) (x : S) :
    ctmcDrift q (fun _ ↦ c) x = 0 := by simp [ctmcDrift_apply]

/-- Generator drift vanishes on the zero function. -/
@[simp] theorem ctmcDrift_zero (q : S → S → ℝ) (x : S) : ctmcDrift q 0 x = 0 :=
  ctmcDrift_const q 0 x

/-- Generator drift depends only on the off-diagonal values of $q$. -/
theorem ctmcDrift_congr_offDiag {q₁ q₂ : S → S → ℝ}
    (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) (V : S → ℝ) :
    ctmcDrift q₁ V = ctmcDrift q₂ V := by
  ext x; simp only [ctmcDrift_apply]
  exact tsum_congr fun y ↦ by rcases eq_or_ne x y with rfl | hxy <;> [simp; simp [hq hxy]]

/-- Shifting a potential by a constant preserves `ctmcDrift`. -/
theorem ctmcDrift_add_const (q : S → S → ℝ) (V : S → ℝ) (c : ℝ) (x : S) :
    ctmcDrift q (fun y ↦ V y + c) x = ctmcDrift q V x := by
  simp [ctmcDrift_apply, add_sub_add_right_eq_sub]

/-- Subtracting a constant from a potential preserves `ctmcDrift`. -/
theorem ctmcDrift_sub_const (q : S → S → ℝ) (V : S → ℝ) (c : ℝ) (x : S) :
    ctmcDrift q (fun y ↦ V y - c) x = ctmcDrift q V x := by
  simp [ctmcDrift_apply, sub_sub_sub_cancel_right]

/-- Negation equivariance of `ctmcDrift`. -/
theorem ctmcDrift_neg (q : S → S → ℝ) (V : S → ℝ) (x : S) :
    ctmcDrift q (-V) x = -ctmcDrift q V x := by
  simp only [ctmcDrift_apply, Pi.neg_apply, ← tsum_neg]; exact tsum_congr fun y ↦ by ring

/-- Scalar homogeneity of `ctmcDrift`. -/
theorem ctmcDrift_smul (q : S → S → ℝ) (c : ℝ) (V : S → ℝ) (x : S) :
    ctmcDrift q (c • V) x = c * ctmcDrift q V x := by
  simp only [ctmcDrift_apply, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun y ↦ by ring

/-- Additivity of `ctmcDrift` under pointwise summability. -/
theorem ctmcDrift_add {q : S → S → ℝ} {f g : S → ℝ} {x : S}
    (hf : Summable fun y ↦ q x y * (f y - f x))
    (hg : Summable fun y ↦ q x y * (g y - g x)) :
    ctmcDrift q (f + g) x = ctmcDrift q f x + ctmcDrift q g x := by
  simp only [ctmcDrift_apply, Pi.add_apply]
  rw [← hf.tsum_add hg]; exact tsum_congr fun y ↦ by ring

/-- Summability of `q x y * (V y - V x)` under bounded jump increments. -/
theorem summable_ctmcDrift_of_abs_sub_le {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {V : S → ℝ} {vMax : ℝ} {x : S}
    (hv : ∀ y, y ≠ x → 0 < q x y → |V y - V x| ≤ vMax) :
    Summable fun y ↦ q x y * (V y - V x) := by
  classical
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
    ((hq.summable_offDiag x).mul_right (max vMax 0)))
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · simp only [hyx, ↓reduceIte]
    rcases eq_or_lt_of_le (hq.offDiag_nonneg (Ne.symm hyx)) with h0 | hpos
    · rw [← h0, zero_mul, abs_zero, zero_mul]
    · rw [abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left ((hv y hyx hpos).trans (le_max_left vMax 0)) hpos.le

/-- Summability of `q x y * (g y - g x)` for bounded observables under `IsUniformizableRate`. -/
theorem summable_ctmcDrift_of_bdd {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {g : S → ℝ} {C : ℝ} (hbdd : ∀ y, |g y| ≤ C) (x : S) :
    Summable fun y ↦ q x y * (g y - g x) :=
  summable_ctmcDrift_of_abs_sub_le hq (vMax := 2 * C) fun y _ _ ↦ by
    linarith [abs_sub (g y) (g x), hbdd y, hbdd x]

end DriftAndSemigroup

section SemigroupAndKernel

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Continuous-time Markov semigroup $(P_t f)(x)$ of a uniformizable rate kernel $q$ at clock rate
$\Lambda$, realized via the rate-$\Lambda t$ Poisson continuization of `unifKernel q Λ`. -/
def ctmcSemigroup (q : S → S → ℝ) (Λ t : ℝ) (f : S → ℝ) (x : S) : ℝ :=
  poissonSemigroup (unifKernel q Λ) (Λ * t) f x

/-- Definitional expansion of `ProbabilityTheory.ctmcSemigroup`. -/
theorem ctmcSemigroup_def (q : S → S → ℝ) (Λ t : ℝ) (f : S → ℝ) :
    ctmcSemigroup q Λ t f = poissonSemigroup (unifKernel q Λ) (Λ * t) f := by
  ext x; simp only [ctmcSemigroup]

/-- Pointwise evaluation of `ProbabilityTheory.ctmcSemigroup`. -/
@[grind =] theorem ctmcSemigroup_apply (q : S → S → ℝ) (Λ t : ℝ) (f : S → ℝ) (x : S) :
    ctmcSemigroup q Λ t f x = poissonSemigroup (unifKernel q Λ) (Λ * t) f x := by
  simp only [ctmcSemigroup]

/-- At time $t = 0$, `ctmcSemigroup` reduces to evaluation at $x$. -/
@[simp] theorem ctmcSemigroup_zero (q : S → S → ℝ) (Λ : ℝ) (f : S → ℝ) (x : S) :
    ctmcSemigroup q Λ 0 f x = f x := by
  rw [ctmcSemigroup_apply, mul_zero]
  exact poissonSemigroup_zero_time (unifKernel q Λ) Measurable.of_discrete x

/-- Constant functions are fixed by `ctmcSemigroup`. -/
theorem ctmcSemigroup_const {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    (t c : ℝ) (x : S) : ctmcSemigroup q Λ t (fun _ ↦ c) x = c := by
  let _ := isMarkovKernel_unifKernel hq
  rw [ctmcSemigroup_apply]; exact poissonSemigroup_const (unifKernel q Λ) (Λ * t) c x

/-- `ctmcSemigroup` preserves `IsBoundedMeasurable`. -/
theorem isBoundedMeasurable_ctmcSemigroup {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (t : ℝ) {f : S → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (ctmcSemigroup q Λ t f) := by
  let _ := isMarkovKernel_unifKernel hq
  rw [ctmcSemigroup_def]; exact isBoundedMeasurable_poissonSemigroup (unifKernel q Λ) (Λ * t) hf

/-- Chapman–Kolmogorov semigroup identity for `ctmcSemigroup`. -/
theorem ctmcSemigroup_add {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    (s t : ℝ) {f : S → ℝ} (hf : IsBoundedMeasurable f) (x : S) :
    ctmcSemigroup q Λ (s + t) f x = ctmcSemigroup q Λ s (ctmcSemigroup q Λ t f) x := by
  let _ := isMarkovKernel_unifKernel hq
  rw [ctmcSemigroup_apply, mul_add, poissonSemigroup_add (unifKernel q Λ) (Λ * s) (Λ * t) hf x,
    ctmcSemigroup_apply, ctmcSemigroup_def]

/-- Contraction bound $|(P_t f)(x)| \le M$ for $t \ge 0$ when $|f| \le M$. -/
theorem abs_ctmcSemigroup_le {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    {t : ℝ} (ht : 0 ≤ t) {f : S → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : S) :
    |ctmcSemigroup q Λ t f x| ≤ M := by
  let _ := isMarkovKernel_unifKernel hq; rw [ctmcSemigroup_apply]
  exact abs_poissonSemigroup_le (unifKernel q Λ) (mul_nonneg hq.pos.le ht) hfM x

private lemma hasSum_poisson_weights_real (a : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-a) * (a ^ n / (n.factorial : ℝ))) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring

/-- Invariance of integrals along `ctmcSemigroup` under a finite invariant measure $\pi$ of
`unifKernel q Λ`. -/
theorem integral_ctmcSemigroup_eq_of_invariant {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsFiniteMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) (t : ℝ) {f : S → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ x, ctmcSemigroup q Λ t f x ∂π = ∫ x, f x ∂π := by
  let _ := isMarkovKernel_unifKernel hq
  rw [ctmcSemigroup_def, integral_poissonSemigroup (unifKernel q Λ) (Λ * t) hf]
  have hinv (n : ℕ) : ∫ x, (∫ z, f z ∂(((unifKernel q Λ) ^ n) x)) ∂π = ∫ x, f x ∂π :=
    (hπ.pow n).integral_integral hf.integrable_finite
  simp_rw [hinv, tsum_mul_right, ← mul_assoc]
  rw [← tsum_mul_left, (hasSum_poisson_weights_real (Λ * t)).tsum_eq, one_mul]

/-- Continuous-time transition kernel $P_t(x, \cdot) = \sum_{n=0}^\infty e^{-\Lambda t}
\frac{(\Lambda t)^n}{n!} P_\Lambda^n(x, \cdot)$ for $t \ge 0$. -/
def ctmcKernel (q : S → S → ℝ) (Λ t : ℝ) : Kernel S S :=
  Kernel.ofFunOfCountable fun x ↦ Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) •
      (((unifKernel q Λ) ^ n) x)

/-- Definitional expansion of `ProbabilityTheory.ctmcKernel`. -/
theorem ctmcKernel_def (q : S → S → ℝ) (Λ t : ℝ) :
    ctmcKernel q Λ t = Kernel.ofFunOfCountable fun x ↦ Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) •
        (((unifKernel q Λ) ^ n) x) := by simp only [ctmcKernel]

/-- Pointwise measure evaluation of `ProbabilityTheory.ctmcKernel`. -/
@[simp, grind =] theorem ctmcKernel_apply (q : S → S → ℝ) (Λ t : ℝ) (x : S) :
    ctmcKernel q Λ t x = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) •
        (((unifKernel q Λ) ^ n) x) := by rw [ctmcKernel_def]; rfl

/-- Evaluates `ctmcKernel q Λ t x` on any set $A \subseteq S$. -/
theorem ctmcKernel_apply_set (q : S → S → ℝ) (Λ t : ℝ) (x : S) (A : Set S) :
    ctmcKernel q Λ t x A = ∑' n : ℕ,
      ENNReal.ofReal (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) *
        (((unifKernel q Λ) ^ n) x) A := by
  rw [ctmcKernel_apply, Measure.sum_apply _ (Set.to_countable A).measurableSet]
  simp only [smul_apply, smul_eq_mul]

/-- `ctmcKernel q Λ t` is a Markov kernel for every $t \ge 0$ when `IsUniformizableRate q Λ`. -/
theorem isMarkovKernel_ctmcKernel {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    {t : ℝ} (ht : 0 ≤ t) : IsMarkovKernel (ctmcKernel q Λ t) := by
  let _ := isMarkovKernel_unifKernel hq
  refine ⟨fun x ↦ ⟨?_⟩⟩; rw [ctmcKernel_apply_set]
  have hnn (n : ℕ) : 0 ≤ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) :=
    mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg hq.pos.le ht) n) (Nat.cast_nonneg _))
  simp_rw [measure_univ, mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg hnn (hasSum_poisson_weights_real (Λ * t)).summable,
    (hasSum_poisson_weights_real (Λ * t)).tsum_eq, ENNReal.ofReal_one]

/-- Composition formula for `ctmcKernel q Λ t` acting on any measure $\nu$. -/
theorem ctmcKernel_comp_apply (q : S → S → ℝ) (Λ t : ℝ) (ν : Measure S) (A : Set S) :
    ((ctmcKernel q Λ t) ∘ₘ ν) A = ∑' n : ℕ,
      ENNReal.ofReal (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) *
        ((((unifKernel q Λ) ^ n) ∘ₘ ν) A) := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  rw [Measure.bind_apply hA (ctmcKernel q Λ t).aemeasurable]; simp_rw [ctmcKernel_apply_set]
  rw [lintegral_tsum fun _ ↦ (measurable_of_countable _).aemeasurable]
  exact tsum_congr fun n ↦ by
    rw [lintegral_const_mul _ (measurable_of_countable _),
      Measure.bind_apply hA ((unifKernel q Λ) ^ n).aemeasurable]

/-- Integration against `ctmcKernel q Λ t x` equals `ctmcSemigroup q Λ t f x` for bounded
observables and $t \ge 0$. -/
theorem integral_ctmcKernel_eq_ctmcSemigroup {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {t : ℝ} (ht : 0 ≤ t) {f : S → ℝ} {M : ℝ}
    (hfM : ∀ y, |f y| ≤ M) (x : S) :
    ∫ y, f y ∂(ctmcKernel q Λ t x) = ctmcSemigroup q Λ t f x := by
  let _ := isMarkovKernel_unifKernel hq; let _ := isMarkovKernel_ctmcKernel hq ht
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))
  have hw_nn (n : ℕ) : 0 ≤ w n := mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (pow_nonneg (mul_nonneg hq.pos.le ht) n) (Nat.cast_nonneg _))
  have hf_bm : IsBoundedMeasurable f := ⟨Measurable.of_discrete, M, hfM⟩
  have hSum_norm :
      Summable fun n ↦ ∫ y, ‖f y‖ ∂(ENNReal.ofReal (w n) • (((unifKernel q Λ) ^ n) x)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hasSum_poisson_weights_real (Λ * t)).summable.mul_right M)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn n), smul_eq_mul]
    have hle : ∫ y, ‖f y‖ ∂(((unifKernel q Λ) ^ n) x) ≤ M :=
      (integral_mono hf_bm.integrable_finite.norm (integrable_const M) fun y ↦ by
        simpa [Real.norm_eq_abs] using hfM y).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hle (hw_nn n)).trans_eq (by ring)
  rw [ctmcKernel_apply, integral_sum_measure (integrable_sum_measure
    (fun _ ↦ hf_bm.integrable_finite.smul_measure ENNReal.ofReal_ne_top) hSum_norm)]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, w,
    ctmcSemigroup_apply, poissonSemigroup_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- Exact event probability identity `(ctmcKernel q Λ t x).real A = ctmcSemigroup q Λ t
(A.indicator 1) x` for $t \ge 0$. -/
theorem ctmcKernel_apply_real_eq_ctmcSemigroup {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {t : ℝ} (ht : 0 ≤ t) (x : S) (A : Set S) :
    (ctmcKernel q Λ t x).real A = ctmcSemigroup q Λ t (A.indicator 1) x := by
  let _ := isMarkovKernel_ctmcKernel hq ht
  rw [← integral_ctmcKernel_eq_ctmcSemigroup hq ht (M := 1)
    (fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]) x,
    integral_indicator_one (Set.to_countable A).measurableSet]

/-- Pointwise termwise identity bridging `(unifKernel q Λ x).real {y}` and `q x y / Λ`. -/
theorem unifKernel_real_mul_sub_eq {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (V : S → ℝ) (x y : S) :
    (unifKernel q Λ x).real {y} * (V y - V x) = q x y * (V y - V x) / Λ := by
  rw [unifKernel_apply_singleton_real hq x y]
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · rw [unifMatrix_of_ne q Λ hyx, div_mul_eq_mul_div]

/-- Exact equivalence between summability of `(unifKernel q Λ x).real {y} * V y` and summability
of `q x y * (V y - V x)`. -/
theorem summable_unifKernel_mul_iff_summable_ctmcDrift {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (V : S → ℝ) (x : S) :
    Summable (fun y ↦ (unifKernel q Λ x).real {y} * V y) ↔
      Summable (fun y ↦ q x y * (V y - V x)) := by
  have hconst : Summable fun y ↦ (unifKernel q Λ x).real {y} * V x := by
    simp_rw [unifKernel_apply_singleton_real hq x]; exact (summable_unifMatrix hq x).mul_right _
  have heq : (fun y ↦ (unifKernel q Λ x).real {y} * (V y - V x)) =
      fun y ↦ q x y * (V y - V x) / Λ := funext (unifKernel_real_mul_sub_eq hq V x)
  refine ⟨fun hV ↦ ?_, fun hq_sum ↦ ?_⟩
  · have hdiff : Summable fun y ↦ (unifKernel q Λ x).real {y} * (V y - V x) := by
      simpa [mul_sub] using hV.sub hconst
    rw [heq] at hdiff; simpa [div_mul_cancel₀ _ hq.ne_zero] using hdiff.mul_right Λ
  · have hdiv : Summable fun y ↦ (unifKernel q Λ x).real {y} * (V y - V x) := by
      rw [heq]; exact hq_sum.div_const Λ
    exact (hdiv.add hconst).congr fun y ↦ by ring

/-- Exact identity `(∑' y, (unifKernel q Λ x).real {y} * V y) - V x = ctmcDrift q V x / Λ`. -/
theorem tsum_unifKernel_mul_sub_eq_ctmcDrift_div {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {V : S → ℝ} {x : S}
    (hs : Summable fun y ↦ q x y * (V y - V x)) :
    (∑' y, (unifKernel q Λ x).real {y} * V y) - V x = ctmcDrift q V x / Λ := by
  have hV := (summable_unifKernel_mul_iff_summable_ctmcDrift hq V x).mpr hs
  have hconst : Summable fun y ↦ (unifKernel q Λ x).real {y} * V x := by
    simp_rw [unifKernel_apply_singleton_real hq x]; exact (summable_unifMatrix hq x).mul_right _
  have hconst_sum : (∑' y, (unifKernel q Λ x).real {y} * V x) = V x := by
    simp_rw [unifKernel_apply_singleton_real hq x]
    rw [tsum_mul_right, tsum_unifMatrix hq x, one_mul]
  calc (∑' y, (unifKernel q Λ x).real {y} * V y) - V x
      = ∑' y, ((unifKernel q Λ x).real {y} * V y - (unifKernel q Λ x).real {y} * V x) := by
          rw [hV.tsum_sub hconst, hconst_sum]
    _ = ∑' y, q x y * (V y - V x) / Λ :=
          tsum_congr fun y ↦ by rw [← mul_sub, unifKernel_real_mul_sub_eq hq V x y]
    _ = ctmcDrift q V x / Λ := by rw [tsum_div_const, ctmcDrift_apply]

/-- Companion identity assuming absolute summability of `(unifKernel q Λ x).real {y} * |V y|`. -/
theorem tsum_unifKernel_mul_sub_eq_ctmcDrift_div_of_abs {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {V : S → ℝ} {x : S}
    (hs : Summable fun y ↦ (unifKernel q Λ x).real {y} * |V y|) :
    (∑' y, (unifKernel q Λ x).real {y} * V y) - V x = ctmcDrift q V x / Λ :=
  tsum_unifKernel_mul_sub_eq_ctmcDrift_div hq
    ((summable_unifKernel_mul_iff_summable_ctmcDrift hq V x).mp
      (Summable.of_norm_bounded hs fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]))

end SemigroupAndKernel

/-! ### 3. CTMC Foster–Lyapunov positive recurrence and steady-state zero drift -/

section FosterAndSteadyState

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma unifKernel_foster_step {q : S → S → ℝ} {Λ ε : ℝ}
    (hq : IsUniformizableRate q Λ) {V : S → ℝ} {x : S}
    (hs : Summable fun y ↦ q x y * (V y - V x)) (hle : ctmcDrift q V x ≤ -ε) :
    Summable (fun y ↦ (unifKernel q Λ x).real {y} * V y) ∧
      ε / Λ + ∑' y, (unifKernel q Λ x).real {y} * V y ≤ V x := by
  refine ⟨(summable_unifKernel_mul_iff_summable_ctmcDrift hq V x).mpr hs, ?_⟩
  have hbr := tsum_unifKernel_mul_sub_eq_ctmcDrift_div hq hs
  have hdiv : ctmcDrift q V x / Λ ≤ -(ε / Λ) := by
    simpa [neg_div] using div_le_div_of_nonneg_right hle hq.pos.le
  linarith

/-- **CTMC Foster–Lyapunov positive recurrence theorem.** -/
theorem isPositiveRecurrent_unifKernel_of_drift {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (V : S → ℝ)
    (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A, Summable (fun y ↦ q x y * (V y - V x)) ∧ ctmcDrift q V x ≤ -ε)
    (hbound : ∀ a ∈ A, Summable fun y ↦ q a y * (V y - V a)) (x₀ : S) :
    @Kernel.IsPositiveRecurrent S _ (unifKernel q Λ) (isMarkovKernel_unifKernel hq) x₀ := by
  let _ := isMarkovKernel_unifKernel hq
  exact Kernel.isPositiveRecurrent_of_foster_real (unifKernel q Λ) A hA hAne (ε / Λ)
    (div_pos hε hq.pos) V hnonneg
    (fun x hx ↦ unifKernel_foster_step hq (hdrift x hx).1 (hdrift x hx).2)
    (fun a ha ↦ (summable_unifKernel_mul_iff_summable_ctmcDrift hq V a).mpr (hbound a ha)) x₀

/-- **Existence and uniqueness of the invariant probability measure via CTMC Foster drift.** -/
theorem existsUnique_invariant_unifKernel_of_drift {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (V : S → ℝ)
    (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A, Summable (fun y ↦ q x y * (V y - V x)) ∧ ctmcDrift q V x ≤ -ε)
    (hbound : ∀ a ∈ A, Summable fun y ↦ q a y * (V y - V a)) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ (unifKernel q Λ).Invariant π := by
  let _ := isMarkovKernel_unifKernel hq
  exact Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real (unifKernel q Λ)
    A hA hAne (ε / Λ) (div_pos hε hq.pos) V hnonneg
    (fun x hx ↦ unifKernel_foster_step hq (hdrift x hx).1 (hdrift x hx).2)
    (fun a ha ↦ (summable_unifKernel_mul_iff_summable_ctmcDrift hq V a).mpr (hbound a ha))

private lemma measureReal_mul_ctmcDrift_eq_of_bdd {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) (π : Measure S) {g : S → ℝ} {C : ℝ}
    (hbdd : ∀ x, |g x| ≤ C) (x : S) :
    π.real {x} * ctmcDrift q g x =
      Λ * ((π {x}).toReal * ((∑' y, (unifKernel q Λ x {y}).toReal * g y) - g x)) := by
  have hbr := tsum_unifKernel_mul_sub_eq_ctmcDrift_div hq (summable_ctmcDrift_of_bdd hq hbdd x)
  simp only [Measure.real_def] at hbr ⊢; rw [hbr]; field_simp [hq.ne_zero]

/-- Summability of `π.real {x} * ctmcDrift q g x` for bounded observables under a finite
invariant measure. -/
theorem summable_measureReal_mul_ctmcDrift_of_bdd {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsFiniteMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {g : S → ℝ} {C : ℝ} (hbdd : ∀ x, |g x| ≤ C) :
    Summable fun x ↦ π.real {x} * ctmcDrift q g x := by
  let _ := isMarkovKernel_unifKernel hq
  simp_rw [measureReal_mul_ctmcDrift_eq_of_bdd hq π hbdd]
  exact (Kernel.tsum_sub_eq_zero_of_invariant (unifKernel q Λ) hπ hbdd).1.mul_left Λ

/-- **Steady-state zero drift for bounded observables.** Under a finite invariant measure $\pi$,
$\sum_x \pi(\{x\}) (L_q g)(x) = 0$ for every bounded $g : S \to \mathbb{R}$. -/
theorem tsum_ctmcDrift_eq_zero_of_invariant {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsFiniteMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {g : S → ℝ} {C : ℝ} (hbdd : ∀ x, |g x| ≤ C) :
    ∑' x, π.real {x} * ctmcDrift q g x = 0 := by
  let _ := isMarkovKernel_unifKernel hq
  simp_rw [measureReal_mul_ctmcDrift_eq_of_bdd hq π hbdd, tsum_mul_left,
    (Kernel.tsum_sub_eq_zero_of_invariant (unifKernel q Λ) hπ hbdd).2, mul_zero]

private lemma integrable_of_summable_measureReal_abs {μ : Measure S} [IsFiniteMeasure μ]
    {f : S → ℝ} (hf : Summable fun x ↦ μ.real {x} * |f x|) : Integrable f μ := by
  rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff fun x ↦ measure_ne_top μ {x}]
  simpa only [Measure.real_def, Real.norm_eq_abs] using hf

/-- **Steady-state zero drift for integrable (possibly unbounded, signed) potentials.** -/
theorem tsum_ctmcDrift_eq_zero_of_invariant_of_abs_summable {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsFiniteMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {V : S → ℝ}
    (hV_pi : Summable fun x ↦ π.real {x} * |V x|)
    (hV_step : ∀ x, Summable fun y ↦ (unifKernel q Λ x).real {y} * |V y|) :
    Summable (fun x ↦ π.real {x} * ctmcDrift q V x) ∧
      ∑' x, π.real {x} * ctmcDrift q V x = 0 := by
  let _ := isMarkovKernel_unifKernel hq
  have hV_int : Integrable V π := integrable_of_summable_measureReal_abs hV_pi
  have hcomp : Integrable V (((unifKernel q Λ) ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hπ.def]
  have hint_int : Integrable (fun x ↦ ∫ y, V y ∂(unifKernel q Λ x)) π := by
    simpa only [Kernel.const_apply] using hcomp.integral_comp
  have hsub_eq (x : S) : (∫ y, V y ∂(unifKernel q Λ x)) - V x = ctmcDrift q V x / Λ := by
    rw [integral_countable (integrable_of_summable_measureReal_abs (hV_step x))]
    simp only [smul_eq_mul]; exact tsum_unifKernel_mul_sub_eq_ctmcDrift_div_of_abs hq (hV_step x)
  have hdiv_int : Integrable (fun x ↦ ctmcDrift q V x / Λ) π :=
    (hint_int.sub hV_int).congr (ae_of_all π hsub_eq)
  have hdiv_sum : Summable fun x ↦ π.real {x} * (ctmcDrift q V x / Λ) := by
    have h0 := hdiv_int; rw [← Measure.sum_smul_dirac π] at h0
    refine Summable.of_abs ?_
    simpa only [Measure.real_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg] using h0.summable_of_dirac
  refine ⟨(hdiv_sum.mul_left Λ).congr fun x ↦ by field_simp [hq.ne_zero], ?_⟩
  have htsum0 : ∑' x, π.real {x} * (ctmcDrift q V x / Λ) = 0 := by
    have hic := integral_countable hdiv_int; simp only [smul_eq_mul] at hic
    rw [← hic, ← integral_congr_ae (ae_of_all π hsub_eq)]
    exact Kernel.integral_sub_eq_zero_of_invariant (unifKernel q Λ) hπ hV_int
  calc ∑' x, π.real {x} * ctmcDrift q V x
      = ∑' x, Λ * (π.real {x} * (ctmcDrift q V x / Λ)) :=
          tsum_congr fun x ↦ by field_simp [hq.ne_zero]
    _ = 0 := by rw [tsum_mul_left, htsum0, mul_zero]

/-- **Steady-state zero drift for nonnegative integrable potentials.** -/
theorem tsum_ctmcDrift_eq_zero_of_invariant_of_summable {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsFiniteMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {V : S → ℝ} (hnonneg : ∀ x, 0 ≤ V x)
    (hV_pi : Summable fun x ↦ π.real {x} * V x)
    (hV_q : ∀ x, Summable fun y ↦ q x y * (V y - V x)) :
    Summable (fun x ↦ π.real {x} * ctmcDrift q V x) ∧
      ∑' x, π.real {x} * ctmcDrift q V x = 0 :=
  tsum_ctmcDrift_eq_zero_of_invariant_of_abs_summable hq hπ
    (hV_pi.congr fun x ↦ by rw [abs_of_nonneg (hnonneg x)]) fun x ↦
      ((summable_unifKernel_mul_iff_summable_ctmcDrift hq V x).mpr (hV_q x)).congr
        fun y ↦ by rw [abs_of_nonneg (hnonneg y)]

end FosterAndSteadyState

end ProbabilityTheory
