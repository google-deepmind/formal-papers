module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.JumpLyapunov
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Finite-State Jump-Process Law Evolution, General Adjoint, and Yau's Relative Entropy Inequality

Finite-state continuous-time Markov jump-process relative entropy calculus underlying Yau's
relative entropy method:
1. Time-evolved density `ProbabilityTheory.jumpLawDensity` and law `ProbabilityTheory.jumpLaw`,
   mass conservation, expectation duality, and the exact Kolmogorov forward ODE.
2. Positive-rate reachability `ProbabilityTheory.IsJumpReachable`, uniformization-based strict
   positivity for $t > 0$, and closed-interval continuity of relative entropy
   $t \mapsto D_{\mathrm{KL}}(\mu_t \| \nu_t)$.
3. General non-invariant $L^2(\nu)$-adjoint `ProbabilityTheory.jumpAdjointOp` with exact duality
   $\int f (L_q g)\,\mathrm{d}\nu = \int (L_\nu^* f) g\,\mathrm{d}\nu$ and zero mean under $\nu$.
4. Yau's relative entropy derivative identity, carré du champ dissipation upper bound,
   stationary-reference monotonicity, linear-drift Grönwall integration, and two-state `Bool`
   flip-chain witnesses.

## Main declarations

* `ProbabilityTheory.jumpLawDensity`, `ProbabilityTheory.jumpLaw`,
  `ProbabilityTheory.jumpLaw_zero`, `ProbabilityTheory.isProbabilityMeasure_jumpLaw`,
  `ProbabilityTheory.integral_jumpLaw_eq_integral_jumpSemigroup`,
  `ProbabilityTheory.hasDerivAt_jumpLawDensity`.
* `ProbabilityTheory.IsJumpReachable`,
  `ProbabilityTheory.jumpSemigroup_indicator_pos_of_isJumpReachable`,
  `ProbabilityTheory.jumpLawDensity_pos_of_exists_reachable`,
  `ProbabilityTheory.jumpLawDensity_pos_of_reachable`,
  `ProbabilityTheory.continuousOn_toReal_klDiv_jumpLaw`.
* `ProbabilityTheory.jumpAdjointOp`,
  `ProbabilityTheory.integral_mul_jumpGenerator_eq_integral_jumpAdjointOp_mul`,
  `ProbabilityTheory.integral_jumpAdjointOp_const_one_eq_zero`.
* `ProbabilityTheory.mul_log_div_le_sub_sq_sqrt`, `ProbabilityTheory.mul_jumpGenerator_log_le`,
  `ProbabilityTheory.yau_entropy_production_le`,
  `ProbabilityTheory.hasDerivAt_toReal_klDiv_jumpLaw`,
  `ProbabilityTheory.hasDerivAt_toReal_klDiv_jumpLaw_le`,
  `ProbabilityTheory.deriv_toReal_klDiv_jumpLaw_le`,
  `ProbabilityTheory.toReal_klDiv_jumpLaw_le_of_yau_gronwall`,
  `ProbabilityTheory.toReal_klDiv_jumpLaw_le_of_yau_bound`.
* `ProbabilityTheory.boolFlipRate`,
  `ProbabilityTheory.exists_jumpAdjointOp_const_one_ne_zero_bool`,
  `ProbabilityTheory.yau_entropy_boolFlipRate_witness`.

## References

* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Time-evolved jump law density, measure, and Kolmogorov forward ODE -/

section JumpRateHelpers
variable {S : Type*} [Fintype S]
/-- Evaluating `jumpGenerator q` on $\mathbf{1}_{\{y\}}$ recovers `jumpRateMatrix q x y`. -/
theorem jumpGenerator_indicator_singleton (q : S → S → ℝ) (x y : S) :
    jumpGenerator q (Set.indicator {y} 1) x = jumpRateMatrix q x y := by
  rw [← jumpRateMatrix_mulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · simp
  · intro z _ hzy; simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hzy)]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma jumpRateMatrix_zero_entry (x y : S) : jumpRateMatrix (0 : S → S → ℝ) x y = 0 := by
  classical rw [jumpRateMatrix_def]; split_ifs <;> simp

private lemma jumpRateMatrix_add_entry (q₁ q₂ : S → S → ℝ) (x y : S) :
    jumpRateMatrix (q₁ + q₂) x y = jumpRateMatrix q₁ x y + jumpRateMatrix q₂ x y := by
  classical
  rw [jumpRateMatrix_def, jumpRateMatrix_def, jumpRateMatrix_def]
  split_ifs; · simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]
  · rfl

private lemma jumpRateMatrix_smul_entry (c : ℝ) (q : S → S → ℝ) (x y : S) :
    jumpRateMatrix (c • q) x y = c * jumpRateMatrix q x y := by
  classical
  rw [jumpRateMatrix_def, jumpRateMatrix_def]
  split_ifs; · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]
  · rfl
end JumpRateHelpers

section JumpLawBasic
variable {S : Type*} [Fintype S] [MeasurableSpace S]
/-- Time-evolved atomic density
$p_t(y) = \sum_{x \in S} \mu_0(\{x\})(P_t^q \mathbf{1}_{\{y\}})(x)$. -/
def jumpLawDensity (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) (y : S) : ℝ :=
  ∑ x : S, μ₀.real {x} * jumpSemigroup q t (Set.indicator {y} 1) x

/-- Definitional expansion of `ProbabilityTheory.jumpLawDensity`. -/
theorem jumpLawDensity_def (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) :
    jumpLawDensity q μ₀ t =
      fun y ↦ ∑ x : S, μ₀.real {x} * jumpSemigroup q t (Set.indicator {y} 1) x := rfl

@[grind =] theorem jumpLawDensity_apply (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) (y : S) :
    jumpLawDensity q μ₀ t y =
      ∑ x : S, μ₀.real {x} * jumpSemigroup q t (Set.indicator {y} 1) x := rfl

/-- At time $t = 0$, `ProbabilityTheory.jumpLawDensity` recovers $\mu_0(\{y\})$. -/
@[simp] theorem jumpLawDensity_zero (q : S → S → ℝ) (μ₀ : Measure S) (y : S) :
    jumpLawDensity q μ₀ 0 y = μ₀.real {y} := by
  rw [jumpLawDensity_apply]; simp_rw [jumpSemigroup_zero_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hxy)]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Under `HasNonnegOffDiag q` and $0 \le t$, `ProbabilityTheory.jumpLawDensity` is nonnegative. -/
theorem jumpLawDensity_nonneg {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (μ₀ : Measure S)
    {t : ℝ} (ht : 0 ≤ t) (y : S) : 0 ≤ jumpLawDensity q μ₀ t y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg <|
    jumpSemigroup_nonneg hq ht (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) x

/-- Pairing $f$ against `jumpLawDensity q μ₀ t` equals pairing `jumpSemigroup q t f` against
$\mu_0(\{x\})$. -/
theorem sum_jumpLawDensity_mul (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) (f : S → ℝ) :
    ∑ y : S, jumpLawDensity q μ₀ t y * f y =
      ∑ x : S, μ₀.real {x} * jumpSemigroup q t f x := by
  have hdecomp : ∑ y : S, f y • Set.indicator ({y} : Set S) (1 : S → ℝ) = f := by
    ext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hyz; simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyz.symm)]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  calc
    ∑ y : S, jumpLawDensity q μ₀ t y * f y
      = ∑ y : S, ∑ x : S, μ₀.real {x} * (f y * jumpSemigroup q t (Set.indicator {y} 1) x) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [jumpLawDensity_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x : S, μ₀.real {x} * ∑ y : S, f y * jumpSemigroup q t (Set.indicator {y} 1) x := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x : S, μ₀.real {x} * jumpSemigroup q t f x := Finset.sum_congr rfl fun x _ ↦ by
          congr 1
          have hlin : jumpSemigroup q t (∑ y : S, f y • Set.indicator ({y} : Set S) 1) x =
              ∑ y : S, f y * jumpSemigroup q t (Set.indicator {y} 1) x := by
            rw [map_sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
          rw [← hlin, hdecomp]

/-- **Kolmogorov forward ODE** for `ProbabilityTheory.jumpLawDensity`: for all $t \in \mathbb{R}$
and $y \in S$, $\frac{\mathrm{d}}{\mathrm{d}t} p_t(y) = \sum_{x \in S} p_t(x)\, Q_q(x, y)$. -/
theorem hasDerivAt_jumpLawDensity (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) (y : S) :
    HasDerivAt (fun s ↦ jumpLawDensity q μ₀ s y)
      (∑ x : S, jumpLawDensity q μ₀ t x * jumpRateMatrix q x y) t := by
  have h1 : HasDerivAt (fun s ↦ ∑ x : S, μ₀.real {x} * jumpSemigroup q s (Set.indicator {y} 1) x)
      (∑ x : S, μ₀.real {x} * jumpSemigroup q t (jumpGenerator q (Set.indicator {y} 1)) x) t :=
    HasDerivAt.fun_sum fun x _ ↦
      (hasDerivAt_jumpSemigroup_backward q (Set.indicator {y} 1) x t).const_mul (μ₀.real {x})
  refine h1.congr_deriv ?_
  rw [← sum_jumpLawDensity_mul q μ₀ t (jumpGenerator q (Set.indicator {y} 1))]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [jumpGenerator_indicator_singleton]

/-- Continuity of the atomic density trajectory $t \mapsto p_t(y)$. -/
theorem continuous_jumpLawDensity (q : S → S → ℝ) (μ₀ : Measure S) (y : S) :
    Continuous (fun t ↦ jumpLawDensity q μ₀ t y) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_jumpLawDensity q μ₀ t y).continuousAt

/-- Time-evolved law $\mu_t = \sum_{y \in S} \mathrm{ofReal}(p_t(y)) \delta_y$ of a finite-state
Markov jump process. -/
def jumpLaw (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) : Measure S :=
  Measure.sum fun y : S ↦ ENNReal.ofReal (jumpLawDensity q μ₀ t y) • Measure.dirac y

/-- Definitional expansion of `ProbabilityTheory.jumpLaw`. -/
theorem jumpLaw_def (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) :
    jumpLaw q μ₀ t =
      Measure.sum fun y : S ↦ ENNReal.ofReal (jumpLawDensity q μ₀ t y) • Measure.dirac y := rfl

theorem jumpLaw_apply (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) {s : Set S}
    (hs : MeasurableSet s) :
    jumpLaw q μ₀ t s =
      ∑ y : S, ENNReal.ofReal (jumpLawDensity q μ₀ t y) * Measure.dirac y s := by
  rw [jumpLaw_def, Measure.sum_apply _ hs, tsum_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul]

/-- `ProbabilityTheory.jumpLaw q μ₀ t` is always a finite measure on a finite state space. -/
instance instIsFiniteMeasureJumpLaw (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) :
    IsFiniteMeasure (jumpLaw q μ₀ t) := by
  refine ⟨?_⟩; rw [jumpLaw_apply q μ₀ t MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
end JumpLawBasic

section JumpLawSingleton
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
private theorem sum_measureReal_singleton (μ : Measure S) [IsFiniteMeasure μ] :
    ∑ x : S, μ.real {x} = μ.real Set.univ := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    (integral_fintype (μ := μ) (f := fun _ : S ↦ (1 : ℝ)) Integrable.of_finite).symm

/-- Total-mass conservation: $\sum_{y \in S} p_t(y) = \mu_0(S)$ for any finite $\mu_0$. -/
theorem sum_jumpLawDensity (q : S → S → ℝ) (μ₀ : Measure S) [IsFiniteMeasure μ₀] (t : ℝ) :
    ∑ y : S, jumpLawDensity q μ₀ t y = μ₀.real Set.univ := by
  have h := sum_jumpLawDensity_mul q μ₀ t (fun _ ↦ 1)
  simp only [mul_one, jumpSemigroup_const] at h; rw [h, sum_measureReal_singleton]

/-- Total-mass normalization $\sum_{y \in S} p_t(y) = 1$ for any probability measure $\mu_0$. -/
theorem sum_jumpLawDensity_eq_one (q : S → S → ℝ) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (t : ℝ) : ∑ y : S, jumpLawDensity q μ₀ t y = 1 := by rw [sum_jumpLawDensity, probReal_univ]

@[simp, grind =] theorem jumpLaw_singleton (q : S → S → ℝ) (μ₀ : Measure S) (t : ℝ) (y : S) :
    jumpLaw q μ₀ t {y} = ENNReal.ofReal (jumpLawDensity q μ₀ t y) := by
  rw [jumpLaw_apply q μ₀ t (measurableSet_singleton y), Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    simp [Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hxy)]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- At time $t = 0$, `ProbabilityTheory.jumpLaw q μ₀ 0` equals $\mu_0$ for any finite $\mu_0$. -/
@[simp] theorem jumpLaw_zero (q : S → S → ℝ) (μ₀ : Measure S) [IsFiniteMeasure μ₀] :
    jumpLaw q μ₀ 0 = μ₀ :=
  Measure.ext_of_singleton fun y ↦ by
    rw [jumpLaw_singleton, jumpLawDensity_zero, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ₀ {y})]

/-- Real singleton mass of `jumpLaw` equals `jumpLawDensity` for `HasNonnegOffDiag q`, $0 \le t$. -/
theorem jumpLaw_real_singleton {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (μ₀ : Measure S)
    {t : ℝ} (ht : 0 ≤ t) (y : S) :
    (jumpLaw q μ₀ t).real {y} = jumpLawDensity q μ₀ t y := by
  rw [measureReal_def, jumpLaw_singleton, ENNReal.toReal_ofReal (jumpLawDensity_nonneg hq μ₀ ht y)]

/-- Under `HasNonnegOffDiag q`, `[IsProbabilityMeasure μ₀]`, and $0 \le t$,
`ProbabilityTheory.jumpLaw q μ₀ t` is a probability measure. -/
theorem isProbabilityMeasure_jumpLaw {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (jumpLaw q μ₀ t) := by
  refine ⟨?_⟩; rw [jumpLaw_apply q μ₀ t MeasurableSet.univ]
  have hsimp : ∑ y : S, ENNReal.ofReal (jumpLawDensity q μ₀ t y) * Measure.dirac y Set.univ =
      ∑ y : S, ENNReal.ofReal (jumpLawDensity q μ₀ t y) := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsimp, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ jumpLawDensity_nonneg hq μ₀ ht y),
    sum_jumpLawDensity_eq_one q μ₀ t, ENNReal.ofReal_one]

/-- Expectation duality $\int_S f\,\mathrm{d}\mu_t = \int_S (P_t^q f)\,\mathrm{d}\mu_0$
for $0 \le t$. -/
theorem integral_jumpLaw_eq_integral_jumpSemigroup {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 ≤ t) (f : S → ℝ) :
    ∫ x, f x ∂(jumpLaw q μ₀ t) = ∫ x, jumpSemigroup q t f x ∂μ₀ := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, jumpLaw_real_singleton hq μ₀ ht]; exact sum_jumpLawDensity_mul q μ₀ t f
end JumpLawSingleton

/-! ### 2. Positive-rate reachability, strict positivity, and entropy continuity -/

section JumpReachable
variable {S : Type*}
/-- State $y$ is jump-reachable from $x$ under $q$ if there is a finite chain of distinct-state
positive-rate jumps $x = z_0 \to \dots \to z_k = y$ with $q(z_i, z_{i+1}) > 0$. -/
def IsJumpReachable (q : S → S → ℝ) (x y : S) : Prop :=
  Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) x y

/-- Definitional expansion of `ProbabilityTheory.IsJumpReachable`. -/
theorem isJumpReachable_def (q : S → S → ℝ) (x y : S) :
    IsJumpReachable q x y = Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) x y := rfl

@[simp, grind =] theorem isJumpReachable_iff {q : S → S → ℝ} {x y : S} :
    IsJumpReachable q x y ↔ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) x y := Iff.rfl

/-- Reflexivity of `ProbabilityTheory.IsJumpReachable`. -/
theorem IsJumpReachable.refl (q : S → S → ℝ) (x : S) : IsJumpReachable q x x :=
  Relation.ReflTransGen.refl

/-- A single positive off-diagonal jump witnesses `ProbabilityTheory.IsJumpReachable`. -/
theorem IsJumpReachable.single {q : S → S → ℝ} {x y : S} (hxy : x ≠ y) (hq : 0 < q x y) :
    IsJumpReachable q x y := Relation.ReflTransGen.single ⟨hxy, hq⟩

/-- Transitivity of `ProbabilityTheory.IsJumpReachable`. -/
theorem IsJumpReachable.trans {q : S → S → ℝ} {x y z : S}
    (hxy : IsJumpReachable q x y) (hyz : IsJumpReachable q y z) : IsJumpReachable q x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- `ProbabilityTheory.IsJumpReachable` depends only on the off-diagonal entries of $q$. -/
theorem IsJumpReachable.congr_offDiag {q₁ q₂ : S → S → ℝ}
    (hq : ∀ ⦃u v : S⦄, u ≠ v → q₁ u v = q₂ u v) {x y : S} (h : IsJumpReachable q₁ x y) :
    IsJumpReachable q₂ x y :=
  Relation.ReflTransGen.head_induction_on h (IsJumpReachable.refl q₂ y)
    fun huv _ ih ↦ (IsJumpReachable.single huv.1 (hq huv.1 ▸ huv.2)).trans ih

/-- Positive witness for `ProbabilityTheory.IsJumpReachable` on any nontrivial state space. -/
theorem exists_isJumpReachable [Nontrivial S] :
    ∃ (q : S → S → ℝ) (x y : S), x ≠ y ∧ HasNonnegOffDiag q ∧ IsJumpReachable q x y := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  exact ⟨fun _ _ ↦ 1, x, y, hxy, hasNonnegOffDiag_const_one,
    IsJumpReachable.single hxy zero_lt_one⟩

/-- Negative witness for `ProbabilityTheory.IsJumpReachable` on any nontrivial state space. -/
theorem exists_not_isJumpReachable [Nontrivial S] :
    ∃ (q : S → S → ℝ) (x y : S), x ≠ y ∧ HasNonnegOffDiag q ∧ ¬ IsJumpReachable q x y := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  refine ⟨0, x, y, hxy, hasNonnegOffDiag_zero, fun h ↦ ?_⟩
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, ⟨_, hpos⟩, _⟩
  · exact hxy rfl
  · exact lt_irrefl 0 hpos
end JumpReachable

section StrictPositivityAndContinuity
variable {S : Type*} [Fintype S]
/-- Along any positive-rate jump path from $x$ to $y$, some power of `unifStepCLM q` assigns
strictly positive weight to $\mathbf{1}_{\{y\}}$ at $x$. -/
theorem exists_unifStepCLM_pow_indicator_pos {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {x y : S} (hreach : IsJumpReachable q x y) :
    ∃ k : ℕ, 0 < (unifStepCLM q ^ k) (Set.indicator {y} 1) x := by
  classical
  refine Relation.ReflTransGen.head_induction_on hreach ⟨0, by simp⟩ fun {u v} huv _ ih ↦ ?_
  obtain ⟨k, hk⟩ := ih; refine ⟨k + 1, ?_⟩
  set g : S → ℝ := (unifStepCLM q ^ k) (Set.indicator {y} 1)
  have hg_nn (z : S) : 0 ≤ g z :=
    unifStepCLM_pow_nonneg hq k (fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) z
  rw [pow_succ', mul_apply_eq_comp, unifStepCLM_apply, jumpGenerator_eq_sum_erase]
  set s := ∑ z ∈ Finset.univ.erase u, q u z
  have hsplit : g u + (unifClockRate q)⁻¹ * ∑ z ∈ Finset.univ.erase u, q u z * (g z - g u) =
      (1 - (unifClockRate q)⁻¹ * s) * g u +
        (unifClockRate q)⁻¹ * ∑ z ∈ Finset.univ.erase u, q u z * g z := by
    simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hle : s ≤ unifClockRate q := by
    have h1 := (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ.erase u) ↦ le_abs_self (q u z)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
    have h2 := Finset.single_le_sum (f := fun a : S ↦ ∑ z, |q a z|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
    rw [unifClockRate_def]; linarith
  have hdiag : 0 ≤ (1 - (unifClockRate q)⁻¹ * s) * g u := mul_nonneg (by
    rw [sub_nonneg, inv_mul_eq_div, div_le_one (unifClockRate_pos q)]; exact hle) (hg_nn u)
  have hsum_pos : 0 < ∑ z ∈ Finset.univ.erase u, q u z * g z :=
    lt_of_lt_of_le (mul_pos huv.2 hk) <| Finset.single_le_sum
      (fun z hz ↦ mul_nonneg (hq (Finset.ne_of_mem_erase hz).symm) (hg_nn z))
      (Finset.mem_erase.mpr ⟨huv.1.symm, Finset.mem_univ v⟩)
  rw [hsplit]
  exact add_pos_of_nonneg_of_pos hdiag (mul_pos (inv_pos.mpr (unifClockRate_pos q)) hsum_pos)

/-- If $y$ is jump-reachable from $x$ under `HasNonnegOffDiag q`, then
$(P_t^q \mathbf{1}_{\{y\}})(x) > 0$ for every $t > 0$. -/
theorem jumpSemigroup_indicator_pos_of_isJumpReachable {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {t : ℝ} (ht : 0 < t) {x y : S} (hreach : IsJumpReachable q x y) :
    0 < jumpSemigroup q t (Set.indicator {y} 1) x := by
  obtain ⟨k, hk⟩ := exists_unifStepCLM_pow_indicator_pos hq hreach
  have hterm_nn (n : ℕ) : 0 ≤ Real.exp (-unifClockRate q * t) *
      ((unifClockRate q * t) ^ n / (n.factorial : ℝ)) *
      ((unifStepCLM q ^ n) (Set.indicator {y} 1) x) :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (unifClockRate_pos q).le ht.le) n) (Nat.cast_nonneg _)))
      (unifStepCLM_pow_nonneg hq n (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) x)
  have hk_pos : 0 < Real.exp (-unifClockRate q * t) *
      ((unifClockRate q * t) ^ k / (k.factorial : ℝ)) *
      ((unifStepCLM q ^ k) (Set.indicator {y} 1) x) :=
    mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos (mul_pos (unifClockRate_pos q) ht) k)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)))) hk
  exact lt_of_lt_of_le hk_pos
    (le_hasSum (hasSum_jumpSemigroup_unif q t (Set.indicator {y} 1) x) k fun n _ ↦ hterm_nn n)

/-- Pointwise strict positivity of `jumpLawDensity` at $t > 0$ whenever $y$ is jump-reachable from
some state charged by $\mu_0$. -/
theorem jumpLawDensity_pos_of_exists_reachable [MeasurableSpace S] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) {μ₀ : Measure S} {t : ℝ} (ht : 0 < t) {y : S}
    (hreach : ∃ x : S, 0 < μ₀.real {x} ∧ IsJumpReachable q x y) :
    0 < jumpLawDensity q μ₀ t y := by
  obtain ⟨x, hx_pos, hxy⟩ := hreach; rw [jumpLawDensity_apply]
  have hpos := mul_pos hx_pos (jumpSemigroup_indicator_pos_of_isJumpReachable hq ht hxy)
  exact lt_of_lt_of_le hpos <| Finset.single_le_sum (fun z _ ↦ mul_nonneg measureReal_nonneg <|
    jumpSemigroup_nonneg hq ht.le (fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) z)
    (Finset.mem_univ x)

/-- Under irreducibility ($\forall x\, y,\, \mathrm{IsJumpReachable}\, q\, x\, y$), any initial
probability measure evolves to a strictly positive density at every state for all $t > 0$. -/
theorem jumpLawDensity_pos_of_reachable [MeasurableSpace S] [MeasurableSingletonClass S]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (hreach : ∀ x y : S, IsJumpReachable q x y) (y : S) :
    0 < jumpLawDensity q μ₀ t y := by
  have hsum_pos : (0 : ℝ) < ∑ x : S, μ₀.real {x} := by
    rw [sum_measureReal_singleton, probReal_univ]; exact zero_lt_one
  have hex : ∃ x : S, 0 < μ₀.real {x} := by
    by_contra h; push Not at h; exact (not_le_of_gt hsum_pos) (Finset.sum_nonpos fun x _ ↦ h x)
  obtain ⟨x, hx⟩ := hex; exact jumpLawDensity_pos_of_exists_reachable hq ht ⟨x, hx, hreach x y⟩

section EntropyFormulaAndContinuity
variable [MeasurableSpace S] [MeasurableSingletonClass S]
private lemma mul_log_div_add_sub_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) + b - a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hb.le]
  · have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha_pos)) ha_pos.le
    have hneg : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha_pos.ne', Real.log_div ha_pos.ne' hb.ne']; ring
    have hrhs : a * (b / a - 1) = b - a := by field_simp [ha_pos.ne']
    rw [hneg, mul_neg, hrhs] at hmul; linarith

private lemma mul_log_div_eq_mul_log_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp
  · rw [Real.log_div ha_pos.ne' hb.ne', mul_sub]

/-- Real-valued finite-space relative entropy formula for finite measures with strictly positive
reference weights, including the finite-measure mass correction. -/
theorem toReal_klDiv_eq_sum_log_singleton {μ ν : Measure S} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hν : ∀ x : S, 0 < ν.real {x}) :
    (InformationTheory.klDiv μ ν).toReal =
      (∑ x : S, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ := by
  have hν_ne : ∀ x : S, ν {x} ≠ 0 := fun x hx ↦
    (hν x).ne' (by rw [measureReal_def, hx, ENNReal.toReal_zero])
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne]; refine ENNReal.toReal_ofReal ?_
  have hsum : (∑ x : S, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
      ν.real Set.univ - μ.real Set.univ =
      ∑ x : S, (μ.real {x} * Real.log (μ.real {x} / ν.real {x}) + ν.real {x} - μ.real {x}) := by
    rw [← sum_measureReal_singleton ν, ← sum_measureReal_singleton μ,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsum]; exact Finset.sum_nonneg fun x _ ↦ mul_log_div_add_sub_nonneg measureReal_nonneg (hν x)

/-- Real-valued finite-space relative entropy formula for probability measures when the reference
measure charges every state strictly. -/
theorem toReal_klDiv_prob_eq_sum_log_singleton {μ ν : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : ∀ x : S, 0 < ν.real {x}) :
    (InformationTheory.klDiv μ ν).toReal =
      ∑ x : S, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
  rw [toReal_klDiv_eq_sum_log_singleton hν, probReal_univ, probReal_univ, add_sub_cancel_right]

/-- Continuity of $t \mapsto D_{\mathrm{KL}}(\mu_t \| \nu_t)$ on $[0, \tau]$ whenever $\nu_t$ has
continuous strictly positive atomic weights on $[0, \tau]$ (even if $\mu_0$ has vanishing atoms). -/
theorem continuousOn_toReal_klDiv_jumpLaw {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {ν : ℝ → Measure S} {τ : ℝ}
    (hν_fin : ∀ t ∈ Set.Icc 0 τ, IsFiniteMeasure (ν t))
    (hν_cont : ∀ x : S, ContinuousOn (fun t ↦ (ν t).real {x}) (Set.Icc 0 τ))
    (hν_pos : ∀ t ∈ Set.Icc 0 τ, ∀ x : S, 0 < (ν t).real {x}) :
    ContinuousOn (fun t ↦ (InformationTheory.klDiv (jumpLaw q μ₀ t) (ν t)).toReal)
      (Set.Icc 0 τ) := by
  let g : ℝ → ℝ := fun t ↦
    (∑ x : S, (jumpLawDensity q μ₀ t x * Real.log (jumpLawDensity q μ₀ t x) -
      jumpLawDensity q μ₀ t x * Real.log ((ν t).real {x}))) +
      (∑ x : S, (ν t).real {x}) - μ₀.real Set.univ
  have hg_cont : ContinuousOn g (Set.Icc 0 τ) := by
    have hsum1 : ContinuousOn (fun t ↦ ∑ x : S,
        (jumpLawDensity q μ₀ t x * Real.log (jumpLawDensity q μ₀ t x) -
          jumpLawDensity q μ₀ t x * Real.log ((ν t).real {x}))) (Set.Icc 0 τ) :=
      continuousOn_finsetSum Finset.univ fun x _ ↦ by
        have hp := (continuous_jumpLawDensity q μ₀ x).continuousOn (s := Set.Icc 0 τ)
        exact (Real.continuous_mul_log.comp_continuousOn hp).sub
          (hp.mul ((hν_cont x).log fun t ht ↦ (hν_pos t ht x).ne'))
    exact (hsum1.add (continuousOn_finsetSum Finset.univ fun x _ ↦ hν_cont x)).sub
      continuousOn_const
  refine hg_cont.congr fun t ht ↦ ?_
  have _ : IsFiniteMeasure (ν t) := hν_fin t ht
  rw [toReal_klDiv_eq_sum_log_singleton (hν_pos t ht), ← sum_measureReal_singleton (ν t),
    ← sum_measureReal_singleton (jumpLaw q μ₀ t)]
  simp_rw [jumpLaw_real_singleton hq μ₀ ht.1]; rw [sum_jumpLawDensity q μ₀ t]; congr 2
  exact Finset.sum_congr rfl fun x _ ↦
    mul_log_div_eq_mul_log_sub (jumpLawDensity_nonneg hq μ₀ ht.1 x) (hν_pos t ht x)
end EntropyFormulaAndContinuity
end StrictPositivityAndContinuity

/-! ### 3. General (non-invariant) $L^2(\nu)$-adjoint operator -/

section JumpAdjointOp
variable {S : Type*} [Fintype S] [MeasurableSpace S]
/-- General $L^2(\nu)$-adjoint operator
$(L_\nu^* f)(x) = \sum_{y \in S} \frac{\nu(\{y\})}{\nu(\{x\})} Q_q(y, x) f(y)$ of `jumpGenerator q`
for an arbitrary reference measure $\nu$ (without requiring jump invariance). -/
def jumpAdjointOp (ν : Measure S) (q : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ y : S, (ν.real {y} / ν.real {x}) * jumpRateMatrix q y x * f y

/-- Definitional expansion of `ProbabilityTheory.jumpAdjointOp`. -/
theorem jumpAdjointOp_def (ν : Measure S) (q : S → S → ℝ) (f : S → ℝ) :
    jumpAdjointOp ν q f =
      fun x ↦ ∑ y : S, (ν.real {y} / ν.real {x}) * jumpRateMatrix q y x * f y := rfl

@[simp, grind =] theorem jumpAdjointOp_apply (ν : Measure S) (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    jumpAdjointOp ν q f x =
      ∑ y : S, (ν.real {y} / ν.real {x}) * jumpRateMatrix q y x * f y := rfl

/-- Action of `ProbabilityTheory.jumpAdjointOp` on the constant observable $1$. -/
theorem jumpAdjointOp_const_one (ν : Measure S) (q : S → S → ℝ) (x : S) :
    jumpAdjointOp ν q (fun _ ↦ 1) x =
      ∑ y : S, (ν.real {y} / ν.real {x}) * jumpRateMatrix q y x := by simp [jumpAdjointOp_apply]

/-- `ProbabilityTheory.jumpAdjointOp` maps the zero observable to zero. -/
theorem jumpAdjointOp_zero (ν : Measure S) (q : S → S → ℝ) : jumpAdjointOp ν q 0 = 0 := by
  ext x; simp

/-- Additivity of `ProbabilityTheory.jumpAdjointOp` in the observable argument. -/
theorem jumpAdjointOp_add (ν : Measure S) (q : S → S → ℝ) (f g : S → ℝ) :
    jumpAdjointOp ν q (f + g) = jumpAdjointOp ν q f + jumpAdjointOp ν q g := by
  ext x; simp only [jumpAdjointOp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negation equivariance of `ProbabilityTheory.jumpAdjointOp` in the observable argument. -/
theorem jumpAdjointOp_neg (ν : Measure S) (q : S → S → ℝ) (f : S → ℝ) :
    jumpAdjointOp ν q (-f) = -jumpAdjointOp ν q f := by
  ext x; simp only [jumpAdjointOp_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Subtraction linearity of `ProbabilityTheory.jumpAdjointOp` in the observable argument. -/
theorem jumpAdjointOp_sub (ν : Measure S) (q : S → S → ℝ) (f g : S → ℝ) :
    jumpAdjointOp ν q (f - g) = jumpAdjointOp ν q f - jumpAdjointOp ν q g := by
  rw [sub_eq_add_neg, jumpAdjointOp_add, jumpAdjointOp_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `ProbabilityTheory.jumpAdjointOp` in the observable argument. -/
theorem jumpAdjointOp_smul (ν : Measure S) (q : S → S → ℝ) (c : ℝ) (f : S → ℝ) :
    jumpAdjointOp ν q (c • f) = c • jumpAdjointOp ν q f := by
  ext x; simpa [Finset.mul_sum] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The zero rate kernel induces the zero `ProbabilityTheory.jumpAdjointOp`. -/
theorem jumpAdjointOp_zero_left (ν : Measure S) (f : S → ℝ) :
    jumpAdjointOp ν (0 : S → S → ℝ) f = 0 := by
  ext x; simp [jumpAdjointOp_apply, jumpRateMatrix_zero_entry]

/-- Additivity of `ProbabilityTheory.jumpAdjointOp` in the rate kernel $q$. -/
theorem jumpAdjointOp_add_left (ν : Measure S) (q₁ q₂ : S → S → ℝ) (f : S → ℝ) :
    jumpAdjointOp ν (q₁ + q₂) f = jumpAdjointOp ν q₁ f + jumpAdjointOp ν q₂ f := by
  ext x; simp only [jumpAdjointOp_apply, Pi.add_apply, jumpRateMatrix_add_entry]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `ProbabilityTheory.jumpAdjointOp` in the rate kernel $q$. -/
theorem jumpAdjointOp_smul_left (ν : Measure S) (c : ℝ) (q : S → S → ℝ) (f : S → ℝ) :
    jumpAdjointOp ν (c • q) f = c • jumpAdjointOp ν q f := by
  ext x
  simp only [jumpAdjointOp_apply, Pi.smul_apply, smul_eq_mul, jumpRateMatrix_smul_entry,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section JumpAdjointDuality
variable [MeasurableSingletonClass S]
/-- Exact $L^2(\nu)$-duality $\int_S f (L_q g)\,\mathrm{d}\nu = \int_S (L_\nu^* f) g\,\mathrm{d}\nu$
for any finite reference measure $\nu$ charging every state strictly (no invariance required). -/
theorem integral_mul_jumpGenerator_eq_integral_jumpAdjointOp_mul
    {ν : Measure S} [IsFiniteMeasure ν] (hν : ∀ x : S, 0 < ν.real {x})
    (q : S → S → ℝ) (f g : S → ℝ) :
    ∫ x, f x * jumpGenerator q g x ∂ν = ∫ x, jumpAdjointOp ν q f x * g x ∂ν := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  calc
    ∑ x : S, ν.real {x} * (f x * jumpGenerator q g x)
      = ∑ x : S, ∑ y : S, ν.real {x} * f x * jumpRateMatrix q x y * g y :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← jumpRateMatrix_mulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
              Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y : S, ∑ x : S, ν.real {x} * f x * jumpRateMatrix q x y * g y := Finset.sum_comm
    _ = ∑ x : S, ν.real {x} * (jumpAdjointOp ν q f x * g x) := Finset.sum_congr rfl fun x _ ↦ by
          rw [jumpAdjointOp_apply, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            have hx : ν.real {x} ≠ 0 := (hν x).ne'; field_simp [hx]

/-- For any full-support finite reference measure $\nu$ and any $f$,
$\int_S (L_\nu^* f)\,\mathrm{d}\nu = 0$. -/
theorem integral_jumpAdjointOp_eq_zero {ν : Measure S} [IsFiniteMeasure ν]
    (hν : ∀ x : S, 0 < ν.real {x}) (q : S → S → ℝ) (f : S → ℝ) :
    ∫ x, jumpAdjointOp ν q f x ∂ν = 0 := by
  simpa [jumpGenerator_const_apply] using
    (integral_mul_jumpGenerator_eq_integral_jumpAdjointOp_mul hν q f (fun _ ↦ 1)).symm

/-- The non-invariance drift $L_\nu^* 1$ always has zero mean under $\nu$. -/
theorem integral_jumpAdjointOp_const_one_eq_zero {ν : Measure S} [IsFiniteMeasure ν]
    (hν : ∀ x : S, 0 < ν.real {x}) (q : S → S → ℝ) :
    ∫ x, jumpAdjointOp ν q (fun _ ↦ 1) x ∂ν = 0 :=
  integral_jumpAdjointOp_eq_zero hν q (fun _ ↦ 1)

/-- Under jump invariance `IsJumpInvariant ν q`, the drift $L_\nu^* 1$ vanishes identically. -/
theorem jumpAdjointOp_const_one_eq_zero_of_isJumpInvariant {ν : Measure S} [IsFiniteMeasure ν]
    (hν : ∀ x : S, 0 < ν.real {x}) {q : S → S → ℝ} (hinv : IsJumpInvariant ν q) :
    jumpAdjointOp ν q (fun _ ↦ 1) = 0 := by
  ext x
  have hvec : ((fun y : S ↦ ν.real {y}) ᵥ* jumpRateMatrix q) x = 0 := by
    rw [isJumpInvariant_iff_vecMul_jumpRateMatrix.mp hinv, Pi.zero_apply]
  have hmul : ν.real {x} * jumpAdjointOp ν q (fun _ ↦ 1) x = 0 := by
    rw [jumpAdjointOp_const_one, Finset.mul_sum]
    have hrewrite : ∑ y : S, ν.real {x} * (ν.real {y} / ν.real {x} * jumpRateMatrix q y x) =
        ∑ y : S, ν.real {y} * jumpRateMatrix q y x := Finset.sum_congr rfl fun _ _ ↦ by
      have hx : ν.real {x} ≠ 0 := (hν x).ne'; field_simp [hx]
    rw [hrewrite]; exact hvec
  exact (mul_eq_zero.mp hmul).resolve_left (hν x).ne'

/-- Under `HasNonnegOffDiag q` and `IsJumpInvariant ν q`, `jumpAdjointOp ν q` coincides with
`jumpGenerator (adjointJumpRate ν q)`. -/
theorem jumpAdjointOp_eq_jumpGenerator_adjointJumpRate {ν : Measure S} [IsFiniteMeasure ν]
    (hν : ∀ x : S, 0 < ν.real {x}) {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hinv : IsJumpInvariant ν q) (f : S → ℝ) :
    jumpAdjointOp ν q f = jumpGenerator (adjointJumpRate ν q) f := by
  classical
  ext x
  rw [jumpAdjointOp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    div_self (hν x).ne', one_mul, jumpGenerator_eq_sum_erase]
  have hdiag : jumpRateMatrix q x x = -∑ y ∈ Finset.univ.erase x, adjointJumpRate ν q x y := by
    rw [jumpRateMatrix_diag,
      mul_left_cancel₀ (hν x).ne' (measureReal_mul_sum_erase_adjointJumpRate hq hinv x)]
  have hoff : ∑ y ∈ Finset.univ.erase x, (ν.real {y} / ν.real {x}) * jumpRateMatrix q y x * f y =
      ∑ y ∈ Finset.univ.erase x, adjointJumpRate ν q x y * f y := Finset.sum_congr rfl fun y hy ↦ by
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    rw [jumpRateMatrix_of_ne q hyx, adjointJumpRate_of_ne q hyx.symm (hν x).ne']
  rw [hdiag, hoff]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
end JumpAdjointDuality
end JumpAdjointOp

/-! ### 4. Yau's relative entropy inequality and Grönwall bridge -/

section YauPointwise
/-- Elementary logarithmic-square-root inequality for $a, b > 0$:
$a(\log b - \log a) \le (b - a) - (\sqrt{b} - \sqrt{a})^2$. -/
theorem mul_log_div_le_sub_sq_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ (b - a) - (Real.sqrt b - Real.sqrt a) ^ 2 := by
  set u := Real.sqrt (b / a)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hb ha)
  have hlog : Real.log b - Real.log a = 2 * Real.log u := by
    rw [← Real.log_div hb.ne' ha.ne', ← Real.sq_sqrt (div_nonneg hb.le ha.le), Real.log_pow]
    norm_num [u]
  have hprod : a * u = Real.sqrt a * Real.sqrt b := by
    rw [show u = Real.sqrt b / Real.sqrt a from Real.sqrt_div hb.le a]
    have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    calc a * (Real.sqrt b / Real.sqrt a)
        = (Real.sqrt a * Real.sqrt a) * (Real.sqrt b / Real.sqrt a) := by
            rw [Real.mul_self_sqrt ha.le]
      _ = Real.sqrt a * Real.sqrt b := by field_simp [hsa_ne]
  have hsq_rhs : (b - a) - (Real.sqrt b - Real.sqrt a) ^ 2 =
      2 * (Real.sqrt a * Real.sqrt b) - 2 * a := by
    linarith [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le,
      show (Real.sqrt b - Real.sqrt a) ^ 2 =
        Real.sqrt b ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt a ^ 2 by ring]
  calc a * (Real.log b - Real.log a) = 2 * a * Real.log u := by rw [hlog]; ring
    _ ≤ 2 * a * (u - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) (by positivity)
    _ = 2 * (a * u) - 2 * a := by ring
    _ = (b - a) - (Real.sqrt b - Real.sqrt a) ^ 2 := by rw [hprod, hsq_rhs]

/-- Pointwise jump-generator logarithmic carré du champ inequality: for `HasNonnegOffDiag q` and
$h : S \to (0, \infty)$,
$h(x) (L_q \log h)(x) \le (L_q h)(x) - 2 \Gamma_{L_q}(\sqrt{h}, \sqrt{h})(x)$. -/
theorem mul_jumpGenerator_log_le {S : Type*} [Fintype S] {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {h : S → ℝ} (hh : ∀ x : S, 0 < h x) (x : S) :
    h x * jumpGenerator q (fun y ↦ Real.log (h y)) x ≤
      jumpGenerator q h x -
        2 * bilinearCarreDuChamp (jumpGenerator q)
          (fun y ↦ Real.sqrt (h y)) (fun y ↦ Real.sqrt (h y)) x := by
  rw [jumpGenerator_apply, jumpGenerator_apply, bilinearCarreDuChamp_jumpGenerator_eq,
    Finset.mul_sum]
  have h2 : 2 * ((1 / 2 : ℝ) * ∑ y : S, q x y * (Real.sqrt (h y) - Real.sqrt (h x)) ^ 2) =
      ∑ y : S, q x y * (Real.sqrt (h y) - Real.sqrt (h x)) ^ 2 := by ring
  rw [h2, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · calc h x * (q x y * (Real.log (h y) - Real.log (h x)))
        = q x y * (h x * (Real.log (h y) - Real.log (h x))) := by ring
      _ ≤ q x y * ((h y - h x) - (Real.sqrt (h y) - Real.sqrt (h x)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_log_div_le_sub_sq_sqrt (hh x) (hh y)) (hq hxy)
      _ = q x y * (h y - h x) - q x y * (Real.sqrt (h y) - Real.sqrt (h x)) ^ 2 := by ring
end YauPointwise

section YauDerivative
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
/-- Integrated Yau entropy-production upper bound for any positive density $f : S \to (0, \infty)$,
full-support finite reference measure $\nu$, and velocity profile $\nu' : S \to \mathbb{R}$. -/
theorem yau_entropy_production_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {ν : Measure S} [IsFiniteMeasure ν] (hν : ∀ x : S, 0 < ν.real {x})
    {f : S → ℝ} (hf : ∀ x : S, 0 < f x) (ν' : S → ℝ) :
    ∫ x, f x * (jumpGenerator q (fun y ↦ Real.log (f y)) x - ν' x / ν.real {x}) ∂ν ≤
      - ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
          (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂ν +
        ∫ x, f x * (jumpAdjointOp ν q (fun _ ↦ 1) x - ν' x / ν.real {x}) ∂ν := by
  have hpt (x : S) :
      f x * (jumpGenerator q (fun y ↦ Real.log (f y)) x - ν' x / ν.real {x}) ≤
        (jumpGenerator q f x - 2 * bilinearCarreDuChamp (jumpGenerator q)
          (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x) - f x * (ν' x / ν.real {x}) := by
    have hlog := mul_jumpGenerator_log_le hq hf x
    linarith [show f x * (jumpGenerator q (fun y ↦ Real.log (f y)) x - ν' x / ν.real {x}) =
      f x * jumpGenerator q (fun y ↦ Real.log (f y)) x - f x * (ν' x / ν.real {x}) by ring]
  have hint := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hpt
  have hadj : ∫ x, jumpGenerator q f x ∂ν = ∫ x, f x * jumpAdjointOp ν q (fun _ ↦ 1) x ∂ν := by
    simpa [one_mul, mul_comm] using
      integral_mul_jumpGenerator_eq_integral_jumpAdjointOp_mul hν q (fun _ ↦ 1) f
  have hsplit1 : ∫ x, ((jumpGenerator q f x - 2 * bilinearCarreDuChamp (jumpGenerator q)
        (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x) - f x * (ν' x / ν.real {x})) ∂ν =
      (∫ x, jumpGenerator q f x ∂ν) - (∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
        (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂ν) -
        (∫ x, f x * (ν' x / ν.real {x}) ∂ν) := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite]
  have hsplit2 : ∫ x, f x * (jumpAdjointOp ν q (fun _ ↦ 1) x - ν' x / ν.real {x}) ∂ν =
      (∫ x, f x * jumpAdjointOp ν q (fun _ ↦ 1) x ∂ν) - (∫ x, f x * (ν' x / ν.real {x}) ∂ν) := by
    simp_rw [mul_sub]; exact integral_sub Integrable.of_finite Integrable.of_finite
  linarith

/-- Exact time derivative of $t \mapsto D_{\mathrm{KL}}(\mu_t \| \nu_t)$ at $t > 0$ where
$\mu_t$ and $\nu_t$ charge every state strictly and $\nu_t$ is atomwise differentiable. -/
theorem hasDerivAt_toReal_klDiv_jumpLaw {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {ν : ℝ → Measure S} (hν_prob : ∀ s : ℝ, IsProbabilityMeasure (ν s))
    {t : ℝ} (ht : 0 < t)
    (hp_pos : ∀ x : S, 0 < jumpLawDensity q μ₀ t x)
    (hν_pos : ∀ x : S, 0 < (ν t).real {x})
    {ν' : S → ℝ} (hν_deriv : ∀ x : S, HasDerivAt (fun s ↦ (ν s).real {x}) (ν' x) t) :
    let f : S → ℝ := fun x ↦ (jumpLaw q μ₀ t).real {x} / (ν t).real {x}
    HasDerivAt (fun s ↦ (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal)
      (∫ x, f x * (jumpGenerator q (fun y ↦ Real.log (f y)) x - ν' x / (ν t).real {x}) ∂(ν t))
      t := by
  intro f
  let p : ℝ → S → ℝ := fun s x ↦ jumpLawDensity q μ₀ s x
  let p' : S → ℝ := fun x ↦ ∑ y : S, p t y * jumpRateMatrix q y x
  let g : ℝ → ℝ := fun s ↦ ∑ x : S, p s x * (Real.log (p s x) - Real.log ((ν s).real {x}))
  have hev_p : ∀ᶠ s in 𝓝 t, ∀ x : S, 0 < p s x := Filter.eventually_all.mpr fun x ↦
    (continuous_jumpLawDensity q μ₀ x).continuousAt.eventually (Ioi_mem_nhds (hp_pos x))
  have hev_ν : ∀ᶠ s in 𝓝 t, ∀ x : S, 0 < (ν s).real {x} := Filter.eventually_all.mpr fun x ↦
    (hν_deriv x).continuousAt.eventually (Ioi_mem_nhds (hν_pos x))
  have heq : (fun s ↦ (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal) =ᶠ[𝓝 t] g := by
    filter_upwards [Ioi_mem_nhds ht, hev_p, hev_ν] with s hs hps hνs
    have _ : IsProbabilityMeasure (jumpLaw q μ₀ s) := isProbabilityMeasure_jumpLaw hq hs.le
    have _ : IsProbabilityMeasure (ν s) := hν_prob s
    rw [toReal_klDiv_prob_eq_sum_log_singleton hνs]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [jumpLaw_real_singleton hq μ₀ hs.le x, Real.log_div (hps x).ne' (hνs x).ne']
  have hderiv_g : HasDerivAt g
      (∑ x : S, (p' x * (Real.log (p t x) - Real.log ((ν t).real {x})) +
        p t x * (p' x / p t x - ν' x / (ν t).real {x}))) t :=
    HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_jumpLawDensity q μ₀ t x).mul
      (((hasDerivAt_jumpLawDensity q μ₀ t x).log (hp_pos x).ne').sub
        ((hν_deriv x).log (hν_pos x).ne'))
  have hsum_p' : ∑ x : S, p' x = 0 := by
    calc ∑ x : S, ∑ y : S, p t y * jumpRateMatrix q y x
        = ∑ y : S, p t y * ∑ x : S, jumpRateMatrix q y x := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by simp [sum_jumpRateMatrix_row]
  have hf_eq (x : S) : f x = p t x / (ν t).real {x} := by
    simp only [f, p, jumpLaw_real_singleton hq μ₀ ht.le x]
  have hp_eq_νf (x : S) : p t x = (ν t).real {x} * f x := by
    rw [hf_eq x, mul_div_cancel₀ _ (hν_pos x).ne']
  have hderiv_eq :
      (∑ x : S, (p' x * (Real.log (p t x) - Real.log ((ν t).real {x})) +
        p t x * (p' x / p t x - ν' x / (ν t).real {x}))) =
      ∫ x, f x * (jumpGenerator q (fun y ↦ Real.log (f y)) x - ν' x / (ν t).real {x}) ∂(ν t) := by
    have _ : IsProbabilityMeasure (ν t) := hν_prob t
    have hstep1 : ∑ x : S, (p' x * (Real.log (p t x) - Real.log ((ν t).real {x})) +
        p t x * (p' x / p t x - ν' x / (ν t).real {x})) =
        (∑ x : S, p' x * Real.log (f x)) + (∑ x : S, p' x) -
          ∑ x : S, p t x * (ν' x / (ν t).real {x}) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hf_eq x, Real.log_div (hp_pos x).ne' (hν_pos x).ne']
      have hpx : p t x ≠ 0 := (hp_pos x).ne'; field_simp [hpx]; ring
    have hstep2 : ∑ x : S, p' x * Real.log (f x) =
        ∑ y : S, p t y * jumpGenerator q (fun x ↦ Real.log (f x)) y := by
      calc ∑ x : S, (∑ y : S, p t y * jumpRateMatrix q y x) * Real.log (f x)
          = ∑ x : S, ∑ y : S, p t y * (jumpRateMatrix q y x * Real.log (f x)) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ y : S, p t y * ∑ x : S, jumpRateMatrix q y x * Real.log (f x) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ y : S, p t y * jumpGenerator q (fun x ↦ Real.log (f x)) y :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [← jumpRateMatrix_mulVec_apply, Matrix.mulVec, dotProduct]
    rw [hstep1, hsum_p', add_zero, hstep2, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hp_eq_νf x]; ring
  exact (hderiv_g.congr_deriv hderiv_eq).congr_of_eventuallyEq heq

/-- **Yau's relative entropy inequality**: at any time $t > 0$ where $\mu_t$ and $\nu_t$ are
strictly positive and $\nu_t$ is atomwise differentiable, the derivative $D$ of
$D_{\mathrm{KL}}(\mu_t \| \nu_t)$ satisfies
$D \le -2 \int \Gamma_{L_q}(\sqrt{f}, \sqrt{f})\,\mathrm{d}\nu_t +
\int f (L_{\nu_t}^* 1 - \nu'_t / \nu_t)\,\mathrm{d}\nu_t$. -/
theorem hasDerivAt_toReal_klDiv_jumpLaw_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {ν : ℝ → Measure S} (hν_prob : ∀ s : ℝ, IsProbabilityMeasure (ν s))
    {t : ℝ} (ht : 0 < t)
    (hp_pos : ∀ x : S, 0 < jumpLawDensity q μ₀ t x)
    (hν_pos : ∀ x : S, 0 < (ν t).real {x})
    {ν' : S → ℝ} (hν_deriv : ∀ x : S, HasDerivAt (fun s ↦ (ν s).real {x}) (ν' x) t) :
    let f : S → ℝ := fun x ↦ (jumpLaw q μ₀ t).real {x} / (ν t).real {x}
    ∃ D : ℝ,
      HasDerivAt (fun s ↦ (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal) D t ∧
      D ≤ - ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
            (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂(ν t) +
          ∫ x, f x * (jumpAdjointOp (ν t) q (fun _ ↦ 1) x - ν' x / (ν t).real {x}) ∂(ν t) := by
  intro f; have _ : IsProbabilityMeasure (ν t) := hν_prob t
  have hf_pos (x : S) : 0 < f x := by
    dsimp only [f]; rw [jumpLaw_real_singleton hq μ₀ ht.le x]; exact div_pos (hp_pos x) (hν_pos x)
  exact ⟨_, hasDerivAt_toReal_klDiv_jumpLaw hq hν_prob ht hp_pos hν_pos hν_deriv,
    yau_entropy_production_le hq hν_pos hf_pos ν'⟩

/-- `deriv` form of Yau's relative entropy inequality. -/
theorem deriv_toReal_klDiv_jumpLaw_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {ν : ℝ → Measure S} (hν_prob : ∀ s : ℝ, IsProbabilityMeasure (ν s))
    {t : ℝ} (ht : 0 < t)
    (hp_pos : ∀ x : S, 0 < jumpLawDensity q μ₀ t x)
    (hν_pos : ∀ x : S, 0 < (ν t).real {x})
    {ν' : S → ℝ} (hν_deriv : ∀ x : S, HasDerivAt (fun s ↦ (ν s).real {x}) (ν' x) t) :
    let f : S → ℝ := fun x ↦ (jumpLaw q μ₀ t).real {x} / (ν t).real {x}
    deriv (fun s ↦ (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal) t ≤
      - ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
          (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂(ν t) +
        ∫ x, f x * (jumpAdjointOp (ν t) q (fun _ ↦ 1) x - ν' x / (ν t).real {x}) ∂(ν t) := by
  intro f
  obtain ⟨D, hD, hle⟩ := hasDerivAt_toReal_klDiv_jumpLaw_le hq hν_prob ht hp_pos hν_pos hν_deriv
  rwa [hD.deriv]

/-- Stationary-reference specialization of Yau's inequality: for a jump-invariant full-support
probability measure $\nu$, the entropy derivative is at most
$-2 \int \Gamma_{L_q}(\sqrt{f}, \sqrt{f})\,\mathrm{d}\nu \le 0$. -/
theorem hasDerivAt_toReal_klDiv_jumpLaw_stationary_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ ν : Measure S} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hinv : IsJumpInvariant ν q) (hν_pos : ∀ x : S, 0 < ν.real {x})
    {t : ℝ} (ht : 0 < t) (hp_pos : ∀ x : S, 0 < jumpLawDensity q μ₀ t x) :
    let f : S → ℝ := fun x ↦ (jumpLaw q μ₀ t).real {x} / ν.real {x}
    ∃ D : ℝ,
      HasDerivAt (fun s ↦ (InformationTheory.klDiv (jumpLaw q μ₀ s) ν).toReal) D t ∧
      D ≤ - ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
            (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂ν ∧
      - ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
            (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂ν ≤ 0 := by
  intro f
  obtain ⟨D, hD, hle⟩ := hasDerivAt_toReal_klDiv_jumpLaw_le (ν := fun _ ↦ ν) hq
    (fun _ ↦ inferInstance) ht hp_pos hν_pos (ν' := 0) (fun x ↦ hasDerivAt_const t (ν.real {x}))
  have hadj0 := jumpAdjointOp_const_one_eq_zero_of_isJumpInvariant hν_pos hinv
  have hzero : ∫ x, f x * (jumpAdjointOp ν q (fun _ ↦ 1) x -
      (0 : S → ℝ) x / ν.real {x}) ∂ν = 0 := by
    simp only [hadj0, Pi.zero_apply, zero_div, sub_self, mul_zero, integral_zero]
  rw [hzero, add_zero] at hle
  have hΓ_nn : 0 ≤ ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
      (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂ν := by
    refine integral_nonneg fun x ↦ ?_; rw [bilinearCarreDuChamp_jumpGenerator_eq]
    rw [show 2 * ((1 / 2 : ℝ) * ∑ y : S, q x y * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2) =
      ∑ y : S, q x y * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2 by ring]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hxy : x = y; · subst hxy; simp
    · exact mul_nonneg (hq hxy) (sq_nonneg _)
  exact ⟨D, hD, hle, neg_nonpos.mpr hΓ_nn⟩
end YauDerivative

section YauGronwall
variable {S : Type*} [Fintype S] [MeasurableSpace S]
/-- **Yau–Grönwall integration lemma**: if $H(t) = D_{\mathrm{KL}}(\mu_t \| \nu_t)$ is continuous
on $[0, \tau]$ and has derivative $D(s) \le A H(s) + B$ on $(0, \tau)$ with $A, B \ge 0$, then
$H(t) \le (H(0) + B t) e^{A t}$ for all $t \in [0, \tau]$. -/
theorem toReal_klDiv_jumpLaw_le_of_yau_gronwall (q : S → S → ℝ) (μ₀ : Measure S)
    (ν : ℝ → Measure S) {τ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcont : ContinuousOn
      (fun t ↦ (InformationTheory.klDiv (jumpLaw q μ₀ t) (ν t)).toReal) (Set.Icc 0 τ))
    {D : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.Ioo 0 τ,
      HasDerivAt (fun r ↦ (InformationTheory.klDiv (jumpLaw q μ₀ r) (ν r)).toReal) (D s) s)
    (hbound : ∀ s ∈ Set.Ioo 0 τ,
      D s ≤ A * (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal + B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    (InformationTheory.klDiv (jumpLaw q μ₀ t) (ν t)).toReal ≤
      ((InformationTheory.klDiv (jumpLaw q μ₀ 0) (ν 0)).toReal + B * t) * Real.exp (A * t) := by
  let H : ℝ → ℝ := fun s ↦ (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal
  let g : ℝ → ℝ := fun s ↦ H s * Real.exp (-A * s) - B * s
  have hsub_Ioo : Set.Ioo 0 t ⊆ Set.Ioo 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub
      (continuousOn_const.mul continuousOn_id)
  have hg_deriv (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      HasDerivAt g ((D s - A * H s) * Real.exp (-A * s) - B) s := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-A * r)) ((-A) * Real.exp (-A * s)) s := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id s).const_mul (-A) :
        HasDerivAt (fun r ↦ -A * r) (-A) s).exp
    have hBs : HasDerivAt (fun r ↦ B * r) B s := by simpa using (hasDerivAt_id s).const_mul B
    convert ((hderiv s (hsub_Ioo hs)).mul hexp).sub hBs using 1; ring
  have hg_nonpos (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      (D s - A * H s) * Real.exp (-A * s) - B ≤ (0 : ℝ) * g s := by
    rw [zero_mul]
    have h1 : D s - A * H s ≤ B := by linarith [hbound s (hsub_Ioo hs)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-A * s)).le
    have hexp_le : Real.exp (-A * s) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [hs.1]
    nlinarith
  have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hg_cont continuousOn_const
    intervalIntegrable_const hg_deriv hg_nonpos
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, neg_zero, Real.exp_zero,
    mul_one, g, neg_mul, sub_zero] at hcmp
  have hle : H t * Real.exp (-(A * t)) ≤ H 0 + B * t := by linarith
  calc H t = H t * Real.exp (-(A * t)) * Real.exp (A * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (H 0 + B * t) * Real.exp (A * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- End-to-end Yau–Grönwall relative entropy bound combining continuity on $[0, \tau]$, Yau's
entropy production inequality on $(0, \tau)$, and Grönwall integration. -/
theorem toReal_klDiv_jumpLaw_le_of_yau_bound [MeasurableSingletonClass S]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {ν : ℝ → Measure S} (hν_prob : ∀ s : ℝ, IsProbabilityMeasure (ν s))
    {τ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp_pos : ∀ s ∈ Set.Ioo 0 τ, ∀ x : S, 0 < jumpLawDensity q μ₀ s x)
    (hν_cont : ∀ x : S, ContinuousOn (fun s ↦ (ν s).real {x}) (Set.Icc 0 τ))
    (hν_pos : ∀ s ∈ Set.Icc 0 τ, ∀ x : S, 0 < (ν s).real {x})
    {ν' : ℝ → S → ℝ}
    (hν_deriv : ∀ s ∈ Set.Ioo 0 τ, ∀ x : S, HasDerivAt (fun r ↦ (ν r).real {x}) (ν' s x) s)
    (hyau : ∀ s ∈ Set.Ioo 0 τ,
      let f : S → ℝ := fun x ↦ (jumpLaw q μ₀ s).real {x} / (ν s).real {x};
      - ∫ x, 2 * bilinearCarreDuChamp (jumpGenerator q)
            (fun y ↦ Real.sqrt (f y)) (fun y ↦ Real.sqrt (f y)) x ∂(ν s) +
          ∫ x, f x * (jumpAdjointOp (ν s) q (fun _ ↦ 1) x - ν' s x / (ν s).real {x}) ∂(ν s) ≤
        A * (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal + B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    (InformationTheory.klDiv (jumpLaw q μ₀ t) (ν t)).toReal ≤
      ((InformationTheory.klDiv μ₀ (ν 0)).toReal + B * t) * Real.exp (A * t) := by
  have hcont := continuousOn_toReal_klDiv_jumpLaw hq (μ₀ := μ₀)
    (fun s _ ↦ by have _ := hν_prob s; exact inferInstance) hν_cont hν_pos
  let D : ℝ → ℝ := fun s ↦
    let f : S → ℝ := fun x ↦ (jumpLaw q μ₀ s).real {x} / (ν s).real {x}
    ∫ x, f x * (jumpGenerator q (fun y ↦ Real.log (f y)) x - ν' s x / (ν s).real {x}) ∂(ν s)
  have hderiv : ∀ s ∈ Set.Ioo 0 τ,
      HasDerivAt (fun r ↦ (InformationTheory.klDiv (jumpLaw q μ₀ r) (ν r)).toReal) (D s) s :=
    fun s hs ↦ hasDerivAt_toReal_klDiv_jumpLaw hq hν_prob hs.1 (hp_pos s hs)
      (hν_pos s (Set.Ioo_subset_Icc_self hs)) (hν_deriv s hs)
  have hbound : ∀ s ∈ Set.Ioo 0 τ,
      D s ≤ A * (InformationTheory.klDiv (jumpLaw q μ₀ s) (ν s)).toReal + B := fun s hs ↦ by
    have _ : IsProbabilityMeasure (ν s) := hν_prob s
    have hf_pos (x : S) : 0 < (jumpLaw q μ₀ s).real {x} / (ν s).real {x} := by
      rw [jumpLaw_real_singleton hq μ₀ hs.1.le x]
      exact div_pos (hp_pos s hs x) (hν_pos s (Set.Ioo_subset_Icc_self hs) x)
    exact (yau_entropy_production_le hq (hν_pos s (Set.Ioo_subset_Icc_self hs)) hf_pos
      (ν' s)).trans (hyau s hs)
  have hgr := toReal_klDiv_jumpLaw_le_of_yau_gronwall q μ₀ ν hA hB hcont hderiv hbound ht
  rwa [jumpLaw_zero] at hgr
end YauGronwall

/-! ### 5. Two-state flip-chain non-vacuity and non-invariance witnesses on `Bool` -/

section BoolFlipWitness
/-- Two-state symmetric flip rate kernel on `Bool` with $q(\mathrm{true}, \mathrm{false}) =
q(\mathrm{false}, \mathrm{true}) = 1$. -/
def boolFlipRate (x y : Bool) : ℝ := if x ≠ y then 1 else 0

/-- Definitional expansion of `ProbabilityTheory.boolFlipRate`. -/
theorem boolFlipRate_def : boolFlipRate = fun x y : Bool ↦ if x ≠ y then 1 else 0 := rfl

@[simp, grind =] theorem boolFlipRate_apply (x y : Bool) :
    boolFlipRate x y = if x ≠ y then 1 else 0 := rfl

/-- `ProbabilityTheory.boolFlipRate` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_boolFlipRate : HasNonnegOffDiag boolFlipRate :=
  fun _ _ hxy ↦ by simp [boolFlipRate, hxy]

/-- Every pair of states on `Bool` is jump-reachable under `ProbabilityTheory.boolFlipRate`. -/
theorem isJumpReachable_boolFlipRate (x y : Bool) : IsJumpReachable boolFlipRate x y := by
  by_cases hxy : x = y
  · subst hxy; exact IsJumpReachable.refl boolFlipRate x
  · exact IsJumpReachable.single hxy (by simp [boolFlipRate, hxy])

/-- Under `ProbabilityTheory.boolFlipRate`, any initial probability measure on `Bool` has strictly
positive density at both states for every $t > 0$. -/
theorem jumpLawDensity_boolFlipRate_pos {μ₀ : Measure Bool} [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (y : Bool) : 0 < jumpLawDensity boolFlipRate μ₀ t y :=
  jumpLawDensity_pos_of_reachable hasNonnegOffDiag_boolFlipRate ht isJumpReachable_boolFlipRate y

/-- Separating witness for non-invariant `ProbabilityTheory.jumpAdjointOp`: on `Bool` with
`boolFlipRate` and asymmetric full-support law $\nu = \frac{1}{3}\delta_{\mathrm{false}} +
\frac{2}{3}\delta_{\mathrm{true}}$, $(L_\nu^* 1)(\mathrm{false}) = 1 \ne 0$ while
$\int (L_\nu^* 1)\,\mathrm{d}\nu = 0$. -/
theorem exists_jumpAdjointOp_const_one_ne_zero_bool :
    ∃ ν : Measure Bool, IsProbabilityMeasure ν ∧ (∀ x : Bool, 0 < ν.real {x}) ∧
      jumpAdjointOp ν boolFlipRate (fun _ ↦ 1) false ≠ 0 ∧
      ∫ x, jumpAdjointOp ν boolFlipRate (fun _ ↦ 1) x ∂ν = 0 := by
  let ν : Measure Bool :=
    (3⁻¹ : ENNReal) • Measure.dirac false + (2 / 3 : ENNReal) • Measure.dirac true
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [show (3⁻¹ : ENNReal) = 1 / 3 by rw [one_div], ← ENNReal.add_div,
      show (1 : ENNReal) + 2 = 3 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hν_false : ν.real {false} = 1 / 3 := by
    simp [ν, measureReal_def, ENNReal.toReal_inv, one_div]
  have hν_true : ν.real {true} = 2 / 3 := by simp [ν, measureReal_def, ENNReal.toReal_div]
  have hν_pos (x : Bool) : 0 < ν.real {x} := by
    cases x <;> [rw [hν_false]; rw [hν_true]] <;> norm_num
  have hQ_ff : jumpRateMatrix boolFlipRate false false = -1 := by
    rw [jumpRateMatrix_diag]; simp [boolFlipRate]
  have hQ_tf : jumpRateMatrix boolFlipRate true false = 1 := by
    rw [jumpRateMatrix_of_ne boolFlipRate (by decide)]; simp [boolFlipRate]
  have hval : jumpAdjointOp ν boolFlipRate (fun _ ↦ 1) false = 1 := by
    rw [jumpAdjointOp_const_one, Fintype.sum_bool, hQ_tf, hQ_ff, hν_true, hν_false]; norm_num
  exact ⟨ν, hprob, hν_pos, by rw [hval]; norm_num,
    integral_jumpAdjointOp_const_one_eq_zero hν_pos boolFlipRate⟩

/-- Active end-to-end Yau relative entropy witness on `Bool`: starting from
$\delta_{\mathrm{false}}$ under `boolFlipRate` with uniform invariant reference
$\nu = \frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$, $\mu_t$ has strictly
positive density and nonpositive entropy derivative for all $t > 0$, and satisfies
$D_{\mathrm{KL}}(\mu_t \| \nu) \le \log 2$ for all $t \ge 0$. -/
theorem yau_entropy_boolFlipRate_witness :
    ∃ ν : Measure Bool, IsProbabilityMeasure ν ∧ IsJumpInvariant ν boolFlipRate ∧
      (InformationTheory.klDiv (Measure.dirac false) ν).toReal = Real.log 2 ∧
      (∀ t : ℝ, 0 < t →
        (∀ y : Bool, 0 < jumpLawDensity boolFlipRate (Measure.dirac false) t y) ∧
        deriv (fun s ↦ (InformationTheory.klDiv
          (jumpLaw boolFlipRate (Measure.dirac false) s) ν).toReal) t ≤ 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        (InformationTheory.klDiv
          (jumpLaw boolFlipRate (Measure.dirac false) t) ν).toReal ≤ Real.log 2) := by
  let ν : Measure Bool :=
    (2⁻¹ : ENNReal) • Measure.dirac false + (2⁻¹ : ENNReal) • Measure.dirac true
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hν_real (x : Bool) : ν.real {x} = 1 / 2 := by
    cases x <;> simp [ν, measureReal_def, ENNReal.toReal_inv, one_div]
  have hν_pos (x : Bool) : 0 < ν.real {x} := by rw [hν_real x]; norm_num
  have hinv : IsJumpInvariant ν boolFlipRate := by
    rw [isJumpInvariant_iff_sum]; intro g
    simp_rw [hν_real, jumpGenerator_apply, Fintype.sum_bool, boolFlipRate_apply]; simp; ring
  have hkl0 : (InformationTheory.klDiv (Measure.dirac false) ν).toReal = Real.log 2 := by
    rw [toReal_klDiv_prob_eq_sum_log_singleton hν_pos, Fintype.sum_bool, hν_real true,
      hν_real false]
    simp [measureReal_def]
  refine ⟨ν, hprob, hinv, hkl0, ?_, ?_⟩
  · intro t ht
    have hp := fun y ↦ jumpLawDensity_boolFlipRate_pos (μ₀ := Measure.dirac false) ht y
    obtain ⟨D, hD, hle, hnonpos⟩ := hasDerivAt_toReal_klDiv_jumpLaw_stationary_le
      hasNonnegOffDiag_boolFlipRate hinv hν_pos ht hp
    exact ⟨hp, by rw [hD.deriv]; exact hle.trans hnonpos⟩
  · intro t ht
    have hbound := toReal_klDiv_jumpLaw_le_of_yau_bound (q := boolFlipRate)
      (μ₀ := Measure.dirac false) (ν := fun _ ↦ ν) (τ := t) (A := 0) (B := 0)
      hasNonnegOffDiag_boolFlipRate (fun _ ↦ hprob) le_rfl le_rfl
      (fun s hs y ↦ jumpLawDensity_boolFlipRate_pos hs.1 y)
      (fun _ ↦ continuousOn_const) (fun _ _ x ↦ hν_pos x)
      (ν' := fun _ _ ↦ 0) (fun s _ x ↦ hasDerivAt_const s (ν.real {x}))
      (fun s hs ↦ by
        have hp := fun y ↦ jumpLawDensity_boolFlipRate_pos (μ₀ := Measure.dirac false) hs.1 y
        obtain ⟨_, _, _, hnonpos⟩ := hasDerivAt_toReal_klDiv_jumpLaw_stationary_le
          hasNonnegOffDiag_boolFlipRate hinv hν_pos hs.1 hp
        have hadj0 := jumpAdjointOp_const_one_eq_zero_of_isJumpInvariant hν_pos hinv
        simpa only [hadj0, Pi.zero_apply, zero_div, sub_self, mul_zero, integral_zero,
          add_zero, zero_mul] using hnonpos)
      ⟨ht, le_rfl⟩
    simpa [hkl0] using hbound
end BoolFlipWitness

end ProbabilityTheory

end
