module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.TimeAverage
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Countable-State Poisson Uniformization and Stopped Dynkin Formulas

Poisson uniformization for continuous-time pure-jump Markov processes on countable state spaces
with uniformly bounded outgoing jump rates, right-continuous non-explosive sample paths, raw
natural filtration hitting stopping times, the Stroock–Varadhan martingale problem, and bounded
and unbounded nonnegative stopped Dynkin formulas under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsBoundedRateGenerator`, `ProbabilityTheory.outgoingJumpRate`,
  `ProbabilityTheory.rateGenerator`, `ProbabilityTheory.tendsto_rateGenerator_min_nat`,
  `ProbabilityTheory.countableUniformizedKernel`,
  `ProbabilityTheory.markovStepOp_countableUniformizedKernel_sub`.
* `ProbabilityTheory.countableUniformizedProcess`,
  `ProbabilityTheory.exists_Ico_countableUniformizedProcess_eq`,
  `ProbabilityTheory.finite_image_Icc_countableUniformizedProcess`,
  `ProbabilityTheory.countableUniformizedProcess_hittingAfter_mem`,
  `ProbabilityTheory.isStoppingTime_hittingAfter_countableUniformizedProcess`.
* `ProbabilityTheory.martingale_dynkinProcess_countableUniformizedProcess`,
  `ProbabilityTheory.isMartingaleProblemSolution_countableUniformizedProcess`,
  `ProbabilityTheory.stopAt`, `ProbabilityTheory.stopped_dynkin_of_bdd`,
  `ProbabilityTheory.stopped_dynkin_of_nonneg`, `ProbabilityTheory.stopped_dynkin_dirac_of_nonneg`.
* `ProbabilityTheory.poissonWalkRate`, `ProbabilityTheory.exists_poissonWalk_stopped_dynkin`,
  `ProbabilityTheory.boolFlipRate`, `ProbabilityTheory.isBoundedRateGenerator_boolFlipRate`.

## References

* Sanne van Kempen, Jaron Sanders, Fiona Sloothaak, Maarten G. Wolf, *Learning Adaptive SED for
  heterogeneous load balancing*, arXiv:2609.06881 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

private lemma tendsto_min_nat (a : ℝ) : Tendsto (fun n : ℕ ↦ min a (n : ℝ)) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    exact (min_eq_left ((Nat.le_ceil a).trans (by exact_mod_cast hn))).symm)

/-! ### 1. Bounded-rate off-diagonal jump kernel, generator, and uniformized Markov kernel -/

section BoundedRateGenerator
variable {S : Type*}

/-- Off-diagonal jump kernel $q : S \to S \to \mathbb{R}$ with nonnegative summable rows uniformly
bounded by $\Lambda > 0$. -/
structure IsBoundedRateGenerator (q : S → S → ℝ) (Λ : ℝ) : Prop where
  /-- Strict positivity of the uniformization rate bound $\Lambda > 0$. -/
  rate_pos : 0 < Λ
  /-- Vanishing diagonal entries $q(x, x) = 0$ at every state $x \in S$. -/
  diag_zero : ∀ x, q x x = 0
  /-- Pointwise nonnegativity $q(x, y) \ge 0$ of all transition rates. -/
  nonneg : ∀ x y, 0 ≤ q x y
  /-- Rowwise summability of $y \mapsto q(x, y)$ at every state $x \in S$. -/
  summable_row : ∀ x, Summable (q x)
  /-- Uniform bound $\sum_y q(x, y) \le \Lambda$ on total outgoing jump rates. -/
  tsum_le : ∀ x, (∑' y, q x y) ≤ Λ

@[simp, grind =] lemma isBoundedRateGenerator_iff (q : S → S → ℝ) (Λ : ℝ) :
    IsBoundedRateGenerator q Λ ↔ 0 < Λ ∧ (∀ x, q x x = 0) ∧ (∀ x y, 0 ≤ q x y) ∧
      (∀ x, Summable (q x)) ∧ ∀ x, (∑' y, q x y) ≤ Λ :=
  ⟨fun h ↦ ⟨h.rate_pos, h.diag_zero, h.nonneg, h.summable_row, h.tsum_le⟩, fun h ↦ ⟨h.1, h.2.1,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Total outgoing jump rate $\sum_{y \in S} q(x, y)$ from state $x \in S$. -/
noncomputable def outgoingJumpRate (q : S → S → ℝ) (x : S) : ℝ := ∑' y, q x y

lemma outgoingJumpRate_def (q : S → S → ℝ) : outgoingJumpRate q = fun x ↦ ∑' y, q x y := by rfl

@[simp, grind =] lemma outgoingJumpRate_apply (q : S → S → ℝ) (x : S) :
    outgoingJumpRate q x = ∑' y, q x y := by rfl

lemma outgoingJumpRate_nonneg {q : S → S → ℝ} {x : S} (hq : ∀ y, 0 ≤ q x y) :
    0 ≤ outgoingJumpRate q x := tsum_nonneg hq

lemma outgoingJumpRate_le {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x : S) :
    outgoingJumpRate q x ≤ Λ := hq.tsum_le x

/-- Pure-jump Markov generator $(L_q f)(x) = \sum_{y \in S} q(x, y)\,(f(y) - f(x))$. -/
noncomputable def rateGenerator (q : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑' y, q x y * (f y - f x)

lemma rateGenerator_def (q : S → S → ℝ) (f : S → ℝ) :
    rateGenerator q f = fun x ↦ ∑' y, q x y * (f y - f x) := by rfl

@[simp, grind =] lemma rateGenerator_apply (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    rateGenerator q f x = ∑' y, q x y * (f y - f x) := by rfl

lemma rateGenerator_const (q : S → S → ℝ) (c : ℝ) (x : S) :
    rateGenerator q (fun _ ↦ c) x = 0 := by simp

lemma rateGenerator_const_mul (q : S → S → ℝ) (c : ℝ) (f : S → ℝ) (x : S) :
    rateGenerator q (fun y ↦ c * f y) x = c * rateGenerator q f x := by
  simp_rw [rateGenerator_apply, ← mul_sub, mul_left_comm _ c, tsum_mul_left]

lemma rateGenerator_add {q : S → S → ℝ} {f g : S → ℝ} {x : S}
    (hf : Summable fun y ↦ q x y * (f y - f x)) (hg : Summable fun y ↦ q x y * (g y - g x)) :
    rateGenerator q (f + g) x = rateGenerator q f x + rateGenerator q g x := by
  rw [rateGenerator_apply, rateGenerator_apply, rateGenerator_apply, ← hf.tsum_add hg]
  exact tsum_congr fun y ↦ by simp only [Pi.add_apply]; ring

lemma IsBoundedRateGenerator.summable_mul_abs_sub {q : S → S → ℝ} {Λ B : ℝ}
    (hq : IsBoundedRateGenerator q Λ) {f : S → ℝ} (hf : ∀ y, |f y| ≤ B) (x : S) :
    Summable fun y ↦ q x y * |f y - f x| :=
  Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hq.nonneg x y) (abs_nonneg _))
    (fun y ↦ mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hf y, hf x]))
      (hq.nonneg x y)) ((hq.summable_row x).mul_right (2 * B))

/-- Uniform sup-norm bound $|(L_q f)(x)| \le 2 \Lambda B$ when $|f| \le B$. -/
theorem abs_rateGenerator_le {q : S → S → ℝ} {Λ B : ℝ} (hq : IsBoundedRateGenerator q Λ)
    {f : S → ℝ} (hf : ∀ y, |f y| ≤ B) (x : S) : |rateGenerator q f x| ≤ 2 * Λ * B := by
  have hB : 0 ≤ B := (abs_nonneg (f x)).trans (hf x)
  have hs : Summable fun y ↦ ‖q x y * (f y - f x)‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x _)] using
      hq.summable_mul_abs_sub hf x
  refine ((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hs)).trans
    ((hs.tsum_le_tsum (fun y ↦ ?_) ((hq.summable_row x).mul_right (2 * B))).trans ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg x y)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hf y, hf x])) (hq.nonneg x y)
  · rw [tsum_mul_right]
    linarith [mul_le_mul_of_nonneg_right (hq.tsum_le x) (show 0 ≤ 2 * B by positivity)]

private lemma abs_min_sub_min_le_abs (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩

/-- Uniform majorization of `rateGenerator` along natural truncations $y \mapsto \min(f(y), n)$. -/
theorem abs_rateGenerator_min_nat_le {q : S → S → ℝ} {f : S → ℝ} {x : S} (hq : ∀ y, 0 ≤ q x y)
    (hsum : Summable fun y ↦ q x y * |f y - f x|) (n : ℕ) :
    |rateGenerator q (fun y ↦ min (f y) (n : ℝ)) x| ≤ ∑' y, q x y * |f y - f x| := by
  have hle : ∀ y, ‖q x y * (min (f y) (n : ℝ) - min (f x) (n : ℝ))‖ ≤ q x y * |f y - f x| :=
    fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq y)]
      exact mul_le_mul_of_nonneg_left (abs_min_sub_min_le_abs _ _ _) (hq y)
  have hsn := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (Real.norm_eq_abs _).symm.trans_le
    ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hsum))

/-- Pointwise dominated convergence of `rateGenerator` along $y \mapsto \min(f(y), n)$. -/
theorem tendsto_rateGenerator_min_nat {q : S → S → ℝ} {f : S → ℝ} {x : S} (hq : ∀ y, 0 ≤ q x y)
    (hsum : Summable fun y ↦ q x y * |f y - f x|) :
    Tendsto (fun n : ℕ ↦ rateGenerator q (fun y ↦ min (f y) (n : ℝ)) x)
      atTop (𝓝 (rateGenerator q f x)) :=
  tendsto_tsum_of_dominated_convergence hsum
    (fun y ↦ ((tendsto_min_nat (f y)).sub (tendsto_min_nat (f x))).const_mul (q x y))
    (Eventually.of_forall fun _ y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq y)]
      exact mul_le_mul_of_nonneg_left (abs_min_sub_min_le_abs _ _ _) (hq y))

private noncomputable def uniformizedWeight (q : S → S → ℝ) (Λ : ℝ) (x y : S) : ℝ :=
  @ite ℝ (y = x) (Classical.propDecidable _) (1 - outgoingJumpRate q x / Λ) (q x y / Λ)

private lemma uniformizedWeight_nonneg {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedRateGenerator q Λ) (x y : S) : 0 ≤ uniformizedWeight q Λ x y := by
  dsimp only [uniformizedWeight]; split_ifs
  · exact sub_nonneg.mpr ((div_le_one hq.rate_pos).mpr (hq.tsum_le x))
  · exact div_nonneg (hq.nonneg x y) hq.rate_pos.le

private lemma hasSum_uniformizedWeight {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsBoundedRateGenerator q Λ) (x : S) : HasSum (uniformizedWeight q Λ x) 1 := by
  classical
  have heq : uniformizedWeight q Λ x =
      fun y ↦ (if y = x then 1 - outgoingJumpRate q x / Λ else 0) + q x y / Λ := by
    ext y; dsimp only [uniformizedWeight]; split_ifs with h <;> simp [h, hq.diag_zero]
  simpa [heq] using (hasSum_ite_eq x (1 - outgoingJumpRate q x / Λ)).add
    ((hq.summable_row x).hasSum.div_const Λ)
end BoundedRateGenerator

section CountableUniformizedKernel
variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private noncomputable def uniformizedPMF (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) (x : S) : PMF S :=
  ⟨fun y ↦ ENNReal.ofReal (uniformizedWeight q Λ x y), CompleteLattice.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (uniformizedWeight_nonneg hq x)
      (hasSum_uniformizedWeight hq x).summable, (hasSum_uniformizedWeight hq x).tsum_eq,
      ENNReal.ofReal_one])⟩

/-- Uniformized discrete-time Markov transition kernel $\kappa_{q,\Lambda}$ on countable $S$. -/
noncomputable def countableUniformizedKernel (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) : Kernel S S :=
  Kernel.ofPMF (uniformizedPMF q Λ hq)

/-- `countableUniformizedKernel` is a Markov transition kernel. -/
instance instIsMarkovKernelCountableUniformizedKernel (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) : IsMarkovKernel (countableUniformizedKernel q Λ hq) :=
  ⟨fun _ ↦ by rw [countableUniformizedKernel, Kernel.ofPMF_apply]; infer_instance⟩

@[simp, grind =] lemma countableUniformizedKernel_apply_singleton (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) (x y : S) :
    countableUniformizedKernel q Λ hq x {y} = ENNReal.ofReal
      (@ite ℝ (y = x) (Classical.propDecidable _) (1 - outgoingJumpRate q x / Λ) (q x y / Λ)) :=
  Kernel.ofPMF_apply_singleton _ x y

/-- Real singleton evaluation of `countableUniformizedKernel`. -/
@[simp, grind =] theorem countableUniformizedKernel_real_singleton (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) (x y : S) :
    (countableUniformizedKernel q Λ hq x).real {y} =
      @ite ℝ (y = x) (Classical.propDecidable _) (1 - outgoingJumpRate q x / Λ) (q x y / Λ) := by
  rw [measureReal_def, countableUniformizedKernel_apply_singleton]
  exact ENNReal.toReal_ofReal (uniformizedWeight_nonneg hq x y)

/-- Step-drift identity $(P_{\kappa_{q,\Lambda}} f)(x) - f(x) = \Lambda^{-1} (L_q f)(x)$. -/
theorem markovStepOp_countableUniformizedKernel_sub (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) {f : S → ℝ} {B : ℝ} (hf : ∀ y, |f y| ≤ B) (x : S) :
    markovStepOp (countableUniformizedKernel q Λ hq) f x - f x = rateGenerator q f x / Λ := by
  let κ := countableUniformizedKernel q Λ hq
  have hsum_κ : HasSum (fun y ↦ (κ x).real {y}) 1 := by
    dsimp only [κ]; simp_rw [countableUniformizedKernel_real_singleton]
    exact hasSum_uniformizedWeight hq x
  have hsum_f : Summable fun y ↦ (κ x).real {y} * f y :=
    Summable.of_norm_bounded (hsum_κ.summable.mul_right (max B 0)) fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left ((hf y).trans (le_max_left B 0)) measureReal_nonneg
  have hbm : IsBoundedMeasurable f := ⟨measurable_of_countable f, B, hf⟩
  rw [markovStepOp_apply, integral_countable hbm.integrable_finite]
  simp only [smul_eq_mul]
  rw [show f x = ∑' y, (κ x).real {y} * f x by rw [tsum_mul_right, hsum_κ.tsum_eq, one_mul],
    ← hsum_f.tsum_sub (hsum_κ.summable.mul_right (f x))]
  have hterm : ∀ y, (κ x).real {y} * f y - (κ x).real {y} * f x = (q x y * (f y - f x)) / Λ := by
    intro y; rw [← mul_sub, countableUniformizedKernel_real_singleton]
    split_ifs with hy; · subst hy; simp
    · ring
  simp_rw [hterm, tsum_div_const, rateGenerator_apply]

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}h} \mathcal{P}_{\Lambda h} f(x) =
\mathcal{P}_{\Lambda h}(L_q f)(x)$ for bounded $f : S \to \mathbb{R}$. -/
theorem hasDerivAt_poissonSemigroup_countableUniformizedKernel (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) {f : S → ℝ} {B : ℝ} (hf : ∀ y, |f y| ≤ B) (x : S) (h : ℝ) :
    HasDerivAt (fun r ↦ poissonSemigroup (countableUniformizedKernel q Λ hq) (Λ * r) f x)
      (poissonSemigroup (countableUniformizedKernel q Λ hq) (Λ * h) (rateGenerator q f) x) h := by
  let κ := countableUniformizedKernel q Λ hq
  have hbm : IsBoundedMeasurable f := ⟨measurable_of_countable f, B, hf⟩
  have hf' : ∀ y, |f y| ≤ max B 0 := fun y ↦ (hf y).trans (le_max_left B 0)
  let a : ℕ → ℝ := fun n ↦ ∫ y, f y ∂((κ ^ n) x)
  have ha : ∀ n, |a n| ≤ max B 0 := fun n ↦ abs_markovStepOp_le (κ ^ n) hf' x
  let t₀ := Λ * h
  let u : ℕ → ℝ | 0 => 0 | k + 1 => ((|t₀| + 1) ^ k / (k.factorial : ℝ)) * max B 0
  have hu : Summable u := (summable_nat_add_iff 1).mp
    ((Real.summable_pow_div_factorial (|t₀| + 1)).mul_right (max B 0))
  let g : ℕ → ℝ → ℝ := fun n z ↦ (z ^ n / (n.factorial : ℝ)) * a n
  let g' : ℕ → ℝ → ℝ | 0, _ => 0 | k + 1, z => (z ^ k / (k.factorial : ℝ)) * a (k + 1)
  have hbound : ∀ n z, |z| ≤ |t₀| + 1 → ‖g' n z‖ ≤ u n := fun n z hz ↦ by
    cases n with
    | zero => simp [g', u]
    | succ k =>
      dsimp only [g', u]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz k)
        (Nat.cast_nonneg _)) (ha (k + 1)) (abs_nonneg _) (by positivity)
  have hderiv_S : HasDerivAt (fun z ↦ ∑' n, g n z) (∑' n, g' n t₀) t₀ := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (t₀ - 1) (t₀ + 1)) hu isOpen_Ioo
      isPreconnected_Ioo (fun n z _ ↦ ?_) (fun n z hz ↦ hbound n z (abs_le.mpr
        ⟨by linarith [hz.1, neg_le_abs t₀], by linarith [hz.2, le_abs_self t₀]⟩)) (by simp)
      (summable_poissonSemigroup_series κ t₀ hf' x) (by simp)
    cases n with
    | zero => simp [g, g', hasDerivAt_const]
    | succ k =>
      refine (((hasDerivAt_pow (k + 1) z).div_const ((k + 1).factorial : ℝ)).mul_const
        (a (k + 1))).congr_deriv ?_
      have hk : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hkne : (k + 1 : ℝ) ≠ 0 := by positivity
      dsimp only [g']; rw [hk]; field_simp [Nat.factorial_ne_zero]; push_cast; ring
  have hS'_eq : (∑' n, g' n t₀) = ∑' k, (t₀ ^ k / (k.factorial : ℝ)) *
      ∫ y, markovStepOp κ f y ∂((κ ^ k) x) := by
    rw [(Summable.of_norm_bounded hu fun n ↦ hbound n t₀ (by linarith)).tsum_eq_zero_add]
    refine (zero_add _).trans (tsum_congr fun k ↦ congrArg ((t₀ ^ k / (k.factorial : ℝ)) * ·) ?_)
    dsimp only [a]
    rw [← markovStepOp_iterate_eq_integral_pow κ (k + 1) hbm x, Function.iterate_succ_apply,
      markovStepOp_iterate_eq_integral_pow κ k (isBoundedMeasurable_markovStepOp κ hbm) x]
  have hderiv_P : HasDerivAt (fun z ↦ poissonSemigroup κ z f x)
      (poissonSemigroup κ t₀ (markovStepOp κ f - f) x) t₀ := by
    refine (((by simpa using (hasDerivAt_id t₀).neg.exp :
        HasDerivAt (fun z ↦ Real.exp (-z)) (-Real.exp (-t₀)) t₀)).mul hderiv_S).congr_deriv ?_
    rw [hS'_eq, poissonSemigroup_sub_fun κ t₀ (isBoundedMeasurable_markovStepOp κ hbm) hbm x,
      poissonSemigroup_apply, poissonSemigroup_apply]
    dsimp only [g, a]; ring
  refine (hderiv_P.comp h ((hasDerivAt_id h).const_mul Λ)).congr_deriv ?_
  rw [mul_one, mul_comm (poissonSemigroup _ _ _ _), ← poissonSemigroup_const_mul]
  exact poissonSemigroup_congr κ t₀ (fun y ↦ by
    simp only [Pi.sub_apply]; rw [markovStepOp_countableUniformizedKernel_sub q Λ hq hf y]
    exact mul_div_cancel₀ _ hq.rate_pos.ne') x

/-- Fundamental theorem of calculus for the scaled Poisson semigroup of
`countableUniformizedKernel`. -/
theorem poissonSemigroup_countableUniformizedKernel_sub (q : S → S → ℝ) (Λ : ℝ)
    (hq : IsBoundedRateGenerator q Λ) {f : S → ℝ} {B : ℝ} (hf : ∀ y, |f y| ≤ B) (x : S) (T : ℝ) :
    poissonSemigroup (countableUniformizedKernel q Λ hq) (Λ * T) f x - f x =
      ∫ h in (0 : ℝ)..T,
        poissonSemigroup (countableUniformizedKernel q Λ hq) (Λ * h) (rateGenerator q f) x := by
  have hd := hasDerivAt_poissonSemigroup_countableUniformizedKernel q Λ hq hf x
  have hcont : Continuous (fun h ↦
      poissonSemigroup (countableUniformizedKernel q Λ hq) (Λ * h) (rateGenerator q f) x) :=
    Differentiable.continuous fun h ↦ (hasDerivAt_poissonSemigroup_countableUniformizedKernel
      q Λ hq (abs_rateGenerator_le hq hf) x h).differentiableAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hd h)
    (hcont.intervalIntegrable 0 T), mul_zero,
    poissonSemigroup_zero_time _ (measurable_of_countable f)]
end CountableUniformizedKernel

/-! ### 2. Right-continuous non-explosive uniformized jump paths and hitting stopping times -/

section UniformizedJumpPaths
variable {S Ω : Type*}

/-- Continuous-time non-explosive uniformized jump process $X_t(\omega)$. -/
noncomputable def countableUniformizedProcess (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S)
    (t : ℝ≥0) (ω : Ω) : S :=
  @ite S (Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (Classical.propDecidable _)
    (Y (renewalCountNat Δτ t ω) ω) x₀

lemma countableUniformizedProcess_def (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S) :
    countableUniformizedProcess x₀ Δτ Y = fun t ω ↦
      @ite S (Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (Classical.propDecidable _)
        (Y (renewalCountNat Δτ t ω) ω) x₀ := by rfl

@[grind =] lemma countableUniformizedProcess_apply (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S)
    (t : ℝ≥0) (ω : Ω) : countableUniformizedProcess x₀ Δτ Y t ω =
      @ite S (Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (Classical.propDecidable _)
        (Y (renewalCountNat Δτ t ω) ω) x₀ := by rfl

lemma countableUniformizedProcess_of_tendsto (x₀ : S) {Δτ : ℕ → Ω → ℝ≥0} (Y : ℕ → Ω → S)
    {ω : Ω} (hω : Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (t : ℝ≥0) :
    countableUniformizedProcess x₀ Δτ Y t ω = Y (renewalCountNat Δτ t ω) ω :=
  (countableUniformizedProcess_apply x₀ Δτ Y t ω).trans
    (@ite_eq_left_iff S _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hω h)

lemma countableUniformizedProcess_of_not_tendsto (x₀ : S) {Δτ : ℕ → Ω → ℝ≥0} (Y : ℕ → Ω → S)
    {ω : Ω} (hω : ¬ Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (t : ℝ≥0) :
    countableUniformizedProcess x₀ Δτ Y t ω = x₀ :=
  (countableUniformizedProcess_apply x₀ Δτ Y t ω).trans
    (@ite_eq_right_iff S _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hω)

lemma countableUniformizedProcess_zero_of_tendsto (x₀ : S) {Δτ : ℕ → Ω → ℝ≥0} (Y : ℕ → Ω → S)
    {ω : Ω} (hω : Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (h0 : 0 < Δτ 0 ω) :
    countableUniformizedProcess x₀ Δτ Y 0 ω = Y 0 ω := by
  rw [countableUniformizedProcess_of_tendsto x₀ Y hω 0,
    (renewalCountNat_eq_iff hω (n := 0)).mpr ⟨by simp, by simpa [arrival_succ] using h0⟩]

/-- Almost-sure agreement $X_t = Y_{N_t}$ under i.i.d. exponential holding times. -/
theorem ae_countableUniformizedProcess_eq_of_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    (x₀ : S) {Δτ : ℕ → Ω → ℝ≥0} (Y : ℕ → Ω → S) {r : ℝ≥0} (hindep : iIndepFun Δτ P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    countableUniformizedProcess x₀ Δτ Y t =ᵐ[P] fun ω ↦ Y (renewalCountNat Δτ t ω) ω := by
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hω
  exact countableUniformizedProcess_of_tendsto x₀ Y hω t

/-- Every sample path of `countableUniformizedProcess` is locally constant from the right
everywhere. -/
theorem exists_Ico_countableUniformizedProcess_eq (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S)
    (ω : Ω) (t : ℝ≥0) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ Ico t (t + δ),
      countableUniformizedProcess x₀ Δτ Y u ω = countableUniformizedProcess x₀ Δτ Y t ω := by
  by_cases hω : Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop
  · have hlt := lt_arrival_renewalCountNat_succ hω t
    refine ⟨arrival Δτ (renewalCountNat Δτ t ω + 1) ω - t, tsub_pos_of_lt hlt, fun u hu ↦ ?_⟩
    rw [add_tsub_cancel_of_le hlt.le] at hu
    rw [countableUniformizedProcess_of_tendsto x₀ Y hω u,
      countableUniformizedProcess_of_tendsto x₀ Y hω t,
      (renewalCountNat_eq_iff hω).mpr ⟨(arrival_renewalCountNat_le hω t).trans hu.1, hu.2⟩]
  · exact ⟨1, zero_lt_one, fun u _ ↦ by
      rw [countableUniformizedProcess_of_not_tendsto x₀ Y hω,
        countableUniformizedProcess_of_not_tendsto x₀ Y hω]⟩

lemma continuousWithinAt_countableUniformizedProcess_Ici [TopologicalSpace S]
    (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun u ↦ countableUniformizedProcess x₀ Δτ Y u ω) (Ici t) t := by
  obtain ⟨δ, hδ, hconst⟩ := exists_Ico_countableUniformizedProcess_eq x₀ Δτ Y ω t
  exact tendsto_const_nhds.congr'
    (eventually_of_mem (Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)) fun u hu ↦ (hconst u hu).symm)

lemma isRightContinuous_countableUniformizedProcess [TopologicalSpace S]
    (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S) (ω : Ω) :
    IsRightContinuous (fun u ↦ countableUniformizedProcess x₀ Δτ Y u ω) := fun t ↦
  continuousWithinAt_Ioi_iff_Ici.mpr
    (continuousWithinAt_countableUniformizedProcess_Ici x₀ Δτ Y ω t)

/-- Explicit finite-set containment of the trajectory image of `countableUniformizedProcess` on
$[0, T]$ for every $\omega \in \Omega$. -/
theorem image_Icc_countableUniformizedProcess_subset (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S)
    (T : ℝ≥0) (ω : Ω) : (fun u ↦ countableUniformizedProcess x₀ Δτ Y u ω) '' Icc 0 T ⊆
      @ite (Set S) (Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop) (Classical.propDecidable _)
        ((fun k ↦ Y k ω) '' ↑(Finset.range (renewalCountNat Δτ T ω + 1))) {x₀} := by
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  by_cases hω : Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop
  · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hω h,
      countableUniformizedProcess_of_tendsto x₀ Y hω u]
    exact ⟨renewalCountNat Δτ u ω, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (monotone_renewalCountNat Δτ ω hu.2))), rfl⟩
  · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hω,
      countableUniformizedProcess_of_not_tendsto x₀ Y hω u]
    exact mem_singleton x₀

/-- Every sample path of `countableUniformizedProcess` takes only finitely many values on
$[0, T]$. -/
theorem finite_image_Icc_countableUniformizedProcess (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S)
    (T : ℝ≥0) (ω : Ω) : ((fun u ↦ countableUniformizedProcess x₀ Δτ Y u ω) '' Icc 0 T).Finite := by
  refine Set.Finite.subset ?_ (image_Icc_countableUniformizedProcess_subset x₀ Δτ Y T ω)
  split_ifs; · exact (Finset.finite_toSet _).image _
  · exact finite_singleton x₀

/-- Pathwise attainment of finite first-entrance times `Function.hittingAfter (X · ω) A 0`. -/
theorem countableUniformizedProcess_hittingAfter_mem (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → S)
    (A : Set S) {ω : Ω}
    (hfin : Function.hittingAfter (countableUniformizedProcess x₀ Δτ Y · ω) A 0 ≠ ⊤) :
    countableUniformizedProcess x₀ Δτ Y
      ((Function.hittingAfter (countableUniformizedProcess x₀ Δτ Y · ω) A 0).untopD 0) ω ∈ A := by
  cases hu : Function.hittingAfter (countableUniformizedProcess x₀ Δτ Y · ω) A 0 with
  | top => exact absurd hu hfin
  | coe u =>
    simp only [WithTop.untopD_coe]; by_contra hnotA
    obtain ⟨δ, hδ, hconst⟩ := exists_Ico_countableUniformizedProcess_eq x₀ Δτ Y ω u
    obtain ⟨v, hvIco, hvA⟩ := Function.hittingAfter_lt_iff.mp
      (hu ▸ WithTop.coe_lt_coe.mpr (lt_add_of_pos_right u hδ))
    exact hnotA ((hconst v
      ⟨WithTop.coe_le_coe.mp (hu ▸ Function.hittingAfter_le_of_mem hvIco.1 hvA), hvIco.2⟩) ▸ hvA)

/-- Pointwise rational-grid characterization of `{ω | Function.hittingAfter (X · ω) A 0 ≤ t}`. -/
theorem hittingAfter_countableUniformizedProcess_le_iff_rat (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0)
    (Y : ℕ → Ω → S) (A : Set S) (t : ℝ≥0) (ω : Ω) :
    Function.hittingAfter (countableUniformizedProcess x₀ Δτ Y · ω) A 0 ≤ (t : WithTop ℝ≥0) ↔
      countableUniformizedProcess x₀ Δτ Y t ω ∈ A ∨ ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (t : ℝ) ∧
        countableUniformizedProcess x₀ Δτ Y (Real.toNNReal q) ω ∈ A := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hmemA := countableUniformizedProcess_hittingAfter_mem x₀ Δτ Y A
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    cases hu : Function.hittingAfter (countableUniformizedProcess x₀ Δτ Y · ω) A 0 with
    | top => rw [hu] at hle; exact absurd hle (WithTop.not_top_le_coe t)
    | coe u =>
      rw [hu, WithTop.untopD_coe] at hmemA
      rcases (WithTop.coe_le_coe.mp (hu ▸ hle)).eq_or_lt with rfl | hlt
      · exact Or.inl hmemA
      · obtain ⟨δ, hδ, hconst⟩ := exists_Ico_countableUniformizedProcess_eq x₀ Δτ Y ω u
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (NNReal.coe_lt_coe.mpr hlt)
          (NNReal.coe_lt_coe.mpr (lt_add_of_pos_right u hδ)))
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := u.coe_nonneg.trans hq1.le
        have hmem : Real.toNNReal q ∈ Ico u (u + δ) :=
          ⟨(Real.le_toNNReal_iff_coe_le hq0).mpr hq1.le, ((Real.toNNReal_lt_toNNReal_iff
            (NNReal.coe_pos.mpr (add_pos_of_nonneg_of_pos zero_le hδ))).mpr
            (hq2.trans_le (min_le_right _ _))).trans_eq Real.toNNReal_coe⟩
        exact Or.inr ⟨q, Rat.cast_nonneg.mp hq0, hq2.le.trans (min_le_left _ _),
          (hconst _ hmem) ▸ hmemA⟩
  · rintro (htA | ⟨q, _, hqt, hqA⟩)
    · exact Function.hittingAfter_le_of_mem zero_le htA
    · exact (Function.hittingAfter_le_of_mem
        (f := fun u ↦ countableUniformizedProcess x₀ Δτ Y u ω) zero_le hqA).trans
        (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hqt))

private lemma measurable_comp_countableUniformizedProcess_toNNReal (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0)
    (Y : ℕ → Ω → S) (G : S → ℝ) (ω : Ω) :
    Measurable (fun s : ℝ ↦ G (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)) := by
  by_cases hω : Tendsto (fun n ↦ arrival Δτ n ω) atTop atTop
  · simp_rw [countableUniformizedProcess_of_tendsto x₀ Y hω]
    exact (measurable_of_countable fun k : ℕ ↦ G (Y k ω)).comp
      ((monotone_renewalCountNat Δτ ω).comp fun _ _ h ↦ Real.toNNReal_le_toNNReal h).measurable
  · simp_rw [countableUniformizedProcess_of_not_tendsto x₀ Y hω]; exact measurable_const

private lemma intervalIntegrable_comp_countableUniformizedProcess (x₀ : S) (Δτ : ℕ → Ω → ℝ≥0)
    (Y : ℕ → Ω → S) (G : S → ℝ) (T : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun s : ℝ ↦ G (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω))
      volume 0 (T : ℝ) := by
  have hm := measurable_comp_countableUniformizedProcess_toNNReal x₀ Δτ Y G ω
  have hfin := finite_image_Icc_countableUniformizedProcess x₀ Δτ Y T ω
  have : Fact (volume (Ioc (0 : ℝ) (T : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  rw [intervalIntegrable_iff, uIoc_of_le T.coe_nonneg]
  refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable.restrict
    (∑ z ∈ hfin.toFinset, |G z|)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (G z))
    (hfin.mem_toFinset.mpr ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, rfl⟩)

private lemma abs_intervalIntegral_le_of_abs_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ s, |g s| ≤ C) (u : ℝ≥0) : |∫ s in (0 : ℝ)..(u : ℝ), g s| ≤ C * (u : ℝ) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (u : ℝ))
    (C := C) fun s _ ↦ by rw [Real.norm_eq_abs]; exact hg s
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.coe_nonneg] at h
end UniformizedJumpPaths

section MeasurabilityAndStopping
variable {S Ω : Type*} [MeasurableSpace Ω]

lemma measurable_countableUniformizedProcess [MeasurableSpace S] (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (t : ℝ≥0) :
    Measurable (countableUniformizedProcess x₀ Δτ Y t) := by
  refine Measurable.ite (measurableSet_tendsto atTop (measurable_arrival hΔτ))
    (fun B hB ↦ ?_) measurable_const
  rw [show (fun ω ↦ Y (renewalCountNat Δτ t ω) ω) ⁻¹' B =
    ⋃ k : ℕ, {ω | renewalCountNat Δτ t ω = k} ∩ (Y k ⁻¹' B) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦
    ((measurable_renewalCountNat hΔτ t) (measurableSet_singleton k)).inter (hY k hB)

/-- Fixed-time strong measurability of `countableUniformizedProcess` on a countable discrete
space. -/
theorem stronglyMeasurable_countableUniformizedProcess [Countable S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (t : ℝ≥0) :
    StronglyMeasurable (countableUniformizedProcess x₀ Δτ Y t) :=
  (measurable_countableUniformizedProcess x₀ hΔτ hY t).stronglyMeasurable

lemma isStronglyProgressive_countableUniformizedProcess [Countable S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) :
    IsStronglyProgressive
      (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
        (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY))
      (countableUniformizedProcess x₀ Δτ Y) :=
  StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    (Filtration.stronglyAdapted_natural (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY))
    (isRightContinuous_countableUniformizedProcess x₀ Δτ Y)

/-- `fun ω ↦ Function.hittingAfter (X · ω) A 0` is a stopping time with respect to
`Filtration.natural X ...`. -/
theorem isStoppingTime_hittingAfter_countableUniformizedProcess [Countable S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (A : Set S) :
    IsStoppingTime
      (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
        (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY))
      (fun ω ↦ Function.hittingAfter (countableUniformizedProcess x₀ Δτ Y · ω) A 0) := by
  let X := countableUniformizedProcess x₀ Δτ Y
  let ℱ := Filtration.natural X (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
  have hX_adp : ∀ u, Measurable[ℱ u] (X u) := fun u ↦
    (Filtration.stronglyAdapted_natural (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
      u).measurable
  intro t
  change MeasurableSet[ℱ t] {ω | Function.hittingAfter (X · ω) A 0 ≤ (t : WithTop ℝ≥0)}
  rw [show {ω | Function.hittingAfter (X · ω) A 0 ≤ (t : WithTop ℝ≥0)} = {ω | X t ω ∈ A} ∪
      ⋃ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (t : ℝ)}, {ω | X (Real.toNNReal q.val) ω ∈ A} by
    ext ω; dsimp only [X]; simp only [mem_ofPred_eq, mem_union, mem_iUnion, Subtype.exists]
    rw [hittingAfter_countableUniformizedProcess_le_iff_rat]
    exact or_congr_right ⟨fun ⟨q, h0, ht, hm⟩ ↦ ⟨q, ⟨h0, ht⟩, hm⟩,
      fun ⟨q, ⟨h0, ht⟩, hm⟩ ↦ ⟨q, h0, ht, hm⟩⟩]
  exact (hX_adp t .of_discrete).union (MeasurableSet.iUnion fun q ↦
    ℱ.mono (Real.toNNReal_le_iff_le_coe.mpr q.property.2) _ (hX_adp _ .of_discrete))
end MeasurabilityAndStopping

/-! ### 3. Martingale problem and stopped Dynkin's formulas -/

section StopAt
variable {Ω : Type*}

/-- Clamped finite-horizon stopping time $\tau \wedge t \in \mathbb{R}_{\ge 0}$. -/
noncomputable def stopAt (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) (τ ω)).untopD t

lemma stopAt_def (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :
    stopAt t τ = fun ω ↦ (min (t : WithTop ℝ≥0) (τ ω)).untopD t := by rfl

@[grind =] lemma stopAt_apply (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stopAt t τ ω = (min (t : WithTop ℝ≥0) (τ ω)).untopD t := by rfl

private lemma coe_stopAt (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    (stopAt t τ ω : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) := by
  rw [stopAt_apply]; cases τ ω with
  | top => rw [min_eq_left (le_top : (t : WithTop ℝ≥0) ≤ ⊤), WithTop.untopD_coe]
  | coe s => rw [← WithTop.coe_min, WithTop.untopD_coe]

lemma stopAt_le (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : stopAt t τ ω ≤ t :=
  WithTop.coe_le_coe.mp ((coe_stopAt t τ ω).trans_le (min_le_left _ _))

@[simp] lemma stopAt_top (t : ℝ≥0) (ω : Ω) : stopAt t (fun _ ↦ ⊤) ω = t :=
  WithTop.coe_inj.mp ((coe_stopAt t _ ω).trans (min_eq_left le_top))

@[simp] lemma stopAt_zero (t : ℝ≥0) (ω : Ω) : stopAt t (fun _ ↦ 0) ω = 0 :=
  WithTop.coe_inj.mp ((coe_stopAt t _ ω).trans (min_eq_right bot_le))

private lemma stoppedProcess_eq_eval_stopAt {E : Type*} (M : ℝ≥0 → Ω → E) (t : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : stoppedProcess M τ t ω = M (stopAt t τ ω) ω := by
  rw [stoppedProcess, stopAt_apply]; cases τ ω with
  | top => rw [min_eq_left (le_top : (t : WithTop ℝ≥0) ≤ ⊤)]; rfl
  | coe s => rw [← WithTop.coe_min]; rfl

lemma measurable_stopAt [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable[ℱ t] (stopAt t τ) := by
  refine measurable_of_Iic fun r ↦ ?_
  rw [show stopAt t τ ⁻¹' Iic r = {ω | min (t : WithTop ℝ≥0) (τ ω) ≤ (r : WithTop ℝ≥0)} by
    ext ω; simp only [mem_preimage, mem_Iic, mem_ofPred_eq, ← coe_stopAt, WithTop.coe_le_coe]]
  rcases le_or_gt t r with htr | hrt
  · convert @MeasurableSet.univ Ω (ℱ t) using 1
    ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.mpr htr)⟩
  · rw [show {ω | min (t : WithTop ℝ≥0) (τ ω) ≤ (r : WithTop ℝ≥0)} =
      {ω | τ ω ≤ (r : WithTop ℝ≥0)} by
        ext ω; simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ (min_le_iff.mp h).resolve_left
          (not_le.mpr (WithTop.coe_lt_coe.mpr hrt)), fun h ↦ min_le_of_right_le h⟩]
    exact ℱ.mono hrt.le _ (hτ r)
end StopAt

section MartingaleAndStoppedDynkin
variable {S Ω : Type*} [Countable S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]

omit [Countable S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
private lemma setIntegral_singleton_markov_pow [MeasurableSingletonClass S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} {κ : Kernel S S} [IsMarkovKernel κ] {Y : ℕ → Ω → S}
    (hY : ∀ n, Measurable (Y n)) (hlaw : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν κ) P)
    (n k : ℕ) (w : Fin (n + 1) → S) {f : S → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω in (fun ω (i : Fin (n + 1)) ↦ Y i.val ω) ⁻¹' {w}, f (Y (n + k) ω) ∂P =
      P.real ((fun ω (i : Fin (n + 1)) ↦ Y i.val ω) ⁻¹' {w}) *
        ∫ y, f y ∂((κ ^ k) (w (Fin.last n))) := by
  let Ew := (fun ω (i : Fin (n + 1)) ↦ Y i.val ω) ⁻¹' ({w} : Set (Fin (n + 1) → S))
  have hEw : MeasurableSet Ew :=
    (Measurable.of_eval fun i : Fin (n + 1) ↦ hY i.val) (measurableSet_singleton w)
  have h0 : P.map (Y 0) = ν := by
    rw [show Y 0 = (fun x : ℕ → S ↦ x 0) ∘ (fun ω j ↦ Y j ω) from rfl,
      ← Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval hY), hlaw.map_eq,
      markovChainLaw_map_eval_zero]
  have : IsProbabilityMeasure ν := by rw [← h0]; infer_instance
  have hYn : (P.restrict Ew).map (Y n) = P Ew • Measure.dirac (w (Fin.last n)) := by
    have hae : Y n =ᵐ[P.restrict Ew] fun _ ↦ w (Fin.last n) :=
      (ae_restrict_iff' hEw).mpr (ae_of_all _ fun ω hω ↦ congrFun hω (Fin.last n))
    rw [Measure.map_congr hae]
    simp [Measure.map_const]
  have hYnk : (P.restrict Ew).map (Y (n + k)) = P Ew • ((κ ^ k) (w (Fin.last n))) := by
    calc (P.restrict Ew).map (Y (n + k))
        = ((P.restrict Ew).map (processShift Y n)).map (fun x ↦ x k) := by
          rw [Measure.map_map (measurable_pi_apply k) (measurable_processShift fun _ ↦ hY _)]
          congr 1; ext ω; simp
      _ = _ := by
          rw [hlaw.markovChainLaw_restrict_map_processShift hY n ⟨{w}, measurableSet_singleton w,
            rfl⟩, Measure.markovChainLaw_map_eval, hYn, Measure.comp_smul,
            Measure.dirac_bind (κ ^ k).measurable]
  rw [← integral_map (hY (n + k)).aemeasurable hf.measurable.aestronglyMeasurable, hYnk,
    integral_smul_measure, smul_eq_mul, measureReal_def]

private lemma setIntegral_intervalIntegral_swap {P : Measure Ω} [IsFiniteMeasure P]
    {a b B : ℝ} (hab : a ≤ b) {Φ : ℝ → Ω → ℝ}
    (hΦm : StronglyMeasurable (fun p : ℝ × Ω ↦ Φ p.1 p.2))
    (hΦb : ∀ r ∈ Ioc a b, ∀ ω, |Φ r ω| ≤ B) (A : Set Ω) :
    ∫ ω in A, (∫ r in a..b, Φ r ω) ∂P = ∫ r in a..b, (∫ ω in A, Φ r ω ∂P) := by
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hΦeq : Function.uncurry Φ = fun p : ℝ × Ω ↦ Φ p.1 p.2 :=
    funext fun ⟨r, ω⟩ ↦ Function.uncurry_apply_pair Φ r ω
  have hint : Integrable (Function.uncurry Φ) (μI.prod (P.restrict A)) :=
    hΦeq ▸ Integrable.of_bound hΦm.aestronglyMeasurable B
      ((Measure.ae_prod_iff_ae_ae (measurableSet_le (hΦm.measurable.norm) measurable_const)).mpr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hΦb r hr ω)))
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_integral_swap hint).symm

private lemma stronglyMeasurable_eval_stopAt (x₀ : S) {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
      (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)) τ) (G : S → ℝ) (t : ℝ≥0) :
    StronglyMeasurable (fun ω ↦ G (countableUniformizedProcess x₀ Δτ Y (stopAt t τ ω) ω)) := by
  let ℱ := Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
    (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
  exact (measurable_of_countable G).stronglyMeasurable.comp_measurable
    (((isStronglyProgressive_countableUniformizedProcess x₀ hΔτ hY t).mono
      (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).measurable.comp
      ((((measurable_stopAt hτ t).mono (ℱ.le t) le_rfl).subtype_mk
        (h := fun ω ↦ stopAt_le t τ ω)).prodMk measurable_id))

private lemma stronglyMeasurable_intervalIntegral_stopAt (x₀ : S) {Δτ : ℕ → Ω → ℝ≥0}
    {Y : ℕ → Ω → S} (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n))
    {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
      (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)) τ) (G : S → ℝ) (t : ℝ≥0) :
    StronglyMeasurable (fun ω ↦
      ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ),
        G (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)) := by
  let X := countableUniformizedProcess x₀ Δτ Y
  let ℱ := Filtration.natural X (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
  have hstop_m : Measurable (fun ω ↦ (stopAt t τ ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((measurable_stopAt hτ t).mono (ℱ.le t) le_rfl)
  have hprog : StronglyMeasurable (fun p : ℝ × Ω ↦ G (X (min p.1.toNNReal t) p.2)) :=
    ((measurable_of_countable G).stronglyMeasurable.comp_measurable
      ((isStronglyProgressive_countableUniformizedProcess x₀ hΔτ hY t).mono
        (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).measurable).comp_measurable
      (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
  rw [show (fun ω ↦ ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ), G (X s.toNNReal ω)) =
      fun ω ↦ ∫ s in Ioc (0 : ℝ) (t : ℝ),
        if s ≤ (stopAt t τ ω : ℝ) then G (X (min s.toNNReal t) ω) else 0 from funext fun ω ↦ by
    have hle_t : (stopAt t τ ω : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (stopAt_le t τ ω)
    rw [intervalIntegral.integral_of_le (stopAt t τ ω).coe_nonneg,
      show Ioc (0 : ℝ) (stopAt t τ ω : ℝ) = Iic (stopAt t τ ω : ℝ) ∩ Ioc (0 : ℝ) (t : ℝ) by
        ext s; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hle_t⟩, fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩,
      ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      by_cases hs_le : s ≤ (stopAt t τ ω : ℝ) <;>
        simp [hs_le, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]]
  exact (StronglyMeasurable.ite (measurableSet_le measurable_fst (hstop_m.comp measurable_snd))
    hprog stronglyMeasurable_const).integral_prod_left'
    (μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))

omit [Countable S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] in
@[instance_reducible]
private def sliceMeasurableSpace (P : Measure Ω) {I : Type*} [MeasurableSpace I]
    (Hs : Ω → I) (Slice : (Σ n : ℕ, Fin (n + 1) → S) → Set Ω) : MeasurableSpace Ω where
  MeasurableSet' E := ∀ nw, ∃ G : Set I, MeasurableSet G ∧
    (E ∩ Slice nw : Set Ω) =ᵐ[P] (Hs ⁻¹' G ∩ Slice nw : Set Ω)
  measurableSet_empty _ := ⟨∅, MeasurableSet.empty, by simp⟩
  measurableSet_compl E hE nw := by
    obtain ⟨G, hG, heq⟩ := hE nw; refine ⟨Gᶜ, hG.compl, heq.mono fun ω hω ↦ ?_⟩
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage] at hω ⊢; tauto
  measurableSet_iUnion E hE nw := by
    choose G hG heq using fun k ↦ hE k nw; refine ⟨⋃ k, G k, MeasurableSet.iUnion hG, ?_⟩
    simpa only [iUnion_inter, preimage_iUnion] using EventuallyEqSet.countable_iUnion heq

private lemma setIntegral_countableUniformizedProcess_eq_poissonSemigroup {P : Measure Ω}
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S} {ν : Measure S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (hindep_Δτ : iIndepFun Δτ P)
    (hlaw_Δτ : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure Λ.toNNReal) P)
    (hlaw_Y : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν (countableUniformizedKernel q Λ hq)) P)
    (hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P)
    {f : S → ℝ} {B : ℝ} (hf : ∀ y, |f y| ≤ B) {s u : ℝ≥0} (hsu : s ≤ u) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
      (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY) s] A) :
    ∫ ω in A, f (countableUniformizedProcess x₀ Δτ Y u ω) ∂P =
      ∫ ω in A, poissonSemigroup (countableUniformizedKernel q Λ hq)
        (Λ * ((u - s : ℝ≥0) : ℝ)) f (countableUniformizedProcess x₀ Δτ Y s ω) ∂P := by
  classical
  have := hindep_Δτ.isProbabilityMeasure
  let κ := countableUniformizedKernel q Λ hq; let X := countableUniformizedProcess x₀ Δτ Y
  let N := renewalCountNat Δτ; let Hs := fun ω (r : Iic s) ↦ N r.val ω
  let ℱ := Filtration.natural X (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
  have hbm : IsBoundedMeasurable f := ⟨measurable_of_countable f, B, hf⟩
  have hHs_m : Measurable Hs := Measurable.of_eval fun r ↦ measurable_renewalCountNat hΔτ r.val
  let Ypre (n : ℕ) := fun ω (i : Fin (n + 1)) ↦ Y i.val ω
  let Idx := Σ n : ℕ, Fin (n + 1) → S
  let Slice (nw : Idx) : Set Ω := {ω | N s ω = nw.1 ∧ Ypre nw.1 ω = nw.2}
  have hslice_decomp : ∀ nw : Idx, ∃ G : Set (Iic s → ℕ), MeasurableSet G ∧
      (A ∩ Slice nw : Set Ω) =ᵐ[P] (Hs ⁻¹' G ∩ Slice nw : Set Ω) :=
    (iSup₂_le fun r hrs E ⟨D, hD, hED⟩ nw ↦ by
      let evalW : (Iic s → ℕ) → S :=
        (fun k : ℕ ↦ if hk : k ≤ nw.1 then nw.2 ⟨k, Nat.lt_succ_of_le hk⟩ else x₀) ∘
          fun g : Iic s → ℕ ↦ g ⟨r, hrs⟩
      refine ⟨evalW ⁻¹' D, ((measurable_of_countable _).comp (measurable_pi_apply _)) hD, ?_⟩
      filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep_Δτ hlaw_Δτ] with ω hω
      rw [← hED]; simp only [mem_inter_iff, mem_preimage, Slice, mem_ofPred_eq]
      refine and_congr_left fun ⟨hNs, hYw⟩ ↦ ?_
      have hk : N r ω ≤ nw.1 := (monotone_renewalCountNat Δτ ω hrs).trans_eq hNs
      rw [show X r ω = Y (N r ω) ω from countableUniformizedProcess_of_tendsto x₀ Y hω r,
        show Y (N r ω) ω = nw.2 ⟨N r ω, Nat.lt_succ_of_le hk⟩ from
          congrFun hYw ⟨N r ω, Nat.lt_succ_of_le hk⟩]
      simp [evalW, Hs, hk] :
      ℱ s ≤ sliceMeasurableSpace P Hs Slice) A hA
  let h := u - s; have hsu_eq : s + h = u := add_tsub_cancel_of_le hsu
  let Mh := fun ω ↦ N (s + h) ω - N s ω
  have hMh_m : Measurable Mh :=
    (measurable_renewalCountNat hΔτ (s + h)).sub (measurable_renewalCountNat hΔτ s)
  have hMh_law : HasLaw Mh (poissonMeasure (Λ.toNNReal * h)) P :=
    hasLaw_renewalCountNat_sub_poissonMeasure hΔτ hindep_Δτ hlaw_Δτ s h
  have hind_MH : IndepFun Mh Hs P :=
    (indepFun_renewalCountNat_future_history_of_expMeasure hΔτ hindep_Δτ hlaw_Δτ s).comp
      (measurable_pi_apply h) measurable_id
  have hind_MHY : IndepFun (fun ω ↦ (Mh ω, Hs ω)) (fun ω m ↦ Y m ω) P := by
    let φ : (ℕ → ℝ≥0) → ℕ × (Iic s → ℕ) := fun w ↦
      (renewalCountNat (fun m v ↦ v m) (s + h) w - renewalCountNat (fun m v ↦ v m) s w,
       fun r : Iic s ↦ renewalCountNat (fun m v ↦ v m) r.val w)
    have hφ : Measurable φ :=
      ((measurable_renewalCountNat (fun m ↦ measurable_pi_apply m) (s + h)).sub
        (measurable_renewalCountNat (fun m ↦ measurable_pi_apply m) s)).prodMk
        (Measurable.of_eval fun r ↦ measurable_renewalCountNat
            (fun m ↦ measurable_pi_apply m) r.val)
    have heqφ : φ ∘ (fun ω m ↦ Δτ m ω) = fun ω ↦ (Mh ω, Hs ω) := by
      ext ω : 1; refine Prod.ext ?_ (funext fun r ↦ ?_) <;>
        simp [φ, Mh, Hs, N, ← renewalCountNat_comp (T := fun m v ↦ v m) (fun ω m ↦ Δτ m ω)]
    exact heqφ ▸ hindep_Δτ_Y.comp hφ measurable_id
  have hslice_eq : ∀ nw : Idx, ∫ ω in A ∩ Slice nw, f (X u ω) ∂P =
      ∫ ω in A ∩ Slice nw, poissonSemigroup κ (Λ * (h : ℝ)) f (X s ω) ∂P := fun nw ↦ by
    obtain ⟨G, hG, hG_ae⟩ := hslice_decomp nw
    let G' : Set (Iic s → ℕ) := G ∩ (fun g : Iic s → ℕ ↦ g ⟨s, le_rfl⟩) ⁻¹' {nw.1}
    have hG' : MeasurableSet G' := hG.inter (measurable_pi_apply _ (measurableSet_singleton nw.1))
    let Ew : Set Ω := Ypre nw.1 ⁻¹' {nw.2}
    have hEw : MeasurableSet Ew :=
      (Measurable.of_eval fun i : Fin (nw.1 + 1) ↦ hY i.val) (measurableSet_singleton nw.2)
    let Fn := Hs ⁻¹' G' ∩ Ew; have hFn_m : MeasurableSet Fn := (hHs_m hG').inter hEw
    have hFn_eq : Hs ⁻¹' G ∩ Slice nw = Fn := by
      ext ω; dsimp only [Slice, G', Ew, Fn, Hs]
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, and_assoc]
    rw [hFn_eq] at hG_ae; rw [Measure.restrict_congr_set hG_ae]
    let z : S := nw.2 (Fin.last nw.1)
    have hae_u : ∀ᵐ ω ∂(P.restrict Fn), f (X u ω) = f (Y (nw.1 + Mh ω) ω) := by
      rw [ae_restrict_iff' hFn_m]
      filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep_Δτ hlaw_Δτ] with ω hω hFn
      have hNs : renewalCountNat Δτ s ω = nw.1 := hFn.1.2
      dsimp only [X]
      rw [countableUniformizedProcess_of_tendsto x₀ Y hω u, show renewalCountNat Δτ u ω =
        nw.1 + Mh ω by dsimp [Mh, N]; rw [← hsu_eq, hNs,
          Nat.add_sub_of_le (hNs ▸ monotone_renewalCountNat Δτ ω le_self_add)]]
    have hae_s : ∀ᵐ ω ∂(P.restrict Fn),
        poissonSemigroup κ (Λ * (h : ℝ)) f (X s ω) = poissonSemigroup κ (Λ * (h : ℝ)) f z := by
      rw [ae_restrict_iff' hFn_m]
      filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep_Δτ hlaw_Δτ] with ω hω hFn
      dsimp only [X]
      rw [countableUniformizedProcess_of_tendsto x₀ Y hω s,
        show renewalCountNat Δτ s ω = nw.1 from hFn.1.2,
        show Y nw.1 ω = z from congrFun hFn.2 (Fin.last nw.1)]
    rw [integral_congr_ae hae_u, integral_congr_ae hae_s, setIntegral_const, smul_eq_mul]
    have hm_k : ∀ k : ℕ, MeasurableSet (Fn ∩ {ω | Mh ω = k}) :=
      fun k ↦ hFn_m.inter (hMh_m (measurableSet_singleton k))
    have hdisj_k : Pairwise fun i j : ℕ ↦ Disjoint (Fn ∩ {ω | Mh ω = i}) (Fn ∩ {ω | Mh ω = j}) :=
      fun _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)
    have hmY : Measurable (fun ω ↦ Y (nw.1 + Mh ω) ω) := fun D hD ↦ by
      rw [show (fun ω ↦ Y (nw.1 + Mh ω) ω) ⁻¹' D =
        ⋃ k : ℕ, {ω | Mh ω = k} ∩ (Y (nw.1 + k) ⁻¹' D) by ext ω; simp]
      exact MeasurableSet.iUnion fun k ↦ (hMh_m (measurableSet_singleton k)).inter (hY _ hD)
    conv_lhs => rw [show Fn = ⋃ k : ℕ, Fn ∩ {ω | Mh ω = k} by ext ω; simp]
    have hmY_int : IntegrableOn (fun ω ↦ f (Y (nw.1 + Mh ω) ω))
        (⋃ k : ℕ, Fn ∩ {ω | Mh ω = k}) P :=
      (hbm.integrable_finite.comp_measurable hmY).integrableOn
    rw [integral_iUnion hm_k hdisj_k hmY_int]
    have hprob_Fn : P.real Fn = P.real (Hs ⁻¹' G') * P.real Ew := by
      have hind_HY : IndepFun Hs (Ypre nw.1) P := by
        simpa only [Function.comp_def] using hind_MHY.comp measurable_snd
          (Measurable.of_eval fun i : Fin (nw.1 + 1) ↦ measurable_pi_apply i.val)
      rw [measureReal_def, indepFun_iff_measure_inter_preimage_eq_mul.mp hind_HY G' {nw.2} hG'
        (measurableSet_singleton nw.2), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hterm_k : ∀ k : ℕ, ∫ ω in Fn ∩ {ω | Mh ω = k}, f (Y (nw.1 + Mh ω) ω) ∂P =
        P.real Fn * Real.exp (-(Λ * (h : ℝ))) *
          (((Λ * (h : ℝ)) ^ k / (k.factorial : ℝ)) * ∫ y, f y ∂((κ ^ k) z)) := fun k ↦ by
      rw [setIntegral_congr_fun (hm_k k) fun ω hω ↦ by rw [hω.2]]
      let ψ1 : ℕ × (Iic s → ℕ) → ℝ := (({k} : Set ℕ) ×ˢ G').indicator (fun _ ↦ (1 : ℝ))
      let ψ2 : (ℕ → S) → ℝ :=
          ((fun (w : ℕ → S) (i : Fin (nw.1 + 1)) ↦ w i.val) ⁻¹' {nw.2}).indicator
        (fun w ↦ f (w (nw.1 + k)))
      have hind_k : IndepFun ((Hs ⁻¹' G' ∩ {ω | Mh ω = k}).indicator (fun _ ↦ (1 : ℝ)))
          (Ew.indicator (fun ω ↦ f (Y (nw.1 + k) ω))) P := by
        have h1 : ψ1 ∘ (fun ω ↦ (Mh ω, Hs ω)) =
            (Hs ⁻¹' G' ∩ {ω | Mh ω = k}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases ha : Hs ω ∈ G' <;> by_cases hb : Mh ω = k <;> simp [ψ1, ha, hb]
        have h2 : ψ2 ∘ (fun ω m ↦ Y m ω) = Ew.indicator (fun ω ↦ f (Y (nw.1 + k) ω)) := by
          ext ω; by_cases hc : (fun i : Fin (nw.1 + 1) ↦ Y i.val ω) =
              nw.2 <;> simp [ψ2, Ew, Ypre, hc]
        exact h1 ▸ h2 ▸ hind_MHY.comp
          (measurable_const.indicator ((measurableSet_singleton k).prod hG'))
          ((hbm.measurable.comp (measurable_pi_apply _)).indicator
            ((Measurable.of_eval fun i : Fin (nw.1 + 1) ↦ measurable_pi_apply i.val)
              (measurableSet_singleton nw.2)))
      have hprob_MH : P.real (Hs ⁻¹' G' ∩ {ω | Mh ω = k}) = P.real (Hs ⁻¹' G') *
          (Real.exp (-(Λ * (h : ℝ))) * ((Λ * (h : ℝ)) ^ k / (k.factorial : ℝ))) := by
        rw [measureReal_def, inter_comm, show {ω | Mh ω = k} = Mh ⁻¹' {k} from rfl,
          indepFun_iff_measure_inter_preimage_eq_mul.mp hind_MH _ _ (measurableSet_singleton k) hG',
          ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← Measure.map_apply hMh_m
            (measurableSet_singleton k), hMh_law.map_eq, ← measureReal_def,
          poissonMeasure_real_singleton, NNReal.coe_mul, Real.coe_toNNReal Λ hq.rate_pos.le,
          mul_div_assoc]
      have hEM : MeasurableSet (Hs ⁻¹' G' ∩ {ω | Mh ω = k}) :=
        (hHs_m hG').inter (hMh_m (measurableSet_singleton k))
      rw [← integral_indicator (hm_k k), show (Fn ∩ {ω | Mh ω = k}).indicator
          (fun ω ↦ f (Y (nw.1 + k) ω)) =
          (Hs ⁻¹' G' ∩ {ω | Mh ω = k}).indicator (fun _ ↦ (1 : ℝ)) *
            Ew.indicator (fun ω ↦ f (Y (nw.1 + k) ω)) by
          ext ω; by_cases h1 : Hs ω ∈ G' <;> by_cases h2 : ω ∈ Ew <;> by_cases h3 : Mh ω = k <;>
            simp [Fn, h1, h2, h3],
        hind_k.integral_mul_eq_mul_integral (measurable_const.indicator hEM).aestronglyMeasurable
          ((hbm.measurable.comp (hY _)).indicator hEw).aestronglyMeasurable,
        integral_indicator hEM, setIntegral_const, smul_eq_mul, mul_one, integral_indicator hEw,
        hprob_MH, setIntegral_singleton_markov_pow hY hlaw_Y nw.1 k nw.2 hbm, hprob_Fn]
      dsimp only [Ew, Ypre, z]; ring
    simp_rw [hterm_k, mul_assoc, tsum_mul_left, ← poissonSemigroup_apply]
  have hA_union : A = ⋃ nw : Idx, A ∩ Slice nw := by
    ext ω; simp only [mem_iUnion, mem_inter_iff, Slice, mem_ofPred_eq]
    exact ⟨fun hAω ↦ ⟨⟨N s ω, Ypre (N s ω) ω⟩, hAω, rfl, rfl⟩, fun ⟨_, hAω, _⟩ ↦ hAω⟩
  have hdisj_nw : Pairwise fun i j : Idx ↦ Disjoint (A ∩ Slice i) (A ∩ Slice j) := fun i j hij ↦
    disjoint_left.mpr fun _ hi hj ↦ hij (by
      rcases i with ⟨n1, w1⟩; rcases j with ⟨n2, w2⟩
      cases hi.2.1.symm.trans hj.2.1; exact Sigma.ext rfl (heq_of_eq (hi.2.2.symm.trans hj.2.2)))
  have hm_nw : ∀ nw : Idx, MeasurableSet (A ∩ Slice nw) := fun nw ↦
    (ℱ.le s A hA).inter (((measurable_renewalCountNat hΔτ s) (measurableSet_singleton nw.1)).inter
      ((Measurable.of_eval fun i : Fin (nw.1 + 1) ↦ hY i.val) (measurableSet_singleton nw.2)))
  conv_lhs => rw [hA_union]
  conv_rhs => rw [hA_union]
  have hu_int : IntegrableOn (fun ω ↦ f (countableUniformizedProcess x₀ Δτ Y u ω))
      (⋃ nw : Idx, A ∩ Slice nw) P :=
    (hbm.integrable_finite.comp_measurable
      (measurable_countableUniformizedProcess x₀ hΔτ hY u)).integrableOn
  have hs_int : IntegrableOn (fun ω ↦ poissonSemigroup (countableUniformizedKernel q Λ hq)
      (Λ * ((u - s : ℝ≥0) : ℝ)) f (countableUniformizedProcess x₀ Δτ Y s ω))
      (⋃ nw : Idx, A ∩ Slice nw) P :=
    ((isBoundedMeasurable_poissonSemigroup κ (Λ * (h : ℝ)) hbm).integrable_finite.comp_measurable
      (measurable_countableUniformizedProcess x₀ hΔτ hY s)).integrableOn
  rw [integral_iUnion hm_nw hdisj_nw hu_int, integral_iUnion hm_nw hdisj_nw hs_int]
  exact tsum_congr hslice_eq

/-- For every bounded observable $f : S \to \mathbb{R}$, `dynkinProcess (rateGenerator q) X f` is a
martingale with respect to `Filtration.natural X ...`. -/
theorem martingale_dynkinProcess_countableUniformizedProcess {P : Measure Ω}
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S} {ν : Measure S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (hindep_Δτ : iIndepFun Δτ P)
    (hlaw_Δτ : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure Λ.toNNReal) P)
    (hlaw_Y : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν (countableUniformizedKernel q Λ hq)) P)
    (hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P)
    {f : S → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    Martingale (dynkinProcess (rateGenerator q) (countableUniformizedProcess x₀ Δτ Y) f)
      (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
        (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)) P := by
  have := hindep_Δτ.isProbabilityMeasure
  obtain ⟨B, hfB⟩ := hf; let B' := max B 0
  have hfB' : ∀ y, |f y| ≤ B' := fun y ↦ (hfB y).trans (le_max_left B 0)
  let X := countableUniformizedProcess x₀ Δτ Y; let Lf := rateGenerator q f
  let ℱ := Filtration.natural X (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
  have hLf_bdd : ∀ y, |Lf y| ≤ 2 * Λ * B' := abs_rateGenerator_le hq hfB'
  have hg_prog : IsStronglyProgressive ℱ (fun u ω ↦ Lf (X u ω)) := fun T ↦
    (measurable_of_countable Lf).stronglyMeasurable.comp_measurable
      (isStronglyProgressive_countableUniformizedProcess x₀ hΔτ hY T).measurable
  have hX_adp := Filtration.stronglyAdapted_natural
    (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)
  have hadp : StronglyAdapted ℱ (dynkinProcess (rateGenerator q) X f) := fun t ↦
    (((measurable_of_countable f).stronglyMeasurable.comp_measurable (hX_adp t).measurable).sub
      (((measurable_of_countable f).stronglyMeasurable.comp_measurable (hX_adp 0).measurable).mono
        (ℱ.mono zero_le))).sub (hg_prog.stronglyAdapted_timeIntegral t)
  have hint_M : ∀ t : ℝ≥0, Integrable (dynkinProcess (rateGenerator q) X f t) P := fun t ↦
    Integrable.of_bound ((hadp t).mono (ℱ.le t)).aestronglyMeasurable
      (2 * B' + (2 * Λ * B') * (t : ℝ)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, dynkinProcess_apply]
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (by linarith [hfB' (X t ω), hfB' (X 0 ω)]))
          (abs_intervalIntegral_le_of_abs_le (fun _ ↦ hLf_bdd _) t)))
  rw [hadp.martingale_iff_setIntegral_eq hint_M]; intro s t hst A hA
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hsub : ∀ ω, dynkinProcess (rateGenerator q) X f t ω -
      dynkinProcess (rateGenerator q) X f s ω =
      f (X t ω) - f (X s ω) - ∫ u in (s : ℝ)..(t : ℝ), Lf (X u.toNNReal ω) := fun ω ↦ by
    have ht_ii := intervalIntegrable_comp_countableUniformizedProcess x₀ Δτ Y Lf t ω
    exact dynkinProcess_sub (rateGenerator q) X f
      (ht_ii.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le t.coe_nonneg]; exact ⟨s.coe_nonneg, hst_coe⟩)))
      (ht_ii.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le t.coe_nonneg]; exact ⟨s.coe_nonneg, hst_coe⟩) right_mem_uIcc))
  suffices hzero : ∫ ω in A, (dynkinProcess (rateGenerator q) X f t ω -
      dynkinProcess (rateGenerator q) X f s ω) ∂P = 0 by
    have hdiff : ∫ ω in A, dynkinProcess (rateGenerator q) X f t ω ∂P -
        ∫ ω in A, dynkinProcess (rateGenerator q) X f s ω ∂P = 0 := by
      rw [← integral_sub (μ := P.restrict A) (hint_M t).integrableOn (hint_M s).integrableOn]
      exact hzero
    linarith
  simp_rw [hsub]
  have hf_int : ∀ r, Integrable (fun ω ↦ f (X r ω)) P := fun r ↦
    (IsBoundedMeasurable.integrable_finite ⟨measurable_of_countable f, B', hfB'⟩).comp_measurable
      (measurable_countableUniformizedProcess x₀ hΔτ hY r)
  have hI_int : IntegrableOn (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), Lf (X u.toNNReal ω)) A P := by
    rw [show (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), Lf (X u.toNNReal ω)) = fun ω ↦ (f (X t ω) -
      f (X s ω)) - (dynkinProcess (rateGenerator q) X f t ω -
        dynkinProcess (rateGenerator q) X f s ω) by ext ω; rw [hsub ω]; ring]
    exact (((hf_int t).sub (hf_int s)).sub ((hint_M t).sub (hint_M s))).integrableOn
  have hswap : ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), Lf (X u.toNNReal ω)) ∂P =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, Lf (X u.toNNReal ω) ∂P) := by
    have hsw := setIntegral_intervalIntegral_swap (P := P)
      (Φ := fun (u : ℝ) (ω : Ω) ↦ Lf (X (min u.toNNReal t) ω)) hst_coe
      (((hg_prog t).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).comp_measurable
        (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
          (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd))
      (fun _ _ _ ↦ hLf_bdd _) A
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (hsw.trans ?_) <;>
      · rw [intervalIntegral.integral_of_le hst_coe, intervalIntegral.integral_of_le hst_coe]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]
  let κ := countableUniformizedKernel q Λ hq
  have hf_sub : IntegrableOn (fun ω ↦ f (X t ω) - f (X s ω)) A P :=
    ((hf_int t).sub (hf_int s)).integrableOn
  have hXt_eq : ∫ ω in A, f (X t ω) ∂P =
      ∫ ω in A, poissonSemigroup κ (Λ * ((t - s : ℝ≥0) : ℝ)) f (X s ω) ∂P :=
    setIntegral_countableUniformizedProcess_eq_poissonSemigroup hq x₀ hΔτ hY hindep_Δτ hlaw_Δτ
      hlaw_Y hindep_Δτ_Y hfB' hst hA
  rw [integral_sub hf_sub hI_int,
    integral_sub (hf_int t).integrableOn (hf_int s).integrableOn, hswap, hXt_eq]
  have hrhs_eval : ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, Lf (X u.toNNReal ω) ∂P) =
      ∫ h in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
        (∫ ω in A, poissonSemigroup κ (Λ * h) Lf (X s ω) ∂P) := by
    rw [show ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, Lf (X u.toNNReal ω) ∂P) =
        ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, poissonSemigroup κ (Λ * (u - (s : ℝ))) Lf (X s ω) ∂P) by
      rw [intervalIntegral.integral_of_le hst_coe, intervalIntegral.integral_of_le hst_coe]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hsu : s ≤ u.toNNReal :=
        (Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans hu.1.le)).mpr hu.1.le
      dsimp only [X, κ]
      rw [setIntegral_countableUniformizedProcess_eq_poissonSemigroup hq x₀ hΔτ hY hindep_Δτ hlaw_Δτ
        hlaw_Y hindep_Δτ_Y hLf_bdd hsu hA, NNReal.coe_sub hsu,
        Real.coe_toNNReal u (s.coe_nonneg.trans hu.1.le)]]
    simpa [sub_self, NNReal.coe_sub hst] using intervalIntegral.integral_comp_sub_right
      (fun h ↦ ∫ ω in A, poissonSemigroup κ (Λ * h) Lf (X s ω) ∂P) (s : ℝ) (a := (s : ℝ))
      (b := (t : ℝ))
  have hc_map : Continuous (fun p : ℝ × S ↦ poissonSemigroup κ (Λ * p.1) Lf p.2) :=
    continuous_prod_of_discrete_right.mpr fun y ↦ Differentiable.continuous fun r ↦
      (hasDerivAt_poissonSemigroup_countableUniformizedKernel q Λ hq hLf_bdd y r).differentiableAt
  have hswap2 := (setIntegral_intervalIntegral_swap (P := P)
    (Φ := fun h ω ↦ poissonSemigroup κ (Λ * h) Lf (X s ω)) (NNReal.coe_nonneg (t - s))
    (hc_map.stronglyMeasurable.comp_measurable (measurable_fst.prodMk
      ((measurable_countableUniformizedProcess x₀ hΔτ hY s).comp measurable_snd)))
    (fun h hh ω ↦ abs_poissonSemigroup_le κ (mul_nonneg hq.rate_pos.le hh.1.le) hLf_bdd (X s ω))
    A).symm
  rw [hrhs_eval, hswap2]; dsimp only [κ, Lf, X]
  simp_rw [← poissonSemigroup_countableUniformizedKernel_sub q Λ hq hfB']
  have hP_int : IntegrableOn (fun ω ↦ poissonSemigroup (countableUniformizedKernel q Λ hq)
      (Λ * ((t - s : ℝ≥0) : ℝ)) f (countableUniformizedProcess x₀ Δτ Y s ω)) A P :=
    (((isBoundedMeasurable_poissonSemigroup _ _
      ⟨measurable_of_countable f, B', hfB'⟩).integrable_finite).comp_measurable
        (measurable_countableUniformizedProcess x₀ hΔτ hY s)).integrableOn
  have hfs_int : IntegrableOn (fun ω ↦ f (countableUniformizedProcess x₀ Δτ Y s ω)) A P :=
    (hf_int s).integrableOn
  rw [integral_sub hP_int hfs_int]
  ring

/-- `countableUniformizedProcess` solves the Stroock–Varadhan martingale problem for
`rateGenerator q` on `{f : S → ℝ | ∃ B, ∀ y, |f y| ≤ B}` with respect to its raw natural
filtration. -/
theorem isMartingaleProblemSolution_countableUniformizedProcess {P : Measure Ω}
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S} {ν : Measure S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (hindep_Δτ : iIndepFun Δτ P)
    (hlaw_Δτ : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure Λ.toNNReal) P)
    (hlaw_Y : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν (countableUniformizedKernel q Λ hq)) P)
    (hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P) :
    IsMartingaleProblemSolution (rateGenerator q) {f : S → ℝ | ∃ B : ℝ, ∀ y, |f y| ≤ B}
      (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
        (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY))
      (countableUniformizedProcess x₀ Δτ Y) P :=
  fun f hf ↦ ⟨fun t ↦ ae_of_all _
    (intervalIntegrable_comp_countableUniformizedProcess x₀ Δτ Y (rateGenerator q f) t),
    martingale_dynkinProcess_countableUniformizedProcess hq x₀ hΔτ hY hindep_Δτ hlaw_Δτ hlaw_Y
      hindep_Δτ_Y hf⟩

/-- **Bounded Stopped Dynkin's Formula** for countable-state uniformized Markov jump processes. -/
theorem stopped_dynkin_of_bdd {P : Measure Ω}
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S} {ν : Measure S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (hindep_Δτ : iIndepFun Δτ P)
    (hlaw_Δτ : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure Λ.toNNReal) P)
    (hlaw_Y : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν (countableUniformizedKernel q Λ hq)) P)
    (hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
      (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)) τ)
    (t : ℝ≥0) {f : S → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ∫ ω, f (countableUniformizedProcess x₀ Δτ Y (stopAt t τ ω) ω) ∂P =
      ∫ ω, f (countableUniformizedProcess x₀ Δτ Y 0 ω) ∂P +
        ∫ ω, (∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ),
          rateGenerator q f (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)) ∂P := by
  have := hindep_Δτ.isProbabilityMeasure
  obtain ⟨B, hfB⟩ := hf; let B' := max B 0
  have hfB' : ∀ y, |f y| ≤ B' := fun y ↦ (hfB y).trans (le_max_left B 0)
  let X := countableUniformizedProcess x₀ Δτ Y; let Lf := rateGenerator q f
  have hLf_bdd : ∀ y, |Lf y| ≤ 2 * Λ * B' := abs_rateGenerator_le hq hfB'
  let M := dynkinProcess (rateGenerator q) X f
  have hM := martingale_dynkinProcess_countableUniformizedProcess hq x₀ hΔτ hY hindep_Δτ hlaw_Δτ
    hlaw_Y hindep_Δτ_Y ⟨B', hfB'⟩
  have hM_rc (ω : Ω) (u₀ : ℝ≥0) : ContinuousWithinAt (fun u ↦ M u ω) (Ici u₀) u₀ := by
    have hii (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ Lf (X s.toNNReal ω)) volume a b := by
      rw [intervalIntegrable_iff, uIoc]
      have : Fact (volume (Ioc (min a b) (max a b)) < ∞) := ⟨measure_Ioc_lt_top⟩
      exact Integrable.of_bound (measurable_comp_countableUniformizedProcess_toNNReal x₀ Δτ Y Lf
        ω).stronglyMeasurable.aestronglyMeasurable.restrict (2 * Λ * B')
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hLf_bdd _)
    exact (((continuous_of_discreteTopology (f := f)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_countableUniformizedProcess_Ici x₀ Δτ Y ω u₀)).sub
      continuousWithinAt_const).sub
      ((intervalIntegral.continuous_primitive hii 0).comp NNReal.continuous_coe).continuousWithinAt
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ dyadicCeilTime n (τ ω)
  have hzero_n (n : ℕ) : ∫ ω, stoppedProcess M (σ n) t ω ∂P = 0 := by
    have heq := ((hM.stoppedProcess_of_countable_range (hτ.dyadicCeilTime n)
      (countable_range_dyadicCeilTime τ n)).setIntegral_eq (zero_le : 0 ≤ t)
      MeasurableSet.univ).symm
    have h0 (ω : Ω) : stoppedProcess M (σ n) 0 ω = 0 := by
      rw [stoppedProcess_eq_eval_stopAt, nonpos_iff_eq_zero.mp (stopAt_le 0 _ ω)]
      exact dynkinProcess_zero _ _ _ _
    rw [Measure.restrict_univ, integral_congr_ae (ae_of_all _ h0), integral_zero] at heq; exact heq
  have hC0 : 0 ≤ 2 * Λ * B' := mul_nonneg (mul_nonneg zero_le_two hq.rate_pos.le) (le_max_right B 0)
  have hI_le (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
      |∫ s in (0 : ℝ)..(stopAt t ρ ω : ℝ), Lf (X s.toNNReal ω)| ≤ (2 * Λ * B') * (t : ℝ) :=
    (abs_intervalIntegral_le_of_abs_le (fun _ ↦ hLf_bdd _) (stopAt t ρ ω)).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (stopAt_le t ρ ω)) hC0)
  have hconv := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω ↦ stoppedProcess M (σ n) t ω) (f := fun ω ↦ stoppedProcess M τ t ω)
    (fun _ ↦ 2 * B' + (2 * Λ * B') * (t : ℝ))
    (fun n ↦ ((hM.stronglyAdapted.stoppedProcess_of_countable_range (hτ.dyadicCeilTime n)
      (countable_range_dyadicCeilTime τ n) t).mono
      ((Filtration.natural X (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)).le
        t)).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [stoppedProcess_eq_eval_stopAt, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (by linarith [hfB' (X (stopAt t (σ n) ω) ω), hfB' (X 0 ω)])) (hI_le (σ n) ω)))
    (ae_of_all _ fun ω ↦ tendsto_stoppedProcess_dyadicCeilTime M τ t ω (hM_rc ω _))
  have hM_stop_zero : ∫ ω, M (stopAt t τ ω) ω ∂P = 0 := by
    simpa [stoppedProcess_eq_eval_stopAt] using tendsto_nhds_unique hconv (by simp [hzero_n])
  have hint1 : Integrable (fun ω ↦ f (X (stopAt t τ ω) ω)) P :=
    Integrable.of_bound (stronglyMeasurable_eval_stopAt x₀ hΔτ hY hτ f t).aestronglyMeasurable B'
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hfB' _)
  have hint0 : Integrable (fun ω ↦ f (X 0 ω)) P :=
    (IsBoundedMeasurable.integrable_finite ⟨measurable_of_countable f, B', hfB'⟩).comp_measurable
      (measurable_countableUniformizedProcess x₀ hΔτ hY 0)
  have hint10 : Integrable (fun ω ↦ f (X (stopAt t τ ω) ω) - f (X 0 ω)) P := hint1.sub hint0
  have hintI : Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ), rateGenerator q f (X s.toNNReal ω)) P :=
    Integrable.of_bound
      (stronglyMeasurable_intervalIntegral_stopAt x₀ hΔτ hY hτ Lf t).aestronglyMeasurable
      ((2 * Λ * B') * (t : ℝ)) (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hI_le τ ω)
  dsimp only [M, dynkinProcess_apply] at hM_stop_zero
  rw [integral_sub hint10 hintI, integral_sub hint1 hint0] at hM_stop_zero
  dsimp only [X] at hM_stop_zero; linarith

/-- **Unbounded Nonnegative Stopped Dynkin's Formula** for countable-state uniformized Markov jump
processes via truncation $f_n(x) = \min(f(x), n)$ and monotone convergence. -/
theorem stopped_dynkin_of_nonneg {P : Measure Ω}
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S} {ν : Measure S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (hindep_Δτ : iIndepFun Δτ P)
    (hlaw_Δτ : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure Λ.toNNReal) P)
    (hlaw_Y : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν (countableUniformizedKernel q Λ hq)) P)
    (hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
      (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)) τ)
    (t : ℝ≥0) {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hsum : ∀ x, Summable fun y ↦ q x y * |f y - f x|)
    (hf_init : Integrable (fun ω ↦ f (countableUniformizedProcess x₀ Δτ Y 0 ω)) P)
    (hf_dom : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ),
      ∑' y, q (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω) y *
        |f y - f (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)|) P) :
    Integrable (fun ω ↦ f (countableUniformizedProcess x₀ Δτ Y (stopAt t τ ω) ω)) P ∧
      ∫ ω, f (countableUniformizedProcess x₀ Δτ Y (stopAt t τ ω) ω) ∂P =
        ∫ ω, f (countableUniformizedProcess x₀ Δτ Y 0 ω) ∂P +
          ∫ ω, (∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ),
            rateGenerator q f (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)) ∂P := by
  have := hindep_Δτ.isProbabilityMeasure
  let X := countableUniformizedProcess x₀ Δτ Y; let fn (n : ℕ) (x : S) : ℝ := min (f x) (n : ℝ)
  have hfn_nn (n : ℕ) (x : S) : 0 ≤ fn n x := le_min (hf0 x) (Nat.cast_nonneg n)
  have hbdd_eq (n : ℕ) := stopped_dynkin_of_bdd hq x₀ hΔτ hY hindep_Δτ hlaw_Δτ hlaw_Y hindep_Δτ_Y
    hτ t (f := fn n) ⟨n, fun x ↦ by rw [abs_of_nonneg (hfn_nn n x)]; exact min_le_right _ _⟩
  have hlim_init : Tendsto (fun n : ℕ ↦ ∫ ω, fn n (X 0 ω) ∂P) atTop (𝓝 (∫ ω, f (X 0 ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ f (X 0 ω))
      (fun n ↦ ((measurable_of_countable (fn n)).comp
        (measurable_countableUniformizedProcess x₀ hΔτ hY 0)).aestronglyMeasurable) hf_init
      (fun n ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn_nn n _)]; exact min_le_left _ _)
      (ae_of_all _ fun ω ↦ tendsto_min_nat (f (X 0 ω)))
  let D (x : S) : ℝ := ∑' y, q x y * |f y - f x|
  let I (ω : Ω) : ℝ := ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ), rateGenerator q f (X s.toNNReal ω)
  have hlim_drift : Tendsto (fun n : ℕ ↦ ∫ ω,
      (∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ), rateGenerator q (fn n) (X s.toNNReal ω)) ∂P)
      atTop (𝓝 (∫ ω, I ω ∂P)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ), D (X s.toNNReal ω))
      (fun n ↦ (stronglyMeasurable_intervalIntegral_stopAt x₀ hΔτ hY hτ
        (rateGenerator q (fn n)) t).aestronglyMeasurable) hf_dom
      (fun n ↦ ae_of_all _ fun ω ↦
        (intervalIntegral.norm_integral_le_integral_norm (stopAt t τ ω).coe_nonneg).trans
          (intervalIntegral.integral_mono_on (stopAt t τ ω).coe_nonneg
            (intervalIntegrable_comp_countableUniformizedProcess x₀ Δτ Y (rateGenerator q (fn n))
              (stopAt t τ ω) ω).norm
            (intervalIntegrable_comp_countableUniformizedProcess x₀ Δτ Y D (stopAt t τ ω) ω)
            fun _ _ ↦ by
              rw [Real.norm_eq_abs]; exact abs_rateGenerator_min_nat_le (hq.nonneg _) (hsum _) n))
      (ae_of_all _ fun ω ↦ intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun s ↦ D (X s.toNNReal ω))
        (Eventually.of_forall fun n ↦ by
          simpa only [uIoc_of_le (stopAt t τ ω).coe_nonneg] using
            (intervalIntegrable_comp_countableUniformizedProcess x₀ Δτ Y (rateGenerator q (fn n))
              (stopAt t τ ω) ω).1.aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ ae_of_all _ fun _ _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_rateGenerator_min_nat_le (hq.nonneg _) (hsum _) n)
        (intervalIntegrable_comp_countableUniformizedProcess x₀ Δτ Y D (stopAt t τ ω) ω)
        (ae_of_all _ fun _ _ ↦ tendsto_rateGenerator_min_nat (hq.nonneg _) (hsum _)))
  let R := ∫ ω, f (X 0 ω) ∂P + ∫ ω, I ω ∂P
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ ω, fn n (X (stopAt t τ ω) ω) ∂P) atTop (𝓝 R) :=
    (hlim_init.add hlim_drift).congr fun n ↦ (hbdd_eq n).symm
  have hR_nn : 0 ≤ R := ge_of_tendsto' hlim_rhs fun n ↦ integral_nonneg fun _ ↦ hfn_nn n _
  let gn (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (fn n (X (stopAt t τ ω) ω))
  let g (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (f (X (stopAt t τ ω) ω))
  have hgn_mono : Monotone gn := fun _ _ hmn _ ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hmn))
  have hl_eq : (∫⁻ ω, g ω ∂P) = ⨆ n : ℕ, ∫⁻ ω, gn n ω ∂P := by
    rw [← lintegral_iSup (f := gn) (fun n ↦ ENNReal.measurable_ofReal.comp
      (stronglyMeasurable_eval_stopAt x₀ hΔτ hY hτ (fn n) t).measurable) hgn_mono]
    refine lintegral_congr fun ω ↦ le_antisymm ?_
      (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact (show gn ⌈f (X (stopAt t τ ω) ω)⌉₊ ω = g ω by
      dsimp [gn, g, fn]; rw [min_eq_left (Nat.le_ceil _)]) ▸ le_iSup (gn · ω) _
  have hgn_lint (n : ℕ) : ∫⁻ ω, gn n ω ∂P = ENNReal.ofReal (∫ ω, fn n (X (stopAt t τ ω) ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
      (stronglyMeasurable_eval_stopAt x₀ hΔτ hY hτ (fn n) t).aestronglyMeasurable n
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn_nn n _)]; exact min_le_right _ _))
      (ae_of_all _ fun _ ↦ hfn_nn n _)).symm
  have hl_R : ∫⁻ ω, g ω ∂P = ENNReal.ofReal R := by
    rw [hl_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono (hgn_mono hmn))
      (by simp_rw [hgn_lint]; exact (ENNReal.continuous_ofReal.tendsto R).comp hlim_rhs)
  have hf_stop_int : Integrable (fun ω ↦ f (X (stopAt t τ ω) ω)) P :=
    ⟨(stronglyMeasurable_eval_stopAt x₀ hΔτ hY hτ f t).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      simp_rw [show ∀ ω, ‖f (X (stopAt t τ ω) ω)‖ₑ = g ω from fun _ ↦ Real.eNorm_eq_ofReal (hf0 _)]
      rw [hl_R]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hf_stop_int, ?_⟩
  have hofReal := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hf_stop_int (ae_of_all _ fun _ ↦ hf0 _)).trans hl_R)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hf0 _),
    ENNReal.toReal_ofReal hR_nn] at hofReal

/-- Specialization of `stopped_dynkin_of_nonneg` when $\nu = \delta_{x_0}$. -/
theorem stopped_dynkin_dirac_of_nonneg {P : Measure Ω}
    {q : S → S → ℝ} {Λ : ℝ} (hq : IsBoundedRateGenerator q Λ) (x₀ : S)
    {Δτ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → S}
    (hΔτ : ∀ n, Measurable (Δτ n)) (hY : ∀ n, Measurable (Y n)) (hindep_Δτ : iIndepFun Δτ P)
    (hlaw_Δτ : ∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure Λ.toNNReal) P)
    (hlaw_Y : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (Measure.dirac x₀) (countableUniformizedKernel q Λ hq)) P)
    (hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural (countableUniformizedProcess x₀ Δτ Y)
      (stronglyMeasurable_countableUniformizedProcess x₀ hΔτ hY)) τ)
    (t : ℝ≥0) {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hsum : ∀ x, Summable fun y ↦ q x y * |f y - f x|)
    (hf_dom : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ),
      ∑' y, q (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω) y *
        |f y - f (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)|) P) :
    Integrable (fun ω ↦ f (countableUniformizedProcess x₀ Δτ Y (stopAt t τ ω) ω)) P ∧
      ∫ ω, f (countableUniformizedProcess x₀ Δτ Y (stopAt t τ ω) ω) ∂P =
        f x₀ + ∫ ω, (∫ s in (0 : ℝ)..(stopAt t τ ω : ℝ),
          rateGenerator q f (countableUniformizedProcess x₀ Δτ Y s.toNNReal ω)) ∂P := by
  have := hindep_Δτ.isProbabilityMeasure
  have hY0_law : HasLaw (Y 0) (Measure.dirac x₀) P :=
    ⟨(hY 0).aemeasurable, by
      rw [show Y 0 = (fun x : ℕ → S ↦ x 0) ∘ (fun ω j ↦ Y j ω) from rfl,
        ← Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval hY), hlaw_Y.map_eq,
        markovChainLaw_map_eval_zero]⟩
  have hΔτ0_pos : ∀ᵐ ω ∂P, 0 < Δτ 0 ω :=
    ((ae_map_iff (hlaw_Δτ 0).aemeasurable measurableSet_Ioi).mp
      ((hlaw_Δτ 0).map_eq.symm ▸ ae_pos_expMeasure _)).mono fun _ hω ↦ NNReal.coe_pos.mp hω
  have hfX0_ae : (fun ω ↦ f (countableUniformizedProcess x₀ Δτ Y 0 ω)) =ᵐ[P] fun _ ↦ f x₀ := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep_Δτ hlaw_Δτ,
      hΔτ0_pos, hY0_law.ae_eq_of_dirac] with ω hω h0 hY0
    rw [countableUniformizedProcess_zero_of_tendsto x₀ Y hω h0, hY0]
  obtain ⟨hint, heq⟩ := stopped_dynkin_of_nonneg hq x₀ hΔτ hY hindep_Δτ hlaw_Δτ hlaw_Y
    hindep_Δτ_Y hτ t hf0 hsum ((integrable_const (f x₀)).congr hfX0_ae.symm) hf_dom
  exact ⟨hint, by rw [heq, integral_congr_ae hfX0_ae, integral_const, probReal_univ, one_smul]⟩
end MartingaleAndStoppedDynkin

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses
/-- Unit-rate upward Poisson jump kernel $q(n, m) = \mathbf{1}_{m = n + 1}$ on $\mathbb{N}$. -/
def poissonWalkRate (n m : ℕ) : ℝ := if m = n + 1 then 1 else 0

/-- `poissonWalkRate` satisfies `IsBoundedRateGenerator` on $\mathbb{N}$ with rate $\Lambda = 1$. -/
theorem isBoundedRateGenerator_poissonWalkRate : IsBoundedRateGenerator poissonWalkRate 1 :=
  ⟨zero_lt_one, fun n ↦ by simp [poissonWalkRate],
    fun n m ↦ by dsimp [poissonWalkRate]; split_ifs <;> norm_num,
    fun n ↦ (hasSum_ite_eq (n + 1) (1 : ℝ)).summable,
    fun n ↦ le_of_eq (hasSum_ite_eq (n + 1) (1 : ℝ)).tsum_eq⟩

/-- Concrete non-vacuity witness on $\mathbb{N}$: the canonical realization of `poissonWalkRate`
satisfies all hypotheses of `stopped_dynkin_dirac_of_nonneg` for $f(n) = n$, yielding
$\mathbb{E}[X_t] = t$ for every $t \in \mathbb{R}_{\ge 0}$. -/
theorem exists_poissonWalk_stopped_dynkin (t : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Δτ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℕ),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (Δτ n)) ∧ (∀ n, Measurable (Y n)) ∧
      iIndepFun Δτ P ∧ (∀ n, HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure (1 : ℝ).toNNReal) P) ∧
      HasLaw (fun ω n ↦ Y n ω) (markovChainLaw (Measure.dirac 0)
        (countableUniformizedKernel poissonWalkRate 1 isBoundedRateGenerator_poissonWalkRate)) P ∧
      IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P ∧
      ∫ ω, ((countableUniformizedProcess 0 Δτ Y t ω : ℕ) : ℝ) ∂P = (t : ℝ) := by
  classical
  let κ := countableUniformizedKernel poissonWalkRate 1 isBoundedRateGenerator_poissonWalkRate
  let μ1 : Measure ℝ≥0 := nnrealExpMeasure 1
  have : IsProbabilityMeasure μ1 := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let P : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ1
  let Δτ : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n ω ↦ ω n
  let Y : ℕ → (ℕ → ℝ≥0) → ℕ := fun n _ ↦ n
  have hΔτ : ∀ n, Measurable (Δτ n) := fun n ↦ measurable_pi_apply n
  have hY : ∀ n, Measurable (Y n) := fun _ ↦ measurable_const
  have hindep_Δτ : iIndepFun Δτ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hμ1_coe : μ1.map (fun x : ℝ≥0 ↦ (x : ℝ)) = expMeasure (1 : ℝ).toNNReal := by
    dsimp only [μ1]; rw [show ((1 : ℝ).toNNReal : ℝ) = 1 by simp, nnrealExpMeasure_def,
      Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure 1] with x hx using Real.coe_toNNReal x hx.le
  have hlaw_Δτ (n : ℕ) : HasLaw (fun ω ↦ (Δτ n ω : ℝ)) (expMeasure (1 : ℝ).toNNReal) P :=
    ⟨(NNReal.continuous_coe.measurable.comp (hΔτ n)).aemeasurable, by
      rw [show (fun ω : ℕ → ℝ≥0 ↦ (Δτ n ω : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Function.eval n from
        rfl, ← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply n),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ1) n).map_eq, hμ1_coe]⟩
  have hκ_eq (a : ℕ) : κ a = Measure.dirac (a + 1) := Measure.ext_of_singleton fun b ↦ by
    rw [countableUniformizedKernel_apply_singleton, outgoingJumpRate_apply,
      Measure.dirac_apply' _ .of_discrete]
    dsimp only [poissonWalkRate]; rw [(hasSum_ite_eq (a + 1) (1 : ℝ)).tsum_eq]
    by_cases h : b = a + 1 <;> simp [h, Set.indicator, eq_comm]
  have hlaw_Y : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw (Measure.dirac 0) κ) P := by
    rw [hasLaw_markovChainLaw_iff (Measure.dirac 0) κ (fun n ↦ (hY n).aemeasurable)]
    refine ⟨by simp [Y, Measure.map_const], fun n ↦ Measure.ext_prod fun {A C} hA hC ↦ ?_⟩
    rw [Measure.map_apply (by fun_prop) (hA.prod hC), prefixLaw_compProd_apply_prod κ hY n hA hC]
    simp_rw [Y, hκ_eq, Measure.dirac_apply' _ hC]
    by_cases hn : n + 1 ∈ C
    · rw [show (fun _ : ℕ → ℝ≥0 ↦ (fun i : Fin (n + 1) ↦ i.val, n + 1)) ⁻¹' (A ×ˢ C) =
        (fun _ : ℕ → ℝ≥0 ↦ fun i : Fin (n + 1) ↦ i.val) ⁻¹' A by ext; simp [hn]]
      simp [hn]
    · rw [show (fun _ : ℕ → ℝ≥0 ↦ (fun i : Fin (n + 1) ↦ i.val, n + 1)) ⁻¹' (A ×ˢ C) = ∅ by
        ext; simp [hn]]
      simp [hn]
  have hindep_Δτ_Y : IndepFun (fun ω n ↦ Δτ n ω) (fun ω n ↦ Y n ω) P :=
    indepFun_const_right (fun ω n ↦ Δτ n ω) (fun n ↦ n)
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hterm (n : ℕ) : (fun m : ℕ ↦ poissonWalkRate n m * (f m - f n)) =
      fun m ↦ if m = n + 1 then (1 : ℝ) else 0 := by
    ext m; dsimp [poissonWalkRate, f]; split_ifs with hm; · subst hm; push_cast; ring
    · simp
  have hterm_abs (n : ℕ) : (fun m : ℕ ↦ poissonWalkRate n m * |f m - f n|) =
      fun m ↦ if m = n + 1 then (1 : ℝ) else 0 := by
    ext m; dsimp [poissonWalkRate, f]; split_ifs with hm; · subst hm; push_cast; simp
    · simp
  have hr (n : ℕ) : (∑' m, poissonWalkRate n m * |f m - f n|) = 1 := by
    rw [hterm_abs n]; exact (hasSum_ite_eq _ _).tsum_eq
  have hdyn := (stopped_dynkin_dirac_of_nonneg (τ := fun _ ↦ (⊤ : WithTop ℝ≥0)) (f := f)
    isBoundedRateGenerator_poissonWalkRate 0 hΔτ hY hindep_Δτ hlaw_Δτ hlaw_Y hindep_Δτ_Y
    (fun _ ↦ by simp) t (fun n ↦ Nat.cast_nonneg n)
    (fun n ↦ by rw [hterm_abs n]; exact (hasSum_ite_eq _ _).summable) (by
      simp_rw [stopAt_top, hr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      exact integrable_const (t : ℝ))).2
  refine ⟨ℕ → ℝ≥0, inferInstance, P, Δτ, Y, inferInstance, hΔτ, hY, hindep_Δτ, hlaw_Δτ,
    hlaw_Y, hindep_Δτ_Y, ?_⟩
  have hgen (n : ℕ) : rateGenerator poissonWalkRate f n = 1 := by
    rw [rateGenerator_apply, hterm n]; exact (hasSum_ite_eq _ _).tsum_eq
  simp_rw [stopAt_top, hgen] at hdyn; simpa [f] using hdyn

/-- Symmetric unit-rate two-state jump kernel $q(b, c) = \mathbf{1}_{c = \neg b}$ on `Bool`. -/
private def boolFlipRate (b c : Bool) : ℝ := if c = !b then 1 else 0

/-- `boolFlipRate` satisfies `IsBoundedRateGenerator` on `Bool` with rate $\Lambda = 1$. -/
private theorem isBoundedRateGenerator_boolFlipRate : IsBoundedRateGenerator boolFlipRate 1 :=
  ⟨zero_lt_one, fun b ↦ by cases b <;> simp [boolFlipRate],
    fun b c ↦ by cases b <;> cases c <;> simp [boolFlipRate],
    fun _ ↦ (hasSum_fintype _).summable,
    fun b ↦ by cases b <;> simp [tsum_fintype, boolFlipRate]⟩

/-- Negative witness on `Bool`: the constant-$1$ kernel fails `IsBoundedRateGenerator`. -/
theorem not_isBoundedRateGenerator_const_one_bool :
    ¬ IsBoundedRateGenerator (fun _ _ : Bool ↦ (1 : ℝ)) 1 :=
  fun h ↦ one_ne_zero (h.diag_zero false)
end Witnesses
end ProbabilityTheory
