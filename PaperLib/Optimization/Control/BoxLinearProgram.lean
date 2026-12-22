/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Symmetric Box Linear Maximization in $L^\infty$ and Dual $L^1$ Duality

This module develops the analytical theory of symmetric componentwise $L^\infty$ box-constrained
linear maximization, exact dual weighted $L^1$ objective values, uniqueness up to null sets on the
nonzero support of the sensitivity weight, composition pullbacks along state trajectories, and
Hilbert-space norm-ball Cauchy–Schwarz duality over general measure spaces and compact real
intervals. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Symmetric box admissibility and analytical sign maximizer**:
   `OptimalControl.IsSymmBoxBounded`, `OptimalControl.IsSymmBoxBoundedOn`, and the componentwise
   sign maximizer `OptimalControl.symmBoxMaximizer`, together with Borel measurability of
   `Real.sign`, a.e. strong measurability, $L^p$ membership, and pointwise inner-product and norm
   identities.
2. **Dual weighted-$L^1$ solution and characterization**: universal upper bound, exact attainment
   by `±symmBoxMaximizer w ε`, complete necessary and sufficient a.e. optimality characterization,
   and uniqueness up to global sign on the active support.
3. **Trajectory pullbacks, interval specialization, and norm-ball duality**: equivalence between
   state-dependent perturbation maximization and $L^\infty$ box linear programming, compact-interval
   specializations, Hilbert-space norm-ball Cauchy–Schwarz upper bounds, and explicit two-channel
   witnesses on `[0, 1]`.

## Main definitions

* `OptimalControl.IsSymmBoxBounded`: a.e. symmetric componentwise box constraint `-ε ≤ δ ≤ ε` on a
  measure space.
* `OptimalControl.IsSymmBoxBoundedOn`: interval-restricted symmetric box constraint on `[t₀, t_f]`.
* `OptimalControl.symmBoxMaximizer`: componentwise analytical sign maximizer
  `ω ↦ (Real.sign (w ω i) * ε ω i)_i`.
* `OptimalControl.IsSymmBoxMaxOptimal`: optimality predicate for the symmetric $L^\infty$ box
  linear maximization problem.
* `OptimalControl.IsSymmBoxMaxOptimalOn`: interval-restricted optimality predicate on `[t₀, t_f]`.
* `OptimalControl.IsNormBounded`: a.e. norm-ball constraint `‖δ ω‖ ≤ ε ω` in a normed space.
* `OptimalControl.IsNormBoundedOn`: interval-restricted norm-ball constraint on `[t₀, t_f]`.

## Main results

* `OptimalControl.measurable_real_sign`, `OptimalControl.aestronglyMeasurable_symmBoxMaximizer`,
  `OptimalControl.isSymmBoxBounded_symmBoxMaximizer`, `OptimalControl.memLp_of_isSymmBoxBounded`,
  `OptimalControl.memLp_symmBoxMaximizer`, `OptimalControl.inner_symmBoxMaximizer_eq`,
  `OptimalControl.norm_symmBoxMaximizer_le`: measurability, $L^p$ regularity, box feasibility, and
  pointwise duality identities for `OptimalControl.symmBoxMaximizer`.
* `OptimalControl.abs_integral_inner_le_of_isSymmBoxBounded`,
  `OptimalControl.integral_inner_symmBoxMaximizer_eq`,
  `OptimalControl.isSymmBoxMaxOptimal_symmBoxMaximizer`,
  `OptimalControl.isSymmBoxMaxOptimal_neg_symmBoxMaximizer`,
  `OptimalControl.isSymmBoxMaxOptimal_iff_ae`,
  `OptimalControl.eq_or_eq_neg_ae_of_isSymmBoxMaxOptimal`: dual weighted-$L^1$ bound, exact
  attainment, full a.e. optimality characterization, and uniqueness up to global sign.
* `OptimalControl.composition_boxLP_duality`,
  `OptimalControl.intervalIntegral_inner_le_of_isSymmBoxBoundedOn`,
  `OptimalControl.isSymmBoxMaxOptimalOn_symmBoxMaximizer`: state-trajectory pullback equivalence
  and compact-interval specializations.
* `OptimalControl.abs_integral_inner_le_of_isNormBounded`,
  `OptimalControl.intervalIntegral_inner_le_of_isNormBoundedOn`: Hilbert-space norm-ball
  Cauchy–Schwarz sensitivity bounds.
* `OptimalControl.witness_isSymmBoxMaxOptimalOn_unitInterval`,
  `OptimalControl.witness_not_isSymmBoxMaxOptimalOn_zero_unitInterval`,
  `OptimalControl.witness_isNormBoundedOn_and_not_unitInterval`: concrete two-channel non-vacuity
  and strict suboptimality witnesses on `[0, 1]`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, `isbn:0070542368`.
* L. Cesari, *Optimization—Theory and Applications*, Applications of Mathematics, Vol. 17,
  Springer, 1983, `doi:10.1007/978-1-4613-8165-5`.
* H. Hermes and J. P. LaSalle, *Functional Analysis and Time Optimal Control*, Mathematics in
  Science and Engineering, Vol. 56, Academic Press, 1969, `doi:10.1016/s0076-5392(08)x6004-7`.
* J. Warga, *Optimal Control of Differential and Functional Equations*, Academic Press, 1972,
  `doi:10.1016/c2013-0-11669-8`.
* R. Bellman, I. Glicksberg, and O. Gross, *On the bang-bang control problem*, Quarterly of
  Applied Mathematics, 1956, `doi:10.1090/qam/78516`.
* Jonathan R. Cangelosi, Matthias Heinkenschloss, *Sensitivity of ODE Solutions and Quantities
  of Interest with Respect to Component Functions in the Dynamics*, arXiv:2411.09655 (2024)
  (source licensed under CC BY 4.0).

## Tags

optimal control, linear programming, bang-bang control, box constraints, L1-L-infinity duality,
sensitivity analysis
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace OptimalControl

/-! ### 1. Pointwise Scalar Sign-Weighted Box Identities -/

/-- `Real.sign` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_real_sign : Measurable Real.sign := by
  have h_eq : Real.sign = fun r : ℝ ↦
      if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := rfl
  rw [h_eq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma real_sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma mul_real_sign_mul_eq_abs_mul (w e : ℝ) :
    w * (Real.sign w * e) = |w| * e := by
  rw [← mul_assoc, mul_comm w (Real.sign w), real_sign_mul_self_eq_abs]

private lemma abs_sub_mul_eq_zero_iff {w d e : ℝ} :
    |w| * e - w * d = 0 ↔ w ≠ 0 → d = Real.sign w * e := by
  obtain hn | rfl | hp := lt_trichotomy w 0
  · rw [abs_of_neg hn, Real.sign_of_neg hn, neg_one_mul]
    have hw : w ≠ 0 := hn.ne
    constructor
    · intro h _
      have hsum : w * (e + d) = 0 := by linarith
      rcases mul_eq_zero.mp hsum with h0 | hed
      · exact absurd h0 hw
      · linarith
    · intro h
      rw [h hw]; ring
  · simp
  · rw [abs_of_pos hp, Real.sign_of_pos hp, one_mul]
    have hw : w ≠ 0 := hp.ne'
    constructor
    · intro h _
      have hdiff : w * (e - d) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h0 | hed
      · exact absurd h0 hw
      · linarith
    · intro h
      rw [h hw]; ring

private lemma sub_abs_mul_nonneg_of_abs_le {w d e : ℝ} (hd : |d| ≤ e) :
    0 ≤ |w| * e - w * d := by
  have hwd : w * d ≤ |w * d| := le_abs_self (w * d)
  rw [abs_mul] at hwd
  have hmul : |w| * |d| ≤ |w| * e := mul_le_mul_of_nonneg_left hd (abs_nonneg w)
  linarith

private lemma add_abs_mul_nonneg_of_abs_le {w d e : ℝ} (hd : |d| ≤ e) :
    0 ≤ |w| * e + w * d := by
  have h := sub_abs_mul_nonneg_of_abs_le (w := -w) hd
  rw [abs_neg, neg_mul] at h
  linarith

/-! ### 2. Symmetric Box Admissibility and Analytical Sign Maximizer -/

section PointwiseSymmetricBox

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Almost-everywhere symmetric componentwise box constraint `-ε(ω)_i ≤ δ(ω)_i ≤ ε(ω)_i`
for vector-valued perturbations `δ : Ω → EuclideanSpace ℝ ι` with bound
`ε : Ω → EuclideanSpace ℝ ι`. -/
@[expose] def IsSymmBoxBounded (μ : Measure Ω) (ε δ : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ᵐ ω ∂μ, ∀ i : ι, -ε ω i ≤ δ ω i ∧ δ ω i ≤ ε ω i

lemma isSymmBoxBounded_def (μ : Measure Ω) (ε δ : Ω → EuclideanSpace ℝ ι) :
    IsSymmBoxBounded μ ε δ =
      (∀ᵐ ω ∂μ, ∀ i : ι, -ε ω i ≤ δ ω i ∧ δ ω i ≤ ε ω i) := rfl

@[grind =]
lemma isSymmBoxBounded_iff {μ : Measure Ω} {ε δ : Ω → EuclideanSpace ℝ ι} :
    IsSymmBoxBounded μ ε δ ↔
      ∀ᵐ ω ∂μ, ∀ i : ι, -ε ω i ≤ δ ω i ∧ δ ω i ≤ ε ω i := Iff.rfl

/-- Equivalent characterization of `OptimalControl.IsSymmBoxBounded` via coordinatewise absolute
values `|δ(ω)_i| ≤ ε(ω)_i`. -/
theorem isSymmBoxBounded_iff_abs_le {μ : Measure Ω} {ε δ : Ω → EuclideanSpace ℝ ι} :
    IsSymmBoxBounded μ ε δ ↔ ∀ᵐ ω ∂μ, ∀ i : ι, |δ ω i| ≤ ε ω i := by
  simp only [isSymmBoxBounded_iff, abs_le]

/-- Symmetric invariance of `OptimalControl.IsSymmBoxBounded` under negation `δ ↦ -δ`. -/
theorem IsSymmBoxBounded.neg {μ : Measure Ω} {ε δ : Ω → EuclideanSpace ℝ ι}
    (h : IsSymmBoxBounded μ ε δ) : IsSymmBoxBounded μ ε (-δ) := by
  rw [isSymmBoxBounded_iff_abs_le] at h ⊢
  filter_upwards [h] with ω hω i
  simpa only [Pi.neg_apply, PiLp.neg_apply, abs_neg] using hω i

@[simp, grind =]
theorem isSymmBoxBounded_neg_iff {μ : Measure Ω} {ε δ : Ω → EuclideanSpace ℝ ι} :
    IsSymmBoxBounded μ ε (-δ) ↔ IsSymmBoxBounded μ ε δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsSymmBoxBounded.neg⟩

/-- If a symmetric box has a feasible element `δ`, then `0 ≤ ε(ω)_i` almost everywhere. -/
theorem IsSymmBoxBounded.bound_nonneg_ae {μ : Measure Ω} {ε δ : Ω → EuclideanSpace ℝ ι}
    (h : IsSymmBoxBounded μ ε δ) : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i := by
  rw [isSymmBoxBounded_iff_abs_le] at h
  filter_upwards [h] with ω hω i using (abs_nonneg (δ ω i)).trans (hω i)

/-- The zero perturbation is symmetric-box feasible iff `0 ≤ ε(ω)_i` almost everywhere. -/
@[simp, grind =]
theorem isSymmBoxBounded_zero_iff {μ : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} :
    IsSymmBoxBounded μ ε 0 ↔ ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i := by
  rw [isSymmBoxBounded_iff_abs_le]
  simp only [Pi.zero_apply, PiLp.zero_apply, abs_zero]

/-- Symmetric componentwise box constraint on a compact interval `[t₀, t_f] ⊆ ℝ` with respect to
Lebesgue measure. -/
@[expose] def IsSymmBoxBoundedOn (t₀ t_f : ℝ) (ε δ : ℝ → EuclideanSpace ℝ ι) : Prop :=
  IsSymmBoxBounded (volume.restrict (Icc t₀ t_f)) ε δ

lemma isSymmBoxBoundedOn_def (t₀ t_f : ℝ) (ε δ : ℝ → EuclideanSpace ℝ ι) :
    IsSymmBoxBoundedOn t₀ t_f ε δ =
      IsSymmBoxBounded (volume.restrict (Icc t₀ t_f)) ε δ := rfl

@[grind =]
lemma isSymmBoxBoundedOn_iff {t₀ t_f : ℝ} {ε δ : ℝ → EuclideanSpace ℝ ι} :
    IsSymmBoxBoundedOn t₀ t_f ε δ ↔
      ∀ᵐ t ∂volume.restrict (Icc t₀ t_f), ∀ i : ι, -ε t i ≤ δ t i ∧ δ t i ≤ ε t i :=
  Iff.rfl

end PointwiseSymmetricBox

section PurePointwiseMaximizer

variable {Ω ι : Type*}

/-- Componentwise analytical sign maximizer `δ̂_i(ω) = Real.sign (w_i(ω)) * ε_i(ω)` for the
symmetric box-constrained linear program with sensitivity weight `w` and box bound `ε`. -/
@[expose] noncomputable def symmBoxMaximizer (w ε : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ Real.sign (w ω i) * ε ω i

lemma symmBoxMaximizer_def (w ε : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    symmBoxMaximizer w ε ω = WithLp.toLp 2 fun i ↦ Real.sign (w ω i) * ε ω i := rfl

@[simp, grind =]
lemma symmBoxMaximizer_apply (w ε : Ω → EuclideanSpace ℝ ι) (ω : Ω) (i : ι) :
    symmBoxMaximizer w ε ω i = Real.sign (w ω i) * ε ω i := rfl

/-- Three-branch evaluation of `OptimalControl.symmBoxMaximizer` when `0 < w(ω)_i`. -/
theorem symmBoxMaximizer_apply_of_pos {w ε : Ω → EuclideanSpace ℝ ι} {ω : Ω} {i : ι}
    (hpos : 0 < w ω i) : symmBoxMaximizer w ε ω i = ε ω i := by
  rw [symmBoxMaximizer_apply, Real.sign_of_pos hpos, one_mul]

/-- Three-branch evaluation of `OptimalControl.symmBoxMaximizer` when `w(ω)_i < 0`. -/
theorem symmBoxMaximizer_apply_of_neg {w ε : Ω → EuclideanSpace ℝ ι} {ω : Ω} {i : ι}
    (hneg : w ω i < 0) : symmBoxMaximizer w ε ω i = -ε ω i := by
  rw [symmBoxMaximizer_apply, Real.sign_of_neg hneg, neg_one_mul]

/-- Three-branch evaluation of `OptimalControl.symmBoxMaximizer` when `w(ω)_i = 0`. -/
theorem symmBoxMaximizer_apply_of_eq_zero {w ε : Ω → EuclideanSpace ℝ ι} {ω : Ω} {i : ι}
    (hzero : w ω i = 0) : symmBoxMaximizer w ε ω i = 0 := by
  rw [symmBoxMaximizer_apply, hzero, Real.sign_zero, zero_mul]

/-- Pointwise inner-product identity `⟪w(ω), symmBoxMaximizer w ε ω⟫_ℝ = ∑ i, |w(ω)_i| * ε(ω)_i`.
-/
theorem inner_symmBoxMaximizer_eq [Fintype ι] (w ε : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ = ∑ i : ι, |w ω i| * ε ω i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, symmBoxMaximizer_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, mul_real_sign_mul_eq_abs_mul]

/-- Pointwise norm contraction `‖symmBoxMaximizer w ε ω‖ ≤ ‖ε ω‖`. -/
theorem norm_symmBoxMaximizer_le [Fintype ι] (w ε : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    ‖symmBoxMaximizer w ε ω‖ ≤ ‖ε ω‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [symmBoxMaximizer_apply, mul_pow]
  have hs : Real.sign (w ω i) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_real_sign_le_one (w ω i), abs_nonneg (Real.sign (w ω i))]
  exact mul_le_of_le_one_left (sq_nonneg (ε ω i)) hs

end PurePointwiseMaximizer

section MeasurableMaximizer

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Whenever `0 ≤ ε(ω)_i` almost everywhere, `symmBoxMaximizer w ε` satisfies
`OptimalControl.IsSymmBoxBounded μ ε`. -/
theorem isSymmBoxBounded_symmBoxMaximizer {μ : Measure Ω} (w : Ω → EuclideanSpace ℝ ι)
    {ε : Ω → EuclideanSpace ℝ ι} (hε : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i) :
    IsSymmBoxBounded μ ε (symmBoxMaximizer w ε) := by
  rw [isSymmBoxBounded_iff_abs_le]
  filter_upwards [hε] with ω hω i
  rw [symmBoxMaximizer_apply, abs_mul, abs_of_nonneg (hω i)]
  exact mul_le_of_le_one_left (hω i) (abs_real_sign_le_one (w ω i))

/-- Strong measurability of `OptimalControl.symmBoxMaximizer w ε` from strong measurability of
`w` and `ε`. -/
@[fun_prop]
theorem aestronglyMeasurable_symmBoxMaximizer [Finite ι] {μ : Measure Ω}
    {w ε : Ω → EuclideanSpace ℝ ι}
    (hw : AEStronglyMeasurable w μ) (hε : AEStronglyMeasurable ε μ) :
    AEStronglyMeasurable (symmBoxMaximizer w ε) μ := by
  have : Fintype ι := Fintype.ofFinite ι
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_aestronglyMeasurable ?_
  refine (AEMeasurable.of_eval fun i ↦ ?_).aestronglyMeasurable
  have hwi : AEMeasurable (fun ω ↦ w ω i) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw).aemeasurable
  have hεi : AEMeasurable (fun ω ↦ ε ω i) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hε).aemeasurable
  exact (measurable_real_sign.comp_aemeasurable hwi).mul hεi

end MeasurableMaximizer

section FiniteDimensionalSymmetricBox

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Any measurable perturbation `δ` in the symmetric box of an $L^p$ bound `ε` belongs to
$L^p(\mu; \mathbb{R}^\iota)$. -/
theorem memLp_of_isSymmBoxBounded {μ : Measure Ω} {p : ℝ≥0∞} {ε δ : Ω → EuclideanSpace ℝ ι}
    (hε : MemLp ε p μ) (hδ_meas : AEStronglyMeasurable δ μ)
    (hδ_box : IsSymmBoxBounded μ ε δ) : MemLp δ p μ := by
  refine hε.of_le hδ_meas ?_
  rw [isSymmBoxBounded_iff_abs_le] at hδ_box
  filter_upwards [hδ_box] with ω hω
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ ε ω i := (abs_nonneg (δ ω i)).trans (hω i)
  rw [← sq_abs (δ ω i), ← sq_abs (ε ω i), abs_of_nonneg hnonneg]
  exact pow_le_pow_left₀ (abs_nonneg _) (hω i) 2

/-- Specialization of `OptimalControl.memLp_of_isSymmBoxBounded` to $L^\infty$. -/
theorem memLp_top_of_isSymmBoxBounded {μ : Measure Ω} {ε δ : Ω → EuclideanSpace ℝ ι}
    (hε : MemLp ε ∞ μ) (hδ_meas : AEStronglyMeasurable δ μ)
    (hδ_box : IsSymmBoxBounded μ ε δ) : MemLp δ ∞ μ :=
  memLp_of_isSymmBoxBounded hε hδ_meas hδ_box

/-- If `w` is a.e. strongly measurable and `ε ∈ L^p(μ)`, then `symmBoxMaximizer w ε ∈ L^p(μ)`. -/
theorem memLp_symmBoxMaximizer {μ : Measure Ω} {p : ℝ≥0∞} {w ε : Ω → EuclideanSpace ℝ ι}
    (hw : AEStronglyMeasurable w μ) (hε : MemLp ε p μ) :
    MemLp (symmBoxMaximizer w ε) p μ :=
  hε.of_le (aestronglyMeasurable_symmBoxMaximizer hw hε.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ norm_symmBoxMaximizer_le w ε ω)

/-- Specialization: if `w` is a.e. strongly measurable and `ε ∈ L^\infty(μ)`, then
`symmBoxMaximizer w ε ∈ L^\infty(μ)`. -/
theorem memLp_top_symmBoxMaximizer_of_memLp_top {μ : Measure Ω} {w ε : Ω → EuclideanSpace ℝ ι}
    (hw : AEStronglyMeasurable w μ) (hε : MemLp ε ∞ μ) :
    MemLp (symmBoxMaximizer w ε) ∞ μ :=
  memLp_symmBoxMaximizer hw hε

/-! ### 3. Analytical Solution and Dual $L^1$ Value of the Symmetric Box Linear Program -/

/-- Optimality predicate for the symmetric $L^\infty$ box-constrained linear maximization problem
`max_{δ} |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ|` subject to `δ ∈ L^\infty(μ)` and `-ε ≤ δ ≤ ε` a.e. -/
@[expose] def IsSymmBoxMaxOptimal (μ : Measure Ω) (w ε δ : Ω → EuclideanSpace ℝ ι) : Prop :=
  MemLp δ ∞ μ ∧ IsSymmBoxBounded μ ε δ ∧
    ∀ δ' : Ω → EuclideanSpace ℝ ι, MemLp δ' ∞ μ → IsSymmBoxBounded μ ε δ' →
      |∫ ω, ⟪w ω, δ' ω⟫_ℝ ∂μ| ≤ |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ|

lemma isSymmBoxMaxOptimal_def (μ : Measure Ω) (w ε δ : Ω → EuclideanSpace ℝ ι) :
    IsSymmBoxMaxOptimal μ w ε δ =
      (MemLp δ ∞ μ ∧ IsSymmBoxBounded μ ε δ ∧
        ∀ δ' : Ω → EuclideanSpace ℝ ι, MemLp δ' ∞ μ → IsSymmBoxBounded μ ε δ' →
          |∫ ω, ⟪w ω, δ' ω⟫_ℝ ∂μ| ≤ |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ|) := rfl

@[grind =]
lemma isSymmBoxMaxOptimal_iff {μ : Measure Ω} {w ε δ : Ω → EuclideanSpace ℝ ι} :
    IsSymmBoxMaxOptimal μ w ε δ ↔
      MemLp δ ∞ μ ∧ IsSymmBoxBounded μ ε δ ∧
        ∀ δ' : Ω → EuclideanSpace ℝ ι, MemLp δ' ∞ μ → IsSymmBoxBounded μ ε δ' →
          |∫ ω, ⟪w ω, δ' ω⟫_ℝ ∂μ| ≤ |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| := Iff.rfl

/-- Interval-restricted optimality predicate on `[t₀, t_f]` for the symmetric $L^\infty$
box-constrained linear program. -/
@[expose] def IsSymmBoxMaxOptimalOn (t₀ t_f : ℝ) (w ε δ : ℝ → EuclideanSpace ℝ ι) : Prop :=
  IsSymmBoxMaxOptimal (volume.restrict (Icc t₀ t_f)) w ε δ

lemma isSymmBoxMaxOptimalOn_def (t₀ t_f : ℝ) (w ε δ : ℝ → EuclideanSpace ℝ ι) :
    IsSymmBoxMaxOptimalOn t₀ t_f w ε δ =
      IsSymmBoxMaxOptimal (volume.restrict (Icc t₀ t_f)) w ε δ := rfl

@[grind =]
lemma isSymmBoxMaxOptimalOn_iff {t₀ t_f : ℝ} {w ε δ : ℝ → EuclideanSpace ℝ ι} :
    IsSymmBoxMaxOptimalOn t₀ t_f w ε δ ↔
      IsSymmBoxMaxOptimal (volume.restrict (Icc t₀ t_f)) w ε δ := Iff.rfl

/-- Symmetry of `OptimalControl.IsSymmBoxMaxOptimal` under sign flip `δ ↦ -δ`. -/
theorem IsSymmBoxMaxOptimal.neg {μ : Measure Ω} {w ε δ : Ω → EuclideanSpace ℝ ι}
    (h : IsSymmBoxMaxOptimal μ w ε δ) : IsSymmBoxMaxOptimal μ w ε (-δ) := by
  rcases h with ⟨hLp, hbox, hmax⟩
  refine ⟨hLp.neg, hbox.neg, fun δ' hδ'_Lp hδ'_box ↦ ?_⟩
  have heq : |∫ ω, ⟪w ω, (-δ) ω⟫_ℝ ∂μ| = |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| := by
    simp only [Pi.neg_apply, inner_neg_right, integral_neg, abs_neg]
  rw [heq]
  exact hmax δ' hδ'_Lp hδ'_box

@[simp, grind =]
theorem isSymmBoxMaxOptimal_neg_iff {μ : Measure Ω} {w ε δ : Ω → EuclideanSpace ℝ ι} :
    IsSymmBoxMaxOptimal μ w ε (-δ) ↔ IsSymmBoxMaxOptimal μ w ε δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsSymmBoxMaxOptimal.neg⟩

private lemma integrable_inner_of_integrable_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {w δ : Ω → E}
    (hw : Integrable w μ) (hδ : MemLp δ ∞ μ) :
    Integrable (fun ω ↦ ⟪w ω, δ ω⟫_ℝ) μ := by
  refine ((memLp_one_iff_integrable.mpr hw.norm).integrable_mul hδ.norm).mono'
    (hw.aestronglyMeasurable.inner hδ.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (w ω) (δ ω)

private lemma integrable_sum_abs_mul_of_integrable_of_memLp_top {μ : Measure Ω}
    {w ε : Ω → EuclideanSpace ℝ ι} (hw : Integrable w μ) (hε : MemLp ε ∞ μ) :
    Integrable (fun ω ↦ ∑ i : ι, |w ω i| * ε ω i) μ := by
  have h_eq : (fun ω ↦ ∑ i : ι, |w ω i| * ε ω i) =
      fun ω ↦ ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ := by
    ext ω; exact (inner_symmBoxMaximizer_eq w ε ω).symm
  rw [h_eq]
  exact integrable_inner_of_integrable_of_memLp_top hw
    (memLp_top_symmBoxMaximizer_of_memLp_top hw.aestronglyMeasurable hε)

/-- **Dual weighted-$L^1$ sensitivity bound**: for any integrable sensitivity weight `w`,
$L^\infty$ error bound `ε`, and measurable symmetric-box perturbation `δ` (`-ε ≤ δ ≤ ε` a.e.),
`|∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| ≤ ∫ ω, ∑ i, |w ω i| * ε ω i ∂μ`.
Note that no separate `MemLp δ ∞ μ` hypothesis is required because `memLp_top_of_isSymmBoxBounded`
derives it automatically from `MemLp ε ∞ μ` and `IsSymmBoxBounded μ ε δ`. -/
theorem abs_integral_inner_le_of_isSymmBoxBounded {μ : Measure Ω}
    {w ε δ : Ω → EuclideanSpace ℝ ι} (hw : Integrable w μ) (hε : MemLp ε ∞ μ)
    (hδ_meas : AEStronglyMeasurable δ μ) (hδ_box : IsSymmBoxBounded μ ε δ) :
    |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| ≤ ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
  have hδ_top : MemLp δ ∞ μ := memLp_top_of_isSymmBoxBounded hε hδ_meas hδ_box
  have hint_lhs : Integrable (fun ω ↦ ⟪w ω, δ ω⟫_ℝ) μ :=
    integrable_inner_of_integrable_of_memLp_top hw hδ_top
  have hint_rhs : Integrable (fun ω ↦ ∑ i : ι, |w ω i| * ε ω i) μ :=
    integrable_sum_abs_mul_of_integrable_of_memLp_top hw hε
  rw [isSymmBoxBounded_iff_abs_le] at hδ_box
  calc |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ|
      = ‖∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖⟪w ω, δ ω⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
          refine integral_mono_ae hint_lhs.norm hint_rhs ?_
          filter_upwards [hδ_box] with ω hω
          rw [Real.norm_eq_abs, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct]
          calc |∑ i : ι, δ ω i * w ω i|
              ≤ ∑ i : ι, |δ ω i * w ω i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : ι, |w ω i| * ε ω i := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)

/-- **Exact dual objective value** of `OptimalControl.symmBoxMaximizer`: whenever `0 ≤ ε(ω)_i`
almost everywhere, `hw : Integrable w μ`, and `hε : MemLp ε ∞ μ`,
`ω ↦ ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ` is integrable and `symmBoxMaximizer w ε` achieves the exact
weighted-$L^1$ integral `∫ ω, ∑ i, |w ω i| * ε ω i ∂μ`. -/
theorem integral_inner_symmBoxMaximizer_eq {μ : Measure Ω}
    {w ε : Ω → EuclideanSpace ℝ ι} (hε_nonneg : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i)
    (hw : Integrable w μ) (hε : MemLp ε ∞ μ) :
    Integrable (fun ω ↦ ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ) μ ∧
      ∫ ω, ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ ∂μ = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ ∧
        |∫ ω, ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ ∂μ| = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
  have hint : Integrable (fun ω ↦ ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ) μ :=
    integrable_inner_of_integrable_of_memLp_top hw
      (memLp_top_symmBoxMaximizer_of_memLp_top hw.aestronglyMeasurable hε)
  have heq : ∫ ω, ⟪w ω, symmBoxMaximizer w ε ω⟫_ℝ ∂μ = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ inner_symmBoxMaximizer_eq w ε ω)
  have hnonneg_int : 0 ≤ ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hε_nonneg] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hω i)
  exact ⟨hint, heq, by rw [heq, abs_of_nonneg hnonneg_int]⟩

/-- **Analytical optimality of `symmBoxMaximizer`**: under `Integrable w μ`, `MemLp ε ∞ μ`, and
`0 ≤ ε` a.e., `symmBoxMaximizer w ε` solves the symmetric $L^\infty$ box linear program. -/
theorem isSymmBoxMaxOptimal_symmBoxMaximizer {μ : Measure Ω}
    {w ε : Ω → EuclideanSpace ℝ ι} (hw : Integrable w μ) (hε : MemLp ε ∞ μ)
    (hε_nonneg : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i) :
    IsSymmBoxMaxOptimal μ w ε (symmBoxMaximizer w ε) := by
  refine ⟨memLp_top_symmBoxMaximizer_of_memLp_top hw.aestronglyMeasurable hε,
    isSymmBoxBounded_symmBoxMaximizer w hε_nonneg, fun δ' hδ'_Lp hδ'_box ↦ ?_⟩
  rw [(integral_inner_symmBoxMaximizer_eq hε_nonneg hw hε).2.2]
  exact abs_integral_inner_le_of_isSymmBoxBounded hw hε hδ'_Lp.aestronglyMeasurable hδ'_box

/-- **Analytical optimality of `-symmBoxMaximizer`**: `-symmBoxMaximizer w ε` also solves the
symmetric $L^\infty$ box linear program. -/
theorem isSymmBoxMaxOptimal_neg_symmBoxMaximizer {μ : Measure Ω}
    {w ε : Ω → EuclideanSpace ℝ ι} (hw : Integrable w μ) (hε : MemLp ε ∞ μ)
    (hε_nonneg : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i) :
    IsSymmBoxMaxOptimal μ w ε (-symmBoxMaximizer w ε) :=
  (isSymmBoxMaxOptimal_symmBoxMaximizer hw hε hε_nonneg).neg

private lemma isSymmBoxMaxOptimal_ae_pos_branch {μ : Measure Ω} {w ε δ : Ω → EuclideanSpace ℝ ι}
    (hw : Integrable w μ) (hε : MemLp ε ∞ μ) (hδ_Lp : MemLp δ ∞ μ)
    (hδ_box : IsSymmBoxBounded μ ε δ)
    (hint_eq : ∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ i : ι, w ω i ≠ 0 → ε ω i ≠ 0 → δ ω i = Real.sign (w ω i) * ε ω i := by
  have hint_rhs := integrable_sum_abs_mul_of_integrable_of_memLp_top hw hε
  have hint_lhs := integrable_inner_of_integrable_of_memLp_top hw hδ_Lp
  have hbox_abs := isSymmBoxBounded_iff_abs_le.mp hδ_box
  have hdiff_zero : ∫ ω, ((∑ i : ι, |w ω i| * ε ω i) - ⟪w ω, δ ω⟫_ℝ) ∂μ = 0 := by
    rw [integral_sub hint_rhs hint_lhs, hint_eq, sub_self]
  have hdiff_nonneg :
      0 ≤ᵐ[μ] fun ω ↦ (∑ i : ι, |w ω i| * ε ω i) - ⟪w ω, δ ω⟫_ℝ := by
    filter_upwards [hbox_abs] with ω hω
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_comm (δ ω i) (w ω i)]
    exact sub_abs_mul_nonneg_of_abs_le (hω i)
  have hae_zero :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hint_rhs.sub hint_lhs)).mp hdiff_zero
  filter_upwards [hae_zero, hbox_abs] with ω hω0 hω_box i hwi _
  change (∑ j : ι, |w ω j| * ε ω j) - ⟪w ω, δ ω⟫_ℝ = 0 at hω0
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hω0
  simp only [star_trivial, dotProduct, ← Finset.sum_sub_distrib] at hω0
  have hterm_zero : |w ω i| * ε ω i - δ ω i * w ω i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      rw [mul_comm (δ ω j) (w ω j)]
      exact sub_abs_mul_nonneg_of_abs_le (hω_box j)).mp hω0 i (Finset.mem_univ i)
  rw [mul_comm (δ ω i) (w ω i)] at hterm_zero
  exact abs_sub_mul_eq_zero_iff.mp hterm_zero hwi

private lemma integral_inner_eq_of_ae_sign {μ : Measure Ω} {w ε δ : Ω → EuclideanSpace ℝ ι}
    (hδ_box : IsSymmBoxBounded μ ε δ)
    (hpos_ae : ∀ᵐ ω ∂μ, ∀ i : ι, w ω i ≠ 0 → ε ω i ≠ 0 → δ ω i = Real.sign (w ω i) * ε ω i) :
    ∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
  have hbox_abs := isSymmBoxBounded_iff_abs_le.mp hδ_box
  refine integral_congr_ae ?_
  filter_upwards [hpos_ae, hbox_abs] with ω hω hω_box
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : w ω i = 0
  · simp [hwi]
  · by_cases hεi : ε ω i = 0
    · have hδi : δ ω i = 0 := abs_eq_zero.mp (le_antisymm (hεi ▸ hω_box i) (abs_nonneg _))
      simp [hδi, hεi]
    · rw [hω i hwi hεi, mul_comm, mul_real_sign_mul_eq_abs_mul]

/-- **Complete necessary and sufficient optimality characterization**: for `Integrable w μ`,
`MemLp ε ∞ μ`, and `0 ≤ ε` a.e., a perturbation `δ` solves `IsSymmBoxMaxOptimal μ w ε δ` if and
only if `δ ∈ L^\infty(μ)`, `δ` lies in the symmetric box, and either
`(∀ᵐ ω ∂μ, ∀ i, w ω i ≠ 0 → ε ω i ≠ 0 → δ ω i = Real.sign (w ω i) * ε ω i)` or
`(∀ᵐ ω ∂μ, ∀ i, w ω i ≠ 0 → ε ω i ≠ 0 → δ ω i = -Real.sign (w ω i) * ε ω i)`. -/
theorem isSymmBoxMaxOptimal_iff_ae {μ : Measure Ω} {w ε δ : Ω → EuclideanSpace ℝ ι}
    (hw : Integrable w μ) (hε : MemLp ε ∞ μ) (hε_nonneg : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i) :
    IsSymmBoxMaxOptimal μ w ε δ ↔
      MemLp δ ∞ μ ∧ IsSymmBoxBounded μ ε δ ∧
        ((∀ᵐ ω ∂μ, ∀ i : ι, w ω i ≠ 0 → ε ω i ≠ 0 → δ ω i = Real.sign (w ω i) * ε ω i) ∨
          (∀ᵐ ω ∂μ, ∀ i : ι, w ω i ≠ 0 → ε ω i ≠ 0 → δ ω i = -Real.sign (w ω i) * ε ω i)) := by
  have hopt_val := (integral_inner_symmBoxMaximizer_eq hε_nonneg hw hε).2.2
  have hopt_sol := isSymmBoxMaxOptimal_symmBoxMaximizer hw hε hε_nonneg
  constructor
  · rintro ⟨hδ_Lp, hδ_box, hδ_max⟩
    refine ⟨hδ_Lp, hδ_box, ?_⟩
    -- Step 1: Comparing against `symmBoxMaximizer w ε` forces exact modulus attainment.
    have hle1 : |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| ≤ ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ :=
      abs_integral_inner_le_of_isSymmBoxBounded hw hε hδ_Lp.aestronglyMeasurable hδ_box
    have hle2 : ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ ≤ |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| := by
      rw [← hopt_val]
      exact hδ_max (symmBoxMaximizer w ε) hopt_sol.1 hopt_sol.2.1
    have habs_eq : |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ :=
      le_antisymm hle1 hle2
    -- Step 2: Split on the sign of `∫ ⟪w, δ⟫`; the negative branch reduces via `-δ`.
    rcases abs_cases (∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ) with ⟨hpos_int, _⟩ | ⟨hneg_int, _⟩
    · exact Or.inl
        (isSymmBoxMaxOptimal_ae_pos_branch hw hε hδ_Lp hδ_box (hpos_int.symm.trans habs_eq))
    · right
      have hint_neg : ∫ ω, ⟪w ω, (-δ) ω⟫_ℝ ∂μ = ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
        simp only [Pi.neg_apply, inner_neg_right, integral_neg]
        linarith
      have hneg := isSymmBoxMaxOptimal_ae_pos_branch hw hε hδ_Lp.neg hδ_box.neg hint_neg
      filter_upwards [hneg] with ω hω i hwi hεi
      have hneg_eq := hω i hwi hεi
      simp only [Pi.neg_apply, PiLp.neg_apply, neg_eq_iff_eq_neg] at hneg_eq
      linarith [hneg_eq]
  · rintro ⟨hδ_Lp, hδ_box, hcases⟩
    -- Step 3: Conversely, either active-set sign condition attains the dual weighted-L1 bound.
    refine ⟨hδ_Lp, hδ_box, fun δ' hδ'_Lp hδ'_box ↦ ?_⟩
    have hbound := abs_integral_inner_le_of_isSymmBoxBounded hw hε hδ'_Lp.aestronglyMeasurable
      hδ'_box
    have hnonneg : 0 ≤ ∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hε_nonneg] with ω hω
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hω i)
    rcases hcases with hpos_ae | hneg_ae
    · rw [integral_inner_eq_of_ae_sign hδ_box hpos_ae, abs_of_nonneg hnonneg]
      exact hbound
    · have hneg_ae' : ∀ᵐ ω ∂μ, ∀ i : ι,
          w ω i ≠ 0 → ε ω i ≠ 0 → (-δ) ω i = Real.sign (w ω i) * ε ω i := by
        filter_upwards [hneg_ae] with ω hω i hwi hεi
        simp only [Pi.neg_apply, PiLp.neg_apply]
        linarith [hω i hwi hεi]
      have hint_neg := integral_inner_eq_of_ae_sign hδ_box.neg hneg_ae'
      simp only [Pi.neg_apply, inner_neg_right, integral_neg] at hint_neg
      have hint_eq : ∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ = -∫ ω, (∑ i : ι, |w ω i| * ε ω i) ∂μ := by
        linarith
      rw [hint_eq, abs_neg, abs_of_nonneg hnonneg]
      exact hbound

/-- **Almost-everywhere uniqueness up to global sign** when every component of `w` is a.e. nonzero
and `0 < ε(ω)_i` a.e.: the only optimal solutions in $L^\infty(\mu)$ are `±symmBoxMaximizer w ε`
up to `μ`-null sets. -/
theorem eq_or_eq_neg_ae_of_isSymmBoxMaxOptimal {μ : Measure Ω}
    {w ε δ : Ω → EuclideanSpace ℝ ι} (hw : Integrable w μ) (hε : MemLp ε ∞ μ)
    (hw_ne : ∀ᵐ ω ∂μ, ∀ i : ι, w ω i ≠ 0) (hε_pos : ∀ᵐ ω ∂μ, ∀ i : ι, 0 < ε ω i)
    (hopt : IsSymmBoxMaxOptimal μ w ε δ) :
    (δ =ᵐ[μ] symmBoxMaximizer w ε) ∨ (δ =ᵐ[μ] -symmBoxMaximizer w ε) := by
  have hε_nonneg : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε ω i := by
    filter_upwards [hε_pos] with ω hω i using (hω i).le
  obtain ⟨_, _, hcases⟩ := (isSymmBoxMaxOptimal_iff_ae hw hε hε_nonneg).mp hopt
  rcases hcases with hpos_ae | hneg_ae
  · left
    filter_upwards [hpos_ae, hw_ne, hε_pos] with ω hω hw_ω hε_ω
    ext i
    exact hω i (hw_ω i) (hε_ω i).ne'
  · right
    filter_upwards [hneg_ae, hw_ne, hε_pos] with ω hω hw_ω hε_ω
    ext i
    simp only [Pi.neg_apply, PiLp.neg_apply, symmBoxMaximizer_apply, ← neg_mul]
    exact hω i (hw_ω i) (hε_ω i).ne'

end FiniteDimensionalSymmetricBox

/-! ### 4. Composition Pullback Equivalence and Compact-Interval Specialization -/

section CompositionAndIntervals

variable {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- **Equivalence between state-space perturbation maximization and $L^\infty$ box linear
programming**: pulling back two-argument model perturbations `δg : Ω × X → EuclideanSpace ℝ ι`
along a trajectory `x̂ : Ω → X` via `ω ↦ δg (ω, x̂ ω)` has the exact same feasible image and
maximum objective value as `L^\infty(μ)` perturbations `δ : Ω → EuclideanSpace ℝ ι`, because every
feasible `δ` lifts to the state-independent perturbation `(ω, _) ↦ δ ω`. -/
theorem composition_boxLP_duality {μ : Measure Ω} (x_hat : Ω → X)
    {w : Ω → EuclideanSpace ℝ ι} {ε_field : Ω × X → EuclideanSpace ℝ ι}
    (hw : Integrable w μ) (hε_Lp : MemLp (fun ω ↦ ε_field (ω, x_hat ω)) ∞ μ)
    (hε_nonneg : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ ε_field (ω, x_hat ω) i) :
    (∀ δg : Ω × X → EuclideanSpace ℝ ι,
        AEStronglyMeasurable (fun ω ↦ δg (ω, x_hat ω)) μ →
        IsSymmBoxBounded μ (fun ω ↦ ε_field (ω, x_hat ω)) (fun ω ↦ δg (ω, x_hat ω)) →
          |∫ ω, ⟪w ω, δg (ω, x_hat ω)⟫_ℝ ∂μ| ≤
            ∫ ω, (∑ i : ι, |w ω i| * ε_field (ω, x_hat ω) i) ∂μ) ∧
      ∃ δg_opt : Ω × X → EuclideanSpace ℝ ι,
        MemLp (fun ω ↦ δg_opt (ω, x_hat ω)) ∞ μ ∧
        IsSymmBoxBounded μ (fun ω ↦ ε_field (ω, x_hat ω)) (fun ω ↦ δg_opt (ω, x_hat ω)) ∧
        |∫ ω, ⟪w ω, δg_opt (ω, x_hat ω)⟫_ℝ ∂μ| =
          ∫ ω, (∑ i : ι, |w ω i| * ε_field (ω, x_hat ω) i) ∂μ := by
  set ε : Ω → EuclideanSpace ℝ ι := fun ω ↦ ε_field (ω, x_hat ω)
  refine ⟨fun δg hmeas hbox ↦ abs_integral_inner_le_of_isSymmBoxBounded hw hε_Lp hmeas hbox, ?_⟩
  refine ⟨fun p ↦ symmBoxMaximizer w ε p.1,
    memLp_top_symmBoxMaximizer_of_memLp_top hw.aestronglyMeasurable hε_Lp,
    isSymmBoxBounded_symmBoxMaximizer w hε_nonneg,
    (integral_inner_symmBoxMaximizer_eq hε_nonneg hw hε_Lp).2.2⟩

/-- **Compact-interval QoI sensitivity upper bound**: for `t₀ ≤ t_f`, any integrable sensitivity
weight `w` on `[t₀, t_f]`, $L^\infty([t₀, t_f])$ box bound `ε`, and measurable symmetric-box
perturbation `δ` (`-ε ≤ δ ≤ ε` a.e. on `[t₀, t_f]`),
`|∫ t in t₀..t_f, ⟪w t, δ t⟫_ℝ| ≤ ∫ t in t₀..t_f, ∑ i, |w t i| * ε t i`. -/
theorem intervalIntegral_inner_le_of_isSymmBoxBoundedOn {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {w ε δ : ℝ → EuclideanSpace ℝ ι}
    (hw : IntegrableOn w (Icc t₀ t_f) volume)
    (hε : MemLp ε ∞ (volume.restrict (Icc t₀ t_f)))
    (hδ_meas : AEStronglyMeasurable δ (volume.restrict (Icc t₀ t_f)))
    (hδ_box : IsSymmBoxBoundedOn t₀ t_f ε δ) :
    |∫ t in t₀..t_f, ⟪w t, δ t⟫_ℝ| ≤ ∫ t in t₀..t_f, (∑ i : ι, |w t i| * ε t i) := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact abs_integral_inner_le_of_isSymmBoxBounded hw hε hδ_meas hδ_box

/-- **Compact-interval analytical optimality**: `symmBoxMaximizer w ε` and `-symmBoxMaximizer w ε`
solve `IsSymmBoxMaxOptimalOn t₀ t_f w ε` and attain the interval integral
`∫ t in t₀..t_f, ∑ i, |w t i| * ε t i` when `t₀ ≤ t_f`. -/
theorem isSymmBoxMaxOptimalOn_symmBoxMaximizer {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {w ε : ℝ → EuclideanSpace ℝ ι}
    (hw : IntegrableOn w (Icc t₀ t_f) volume)
    (hε : MemLp ε ∞ (volume.restrict (Icc t₀ t_f)))
    (hε_nonneg : ∀ᵐ t ∂volume.restrict (Icc t₀ t_f), ∀ i : ι, 0 ≤ ε t i) :
    IsSymmBoxMaxOptimalOn t₀ t_f w ε (symmBoxMaximizer w ε) ∧
      IsSymmBoxMaxOptimalOn t₀ t_f w ε (-symmBoxMaximizer w ε) ∧
      |∫ t in t₀..t_f, ⟪w t, symmBoxMaximizer w ε t⟫_ℝ| =
        ∫ t in t₀..t_f, (∑ i : ι, |w t i| * ε t i) := by
  refine ⟨isSymmBoxMaxOptimal_symmBoxMaximizer hw hε hε_nonneg,
    isSymmBoxMaxOptimal_neg_symmBoxMaximizer hw hε hε_nonneg, ?_⟩
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact (integral_inner_symmBoxMaximizer_eq hε_nonneg hw hε).2.2

end CompositionAndIntervals

/-! ### 5. Norm-Ball Constraint Counterpart (Cauchy–Schwarz Duality) -/

section NormBoundedDefs

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- Pointwise a.e. norm constraint `‖δ(ω)‖ ≤ ε(ω)` in a normed additive group `E`. -/
@[expose] def IsNormBounded (μ : Measure Ω) (ε : Ω → ℝ) (δ : Ω → E) : Prop :=
  ∀ᵐ ω ∂μ, ‖δ ω‖ ≤ ε ω

lemma isNormBounded_def (μ : Measure Ω) (ε : Ω → ℝ) (δ : Ω → E) :
    IsNormBounded μ ε δ = (∀ᵐ ω ∂μ, ‖δ ω‖ ≤ ε ω) := rfl

@[grind =]
lemma isNormBounded_iff {μ : Measure Ω} {ε : Ω → ℝ} {δ : Ω → E} :
    IsNormBounded μ ε δ ↔ ∀ᵐ ω ∂μ, ‖δ ω‖ ≤ ε ω := Iff.rfl

/-- Compact-interval pointwise a.e. norm constraint `‖δ(t)‖ ≤ ε(t)` on `[t₀, t_f]`. -/
@[expose] def IsNormBoundedOn (t₀ t_f : ℝ) (ε : ℝ → ℝ) (δ : ℝ → E) : Prop :=
  IsNormBounded (volume.restrict (Icc t₀ t_f)) ε δ

lemma isNormBoundedOn_def (t₀ t_f : ℝ) (ε : ℝ → ℝ) (δ : ℝ → E) :
    IsNormBoundedOn t₀ t_f ε δ = IsNormBounded (volume.restrict (Icc t₀ t_f)) ε δ := rfl

@[grind =]
lemma isNormBoundedOn_iff {t₀ t_f : ℝ} {ε : ℝ → ℝ} {δ : ℝ → E} :
    IsNormBoundedOn t₀ t_f ε δ ↔ ∀ᵐ t ∂volume.restrict (Icc t₀ t_f), ‖δ t‖ ≤ ε t := Iff.rfl

end NormBoundedDefs

section NormBoundedDuality

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Norm-ball sensitivity upper bound**: for any integrable `w : Ω → E`, $L^\infty$ scalar
bound `ε : Ω → ℝ`, and measurable perturbation `δ : Ω → E` with `‖δ(ω)‖ ≤ ε(ω)` a.e.,
`|∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| ≤ ∫ ω, ‖w ω‖ * ε ω ∂μ`. -/
theorem abs_integral_inner_le_of_isNormBounded {μ : Measure Ω} {w δ : Ω → E} {ε : Ω → ℝ}
    (hw : Integrable w μ) (hε : MemLp ε ∞ μ) (hδ_meas : AEStronglyMeasurable δ μ)
    (hδ_norm : IsNormBounded μ ε δ) :
    |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ| ≤ ∫ ω, ‖w ω‖ * ε ω ∂μ := by
  have hδ_top : MemLp δ ∞ μ := hε.mono' hδ_meas hδ_norm
  have hint_lhs : Integrable (fun ω ↦ ⟪w ω, δ ω⟫_ℝ) μ :=
    integrable_inner_of_integrable_of_memLp_top hw hδ_top
  have hint_rhs : Integrable (fun ω ↦ ‖w ω‖ * ε ω) μ :=
    (memLp_one_iff_integrable.mpr hw.norm).integrable_mul hε
  calc |∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ|
      = ‖∫ ω, ⟪w ω, δ ω⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖⟪w ω, δ ω⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖w ω‖ * ε ω ∂μ := by
          refine integral_mono_ae hint_lhs.norm hint_rhs ?_
          filter_upwards [hδ_norm] with ω hω
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm (w ω) (δ ω)).trans
            (mul_le_mul_of_nonneg_left hω (norm_nonneg _))

/-- Compact-interval specialization of `OptimalControl.abs_integral_inner_le_of_isNormBounded`. -/
theorem intervalIntegral_inner_le_of_isNormBoundedOn {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {w δ : ℝ → E} {ε : ℝ → ℝ}
    (hw : IntegrableOn w (Icc t₀ t_f) volume)
    (hε : MemLp ε ∞ (volume.restrict (Icc t₀ t_f)))
    (hδ_meas : AEStronglyMeasurable δ (volume.restrict (Icc t₀ t_f)))
    (hδ_norm : IsNormBoundedOn t₀ t_f ε δ) :
    |∫ t in t₀..t_f, ⟪w t, δ t⟫_ℝ| ≤ ∫ t in t₀..t_f, ‖w t‖ * ε t := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact abs_integral_inner_le_of_isNormBounded hw hε hδ_meas hδ_norm

end NormBoundedDuality

/-! ### 6. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete two-channel witness on `[0, 1]` with constant sensitivity weight `w(t) = (2, -3)` and
box bound `ε(t) = (1, 1)`: `symmBoxMaximizer w ε` is optimal and attains exact value `5`. -/
theorem witness_isSymmBoxMaxOptimalOn_unitInterval :
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[2, -3]
    let ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    IsSymmBoxMaxOptimalOn 0 1 w ε (symmBoxMaximizer w ε) ∧
      (∫ t in (0 : ℝ)..1, ⟪w t, symmBoxMaximizer w ε t⟫_ℝ) = 5 := by
  dsimp only
  set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[2, -3]
  set ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
  have hw : IntegrableOn w (Icc 0 1) volume := integrableOn_const (by simp)
  have hε : MemLp ε ∞ (volume.restrict (Icc 0 1)) := memLp_top_const _
  have hε_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ i : Fin 2, 0 ≤ ε t i :=
    Eventually.of_forall fun _ i ↦ by fin_cases i <;> norm_num [ε]
  refine ⟨(isSymmBoxMaxOptimalOn_symmBoxMaximizer zero_le_one hw hε hε_nonneg).1, ?_⟩
  have hconst : (fun t : ℝ ↦ ⟪w t, symmBoxMaximizer w ε t⟫_ℝ) = fun _ ↦ (5 : ℝ) := by
    ext t
    rw [inner_symmBoxMaximizer_eq, Fin.sum_univ_two]
    norm_num [w, ε]
  rw [hconst, intervalIntegral.integral_const]
  norm_num

/-- Concrete negative witness on `[0, 1]`: the feasible zero perturbation `0` is strictly
suboptimal (`0 < 5`) for `w(t) = (2, -3)` and `ε(t) = (1, 1)`, hence does not satisfy
`OptimalControl.IsSymmBoxMaxOptimalOn`. -/
theorem witness_not_isSymmBoxMaxOptimalOn_zero_unitInterval :
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[2, -3]
    let ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    IsSymmBoxBoundedOn 0 1 ε 0 ∧ ¬ IsSymmBoxMaxOptimalOn 0 1 w ε 0 := by
  dsimp only
  set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[2, -3]
  set ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
  have hε_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ i : Fin 2, 0 ≤ ε t i :=
    Eventually.of_forall fun _ i ↦ by fin_cases i <;> norm_num [ε]
  refine ⟨isSymmBoxBounded_zero_iff.mpr hε_nonneg, fun hopt ↦ ?_⟩
  obtain ⟨hwit_opt, hwit_val⟩ := witness_isSymmBoxMaxOptimalOn_unitInterval
  have hle := hopt.2.2 (symmBoxMaximizer w ε) hwit_opt.1 hwit_opt.2.1
  have hzero_int : |∫ t in Icc (0 : ℝ) 1, ⟪w t, (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t⟫_ℝ| = 0 := by
    simp
  have hfive_int : |∫ t in Icc (0 : ℝ) 1, ⟪w t, symmBoxMaximizer w ε t⟫_ℝ| = 5 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hwit_val]
    norm_num
  linarith

/-- Concrete non-degeneracy witness for `OptimalControl.IsNormBoundedOn`: on `[0, 1]` with scalar
bound `ε(t) = 1`, the constant unit vector `(1, 0)` satisfies `IsNormBoundedOn 0 1 ε`, whereas
`(2, 0)` violates `IsNormBoundedOn 0 1 ε`. -/
theorem witness_isNormBoundedOn_and_not_unitInterval :
    IsNormBoundedOn 0 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsNormBoundedOn 0 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · rw [isNormBoundedOn_iff]
    refine Eventually.of_forall fun _ ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · rw [isNormBoundedOn_iff]
    intro hae
    have hnorm_sq : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have hfalse : ∀ᵐ _ : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), False := by
      filter_upwards [hae] with _ ht
      nlinarith [norm_nonneg (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))]
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
    have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    simp [hfalse] at hvol

end Witnesses

end OptimalControl
