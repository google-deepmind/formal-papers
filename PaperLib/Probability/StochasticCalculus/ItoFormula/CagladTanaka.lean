module

public import PaperLib.Probability.StochasticCalculus.CagladVariation
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Caglad
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.CagladTwoRegulator
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Itô–Tanaka Formula for Continuous Itô Processes Plus Càglàd Bounded-Variation Paths

This module establishes the piecewise-$C^2$ Itô–Tanaka formula and zero quadratic occupation on
finite point sets for semimartingales of the form $X_t = Y_t + \xi_t$, where $Y$ is a
one-dimensional continuous Brownian Itô process (`ProbabilityTheory.IsItoProcess`) and $\xi$ is an
adapted process with càglàd locally-bounded-variation sample paths vanishing at zero
(`ProbabilityTheory.IsCagladBVZero`), together with its jump-integral reformulation and concrete
Wiener-space examples.

## Main declarations

- `ProbabilityTheory.IsItoProcess.add_caglad_integral_indicator_eq_zero`,
  `ProbabilityTheory.IsItoProcess.add_caglad_integral_indicator_sq_eq_zero`: zero quadratic
  occupation of $Y + \xi$ on any finite set $S \subset \mathbb{R}$.
- `ProbabilityTheory.IsItoProcess.comp_piecewiseContDiff_add_caglad_indist`,
  `ProbabilityTheory.IsItoProcess.comp_piecewiseContDiff_add_caglad_rightLim_indist`:
  piecewise-$C^2$ Itô–Tanaka formula for $Y + \xi$ and its right-limit form.
- `ProbabilityTheory.IsItoProcess.comp_piecewiseContDiff_add_caglad_jumpIntegral_indist`,
  `ProbabilityTheory.IsItoProcess.comp_piecewiseContDiff_add_caglad_rightLim_jumpIntegral_indist`:
  jump-integral form expressing jump contributions as integrals of $w'$ against positive and
  negative jump sizes $\Delta^{+, \pm}\xi$.
- `ProbabilityTheory.exists_piecewiseContDiff_add_caglad_formula`,
  `ProbabilityTheory.exists_caglad_itoFormula_requires_jump_term`: concrete Wiener-space examples
  for $w(x) = x|x|$ with an initial jump in $\xi$, illustrating the formula and the necessity of
  the jump term.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Convolution

namespace ProbabilityTheory

/-! ### 1. Zero quadratic occupation on finite sets -/

section ZeroOccupation

private lemma isStronglyPredictable_add_caglad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Y ξ : ℝ≥0 → Ω → ℝ}
    (hYp : IsStronglyPredictable ℱ Y) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω)) :
    IsStronglyPredictable ℱ (fun s ω ↦ Y s ω + ξ s ω) :=
  hYp.add (hξ_adapt.isStronglyPredictable_of_isLeftContinuous
    fun ω ↦ (hξ_bv ω).isCaglad.isLeftContinuous)

private lemma measurable_add_caglad_path {Ω : Type*} {Y ξ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcY : Continuous (fun t ↦ Y t ω)) (hξ : IsCagladBVZero (fun t ↦ ξ t ω)) :
    Measurable (fun s ↦ Y s ω + ξ s ω) :=
  hcY.measurable.add (measurable_of_isCagladBVZero hξ)

private def occBump0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def occPhi (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := occBump0 (((n : ℝ) + 1) * (x - a))

private def occBump1 (a : ℝ) : ContDiffBump (a + 5 / 2) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def occEta (a : ℝ) (x : ℝ) : ℝ := (occBump1 a).normed volume x

private def occConst (a : ℝ) (n : ℕ) : ℝ := ∫ t : ℝ, occPhi a n t

private def occSecond (a : ℝ) (n : ℕ) (t : ℝ) : ℝ := occPhi a n t - occConst a n * occEta a t

private def occDeriv (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∫ t in (a - 1)..x, occSecond a n t

private def occFun (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∫ t in (a - 1)..x, occDeriv a n t

private lemma contDiff_occPhi (a : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (occPhi a n) := by
  refine occBump0.contDiff.comp ?_
  exact contDiff_const.mul (contDiff_id.sub contDiff_const)

private lemma occPhi_nonneg (a : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ occPhi a n x :=
  occBump0.nonneg

private lemma occPhi_le_one (a : ℝ) (n : ℕ) (x : ℝ) : occPhi a n x ≤ 1 :=
  occBump0.le_one

private lemma occPhi_self (a : ℝ) (n : ℕ) : occPhi a n a = 1 := by
  rw [occPhi, sub_self, mul_zero]
  exact occBump0.one_of_mem_closedBall (by simp [occBump0])

private lemma occPhi_eq_zero_of_notMem {a : ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∉ Ioo (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1))) :
    occPhi a n x = 0 := by
  refine occBump0.zero_of_le_dist ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [occBump0, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hn]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  have h1 : 1 / ((n : ℝ) + 1) ≤ |x - a| := by
    rcases hx with h | h
    · exact (by linarith : 1 / ((n : ℝ) + 1) ≤ -(x - a)).trans (neg_le_abs _)
    · exact (by linarith : 1 / ((n : ℝ) + 1) ≤ x - a).trans (le_abs_self _)
  calc
    (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp
    _ ≤ ((n : ℝ) + 1) * |x - a| := mul_le_mul_of_nonneg_left h1 hn.le

private lemma occPhi_eq_zero_of_le {a : ℝ} {n : ℕ} {x : ℝ} (hx : x ≤ a - 1) :
    occPhi a n x = 0 := by
  apply occPhi_eq_zero_of_notMem
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]) (by positivity)
  intro hm; linarith [hm.1]

private lemma occPhi_eq_zero_of_ge {a : ℝ} {n : ℕ} {x : ℝ} (hx : a + 1 ≤ x) :
    occPhi a n x = 0 := by
  apply occPhi_eq_zero_of_notMem
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]) (by positivity)
  intro hm; linarith [hm.2]

private lemma integrable_occPhi (a : ℝ) (n : ℕ) : Integrable (occPhi a n) volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Icc (a - 1) (a + 1)) ?_).mp
    ((contDiff_occPhi a n).continuous.continuousOn.integrableOn_Icc)
  intro x hx
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  exact hx (by rcases hnot with h | h <;>
    [exact occPhi_eq_zero_of_le h.le; exact occPhi_eq_zero_of_ge h.le])

private lemma occConst_nonneg (a : ℝ) (n : ℕ) : 0 ≤ occConst a n :=
  integral_nonneg (occPhi_nonneg a n)

private lemma occConst_le (a : ℝ) (n : ℕ) : occConst a n ≤ 2 / ((n : ℝ) + 1) := by
  let I : Set ℝ := Ioo (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1))
  have hzero : ∀ t ∉ I, occPhi a n t = 0 := fun _ ht ↦ occPhi_eq_zero_of_notMem ht
  rw [occConst, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hint : IntegrableOn (occPhi a n) I volume :=
    (contDiff_occPhi a n).continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hle : ∫ t in I, occPhi a n t ∂volume ≤ ∫ _ in I, (1 : ℝ) ∂volume :=
    setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun t _ ↦ occPhi_le_one a n t
  have hpos : 0 ≤ a + 1 / ((n : ℝ) + 1) - (a - 1 / ((n : ℝ) + 1)) := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal hpos]
  ring

private lemma occEta_eq_zero_of_le {a x : ℝ} (hx : x ≤ a + 2) : occEta a x = 0 := by
  dsimp only [occEta]
  rw [ContDiffBump.normed_def, (occBump1 a).zero_of_le_dist (by
    rw [occBump1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith), zero_div]

private lemma occEta_eq_zero_of_ge {a x : ℝ} (hx : a + 3 ≤ x) : occEta a x = 0 := by
  dsimp only [occEta]
  rw [ContDiffBump.normed_def, (occBump1 a).zero_of_le_dist (by
    rw [occBump1, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith), zero_div]

private lemma occEta_le_const (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |occEta a x| ≤ C := by
  refine ⟨1 / volume.real (Metric.closedBall (a + 5 / 2) (occBump1 a).rIn), by positivity,
    fun x ↦ ?_⟩
  dsimp only [occEta]
  rw [abs_of_nonneg ((occBump1 a).nonneg_normed x)]
  exact (occBump1 a).normed_le_div_measure_closedBall_rIn (μ := volume) x

private lemma contDiff_occSecond (a : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (occSecond a n) :=
  (contDiff_occPhi a n).sub (contDiff_const.mul (occBump1 a).contDiff_normed)

private lemma integral_occSecond_eq_zero (a : ℝ) (n : ℕ) :
    ∫ t : ℝ, occSecond a n t ∂volume = 0 := by
  change ∫ t : ℝ, (occPhi a n t - occConst a n * (occBump1 a).normed volume t) ∂volume = 0
  rw [integral_sub (integrable_occPhi a n) ((occBump1 a).integrable_normed.const_mul _),
    integral_const_mul, (occBump1 a).integral_normed, mul_one, ← occConst, sub_self]

private lemma occSecond_eq_zero_outside {a : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ≤ a - 1 ∨ a + 3 ≤ t) : occSecond a n t = 0 := by
  rcases ht with h | h
  · rw [occSecond, occPhi_eq_zero_of_le h, occEta_eq_zero_of_le (by linarith), mul_zero, sub_zero]
  · rw [occSecond, occPhi_eq_zero_of_ge (by linarith), occEta_eq_zero_of_ge h, mul_zero, sub_zero]

private lemma occDeriv_eq_zero_of_le {a : ℝ} {n : ℕ} {x : ℝ} (hx : x ≤ a - 1) :
    occDeriv a n x = 0 := by
  rw [occDeriv, intervalIntegral.integral_symm, neg_eq_zero,
    intervalIntegral.integral_of_le hx]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioc x (a - 1)) ↦
    occSecond_eq_zero_outside (Or.inl ht.2)

private lemma occDeriv_eq_zero_of_ge {a : ℝ} {n : ℕ} {x : ℝ} (hx : a + 3 ≤ x) :
    occDeriv a n x = 0 := by
  have hint := (contDiff_occSecond a n).continuous.intervalIntegrable (μ := volume)
  rw [occDeriv, ← intervalIntegral.integral_add_adjacent_intervals
      (hint (a - 1) (a + 3)) (hint (a + 3) x)]
  have h1 : ∫ t in (a - 1)..(a + 3), occSecond a n t = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦
        occSecond_eq_zero_outside (by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h | h <;> [exact Or.inl h; exact Or.inr h.le])),
      integral_occSecond_eq_zero]
  have h2 : ∫ t in (a + 3)..x, occSecond a n t = 0 := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioc (a + 3) x) ↦
      occSecond_eq_zero_outside (Or.inr ht.1.le)
  rw [h1, h2, add_zero]

private lemma abs_occDeriv_le (a : ℝ) (n : ℕ) (x : ℝ) :
    |occDeriv a n x| ≤ 2 / ((n : ℝ) + 1) := by
  rcases le_or_gt x (a - 1) with hx | hx
  · rw [occDeriv_eq_zero_of_le hx, abs_zero]; positivity
  · have hφ_int := (contDiff_occPhi a n).continuous.intervalIntegrable (μ := volume) (a - 1) x
    have hη_int := (((occBump1 a).continuous_normed (μ := volume)).const_mul
      (occConst a n)).intervalIntegrable (μ := volume) (a - 1) x
    have hsplit : occDeriv a n x =
        (∫ t in (a - 1)..x, occPhi a n t) -
          occConst a n * (∫ t in (a - 1)..x, occEta a t) := by
      change ∫ t in (a - 1)..x, (occPhi a n t - occConst a n * (occBump1 a).normed volume t) =
        (∫ t in (a - 1)..x, occPhi a n t) -
          occConst a n * (∫ t in (a - 1)..x, (occBump1 a).normed volume t)
      rw [intervalIntegral.integral_sub hφ_int hη_int, intervalIntegral.integral_const_mul]
    have hA0 : 0 ≤ ∫ t in (a - 1)..x, occPhi a n t :=
      intervalIntegral.integral_nonneg hx.le fun t _ ↦ occPhi_nonneg a n t
    have hA1 : ∫ t in (a - 1)..x, occPhi a n t ≤ occConst a n := by
      rw [intervalIntegral.integral_of_le hx.le]
      exact setIntegral_le_integral (integrable_occPhi a n) (.of_forall (occPhi_nonneg a n))
    have hB0 : 0 ≤ ∫ t in (a - 1)..x, occEta a t :=
      intervalIntegral.integral_nonneg hx.le fun t _ ↦ (occBump1 a).nonneg_normed t
    have hB1 : ∫ t in (a - 1)..x, occEta a t ≤ 1 := by
      dsimp only [occEta]
      rw [intervalIntegral.integral_of_le hx.le, ← (occBump1 a).integral_normed (μ := volume)]
      exact setIntegral_le_integral ((occBump1 a).integrable_normed (μ := volume))
        (.of_forall (occBump1 a).nonneg_normed)
    have hCB0 : 0 ≤ occConst a n * ∫ t in (a - 1)..x, occEta a t :=
      mul_nonneg (occConst_nonneg a n) hB0
    have hCB1 : occConst a n * ∫ t in (a - 1)..x, occEta a t ≤ occConst a n :=
      mul_le_of_le_one_right (occConst_nonneg a n) hB1
    rw [hsplit, abs_le]
    exact ⟨by linarith [occConst_le a n], by linarith [occConst_le a n]⟩

private lemma abs_occFun_le (a : ℝ) (n : ℕ) (x : ℝ) :
    |occFun a n x| ≤ 8 / ((n : ℝ) + 1) := by
  have hc := (contDiff_occSecond a n).continuous
  have hG : Continuous (occDeriv a n) := intervalIntegral.continuous_primitive
    (fun b c ↦ hc.intervalIntegrable b c) (a - 1)
  rcases le_or_gt x (a - 1) with hx | hx
  · rw [occFun, intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hx,
      setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ∈ Ioc x (a - 1)) ↦
        occDeriv_eq_zero_of_le ht.2), abs_zero]
    positivity
  · let y : ℝ := min x (a + 3)
    have hy1 : a - 1 ≤ y := le_min hx.le (by linarith)
    have hy2 : y - (a - 1) ≤ 4 := by linarith [min_le_right x (a + 3)]
    have heq : occFun a n x = ∫ t in (a - 1)..y, occDeriv a n t := by
      rcases le_or_gt x (a + 3) with hx3 | hx3
      · simp [occFun, y, min_eq_left hx3]
      · simp only [occFun, y, min_eq_right hx3.le]
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hG.intervalIntegrable (a - 1) (a + 3)) (hG.intervalIntegrable (a + 3) x),
          intervalIntegral.integral_of_le hx3.le,
          setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ∈ Ioc (a + 3) x) ↦
            occDeriv_eq_zero_of_ge ht.1.le), add_zero]
    rw [heq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a - 1) (b := y)
      (f := occDeriv a n) (C := 2 / ((n : ℝ) + 1)) fun t _ ↦ by
        simpa [Real.norm_eq_abs] using abs_occDeriv_le a n t
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy1)] at hnorm
    refine hnorm.trans ?_
    calc
      2 / ((n : ℝ) + 1) * (y - (a - 1)) ≤ 2 / ((n : ℝ) + 1) * 4 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = 8 / ((n : ℝ) + 1) := by ring

private lemma contDiff_occFun (a : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (occFun a n) ∧ deriv (occFun a n) = occDeriv a n ∧
      deriv (deriv (occFun a n)) = occSecond a n := by
  have hc2 := (contDiff_occSecond a n).continuous
  have hGd : Differentiable ℝ (occDeriv a n) := fun x ↦
    (hc2.integral_hasStrictDerivAt (a - 1) x).hasDerivAt.differentiableAt
  have hG_deriv : deriv (occDeriv a n) = occSecond a n := funext fun x ↦
    Continuous.deriv_integral _ hc2 (a - 1) x
  have hG_cd1 : ContDiff ℝ 1 (occDeriv a n) :=
    contDiff_one_iff_deriv.mpr ⟨hGd, hG_deriv.symm ▸ hc2⟩
  have hFd : Differentiable ℝ (occFun a n) := fun x ↦
    (hG_cd1.continuous.integral_hasStrictDerivAt (a - 1) x).hasDerivAt.differentiableAt
  have hF_deriv : deriv (occFun a n) = occDeriv a n := funext fun x ↦
    Continuous.deriv_integral _ hG_cd1.continuous (a - 1) x
  have hF_cd2 : ContDiff ℝ 2 (occFun a n) :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨hFd, fun h ↦ by simp at h, hF_deriv.symm ▸ hG_cd1⟩
  exact ⟨hF_cd2, hF_deriv, by rw [hF_deriv, hG_deriv]⟩

private lemma add_caglad_integral_indicator_singleton_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ∫ s in Ioc 0 T, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) *
        (σ s ω) ^ 2 ∂nnvolume = 0 := by
  have hW := hY.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hXp := isStronglyPredictable_add_caglad hY.isStronglyPredictable_X hξ_adapt hξ_bv
  obtain ⟨Cη, -, bη⟩ := occEta_le_const a
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ :=
    hY.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
  have hm_step (m T : ℕ) : ∀ᵐ ω ∂P, ((T : ℝ≥0) : WithTop ℝ≥0) ≤ τ m ω →
      ∫ s in Ioc 0 (T : ℝ≥0), ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) *
        (σ s ω) ^ 2 ∂nnvolume = 0 := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hbd_G : ∀ k s ω, |occDeriv a k (Y s ω + ξ s ω)| ≤ 2 := fun k s ω ↦
      (abs_occDeriv_le a k _).trans
        (div_le_self h2 (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]))
    have hlim_G : ∀ s ω, Tendsto (fun k ↦ occDeriv a k (Y s ω + ξ s ω)) atTop (𝓝 0) := by
      intro s ω
      have hlim2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      exact squeeze_zero_norm (fun k ↦ by
        rw [Real.norm_eq_abs]; exact abs_occDeriv_le a k _) hlim2
    obtain ⟨φ, hφ_mono, hφ_ito⟩ := exists_subseq_tendsto_localItoIntegral hW hY.ae_continuous_W
      hY.locallyBrownianIntegrable_diff (τ m) (hτ_bi m)
      (gk := fun k s ω ↦ occDeriv a k (Y s ω + ξ s ω)) (g := fun _ _ ↦ (0 : ℝ))
      (fun k ↦ (((contDiff_occFun a k).1.continuous_deriv (by norm_num)).congr
        (fun x ↦ congrFun (contDiff_occFun a k).2.1 x)).comp_stronglyMeasurable hXp)
      stronglyMeasurable_const h2 hbd_G (fun _ _ ↦ by norm_num) hlim_G (T : ℝ≥0)
    filter_upwards [hY.ae_continuous_X, hY.ae_integrableOn_drift,
      hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq,
      (hW.localItoIntegral_zero_indist hY.ae_continuous_W).ae_eq_eval (T : ℝ≥0), hφ_ito,
      ae_all_iff.mpr fun k ↦
        (hY.comp_contDiff_add_caglad_indist hξ_adapt hξ_bv
          (contDiff_occFun a k).1).ae_eq_eval (T : ℝ≥0)]
      with ω hcY hμω hσω hI0 hito_seq heq_k hm_le
    have hXm := measurable_add_caglad_path hcY (hξ_bv ω)
    have hind_int : IntegrableOn (fun s ↦
        ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2)
        (Ioc 0 (T : ℝ≥0)) nnvolume :=
      integrableOn_bdd_mul_Ioc (M := 1)
        ((measurable_const.indicator (measurableSet_singleton a)).comp hXm).aestronglyMeasurable
        (fun s _ ↦ by by_cases hmem : Y s ω + ξ s ω = a <;> simp [hmem])
        (hσω (T : ℝ≥0))
    have hφ_int (k : ℕ) : IntegrableOn (fun s ↦ occPhi a k (Y s ω + ξ s ω) * (σ s ω) ^ 2)
        (Ioc 0 (T : ℝ≥0)) nnvolume :=
      integrableOn_bdd_mul_Ioc (M := 1)
        ((contDiff_occPhi a k).continuous.measurable.comp hXm).aestronglyMeasurable
        (fun s _ ↦ by rw [abs_of_nonneg (occPhi_nonneg a k _)]; exact occPhi_le_one a k _)
        (hσω (T : ℝ≥0))
    have hη_int : IntegrableOn (fun s ↦ occEta a (Y s ω + ξ s ω) * (σ s ω) ^ 2)
        (Ioc 0 (T : ℝ≥0)) nnvolume :=
      integrableOn_bdd_mul_Ioc (M := Cη)
        ((occBump1 a).continuous_normed.measurable.comp hXm).aestronglyMeasurable
        (fun s _ ↦ bη _) (hσω (T : ℝ≥0))
    have hGμ_int (k : ℕ) : IntegrableOn (fun s ↦ occDeriv a k (Y s ω + ξ s ω) * μ s ω)
        (Ioc 0 (T : ℝ≥0)) nnvolume :=
      integrableOn_bdd_mul_Ioc (M := 2)
        ((((contDiff_occFun a k).1.continuous_deriv (by norm_num)).congr
          (fun x ↦ congrFun (contDiff_occFun a k).2.1 x)).measurable.comp
          hXm).aestronglyMeasurable
        (fun s _ ↦ (abs_occDeriv_le a k _).trans
          (div_le_self h2 (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])))
        (hμω (T : ℝ≥0))
    have hocc_le (k : ℕ) :
        (1 / 2 : ℝ) * ∫ s in Ioc 0 (T : ℝ≥0),
            ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume ≤
          (1 / 2 : ℝ) * ∫ s in Ioc 0 (T : ℝ≥0),
            occPhi a k (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hind_int (hφ_int k)
        measurableSet_Ioc fun s _ ↦ ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hmem : Y s ω + ξ s ω = a
      · simp [hmem, occPhi_self]
      · simp [hmem, occPhi_nonneg]
    have hrhs_eq (k : ℕ) :
        (1 / 2 : ℝ) * ∫ s in Ioc 0 (T : ℝ≥0),
            occPhi a k (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume =
          (occFun a k (Y (T : ℝ≥0) ω + ξ (T : ℝ≥0) ω) - occFun a k (Y 0 ω)) -
            (∫ s in Ioc 0 (T : ℝ≥0), occDeriv a k (Y s ω + ξ s ω) * μ s ω ∂nnvolume) +
            (1 / 2 : ℝ) * occConst a k *
              (∫ s in Ioc 0 (T : ℝ≥0), occEta a (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume) -
            ((∫ s in Ioc 0 (T : ℝ≥0), occDeriv a k (Y s ω + ξ s ω)
                ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
              (∫ s in Ioc 0 (T : ℝ≥0), occDeriv a k (Y s ω + ξ s ω)
                ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) -
            (∑' s : ℝ≥0, if s < (T : ℝ≥0) then
              occFun a k (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
                occFun a k (Y s ω + ξ s ω) else 0) -
            hW.localItoIntegral (fun s ω' ↦ occDeriv a k (Y s ω' + ξ s ω') * σ s ω')
              (T : ℝ≥0) ω := by
      have hk := heq_k k
      obtain ⟨-, hF1, hF2⟩ := contDiff_occFun a k
      rw [hF2, hF1] at hk
      have hsplit : (∫ s in Ioc 0 (T : ℝ≥0), (occDeriv a k (Y s ω + ξ s ω) * μ s ω +
            (1 / 2) * occSecond a k (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) =
          (∫ s in Ioc 0 (T : ℝ≥0), occDeriv a k (Y s ω + ξ s ω) * μ s ω ∂nnvolume) +
            ((1 / 2 : ℝ) * ∫ s in Ioc 0 (T : ℝ≥0), occPhi a k (Y s ω + ξ s ω) * (σ s ω) ^ 2
              ∂nnvolume -
              (1 / 2 : ℝ) * occConst a k *
                ∫ s in Ioc 0 (T : ℝ≥0), occEta a (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume) := by
        have hadd := integral_add (hGμ_int k)
          (((hφ_int k).const_mul (1 / 2)).sub (hη_int.const_mul ((1 / 2) * occConst a k)))
        have hsub_i := integral_sub ((hφ_int k).const_mul (1 / 2))
          (hη_int.const_mul ((1 / 2) * occConst a k))
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub_i
        rw [show (fun s ↦ occDeriv a k (Y s ω + ξ s ω) * μ s ω +
            (1 / 2) * occSecond a k (Y s ω + ξ s ω) * (σ s ω) ^ 2) =
            fun s ↦ occDeriv a k (Y s ω + ξ s ω) * μ s ω +
              ((1 / 2 : ℝ) * (occPhi a k (Y s ω + ξ s ω) * (σ s ω) ^ 2) -
                ((1 / 2 : ℝ) * occConst a k) * (occEta a (Y s ω + ξ s ω) * (σ s ω) ^ 2)) from by
          ext s; simp only [occSecond]; ring,
          hadd, hsub_i, integral_const_mul, integral_const_mul]
      rw [hsplit] at hk
      linarith
    have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hF_lim : Tendsto (fun k ↦ occFun a k (Y (T : ℝ≥0) ω + ξ (T : ℝ≥0) ω) -
        occFun a k (Y 0 ω)) atTop (𝓝 0) := by
      have hb : Tendsto (fun k : ℕ ↦ (16 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_lim.const_mul 16
      exact squeeze_zero_norm (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans
          ((add_le_add (abs_occFun_le a k _) (abs_occFun_le a k _)).trans_eq (by ring))) hb
    have hμ_lim : Tendsto (fun k ↦ ∫ s in Ioc 0 (T : ℝ≥0),
        occDeriv a k (Y s ω + ξ s ω) * μ s ω ∂nnvolume) atTop (𝓝 0) := by
      have hb : Tendsto (fun k : ℕ ↦
          (2 : ℝ) / ((k : ℝ) + 1) * ∫ s in Ioc 0 (T : ℝ≥0), |μ s ω| ∂nnvolume) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, zero_mul] using
          (hinv_lim.const_mul 2).mul_const (∫ s in Ioc 0 (T : ℝ≥0), |μ s ω| ∂nnvolume)
      exact squeeze_zero_norm (fun k ↦ by
        calc
          ‖∫ s in Ioc 0 (T : ℝ≥0), occDeriv a k (Y s ω + ξ s ω) * μ s ω ∂nnvolume‖
            ≤ ∫ s in Ioc 0 (T : ℝ≥0), ‖occDeriv a k (Y s ω + ξ s ω) * μ s ω‖ ∂nnvolume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioc 0 (T : ℝ≥0), (2 / ((k : ℝ) + 1)) * |μ s ω| ∂nnvolume :=
              setIntegral_mono_on (hGμ_int k).norm ((hμω (T : ℝ≥0)).norm.const_mul _)
                measurableSet_Ioc fun s _ ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (abs_occDeriv_le a k _) (abs_nonneg _)
          _ = 2 / ((k : ℝ) + 1) * ∫ s in Ioc 0 (T : ℝ≥0), |μ s ω| ∂nnvolume :=
              integral_const_mul _ _) hb
    have hη_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * occConst a k *
        ∫ s in Ioc 0 (T : ℝ≥0), occEta a (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume)
        atTop (𝓝 0) := by
      let Iη : ℝ := |∫ s in Ioc 0 (T : ℝ≥0), occEta a (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume|
      have hb : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * Iη) atTop (𝓝 0) := by
        simpa [zero_mul] using hinv_lim.mul_const Iη
      exact squeeze_zero_norm (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (occConst_nonneg a k)]
        calc
          (1 / 2 : ℝ) * occConst a k * Iη
            ≤ (1 / 2 : ℝ) * (2 / ((k : ℝ) + 1)) * Iη :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (occConst_le a k)
                (by norm_num)) (abs_nonneg _)
          _ = ((k : ℝ) + 1)⁻¹ * Iη := by ring) hb
    have hst_lim (L : StieltjesFunction ℝ≥0) :
        Tendsto (fun k ↦ ∫ s in Ioc 0 (T : ℝ≥0), occDeriv a k (Y s ω + ξ s ω) ∂L.measure)
          atTop (𝓝 0) := by
      have hb : Tendsto (fun k : ℕ ↦
          (2 : ℝ) / ((k : ℝ) + 1) * L.measure.real (Ioc 0 (T : ℝ≥0))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, zero_mul] using
          (hinv_lim.const_mul 2).mul_const (L.measure.real (Ioc 0 (T : ℝ≥0)))
      exact squeeze_zero_norm (fun k ↦ by
        have hLfin : L.measure (Ioc 0 (T : ℝ≥0)) < ⊤ :=
          (measure_mono Ioc_subset_Icc_self).trans_lt
            (by rw [StieltjesFunction.measure_Icc]; exact ENNReal.ofReal_lt_top)
        exact norm_setIntegral_le_of_norm_le_const (f := fun s ↦ occDeriv a k (Y s ω + ξ s ω))
          (s := Ioc 0 (T : ℝ≥0)) (C := 2 / ((k : ℝ) + 1)) hLfin
          fun s _ ↦ by rw [Real.norm_eq_abs]; exact abs_occDeriv_le a k _) hb
    have hjmp_lim : Tendsto (fun k ↦ ∑' s : ℝ≥0, if s < (T : ℝ≥0) then
        occFun a k (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
          occFun a k (Y s ω + ξ s ω) else 0) atTop (𝓝 0) := by
      have hterm_le (k : ℕ) (s : ℝ≥0) :
          ‖if s < (T : ℝ≥0) then occFun a k (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
            occFun a k (Y s ω + ξ s ω) else 0‖ ≤
          (2 / ((k : ℝ) + 1)) *
            (if s < (T : ℝ≥0) then |cagladJump (fun u ↦ ξ u ω) s| else 0) := by
        split_ifs with hst
        · have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun x _ ↦ (contDiff_occFun a k).1.differentiable (by norm_num) x)
            (fun x _ ↦ by
              rw [Real.norm_eq_abs, (contDiff_occFun a k).2.1]; exact abs_occDeriv_le a k x)
            (mem_univ (Y s ω + ξ s ω)) (mem_univ (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s))
          simpa only [Real.norm_eq_abs, show (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
            (Y s ω + ξ s ω) = cagladJump (fun u ↦ ξ u ω) s by rw [cagladJump_apply]; ring]
            using hmv
        · simp
      have hb : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1) *
          ∑' s : ℝ≥0, if s < (T : ℝ≥0) then |cagladJump (fun u ↦ ξ u ω) s| else 0)
          atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, zero_mul] using (hinv_lim.const_mul 2).mul_const
          (∑' s : ℝ≥0, if s < (T : ℝ≥0) then |cagladJump (fun u ↦ ξ u ω) s| else 0)
      refine squeeze_zero_norm (fun k ↦ ?_) hb
      have hsum_k : Summable (fun s : ℝ≥0 ↦ ‖if s < (T : ℝ≥0) then
          occFun a k (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
            occFun a k (Y s ω + ξ s ω) else 0‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le k)
          ((summable_ite_lt_abs_cagladJump (hξ_bv ω) (T : ℝ≥0)).mul_left _)
      refine (norm_tsum_le_tsum_norm hsum_k).trans ?_
      refine (hsum_k.tsum_le_tsum (hterm_le k)
        ((summable_ite_lt_abs_cagladJump (hξ_bv ω) (T : ℝ≥0)).mul_left _)).trans_eq ?_
      rw [tsum_mul_left]
    have hito0 : Tendsto (fun j ↦ hW.localItoIntegral
        (fun s ω' ↦ occDeriv a (φ j) (Y s ω' + ξ s ω') * σ s ω') (T : ℝ≥0) ω) atTop (𝓝 0) := by
      have hloc_z : hW.localItoIntegral (fun s ω' ↦ (0 : ℝ) * σ s ω') (T : ℝ≥0) ω = 0 := by
        rw [show (fun s ω' ↦ (0 : ℝ) * σ s ω') = (0 : ℝ≥0 → Ω → ℝ) from
          funext fun _ ↦ funext fun _ ↦ zero_mul _]
        simpa using hI0
      simpa only [hloc_z] using hito_seq hm_le
    have htot := (((((hF_lim.comp hφ_mono.tendsto_atTop).sub
      (hμ_lim.comp hφ_mono.tendsto_atTop)).add
      (hη_lim.comp hφ_mono.tendsto_atTop)).sub
      (((hst_lim (cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω))).comp
          hφ_mono.tendsto_atTop).sub
        ((hst_lim (cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω))).comp
          hφ_mono.tendsto_atTop))).sub
      (hjmp_lim.comp hφ_mono.tendsto_atTop)).sub hito0
    simp only [sub_zero, add_zero] at htot
    have hle0 : (1 / 2 : ℝ) * ∫ s in Ioc 0 (T : ℝ≥0),
        ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume ≤ 0 :=
      ge_of_tendsto htot (.of_forall fun j ↦ (hocc_le (φ j)).trans_eq (hrhs_eq (φ j)))
    have hge0 : 0 ≤ ∫ s in Ioc 0 (T : ℝ≥0),
        ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
    linarith
  filter_upwards [hτ_loc.tendsto_top, hY.ae_continuous_X,
    hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq,
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun T ↦ hm_step m T] with ω htop hcY hσω hm_all T
  obtain ⟨N, hTN⟩ := exists_nat_ge (T : ℝ)
  have hTN' : T ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp hTN
  obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (N : ℝ≥0)))).exists
  have hN0 := hm_all m N hm.le
  have hXm := measurable_add_caglad_path hcY (hξ_bv ω)
  have hind_int (t : ℝ≥0) : IntegrableOn (fun s ↦
      ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2)
      (Ioc 0 t) nnvolume :=
    integrableOn_bdd_mul_Ioc (M := 1)
      ((measurable_const.indicator (measurableSet_singleton a)).comp hXm).aestronglyMeasurable
      (fun s _ ↦ by by_cases hmem : Y s ω + ξ s ω = a <;> simp [hmem])
      (hσω t)
  have hle_N : ∫ s in Ioc 0 T, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) *
      (σ s ω) ^ 2 ∂nnvolume ≤
      ∫ s in Ioc 0 (N : ℝ≥0), ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) *
        (σ s ω) ^ 2 ∂nnvolume :=
    setIntegral_mono_set (hind_int (N : ℝ≥0))
      (.of_forall fun s ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _))
      (Ioc_subset_Ioc_right hTN').eventuallySubset
  have hge0 : 0 ≤ ∫ s in Ioc 0 T,
      ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
  linarith

/-- **Zero quadratic occupation on finite sets**: for a continuous Brownian Itô process $Y$, an
adapted càglàd BV process $\xi$ with $\xi_0 = 0$, and any finite set $S \subset \mathbb{R}$,
$\int_0^T \mathbf{1}_{S}(Y_s + \xi_s)\,\sigma_s^2\,ds = 0$ simultaneously for all $T \ge 0$,
$P$-almost surely. -/
theorem IsItoProcess.add_caglad_integral_indicator_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    (S : Finset ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ∫ s in Ioc 0 T, (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) *
        (σ s ω) ^ 2 ∂nnvolume = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    filter_upwards [add_caglad_integral_indicator_singleton_eq_zero hY hξ_adapt hξ_bv a, ih,
      hY.ae_continuous_X, hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq]
      with ω ha0 hS0 hcY hσω T
    have hXm := measurable_add_caglad_path hcY (hξ_bv ω)
    have hInt_a : IntegrableOn (fun s ↦
        ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2)
        (Ioc 0 T) nnvolume :=
      integrableOn_bdd_mul_Ioc (M := 1)
        ((measurable_const.indicator (measurableSet_singleton a)).comp hXm).aestronglyMeasurable
        (fun s _ ↦ by by_cases hmem : Y s ω + ξ s ω = a <;> simp [hmem]) (hσω T)
    have hInt_S : IntegrableOn (fun s ↦
        (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2)
        (Ioc 0 T) nnvolume :=
      integrableOn_bdd_mul_Ioc (M := 1)
        ((measurable_const.indicator S.measurableSet).comp hXm).aestronglyMeasurable
        (fun s _ ↦ by by_cases hmem : Y s ω + ξ s ω ∈ (S : Set ℝ) <;> simp [hmem]) (hσω T)
    have hpt : (fun s ↦ ((insert a S : Finset ℝ) : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
          (Y s ω + ξ s ω) * (σ s ω) ^ 2) =
        fun s ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 +
          (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 := by
      ext s
      have heq : ((insert a S : Finset ℝ) : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) =
          ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) +
            (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) := by
        by_cases hsa : Y s ω + ξ s ω = a
        · rw [hsa]; simp [ha]
        · by_cases hsS : Y s ω + ξ s ω ∈ (S : Set ℝ) <;> simp [hsa, hsS]
      rw [heq, add_mul]
    have hadd := integral_add hInt_a hInt_S
    rw [hpt, hadd, ha0 T, hS0 T, add_zero]

/-- Indicator-of-$\sigma^2$ formulation of `IsItoProcess.add_caglad_integral_indicator_eq_zero`:
$\int_0^T \mathbf{1}_S(Y_s + \xi_s)\,\sigma_s^2\,ds = 0$ simultaneously for all $T \ge 0$,
$P$-almost surely. -/
theorem IsItoProcess.add_caglad_integral_indicator_sq_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    (S : Finset ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ∫ s in Ioc 0 T, (S : Set ℝ).indicator (fun _ ↦ (σ s ω) ^ 2) (Y s ω + ξ s ω)
        ∂nnvolume = 0 := by
  filter_upwards [hY.add_caglad_integral_indicator_eq_zero hξ_adapt hξ_bv S] with ω hω T
  have hpt : (fun s ↦ (S : Set ℝ).indicator (fun _ ↦ (σ s ω) ^ 2) (Y s ω + ξ s ω)) =
      fun s ↦ (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 := by
    ext s; by_cases hmem : Y s ω + ξ s ω ∈ (S : Set ℝ) <;> simp [hmem]
  rw [hpt, hω T]

end ZeroOccupation

/-! ### 2. Piecewise-$C^2$ Itô–Tanaka formula and jump-integral form -/

section PiecewiseItoTanaka

private lemma lipschitzWith_of_deriv_le_compl_finset {f : ℝ → ℝ} (hf_cont : Continuous f)
    (S : Finset ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf_diff : ∀ x ∉ (S : Set ℝ), DifferentiableAt ℝ f x ∧ |deriv f x| ≤ M) :
    LipschitzWith M.toNNReal f := by
  have hle : ∀ k : ℕ, ∀ a b : ℝ, a ≤ b →
      (S.filter (fun z ↦ a < z ∧ z < b)).card ≤ k → |f b - f a| ≤ M * (b - a) := by
    intro k
    induction k with
    | zero =>
      intro a b hab hcard
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hno : ∀ x ∈ Ioo a b, x ∉ (S : Set ℝ) := by
          intro x hx hxS
          have hpos : 0 < (S.filter (fun z ↦ a < z ∧ z < b)).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hx⟩⟩
          omega
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f)
          hlt hf_cont.continuousOn fun x hx ↦ (hf_diff x (hno x hx)).1.hasDerivAt
        have hbd := (hf_diff c (hno c hc)).2
        rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hlt)] at hbd
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hbd
    | succ k ih =>
      intro a b hab hcard
      by_cases h0 : (S.filter (fun z ↦ a < z ∧ z < b)).card ≤ k
      · exact ih a b hab h0
      · have hpos : 0 < (S.filter (fun z ↦ a < z ∧ z < b)).card := by omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hz
        have hltL : S.filter (fun w ↦ a < w ∧ w < z) ⊂ S.filter (fun w ↦ a < w ∧ w < b) := by
          rw [Finset.ssubset_iff_of_subset (fun w hw ↦ by
            rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1, hw.2.2.trans hz.2.2⟩)]
          refine ⟨z, Finset.mem_filter.mpr ⟨hz.1, hz.2⟩, fun hm ↦ ?_⟩
          rw [Finset.mem_filter] at hm; exact lt_irrefl z hm.2.2
        have hltR : S.filter (fun w ↦ z < w ∧ w < b) ⊂ S.filter (fun w ↦ a < w ∧ w < b) := by
          rw [Finset.ssubset_iff_of_subset (fun w hw ↦ by
            rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hz.2.1.trans hw.2.1, hw.2.2⟩)]
          refine ⟨z, Finset.mem_filter.mpr ⟨hz.1, hz.2⟩, fun hm ↦ ?_⟩
          rw [Finset.mem_filter] at hm; exact lt_irrefl z hm.2.1
        have hL := ih a z hz.2.1.le
          (Nat.le_of_lt_succ ((Finset.card_lt_card hltL).trans_le hcard))
        have hR := ih z b hz.2.2.le
          (Nat.le_of_lt_succ ((Finset.card_lt_card hltR).trans_le hcard))
        calc
          |f b - f a| = |(f b - f z) + (f z - f a)| := by ring_nf
          _ ≤ |f b - f z| + |f z - f a| := abs_add_le _ _
          _ ≤ M * (b - z) + M * (z - a) := add_le_add hR hL
          _ = M * (b - a) := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal M hM, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle _ x y hxy le_rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle _ y x hyx le_rfl

private lemma continuousOn_deriv_deriv_of_piecewise {w : ℝ → ℝ} (S : Finset ℝ)
    (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ) :
    ContinuousOn (deriv (deriv w)) (S : Set ℝ)ᶜ ∧
      ∀ x ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv w) x := by
  have hS_open : IsOpen (S : Set ℝ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  have h1 : ContDiffOn ℝ 1 (deriv w) (S : Set ℝ)ᶜ :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) hS_open).mp hw₂).2.2
  have h2 := (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) hS_open).mp h1
  exact ⟨h2.2.2.continuousOn, fun x hx ↦ h2.1.differentiableAt (hS_open.mem_nhds hx)⟩

private lemma measurable_compl_indicator_deriv_deriv {w : ℝ → ℝ} (S : Finset ℝ)
    (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ) :
    Measurable ((S : Set ℝ)ᶜ.indicator (deriv (deriv w))) := by
  have hcont := (continuousOn_deriv_deriv_of_piecewise S hw₂).1
  have hcount : ((S : Set ℝ)ᶜᶜ).Countable := by simpa using S.countable_toSet
  exact (hcont.measurable_of_countable_compl hcount).indicator
    S.finite_toSet.isClosed.isOpen_compl.measurableSet

private lemma comp_piecewiseContDiff_add_caglad_of_bdd_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw_cs : HasCompactSupport w) {M : ℝ} (hM : 0 ≤ M)
    (hw_b01 : ∀ x, |w x| ≤ M ∧ |deriv w x| ≤ M)
    (hw_b2 : ∀ x, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ M) (t : ℝ≥0) :
    (fun ω ↦ w (Y t ω + ξ t ω)) =ᵐ[P] fun ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
  have hW := hY.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hXp := isStronglyPredictable_add_caglad hY.isStronglyPredictable_X hξ_adapt hξ_bv
  have hS_open : IsOpen (S : Set ℝ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hcont2, hdiff2⟩ := continuousOn_deriv_deriv_of_piecewise S hw₂
  have hLip : LipschitzWith M.toNNReal (deriv w) :=
    lipschitzWith_of_deriv_le_compl_finset (hw₁.continuous_deriv le_rfl) S hM
      fun x hx ↦ ⟨hdiff2 x hx, hw_b2 x hx⟩
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦ ContDiffBump.shrinking (one_pos : (0 : ℝ) < 1) k
  let wk : ℕ → ℝ → ℝ := fun k ↦
    (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
  have hwk_cd (k : ℕ) : ContDiff ℝ 2 (wk k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ k).contDiff_normed (n := 2)) hw₁.continuous.locallyIntegrable
  have hwk_deriv (k : ℕ) :
      deriv (wk k) = (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv w := by
    ext x
    exact (hw_cs.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ k).continuous_normed (μ := volume)).locallyIntegrable hw₁ x).deriv
  have hwk_lim (x : ℝ) : Tendsto (fun k ↦ wk k x) atTop (𝓝 (w x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hw₁.continuous x
  have hwk'_lim (x : ℝ) : Tendsto (fun k ↦ deriv (wk k) x) atTop (𝓝 (deriv w x)) := by
    simp_rw [hwk_deriv]
    exact ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) (hw₁.continuous_deriv le_rfl) x
  have hwk'_bd (k : ℕ) (x : ℝ) : |deriv (wk k) x| ≤ M := by
    rw [hwk_deriv, ← Real.norm_eq_abs]
    exact (ρ k).norm_normed_convolution_le (μ := volume)
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (hw_b01 y).2) x
  have hwk''_bd (k : ℕ) (x : ℝ) : |deriv (deriv (wk k)) x| ≤ M := by
    rw [hwk_deriv, ← show (fderiv ℝ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        deriv w) x : ℝ → ℝ) 1 =
        deriv ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv w) x by
      rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
    simpa only [Real.norm_eq_abs, norm_one, mul_one, Real.coe_toNNReal M hM] using
      hLip.norm_fderiv_normed_convolution_apply_le (ρ k) x 1
  have hwk''_lim : ∀ x ∉ (S : Set ℝ),
      Tendsto (fun k ↦ deriv (deriv (wk k)) x) atTop (𝓝 (deriv (deriv w) x)) := by
    intro x hxS
    have hline_eq (y : ℝ) (hy : y ∉ (S : Set ℝ)) :
        lineDeriv ℝ (deriv w) y 1 = deriv (deriv w) y := by
      rw [(hdiff2 y hy).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
    have hline_ae : (fun y : ℝ ↦ lineDeriv ℝ (deriv w) y 1) =ᵐ[volume]
        (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) := by
      have hnull : volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
      rw [indicator_of_mem hy, hline_eq y hy]
    have hline_meas : AEStronglyMeasurable (fun y : ℝ ↦ lineDeriv ℝ (deriv w) y 1) volume :=
      (measurable_compl_indicator_deriv_deriv S hw₂).aestronglyMeasurable.congr hline_ae.symm
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hS_open x hxS
    obtain ⟨r₂, hr₂, hr₂_bd⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont2 x hxS) (ε / 2) (half_pos hε)
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ContDiffBump.tendsto_rOut_shrinking
      (c := (0 : ℝ)) one_pos) r hr
    refine ⟨N, fun k hk ↦ ?_⟩
    have hrOut : (ρ k).rOut < r := by
      dsimp only [ρ]
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (ContDiffBump.rOut_pos _)] using hN k hk
    have hconv_eq : deriv (deriv (wk k)) x =
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y ↦ lineDeriv ℝ (deriv w) y 1) x := by
      rw [hwk_deriv, ← show (fderiv ℝ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] deriv w) x : ℝ → ℝ) 1 =
          deriv ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv w) x by
        rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
      exact hLip.fderiv_normed_convolution_apply (ρ k) x 1
    rw [hconv_eq, ← hline_eq x hxS]
    refine (ContDiffBump.dist_normed_convolution_le (φ := ρ k) (μ := volume) hline_meas
      fun y hy ↦ ?_).trans_lt (half_lt_self hε)
    have hy_r : y ∈ Metric.ball x r := Metric.ball_subset_ball hrOut.le hy
    have hyS : y ∈ (S : Set ℝ)ᶜ := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy_r)
    rw [hline_eq y hyS, hline_eq x hxS]
    exact (hr₂_bd hyS (Metric.ball_subset_ball (min_le_right _ _) hy_r)).le
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ :=
    hY.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
  have hm_step (m : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ m ω →
      w (Y t ω + ξ t ω) = w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hW.localItoIntegral (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
    obtain ⟨φ, hφ_mono, hφ_ito⟩ := exists_subseq_tendsto_localItoIntegral hW hY.ae_continuous_W
      hY.locallyBrownianIntegrable_diff (τ m) (hτ_bi m)
      (gk := fun k s ω ↦ deriv (wk k) (Y s ω + ξ s ω)) (g := fun s ω ↦ deriv w (Y s ω + ξ s ω))
      (fun k ↦ ((hwk_cd k).continuous_deriv (by norm_num)).comp_stronglyMeasurable hXp)
      ((hw₁.continuous_deriv le_rfl).comp_stronglyMeasurable hXp)
      hM (fun k s ω ↦ hwk'_bd k _) (fun s ω ↦ (hw_b01 _).2)
      (fun s ω ↦ hwk'_lim _) t
    filter_upwards [hY.ae_continuous_X, hY.ae_integrableOn_drift,
      hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq,
      hY.add_caglad_integral_indicator_eq_zero hξ_adapt hξ_bv S, hφ_ito,
      ae_all_iff.mpr fun k ↦
        (hY.comp_contDiff_add_caglad_indist hξ_adapt hξ_bv (hwk_cd k)).ae_eq_eval t]
      with ω hcY hμω hσω hocc0 hito_seq heq_k hm_le
    have hXm := measurable_add_caglad_path hcY (hξ_bv ω)
    have hL_seq : Tendsto (fun j ↦ wk (φ j) (Y t ω + ξ t ω)) atTop (𝓝 (w (Y t ω + ξ t ω))) :=
      (hwk_lim _).comp hφ_mono.tendsto_atTop
    have h0_seq : Tendsto (fun j ↦ wk (φ j) (Y 0 ω)) atTop (𝓝 (w (Y 0 ω))) :=
      (hwk_lim _).comp hφ_mono.tendsto_atTop
    have hocc_ae : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)),
        (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2 = 0 := by
      have hind_int : IntegrableOn (fun s ↦
          (S : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y s ω + ξ s ω) * (σ s ω) ^ 2)
          (Ioc 0 t) nnvolume :=
        integrableOn_bdd_mul_Ioc (M := 1)
          ((measurable_const.indicator S.measurableSet).comp hXm).aestronglyMeasurable
          (fun s _ ↦ by by_cases hmem : Y s ω + ξ s ω ∈ (S : Set ℝ) <;> simp [hmem])
          (hσω t)
      exact (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun s ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _))
        hind_int).mp (hocc0 t)
    have hdr_seq : Tendsto (fun j ↦ ∫ s in Ioc 0 t,
        (deriv (wk (φ j)) (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * deriv (deriv (wk (φ j))) (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) atTop
        (𝓝 (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ M * |μ s ω| + (1 / 2) * M * (σ s ω) ^ 2)
        (fun j ↦ by
          have hm1 : AEStronglyMeasurable (fun s ↦ deriv (wk (φ j)) (Y s ω + ξ s ω) * μ s ω)
              (nnvolume.restrict (Ioc 0 t)) :=
            (((hwk_cd (φ j)).continuous_deriv (by norm_num)).measurable.comp
              hXm).aestronglyMeasurable.mul (hμω t).aestronglyMeasurable
          have hm2 : AEStronglyMeasurable
              (fun s ↦ (1 / 2) * deriv (deriv (wk (φ j))) (Y s ω + ξ s ω) * (σ s ω) ^ 2)
              (nnvolume.restrict (Ioc 0 t)) :=
            (((((hwk_cd (φ j)).deriv' (n := 1)).continuous_deriv_one.const_mul
              (1 / 2)).measurable.comp hXm).aestronglyMeasurable).mul
              (hσω t).aestronglyMeasurable
          exact hm1.add hm2)
        (((hμω t).norm.const_mul M).add ((hσω t).const_mul ((1 / 2) * M)))
        (fun j ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
          rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hwk'_bd _ _) (abs_nonneg _)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg (σ s ω))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hwk''_bd _ _) (by norm_num)) (sq_nonneg _))
        ?_
      · filter_upwards [hocc_ae] with s hs_occ
        have h1 : Tendsto (fun j ↦ deriv (wk (φ j)) (Y s ω + ξ s ω) * μ s ω) atTop
            (𝓝 (deriv w (Y s ω + ξ s ω) * μ s ω)) :=
          ((hwk'_lim _).comp hφ_mono.tendsto_atTop).mul_const _
        have h2 : Tendsto (fun j ↦ (1 / 2) * deriv (deriv (wk (φ j))) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) atTop
            (𝓝 ((1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
              (σ s ω) ^ 2)) := by
          by_cases hmem : Y s ω + ξ s ω ∈ (S : Set ℝ)
          · rw [indicator_of_mem hmem, one_mul] at hs_occ
            rw [indicator_of_notMem (notMem_compl_iff.mpr hmem), hs_occ]
            simp only [mul_zero, tendsto_const_nhds]
          · rw [indicator_of_mem hmem]
            exact (((hwk''_lim _ hmem).comp hφ_mono.tendsto_atTop).const_mul (1 / 2)).mul_const _
        exact h1.add h2
    have hst_seq (L : StieltjesFunction ℝ≥0) :
        Tendsto (fun j ↦ ∫ s in Ioc 0 t, deriv (wk (φ j)) (Y s ω + ξ s ω) ∂L.measure) atTop
          (𝓝 (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω) ∂L.measure)) := by
      have hLfin : L.measure (Ioc 0 t) < ⊤ := (measure_mono Ioc_subset_Icc_self).trans_lt
        (by rw [StieltjesFunction.measure_Icc]; exact ENNReal.ofReal_lt_top)
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun j ↦ (((hwk_cd (φ j)).continuous_deriv (by norm_num)).measurable.comp
          hXm).aestronglyMeasurable)
        (integrableOn_const (hs := hLfin.ne))
        (fun j ↦ .of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hwk'_bd (φ j) _)
        (.of_forall fun s ↦ (hwk'_lim _).comp hφ_mono.tendsto_atTop)
    have hjmp_seq : Tendsto (fun j ↦ ∑' s : ℝ≥0, if s < t then
        wk (φ j) (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
          wk (φ j) (Y s ω + ξ s ω) else 0) atTop
        (𝓝 (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_ite_lt_abs_cagladJump (hξ_bv ω) t).mul_left M) (fun s ↦ ?_)
        (.of_forall fun j s ↦ ?_)
      · by_cases hst : s < t
        · simp only [hst, ↓reduceIte]
          exact ((hwk_lim _).comp hφ_mono.tendsto_atTop).sub
            ((hwk_lim _).comp hφ_mono.tendsto_atTop)
        · simp [hst]
      · by_cases hst : s < t
        · simp only [hst, ↓reduceIte]
          have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun x _ ↦ (hwk_cd (φ j)).differentiable (by norm_num) x)
            (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hwk'_bd (φ j) x)
            (mem_univ (Y s ω + ξ s ω)) (mem_univ (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s))
          simpa only [Real.norm_eq_abs, show (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) -
            (Y s ω + ξ s ω) = cagladJump (fun u ↦ ξ u ω) s by rw [cagladJump_apply]; ring]
            using hmv
        · simp [hst]
    have htot := (((h0_seq.add hdr_seq).add
      ((hst_seq (cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω))).sub
        (hst_seq (cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω))))).add
      hjmp_seq).add (hito_seq hm_le)
    exact tendsto_nhds_unique (hL_seq.congr fun j ↦ heq_k (φ j)) htot
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hm_step] with ω htop hm_all
  obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  exact hm_all m hm.le

/-- **Piecewise-$C^2$ Itô–Tanaka formula for $X = Y + \xi$**: for a continuous Brownian Itô
process $Y$, an adapted càglàd locally-bounded-variation process $\xi$ with $\xi_0 = 0$, a
finite set $S \subset \mathbb{R}$, and $w \in C^1(\mathbb{R}) \cap C^2(\mathbb{R} \setminus S)$
whose second derivative is locally bounded on $\mathbb{R} \setminus S$, $w(X_t)$ equals $w(Y_0)$
plus the drift and $\mathbf{1}_{S^c} w''(X_s) \sigma_s^2$ Lebesgue integral, the continuous
Stieltjes integral wrt $d\xi^{\mathrm{c}}$, the jump sum over $s < t$, and the local Itô integral
of $w'(X_s)\sigma_s$, up to indistinguishability. -/
theorem IsItoProcess.comp_piecewiseContDiff_add_caglad_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C) :
    (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
  refine caglad_ito_lift_from_cutoff hY hξ_adapt hξ_bv hw₁
    (measurable_compl_indicator_deriv_deriv S hw₂) (fun R ↦ by
      obtain ⟨C, hC⟩ := hw₂_bdd R
      refine ⟨max C 0, fun x hx ↦ ?_⟩
      by_cases hxS : x ∈ (S : Set ℝ)
      · simp [hxS]
      · rw [indicator_of_mem hxS]; exact (hC x hx hxS).trans (le_max_left _ _)) fun R ↦ ?_
  obtain ⟨wR, hwR₁, hwR₂, hwR_cs, ⟨M, hM, hwR_b01, hwR_b2⟩, hwR_eq⟩ :=
    exists_cutoff_contDiff_eqOn hw₁ S hw₂ hw₂_bdd R
  refine ⟨wR, (S : Set ℝ)ᶜ.indicator (deriv (deriv wR)), hwR₁, fun x hx ↦ ?_,
    fun t ↦ comp_piecewiseContDiff_add_caglad_of_bdd_ae hY hξ_adapt hξ_bv hwR₁ S hwR₂ hwR_cs
      hM hwR_b01 hwR_b2 t⟩
  have h := hwR_eq x hx
  refine ⟨h.1, h.2.1, ?_⟩
  by_cases hxS : x ∈ (S : Set ℝ)
  · simp [hxS]
  · simp [hxS, h.2.2]

/-- **Right-limit piecewise-$C^2$ Itô–Tanaka formula for $X = Y + \xi$**: evaluating at $X_{T+}$
includes the jump at $T$ ($s \le T$). -/
theorem IsItoProcess.comp_piecewiseContDiff_add_caglad_rightLim_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C) :
    (fun T ω ↦ w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) ≡ᵐ[P] fun T ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 T, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s ≤ T then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) T ω := by
  refine caglad_ito_rightLim_of_indist hY hξ_bv hw₁ (ae_integrableOn_add_caglad_drift
    hY.isStronglyPredictable_X hY.ae_continuous_X hY.ae_integrableOn_drift
    hY.locallyBrownianIntegrable_diff hξ_adapt hξ_bv (hw₁.continuous_deriv le_rfl)
    (measurable_compl_indicator_deriv_deriv S hw₂) fun R ↦ by
      obtain ⟨C, hC⟩ := hw₂_bdd R
      refine ⟨max C 0, fun x hx ↦ ?_⟩
      by_cases hxS : x ∈ (S : Set ℝ)
      · simp [hxS]
      · rw [indicator_of_mem hxS]; exact (hC x hx hxS).trans (le_max_left _ _))
    (locallyBrownianIntegrable_comp_add_caglad_mul (hw₁.continuous_deriv le_rfl)
      hY.isStronglyPredictable_X hY.ae_continuous_X hξ_adapt hξ_bv
      hY.locallyBrownianIntegrable_diff)
    (hY.comp_piecewiseContDiff_add_caglad_indist hξ_adapt hξ_bv hw₁ S hw₂ hw₂_bdd)

private lemma jumpSum_lt_eq_jumpIntegral_sub {f X : ℝ≥0 → ℝ} {w : ℝ → ℝ}
    (hf : IsCagladBVZero f) (hw₁ : ContDiff ℝ 1 w) (t : ℝ≥0)
    (hX : Bornology.IsBounded (X '' Icc 0 t)) :
    (∑' s : ℝ≥0, if s < t then w (X s + cagladJump f s) - w (X s) else 0) =
      (∑' s : ℝ≥0, if s < t then
          ∫ r in (0 : ℝ)..cagladJumpPos f s, deriv w (X s + r) else 0) -
        (∑' s : ℝ≥0, if s < t then
          ∫ r in (0 : ℝ)..cagladJumpNeg f s, deriv w (X s - r) else 0) := by
  have hsPos : Summable (fun s : ℝ≥0 ↦
      if s < t then ∫ r in (0 : ℝ)..cagladJumpPos f s, deriv w (X s + r) else 0) := by
    have h1 := summable_ite_le_integral_cagladJumpPos_add hf (hw₁.continuous_deriv le_rfl) hX
    have h2 : Summable (fun s : ℝ≥0 ↦
        if s = t then ∫ r in (0 : ℝ)..cagladJumpPos f t, deriv w (X t + r) else 0) :=
      summable_of_ne_finset_zero (s := {t}) fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hs
    refine (h1.sub h2).congr fun s ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  have hsNeg : Summable (fun s : ℝ≥0 ↦
      if s < t then ∫ r in (0 : ℝ)..cagladJumpNeg f s, deriv w (X s - r) else 0) := by
    have h1 := summable_ite_le_integral_cagladJumpNeg_sub hf (hw₁.continuous_deriv le_rfl) hX
    have h2 : Summable (fun s : ℝ≥0 ↦
        if s = t then ∫ r in (0 : ℝ)..cagladJumpNeg f t, deriv w (X t - r) else 0) :=
      summable_of_ne_finset_zero (s := {t}) fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hs
    refine (h1.sub h2).congr fun s ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  rw [← hsPos.tsum_sub hsNeg]
  congr 1 with s
  by_cases hst : s < t
  · simp only [hst, ↓reduceIte]
    exact sub_eq_integral_cagladJumpPos_sub_integral_cagladJumpNeg hw₁ f (X s) s
  · simp [hst]

private lemma jumpSum_le_eq_jumpIntegral_sub {f X : ℝ≥0 → ℝ} {w : ℝ → ℝ}
    (hf : IsCagladBVZero f) (hw₁ : ContDiff ℝ 1 w) (T : ℝ≥0)
    (hX : Bornology.IsBounded (X '' Icc 0 T)) :
    (∑' s : ℝ≥0, if s ≤ T then w (X s + cagladJump f s) - w (X s) else 0) =
      (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpPos f s, deriv w (X s + r) else 0) -
        (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpNeg f s, deriv w (X s - r) else 0) := by
  have hsPos := summable_ite_le_integral_cagladJumpPos_add hf (hw₁.continuous_deriv le_rfl) hX
  have hsNeg := summable_ite_le_integral_cagladJumpNeg_sub hf (hw₁.continuous_deriv le_rfl) hX
  rw [← hsPos.tsum_sub hsNeg]
  congr 1 with s
  by_cases hst : s ≤ T
  · simp only [hst, ↓reduceIte]
    exact sub_eq_integral_cagladJumpPos_sub_integral_cagladJumpNeg hw₁ f (X s) s
  · simp [hst]

/-- **Jump-integral piecewise-$C^2$ Itô–Tanaka formula for $X = Y + \xi$**: decomposes the jump
sum over $s < t$ into positive and negative jump integrals of $w'$ along $\Delta^{+, \pm}\xi$.
-/
theorem IsItoProcess.comp_piecewiseContDiff_add_caglad_jumpIntegral_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C) :
    (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        ((∑' s : ℝ≥0, if s < t then
            ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
              deriv w (Y s ω + ξ s ω + r) else 0) -
          (∑' s : ℝ≥0, if s < t then
            ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
              deriv w (Y s ω + ξ s ω - r) else 0)) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
  filter_upwards [hY.comp_piecewiseContDiff_add_caglad_indist hξ_adapt hξ_bv hw₁ S hw₂ hw₂_bdd,
    ae_bdd_abs_add_caglad hY.ae_continuous_X hξ_bv] with ω hω hB t
  obtain ⟨B, -, hBbd⟩ := hB t
  have hbd : Bornology.IsBounded ((fun s ↦ Y s ω + ξ s ω) '' Icc 0 t) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B, by
      rintro _ ⟨s, hs, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using (hBbd s hs).1⟩
  have hjmp := jumpSum_lt_eq_jumpIntegral_sub (hξ_bv ω) hw₁ t hbd
  have heq : (∑' s : ℝ≥0, if s < t then
      w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) =
      ∑' s : ℝ≥0, if s < t then
        w ((Y s ω + ξ s ω) + cagladJump (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0 := by
    congr 1 with s; by_cases hst : s < t
    · simp only [hst, ↓reduceIte, cagladJump_apply]; ring_nf
    · simp [hst]
  have ht := hω t
  rwa [heq, hjmp] at ht

/-- **Right-limit jump-integral piecewise-$C^2$ Itô–Tanaka formula for $X = Y + \xi$**:
evaluates at $X_{T+}$ with jump integrals summed over $s \le T$. -/
theorem IsItoProcess.comp_piecewiseContDiff_add_caglad_rightLim_jumpIntegral_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C) :
    (fun T ω ↦ w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) ≡ᵐ[P] fun T ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 T, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        ((∑' s : ℝ≥0, if s ≤ T then
            ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
              deriv w (Y s ω + ξ s ω + r) else 0) -
          (∑' s : ℝ≥0, if s ≤ T then
            ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
              deriv w (Y s ω + ξ s ω - r) else 0)) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) T ω := by
  filter_upwards
    [hY.comp_piecewiseContDiff_add_caglad_rightLim_indist hξ_adapt hξ_bv hw₁ S hw₂ hw₂_bdd,
      ae_bdd_abs_add_caglad hY.ae_continuous_X hξ_bv] with ω hω hB T
  obtain ⟨B, -, hBbd⟩ := hB T
  have hbd : Bornology.IsBounded ((fun s ↦ Y s ω + ξ s ω) '' Icc 0 T) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B, by
      rintro _ ⟨s, hs, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using (hBbd s hs).1⟩
  have hjmp := jumpSum_le_eq_jumpIntegral_sub (hξ_bv ω) hw₁ T hbd
  have heq : (∑' s : ℝ≥0, if s ≤ T then
      w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) =
      ∑' s : ℝ≥0, if s ≤ T then
        w ((Y s ω + ξ s ω) + cagladJump (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0 := by
    congr 1 with s; by_cases hst : s ≤ T
    · simp only [hst, ↓reduceIte, cagladJump_apply]; ring_nf
    · simp [hst]
  have hT := hω T
  rwa [heq, hjmp] at hT

end PiecewiseItoTanaka

/-! ### 3. Domain-authentic witnesses on Wiener space -/

section Witnesses

private def xAbsFun (x : ℝ) : ℝ := x * |x|

private lemma hasDerivAt_xAbsFun (x : ℝ) : HasDerivAt xAbsFun (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : xAbsFun =ᶠ[𝓝 x] fun y ↦ -(y ^ 2) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds hx) fun y (hy : y < 0) ↦ by
        change xAbsFun y = -(y ^ 2)
        dsimp only [xAbsFun]; rw [abs_of_neg hy]; ring
    have hd := ((hasDerivAt_id x).pow 2).neg.congr_of_eventuallyEq hev
    simpa [abs_of_neg hx, mul_comm, mul_neg] using hd
  · rw [hasDerivAt_iff_tendsto_slope]
    have hslope : slope xAbsFun 0 =ᶠ[𝓝[≠] 0] abs := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
      rw [slope_def_field, xAbsFun, xAbsFun, abs_zero, mul_zero, sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hy]
    have hlim : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 (2 * |0|)) := by
      simpa only [abs_zero, mul_zero] using
        (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 |0|))
    exact hlim.congr' hslope.symm
  · have hev : xAbsFun =ᶠ[𝓝 x] fun y ↦ y ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) fun y (hy : 0 < y) ↦ by
        change xAbsFun y = y ^ 2
        dsimp only [xAbsFun]; rw [abs_of_pos hy, sq]
    have hd := ((hasDerivAt_id x).pow 2).congr_of_eventuallyEq hev
    simpa [abs_of_pos hx] using hd

private lemma contDiff_one_xAbsFun : ContDiff ℝ 1 xAbsFun := by
  rw [contDiff_one_iff_deriv]
  have hd : deriv xAbsFun = fun x ↦ 2 * |x| := funext fun x ↦ (hasDerivAt_xAbsFun x).deriv
  exact ⟨fun x ↦ (hasDerivAt_xAbsFun x).differentiableAt,
    hd ▸ continuous_const.mul continuous_abs⟩

private lemma contDiffOn_two_xAbsFun :
    ContDiffOn ℝ 2 xAbsFun (({0} : Finset ℝ) : Set ℝ)ᶜ := by
  have heq : (({0} : Finset ℝ) : Set ℝ)ᶜ = Ioi 0 ∪ Iio 0 := by
    ext x
    rw [mem_compl_iff, Finset.mem_coe, Finset.mem_singleton, mem_union, mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hpos : ContDiffOn ℝ 2 xAbsFun (Ioi 0) :=
    (contDiff_id.pow 2).contDiffOn.congr fun y (hy : 0 < y) ↦ by
      dsimp only [xAbsFun]; rw [abs_of_pos hy, sq]; rfl
  have hneg : ContDiffOn ℝ 2 xAbsFun (Iio 0) :=
    (contDiff_id.pow 2).neg.contDiffOn.congr fun y (hy : y < 0) ↦ by
      dsimp only [xAbsFun, Pi.neg_apply, id_eq]; rw [abs_of_neg hy]; ring
  rw [heq]
  exact fun x hx ↦ hx.elim
    (fun h ↦ (hpos.contDiffAt (isOpen_Ioi.mem_nhds h)).contDiffWithinAt)
    (fun h ↦ (hneg.contDiffAt (isOpen_Iio.mem_nhds h)).contDiffWithinAt)

private lemma deriv_deriv_xAbsFun_le (x : ℝ)
    (hx : x ∉ (({0} : Finset ℝ) : Set ℝ)) : |deriv (deriv xAbsFun) x| ≤ 2 := by
  have hd : deriv xAbsFun = fun y ↦ 2 * |y| := funext fun y ↦ (hasDerivAt_xAbsFun y).deriv
  rw [hd]
  rcases lt_or_gt_of_ne (by simpa using hx : x ≠ 0) with h | h
  · have hev : (fun y : ℝ ↦ 2 * |y|) =ᶠ[𝓝 x] fun y ↦ -2 * y :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds h) fun y (hy : y < 0) ↦ by
        change 2 * |y| = -2 * y; rw [abs_of_neg hy]; ring
    rw [hev.deriv_eq]; norm_num
  · have hev : (fun y : ℝ ↦ 2 * |y|) =ᶠ[𝓝 x] fun y ↦ 2 * y :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds h) fun y (hy : 0 < y) ↦ by
        change 2 * |y| = 2 * y; rw [abs_of_pos hy]
    rw [hev.deriv_eq]; norm_num

private lemma not_contDiffAt_two_xAbsFun_zero : ¬ ContDiffAt ℝ 2 xAbsFun 0 := by
  intro hcd
  have h1 : ContDiffAt ℝ (1 : ℕ∞) (deriv xAbsFun) 0 := hcd.derivWithin (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv xAbsFun) 0 := h1.differentiableAt one_ne_zero
  have hd : (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv xAbsFun x) = abs := funext fun x ↦ by
    rw [(hasDerivAt_xAbsFun x).deriv]; ring
  exact not_differentiableAt_abs_zero (hd ▸ hdiff.const_mul (1 / 2))

private def unitJumpPath (t : ℝ≥0) (_ : SingleWienerSpace) : ℝ := if t = 0 then 0 else 1

private lemma isCagladBVZero_unitJumpPath (ω : SingleWienerSpace) :
    IsCagladBVZero (fun t ↦ unitJumpPath t ω) :=
  isCagladBVZero_of_twoRegulator_initialJump (ℓPos := fun _ ↦ 0) (ℓNeg := fun _ ↦ 0)
    (Z := fun _ ↦ (-1 : ℝ)) zero_le_one le_rfl (Or.inr rfl)
    (by norm_num : (-1 : ℝ) < 1) rfl rfl continuous_const continuous_const
    monotone_const monotone_const continuous_const
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun t ↦ by simp [unitJumpPath])

private lemma gluedWiener_isItoProcess :
    IsItoProcess singleWienerFiltration gluedWienerProcess stdWienerInfinitePi
      gluedWienerProcess 0 1 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hWp : IsStronglyPredictable singleWienerFiltration gluedWienerProcess := by
    change IsStronglyPredictable (Filtration.natural gluedWienerProcess hm) gluedWienerProcess
    exact (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  exact IsItoProcess.of_brownian isFilteredPreBrownianReal_singleGluedWiener
    (.of_forall continuous_gluedWienerProcess) hWp

/-- **Positive witness on Wiener space**: on `SingleWienerSpace`, $w(x) = x|x|$ is $C^1$ and
piecewise $C^2$ outside $S = \{0\}$ (yet fails $C^2$-regularity at $0$), and $X_t = W_t +
\mathbf{1}_{(0,\infty)}(t)$ satisfies the piecewise-$C^2$ Itô–Tanaka formula. -/
theorem exists_piecewiseContDiff_add_caglad_formula :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W ξ : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
      (w : ℝ → ℝ) (S : Finset ℝ),
      Nontrivial Ω ∧
      IsItoProcess ℱ W P W 0 1 ∧
      StronglyAdapted ℱ ξ ∧
      ContDiff ℝ 1 w ∧
      ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ ∧
      (∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C) ∧
      (∃ x ∈ S, ¬ ContDiffAt ℝ 2 w x) ∧
      (∃ t ω, cagladJump (fun u ↦ ξ u ω) t ≠ 0) ∧
      (fun t ω ↦ w (W t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
        w (W 0 ω) +
          (∫ s in Ioc 0 t, (deriv w (W s ω + ξ s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
            (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (W s ω + ξ s ω) *
              ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) ∂nnvolume) +
          ((∫ s in Ioc 0 t, deriv w (W s ω + ξ s ω)
              ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
            (∫ s in Ioc 0 t, deriv w (W s ω + ξ s ω)
              ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
          (∑' s : ℝ≥0, if s < t then
            w (W s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (W s ω + ξ s ω) else 0) +
          hW.localItoIntegral
            (fun s ω ↦ deriv w (W s ω + ξ s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) t ω := by
  have hIto := gluedWiener_isItoProcess
  have hξ_adapt : StronglyAdapted singleWienerFiltration unitJumpPath :=
    fun _ ↦ stronglyMeasurable_const
  refine ⟨SingleWienerSpace, inferInstance, stdWienerInfinitePi, inferInstance,
    singleWienerFiltration, gluedWienerProcess, unitJumpPath,
    hIto.isFilteredPreBrownian, isCagladBVZero_unitJumpPath, xAbsFun, {0},
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩,
    hIto, hξ_adapt, contDiff_one_xAbsFun, contDiffOn_two_xAbsFun,
    fun _ ↦ ⟨2, fun x _ hx ↦ deriv_deriv_xAbsFun_le x hx⟩,
    ⟨0, Finset.mem_singleton_self 0, not_contDiffAt_two_xAbsFun_zero⟩,
    ⟨0, 0, ?_⟩,
    hIto.comp_piecewiseContDiff_add_caglad_indist hξ_adapt isCagladBVZero_unitJumpPath
      contDiff_one_xAbsFun {0} contDiffOn_two_xAbsFun
      fun _ ↦ ⟨2, fun x _ hx ↦ deriv_deriv_xAbsFun_le x hx⟩⟩
  rw [cagladJump_zero_of_twoRegulator_initialJump (dPos := 1) (dNeg := 0) (ℓPos := fun _ ↦ 0)
    (ℓNeg := fun _ ↦ 0) rfl rfl continuous_const continuous_const
    (fun t ↦ by simp [unitJumpPath])]
  norm_num

/-- **Sharpness witness on Wiener space**: omitting the jump sum in the piecewise-$C^2$
Itô–Tanaka formula produces a false indistinguishability claim when $\xi$ jumps at $t = 0$. -/
theorem exists_caglad_itoFormula_requires_jump_term :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W ξ : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
      (w : ℝ → ℝ) (S : Finset ℝ),
      Nontrivial Ω ∧
      IsItoProcess ℱ W P W 0 1 ∧
      StronglyAdapted ℱ ξ ∧
      ContDiff ℝ 1 w ∧
      ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ ∧
      (∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C) ∧
      ¬ ((fun t ω ↦ w (W t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
        w (W 0 ω) +
          (∫ s in Ioc 0 t, (deriv w (W s ω + ξ s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
            (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (W s ω + ξ s ω) *
              ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) ∂nnvolume) +
          ((∫ s in Ioc 0 t, deriv w (W s ω + ξ s ω)
              ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
            (∫ s in Ioc 0 t, deriv w (W s ω + ξ s ω)
              ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
          hW.localItoIntegral
            (fun s ω ↦ deriv w (W s ω + ξ s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) t ω) := by
  have hIto := gluedWiener_isItoProcess
  have hξ_adapt : StronglyAdapted singleWienerFiltration unitJumpPath :=
    fun _ ↦ stronglyMeasurable_const
  refine ⟨SingleWienerSpace, inferInstance, stdWienerInfinitePi, inferInstance,
    singleWienerFiltration, gluedWienerProcess, unitJumpPath,
    hIto.isFilteredPreBrownian, isCagladBVZero_unitJumpPath, xAbsFun, {0},
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩,
    hIto, hξ_adapt, contDiff_one_xAbsFun, contDiffOn_two_xAbsFun,
    fun _ ↦ ⟨2, fun x _ hx ↦ deriv_deriv_xAbsFun_le x hx⟩, fun hbad ↦ ?_⟩
  have hgood := hIto.comp_piecewiseContDiff_add_caglad_indist hξ_adapt isCagladBVZero_unitJumpPath
    contDiff_one_xAbsFun {0} contDiffOn_two_xAbsFun
    fun _ ↦ ⟨2, fun x _ hx ↦ deriv_deriv_xAbsFun_le x hx⟩
  have hae : ∀ᵐ ω ∂stdWienerInfinitePi, (1 : ℝ) = 0 := by
    filter_upwards [hgood.ae_eq_eval 1, hbad.ae_eq_eval 1] with ω hg hb
    have hjmp : (∑' s : ℝ≥0, if s < (1 : ℝ≥0) then
        xAbsFun (gluedWienerProcess s ω + Function.rightLim (fun u ↦ unitJumpPath u ω) s) -
          xAbsFun (gluedWienerProcess s ω + unitJumpPath s ω) else 0) = 1 := by
      have hrl (s : ℝ≥0) : Function.rightLim (fun u ↦ unitJumpPath u ω) s = 1 := by
        refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
        simp [unitJumpPath, ((zero_le : (0 : ℝ≥0) ≤ s).trans_lt hu).ne']
      have hterm (s : ℝ≥0) : (if s < (1 : ℝ≥0) then
          xAbsFun (gluedWienerProcess s ω + Function.rightLim (fun u ↦ unitJumpPath u ω) s) -
            xAbsFun (gluedWienerProcess s ω + unitJumpPath s ω) else 0) =
          if s = 0 then (1 : ℝ) else 0 := by
        rcases eq_or_ne s 0 with rfl | hs0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h, hrl 0, gluedWienerProcess_zero,
            zero_add]
          simp [unitJumpPath, xAbsFun]
        · rw [hrl s]; split_ifs with hlt <;> simp [unitJumpPath, hs0]
      simp_rw [hterm, tsum_ite_eq]
    linarith
  obtain ⟨_, h10⟩ := hae.exists
  exact one_ne_zero h10

end Witnesses

end ProbabilityTheory

end
end
