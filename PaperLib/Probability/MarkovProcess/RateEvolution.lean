module

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Time-Inhomogeneous Markov Evolution Families and Nonlinear Simplex Flows

Locally integrable time-dependent Markov generator controls on a finite state space `S`, their
unique forward and backward Carathéodory stochastic evolution families, controlled probability
flows on `EuclideanSpace ℝ S`, and global `C¹` autonomous Lipschitz nonlinear Kolmogorov flows on
the probability simplex.

## Main declarations

* `Matrix.totalOffDiagRate`, `Matrix.norm_le_totalOffDiagRate`,
  `Matrix.IsLocallyIntegrableGenerator`, `Matrix.shiftGenerator`, `Matrix.concatGenerator`.
* `Matrix.markovEvolution`, `Matrix.markovEvolution_self`, `Matrix.continuousOn_markovEvolution`,
  `Matrix.absolutelyContinuousOnInterval_markovEvolution`,
  `Matrix.markovEvolution_eq_one_add_integral`, `Matrix.markovEvolution_apply_eq_one_add_integral`,
  `Matrix.ae_hasDerivAt_markovEvolution`, `Matrix.eqOn_markovEvolution_of_eq_integral`,
  `Matrix.markovEvolution_comp`, `Matrix.markovEvolution_eq_one_add_integral_left`,
  `Matrix.ae_hasDerivAt_markovEvolution_left`, `Matrix.isStochasticMatrix_markovEvolution`,
  `Matrix.markovEvolution_diag_ge_exp`, `Matrix.markovEvolution_const`.
* `Matrix.markovFlow`, `Matrix.markovFlow_zero`, `Matrix.markovFlow_linear`,
  `Matrix.markovFlow_eq_add_integral`, `Matrix.ae_hasDerivAt_markovFlow`,
  `Matrix.eqOn_markovFlow_of_ac`, `Matrix.markovFlow_mem_simplex`,
  `Matrix.markovFlow_coord_ge_exp`, `Matrix.markovFlow_shiftGenerator`,
  `Matrix.markovFlow_concatGenerator`, `Matrix.abs_markovFlow_le_mul_markovFlow`,
  `Matrix.sum_abs_markovFlow_le`.
* `Matrix.kolmogorovDrift`, `Matrix.nonlinearMarkovFlow`, `Matrix.nonlinearMarkovFlow_zero`,
  `Matrix.nonlinearMarkovFlow_mem_simplex`, `Matrix.hasDerivAt_nonlinearMarkovFlow`,
  `Matrix.nonlinearMarkovFlow_eq_add_integral`, `Matrix.eqOn_nonlinearMarkovFlow_of_eq_integral`,
  `Matrix.eq_nonlinearMarkovFlow_of_hasDerivAt`, `Matrix.nonlinearMarkovFlow_coord_ge_exp`,
  `Matrix.nonlinearMarkovFlow_coord_pos`, `Matrix.l1_dist_le_exp_mul_integral_residual`.
* `Matrix.isLocallyIntegrableGenerator_flipGeneratorFinTwo`,
  `Matrix.markovEvolution_flipGeneratorFinTwo`,
  `Matrix.not_isLocallyIntegrableGenerator_const_one_fin_two`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Matrix

private lemma iint_of_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hf : IntegrableOn f (Icc a b)) :
    IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hf.mono_set (Icc_subset_Icc hac hdb))

/-! ### 1. Locally integrable time-dependent Markov generator controls -/

section ShiftConcat
variable {S : Type*}
/-- Time-shifted generator control `t ↦ a (h + t)`. -/
@[expose] def shiftGenerator (a : ℝ → Matrix S S ℝ) (h t : ℝ) : Matrix S S ℝ := a (h + t)

theorem shiftGenerator_def (a : ℝ → Matrix S S ℝ) (h : ℝ) :
    shiftGenerator a h = fun t ↦ a (h + t) := rfl

@[simp, grind =] theorem shiftGenerator_apply (a : ℝ → Matrix S S ℝ) (h t : ℝ) :
    shiftGenerator a h t = a (h + t) := rfl

/-- Concatenated generator control equal to `a t` for `t < h` and `b (t - h)` for `h ≤ t`. -/
@[expose] noncomputable def concatGenerator (a b : ℝ → Matrix S S ℝ) (h t : ℝ) : Matrix S S ℝ :=
  if t < h then a t else b (t - h)

theorem concatGenerator_def (a b : ℝ → Matrix S S ℝ) (h : ℝ) :
    concatGenerator a b h = fun t ↦ if t < h then a t else b (t - h) := rfl

@[simp, grind =] theorem concatGenerator_apply (a b : ℝ → Matrix S S ℝ) (h t : ℝ) :
    concatGenerator a b h t = if t < h then a t else b (t - h) := rfl

theorem concatGenerator_of_lt (a b : ℝ → Matrix S S ℝ) {h t : ℝ} (ht : t < h) :
    concatGenerator a b h t = a t := ite_eq_left ht

theorem concatGenerator_of_le (a b : ℝ → Matrix S S ℝ) {h t : ℝ} (ht : h ≤ t) :
    concatGenerator a b h t = b (t - h) := ite_eq_right (not_lt.mpr ht)
end ShiftConcat

section GeneratorControls
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Total off-diagonal rate `∑ i, ∑ j ≠ i, M i j` of a real square matrix `M`. -/
@[expose] def totalOffDiagRate (M : Matrix S S ℝ) : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, M i j

theorem totalOffDiagRate_def (M : Matrix S S ℝ) :
    totalOffDiagRate M = ∑ i, ∑ j ∈ Finset.univ.erase i, M i j := rfl

theorem totalOffDiagRate_eq_sum_departureRate (M : Matrix S S ℝ) :
    totalOffDiagRate M = ∑ i, departureRate M i := rfl

@[simp, grind =] theorem totalOffDiagRate_zero : totalOffDiagRate (0 : Matrix S S ℝ) = 0 := by
  simp [totalOffDiagRate_def]

theorem totalOffDiagRate_add (M₁ M₂ : Matrix S S ℝ) :
    totalOffDiagRate (M₁ + M₂) = totalOffDiagRate M₁ + totalOffDiagRate M₂ := by
  simp only [totalOffDiagRate_def, Matrix.add_apply, Finset.sum_add_distrib]

theorem totalOffDiagRate_smul (c : ℝ) (M : Matrix S S ℝ) :
    totalOffDiagRate (c • M) = c * totalOffDiagRate M := by
  simp only [totalOffDiagRate_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem totalOffDiagRate_nonneg {M : Matrix S S ℝ} (hM : M.IsMetzler) :
    0 ≤ totalOffDiagRate M := Finset.sum_nonneg fun i _ ↦ departureRate_nonneg hM i

theorem departureRate_le_totalOffDiagRate {M : Matrix S S ℝ} (hM : M.IsMetzler) (i : S) :
    departureRate M i ≤ totalOffDiagRate M :=
  Finset.single_le_sum (fun k _ ↦ departureRate_nonneg hM k) (Finset.mem_univ i)

/-- Every entry of a Markov generator is bounded in absolute value by `totalOffDiagRate M`. -/
theorem abs_apply_le_totalOffDiagRate {M : Matrix S S ℝ} (hM : M.IsMarkovGenerator) (i j : S) :
    |M i j| ≤ totalOffDiagRate M := by
  by_cases hij : i = j
  · subst hij
    rw [hM.diag_eq_neg_departureRate i, abs_neg,
      abs_of_nonneg (departureRate_nonneg hM.isMetzler i)]
    exact departureRate_le_totalOffDiagRate hM.isMetzler i
  · rw [abs_of_nonneg (hM.offDiag hij)]
    exact (Finset.single_le_sum (fun k hk ↦ hM.offDiag (Finset.ne_of_mem_erase hk).symm)
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).trans
      (departureRate_le_totalOffDiagRate hM.isMetzler i)

open scoped Matrix.Norms.Elementwise in
/-- Under `Matrix.Norms.Elementwise`, every Markov generator satisfies `‖M‖ ≤ totalOffDiagRate M`.
-/
theorem norm_le_totalOffDiagRate {M : Matrix S S ℝ} (hM : M.IsMarkovGenerator) :
    ‖M‖ ≤ totalOffDiagRate M :=
  (Matrix.norm_le_iff (totalOffDiagRate_nonneg hM.isMetzler)).mpr fun i j ↦
    abs_apply_le_totalOffDiagRate hM i j

open scoped Matrix.Norms.Operator in
private lemma linfty_opNorm_le_two_mul_totalOffDiagRate {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : ‖Q‖ ≤ 2 * totalOffDiagRate Q := by
  rw [Matrix.linfty_opNorm_def]
  have hnn : 0 ≤ 2 * totalOffDiagRate Q :=
    mul_nonneg zero_le_two (totalOffDiagRate_nonneg hQ.isMetzler)
  have hle : (Finset.univ.sup fun i : S ↦ ∑ j : S, ‖Q i j‖₊) ≤
      Real.toNNReal (2 * totalOffDiagRate Q) := Finset.sup_le fun i _ ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn]; push_cast; simp_rw [Real.norm_eq_abs]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hQ.diag_eq_neg_departureRate i, abs_neg,
      abs_of_nonneg (departureRate_nonneg hQ.isMetzler i), Finset.sum_congr rfl fun j hj ↦
        abs_of_nonneg (hQ.offDiag (Finset.ne_of_mem_erase hj).symm), ← departureRate_def]
    linarith [departureRate_le_totalOffDiagRate hQ.isMetzler i]
  exact (show ((Finset.univ.sup fun i : S ↦ ∑ j : S, ‖Q i j‖₊ : NNReal) : ℝ) ≤
    (Real.toNNReal (2 * totalOffDiagRate Q) : ℝ) by exact_mod_cast hle).trans
    (Real.coe_toNNReal _ hnn).le

/-- A time-dependent matrix control `a : ℝ → Matrix S S ℝ` is a **locally integrable Markov
generator** if it is measurable, takes values in `Matrix.IsMarkovGenerator` on `[0, ∞)`, and has
integrable `totalOffDiagRate (a t)` on every compact interval `[0, T]` (`0 ≤ T`). -/
@[expose] def IsLocallyIntegrableGenerator (a : ℝ → Matrix S S ℝ) : Prop :=
  Measurable a ∧ (∀ t, 0 ≤ t → (a t).IsMarkovGenerator) ∧
    ∀ T, 0 ≤ T → IntegrableOn (fun t ↦ totalOffDiagRate (a t)) (Icc 0 T)

theorem isLocallyIntegrableGenerator_def (a : ℝ → Matrix S S ℝ) :
    IsLocallyIntegrableGenerator a = (Measurable a ∧ (∀ t, 0 ≤ t → (a t).IsMarkovGenerator) ∧
      ∀ T, 0 ≤ T → IntegrableOn (fun t ↦ totalOffDiagRate (a t)) (Icc 0 T)) := rfl

@[simp, grind =] theorem isLocallyIntegrableGenerator_iff (a : ℝ → Matrix S S ℝ) :
    IsLocallyIntegrableGenerator a ↔ Measurable a ∧ (∀ t, 0 ≤ t → (a t).IsMarkovGenerator) ∧
      ∀ T, 0 ≤ T → IntegrableOn (fun t ↦ totalOffDiagRate (a t)) (Icc 0 T) := Iff.rfl

theorem IsLocallyIntegrableGenerator.measurable {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) : Measurable a := ha.1

theorem IsLocallyIntegrableGenerator.isMarkovGenerator {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t : ℝ} (ht : 0 ≤ t) : (a t).IsMarkovGenerator :=
  ha.2.1 t ht

theorem IsLocallyIntegrableGenerator.integrableOn_totalOffDiagRate {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t ↦ totalOffDiagRate (a t)) (Icc 0 T) := ha.2.2 T hT

theorem IsLocallyIntegrableGenerator.integrableOn_totalOffDiagRate_Icc {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    IntegrableOn (fun t ↦ totalOffDiagRate (a t)) (Icc s T) :=
  (ha.integrableOn_totalOffDiagRate (hs.trans hsT)).mono_set (Icc_subset_Icc_left hs)

theorem IsLocallyIntegrableGenerator.integrableOn_departureRate {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (i : S) :
    IntegrableOn (fun t ↦ departureRate (a t) i) (Icc s T) := by
  refine (ha.integrableOn_totalOffDiagRate_Icc hs hsT).mono'
    (Finset.measurable_sum _ fun j _ ↦ ha.measurable.eval_matrix).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hQ := ha.isMarkovGenerator (hs.trans ht.1)
  rw [Real.norm_eq_abs, abs_of_nonneg (departureRate_nonneg hQ.isMetzler i)]
  exact departureRate_le_totalOffDiagRate hQ.isMetzler i

/-- Every constant Markov generator is a locally integrable generator control. -/
theorem isLocallyIntegrableGenerator_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsLocallyIntegrableGenerator (fun _ ↦ Q) :=
  ⟨measurable_const, fun _ _ ↦ hQ, fun _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)⟩

/-- Every measurable Markov generator with bounded total off-diagonal rate is locally integrable. -/
theorem isLocallyIntegrableGenerator_of_bounded {a : ℝ → Matrix S S ℝ}
    (hmeas : Measurable a) (hgen : ∀ t, 0 ≤ t → (a t).IsMarkovGenerator)
    {C : ℝ} (hbdd : ∀ t, 0 ≤ t → totalOffDiagRate (a t) ≤ C) :
    IsLocallyIntegrableGenerator a := by
  refine ⟨hmeas, hgen, fun T _ ↦ (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
    (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      hmeas.eval_matrix).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (totalOffDiagRate_nonneg (hgen t ht.1).isMetzler)]
  exact hbdd t ht.1

/-- Locally integrable generators are closed under nonnegative time shifts. -/
theorem IsLocallyIntegrableGenerator.shiftGenerator {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {h : ℝ} (hh : 0 ≤ h) :
    IsLocallyIntegrableGenerator (Matrix.shiftGenerator a h) := by
  refine ⟨ha.measurable.comp (measurable_const.add measurable_id),
    fun t ht ↦ ha.isMarkovGenerator (add_nonneg hh ht), fun T hT ↦ ?_⟩
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) h).restrict_preimage
    (s := Icc h (h + T)) measurableSet_Icc
  rw [show (fun t : ℝ ↦ h + t) ⁻¹' Icc h (h + T) = Icc 0 T by
    ext t; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hmp
  exact hmp.integrable_comp_of_integrable (ha.integrableOn_totalOffDiagRate_Icc hh (by linarith))

/-- Locally integrable generators are closed under concatenation at any switching time `h`. -/
theorem IsLocallyIntegrableGenerator.concatGenerator {a b : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) (hb : IsLocallyIntegrableGenerator b) (h : ℝ) :
    IsLocallyIntegrableGenerator (Matrix.concatGenerator a b h) := by
  have hm_c : Measurable (Matrix.concatGenerator a b h) :=
    Measurable.ite (measurableSet_Iio (a := h)) ha.measurable
      (hb.measurable.comp (measurable_id.sub measurable_const))
  refine ⟨hm_c, fun t ht ↦ by
    by_cases hth : t < h
    · rw [concatGenerator_of_lt a b hth]; exact ha.isMarkovGenerator ht
    · rw [concatGenerator_of_le a b (not_lt.mp hth)]
      exact hb.isMarkovGenerator (sub_nonneg.mpr (not_lt.mp hth)), fun T hT ↦ ?_⟩
  have hb_shift : IntegrableOn (fun t ↦ totalOffDiagRate (b (t - h))) (Icc h (max h T)) := by
    have hmp := (measurePreserving_sub_right (volume : Measure ℝ) h).restrict_preimage
      (s := Icc 0 (max h T - h)) measurableSet_Icc
    rw [show (fun t : ℝ ↦ t - h) ⁻¹' Icc 0 (max h T - h) = Icc h (max h T) by
      ext t; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hmp
    exact hmp.integrable_comp_of_integrable
      (hb.integrableOn_totalOffDiagRate (sub_nonneg.mpr (le_max_left h T)))
  have hb_ind : IntegrableOn ((Ici h).indicator fun t ↦ totalOffDiagRate (b (t - h))) (Icc 0 T) :=
    (integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet).mpr
      (hb_shift.mono_set fun t ⟨ht1, ht2⟩ ↦ ⟨ht1, ht2.2.trans (le_max_right h T)⟩)
  refine ((ha.integrableOn_totalOffDiagRate hT).add hb_ind).mono'
    (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      hm_c.eval_matrix).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖totalOffDiagRate (Matrix.concatGenerator a b h t)‖ ≤
    totalOffDiagRate (a t) + (Ici h).indicator (fun u ↦ totalOffDiagRate (b (u - h))) t
  by_cases hth : t < h
  · rw [concatGenerator_of_lt a b hth, Real.norm_eq_abs,
      abs_of_nonneg (totalOffDiagRate_nonneg (ha.isMarkovGenerator ht.1).isMetzler),
      Set.indicator_of_notMem (show t ∉ Ici h from not_le.mpr hth), add_zero]
  · have hle : h ≤ t := not_lt.mp hth
    rw [concatGenerator_of_le a b hle, Real.norm_eq_abs,
      abs_of_nonneg (totalOffDiagRate_nonneg (hb.isMarkovGenerator (sub_nonneg.mpr hle)).isMetzler),
      Set.indicator_of_mem (show t ∈ Ici h from hle)]
    linarith [totalOffDiagRate_nonneg (ha.isMarkovGenerator ht.1).isMetzler]

end GeneratorControls

/-! ### 2. Stochastic evolution family -/

section MarkovEvolution
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma aestronglyMeasurable_matrix {S : Type*} [Fintype S] {f : ℝ → Matrix S S ℝ}
    {μ : Measure ℝ} (hf : Measurable f) : AEStronglyMeasurable f μ := by
  have : SecondCountableTopology (Matrix S S ℝ) :=
    inferInstanceAs (SecondCountableTopology (S → S → ℝ))
  have : OpensMeasurableSpace (Matrix S S ℝ) := inferInstanceAs (OpensMeasurableSpace (S → S → ℝ))
  exact hf.aestronglyMeasurable

variable {S : Type*} [Fintype S] [DecidableEq S]

private def entryCLM (i j : S) : Matrix S S ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply i j }

private def leftMulCLM (C : Matrix S S ℝ) : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
  { toFun := fun X ↦ C * X, map_add' := Matrix.mul_add C, map_smul' := Matrix.mul_smul C,
    cont := continuous_const.matrix_mul continuous_id }

private lemma isCaratheodoryLipschitzOn_rightMul {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun t (X : Matrix S S ℝ) ↦ X * a t) s T
      (fun t ↦ 2 * totalOffDiagRate (a t)) := by
  refine ⟨hsT, (ha.integrableOn_totalOffDiagRate_Icc hs hsT).const_mul 2, ?_, fun X ↦
    aestronglyMeasurable_matrix ((continuous_const.matrix_mul continuous_id).measurable.comp
      ha.measurable), by simp, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg zero_le_two
      (totalOffDiagRate_nonneg (ha.isMarkovGenerator (hs.trans ht.1)).isMetzler)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht X Y
    rw [← Matrix.sub_mul]
    exact (Matrix.linfty_opNorm_mul (X - Y) (a t)).trans <| by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (linfty_opNorm_le_two_mul_totalOffDiagRate (ha.isMarkovGenerator (hs.trans ht.1)))
        (norm_nonneg _)

private lemma isCaratheodoryLipschitzOn_neg_leftMul {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun t (X : Matrix S S ℝ) ↦ -(a t * X)) s T
      (fun t ↦ 2 * totalOffDiagRate (a t)) := by
  refine ⟨hsT, (ha.integrableOn_totalOffDiagRate_Icc hs hsT).const_mul 2, ?_, fun X ↦
    aestronglyMeasurable_matrix ((continuous_id.matrix_mul continuous_const).neg.measurable.comp
      ha.measurable), by simp, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg zero_le_two
      (totalOffDiagRate_nonneg (ha.isMarkovGenerator (hs.trans ht.1)).isMetzler)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht X Y
    rw [neg_sub_neg, ← Matrix.mul_sub]
    calc ‖a t * (Y - X)‖ ≤ ‖a t‖ * ‖Y - X‖ := Matrix.linfty_opNorm_mul _ _
      _ = ‖a t‖ * ‖X - Y‖ := by rw [norm_sub_rev]
      _ ≤ 2 * totalOffDiagRate (a t) * ‖X - Y‖ := mul_le_mul_of_nonneg_right
          (linfty_opNorm_le_two_mul_totalOffDiagRate (ha.isMarkovGenerator (hs.trans ht.1)))
          (norm_nonneg _)

/-- The **Markov stochastic evolution family** `P(s, t)` generated by a locally integrable Markov
generator `a : ℝ → Matrix S S ℝ`: for `0 ≤ s ≤ t`, `markovEvolution a s t` is the unique
absolutely continuous solution of `P(s, t) = 1 + ∫ u in s..t, P(s, u) * a u`. -/
noncomputable def markovEvolution (a : ℝ → Matrix S S ℝ) (s t : ℝ) : Matrix S S ℝ := by
  classical
  exact if h : IsLocallyIntegrableGenerator a ∧ 0 ≤ s ∧ s ≤ t then
    (isCaratheodoryLipschitzOn_rightMul h.1 h.2.1 h.2.2).forwardSol 1 t else 1

@[simp, grind =] theorem markovEvolution_self (a : ℝ → Matrix S S ℝ) (s : ℝ) :
    markovEvolution a s s = 1 := by
  unfold markovEvolution; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_rightMul h.1 h.2.1 h.2.2).forwardSol_initial 1
  · rfl

private lemma markovEvolution_eqOn_forwardSol {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    EqOn (markovEvolution a s)
      ((isCaratheodoryLipschitzOn_rightMul ha hs hsT).forwardSol 1) (Icc s T) := fun t ht ↦ by
  set hfT := isCaratheodoryLipschitzOn_rightMul ha hs hsT
  set hft := isCaratheodoryLipschitzOn_rightMul ha hs ht.1
  have heq : hfT.forwardSol 1 t = hft.forwardSol 1 t :=
    hft.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hfT.continuousOn_forwardSol 1).mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ hfT.forwardSol_eq_add_intervalIntegral 1 r (Icc_subset_Icc_right ht.2 hr))
      ⟨ht.1, le_rfl⟩
  rw [heq]; unfold markovEvolution; exact dite_eq_left ⟨ha, hs, ht.1⟩

/-- Continuity of `t ↦ markovEvolution a s t` on `[s, T]` (`0 ≤ s ≤ T`). -/
theorem continuousOn_markovEvolution {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ContinuousOn (markovEvolution a s) (Icc s T) :=
  ((isCaratheodoryLipschitzOn_rightMul ha hs hsT).continuousOn_forwardSol 1).congr
    (markovEvolution_eqOn_forwardSol ha hs hsT)

/-- Absolute continuity of `t ↦ markovEvolution a s t` on `[s, T]` (`0 ≤ s ≤ T`). -/
theorem absolutelyContinuousOnInterval_markovEvolution {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    AbsolutelyContinuousOnInterval (markovEvolution a s) s T :=
  ((isCaratheodoryLipschitzOn_rightMul ha hs hsT).absolutelyContinuousOnInterval_forwardSol 1).congr
    fun _ ht ↦ (markovEvolution_eqOn_forwardSol ha hs hsT (uIcc_of_le hsT ▸ ht)).symm

/-- Forward Kolmogorov integral equation: `P(s, t) = 1 + ∫ u in s..t, P(s, u) * a u`. -/
theorem markovEvolution_eq_one_add_integral {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    markovEvolution a s t = 1 + ∫ u in s..t, markovEvolution a s u * a u := by
  have heq := markovEvolution_eqOn_forwardSol ha hs hst
  rw [heq ⟨hst, le_rfl⟩,
    (isCaratheodoryLipschitzOn_rightMul ha hs hst).forwardSol_eq_add_intervalIntegral 1 t
      ⟨hst, le_rfl⟩]
  congr 1; exact intervalIntegral.integral_congr fun u hu ↦ by rw [heq (uIcc_of_le hst ▸ hu)]

private lemma integrableOn_markovEvolution_mul {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    IntegrableOn (fun u ↦ markovEvolution a s u * a u) (Icc s T) :=
  (isCaratheodoryLipschitzOn_rightMul ha hs hsT).integrableOn_comp
    (continuousOn_markovEvolution ha hs hsT)

/-- Entrywise forward Kolmogorov integral equation for `markovEvolution a s t i j`. -/
theorem markovEvolution_apply_eq_one_add_integral {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : S) :
    markovEvolution a s t i j =
      (1 : Matrix S S ℝ) i j + ∫ u in s..t, (markovEvolution a s u * a u) i j := by
  have h := congrArg (entryCLM i j) (markovEvolution_eq_one_add_integral ha hs hst)
  rw [map_add, ← (entryCLM i j).intervalIntegral_comp_comm
    (iint_of_Icc le_rfl hst le_rfl (integrableOn_markovEvolution_mul ha hs hst))] at h
  exact h

/-- Almost-everywhere forward Kolmogorov ODE `d/dt P(s, t) = P(s, t) * a t` on `[s, T]`. -/
theorem ae_hasDerivAt_markovEvolution {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc s T),
      HasDerivAt (markovEvolution a s) (markovEvolution a s t * a t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff, measure_singleton]
  have heq := markovEvolution_eqOn_forwardSol ha hs hsT
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      ((isCaratheodoryLipschitzOn_rightMul ha hs hsT).ae_hasDerivAt_forwardSol 1),
    hne s, hne T] with t hdt hts htT ht
  rw [heq ht]
  refine (hdt ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' hts) (ht.2.lt_of_ne htT)] with u hu
  exact heq (Ioo_subset_Icc_self hu)

/-- Uniqueness of continuous solutions to the forward Kolmogorov integral equation on `[s, T]`. -/
theorem eqOn_markovEvolution_of_eq_integral {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    {Y : ℝ → Matrix S S ℝ} (hY : ContinuousOn Y (Icc s T))
    (hsol : ∀ t ∈ Icc s T, Y t = 1 + ∫ u in s..t, Y u * a u) :
    EqOn Y (markovEvolution a s) (Icc s T) :=
  ((isCaratheodoryLipschitzOn_rightMul ha hs hsT).eqOn_forwardSol_of_eq_add_intervalIntegral
    hY hsol).trans (markovEvolution_eqOn_forwardSol ha hs hsT).symm

/-- **Chapman–Kolmogorov semigroup law**: `P(s, r) * P(r, t) = P(s, t)` for `0 ≤ s ≤ r ≤ t`. -/
theorem markovEvolution_comp {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    markovEvolution a s r * markovEvolution a r t = markovEvolution a s t := by
  have hr : 0 ≤ r := hs.trans hsr; have hst : s ≤ t := hsr.trans hrt
  set hf := isCaratheodoryLipschitzOn_rightMul ha hr hrt
  have hP_int := integrableOn_markovEvolution_mul ha hs hst
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := markovEvolution a s r)
    (x := fun u ↦ markovEvolution a s r * markovEvolution a r u)
    ((leftMulCLM (markovEvolution a s r)).continuous.comp_continuousOn
      (continuousOn_markovEvolution ha hr hrt))
    (fun u hu ↦ by
      have hcomm := (leftMulCLM (markovEvolution a s r)).intervalIntegral_comp_comm
        (iint_of_Icc le_rfl hu.1 le_rfl (integrableOn_markovEvolution_mul ha hr hu.1))
      rw [markovEvolution_eq_one_add_integral ha hr hu.1, Matrix.mul_add, Matrix.mul_one]
      congr 1; change (leftMulCLM (markovEvolution a s r)) _ = _
      rw [← hcomm]; exact intervalIntegral.integral_congr fun _ _ ↦ (Matrix.mul_assoc _ _ _).symm)
    ⟨hrt, le_rfl⟩).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := markovEvolution a s r)
      ((continuousOn_markovEvolution ha hs hst).mono (Icc_subset_Icc_left hsr))
      (fun u hu ↦ by
        rw [markovEvolution_eq_one_add_integral ha hs (hsr.trans hu.1),
          markovEvolution_eq_one_add_integral ha hs hsr, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals
            (iint_of_Icc le_rfl hsr hrt hP_int) (iint_of_Icc hsr hu.1 hu.2 hP_int)])
      ⟨hrt, le_rfl⟩).symm

private lemma markovEvolution_eqOn_backwardSol {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {T : ℝ} (hT : 0 ≤ T) :
    EqOn (fun r ↦ markovEvolution a r T)
      ((isCaratheodoryLipschitzOn_neg_leftMul ha le_rfl hT).backwardSol 1) (Icc 0 T) := by
  set hb := isCaratheodoryLipschitzOn_neg_leftMul ha le_rfl hT
  set Q := hb.backwardSol 1
  intro s hs
  have hQ_ac : AbsolutelyContinuousOnInterval Q s T :=
    (hb.absolutelyContinuousOnInterval_backwardSol 1).mono
      (by rw [uIcc_of_le hs.2, uIcc_of_le hT]; exact Icc_subset_Icc_left hs.1)
  have hP_ac := absolutelyContinuousOnInterval_markovEvolution ha hs.1 hs.2
  ext i j
  let Φ : ℝ → ℝ := fun u ↦ (markovEvolution a s u * Q u) i j
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ s T := by
    have hterm (k : S) :
        AbsolutelyContinuousOnInterval (fun u ↦ markovEvolution a s u i k * Q u k j) s T :=
      ((entryCLM i k).lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac).mul
        ((entryCLM k j).lipschitzWith.comp_absolutelyContinuousOnInterval hQ_ac)
    have hfin : ∀ t : Finset S,
        AbsolutelyContinuousOnInterval
          (fun u ↦ ∑ k ∈ t, markovEvolution a s u i k * Q u k j) s T := fun t ↦
      Finset.cons_induction
        (by
          simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
        (fun k s' hk ih ↦ ((hterm k).add ih).congr fun u _ ↦ by
          change markovEvolution a s u i k * Q u k j +
            ∑ x ∈ s', markovEvolution a s u i x * Q u x j = _; rw [Finset.sum_cons hk]) t
    exact hfin Finset.univ
  have hΦ_deriv : ∀ᵐ u, u ∈ uIcc s T → HasDerivAt Φ 0 u := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_hasDerivAt_markovEvolution ha hs.1 hs.2),
      (ae_restrict_iff' measurableSet_Icc).mp (ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left hs.1) (hb.ae_hasDerivAt_backwardSol 1))] with u hduP hduQ hu
    have hu' : u ∈ Icc s T := uIcc_of_le hs.2 ▸ hu
    refine (HasDerivAt.fun_sum fun k _ ↦
      ((entryCLM i k).hasFDerivAt.comp_hasDerivAt u (hduP hu')).mul
        ((entryCLM k j).hasFDerivAt.comp_hasDerivAt u (hduQ hu'))).congr_deriv ?_
    change ∑ k : S, ((markovEvolution a s u * a u) i k * Q u k j +
        markovEvolution a s u i k * (-(a u * Q u) k j)) = 0
    have hsum : ∑ k : S, ((markovEvolution a s u * a u) i k * Q u k j +
        markovEvolution a s u i k * (-(a u * Q u) k j)) =
        ((markovEvolution a s u * a u) * Q u - markovEvolution a s u * (a u * Q u)) i j := by
      simp only [Finset.sum_add_distrib, Matrix.sub_apply, Matrix.mul_apply, mul_neg,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hsum, Matrix.mul_assoc, sub_self, Matrix.zero_apply]
  obtain ⟨C, hC⟩ := hΦ_ac.const_of_ae_hasDerivAt_zero hΦ_deriv
  simpa only [Φ, Q, hb.backwardSol_terminal, Matrix.mul_one, markovEvolution_self, Matrix.one_mul]
    using (hC T right_mem_uIcc).trans (hC s left_mem_uIcc).symm

/-- **Backward Kolmogorov integral equation**: `P(s, T) = 1 + ∫ u in s..T, a u * P(u, T)`. -/
theorem markovEvolution_eq_one_add_integral_left {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    markovEvolution a s T = 1 + ∫ u in s..T, a u * markovEvolution a u T := by
  have heq := markovEvolution_eqOn_backwardSol ha (hs.trans hsT)
  have hback := (isCaratheodoryLipschitzOn_neg_leftMul ha le_rfl
    (hs.trans hsT)).backwardSol_eq_sub_intervalIntegral 1 s ⟨hs, hsT⟩
  change (fun r ↦ markovEvolution a r T) s = _
  rw [heq ⟨hs, hsT⟩, hback, intervalIntegral.integral_neg, sub_neg_eq_add]; congr 1
  exact intervalIntegral.integral_congr fun u hu ↦ by
    have h1 := heq ⟨hs.trans (uIcc_of_le hsT ▸ hu).1, (uIcc_of_le hsT ▸ hu).2⟩
    dsimp only at h1; rw [h1]

/-- **Backward Kolmogorov a.e. differential equation** on `[0, T]`. -/
theorem ae_hasDerivAt_markovEvolution_left {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ markovEvolution a r T) (-(a s * markovEvolution a s T)) s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne (x : ℝ) : ∀ᵐ s : ℝ, s ≠ x := by simp [ae_iff, measure_singleton]
  have heq := markovEvolution_eqOn_backwardSol ha hT
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      ((isCaratheodoryLipschitzOn_neg_leftMul ha le_rfl hT).ae_hasDerivAt_backwardSol 1),
    hne 0, hne T] with s hds hs0 hsT hs
  have hs_eq : markovEvolution a s T =
      (isCaratheodoryLipschitzOn_neg_leftMul ha le_rfl hT).backwardSol 1 s := heq hs
  rw [hs_eq]
  refine (hds hs).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hs.1.lt_of_ne' hs0) (hs.2.lt_of_ne hsT)] with u hu
  exact heq (Ioo_subset_Icc_self hu)

private lemma sum_markovEvolution_row_eq_one {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : S) :
    ∑ j, markovEvolution a s t i j = 1 := by
  have hint_ij (j : S) :
      IntervalIntegrable (fun u ↦ (markovEvolution a s u * a u) i j) volume s t :=
    iint_of_Icc le_rfl hst le_rfl
      ((entryCLM i j).integrable_comp (integrableOn_markovEvolution_mul ha hs hst))
  calc ∑ j, markovEvolution a s t i j
    _ = (∑ j, (1 : Matrix S S ℝ) i j) + ∑ j, ∫ u in s..t, (markovEvolution a s u * a u) i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ markovEvolution_apply_eq_one_add_integral ha hs hst i j
    _ = 1 + ∫ u in s..t, ∑ j, (markovEvolution a s u * a u) i j := by
        rw [Finset.sum_eq_single i (fun _ _ hji ↦ Matrix.one_apply_ne hji.symm) (by simp),
          Matrix.one_apply_eq, intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij j]
    _ = 1 + ∫ _u in s..t, (0 : ℝ) := by
        congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
        calc ∑ j, (markovEvolution a s u * a u) i j
          _ = ∑ k, markovEvolution a s u i k * ∑ j, a u k j := by
              simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
          _ = 0 := by simp [(ha.isMarkovGenerator (hs.trans (uIcc_of_le hst ▸ hu).1)).row_sum]
    _ = 1 := by simp

private lemma markovEvolution_apply_nonneg {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : S) :
    0 ≤ markovEvolution a s t i j := by
  let c : ℝ → ℝ := fun u ↦ totalOffDiagRate (a u)
  let b : ℝ → S → S → ℝ := fun u m k ↦ a u m k + if m = k then c u else 0
  have hc_int : IntegrableOn c (Icc s t) := ha.integrableOn_totalOffDiagRate_Icc hs hst
  have hc_i : IntervalIntegrable c volume s t := iint_of_Icc le_rfl hst le_rfl hc_int
  let E : ℝ → ℝ := fun r ↦ Real.exp (∫ u in s..r, c u)
  let q : S → ℝ → ℝ := fun k r ↦ E r * markovEvolution a s r i k
  have hq_ac (k : S) : AbsolutelyContinuousOnInterval (q k) s t :=
    ((hc_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul
      ((entryCLM i k).lipschitzWith.comp_absolutelyContinuousOnInterval
        (absolutelyContinuousOnInterval_markovEvolution ha hs hst))
  have hb_nn (u : ℝ) (hu : u ∈ Icc s t) (m k : S) : 0 ≤ b u m k := by
    have hQ := ha.isMarkovGenerator (hs.trans hu.1); dsimp only [b]
    by_cases hmk : m = k
    · subst hmk; rw [ite_eq_left rfl, hQ.diag_eq_neg_departureRate m]
      linarith [departureRate_le_totalOffDiagRate hQ.isMetzler m]
    · rw [ite_eq_right hmk, add_zero]; exact hQ.offDiag hmk
  have hb_sum (u : ℝ) (hu : u ∈ Icc s t) (m : S) : ∑ k, b u m k = c u := by
    simp only [b, Finset.sum_add_distrib, (ha.isMarkovGenerator (hs.trans hu.1)).row_sum, zero_add,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hq_deriv (k : S) : ∀ᵐ u ∂volume.restrict (Icc s t),
      HasDerivAt (q k) (∑ m, q m u * b u m k) u := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_hasDerivAt_markovEvolution ha hs hst),
      hc_i.ae_hasDerivAt_integral] with u hduP hduc hu
    refine ((((hduc (uIcc_of_le hst ▸ hu) s left_mem_uIcc).exp).congr_deriv (mul_comm _ _)).mul
      ((entryCLM i k).hasFDerivAt.comp_hasDerivAt u (hduP hu))).congr_deriv ?_
    change c u * E u * markovEvolution a s u i k + E u * (markovEvolution a s u * a u) i k = _
    simp only [q, b, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.mul_apply, Finset.mul_sum]
    have h1 : ∑ m, E u * markovEvolution a s u i m * a u m k =
        ∑ m, E u * (markovEvolution a s u i m * a u m k) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; ring
  let neg (k : S) (r : ℝ) : ℝ := max 0 (-q k r)
  let u : ℝ → ℝ := fun r ↦ ∑ k, neg k r
  have hneg_cont (k : S) : ContinuousOn (neg k) (Icc s t) :=
    ContinuousOn.sup continuousOn_const ((hq_ac k).continuousOn.mono (by rw [uIcc_of_le hst])).neg
  have hterm_int (m k : S) : IntegrableOn (fun τ ↦ neg m τ * b τ m k) (Icc s t) := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hneg_cont m)
    have hm_b : Measurable (fun τ ↦ b τ m k) := ha.measurable.eval_matrix.add (by
      by_cases hmk : m = k
      · simp only [hmk, ite_true]
        exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
          ha.measurable.eval_matrix
      · simp only [hmk, ite_false]; exact measurable_const)
    refine (hc_int.const_mul (max M₀ 0)).mono'
      (((hneg_cont m).aestronglyMeasurable measurableSet_Icc).mul hm_b.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hble : b τ m k ≤ c τ := by
      rw [← hb_sum τ hτ m]
      exact Finset.single_le_sum (fun l _ ↦ hb_nn τ hτ m l) (Finset.mem_univ k)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _), abs_of_nonneg (hb_nn τ hτ m k)]
    exact mul_le_mul ((hM₀ τ hτ).trans (le_max_left M₀ 0) |>.trans'
      (by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)])) hble (hb_nn τ hτ m k)
      (le_max_right M₀ 0)
  have hgr : ∀ r ∈ Icc s t, u r ≤ 0 + ∫ τ in s..r, c τ * u τ := fun r hr ↦ by
    have hcoord (k : S) : neg k r ≤ ∫ τ in s..r, ∑ m, neg m τ * b τ m k := by
      refine max_le (intervalIntegral.integral_nonneg hr.1 fun τ hτ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (le_max_left _ _) (hb_nn τ ⟨hτ.1, hτ.2.trans hr.2⟩ m k)) ?_
      have hqs : 0 ≤ q k s := by
        simp only [q, E, intervalIntegral.integral_same, Real.exp_zero, one_mul,
          markovEvolution_self]; by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
      have hq_ac_r : AbsolutelyContinuousOnInterval (q k) s r :=
        (hq_ac k).mono (by rw [uIcc_of_le hr.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hr.2)
      have hneg_le : -q k r ≤ ∫ τ in s..r, (-deriv (q k) τ) := by
        rw [intervalIntegral.integral_neg, hq_ac_r.integral_deriv_eq_sub]; linarith
      refine hneg_le.trans (intervalIntegral.integral_mono_ae_restrict hr.1
        hq_ac_r.intervalIntegrable_deriv.neg
        (iint_of_Icc le_rfl hr.1 hr.2 (integrable_finsetSum _ fun m _ ↦ hterm_int m k)) ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) (hq_deriv k),
        ae_restrict_mem measurableSet_Icc] with τ hdτ hτ
      rw [hdτ.deriv, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun m _ ↦ by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right 0 (-q m τ))
          (hb_nn τ ⟨hτ.1, hτ.2.trans hr.2⟩ m k)
    calc u r ≤ ∑ k, ∫ τ in s..r, ∑ m, neg m τ * b τ m k := Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = ∫ τ in s..r, ∑ k, ∑ m, neg m τ * b τ m k :=
          (intervalIntegral.integral_finsetSum fun k _ ↦
            iint_of_Icc le_rfl hr.1 hr.2 (integrable_finsetSum _ fun m _ ↦ hterm_int m k)).symm
      _ = 0 + ∫ τ in s..r, c τ * u τ := by
          rw [zero_add]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [Finset.sum_comm]
          have hτt : τ ∈ Icc s t := Icc_subset_Icc_right hr.2 (uIcc_of_le hr.1 ▸ hτ)
          calc ∑ m, ∑ k, neg m τ * b τ m k = ∑ m, neg m τ * ∑ k, b τ m k :=
                Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
            _ = c τ * u τ := by simp only [hb_sum τ hτt, u, Finset.mul_sum, mul_comm]
  have hu0 : u t ≤ 0 := by
    simpa only [zero_mul] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (continuousOn_finsetSum _ fun k _ ↦ hneg_cont k) hc_int
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact totalOffDiagRate_nonneg (ha.isMarkovGenerator (hs.trans hτ.1)).isMetzler)
      hgr t ⟨hst, le_rfl⟩
  exact nonneg_of_mul_nonneg_right (neg_nonpos.mp ((le_max_right 0 (-q j t)).trans
    ((Finset.single_le_sum (fun k _ ↦ le_max_left 0 (-q k t)) (Finset.mem_univ j)).trans hu0)))
    (Real.exp_pos _)

/-- **Stochasticity**: `markovEvolution a s t` is a row-stochastic matrix for `0 ≤ s ≤ t`. -/
theorem isStochasticMatrix_markovEvolution {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (markovEvolution a s t) :=
  ⟨markovEvolution_apply_nonneg ha hs hst, sum_markovEvolution_row_eq_one ha hs hst⟩

/-- **Strict interior preservation**: every diagonal entry of `markovEvolution a s t` satisfies
`Real.exp (-∫ u in s..t, ∑ j ≠ i, a u i j) ≤ markovEvolution a s t i i`. -/
theorem markovEvolution_diag_ge_exp {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : S) :
    Real.exp (-∫ u in s..t, ∑ j ∈ Finset.univ.erase i, a u i j) ≤ markovEvolution a s t i i := by
  let d : ℝ → ℝ := fun u ↦ departureRate (a u) i
  have hd_i : IntervalIntegrable d volume s t :=
    iint_of_Icc le_rfl hst le_rfl (ha.integrableOn_departureRate hs hst i)
  let D : ℝ → ℝ := fun r ↦ ∫ u in s..r, d u
  let ψ : ℝ → ℝ := fun r ↦ markovEvolution a s r i i * Real.exp (D r)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ s t :=
    ((entryCLM i i).lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_markovEvolution ha hs hst)).mul
      ((hd_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hderiv_nn : ∀ᵐ u ∂volume.restrict (Icc s t), 0 ≤ deriv ψ u := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_hasDerivAt_markovEvolution ha hs hst),
      hd_i.ae_hasDerivAt_integral] with u hduP hdud hu
    have hψd : HasDerivAt ψ
        (((markovEvolution a s u * a u) i i + markovEvolution a s u i i * d u) *
          Real.exp (D u)) u :=
      (((entryCLM i i).hasFDerivAt.comp_hasDerivAt u (hduP hu)).mul
        (((hdud (uIcc_of_le hst ▸ hu) s left_mem_uIcc).exp).congr_deriv
          (mul_comm _ _))).congr_deriv (by
            change (markovEvolution a s u * a u) i i * Real.exp (D u) +
              markovEvolution a s u i i * (d u * Real.exp (D u)) = _; ring)
    rw [hψd.deriv]; refine mul_nonneg ?_ (Real.exp_pos _).le
    have hQ := ha.isMarkovGenerator (hs.trans hu.1)
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show d u = -a u i i from hQ.departureRate_eq_neg_diag i,
      show markovEvolution a s u i i * a u i i +
          (∑ k ∈ Finset.univ.erase i, markovEvolution a s u i k * a u k i) +
          markovEvolution a s u i i * -a u i i =
          ∑ k ∈ Finset.univ.erase i, markovEvolution a s u i k * a u k i by ring]
    exact Finset.sum_nonneg fun k hk ↦ mul_nonneg
      ((isStochasticMatrix_markovEvolution ha hs hu.1).nonneg i k)
      (hQ.offDiag (Finset.ne_of_mem_erase hk))
  have hdiff : 0 ≤ ψ t - ψ s := by
    rw [← hψ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := s) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const
      hψ_ac.intervalIntegrable_deriv hderiv_nn
  have hge : 1 ≤ markovEvolution a s t i i * Real.exp (D t) := by
    have hψs : ψ s = 1 := by simp [ψ, D]
    linarith
  calc Real.exp (-D t) = 1 * Real.exp (-D t) := (one_mul _).symm
    _ ≤ (markovEvolution a s t i i * Real.exp (D t)) * Real.exp (-D t) :=
        mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le
    _ = markovEvolution a s t i i := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- For a constant Markov generator `Q`, `markovEvolution (fun _ ↦ Q) s t = exp ((t - s) • Q)`. -/
theorem markovEvolution_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    markovEvolution (fun _ ↦ Q) s t = NormedSpace.exp ((t - s) • Q) := by
  let Y : ℝ → Matrix S S ℝ := fun u ↦ NormedSpace.exp ((u - s) • Q)
  have hY_cont : Continuous Y := (continuous_exp_smul Q).comp (continuous_id.sub continuous_const)
  have hYQ_cont : Continuous (fun u ↦ Y u * Q) := hY_cont.matrix_mul continuous_const
  exact (eqOn_markovEvolution_of_eq_integral (isLocallyIntegrableGenerator_const hQ) hs hst
    hY_cont.continuousOn (fun r _ ↦ by
      have hint : IntervalIntegrable (fun u ↦ Y u * Q) volume s r :=
        hYQ_cont.intervalIntegrable s r
      have hcomm (i j : S) := (entryCLM i j).intervalIntegral_comp_comm hint
      have hsub : NormedSpace.exp ((r - s) • Q) - (1 : Matrix S S ℝ) =
          matrixIntervalIntegral (fun u ↦ Y u * Q) s r := by
        have h := exp_smul_sub_eq_matrixIntervalIntegral Q 0 (r - s)
        rw [zero_smul, NormedSpace.exp_zero] at h
        have h' : NormedSpace.exp ((r - s) • Q) - (1 : Matrix S S ℝ) =
            matrixIntervalIntegral (fun τ ↦ NormedSpace.exp (τ • Q) * Q) 0 (r - s) := h
        rw [h']
        ext i j
        simp only [matrixIntervalIntegral_apply]
        have heq := intervalIntegral.integral_comp_sub_right
          (fun τ ↦ (NormedSpace.exp (τ • Q) * Q) i j) s (a := s) (b := r)
        simpa [sub_self, Y] using heq.symm
      ext i j
      have hij := congr_fun (congr_fun hsub i) j
      simp only [Matrix.sub_apply, matrixIntervalIntegral_apply] at hij
      change Y r i j = (1 : Matrix S S ℝ) i j + (entryCLM i j) (∫ u in s..r, Y u * Q)
      rw [← hcomm i j]
      change Y r i j = (1 : Matrix S S ℝ) i j + ∫ u in s..r, (Y u * Q) i j
      linarith) ⟨hst, le_rfl⟩).symm

/-- Time-shift equivariance of `Matrix.markovEvolution`. -/
theorem markovEvolution_shiftGenerator {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {h s t : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hst : s ≤ t) :
    markovEvolution (shiftGenerator a h) s t = markovEvolution a (h + s) (h + t) :=
  (eqOn_markovEvolution_of_eq_integral (ha.shiftGenerator hh) hs hst
    (Y := fun u ↦ markovEvolution a (h + s) (h + u))
    ((continuousOn_markovEvolution ha (add_nonneg hh hs) (add_le_add_right hst h)).comp
      (continuous_const.add continuous_id).continuousOn fun u hu ↦
        ⟨add_le_add_right hu.1 h, add_le_add_right hu.2 h⟩)
    (fun r hr ↦ by
      dsimp only [shiftGenerator]
      rw [markovEvolution_eq_one_add_integral ha (add_nonneg hh hs) (add_le_add_right hr.1 h)]
      congr 1; exact (intervalIntegral.integral_comp_add_left
        (fun τ ↦ markovEvolution a (h + s) τ * a τ) h).symm) ⟨hst, le_rfl⟩).symm

/-- Concatenation before the switching time `h` agrees with the first generator's evolution. -/
theorem markovEvolution_concatGenerator_le {a b : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) (hb : IsLocallyIntegrableGenerator b) {h s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hth : t ≤ h) :
    markovEvolution (concatGenerator a b h) s t = markovEvolution a s t :=
  (eqOn_markovEvolution_of_eq_integral (ha.concatGenerator hb h) hs hst
    (continuousOn_markovEvolution ha hs hst)
    (fun r hr ↦ by
      rw [markovEvolution_eq_one_add_integral ha hs hr.1]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u : ℝ, u ≠ h by simp [ae_iff, measure_singleton]] with u huh hur
      rw [uIoc_of_le hr.1] at hur
      rw [concatGenerator_of_lt a b ((hur.2.trans hr.2).trans hth |>.lt_of_ne huh)])
    ⟨hst, le_rfl⟩).symm

/-- Concatenation after the switching time `h` agrees with the shifted second generator. -/
theorem markovEvolution_concatGenerator_ge {a b : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) (hb : IsLocallyIntegrableGenerator b) {h s t : ℝ}
    (hh : 0 ≤ h) (hhs : h ≤ s) (hst : s ≤ t) :
    markovEvolution (concatGenerator a b h) s t = markovEvolution b (s - h) (t - h) :=
  (eqOn_markovEvolution_of_eq_integral (ha.concatGenerator hb h) (hh.trans hhs) hst
    (Y := fun u ↦ markovEvolution b (s - h) (u - h))
    ((continuousOn_markovEvolution hb (sub_nonneg.mpr hhs) (sub_le_sub_right hst h)).comp
      (continuous_id.sub continuous_const).continuousOn fun u hu ↦
        ⟨sub_le_sub_right hu.1 h, sub_le_sub_right hu.2 h⟩)
    (fun r hr ↦ by
      rw [markovEvolution_eq_one_add_integral hb (sub_nonneg.mpr hhs) (sub_le_sub_right hr.1 h)]
      congr 1
      rw [← intervalIntegral.integral_comp_sub_right
        (fun τ ↦ markovEvolution b (s - h) τ * b τ) h]
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [concatGenerator_of_le a b (hhs.trans (uIcc_of_le hr.1 ▸ hu).1)]) ⟨hst, le_rfl⟩).symm

end MarkovEvolution

/-! ### 3. Controlled probability flows on `EuclideanSpace ℝ S` -/

section MarkovFlow
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The **controlled probability flow** `t ↦ η₀ ᵥ* P(0, t)` on `EuclideanSpace ℝ S`. -/
@[expose] noncomputable def markovFlow (a : ℝ → Matrix S S ℝ) (η₀ : EuclideanSpace ℝ S) (t : ℝ) :
    EuclideanSpace ℝ S := WithLp.toLp 2 (fun j ↦ ∑ i, η₀ i * markovEvolution a 0 t i j)

theorem markovFlow_def (a : ℝ → Matrix S S ℝ) (η₀ : EuclideanSpace ℝ S) (t : ℝ) :
    markovFlow a η₀ t = WithLp.toLp 2 (fun j ↦ ∑ i, η₀ i * markovEvolution a 0 t i j) := rfl

@[simp, grind =] theorem markovFlow_apply (a : ℝ → Matrix S S ℝ) (η₀ : EuclideanSpace ℝ S)
    (t : ℝ) (j : S) : markovFlow a η₀ t j = ∑ i, η₀ i * markovEvolution a 0 t i j := rfl

@[simp, grind =] theorem markovFlow_zero (a : ℝ → Matrix S S ℝ) (η₀ : EuclideanSpace ℝ S) :
    markovFlow a η₀ 0 = η₀ := by
  ext j; simp only [markovFlow_apply, markovEvolution_self, Matrix.one_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp

/-- Linearity of `Matrix.markovFlow` in the initial state `η₀`. -/
theorem markovFlow_linear (a : ℝ → Matrix S S ℝ) (c₁ c₂ : ℝ) (η₁ η₂ : EuclideanSpace ℝ S) (t : ℝ) :
    markovFlow a (c₁ • η₁ + c₂ • η₂) t = c₁ • markovFlow a η₁ t + c₂ • markovFlow a η₂ t := by
  ext j; simp only [markovFlow_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private def vecMulCLM (η₀ : EuclideanSpace ℝ S) : Matrix S S ℝ →L[ℝ] EuclideanSpace ℝ S :=
  { toFun := fun P ↦ WithLp.toLp 2 (fun j ↦ ∑ i, η₀ i * P i j)
    map_add' := fun _ _ ↦ by
      ext j; simp only [PiLp.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      ext j; simp only [PiLp.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
        Finset.mul_sum, mul_left_comm]
    cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply_apply i j)) }

private lemma flow_rhs_eq_offDiag {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (η : EuclideanSpace ℝ S) (i : S) :
    ∑ j, η j * Q j i =
      (∑ j ∈ Finset.univ.erase i, η j * Q j i) - η i * ∑ j ∈ Finset.univ.erase i, Q i j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show ∑ j ∈ Finset.univ.erase i, Q i j = -Q i i from hQ.departureRate_eq_neg_diag i]; ring

private lemma vecMulCLM_mul_eq {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    (η₀ : EuclideanSpace ℝ S) {u : ℝ} (hu : 0 ≤ u) :
    vecMulCLM η₀ (markovEvolution a 0 u * a u) = WithLp.toLp 2 (fun i ↦
      (∑ j ∈ Finset.univ.erase i, markovFlow a η₀ u j * a u j i) -
        markovFlow a η₀ u i * ∑ j ∈ Finset.univ.erase i, a u i j) := by
  ext i; simp only [vecMulCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  rw [← flow_rhs_eq_offDiag (ha.isMarkovGenerator hu)]
  simp only [markovFlow_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Continuity of `markovFlow a η₀` on `[0, T]` (`0 ≤ T`). -/
theorem continuousOn_markovFlow {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    (η₀ : EuclideanSpace ℝ S) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (markovFlow a η₀) (Icc 0 T) :=
  (vecMulCLM η₀).continuous.comp_continuousOn (continuousOn_markovEvolution ha le_rfl hT)

/-- Absolute continuity of `markovFlow a η₀` on `[0, T]` (`0 ≤ T`). -/
theorem absolutelyContinuousOnInterval_markovFlow {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) (η₀ : EuclideanSpace ℝ S) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (markovFlow a η₀) 0 T :=
  (vecMulCLM η₀).lipschitzWith.comp_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_markovEvolution ha le_rfl hT)

/-- Forward Kolmogorov integral equation for `Matrix.markovFlow`. -/
theorem markovFlow_eq_add_integral {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    (η₀ : EuclideanSpace ℝ S) {t : ℝ} (ht : 0 ≤ t) :
    markovFlow a η₀ t = η₀ + ∫ u in (0 : ℝ)..t, WithLp.toLp 2 (fun i ↦
      (∑ j ∈ Finset.univ.erase i, markovFlow a η₀ u j * a u j i) -
        markovFlow a η₀ u i * ∑ j ∈ Finset.univ.erase i, a u i j) := by
  have h1 := congrArg (vecMulCLM η₀) (markovEvolution_eq_one_add_integral ha le_rfl ht)
  rw [map_add, ← (vecMulCLM η₀).intervalIntegral_comp_comm
    (iint_of_Icc le_rfl ht le_rfl (integrableOn_markovEvolution_mul ha le_rfl ht))] at h1
  have hzero : vecMulCLM η₀ 1 = η₀ := by
    ext j
    change ∑ i, η₀ i * (1 : Matrix S S ℝ) i j = η₀ j
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  rw [hzero] at h1; refine h1.trans ?_; congr 1
  exact intervalIntegral.integral_congr fun u hu ↦ vecMulCLM_mul_eq ha η₀ (uIcc_of_le ht ▸ hu).1

/-- Almost-everywhere forward Kolmogorov ODE for `Matrix.markovFlow` on `[0, T]`. -/
theorem ae_hasDerivAt_markovFlow {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    (η₀ : EuclideanSpace ℝ S) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (markovFlow a η₀)
      (WithLp.toLp 2 (fun i ↦
        (∑ j ∈ Finset.univ.erase i, markovFlow a η₀ t j * a t j i) -
          markovFlow a η₀ t i * ∑ j ∈ Finset.univ.erase i, a t i j)) t := by
  filter_upwards [ae_hasDerivAt_markovEvolution ha le_rfl hT,
    ae_restrict_mem measurableSet_Icc] with t hdt ht
  exact ((vecMulCLM η₀).hasFDerivAt.comp_hasDerivAt t hdt).congr_deriv
    (vecMulCLM_mul_eq ha η₀ ht.1)

/-- Uniqueness of absolutely continuous solutions to the forward Kolmogorov ODE on `[0, T]`. -/
theorem eqOn_markovFlow_of_ac {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {η₀ : EuclideanSpace ℝ S} {η : ℝ → EuclideanSpace ℝ S} {T : ℝ} (hT : 0 ≤ T)
    (hη_ac : AbsolutelyContinuousOnInterval η 0 T) (hη0 : η 0 = η₀)
    (hη_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt η (WithLp.toLp 2 (fun i ↦ ∑ j, η t j * a t j i)) t) :
    EqOn η (markovFlow a η₀) (Icc 0 T) := by
  have hf : ODE.IsCaratheodoryLipschitzOn
      (fun t (v : EuclideanSpace ℝ S) ↦ WithLp.toLp 2 (fun i ↦ ∑ j, v j * a t j i)) 0 T
      (fun t ↦ (Fintype.card S : ℝ) * totalOffDiagRate (a t)) := by
    refine ⟨hT, (ha.integrableOn_totalOffDiagRate hT).const_mul _, ?_, fun v ↦
      (vecMulCLM v).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_matrix ha.measurable), by simp, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (Nat.cast_nonneg _)
        (totalOffDiagRate_nonneg (ha.isMarkovGenerator ht.1).isMetzler)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht v w
      have hQ := ha.isMarkovGenerator ht.1
      rw [show WithLp.toLp 2 (fun i ↦ ∑ j, v j * a t j i) -
            WithLp.toLp 2 (fun i ↦ ∑ j, w j * a t j i) =
            WithLp.toLp 2 (fun i ↦ ∑ j, (v - w) j * a t j i) by
          ext i; simp only [PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]]
      refine nonneg_le_nonneg_of_sq_le_sq
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (totalOffDiagRate_nonneg hQ.isMetzler))
          (norm_nonneg _)) ?_
      rw [← sq, ← sq, EuclideanSpace.real_norm_sq_eq]
      have hterm (i : S) : (∑ j, (v - w) j * a t j i) ^ 2 ≤
          (Fintype.card S : ℝ) * (totalOffDiagRate (a t)) ^ 2 * ‖v - w‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (v - w) j) (fun j ↦ a t j i)
        rw [← EuclideanSpace.real_norm_sq_eq] at hcs
        have hQsq : ∑ j, a t j i ^ 2 ≤ (Fintype.card S : ℝ) * (totalOffDiagRate (a t)) ^ 2 := by
          calc ∑ j, a t j i ^ 2 ≤ ∑ _j : S, (totalOffDiagRate (a t)) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_totalOffDiagRate hQ j i) 2
            _ = (Fintype.card S : ℝ) * (totalOffDiagRate (a t)) ^ 2 := by simp
        linarith [hcs.trans (mul_le_mul_of_nonneg_left hQsq (sq_nonneg _))]
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  have hη_cont : ContinuousOn η (Icc 0 T) := by simpa only [uIcc_of_le hT] using hη_ac.continuousOn
  have hη_sol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (hf.integrableOn_comp hη_cont)).mp ⟨hη_ac, hη_deriv⟩
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := η₀) hη_cont
    (fun t ht ↦ by rw [← hη0]; exact hη_sol t ht)).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := η₀)
      (continuousOn_markovFlow ha η₀ hT) fun t ht ↦ by
        rw [markovFlow_eq_add_integral ha η₀ ht.1]; congr 1
        exact intervalIntegral.integral_congr fun u hu ↦ by
          ext i
          exact (flow_rhs_eq_offDiag (ha.isMarkovGenerator (uIcc_of_le ht.1 ▸ hu).1) _ i).symm).symm

/-- **Simplex invariance** for `Matrix.markovFlow`. -/
theorem markovFlow_mem_simplex {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ markovFlow a η₀ t i) ∧ ∑ i, markovFlow a η₀ t i = 1 := by
  have hstoc := isStochasticMatrix_markovEvolution ha le_rfl ht
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη₀.1 i) (hstoc.nonneg i j), ?_⟩
  calc ∑ j, markovFlow a η₀ t j
    _ = ∑ i, η₀ i * ∑ j, markovEvolution a 0 t i j := by
        simp only [markovFlow_apply, Finset.mul_sum]; exact Finset.sum_comm
    _ = 1 := by simp [hstoc.row_sum, hη₀.2]

/-- **Strict interior preservation** for `Matrix.markovFlow`. -/
theorem markovFlow_coord_ge_exp {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {η₀ : EuclideanSpace ℝ S} (hη₀ : ∀ k, 0 ≤ η₀ k) {t : ℝ} (ht : 0 ≤ t) (i : S) :
    η₀ i * Real.exp (-∫ u in (0 : ℝ)..t, ∑ j ∈ Finset.univ.erase i, a u i j) ≤
      markovFlow a η₀ t i :=
  (mul_le_mul_of_nonneg_left (markovEvolution_diag_ge_exp ha le_rfl ht i) (hη₀ i)).trans
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hη₀ k)
      ((isStochasticMatrix_markovEvolution ha le_rfl ht).nonneg k i)) (Finset.mem_univ i))

/-- Time-shift splicing for `Matrix.markovFlow`. -/
theorem markovFlow_shiftGenerator {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    (η₀ : EuclideanSpace ℝ S) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    markovFlow (shiftGenerator a h) (markovFlow a η₀ h) t = markovFlow a η₀ (h + t) := by
  ext j
  rw [markovFlow_apply, markovFlow_apply, markovEvolution_shiftGenerator ha hh le_rfl ht, add_zero,
    ← markovEvolution_comp ha le_rfl hh (by linarith)]
  simp only [markovFlow_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Concatenation splicing for `Matrix.markovFlow`. -/
theorem markovFlow_concatGenerator {a b : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) (hb : IsLocallyIntegrableGenerator b)
    (η₀ : EuclideanSpace ℝ S) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    markovFlow (concatGenerator a b h) η₀ t =
      if t ≤ h then markovFlow a η₀ t else markovFlow b (markovFlow a η₀ h) (t - h) := by
  split_ifs with hth
  · ext j; simp only [markovFlow_apply, markovEvolution_concatGenerator_le ha hb le_rfl ht hth]
  · have hht : h ≤ t := le_of_not_ge hth; ext j
    rw [markovFlow_apply, markovFlow_apply, ← markovEvolution_comp (ha.concatGenerator hb h)
      le_rfl hh hht, markovEvolution_concatGenerator_le ha hb le_rfl hh le_rfl,
      markovEvolution_concatGenerator_ge ha hb hh le_rfl hht, sub_self]
    simp only [markovFlow_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- **Relative perturbation domination** for `Matrix.markovFlow`. -/
theorem abs_markovFlow_le_mul_markovFlow {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {η₀ h : EuclideanSpace ℝ S} {θ : ℝ}
    (hdom : ∀ k, |h k| ≤ θ * η₀ k) {t : ℝ} (ht : 0 ≤ t) (i : S) :
    |markovFlow a h t i| ≤ θ * markovFlow a η₀ t i := by
  have hstoc := isStochasticMatrix_markovEvolution ha le_rfl ht
  calc |markovFlow a h t i|
    _ ≤ ∑ k, |h k * markovEvolution a 0 t k i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |h k| * markovEvolution a 0 t k i := Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (hstoc.nonneg k i)]
    _ ≤ ∑ k, (θ * η₀ k) * markovEvolution a 0 t k i := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hdom k) (hstoc.nonneg k i)
    _ = θ * markovFlow a η₀ t i := by simp only [markovFlow_apply, Finset.mul_sum, mul_assoc]

/-- **`L¹` contraction** for controlled Markov probability flows. -/
theorem sum_abs_markovFlow_le {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    (h : EuclideanSpace ℝ S) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, |markovFlow a h t j| ≤ ∑ i, |h i| := by
  simpa only [markovFlow_apply, Matrix.vecMul, dotProduct] using
    sum_abs_vecMul_le_of_isStochasticMatrix (isStochasticMatrix_markovEvolution ha le_rfl ht)
      (fun i ↦ h i)

end MarkovFlow

/-! ### 4. Autonomous Lipschitz nonlinear Kolmogorov ODE on the simplex -/

section NonlinearMarkovFlow
variable {S : Type*} [Fintype S]

/-- The nonlinear Kolmogorov drift `η ↦ η ᵥ* G(η)` on `EuclideanSpace ℝ S`. -/
@[expose] def kolmogorovDrift (G : EuclideanSpace ℝ S → Matrix S S ℝ) (η : EuclideanSpace ℝ S) :
    EuclideanSpace ℝ S := WithLp.toLp 2 (fun i ↦ ∑ j, η j * G η j i)

theorem kolmogorovDrift_def (G : EuclideanSpace ℝ S → Matrix S S ℝ) (η : EuclideanSpace ℝ S) :
    kolmogorovDrift G η = WithLp.toLp 2 (fun i ↦ ∑ j, η j * G η j i) := rfl

@[simp, grind =] theorem kolmogorovDrift_apply (G : EuclideanSpace ℝ S → Matrix S S ℝ)
    (η : EuclideanSpace ℝ S) (i : S) : kolmogorovDrift G η i = ∑ j, η j * G η j i := rfl

/-- Off-diagonal balance formula for `Matrix.kolmogorovDrift` when `G η` is a Markov generator. -/
theorem kolmogorovDrift_apply_eq_offDiag [DecidableEq S] {G : EuclideanSpace ℝ S → Matrix S S ℝ}
    {η : EuclideanSpace ℝ S} (hG : (G η).IsMarkovGenerator) (i : S) :
    kolmogorovDrift G η i =
      (∑ j ∈ Finset.univ.erase i, η j * G η j i) -
        η i * ∑ j ∈ Finset.univ.erase i, G η i j := flow_rhs_eq_offDiag hG η i

private abbrev simplexSet (S' : Type*) [Fintype S'] : Set (EuclideanSpace ℝ S') :=
  {η : EuclideanSpace ℝ S' | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1}

private lemma nonempty_simplexSet [Nonempty S] : (simplexSet S).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0),
    fun i ↦ by dsimp only [PiLp.toLp_apply]; split_ifs <;> norm_num, by simp⟩

private lemma isClosed_simplexSet : IsClosed (simplexSet S) := by
  have h1 : IsClosed {η : EuclideanSpace ℝ S | ∀ i, 0 ≤ η i} := by
    rw [show {η : EuclideanSpace ℝ S | ∀ i, 0 ≤ η i} =
      ⋂ i : S, (fun η : EuclideanSpace ℝ S ↦ η i) ⁻¹' Ici 0 by ext η; simp]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (EuclideanSpace.proj i).continuous
  exact h1.inter (isClosed_singleton.preimage
    (continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous))

private lemma convex_simplexSet : Convex ℝ (simplexSet S) := fun x hx y hy a b ha hb hab ↦
  ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]⟩

private noncomputable def simplexProj [Nonempty S] (x : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  (exists_norm_eq_iInf_of_complete_convex (nonempty_simplexSet (S := S))
    isClosed_simplexSet.isComplete convex_simplexSet x).choose

private lemma simplexProj_mem [Nonempty S] (x : EuclideanSpace ℝ S) :
    simplexProj x ∈ simplexSet S :=
  (exists_norm_eq_iInf_of_complete_convex (nonempty_simplexSet (S := S))
    isClosed_simplexSet.isComplete convex_simplexSet x).choose_spec.1

private lemma simplexProj_inner_le [Nonempty S] (x : EuclideanSpace ℝ S)
    {w : EuclideanSpace ℝ S} (hw : w ∈ simplexSet S) :
    inner ℝ (x - simplexProj x) (w - simplexProj x) ≤ 0 :=
  ((norm_eq_iInf_iff_real_inner_le_zero convex_simplexSet (simplexProj_mem x)).mp
    (exists_norm_eq_iInf_of_complete_convex (nonempty_simplexSet (S := S))
      isClosed_simplexSet.isComplete convex_simplexSet x).choose_spec.2) w hw

private lemma simplexProj_eq_self [Nonempty S] {x : EuclideanSpace ℝ S} (hx : x ∈ simplexSet S) :
    simplexProj x = x := by
  have h := simplexProj_inner_le x hx; rw [real_inner_self_eq_norm_sq] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - simplexProj x)]))).symm

private lemma lipschitzWith_extendedDrift [Nonempty S] {G : EuclideanSpace ℝ S → Matrix S S ℝ}
    {L : ℝ≥0} (hL : LipschitzOnWith L (kolmogorovDrift G) (simplexSet S)) :
    LipschitzWith L (fun η ↦ kolmogorovDrift G (simplexProj η)) := by
  have hproj : LipschitzWith 1 (simplexProj (S := S)) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := simplexProj_inner_le x (simplexProj_mem y)
    have h2 := simplexProj_inner_le y (simplexProj_mem x)
    have hsq : ‖simplexProj x - simplexProj y‖ ^ 2 ≤
        ‖x - y‖ * ‖simplexProj x - simplexProj y‖ := by
      have h1' : -inner ℝ (x - simplexProj x) (simplexProj x - simplexProj y) ≤ 0 := by
        rw [show simplexProj y - simplexProj x = -(simplexProj x - simplexProj y) by abel,
          inner_neg_right] at h1; exact h1
      have hinner : inner ℝ (simplexProj x - simplexProj y) (simplexProj x - simplexProj y) ≤
          inner ℝ (x - y) (simplexProj x - simplexProj y) := by
        have hsub : 0 ≤ inner ℝ ((x - y) - (simplexProj x - simplexProj y))
            (simplexProj x - simplexProj y) := by
          rw [show (x - y) - (simplexProj x - simplexProj y) =
            (x - simplexProj x) - (y - simplexProj y) by abel, inner_sub_left]; linarith
        rw [inner_sub_left] at hsub; linarith
      rw [real_inner_self_eq_norm_sq] at hinner; exact hinner.trans (real_inner_le_norm _ _)
    by_cases h0 : ‖simplexProj x - simplexProj y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  exact LipschitzWith.of_dist_le_mul fun x y ↦
    (hL.dist_le_mul _ (simplexProj_mem x) _ (simplexProj_mem y)).trans <| by
      gcongr; simpa only [NNReal.coe_one, one_mul] using hproj.dist_le_mul x y

private lemma kolmogorovDrift_mem_tangentConeAt {G : EuclideanSpace ℝ S → Matrix S S ℝ}
    {η : EuclideanSpace ℝ S} (hη : η ∈ simplexSet S) (hG : (G η).IsMarkovGenerator) :
    kolmogorovDrift G η ∈ tangentConeAt ℝ≥0 (simplexSet S) η := by
  classical
  set Λ : ℝ := totalOffDiagRate (G η) + 1
  have hΛ : 0 < Λ := by linarith [totalOffDiagRate_nonneg hG.isMetzler]
  have hy : η + Λ⁻¹ • kolmogorovDrift G η ∈ simplexSet S := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        kolmogorovDrift_apply_eq_offDiag hG i, ← departureRate_def]
      have hdiv : Λ⁻¹ * departureRate (G η) i ≤ 1 := by
        rw [inv_mul_le_iff₀ hΛ, mul_one]
        exact (departureRate_le_totalOffDiagRate hG.isMetzler i).trans (by linarith)
      have h1 : 0 ≤ η i * (1 - Λ⁻¹ * departureRate (G η) i) := mul_nonneg (hη.1 i) (by linarith)
      have h2 : 0 ≤ Λ⁻¹ * ∑ j ∈ Finset.univ.erase i, η j * G η j i :=
        mul_nonneg (inv_nonneg.mpr hΛ.le) (Finset.sum_nonneg fun j hj ↦
          mul_nonneg (hη.1 j) (hG.offDiag (Finset.ne_of_mem_erase hj)))
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hη.2]
      have hsum0 : ∑ i, kolmogorovDrift G η i = 0 := by
        calc ∑ i, ∑ j, η j * G η j i = ∑ j, η j * ∑ i, G η j i := by
              simp only [Finset.mul_sum]; exact Finset.sum_comm
          _ = 0 := by simp [hG.row_sum]
      rw [hsum0, mul_zero, add_zero]
  have hsub : Λ⁻¹ • kolmogorovDrift G η ∈ tangentConeAt ℝ≥0 (simplexSet S) η := by
    simpa only [add_sub_cancel_left] using
      ODE.sub_mem_tangentConeAt_of_convex convex_simplexSet hη hy
  let cΛ : ℝ≥0 := ⟨Λ, hΛ.le⟩
  have hsmul := ODE.smul_mem_tangentConeAt hsub cΛ
  have heq : cΛ • (Λ⁻¹ • kolmogorovDrift G η) = kolmogorovDrift G η := by
    change Λ • (Λ⁻¹ • kolmogorovDrift G η) = kolmogorovDrift G η
    rw [smul_smul, mul_inv_cancel₀ hΛ.ne', one_smul]
  rwa [heq] at hsmul

/-- The global `C¹` solution `t ↦ η(t)` of `η'(t) = kolmogorovDrift G (η(t))`, `η(0) = η₀`,
constructed via nearest-point simplex projection and `ODE.globalSolution`. -/
noncomputable def nonlinearMarkovFlow (G : EuclideanSpace ℝ S → Matrix S S ℝ)
    (η₀ : EuclideanSpace ℝ S) (t : ℝ) : EuclideanSpace ℝ S := by
  classical
  exact if h : Nonempty S ∧ ∃ L : ℝ≥0, LipschitzOnWith L (kolmogorovDrift G) (simplexSet S) then
    let _ : Nonempty S := h.1
    ODE.globalSolution (fun η ↦ kolmogorovDrift G (simplexProj η))
      (lipschitzWith_extendedDrift h.2.choose_spec) η₀ t else η₀

@[simp, grind =] theorem nonlinearMarkovFlow_zero (G : EuclideanSpace ℝ S → Matrix S S ℝ)
    (η₀ : EuclideanSpace ℝ S) : nonlinearMarkovFlow G η₀ 0 = η₀ := by
  unfold nonlinearMarkovFlow; split_ifs with h
  · exact ODE.globalSolution_zero _ _ η₀
  · rfl

private lemma nonempty_of_mem_simplex {η₀ : EuclideanSpace ℝ S}
    (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1) : Nonempty S := by
  by_contra h; have : IsEmpty S := not_nonempty_iff.mp h; simpa using hη₀.2

private lemma nonlinearMarkovFlow_eq_globalSolution [Nonempty S]
    {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L (kolmogorovDrift G) (simplexSet S)) (η₀ : EuclideanSpace ℝ S) :
    nonlinearMarkovFlow G η₀ =
      ODE.globalSolution (fun η ↦ kolmogorovDrift G (simplexProj η))
        (lipschitzWith_extendedDrift hL) η₀ := by
  funext t; unfold nonlinearMarkovFlow
  rw [dite_eq_left ⟨‹Nonempty S›, ⟨L, hL⟩⟩]
  exact congrFun (ODE.globalSolution_congr _ _ _ η₀) t

/-- **Simplex viability**: `nonlinearMarkovFlow G η₀ t` stays in the simplex for all `t ≥ 0`. -/
theorem nonlinearMarkovFlow_mem_simplex {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ nonlinearMarkovFlow G η₀ t i) ∧ ∑ i, nonlinearMarkovFlow G η₀ t i = 1 := by
  have : Nonempty S := nonempty_of_mem_simplex hη₀
  rw [nonlinearMarkovFlow_eq_globalSolution hL η₀]
  have hv := lipschitzWith_extendedDrift hL
  exact ODE.nagumo_viability isClosed_simplexSet hv
    (fun x hx ↦ by
      rw [simplexProj_eq_self hx]; exact kolmogorovDrift_mem_tangentConeAt hx (hG x hx))
    (by simpa [ODE.globalSolution_zero] using hη₀)
    (fun s _ ↦ ODE.hasDerivAt_globalSolution _ hv η₀ s) t ⟨ht, le_rfl⟩

/-- **`C¹` ODE solution on `[0, ∞)`** for `Matrix.nonlinearMarkovFlow`. -/
theorem hasDerivAt_nonlinearMarkovFlow {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (nonlinearMarkovFlow G η₀) (kolmogorovDrift G (nonlinearMarkovFlow G η₀ t)) t := by
  have : Nonempty S := nonempty_of_mem_simplex hη₀
  have hd := ODE.hasDerivAt_globalSolution (fun η ↦ kolmogorovDrift G (simplexProj η))
    (lipschitzWith_extendedDrift hL) η₀ t
  rw [← nonlinearMarkovFlow_eq_globalSolution hL η₀] at hd
  rwa [simplexProj_eq_self (nonlinearMarkovFlow_mem_simplex hG hL hη₀ ht)] at hd

/-- Integral equation for `Matrix.nonlinearMarkovFlow` on `[0, ∞)`. -/
theorem nonlinearMarkovFlow_eq_add_integral {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearMarkovFlow G η₀ t =
      η₀ + ∫ s in (0 : ℝ)..t, kolmogorovDrift G (nonlinearMarkovFlow G η₀ s) := by
  have : Nonempty S := nonempty_of_mem_simplex hη₀
  have hint := ODE.globalSolution_eq_integral (fun η ↦ kolmogorovDrift G (simplexProj η))
    (lipschitzWith_extendedDrift hL) η₀ t
  rw [← nonlinearMarkovFlow_eq_globalSolution hL η₀] at hint; rw [hint]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [simplexProj_eq_self (nonlinearMarkovFlow_mem_simplex hG hL hη₀ (uIcc_of_le ht ▸ hs).1)]

/-- Uniqueness of continuous simplex solutions to the nonlinear Kolmogorov integral equation. -/
theorem eqOn_nonlinearMarkovFlow_of_eq_integral {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1)
    {ζ : ℝ → EuclideanSpace ℝ S} {T : ℝ} (hT : 0 ≤ T)
    (hζ_cont : ContinuousOn ζ (Icc 0 T))
    (hζ_mem : ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ ζ t i) ∧ ∑ i, ζ t i = 1)
    (hζ_sol : ∀ t ∈ Icc 0 T, ζ t = η₀ + ∫ s in (0 : ℝ)..t, kolmogorovDrift G (ζ s)) :
    EqOn ζ (nonlinearMarkovFlow G η₀) (Icc 0 T) := by
  have : Nonempty S := nonempty_of_mem_simplex hη₀
  have hv := lipschitzWith_extendedDrift hL
  have hcar : ODE.IsCaratheodoryLipschitzOn
      (fun _ (η : EuclideanSpace ℝ S) ↦ kolmogorovDrift G (simplexProj η)) 0 T
      (fun _ ↦ (L : ℝ)) :=
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ L.coe_nonneg, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ x y ↦ by simpa only [dist_eq_norm] using hv.dist_le_mul x y⟩
  refine (hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hζ_cont fun t ht ↦ by
    rw [hζ_sol t ht]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [simplexProj_eq_self (hζ_mem s (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)))]).trans
    (hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
      (by rw [nonlinearMarkovFlow_eq_globalSolution hL η₀]
          exact (ODE.continuous_globalSolution_apply _ hv η₀).continuousOn)
      fun t ht ↦ by
        rw [nonlinearMarkovFlow_eq_add_integral hG hL hη₀ ht.1]; congr 1
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [simplexProj_eq_self
            (nonlinearMarkovFlow_mem_simplex hG hL hη₀ (uIcc_of_le ht.1 ▸ hs).1)]).symm

/-- Uniqueness of differentiable simplex solutions to the nonlinear Kolmogorov ODE on `[0, ∞)`. -/
theorem eq_nonlinearMarkovFlow_of_hasDerivAt {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1)
    {ζ : ℝ → EuclideanSpace ℝ S} (hζ0 : ζ 0 = η₀)
    (hζ_mem : ∀ t, 0 ≤ t → (∀ i, 0 ≤ ζ t i) ∧ ∑ i, ζ t i = 1)
    (hζ_deriv : ∀ t, 0 ≤ t → HasDerivAt ζ (kolmogorovDrift G (ζ t)) t)
    {t : ℝ} (ht : 0 ≤ t) : ζ t = nonlinearMarkovFlow G η₀ t := by
  have hζ_cont : ContinuousOn ζ (Icc 0 t) := fun s hs ↦
    (hζ_deriv s hs.1).continuousAt.continuousWithinAt
  exact eqOn_nonlinearMarkovFlow_of_eq_integral hG hL hη₀ ht hζ_cont (fun s hs ↦ hζ_mem s hs.1)
    (fun r hr ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hζ_deriv s (uIcc_of_le hr.1 ▸ hs).1)
        ((hL.continuousOn.comp (hζ_cont.mono (Icc_subset_Icc_right hr.2))
          fun s hs ↦ hζ_mem s hs.1).intervalIntegrable_of_Icc hr.1)
      rw [hftc, hζ0]; abel) ⟨ht, le_rfl⟩

/-- **Strict interior exponential lower bound** for `Matrix.nonlinearMarkovFlow`. -/
theorem nonlinearMarkovFlow_coord_ge_exp {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀ : (∀ i, 0 ≤ η₀ i) ∧ ∑ i, η₀ i = 1)
    {M : ℝ} (hM : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → ∀ i, ∀ j, j ≠ i → G η i j ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (i : S) :
    η₀ i * Real.exp (-((Fintype.card S - 1 : ℕ) : ℝ) * M * t) ≤
      nonlinearMarkovFlow G η₀ t i := by
  classical
  let c : ℝ := ((Fintype.card S - 1 : ℕ) : ℝ) * M
  let ψ : ℝ → ℝ := fun s ↦ nonlinearMarkovFlow G η₀ s i * Real.exp (c * s)
  have hψ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivAt ψ ((kolmogorovDrift G (nonlinearMarkovFlow G η₀ s) i +
        c * nonlinearMarkovFlow G η₀ s i) * Real.exp (c * s)) s := fun s hs ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_nonlinearMarkovFlow hG hL hη₀ hs.1)).mul
      (((by simpa only [mul_one] using (hasDerivAt_id' s).const_mul c :
        HasDerivAt (fun r : ℝ ↦ c * r) c s).exp).congr_deriv (mul_comm _ _))).congr_deriv (by
          change kolmogorovDrift G (nonlinearMarkovFlow G η₀ s) i * Real.exp (c * s) +
            nonlinearMarkovFlow G η₀ s i * (c * Real.exp (c * s)) = _; ring)
  have hmono : MonotoneOn ψ (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' : s ∈ Icc 0 t := interior_subset hs
        rw [(hψ_deriv s hs').deriv]; refine mul_nonneg ?_ (Real.exp_pos _).le
        have hmem := nonlinearMarkovFlow_mem_simplex hG hL hη₀ hs'.1
        have hGs := hG _ hmem; rw [kolmogorovDrift_apply_eq_offDiag hGs i]
        have hdep : ∑ j ∈ Finset.univ.erase i, G (nonlinearMarkovFlow G η₀ s) i j ≤ c :=
          (Finset.sum_le_sum fun j hj ↦ hM _ hmem i j (Finset.ne_of_mem_erase hj)).trans_eq
            (by simp [c, Finset.card_erase_of_mem (Finset.mem_univ i)])
        have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i,
            nonlinearMarkovFlow G η₀ s j * G (nonlinearMarkovFlow G η₀ s) j i :=
          Finset.sum_nonneg fun j hj ↦
            mul_nonneg (hmem.1 j) (hGs.offDiag (Finset.ne_of_mem_erase hj))
        have h2 : 0 ≤ nonlinearMarkovFlow G η₀ s i *
            (c - ∑ j ∈ Finset.univ.erase i, G (nonlinearMarkovFlow G η₀ s) i j) :=
          mul_nonneg (hmem.1 i) (sub_nonneg.mpr hdep)
        linarith
  have hle : η₀ i ≤ nonlinearMarkovFlow G η₀ t i * Real.exp (c * t) := by
    simpa only [ψ, nonlinearMarkovFlow_zero, mul_zero, Real.exp_zero, mul_one] using
      hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  calc η₀ i * Real.exp (-((Fintype.card S - 1 : ℕ) : ℝ) * M * t)
    _ = η₀ i * Real.exp (-(c * t)) := by congr 2; dsimp only [c]; ring
    _ ≤ (nonlinearMarkovFlow G η₀ t i * Real.exp (c * t)) * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = nonlinearMarkovFlow G η₀ t i := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Strict interior positivity preservation for `Matrix.nonlinearMarkovFlow`. -/
theorem nonlinearMarkovFlow_coord_pos {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {η₀ : EuclideanSpace ℝ S} (hη₀_pos : ∀ i, 0 < η₀ i) (hη₀_sum : ∑ i, η₀ i = 1)
    {M : ℝ} (hM : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → ∀ i, ∀ j, j ≠ i → G η i j ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (i : S) : 0 < nonlinearMarkovFlow G η₀ t i :=
  lt_of_lt_of_le (mul_pos (hη₀_pos i) (Real.exp_pos _))
    (nonlinearMarkovFlow_coord_ge_exp hG hL ⟨fun j ↦ (hη₀_pos j).le, hη₀_sum⟩ hM ht i)

/-- **`L¹` Grönwall stability bound** comparing any absolutely continuous simplex curve `η` to
`nonlinearMarkovFlow G ζ₀`. -/
theorem l1_dist_le_exp_mul_integral_residual {G : EuclideanSpace ℝ S → Matrix S S ℝ} {L : ℝ≥0}
    (hG : ∀ η, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 → (G η).IsMarkovGenerator)
    (hL : LipschitzOnWith L (kolmogorovDrift G)
      {η : EuclideanSpace ℝ S | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1})
    {K : ℝ} (hK : 0 ≤ K)
    (hLip1 : ∀ x, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 → ∀ y, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 →
      ∑ i, |kolmogorovDrift G x i - kolmogorovDrift G y i| ≤ K * ∑ i, |x i - y i|)
    {ζ₀ : EuclideanSpace ℝ S} (hζ₀ : (∀ i, 0 ≤ ζ₀ i) ∧ ∑ i, ζ₀ i = 1)
    {η η' : ℝ → EuclideanSpace ℝ S} {T : ℝ} (hT : 0 ≤ T)
    (hη_ac : AbsolutelyContinuousOnInterval η 0 T) (hη'_int : IntegrableOn η' (Icc 0 T))
    (hη_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt η (η' s) s)
    (hη_mem : ∀ s ∈ Icc 0 T, (∀ i, 0 ≤ η s i) ∧ ∑ i, η s i = 1) :
    ∀ t ∈ Icc 0 T,
      ∑ i, |η t i - nonlinearMarkovFlow G ζ₀ t i| ≤
        (∑ i, |η 0 i - ζ₀ i| +
          ∫ s in (0 : ℝ)..t, ∑ i, |η' s i - kolmogorovDrift G (η s) i|) *
            Real.exp (K * t) := by
  intro t ht
  let ζ := nonlinearMarkovFlow G ζ₀
  have hη_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hη'_int).mp ⟨hη_ac, hη_deriv⟩
  have hη_cont : ContinuousOn η (Icc 0 T) := by simpa only [uIcc_of_le hT] using hη_ac.continuousOn
  have hζ_cont : ContinuousOn ζ (Icc 0 T) := fun s hs ↦
    (hasDerivAt_nonlinearMarkovFlow hG hL hζ₀ hs.1).continuousAt.continuousWithinAt
  have hdrift_ζ_int : IntegrableOn (fun s ↦ kolmogorovDrift G (ζ s)) (Icc 0 T) :=
    (hL.continuousOn.comp hζ_cont fun s hs ↦
      nonlinearMarkovFlow_mem_simplex hG hL hζ₀ hs.1).integrableOn_Icc
  have hres_int : IntegrableOn (fun s ↦ ∑ i, |η' s i - kolmogorovDrift G (η s) i|) (Icc 0 T) :=
    integrable_finsetSum _ fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hη'_int).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hL.continuousOn.comp hη_cont hη_mem) |>.integrableOn_Icc)).norm
  let u : ℝ → ℝ := fun r ↦ ∑ i, |η r i - ζ r i|
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    continuousOn_finsetSum _ fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hη_cont.mono (Icc_subset_Icc_right ht.2))).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hζ_cont.mono (Icc_subset_Icc_right ht.2)))).abs
  let C : ℝ := ∑ i, |η 0 i - ζ₀ i| + ∫ s in (0 : ℝ)..t, ∑ i, |η' s i - kolmogorovDrift G (η s) i|
  have hgr : ∀ r ∈ Icc 0 t, u r ≤ C + ∫ s in (0 : ℝ)..r, K * u s := fun r hr ↦ by
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hηi_i (i : S) : IntervalIntegrable (fun s ↦ η' s i) volume 0 r :=
      iint_of_Icc le_rfl hr.1 hrT.2 ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hη'_int)
    have hζi_i (i : S) : IntervalIntegrable (fun s ↦ kolmogorovDrift G (ζ s) i) volume 0 r :=
      iint_of_Icc le_rfl hr.1 hrT.2 ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hdrift_ζ_int)
    have hdiff_i (i : S) : IntervalIntegrable (fun s ↦ |η' s i - kolmogorovDrift G (ζ s) i|)
        volume 0 r := ((hηi_i i).sub (hζi_i i)).norm
    have hcoord (i : S) : |η r i - ζ r i| ≤
        |η 0 i - ζ₀ i| + ∫ s in (0 : ℝ)..r, |η' s i - kolmogorovDrift G (ζ s) i| := by
      have h1 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (hη_eq r hrT)
      have h2 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
        (nonlinearMarkovFlow_eq_add_integral hG hL hζ₀ hr.1)
      rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
        (iint_of_Icc le_rfl hr.1 hrT.2 hη'_int)] at h1
      rw [map_add, ← (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
        (iint_of_Icc le_rfl hr.1 hrT.2 hdrift_ζ_int)] at h2
      have hsub : η r i - ζ r i =
          (η 0 i - ζ₀ i) + ∫ s in (0 : ℝ)..r, (η' s i - kolmogorovDrift G (ζ s) i) := by
        change η r i = η 0 i + ∫ s in (0 : ℝ)..r, η' s i at h1
        change ζ r i = ζ₀ i + ∫ s in (0 : ℝ)..r, kolmogorovDrift G (ζ s) i at h2
        rw [h1, h2, intervalIntegral.integral_sub (hηi_i i) (hζi_i i)]; ring
      rw [hsub]
      have hni := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun s ↦ η' s i - kolmogorovDrift G (ζ s) i) hr.1
      simp only [Real.norm_eq_abs] at hni; exact (abs_add_le _ _).trans (by linarith)
    have hres_r := iint_of_Icc le_rfl hr.1 hrT.2 hres_int
    have hKu_r : IntervalIntegrable (fun s ↦ K * u s) volume 0 r :=
      (continuousOn_const.mul (hu_cont.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc
        hr.1
    have hmono_int : (∫ s in (0 : ℝ)..r, ∑ i, |η' s i - kolmogorovDrift G (ζ s) i|) ≤
        (∫ s in (0 : ℝ)..r, ∑ i, |η' s i - kolmogorovDrift G (η s) i|) +
          ∫ s in (0 : ℝ)..r, K * u s := by
      rw [← intervalIntegral.integral_add hres_r hKu_r]
      refine intervalIntegral.integral_mono_on hr.1
        (by convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hdiff_i i; simp)
        (hres_r.add hKu_r) fun s hs ↦ ?_
      calc ∑ i, |η' s i - kolmogorovDrift G (ζ s) i|
        _ ≤ (∑ i, |η' s i - kolmogorovDrift G (η s) i|) +
              ∑ i, |kolmogorovDrift G (η s) i - kolmogorovDrift G (ζ s) i| := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _
        _ ≤ (∑ i, |η' s i - kolmogorovDrift G (η s) i|) + K * u s :=
            add_le_add_right (hLip1 _ (hη_mem s ⟨hs.1, hs.2.trans hrT.2⟩) _
              (nonlinearMarkovFlow_mem_simplex hG hL hζ₀ hs.1)) _
    have hres_le : (∫ s in (0 : ℝ)..r, ∑ i, |η' s i - kolmogorovDrift G (η s) i|) ≤
        ∫ s in (0 : ℝ)..t, ∑ i, |η' s i - kolmogorovDrift G (η s) i| :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (iint_of_Icc le_rfl ht.1 ht.2 hres_int)
    calc u r
      _ ≤ (∑ i, |η 0 i - ζ₀ i|) +
            ∫ s in (0 : ℝ)..r, ∑ i, |η' s i - kolmogorovDrift G (ζ s) i| := by
          rw [intervalIntegral.integral_finsetSum fun i _ ↦ hdiff_i i, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ hcoord i
      _ ≤ C + ∫ s in (0 : ℝ)..r, K * u s := by dsimp only [C]; linarith
  simpa only [u, C, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t K] using
    ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hK)
      hgr t ⟨ht.1, le_rfl⟩

end NonlinearMarkovFlow

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- The total off-diagonal rate of `Matrix.flipGeneratorFinTwo` is `2`. -/
theorem totalOffDiagRate_flipGeneratorFinTwo : totalOffDiagRate flipGeneratorFinTwo = 2 := by
  rw [totalOffDiagRate_eq_sum_departureRate, Fin.sum_univ_two,
    departureRate_flipGeneratorFinTwo 0, departureRate_flipGeneratorFinTwo 1]; norm_num

/-- Positive witness: the constant two-state flip generator is a locally integrable generator. -/
theorem isLocallyIntegrableGenerator_flipGeneratorFinTwo :
    IsLocallyIntegrableGenerator (fun _ : ℝ ↦ flipGeneratorFinTwo) :=
  isLocallyIntegrableGenerator_const isMarkovGenerator_flipGeneratorFinTwo

/-- Explicit evolution of the constant two-state flip generator. -/
theorem markovEvolution_flipGeneratorFinTwo {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    markovEvolution (fun _ ↦ flipGeneratorFinTwo) s t =
      NormedSpace.exp ((t - s) • flipGeneratorFinTwo) :=
  markovEvolution_const isMarkovGenerator_flipGeneratorFinTwo hs hst

/-- Negative witness: the constant identity matrix on `Fin 2` fails
`Matrix.IsLocallyIntegrableGenerator`. -/
theorem not_isLocallyIntegrableGenerator_const_one_fin_two :
    ¬ IsLocallyIntegrableGenerator (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  fun h ↦ not_isMarkovGenerator_one_fin_two.2 (h.isMarkovGenerator le_rfl)

/-- Non-vacuity witness: there exists a locally integrable Markov generator on `Fin 2`. -/
theorem exists_isLocallyIntegrableGenerator_fin_two :
    ∃ a : ℝ → Matrix (Fin 2) (Fin 2) ℝ, IsLocallyIntegrableGenerator a :=
  ⟨fun _ ↦ flipGeneratorFinTwo, isLocallyIntegrableGenerator_flipGeneratorFinTwo⟩

/-- Non-tautology witness: there exists a matrix control failing `IsLocallyIntegrableGenerator`. -/
theorem exists_not_isLocallyIntegrableGenerator_fin_two :
    ∃ a : ℝ → Matrix (Fin 2) (Fin 2) ℝ, ¬ IsLocallyIntegrableGenerator a :=
  ⟨fun _ ↦ 1, not_isLocallyIntegrableGenerator_const_one_fin_two⟩

end Witnesses

end Matrix
