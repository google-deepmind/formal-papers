module

public import PaperLib.Probability.Queueing.MG1Stationary

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stochastic Monotonicity of the $M_n/G/1/S$ Queue

This module establishes stochastic monotonicity of the empty-queue stationary probability $P(0)$
and expected services per busy period $W_m$ in the finite-capacity state-dependent $M_n/G/1/S$
queue with respect to the arrival-rate sequence $(\lambda_k)$ and capacity $S$, under standard Lean
axioms:

1. **Busy-period integral operator representation**: expresses the truncated busy-period expectation
   via `tiltedResidualOp` applied recursively to an auxiliary monotone weight function bounded below
   by $1$.
2. **Arrival-rate monotonicity**: `mnG1BusyServices_mono_rates` and
   `mnG1StationaryProb_zero_antitone_rates`.
3. **Capacity monotonicity**: `mnG1StationaryProb_zero_le_succ_capacity` and
   `mnG1StationaryProb_zero_antitone_capacity`.

## Main declarations

* `ProbabilityTheory.mnG1BusyServices_mono_rates`,
* `ProbabilityTheory.mnG1StationaryProb_zero_antitone_rates`,
* `ProbabilityTheory.mnG1StationaryProb_zero_le_succ_capacity`,
* `ProbabilityTheory.mnG1StationaryProb_zero_antitone_capacity`.

## References

* Chaaben Kouki, Melvin Drent, Collin Drent, Mohamed Zied Babai, *Dedicated maintenance and
  repair shop control for spare parts networks*, arXiv:2308.12640 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Arrival-Rate and Capacity Monotonicity via Linear Residual Operator -/

section Monotonicity

private noncomputable def busyStep (ν : Measure ℝ) (l : ℝ) (w : ℝ → ℝ) : ℝ × (ℝ → ℝ) :=
  let s := 1 + (serviceLaplace ν l)⁻¹ * ∫ y, tiltedResidualOp l w y ∂ν
  (s, fun x₀ ↦ 1 + (1 - Real.exp (-(l * max x₀ 0))) * (s - 1) + tiltedResidualOp l w x₀)

private noncomputable def busyPair (ν : Measure ℝ) : List ℝ → ℝ × (ℝ → ℝ)
  | [] => (1, fun _ ↦ 1)
  | l :: ls => busyStep ν l (busyPair ν ls).2

private def busyScalar (ν : Measure ℝ) (ls : List ℝ) : ℝ :=
  (busyPair ν ls).1

private def busyWeight (ν : Measure ℝ) (ls : List ℝ) : ℝ → ℝ :=
  (busyPair ν ls).2

private lemma busyWeight_nil (ν : Measure ℝ) (x₀ : ℝ) : busyWeight ν [] x₀ = 1 := rfl

private lemma busyScalar_cons (ν : Measure ℝ) (l : ℝ) (ls : List ℝ) :
    busyScalar ν (l :: ls) =
      1 + (serviceLaplace ν l)⁻¹ * ∫ y, tiltedResidualOp l (busyWeight ν ls) y ∂ν := rfl

private lemma busyWeight_cons (ν : Measure ℝ) (l : ℝ) (ls : List ℝ) (x₀ : ℝ) :
    busyWeight ν (l :: ls) x₀ =
      1 + (1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1) +
        tiltedResidualOp l (busyWeight ν ls) x₀ := rfl

private lemma measurable_tiltedResidualOp_of_monotone {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    Measurable (tiltedResidualOp l f) := by
  have hm : Monotone (tiltedResidualOp l f) := by
    intro x y hxy
    by_cases hy : y ≤ 0
    · have hx : x ≤ 0 := hxy.trans hy
      rw [tiltedResidualOp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        tiltedResidualOp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
    · by_cases hx : x ≤ 0
      · rw [tiltedResidualOp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
        exact tiltedResidualOp_nonneg hl hf_nn y
      · exact tiltedResidualOp_mono_right hl hf_nn hf_mono (not_le.mp hx).le hxy
  exact hm.measurable

private lemma integrable_tiltedResidualOp_of_monotone {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_meas : Measurable f)
    {μ : Measure ℝ} (hμ0 : μ (Set.Iic 0) = 0) (hf_int : Integrable f μ) :
    Integrable (tiltedResidualOp l f) μ := by
  have hT_meas := measurable_tiltedResidualOp_of_monotone hl hf_nn hf_mono
  refine Integrable.mono' hf_int hT_meas.aestronglyMeasurable ?_
  rw [ae_iff]
  have hbad : {y : ℝ | ¬ ‖tiltedResidualOp l f y‖ ≤ f y} ⊆ Set.Iic 0 := by
    intro y hy
    by_contra hpos
    have hy_pos : 0 < y := not_le.mp hpos
    apply hy
    have hT_nn : 0 ≤ tiltedResidualOp l f y := tiltedResidualOp_nonneg hl hf_nn y
    rw [Real.norm_of_nonneg hT_nn, tiltedResidualOp_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy_pos)),
      ← integral_indicator measurableSet_Ioo]
    have h_dom_int : Integrable
        ((Set.Ioo (0 : ℝ) y).indicator (fun x ↦ l * Real.exp (-(l * (y - x))) * f y)) := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have h_sub_int : Integrable
        ((Set.Ioo (0 : ℝ) y).indicator (fun x ↦ l * Real.exp (-(l * (y - x))) * f x)) := by
      refine h_dom_int.mono' ?_ ?_
      · exact ((Continuous.measurable (by fun_prop)).mul hf_meas).indicator measurableSet_Ioo
          |>.aestronglyMeasurable
      · filter_upwards with x
        by_cases hx : x ∈ Set.Ioo (0 : ℝ) y
        · simp only [Set.indicator_of_mem hx]
          have hnn_lhs : 0 ≤ l * Real.exp (-(l * (y - x))) * f x :=
            mul_nonneg (mul_nonneg hl.le (Real.exp_pos _).le) (hf_nn x hx.1.le)
          rw [Real.norm_of_nonneg hnn_lhs]
          exact mul_le_mul_of_nonneg_left (hf_mono hx.1.le hy_pos.le hx.2.le)
            (mul_nonneg hl.le (Real.exp_pos _).le)
        · simp [hx]
    have h_ind_le :
        (∫ x, (Set.Ioo (0 : ℝ) y).indicator (fun x ↦ l * Real.exp (-(l * (y - x))) * f x) x) ≤
        (∫ x, (Set.Ioo (0 : ℝ) y).indicator (fun x ↦ l * Real.exp (-(l * (y - x))) * f y) x) := by
      refine integral_mono h_sub_int h_dom_int fun x ↦ ?_
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) y
      · simp only [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (hf_mono hx.1.le hy_pos.le hx.2.le)
          (mul_nonneg hl.le (Real.exp_pos _).le)
      · simp [hx]
    have h_rhs :
        (∫ x, (Set.Ioo (0 : ℝ) y).indicator (fun x ↦ l * Real.exp (-(l * (y - x))) * f y) x) =
        f y * (1 - Real.exp (-(l * y))) := by
      rw [integral_indicator measurableSet_Ioo]
      have hcon : (∫ x in Set.Ioo (0 : ℝ) y, l * Real.exp (-(l * (y - x))) * f y) =
          (∫ x in Set.Ioo (0 : ℝ) y, l * Real.exp (-(l * (y - x))) * 1) * f y := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        ring
      rw [hcon]
      have hc1 := tiltedResidualOp_const_one (lam := l) (y := y) hy_pos.le
      rw [tiltedResidualOp_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy_pos))] at hc1
      rw [hc1, mul_comm]
    have h_le_1 : 1 - Real.exp (-(l * y)) ≤ 1 := by linarith [Real.exp_pos (-(l * y))]
    exact h_ind_le.trans (h_rhs.le.trans (mul_le_of_le_one_right (hf_nn y hy_pos.le) h_le_1))
  exact measure_mono_null hbad hμ0

private lemma busyWeight_spec (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) :
    ∀ ls : List ℝ, (∀ l ∈ ls, 0 < l) →
      1 ≤ busyScalar ν ls ∧
      (∀ x₀ ≥ 0, 1 ≤ busyWeight ν ls x₀) ∧
      MonotoneOn (busyWeight ν ls) (Set.Ici 0) ∧
      Measurable (busyWeight ν ls) ∧
      Integrable (busyWeight ν ls) ν ∧
      (∀ μ : Measure ℝ, [IsProbabilityMeasure μ] → μ (Set.Iic 0) = 0 →
        Integrable (busyWeight ν ls) μ) := by
  intro ls hpos
  induction ls with
  | nil =>
      refine ⟨le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, measurable_const,
        integrable_const (1 : ℝ), fun μ _ _ ↦ integrable_const (1 : ℝ)⟩
  | cons l ls ih =>
      have hl : 0 < l := hpos l (by simp)
      have hpos_ls : ∀ r ∈ ls, 0 < r := fun r hr ↦ hpos r (by simp [hr])
      rcases ih hpos_ls with ⟨_, hw_ge, hw_mono, hw_meas, hw_int_nu, hw_int_all⟩
      have hw_nn : ∀ x ≥ 0, 0 ≤ busyWeight ν ls x := fun x hx ↦ zero_le_one.trans (hw_ge x hx)
      have hT_nn : ∀ x ≥ 0, 0 ≤ tiltedResidualOp l (busyWeight ν ls) x :=
        fun x _ ↦ tiltedResidualOp_nonneg hl hw_nn x
      have hT_meas := measurable_tiltedResidualOp_of_monotone hl hw_nn hw_mono
      have hT_int : Integrable (tiltedResidualOp l (busyWeight ν ls)) ν :=
        integrable_tiltedResidualOp_of_monotone hl hw_nn hw_mono hw_meas hsupp hw_int_nu
      have hG_pos : 0 < serviceLaplace ν l := serviceLaplace_pos_of_Iic_zero hsupp hl.le
      have h_int_nn : 0 ≤ ∫ y, tiltedResidualOp l (busyWeight ν ls) y ∂ν := by
        refine integral_nonneg_of_ae ?_
        rw [EventuallyLE, ae_iff]
        exact measure_mono_null (fun x hx ↦ by
          by_contra hlt
          exact hx (hT_nn x (not_le.mp hlt).le)) hsupp
      have hs1_ge : 1 ≤ busyScalar ν (l :: ls) := by
        rw [busyScalar_cons]
        exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hG_pos.le) h_int_nn)
      have hw1_ge : ∀ x₀ ≥ 0, 1 ≤ busyWeight ν (l :: ls) x₀ := by
        intro x₀ hx₀
        rw [busyWeight_cons]
        have h1e : 0 ≤ 1 - Real.exp (-(l * max x₀ 0)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg hl.le (le_max_right x₀ 0))))
        linarith [mul_nonneg h1e (sub_nonneg.mpr hs1_ge), hT_nn x₀ hx₀]
      have hw1_mono : MonotoneOn (busyWeight ν (l :: ls)) (Set.Ici 0) := by
        intro x hx y hy hxy
        rw [busyWeight_cons, busyWeight_cons]
        have hmax : max x 0 ≤ max y 0 := max_le_max hxy le_rfl
        have hexp : 1 - Real.exp (-(l * max x 0)) ≤ 1 - Real.exp (-(l * max y 0)) :=
          sub_le_sub_left
            (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hmax hl.le))) 1
        have hterm1 : (1 - Real.exp (-(l * max x 0))) * (busyScalar ν (l :: ls) - 1) ≤
            (1 - Real.exp (-(l * max y 0))) * (busyScalar ν (l :: ls) - 1) :=
          mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hs1_ge)
        have hterm2 := tiltedResidualOp_mono_right hl hw_nn hw_mono hx hxy
        linarith [hterm1, hterm2]
      have hw1_meas : Measurable (busyWeight ν (l :: ls)) := by
        change Measurable (fun x₀ : ℝ ↦
          1 + (1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1) +
            tiltedResidualOp l (busyWeight ν ls) x₀)
        refine (measurable_const.add ((measurable_const.sub ?_).mul measurable_const)).add hT_meas
        exact Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.max measurable_const)).neg
      have hw1_int_of : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Iic 0) = 0 →
          Integrable (busyWeight ν (l :: ls)) μ := by
        intro μ _ hμ0
        change Integrable (fun x₀ : ℝ ↦
          1 + (1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1) +
            tiltedResidualOp l (busyWeight ν ls) x₀) μ
        have hbd1 : Integrable (fun x₀ : ℝ ↦
            1 + (1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1)) μ := by
          refine Integrable.of_bound ?_ (1 + |busyScalar ν (l :: ls) - 1|) ?_
          · exact (measurable_const.add ((measurable_const.sub (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_id.max measurable_const)).neg)).mul
              measurable_const)).aestronglyMeasurable
          · filter_upwards with x₀
            have h1e0 : 0 ≤ 1 - Real.exp (-(l * max x₀ 0)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg hl.le (le_max_right x₀ 0))))
            have h1e1 : 1 - Real.exp (-(l * max x₀ 0)) ≤ 1 := by
              linarith [Real.exp_pos (-(l * max x₀ 0))]
            have hn1 : ‖(1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1)‖ ≤
                |busyScalar ν (l :: ls) - 1| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1e0]
              exact mul_le_of_le_one_left (abs_nonneg _) h1e1
            calc
              ‖1 + (1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1)‖
                  ≤ ‖(1 : ℝ)‖ + ‖(1 - Real.exp (-(l * max x₀ 0))) * (busyScalar ν (l :: ls) - 1)‖ :=
                norm_add_le _ _
              _ ≤ 1 + |busyScalar ν (l :: ls) - 1| := by rw [norm_one]; linarith
        exact hbd1.add (integrable_tiltedResidualOp_of_monotone hl hw_nn hw_mono hw_meas hμ0
          (hw_int_all μ hμ0))
      exact ⟨hs1_ge, hw1_ge, hw1_mono, hw1_meas, hw1_int_of ν hsupp, hw1_int_of⟩

private lemma busyWeight_mono_rates (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) :
    ∀ {ls₁ ls₂ : List ℝ}, List.Forall₂ (fun l₁ l₂ ↦ 0 < l₁ ∧ l₁ ≤ l₂) ls₁ ls₂ →
      busyScalar ν ls₁ ≤ busyScalar ν ls₂ ∧
      (∀ x₀ ≥ 0, busyWeight ν ls₁ x₀ ≤ busyWeight ν ls₂ x₀) := by
  intro ls₁ ls₂ hfor
  induction hfor with
  | nil => exact ⟨le_rfl, fun _ _ ↦ le_rfl⟩
  | @cons l₁ l₂ ls₁ ls₂ hl hfor ih =>
      rcases hl with ⟨hl₁, hl₁₂⟩
      have hl₂ : 0 < l₂ := hl₁.trans_le hl₁₂
      have hpos_ls₁ : ∀ r ∈ ls₁, 0 < r := by
        intro r hr
        rcases List.mem_iff_get.mp hr with ⟨i, rfl⟩
        exact ((List.forall₂_iff_get.mp hfor).2 i.val i.isLt (hfor.length_eq ▸ i.isLt)).1
      have hpos_ls₂ : ∀ r ∈ ls₂, 0 < r := by
        intro r hr
        rcases List.mem_iff_get.mp hr with ⟨i, rfl⟩
        have hgi := (List.forall₂_iff_get.mp hfor).2 i.val (hfor.length_eq.symm ▸ i.isLt) i.isLt
        exact hgi.1.trans_le hgi.2
      rcases busyWeight_spec ν hsupp ls₁ hpos_ls₁ with
        ⟨_, hw1_ge, hw1_mono, hw1_meas, hw1_int, _⟩
      rcases busyWeight_spec ν hsupp ls₂ hpos_ls₂ with
        ⟨_, hw2_ge, hw2_mono, hw2_meas, hw2_int, _⟩
      rcases busyWeight_spec ν hsupp (l₂ :: ls₂) (fun r hr ↦ by
        rcases List.mem_cons.mp hr with rfl | hrs
        · exact hl₂
        · exact hpos_ls₂ r hrs) with
        ⟨hs2_ge, _, _, _, _, _⟩
      rcases ih with ⟨_, hw_ih⟩
      have hw1_nn : ∀ x ≥ 0, 0 ≤ busyWeight ν ls₁ x := fun x hx ↦ zero_le_one.trans (hw1_ge x hx)
      have hw2_nn : ∀ x ≥ 0, 0 ≤ busyWeight ν ls₂ x := fun x hx ↦ zero_le_one.trans (hw2_ge x hx)
      have hT_pt : ∀ y ≥ 0,
          tiltedResidualOp l₁ (busyWeight ν ls₁) y ≤ tiltedResidualOp l₂ (busyWeight ν ls₂) y := by
        intro y hy
        have hstep1 := tiltedResidualOp_mono_rate hl₁ hl₁₂ hw1_nn hw1_mono hy
        have hf1_int : ∀ z > 0, IntegrableOn (fun x ↦ l₂ * Real.exp (-(l₂ * (z - x))) *
            busyWeight ν ls₁ x) (Set.Ioo 0 z) := by
          intro z hz
          have h_dom : IntegrableOn (fun x ↦ l₂ * Real.exp (-(l₂ * (z - x))) *
              busyWeight ν ls₁ z) (Set.Ioo 0 z) :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          refine h_dom.mono'
            ((Continuous.measurable (by fun_prop) |>.mul hw1_meas).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hnn : 0 ≤ l₂ * Real.exp (-(l₂ * (z - x))) * busyWeight ν ls₁ x :=
            mul_nonneg (mul_nonneg hl₂.le (Real.exp_pos _).le) (hw1_nn x hx.1.le)
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hw1_mono hx.1.le hz.le hx.2.le)
            (mul_nonneg hl₂.le (Real.exp_pos _).le)
        have hf2_int : ∀ z > 0, IntegrableOn (fun x ↦ l₂ * Real.exp (-(l₂ * (z - x))) *
            busyWeight ν ls₂ x) (Set.Ioo 0 z) := by
          intro z hz
          have h_dom : IntegrableOn (fun x ↦ l₂ * Real.exp (-(l₂ * (z - x))) *
              busyWeight ν ls₂ z) (Set.Ioo 0 z) :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          refine h_dom.mono'
            ((Continuous.measurable (by fun_prop) |>.mul hw2_meas).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hnn : 0 ≤ l₂ * Real.exp (-(l₂ * (z - x))) * busyWeight ν ls₂ x :=
            mul_nonneg (mul_nonneg hl₂.le (Real.exp_pos _).le) (hw2_nn x hx.1.le)
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hw2_mono hx.1.le hz.le hx.2.le)
            (mul_nonneg hl₂.le (Real.exp_pos _).le)
        exact hstep1.trans (tiltedResidualOp_mono_fun hl₂ hf1_int hf2_int hw_ih hy)
      have hG1 : 0 < serviceLaplace ν l₁ := serviceLaplace_pos_of_Iic_zero hsupp hl₁.le
      have hG2 : 0 < serviceLaplace ν l₂ := serviceLaplace_pos_of_Iic_zero hsupp hl₂.le
      have hG_le : serviceLaplace ν l₂ ≤ serviceLaplace ν l₁ :=
        serviceLaplace_antitone_of_Iic_zero hsupp hl₁.le hl₂.le hl₁₂
      have hinv_le : (serviceLaplace ν l₁)⁻¹ ≤ (serviceLaplace ν l₂)⁻¹ :=
        inv_anti₀ hG2 hG_le
      have hT1_int : Integrable (tiltedResidualOp l₁ (busyWeight ν ls₁)) ν :=
        integrable_tiltedResidualOp_of_monotone hl₁ hw1_nn hw1_mono hw1_meas hsupp hw1_int
      have hT2_int : Integrable (tiltedResidualOp l₂ (busyWeight ν ls₂)) ν :=
        integrable_tiltedResidualOp_of_monotone hl₂ hw2_nn hw2_mono hw2_meas hsupp hw2_int
      have h_int_le : ∫ y, tiltedResidualOp l₁ (busyWeight ν ls₁) y ∂ν ≤
          ∫ y, tiltedResidualOp l₂ (busyWeight ν ls₂) y ∂ν := by
        refine integral_mono_ae hT1_int hT2_int ?_
        rw [EventuallyLE, ae_iff]
        exact measure_mono_null (fun y hy ↦ by
          by_contra hpos
          exact hy (hT_pt y (not_le.mp hpos).le)) hsupp
      have h_int1_nn : 0 ≤ ∫ y, tiltedResidualOp l₁ (busyWeight ν ls₁) y ∂ν := by
        refine integral_nonneg_of_ae ?_
        rw [EventuallyLE, ae_iff]
        exact measure_mono_null (fun y hy ↦ by
          by_contra hpos
          exact hy (tiltedResidualOp_nonneg hl₁ hw1_nn y)) hsupp
      have hs_cons : busyScalar ν (l₁ :: ls₁) ≤ busyScalar ν (l₂ :: ls₂) := by
        rw [busyScalar_cons, busyScalar_cons]
        have hm1 : (serviceLaplace ν l₁)⁻¹ * ∫ y, tiltedResidualOp l₁ (busyWeight ν ls₁) y ∂ν ≤
            (serviceLaplace ν l₂)⁻¹ * ∫ y, tiltedResidualOp l₁ (busyWeight ν ls₁) y ∂ν :=
          mul_le_mul_of_nonneg_right hinv_le h_int1_nn
        have hm2 : (serviceLaplace ν l₂)⁻¹ * ∫ y, tiltedResidualOp l₁ (busyWeight ν ls₁) y ∂ν ≤
            (serviceLaplace ν l₂)⁻¹ * ∫ y, tiltedResidualOp l₂ (busyWeight ν ls₂) y ∂ν :=
          mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hG2.le)
        linarith [hm1, hm2]
      refine ⟨hs_cons, fun x₀ hx₀ ↦ ?_⟩
      rw [busyWeight_cons, busyWeight_cons]
      have h1e1 : 1 - Real.exp (-(l₁ * max x₀ 0)) ≤ 1 - Real.exp (-(l₂ * max x₀ 0)) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_right hl₁₂ (le_max_right x₀ 0)))) 1
      have h1e1_nn : 0 ≤ 1 - Real.exp (-(l₁ * max x₀ 0)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl₁.le
          (le_max_right x₀ 0))))
      have hs2_sub_nn : 0 ≤ busyScalar ν (l₂ :: ls₂) - 1 := sub_nonneg.mpr hs2_ge
      have hterm1 : (1 - Real.exp (-(l₁ * max x₀ 0))) * (busyScalar ν (l₁ :: ls₁) - 1) ≤
          (1 - Real.exp (-(l₂ * max x₀ 0))) * (busyScalar ν (l₂ :: ls₂) - 1) :=
        calc
          (1 - Real.exp (-(l₁ * max x₀ 0))) * (busyScalar ν (l₁ :: ls₁) - 1)
              ≤ (1 - Real.exp (-(l₁ * max x₀ 0))) * (busyScalar ν (l₂ :: ls₂) - 1) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hs_cons 1) h1e1_nn
          _ ≤ (1 - Real.exp (-(l₂ * max x₀ 0))) * (busyScalar ν (l₂ :: ls₂) - 1) :=
            mul_le_mul_of_nonneg_right h1e1 hs2_sub_nn
      linarith [hterm1, hT_pt x₀ hx₀]

private lemma busyWeight_mono_cons (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {l : ℝ} (hl : 0 < l) :
    ∀ ls : List ℝ, (∀ r ∈ ls, 0 < r) →
      ∀ x₀ ≥ 0, busyWeight ν ls x₀ ≤ busyWeight ν (ls ++ [l]) x₀ := by
  intro ls
  induction ls with
  | nil =>
      intro _ x₀ hx₀
      rw [List.nil_append, busyWeight_nil, busyWeight_cons]
      have hpos : ∀ r ∈ [l], 0 < r := fun r hr ↦ by rw [List.mem_singleton] at hr; exact hr ▸ hl
      rcases busyWeight_spec ν hsupp [l] hpos with ⟨hs_ge, _, _, _, _, _⟩
      have h1e : 0 ≤ 1 - Real.exp (-(l * max x₀ 0)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le
          (le_max_right x₀ 0))))
      have h_nil : busyWeight ν [] = fun _ ↦ 1 := funext (busyWeight_nil ν)
      have hT_nn : 0 ≤ tiltedResidualOp l (busyWeight ν []) x₀ :=
        h_nil ▸ tiltedResidualOp_nonneg hl (fun _ _ ↦ zero_le_one) x₀
      linarith [mul_nonneg h1e (sub_nonneg.mpr hs_ge)]
  | cons a ls ih =>
      intro hpos
      have ha : 0 < a := hpos a (by simp)
      have hpos_ls : ∀ r ∈ ls, 0 < r := fun r hr ↦ hpos r (by simp [hr])
      have hpos_ext : ∀ r ∈ ls ++ [l], 0 < r := by
        intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hpos_ls r h1
        · rw [List.mem_singleton] at h2; exact h2 ▸ hl
      have hw_ih := ih hpos_ls
      rcases busyWeight_spec ν hsupp ls hpos_ls with ⟨_, hw1_ge, hw1_mono, hw1_meas, hw1_int, _⟩
      rcases busyWeight_spec ν hsupp (ls ++ [l]) hpos_ext with
        ⟨_, hw2_ge, hw2_mono, hw2_meas, hw2_int, _⟩
      have hw1_nn : ∀ x ≥ 0, 0 ≤ busyWeight ν ls x := fun x hx ↦ zero_le_one.trans (hw1_ge x hx)
      have hw2_nn : ∀ x ≥ 0, 0 ≤ busyWeight ν (ls ++ [l]) x :=
        fun x hx ↦ zero_le_one.trans (hw2_ge x hx)
      have hf1_int : ∀ z > 0, IntegrableOn (fun x ↦ a * Real.exp (-(a * (z - x))) *
          busyWeight ν ls x) (Set.Ioo 0 z) := by
        intro z hz
        have h_dom : IntegrableOn (fun x ↦ a * Real.exp (-(a * (z - x))) *
            busyWeight ν ls z) (Set.Ioo 0 z) :=
          (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        refine h_dom.mono'
          ((Continuous.measurable (by fun_prop) |>.mul hw1_meas).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hnn : 0 ≤ a * Real.exp (-(a * (z - x))) * busyWeight ν ls x :=
          mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (hw1_nn x hx.1.le)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hw1_mono hx.1.le hz.le hx.2.le)
          (mul_nonneg ha.le (Real.exp_pos _).le)
      have hf2_int : ∀ z > 0, IntegrableOn (fun x ↦ a * Real.exp (-(a * (z - x))) *
          busyWeight ν (ls ++ [l]) x) (Set.Ioo 0 z) := by
        intro z hz
        have h_dom : IntegrableOn (fun x ↦ a * Real.exp (-(a * (z - x))) *
            busyWeight ν (ls ++ [l]) z) (Set.Ioo 0 z) :=
          (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        refine h_dom.mono'
          ((Continuous.measurable (by fun_prop) |>.mul hw2_meas).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hnn : 0 ≤ a * Real.exp (-(a * (z - x))) * busyWeight ν (ls ++ [l]) x :=
          mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (hw2_nn x hx.1.le)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hw2_mono hx.1.le hz.le hx.2.le)
          (mul_nonneg ha.le (Real.exp_pos _).le)
      have hT_pt : ∀ y ≥ 0,
          tiltedResidualOp a (busyWeight ν ls) y ≤
            tiltedResidualOp a (busyWeight ν (ls ++ [l])) y :=
        fun y hy ↦ tiltedResidualOp_mono_fun ha hf1_int hf2_int hw_ih hy
      have hT1_int : Integrable (tiltedResidualOp a (busyWeight ν ls)) ν :=
        integrable_tiltedResidualOp_of_monotone ha hw1_nn hw1_mono hw1_meas hsupp hw1_int
      have hT2_int : Integrable (tiltedResidualOp a (busyWeight ν (ls ++ [l]))) ν :=
        integrable_tiltedResidualOp_of_monotone ha hw2_nn hw2_mono hw2_meas hsupp hw2_int
      have h_int_le : ∫ y, tiltedResidualOp a (busyWeight ν ls) y ∂ν ≤
          ∫ y, tiltedResidualOp a (busyWeight ν (ls ++ [l])) y ∂ν := by
        refine integral_mono_ae hT1_int hT2_int ?_
        rw [EventuallyLE, ae_iff]
        exact measure_mono_null (fun y hy ↦ by
          by_contra hpos_y
          exact hy (hT_pt y (not_le.mp hpos_y).le)) hsupp
      have hG_pos : 0 < serviceLaplace ν a := serviceLaplace_pos_of_Iic_zero hsupp ha.le
      have hs_le : busyScalar ν (a :: ls) ≤ busyScalar ν (a :: (ls ++ [l])) := by
        rw [busyScalar_cons, busyScalar_cons]
        exact add_le_add_right (mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hG_pos.le)) 1
      intro x₀ hx₀
      rw [List.cons_append, busyWeight_cons, busyWeight_cons]
      have h1e : 0 ≤ 1 - Real.exp (-(a * max x₀ 0)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le
          (le_max_right x₀ 0))))
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hs_le 1) h1e, hT_pt x₀ hx₀]

private def tailStepMeasure (ν μ : Measure ℝ) (l : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - serviceLaplace ν l) • tiltedExcessMeasure l ν +
  ENNReal.ofReal (serviceLaplace ν l) • tiltedExcessMeasure l μ

private lemma tailStepMeasure_Iic_zero (ν μ : Measure ℝ) (l : ℝ) :
    tailStepMeasure ν μ l (Set.Iic 0) = 0 := by
  rw [tailStepMeasure, add_apply, smul_apply, smul_apply,
    tiltedExcessMeasure_Iic_zero, tiltedExcessMeasure_Iic_zero, smul_zero, smul_zero, add_zero]

private lemma isProbabilityMeasure_tailStepMeasure {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (hν0 : ν (Set.Iic 0) = 0) (hμ0 : μ (Set.Iic 0) = 0)
    {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (tailStepMeasure ν μ l) := by
  have _ := isProbabilityMeasure_tiltedExcessMeasure hν0 hl
  have _ := isProbabilityMeasure_tiltedExcessMeasure hμ0 hl
  have hG0 : 0 ≤ serviceLaplace ν l := (serviceLaplace_pos_of_Iic_zero hν0 hl.le).le
  have hG1 : 0 ≤ 1 - serviceLaplace ν l :=
    sub_nonneg.mpr (serviceLaplace_lt_one_of_Iic_zero hν0 hl).le
  constructor
  rw [tailStepMeasure, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hG1 hG0, sub_add_cancel, ENNReal.ofReal_one]

private lemma mnG1ResidualMeasure_eq_tailStepMeasure (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    mnG1ResidualMeasure ν lam (n + 1) =
      tailStepMeasure ν (mnG1ResidualMeasure ν lam n) (lam (n + 1)) := by
  rw [mnG1ResidualMeasure_succ, tailStepMeasure]

private def tailBusy (ν μ : Measure ℝ) : List ℝ → ℝ
  | [] => 1
  | l :: ls =>
      1 + ((1 - serviceLaplace μ l) / serviceLaplace ν l) *
        tailBusy ν (tailStepMeasure ν μ l) ls

private lemma tailBusy_cons (ν μ : Measure ℝ) (l : ℝ) (ls : List ℝ) :
    tailBusy ν μ (l :: ls) =
      1 + ((1 - serviceLaplace μ l) / serviceLaplace ν l) *
        tailBusy ν (tailStepMeasure ν μ l) ls := rfl

private lemma tailBusy_eq_integral_busyWeight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) :
    ∀ ls : List ℝ, (∀ r ∈ ls, 0 < r) →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Iic 0) = 0 →
        tailBusy ν μ ls = ∫ x, busyWeight ν ls x ∂μ := by
  intro ls hpos
  induction ls with
  | nil =>
      intro μ _ _
      rw [tailBusy]
      simp [busyWeight_nil]
  | cons l ls ih =>
      intro μ _ hμ0
      have hl : 0 < l := hpos l (by simp)
      have hpos_ls : ∀ r ∈ ls, 0 < r := fun r hr ↦ hpos r (by simp [hr])
      have _ := isProbabilityMeasure_tailStepMeasure hν0 hμ0 hl
      have h_ih := ih hpos_ls (tailStepMeasure ν μ l) (tailStepMeasure_Iic_zero ν μ l)
      rcases busyWeight_spec ν hν0 ls hpos_ls with
        ⟨_, hw_ge, hw_mono, hw_meas, hw_int_nu, hw_int_all⟩
      have hw_nn : ∀ x ≥ 0, 0 ≤ busyWeight ν ls x := fun x hx ↦ zero_le_one.trans (hw_ge x hx)
      have hdom_nu : ∃ g : ℝ → ℝ, Integrable g ν ∧
          ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |busyWeight ν ls (y - u)| ≤ g y := by
        refine ⟨busyWeight ν ls, hw_int_nu, fun y hy u hu ↦ ?_⟩
        rw [abs_of_nonneg (hw_nn _ (sub_nonneg.mpr hu.2.le))]
        exact hw_mono (sub_nonneg.mpr hu.2.le) hy.le (sub_le_self y hu.1.le)
      have hdom_mu : ∃ g : ℝ → ℝ, Integrable g μ ∧
          ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |busyWeight ν ls (y - u)| ≤ g y := by
        refine ⟨busyWeight ν ls, hw_int_all μ hμ0, fun y hy u hu ↦ ?_⟩
        rw [abs_of_nonneg (hw_nn _ (sub_nonneg.mpr hu.2.le))]
        exact hw_mono (sub_nonneg.mpr hu.2.le) hy.le (sub_le_self y hu.1.le)
      have h_int_w_nu := integral_tiltedExcessMeasure hν0 hl hw_meas hdom_nu
      have h_int_w_mu := integral_tiltedExcessMeasure hμ0 hl hw_meas hdom_mu
      have h1 := (integrable_tiltedExcessMeasure hν0 hl hw_meas hdom_nu).smul_measure
        ENNReal.ofReal_ne_top (c := ENNReal.ofReal (1 - serviceLaplace ν l))
      have h2 := (integrable_tiltedExcessMeasure hμ0 hl hw_meas hdom_mu).smul_measure
        ENNReal.ofReal_ne_top (c := ENNReal.ofReal (serviceLaplace ν l))
      have hG_pos : 0 < serviceLaplace ν l := serviceLaplace_pos_of_Iic_zero hν0 hl.le
      have h1G_pos : 0 < 1 - serviceLaplace ν l :=
        sub_pos.mpr (serviceLaplace_lt_one_of_Iic_zero hν0 hl)
      have h1G_mu : 0 < 1 - serviceLaplace μ l :=
        sub_pos.mpr (serviceLaplace_lt_one_of_Iic_zero hμ0 hl)
      have h_tail_int :
          tailBusy ν (tailStepMeasure ν μ l) ls =
            (∫ y, tiltedResidualOp l (busyWeight ν ls) y ∂ν) +
              (serviceLaplace ν l / (1 - serviceLaplace μ l)) *
                ∫ y, tiltedResidualOp l (busyWeight ν ls) y ∂μ := by
        rw [h_ih, tailStepMeasure, integral_add_measure h1 h2,
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal h1G_pos.le, ENNReal.toReal_ofReal hG_pos.le,
          smul_eq_mul, smul_eq_mul, h_int_w_nu, h_int_w_mu]
        have h1G_ne : 1 - serviceLaplace ν l ≠ 0 := h1G_pos.ne'
        rw [← mul_assoc, mul_inv_cancel₀ h1G_ne, one_mul]
        ring
      have h_rhs_int :
          ∫ x, busyWeight ν (l :: ls) x ∂μ =
            1 + (1 - serviceLaplace μ l) * (busyScalar ν (l :: ls) - 1) +
              ∫ y, tiltedResidualOp l (busyWeight ν ls) y ∂μ := by
        have h_exp_int : Integrable (fun x : ℝ ↦ 1 - Real.exp (-(l * max x 0))) μ := by
          refine Integrable.of_bound ?_ 1 ?_
          · exact (measurable_const.sub (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_id.max measurable_const)).neg)).aestronglyMeasurable
          · filter_upwards with x
            have h0 : 0 ≤ 1 - Real.exp (-(l * max x 0)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg hl.le (le_max_right x 0))))
            have h1 : 1 - Real.exp (-(l * max x 0)) ≤ 1 := by
              linarith [Real.exp_pos (-(l * max x 0))]
            rw [Real.norm_of_nonneg h0]
            exact h1
        have h_exp_ae : (fun x : ℝ ↦ 1 - Real.exp (-(l * max x 0))) =ᵐ[μ]
            fun x ↦ 1 - Real.exp (-(l * x)) := by
          rw [Filter.EventuallyEq, ae_iff]
          exact measure_mono_null (fun x hx ↦ by
            by_contra hpos
            apply hx
            rw [max_eq_left (not_le.mp hpos).le]) hμ0
        have h_exp_eval : ∫ x, (1 - Real.exp (-(l * max x 0))) ∂μ = 1 - serviceLaplace μ l := by
          rw [integral_congr_ae h_exp_ae]
          have hexp_mu : Integrable (fun x : ℝ ↦ Real.exp (-(l * x))) μ := by
            refine Integrable.of_bound (by fun_prop) 1 ?_
            rw [ae_iff]
            exact measure_mono_null (fun x hx ↦ by
              by_contra hpos
              apply hx
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact neg_nonpos.mpr (mul_nonneg hl.le (not_le.mp hpos).le)) hμ0
          rw [integral_sub (integrable_const 1) hexp_mu, integral_const, probReal_univ,
            one_smul, serviceLaplace_apply]
        have h_const_term :
            Integrable (fun x : ℝ ↦ (1 - Real.exp (-(l * max x 0))) *
              (busyScalar ν (l :: ls) - 1)) μ :=
          h_exp_int.mul_const _
        have hT_int_mu : Integrable (tiltedResidualOp l (busyWeight ν ls)) μ :=
          integrable_tiltedResidualOp_of_monotone hl hw_nn hw_mono hw_meas hμ0 (hw_int_all μ hμ0)
        have h_fun_eq : ∀ x : ℝ, busyWeight ν (l :: ls) x =
            (1 + (1 - Real.exp (-(l * max x 0))) * (busyScalar ν (l :: ls) - 1)) +
              tiltedResidualOp l (busyWeight ν ls) x := fun _ ↦ rfl
        have h_one_add : Integrable (fun x : ℝ ↦
            1 + (1 - Real.exp (-(l * max x 0))) * (busyScalar ν (l :: ls) - 1)) μ :=
          (integrable_const (1 : ℝ)).add h_const_term
        simp_rw [h_fun_eq]
        rw [integral_add h_one_add hT_int_mu,
          integral_add (integrable_const (1 : ℝ)) h_const_term, integral_const, probReal_univ,
          one_smul, integral_mul_const, h_exp_eval]
      rw [tailBusy_cons, h_tail_int, h_rhs_int, busyScalar_cons]
      have hG_ne : serviceLaplace ν l ≠ 0 := hG_pos.ne'
      have h1Gm_ne : 1 - serviceLaplace μ l ≠ 0 := h1G_mu.ne'
      field_simp [hG_ne, h1Gm_ne]
      ring

private lemma tailBusy_eq_mnG1BusyServices_aux (ν : Measure ℝ) (lam : ℕ → ℝ) :
    ∀ (m k0 : ℕ),
      tailBusy ν (mnG1ResidualMeasure ν lam k0) (List.ofFn (fun i : Fin m ↦ lam (k0 + i.val + 1))) =
        1 + ∑ r ∈ Finset.Icc 1 m,
          ∏ i ∈ Finset.range r,
            (1 - mnG1ResidualLaplace ν lam (k0 + i) (lam (k0 + i + 1))) /
              serviceLaplace ν (lam (k0 + i + 1)) := by
  intro m
  induction m with
  | zero =>
      intro k0
      simp [tailBusy]
  | succ m ih =>
      intro k0
      rw [List.ofFn_succ, tailBusy_cons]
      simp only [Fin.val_zero, add_zero]
      rw [← mnG1ResidualMeasure_eq_tailStepMeasure]
      have h_ih := ih (k0 + 1)
      have h_shift : List.ofFn (fun i : Fin m ↦ lam (k0 + (Fin.succ i).val + 1)) =
          List.ofFn (fun i : Fin m ↦ lam (k0 + 1 + i.val + 1)) := by
        congr 1; ext i; simp only [Fin.val_succ]; congr 1; omega
      rw [h_shift, h_ih]
      simp only [mnG1ResidualLaplace_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 m⟩)]
      have hIcc_erase : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [hIcc_erase]
      have h_reindex : ∑ r ∈ Finset.Icc 2 (m + 1),
            ∏ i ∈ Finset.range r,
              (1 - serviceLaplace (mnG1ResidualMeasure ν lam (k0 + i)) (lam (k0 + i + 1))) /
                serviceLaplace ν (lam (k0 + i + 1)) =
          ((1 - serviceLaplace (mnG1ResidualMeasure ν lam k0) (lam (k0 + 1))) /
              serviceLaplace ν (lam (k0 + 1))) *
            ∑ s ∈ Finset.Icc 1 m,
              ∏ i ∈ Finset.range s,
                (1 - serviceLaplace (mnG1ResidualMeasure ν lam (k0 + 1 + i))
                    (lam (k0 + 1 + i + 1))) /
                  serviceLaplace ν (lam (k0 + 1 + i + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Icc] at hr ⊢
          omega
        · intro r₁ hr₁ r₂ hr₂ h
          rw [Finset.mem_Icc] at hr₁ hr₂
          omega
        · intro s hs
          rw [Finset.mem_Icc] at hs
          refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr
          rw [Finset.mem_Icc] at hr
          have hr_eq : r = (r - 1) + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
          conv_lhs => rw [hr_eq, Finset.prod_range_succ']
          simp only [add_zero, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hidx : k0 + (i + 1) = k0 + 1 + i := by omega
          rw [hidx]
      rw [h_reindex, Finset.range_one, Finset.prod_singleton, add_zero]
      ring

private lemma tailBusy_eq_mnG1BusyServices (ν : Measure ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    tailBusy ν ν (List.ofFn (fun i : Fin m ↦ lam (i.val + 1))) = mnG1BusyServices ν lam m := by
  have h0 := tailBusy_eq_mnG1BusyServices_aux ν lam m 0
  simp only [mnG1ResidualMeasure_zero, zero_add] at h0
  rw [mnG1BusyServices_def, h0]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mnG1LevelProd_def]

/-- Monotonicity of expected services per busy period `mnG1BusyServices ν lam m` with respect
to the arrival rates $\lambda_1, \dots, \lambda_m$. -/
theorem mnG1BusyServices_mono_rates {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam₁ lam₂ : ℕ → ℝ} {m : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 m, 0 < lam₁ k)
    (hle : ∀ k ∈ Finset.Icc 1 m, lam₁ k ≤ lam₂ k) :
    mnG1BusyServices ν lam₁ m ≤ mnG1BusyServices ν lam₂ m := by
  let ls₁ : List ℝ := List.ofFn (fun i : Fin m ↦ lam₁ (i.val + 1))
  let ls₂ : List ℝ := List.ofFn (fun i : Fin m ↦ lam₂ (i.val + 1))
  have hpos₁ : ∀ r ∈ ls₁, 0 < r := by
    intro r hr
    rw [List.mem_ofFn] at hr
    rcases hr with ⟨i, rfl⟩
    exact hpos (i.val + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i.val, i.isLt⟩)
  have hpos₂ : ∀ r ∈ ls₂, 0 < r := by
    intro r hr
    rw [List.mem_ofFn] at hr
    rcases hr with ⟨i, rfl⟩
    exact (hpos (i.val + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i.val, i.isLt⟩)).trans_le
      (hle (i.val + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i.val, i.isLt⟩))
  have hfor : List.Forall₂ (fun a b ↦ 0 < a ∧ a ≤ b) ls₁ ls₂ := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [ls₁, ls₂], fun i hi₁ hi₂ ↦ ?_⟩
    simp only [ls₁, ls₂, List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨hpos (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by simp [ls₁] at hi₁; omega⟩),
      hle (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by simp [ls₁] at hi₁; omega⟩)⟩
  rcases busyWeight_spec ν hsupp ls₁ hpos₁ with ⟨_, _, _, _, hw1_int, _⟩
  rcases busyWeight_spec ν hsupp ls₂ hpos₂ with ⟨_, _, _, _, hw2_int, _⟩
  rw [← tailBusy_eq_mnG1BusyServices ν lam₁ m,
    ← tailBusy_eq_mnG1BusyServices ν lam₂ m,
    tailBusy_eq_integral_busyWeight ν hsupp ls₁ hpos₁ ν hsupp,
    tailBusy_eq_integral_busyWeight ν hsupp ls₂ hpos₂ ν hsupp]
  refine integral_mono_ae hw1_int hw2_int ?_
  rw [EventuallyLE, ae_iff]
  exact measure_mono_null (fun x hx ↦ by
    by_contra hpos_x
    exact hx ((busyWeight_mono_rates ν hsupp hfor).2 x (not_le.mp hpos_x).le)) hsupp

/-- Antitonicity of the empty-queue stationary probability $P(0)$ in all state-dependent arrival
rates $\lambda_0, \dots, \lambda_{S-1}$. -/
theorem mnG1StationaryProb_zero_antitone_rates {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam₁ lam₂ : ℕ → ℝ} {S : ℕ}
    (hpos : ∀ k ∈ Finset.range S, 0 < lam₁ k)
    (hle : ∀ k ∈ Finset.range S, lam₁ k ≤ lam₂ k) :
    mnG1StationaryProb ν lam₂ S 0 ≤ mnG1StationaryProb ν lam₁ S 0 := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [mnG1StationaryProb_zero_cap]
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
  rw [mnG1StationaryProb_zero_of_pos ν lam₁ hS_pos,
    mnG1StationaryProb_zero_of_pos ν lam₂ hS_pos]
  have hl0₁ : 0 < lam₁ 0 := hpos 0 (Finset.mem_range.mpr hS_pos)
  have hl0₂ : 0 < lam₂ 0 := hl0₁.trans_le (hle 0 (Finset.mem_range.mpr hS_pos))
  have hl0_le : lam₁ 0 ≤ lam₂ 0 := hle 0 (Finset.mem_range.mpr hS_pos)
  have hEX : 0 ≤ ∫ x, x ∂ν := by
    refine integral_nonneg_of_ae ?_
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp
  have hW_le : mnG1BusyServices ν lam₁ (S - 1) ≤ mnG1BusyServices ν lam₂ (S - 1) :=
    mnG1BusyServices_mono_rates hsupp
      (fun k hk ↦ hpos k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)))
      (fun k hk ↦ hle k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)))
  have hW₁_nn : 0 ≤ mnG1BusyServices ν lam₁ (S - 1) :=
    zero_le_one.trans (mnG1BusyServices_ge_one hsupp fun k hk ↦
      hpos k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)))
  have hden₁_pos : 0 < 1 + lam₁ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1) := by
    linarith [mul_nonneg (mul_nonneg hl0₁.le hEX) hW₁_nn]
  refine inv_anti₀ hden₁_pos ?_
  have hm1 : lam₁ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1) ≤
      lam₂ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₂ (S - 1) := by
    calc
      lam₁ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1)
          ≤ lam₂ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl0_le hEX) hW₁_nn
      _ ≤ lam₂ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₂ (S - 1) :=
        mul_le_mul_of_nonneg_left hW_le (mul_nonneg hl0₂.le hEX)
  linarith [hm1]

/-- Joint capacity-and-rate monotonicity: increasing capacity from $S$ to $S + 1$ while weakly
increasing arrival rates on $0, \dots, S - 1$ lowers the empty-queue probability $P(0)$. -/
theorem mnG1StationaryProb_zero_le_succ_capacity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam₁ lam₂ : ℕ → ℝ} {S : ℕ}
    (hpos : ∀ k ∈ Finset.range S, 0 < lam₁ k)
    (hle : ∀ k ∈ Finset.range S, lam₁ k ≤ lam₂ k)
    (hS_pos_rate : 0 < lam₂ S) :
    mnG1StationaryProb ν lam₂ (S + 1) 0 ≤ mnG1StationaryProb ν lam₁ S 0 := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [mnG1StationaryProb_zero_cap, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      mnG1StationaryProb_zero_of_pos ν lam₂ (Nat.succ_pos 0),
      Nat.succ_sub_one, mnG1BusyServices_zero, mul_one]
    have hEX : 0 ≤ ∫ x, x ∂ν := by
      refine integral_nonneg_of_ae ?_
      rw [EventuallyLE, ae_iff]
      exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hS_pos_rate.le hEX))
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
  have hW_step : mnG1BusyServices ν lam₂ (S - 1) ≤ mnG1BusyServices ν lam₂ S := by
    let ls := List.ofFn (fun i : Fin (S - 1) ↦ lam₂ (i.val + 1))
    have hls_pos : ∀ r ∈ ls, 0 < r := by
      intro r hr
      rw [List.mem_ofFn] at hr
      rcases hr with ⟨i, rfl⟩
      exact (hpos (i.val + 1) (Finset.mem_range.mpr (by omega))).trans_le
        (hle (i.val + 1) (Finset.mem_range.mpr (by omega)))
    have hls_ext : ls ++ [lam₂ S] = List.ofFn (fun i : Fin S ↦ lam₂ (i.val + 1)) := by
      have hS_eq : S = (S - 1) + 1 := (Nat.succ_pred_eq_of_pos hS_pos).symm
      rw [List.ext_getElem_iff]
      refine ⟨by simp [ls]; omega, fun n hn1 hn2 ↦ ?_⟩
      simp only [ls, List.getElem_append, List.length_ofFn, List.getElem_ofFn,
        List.getElem_singleton]
      split_ifs with hlt
      · rfl
      · have hn_eq : n = S - 1 := by simp [ls] at hn1; omega
        subst hn_eq
        rw [← hS_eq]
    have hpos_S : ∀ r ∈ List.ofFn (fun i : Fin S ↦ lam₂ (i.val + 1)), 0 < r := by
      intro r hr
      rw [List.mem_ofFn] at hr
      rcases hr with ⟨i, rfl⟩
      rcases eq_or_lt_of_le (show i.val + 1 ≤ S from i.isLt) with hi | hi
      · rw [hi]; exact hS_pos_rate
      · exact (hpos (i.val + 1) (Finset.mem_range.mpr hi)).trans_le
          (hle (i.val + 1) (Finset.mem_range.mpr hi))
    rcases busyWeight_spec ν hsupp ls hls_pos with ⟨_, _, _, _, hw1_int, _⟩
    rcases busyWeight_spec ν hsupp (List.ofFn (fun i : Fin S ↦ lam₂ (i.val + 1))) hpos_S with
      ⟨_, _, _, _, hw2_int, _⟩
    rw [← tailBusy_eq_mnG1BusyServices ν lam₂ (S - 1),
      ← tailBusy_eq_mnG1BusyServices ν lam₂ S,
      tailBusy_eq_integral_busyWeight ν hsupp ls hls_pos ν hsupp,
      tailBusy_eq_integral_busyWeight ν hsupp (List.ofFn (fun i : Fin S ↦ lam₂ (i.val + 1)))
        hpos_S ν hsupp, ← hls_ext]
    refine integral_mono_ae hw1_int (hls_ext ▸ hw2_int) ?_
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (fun x hx ↦ by
      by_contra hpos_x
      exact hx (busyWeight_mono_cons ν hsupp hS_pos_rate ls hls_pos x
        (not_le.mp hpos_x).le)) hsupp
  have hW_cmp : mnG1BusyServices ν lam₁ (S - 1) ≤ mnG1BusyServices ν lam₂ S := by
    refine le_trans ?_ hW_step
    exact mnG1BusyServices_mono_rates hsupp
      (fun k hk ↦ hpos k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)))
      (fun k hk ↦ hle k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)))
  rw [mnG1StationaryProb_zero_of_pos ν lam₁ hS_pos,
    mnG1StationaryProb_zero_of_pos ν lam₂ (Nat.succ_pos S)]
  simp only [Nat.succ_sub_one]
  have hl0₁ : 0 < lam₁ 0 := hpos 0 (Finset.mem_range.mpr hS_pos)
  have hl0₂ : 0 < lam₂ 0 := hl0₁.trans_le (hle 0 (Finset.mem_range.mpr hS_pos))
  have hl0_le : lam₁ 0 ≤ lam₂ 0 := hle 0 (Finset.mem_range.mpr hS_pos)
  have hEX : 0 ≤ ∫ x, x ∂ν := by
    refine integral_nonneg_of_ae ?_
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp
  have hW₁_nn : 0 ≤ mnG1BusyServices ν lam₁ (S - 1) :=
    zero_le_one.trans (mnG1BusyServices_ge_one hsupp fun k hk ↦
      hpos k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)))
  have hden₁_pos : 0 < 1 + lam₁ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1) := by
    linarith [mul_nonneg (mul_nonneg hl0₁.le hEX) hW₁_nn]
  refine inv_anti₀ hden₁_pos ?_
  calc
    1 + lam₁ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1)
        ≤ 1 + lam₂ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₁ (S - 1) := by
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl0_le hEX) hW₁_nn]
    _ ≤ 1 + lam₂ 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam₂ S := by
      linarith [mul_le_mul_of_nonneg_left hW_cmp (mul_nonneg hl0₂.le hEX)]

/-- Capacity antitonicity of the empty-queue probability $P(0)$ in the finite-capacity
$M_n/G/1/S$ queue. -/
theorem mnG1StationaryProb_zero_antitone_capacity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {S₁ S₂ : ℕ}
    (hpos : ∀ k ∈ Finset.range S₂, 0 < lam k) (hS : S₁ ≤ S₂) :
    mnG1StationaryProb ν lam S₂ 0 ≤ mnG1StationaryProb ν lam S₁ 0 := by
  induction hS with
  | refl => exact le_rfl
  | @step m hm ih =>
      have hpos_m : ∀ k ∈ Finset.range m, 0 < lam k :=
        fun k hk ↦ hpos k
          (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self m)))
      have ih' := ih hpos_m
      have hm_pos : 0 < lam m := hpos m (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact (mnG1StationaryProb_zero_le_succ_capacity hsupp hpos_m (fun _ _ ↦ le_rfl) hm_pos).trans
        ih'

end Monotonicity

end ProbabilityTheory

end
