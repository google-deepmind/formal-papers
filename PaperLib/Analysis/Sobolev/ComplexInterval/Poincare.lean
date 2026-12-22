module

public import PaperLib.Analysis.Sobolev.ComplexInterval.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Poincaré Inequalities and Compactness on Bounded Complex Intervals

Proves the pointwise and `L²` single-endpoint Poincaré inequalities for classes vanishing at one
endpoint, the Dirichlet Poincaré inequality on `W^{1,2}_0(a, b; ℂ)`, Rellich--Kondrachov
compactness of `W12Complex.valueL` on `(a, b)`, and positive/negative boundary-trace witnesses on
`(0, 1)`.

## Main declarations

* `TauCeti.W12Complex.norm_intervalRepresentative_apply_le_of_left_eq_zero`,
  `TauCeti.W12Complex.norm_intervalRepresentative_apply_le_of_right_eq_zero`,
  `TauCeti.W12Complex.norm_value_le_mul_norm_grad_of_left_eq_zero`,
  `TauCeti.W12Complex.norm_value_le_mul_norm_grad_of_right_eq_zero`: pointwise and `L²`
  single-endpoint Poincaré inequalities.
* `TauCeti.W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule`: Dirichlet Poincaré
  inequality `‖value u‖ ≤ (b - a) * ‖grad u‖` on `W^{1,2}_0(a, b; ℂ)`.
* `TauCeti.W12Complex.isCompactOperator_valueL_interval`: Rellich--Kondrachov compactness of
  `W^{1,2}(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`.
* `TauCeti.W12Complex.exists_nonzero_w12ZeroSubmodule_unitInterval`,
  `TauCeti.W12Complex.exists_const_one_not_mem_w12ZeroSubmodule_unitInterval`: positive and negative
  boundary witnesses on `(0, 1)`.

## References

* Fathi Hassine, Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
  damping*, arXiv:1909.09838 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.W12Complex

open Filter _root_.MeasureTheory Set TopologicalSpace _root_.intervalIntegral TauCeti
open scoped ENNReal NNReal Topology

section PoincareAndCompactness

/-- **Single-endpoint pointwise Poincaré bound (left endpoint)**: if `u(a) = 0`, then for all
`t ∈ [a, b]`, `‖u(t)‖ ≤ √(b - a) * ‖grad u‖`. -/
theorem norm_intervalRepresentative_apply_le_of_left_eq_zero {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (ha : intervalRepresentative hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) (t : Icc a b) :
    ‖intervalRepresentative hab u t‖ ≤ Real.sqrt (b - a) * ‖grad u‖ := by
  have hftc := integral_grad_eq_intervalRepresentative_sub hab u ⟨a, left_mem_Icc.2 hab.le⟩ t
  rw [ha, sub_zero] at hftc
  have h1 : ‖intervalRepresentative hab u t‖ ≤ ∫ s in Ioc a t.val, ‖grad u s‖ := by
    rw [← hftc, intervalIntegral.integral_of_le t.property.1]
    exact norm_integral_le_integral_norm _
  have hcs : ∫ s in Ioc a t.val, ‖grad u s‖ ≤
      Real.sqrt (t.val - a) * Real.sqrt (∫ s in Ioc a t.val, ‖grad u s‖ ^ 2) := by
    have hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc a t.val)) :=
      memLp_const 1
    have hmem_g : MemLp (fun s ↦ ‖grad u s‖) 2 (volume.restrict (Ioc a t.val)) := by
      have hm : MemLp (fun s ↦ ‖grad u s‖) 2 (volume.restrict (Ioo a b)) :=
        (Lp.memLp (grad u)).norm
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm
      exact hm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right t.property.2) le_rfl)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      ⟨by norm_num, by norm_num, by norm_num⟩
      (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa using hmem_one) (by simpa using hmem_g)
    simpa [Real.rpow_two, MeasureTheory.integral_const,
      Real.volume_real_Ioc_of_le t.property.1, Real.sqrt_eq_rpow] using hholder
  have hint_le : ∫ s in Ioc a t.val, ‖grad u s‖ ^ 2 ≤ ‖grad u‖ ^ 2 := by
    have hsq : ∫ s in Ioo a b, ‖grad u s‖ ^ 2 = ‖grad u‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq (grad u)
    rw [← hsq, ← integral_Ioc_eq_integral_Ioo]
    have hfull : IntegrableOn (fun s ↦ ‖grad u s‖ ^ 2) (Ioc a b) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (Lp.memLp (grad u)).norm.integrable_sq
    exact setIntegral_mono_set hfull (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans t.property.2⟩)
  calc ‖intervalRepresentative hab u t‖
      ≤ Real.sqrt (t.val - a) * Real.sqrt (∫ s in Ioc a t.val, ‖grad u s‖ ^ 2) := h1.trans hcs
    _ ≤ Real.sqrt (b - a) * Real.sqrt (‖grad u‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (by linarith [t.property.2]))
          (Real.sqrt_le_sqrt hint_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (b - a) * ‖grad u‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- **Single-endpoint pointwise Poincaré bound (right endpoint)**: if `u(b) = 0`, then for all
`t ∈ [a, b]`, `‖u(t)‖ ≤ √(b - a) * ‖grad u‖`. -/
theorem norm_intervalRepresentative_apply_le_of_right_eq_zero {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hb : intervalRepresentative hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) (t : Icc a b) :
    ‖intervalRepresentative hab u t‖ ≤ Real.sqrt (b - a) * ‖grad u‖ := by
  have hftc := integral_grad_eq_intervalRepresentative_sub hab u t ⟨b, right_mem_Icc.2 hab.le⟩
  rw [hb, zero_sub] at hftc
  have h1 : ‖intervalRepresentative hab u t‖ ≤ ∫ s in Ioc t.val b, ‖grad u s‖ := by
    rw [← norm_neg (intervalRepresentative hab u t), ← hftc,
      intervalIntegral.integral_of_le t.property.2]
    exact norm_integral_le_integral_norm _
  have hcs : ∫ s in Ioc t.val b, ‖grad u s‖ ≤
      Real.sqrt (b - t.val) * Real.sqrt (∫ s in Ioc t.val b, ‖grad u s‖ ^ 2) := by
    have hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc t.val b)) :=
      memLp_const 1
    have hmem_g : MemLp (fun s ↦ ‖grad u s‖) 2 (volume.restrict (Ioc t.val b)) := by
      have hm : MemLp (fun s ↦ ‖grad u s‖) 2 (volume.restrict (Ioo a b)) :=
        (Lp.memLp (grad u)).norm
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm
      exact hm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left t.property.1) le_rfl)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      ⟨by norm_num, by norm_num, by norm_num⟩
      (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa using hmem_one) (by simpa using hmem_g)
    simpa [Real.rpow_two, MeasureTheory.integral_const,
      Real.volume_real_Ioc_of_le t.property.2, Real.sqrt_eq_rpow] using hholder
  have hint_le : ∫ s in Ioc t.val b, ‖grad u s‖ ^ 2 ≤ ‖grad u‖ ^ 2 := by
    have hsq : ∫ s in Ioo a b, ‖grad u s‖ ^ 2 = ‖grad u‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq (grad u)
    rw [← hsq, ← integral_Ioc_eq_integral_Ioo]
    have hfull : IntegrableOn (fun s ↦ ‖grad u s‖ ^ 2) (Ioc a b) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (Lp.memLp (grad u)).norm.integrable_sq
    exact setIntegral_mono_set hfull (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ ⟨t.property.1.trans_lt hx.1, hx.2⟩)
  calc ‖intervalRepresentative hab u t‖
      ≤ Real.sqrt (b - t.val) * Real.sqrt (∫ s in Ioc t.val b, ‖grad u s‖ ^ 2) := h1.trans hcs
    _ ≤ Real.sqrt (b - a) * Real.sqrt (‖grad u‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (by linarith [t.property.1]))
          (Real.sqrt_le_sqrt hint_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (b - a) * ‖grad u‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- **Single-endpoint `L²` Poincaré inequality (left endpoint)**: if `u(a) = 0`, then
`‖value u‖ ≤ (b - a) * ‖grad u‖`. -/
theorem norm_value_le_mul_norm_grad_of_left_eq_zero {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (ha : intervalRepresentative hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ‖value u‖ ≤ (b - a) * ‖grad u‖ := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hsq : ∫ t in Ioo a b, ‖value u t‖ ^ 2 = ‖value u‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq (value u)
  rw [← hsq]
  have hae : (fun t ↦ ‖value u t‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ‖intervalRepresentative hab u (projIcc a b hab.le t)‖ ^ 2 := by
    filter_upwards [value_ae_eq_intervalRepresentative hab u] with t ht; rw [ht]
  rw [integral_congr_ae hae]
  have hconst_le : ∫ _t in Ioo a b, (Real.sqrt (b - a) * ‖grad u‖) ^ 2 =
      ((b - a) * ‖grad u‖) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal hba, mul_pow, Real.sq_sqrt hba]
    ring
  rw [← hconst_le]
  refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
    fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_intervalRepresentative_apply_le_of_left_eq_zero hab ha (projIcc a b hab.le t)) 2
  have hcont : ContinuousOn (fun t ↦ ‖intervalRepresentative hab u (projIcc a b hab.le t)‖ ^ 2)
      (Icc a b) :=
    (((intervalRepresentative hab u).continuous.comp continuous_projIcc).norm.pow 2).continuousOn
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- **Single-endpoint `L²` Poincaré inequality (right endpoint)**: if `u(b) = 0`, then
`‖value u‖ ≤ (b - a) * ‖grad u‖`. -/
theorem norm_value_le_mul_norm_grad_of_right_eq_zero {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hb : intervalRepresentative hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ‖value u‖ ≤ (b - a) * ‖grad u‖ := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hsq : ∫ t in Ioo a b, ‖value u t‖ ^ 2 = ‖value u‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq (value u)
  rw [← hsq]
  have hae : (fun t ↦ ‖value u t‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ‖intervalRepresentative hab u (projIcc a b hab.le t)‖ ^ 2 := by
    filter_upwards [value_ae_eq_intervalRepresentative hab u] with t ht; rw [ht]
  rw [integral_congr_ae hae]
  have hconst_le : ∫ _t in Ioo a b, (Real.sqrt (b - a) * ‖grad u‖) ^ 2 =
      ((b - a) * ‖grad u‖) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal hba, mul_pow, Real.sq_sqrt hba]
    ring
  rw [← hconst_le]
  refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
    fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_intervalRepresentative_apply_le_of_right_eq_zero hab hb (projIcc a b hab.le t)) 2
  have hcont : ContinuousOn (fun t ↦ ‖intervalRepresentative hab u (projIcc a b hab.le t)‖ ^ 2)
      (Icc a b) :=
    (((intervalRepresentative hab u).continuous.comp continuous_projIcc).norm.pow 2).continuousOn
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- **Dirichlet Poincaré inequality on `(a, b)` for `W^{1,2}_0(a, b; ℂ)`**:
`‖value u‖ ≤ (b - a) * ‖grad u‖` whenever `a < b`. -/
theorem norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hu : u ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ‖value u‖ ≤ (b - a) * ‖grad u‖ :=
  norm_value_le_mul_norm_grad_of_left_eq_zero hab
    (by
      have htr := (mem_w12ZeroSubmodule_iff_intervalTraceL hab u).1 hu
      simpa [intervalTraceL_apply] using congrArg Prod.fst htr)

/-- **Rellich--Kondrachov compactness on `(a, b)` for `W^{1,2}(a, b; ℂ)`**: `W12Complex.valueL`
is a compact operator `W^{1,2}(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
theorem isCompactOperator_valueL_interval {a b : ℝ} (hab : a < b) :
    IsCompactOperator (valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let Kre : W12Complex volume Ω →L[ℝ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
    (ofRealLpCLM volume Ω).comp (W1p.value.comp reL)
  let Kim : W12Complex volume Ω →L[ℝ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
    (iMulOfRealLpCLM volume Ω).comp (W1p.value.comp imL)
  have hK1 : IsCompactOperator Kre :=
    ((W1p.isCompactOperator_valueL_interval (a := a) (b := b) (p := 2) ENNReal.ofNat_ne_top hab
      ).comp_clm reL).clm_comp (ofRealLpCLM volume Ω)
  have hK2 : IsCompactOperator Kim :=
    ((W1p.isCompactOperator_valueL_interval (a := a) (b := b) (p := 2) ENNReal.ofNat_ne_top hab
      ).comp_clm imL).clm_comp (iMulOfRealLpCLM volume Ω)
  change IsCompactOperator (Kre + Kim)
  exact hK1.add hK2

end PoincareAndCompactness

section Witnesses

/-- Positive witness: `x ↦ x(1 - x)` belongs to `W^{1,2}_0(0, 1; ℂ)` with nonzero `L²` value and
nonzero weak derivative. -/
theorem exists_nonzero_w12ZeroSubmodule_unitInterval :
    ∃ u : W12Complex volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩,
      u ∈ w12ZeroSubmodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ∧
        W12Complex.value u ≠ 0 ∧ W12Complex.grad u ≠ 0 := by
  have hmem : IsInH1ZeroInterval 0 1 (intervalArch 0 1) := isInH1ZeroInterval_intervalArch 0 1
  obtain ⟨u, huv, -, -⟩ :=
    W12Complex.exists_of_isInH1Interval (a := 0) (b := 1) zero_lt_one hmem.isInH1Interval
  have hu0 : u ∈ w12ZeroSubmodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
    W12Complex.mem_w12ZeroSubmodule_of_exists_isInH1ZeroInterval zero_lt_one hmem huv
  refine ⟨u, hu0, ?_, ?_⟩
  · intro hv0
    have harch0 : intervalArch 0 1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℂ) :=
      huv.symm.trans (hv0 ▸ Lp.coeFn_zero ℂ 2 _)
    have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, hxI⟩ := (harch0.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hre : (x - 0) * (1 - x) = 0 := by
      simpa [intervalArch_apply] using congrArg Complex.re hx0
    nlinarith [hxI.1, hxI.2]
  · intro hg0
    have hu_zero : W12Complex.value u = 0 := by
      rw [← norm_le_zero_iff]
      have hp := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
        (a := 0) (b := 1) zero_lt_one hu0
      simpa [hg0] using hp
    have harch0 : intervalArch 0 1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℂ) :=
      huv.symm.trans (hu_zero ▸ Lp.coeFn_zero ℂ 2 _)
    have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, hxI⟩ := (harch0.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hre : (x - 0) * (1 - x) = 0 := by
      simpa [intervalArch_apply] using congrArg Complex.re hx0
    nlinarith [hxI.1, hxI.2]

/-- Negative boundary-trace witness: constant `1` belongs to `W^{1,2}(0, 1; ℂ)` with zero weak
derivative, yet lies outside `W^{1,2}_0(0, 1; ℂ)`. -/
theorem exists_const_one_not_mem_w12ZeroSubmodule_unitInterval :
    ∃ u : W12Complex volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩,
      W12Complex.grad u = 0 ∧ W12Complex.value u ≠ 0 ∧
        u ∉ w12ZeroSubmodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := by
  obtain ⟨u, huv, hug, hrep⟩ := W12Complex.exists_of_isInH1Interval (a := 0) (b := 1) zero_lt_one
    (isInH1Interval_one 0 1)
  refine ⟨u, Lp.ext ?_, ?_, ?_⟩
  · refine hug.trans ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
    rw [deriv_const, hx, Pi.zero_apply]
  · intro hv0
    have h1 : (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℂ) :=
      huv.symm.trans (hv0 ▸ Lp.coeFn_zero ℂ 2 _)
    have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, _⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact one_ne_zero hx0
  · intro hmem
    have htr := (W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL zero_lt_one u).1 hmem
    have h0 := congrArg Prod.fst htr
    rw [W12Complex.intervalTraceL_apply] at h0
    dsimp only at h0
    rw [hrep _] at h0
    exact one_ne_zero h0

end Witnesses

end TauCeti.W12Complex

end
