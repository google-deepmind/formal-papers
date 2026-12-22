module

public import PaperLib.MeasureTheory.Function.Lp.Dual
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.SequenceSpace
public import TauCeti.Analysis.Normed.Operator.Nuclear

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.ApproximationProperty.TensorProduct
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Metric Approximation Property and Integral Kernel Representation of Nuclear Operators on `Lᵖ`

This module establishes the metric approximation property for Lebesgue spaces `Lᵖ(μ)`
(`1 ≤ p < ∞`), defines the canonical nuclear trace functional on Banach spaces with the
approximation property, and proves Delgado's integral kernel characterization and diagonal trace
formula for nuclear operators between `Lᵖ` spaces on `σ`-finite measure spaces (as well as their
discrete `ℓᵖ` counterparts).

## Main declarations

* `MeasureTheory.Lp.hasMetricApproximationProperty`: `Lᵖ(μ)` has the metric approximation property
  for all `1 ≤ p < ∞` and arbitrary measures `μ`.
* `NormedSpace.nuclearTraceCLM`, `NormedSpace.nuclearTrace`, `NormedSpace.nuclearTrace_def`,
  `NormedSpace.nuclearTrace_of_not_mem`, `NormedSpace.nuclearTrace_eq_tsum_of_hasSum`,
  `NormedSpace.nuclearTrace_add`, `NormedSpace.nuclearTrace_smul`:
  the well-defined nuclear trace on Banach spaces with the approximation property.
* `MeasureTheory.Lp.ae_summable_kernel_of_summable_norm_mul`,
  `MeasureTheory.Lp.mem_nuclearOperators_iff_exists_kernel`,
  `MeasureTheory.Lp.nuclearTrace_eq_integral_diag`:
  Delgado's integral kernel characterization of nuclear operators `L^{p₁}(μ₁) → L^{p₂}(μ₂)` on
  `σ`-finite measure spaces and the diagonal integral trace formula `tr(T) = ∫ K(x, x) dμ(x)`.
* `lp.summable_kernel_of_summable_norm_mul`, `lp.mem_nuclearOperators_iff_exists_kernel`,
  `lp.nuclearTrace_eq_tsum_diag`, `lp.nuclearTrace_eq_tsum_single`:
  discrete kernel matrix characterization and diagonal trace formula on `ℓᵖ`.
* `MeasureTheory.Lp.nuclearKernel_volume_witness`, `lp.nuclearKernel_nat_witness`:
  concrete non-vacuity witnesses on `L¹(ℝ)` and `ℓ¹(ℕ)`.

## References

* Shyam Swarup Mondal, *Boundedness and Nuclearity of pseudo-differential operators on
  Homogeneous Trees*, arXiv:2111.11685 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal TensorProduct Topology

/-! ### Metric approximation property for `MeasureTheory.Lp` -/

namespace MeasureTheory.Lp

section MAP

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}

private theorem coeFn_finset_sum {ι : Type*} {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp 𝕜 p μ) :
    ((∑ i ∈ s, f i : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ] ∑ i ∈ s, (f i : α → 𝕜) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero 𝕜 p μ
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
      simp only [Pi.add_apply] at hx1 ⊢
      rw [hx1, hx2]

private def setIntegralFunctional (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    StrongDual 𝕜 (Lp 𝕜 p μ) :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p (indicatorConstLp q hs hμs (1 : 𝕜))

private theorem setIntegralFunctional_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (f : Lp 𝕜 p μ) :
    setIntegralFunctional p q hs hμs f = ∫ x in s, f x ∂μ := by
  rw [setIntegralFunctional, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμs) (c := (1 : 𝕜))] with x hx
  simp only [ContinuousLinearMap.mul_apply', hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

private def partitionProj {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    {A : ι → Set α} (hA_meas : ∀ i, MeasurableSet (A i)) (hA_fin : ∀ i, μ (A i) ≠ ∞) :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  ∑ i : ι,
    (((μ.real (A i))⁻¹ : 𝕜) • setIntegralFunctional p q (hA_meas i) (hA_fin i)).smulRight
      (indicatorConstLp p (hA_meas i) (hA_fin i) (1 : 𝕜))

private theorem partitionProj_finiteRange {ι : Type*} [Fintype ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    {A : ι → Set α} (hA_meas : ∀ i, MeasurableSet (A i)) (hA_fin : ∀ i, μ (A i) ≠ ∞) :
    (partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin).toLinearMap.HasFiniteRange := by
  let e : ι → Lp 𝕜 p μ := fun i ↦ indicatorConstLp p (hA_meas i) (hA_fin i) (1 : 𝕜)
  have hsub : LinearMap.range
      (partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin).toLinearMap ≤
      Submodule.span 𝕜 (Set.range e) := by
    rintro _ ⟨f, rfl⟩
    rw [ContinuousLinearMap.coe_coe, partitionProj, sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Set.mem_range_self i)
  exact (Submodule.fg_span (Set.finite_range e)).of_le hsub

private theorem partitionProj_coeFn {ι : Type*} [Fintype ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    {A : ι → Set α} (hA_meas : ∀ i, MeasurableSet (A i)) (hA_fin : ∀ i, μ (A i) ≠ ∞)
    (f : Lp 𝕜 p μ) :
    (partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin f : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∑ i : ι,
        (((μ.real (A i))⁻¹ : 𝕜) * ∫ y in A i, f y ∂μ) *
          (A i).indicator (fun _ ↦ (1 : 𝕜)) x := by
  have hsum :
      (partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin f : α → 𝕜) =ᵐ[μ]
        ∑ i : ι,
          ((((μ.real (A i))⁻¹ : 𝕜) • setIntegralFunctional p q (hA_meas i) (hA_fin i)).smulRight
            (indicatorConstLp p (hA_meas i) (hA_fin i) (1 : 𝕜)) f : α → 𝕜) := by
    rw [partitionProj, sum_apply]
    exact coeFn_finset_sum Finset.univ _
  have hterm : ∀ i : ι,
      ((((μ.real (A i))⁻¹ : 𝕜) • setIntegralFunctional p q (hA_meas i) (hA_fin i)).smulRight
        (indicatorConstLp p (hA_meas i) (hA_fin i) (1 : 𝕜)) f : α → 𝕜) =ᵐ[μ]
        fun x ↦ (((μ.real (A i))⁻¹ : 𝕜) * ∫ y in A i, f y ∂μ) *
          (A i).indicator (fun _ ↦ (1 : 𝕜)) x := by
    intro i
    have h1 := Lp.coeFn_smul
      ((((μ.real (A i))⁻¹ : 𝕜) • setIntegralFunctional p q (hA_meas i) (hA_fin i)) f)
      (indicatorConstLp p (hA_meas i) (hA_fin i) (1 : 𝕜))
    have h2 := indicatorConstLp_coeFn (μ := μ) (p := p) (hs := hA_meas i)
      (hμs := hA_fin i) (c := (1 : 𝕜))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      setIntegralFunctional_apply, smul_eq_mul, Pi.smul_apply] at hx1 ⊢
    rw [hx1, hx2]
  have hall : ∀ᵐ x ∂μ, ∀ i : ι,
      ((((μ.real (A i))⁻¹ : 𝕜) • setIntegralFunctional p q (hA_meas i) (hA_fin i)).smulRight
        (indicatorConstLp p (hA_meas i) (hA_fin i) (1 : 𝕜)) f : α → 𝕜) x =
        (((μ.real (A i))⁻¹ : 𝕜) * ∫ y in A i, f y ∂μ) *
          (A i).indicator (fun _ ↦ (1 : 𝕜)) x :=
    ae_all_iff.2 hterm
  filter_upwards [hsum, hall] with x hx_sum hx_all
  rw [hx_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hx_all i

private theorem norm_partitionProj_le {ι : Type*} [Fintype ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : q.HolderConjugate p] (hp : p ≠ ∞)
    {A : ι → Set α} (hA_meas : ∀ i, MeasurableSet (A i)) (hA_fin : ∀ i, μ (A i) ≠ ∞)
    (hA_disj : Pairwise (Function.onFun Disjoint A)) :
    ‖partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin‖ ≤ 1 := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos |>.1 ?_
  let c : ι → 𝕜 := fun i ↦ ((μ.real (A i))⁻¹ : 𝕜) * ∫ y in A i, f y ∂μ
  have hpoint : ∀ x : α,
      ‖∑ i : ι, c i * (A i).indicator (fun _ ↦ (1 : 𝕜)) x‖ ^ p.toReal =
        ∑ i : ι, (A i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) x := by
    intro x
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i₀, hxi₀⟩ := hx
      have huniq : ∀ i : ι, i ≠ i₀ → x ∉ A i := fun i hne hxi ↦ (hA_disj hne).le_bot ⟨hxi, hxi₀⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [huniq i hne]) (by simp),
        Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [huniq i hne]) (by simp)]
      simp [hxi₀]
    · push Not at hx
      simp [hx, Real.zero_rpow hp_pos.ne']
  have hnorm_eq : ∀ u : Lp 𝕜 p μ, ‖u‖ ^ p.toReal = ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
    intro u
    have h1 := congrArg ENNReal.toReal
      (MemLp.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) (Lp.memLp u) hp₀ hp)
    change (eLpNorm (u : α → 𝕜) p μ ^ p.toReal).toReal = ‖∫ x, ‖u x‖ ^ p.toReal ∂μ‖ₑ.toReal at h1
    rw [Lp.norm_def, ENNReal.toReal_rpow, h1, toReal_eNorm,
      Real.norm_of_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hnorm_Pf :
      ‖partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin f‖ ^ p.toReal =
        ∑ i : ι, ‖c i‖ ^ p.toReal * μ.real (A i) := by
    rw [hnorm_eq]
    have hcongr :
        (fun x ↦ ‖(partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin f : α → 𝕜) x‖ ^
          p.toReal) =ᵐ[μ]
          fun x ↦ ∑ i : ι, (A i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) x := by
      filter_upwards [partitionProj_coeFn p q hA_meas hA_fin f] with x hx
      rw [hx, hpoint]
    rw [integral_congr_ae hcongr]
    have hsum_int : ∀ s : Finset ι,
        Integrable (fun x ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) x) μ ∧
        ∫ x, ∑ i ∈ s, (A i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) x ∂μ =
          ∑ i ∈ s, ∫ x, (A i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) x ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have ha_int : Integrable ((A a).indicator fun _ ↦ ‖c a‖ ^ p.toReal) μ :=
            (integrableOn_const (hs := hA_fin a)).integrable_indicator (hA_meas a)
          simp only [Finset.sum_insert ha]
          exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
    rw [(hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hA_meas i), setIntegral_const, smul_eq_mul, mul_comm]
  have hterm_le : ∀ i : ι, ‖c i‖ ^ p.toReal * μ.real (A i) ≤ ∫ x in A i, ‖f x‖ ^ p.toReal ∂μ := by
    intro i
    by_cases hμi : μ.real (A i) = 0
    · simp only [hμi, mul_zero]
      exact setIntegral_nonneg (hA_meas i) fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    · have hμi_pos : 0 < μ.real (A i) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμi)
      let ind := indicatorConstLp ∞ (hA_meas i) (hA_fin i) (1 : 𝕜)
      let fi : Lp 𝕜 p μ := ind • f
      have hfi_ae : (fi : α → 𝕜) =ᵐ[μ] (A i).indicator f := by
        filter_upwards [Lp.coeFn_lpSMul (r := p) ind f,
          indicatorConstLp_coeFn (p := ∞) (hs := hA_meas i) (hμs := hA_fin i) (c := (1 : 𝕜))] with
          x h1 h2
        rw [h1]
        change ind x • f x = (A i).indicator f x
        rw [h2, smul_eq_mul]
        by_cases hxi : x ∈ A i <;> simp [hxi]
      have hint_eq : ∫ y in A i, f y ∂μ =
          setIntegralFunctional p q (hA_meas i) (hA_fin i) fi := by
        rw [setIntegralFunctional_apply, ← integral_indicator (hA_meas i),
          ← integral_indicator (hA_meas i)]
        refine integral_congr_ae ?_
        filter_upwards [hfi_ae] with x hx
        by_cases hxi : x ∈ A i <;> simp [hxi, hx]
      have hpair_le : ‖setIntegralFunctional p q (hA_meas i) (hA_fin i) fi‖ ≤
          μ.real (A i) ^ (1 / q.toReal) * ‖fi‖ := by
        rw [setIntegralFunctional, ContinuousLinearMap.lpPairing_eq_integral]
        have hholder := TauCeti.enorm_integral_mul_le (μ := μ) (p := q) (q := p)
          (u := fun x ↦ (indicatorConstLp q (hA_meas i) (hA_fin i) (1 : 𝕜)) x)
          (v := fun x ↦ fi x)
        have hreal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)) hholder
        rw [toReal_eNorm, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal
        have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
        have hind_norm : ‖indicatorConstLp q (hA_meas i) (hA_fin i) (1 : 𝕜)‖ =
            μ.real (A i) ^ (1 / q.toReal) := by
          by_cases hq_top : q = ∞
          · subst hq_top
            simp [norm_indicatorConstLp_top (ENNReal.toReal_ne_zero.1 hμi).1]
          · simp [norm_indicatorConstLp hq0 hq_top]
        simpa only [ContinuousLinearMap.mul_apply', hind_norm] using hreal
      have hci_le : ‖c i‖ ≤ (μ.real (A i))⁻¹ * μ.real (A i) ^ (1 / q.toReal) * ‖fi‖ := by
        have hnorm_inv : ‖((μ.real (A i))⁻¹ : 𝕜)‖ = (μ.real (A i))⁻¹ := by
          simp [abs_of_pos hμi_pos]
        simp only [c, norm_mul, hnorm_inv, hint_eq]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpair_le (inv_nonneg.2 hμi_pos.le)
      have hfi_norm : ‖fi‖ ^ p.toReal = ∫ x in A i, ‖f x‖ ^ p.toReal ∂μ := by
        rw [hnorm_eq fi, ← integral_indicator (hA_meas i)]
        refine integral_congr_ae ?_
        filter_upwards [hfi_ae] with x hx
        rw [hx]
        by_cases hxi : x ∈ A i <;> simp [hxi, Real.zero_rpow hp_pos.ne']
      have hexp : -p.toReal + p.toReal / q.toReal + 1 = 0 := by
        by_cases hq_top : q = ∞
        · subst hq_top
          have hp_eq1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
          subst hp_eq1; simp
        · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 fun hp_eq1 ↦ hq_top
            ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).2 hp_eq1.symm)
          have hp_one : 1 < p.toReal := by
            rw [← ENNReal.toReal_one]
            exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp_gt1
          have hinv := (hpq.symm.toReal hp_one).inv_add_inv_eq_one
          field_simp at hinv ⊢; ring_nf at hinv ⊢; linarith
      calc ‖c i‖ ^ p.toReal * μ.real (A i)
          ≤ ((μ.real (A i))⁻¹ * μ.real (A i) ^ (1 / q.toReal) * ‖fi‖) ^ p.toReal * μ.real (A i) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hci_le hp_pos.le)
              hμi_pos.le
        _ = (μ.real (A i) ^ (-p.toReal + p.toReal / q.toReal + 1)) * ‖fi‖ ^ p.toReal := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              Real.mul_rpow (inv_nonneg.2 hμi_pos.le) (by positivity),
              ← Real.rpow_neg_one, ← Real.rpow_mul hμi_pos.le, ← Real.rpow_mul hμi_pos.le,
              neg_one_mul, one_div_mul_eq_div, ← Real.rpow_add hμi_pos,
              mul_right_comm _ (‖fi‖ ^ p.toReal) (μ.real (A i)), ← Real.rpow_add_one hμi_pos.ne']
        _ = ∫ x in A i, ‖f x‖ ^ p.toReal ∂μ := by
            rw [hexp, Real.rpow_zero, one_mul, hfi_norm]
  rw [hnorm_Pf]
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ :=
    (Lp.memLp f).integrable_norm_rpow hp₀ hp
  calc ∑ i : ι, ‖c i‖ ^ p.toReal * μ.real (A i)
      ≤ ∑ i : ι, ∫ x in A i, ‖f x‖ ^ p.toReal ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = ∫ x in ⋃ i ∈ (Finset.univ : Finset ι), A i, ‖f x‖ ^ p.toReal ∂μ :=
        (integral_biUnion_finset Finset.univ (fun i _ ↦ hA_meas i)
          (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hf_int.integrableOn)).symm
    _ ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ :=
        setIntegral_le_integral hf_int (Eventually.of_forall fun x ↦
          Real.rpow_nonneg (norm_nonneg _) _)
    _ = ‖f‖ ^ p.toReal := (hnorm_eq f).symm

private theorem measure_preimage_ne_top_of_memLp {s : SimpleFunc α 𝕜} {p : ℝ≥0∞}
    (hs : MemLp s p μ) (hp₀ : p ≠ 0) (hp : p ≠ ∞) {c : 𝕜} (hc : c ≠ 0) :
    μ (s ⁻¹' {c}) ≠ ∞ := by
  have hmeas : MeasurableSet (s ⁻¹' {c}) := s.measurableSet_preimage {c}
  have hfin := (hs.integrable_norm_rpow hp₀ hp).2
  rw [HasFiniteIntegral] at hfin
  intro hinf
  have hcongr : EqOn (fun x ↦ ‖‖s x‖ ^ p.toReal‖ₑ) (fun _ ↦ ‖‖c‖ ^ p.toReal‖ₑ) (s ⁻¹' {c}) :=
    fun x hx ↦ by dsimp only; rw [Set.mem_preimage.1 hx]
  have hlint : ∫⁻ x in s ⁻¹' {c}, ‖‖s x‖ ^ p.toReal‖ₑ ∂μ = ∞ := by
    rw [setLIntegral_congr_fun hmeas hcongr, lintegral_const, Measure.restrict_apply_univ, hinf]
    exact ENNReal.mul_top
      (eNorm_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hc) p.toReal).ne').ne'
  exact not_lt_of_ge (hlint ▸ setLIntegral_le_lintegral _ _) hfin

end MAP

/-- For `1 ≤ p < ∞` and any measure `μ`, the Lebesgue space `Lᵖ(μ)` has the metric approximation
property via conditional-expectation projections onto finite measurable partitions. -/
theorem hasMetricApproximationProperty {α : Type*} [MeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : Measure α) :
    TauCeti.HasMetricApproximationProperty 𝕜 (Lp 𝕜 p μ) := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let q : ℝ≥0∞ := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hqp : q.HolderConjugate p := hpq.symm
  rw [TauCeti.hasMetricApproximationProperty_iff, TauCeti.hasBoundedApproximationPropertyWith_iff]
  intro K hK ε hε
  obtain ⟨F₀, hF₀_fin, hKF⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 5) (by positivity)
  let F : Finset (Lp 𝕜 p μ) := hF₀_fin.toFinset
  have hs_ex : ∀ g : F, ∃ s : Lp.simpleFunc 𝕜 p μ, dist (s : Lp 𝕜 p μ) (g : Lp 𝕜 p μ) < ε / 5 := by
    intro g
    obtain ⟨s, hs⟩ :=
      (Lp.simpleFunc.denseRange hp).exists_dist_lt (g : Lp 𝕜 p μ) (by positivity : 0 < ε / 5)
    exact ⟨s, by rwa [dist_comm]⟩
  choose s hs_dist using hs_ex
  let σ : F → SimpleFunc α 𝕜 := fun g ↦ Lp.simpleFunc.toSimpleFunc (s g)
  let Φ : α → (F → 𝕜) := fun x g ↦ σ g x
  let W : Finset (F → 𝕜) := (Fintype.piFinset fun g : F ↦ (σ g).range).erase 0
  let A : W → Set α := fun w ↦ Φ ⁻¹' {w.val}
  have hA_meas : ∀ w : W, MeasurableSet (A w) := by
    intro w
    have heq : A w = ⋂ g : F, σ g ⁻¹' {w.val g} := by ext x; simp [A, Φ, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun g ↦ (σ g).measurableSet_preimage {w.val g}
  have hA_fin : ∀ w : W, μ (A w) ≠ ∞ := by
    intro w
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase w.property)
    have hsub : A w ⊆ σ g₀ ⁻¹' {w.val g₀} := fun x hx ↦
      Set.mem_preimage.2 (congr_fun (Set.mem_preimage.1 hx) g₀)
    exact ne_top_of_le_ne_top
      (measure_preimage_ne_top_of_memLp (Lp.simpleFunc.memLp (s g₀)) hp₀ hp hg₀)
      (measure_mono hsub)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun _ _ hne ↦
    Set.disjoint_left.2 fun _ hx₁ hx₂ ↦
      hne (Subtype.ext ((Set.mem_preimage.1 hx₁).symm.trans (Set.mem_preimage.1 hx₂)))
  let P := partitionProj (𝕜 := 𝕜) (μ := μ) p q hA_meas hA_fin
  have hP_fix : ∀ g : F, P (s g : Lp 𝕜 p μ) = (s g : Lp 𝕜 p μ) := by
    intro g
    refine Lp.ext ?_
    have hint_w : ∀ w : W, ∫ y in A w, (s g : Lp 𝕜 p μ) y ∂μ = (μ.real (A w) : 𝕜) * w.val g := by
      intro w
      have h1 : ((s g : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ.restrict (A w)] (σ g : α → 𝕜) :=
        ae_restrict_of_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun (s g)).symm
      have hcongr : ((s g : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ.restrict (A w)] fun _ ↦ w.val g := by
        filter_upwards [h1, ae_restrict_mem (hA_meas w)] with x hx1 hx2
        rw [hx1]
        exact congr_fun (Set.mem_preimage.1 hx2) g
      rw [integral_congr_ae hcongr, setIntegral_const, RCLike.real_smul_eq_coe_mul]
    have hnull_union : ∀ᵐ x ∂μ, ∀ w : W, μ (A w) = 0 → x ∉ A w := by
      refine ae_all_iff.2 fun w ↦ ?_
      by_cases hw0 : μ (A w) = 0
      · have hnot : ∀ᵐ x ∂μ, x ∉ A w := ae_iff.2 (by simpa using hw0)
        filter_upwards [hnot] with x hx _; exact hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hw0
    filter_upwards [partitionProj_coeFn p q hA_meas hA_fin (s g : Lp 𝕜 p μ),
      (Lp.simpleFunc.toSimpleFunc_eq_toFun (s g)).symm, hnull_union] with x hxP hxs hxnull
    rw [hxP, hxs]
    change _ = Φ x g
    by_cases hΦ0 : Φ x = 0
    · rw [congr_fun hΦ0 g]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hxw : x ∉ A w := fun hx ↦
        Finset.ne_of_mem_erase w.property ((Set.mem_preimage.1 hx).symm.trans hΦ0)
      simp [hxw]
    · have hΦ_mem : Φ x ∈ W :=
        Finset.mem_erase.2 ⟨hΦ0, Fintype.mem_piFinset.2 fun g' ↦ (σ g').mem_range_self x⟩
      let w₀ : W := ⟨Φ x, hΦ_mem⟩
      have hxw₀ : x ∈ A w₀ := Set.mem_preimage.2 rfl
      have hμreal_w₀ : μ.real (A w₀) ≠ 0 :=
        ENNReal.toReal_ne_zero.2 ⟨fun h0 ↦ hxnull w₀ h0 hxw₀, hA_fin w₀⟩
      rw [Finset.sum_eq_single w₀
        (fun w _ hne ↦ by
          have hxw : x ∉ A w := fun hx ↦ hne (Subtype.ext ((Set.mem_preimage.1 hx).symm))
          simp [hxw])
        (by simp)]
      simp only [hint_w w₀, hxw₀, indicator_of_mem, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 hμreal_w₀), one_mul]
  refine ⟨P, partitionProj_finiteRange p q hA_meas hA_fin,
    norm_partitionProj_le p q hp hA_meas hA_fin hA_disj, fun f hfK ↦ ?_⟩
  obtain ⟨g, hgF₀, hfg⟩ := Set.mem_iUnion₂.1 (hKF hfK)
  let g' : F := ⟨g, hF₀_fin.mem_toFinset.2 hgF₀⟩
  have hsg : ‖(s g' : Lp 𝕜 p μ) - g‖ < ε / 5 := by
    have h := hs_dist g'
    rwa [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] at h
  have hfg' : ‖f - g‖ < ε / 5 := by
    have h := Metric.mem_ball.1 hfg
    rwa [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] at h
  calc ‖P f - f‖
      = ‖P (f - g) + P (g - (s g' : Lp 𝕜 p μ)) + (P (s g' : Lp 𝕜 p μ) - (s g' : Lp 𝕜 p μ)) +
          ((s g' : Lp 𝕜 p μ) - g) + (g - f)‖ := by
          congr 1; simp only [map_sub]; abel
    _ ≤ ‖P (f - g)‖ + ‖P (g - (s g' : Lp 𝕜 p μ))‖ + ‖P (s g' : Lp 𝕜 p μ) - (s g' : Lp 𝕜 p μ)‖ +
          ‖(s g' : Lp 𝕜 p μ) - g‖ + ‖g - f‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    _ ≤ ‖P‖ * ‖f - g‖ + ‖P‖ * ‖g - (s g' : Lp 𝕜 p μ)‖ + 0 + ‖(s g' : Lp 𝕜 p μ) - g‖ + ‖f - g‖ := by
          rw [hP_fix g', sub_self, norm_zero, norm_sub_rev g f]
          gcongr <;> exact P.le_opNorm _
    _ ≤ 1 * ‖f - g‖ + 1 * ‖(s g' : Lp 𝕜 p μ) - g‖ + 0 + ‖(s g' : Lp 𝕜 p μ) - g‖ + ‖f - g‖ := by
          have hP1 := norm_partitionProj_le (𝕜 := 𝕜) (μ := μ) p q hp hA_meas hA_fin hA_disj
          rw [norm_sub_rev g (s g' : Lp 𝕜 p μ)]
          gcongr
    _ < 1 * (ε / 5) + 1 * (ε / 5) + 0 + (ε / 5) + (ε / 5) := by gcongr
    _ < ε := by linarith

end MeasureTheory.Lp

/-! ### Nuclear trace on Banach spaces with the approximation property -/

namespace NormedSpace

open TauCeti

section NuclearTrace

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_quotMk_eq_of_ker_eq_bot
    {p : Submodule 𝕜 (CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E)} (hp : p = ⊥)
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
    ‖(Submodule.Quotient.mk u :
      CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E ⧸ p)‖ = ‖u‖ := by
  change ‖QuotientAddGroup.mk u‖ = ‖u‖
  rw [QuotientAddGroup.norm_mk]
  have hset : (p.toAddSubgroup :
      Set (CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E)) = {0} := by
    ext w; simp [hp]
  rw [hset, Metric.infDist_singleton, dist_zero_right]

private def nuclearQuotToTensor (hE : TauCeti.HasApproximationProperty 𝕜 E) :
    (CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E ⧸
      (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker) →L[𝕜]
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E :=
  let kerBot : (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker = ⊥ :=
    LinearMap.ker_eq_bot.2
      (CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty
        (E := E) (F := E) hE)
  { toLinearMap :=
      (Submodule.quotEquivOfEqBot
        (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker kerBot).toLinearMap
    cont := by
      refine AddMonoidHomClass.continuous_of_bound
        (Submodule.quotEquivOfEqBot
          (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker kerBot).toLinearMap
        1 fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with | H u => ?_
      simp only [LinearEquiv.coe_toLinearMap, Submodule.quotEquivOfEqBot_apply_mk, one_mul]
      exact (norm_quotMk_eq_of_ker_eq_bot 𝕜 E kerBot u).ge }

private theorem nuclearQuotToTensor_mk (hE : TauCeti.HasApproximationProperty 𝕜 E)
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
    nuclearQuotToTensor 𝕜 E hE (Submodule.Quotient.mk u) = u := by
  have kerBot : (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker = ⊥ :=
    LinearMap.ker_eq_bot.2
      (CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty
        (E := E) (F := E) hE)
  exact Submodule.quotEquivOfEqBot_apply_mk _ kerBot u

/-- On a Banach space `E` with the approximation property, the canonical trace functional on the
Banach space `NuclearOperator 𝕜 E E`, induced via `E* ⊗̂π E ≃ₗᵢ[𝕜] NuclearOperator 𝕜 E E` by the
evaluation pairing `(φ, y) ↦ φ y`. -/
def nuclearTraceCLM (hE : TauCeti.HasApproximationProperty 𝕜 E) :
    TauCeti.NuclearOperator 𝕜 E E →L[𝕜] 𝕜 :=
  CompletedProjectiveTensor.liftIsometry 𝕜 (StrongDual 𝕜 E) E 𝕜
      (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)) ∘L
    nuclearQuotToTensor 𝕜 E hE ∘L
      (NuclearOperator.quotKerEquiv 𝕜 E E).symm.toLinearIsometry.toContinuousLinearMap

/-- The canonical nuclear trace functional has operator norm at most `1` with respect to the
nuclear norm. -/
theorem norm_nuclearTraceCLM_le (hE : TauCeti.HasApproximationProperty 𝕜 E) :
    ‖nuclearTraceCLM 𝕜 E hE‖ ≤ 1 := by
  let liftTr := CompletedProjectiveTensor.liftIsometry 𝕜 (StrongDual 𝕜 E) E 𝕜
    (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
  rw [one_mul]
  obtain ⟨q, rfl⟩ := (NuclearOperator.quotKerEquiv 𝕜 E E).surjective T
  induction q using Submodule.Quotient.induction_on with | H u => ?_
  have heq : nuclearTraceCLM 𝕜 E hE
      (NuclearOperator.quotKerEquiv 𝕜 E E (Submodule.Quotient.mk u)) = liftTr u := by
    dsimp only [nuclearTraceCLM, liftTr, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [LinearIsometryEquiv.symm_apply_apply, nuclearQuotToTensor_mk]
  rw [heq]
  have h1 : ‖liftTr u‖ ≤ ‖u‖ := by
    calc ‖liftTr u‖ ≤ ‖liftTr‖ * ‖u‖ := liftTr.le_opNorm u
      _ = ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)‖ * ‖u‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have hker : (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker = ⊥ :=
    LinearMap.ker_eq_bot.2
      (CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty
        (E := E) (F := E) hE)
  have h2 : ‖u‖ = ‖NuclearOperator.quotKerEquiv 𝕜 E E (Submodule.Quotient.mk u)‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_quotMk_eq_of_ker_eq_bot 𝕜 E hker u).symm
  exact h1.trans_eq h2

variable {𝕜 E}

/-- On a rank-one nuclear operator `x ↦ φ x • y`, `nuclearTraceCLM` evaluates to `φ y`. -/
@[simp]
theorem nuclearTraceCLM_smulRight (hE : TauCeti.HasApproximationProperty 𝕜 E)
    (φ : StrongDual 𝕜 E) (y : E) :
    nuclearTraceCLM 𝕜 E hE (NuclearOperator.smulRight φ y) = φ y := by
  let u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E :=
    (⟨φ ⊗ₜ y⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E)
  have hsmul : NuclearOperator.smulRight φ y =
      NuclearOperator.quotKerEquiv 𝕜 E E (Submodule.Quotient.mk u) := by
    apply OperatorGauge.Carrier.ext
    rw [NuclearOperator.toContinuousLinearMap_smulRight,
      NuclearOperator.toContinuousLinearMap_quotKerEquiv_mk]
    exact (CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul φ y).symm
  rw [hsmul]
  dsimp only [nuclearTraceCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometryEquiv.symm_apply_apply, nuclearQuotToTensor_mk,
    CompletedProjectiveTensor.liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]
  rfl

variable (𝕜) in
/-- The canonical nuclear trace `tr(T)` of a continuous linear endomorphism `T : E →L[𝕜] E` on a
Banach space `E` with the approximation property, equal to `nuclearTraceCLM 𝕜 E hE ⟨T, hT⟩` when
`T` is nuclear and `0` otherwise. -/
@[expose] def nuclearTrace (hE : TauCeti.HasApproximationProperty 𝕜 E) (T : E →L[𝕜] E) : 𝕜 := by
  classical
  exact if hT : T ∈ TauCeti.nuclearOperators 𝕜 E E then
    nuclearTraceCLM 𝕜 E hE (NuclearOperator.mk' hT)
  else 0

variable (𝕜) in
/-- Definitional unfolding of `nuclearTrace`. -/
theorem nuclearTrace_def (hE : TauCeti.HasApproximationProperty 𝕜 E) (T : E →L[𝕜] E) :
    nuclearTrace 𝕜 hE T =
      have := Classical.propDecidable (T ∈ TauCeti.nuclearOperators 𝕜 E E)
      if hT : T ∈ TauCeti.nuclearOperators 𝕜 E E then
        nuclearTraceCLM 𝕜 E hE (NuclearOperator.mk' hT)
      else 0 := by
  classical
  rfl

/-- For a nuclear operator `T`, `nuclearTrace 𝕜 hE T` agrees with `nuclearTraceCLM`. -/
@[simp]
theorem nuclearTrace_of_mem (hE : TauCeti.HasApproximationProperty 𝕜 E) {T : E →L[𝕜] E}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 E E) :
    nuclearTrace 𝕜 hE T = nuclearTraceCLM 𝕜 E hE (NuclearOperator.mk' hT) := by
  rw [nuclearTrace_def]
  split_ifs
  rfl

/-- Outside the ideal of nuclear operators, `nuclearTrace` defaults to `0`. -/
@[simp]
theorem nuclearTrace_of_not_mem (hE : TauCeti.HasApproximationProperty 𝕜 E) {T : E →L[𝕜] E}
    (hT : T ∉ TauCeti.nuclearOperators 𝕜 E E) :
    nuclearTrace 𝕜 hE T = 0 := by
  rw [nuclearTrace_def]
  split_ifs
  rfl

/-- The nuclear trace of a rank-one operator `x ↦ φ x • y` is `φ y`. -/
@[simp]
theorem nuclearTrace_smulRight (hE : TauCeti.HasApproximationProperty 𝕜 E)
    (φ : StrongDual 𝕜 E) (y : E) :
    nuclearTrace 𝕜 hE (φ.smulRight y) = φ y := by
  rw [nuclearTrace_of_mem hE (smulRight_mem_nuclearOperators φ y)]
  have hmk : NuclearOperator.mk' (smulRight_mem_nuclearOperators φ y) =
      NuclearOperator.smulRight φ y := by
    apply OperatorGauge.Carrier.ext
    rw [NuclearOperator.toContinuousLinearMap_mk', NuclearOperator.toContinuousLinearMap_smulRight]
  rw [hmk, nuclearTraceCLM_smulRight]

end NuclearTrace

private theorem hasSum_smulRight_of_hasSum {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {φ : ℕ → StrongDual 𝕜 E} {y : ℕ → F}
    {U : TauCeti.NuclearOperator 𝕜 E F}
    (hU : HasSum (fun n ↦ TauCeti.NuclearOperator.smulRight (φ n) (y n)) U) :
    HasSum (fun n ↦ (φ n).smulRight (y n)) U.toContinuousLinearMap := by
  have h1 := hU.map (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    (TauCeti.nuclearGauge 𝕜 E F)) (ContinuousLinearMap.continuous _)
  simpa only [Function.comp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    TauCeti.NuclearOperator.toContinuousLinearMap_smulRight] using h1

section NuclearTrace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- For any nuclear representation `T x = ∑' n, φ n x • y n` with `∑' n, ‖φ n‖ * ‖y n‖ < ∞`, the
scalar series `∑' n, φ n (y n)` is summable and converges to `nuclearTrace 𝕜 hE T`. -/
theorem nuclearTrace_eq_tsum_of_hasSum (hE : TauCeti.HasApproximationProperty 𝕜 E)
    {T : E →L[𝕜] E} {φ : ℕ → StrongDual 𝕜 E} {y : ℕ → E}
    (hφy : Summable fun n ↦ ‖φ n‖ * ‖y n‖)
    (hT : ∀ x, HasSum (fun n ↦ φ n x • y n) (T x)) :
    Summable (fun n ↦ φ n (y n)) ∧ nuclearTrace 𝕜 hE T = ∑' n, φ n (y n) := by
  have hT_mem : T ∈ TauCeti.nuclearOperators 𝕜 E E :=
    mem_nuclearOperators_iff_exists_hasSum.2 ⟨φ, y, hφy, hT⟩
  have hnorm_sum : Summable fun n ↦ ‖NuclearOperator.smulRight (φ n) (y n)‖ := by
    simpa only [NuclearOperator.norm_smulRight] using hφy
  have hU := (Summable.of_norm hnorm_sum).hasSum
  let U := ∑' n, NuclearOperator.smulRight (φ n) (y n)
  have hU_clm : HasSum (fun n ↦ (φ n).smulRight (y n)) U.toContinuousLinearMap :=
    hasSum_smulRight_of_hasSum hU
  have hUT : U = NuclearOperator.mk' hT_mem := by
    apply OperatorGauge.Carrier.ext
    rw [NuclearOperator.toContinuousLinearMap_mk']
    ext x
    have hx1 : HasSum (fun n ↦ φ n x • y n) (U.toContinuousLinearMap x) :=
      hU_clm.map (ContinuousLinearMap.apply 𝕜 E x) (ContinuousLinearMap.continuous _)
    exact hx1.unique (hT x)
  have htr : HasSum (fun n ↦ φ n (y n)) (nuclearTrace 𝕜 hE T) := by
    rw [nuclearTrace_of_mem hE hT_mem, ← hUT]
    have h1 := hU.map (nuclearTraceCLM 𝕜 E hE) (ContinuousLinearMap.continuous _)
    simpa only [Function.comp_def, nuclearTraceCLM_smulRight] using h1
  exact ⟨htr.summable, htr.tsum_eq.symm⟩

/-- Additivity of `nuclearTrace` on nuclear operators. -/
theorem nuclearTrace_add (hE : TauCeti.HasApproximationProperty 𝕜 E) {S T : E →L[𝕜] E}
    (hS : S ∈ TauCeti.nuclearOperators 𝕜 E E) (hT : T ∈ TauCeti.nuclearOperators 𝕜 E E) :
    nuclearTrace 𝕜 hE (S + T) = nuclearTrace 𝕜 hE S + nuclearTrace 𝕜 hE T := by
  have hST : S + T ∈ TauCeti.nuclearOperators 𝕜 E E :=
    (TauCeti.nuclearOperators 𝕜 E E).add_mem hS hT
  have hmk : NuclearOperator.mk' hST = NuclearOperator.mk' hS + NuclearOperator.mk' hT := by
    apply OperatorGauge.Carrier.ext
    simp only [NuclearOperator.toContinuousLinearMap_mk',
      OperatorGauge.Carrier.toContinuousLinearMap_add]
  rw [nuclearTrace_of_mem hE hST, nuclearTrace_of_mem hE hS, nuclearTrace_of_mem hE hT, hmk,
    map_add]

/-- Scalar homogeneity of `nuclearTrace` for all continuous linear operators. -/
theorem nuclearTrace_smul (hE : TauCeti.HasApproximationProperty 𝕜 E) (c : 𝕜) (T : E →L[𝕜] E) :
    nuclearTrace 𝕜 hE (c • T) = c * nuclearTrace 𝕜 hE T := by
  by_cases hc : c = 0
  · subst hc
    have hmk : NuclearOperator.mk' (TauCeti.nuclearOperators 𝕜 E E).zero_mem = 0 :=
      OperatorGauge.Carrier.ext (by simp)
    simp [hmk]
  · by_cases hT : T ∈ TauCeti.nuclearOperators 𝕜 E E
    · have hcT : c • T ∈ TauCeti.nuclearOperators 𝕜 E E :=
        (TauCeti.nuclearOperators 𝕜 E E).smul_mem c hT
      have hmk : NuclearOperator.mk' hcT = c • NuclearOperator.mk' hT := by
        apply OperatorGauge.Carrier.ext
        simp only [NuclearOperator.toContinuousLinearMap_mk',
          OperatorGauge.Carrier.toContinuousLinearMap_smul]
      rw [nuclearTrace_of_mem hE hcT, nuclearTrace_of_mem hE hT, hmk, map_smul, smul_eq_mul]
    · have hcT : c • T ∉ TauCeti.nuclearOperators 𝕜 E E := by
        intro hmem
        have hinv : c⁻¹ • (c • T) ∈ TauCeti.nuclearOperators 𝕜 E E :=
          (TauCeti.nuclearOperators 𝕜 E E).smul_mem c⁻¹ hmem
        rw [inv_smul_smul₀ hc] at hinv
        exact hT hinv
      rw [nuclearTrace_of_not_mem hE hcT, nuclearTrace_of_not_mem hE hT, mul_zero]

end NuclearTrace

end NormedSpace

/-! ### Delgado's integral kernel representation on `MeasureTheory.Lp` -/

namespace MeasureTheory.Lp

section IntegralKernel

private theorem integrable_tsum_of_enorm_tsum_ne_top {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {F : ℕ → α → 𝕜} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hsum : ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun x ↦ ∑' n, F n x) μ := by
  refine ⟨AEStronglyMeasurable.tsum hF, ?_⟩
  have hle : ∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ :=
    lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
  rw [lintegral_tsum fun n ↦ (hF n).eNorm] at hle
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hsum)

private theorem ae_eq_of_ae_restrict_spanningSets {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {P : α → Prop}
    (h : ∀ m : ℕ, ∀ᵐ x ∂μ.restrict (spanningSets μ m), P x) :
    ∀ᵐ x ∂μ, P x := by
  have h' : ∀ m : ℕ, ∀ᵐ x ∂μ, x ∈ spanningSets μ m → P x :=
    fun m ↦ (ae_restrict_iff' (measurableSet_spanningSets μ m)).1 (h m)
  filter_upwards [ae_all_iff.2 h'] with x hx
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
  exact hx m hm

private theorem coeFn_tsum_of_hasSum {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₀ : p ≠ 0) {u : ℕ → Lp 𝕜 p μ} {U : Lp 𝕜 p μ}
    (hu : HasSum u U) (hae_sum : ∀ᵐ x ∂μ, Summable fun n ↦ (u n : α → 𝕜) x) :
    (U : α → 𝕜) =ᵐ[μ] fun x ↦ ∑' n, (u n : α → 𝕜) x := by
  have ht : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n) atTop (𝓝 U) := hu.tendsto_sum_nat
  have he : Tendsto (fun N ↦ eLpNorm (((∑ n ∈ Finset.range N, u n : Lp 𝕜 p μ) : α → 𝕜) -
      (U : α → 𝕜)) p μ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N ↦ ‖(∑ n ∈ Finset.range N, u n) - U‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ht
    have hcongr : (fun N ↦ eLpNorm (((∑ n ∈ Finset.range N, u n : Lp 𝕜 p μ) : α → 𝕜) -
        (U : α → 𝕜)) p μ) = fun N ↦ ENNReal.ofReal ‖(∑ n ∈ Finset.range N, u n) - U‖ := by
      ext N
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    rw [hcongr, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp₀ he).exists_seq_tendsto_ae
  have hpart : ∀ k : ℕ, ((∑ n ∈ Finset.range (ns k), u n : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∑ n ∈ Finset.range (ns k), (u n : α → 𝕜) x := by
    intro k
    filter_upwards [coeFn_finset_sum (Finset.range (ns k)) u] with x hx
    rw [hx, Finset.sum_apply]
  filter_upwards [hns_ae, ae_all_iff.2 hpart, hae_sum] with x hx1 hx2 hx3
  have hx1' : Tendsto (fun k ↦ ∑ n ∈ Finset.range (ns k), (u n : α → 𝕜) x) atTop (𝓝 (U x)) :=
    hx1.congr fun k ↦ hx2 k
  have hx3' : Tendsto (fun k ↦ ∑ n ∈ Finset.range (ns k), (u n : α → 𝕜) x) atTop
      (𝓝 (∑' n, (u n : α → 𝕜) x)) :=
    hx3.hasSum.tendsto_sum_nat.comp hns_mono.tendsto_atTop
  exact tendsto_nhds_unique hx1' hx3'

private theorem enorm_lp_one_eq_lintegral {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} (w : Lp 𝕜 1 μ) :
    ‖w‖ₑ = ∫⁻ x, ‖w x‖ₑ ∂μ := by
  rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w)]

private theorem tsum_enorm_mul_ne_top_of_summable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {u : ℕ → E} {v : ℕ → F} (huv : Summable fun n ↦ ‖u n‖ * ‖v n‖) :
    ∑' n, ‖u n‖ₑ * ‖v n‖ₑ ≠ ∞ := by
  have heq : (fun n ↦ ‖u n‖ₑ * ‖v n‖ₑ) = fun n ↦ ENNReal.ofReal (‖u n‖ * ‖v n‖) := by
    ext n
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) huv]
  exact ENNReal.ofReal_ne_top

private theorem integrable_lpMul_and_enorm_le {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (u : Lp 𝕜 q μ) (v : Lp 𝕜 p μ) :
    Integrable (fun x ↦ u x * v x) μ ∧ ∫⁻ x, ‖u x * v x‖ₑ ∂μ ≤ ‖u‖ₑ * ‖v‖ₑ := by
  have hcongr : (fun x ↦ ((u • v : Lp 𝕜 1 μ) : α → 𝕜) x) =ᵐ[μ] fun x ↦ u x * v x := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) u v] with x hx
    rw [hx]
    rfl
  refine ⟨(memLp_one_iff_integrable.1 (Lp.memLp (u • v : Lp 𝕜 1 μ))).congr hcongr, ?_⟩
  have h1 : ∫⁻ x, ‖u x * v x‖ₑ ∂μ = ‖(u • v : Lp 𝕜 1 μ)‖ₑ := by
    rw [enorm_lp_one_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hcongr] with x hx
    rw [hx]
  rw [h1, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Lp.norm_smul_le (r := 1) u v)

private theorem enorm_setLIntegral_le_of_lp {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ∞) (f : Lp 𝕜 p μ) :
    ∫⁻ x in B, ‖f x‖ₑ ∂μ ≤ ‖indicatorConstLp q hB hμB (1 : 𝕜)‖ₑ * ‖f‖ₑ := by
  have hcongr : ∫⁻ x in B, ‖f x‖ₑ ∂μ =
      ∫⁻ x, ‖(indicatorConstLp q hB hμB (1 : 𝕜)) x‖ₑ * ‖f x‖ₑ ∂μ := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hB) (hμs := hμB) (c := (1 : 𝕜))] with
      x hx
    rw [hx]
    by_cases hxB : x ∈ B <;> simp [hxB]
  rw [hcongr]
  have hprod : (fun x ↦ ‖(indicatorConstLp q hB hμB (1 : 𝕜)) x‖ₑ * ‖f x‖ₑ) =
      fun x ↦ ‖(indicatorConstLp q hB hμB (1 : 𝕜)) x * f x‖ₑ := by
    ext x
    rw [eNorm_mul]
  rw [hprod]
  exact (integrable_lpMul_and_enorm_le (indicatorConstLp q hB hμB (1 : 𝕜)) f).2

private theorem ae_hasSum_apply_smul {α₁ α₂ 𝕜 : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [RCLike 𝕜] {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    [SigmaFinite μ₂] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {φ : ℕ → StrongDual 𝕜 (Lp 𝕜 p₁ μ₁)} {g : ℕ → Lp 𝕜 p₂ μ₂}
    (hφg : Summable fun n ↦ ‖φ n‖ * ‖g n‖) (f : Lp 𝕜 p₁ μ₁) {U : Lp 𝕜 p₂ μ₂}
    (hU : HasSum (fun n ↦ φ n f • g n) U) :
    (U : α₂ → 𝕜) =ᵐ[μ₂] fun x₂ ↦ ∑' n, φ n f * g n x₂ := by
  have hp₂_1 : (1 : ℝ≥0∞) ≤ p₂ := Fact.out
  have hp₂_0 : p₂ ≠ 0 := (zero_lt_one.trans_le hp₂_1).ne'
  let p₂' : ℝ≥0∞ := p₂.conjExponent
  have hp₂_conj : p₂.HolderConjugate p₂' := ENNReal.HolderConjugate.conjExponent hp₂_1
  have hp₂'_1 : Fact (1 ≤ p₂') := ⟨ENNReal.HolderConjugate.one_le p₂' p₂⟩
  have hnorm_sum : Summable fun n ↦ ‖φ n f‖ * ‖g n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right ((φ n).le_opNorm f) (norm_nonneg _)) ?_
    have hmul : (fun n ↦ ‖φ n‖ * ‖f‖ * ‖g n‖) = fun n ↦ (‖φ n‖ * ‖g n‖) * ‖f‖ := by
      ext n; ring
    rw [hmul]
    exact hφg.mul_right ‖f‖
  have hdom : ∀ᵐ x₂ ∂μ₂, Summable fun n ↦ ‖φ n f‖ * ‖g n x₂‖ := by
    refine ae_eq_of_ae_restrict_spanningSets fun m ↦ ?_
    let B₂ := spanningSets μ₂ m
    have hB₂_m : MeasurableSet B₂ := measurableSet_spanningSets μ₂ m
    have hB₂_fin : μ₂ B₂ ≠ ∞ := (measure_spanningSets_lt_top μ₂ m).ne
    let C₂ := ‖indicatorConstLp p₂' hB₂_m hB₂_fin (1 : 𝕜)‖ₑ
    have hmeas : ∀ n : ℕ,
        AEMeasurable (fun x₂ ↦ ‖φ n f‖ₑ * ‖g n x₂‖ₑ) (μ₂.restrict B₂) :=
      fun n ↦ aemeasurable_const.mul (Lp.aestronglyMeasurable (g n)).eNorm.restrict
    have hterm : ∀ n : ℕ,
        ∫⁻ x₂ in B₂, ‖φ n f‖ₑ * ‖g n x₂‖ₑ ∂μ₂ ≤ C₂ * (‖φ n f‖ₑ * ‖g n‖ₑ) := by
      intro n
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      calc ‖φ n f‖ₑ * ∫⁻ x₂ in B₂, ‖g n x₂‖ₑ ∂μ₂
          ≤ ‖φ n f‖ₑ * (C₂ * ‖g n‖ₑ) := by
            gcongr
            exact enorm_setLIntegral_le_of_lp (p := p₂) (q := p₂') hB₂_m hB₂_fin (g n)
        _ = C₂ * (‖φ n f‖ₑ * ‖g n‖ₑ) := by ring
    have hlint_lt : ∫⁻ x₂ in B₂, ∑' n, ‖φ n f‖ₑ * ‖g n x₂‖ₑ ∂μ₂ < ∞ := by
      rw [lintegral_tsum hmeas]
      calc ∑' n, ∫⁻ x₂ in B₂, ‖φ n f‖ₑ * ‖g n x₂‖ₑ ∂μ₂
          ≤ ∑' n, C₂ * (‖φ n f‖ₑ * ‖g n‖ₑ) := tsum_le_tsum hterm
        _ = C₂ * ∑' n, ‖φ n f‖ₑ * ‖g n‖ₑ := ENNReal.tsum_mul_left
        _ < ∞ := ENNReal.mul_lt_top eNorm_lt_top
            (lt_top_iff_ne_top.2 (tsum_enorm_mul_ne_top_of_summable hnorm_sum))
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne] with x₂ hx₂
    have hx₂' : ∑' n, ENNReal.ofReal (‖φ n f‖ * ‖g n x₂‖) ≠ ∞ := by
      have heq : (fun n ↦ ENNReal.ofReal (‖φ n f‖ * ‖g n x₂‖)) =
          fun n ↦ ‖φ n f‖ₑ * ‖g n x₂‖ₑ := by
        ext n
        rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq]
      exact hx₂.ne
    exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hx₂')).congr fun n ↦
      Real.coe_toNNReal _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcoe : ∀ n : ℕ, ((φ n f • g n : Lp 𝕜 p₂ μ₂) : α₂ → 𝕜) =ᵐ[μ₂]
      fun x₂ ↦ φ n f * g n x₂ := fun n ↦ by
    filter_upwards [Lp.coeFn_smul (φ n f) (g n)] with x₂ hx₂
    rw [hx₂, Pi.smul_apply, smul_eq_mul]
  have hae_sum : ∀ᵐ x₂ ∂μ₂, Summable fun n ↦ ((φ n f • g n : Lp 𝕜 p₂ μ₂) : α₂ → 𝕜) x₂ := by
    filter_upwards [hdom, ae_all_iff.2 hcoe] with x₂ hdom_x₂ hcoe_x₂
    rw [funext hcoe_x₂]
    exact Summable.of_norm (by simpa only [norm_mul] using hdom_x₂)
  filter_upwards [coeFn_tsum_of_hasSum hp₂_0 hU hae_sum, ae_all_iff.2 hcoe] with x₂ hx1 hx2
  exact hx1.trans (tsum_congr hx2)

/-- On `σ`-finite measure spaces, if `∑' n, ‖h n‖ * ‖g n‖ < ∞` for `h : ℕ → L^{p₁'}(μ₁)` and
`g : ℕ → L^{p₂}(μ₂)`, then the rank-one kernel series `∑' n, g n x₂ * h n x₁` is absolutely
summable `(μ₂ × μ₁)`-almost everywhere. -/
theorem ae_summable_kernel_of_summable_norm_mul {α₁ α₂ 𝕜 : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [RCLike 𝕜] {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁]
    {h : ℕ → Lp 𝕜 p₁' μ₁} {g : ℕ → Lp 𝕜 p₂ μ₂}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖) :
    ∀ᵐ z ∂μ₂.prod μ₁, Summable fun n ↦ g n z.1 * h n z.2 := by
  have hp₂_1 : (1 : ℝ≥0∞) ≤ p₂ := Fact.out
  let p₂' : ℝ≥0∞ := p₂.conjExponent
  have hp₂_conj : p₂.HolderConjugate p₂' := ENNReal.HolderConjugate.conjExponent hp₂_1
  have hp₂'_1 : Fact (1 ≤ p₂') := ⟨ENNReal.HolderConjugate.one_le p₂' p₂⟩
  have hrect : ∀ m k : ℕ,
      ∀ᵐ z ∂(μ₂.prod μ₁).restrict (spanningSets μ₂ m ×ˢ spanningSets μ₁ k),
        Summable fun n ↦ g n z.1 * h n z.2 := by
    intro m k
    let B₂ := spanningSets μ₂ m
    let B₁ := spanningSets μ₁ k
    have hB₂_m : MeasurableSet B₂ := measurableSet_spanningSets μ₂ m
    have hB₁_m : MeasurableSet B₁ := measurableSet_spanningSets μ₁ k
    have hB₂_fin : μ₂ B₂ ≠ ∞ := (measure_spanningSets_lt_top μ₂ m).ne
    have hB₁_fin : μ₁ B₁ ≠ ∞ := (measure_spanningSets_lt_top μ₁ k).ne
    rw [← Measure.prod_restrict]
    let C₂ := ‖indicatorConstLp p₂' hB₂_m hB₂_fin (1 : 𝕜)‖ₑ
    let C₁ := ‖indicatorConstLp p₁ hB₁_m hB₁_fin (1 : 𝕜)‖ₑ
    have hmeas : ∀ n : ℕ,
        AEMeasurable (fun z : α₂ × α₁ ↦ ‖g n z.1 * h n z.2‖ₑ)
          ((μ₂.restrict B₂).prod (μ₁.restrict B₁)) :=
      fun n ↦ ((Lp.aestronglyMeasurable (g n)).restrict.comp_fst.mul
        (Lp.aestronglyMeasurable (h n)).restrict.comp_snd).eNorm
    have hterm : ∀ n : ℕ,
        ∫⁻ z : α₂ × α₁, ‖g n z.1 * h n z.2‖ₑ
          ∂((μ₂.restrict B₂).prod (μ₁.restrict B₁)) ≤ C₂ * C₁ * (‖h n‖ₑ * ‖g n‖ₑ) := by
      intro n
      have hprod : (fun z : α₂ × α₁ ↦ ‖g n z.1 * h n z.2‖ₑ) =
          fun z ↦ ‖g n z.1‖ₑ * ‖h n z.2‖ₑ := funext fun z ↦ eNorm_mul _ _
      rw [hprod, lintegral_prod_mul (Lp.aestronglyMeasurable (g n)).eNorm.restrict
        (Lp.aestronglyMeasurable (h n)).eNorm.restrict]
      calc (∫⁻ x₂ in B₂, ‖g n x₂‖ₑ ∂μ₂) * ∫⁻ x₁ in B₁, ‖h n x₁‖ₑ ∂μ₁
          ≤ (C₂ * ‖g n‖ₑ) * (C₁ * ‖h n‖ₑ) := mul_le_mul'
            (enorm_setLIntegral_le_of_lp (p := p₂) (q := p₂') hB₂_m hB₂_fin (g n))
            (enorm_setLIntegral_le_of_lp (p := p₁') (q := p₁) hB₁_m hB₁_fin (h n))
        _ = C₂ * C₁ * (‖h n‖ₑ * ‖g n‖ₑ) := by ring
    have hlint_lt :
        ∫⁻ z : α₂ × α₁, ∑' n, ‖g n z.1 * h n z.2‖ₑ
          ∂((μ₂.restrict B₂).prod (μ₁.restrict B₁)) < ∞ := by
      rw [lintegral_tsum hmeas]
      calc ∑' n, ∫⁻ z : α₂ × α₁, ‖g n z.1 * h n z.2‖ₑ
              ∂((μ₂.restrict B₂).prod (μ₁.restrict B₁))
          ≤ ∑' n, C₂ * C₁ * (‖h n‖ₑ * ‖g n‖ₑ) := tsum_le_tsum hterm
        _ = C₂ * C₁ * ∑' n, ‖h n‖ₑ * ‖g n‖ₑ := ENNReal.tsum_mul_left
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
            (lt_top_iff_ne_top.2 (tsum_enorm_mul_ne_top_of_summable hhg))
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne] with z hz
    exact Summable.of_norm (NNReal.summable_coe.2
      (ENNReal.tsum_coe_ne_top_iff_summable.1 hz.ne))
  have h' : ∀ m k : ℕ, ∀ᵐ z ∂μ₂.prod μ₁,
      z ∈ spanningSets μ₂ m ×ˢ spanningSets μ₁ k → Summable fun n ↦ g n z.1 * h n z.2 :=
    fun m k ↦ (ae_restrict_iff'
      ((measurableSet_spanningSets μ₂ m).prod (measurableSet_spanningSets μ₁ k))).1 (hrect m k)
  filter_upwards [ae_all_iff.2 fun m ↦ ae_all_iff.2 (h' m)] with ⟨x₂, x₁⟩ hz
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets μ₂).symm ▸ mem_univ x₂)
  obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets μ₁).symm ▸ mem_univ x₁)
  exact hz m k ⟨hm, hk⟩

private theorem ae_integral_kernel_mul_eq_tsum {α₁ α₂ 𝕜 : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [RCLike 𝕜] {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁]
    {h : ℕ → Lp 𝕜 p₁' μ₁} {g : ℕ → Lp 𝕜 p₂ μ₂}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖) (f : Lp 𝕜 p₁ μ₁) :
    (∀ᵐ x₂ ∂μ₂, Integrable (fun x₁ ↦ (∑' n, g n x₂ * h n x₁) * f x₁) μ₁) ∧
    (∀ᵐ x₂ ∂μ₂,
      ∫ x₁, (∑' n, g n x₂ * h n x₁) * f x₁ ∂μ₁ =
        ∑' n, (∫ x₁, h n x₁ * f x₁ ∂μ₁) * g n x₂) := by
  have hp₂_1 : (1 : ℝ≥0∞) ≤ p₂ := Fact.out
  let p₂' : ℝ≥0∞ := p₂.conjExponent
  have hp₂_conj : p₂.HolderConjugate p₂' := ENNReal.HolderConjugate.conjExponent hp₂_1
  have hp₂'_1 : Fact (1 ≤ p₂') := ⟨ENNReal.HolderConjugate.one_le p₂' p₂⟩
  have hae_k : ∀ᵐ x₂ ∂μ₂, ∀ᵐ x₁ ∂μ₁, Summable fun n ↦ g n x₂ * h n x₁ :=
    Measure.ae_ae_of_ae_prod (ae_summable_kernel_of_summable_norm_mul (p₁ := p₁) (p₂ := p₂)
      (p₁' := p₁') hhg)
  have hhf_int : ∀ n : ℕ, Integrable (fun x₁ ↦ h n x₁ * f x₁) μ₁ :=
    fun n ↦ (integrable_lpMul_and_enorm_le (h n) f).1
  have hhf_bound : ∀ n : ℕ, ∫⁻ x₁, ‖h n x₁ * f x₁‖ₑ ∂μ₁ ≤ ‖h n‖ₑ * ‖f‖ₑ :=
    fun n ↦ (integrable_lpMul_and_enorm_le (h n) f).2
  have hae_dom : ∀ᵐ x₂ ∂μ₂, ∑' n, ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁ < ∞ := by
    refine ae_eq_of_ae_restrict_spanningSets fun m ↦ ?_
    let B₂ := spanningSets μ₂ m
    have hB₂_m : MeasurableSet B₂ := measurableSet_spanningSets μ₂ m
    have hB₂_fin : μ₂ B₂ ≠ ∞ := (measure_spanningSets_lt_top μ₂ m).ne
    let C₂ := ‖indicatorConstLp p₂' hB₂_m hB₂_fin (1 : 𝕜)‖ₑ
    have hmeas_term : ∀ n : ℕ,
        AEMeasurable (fun x₂ ↦ ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁) (μ₂.restrict B₂) := by
      intro n
      have heq : (fun x₂ ↦ ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁) =
          fun x₂ ↦ ‖g n x₂‖ₑ * ∫⁻ x₁, ‖h n x₁ * f x₁‖ₑ ∂μ₁ := by
        ext x₂
        simp only [eNorm_mul]
        exact lintegral_const_mul' _ _ eNorm_ne_top
      rw [heq]
      exact (Lp.aestronglyMeasurable (g n)).eNorm.restrict.mul_const _
    have hlint_lt :
        ∫⁻ x₂ in B₂, ∑' n, ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁ ∂μ₂ < ∞ := by
      rw [lintegral_tsum hmeas_term]
      have hle : ∀ n : ℕ,
          ∫⁻ x₂ in B₂, ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁ ∂μ₂ ≤
            C₂ * ‖f‖ₑ * (‖h n‖ₑ * ‖g n‖ₑ) := by
        intro n
        have heq : (fun x₂ ↦ ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁) =
            fun x₂ ↦ ‖g n x₂‖ₑ * ∫⁻ x₁, ‖h n x₁ * f x₁‖ₑ ∂μ₁ := by
          ext x₂
          simp only [eNorm_mul]
          exact lintegral_const_mul' _ _ eNorm_ne_top
        rw [heq, lintegral_mul_const'' _ (Lp.aestronglyMeasurable (g n)).eNorm.restrict]
        calc (∫⁻ x₂ in B₂, ‖g n x₂‖ₑ ∂μ₂) * ∫⁻ x₁, ‖h n x₁ * f x₁‖ₑ ∂μ₁
            ≤ (C₂ * ‖g n‖ₑ) * (‖h n‖ₑ * ‖f‖ₑ) :=
              mul_le_mul' (enorm_setLIntegral_le_of_lp (p := p₂) (q := p₂') hB₂_m hB₂_fin (g n))
                (hhf_bound n)
          _ = C₂ * ‖f‖ₑ * (‖h n‖ₑ * ‖g n‖ₑ) := by ring
      calc ∑' n, ∫⁻ x₂ in B₂, ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁ ∂μ₂
          ≤ ∑' n, C₂ * ‖f‖ₑ * (‖h n‖ₑ * ‖g n‖ₑ) := tsum_le_tsum hle
        _ = C₂ * ‖f‖ₑ * ∑' n, ‖h n‖ₑ * ‖g n‖ₑ := ENNReal.tsum_mul_left
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
            (lt_top_iff_ne_top.2 (tsum_enorm_mul_ne_top_of_summable hhg))
    exact ae_lt_top' (AEMeasurable.tsum hmeas_term) hlint_lt.ne
  have hpoint_x₂ : ∀ x₂ : α₂,
      (∀ᵐ x₁ ∂μ₁, Summable fun n ↦ g n x₂ * h n x₁) →
      (∑' n, ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁ < ∞) →
      Integrable (fun x₁ ↦ (∑' n, g n x₂ * h n x₁) * f x₁) μ₁ ∧
      ∫ x₁, (∑' n, g n x₂ * h n x₁) * f x₁ ∂μ₁ =
        ∑' n, (∫ x₁, h n x₁ * f x₁ ∂μ₁) * g n x₂ := by
    intro x₂ hk_x₂ hdom_x₂
    have hF_int : ∀ n : ℕ, Integrable (fun x₁ ↦ g n x₂ * (h n x₁ * f x₁)) μ₁ :=
      fun n ↦ (hhf_int n).const_mul (g n x₂)
    have hF_sum : ∀ᵐ x₁ ∂μ₁,
        HasSum (fun n ↦ g n x₂ * (h n x₁ * f x₁)) ((∑' n, g n x₂ * h n x₁) * f x₁) := by
      filter_upwards [hk_x₂] with x₁ hx₁
      have h1 : HasSum (fun n ↦ (g n x₂ * h n x₁) * f x₁) ((∑' n, g n x₂ * h n x₁) * f x₁) :=
        hx₁.hasSum.mul_right (f x₁)
      simpa only [mul_assoc] using h1
    have hsum_lint : ∑' n, ∫⁻ x₁, ‖g n x₂ * (h n x₁ * f x₁)‖ₑ ∂μ₁ ≠ ∞ := hdom_x₂.ne
    have hint := integrable_tsum_of_enorm_tsum_ne_top
      (fun n ↦ (hF_int n).aestronglyMeasurable) hsum_lint
    have htsum_eq := integral_tsum (fun n ↦ (hF_int n).aestronglyMeasurable) hsum_lint
    have hae_eq : (fun x₁ ↦ ∑' n, g n x₂ * (h n x₁ * f x₁)) =ᵐ[μ₁]
        fun x₁ ↦ (∑' n, g n x₂ * h n x₁) * f x₁ := by
      filter_upwards [hF_sum] with x₁ hx₁
      exact hx₁.tsum_eq
    refine ⟨hint.congr hae_eq, ?_⟩
    rw [← integral_congr_ae hae_eq, htsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [integral_const_mul, mul_comm (g n x₂)]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_k, hae_dom] with x₂ hk_x₂ hdom_x₂
    exact (hpoint_x₂ x₂ hk_x₂ hdom_x₂).1
  · filter_upwards [hae_k, hae_dom] with x₂ hk_x₂ hdom_x₂
    exact (hpoint_x₂ x₂ hk_x₂ hdom_x₂).2

/-- **Delgado's integral kernel characterization of nuclear operators on `Lᵖ`.** On `σ`-finite
measure spaces `(α₁, μ₁)` and `(α₂, μ₂)` with `1 ≤ p₁ < ∞`, `1 ≤ p₂ ≤ ∞`, and `1/p₁ + 1/p₁' = 1`,
a bounded linear operator `T : L^{p₁}(μ₁) →L[𝕜] L^{p₂}(μ₂)` is nuclear if and only if it is
represented by a strongly measurable kernel `K(x₂, x₁) = ∑' n, g n x₂ * h n x₁` with
`∑' n, ‖h n‖ * ‖g n‖ < ∞`. -/
theorem mem_nuclearOperators_iff_exists_kernel {α₁ α₂ 𝕜 : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [RCLike 𝕜] {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁]
    (hp₁ : p₁ ≠ ∞) (T : Lp 𝕜 p₁ μ₁ →L[𝕜] Lp 𝕜 p₂ μ₂) :
    T ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 p₁ μ₁) (Lp 𝕜 p₂ μ₂) ↔
      ∃ (K : α₂ × α₁ → 𝕜) (h : ℕ → Lp 𝕜 p₁' μ₁) (g : ℕ → Lp 𝕜 p₂ μ₂),
        StronglyMeasurable K ∧
        Summable (fun n ↦ ‖h n‖ * ‖g n‖) ∧
        (K =ᵐ[μ₂.prod μ₁] fun z ↦ ∑' n, g n z.1 * h n z.2) ∧
        ∀ f : Lp 𝕜 p₁ μ₁,
          (∀ᵐ x₂ ∂μ₂, Integrable (fun x₁ ↦ K (x₂, x₁) * f x₁) μ₁) ∧
          ((T f : α₂ → 𝕜) =ᵐ[μ₂] fun x₂ ↦ ∫ x₁, K (x₂, x₁) * f x₁ ∂μ₁) := by
  constructor
  · intro hT
    obtain ⟨φ, g, hφg, hT_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hT
    let h : ℕ → Lp 𝕜 p₁' μ₁ := fun n ↦ (dualEquivOfHolderConjugate 𝕜 μ₁ p₁' p₁ hp₁).symm (φ n)
    have hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖ := by
      simpa only [h, LinearIsometryEquiv.norm_map] using hφg
    let K : α₂ × α₁ → 𝕜 := fun z ↦ ∑' n, g n z.1 * h n z.2
    have hK_meas : StronglyMeasurable K :=
      StronglyMeasurable.tsum fun n ↦
        (Lp.stronglyMeasurable (g n)).comp_fst.mul (Lp.stronglyMeasurable (h n)).comp_snd
    refine ⟨K, h, g, hK_meas, hhg, EventuallyEq.rfl, fun f ↦ ?_⟩
    obtain ⟨hint_ae, hker_ae⟩ := ae_integral_kernel_mul_eq_tsum hhg f
    have hφ_eq : ∀ n : ℕ, φ n f = ∫ x₁, h n x₁ * f x₁ ∂μ₁ :=
      fun n ↦ (integral_dualEquivOfHolderConjugate_symm_mul hp₁ (φ n) f).symm
    have hTf_ae := ae_hasSum_apply_smul hφg f (hT_sum f)
    refine ⟨hint_ae, ?_⟩
    filter_upwards [hTf_ae, hker_ae] with x₂ hx1 hx2
    rw [hx1, hx2]
    exact tsum_congr fun n ↦ by rw [hφ_eq n]
  · rintro ⟨K, h, g, _, hhg, hK_ae, hT_rep⟩
    let φ : ℕ → StrongDual 𝕜 (Lp 𝕜 p₁ μ₁) :=
      fun n ↦ dualEquivOfHolderConjugate 𝕜 μ₁ p₁' p₁ hp₁ (h n)
    have hφg : Summable fun n ↦ ‖φ n‖ * ‖g n‖ := by
      simpa only [φ, LinearIsometryEquiv.norm_map] using hhg
    have hnorm_sum : Summable fun n ↦ ‖TauCeti.NuclearOperator.smulRight (φ n) (g n)‖ := by
      simpa only [TauCeti.NuclearOperator.norm_smulRight] using hφg
    have hU := (Summable.of_norm hnorm_sum).hasSum
    let S : Lp 𝕜 p₁ μ₁ →L[𝕜] Lp 𝕜 p₂ μ₂ :=
      (∑' n, TauCeti.NuclearOperator.smulRight (φ n) (g n)).toContinuousLinearMap
    have hS_sum : ∀ f : Lp 𝕜 p₁ μ₁, HasSum (fun n ↦ φ n f • g n) (S f) := fun f ↦
      (NormedSpace.hasSum_smulRight_of_hasSum hU).map
        (ContinuousLinearMap.apply 𝕜 (Lp 𝕜 p₂ μ₂) f) (ContinuousLinearMap.continuous _)
    have hS_mem : S ∈ TauCeti.nuclearOperators 𝕜 (Lp 𝕜 p₁ μ₁) (Lp 𝕜 p₂ μ₂) :=
      TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨φ, g, hφg, hS_sum⟩
    suffices T = S by rwa [this]
    ext1 f
    refine Lp.ext ?_
    obtain ⟨_, hTf_ae⟩ := hT_rep f
    obtain ⟨_, hker_ae⟩ := ae_integral_kernel_mul_eq_tsum hhg f
    have hSf_ae := ae_hasSum_apply_smul hφg f (hS_sum f)
    have hK_slice : ∀ᵐ x₂ ∂μ₂,
        ∫ x₁, K (x₂, x₁) * f x₁ ∂μ₁ = ∫ x₁, (∑' n, g n x₂ * h n x₁) * f x₁ ∂μ₁ := by
      filter_upwards [Measure.ae_ae_of_ae_prod hK_ae] with x₂ hx₂
      refine integral_congr_ae ?_
      filter_upwards [hx₂] with x₁ hx₁
      rw [hx₁]
    filter_upwards [hTf_ae, hK_slice, hker_ae, hSf_ae] with x₂ hxT hxK hxker hxS
    rw [hxT, hxK, hxker, hxS]
    exact tsum_congr fun n ↦ by rw [dualEquivOfHolderConjugate_apply]

/-- **Diagonal integral trace formula on `Lᵖ`.** For a nuclear operator `T : Lᵖ(μ) →L[𝕜] Lᵖ(μ)`
on a `σ`-finite measure space (`1 ≤ p < ∞`, `1/p + 1/q = 1`) represented by
`T f = ∑' n, ⟨h n, f⟩ • g n` with `∑' n, ‖h n‖ * ‖g n‖ < ∞`, the diagonal kernel
`x ↦ ∑' n, h n x * g n x` is `μ`-integrable and `tr(T) = ∫ x, ∑' n, h n x * g n x ∂μ`. -/
theorem nuclearTrace_eq_integral_diag {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} [SigmaFinite μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] (hp : p ≠ ∞)
    (hMAP : TauCeti.HasApproximationProperty 𝕜 (Lp 𝕜 p μ))
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ} {h : ℕ → Lp 𝕜 q μ} {g : ℕ → Lp 𝕜 p μ}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖)
    (hT : ∀ f : Lp 𝕜 p μ,
      HasSum (fun n ↦ (dualEquivOfHolderConjugate 𝕜 μ q p hp (h n) f) • g n) (T f)) :
    (∀ᵐ x ∂μ, Summable fun n ↦ h n x * g n x) ∧
      Integrable (fun x ↦ ∑' n, h n x * g n x) μ ∧
      NormedSpace.nuclearTrace 𝕜 hMAP T = ∫ x, ∑' n, h n x * g n x ∂μ := by
  let φ : ℕ → StrongDual 𝕜 (Lp 𝕜 p μ) :=
    fun n ↦ dualEquivOfHolderConjugate 𝕜 μ q p hp (h n)
  have hφg : Summable fun n ↦ ‖φ n‖ * ‖g n‖ := by
    simpa only [φ, LinearIsometryEquiv.norm_map] using hhg
  have hterm_int : ∀ n : ℕ, Integrable (fun x ↦ h n x * g n x) μ :=
    fun n ↦ (integrable_lpMul_and_enorm_le (h n) (g n)).1
  have hterm_lint : ∀ n : ℕ, ∫⁻ x, ‖h n x * g n x‖ₑ ∂μ ≤ ‖h n‖ₑ * ‖g n‖ₑ :=
    fun n ↦ (integrable_lpMul_and_enorm_le (h n) (g n)).2
  have hsum_lint : ∑' n, ∫⁻ x, ‖h n x * g n x‖ₑ ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_enorm_mul_ne_top_of_summable hhg) (tsum_le_tsum hterm_lint)
  have hae_sum : ∀ᵐ x ∂μ, Summable fun n ↦ h n x * g n x := by
    have hmeas : ∀ n : ℕ, AEMeasurable (fun x ↦ ‖h n x * g n x‖ₑ) μ :=
      fun n ↦ (hterm_int n).aestronglyMeasurable.eNorm
    have hlint_lt : ∫⁻ x, ∑' n, ‖h n x * g n x‖ₑ ∂μ < ∞ := by
      rw [lintegral_tsum hmeas]
      exact lt_top_iff_ne_top.2 hsum_lint
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne] with x hx
    exact Summable.of_norm (NNReal.summable_coe.2
      (ENNReal.tsum_coe_ne_top_iff_summable.1 hx.ne))
  have hint_diag := integrable_tsum_of_enorm_tsum_ne_top
    (fun n ↦ (hterm_int n).aestronglyMeasurable) hsum_lint
  have hint_eq := integral_tsum (fun n ↦ (hterm_int n).aestronglyMeasurable) hsum_lint
  obtain ⟨_, htr_eq⟩ := NormedSpace.nuclearTrace_eq_tsum_of_hasSum hMAP hφg hT
  refine ⟨hae_sum, hint_diag, ?_⟩
  rw [htr_eq, hint_eq]
  exact tsum_congr fun n ↦ by rw [dualEquivOfHolderConjugate_apply]

end IntegralKernel

end MeasureTheory.Lp

/-! ### Discrete `lp` specialization -/

namespace lp

section SequenceKernel

private theorem summable_tsum_snd_of_prod {α β G : Type*} [NormedAddCommGroup G]
    [CompleteSpace G] {f : α × β → G} (hf : Summable f) :
    Summable fun a ↦ ∑' b, f (a, b) :=
  (((Equiv.sigmaEquivProd α β).hasSum_iff.2 hf.hasSum).sigma fun a ↦
    (hf.prod_factor a).hasSum).summable

private theorem summable_mul_of_holder {𝕜 ι : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : q.HolderConjugate p] (hp : p ≠ ∞)
    (a : lp (fun _ : ι ↦ 𝕜) q) (b : lp (fun _ : ι ↦ 𝕜) p) :
    Summable (fun i ↦ ‖a i * b i‖) ∧
      ∑' i, ‖a i * b i‖ ≤ ‖a‖ * ‖b‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  by_cases hq_top : q = ∞
  · subst hq_top
    have hp_eq1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    subst hp_eq1
    have h1_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    have hb_sum : Summable fun i ↦ ‖b i‖ := by simpa using (lp.memℓp b).summable h1_pos
    have hb_norm : ∑' i, ‖b i‖ = ‖b‖ := by rw [lp.norm_eq_tsum_rpow h1_pos]; simp
    have hsum : Summable fun i ↦ ‖a i * b i‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (hb_sum.mul_left ‖a‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
        (norm_nonneg _)
    refine ⟨hsum, ?_⟩
    calc ∑' i, ‖a i * b i‖
        ≤ ∑' i, ‖a‖ * ‖b i‖ := hsum.tsum_le_tsum (fun i ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
              (norm_nonneg _)) (hb_sum.mul_left ‖a‖)
      _ = ‖a‖ * ∑' i, ‖b i‖ := tsum_mul_left
      _ = ‖a‖ * ‖b‖ := by rw [hb_norm]
  · have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
    have hq₀ : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq_top
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
    have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 fun hq_eq1 ↦ hp
      ((ENNReal.HolderConjugate.eq_top_iff_eq_one p q).2 hq_eq1.symm)
    have hq_one : 1 < q.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq_gt1
    have hqp_real : q.toReal.HolderConjugate p.toReal := hpq.toReal hq_one
    have ha_sum : Summable fun i ↦ ‖a i‖₊ ^ q.toReal :=
      NNReal.summable_coe.1 (by simpa using (lp.memℓp a).summable hq_pos)
    have hb_sum : Summable fun i ↦ ‖b i‖₊ ^ p.toReal :=
      NNReal.summable_coe.1 (by simpa using (lp.memℓp b).summable hp_pos)
    obtain ⟨hnn_sum, hnn_le⟩ :=
      NNReal.summable_and_inner_le_Lp_mul_Lq_tsum hqp_real ha_sum hb_sum
    have hsum : Summable fun i ↦ ‖a i * b i‖ :=
      (NNReal.summable_coe.2 hnn_sum).congr fun i ↦ by simp [norm_mul]
    refine ⟨hsum, ?_⟩
    have ha_norm : ((∑' i, ‖a i‖₊ ^ q.toReal) ^ (1 / q.toReal) : ℝ) = ‖a‖ := by
      rw [lp.norm_eq_tsum_rpow hq_pos, NNReal.coe_tsum]; simp
    have hb_norm : ((∑' i, ‖b i‖₊ ^ p.toReal) ^ (1 / p.toReal) : ℝ) = ‖b‖ := by
      rw [lp.norm_eq_tsum_rpow hp_pos, NNReal.coe_tsum]; simp
    have hreal := NNReal.coe_le_coe.2 hnn_le
    rw [NNReal.coe_tsum, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
      ha_norm, hb_norm] at hreal
    simpa [norm_mul] using hreal

private theorem summable_kernel_mul_prod {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁] (hp₁ : p₁ ≠ ∞)
    {h : ℕ → lp (fun _ : ι₁ ↦ 𝕜) p₁'} {g : ℕ → lp (fun _ : ι₂ ↦ 𝕜) p₂}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖) (x : lp (fun _ : ι₁ ↦ 𝕜) p₁) (i₂ : ι₂) :
    Summable fun q : ℕ × ι₁ ↦ g q.1 i₂ * (h q.1 q.2 * x q.2) := by
  have hp₂_0 : p₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₂)).ne'
  refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦ ?_, ?_⟩)
  · simpa only [norm_mul] using
      (summable_mul_of_holder (p := p₁) (q := p₁') hp₁ (h n) x).1.mul_left ‖g n i₂‖
  · have hbound : ∀ n : ℕ, ∑' i₁, ‖g n i₂ * (h n i₁ * x i₁)‖ ≤ (‖h n‖ * ‖g n‖) * ‖x‖ := by
      intro n
      have heq : (fun i₁ ↦ ‖g n i₂ * (h n i₁ * x i₁)‖) = fun i₁ ↦ ‖g n i₂‖ * ‖h n i₁ * x i₁‖ :=
        funext fun i₁ ↦ norm_mul _ _
      rw [heq, tsum_mul_left]
      calc ‖g n i₂‖ * ∑' i₁, ‖h n i₁ * x i₁‖
          ≤ ‖g n‖ * (‖h n‖ * ‖x‖) :=
            mul_le_mul (lp.norm_apply_le_norm hp₂_0 (g n) i₂)
              (summable_mul_of_holder (p := p₁) (q := p₁') hp₁ (h n) x).2
              (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
        _ = (‖h n‖ * ‖g n‖) * ‖x‖ := by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hbound
      (hhg.mul_right ‖x‖)

/-- For sequences `h : ℕ → ℓ^{p₁'}(ι₁)` and `g : ℕ → ℓ^{p₂}(ι₂)` with `∑' n, ‖h n‖ * ‖g n‖ < ∞`,
the rank-one matrix series `∑' n, g n i₂ * h n i₁` is absolutely summable at every coordinate
`(i₂, i₁) : ι₂ × ι₁`. -/
theorem summable_kernel_of_summable_norm_mul {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜]
    {p₂ p₁' : ℝ≥0∞} [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')]
    {h : ℕ → lp (fun _ : ι₁ ↦ 𝕜) p₁'} {g : ℕ → lp (fun _ : ι₂ ↦ 𝕜) p₂}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖) (i₂ : ι₂) (i₁ : ι₁) :
    Summable fun n ↦ g n i₂ * h n i₁ := by
  have hp₁'_0 : p₁' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁')).ne'
  have hp₂_0 : p₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₂)).ne'
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hhg)
  rw [norm_mul, mul_comm (‖g n i₂‖)]
  exact mul_le_mul (lp.norm_apply_le_norm hp₁'_0 (h n) i₁)
    (lp.norm_apply_le_norm hp₂_0 (g n) i₂) (norm_nonneg _) (norm_nonneg _)

private theorem tsum_kernel_mul_eq {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁] (hp₁ : p₁ ≠ ∞)
    {h : ℕ → lp (fun _ : ι₁ ↦ 𝕜) p₁'} {g : ℕ → lp (fun _ : ι₂ ↦ 𝕜) p₂}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖) (x : lp (fun _ : ι₁ ↦ 𝕜) p₁) (i₂ : ι₂) :
    Summable (fun i₁ : ι₁ ↦ (∑' n : ℕ, g n i₂ * h n i₁) * x i₁) ∧
      (∑' i₁ : ι₁, (∑' n : ℕ, g n i₂ * h n i₁) * x i₁) =
        ∑' n : ℕ, (lp.dualEquiv 𝕜 ι₁ p₁' p₁ hp₁ (h n) x) * g n i₂ := by
  have hdouble := summable_kernel_mul_prod (p₁ := p₁) (p₂ := p₂) (p₁' := p₁') hp₁ hhg x i₂
  have heq : ∀ i₁ : ι₁, (∑' n : ℕ, g n i₂ * h n i₁) * x i₁ =
      ∑' n : ℕ, g n i₂ * (h n i₁ * x i₁) := fun i₁ ↦ by
    have hk := (summable_kernel_of_summable_norm_mul hhg i₂ i₁).hasSum.mul_right (x i₁)
    simpa only [mul_assoc] using hk.tsum_eq.symm
  refine ⟨(funext heq).symm ▸ summable_tsum_snd_of_prod hdouble.prod_symm, ?_⟩
  rw [(tsum_congr heq).trans hdouble.tsum_comm]
  exact tsum_congr fun n ↦ by
    rw [tsum_mul_left, mul_comm (g n i₂), ← lp.dualEquiv_apply hp₁ (h n) x]

private theorem eval_tsum_apply_smul_eq {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) p₁)}
    {g : ℕ → lp (fun _ : ι₂ ↦ 𝕜) p₂} {T : lp (fun _ : ι₁ ↦ 𝕜) p₁ →L[𝕜] lp (fun _ : ι₂ ↦ 𝕜) p₂}
    (hT : ∀ x, HasSum (fun n ↦ φ n x • g n) (T x)) (x : lp (fun _ : ι₁ ↦ 𝕜) p₁) (i₂ : ι₂) :
    T x i₂ = ∑' n, φ n x * g n i₂ := by
  have heval := (hT x).map (lp.evalCLM 𝕜 (fun _ : ι₂ ↦ 𝕜) p₂ i₂) (ContinuousLinearMap.continuous _)
  simpa only [Function.comp_def, lp.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] using heval.tsum_eq.symm

/-- **Discrete kernel characterization of nuclear operators on `ℓᵖ`.** For `1 ≤ p₁ < ∞`,
`1 ≤ p₂ ≤ ∞`, and `1/p₁ + 1/p₁' = 1`, a bounded linear operator `T : ℓ^{p₁}(ι₁) →L[𝕜] ℓ^{p₂}(ι₂)`
is nuclear if and only if it is given by an infinite matrix `K(i₂, i₁) = ∑' n, g n i₂ * h n i₁`
with `∑' n, ‖h n‖ * ‖g n‖ < ∞` and `T x i₂ = ∑' i₁, K(i₂, i₁) * x i₁`. -/
theorem mem_nuclearOperators_iff_exists_kernel {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜]
    {p₁ p₂ p₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')]
    [p₁'.HolderConjugate p₁] (hp₁ : p₁ ≠ ∞)
    (T : lp (fun _ : ι₁ ↦ 𝕜) p₁ →L[𝕜] lp (fun _ : ι₂ ↦ 𝕜) p₂) :
    T ∈ TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) p₁) (lp (fun _ : ι₂ ↦ 𝕜) p₂) ↔
      ∃ (K : ι₂ × ι₁ → 𝕜) (h : ℕ → lp (fun _ : ι₁ ↦ 𝕜) p₁')
        (g : ℕ → lp (fun _ : ι₂ ↦ 𝕜) p₂),
        Summable (fun n ↦ ‖h n‖ * ‖g n‖) ∧
        (∀ i₂ i₁, K (i₂, i₁) = ∑' n, g n i₂ * h n i₁) ∧
        ∀ (x : lp (fun _ : ι₁ ↦ 𝕜) p₁) (i₂ : ι₂),
          Summable (fun i₁ ↦ K (i₂, i₁) * x i₁) ∧ T x i₂ = ∑' i₁, K (i₂, i₁) * x i₁ := by
  constructor
  · intro hT
    obtain ⟨φ, g, hφg, hT_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hT
    let h : ℕ → lp (fun _ : ι₁ ↦ 𝕜) p₁' := fun n ↦ (lp.dualEquiv 𝕜 ι₁ p₁' p₁ hp₁).symm (φ n)
    have hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖ := by
      simpa only [h, LinearIsometryEquiv.norm_map] using hφg
    refine ⟨fun z ↦ ∑' n, g n z.1 * h n z.2, h, g, hhg, fun _ _ ↦ rfl, fun x i₂ ↦ ?_⟩
    obtain ⟨hsum_i₁, hker_eq⟩ := tsum_kernel_mul_eq hp₁ hhg x i₂
    refine ⟨hsum_i₁, (eval_tsum_apply_smul_eq hT_sum x i₂).trans
      (hker_eq.symm ▸ tsum_congr fun n ↦ ?_)⟩
    simp only [h, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨K, h, g, hhg, hK_eq, hT_rep⟩
    let φ : ℕ → StrongDual 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) p₁) :=
      fun n ↦ lp.dualEquiv 𝕜 ι₁ p₁' p₁ hp₁ (h n)
    have hφg : Summable fun n ↦ ‖φ n‖ * ‖g n‖ := by
      simpa only [φ, LinearIsometryEquiv.norm_map] using hhg
    have hnorm_sum : Summable fun n ↦ ‖TauCeti.NuclearOperator.smulRight (φ n) (g n)‖ := by
      simpa only [TauCeti.NuclearOperator.norm_smulRight] using hφg
    have hU := (Summable.of_norm hnorm_sum).hasSum
    let S : lp (fun _ : ι₁ ↦ 𝕜) p₁ →L[𝕜] lp (fun _ : ι₂ ↦ 𝕜) p₂ :=
      (∑' n, TauCeti.NuclearOperator.smulRight (φ n) (g n)).toContinuousLinearMap
    have hS_sum : ∀ x : lp (fun _ : ι₁ ↦ 𝕜) p₁, HasSum (fun n ↦ φ n x • g n) (S x) := fun x ↦
      (NormedSpace.hasSum_smulRight_of_hasSum hU).map
        (ContinuousLinearMap.apply 𝕜 (lp (fun _ : ι₂ ↦ 𝕜) p₂) x) (ContinuousLinearMap.continuous _)
    have hS_mem :
        S ∈ TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) p₁) (lp (fun _ : ι₂ ↦ 𝕜) p₂) :=
      TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨φ, g, hφg, hS_sum⟩
    suffices T = S by rwa [this]
    ext x i₂
    have hK_congr : (∑' i₁ : ι₁, K (i₂, i₁) * x i₁) =
        ∑' i₁ : ι₁, (∑' n : ℕ, g n i₂ * h n i₁) * x i₁ :=
      tsum_congr fun i₁ ↦ by rw [hK_eq i₂ i₁]
    rw [(hT_rep x i₂).2, eval_tsum_apply_smul_eq hS_sum x i₂,
      hK_congr, (tsum_kernel_mul_eq hp₁ hhg x i₂).2]

/-- **Diagonal series trace formula on `ℓᵖ`.** For a nuclear operator
`T : ℓᵖ(ι, 𝕜) →L[𝕜] ℓᵖ(ι, 𝕜)` (`1 ≤ p < ∞`, `1/p + 1/q = 1`) represented by
`T x = ∑' n, ⟨h n, x⟩ • g n` with `∑' n, ‖h n‖ * ‖g n‖ < ∞`, the diagonal entries
`i ↦ ∑' n, h n i * g n i` are summable and `tr(T) = ∑' i, ∑' n, h n i * g n i`. -/
theorem nuclearTrace_eq_tsum_diag {𝕜 ι : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] (hp : p ≠ ∞)
    (hMAP : TauCeti.HasApproximationProperty 𝕜 (lp (fun _ : ι ↦ 𝕜) p))
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p}
    {h : ℕ → lp (fun _ : ι ↦ 𝕜) q} {g : ℕ → lp (fun _ : ι ↦ 𝕜) p}
    (hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖)
    (hT : ∀ x : lp (fun _ : ι ↦ 𝕜) p,
      HasSum (fun n ↦ (lp.dualEquiv 𝕜 ι q p hp (h n) x) • g n) (T x)) :
    Summable (fun i : ι ↦ ∑' n, h n i * g n i) ∧
      NormedSpace.nuclearTrace 𝕜 hMAP T = ∑' i : ι, ∑' n, h n i * g n i := by
  let φ : ℕ → StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := fun n ↦ lp.dualEquiv 𝕜 ι q p hp (h n)
  have hφg : Summable fun n ↦ ‖φ n‖ * ‖g n‖ := by
    simpa only [φ, LinearIsometryEquiv.norm_map] using hhg
  have hdouble : Summable fun z : ℕ × ι ↦ h z.1 z.2 * g z.1 z.2 := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun n ↦ (summable_mul_of_holder hp (h n) (g n)).1, ?_⟩)
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (summable_mul_of_holder hp (h n) (g n)).2) hhg
  obtain ⟨_, htr_eq⟩ := NormedSpace.nuclearTrace_eq_tsum_of_hasSum hMAP hφg hT
  refine ⟨summable_tsum_snd_of_prod hdouble.prod_symm, ?_⟩
  rw [htr_eq, hdouble.tsum_comm]
  exact tsum_congr fun n ↦ by rw [lp.dualEquiv_apply]

/-- **Coordinate-diagonal trace formula on `ℓᵖ`.** Every nuclear operator
`T : ℓᵖ(ι, 𝕜) →L[𝕜] ℓᵖ(ι, 𝕜)` (`1 ≤ p < ∞`) has summable diagonal matrix entries `T e_i i` and
satisfies `tr(T) = ∑' i : ι, T (lp.single p i 1) i`. -/
theorem nuclearTrace_eq_tsum_single {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hMAP : TauCeti.HasApproximationProperty 𝕜 (lp (fun _ : ι ↦ 𝕜) p))
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) p)) :
    Summable (fun i : ι ↦ T (lp.single p i 1) i) ∧
      NormedSpace.nuclearTrace 𝕜 hMAP T = ∑' i : ι, T (lp.single p i 1) i := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let q : ℝ≥0∞ := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hqp : q.HolderConjugate p := hpq.symm
  obtain ⟨φ, g, hφg, hT_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hT
  let h : ℕ → lp (fun _ : ι ↦ 𝕜) q := fun n ↦ (lp.dualEquiv 𝕜 ι q p hp).symm (φ n)
  have hhg : Summable fun n ↦ ‖h n‖ * ‖g n‖ := by
    simpa only [h, LinearIsometryEquiv.norm_map] using hφg
  have hT' : ∀ x : lp (fun _ : ι ↦ 𝕜) p,
      HasSum (fun n ↦ (lp.dualEquiv 𝕜 ι q p hp (h n) x) • g n) (T x) := fun x ↦ by
    simpa only [h, LinearIsometryEquiv.apply_symm_apply] using hT_sum x
  obtain ⟨hsum_diag, htr_diag⟩ := nuclearTrace_eq_tsum_diag hp hMAP hhg hT'
  have hdiag_eq : ∀ i : ι, T (lp.single p i 1) i = ∑' n, h n i * g n i := fun i ↦ by
    rw [eval_tsum_apply_smul_eq hT_sum (lp.single p i 1) i]
    exact tsum_congr fun n ↦ by simp only [h, lp.dualEquiv_symm_apply]
  rw [funext hdiag_eq]
  exact ⟨hsum_diag, htr_diag⟩

end SequenceKernel

end lp

/-! ### Non-vacuity witnesses -/

namespace MeasureTheory.Lp

/-- Concrete non-vacuity witness on `L¹(ℝ)`: the rank-one projection onto `1_{[0, 1]}` is a
nonzero nuclear operator on `Lp ℝ 1 volume` with nuclear trace `1`. -/
theorem nuclearKernel_volume_witness :
    let μ : Measure ℝ := volume
    let g₀ : Lp ℝ 1 μ :=
      indicatorConstLp 1 (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        measure_Icc_lt_top.ne (1 : ℝ)
    let h₀ : Lp ℝ ∞ μ :=
      indicatorConstLp ∞ (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        measure_Icc_lt_top.ne (1 : ℝ)
    let T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ := (toDual ℝ μ ∞ 1 h₀).smulRight g₀
    T ∈ TauCeti.nuclearOperators ℝ (Lp ℝ 1 μ) (Lp ℝ 1 μ) ∧
      T ≠ 0 ∧
      NormedSpace.nuclearTrace ℝ
        (TauCeti.HasMetricApproximationProperty.hasBoundedApproximationProperty
          (hasMetricApproximationProperty ℝ 1 ENNReal.one_ne_top μ)).hasApproximationProperty T =
        1 ∧
      (T g₀ : ℝ → ℝ) =ᵐ[μ] (g₀ : ℝ → ℝ) := by
  intro μ g₀ h₀ T
  have hpair : toDual ℝ μ ∞ 1 h₀ g₀ = 1 := by
    rw [toDual_apply]
    have hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1)
    have hμs : μ (Icc (0 : ℝ) 1) ≠ ∞ := measure_Icc_lt_top.ne
    have hcongr : (fun x ↦ h₀ x * g₀ x) =ᵐ[μ] (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := hμs) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs) (c := (1 : ℝ))] with x hx1 hx2
      change indicatorConstLp ∞ _ _ _ x * indicatorConstLp 1 _ _ _ x = _
      rw [hx1, hx2]
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc]
    norm_num
  have hTg₀ : T g₀ = g₀ := by simp [T, ContinuousLinearMap.smulRight_apply, hpair]
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by simp [h0] at hpair
  refine ⟨TauCeti.smulRight_mem_nuclearOperators _ _,
    fun hT0 ↦ hg₀_ne (by simpa [hT0] using hTg₀.symm),
    by rw [NormedSpace.nuclearTrace_smulRight, hpair],
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 1 μ ↦ (u : ℝ → ℝ)) hTg₀)⟩

end MeasureTheory.Lp

namespace lp

/-- Concrete non-vacuity witness on `ℓ¹(ℕ)`: the rank-one projection onto the `0`-th unit basis
vector `e₀` is a nonzero nuclear operator on `lp (fun _ : ℕ ↦ ℝ) 1` with nuclear trace `1`. -/
theorem nuclearKernel_nat_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 1
    let e₀ : E := lp.single 1 (0 : ℕ) (1 : ℝ)
    let T : E →L[ℝ] E := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0).smulRight e₀
    T ∈ TauCeti.nuclearOperators ℝ E E ∧
      T ≠ 0 ∧
      NormedSpace.nuclearTrace ℝ
        (TauCeti.HasMetricApproximationProperty.hasBoundedApproximationProperty
          (TauCeti.hasMetricApproximationProperty_lp (𝕜 := ℝ) (ι := ℕ)
            ENNReal.one_ne_top)).hasApproximationProperty T =
        1 ∧
      T e₀ = e₀ := by
  intro E e₀ T
  have heval : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0 e₀ = 1 := by simp [e₀]
  have hTe₀ : T e₀ = e₀ := by simp [T, ContinuousLinearMap.smulRight_apply, heval]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at heval
  refine ⟨TauCeti.smulRight_mem_nuclearOperators _ _,
    fun hT0 ↦ he₀_ne (by simpa [hT0] using hTe₀.symm),
    by rw [NormedSpace.nuclearTrace_smulRight, heval], hTe₀⟩

end lp

end
