/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedExponential.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Half-Line `MemExpW1InftyPos` Regularity and Laplace Transform Decay Estimates

Half-line continuous representative extraction, weak-derivative extraction, weight-drop closure
under `t ↦ t * f t`, elementary Laplace decay, holomorphy and derivative formula on
`{z : ℂ | -ρ < z.re}`, `1 / ‖z‖` integration-by-parts decay, and derivative decay on
`{z : ℂ | -ρ' < z.re}` (`ρ' < ρ`).

## Main declarations

* `MeasureTheory.MemExpW1InftyPos.exists_continuousOn_rep`,
  `MeasureTheory.MemExpW1InftyPos.expBoundedOnIci_of_continuousOn`,
  `MeasureTheory.MemExpW1InftyPos.exists_hasWeakLineDerivOn`,
  `MeasureTheory.MemExpW1InftyPos.mul_id_of_lt`: half-line regularity and weight drop.
* `MeasureTheory.norm_integral_cexp_neg_mul_le_of_expBoundedOnIci`,
  `MeasureTheory.hasDerivAt_integral_cexp_neg_mul_of_expBoundedOnIci`,
  `MeasureTheory.differentiableOn_integral_cexp_neg_mul_of_expBoundedOnIci`,
  `MeasureTheory.hasDerivAt_integral_cexp_neg_mul_of_memExpW1InftyPos`,
  `MeasureTheory.differentiableOn_integral_cexp_neg_mul_of_memExpW1InftyPos`: elementary bound and
  complex analyticity of the Laplace transform.
* `MeasureTheory.mul_integral_cexp_neg_mul_eq_add_of_memExpW1InftyPos`,
  `MeasureTheory.norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_bound`,
  `MeasureTheory.exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_rep`,
  `MeasureTheory.exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos`,
  `MeasureTheory.exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_continuousOn`,
  `MeasureTheory.exists_norm_deriv_integral_cexp_neg_mul_le_of_memExpW1InftyPos`:
  integration-by-parts `1 / ‖z‖` and derivative decay estimates.

## References

* J. Douglas Wright, *A simple model of radiating solitary waves*, arXiv:2202.06339 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma abs_le_of_continuousOn_Ici_of_ae {g : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn g (Set.Ici 0))
    (hbd : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), |g t| ≤ C) :
    ∀ t ∈ Set.Ici (0 : ℝ), |g t| ≤ C := by
  have hIoi : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | |g t| ≤ C} := by
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ {t : ℝ | C < |g t|}) :=
      (hcont.abs.mono Set.Ioi_subset_Ici_self).isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hnull : volume (Set.Ioi (0 : ℝ) ∩ {t : ℝ | C < |g t|}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]
      exact measure_mono_null (fun _ (ht : C < |g _|) ↦ not_le.mpr ht) (ae_iff.mp hbd)
    have hempty := (hopen.measure_eq_zero_iff (μ := volume)).mp hnull
    intro t ht; by_contra hgt
    have hmem : t ∈ Set.Ioi (0 : ℝ) ∩ {t : ℝ | C < |g t|} :=
      ⟨ht, show C < |g t| from not_le.mp hgt⟩
    rw [hempty] at hmem; exact hmem
  have hclosed : IsClosed {t ∈ Set.Ici (0 : ℝ) | |g t| ≤ C} :=
    hcont.abs.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hsub : Set.Ioi (0 : ℝ) ⊆ {t ∈ Set.Ici (0 : ℝ) | |g t| ≤ C} :=
    fun t ht ↦ ⟨Set.Ioi_subset_Ici_self ht, hIoi ht⟩
  exact fun t ht ↦ ((hclosed.closure_subset_iff.mpr hsub) (by rwa [closure_Ioi])).2

private lemma eqOn_Ici_of_continuousOn_of_ae {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hae : f =ᵐ[volume.restrict (Set.Ioi 0)] g) : Set.EqOn f g (Set.Ici 0) := fun t ht ↦
  sub_eq_zero.mp (abs_nonpos_iff.mp (abs_le_of_continuousOn_Ici_of_ae (hf.sub hg)
    (hae.mono fun _ h ↦ by simp [h]) t ht))

/-- Continuous representative extraction on `[0, ∞)` from `MemExpW1InftyPos ρ f`, together with
`ExpBoundedOnIci ρ fRep`. -/
theorem MemExpW1InftyPos.exists_continuousOn_rep {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) :
    ∃ fRep : ℝ → ℝ, ContinuousOn fRep (Set.Ici 0) ∧
      f =ᵐ[volume.restrict (Set.Ioi 0)] fRep ∧ ExpBoundedOnIci ρ fRep := by
  obtain ⟨U, hU⟩ := hf
  let h' : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (TauCeti.W1p.gradient U)
  have hh'_loc : LocallyIntegrable h' volume :=
    ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2
      (Lp.memLp (TauCeti.W1p.gradient U))).locallyIntegrable le_top
  have hh'_int : ∀ a b, IntervalIntegrable h' volume a b := fun a b ↦
    intervalIntegrable_iff.2 ((hh'_loc.integrableOn_isCompact isCompact_uIcc).mono_set
      Set.uIoc_subset_uIcc)
  have hweak_all : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩
      (TauCeti.W1p.value U) (TauCeti.W1p.gradient U) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (1 : ℝ)
  have hI (n : ℕ) :
      ∃ c : ℝ, (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) ((n : ℝ) + 2))]
        fun t ↦ c + ∫ s in (1 : ℝ)..t, h' s := by
    have hsub : (⟨Set.Ioo (0 : ℝ) ((n : ℝ) + 2), isOpen_Ioo⟩ : Opens ℝ) ≤
        ⟨Set.Ioi 0, isOpen_Ioi⟩ := fun _ ht ↦ ht.1
    refine ((hweak_all.mono hsub).congr_ae_deriv ?_).exists_ae_eq_add_intervalIntegral
      ⟨zero_lt_one, by linarith⟩
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (Set.indicator_of_mem ht.1 (TauCeti.W1p.gradient U : ℝ → ℝ)).symm
  choose c hc using hI
  have hc0 (n : ℕ) : c n = c 0 := by
    have hsub : Set.Ioo (0 : ℝ) 2 ⊆ Set.Ioo (0 : ℝ) ((n : ℝ) + 2) :=
      Set.Ioo_subset_Ioo le_rfl (by linarith)
    have : (ae (volume.restrict (Set.Ioo (0 : ℝ) 2))).NeBot := ae_restrict_neBot.2 (by simp)
    have h0' : (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 2)]
        fun t ↦ c 0 + ∫ s in (1 : ℝ)..t, h' s := by
      simpa only [Nat.cast_zero, zero_add] using hc 0
    obtain ⟨_, htn, ht0⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub (hc n)).and h0').exists
    exact add_right_cancel (htn.symm.trans ht0)
  have hU_union : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 2) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, by linarith⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  let G : ℝ → ℝ := fun t ↦ c 0 + ∫ s in (1 : ℝ)..t, h' s
  have hG_ae_union : (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict
      (⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 2))] G :=
    (ae_restrict_iUnion_iff (fun n : ℕ ↦ Set.Ioo (0 : ℝ) ((n : ℝ) + 2))
      fun t ↦ (TauCeti.W1p.value U : ℝ → ℝ) t = G t).2 fun n ↦ by
      have h := hc n; rwa [hc0 n] at h
  have hG_ae : (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)] G :=
    ae_restrict_of_ae_restrict_of_subset hU_union.subset hG_ae_union
  have hG_cont : Continuous G :=
    continuous_const.add (intervalIntegral.continuous_primitive hh'_int 1)
  have hbd_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), |G t| ≤ ‖TauCeti.W1p.value U‖ := by
    filter_upwards [hG_ae, Lp.ae_norm_le_norm_top (TauCeti.W1p.value U)] with t ht1 ht2
    rwa [← ht1]
  let fRep : ℝ → ℝ := fun t ↦ Real.exp (-(ρ * t)) * G t
  refine ⟨fRep, (by fun_prop : Continuous fRep).continuousOn, ?_, (expBoundedOnIci_iff ρ fRep).mpr
    ⟨‖TauCeti.W1p.value U‖, fun t ht ↦ ?_⟩⟩
  · filter_upwards [hU, hG_ae] with t h1 h2
    dsimp only [fRep]
    rw [← h2, h1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · dsimp only [fRep]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
    exact abs_le_of_continuousOn_Ici_of_ae hG_cont.continuousOn hbd_ae t ht

/-- A function `f` satisfying `MemExpW1InftyPos ρ f` that is continuous on `[0, ∞)` satisfies
`ExpBoundedOnIci ρ f`. -/
theorem MemExpW1InftyPos.expBoundedOnIci_of_continuousOn {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hcont : ContinuousOn f (Set.Ici 0)) : ExpBoundedOnIci ρ f := by
  obtain ⟨fRep, hfRep_cont, hfRep_ae, hfRep_bd⟩ := hf.exists_continuousOn_rep
  have heq := eqOn_Ici_of_continuousOn_of_ae hcont hfRep_cont hfRep_ae
  obtain ⟨C, hC⟩ := (expBoundedOnIci_iff ρ fRep).mp hfRep_bd
  exact (expBoundedOnIci_iff ρ f).mpr ⟨C, fun t ht ↦ by simpa only [heq ht] using hC t ht⟩

/-- Weak-derivative extraction from `MemExpW1InftyPos ρ f`: there exists `f'` on `(0, ∞)` with
`HasWeakLineDerivOn` and `t ↦ Real.exp (ρ * t) * f' t ∈ L^\infty(0, ∞)`. -/
theorem MemExpW1InftyPos.exists_hasWeakLineDerivOn {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) :
    ∃ f' : ℝ → ℝ,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ f f' 1 ∧
      MemLp (fun t ↦ Real.exp (ρ * t) * f' t) ⊤ (volume.restrict (Set.Ioi 0)) :=
  (memExpW1InftyPos_iff.mp hf).2

private lemma memLp_top_mul_id_of_lt {ρ ρ' : ℝ} (hρ : ρ' < ρ) {g : ℝ → ℝ}
    (hg : MemLp (fun t ↦ Real.exp (ρ * t) * g t) ⊤ (volume.restrict (Set.Ioi 0))) :
    MemLp (fun t ↦ Real.exp (ρ' * t) * (t * g t)) ⊤ (volume.restrict (Set.Ioi 0)) := by
  have hδ : 0 < ρ - ρ' := sub_pos.mpr hρ
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t * Real.exp (-((ρ - ρ') * t)))
      (volume.restrict (Set.Ioi 0)) := by fun_prop
  refine MemLp.of_le (hg.const_mul (ρ - ρ')⁻¹)
    ((hmeas.mul hg.aestronglyMeasurable).congr (Eventually.of_forall fun t ↦ by
      simp only [Pi.mul_apply]
      calc (t * Real.exp (-((ρ - ρ') * t))) * (Real.exp (ρ * t) * g t)
          = (Real.exp (-((ρ - ρ') * t)) * Real.exp (ρ * t)) * (t * g t) := by ring
        _ = Real.exp (ρ' * t) * (t * g t) := by rw [← Real.exp_add]; congr 2; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hδ),
    abs_of_nonneg ht0]
  have hexp : Real.exp (ρ' * t) = Real.exp (-((ρ - ρ') * t)) * Real.exp (ρ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (ρ' * t) * (t * |g t|)
      = (t * Real.exp (-((ρ - ρ') * t))) * (Real.exp (ρ * t) * |g t|) := by
        linear_combination (t * |g t|) * hexp
    _ ≤ (ρ - ρ')⁻¹ * (Real.exp (ρ * t) * |g t|) :=
        mul_le_mul_of_nonneg_right (mul_exp_neg_le_inv hδ t)
          (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))

/-- Weight-drop closure under multiplication by `t`: if `MemExpW1InftyPos ρ f` and `ρ' < ρ`, then
`MemExpW1InftyPos ρ' (fun t ↦ t * f t)`. -/
theorem MemExpW1InftyPos.mul_id_of_lt {ρ ρ' : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hρ : ρ' < ρ) : MemExpW1InftyPos ρ' (fun t ↦ t * f t) := by
  obtain ⟨hf_mem, f', hweak, hf'_mem⟩ := memExpW1InftyPos_iff.mp hf
  have hweak_id : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩
      (fun t ↦ t * f t) (fun t ↦ t * f' t + f t) 1 := by
    have hid : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ t) := contDiff_id
    refine ((hweak.contDiff_smul hid).congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul])
  exact memExpW1InftyPos_iff.mpr ⟨memLp_top_mul_id_of_lt hρ hf_mem, fun t ↦ t * f' t + f t,
    hweak_id, ((memLp_top_mul_id_of_lt hρ hf'_mem).add (memLp_top_shrink_Ioi hρ.le hf_mem)).ae_eq
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring)⟩

private lemma integral_cexp_neg_mul_eq_zero_of_not_meas {f : ℝ → ℝ}
    (hm : ¬ AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Set.Ioi 0))) (z : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ) = 0 := by
  refine integral_undef fun hi ↦ hm ?_
  have hrec := ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (z * (t : ℂ))
    ).aestronglyMeasurable).mul hi.aestronglyMeasurable
  exact hrec.congr (Eventually.of_forall fun t ↦ by
    simp only [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add, neg_mul]; simp)

private lemma integrableOn_cexp_neg_mul_of_ae_bound {ρ M : ℝ} {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Set.Ioi 0)))
    (hf : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), Real.exp (ρ * t) * |f t| ≤ M)
    {z : ℂ} (hz : -ρ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (Set.Ioi 0) := by
  have hzρ : 0 < z.re + ρ := by linarith
  have hM : 0 ≤ M := by
    have : (ae (volume.restrict (Set.Ioi (0 : ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨_, ht⟩ := hf.exists; exact (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans ht
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hzρ).const_mul M)
    (((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).aestronglyMeasurable).mul
      hm) ?_
  filter_upwards [hf] with t ht
  rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  have hexp : Real.exp (-(z.re * t)) = Real.exp (-(z.re + ρ) * t) * Real.exp (ρ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(z.re * t)) * |f t|
      = Real.exp (-(z.re + ρ) * t) * (Real.exp (ρ * t) * |f t|) := by
        linear_combination |f t| * hexp
    _ ≤ M * Real.exp (-(z.re + ρ) * t) := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

private lemma norm_integral_cexp_neg_mul_le_of_ae_bound {ρ M : ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), Real.exp (ρ * t) * |f t| ≤ M)
    {z : ℂ} (hz : -ρ < z.re) :
    ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤ M / (z.re + ρ) := by
  have hzρ : 0 < z.re + ρ := by linarith
  by_cases hm : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Set.Ioi 0))
  · have hmaj : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(z.re + ρ) * t)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hzρ).const_mul M
    have hnorm : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), M * Real.exp (-(z.re + ρ) * t) :=
      norm_integral_le_of_norm_le hmaj (hf.mono fun t ht ↦ by
        rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
          Complex.norm_real, Real.norm_eq_abs]
        have hexp : Real.exp (-(z.re * t)) = Real.exp (-(z.re + ρ) * t) * Real.exp (ρ * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(z.re * t)) * |f t|
            = Real.exp (-(z.re + ρ) * t) * (Real.exp (ρ * t) * |f t|) := by
              linear_combination |f t| * hexp
          _ ≤ M * Real.exp (-(z.re + ρ) * t) := by
              rw [mul_comm M]; exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    have heval : ∫ t in Set.Ioi (0 : ℝ), M * Real.exp (-(z.re + ρ) * t) = M / (z.re + ρ) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hzρ) 0]
      simp only [mul_zero, Real.exp_zero, neg_mul, one_mul, neg_inv, neg_neg, div_eq_mul_inv]
    exact hnorm.trans_eq heval
  · rw [integral_cexp_neg_mul_eq_zero_of_not_meas hm z, norm_zero]; exact div_nonneg hM hzρ.le

/-- Elementary Laplace transform decay bound: if `ExpBoundedOnIci ρ f` and `-ρ < z.re`, then
`‖∫ t in Ioi 0, exp (-z * t) * f t‖ ≤ expSupNorm ρ f / (z.re + ρ)`. -/
theorem norm_integral_cexp_neg_mul_le_of_expBoundedOnIci {ρ : ℝ} {f : ℝ → ℝ}
    (hf : ExpBoundedOnIci ρ f) {z : ℂ} (hz : -ρ < z.re) :
    ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤
      expSupNorm ρ f / (z.re + ρ) :=
  norm_integral_cexp_neg_mul_le_of_ae_bound (expSupNorm_nonneg ρ f)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ mul_norm_le_expSupNorm hf (le_of_lt ht))
    hz

private lemma aestronglyMeasurable_mul_id_iff_Ioi {f : ℝ → ℝ} :
    AEStronglyMeasurable (fun t : ℝ ↦ ((t * f t : ℝ) : ℂ)) (volume.restrict (Set.Ioi 0)) ↔
      AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Set.Ioi 0)) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦
    ((Complex.continuous_ofReal.aestronglyMeasurable).mul hm).congr
      (Eventually.of_forall fun t ↦ by simp [Complex.ofReal_mul])⟩
  have hinv : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ)⁻¹) (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.inv).aestronglyMeasurable
  refine (hinv.mul hm).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Pi.mul_apply, Complex.ofReal_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)), one_mul]

/-- Complex derivative of the Laplace transform on `{z : ℂ | -ρ < z.re}` under
`ExpBoundedOnIci ρ f`. -/
theorem hasDerivAt_integral_cexp_neg_mul_of_expBoundedOnIci {ρ : ℝ} {f : ℝ → ℝ}
    (hf : ExpBoundedOnIci ρ f) {z : ℂ} (hz : -ρ < z.re) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      (-∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * f t : ℝ) : ℂ)) z := by
  by_cases hm : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Set.Ioi 0))
  · set ε : ℝ := (z.re + ρ) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hε2 : 0 < ε / 2 := half_pos hε
    let bound : ℝ → ℝ := fun t ↦ expSupNorm ρ f * (t * Real.exp (-(ε * t)))
    have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
      refine (((exp_neg_integrableOn_Ioi 0 hε2).const_mul (ε / 2)⁻¹).const_mul
        (expSupNorm ρ f)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [Real.norm_of_nonneg (mul_nonneg (expSupNorm_nonneg ρ f)
        (mul_nonneg ht0 (Real.exp_pos _).le))]
      refine mul_le_mul_of_nonneg_left ?_ (expSupNorm_nonneg ρ f)
      calc t * Real.exp (-(ε * t))
          = (t * Real.exp (-((ε / 2) * t))) * Real.exp (-(ε / 2) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (ε / 2)⁻¹ * Real.exp (-(ε / 2) * t) :=
            mul_le_mul_of_nonneg_right (mul_exp_neg_le_inv hε2 t) (Real.exp_pos _).le
    have hF_int := integrableOn_cexp_neg_mul_of_ae_bound (M := expSupNorm ρ f) hm
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ mul_norm_le_expSupNorm hf (le_of_lt ht))
      hz
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -(Complex.exp (-z * (t : ℂ)) * (t : ℂ)) * (f t : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ -(Complex.exp (-z * (t : ℂ)) * (t : ℂ))
        ).aestronglyMeasurable).mul hm
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (w : ℂ) (t : ℝ) ↦ Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      (F' := fun (w : ℂ) (t : ℝ) ↦ -(Complex.exp (-w * (t : ℂ)) * (t : ℂ)) * (f t : ℂ))
      (μ := volume.restrict (Set.Ioi 0)) (Metric.ball_mem_nhds z hε)
      (Eventually.of_forall fun w ↦
        ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-w * (t : ℂ))
          ).aestronglyMeasurable).mul hm)
      hF_int hF'_meas ?_ hbound_int ?_
    · refine hres.2.congr_deriv ?_
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [Complex.ofReal_mul]; ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have hw_re : ε ≤ w.re + ρ := by
        have hdist : z.re - w.re ≤ ‖z - w‖ := by simpa using Complex.re_le_norm (z - w)
        have hball : ‖w - z‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [norm_sub_rev] at hball; dsimp only [ε] at hball ⊢; linarith
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re,
        Complex.re_mul_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ht]
      have hexp_w : Real.exp (-(w.re * t)) = Real.exp (-((w.re + ρ) * t)) * Real.exp (ρ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(w.re * t)) * t * |f t|
          = (t * Real.exp (-((w.re + ρ) * t))) * (Real.exp (ρ * t) * |f t|) := by
            linear_combination t * |f t| * hexp_w
        _ ≤ (t * Real.exp (-(ε * t))) * expSupNorm ρ f := mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
              (mul_le_mul_of_nonneg_right hw_re (le_of_lt ht)))) (le_of_lt ht))
            (mul_norm_le_expSupNorm hf (le_of_lt ht))
            (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
            (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)
        _ = bound t := by simp only [bound]; ring
    · filter_upwards with t w _
      have hd : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (t : ℂ)))
          (-(Complex.exp (-w * (t : ℂ)) * (t : ℂ))) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp
      exact hd.mul_const (f t : ℂ)
  · rw [show (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ)) =
        fun _ ↦ 0 from funext (integral_cexp_neg_mul_eq_zero_of_not_meas hm),
      integral_cexp_neg_mul_eq_zero_of_not_meas (aestronglyMeasurable_mul_id_iff_Ioi.not.mpr hm) z,
      neg_zero]
    exact hasDerivAt_const z 0

/-- Analyticity (complex differentiability) of the Laplace transform on `{z : ℂ | -ρ < z.re}`
under `ExpBoundedOnIci ρ f`. -/
theorem differentiableOn_integral_cexp_neg_mul_of_expBoundedOnIci {ρ : ℝ} {f : ℝ → ℝ}
    (hf : ExpBoundedOnIci ρ f) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      {z : ℂ | -ρ < z.re} :=
  fun _ hz ↦ (hasDerivAt_integral_cexp_neg_mul_of_expBoundedOnIci hf
    hz).differentiableAt.differentiableWithinAt

/-- Complex derivative of the Laplace transform on `{z : ℂ | -ρ < z.re}` for any
`MemExpW1InftyPos ρ f` function. -/
theorem hasDerivAt_integral_cexp_neg_mul_of_memExpW1InftyPos {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) {z : ℂ} (hz : -ρ < z.re) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      (-∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * f t : ℝ) : ℂ)) z := by
  obtain ⟨fRep, _, hae, hbd⟩ := hf.exists_continuousOn_rep
  have hfn : (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ)) =
      fun w ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (fRep t : ℂ) :=
    funext fun _ ↦ integral_congr_ae (hae.mono fun _ ht ↦ by dsimp only; rw [ht])
  have hder : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * f t : ℝ) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * fRep t : ℝ) : ℂ) :=
    integral_congr_ae (hae.mono fun _ ht ↦ by dsimp only; rw [ht])
  rw [hfn, hder]; exact hasDerivAt_integral_cexp_neg_mul_of_expBoundedOnIci hbd hz

/-- Complex differentiability of the Laplace transform on `{z : ℂ | -ρ < z.re}` for any
`MemExpW1InftyPos ρ f` function. -/
theorem differentiableOn_integral_cexp_neg_mul_of_memExpW1InftyPos {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      {z : ℂ | -ρ < z.re} :=
  fun _ hz ↦ (hasDerivAt_integral_cexp_neg_mul_of_memExpW1InftyPos hf
    hz).differentiableAt.differentiableWithinAt

private lemma ae_bound_of_memLp_top_exp_mul {ρ : ℝ} {g : ℝ → ℝ}
    (hg : MemLp (fun t ↦ Real.exp (ρ * t) * g t) ⊤ (volume.restrict (Set.Ioi 0))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioi 0), Real.exp (ρ * t) * |g t| ≤ M := by
  let U := hg.toLp (fun t ↦ Real.exp (ρ * t) * g t)
  refine ⟨‖U‖, norm_nonneg _, ?_⟩
  filter_upwards [hg.coeFn_toLp, Lp.ae_norm_le_norm_top U] with t h1 h2
  rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h2; exact h2

/-- Exact Laplace integration-by-parts identity for a `MemExpW1InftyPos ρ f` function with
continuous representative `fRep` on `[0, ∞)` and weak derivative `f'`. -/
theorem mul_integral_cexp_neg_mul_eq_add_of_memExpW1InftyPos {ρ : ℝ} {f fRep f' : ℝ → ℝ}
    (hfRep_cont : ContinuousOn fRep (Set.Ici 0)) (hfRep_ae : f =ᵐ[volume.restrict (Set.Ioi 0)] fRep)
    (hfRep_bd : ExpBoundedOnIci ρ fRep)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ f f' 1)
    (hf'_mem : MemLp (fun t ↦ Real.exp (ρ * t) * f' t) ⊤ (volume.restrict (Set.Ioi 0)))
    {z : ℂ} (hz : -ρ < z.re) :
    z * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ) =
      (fRep 0 : ℂ) + ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ) := by
  obtain ⟨M', hM', hM'_ae⟩ := ae_bound_of_memLp_top_exp_mul hf'_mem
  have hf'_meas : AEStronglyMeasurable (fun t : ℝ ↦ (f' t : ℂ)) (volume.restrict (Set.Ioi 0)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hfRep_meas : AEStronglyMeasurable (fun t : ℝ ↦ (fRep t : ℂ)) (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn (hfRep_cont.mono Set.Ioi_subset_Ici_self)
      ).aestronglyMeasurable measurableSet_Ioi
  have hint_f := integrableOn_cexp_neg_mul_of_ae_bound (M := expSupNorm ρ fRep) hfRep_meas
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      mul_norm_le_expSupNorm hfRep_bd (le_of_lt ht)) hz
  have hint_f' := integrableOn_cexp_neg_mul_of_ae_bound hf'_meas hM'_ae hz
  rw [integral_congr_ae (hfRep_ae.mono fun t ht ↦
    show Complex.exp (-z * (t : ℂ)) * (f t : ℂ) = Complex.exp (-z * (t : ℂ)) * (fRep t : ℂ) from
      by rw [ht])]
  have hIBP : ∀ R : ℝ, 0 < R →
      z * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (fRep t : ℂ) =
        (fRep 0 : ℂ) - Complex.exp (-z * (R : ℂ)) * (fRep R : ℂ) +
          ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (f' t : ℂ) := by
    intro R hR
    have hsub : (⟨Set.Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Ioi 0, isOpen_Ioi⟩ := fun _ ht ↦ ht.1
    have hwR := hweak.mono hsub
    have hf'R : IntegrableOn f' (Set.Ioo 0 R) volume := by
      have hmaj : IntegrableOn (fun t : ℝ ↦ M' * Real.exp (-(ρ * t))) (Set.Ioo 0 R) :=
        (((by fun_prop : Continuous fun t : ℝ ↦ M' * Real.exp (-(ρ * t))).continuousOn
          ).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      refine hmaj.mono' (hweak.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_set hsub) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM'_ae] with t ht
      rw [Real.norm_eq_abs]
      calc |f' t| = (Real.exp (ρ * t) * |f' t|) * Real.exp (-(ρ * t)) := by
            rw [mul_assoc, mul_comm |f' t|, ← mul_assoc, Real.exp_neg,
              mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
        _ ≤ M' * Real.exp (-(ρ * t)) := mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    have haeR := ae_restrict_of_ae_restrict_of_subset hsub hfRep_ae
    have hcontR : ContinuousOn fRep (Set.Icc 0 R) := hfRep_cont.mono Set.Icc_subset_Ici_self
    have hcd_C : ContDiff ℂ 1 (fun w : ℂ ↦ Complex.exp (-z * w)) :=
      Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hcd_exp : ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) :=
      (hcd_C.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
    have hAC_g : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) 0 R := by
      obtain ⟨_, hK⟩ :=
        hcd_exp.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
          (isCompact_uIcc (a := (0 : ℝ)) (b := R))
      exact hK.absolutelyContinuousOnInterval
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (Complex.isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval
        (hwR.absolutelyContinuousOnInterval hf'R hcontR haeR hR.le))
      hAC_g
      ((hwR.ae_hasDerivAt (hcontR.mono Set.Ioo_subset_Icc_self) haeR hR.le).mono
        fun _ ht hmem ↦ (ht hmem).ofReal_comp)
      (Eventually.of_forall fun t _ ↦ by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (-z)).cexp)
    have hint_lhs : ∫ t in (0 : ℝ)..R, (Complex.ofReal ∘ fRep) t *
          -(z * Complex.exp (-(z * (t : ℂ)))) =
        -z * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (fRep t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [Function.comp_apply, neg_mul]; ring
    have hint_rhs : ∫ t in (0 : ℝ)..R, (f' t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (f' t : ℂ) :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hint_lhs, hint_rhs] at hibp
    simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hibp
    linear_combination -hibp
  have hlim_bd : Tendsto (fun R : ℝ ↦ Complex.exp (-z * (R : ℂ)) * (fRep R : ℂ)) atTop (𝓝 0) := by
    have hzρ : 0 < z.re + ρ := by linarith
    have h0 :
        Tendsto (fun R : ℝ ↦ expSupNorm ρ fRep * Real.exp (-((z.re + ρ) * R))) atTop (𝓝 0) := by
      have h0_aux := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hzρ))).const_mul (expSupNorm ρ fRep)
      rw [mul_zero] at h0_aux
      exact h0_aux.congr fun R ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [show -(z.re + ρ) * R = -((z.re + ρ) * R) by ring]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
    calc Real.exp (-(z.re * R)) * |fRep R|
        ≤ Real.exp (-(z.re * R)) * (expSupNorm ρ fRep * Real.exp (-(ρ * R))) :=
          mul_le_mul_of_nonneg_left (norm_le_expSupNorm_mul_exp_neg hfRep_bd hR) (Real.exp_pos _).le
      _ = expSupNorm ρ fRep * Real.exp (-((z.re + ρ) * R)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  exact tendsto_nhds_unique
    (by simpa only [id_eq] using
      (((intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_id).const_mul z).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono hIBP)))
    (by simpa only [sub_zero, id_eq] using ((tendsto_const_nhds.sub hlim_bd).add
      (intervalIntegral_tendsto_integral_Ioi 0 hint_f' tendsto_id)))

/-- Explicit `1 / ‖z‖` Laplace decay bound from a continuous representative `fRep` on `[0, ∞)` and
a supplied exponential `L^\infty` bound `M ≥ 0` on the weak derivative `f'`. -/
theorem norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_bound {ρ M : ℝ} {f fRep f' : ℝ → ℝ}
    (hM : 0 ≤ M) (hfRep_cont : ContinuousOn fRep (Set.Ici 0))
    (hfRep_ae : f =ᵐ[volume.restrict (Set.Ioi 0)] fRep) (hfRep_bd : ExpBoundedOnIci ρ fRep)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ f f' 1)
    (hf'_mem : MemLp (fun t ↦ Real.exp (ρ * t) * f' t) ⊤ (volume.restrict (Set.Ioi 0)))
    (hf'_bd : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), Real.exp (ρ * t) * |f' t| ≤ M)
    {z : ℂ} (hz : -ρ < z.re) (hz0 : z ≠ 0) :
    ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤
      ‖z‖⁻¹ * (|fRep 0| + M / (z.re + ρ)) := by
  have hibp := mul_integral_cexp_neg_mul_eq_add_of_memExpW1InftyPos hfRep_cont hfRep_ae hfRep_bd
    hweak hf'_mem hz
  have hL : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ) =
      z⁻¹ * ((fRep 0 : ℂ) + ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) := by
    rw [← hibp, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
  rw [hL, norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg z))
  calc ‖(fRep 0 : ℂ) + ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)‖
      ≤ ‖(fRep 0 : ℂ)‖ + ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ |fRep 0| + M / (z.re + ρ) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add le_rfl (norm_integral_cexp_neg_mul_le_of_ae_bound hM hf'_bd hz)

/-- Integration-by-parts `1 / ‖z‖` Laplace decay bound for `MemExpW1InftyPos ρ f` given a
continuous representative `fRep` on `[0, ∞)`. -/
theorem exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_rep {ρ : ℝ} {f fRep : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hfRep_cont : ContinuousOn fRep (Set.Ici 0))
    (hfRep_ae : f =ᵐ[volume.restrict (Set.Ioi 0)] fRep) :
    ∃ C₁ ≥ 0, ∀ z : ℂ, -ρ < z.re → z ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤
        ‖z‖⁻¹ * (|fRep 0| + C₁ / (z.re + ρ)) := by
  have hfRep_bd := (hf.congr_ae hfRep_ae).expBoundedOnIci_of_continuousOn hfRep_cont
  obtain ⟨f', hweak, hf'_mem⟩ := hf.exists_hasWeakLineDerivOn
  obtain ⟨M, hM, hM_ae⟩ := ae_bound_of_memLp_top_exp_mul hf'_mem
  exact ⟨M, hM, fun _ hz hz0 ↦ norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_bound hM
    hfRep_cont hfRep_ae hfRep_bd hweak hf'_mem hM_ae hz hz0⟩

/-- Integration-by-parts `1 / ‖z‖` Laplace decay bound for `MemExpW1InftyPos ρ f`. -/
theorem exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) :
    ∃ fRep : ℝ → ℝ, ContinuousOn fRep (Set.Ici 0) ∧ f =ᵐ[volume.restrict (Set.Ioi 0)] fRep ∧
      ∃ C₁ ≥ 0, ∀ z : ℂ, -ρ < z.re → z ≠ 0 →
        ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤
          ‖z‖⁻¹ * (|fRep 0| + C₁ / (z.re + ρ)) := by
  obtain ⟨fRep, hfRep_cont, hfRep_ae, _⟩ := hf.exists_continuousOn_rep
  obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_rep
    hf hfRep_cont hfRep_ae
  exact ⟨fRep, hfRep_cont, hfRep_ae, C₁, hC₁, hbd⟩

/-- Specialization of the `1 / ‖z‖` Laplace decay bound when `f` is continuous on `[0, ∞)`. -/
theorem exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_continuousOn {ρ : ℝ}
    {f : ℝ → ℝ} (hf : MemExpW1InftyPos ρ f) (hcont : ContinuousOn f (Set.Ici 0)) :
    ∃ C₁ ≥ 0, ∀ z : ℂ, -ρ < z.re → z ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)‖ ≤
        ‖z‖⁻¹ * (|f 0| + C₁ / (z.re + ρ)) :=
  exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_rep hf hcont .rfl

/-- Derivative decay bound (`\eqref{nse deriv}`) for the Laplace transform of `MemExpW1InftyPos ρ f`
at any strictly smaller rate `ρ' < ρ`: there exists `C₂ ≥ 0` such that for `-ρ' < z.re`, `z ≠ 0`,
`‖deriv (fun w ↦ ∫ t in Ioi 0, exp (-w * t) * f t) z‖ ≤ ‖z‖⁻¹ * (C₂ / (z.re + ρ'))`. -/
theorem exists_norm_deriv_integral_cexp_neg_mul_le_of_memExpW1InftyPos {ρ ρ' : ℝ} {f : ℝ → ℝ}
    (hf : MemExpW1InftyPos ρ f) (hρ' : ρ' < ρ) :
    ∃ C₂ ≥ 0, ∀ z : ℂ, -ρ' < z.re → z ≠ 0 →
      ‖deriv (fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ)) z‖ ≤
        ‖z‖⁻¹ * (C₂ / (z.re + ρ')) := by
  obtain ⟨fRep, hfRep_cont, hfRep_ae, _⟩ := hf.exists_continuousOn_rep
  obtain ⟨C₂, hC₂, hbd⟩ := exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_rep
    (hf.mul_id_of_lt hρ')
    (continuousOn_id.mul hfRep_cont : ContinuousOn (fun t ↦ t * fRep t) (Set.Ici 0))
    (hfRep_ae.mono fun t ht ↦ by simp [Pi.mul_apply, ht])
  refine ⟨C₂, hC₂, fun z hz hz0 ↦ ?_⟩
  rw [(hasDerivAt_integral_cexp_neg_mul_of_memExpW1InftyPos hf (by linarith : -ρ < z.re)).deriv,
    norm_neg]
  simpa using hbd z hz hz0

end MeasureTheory
