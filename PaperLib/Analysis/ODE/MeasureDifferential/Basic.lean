/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MeasureDifferential.MeasureSpace
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Linear Measure Differential Equations on `[a, b]`

Linear theory of `d y• + y dμ(t) = h(t) dt` on `[a, b]` for `μ : RadonSignedMeasure (Icc a b)`
and `h ∈ L¹([a, b])`.

## Main declarations

- `ODE.lebesgueIcc`, `ODE.IsMeasureDiffEqSol`, `ODE.boundedVariationOn_dy_of_isMeasureDiffEqSol`,
  `ODE.exists_w1p_top_of_isMeasureDiffEqSol`, `ODE.hasDerivWithinAt_right_of_isMeasureDiffEqSol`,
  `ODE.hasDerivWithinAt_left_of_isMeasureDiffEqSol`, `ODE.isMeasureDiffEqSol_of_classical`,
  `ODE.mdeGreenKernel`, `ODE.isMeasureDiffEqSol_iff_volterra`,
  `ODE.existsUnique_isMeasureDiffEqSol`, `ODE.mdeSol`, `ODE.mdeSolDeriv`,
  `ODE.eqOn_zero_of_isMeasureDiffEqSol_zero_at`,
  `ODE.tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc`, `ODE.mdeSol_dirac_half_witness`,
  `ODE.mdeSol_lebesgue_sine_witness`.

## References

* Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang, *Characterization of Maximizers for Sums of
  the First Two Eigenvalues of Sturm-Liouville Operators*, arXiv:2603.06019 (2026) (source
  licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ODE

section Helpers

private lemma mde_bound {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _,
    fun t ht ↦ (Real.norm_eq_abs (f t) ▸ hM t ht).trans (le_max_left _ _)⟩
private lemma ii_mono {a b c d : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [uIcc_of_le (hac.trans (hcd.trans hdb)), uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb)
private lemma integrableOn_mul_continuousOn {a b : ℝ} {q y : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b)) (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ q s * y s) (Icc a b) := by
  obtain ⟨M, _, hM⟩ := mde_bound hy
  exact (hq.integrable.bdd_mul (hy.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      simpa [Real.norm_eq_abs] using hM s hs)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
private lemma mdeIntegral_sub_mul {a b : ℝ} (ν : RadonSignedMeasure (Icc a b))
    {k₁ k₂ f₁ f₂ : ℝ → ℝ} (hk₁ : ContinuousOn k₁ (Icc a b)) (hk₂ : ContinuousOn k₂ (Icc a b))
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b)) (m : ℝ → ℝ)
    (h : ∀ s ∈ Icc a b, k₁ s * f₁ s - k₂ s * f₂ s = m s) :
    mdeIntegral ν (fun s ↦ k₁ s * f₁ s) (Icc a b) -
      mdeIntegral ν (fun s ↦ k₂ s * f₂ s) (Icc a b) = mdeIntegral ν m (Icc a b) := by
  have h1 : ContinuousOn (fun s ↦ k₁ s * f₁ s) (Icc a b) := hk₁.mul hf₁
  have h2 : ContinuousOn (fun s ↦ k₂ s * f₂ s) (Icc a b) := hk₂.mul hf₂
  rw [← mdeIntegral_sub_fun ν h1 h2 (Icc a b)]; exact mdeIntegral_congr_Icc ν h _
private lemma bv_add {f g : ℝ → ℝ} {s : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (fun t ↦ f t + g t) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := Finset.sum_le_sum fun i _ ↦ by
        simp only [eDist_eq_eNorm_sub, add_sub_add_comm]; exact eNorm_add_le _ _
    _ ≤ eVariationOn f s + eVariationOn g s := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)
private lemma bv_sub {f g : ℝ → ℝ} {s : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (fun t ↦ f t - g t) s := by
  have hgn : BoundedVariationOn (fun t ↦ -g t) s := by
    simpa [BoundedVariationOn, eVariationOn, edist_neg_neg] using hg
  simpa only [sub_eq_add_neg] using bv_add hf hgn
private lemma bv_setIntegral_nonneg {a b : ℝ} (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ]
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hgnn : ∀ t ∈ Icc a b, 0 ≤ g t) :
    BoundedVariationOn
      (fun t ↦ if t ≤ a then (0 : ℝ) else ∫ x in {x : Icc a b | x.val ∈ Icc a t}, g x.val ∂ρ)
      (Icc a b) := by
  obtain ⟨M, hM0, hM⟩ := mde_bound hg
  have hgi : Integrable (fun x : Icc a b ↦ g x.val) ρ := Continuous.integrable_of_hasCompactSupport
    (hg.comp_continuous continuous_subtypeVal fun x ↦ x.property)
    (HasCompactSupport.of_compactSpace _)
  have hm : MonotoneOn (fun t ↦ if t ≤ a then (0 : ℝ) else
      ∫ x in {x : Icc a b | x.val ∈ Icc a t}, g x.val ∂ρ) (Icc a b) := fun s _ t _ hst ↦ by
    by_cases hsa : s ≤ a
    · by_cases hta : t ≤ a <;> simp only [hsa, hta, ↓reduceIte, le_rfl]
      exact setIntegral_nonneg (measurable_subtypeVal measurableSet_Icc)
        fun x _ ↦ hgnn x.val x.property
    · have hta : ¬t ≤ a := fun hlt ↦ hsa (hst.trans hlt); simp only [hsa, hta, ↓reduceIte]
      exact setIntegral_mono_set hgi.integrableOn (ae_of_all _ fun x ↦ hgnn x.val x.property)
        (Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans hst⟩)
  refine hm.boundedVariationOn (C := M * ρ.real univ) fun t _ ↦ ?_
  by_cases hta : t ≤ a
  · simp only [hta, ↓reduceIte, abs_zero]; exact mul_nonneg hM0 measureReal_nonneg
  · simp only [hta, ↓reduceIte]
    have hnn : 0 ≤ ∫ x in {x : Icc a b | x.val ∈ Icc a t}, g x.val ∂ρ :=
      setIntegral_nonneg (measurable_subtypeVal measurableSet_Icc) fun x _ ↦ hgnn x.val x.property
    have hle := norm_integral_le_of_norm_le_const (μ := ρ.restrict {x : Icc a b | x.val ∈ Icc a t})
      (f := fun x : Icc a b ↦ g x.val) (C := M)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x.val x.property)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, measureReal_restrict_apply_univ] at hle
    rw [abs_of_nonneg hnn]
    exact hle.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hM0)
private lemma tendsto_mde_shrink {a b : ℝ} (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {l : Filter ℝ} {S : ℝ → Set ℝ}
    (hSm : ∀ t, MeasurableSet (S t)) (A : ℕ → Set (Icc a b)) (hAm : ∀ n, MeasurableSet (A n))
    (hanti : Antitone A) (hempty : ⋂ n, A n = ∅)
    (hevent : ∀ N, ∀ᶠ t in l, {x : Icc a b | x.val ∈ S t} ⊆ A N) :
    Tendsto (fun t ↦ mdeIntegral μ f (S t)) l (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := mde_bound hf; let ρ := μ.toSignedMeasure.totalVariation
  have hseq := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n ↦ (hAm n).nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
  rw [hempty, measure_empty] at hseq
  have hlim : Tendsto (fun n ↦ ρ.real (A n)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / (M + 1)) (div_pos hε (by positivity))
  have hN0 : ρ.real (A N) < ε / (M + 1) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hN N le_rfl
  filter_upwards [hevent N] with t ht; rw [Real.dist_eq, sub_zero]
  calc |mdeIntegral μ f (S t)| ≤ M * ρ.real {x : Icc a b | x.val ∈ S t} :=
        abs_mdeIntegral_le_totalVariation μ (hSm t) fun r hr ↦ hM r hr.1
    _ ≤ M * ρ.real (A N) := mul_le_mul_of_nonneg_left (measureReal_mono ht) hM0
    _ < (M + 1) * (ε / (M + 1)) := by
        rcases hM0.eq_or_lt with rfl | _; · simp [hε]
        · exact mul_lt_mul' (by linarith) hN0 measureReal_nonneg (by positivity)
    _ = ε := by field_simp
private lemma bielecki_exp_bound {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    x * Real.exp (-β * x) ≤ 1 / (2 * β) := by
  have hsq : (β * x / 2 + 1) ^ 2 ≤ (Real.exp (β * x / 2)) ^ 2 := by
    gcongr; exact Real.add_one_le_exp _
  rw [← Real.exp_natCast_mul] at hsq
  have heq : Real.exp ((2 : ℕ) * (β * x / 2)) = Real.exp (β * x) := by
    simp only [Nat.cast_ofNat]; ring_nf
  have h2 :=
    (by nlinarith [sq_nonneg (β * x / 2 - 1)] : 2 * β * x ≤ (β * x / 2 + 1) ^ 2).trans (heq ▸ hsq)
  rw [show -β * x = -(β * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
private lemma tendsto_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hf0 : ∀ n, 0 ≤ f n) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, f n < η := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf η hη
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (hf0 n)] using hN n hn⟩
private lemma exp_mul_cancel (c x : ℝ) : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
  rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]

end Helpers

/-! ### 1. Lebesgue measure on `[a, b]` -/

section LebesgueIcc

/-- Signed Radon measure on `Icc a b` given by Lebesgue measure (constant density `1`). -/
def lebesgueIcc (a b : ℝ) : RadonSignedMeasure (Icc a b) :=
  radonSignedMeasureOfIntegrable (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) volume)
theorem lebesgueIcc_def (a b : ℝ) : lebesgueIcc a b = radonSignedMeasureOfIntegrable
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) volume) := rfl
@[simp, grind =] theorem mdeIntegral_lebesgueIcc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    mdeIntegral (lebesgueIcc a b) f S = ∫ t in Icc a b ∩ S, f t := by
  rw [lebesgueIcc_def, mdeIntegral_radonSignedMeasureOfIntegrable _ hf hS]; simp only [one_mul]
theorem mdeIntegral_add_smul_lebesgueIcc {a b : ℝ} (μ : RadonSignedMeasure (Icc a b)) (c : ℝ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    mdeIntegral (μ + c • lebesgueIcc a b) f S =
      mdeIntegral μ f S + c * ∫ t in Icc a b ∩ S, f t := by
  rw [mdeIntegral_add μ (c • lebesgueIcc a b) hf hS, mdeIntegral_smul,
    mdeIntegral_lebesgueIcc hf hS]
theorem lebesgueIcc_nonneg (a b : ℝ) : 0 ≤ lebesgueIcc a b := by
  rw [← neg_nonpos, lebesgueIcc_def, ← radonSignedMeasureOfIntegrable_neg]
  exact radonSignedMeasureOfIntegrable_nonpos_of_ae _ (ae_of_all _ fun _ ↦ by norm_num)
theorem norm_lebesgueIcc {a b : ℝ} (hab : a ≤ b) : ‖lebesgueIcc a b‖ = b - a := by
  rw [lebesgueIcc_def, norm_radonSignedMeasureOfIntegrable, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc, abs_one, mul_one, max_eq_left (sub_nonneg.mpr hab)]
end LebesgueIcc

/-! ### 2. Nonhomogeneous second-order linear MDE predicate -/

section MeasureDiffEqPredicate

/-- Solution predicate for `d y• + y dμ(t) = h(t) dt` on `[a, b]` with `(y(a), y•(a)) = (y₀, z₀)`.
-/
def IsMeasureDiffEqSol (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (h y dy : ℝ → ℝ)
    (y₀ z₀ : ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ IntervalIntegrable h volume a b ∧
    (∀ t ∈ Icc a b, y t = y₀ + ∫ s in a..t, dy s) ∧
    dy a = z₀ ∧ ∀ t ∈ Ioc a b, dy t = z₀ - mdeIntegral μ y (Icc a t) + ∫ s in a..t, h s
theorem isMeasureDiffEqSol_def (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (h y dy : ℝ → ℝ)
    (y₀ z₀ : ℝ) : IsMeasureDiffEqSol a b μ h y dy y₀ z₀ ↔ ContinuousOn y (Icc a b) ∧
      IntervalIntegrable h volume a b ∧ (∀ t ∈ Icc a b, y t = y₀ + ∫ s in a..t, dy s) ∧
      dy a = z₀ ∧ ∀ t ∈ Ioc a b, dy t = z₀ - mdeIntegral μ y (Icc a t) + ∫ s in a..t, h s :=
  Iff.rfl
@[simp, grind =] theorem isMeasureDiffEqSol_iff (a b : ℝ) (μ : RadonSignedMeasure (Icc a b))
    (h y dy : ℝ → ℝ) (y₀ z₀ : ℝ) : IsMeasureDiffEqSol a b μ h y dy y₀ z₀ ↔
      ContinuousOn y (Icc a b) ∧ IntervalIntegrable h volume a b ∧
      (∀ t ∈ Icc a b, y t = y₀ + ∫ s in a..t, dy s) ∧
      dy a = z₀ ∧ ∀ t ∈ Ioc a b, dy t = z₀ - mdeIntegral μ y (Icc a t) + ∫ s in a..t, h s :=
  Iff.rfl

namespace IsMeasureDiffEqSol
variable {a b : ℝ} {μ : RadonSignedMeasure (Icc a b)} {h y dy : ℝ → ℝ} {y₀ z₀ : ℝ}
theorem continuousOn_y (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    ContinuousOn y (Icc a b) := hs.1
theorem intervalIntegrable_h (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    IntervalIntegrable h volume a b := hs.2.1
theorem y_eq (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y₀ + ∫ s in a..t, dy s := hs.2.2.1 t ht
theorem dy_left (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) : dy a = z₀ := hs.2.2.2.1
theorem dy_eq (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {t : ℝ} (ht : t ∈ Ioc a b) :
    dy t = z₀ - mdeIntegral μ y (Icc a t) + ∫ s in a..t, h s := hs.2.2.2.2 t ht
theorem neg (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    IsMeasureDiffEqSol a b μ (-h) (-y) (-dy) (-y₀) (-z₀) :=
  ⟨hs.continuousOn_y.neg, hs.intervalIntegrable_h.neg,
    fun t ht ↦ by simp [hs.y_eq ht, intervalIntegral.integral_neg]; ring, by simp [hs.dy_left],
    fun t ht ↦ by simp [hs.dy_eq ht, mdeIntegral_neg_fun, intervalIntegral.integral_neg]; ring⟩
theorem smul (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) (c : ℝ) :
    IsMeasureDiffEqSol a b μ (c • h) (c • y) (c • dy) (c * y₀) (c * z₀) :=
  ⟨continuousOn_const.smul hs.continuousOn_y, hs.intervalIntegrable_h.smul c, fun t ht ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, hs.y_eq ht]; ring,
    by simp [hs.dy_left], fun t ht ↦ by
      have hm := mdeIntegral_smul_fun μ c y (Icc a t)
      simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul] at hm ⊢
      rw [hm, hs.dy_eq ht]; ring⟩
theorem congr (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {h' y' dy' : ℝ → ℝ}
    (hh : EqOn h h' (Icc a b)) (hy : EqOn y y' (Icc a b)) (hdy : EqOn dy dy' (Icc a b))
    (hab : a ≤ b) : IsMeasureDiffEqSol a b μ h' y' dy' y₀ z₀ := by
  refine ⟨hs.continuousOn_y.congr hy.symm,
    (intervalIntegrable_congr (hh.mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).subset))).mp
      hs.intervalIntegrable_h, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [← hy ht, hs.y_eq ht]; congr 1
    exact intervalIntegral.integral_congr
      (hdy.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
  · rw [← hdy (left_mem_Icc.mpr hab), hs.dy_left]
  · rw [← hdy (Ioc_subset_Icc_self ht), hs.dy_eq ht, mdeIntegral_congr_Icc μ hy,
      intervalIntegral.integral_congr
        (hh.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2))]
end IsMeasureDiffEqSol

theorem isMeasureDiffEqSol_zero (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) :
    IsMeasureDiffEqSol a b μ 0 0 0 0 0 :=
  ⟨continuous_zero.continuousOn, IntervalIntegrable.zero, fun _ _ ↦ by simp, rfl, fun _ _ ↦ by simp⟩

end MeasureDiffEqPredicate

/-! ### 3. Regularity, one-sided derivatives, jump laws, and classical ODE bridges -/

section RegularityAndBridges
variable {a b : ℝ} {μ : RadonSignedMeasure (Icc a b)} {h y dy : ℝ → ℝ} {y₀ z₀ : ℝ}
theorem abs_dy_le_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {M : ℝ} (hM : ∀ t ∈ Icc a b, |y t| ≤ M) :
    ∀ t ∈ Icc a b, |dy t| ≤ |z₀| + M * ‖μ‖ + ∫ s in a..b, |h s| := by
  have hM0 : 0 ≤ M := (abs_nonneg (y a)).trans (hM a (left_mem_Icc.mpr hab))
  have hh_nn : 0 ≤ ∫ s in a..b, |h s| := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  intro t ht; rcases ht.1.eq_or_lt with rfl | hat
  · rw [hsol.dy_left]; linarith [mul_nonneg hM0 (norm_nonneg μ)]
  · rw [hsol.dy_eq ⟨hat, ht.2⟩]
    have h1 := abs_mdeIntegral_le_of_bound μ (S := Icc a t) measurableSet_Icc hM0
      fun s hs ↦ hM s hs.1
    have h2 : |∫ s in a..t, h s| ≤ ∫ s in a..b, |h s| :=
      (intervalIntegral.abs_integral_le_integral_abs hat.le).trans
        (intervalIntegral.integral_mono_interval le_rfl hat.le ht.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hsol.intervalIntegrable_h.abs)
    linarith [abs_add_le (z₀ - mdeIntegral μ y (Icc a t)) (∫ s in a..t, h s),
      abs_sub z₀ (mdeIntegral μ y (Icc a t))]
theorem exists_bound_dy_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, |dy t| ≤ K := by
  obtain ⟨M, _, hM⟩ := mde_bound hsol.continuousOn_y
  have : 0 ≤ ∫ s in a..b, |h s| := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  exact ⟨|z₀| + M * ‖μ‖ + ∫ s in a..b, |h s|, by positivity,
    abs_dy_le_of_isMeasureDiffEqSol hab hsol hM⟩
private lemma bv_mdeIntegral_Icc (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : BoundedVariationOn
      (fun t ↦ if t ≤ a then (0 : ℝ) else mdeIntegral μ f (Icc a t)) (Icc a b) := by
  let p := μ.toSignedMeasure.toJordanDecomposition.posPart
  let q := μ.toSignedMeasure.toJordanDecomposition.negPart
  let fp := fun t ↦ max (f t) 0; let fm := fun t ↦ max (-f t) 0
  have hfp : ContinuousOn fp (Icc a b) := hf.sup continuousOn_const
  have hfm : ContinuousOn fm (Icc a b) := hf.neg.sup continuousOn_const
  have hbv := bv_sub (bv_sub (bv_setIntegral_nonneg p hfp fun _ _ ↦ le_max_right _ _)
      (bv_setIntegral_nonneg p hfm fun _ _ ↦ le_max_right _ _))
    (bv_sub (bv_setIntegral_nonneg q hfp fun _ _ ↦ le_max_right _ _)
      (bv_setIntegral_nonneg q hfm fun _ _ ↦ le_max_right _ _))
  refine ne_top_of_le_ne_top hbv (eVariationOn.congr fun t _ ↦ ?_).le
  split_ifs with hta
  · simp
  · have hpi (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
        Integrable (fun x : Icc a b ↦ fp x.val) ρ := Continuous.integrable_of_hasCompactSupport
      (hfp.comp_continuous continuous_subtypeVal fun x ↦ x.property)
      (HasCompactSupport.of_compactSpace _)
    have hmi (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
        Integrable (fun x : Icc a b ↦ fm x.val) ρ := Continuous.integrable_of_hasCompactSupport
      (hfm.comp_continuous continuous_subtypeVal fun x ↦ x.property)
      (HasCompactSupport.of_compactSpace _)
    have heq : (fun x : Icc a b ↦ f x.val) = fun x : Icc a b ↦ fp x.val - fm x.val := by
      ext x; simp only [fp, fm]; rcases le_total (f x.val) 0 with hle | hge
      · simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
      · simp [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]
    rw [mdeIntegral_def, heq, integral_sub (hpi p).integrableOn (hmi p).integrableOn,
      integral_sub (hpi q).integrableOn (hmi q).integrableOn]
/-- Generalized derivative `dy` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_dy_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) : BoundedVariationOn dy (Icc a b) := by
  have hprim : BoundedVariationOn (fun t ↦ ∫ s in a..t, h s) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact (hsol.intervalIntegrable_h.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).boundedVariationOn
  have hconst : BoundedVariationOn (fun _ : ℝ ↦ z₀) (Icc a b) :=
    monotoneOn_const.boundedVariationOn (C := |z₀|) fun _ _ ↦ le_rfl
  refine ne_top_of_le_ne_top
    (bv_add (bv_sub hconst (bv_mdeIntegral_Icc μ hsol.continuousOn_y)) hprim)
    (eVariationOn.congr fun t ht ↦ ?_).le
  rcases ht.1.eq_or_lt with rfl | hat
  · simp [hsol.dy_left]
  · simp [not_le.mpr hat, hsol.dy_eq ⟨hat, ht.2⟩]
theorem intervalIntegrable_dy_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) : IntervalIntegrable dy volume a b :=
  (boundedVariationOn_dy_of_isMeasureDiffEqSol hab hsol).intervalIntegrable (uIcc_of_le hab).subset
private lemma bv_projIcc_dy (hab : a ≤ b) (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    BoundedVariationOn (fun t ↦ dy (Set.projIcc a b hab t).val) univ :=
  ((eVariationOn.comp_le_of_monotoneOn dy (fun t ↦ (Set.projIcc a b hab t).val)
    (fun _ _ _ _ h ↦ Set.monotone_projIcc hab h)
    fun t _ ↦ (Set.projIcc a b hab t).property).trans_lt
    (lt_top_iff_ne_top.mpr (boundedVariationOn_dy_of_isMeasureDiffEqSol hab hsol))).ne
theorem IsMeasureDiffEqSol.add {h₁ h₂ y₁ y₂ dy₁ dy₂ : ℝ → ℝ} {y₁₀ y₂₀ z₁₀ z₂₀ : ℝ}
    (hs₁ : IsMeasureDiffEqSol a b μ h₁ y₁ dy₁ y₁₀ z₁₀)
    (hs₂ : IsMeasureDiffEqSol a b μ h₂ y₂ dy₂ y₂₀ z₂₀) :
    IsMeasureDiffEqSol a b μ (h₁ + h₂) (y₁ + y₂) (dy₁ + dy₂) (y₁₀ + y₂₀) (z₁₀ + z₂₀) := by
  refine ⟨hs₁.continuousOn_y.add hs₂.continuousOn_y,
    hs₁.intervalIntegrable_h.add hs₂.intervalIntegrable_h, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hab : a ≤ b := ht.1.trans ht.2; simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add
      (ii_mono (intervalIntegrable_dy_of_isMeasureDiffEqSol hab hs₁) le_rfl ht.1 ht.2)
      (ii_mono (intervalIntegrable_dy_of_isMeasureDiffEqSol hab hs₂) le_rfl ht.1 ht.2),
      hs₁.y_eq ht, hs₂.y_eq ht]; ring
  · simp [hs₁.dy_left, hs₂.dy_left]
  · simp only [Pi.add_apply]
    rw [mdeIntegral_add_fun μ hs₁.continuousOn_y hs₂.continuousOn_y, intervalIntegral.integral_add
      (ii_mono hs₁.intervalIntegrable_h le_rfl ht.1.le ht.2)
      (ii_mono hs₂.intervalIntegrable_h le_rfl ht.1.le ht.2), hs₁.dy_eq ht, hs₂.dy_eq ht]; ring
theorem IsMeasureDiffEqSol.sub {h₁ h₂ y₁ y₂ dy₁ dy₂ : ℝ → ℝ} {y₁₀ y₂₀ z₁₀ z₂₀ : ℝ}
    (hs₁ : IsMeasureDiffEqSol a b μ h₁ y₁ dy₁ y₁₀ z₁₀)
    (hs₂ : IsMeasureDiffEqSol a b μ h₂ y₂ dy₂ y₂₀ z₂₀) :
    IsMeasureDiffEqSol a b μ (h₁ - h₂) (y₁ - y₂) (dy₁ - dy₂) (y₁₀ - y₂₀) (z₁₀ - z₂₀) := by
  simpa only [sub_eq_add_neg] using hs₁.add hs₂.neg
theorem IsMeasureDiffEqSol.y_sub_eq (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) : y t = y t₀ + ∫ s in t₀..t, dy s := by
  have hidy := intervalIntegrable_dy_of_isMeasureDiffEqSol (ht.1.trans ht.2) hs
  rw [hs.y_eq ht, hs.y_eq ht₀, ← intervalIntegral.integral_interval_sub_left
    (ii_mono hidy le_rfl ht.1 ht.2) (ii_mono hidy le_rfl ht₀.1 ht₀.2)]; ring
theorem IsMeasureDiffEqSol.dy_sub_eq (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀)
    {t₀ t : ℝ} (ht₀ : a < t₀) (hleb : t ≤ b) (hle : t₀ ≤ t) :
    dy t = dy t₀ - mdeIntegral μ y (Ioc t₀ t) + ∫ s in t₀..t, h s := by
  have hm := mdeIntegral_Icc_eq_mdeIntegral_Icc_add_Ioc μ hs.continuousOn_y ht₀.le hle
  rw [hs.dy_eq ⟨ht₀.trans_le hle, hleb⟩, hs.dy_eq ⟨ht₀, hle.trans hleb⟩, hm,
    ← intervalIntegral.integral_interval_sub_left
      (ii_mono hs.intervalIntegrable_h le_rfl (ht₀.le.trans hle) hleb)
      (ii_mono hs.intervalIntegrable_h le_rfl ht₀.le (hle.trans hleb))]; ring
theorem IsMeasureDiffEqSol.dy_eq_sub_singleton (hs : IsMeasureDiffEqSol a b μ h y dy y₀ z₀)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    dy t = dy a - mdeIntegral μ y {a} - mdeIntegral μ y (Ioc a t) + ∫ s in a..t, h s := by
  rw [hs.dy_eq ht, hs.dy_left, mdeIntegral_Icc_eq_add_Ioc μ hs.continuousOn_y ht.1.le]; ring
theorem lipschitzOnWith_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) : ∃ K : ℝ≥0, LipschitzOnWith K y (Icc a b) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_dy_of_isMeasureDiffEqSol hab hsol
  refine ⟨⟨K, hK0⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
  have hsub : y t - y s = ∫ r in s..t, dy r := by linarith [hsol.y_sub_eq hs ht]
  have hidy := ii_mono (intervalIntegrable_dy_of_isMeasureDiffEqSol hab hsol) hs.1 hst ht.2
  rw [Real.dist_eq, abs_sub_comm, hsub, Real.dist_eq, abs_sub_comm s t,
    abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
    ((intervalIntegral.integral_mono_on hst hidy.abs intervalIntegrable_const
      fun r hr ↦ hK r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]; rfl))
theorem absolutelyContinuousOnInterval_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) : AbsolutelyContinuousOnInterval y a b := by
  obtain ⟨_, hK⟩ := lipschitzOnWith_of_isMeasureDiffEqSol hab hsol
  exact (uIcc_of_le hab ▸ hK).absolutelyContinuousOnInterval
private lemma smaf_projIcc_dy (hab : a ≤ b) (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀)
    {s : Set ℝ} (hs_m : MeasurableSet s) (hs_sub : s ⊆ Icc a b) {l : Filter ℝ} (hs_l : s ∈ l) :
    StronglyMeasurableAtFilter dy l volume :=
  AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    ((bv_projIcc_dy hab hsol).stronglyMeasurable.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self |>.congr (by
        filter_upwards [ae_restrict_mem hs_m] with t ht
        exact congrArg (fun x : Icc a b ↦ dy x.val) (Set.projIcc_of_mem hab (hs_sub ht)))) hs_l
theorem ae_hasDerivAt_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt y (dy t) t := by
  have hca : ∀ᵐ t ∂volume, ContinuousAt (fun s ↦ dy (Set.projIcc a b hab s).val) t :=
    ae_iff.mpr ((bv_projIcc_dy hab hsol).countable_not_continuousAt.measure_zero _)
  filter_upwards [ae_restrict_of_ae hca, ae_restrict_mem measurableSet_Ioo] with t ht_c ht_mem
  have heq_dy : (fun s ↦ dy (Set.projIcc a b hab s).val) =ᶠ[𝓝 t] dy := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
    exact congrArg (fun x : Icc a b ↦ dy x.val) (Set.projIcc_of_mem hab (Ioo_subset_Icc_self hs))
  have hsm := smaf_projIcc_dy hab hsol measurableSet_Ioo Ioo_subset_Icc_self
    (isOpen_Ioo.mem_nhds ht_mem)
  have hidy := ii_mono (intervalIntegrable_dy_of_isMeasureDiffEqSol hab hsol)
    le_rfl ht_mem.1.le ht_mem.2.le
  refine ((intervalIntegral.integral_hasDerivAt_right hidy hsm
    ((continuousAt_congr heq_dy).mp ht_c)).const_add y₀).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs using hsol.y_eq (Ioo_subset_Icc_self hs)
theorem ae_deriv_eq_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), deriv y t = dy t :=
  (ae_hasDerivAt_of_isMeasureDiffEqSol hab hsol).mono fun _ hd ↦ hd.deriv
/-- Sobolev `W^{1,∞}(a, b)` embedding. -/
theorem exists_w1p_top_of_isMeasureDiffEqSol (hab : a ≤ b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)] y ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo a b)] dy := by
  obtain ⟨K, _, hK⟩ := exists_bound_dy_of_isMeasureDiffEqSol hab hsol
  have hsm : AEStronglyMeasurable dy (volume.restrict (Ioo a b)) :=
    (bv_projIcc_dy hab hsol).stronglyMeasurable.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self |>.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact congrArg (fun x : Icc a b ↦ dy x.val)
          (Set.projIcc_of_mem hab (Ioo_subset_Icc_self ht)))
  have hmem_dy : MemLp dy ⊤ (volume.restrict (Ioo a b)) := memLp_top_of_bound hsm K (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [Real.norm_eq_abs] using hK t (Ioo_subset_Icc_self ht))
  have h_ae := ae_deriv_eq_of_isMeasureDiffEqSol hab hsol
  obtain ⟨u, hv, hg⟩ :=
    (absolutelyContinuousOnInterval_of_isMeasureDiffEqSol hab hsol).exists_w1p_value_gradient_ae_eq
      (hmem_dy.ae_eq (h_ae.mono fun _ hh ↦ hh.symm))
  exact ⟨u, hv, hg.trans h_ae⟩
private lemma tendsto_intervalIntegral_zero_right (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) {t : ℝ} (ht : t ∈ Ico a b) :
    Tendsto (fun s ↦ ∫ r in t..s, h r) (𝓝[>] t) (𝓝 0) := by
  have hp := intervalIntegral.continuousOn_primitive_interval' (a := t) hh
    (by rw [uIcc_of_le hab]; exact Ico_subset_Icc_self ht)
  rw [uIcc_of_le hab] at hp
  have hc := (hp t (Ico_subset_Icc_self ht)).tendsto; rw [intervalIntegral.integral_same] at hc
  exact hc.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT ht.2) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))))
private lemma tendsto_intervalIntegral_zero_left (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) {t : ℝ} (ht : t ∈ Ioc a b) :
    Tendsto (fun s ↦ ∫ r in s..t, h r) (𝓝[<] t) (𝓝 0) := by
  have hp := intervalIntegral.continuousOn_primitive_interval' (a := t) hh
    (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht)
  rw [uIcc_of_le hab] at hp
  have hc : Tendsto (fun s ↦ -∫ r in t..s, h r) (𝓝[Icc a b] t) (𝓝 0) := by
    simpa [intervalIntegral.integral_same] using (hp t (Ioc_subset_Icc_self ht)).tendsto.neg
  exact (hc.congr (fun s ↦ by rw [intervalIntegral.integral_symm, neg_neg])).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht.1)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))
private lemma tendsto_mde_Ioc_r (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (c : ℝ) :
    Tendsto (fun t ↦ mdeIntegral μ f (Ioc c t)) (𝓝[>] c) (𝓝 0) :=
  tendsto_mde_shrink μ hf (fun _ ↦ measurableSet_Ioc)
    (fun n ↦ {x : Icc a b | x.val ∈ Ioc c (c + 1 / (n + 1 : ℝ))})
    (fun _ ↦ measurable_subtypeVal measurableSet_Ioc)
    (fun _ _ h x hx ↦ ⟨hx.1, hx.2.trans (by gcongr)⟩) (by
      ext x; simp only [mem_iInter, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false,
        not_forall]
      by_cases hcx : c < x.val
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hcx)
        exact ⟨n, fun h ↦ by linarith [h.2]⟩
      · exact ⟨0, fun h ↦ hcx h.1⟩) (fun N ↦ by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right c (by positivity : 0 < 1 / (N + 1 : ℝ)))]
        with t ht _ hx using ⟨hx.1, hx.2.trans ht.2.le⟩)
private lemma tendsto_mde_Ioo_l (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (c : ℝ) :
    Tendsto (fun s ↦ mdeIntegral μ f (Ioo s c)) (𝓝[<] c) (𝓝 0) :=
  tendsto_mde_shrink μ hf (fun _ ↦ measurableSet_Ioo)
    (fun n ↦ {x : Icc a b | x.val ∈ Ioo (c - 1 / (n + 1 : ℝ)) c})
    (fun _ ↦ measurable_subtypeVal measurableSet_Ioo)
    (fun _ _ h x hx ↦ ⟨(sub_le_sub_left (by gcongr) c).trans_lt hx.1, hx.2⟩) (by
      ext x; simp only [mem_iInter, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false,
        not_forall]
      by_cases hxc : x.val < c
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxc)
        exact ⟨n, fun h ↦ by linarith [h.1]⟩
      · exact ⟨0, fun h ↦ hxc h.2⟩) (fun N ↦ by
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self c (by positivity : 0 < 1 / (N + 1 : ℝ)))]
        with s hs _ hx using ⟨hs.1.trans_le hx.1.le, hx.2⟩)
theorem tendsto_dy_right_at_left (hab : a < b) (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    Tendsto dy (𝓝[>] a) (𝓝 (z₀ - y a * μ {x : Icc a b | x.val = a})) := by
  have hlim : Tendsto (fun t ↦ z₀ - y a * μ {x : Icc a b | x.val = a} -
      mdeIntegral μ y (Ioc a t) + ∫ s in a..t, h s) (𝓝[>] a)
      (𝓝 (z₀ - y a * μ {x : Icc a b | x.val = a} - 0 + 0)) :=
    (tendsto_const_nhds.sub (tendsto_mde_Ioc_r μ hsol.continuousOn_y a)).add
      (tendsto_intervalIntegral_zero_right hab.le hsol.intervalIntegrable_h (left_mem_Ico.mpr hab))
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [hsol.dy_eq_sub_singleton ⟨ht.1, ht.2.le⟩, hsol.dy_left, mdeIntegral_singleton]
theorem tendsto_dy_right (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {t : ℝ}
    (ht : t ∈ Ioo a b) : Tendsto dy (𝓝[>] t) (𝓝 (dy t)) := by
  have hlim : Tendsto (fun s ↦ dy t - mdeIntegral μ y (Ioc t s) + ∫ r in t..s, h r)
      (𝓝[>] t) (𝓝 (dy t - 0 + 0)) :=
    (tendsto_const_nhds.sub (tendsto_mde_Ioc_r μ hsol.continuousOn_y t)).add
      (tendsto_intervalIntegral_zero_right (ht.1.trans ht.2).le hsol.intervalIntegrable_h
        (Ioo_subset_Ico_self ht))
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  exact (hsol.dy_sub_eq ht.1 hs.2.le hs.1.le).symm
theorem tendsto_dy_left (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {t : ℝ}
    (ht : t ∈ Ioc a b) : Tendsto dy (𝓝[<] t) (𝓝 (dy t + y t * μ {x : Icc a b | x.val = t})) := by
  have hlim : Tendsto (fun s ↦ dy t + y t * μ {x : Icc a b | x.val = t} +
      mdeIntegral μ y (Ioo s t) - ∫ r in s..t, h r) (𝓝[<] t)
      (𝓝 (dy t + y t * μ {x : Icc a b | x.val = t} + 0 - 0)) :=
    (tendsto_const_nhds.add (tendsto_mde_Ioo_l μ hsol.continuousOn_y t)).sub
      (tendsto_intervalIntegral_zero_left (ht.1.trans_le ht.2).le hsol.intervalIntegrable_h ht)
  rw [add_zero, sub_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  have hsplit : mdeIntegral μ y (Ioc s t) = mdeIntegral μ y (Ioo s t) + mdeIntegral μ y {t} := by
    rw [← Ioo_union_right hs.2]; exact mdeIntegral_union_disjoint μ hsol.continuousOn_y _
      (measurableSet_singleton t) (disjoint_singleton_right.mpr fun hm ↦ hm.2.ne rfl)
  have hd := hsol.dy_sub_eq hs.1 ht.2 hs.2.le; rw [hsplit, mdeIntegral_singleton] at hd; linarith
private lemma hasDerivWithinAt_right_of_tendsto_dy (hab : a < b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {t d : ℝ} (ht : t ∈ Ico a b)
    (htend : Tendsto dy (𝓝[>] t) (𝓝 d)) : HasDerivWithinAt y d (Ici t) t := by
  have hd := (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (s := Ici t)
    (t := Ioi t) (ii_mono (intervalIntegrable_dy_of_isMeasureDiffEqSol hab.le hsol)
      le_rfl ht.1 ht.2.le) (smaf_projIcc_dy hab.le hsol measurableSet_Ioo
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) (Ioo_mem_nhdsGT ht.2))
    (htend.mono_left inf_le_left)).const_add y₀
  refine hd.congr_of_eventuallyEq ?_ (hsol.y_eq (Ico_subset_Icc_self ht))
  filter_upwards [Ico_mem_nhdsGE ht.2] with s hs using hsol.y_eq ⟨ht.1.trans hs.1, hs.2.le⟩
theorem hasDerivWithinAt_right_at_left_of_isMeasureDiffEqSol (hab : a < b)
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    HasDerivWithinAt y (z₀ - y a * μ {x : Icc a b | x.val = a}) (Ici a) a :=
  hasDerivWithinAt_right_of_tendsto_dy hab hsol (left_mem_Ico.mpr hab)
    (tendsto_dy_right_at_left hab hsol)

/-- Classical right derivative on `(a, b)`: `y'_+(t) = dy t`. -/
theorem hasDerivWithinAt_right_of_isMeasureDiffEqSol (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivWithinAt y (dy t) (Ici t) t :=
  hasDerivWithinAt_right_of_tendsto_dy (ht.1.trans ht.2) hsol (Ioo_subset_Ico_self ht)
    (tendsto_dy_right hsol ht)
theorem hasDerivWithinAt_left_of_isMeasureDiffEqSol (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    HasDerivWithinAt y (dy t + y t * μ {x : Icc a b | x.val = t}) (Iic t) t := by
  have hab : a < b := ht.1.trans_le ht.2
  have hinf_le : 𝓝[Iic t] t ⊓ ae volume ≤ 𝓝[<] t :=
    le_inf (inf_le_left.trans nhdsWithin_le_nhds) (Filter.le_principal_iff.mpr <| by
      filter_upwards [Filter.mem_inf_of_left self_mem_nhdsWithin,
        Filter.mem_inf_of_right (Measure.ae_ne volume t)] with _ hr hne
      exact lt_of_le_of_ne hr hne)
  have hd := (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (s := Iic t)
    (t := Iic t) (ii_mono (intervalIntegrable_dy_of_isMeasureDiffEqSol hab.le hsol)
      le_rfl ht.1.le ht.2) (smaf_projIcc_dy hab.le hsol measurableSet_Ioc
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (Ioc_mem_nhdsLE ht.1))
    ((tendsto_dy_left hsol ht).mono_left hinf_le)).const_add y₀
  refine hd.congr_of_eventuallyEq ?_ (hsol.y_eq (Ioc_subset_Icc_self ht))
  filter_upwards [Ioc_mem_nhdsLE ht.1] with s hs using hsol.y_eq ⟨hs.1.le, hs.2.trans ht.2⟩
theorem hasDerivAt_of_isMeasureDiffEqSol_of_measure_singleton_zero
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) {t : ℝ} (ht : t ∈ Ioo a b)
    (h0 : μ {x : Icc a b | x.val = t} = 0) : HasDerivAt y (dy t) t := by
  have hL := hasDerivWithinAt_left_of_isMeasureDiffEqSol hsol (Ioo_subset_Ioc_self ht)
  rw [h0, mul_zero, add_zero] at hL
  simpa [Iic_union_Ici] using hL.union (hasDerivWithinAt_right_of_isMeasureDiffEqSol hsol ht)
theorem hasDerivAt_y_of_radonSignedMeasureOfIntegrable {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b))
    (hsol : IsMeasureDiffEqSol a b (radonSignedMeasureOfIntegrable hq) h y dy y₀ z₀)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt y (dy t) t := by
  refine hasDerivAt_of_isMeasureDiffEqSol_of_measure_singleton_zero hsol ht ?_
  have hm : MeasurableSet {x : Icc a b | x.val = t} :=
    measurable_subtypeVal (measurableSet_singleton t)
  rw [radonSignedMeasureOfIntegrable_apply hq hm]
  exact setIntegral_measure_zero _ (measure_mono_null (by rintro _ ⟨_, hx, rfl⟩; exact hx)
    Real.volume_singleton)
theorem hasDerivAt_dy_of_radonSignedMeasureOfIntegrable {q : ℝ → ℝ}
    (hq : IntegrableOn q (Icc a b))
    (hsol : IsMeasureDiffEqSol a b (radonSignedMeasureOfIntegrable hq) h y dy y₀ z₀)
    {t : ℝ} (ht : t ∈ Ioo a b) (hqc : ContinuousAt q t) (hhc : ContinuousAt h t) :
    HasDerivAt dy (h t - q t * y t) t := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hqy_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_mul_continuousOn hq hsol.continuousOn_y)
  have hd1 := intervalIntegral.integral_hasDerivAt_right (ii_mono hqy_ii le_rfl ht.1.le ht.2.le)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hqy_ii).aestronglyMeasurable
      (isOpen_Ioo.mem_nhds ht))
    (hqc.mul (hsol.continuousOn_y.continuousAt (Icc_mem_nhds ht.1 ht.2)))
  have hd2 := intervalIntegral.integral_hasDerivAt_right
    (ii_mono hsol.intervalIntegrable_h le_rfl ht.1.le ht.2.le)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
        hsol.intervalIntegrable_h).aestronglyMeasurable (isOpen_Ioo.mem_nhds ht)) hhc
  have hcomb : HasDerivAt (fun s ↦ z₀ - (∫ r in a..s, q r * y r) + ∫ r in a..s, h r)
      (h t - q t * y t) t := by convert (hd1.const_sub z₀).add hd2 using 1; ring
  refine hcomb.congr_of_eventuallyEq ?_; filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [hsol.dy_eq (Ioo_subset_Ioc_self hs),
    mdeIntegral_radonSignedMeasureOfIntegrable hq hsol.continuousOn_y measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc_right hs.2.le), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs.1.le]
theorem isMeasureDiffEqSol_of_integral_rep {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b))
    (hh : IntervalIntegrable h volume a b) (hyc : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, dy s)
    (hdy : ∀ t ∈ Ioc a b, dy t = dy a - (∫ s in a..t, q s * y s) + ∫ s in a..t, h s) :
    IsMeasureDiffEqSol a b (radonSignedMeasureOfIntegrable hq) h y dy (y a) (dy a) := by
  refine ⟨hyc, hh, hy, rfl, fun t ht ↦ ?_⟩
  rw [hdy t ht, mdeIntegral_radonSignedMeasureOfIntegrable hq hyc measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc_right ht.2), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1.le]
/-- Classical ODE solutions on `[a, b]` solve the linear MDE with `radonSignedMeasureOfIntegrable`.
-/
theorem isMeasureDiffEqSol_of_classical (hab : a ≤ b) {q : ℝ → ℝ} (hq : IntegrableOn q (Icc a b))
    (hh : IntervalIntegrable h volume a b)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (dy t) (Icc a b) t)
    (hdy_cont : ContinuousOn dy (Icc a b))
    (hdy_deriv : ∀ t ∈ Ioo a b, HasDerivAt dy (h t - q t * y t) t) :
    IsMeasureDiffEqSol a b (radonSignedMeasureOfIntegrable hq) h y dy (y a) (dy a) := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  refine isMeasureDiffEqSol_of_integral_rep hq hh hyc (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hyc.mono (Icc_subset_Icc_right ht.2)) (fun x hx ↦ by
        have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
        exact (hy_deriv x (Ioo_subset_Icc_self (hsub hx))).hasDerivAt
          (Icc_mem_nhds (hsub hx).1 (hsub hx).2))
      ((hdy_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    linarith
  · have hqy_ii := ii_mono ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_continuousOn hq hyc)) le_rfl ht.1.le ht.2
    have hh_ii := ii_mono hh le_rfl ht.1.le ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hdy_cont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ hdy_deriv x ⟨hx.1, hx.2.trans_le ht.2⟩) (hh_ii.sub hqy_ii)
    rw [intervalIntegral.integral_sub hh_ii hqy_ii] at hftc; linarith

end RegularityAndBridges

/-! ### 4. Green–Volterra equivalence, Bielecki well-posedness, and Cauchy uniqueness -/

section VolterraAndWellPosedness

/-- Green–Volterra kernel `(t, s) ↦ max (t - s) 0`. -/
def mdeGreenKernel (t s : ℝ) : ℝ := max (t - s) 0
theorem mdeGreenKernel_def (t s : ℝ) : mdeGreenKernel t s = max (t - s) 0 := rfl
@[simp, grind =] theorem mdeGreenKernel_of_le {t s : ℝ} (hts : t ≤ s) :
    mdeGreenKernel t s = 0 := max_eq_right (sub_nonpos.mpr hts)
@[simp, grind =] theorem mdeGreenKernel_of_gt {t s : ℝ} (hst : s ≤ t) :
    mdeGreenKernel t s = t - s := max_eq_left (sub_nonneg.mpr hst)
theorem mdeGreenKernel_nonneg (t s : ℝ) : 0 ≤ mdeGreenKernel t s := le_max_right _ _
theorem abs_mdeGreenKernel_sub_le (t t' s : ℝ) :
    |mdeGreenKernel t s - mdeGreenKernel t' s| ≤ |t - t'| := by
  simpa [mdeGreenKernel_def, sub_sub_sub_cancel_right] using
    abs_max_sub_max_le_abs (t - s) (t' - s) 0
private lemma intervalIntegral_mdeIntegral_swap {a b u v : ℝ} (huv : u ≤ v)
    (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (S : ℝ → Set ℝ) (hSm : MeasurableSet {p : ℝ × Icc a b | p.2.val ∈ S p.1})
    (T : Set ℝ) (hT : MeasurableSet T) (K : ℝ → ℝ)
    (hK : ∀ x : Icc a b, volume.real (Ioc u v ∩ {s | x.val ∈ S s}) = T.indicator K x.val) :
    IntervalIntegrable (fun s ↦ mdeIntegral μ f (S s)) volume u v ∧
      ∫ s in u..v, mdeIntegral μ f (S s) = mdeIntegral μ (fun r ↦ K r * f r) T := by
  obtain ⟨M, hM0, hM⟩ := mde_bound hf; let μ₁ : Measure ℝ := volume.restrict (Ioc u v)
  have hfin₁ : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  let F : ℝ → Icc a b → ℝ := fun s x ↦
    {p : ℝ × Icc a b | p.2.val ∈ S p.1}.indicator (fun p ↦ f p.2.val) (s, x)
  have hfm := (hf.comp_continuous continuous_subtypeVal fun x ↦ x.property).measurable
  have hFi (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
      Integrable (Function.uncurry F) (μ₁.prod ρ) := Integrable.of_bound
    ((hfm.comp measurable_snd).stronglyMeasurable.indicator hSm |>.aestronglyMeasurable) M
    (ae_of_all _ fun ⟨s, x⟩ ↦ by
      simp only [Function.uncurry, F]
      by_cases h : x.val ∈ S s <;> simp [h, Real.norm_eq_abs, hM x.val x.property, hM0])
  have hpart (ρ : Measure (Icc a b)) [IsFiniteMeasure ρ] :
      IntervalIntegrable (fun s ↦ ∫ x in {x : Icc a b | x.val ∈ S s}, f x.val ∂ρ) volume u v ∧
      ∫ s in u..v, (∫ x in {x : Icc a b | x.val ∈ S s}, f x.val ∂ρ) =
        ∫ x in {x : Icc a b | x.val ∈ T}, K x.val * f x.val ∂ρ := by
    have hSx (s : ℝ) : MeasurableSet {x : Icc a b | x.val ∈ S s} :=
      hSm.preimage (measurable_const.prodMk measurable_id)
    have hL : ∀ s, (∫ x in {x : Icc a b | x.val ∈ S s}, f x.val ∂ρ) = ∫ x, F s x ∂ρ := fun s ↦ by
      rw [← integral_indicator (hSx s)]; rfl
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((hFi ρ).integral_prod_left.congr (ae_of_all _ fun s ↦ (hL s).symm)), ?_⟩
    have hET : MeasurableSet {x : Icc a b | x.val ∈ T} := measurable_subtypeVal hT
    simp_rw [hL, intervalIntegral.integral_of_le huv]; change ∫ s, ∫ x, F s x ∂ρ ∂μ₁ = _
    rw [MeasureTheory.integral_integral_swap (hFi ρ), ← integral_indicator hET]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hSs : MeasurableSet {s : ℝ | x.val ∈ S s} :=
      hSm.preimage (measurable_id.prodMk measurable_const)
    have hFx : (fun s ↦ F s x) = {s : ℝ | x.val ∈ S s}.indicator (fun _ ↦ f x.val) := rfl
    dsimp only; rw [hFx, integral_indicator hSs, Measure.restrict_restrict hSs, Set.inter_comm]
    change ∫ _ in Ioc u v ∩ {s | x.val ∈ S s}, f x.val = _
    rw [setIntegral_const, smul_eq_mul, hK x]
    by_cases hx : x.val ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : Icc a b | x.val ∈ T} from hx)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (show x ∉ {x : Icc a b | x.val ∈ T} from hx), zero_mul]
  have hp := hpart μ.toSignedMeasure.toJordanDecomposition.posPart
  have hn := hpart μ.toSignedMeasure.toJordanDecomposition.negPart
  refine ⟨hp.1.sub hn.1, ?_⟩
  simp_rw [mdeIntegral_def]; rw [intervalIntegral.integral_sub hp.1 hn.1, hp.2, hn.2]
private lemma intervalIntegral_mdeIntegral_Icc_pair {a b t : ℝ} (ht : t ∈ Icc a b)
    (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun s ↦ mdeIntegral μ f (Icc a s)) volume a t ∧
      ∫ s in a..t, mdeIntegral μ f (Icc a s) =
        mdeIntegral μ (fun r ↦ mdeGreenKernel t r * f r) (Icc a b) := by
  have hSm : MeasurableSet {p : ℝ × Icc a b | p.2.val ∈ Icc a p.1} :=
    (measurableSet_le measurable_const (measurable_subtypeVal.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_fst)
  refine intervalIntegral_mdeIntegral_swap ht.1 μ hf _ hSm _ measurableSet_Icc
    (mdeGreenKernel t) fun x ↦ ?_
  rw [indicator_of_mem x.property]; by_cases hxt : x.val ≤ t
  · have heq : Ioc a t ∩ {s | x.val ∈ Icc a s} =ᵐ[volume] Ioc x.val t := by
      rcases x.property.1.eq_or_lt with hxa | hax
      · rw [show Ioc a t ∩ {s | x.val ∈ Icc a s} = Ioc x.val t from by
          rw [← hxa]; ext s; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl, h.1.le⟩⟩]
      · rw [show Ioc a t ∩ {s | x.val ∈ Icc a s} = Icc x.val t from by
          ext s; exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h2, h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨hax.trans_le h1, h2⟩, x.property.1, h1⟩⟩]; exact Ioc_ae_eq_Icc.symm
    rw [measureReal_def, measure_congr heq, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxt), mdeGreenKernel_of_gt hxt]
  · rw [show Ioc a t ∩ {s | x.val ∈ Icc a s} = ∅ from by
        ext s; exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ hxt (h2.trans h1), False.elim⟩,
      measureReal_empty, mdeGreenKernel_of_le (not_le.mp hxt).le]
theorem intervalIntegral_mdeIntegral_Icc {a b t : ℝ} (ht : t ∈ Icc a b)
    (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∫ s in a..t, mdeIntegral μ f (Icc a s) =
      mdeIntegral μ (fun r ↦ mdeGreenKernel t r * f r) (Icc a b) :=
  (intervalIntegral_mdeIntegral_Icc_pair ht μ hf).2
private lemma intervalIntegral_mdeIntegral_Ioc_fwd {a b t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∫ s in t₀..t, mdeIntegral μ f (Ioc t₀ s) =
      mdeIntegral μ (fun r ↦ mdeGreenKernel t r * f r) (Ioc t₀ t) := by
  have hSm : MeasurableSet {p : ℝ × Icc a b | p.2.val ∈ Ioc t₀ p.1} :=
    (measurableSet_lt measurable_const (measurable_subtypeVal.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_fst)
  refine (intervalIntegral_mdeIntegral_swap ht₀t μ hf _ hSm _ measurableSet_Ioc
    (mdeGreenKernel t) fun x ↦ ?_).2
  by_cases hx : x.val ∈ Ioc t₀ t
  · rw [show Ioc t₀ t ∩ {s | x.val ∈ Ioc t₀ s} = Icc x.val t from by
        ext s; exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h2, h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans_le h1, h2⟩, hx.1, h1⟩⟩,
      measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2),
      indicator_of_mem hx, mdeGreenKernel_of_gt hx.2]
  · rw [show Ioc t₀ t ∩ {s | x.val ∈ Ioc t₀ s} = ∅ from by
        ext s; exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, h3⟩⟩ ↦ hx ⟨h2, h3.trans h1⟩, False.elim⟩,
      measureReal_empty, indicator_of_notMem hx]
private lemma intervalIntegral_mdeIntegral_Ioo_bwd {a b t t₀ : ℝ} (htt₀ : t ≤ t₀)
    (μ : RadonSignedMeasure (Icc a b)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∫ s in t..t₀, mdeIntegral μ f (Ioo s t₀) =
      mdeIntegral μ (fun r ↦ (r - t) * f r) (Ioo t t₀) := by
  have hSm : MeasurableSet {p : ℝ × Icc a b | p.2.val ∈ Ioo p.1 t₀} :=
    (measurableSet_lt measurable_fst (measurable_subtypeVal.comp measurable_snd)).inter
      (measurableSet_lt (measurable_subtypeVal.comp measurable_snd) measurable_const)
  refine (intervalIntegral_mdeIntegral_swap htt₀ μ hf _ hSm _ measurableSet_Ioo
    (fun r ↦ r - t) fun x ↦ ?_).2
  by_cases hx : x.val ∈ Ioo t t₀
  · rw [show Ioc t t₀ ∩ {s | x.val ∈ Ioo s t₀} = Ioo t x.val from by
        ext s; exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hx.2.le⟩, h2, hx.2⟩⟩,
      measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1.le),
      indicator_of_mem hx]
  · rw [show Ioc t t₀ ∩ {s | x.val ∈ Ioo s t₀} = ∅ from by
        ext s; exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩ ↦ hx ⟨h1.trans h2, h3⟩, False.elim⟩,
      measureReal_empty, indicator_of_notMem hx]
private lemma intervalIntegral_primitive_eq {a t : ℝ} {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a t) (hat : a ≤ t) :
    ∫ s in a..t, (∫ r in a..s, h r) = ∫ r in a..t, (t - r) * h r := by
  let φ : ℝ → ℝ := fun x ↦ x - t
  have hφ : ContDiff ℝ 1 φ := contDiff_id.sub (contDiff_const (c := t))
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hat hφ hh
  rw [show (fun s ↦ deriv φ s • ∫ r in a..s, h r) = fun s ↦ ∫ r in a..s, h r from
    funext fun s ↦ by simp [φ]] at hibp
  have h_neg : -∫ r in a..t, φ r * h r = ∫ r in a..t, (t - r) * h r := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [φ]; ring
  rw [show φ t = 0 from sub_self t, zero_smul, zero_sub] at hibp
  simp_rw [smul_eq_mul] at hibp; rw [hibp, h_neg]
/-- Equivalence between `ODE.IsMeasureDiffEqSol` and the Green–Volterra integral equation. -/
theorem isMeasureDiffEqSol_iff_volterra {a b : ℝ} (hab : a ≤ b)
    (μ : RadonSignedMeasure (Icc a b)) (h y dy : ℝ → ℝ) (y₀ z₀ : ℝ) :
    IsMeasureDiffEqSol a b μ h y dy y₀ z₀ ↔
      ContinuousOn y (Icc a b) ∧ IntervalIntegrable h volume a b ∧
      dy a = z₀ ∧ (∀ t ∈ Ioc a b, dy t = z₀ - mdeIntegral μ y (Icc a t) + ∫ s in a..t, h s) ∧
      ∀ t ∈ Icc a b, y t = y₀ + z₀ * (t - a) -
        mdeIntegral μ (fun s ↦ mdeGreenKernel t s * y s) (Icc a b) +
        ∫ s in a..t, (t - s) * h s := by
  have hy_vol : ∀ (hyc : ContinuousOn y (Icc a b)) (hh : IntervalIntegrable h volume a b)
      (hdy : ∀ t ∈ Ioc a b, dy t = z₀ - mdeIntegral μ y (Icc a t) + ∫ s in a..t, h s)
      (t : ℝ) (ht : t ∈ Icc a b), (y₀ + ∫ s in a..t, dy s) = y₀ + z₀ * (t - a) -
        mdeIntegral μ (fun s ↦ mdeGreenKernel t s * y s) (Icc a b) +
          ∫ s in a..t, (t - s) * h s := fun hyc hh hdy t ht ↦ by
    have hcongr : ∫ s in a..t, dy s =
        ∫ s in a..t, (z₀ - mdeIntegral μ y (Icc a s) + ∫ r in a..s, h r) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_ae measurableSet_Ioc
        (ae_of_all _ fun s hs ↦ hdy s ⟨hs.1, hs.2.trans ht.2⟩)
    have h_m := (intervalIntegral_mdeIntegral_Icc_pair ht μ hyc).1
    have h_h : IntervalIntegrable (fun s ↦ ∫ r in a..s, h r) volume a t := by
      have hc := intervalIntegral.continuousOn_primitive_interval' hh
        (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
      rw [uIcc_of_le hab] at hc
      exact (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_const.sub h_m) h_h,
      intervalIntegral.integral_sub intervalIntegrable_const h_m, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral_mdeIntegral_Icc ht μ hyc,
      intervalIntegral_primitive_eq (ii_mono hh le_rfl ht.1 ht.2) ht.1]; ring
  exact ⟨fun hsol ↦ ⟨hsol.continuousOn_y, hsol.intervalIntegrable_h, hsol.dy_left, hsol.2.2.2.2,
    fun t ht ↦ by rw [hsol.y_eq ht, hy_vol hsol.continuousOn_y hsol.intervalIntegrable_h
      hsol.2.2.2.2 t ht]⟩,
    fun ⟨hyc, hh, hdya, hdy, hvol⟩ ↦ ⟨hyc, hh, fun t ht ↦ by
      rw [hvol t ht, hy_vol hyc hh hdy t ht], hdya, hdy⟩⟩
private lemma continuous_mdeIntegral_greenKernel {a b : ℝ} (hab : a ≤ b)
    (μ : RadonSignedMeasure (Icc a b)) (g : C(Icc a b, ℝ)) :
    Continuous (fun t : Icc a b ↦
      mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s * g (Set.projIcc a b hab s)) (Icc a b)) := by
  have hg_c : ContinuousOn (fun s ↦ g (Set.projIcc a b hab s)) (Icc a b) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  refine LipschitzWith.continuous (K := ‖g‖₊ * ‖μ‖₊) (LipschitzWith.of_dist_le_mul fun t t' ↦ ?_)
  have hk_c (u : ℝ) : ContinuousOn (fun s ↦ mdeGreenKernel u s) (Icc a b) :=
    ((continuous_const.sub continuous_id).max continuous_const).continuousOn
  rw [Real.dist_eq, mdeIntegral_sub_mul μ (hk_c t.val) (hk_c t'.val) hg_c hg_c
    (fun s ↦ (mdeGreenKernel t.val s - mdeGreenKernel t'.val s) * g (Set.projIcc a b hab s))
    (fun s _ ↦ by ring)]
  have hbd : ∀ s ∈ Icc a b ∩ Icc a b,
      |(mdeGreenKernel t.val s - mdeGreenKernel t'.val s) * g (Set.projIcc a b hab s)| ≤
        |t.val - t'.val| * ‖g‖ := fun s _ ↦ by
    rw [abs_mul]; exact mul_le_mul (abs_mdeGreenKernel_sub_le t.val t'.val s)
      (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (Set.projIcc a b hab s))
      (abs_nonneg _) (abs_nonneg _)
  have hle := abs_mdeIntegral_le_of_bound μ measurableSet_Icc
    (mul_nonneg (abs_nonneg _) (norm_nonneg g)) hbd
  simpa only [NNReal.coe_mul, coe_nnNorm, mul_assoc, mul_comm ‖g‖ ‖μ‖] using
    hle.trans_eq (by rw [← Real.dist_eq, ← Subtype.dist_eq]; ring)
private lemma bielecki_bound_set {a b c d M : ℝ} (hM : 0 ≤ M)
    {ν : RadonSignedMeasure (Icc a b)} (hν : ‖ν‖ ≤ M) (σ t₀ t : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) {K e : ℝ → ℝ} (he : ContinuousOn e (Icc c d))
    (hsub : ∀ r ∈ Icc a b ∩ S, r ∈ Icc c d)
    (hK : ∀ r ∈ Icc a b ∩ S, K r = 0 ∨ (0 ≤ σ * (t - r) ∧ |K r| ≤ σ * (t - r))) :
    let β : ℝ := 2 * (M + 1)
    let w : C(Icc c d, ℝ) := ⟨fun x ↦ Real.exp (-β * (σ * (x.val - t₀))) * e x.val,
      (Real.continuous_exp.comp (by fun_prop)).mul
        (he.comp_continuous continuous_subtypeVal fun x ↦ x.property)⟩
    Real.exp (-β * (σ * (t - t₀))) * |mdeIntegral ν (fun r ↦ K r * e r) S| ≤
      (1 / 4 : ℝ) * ‖w‖ := by
  intro β w; have hβ : 0 < β := by positivity
  rw [← abs_of_pos (Real.exp_pos (-β * (σ * (t - t₀)))), ← abs_mul, ← mdeIntegral_smul_fun]
  have hcongr : EqOn (Real.exp (-β * (σ * (t - t₀))) • fun r ↦ K r * e r)
      (fun r ↦ (Real.exp (-β * (σ * (t - t₀))) * Real.exp (β * (σ * (r - t₀))) * K r) *
        (Real.exp (-β * (σ * (r - t₀))) * e r)) (Icc a b ∩ S) := fun r _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc Real.exp (-β * (σ * (t - t₀))) * (K r * e r)
        = Real.exp (-β * (σ * (t - t₀))) *
            (Real.exp (β * (σ * (r - t₀))) * Real.exp (-β * (σ * (r - t₀)))) * (K r * e r) := by
          rw [exp_mul_cancel, mul_one]
      _ = _ := by ring
  rw [mdeIntegral_congr_fun ν hS hcongr]
  have hbd : ∀ r ∈ Icc a b ∩ S,
      |(Real.exp (-β * (σ * (t - t₀))) * Real.exp (β * (σ * (r - t₀))) * K r) *
        (Real.exp (-β * (σ * (r - t₀))) * e r)| ≤ (1 / (2 * β)) * ‖w‖ := fun r hr ↦ by
    rw [abs_mul]
    have hwr : |Real.exp (-β * (σ * (r - t₀))) * e r| ≤ ‖w‖ := by
      simpa [w, Real.norm_eq_abs] using w.norm_coe_le_norm ⟨r, hsub r hr⟩
    have hcr : |Real.exp (-β * (σ * (t - t₀))) * Real.exp (β * (σ * (r - t₀))) * K r| ≤
        1 / (2 * β) := by
      rcases hK r hr with h0 | ⟨hnn, hle⟩
      · rw [h0, mul_zero, abs_zero]; positivity
      · rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), ← Real.exp_add,
          show -β * (σ * (t - t₀)) + β * (σ * (r - t₀)) = -β * (σ * (t - r)) by ring]
        exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans
          (by rw [mul_comm]; exact bielecki_exp_bound hβ hnn)
    exact mul_le_mul hcr hwr (abs_nonneg _) (by positivity)
  refine (abs_mdeIntegral_le_of_bound ν hS (by positivity) hbd).trans ?_
  rw [mul_assoc, mul_comm ‖w‖ ‖ν‖, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
  have h1 : (1 / (2 * β)) * ‖ν‖ ≤ (1 / (2 * β)) * M := mul_le_mul_of_nonneg_left hν (by positivity)
  have h2 : (1 / (2 * β)) * M = M / (4 * (M + 1)) := by dsimp only [β]; ring
  exact h1.trans (h2 ▸ (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
private lemma bielecki_mdeIntegral_le {a b M : ℝ} (hM : 0 ≤ M)
    {ν : RadonSignedMeasure (Icc a b)} (hν : ‖ν‖ ≤ M) {e : ℝ → ℝ} (he : ContinuousOn e (Icc a b))
    (t : ℝ) :
    let β : ℝ := 2 * (M + 1)
    let w : C(Icc a b, ℝ) := ⟨fun x ↦ Real.exp (-β * (x.val - a)) * e x.val,
      (Real.continuous_exp.comp (by fun_prop)).mul
        (he.comp_continuous continuous_subtypeVal fun x ↦ x.property)⟩
    Real.exp (-β * (t - a)) * |mdeIntegral ν (fun s ↦ mdeGreenKernel t s * e s) (Icc a b)| ≤
      (1 / 4 : ℝ) * ‖w‖ := by
  simpa only [one_mul] using bielecki_bound_set hM hν 1 a t measurableSet_Icc he
    (fun r hr ↦ hr.1) fun r _ ↦ by
      rcases le_or_gt r t with hle | hgt
      · right; rw [mdeGreenKernel_of_gt hle, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨sub_nonneg.mpr hle, le_rfl⟩
      · left; exact mdeGreenKernel_of_le hgt.le
private lemma continuous_volterra_forcing {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b) :
    Continuous (fun t : Icc a b ↦ ∫ s in a..t.val, (t.val - s) * h s) := by
  have hh_x : IntervalIntegrable (fun s ↦ s * h s) volume a b := by
    simpa only [id_eq] using hh.continuousOn_mul continuousOn_id
  have hp1 := (intervalIntegral.continuousOn_primitive_interval' hh
    (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)).comp_continuous continuous_subtypeVal
    fun x ↦ by rw [uIcc_of_le hab]; exact x.property
  have hp2 := (intervalIntegral.continuousOn_primitive_interval' hh_x
    (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)).comp_continuous continuous_subtypeVal
    fun x ↦ by rw [uIcc_of_le hab]; exact x.property
  have heq : (fun t : Icc a b ↦ ∫ s in a..t.val, (t.val - s) * h s) =
      fun t : Icc a b ↦ t.val * (∫ s in a..t.val, h s) - ∫ s in a..t.val, s * h s :=
    funext fun t ↦ by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub
        ((ii_mono hh le_rfl t.property.1 t.property.2).const_mul t.val)
        (ii_mono hh_x le_rfl t.property.1 t.property.2), intervalIntegral.integral_const_mul]
  rw [heq]; exact (continuous_subtypeVal.mul hp1).sub hp2
/-- Existence and uniqueness of continuous solutions on `[a, b]` ( – ). -/
theorem existsUnique_isMeasureDiffEqSol {a b : ℝ} (hab : a ≤ b)
    (μ : RadonSignedMeasure (Icc a b)) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume a b)
    (y₀ z₀ : ℝ) : ∃! y : C(Icc a b, ℝ), ∃ dy : ℝ → ℝ,
      IsMeasureDiffEqSol a b μ h (fun t ↦ y (Set.projIcc a b hab t)) dy y₀ z₀ := by
  let β : ℝ := 2 * (‖μ‖ + 1)
  let T : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun y ↦
    { toFun := fun t ↦ y₀ + z₀ * (t.val - a) -
        mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s * y (Set.projIcc a b hab s)) (Icc a b) +
        ∫ s in a..t.val, (t.val - s) * h s
      continuous_toFun := ((continuous_const.add (continuous_const.mul
        (continuous_subtypeVal.sub continuous_const))).sub
        (continuous_mdeIntegral_greenKernel hab μ y)).add (continuous_volterra_forcing hab hh) }
  let S : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun v ↦
    { toFun := fun t ↦ Real.exp (-β * (t.val - a)) * T ⟨fun x ↦ Real.exp (β * (x.val - a)) * v x,
        (Real.continuous_exp.comp (by fun_prop)).mul v.continuous⟩ t
      continuous_toFun := (Real.continuous_exp.comp (by fun_prop)).mul (T _).continuous }
  have hS : ContractingWith (1 / 4 : ℝ≥0) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]; intro t
    have hk_c : ContinuousOn (fun s ↦ mdeGreenKernel t.val s) (Icc a b) :=
      ((continuous_const.sub continuous_id).max continuous_const).continuousOn
    have h_mc (v : C(Icc a b, ℝ)) : ContinuousOn
        (fun s ↦ Real.exp (β * (s - a)) * v (Set.projIcc a b hab s)) (Icc a b) :=
      (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (v.continuous.comp continuous_projIcc).continuousOn
    have he_c : ContinuousOn (fun s ↦ Real.exp (β * (s - a)) *
        (v₁ (Set.projIcc a b hab s) - v₂ (Set.projIcc a b hab s))) (Icc a b) :=
      (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        ((v₁ - v₂).continuous.comp continuous_projIcc).continuousOn
    have hcp (v : C(Icc a b, ℝ)) : mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s *
        (Real.exp (β * ((Set.projIcc a b hab s).val - a)) * v (Set.projIcc a b hab s))) (Icc a b) =
        mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s *
          (Real.exp (β * (s - a)) * v (Set.projIcc a b hab s))) (Icc a b) :=
      mdeIntegral_congr_Icc μ (fun s hs ↦ by rw [Set.projIcc_of_mem hab hs]) _
    have hdiff : (S v₁ - S v₂) t = -Real.exp (-β * (t.val - a)) *
        mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s * (Real.exp (β * (s - a)) *
          (v₁ (Set.projIcc a b hab s) - v₂ (Set.projIcc a b hab s)))) (Icc a b) := by
      simp only [sub_apply, ContinuousMap.coe_mk, S, T]; rw [hcp v₁, hcp v₂]
      have hm := mdeIntegral_sub_mul μ hk_c hk_c (h_mc v₁) (h_mc v₂)
        (fun s ↦ mdeGreenKernel t.val s * (Real.exp (β * (s - a)) *
          (v₁ (Set.projIcc a b hab s) - v₂ (Set.projIcc a b hab s)))) (fun s _ ↦ by ring)
      rw [← mul_sub, show (y₀ + z₀ * (t.val - a) - _ + _) - (y₀ + z₀ * (t.val - a) - _ + _) =
        -(mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s * (Real.exp (β * (s - a)) *
          v₁ (Set.projIcc a b hab s))) (Icc a b) - mdeIntegral μ (fun s ↦ mdeGreenKernel t.val s *
          (Real.exp (β * (s - a)) * v₂ (Set.projIcc a b hab s))) (Icc a b)) by ring, hm]; ring
    rw [Real.norm_eq_abs, hdiff, neg_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbd := bielecki_mdeIntegral_le (norm_nonneg μ) le_rfl he_c t.val; dsimp only at hbd
    have hw_eq : (⟨fun x : Icc a b ↦ Real.exp (-β * (x.val - a)) * (Real.exp (β * (x.val - a)) *
        (v₁ (Set.projIcc a b hab x.val) - v₂ (Set.projIcc a b hab x.val))),
        (Real.continuous_exp.comp (by fun_prop)).mul
          (he_c.comp_continuous continuous_subtypeVal fun x ↦ x.property)⟩ : C(Icc a b, ℝ)) =
        v₁ - v₂ := by
      ext x; simp only [ContinuousMap.coe_mk, sub_apply, Set.projIcc_of_mem hab x.property]
      rw [← mul_assoc, mul_comm (Real.exp (-β * (x.val - a))), exp_mul_cancel, one_mul]
    rw [hw_eq] at hbd; exact hbd.trans_eq (by norm_num)
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  let v₀ := hS.fixedPoint S
  let y_sol : C(Icc a b, ℝ) := ⟨fun x ↦ Real.exp (β * (x.val - a)) * v₀ x,
    (Real.continuous_exp.comp (by fun_prop)).mul v₀.continuous⟩
  have hy_fix : T y_sol = y_sol := by
    ext t; have hv := ContinuousMap.congr_fun hS.fixedPoint_isFixedPt t
    simp only [S, ContinuousMap.coe_mk] at hv
    rw [show (T y_sol) t = Real.exp (β * (t.val - a)) * (Real.exp (-β * (t.val - a)) * T y_sol t) by
      rw [← mul_assoc, exp_mul_cancel, one_mul], hv]; rfl
  refine ⟨y_sol, ⟨fun t ↦ if t ≤ a then z₀ else z₀ - mdeIntegral μ
      (fun s ↦ y_sol (Set.projIcc a b hab s)) (Icc a t) + ∫ s in a..t, h s, ?_⟩,
    fun y' ⟨dy', hsol'⟩ ↦ ?_⟩
  · rw [isMeasureDiffEqSol_iff_volterra hab]
    refine ⟨(y_sol.continuous.comp continuous_projIcc).continuousOn, hh, by simp,
      fun t ht ↦ by simp [not_le.mpr ht.1], fun t ht ↦ ?_⟩
    simpa [T, Set.projIcc_of_mem hab ht] using (ContinuousMap.congr_fun hy_fix ⟨t, ht⟩).symm
  · have hvol' := ((isMeasureDiffEqSol_iff_volterra hab μ h _ dy' y₀ z₀).mp hsol').2.2.2.2
    have hy'_fix : T y' = y' := by
      ext t; simpa [T, Set.projIcc_of_mem hab t.property] using (hvol' t.val t.property).symm
    let v' : C(Icc a b, ℝ) := ⟨fun x ↦ Real.exp (-β * (x.val - a)) * y' x,
      (Real.continuous_exp.comp (by fun_prop)).mul y'.continuous⟩
    have hv'_fix : S v' = v' := by
      ext t; have hy'_eq : (⟨fun x ↦ Real.exp (β * (x.val - a)) * v' x,
          (Real.continuous_exp.comp (by fun_prop)).mul v'.continuous⟩ : C(Icc a b, ℝ)) = y' := by
        ext x; simp only [v', ContinuousMap.coe_mk, ← mul_assoc, exp_mul_cancel, one_mul]
      simp only [S, ContinuousMap.coe_mk, hy'_eq, hy'_fix]; rfl
    have hv'_eq := ContinuousMap.congr_fun (hS.fixedPoint_unique hv'_fix)
    ext t
    calc y' t = Real.exp (β * (t.val - a)) * v' t := by
          simp only [v', ContinuousMap.coe_mk, ← mul_assoc, exp_mul_cancel, one_mul]
      _ = y_sol t := by rw [hv'_eq t]; rfl

/-- Canonical unique solution `y` of `d y• + y dμ = h dt` on `[a, b]` with `(y₀, z₀)`. -/
def mdeSol (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (h : ℝ → ℝ) (y₀ z₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if hc : a ≤ b ∧ IntervalIntegrable h volume a b then
    fun t ↦ (existsUnique_isMeasureDiffEqSol hc.1 μ hc.2 y₀ z₀).exists.choose
      (Set.projIcc a b hc.1 t) else 0

/-- Canonical generalized right-derivative `dy` paired with `ODE.mdeSol`. -/
def mdeSolDeriv (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (h : ℝ → ℝ) (y₀ z₀ t : ℝ) : ℝ :=
  if t ≤ a then z₀ else z₀ - mdeIntegral μ (mdeSol a b μ h y₀ z₀) (Icc a t) + ∫ s in a..t, h s
theorem mdeSol_def (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (h : ℝ → ℝ) (y₀ z₀ : ℝ) :
    mdeSol a b μ h y₀ z₀ = by
      classical
      exact if hc : a ≤ b ∧ IntervalIntegrable h volume a b then
        fun t ↦ (existsUnique_isMeasureDiffEqSol hc.1 μ hc.2 y₀ z₀).exists.choose
          (Set.projIcc a b hc.1 t) else 0 := rfl
theorem mdeSolDeriv_def (a b : ℝ) (μ : RadonSignedMeasure (Icc a b)) (h : ℝ → ℝ) (y₀ z₀ t : ℝ) :
    mdeSolDeriv a b μ h y₀ z₀ t = if t ≤ a then z₀ else
      z₀ - mdeIntegral μ (mdeSol a b μ h y₀ z₀) (Icc a t) + ∫ s in a..t, h s := rfl
/-- Specification theorem: `(mdeSol, mdeSolDeriv)` satisfies `ODE.IsMeasureDiffEqSol`. -/
theorem mdeSol_spec {a b : ℝ} (hab : a ≤ b) (μ : RadonSignedMeasure (Icc a b)) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b) (y₀ z₀ : ℝ) :
    IsMeasureDiffEqSol a b μ h (mdeSol a b μ h y₀ z₀) (mdeSolDeriv a b μ h y₀ z₀) y₀ z₀ := by
  classical
  obtain ⟨dy, hdy⟩ := (existsUnique_isMeasureDiffEqSol hab μ hh y₀ z₀).exists.choose_spec
  have heq : mdeSol a b μ h y₀ z₀ = fun t ↦
      (existsUnique_isMeasureDiffEqSol hab μ hh y₀ z₀).exists.choose (Set.projIcc a b hab t) := by
    rw [mdeSol_def, dite_eq_left_of_eq_true (eq_true ⟨hab, hh⟩)]
  rw [heq]; refine ⟨hdy.continuousOn_y, hh, fun t ht ↦ ?_, by simp [mdeSolDeriv_def],
    fun t ht ↦ by simp [mdeSolDeriv_def, not_le.mpr ht.1, heq]⟩
  dsimp only; rw [hdy.y_eq ht, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  congr 1; refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs ↦ ?_)
  simp only [mdeSolDeriv_def, not_le.mpr hs.1, ↓reduceIte, heq]
  exact hdy.dy_eq ⟨hs.1, hs.2.trans ht.2⟩
theorem continuousOn_mdeSol {a b : ℝ} (hab : a ≤ b) (μ : RadonSignedMeasure (Icc a b))
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume a b) (y₀ z₀ : ℝ) :
    ContinuousOn (mdeSol a b μ h y₀ z₀) (Icc a b) := (mdeSol_spec hab μ hh y₀ z₀).continuousOn_y
theorem eqOn_mdeSol_of_isMeasureDiffEqSol {a b : ℝ} (hab : a ≤ b)
    {μ : RadonSignedMeasure (Icc a b)} {h y dy : ℝ → ℝ} {y₀ z₀ : ℝ}
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    EqOn y (mdeSol a b μ h y₀ z₀) (Icc a b) := by
  classical
  let yc : C(Icc a b, ℝ) := ⟨fun x ↦ y x.val,
    hsol.continuousOn_y.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have h1 : ∃ dy', IsMeasureDiffEqSol a b μ h (fun t ↦ yc (Set.projIcc a b hab t)) dy' y₀ z₀ :=
    ⟨dy, hsol.congr (fun _ _ ↦ rfl) (fun s hs ↦ by simp [yc, Set.projIcc_of_mem hab hs])
      (fun _ _ ↦ rfl) hab⟩
  have h2 :=
    (existsUnique_isMeasureDiffEqSol hab μ hsol.intervalIntegrable_h y₀ z₀).exists.choose_spec
  have hce := (existsUnique_isMeasureDiffEqSol hab μ hsol.intervalIntegrable_h y₀ z₀).unique h1 h2
  intro t ht; rw [mdeSol_def, dite_eq_left_of_eq_true (eq_true ⟨hab, hsol.intervalIntegrable_h⟩)]
  simpa [yc, Set.projIcc_of_mem hab ht] using ContinuousMap.congr_fun hce ⟨t, ht⟩
theorem eqOn_mdeSolDeriv_of_isMeasureDiffEqSol {a b : ℝ} (hab : a ≤ b)
    {μ : RadonSignedMeasure (Icc a b)} {h y dy : ℝ → ℝ} {y₀ z₀ : ℝ}
    (hsol : IsMeasureDiffEqSol a b μ h y dy y₀ z₀) :
    EqOn dy (mdeSolDeriv a b μ h y₀ z₀) (Icc a b) := by
  have heq := eqOn_mdeSol_of_isMeasureDiffEqSol hab hsol; intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simp [hsol.dy_left, mdeSolDeriv_def]
  · simp [hsol.dy_eq ⟨hat, ht.2⟩, mdeSolDeriv_def, not_le.mpr hat, mdeIntegral_congr_Icc μ heq]
theorem mdeSol_add {a b : ℝ} (hab : a ≤ b) (μ : RadonSignedMeasure (Icc a b))
    {h₁ h₂ : ℝ → ℝ} (hh₁ : IntervalIntegrable h₁ volume a b)
    (hh₂ : IntervalIntegrable h₂ volume a b) (y₁₀ y₂₀ z₁₀ z₂₀ : ℝ) :
    EqOn (mdeSol a b μ (h₁ + h₂) (y₁₀ + y₂₀) (z₁₀ + z₂₀))
      (mdeSol a b μ h₁ y₁₀ z₁₀ + mdeSol a b μ h₂ y₂₀ z₂₀) (Icc a b) :=
  fun _ ht ↦ (eqOn_mdeSol_of_isMeasureDiffEqSol hab
    ((mdeSol_spec hab μ hh₁ y₁₀ z₁₀).add (mdeSol_spec hab μ hh₂ y₂₀ z₂₀)) ht).symm
theorem mdeSol_smul {a b : ℝ} (hab : a ≤ b) (μ : RadonSignedMeasure (Icc a b)) (c : ℝ)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume a b) (y₀ z₀ : ℝ) :
    EqOn (mdeSol a b μ (c • h) (c * y₀) (c * z₀)) (c • mdeSol a b μ h y₀ z₀) (Icc a b) :=
  fun _ ht ↦ (eqOn_mdeSol_of_isMeasureDiffEqSol hab ((mdeSol_spec hab μ hh y₀ z₀).smul c) ht).symm
private lemma mdeIntegral_eq_Icc_of_vanish {a b : ℝ} (μ : RadonSignedMeasure (Icc a b))
    {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (h0 : ∀ r ∈ Icc a b, r ∉ S → f r = 0) :
    mdeIntegral μ f S = mdeIntegral μ f (Icc a b) := by
  have hE : MeasurableSet {x : Icc a b | x.val ∈ S} := measurable_subtypeVal hS
  have huniv : {x : Icc a b | x.val ∈ Icc a b} = Set.univ := by ext x; simp
  rw [mdeIntegral_def, mdeIntegral_def, huniv, Measure.restrict_univ, Measure.restrict_univ,
    ← integral_indicator hE, ← integral_indicator hE]
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x ↦ ?_) <;> by_cases hx : x.val ∈ S
  · exact indicator_of_mem (show x ∈ {x : Icc a b | x.val ∈ S} from hx) _
  · dsimp only
    rw [indicator_of_notMem (show x ∉ {x : Icc a b | x.val ∈ S} from hx), h0 x.val x.property hx]
  · exact indicator_of_mem (show x ∈ {x : Icc a b | x.val ∈ S} from hx) _
  · dsimp only
    rw [indicator_of_notMem (show x ∉ {x : Icc a b | x.val ∈ S} from hx), h0 x.val x.property hx]
private lemma bielecki_bwd_zero {a b t₀ : ℝ} {μ : RadonSignedMeasure (Icc a b)}
    {y dy : ℝ → ℝ} {y₀ z₀ : ℝ} (hsol : IsMeasureDiffEqSol a b μ 0 y dy y₀ z₀)
    (ht₀ : t₀ ∈ Icc a b) (hy_t₀ : y t₀ = 0) (hdy_t₀ : dy t₀ = 0) :
    ∀ t ∈ Icc a t₀, y t = 0 := by
  let β : ℝ := 2 * (‖μ‖ + 1)
  let wb : C(Icc a t₀, ℝ) := ⟨fun x ↦ Real.exp (-β * (t₀ - x.val)) * y x.val,
    (Real.continuous_exp.comp (by fun_prop)).mul
      ((hsol.continuousOn_y.mono (Icc_subset_Icc_right ht₀.2)).comp_continuous
        continuous_subtypeVal fun x ↦ x.property)⟩
  have hwb_bd : ‖wb‖ ≤ (1 / 4 : ℝ) * ‖wb‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro t
    have hy_b : y t.val = -mdeIntegral μ (fun r ↦ (r - t.val) * y r) (Ioo t.val t₀) := by
      have hy_sub : y t.val = -∫ s in t.val..t₀, dy s := by
        have hs' := hsol.y_sub_eq (Icc_subset_Icc_right ht₀.2 t.property) ht₀
        rw [hy_t₀] at hs'; linarith
      have hcongr : ∫ s in t.val..t₀, dy s = ∫ s in t.val..t₀, mdeIntegral μ y (Ioo s t₀) := by
        rw [intervalIntegral.integral_of_le t.property.2,
          intervalIntegral.integral_of_le t.property.2,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun s hs ↦ ?_)
        have hsd := hsol.dy_sub_eq (t.property.1.trans_lt hs.1) ht₀.2 hs.2.le
        have h0 : ∫ r in s..t₀, (0 : ℝ → ℝ) r = 0 := by simp
        rw [hdy_t₀, h0, add_zero] at hsd
        have hsplit : mdeIntegral μ y (Ioc s t₀) =
            mdeIntegral μ y (Ioo s t₀) + mdeIntegral μ y {t₀} := by
          rw [← Ioo_union_right hs.2]; exact mdeIntegral_union_disjoint μ hsol.continuousOn_y _
            (measurableSet_singleton t₀) (disjoint_singleton_right.mpr fun hm ↦ hm.2.ne rfl)
        rw [hsplit, mdeIntegral_singleton, hy_t₀, zero_mul, add_zero] at hsd; linarith
      rw [hy_sub, hcongr, intervalIntegral_mdeIntegral_Ioo_bwd t.property.2 μ hsol.continuousOn_y]
    have hbd := bielecki_bound_set (norm_nonneg μ) le_rfl (-1) t₀ t.val measurableSet_Ioo
      (hsol.continuousOn_y.mono (Icc_subset_Icc_right ht₀.2))
      (fun r hr ↦ ⟨t.property.1.trans hr.2.1.le, hr.2.2.le⟩)
      (fun r hr ↦ Or.inr ⟨by linarith [hr.2.1],
        by rw [abs_of_nonneg (sub_nonneg.mpr hr.2.1.le)]; linarith⟩)
    dsimp only [wb, ContinuousMap.coe_mk] at hbd ⊢
    rw [Real.norm_eq_abs, hy_b, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
    simpa only [neg_mul, one_mul, neg_sub] using hbd
  have hwb0 : ‖wb‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  intro t ht; have hw0 : Real.exp (-β * (t₀ - t)) * y t = 0 := by
    have := wb.norm_coe_le_norm ⟨t, ht⟩; rw [hwb0, norm_le_zero_iff] at this; simpa [wb] using this
  exact (mul_eq_zero.mp hw0).resolve_left (Real.exp_pos _).ne'

/-- **Two-sided Cauchy uniqueness** from any `t₀ ∈ Icc a b`. -/
theorem eqOn_zero_of_isMeasureDiffEqSol_zero_at {a b t₀ : ℝ} (hab : a ≤ b)
    {μ : RadonSignedMeasure (Icc a b)} {y dy : ℝ → ℝ} {y₀ z₀ : ℝ}
    (hsol : IsMeasureDiffEqSol a b μ 0 y dy y₀ z₀) (ht₀ : t₀ ∈ Icc a b)
    (hy_t₀ : y t₀ = 0) (hdy_t₀ : dy t₀ = 0) :
    EqOn y 0 (Icc a b) ∧ EqOn dy 0 (Icc a b) ∧ y₀ = 0 ∧ z₀ = 0 := by
  have hy_all : EqOn y 0 (Icc a b) := by
    rcases ht₀.1.eq_or_lt with rfl | hat₀
    · have hy₀ : y₀ = 0 := by
        have h := hsol.y_eq (left_mem_Icc.mpr hab); rw [hy_t₀] at h; simpa using h.symm
      have hz₀ : z₀ = 0 := by simpa [hsol.dy_left] using hdy_t₀
      rw [hy₀, hz₀] at hsol
      exact fun t ht ↦ (eqOn_mdeSol_of_isMeasureDiffEqSol hab hsol ht).trans
        ((eqOn_mdeSol_of_isMeasureDiffEqSol hab (isMeasureDiffEqSol_zero a b μ) ht).symm)
    · let β : ℝ := 2 * (‖μ‖ + 1); let yf : ℝ → ℝ := fun s ↦ y (max s t₀)
      have hyf_c : ContinuousOn yf (Icc a b) := hsol.continuousOn_y.comp
        (continuous_id.max continuous_const).continuousOn
        fun s hs ↦ ⟨hs.1.trans (le_max_left _ _), max_le hs.2 ht₀.2⟩
      let wf : C(Icc a b, ℝ) := ⟨fun x ↦ Real.exp (-β * (x.val - a)) * yf x.val,
        (Real.continuous_exp.comp (by fun_prop)).mul
          (hyf_c.comp_continuous continuous_subtypeVal fun x ↦ x.property)⟩
      have hwf_bd : ‖wf‖ ≤ (1 / 4 : ℝ) * ‖wf‖ := by
        rw [ContinuousMap.norm_le _ (by positivity)]; intro t
        by_cases htt₀ : t.val ≤ t₀
        · simp [wf, yf, max_eq_right htt₀, hy_t₀]
        · have ht₀t : t₀ ≤ t.val := (lt_of_not_ge htt₀).le
          have hy_t : yf t.val =
              -mdeIntegral μ (fun r ↦ mdeGreenKernel t.val r * yf r) (Icc a b) := by
            have hy_eq : yf t.val = ∫ s in t₀..t.val, dy s := by
              have hs := hsol.y_sub_eq ht₀ t.property
              rw [hy_t₀, zero_add] at hs; simp [yf, max_eq_left ht₀t, hs]
            have hcongr : ∫ s in t₀..t.val, dy s =
                -∫ s in t₀..t.val, mdeIntegral μ yf (Ioc t₀ s) := by
              rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht₀t,
                intervalIntegral.integral_of_le ht₀t]
              refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs ↦ ?_)
              have hsd := hsol.dy_sub_eq hat₀ (hs.2.trans t.property.2) hs.1.le
              have h0 : ∫ r in t₀..s, (0 : ℝ → ℝ) r = 0 := by simp
              rw [hdy_t₀, zero_sub, h0, add_zero] at hsd; rw [hsd]; congr 1
              exact mdeIntegral_congr_fun μ measurableSet_Ioc
                fun r hr ↦ by simp [yf, max_eq_left hr.2.1.le]
            rw [hy_eq, hcongr, intervalIntegral_mdeIntegral_Ioc_fwd ht₀t μ hyf_c]; congr 1
            refine mdeIntegral_eq_Icc_of_vanish μ measurableSet_Ioc fun r _ hr ↦ ?_
            rcases le_or_gt r t₀ with hle | hgt
            · simp [yf, max_eq_right hle, hy_t₀]
            · simp [mdeGreenKernel_of_le (not_le.mp (fun h ↦ hr ⟨hgt, h⟩)).le]
          dsimp only [wf, ContinuousMap.coe_mk]
          rw [Real.norm_eq_abs, hy_t, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
          exact bielecki_mdeIntegral_le (norm_nonneg μ) le_rfl hyf_c t.val
      have hwf0 : ‖wf‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      intro t ht; by_cases htt₀ : t ≤ t₀
      · exact bielecki_bwd_zero hsol ht₀ hy_t₀ hdy_t₀ t ⟨ht.1, htt₀⟩
      · have hw0 : Real.exp (-β * (t - a)) * y t = 0 := by
          have := wf.norm_coe_le_norm ⟨t, ht⟩; rw [hwf0, norm_le_zero_iff] at this
          simpa [wf, yf, max_eq_left (lt_of_not_ge htt₀).le] using this
        exact (mul_eq_zero.mp hw0).resolve_left (Real.exp_pos _).ne'
  have hy₀ : y₀ = 0 := by
    have h := hsol.y_eq (left_mem_Icc.mpr hab)
    rw [hy_all (left_mem_Icc.mpr hab), Pi.zero_apply, intervalIntegral.integral_same, add_zero] at h
    exact h.symm
  have hdy_all_Ioc : ∀ t ∈ Ioc a b, dy t = z₀ := fun t ht ↦ by
    rw [hsol.dy_eq ht, mdeIntegral_congr_Icc μ hy_all, mdeIntegral_zero_fun]; simp
  have hz₀ : z₀ = 0 := by
    rcases ht₀.1.eq_or_lt with rfl | hat₀
    · simpa [hsol.dy_left] using hdy_t₀
    · simpa [hdy_all_Ioc t₀ ⟨hat₀, ht₀.2⟩] using hdy_t₀
  refine ⟨hy_all, fun t ht ↦ ?_, hy₀, hz₀⟩
  rcases ht.1.eq_or_lt with rfl | hat
  · rw [hsol.dy_left, hz₀]; rfl
  · rw [hdy_all_Ioc t ⟨hat, ht.2⟩, hz₀]; rfl
theorem eqOn_of_isMeasureDiffEqSol_eq_at {a b t₀ : ℝ} (hab : a ≤ b)
    {μ : RadonSignedMeasure (Icc a b)} {h y₁ y₂ dy₁ dy₂ : ℝ → ℝ} {y₁₀ y₂₀ z₁₀ z₂₀ : ℝ}
    (hsol₁ : IsMeasureDiffEqSol a b μ h y₁ dy₁ y₁₀ z₁₀)
    (hsol₂ : IsMeasureDiffEqSol a b μ h y₂ dy₂ y₂₀ z₂₀) (ht₀ : t₀ ∈ Icc a b)
    (hy : y₁ t₀ = y₂ t₀) (hdy : dy₁ t₀ = dy₂ t₀) :
    EqOn y₁ y₂ (Icc a b) ∧ EqOn dy₁ dy₂ (Icc a b) ∧ y₁₀ = y₂₀ ∧ z₁₀ = z₂₀ := by
  have hdiff := (hsol₁.sub hsol₂).congr (fun _ _ ↦ sub_self _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hab
  obtain ⟨hy0, hdy0, hy00, hz00⟩ := eqOn_zero_of_isMeasureDiffEqSol_zero_at hab hdiff ht₀
    (sub_eq_zero.mpr hy) (sub_eq_zero.mpr hdy)
  exact ⟨fun t ht ↦ sub_eq_zero.mp (hy0 ht), fun t ht ↦ sub_eq_zero.mp (hdy0 ht),
    sub_eq_zero.mp hy00, sub_eq_zero.mp hz00⟩

end VolterraAndWellPosedness

/-! ### 5. Weak* continuous dependence -/

section WeakStarDependence

private lemma tendsto_mdeIntegral_greenKernel_unif {a b M Cy : ℝ} (hM : 0 ≤ M) (hCy : 0 ≤ Cy)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (hμ_bd : ∀ n, ‖μ n‖ ≤ M) (hμ₀_bd : ‖μ₀‖ ≤ M) {y_sol : ℝ → ℝ}
    (hy_sol_c : ContinuousOn y_sol (Icc a b)) (hCy_bd : ∀ t ∈ Icc a b, |y_sol t| ≤ Cy)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      |mdeIntegral (μ n) (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b) -
        mdeIntegral μ₀ (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b)| < η := by
  let δ : ℝ := η / (3 * (Cy * M + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : ℝ ↦ Metric.ball t δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hF_ev : ∀ᶠ n in atTop, ∀ t ∈ F,
      |mdeIntegral (μ n) (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b) -
        mdeIntegral μ₀ (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b)| < η / 3 := by
    rw [eventually_all_finset]; intro t _
    let g_t : C(Icc a b, ℝ) := ⟨fun x ↦ mdeGreenKernel t x.val * y_sol x.val,
      ((continuous_const.sub continuous_subtypeVal).max continuous_const).mul
        (hy_sol_c.comp_continuous continuous_subtypeVal fun x ↦ x.property)⟩
    have h_eq (ν : RadonSignedMeasure (Icc a b)) : mdeIntegral ν
        (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b) = signedRieszMarkovEquiv.symm ν g_t := by
      rw [signedRieszMarkovEquiv_symm_apply]
      exact mdeIntegral_toContinuousMapDual ν g_t fun _ ↦ rfl
    have h_ev :=
      (tendsto_toWeakDualIcc_iff.mp hμ g_t).sub_const (signedRieszMarkovEquiv.symm μ₀ g_t)
    rw [sub_self] at h_ev
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_ev (η / 3) (by positivity)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [h_eq, Real.dist_eq] using hN n hn⟩
  filter_upwards [hF_ev] with n hFn t ht
  obtain ⟨tᵢ, htᵢ_F, htᵢ_d⟩ := by simpa only [mem_iUnion, Metric.mem_ball] using hF ht
  have h_lip (ν : RadonSignedMeasure (Icc a b)) (hν : ‖ν‖ ≤ M) :
      |mdeIntegral ν (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b) -
        mdeIntegral ν (fun s ↦ mdeGreenKernel tᵢ s * y_sol s) (Icc a b)| < η / 3 := by
    have hk (u : ℝ) : ContinuousOn (fun s ↦ mdeGreenKernel u s) (Icc a b) :=
      ((continuous_const.sub continuous_id).max continuous_const).continuousOn
    rw [mdeIntegral_sub_mul ν (hk t) (hk tᵢ) hy_sol_c hy_sol_c
      (fun s ↦ (mdeGreenKernel t s - mdeGreenKernel tᵢ s) * y_sol s) (fun s _ ↦ by ring)]
    have hbd : ∀ s ∈ Icc a b ∩ Icc a b,
        |(mdeGreenKernel t s - mdeGreenKernel tᵢ s) * y_sol s| ≤ |t - tᵢ| * Cy := fun s hs ↦ by
      rw [abs_mul]; exact mul_le_mul (abs_mdeGreenKernel_sub_le t tᵢ s) (hCy_bd s hs.1)
        (abs_nonneg _) (abs_nonneg _)
    have hle := (abs_mdeIntegral_le_of_bound ν measurableSet_Icc
      (mul_nonneg (abs_nonneg _) hCy) hbd).trans
      (mul_le_mul_of_nonneg_left hν (mul_nonneg (abs_nonneg _) hCy))
    rw [Real.dist_eq] at htᵢ_d
    have hmul : |t - tᵢ| * Cy * M ≤ δ * (Cy * M) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right htᵢ_d.le (mul_nonneg hCy hM)
    exact hle.trans_lt (hmul.trans_lt ((mul_lt_mul_of_pos_left (lt_add_one _) hδ).trans_eq
      (by dsimp only [δ]; field_simp)))
  have h1 := h_lip (μ n) (hμ_bd n); have h2 := hFn tᵢ htᵢ_F; have h3 := h_lip μ₀ hμ₀_bd
  rw [abs_sub_comm] at h3; linarith [abs_sub_le
    (mdeIntegral (μ n) (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b))
    (mdeIntegral (μ n) (fun s ↦ mdeGreenKernel tᵢ s * y_sol s) (Icc a b))
    (mdeIntegral μ₀ (fun s ↦ mdeGreenKernel tᵢ s * y_sol s) (Icc a b)),
    abs_sub_le (mdeIntegral (μ n) (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b))
      (mdeIntegral μ₀ (fun s ↦ mdeGreenKernel tᵢ s * y_sol s) (Icc a b))
      (mdeIntegral μ₀ (fun s ↦ mdeGreenKernel t s * y_sol s) (Icc a b))]
private lemma weakStar_forcing_bound {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IntervalIntegrable g₁ volume a b)
    (hg₂ : IntervalIntegrable g₂ volume a b) :
    |∫ s in a..u, (u - s) * (g₁ s - g₂ s)| ≤ (b - a) * ∫ s in a..b, |g₁ s - g₂ s| := by
  have hc : ContinuousOn (fun s : ℝ ↦ u - s) (uIcc a u) := continuousOn_const.sub continuousOn_id
  have h_abs := (intervalIntegral.abs_integral_le_integral_abs hau).trans
    (intervalIntegral.integral_mono_on hau
      (ii_mono (hg₁.sub hg₂) le_rfl hau hub |>.continuousOn_mul hc).abs
      ((ii_mono (hg₁.sub hg₂).abs le_rfl hau hub).const_mul (b - a)) fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_mul_of_nonneg_right (by linarith [hs.1, hub]) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h_abs
  exact h_abs.trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl hau hub
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hg₁.sub hg₂).abs)
    (sub_nonneg.mpr (hau.trans hub)))

/-- **Weak* continuous dependence**. -/
theorem tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc {a b : ℝ} (hab : a ≤ b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    {h_n : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {y₀_n z₀_n : ℕ → ℝ} {y₀ z₀ : ℝ}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (hy₀ : Tendsto y₀_n atTop (𝓝 y₀)) (hz₀ : Tendsto z₀_n atTop (𝓝 z₀))
    (hh_n : ∀ n, IntervalIntegrable (h_n n) volume a b) (hh : IntervalIntegrable h volume a b)
    (hh_L1 : Tendsto (fun n ↦ ∫ s in a..b, |h_n n s - h s|) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n ↦ mdeSol a b (μ n) (h_n n) (y₀_n n) (z₀_n n))
      (mdeSol a b μ₀ h y₀ z₀) atTop (Icc a b) := by
  obtain ⟨M₀, hM₀⟩ := norm_le_of_tendsto_weakDualIcc hμ
  let M : ℝ := max M₀ ‖μ₀‖; have hM : 0 ≤ M := (norm_nonneg μ₀).trans (le_max_right _ _)
  let β : ℝ := 2 * (M + 1); have hβ : 0 < β := by positivity
  let y_sol := mdeSol a b μ₀ h y₀ z₀
  let y_n (n : ℕ) := mdeSol a b (μ n) (h_n n) (y₀_n n) (z₀_n n)
  have hy_sol_c := continuousOn_mdeSol hab μ₀ hh y₀ z₀; obtain ⟨Cy, hCy0, hCy⟩ := mde_bound hy_sol_c
  have hvol_sol := ((isMeasureDiffEqSol_iff_volterra hab μ₀ h _ _ y₀ z₀).mp
    (mdeSol_spec hab μ₀ hh y₀ z₀)).2.2.2.2
  have hvol_n (n : ℕ) := ((isMeasureDiffEqSol_iff_volterra hab (μ n) (h_n n) _ _ (y₀_n n)
    (z₀_n n)).mp (mdeSol_spec hab (μ n) (hh_n n) (y₀_n n) (z₀_n n))).2.2.2.2
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let η : ℝ := ε / (12 * Real.exp (β * (b - a))); have hη : 0 < η := by positivity
  have hF_ev := tendsto_mdeIntegral_greenKernel_unif hM hCy0 hμ
    (fun n ↦ (hM₀ n).trans (le_max_left _ _)) (le_max_right _ _) hy_sol_c hCy hη
  have hA_ev : ∀ᶠ n in atTop, |y₀_n n - y₀| + |z₀_n n - z₀| * (b - a) < η := by
    have h1 : Tendsto (fun n ↦ |y₀_n n - y₀|) atTop (𝓝 0) :=
      by simpa [Real.norm_eq_abs] using (hy₀.sub_const y₀).norm
    have h2 : Tendsto (fun n ↦ |z₀_n n - z₀| * (b - a)) atTop (𝓝 0) :=
      by simpa [Real.norm_eq_abs] using ((hz₀.sub_const z₀).norm).mul_const (b - a)
    exact tendsto_lt_of_tendsto_zero (by simpa using h1.add h2)
      (fun n ↦ add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hab))) hη
  have hB_ev : ∀ᶠ n in atTop, (b - a) * ∫ s in a..b, |h_n n s - h s| < η :=
    tendsto_lt_of_tendsto_zero (by simpa using hh_L1.const_mul (b - a))
      (fun n ↦ mul_nonneg (sub_nonneg.mpr hab)
        (intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ abs_nonneg _)) hη
  filter_upwards [hF_ev, hA_ev, hB_ev] with n hFn hAn hBn t ht
  have he_c : ContinuousOn (fun s ↦ y_n n s - y_sol s) (Icc a b) :=
    (continuousOn_mdeSol hab (μ n) (hh_n n) (y₀_n n) (z₀_n n)).sub hy_sol_c
  let wn : C(Icc a b, ℝ) := ⟨fun x ↦ Real.exp (-β * (x.val - a)) * (y_n n x.val - y_sol x.val),
    (Real.continuous_exp.comp (by fun_prop)).mul
      (he_c.comp_continuous continuous_subtypeVal fun x ↦ x.property)⟩
  have hwn_bd : ‖wn‖ ≤ (4 / 3 : ℝ) * (3 * η) := by
    have hpt : ∀ u : Icc a b, ‖wn u‖ ≤ 3 * η + (1 / 4 : ℝ) * ‖wn‖ := fun u ↦ by
      have hk : ContinuousOn (fun s ↦ mdeGreenKernel u.val s) (Icc a b) :=
        ((continuous_const.sub continuous_id).max continuous_const).continuousOn
      have hm1 := mdeIntegral_sub_mul (μ n) hk hk
        (continuousOn_mdeSol hab (μ n) (hh_n n) (y₀_n n) (z₀_n n)) hy_sol_c
        (fun s ↦ mdeGreenKernel u.val s * (y_n n s - y_sol s)) (fun s _ ↦ by ring)
      have hc_lin : ContinuousOn (fun s : ℝ ↦ u.val - s) (uIcc a b) :=
        continuousOn_const.sub continuousOn_id
      have hi_sub : ∫ s in a..u.val, (u.val - s) * (h_n n s - h s) =
          (∫ s in a..u.val, (u.val - s) * h_n n s) - ∫ s in a..u.val, (u.val - s) * h s := by
        rw [← intervalIntegral.integral_sub
          (ii_mono ((hh_n n).continuousOn_mul hc_lin) le_rfl u.property.1 u.property.2)
          (ii_mono (hh.continuousOn_mul hc_lin) le_rfl u.property.1 u.property.2)]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hvn := hvol_n n u.val u.property; have hvs := hvol_sol u.val u.property
      change y_n n u.val = _ at hvn; change y_sol u.val = _ at hvs
      change mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * y_n n s) (Icc a b) -
        mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * y_sol s) (Icc a b) =
        mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * (y_n n s - y_sol s)) (Icc a b) at hm1
      have hvol_diff : y_n n u.val - y_sol u.val = ((y₀_n n - y₀) + (z₀_n n - z₀) * (u.val - a)) -
          mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * (y_n n s - y_sol s)) (Icc a b) -
          (mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * y_sol s) (Icc a b) -
            mdeIntegral μ₀ (fun s ↦ mdeGreenKernel u.val s * y_sol s) (Icc a b)) +
          ∫ s in a..u.val, (u.val - s) * (h_n n s - h s) := by rw [← hm1, hi_sub, hvn, hvs]; ring
      have h_exp_le : Real.exp (-β * (u.val - a)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sub_nonneg.mpr u.property.1))
      have hT1 : |(y₀_n n - y₀) + (z₀_n n - z₀) * (u.val - a)| < η := by
        have := abs_add_le (y₀_n n - y₀) ((z₀_n n - z₀) * (u.val - a))
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.1)] at this
        exact this.trans_lt
          (by nlinarith [abs_nonneg (z₀_n n - z₀), sub_le_sub_right u.property.2 a])
      have hT2 := (weakStar_forcing_bound u.property.1 u.property.2 (hh_n n) hh).trans_lt hBn
      have hT4 := bielecki_mdeIntegral_le hM ((hM₀ n).trans (le_max_left _ _)) he_c u.val
      dsimp only at hT4; dsimp only [wn, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h_tri : |y_n n u.val - y_sol u.val| ≤ |(y₀_n n - y₀) + (z₀_n n - z₀) * (u.val - a)| +
          |mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * (y_n n s - y_sol s)) (Icc a b)| +
          |mdeIntegral (μ n) (fun s ↦ mdeGreenKernel u.val s * y_sol s) (Icc a b) -
            mdeIntegral μ₀ (fun s ↦ mdeGreenKernel u.val s * y_sol s) (Icc a b)| +
          |∫ s in a..u.val, (u.val - s) * (h_n n s - h s)| := by
        rw [hvol_diff]; exact (abs_add_le _ _).trans
          (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      have h_mul := mul_le_mul_of_nonneg_left h_tri (Real.exp_pos (-β * (u.val - a))).le
      simp only [mul_add] at h_mul
      linarith [(mul_le_mul h_exp_le hT1.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _),
        (mul_le_mul h_exp_le (hFn u.val u.property).le (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _),
        (mul_le_mul h_exp_le hT2.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)]
    linarith [(ContinuousMap.norm_le _ (by positivity)).mpr hpt]
  have hwn_t := wn.norm_coe_le_norm ⟨t, ht⟩
  simp only [wn, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)] at hwn_t
  rw [Real.dist_eq, abs_sub_comm]
  calc |y_n n t - y_sol t| = Real.exp (β * (t - a)) * (Real.exp (-β * (t - a)) *
          |y_n n t - y_sol t|) := by rw [← mul_assoc, exp_mul_cancel, one_mul]
    _ ≤ Real.exp (β * (b - a)) * ‖wn‖ :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hβ.le))
          hwn_t (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Real.exp_pos _).le
    _ ≤ Real.exp (β * (b - a)) * ((4 / 3 : ℝ) * (3 * η)) :=
        mul_le_mul_of_nonneg_left hwn_bd (Real.exp_pos _).le
    _ = ε / 3 := by dsimp [η]; field_simp; norm_num
    _ < ε := by linarith

end WeakStarDependence

/-! ### 6. Non-vacuity and sharpness witnesses on `[0, 1]` -/

section Witnesses

/-- Pure-point Dirac witness `(2 : ℝ) • dirac (1 / 2)` on `[0, 1]`: `y(t) = min t (1 / 2)`. -/
theorem mdeSol_dirac_half_witness :
    let p₁₂ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let μ : RadonSignedMeasure (Icc (0 : ℝ) 1) := (2 : ℝ) • RadonSignedMeasure.dirac p₁₂
    let y : ℝ → ℝ := fun t ↦ min t (1 / 2)
    (∀ t ∈ Icc (0 : ℝ) 1, mdeSol 0 1 μ 0 0 1 t = y t) ∧
      HasDerivWithinAt y 1 (Iic (1 / 2)) (1 / 2) ∧
      HasDerivWithinAt y 0 (Ici (1 / 2)) (1 / 2) ∧
      (0 : ℝ) - 1 = -2 * y (1 / 2) ∧ ¬DifferentiableAt ℝ y (1 / 2) := by
  intro p₁₂ μ y; let dy : ℝ → ℝ := Set.indicator (Iio (1 / 2)) 1
  have hdy_ii (a' b' : ℝ) : IntervalIntegrable dy volume a' b' :=
    ⟨((intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Iio),
      ((intervalIntegrable_const (c := (1 : ℝ))).2.indicator measurableSet_Iio)⟩
  have hdy_oo (u v c : ℝ) (huv : u ≤ v) (hc : ∀ s ∈ Ioo u v, dy s = c) :
      ∫ s in u..v, dy s = c * (v - u) := by
    rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hc, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsol : IsMeasureDiffEqSol 0 1 μ 0 y dy 0 1 := by
    refine ⟨(continuous_id.min continuous_const).continuousOn, IntervalIntegrable.zero,
      fun t ht ↦ ?_, by norm_num [dy, Set.indicator_apply], fun t ht ↦ ?_⟩
    · by_cases ht12 : t ≤ 1 / 2
      · dsimp only [y]; rw [zero_add, hdy_oo 0 t 1 ht.1 fun s hs ↦ by
          simp only [dy, Set.indicator_of_mem (Set.mem_Iio.mpr (hs.2.trans_le ht12)), Pi.one_apply],
          one_mul, sub_zero, min_eq_left ht12]
      · have hgt : 1 / 2 < t := lt_of_not_ge ht12
        have hL := hdy_oo 0 (1 / 2) 1 (by norm_num) fun s hs ↦ by
          simp only [dy, Set.indicator_of_mem (Set.mem_Iio.mpr hs.2), Pi.one_apply]
        have hR := hdy_oo (1 / 2) t 0 hgt.le fun s hs ↦ by
          simp only [dy, Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hs.1.le))]
        dsimp only [y]; rw [zero_add, ← intervalIntegral.integral_add_adjacent_intervals
          (hdy_ii 0 (1 / 2)) (hdy_ii (1 / 2) t), hL, hR]; norm_num [min_eq_right hgt.le]
    · dsimp only [μ, dy]; by_cases ht12 : t < 1 / 2
      · have hnot : p₁₂.val ∉ Icc (0 : ℝ) t := fun hm ↦ ht12.not_ge hm.2
        rw [mdeIntegral_smul, mdeIntegral_dirac_of_notMem p₁₂ _ hnot,
          Set.indicator_of_mem (Set.mem_Iio.mpr ht12)]; simp
      · have hmem : p₁₂.val ∈ Icc (0 : ℝ) t := ⟨by norm_num [p₁₂], not_lt.mp ht12⟩
        rw [mdeIntegral_smul, mdeIntegral_dirac_of_mem p₁₂ _ hmem,
          Set.indicator_of_notMem (Set.mem_Iio.not.mpr ht12)]; simp [y, p₁₂]
  have hy_eq := eqOn_mdeSol_of_isMeasureDiffEqSol zero_le_one hsol
  have hL : HasDerivWithinAt y 1 (Iic (1 / 2)) (1 / 2) :=
    ((hasDerivAt_id _).hasDerivWithinAt).congr (fun t ht ↦ min_eq_left ht) (by simp [y])
  have hR : HasDerivWithinAt y 0 (Ici (1 / 2)) (1 / 2) :=
    ((hasDerivAt_const _ _).hasDerivWithinAt).congr (fun t ht ↦ min_eq_right ht) (by simp [y])
  refine ⟨fun t ht ↦ (hy_eq ht).symm, hL, hR, by norm_num [y], fun hd ↦ ?_⟩
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hL)
  have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hR)
  simp at h1 h2; linarith
/-- Lebesgue harmonic oscillator witness `(π²) • lebesgueIcc 0 1` on `[0, 1]`: `y(t) = sin (π t)`.
-/
theorem mdeSol_lebesgue_sine_witness :
    let μ : RadonSignedMeasure (Icc (0 : ℝ) 1) := (Real.pi ^ 2) • lebesgueIcc 0 1
    ∀ t ∈ Icc (0 : ℝ) 1, mdeSol 0 1 μ 0 0 Real.pi t = Real.sin (Real.pi * t) := by
  intro μ t ht; let y : ℝ → ℝ := fun s ↦ Real.sin (Real.pi * s)
  let dy : ℝ → ℝ := fun s ↦ Real.pi * Real.cos (Real.pi * s)
  have hq : IntegrableOn (fun _ : ℝ ↦ Real.pi ^ 2) (Icc (0 : ℝ) 1) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hμ_eq : μ = radonSignedMeasureOfIntegrable hq := by
    ext s hs; change ((Real.pi ^ 2 • lebesgueIcc 0 1) s) = (radonSignedMeasureOfIntegrable hq) s
    rw [RadonSignedMeasure.smul_apply, lebesgueIcc_def,
      radonSignedMeasureOfIntegrable_apply _ hs, radonSignedMeasureOfIntegrable_apply hq hs,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; ring
  have hy_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (dy s) (Icc (0 : ℝ) 1) s := fun s _ ↦ by
    simpa [y, dy, mul_comm] using ((hasDerivAt_id s).const_mul Real.pi).sin.hasDerivWithinAt
  have hdy_c : ContinuousOn dy (Icc (0 : ℝ) 1) := (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hdy_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt dy (0 - Real.pi ^ 2 * y s) s := fun s _ ↦ by
    have hd := (((hasDerivAt_id s).const_mul Real.pi).cos).const_mul Real.pi
    have hfun : (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) = dy := rfl
    have heq : 0 - Real.pi ^ 2 * y s = Real.pi * (-Real.sin (Real.pi * s) * Real.pi) := by
      simp [y]; ring
    rw [heq, ← hfun]; simpa [mul_comm] using hd
  have hsol := isMeasureDiffEqSol_of_classical zero_le_one hq IntervalIntegrable.zero
    hy_d hdy_c hdy_d
  simp only [y, dy, mul_zero, Real.sin_zero, Real.cos_zero, mul_one] at hsol
  rw [← hμ_eq] at hsol; exact (eqOn_mdeSol_of_isMeasureDiffEqSol zero_le_one hsol ht).symm

end Witnesses

end ODE

end
