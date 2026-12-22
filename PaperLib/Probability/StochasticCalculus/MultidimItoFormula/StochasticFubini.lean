module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Deterministic-Kernel Stochastic Fubini Theorem and Moment Bounds on `(a, b]`

This leaf module proves the deterministic-kernel stochastic Fubini theorem on `(a, b]`, its `w ≡ 1`
integration-by-parts specialization, and unconditional / `ℱ a`-conditional second- and fourth-moment
bounds for integrated Brownian Itô increments in one and finite dimensions:

1. **Integration by parts (`w ≡ 1`)**:
   `∫ s in Ioc a b, (I(H)_s - I(H)_a) ∂nnvolume =ᵐ[P] I(1_{(a, b]} · (b - ·) · H)_b`.
2. **Weighted deterministic-kernel stochastic Fubini**:
   `∫ s in Ioc a b, w s * (I(H)_s - I(H)_a) ∂nnvolume =ᵐ[P] I((1_{(a, b]} · ∫_{(·, b]} w) * H)_b`.
3. **`L²`/`L¹`/`L⁴` integrability and unconditional / `ℱ a`-conditional moment bounds on `(a, b]`**.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`:
  `integral_Ioc_itoIntegral_sub_ae_eq`, `weighted_stochastic_fubini_Ioc_ae_eq`,
  `memLp_two_integral_Ioc_mul_itoIntegral_sub`, `integrable_integral_Ioc_mul_itoIntegral_sub`,
  `memLp_two_integral_Ioc_itoIntegral_sub`, `integrable_integral_Ioc_itoIntegral_sub`,
  `integral_sq_integral_Ioc_itoIntegral_sub_le`, `condExp_sq_integral_Ioc_itoIntegral_sub_ae_le`,
  `memLp_four_integral_Ioc_itoIntegral_sub`, `integral_pow_four_integral_Ioc_itoIntegral_sub_le`,
  `condExp_pow_four_integral_Ioc_itoIntegral_sub_ae_le`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian`:
  `integral_Ioc_indepMultiIto_sub_ae_eq`, `weighted_multi_stochastic_fubini_Ioc_ae_eq`,
  `memLp_two_integral_Ioc_mul_indepMultiIto_sub`,
  `integrable_integral_Ioc_mul_indepMultiIto_sub`,
  `memLp_two_integral_Ioc_indepMultiIto_sub`, `integrable_integral_Ioc_indepMultiIto_sub`,
  `integral_sq_integral_Ioc_indepMultiIto_sub_le`,
  `condExp_sq_integral_Ioc_indepMultiIto_sub_ae_le`,
  `memLp_four_integral_Ioc_indepMultiIto_sub`,
  `integral_pow_four_integral_Ioc_indepMultiIto_sub_le`,
  `condExp_pow_four_integral_Ioc_indepMultiIto_sub_ae_le`.

## References

* Chiara Amorino, Jacek Malecki, Radomyra Shevchenko, *Drift parameter estimation for
  interacting particle systems with singular repulsion*, arXiv:2610.20090 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Integration by parts on `(a, b]` -/

section IntegrationByPartsIoc

private lemma fin_sum_sub {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (f j.succ - f j.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := ih (fun j ↦ f j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [Fin.sum_univ_castSucc, h, Fin.succ_last]
    ring

private lemma abel_sum_right_fin {N : ℕ} (t M : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (t k.succ - t k.castSucc) * (M k.succ - M 0) =
      ∑ j : Fin N, (t (Fin.last N) - t j.castSucc) * (M j.succ - M j.castSucc) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun j ↦ t j.castSucc) (fun j ↦ M j.castSucc)
    have htel := fin_sum_sub (fun j : Fin (N + 1) ↦ M j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hprev htel
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hprev, show
      ∑ j : Fin N, (t (Fin.last (N + 1)) - t j.castSucc.castSucc) *
          (M j.castSucc.succ - M j.castSucc.castSucc) =
        ∑ j : Fin N, (t (Fin.last N).castSucc - t j.castSucc.castSucc) *
          (M j.castSucc.succ - M j.castSucc.castSucc) +
        (t (Fin.last (N + 1)) - t (Fin.last N).castSucc) * (M (Fin.last N).castSucc - M 0) by
      rw [← htel, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, Fin.succ_last]; ring

private def dyadicIocGrid (a b : ℝ≥0) (n : ℕ) (j : Fin (2 ^ n + 1)) : ℝ≥0 :=
  a + (j : ℝ≥0) * (b - a) / 2 ^ n

private lemma dyadicIocGrid_mono (a b : ℝ≥0) (n : ℕ) : Monotone (dyadicIocGrid a b n) :=
  fun _ _ hij ↦ add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le) a

private lemma dyadicIocGrid_zero (a b : ℝ≥0) (n : ℕ) : dyadicIocGrid a b n 0 = a := by
  simp [dyadicIocGrid]

private lemma dyadicIocGrid_last {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    dyadicIocGrid a b n (Fin.last (2 ^ n)) = b := by
  simp only [dyadicIocGrid, Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ _ (by positivity : ((2 : ℝ≥0) ^ n) ≠ 0), add_tsub_cancel_of_le hab]

private lemma dyadicIocGrid_mem_Icc {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) (j : Fin (2 ^ n + 1)) :
    dyadicIocGrid a b n j ∈ Icc a b :=
  ⟨(dyadicIocGrid_zero a b n).symm.trans_le (dyadicIocGrid_mono a b n (Fin.zero_le j)),
   (dyadicIocGrid_mono a b n (Fin.le_last j)).trans_eq (dyadicIocGrid_last hab n)⟩

private lemma exists_unique_dyadicIocGrid {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) {s : ℝ≥0}
    (hs : s ∈ Ioc a b) :
    ∃! j : Fin (2 ^ n), s ∈ Ioc (dyadicIocGrid a b n j.castSucc) (dyadicIocGrid a b n j.succ) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (2 ^ n),
      s ∈ Ioc (dyadicIocGrid a b n j.castSucc) (dyadicIocGrid a b n j.succ) := by
    by_contra hnone; push Not at hnone
    have hlt : ∀ k : Fin (2 ^ n + 1), dyadicIocGrid a b n k < s := Fin.induction
      (by simpa [dyadicIocGrid_zero] using hs.1)
      (fun j ih ↦ lt_of_not_ge fun hge ↦ hnone j ⟨ih, hge⟩)
    exact not_lt_of_ge hs.2 (by simpa [dyadicIocGrid_last hab] using hlt (Fin.last (2 ^ n)))
  refine ⟨j₀, hj₀, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hj.2.trans (dyadicIocGrid_mono a b n (Fin.succ_le_castSucc_iff.mpr hlt))).not_gt hj₀.1
  · exact (hj₀.2.trans (dyadicIocGrid_mono a b n (Fin.succ_le_castSucc_iff.mpr hgt))).not_gt hj.1

private lemma dyadicIocGrid_step_coe {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) (j : Fin (2 ^ n)) :
    (dyadicIocGrid a b n j.succ : ℝ) - (dyadicIocGrid a b n j.castSucc : ℝ) =
      ((b : ℝ) - (a : ℝ)) / (2 : ℝ) ^ n := by
  simp only [dyadicIocGrid, Fin.val_succ, Fin.val_castSucc, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub hab, NNReal.coe_pow, NNReal.coe_ofNat,
    Nat.cast_add, Nat.cast_one, NNReal.coe_one]; field_simp; ring

private lemma tendsto_dyadic_mesh (a b : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((b : ℝ) - (a : ℝ)) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa [one_div_pow, div_eq_mul_inv] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ((b : ℝ) - (a : ℝ))

private lemma tendsto_rightRiemannSum_Ioc {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ ∑ k : Fin (2 ^ n),
        ((dyadicIocGrid a b n k.succ : ℝ) - (dyadicIocGrid a b n k.castSucc : ℝ)) *
          g (dyadicIocGrid a b n k.succ))
      atTop (𝓝 (∫ s in Ioc a b, g s ∂nnvolume)) := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let step (n : ℕ) (s : ℝ≥0) : ℝ := ∑ k : Fin (2 ^ n),
    (Ioc (dyadicIocGrid a b n k.castSucc) (dyadicIocGrid a b n k.succ)).indicator
      (fun _ ↦ g (dyadicIocGrid a b n k.succ)) s
  have hsum_eq (n : ℕ) : ∑ k : Fin (2 ^ n),
        ((dyadicIocGrid a b n k.succ : ℝ) - (dyadicIocGrid a b n k.castSucc : ℝ)) *
          g (dyadicIocGrid a b n k.succ) = ∫ s in Ioc a b, step n s ∂nnvolume := by
    dsimp only [step]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.indicator (integrable_const _) measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc
        (dyadicIocGrid_mem_Icc hab n k.castSucc).1 (dyadicIocGrid_mem_Icc hab n k.succ).2),
      setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (dyadicIocGrid_mono a b n (Fin.castSucc_le_succ k))]
  simp_rw [hsum_eq]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
      aestronglyMeasurable_const.indicator measurableSet_Ioc)
    (integrable_const C) (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  · obtain ⟨j₀, hj₀, huniq⟩ := exists_unique_dyadicIocGrid hab n hs; dsimp only [step]
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem (fun hj ↦ hne (huniq j hj)) _)
      (fun hc ↦ absurd (Finset.mem_univ j₀) hc), indicator_of_mem hj₀]
    exact hC _ (dyadicIocGrid_mem_Icc hab n j₀.succ)
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hg_at⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := s)) ε hε
    filter_upwards [(tendsto_dyadic_mesh a b).eventually (Iio_mem_nhds hη)] with n hn
    obtain ⟨j₀, hj₀, huniq⟩ := exists_unique_dyadicIocGrid hab n hs; dsimp only [step]
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem (fun hj ↦ hne (huniq j hj)) _)
      (fun hc ↦ absurd (Finset.mem_univ j₀) hc), indicator_of_mem hj₀]
    refine hg_at ?_
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hj₀.2))]
    exact ((sub_le_sub_left (NNReal.coe_le_coe.mpr hj₀.1.le) _).trans_eq
      (dyadicIocGrid_step_coe hab n j₀)).trans_lt hn

private lemma brownianIntegrable_ite_Ioc_mul_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) {a b : ℝ≥0} (hab : a ≤ b) :
    BrownianIntegrable ℱ P
      (fun u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H u ω) := by
  have hw : IsStronglyPredictable ℱ
      (fun u (_ : Ω) ↦ if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) :=
    Measurable.isStronglyPredictable_ite_zero
      (((continuous_const.sub NNReal.continuous_coe).measurable).comp ℱ.measurable_fst_predictable)
      measurableSet_Ioc
  have hpred := hw.mul hH.isStronglyPredictable
  refine ⟨hpred, fun S ↦ ((hH.memLp S).const_mul ((b : ℝ) - (a : ℝ))).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change |(if p.1 ∈ Ioc a b then (b : ℝ) - (p.1 : ℝ) else 0) * H p.1 p.2| ≤
    |((b : ℝ) - (a : ℝ)) * H p.1 p.2|
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
  split_ifs with hp
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hp.2))]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (NNReal.coe_le_coe.mpr hp.1.le) _)
      (abs_nonneg _)
  · rw [abs_zero, zero_mul]
    exact mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (abs_nonneg _)

private def dyadicStepWeight (a b : ℝ≥0) (n : ℕ) (u : ℝ≥0) : ℝ :=
  ∑ j : Fin (2 ^ n), (Ioc (dyadicIocGrid a b n j.castSucc) (dyadicIocGrid a b n j.succ)).indicator
    (fun _ ↦ (b : ℝ) - (dyadicIocGrid a b n j.castSucc : ℝ)) u

private lemma dyadicStepWeight_bdd_and_tendsto {a b : ℝ≥0} (hab : a ≤ b) (u : ℝ≥0) :
    (∀ n, |dyadicStepWeight a b n u| ≤ (b : ℝ) - (a : ℝ)) ∧
      Tendsto (fun n ↦ dyadicStepWeight a b n u) atTop
        (𝓝 (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0)) := by
  by_cases hu : u ∈ Ioc a b
  · refine ⟨fun n ↦ ?_, ?_⟩
    · obtain ⟨j₀, hj₀, huniq⟩ := exists_unique_dyadicIocGrid hab n hu
      have hmem := dyadicIocGrid_mem_Icc hab n j₀.castSucc; dsimp only [dyadicStepWeight]
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem (fun hj ↦ hne (huniq j hj)) _)
        (fun hc ↦ absurd (Finset.mem_univ j₀) hc), indicator_of_mem hj₀,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmem.2))]
      exact sub_le_sub_left (NNReal.coe_le_coe.mpr hmem.1) _
    · rw [ite_eq_left hu, Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(tendsto_dyadic_mesh a b).eventually (Iio_mem_nhds hε)] with n hn
      obtain ⟨j₀, hj₀, huniq⟩ := exists_unique_dyadicIocGrid hab n hu; dsimp only [dyadicStepWeight]
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem (fun hj ↦ hne (huniq j hj)) _)
        (fun hc ↦ absurd (Finset.mem_univ j₀) hc), indicator_of_mem hj₀, Real.dist_eq,
        show ((b : ℝ) - (dyadicIocGrid a b n j₀.castSucc : ℝ)) - ((b : ℝ) - (u : ℝ)) =
          (u : ℝ) - (dyadicIocGrid a b n j₀.castSucc : ℝ) by ring,
        abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hj₀.1))]
      exact ((sub_le_sub_right (NNReal.coe_le_coe.mpr hj₀.2) _).trans_eq
        (dyadicIocGrid_step_coe hab n j₀)).trans_lt hn
  · have h0 (n : ℕ) : dyadicStepWeight a b n u = 0 := Finset.sum_eq_zero fun j _ ↦
      indicator_of_notMem
        (fun (hj : u ∈ Ioc (dyadicIocGrid a b n j.castSucc) (dyadicIocGrid a b n j.succ)) ↦ hu
          ⟨(dyadicIocGrid_mem_Icc hab n j.castSucc).1.trans_lt hj.1,
            hj.2.trans (dyadicIocGrid_mem_Icc hab n j.succ).2⟩) _
    simp [hu, h0, sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)]

/-- **Integration by parts on `(a, b]` for Brownian Itô integrals** (`w ≡ 1`). -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.integral_Ioc_itoIntegral_sub_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} (hab : a ≤ b) :
    (fun ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ hW.itoIntegral
        (fun u ω' ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H u ω') b ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let target : ℝ≥0 → Ω → ℝ := fun u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H u ω
  have htarget_bi := brownianIntegrable_ite_Ioc_mul_linear hH hab
  let Gn (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ := dyadicStepWeight a b n u * H u ω
  let R (n : ℕ) (ω : Ω) : ℝ := ∑ k : Fin (2 ^ n),
    ((dyadicIocGrid a b n k.succ : ℝ) - (dyadicIocGrid a b n k.castSucc : ℝ)) *
      (hW.itoIntegral H (dyadicIocGrid a b n k.succ) ω - hW.itoIntegral H a ω)
  have hGn_sum (n : ℕ) : BrownianIntegrable ℱ P (Gn n) ∧ hW.itoIntegral (Gn n) b =ᵐ[P] R n := by
    let term (j : Fin (2 ^ n)) (u : ℝ≥0) (ω : Ω) : ℝ :=
      (Ioc (dyadicIocGrid a b n j.castSucc) (dyadicIocGrid a b n j.succ)).indicator
        (fun _ ↦ ((b : ℝ) - (dyadicIocGrid a b n j.castSucc : ℝ)) * H u ω) u
    have hterm_bi (j : Fin (2 ^ n)) : BrownianIntegrable ℱ P (term j) := by
      have hmem := dyadicIocGrid_mem_Icc hab n j.castSucc
      exact brownianIntegrable_indicator_Ioc_mul (dyadicIocGrid a b n j.succ)
        stronglyMeasurable_const (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
        (fun _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmem.2))]
                    exact sub_le_sub_left (NNReal.coe_le_coe.mpr hmem.1) _) hH
    have hGn_eq : Gn n = fun u ω ↦ ∑ j : Fin (2 ^ n), term j u ω := by
      ext u ω; dsimp only [Gn, dyadicStepWeight, term]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : u ∈ Ioc (dyadicIocGrid a b n j.castSucc) (dyadicIocGrid a b n j.succ) <;>
          simp [h]
    have hfinset (s : Finset (Fin (2 ^ n))) :
        BrownianIntegrable ℱ P (fun u ω ↦ ∑ j ∈ s, term j u ω) ∧
        hW.itoIntegral (fun u ω ↦ ∑ j ∈ s, term j u ω) b =ᵐ[P]
          fun ω ↦ ∑ j ∈ s, hW.itoIntegral (term j) b ω := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
            (hW.itoIntegral_zero_indist hc).ae_eq_eval b⟩
      | insert x s hx ih =>
        rw [show (fun u ω ↦ ∑ j ∈ insert x s, term j u ω) =
            term x + fun u ω ↦ ∑ j ∈ s, term j u ω by ext u ω; simp [Finset.sum_insert hx]]
        refine ⟨(hterm_bi x).add ih.1, ?_⟩
        filter_upwards [(hW.itoIntegral_add_indist hc (hterm_bi x) ih.1).ae_eq_eval b, ih.2]
          with ω h1 h2; dsimp only [Pi.add_apply] at h1; rw [h1, h2, Finset.sum_insert hx]
    have hstep_ae (j : Fin (2 ^ n)) : hW.itoIntegral (term j) b =ᵐ[P] fun ω ↦
        ((b : ℝ) - (dyadicIocGrid a b n j.castSucc : ℝ)) *
          (hW.itoIntegral H (dyadicIocGrid a b n j.succ) ω -
            hW.itoIntegral H (dyadicIocGrid a b n j.castSucc) ω) := by
      have hmem := dyadicIocGrid_mem_Icc hab n j.castSucc
      exact hW.itoIntegral_indicator_Ioc_mul_ae_eq hc
        (dyadicIocGrid_mono a b n (Fin.castSucc_le_succ j))
        (dyadicIocGrid_mem_Icc hab n j.succ).2 stronglyMeasurable_const
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
        (fun _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmem.2))]
                    exact sub_le_sub_left (NNReal.coe_le_coe.mpr hmem.1) _) hH
    refine ⟨hGn_eq ▸ (hfinset Finset.univ).1, ?_⟩
    filter_upwards [hGn_eq ▸ (hfinset Finset.univ).2, ae_all_iff.mpr hstep_ae] with ω h1 h2
    rw [h1, Finset.sum_congr rfl fun j _ ↦ h2 j]; dsimp only [R]
    have habel := abel_sum_right_fin (fun j ↦ (dyadicIocGrid a b n j : ℝ))
      (fun j ↦ hW.itoIntegral H (dyadicIocGrid a b n j) ω)
    rw [dyadicIocGrid_zero, dyadicIocGrid_last hab] at habel; exact habel.symm
  have hI_sm (t : ℝ≥0) : StronglyMeasurable (hW.itoIntegral H t) :=
    ((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted t).mono (ℱ.le t)
  have hR_prob1 : TendstoInMeasure P R atTop
      (fun ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun _ _ ↦
        stronglyMeasurable_const.mul ((hI_sm _).sub (hI_sm a))).aestronglyMeasurable)
      ((hW.ae_continuous_itoIntegral hc hH).mono fun _ hcI ↦
        tendsto_rightRiemannSum_Ioc hab (hcI.sub continuous_const))
  have hR_prob2 : TendstoInMeasure P R atTop (hW.itoIntegral target b) := by
    let w0 (u : ℝ≥0) : ℝ := if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0
    have hiso (n : ℕ) : eLpNorm (fun ω ↦ R n ω - hW.itoIntegral target b ω) 2 P =
        eLpNorm (fun p : ℝ≥0 × Ω ↦ (dyadicStepWeight a b n p.1 - w0 p.1) * H p.1 p.2) 2
          ((timeMeasure b).prod P) := by
      have hae : (fun ω ↦ R n ω - hW.itoIntegral target b ω) =ᵐ[P]
          hW.itoIntegral (Gn n - target) b := by
        filter_upwards [(hGn_sum n).2,
          (hW.itoIntegral_sub_indist hc (hGn_sum n).1 htarget_bi).ae_eq_eval b] with ω h1 h2
        dsimp only [Pi.sub_apply] at h2 ⊢; rw [← h1, h2]
      rw [eLpNorm_congr_ae hae, hW.eLpNorm_itoIntegral_eq hc ((hGn_sum n).1.sub htarget_bi) b]
      exact eLpNorm_congr_ae (.of_forall fun p ↦ by
        dsimp only [Function.uncurry, Pi.sub_apply, Gn, target, w0]; ring)
    have hdiff_lp (n : ℕ) :
        MemLp (fun p : ℝ≥0 × Ω ↦ (dyadicStepWeight a b n p.1 - w0 p.1) * H p.1 p.2) 2
          ((timeMeasure b).prod P) :=
      ((hGn_sum n).1.sub htarget_bi).memLp_timeMeasure b |>.ae_eq (.of_forall fun p ↦ by
        dsimp only [Function.uncurry, Pi.sub_apply, Gn, target, w0]; ring)
    refine tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      ((tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdiff_lp ?_).congr fun n ↦ (hiso n).symm)
    rw [← integral_zero (μ := (timeMeasure b).prod P) (ℝ≥0 × Ω) ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ≥0 × Ω ↦ (2 * ((b : ℝ) - (a : ℝ))) ^ 2 * (H p.1 p.2) ^ 2)
      (fun n ↦ (hdiff_lp n).aestronglyMeasurable.pow 2)
      ((hH.memLp_timeMeasure b).integrable_sq.const_mul ((2 * ((b : ℝ) - (a : ℝ))) ^ 2))
      (fun n ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · change ‖((dyadicStepWeight a b n p.1 - w0 p.1) * H p.1 p.2) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hw_le : |w0 p.1| ≤ (b : ℝ) - (a : ℝ) := by
        dsimp only [w0]; split_ifs with hp
        · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hp.2))]
          exact sub_le_sub_left (NNReal.coe_le_coe.mpr hp.1.le) _
        · rw [abs_zero]; exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
      exact mul_le_mul_of_nonneg_right
        ((sq_abs (dyadicStepWeight a b n p.1 - w0 p.1)).symm ▸
          pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
            (by linarith [(dyadicStepWeight_bdd_and_tendsto hab p.1).1 n, hw_le])) 2)
        (sq_nonneg _)
    · change Tendsto (fun n ↦ ((dyadicStepWeight a b n p.1 - w0 p.1) * H p.1 p.2) ^ 2) atTop (𝓝 0)
      simpa only [w0, sub_self, zero_mul, zero_pow two_ne_zero] using
        ((((dyadicStepWeight_bdd_and_tendsto hab p.1).2).sub
          (tendsto_const_nhds (x := w0 p.1))).mul_const (H p.1 p.2)).pow 2
  obtain ⟨φ, hφ, hae1⟩ := hR_prob1.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hae2⟩ := (hR_prob2.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hae1, hae2] with ω h1 h2
  exact tendsto_nhds_unique (h1.comp hψ.tendsto_atTop) h2

/-! ### Section 2: Weighted deterministic-kernel stochastic Fubini theorem on `(a, b]` -/

private lemma integrableOn_mul_of_continuous {a b : ℝ≥0} {g f : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Ioc a b) nnvolume) (hf : Continuous f) :
    IntegrableOn (fun s ↦ g s * f s) (Ioc a b) nnvolume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.mul_const (max M 0)).mono
    (hg.aestronglyMeasurable.mul
      (hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg (le_max_right M 0)]
  exact mul_le_mul_of_nonneg_left ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0))
    (norm_nonneg _)

private lemma integrableOn_of_bdd_Ioc {a b : ℝ≥0} {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) : IntegrableOn w (Ioc a b) nnvolume := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := hw_bdd
  exact Integrable.of_bound hw_meas C ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
    rw [Real.norm_eq_abs]; exact hC s hs)

private lemma brownianIntegrable_tailWeight_mul_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Ioc a b) nnvolume) :
    BrownianIntegrable ℱ P
      (fun u ω ↦ (if u ∈ Ioc a b then ∫ s in Ioc u b, g s ∂nnvolume else 0) * H u ω) := by
  let g' : ℝ≥0 → ℝ := (Ioc a b).indicator g
  have hg'_int : Integrable g' nnvolume := (integrable_indicator_iff measurableSet_Ioc).mpr hg
  have hp_int : Integrable (fun s ↦ ‖g' s‖ + g' s) nnvolume := hg'_int.norm.add hg'_int
  have hn_int : Integrable (fun s ↦ ‖g' s‖ - g' s) nnvolume := hg'_int.norm.sub hg'_int
  have hpos : Antitone (fun u : ℝ≥0 ↦ ∫ s in Ioc u b, (‖g' s‖ + g' s) ∂nnvolume) := fun u v huv ↦
    setIntegral_mono_set hp_int.integrableOn
      (.of_forall fun s ↦ by
        change 0 ≤ ‖g' s‖ + g' s; linarith [Real.norm_eq_abs (g' s), neg_abs_le (g' s)])
      (.of_forall fun _ hs ↦ ⟨huv.trans_lt hs.1, hs.2⟩)
  have hneg : Antitone (fun u : ℝ≥0 ↦ ∫ s in Ioc u b, (‖g' s‖ - g' s) ∂nnvolume) := fun u v huv ↦
    setIntegral_mono_set hn_int.integrableOn
      (.of_forall fun s ↦ by
        change 0 ≤ ‖g' s‖ - g' s; linarith [Real.norm_eq_abs (g' s), le_abs_self (g' s)])
      (.of_forall fun _ hs ↦ ⟨huv.trans_lt hs.1, hs.2⟩)
  have hm_g' : Measurable (fun u : ℝ≥0 ↦ ∫ s in Ioc u b, g' s ∂nnvolume) := by
    rw [show (fun u : ℝ≥0 ↦ ∫ s in Ioc u b, g' s ∂nnvolume) = fun u ↦ (1 / 2 : ℝ) *
        (∫ s in Ioc u b, (‖g' s‖ + g' s) ∂nnvolume - ∫ s in Ioc u b, (‖g' s‖ - g' s) ∂nnvolume)
      from funext fun u ↦ by
        rw [← integral_sub hp_int.integrableOn hn_int.integrableOn, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring]
    exact measurable_const.mul (hpos.measurable.sub hneg.measurable)
  have hw_pred : IsStronglyPredictable ℱ
      (fun u (_ : Ω) ↦ if u ∈ Ioc a b then ∫ s in Ioc u b, g s ∂nnvolume else 0) := by
    rw [show (fun u (_ : Ω) ↦ if u ∈ Ioc a b then ∫ s in Ioc u b, g s ∂nnvolume else 0) =
        fun u (_ : Ω) ↦ if u ∈ Ioc a b then ∫ s in Ioc u b, g' s ∂nnvolume else 0 by
      ext u _; by_cases hu : u ∈ Ioc a b
      · rw [ite_eq_left hu, ite_eq_left hu]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          (indicator_of_mem (Ioc_subset_Ioc_left hu.1.le hs) g).symm
      · simp [hu]]
    exact Measurable.isStronglyPredictable_ite_zero (hm_g'.comp ℱ.measurable_fst_predictable)
      measurableSet_Ioc
  have hpred := hw_pred.mul hH.isStronglyPredictable
  let B : ℝ := ∫ s in Ioc a b, ‖g s‖ ∂nnvolume
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨hpred, fun S ↦ ((hH.memLp S).const_mul B).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change |(if p.1 ∈ Ioc a b then ∫ s in Ioc p.1 b, g s ∂nnvolume else 0) * H p.1 p.2| ≤
    |B * H p.1 p.2|
  rw [abs_mul, abs_mul, abs_of_nonneg hB_nn]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs with hp
  · exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set hg.norm (.of_forall fun _ ↦ norm_nonneg _)
        (.of_forall fun _ hs ↦ Ioc_subset_Ioc_left hp.1.le hs))
  · rw [abs_zero]; exact hB_nn

private lemma eLpNorm_two_integral_Ioc_mul_itoIntegral_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Ioc a b) nnvolume) :
    eLpNorm (fun ω ↦ ∫ s in Ioc a b,
        g s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) 2 P ≤
      (∫⁻ s in Ioc a b, ‖g s‖ₑ ∂nnvolume) *
        eLpNorm (fun ω ↦ hW.itoIntegral H b ω - hW.itoIntegral H a ω) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μab := nnvolume.restrict (Ioc a b)
  have : IsFiniteMeasure μab :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let F : ℝ≥0 → Ω → ℝ := fun s ω ↦ g s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω)
  have hF_aesm : AEStronglyMeasurable (Function.uncurry F) (μab.prod P) :=
    hg.aestronglyMeasurable.comp_fst.mul
      (((hW.isStronglyPredictable_itoIntegral hc hH).mono ℱ.predictable_le_prod).sub
        ((((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted a).mono
          (ℱ.le a)).comp_measurable measurable_snd)).aestronglyMeasurable
  have h_aesm : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc a b, F s ω ∂nnvolume) P :=
    hF_aesm.prod_swap.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top h_aesm]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := μab)
    (f := fun ω s ↦ ‖F s ω‖ₑ) hF_aesm.prod_swap.eNorm (p := 2) one_le_two
  rw [one_div] at hmink
  refine ((ENNReal.rpow_le_rpow (lintegral_mono fun _ ↦
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) zero_le_two) (by positivity)).trans
      hmink).trans ?_
  have hslice : ∀ᵐ s ∂μab, (∫⁻ ω, ‖F s ω‖ₑ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹ ≤
      ‖g s‖ₑ * eLpNorm (fun ω ↦ hW.itoIntegral H b ω - hW.itoIntegral H a ω) 2 P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hdiff_s : MemLp (fun ω ↦ hW.itoIntegral H s ω - hW.itoIntegral H a ω) 2 P :=
      (hW.memLp_itoIntegral hc hH s).sub (hW.memLp_itoIntegral hc hH a)
    have hdiff_b : MemLp (fun ω ↦ hW.itoIntegral H b ω - hW.itoIntegral H a ω) 2 P :=
      (hW.memLp_itoIntegral hc hH b).sub (hW.memLp_itoIntegral hc hH a)
    have hF_eq : (∫⁻ ω, ‖F s ω‖ₑ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹ =
        ‖g s‖ₑ * eLpNorm (fun ω ↦ hW.itoIntegral H s ω - hW.itoIntegral H a ω) 2 P := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hdiff_s.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
        show ∫⁻ ω, ‖F s ω‖ₑ ^ (2 : ℝ) ∂P = ‖g s‖ₑ ^ (2 : ℝ) *
          ∫⁻ ω, ‖hW.itoIntegral H s ω - hW.itoIntegral H a ω‖ₑ ^ (2 : ℝ) ∂P by
          rw [← lintegral_const_mul'' _ (hdiff_s.aestronglyMeasurable.eNorm.pow_const 2)]
          exact lintegral_congr fun _ ↦ by
            dsimp only [F]; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two],
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv two_ne_zero]
    rw [hF_eq]; refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hsq_le : ∫ ω, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ^ 2 ∂P ≤
        ∫ ω, (hW.itoIntegral H b ω - hW.itoIntegral H a ω) ^ 2 ∂P := by
      rw [hW.integral_sq_itoIntegral_sub hc hH hs.1.le,
        hW.integral_sq_itoIntegral_sub hc hH (hs.1.le.trans hs.2)]
      exact sub_le_sub_right (integral_mono_measure (Measure.prod_mono
        (by rw [timeMeasure_def, timeMeasure_def]
            exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hs.2)) le_rfl)
        (.of_forall fun _ ↦ sq_nonneg _) (hH.memLp_timeMeasure b).integrable_sq) _
    have heq_s := MemLp.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hdiff_s
      two_ne_zero ENNReal.ofNat_ne_top
    have heq_b := MemLp.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hdiff_b
      two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq] at heq_s heq_b
    rw [← ENNReal.rpow_le_rpow_iff (z := 2) zero_lt_two, heq_s, heq_b,
      Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq_le
  exact (lintegral_mono_ae hslice).trans_eq (lintegral_mul_const'' _ hg.aestronglyMeasurable.eNorm)

/-- `L²(P)` membership of
`ω ↦ ∫ s in Ioc a b, w s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω)`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.memLp_two_integral_Ioc_mul_itoIntegral_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) :
    MemLp (fun ω ↦ ∫ s in Ioc a b,
      w s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hw_int := integrableOn_of_bdd_Ioc hw_meas hw_bdd
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <|
    (eLpNorm_two_integral_Ioc_mul_itoIntegral_sub_le hW hc hH hw_int).trans_lt
      (ENNReal.mul_lt_top hw_int.2
        (((hW.memLp_itoIntegral hc hH b).sub (hW.memLp_itoIntegral hc hH a)).eLpNorm_lt_top))

/-- `L¹(P)` integrability of `ω ↦ ∫ s in Ioc a b, w s * (hW.itoIntegral H s ω - ... a ω)`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.integrable_integral_Ioc_mul_itoIntegral_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) :
    Integrable (fun ω ↦ ∫ s in Ioc a b,
      w s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.memLp_two_integral_Ioc_mul_itoIntegral_sub hc hH hw_meas hw_bdd).integrable one_le_two

/-- **Weighted deterministic-kernel stochastic Fubini theorem on `(a, b]`** (`1D` Brownian Itô
integral). -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.weighted_stochastic_fubini_Ioc_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} (hab : a ≤ b) {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) :
    (fun ω ↦ ∫ s in Ioc a b, w s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ hW.itoIntegral (fun u ω' ↦
        (if u ∈ Ioc a b then ∫ s in Ioc u b, w s ∂nnvolume else 0) * H u ω') b ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let μab := nnvolume.restrict (Ioc a b)
  have : IsFiniteMeasure μab :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let tailW (g : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ := if u ∈ Ioc a b then ∫ s in Ioc u b, g s ∂nnvolume else 0
  have hIic_eq (x : ℝ≥0) :
      (fun ω ↦ ∫ s in Ioc a b,
        (Iic x).indicator 1 s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ hW.itoIntegral (fun u ω' ↦ tailW ((Iic x).indicator 1) u * H u ω') b ω := by
    let v : ℝ≥0 := min (max x a) b
    have hav : a ≤ v := le_min (le_max_right x a) hab
    have hvb : v ≤ b := min_le_right _ b
    have hinter_ab : Iic x ∩ Ioc a b = Ioc a v := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, v, le_min_iff, le_max_iff]
      exact ⟨fun ⟨hx, ha, hb⟩ ↦ ⟨ha, ⟨Or.inl hx, hb⟩⟩,
        fun ⟨ha, hxa, hb⟩ ↦ ⟨hxa.resolve_right ha.not_ge, ha, hb⟩⟩
    have hlhs (ω : Ω) : ∫ s in Ioc a b,
          (Iic x).indicator (1 : ℝ≥0 → ℝ) s *
            (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume =
        ∫ s in Ioc a v, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume := by
      rw [show (fun s ↦ (Iic x).indicator (1 : ℝ≥0 → ℝ) s *
            (hW.itoIntegral H s ω - hW.itoIntegral H a ω)) =
          (Iic x).indicator (fun s ↦ hW.itoIntegral H s ω - hW.itoIntegral H a ω) by
        ext s; by_cases hs : s ∈ Iic x <;> simp [hs]]
      rw [setIntegral_indicator measurableSet_Iic, Set.inter_comm, hinter_ab]
    have htail_eq (u : ℝ≥0) : tailW ((Iic x).indicator 1) u =
        if u ∈ Ioc a v then (v : ℝ) - (u : ℝ) else 0 := by
      dsimp only [tailW]; by_cases hu : u ∈ Ioc a b
      · rw [ite_eq_left hu, show (1 : ℝ≥0 → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
          setIntegral_indicator measurableSet_Iic, setIntegral_const,
          smul_eq_mul, mul_one, Measure.real]
        by_cases huv : u ≤ v
        · have hset : Ioc u b ∩ Iic x = Ioc u v := by
            ext s
            simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, v, le_min_iff, le_max_iff]
            exact ⟨fun ⟨⟨hus, hsb⟩, hsx⟩ ↦ ⟨hus, ⟨Or.inl hsx, hsb⟩⟩,
              fun ⟨hus, hxa, hsb⟩ ↦ ⟨⟨hus, hsb⟩, hxa.resolve_right (hu.1.trans hus).not_ge⟩⟩
          rw [ite_eq_left ⟨hu.1, huv⟩, hset, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv]
        · have hset : Ioc u b ∩ Iic x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hs, hsx⟩ ↦
            huv ((hs.1.trans_le (le_min (le_max_of_le_left hsx) hs.2)).le)
          rw [ite_eq_right (fun h ↦ huv h.2), hset, measure_empty, ENNReal.toReal_zero]
      · rw [ite_eq_right hu, ite_eq_right fun h ↦ hu ⟨h.1, h.2.trans hvb⟩]
    simp_rw [hlhs, htail_eq]
    let target_v : ℝ≥0 → Ω → ℝ := fun u ω ↦ (if u ∈ Ioc a v then (v : ℝ) - (u : ℝ) else 0) * H u ω
    have htv_bi := brownianIntegrable_ite_Ioc_mul_linear hH hav
    have hstop : hW.itoIntegral target_v b =ᵐ[P] hW.itoIntegral target_v v := by
      conv_lhs => rw [show target_v = fun u ω ↦ if u ≤ v then target_v u ω else 0 by
        ext u ω; dsimp only [target_v]; by_cases huv : u ≤ v
        · rw [ite_eq_left huv]
        · rw [ite_eq_right huv, ite_eq_right fun h ↦ huv h.2, zero_mul]]
      filter_upwards [(hW.itoIntegral_indicator_Iic_indist hc htv_bi v).ae_eq_eval b] with ω hω
      simpa only [min_eq_right hvb] using hω
    exact (hW.integral_Ioc_itoIntegral_sub_ae_eq hc hH hav).trans hstop.symm
  have hLp_int (g : Lp ℝ 2 μab) : IntegrableOn g (Ioc a b) nnvolume :=
    (Lp.memLp g).integrable one_le_two
  have htail_bi_Lp (g : Lp ℝ 2 μab) : BrownianIntegrable ℱ P (fun u ω ↦ tailW g u * H u ω) :=
    brownianIntegrable_tailWeight_mul_integrable hH (hLp_int g)
  let lhsFn (g : Lp ℝ 2 μab) (ω : Ω) : ℝ :=
    ∫ s in Ioc a b, (g : ℝ≥0 → ℝ) s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume
  let rhsFn (g : Lp ℝ 2 μab) (ω : Ω) : ℝ :=
    hW.itoIntegral (fun u ω' ↦ tailW g u * H u ω') b ω
  have hlhs_congr {f₁ f₂ : ℝ≥0 → ℝ} (hf : f₁ =ᵐ[μab] f₂) :
      (fun ω ↦ ∫ s in Ioc a b, f₁ s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) =
      (fun ω ↦ ∫ s in Ioc a b, f₂ s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) :=
    funext fun _ ↦ integral_congr_ae (hf.mono fun _ hs ↦ by dsimp only; rw [hs])
  have htail_congr {f₁ f₂ : ℝ≥0 → ℝ} (hf : f₁ =ᵐ[μab] f₂) (u : ℝ≥0) : tailW f₁ u = tailW f₂ u := by
    dsimp only [tailW]; split_ifs with hu
    · exact integral_congr_ae
        (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hu.1.le) le_rfl) hf)
    · rfl
  let V : Submodule ℝ (Lp ℝ 2 μab) :=
    { carrier := {g | lhsFn g =ᵐ[P] rhsFn g}
      zero_mem' := by
        have hl0 : lhsFn 0 = 0 :=
          (hlhs_congr (Lp.coeFn_zero ℝ 2 μab)).trans (funext fun _ ↦ by simp)
        have htw : (fun u (ω' : Ω) ↦ tailW (0 : Lp ℝ 2 μab) u * H u ω') = 0 := by
          ext u _; rw [htail_congr (Lp.coeFn_zero ℝ 2 μab) u]; simp [tailW]
        change lhsFn 0 =ᵐ[P] rhsFn 0; rw [hl0]; dsimp only [rhsFn]; rw [htw]
        exact ((hW.itoIntegral_zero_indist hc).ae_eq_eval b).symm
      add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        have hl_add : lhsFn (g₁ + g₂) =ᵐ[P] lhsFn g₁ + lhsFn g₂ := by
          dsimp only [lhsFn]; rw [hlhs_congr (Lp.coeFn_add g₁ g₂)]
          filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hcω
          simp only [Pi.add_apply, add_mul]
          exact integral_add
            (integrableOn_mul_of_continuous (hLp_int g₁) (hcω.sub continuous_const))
            (integrableOn_mul_of_continuous (hLp_int g₂) (hcω.sub continuous_const))
        have hr_add : rhsFn (g₁ + g₂) =ᵐ[P] rhsFn g₁ + rhsFn g₂ := by
          have htw (u : ℝ≥0) :
              tailW ((g₁ + g₂ : Lp ℝ 2 μab) : ℝ≥0 → ℝ) u = tailW g₁ u + tailW g₂ u := by
            rw [htail_congr (Lp.coeFn_add g₁ g₂) u]; dsimp only [tailW]; split_ifs with hu
            · exact integral_add ((hLp_int g₁).mono_set (Ioc_subset_Ioc_left hu.1.le))
                ((hLp_int g₂).mono_set (Ioc_subset_Ioc_left hu.1.le))
            · simp
          dsimp only [rhsFn]
          rw [show (fun u ω' ↦ tailW ((g₁ + g₂ : Lp ℝ 2 μab) : ℝ≥0 → ℝ) u * H u ω') =
              (fun u ω' ↦ tailW g₁ u * H u ω') + (fun u ω' ↦ tailW g₂ u * H u ω') by
            ext u ω'; simp only [Pi.add_apply, htw u, add_mul]]
          exact (hW.itoIntegral_add_indist hc (htail_bi_Lp g₁) (htail_bi_Lp g₂)).ae_eq_eval b
        exact hl_add.trans ((hg₁.add hg₂).trans hr_add.symm)
      smul_mem' := fun c {g} hg ↦ by
        have hl_smul : lhsFn (c • g) = c • lhsFn g :=
          (hlhs_congr (Lp.coeFn_smul c g)).trans (funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, lhsFn])
        have hr_smul : rhsFn (c • g) =ᵐ[P] c • rhsFn g := by
          have htw (u : ℝ≥0) : tailW ((c • g : Lp ℝ 2 μab) : ℝ≥0 → ℝ) u = c * tailW g u := by
            rw [htail_congr (Lp.coeFn_smul c g) u]; dsimp only [tailW]; split_ifs <;>
              simp [smul_eq_mul, integral_const_mul]
          dsimp only [rhsFn]
          rw [show (fun u ω' ↦ tailW ((c • g : Lp ℝ 2 μab) : ℝ≥0 → ℝ) u * H u ω') =
              fun u ω' ↦ c * (tailW g u * H u ω') by ext u ω'; rw [htw u, mul_assoc]]
          exact (hW.itoIntegral_const_mul_indist hc (htail_bi_Lp g) c).ae_eq_eval b
        change lhsFn (c • g) =ᵐ[P] rhsFn (c • g); rw [hl_smul]
        exact (hg.const_smul c).trans hr_smul.symm }
  have hV_closed : IsClosed (V : Set (Lp ℝ 2 μab)) := by
    rw [← isSeqClosed_iff_isClosed]; intro seq g hseq hlim
    have hL1 : Tendsto (fun n ↦ ∫⁻ s, ‖(seq n : ℝ≥0 → ℝ) s - (g : ℝ≥0 → ℝ) s‖ₑ ∂μab)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n ↦ eLpNorm ((seq n : ℝ≥0 → ℝ) - (g : ℝ≥0 → ℝ)) 2 μab)
          atTop (𝓝 0) := by
        have heq (n : ℕ) : eLpNorm ((seq n : ℝ≥0 → ℝ) - (g : ℝ≥0 → ℝ)) 2 μab =
            ENNReal.ofReal ‖seq n - g‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (seq n - g))]
          exact eLpNorm_congr_ae (Lp.coeFn_sub (seq n) g).symm
        simpa [heq] using ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
      have hc_fin : (μab Set.univ) ^ (1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μab Set.univ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.Tendsto.mul_const h2 (Or.inr hc_fin) |> fun ht ↦ by rw [zero_mul] at ht; exact ht)
        (fun _ ↦ zero_le) fun n ↦ ?_
      have hasm := (Lp.aestronglyMeasurable (seq n)).sub (Lp.aestronglyMeasurable g)
      exact eLpNorm_one_eq_lintegral_eNorm hasm ▸
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hasm
    have hlhs_L2 : Tendsto (fun n ↦ eLpNorm (lhsFn (seq n) - lhsFn g) 2 P) atTop (𝓝 0) := by
      have hc_fin :=
        ((hW.memLp_itoIntegral hc hH b).sub (hW.memLp_itoIntegral hc hH a)).eLpNorm_ne_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [zero_mul] using ENNReal.Tendsto.mul_const hL1 (Or.inr hc_fin))
        (fun _ ↦ zero_le) fun n ↦ ?_
      have hae_sub : lhsFn (seq n) - lhsFn g =ᵐ[P] fun ω ↦
          ∫ s in Ioc a b, ((seq n : ℝ≥0 → ℝ) s - (g : ℝ≥0 → ℝ) s) *
            (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume := by
        filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hcω
        simp only [Pi.sub_apply, lhsFn, sub_mul]
        exact (integral_sub
          (integrableOn_mul_of_continuous (hLp_int (seq n)) (hcω.sub continuous_const))
          (integrableOn_mul_of_continuous (hLp_int g) (hcω.sub continuous_const))).symm
      rw [eLpNorm_congr_ae hae_sub]
      exact eLpNorm_two_integral_Ioc_mul_itoIntegral_sub_le hW hc hH
        ((hLp_int (seq n)).sub (hLp_int g))
    have hrhs_L2 : Tendsto (fun n ↦ eLpNorm (rhsFn (seq n) - rhsFn g) 2 P) atTop (𝓝 0) := by
      have hc_fin := (hH.memLp_timeMeasure b).eLpNorm_ne_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [zero_mul] using ENNReal.Tendsto.mul_const hL1 (Or.inr hc_fin))
        (fun _ ↦ zero_le) fun n ↦ ?_
      have hae_sub : rhsFn (seq n) - rhsFn g =ᵐ[P] hW.itoIntegral
          ((fun u ω' ↦ tailW (seq n) u * H u ω') - (fun u ω' ↦ tailW g u * H u ω')) b :=
        ((hW.itoIntegral_sub_indist hc (htail_bi_Lp (seq n)) (htail_bi_Lp g)).ae_eq_eval b).symm
      rw [eLpNorm_congr_ae hae_sub,
        hW.eLpNorm_itoIntegral_eq hc ((htail_bi_Lp (seq n)).sub (htail_bi_Lp g)) b]
      let c_n : ℝ := ∫ s, ‖(seq n : ℝ≥0 → ℝ) s - (g : ℝ≥0 → ℝ) s‖ ∂μab
      have hc_enorm : ‖c_n‖ₑ = ∫⁻ s, ‖(seq n : ℝ≥0 → ℝ) s - (g : ℝ≥0 → ℝ) s‖ₑ ∂μab := by
        rw [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact ofReal_integral_norm_eq_lintegral_eNorm ((hLp_int (seq n)).sub (hLp_int g))
      refine (eLpNorm_mono_eNorm
        (((htail_bi_Lp (seq n)).sub (htail_bi_Lp g)).memLp_timeMeasure b).aestronglyMeasurable
        fun p ↦ ?_).trans (hc_enorm ▸ eLpNorm_const_smul_le (c := c_n) (f := Function.uncurry H))
      simp only [Function.uncurry, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, eNorm_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [hc_enorm]; dsimp only [tailW]; split_ifs with hp
      · rw [← integral_sub ((hLp_int (seq n)).mono_set (Ioc_subset_Ioc_left hp.1.le))
          ((hLp_int g).mono_set (Ioc_subset_Ioc_left hp.1.le))]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono_set (Ioc_subset_Ioc_left hp.1.le))
      · simp
    have hlhs_lp (f : Lp ℝ 2 μab) : MemLp (lhsFn f) 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <|
        (eLpNorm_two_integral_Ioc_mul_itoIntegral_sub_le hW hc hH (hLp_int f)).trans_lt
          (ENNReal.mul_lt_top (hLp_int f).2
            (((hW.memLp_itoIntegral hc hH b).sub (hW.memLp_itoIntegral hc hH a)).eLpNorm_lt_top))
    exact ae_eq_of_tendsto_eLpNorm_two (fun n ↦ hlhs_lp (seq n)) (hlhs_lp g)
      (hW.memLp_itoIntegral hc (htail_bi_Lp g) b) hlhs_L2 (hrhs_L2.congr fun n ↦
        eLpNorm_congr_ae <| by
          have hn_ae : lhsFn (seq n) =ᵐ[P] rhsFn (seq n) := hseq n
          exact hn_ae.mono fun ω hω ↦ by simp only [Pi.sub_apply, hω])
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom (range Iic) :=
    (BorelSpace.measurable_eq (α := ℝ≥0)).trans (borel_eq_generateFrom_Iic ℝ≥0)
  have hcover : IsCountablySpanning (range (Iic : ℝ≥0 → Set ℝ≥0)) :=
    ⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun n ↦ ⟨n, rfl⟩,
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_nat_ge x)⟩
  have hdense := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    (μ := μab) hgen isPiSystem_Iic hcover (fun s _ ↦ measure_ne_top μab s)
  have hV_top : V = ⊤ := top_unique <| by
    rw [← hdense]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun g hg ↦ ?_) hV_closed
    rcases hg with ⟨s, ⟨x, rfl⟩, rfl⟩
    have hcoe : (indicatorConstLp 2 measurableSet_Iic
        (measure_ne_top μab (Iic x)) (1 : ℝ) : ℝ≥0 → ℝ) =ᵐ[μab] (Iic x).indicator 1 :=
      indicatorConstLp_coeFn
    have hr : rhsFn (indicatorConstLp 2 measurableSet_Iic
        (measure_ne_top μab (Iic x)) (1 : ℝ)) =
        hW.itoIntegral (fun u ω' ↦ tailW ((Iic x).indicator 1) u * H u ω') b := by
      funext ω; dsimp only [rhsFn]
      rw [show (fun u ω' ↦ tailW (indicatorConstLp 2 measurableSet_Iic
            (measure_ne_top μab (Iic x)) (1 : ℝ)) u * H u ω') =
          fun u ω' ↦ tailW ((Iic x).indicator 1) u * H u ω' by
        ext u ω'; rw [htail_congr hcoe u]]
    change lhsFn (indicatorConstLp 2 measurableSet_Iic (measure_ne_top μab (Iic x)) 1) =ᵐ[P]
      rhsFn (indicatorConstLp 2 measurableSet_Iic (measure_ne_top μab (Iic x)) 1)
    rw [show lhsFn _ = _ from hlhs_congr hcoe, hr]; exact hIic_eq x
  obtain ⟨C, hC⟩ := hw_bdd
  have hw_lp : MemLp w 2 μab :=
    MemLp.of_bound hw_meas C ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hC s hs)
  have hmem_V : hw_lp.toLp w ∈ V := hV_top ▸ Submodule.mem_top
  have hr_w : rhsFn (hw_lp.toLp w) = hW.itoIntegral (fun u ω' ↦ tailW w u * H u ω') b := by
    funext ω; dsimp only [rhsFn]
    rw [show (fun u ω' ↦ tailW (hw_lp.toLp w) u * H u ω') = fun u ω' ↦ tailW w u * H u ω' by
      ext u ω'; rw [htail_congr hw_lp.coeFn_toLp u]]
  change (fun ω ↦ ∫ s in Ioc a b,
      w s * (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) =ᵐ[P]
    hW.itoIntegral (fun u ω' ↦ tailW w u * H u ω') b
  rw [← hlhs_congr hw_lp.coeFn_toLp, ← hr_w]; exact hmem_V

/-- **Weighted deterministic-kernel stochastic Fubini theorem on `(a, b]`** (multidimensional
Brownian Itô integral). -/
theorem ProbabilityTheory.IsFilteredIndepPreBrownian.weighted_multi_stochastic_fubini_Ioc_ae_eq
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {a b : ℝ≥0} (hab : a ≤ b) {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) :
    (fun ω ↦ ∫ s in Ioc a b,
        w s * (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ indepMultiIto hB (fun i u ω' ↦
        (if u ∈ Ioc a b then ∫ s in Ioc u b, w s ∂nnvolume else 0) * H i u ω') b ω := by
  have hw_int := integrableOn_of_bdd_Ioc hw_meas hw_bdd
  filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).weighted_stochastic_fubini_Ioc_ae_eq
        (hc i) (hH i) hab hw_meas hw_bdd,
    ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).ae_continuous_itoIntegral (hc i) (hH i)] with ω hω hcω
  have hint (i : ι) : IntegrableOn (fun s ↦ w s *
      ((hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) s ω -
        (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) a ω)) (Ioc a b) nnvolume :=
    integrableOn_mul_of_continuous hw_int ((hcω i).sub continuous_const)
  simp only [indepMultiIto_apply]
  rw [show (fun s ↦ w s * ((∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) s ω) -
        ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) a ω)) =
      fun s ↦ ∑ i : ι, w s *
        ((hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) s ω -
          (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) a ω) by
      ext s; rw [← Finset.sum_sub_distrib, Finset.mul_sum],
    integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact Finset.sum_congr rfl fun i _ ↦ hω i

/-- **Integration by parts on `(a, b]` for multidimensional Brownian Itô integrals** (`w ≡ 1`). -/
theorem ProbabilityTheory.IsFilteredIndepPreBrownian.integral_Ioc_indepMultiIto_sub_ae_eq
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {a b : ℝ≥0} (hab : a ≤ b) :
    (fun ω ↦ ∫ s in Ioc a b, (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume)
      =ᵐ[P] fun ω ↦ indepMultiIto hB
        (fun i u ω' ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω') b ω := by
  have h1 (u : ℝ≥0) : (if u ∈ Ioc a b then ∫ _ in Ioc u b, (1 : ℝ) ∂nnvolume else 0) =
      if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0 := by
    split_ifs with hu
    · rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
        NNReal.coe_sub hu.2]
    · rfl
  simpa only [one_mul, h1] using
    hB.weighted_multi_stochastic_fubini_Ioc_ae_eq hc hH hab (w := fun _ ↦ 1)
      aestronglyMeasurable_const ⟨1, fun _ _ ↦ by simp⟩

/-! ### Section 3: Integrability and `L²` / `L⁴` / `condExp` moment bounds on `(a, b]` -/

/-- `L²(P)` membership of `ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω)`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.memLp_two_integral_Ioc_itoIntegral_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (a b : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume)
      2 P := by
  simpa only [one_mul] using hW.memLp_two_integral_Ioc_mul_itoIntegral_sub hc hH
    (a := a) (b := b) (w := fun _ ↦ 1) aestronglyMeasurable_const ⟨1, fun _ _ ↦ by simp⟩

/-- `L¹(P)` integrability of `ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω)`. -/
theorem TauCeti.Probability.IsFilteredPreBrownianReal.integrable_integral_Ioc_itoIntegral_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (a b : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume)
      P := by
  simpa only [one_mul] using hW.integrable_integral_Ioc_mul_itoIntegral_sub hc hH
    (a := a) (b := b) (w := fun _ ↦ 1) aestronglyMeasurable_const ⟨1, fun _ _ ↦ by simp⟩

/-- `L²(P)` membership of the multidimensional weighted Lebesgue integral on `Ioc a b`. -/
theorem ProbabilityTheory.IsFilteredIndepPreBrownian.memLp_two_integral_Ioc_mul_indepMultiIto_sub
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {a b : ℝ≥0} (hab : a ≤ b) {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) :
    MemLp (fun ω ↦ ∫ s in Ioc a b,
      w s * (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) 2 P := by
  have := hB.isProbabilityMeasure
  have hw_int := integrableOn_of_bdd_Ioc hw_meas hw_bdd
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <|
    (eLpNorm_congr_ae (hB.weighted_multi_stochastic_fubini_Ioc_ae_eq hc hH hab hw_meas
      hw_bdd)).trans_lt (hB.memLp_indepMultiIto hc
        (fun i ↦ brownianIntegrable_tailWeight_mul_integrable (hH i) hw_int) b).eLpNorm_lt_top

/-- `L¹(P)` integrability of the multidimensional weighted Lebesgue integral on `Ioc a b`. -/
theorem
    ProbabilityTheory.IsFilteredIndepPreBrownian.integrable_integral_Ioc_mul_indepMultiIto_sub
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {a b : ℝ≥0} (hab : a ≤ b) {w : ℝ≥0 → ℝ}
    (hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Ioc a b)))
    (hw_bdd : ∃ C, ∀ s ∈ Ioc a b, |w s| ≤ C) :
    Integrable (fun ω ↦ ∫ s in Ioc a b,
      w s * (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) P := by
  have := hB.isProbabilityMeasure
  exact (hB.memLp_two_integral_Ioc_mul_indepMultiIto_sub hc hH hab hw_meas hw_bdd).integrable
    one_le_two

/-- `L²(P)` membership of `ω ↦ ∫ s in Ioc a b, (indepMultiIto hB H s ω - ... a ω)`. -/
theorem ProbabilityTheory.IsFilteredIndepPreBrownian.memLp_two_integral_Ioc_indepMultiIto_sub
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {a b : ℝ≥0} (hab : a ≤ b) :
    MemLp (fun ω ↦ ∫ s in Ioc a b,
      (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) 2 P := by
  simpa only [one_mul] using hB.memLp_two_integral_Ioc_mul_indepMultiIto_sub hc hH hab
    (w := fun _ ↦ 1) aestronglyMeasurable_const ⟨1, fun _ _ ↦ by simp⟩

/-- `L¹(P)` integrability of `ω ↦ ∫ s in Ioc a b, (indepMultiIto hB H s ω - ... a ω)`. -/
theorem ProbabilityTheory.IsFilteredIndepPreBrownian.integrable_integral_Ioc_indepMultiIto_sub
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {a b : ℝ≥0} (hab : a ≤ b) :
    Integrable (fun ω ↦ ∫ s in Ioc a b,
      (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) P := by
  simpa only [one_mul] using hB.integrable_integral_Ioc_mul_indepMultiIto_sub hc hH hab
    (w := fun _ ↦ 1) aestronglyMeasurable_const ⟨1, fun _ _ ↦ by simp⟩

private lemma multiIto_ibp_zero_and_quadVar_le {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) {a b : ℝ≥0} (hab : a ≤ b) :
    let K : ι → ℝ≥0 → Ω → ℝ :=
      fun i u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω
    indepMultiIto hB K a =ᵐ[P] 0 ∧
      ∀ᵐ ω ∂P, multiItoQuadVar K a ω = 0 ∧ multiItoQuadVar K b ω ≤
        ((b : ℝ) - (a : ℝ)) ^ 2 * (multiItoQuadVar H b ω - multiItoQuadVar H a ω) := by
  have := hB.isProbabilityMeasure
  let K : ι → ℝ≥0 → Ω → ℝ := fun i u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω
  have hK (i : ι) := brownianIntegrable_ite_Ioc_mul_linear (hH i) hab
  refine ⟨?_, ?_⟩
  · have hcoord (i : ι) : (hB.coord_isFilteredPreBrownianReal i).itoIntegral (K i) a =ᵐ[P] 0 := by
      have hind := ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_indicator_Iic_indist
        (hc i) (hK i) a).ae_eq_eval a
      rw [min_self, show (fun u ω ↦ if u ≤ a then K i u ω else 0) = 0 by
        ext u ω; dsimp only [K]; by_cases hua : u ≤ a
        · rw [ite_eq_left hua, ite_eq_right fun h ↦ hua.not_gt h.1, zero_mul]; rfl
        · rw [ite_eq_right hua]; rfl] at hind
      exact hind.symm.trans (((hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist
        (hc i)).ae_eq_eval a)
    filter_upwards [ae_all_iff.mpr hcoord] with ω h1
    rw [indepMultiIto_apply]; exact Finset.sum_eq_zero fun i _ ↦ h1 i
  · have hae (i : ι) : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ (H i u ω) ^ 2) (Ioc 0 b) nnvolume := by
      filter_upwards [(hH i).locallyBrownianIntegrable.ae_memLp] with ω hω
      have hm := hω b
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
      exact hm.integrable_sq
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    refine ⟨?_, ?_⟩
    · simp only [multiItoQuadVar_apply, itoQuadVar_apply]
      exact Finset.sum_eq_zero fun i _ ↦ (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        simp [show u ∉ Ioc a b from fun h ↦ hu.2.not_gt h.1]).trans (integral_zero _ _)
    · simp only [multiItoQuadVar_apply, itoQuadVar_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hint_ab := (hω i).mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a))
      have hdisj : Disjoint (Ioc (0 : ℝ≥0) a) (Ioc a b) :=
        Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc (0 : ℝ≥0) a) (h2 : _ ∈ Ioc a b) ↦ h1.2.not_gt h2.1
      have hadd := setIntegral_union hdisj measurableSet_Ioc
        ((hω i).mono_set (Ioc_subset_Ioc_right hab)) hint_ab
      rw [Ioc_union_Ioc_eq_Ioc zero_le hab] at hadd
      rw [show ∫ u in Ioc 0 b, (H i u ω) ^ 2 ∂nnvolume - ∫ u in Ioc 0 a, (H i u ω) ^ 2 ∂nnvolume =
            ∫ u in Ioc a b, (H i u ω) ^ 2 ∂nnvolume by linarith,
        ← integral_const_mul,
        show (fun u ↦ ((if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω) ^ 2) =
          (Ioc a b).indicator (fun u ↦ ((b : ℝ) - (u : ℝ)) ^ 2 * (H i u ω) ^ 2) by
          ext u; by_cases hu : u ∈ Ioc a b <;> simp [hu, mul_pow],
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc_left zero_le)]
      have hpt (u : ℝ≥0) (hu : u ∈ Ioc a b) :
          ((b : ℝ) - (u : ℝ)) ^ 2 * (H i u ω) ^ 2 ≤ ((b : ℝ) - (a : ℝ)) ^ 2 * (H i u ω) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.2))
          (sub_le_sub_left (NNReal.coe_le_coe.mpr hu.1.le) _) 2) (sq_nonneg _)
      refine setIntegral_mono_on ?_ (hint_ab.const_mul _) measurableSet_Ioc hpt
      refine (hint_ab.const_mul (((b : ℝ) - (a : ℝ)) ^ 2)).mono
        ((((continuous_const.sub NNReal.continuous_coe).pow 2).aestronglyMeasurable).mul
          hint_ab.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hpt u hu

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section MultiMoments

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ} {a b : ℝ≥0}

/-- **Conditional second-moment bound on `(a, b]`** for `indepMultiIto` given `ℱ a`. -/
theorem condExp_sq_integral_Ioc_indepMultiIto_sub_ae_le
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (hab : a ≤ b) :
    P[fun ω ↦ (∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) ^ 2 | ℱ a] ≤ᵐ[P]
      fun ω ↦ ((b : ℝ) - (a : ℝ)) ^ 2 *
        P[fun ω' ↦ multiItoQuadVar H b ω' - multiItoQuadVar H a ω' | ℱ a] ω := by
  have := hB.isProbabilityMeasure
  let K : ι → ℝ≥0 → Ω → ℝ := fun i u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω
  have hK (i : ι) := brownianIntegrable_ite_Ioc_mul_linear (hH i) hab
  obtain ⟨hKa_zero, hqv⟩ := multiIto_ibp_zero_and_quadVar_le hB hc hH hab
  have hibp_sq : (fun ω ↦ (∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) ^ 2) =ᵐ[P]
      fun ω ↦ (indepMultiIto hB K b ω - indepMultiIto hB K a ω) ^ 2 := by
    filter_upwards [hB.integral_Ioc_indepMultiIto_sub_ae_eq hc hH hab, hKa_zero] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, sub_zero]
  let dH : Ω → ℝ := fun ω ↦ multiItoQuadVar H b ω - multiItoQuadVar H a ω
  have hqv_le : (fun ω ↦ multiItoQuadVar K b ω - multiItoQuadVar K a ω) ≤ᵐ[P]
      (((b : ℝ) - (a : ℝ)) ^ 2) • dH :=
    hqv.mono fun ω ⟨ha0, hble⟩ ↦ by
      change multiItoQuadVar K b ω - multiItoQuadVar K a ω ≤ _
      rw [ha0, sub_zero, Pi.smul_apply, smul_eq_mul]; exact hble
  filter_upwards [condExp_congr_ae (m := ℱ a) hibp_sq, hB.condExp_sq_indepMultiIto_sub hc hK hab,
    condExp_mono (m := ℱ a)
      ((hB.integrable_multiItoQuadVar hc hK b).sub (hB.integrable_multiItoQuadVar hc hK a))
      (((hB.integrable_multiItoQuadVar hc hH b).sub
        (hB.integrable_multiItoQuadVar hc hH a)).smul (((b : ℝ) - (a : ℝ)) ^ 2)) hqv_le,
    condExp_smul (μ := P) (((b : ℝ) - (a : ℝ)) ^ 2) dH (ℱ a)] with ω e1 e2 e3 e4
  rw [e1, e2]; exact e3.trans_eq (e4.trans (by simp [dH, Pi.smul_apply, smul_eq_mul]))

/-- **Unconditional second-moment bound on `(a, b]`** for `indepMultiIto`. -/
theorem integral_sq_integral_Ioc_indepMultiIto_sub_le
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (hab : a ≤ b) :
    ∫ ω, (∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) ^ 2 ∂P ≤
      ((b : ℝ) - (a : ℝ)) ^ 2 * ∫ ω, (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ∂P := by
  have := hB.isProbabilityMeasure
  refine (integral_condExp (ℱ.le a)).symm.trans_le ((integral_mono_ae integrable_condExp
    (integrable_condExp.const_mul _)
    (hB.condExp_sq_integral_Ioc_indepMultiIto_sub_ae_le hc hH hab)).trans_eq ?_)
  rw [integral_const_mul, integral_condExp (ℱ.le a)]

/-- **`L⁴(P)` membership of integrated multidimensional Itô increments on `(a, b]`**. -/
theorem memLp_four_integral_Ioc_indepMultiIto_sub
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (hab : a ≤ b)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ^ 2) P) :
    MemLp (fun ω ↦ ∫ s in Ioc a b,
      (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) 4 P := by
  have := hB.isProbabilityMeasure
  let K : ι → ℝ≥0 → Ω → ℝ := fun i u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω
  have hK (i : ι) := brownianIntegrable_ite_Ioc_mul_linear (hH i) hab
  have hQK2 : Integrable (fun ω ↦ (multiItoQuadVar K b ω - multiItoQuadVar K 0 ω) ^ 2) P := by
    have hsm : StronglyMeasurable (fun ω ↦ (multiItoQuadVar K b ω - multiItoQuadVar K 0 ω) ^ 2) :=
      ((((isStronglyPredictable_multiItoQuadVar fun i ↦
        (hK i).isStronglyPredictable).stronglyAdapted b).mono (ℱ.le b)).sub
        (((isStronglyPredictable_multiItoQuadVar fun i ↦
          (hK i).isStronglyPredictable).stronglyAdapted 0).mono (ℱ.le 0))).pow 2
    refine (hQ2.const_mul (((b : ℝ) - (a : ℝ)) ^ 4)).mono hsm.aestronglyMeasurable ?_
    filter_upwards [(multiIto_ibp_zero_and_quadVar_le hB hc hH hab).2] with ω ⟨_, hble⟩
    change ‖(multiItoQuadVar K b ω - multiItoQuadVar K 0 ω) ^ 2‖ ≤ _
    rw [multiItoQuadVar_zero_time, sub_zero, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)),
      show ((b : ℝ) - (a : ℝ)) ^ 4 * (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ^ 2 =
        (((b : ℝ) - (a : ℝ)) ^ 2 * (multiItoQuadVar H b ω - multiItoQuadVar H a ω)) ^ 2 by ring]
    exact pow_le_pow_left₀ (multiItoQuadVar_nonneg K b ω) hble 2
  have hae : (fun ω ↦ indepMultiIto hB K b ω - indepMultiIto hB K 0 ω) =ᵐ[P]
      fun ω ↦ ∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume := by
    filter_upwards [hB.integral_Ioc_indepMultiIto_sub_ae_eq hc hH hab,
      hB.indepMultiIto_zero_time_ae_eq hc hK] with ω h1 (h2 : indepMultiIto hB K 0 ω = 0)
    rw [h2, sub_zero]; exact h1.symm
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
    (eLpNorm_congr_ae hae.symm).trans_lt
      (hB.memLp_four_indepMultiIto_sub hc hK (zero_le : (0 : ℝ≥0) ≤ b) hQK2).eLpNorm_lt_top

/-- **Conditional fourth-moment BDG bound on `(a, b]`** for `indepMultiIto` given `ℱ a`. -/
theorem condExp_pow_four_integral_Ioc_indepMultiIto_sub_ae_le
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (hab : a ≤ b)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ^ 2) P) :
    P[fun ω ↦ (∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) ^ 4 | ℱ a] ≤ᵐ[P]
      fun ω ↦ 36 * ((b : ℝ) - (a : ℝ)) ^ 4 *
        P[fun ω' ↦ (multiItoQuadVar H b ω' - multiItoQuadVar H a ω') ^ 2 | ℱ a] ω := by
  have := hB.isProbabilityMeasure
  let K : ι → ℝ≥0 → Ω → ℝ := fun i u ω ↦ (if u ∈ Ioc a b then (b : ℝ) - (u : ℝ) else 0) * H i u ω
  have hK (i : ι) := brownianIntegrable_ite_Ioc_mul_linear (hH i) hab
  obtain ⟨hKa_zero, hqv⟩ := multiIto_ibp_zero_and_quadVar_le hB hc hH hab
  let dH2 : Ω → ℝ := fun ω ↦ (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ^ 2
  have hQK2_le : (fun ω ↦ (multiItoQuadVar K b ω - multiItoQuadVar K a ω) ^ 2) ≤ᵐ[P]
      (((b : ℝ) - (a : ℝ)) ^ 4) • dH2 :=
    hqv.mono fun ω ⟨ha0, hble⟩ ↦ by
      change (multiItoQuadVar K b ω - multiItoQuadVar K a ω) ^ 2 ≤ _
      rw [ha0, sub_zero, Pi.smul_apply, smul_eq_mul, show ((b : ℝ) - (a : ℝ)) ^ 4 * dH2 ω =
        (((b : ℝ) - (a : ℝ)) ^ 2 * (multiItoQuadVar H b ω - multiItoQuadVar H a ω)) ^ 2 by
        dsimp only [dH2]; ring]
      exact pow_le_pow_left₀ (multiItoQuadVar_nonneg K b ω) hble 2
  have hQK2_int : Integrable (fun ω ↦ (multiItoQuadVar K b ω - multiItoQuadVar K a ω) ^ 2) P := by
    have hsm : StronglyMeasurable (fun ω ↦ (multiItoQuadVar K b ω - multiItoQuadVar K a ω) ^ 2) :=
      ((((isStronglyPredictable_multiItoQuadVar fun i ↦
        (hK i).isStronglyPredictable).stronglyAdapted b).mono (ℱ.le b)).sub
        (((isStronglyPredictable_multiItoQuadVar fun i ↦
          (hK i).isStronglyPredictable).stronglyAdapted a).mono (ℱ.le a))).pow 2
    exact (hQ2.smul (((b : ℝ) - (a : ℝ)) ^ 4)).mono hsm.aestronglyMeasurable
      (hQK2_le.mono fun ω hω ↦ by
        dsimp only [dH2] at hω ⊢
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.smul_apply, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        simpa only [Pi.smul_apply, smul_eq_mul] using hω)
  have hibp_4 : (fun ω ↦ (∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) ^ 4) =ᵐ[P]
      fun ω ↦ (indepMultiIto hB K b ω - indepMultiIto hB K a ω) ^ 4 := by
    filter_upwards [hB.integral_Ioc_indepMultiIto_sub_ae_eq hc hH hab, hKa_zero] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, sub_zero]
  filter_upwards [condExp_congr_ae (m := ℱ a) hibp_4,
    hB.condExp_pow_four_indepMultiIto_sub_ae_le hc hK hab hQK2_int,
    condExp_mono (m := ℱ a) hQK2_int (hQ2.smul (((b : ℝ) - (a : ℝ)) ^ 4)) hQK2_le,
    condExp_smul (μ := P) (((b : ℝ) - (a : ℝ)) ^ 4) dH2 (ℱ a)] with ω e1 e2 e3 e4
  rw [e1]; refine e2.trans ?_
  have h4 : P[fun ω' ↦ (multiItoQuadVar K b ω' - multiItoQuadVar K a ω') ^ 2 | ℱ a] ω ≤
      ((b : ℝ) - (a : ℝ)) ^ 4 *
        P[fun ω' ↦ (multiItoQuadVar H b ω' - multiItoQuadVar H a ω') ^ 2 | ℱ a] ω :=
    e3.trans_eq (e4.trans (by simp [dH2, Pi.smul_apply, smul_eq_mul]))
  linarith

/-- **Unconditional fourth-moment BDG bound on `(a, b]`** for `indepMultiIto`. -/
theorem integral_pow_four_integral_Ioc_indepMultiIto_sub_le
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (hab : a ≤ b)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ^ 2) P) :
    ∫ ω, (∫ s in Ioc a b,
        (indepMultiIto hB H s ω - indepMultiIto hB H a ω) ∂nnvolume) ^ 4 ∂P ≤
      36 * ((b : ℝ) - (a : ℝ)) ^ 4 *
        ∫ ω, (multiItoQuadVar H b ω - multiItoQuadVar H a ω) ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  refine (integral_condExp (ℱ.le a)).symm.trans_le ((integral_mono_ae integrable_condExp
    (integrable_condExp.const_mul _)
    (hB.condExp_pow_four_integral_Ioc_indepMultiIto_sub_ae_le hc hH hab hQ2)).trans_eq ?_)
  rw [integral_const_mul, integral_condExp (ℱ.le a)]

end MultiMoments

end ProbabilityTheory.IsFilteredIndepPreBrownian

private lemma isFilteredIndepPreBrownian_unit_fubini {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hW.toIsPreBrownianReal,
    fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S f _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · simp
    · have hS : S = {()} := by ext u; cases u; simp [show () ∈ S by cases x; exact hx]
      subst hS; simp only [Finset.mem_singleton, Finset.prod_singleton]
      congr 1; ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h ↦ h () trivial, fun h u _ ↦ by cases u; exact h⟩
  · exact indep_of_indep_of_le_left (hW.indep_sub hst) fun A ⟨E, hE, hAE⟩ ↦
      ⟨(fun x _ ↦ x : ℝ → Unit → ℝ) ⁻¹' E, (Measurable.of_eval fun _ ↦ measurable_id) hE, hAE⟩

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section OneDimMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0}

/-- **Conditional second-moment bound on `(a, b]`** for `1D` `itoIntegral` given `ℱ a`. -/
theorem condExp_sq_integral_Ioc_itoIntegral_sub_ae_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hab : a ≤ b) :
    P[fun ω ↦ (∫ s in Ioc a b,
        (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) ^ 2 | ℱ a] ≤ᵐ[P]
      fun ω ↦ ((b : ℝ) - (a : ℝ)) ^ 2 *
        P[fun ω' ↦ itoQuadVar H b ω' - itoQuadVar H a ω' | ℱ a] ω := by
  let hB := isFilteredIndepPreBrownian_unit_fubini hW
  simpa only [indepMultiIto_apply, multiItoQuadVar_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] using
    hB.condExp_sq_integral_Ioc_indepMultiIto_sub_ae_le (fun _ ↦ hc) (fun _ ↦ hH) hab

/-- **Unconditional second-moment bound on `(a, b]`** for `1D` `itoIntegral`. -/
theorem integral_sq_integral_Ioc_itoIntegral_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hab : a ≤ b) :
    ∫ ω, (∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) ^ 2 ∂P ≤
      ((b : ℝ) - (a : ℝ)) ^ 2 * ∫ ω, (itoQuadVar H b ω - itoQuadVar H a ω) ∂P := by
  let hB := isFilteredIndepPreBrownian_unit_fubini hW
  simpa only [indepMultiIto_apply, multiItoQuadVar_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] using
    hB.integral_sq_integral_Ioc_indepMultiIto_sub_le (fun _ ↦ hc) (fun _ ↦ hH) hab

/-- **`L⁴(P)` membership of integrated `1D` Itô increments on `(a, b]`**. -/
theorem memLp_four_integral_Ioc_itoIntegral_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hab : a ≤ b)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H b ω - itoQuadVar H a ω) ^ 2) P) :
    MemLp (fun ω ↦ ∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume)
      4 P := by
  let hB := isFilteredIndepPreBrownian_unit_fubini hW
  simpa only [indepMultiIto_apply, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton] using hB.memLp_four_integral_Ioc_indepMultiIto_sub
      (fun _ ↦ hc) (fun _ ↦ hH) hab (by simpa [multiItoQuadVar_apply] using hQ2)

/-- **Conditional fourth-moment BDG bound on `(a, b]`** for `1D` `itoIntegral` given `ℱ a`. -/
theorem condExp_pow_four_integral_Ioc_itoIntegral_sub_ae_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hab : a ≤ b)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H b ω - itoQuadVar H a ω) ^ 2) P) :
    P[fun ω ↦ (∫ s in Ioc a b,
        (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) ^ 4 | ℱ a] ≤ᵐ[P]
      fun ω ↦ 36 * ((b : ℝ) - (a : ℝ)) ^ 4 *
        P[fun ω' ↦ (itoQuadVar H b ω' - itoQuadVar H a ω') ^ 2 | ℱ a] ω := by
  let hB := isFilteredIndepPreBrownian_unit_fubini hW
  simpa only [indepMultiIto_apply, multiItoQuadVar_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] using
    hB.condExp_pow_four_integral_Ioc_indepMultiIto_sub_ae_le
      (fun _ ↦ hc) (fun _ ↦ hH) hab (by simpa [multiItoQuadVar_apply] using hQ2)

/-- **Unconditional fourth-moment BDG bound on `(a, b]`** for `1D` `itoIntegral`. -/
theorem integral_pow_four_integral_Ioc_itoIntegral_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hab : a ≤ b)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H b ω - itoQuadVar H a ω) ^ 2) P) :
    ∫ ω, (∫ s in Ioc a b, (hW.itoIntegral H s ω - hW.itoIntegral H a ω) ∂nnvolume) ^ 4 ∂P ≤
      36 * ((b : ℝ) - (a : ℝ)) ^ 4 * ∫ ω, (itoQuadVar H b ω - itoQuadVar H a ω) ^ 2 ∂P := by
  let hB := isFilteredIndepPreBrownian_unit_fubini hW
  simpa only [indepMultiIto_apply, multiItoQuadVar_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] using
    hB.integral_pow_four_integral_Ioc_indepMultiIto_sub_le
      (fun _ ↦ hc) (fun _ ↦ hH) hab (by simpa [multiItoQuadVar_apply] using hQ2)

end OneDimMoments

end TauCeti.Probability.IsFilteredPreBrownianReal

end IntegrationByPartsIoc

end
end
