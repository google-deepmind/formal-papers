/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Weak Lower Semicontinuity and Embedding Invariance of Kullback–Leibler Divergence
Pushforward invariance of `InformationTheory.klDiv` under measurable embeddings and continuous
injective maps between standard Borel spaces, the Donsker–Varadhan variational lower bound, weak
lower semicontinuity of `klDiv` on second-countable metric spaces, and bounded continuous
expectations under convergence in probability (all under standard Lean axioms).
## Main results
- `PaperLib.InformationTheory.klDiv_map_eq_of_measurableEmbedding`
- `PaperLib.InformationTheory.klDiv_map_eq_of_continuous_injective_standardBorel`
- `PaperLib.InformationTheory.donskerVaradhan_le_klDiv`
- `PaperLib.InformationTheory.klDiv_le_of_tendsto_integral_bcf`
- `PaperLib.InformationTheory.tendsto_integral_bcf_of_tendsto_inProb`
## References
- M. D. Donsker & S. R. S. Varadhan, *Comm. Pure Appl. Math.* **28** (1975), 279–301,
  `doi:10.1002/cpa.3160280206`.
- P. Dupuis & R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*, Wiley,
  1997, `ISBN 978-0-471-07672-8`, `doi:10.1002/9781118165904`.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  `ISBN 978-0-471-19745-4`, `doi:10.1002/9780470316962`.
- A. S. Kechris, *Classical Descriptive Set Theory*, GTM **156**, Springer, 1995,
  `ISBN 978-0-387-94374-9`, `doi:10.1007/978-1-4612-4190-4`.
* Thomas A. Courtade, Max Fathi, *HWI inequalities in discrete spaces via couplings*,
  arXiv:2312.01368 (2023) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PaperLib.InformationTheory

private lemma integrable_of_abs_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x ↦ by
  simpa [Real.norm_eq_abs] using hC x)

private lemma integrable_exp_of_abs_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ Real.exp (f x)) μ :=
  Integrable.of_bound (Real.measurable_exp.comp hf).aestronglyMeasurable (Real.exp C)
    (ae_of_all μ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self (f x)).trans (hC x)))

private lemma integrable_of_nonneg_ofReal_lt {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ∞) : Integrable f μ := ⟨hf.aestronglyMeasurable, by
  rw [hasFiniteIntegral_iff_eNorm, show (∫⁻ x, ‖f x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ from
    lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x)]]; exact hlt⟩

/-- Exact invariance of `InformationTheory.klDiv` under pushforward by a `MeasurableEmbedding`
for finite measures. -/
theorem klDiv_map_eq_of_measurableEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    _root_.InformationTheory.klDiv (μ.map f) (ν.map f) = _root_.InformationTheory.klDiv μ ν := by
  by_cases hα : IsEmpty α
  · simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν]
  · rw [not_isEmpty_iff] at hα; classical
    let x₀ : α := Classical.arbitrary α
    let g : β → α := fun y ↦ if hy : ∃ x, f x = y then hy.choose else x₀
    have hg_inv : ∀ x, g (f x) = x := fun x ↦ by
      have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
      simp only [g, hx, ↓reduceDIte]; exact hf.injective hx.choose_spec
    have hg_meas : Measurable g := fun s hs ↦ by
      by_cases hx₀ : x₀ ∈ s
      · rw [show g ⁻¹' s = f '' s ∪ (range f)ᶜ by
          ext y; simp only [mem_preimage, mem_union, mem_image, mem_compl_iff, mem_range, g]
          split_ifs with hy
          · exact ⟨fun hm ↦ Or.inl ⟨hy.choose, hm, hy.choose_spec⟩, fun h ↦ h.elim
              (fun ⟨x, hx, hxy⟩ ↦ (hf.injective (hy.choose_spec.trans hxy.symm)) ▸ hx)
              (fun hnr ↦ absurd hy hnr)⟩
          · simp [hx₀, hy]]
        exact (hf.measurableSet_image' hs).union hf.measurableSet_range.compl
      · rw [show g ⁻¹' s = f '' s by
          ext y; simp only [mem_preimage, mem_image, g]; split_ifs with hy
          · exact ⟨fun hm ↦ ⟨hy.choose, hm, hy.choose_spec⟩,
              fun ⟨x, hx, hxy⟩ ↦ (hf.injective (hy.choose_spec.trans hxy.symm)) ▸ hx⟩
          · simp only [hx₀, false_iff, not_exists, not_and]; exact fun x _ hxy ↦ hy ⟨x, hxy⟩]
        exact hf.measurableSet_image' hs
    refine le_antisymm (_root_.InformationTheory.klDiv_map_le μ ν hf.measurable) ?_
    have hback := _root_.InformationTheory.klDiv_map_le (μ.map f) (ν.map f) hg_meas
    rw [Measure.map_map hg_meas hf.measurable, Measure.map_map hg_meas hf.measurable] at hback
    simpa [show g ∘ f = id from funext hg_inv] using hback

/-- Exact invariance of `InformationTheory.klDiv` under pushforward by a continuous injective map
between standard Borel spaces for finite Borel measures. -/
theorem klDiv_map_eq_of_continuous_injective_standardBorel
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [StandardBorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [StandardBorelSpace β] {f : α → β} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    _root_.InformationTheory.klDiv (μ.map f) (ν.map f) = _root_.InformationTheory.klDiv μ ν :=
  klDiv_map_eq_of_measurableEmbedding (hf_cont.measurable.measurableEmbedding hf_inj) μ ν

/-- Donsker–Varadhan variational lower bound on `InformationTheory.klDiv` for bounded measurable
functions and probability measures. -/
theorem donskerVaradhan_le_klDiv {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (φ : E → ℝ) (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ENNReal.ofReal ((∫ x, φ x ∂μ) - Real.log (∫ x, Real.exp (φ x) ∂ν)) ≤
      _root_.InformationTheory.klDiv μ ν :=
  let ⟨_, hC⟩ := hφ_bdd; TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (integrable_of_abs_le μ hφ_meas hC) (integrable_exp_of_abs_le ν hφ_meas hC)

private lemma variational_bcf_le_of_tendsto {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ_n : ℕ → Measure E) (μ ν : Measure E)
    [∀ n, IsProbabilityMeasure (μ_n n)] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) (htend : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μ_n n)) atTop (nhds (∫ x, f x ∂μ)))
    (hkl : ∀ n, _root_.InformationTheory.klDiv (μ_n n) ν ≤ ENNReal.ofReal B)
    (f : BoundedContinuousFunction E ℝ) :
    (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν) ≤ B :=
  le_of_tendsto ((htend f).sub_const _) <| Eventually.of_forall fun n ↦
    (ENNReal.ofReal_le_ofReal_iff hB).mp ((donskerVaradhan_le_klDiv (μ_n n) ν f
      f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_coe_le_norm x⟩).trans (hkl n))

private lemma ac_of_variational_bcf_le {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}
    (hvar : ∀ f : BoundedContinuousFunction E ℝ,
      (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν) ≤ B) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA_meas hνA ↦ ?_; by_contra hμA
  have _ := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  have _ := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  obtain ⟨F, hFA, hF_closed, hF_pos⟩ := hA_meas.exists_lt_isClosed_of_ne_top (measure_ne_top μ A)
    (pos_iff_ne_zero.mpr hμA)
  have hmF : 0 < μ.real F := ENNReal.toReal_pos hF_pos.ne' (measure_ne_top μ F)
  let M : ℝ := max 1 ((B + Real.log 2 + 1) / μ.real F)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt : B + Real.log 2 < M * μ.real F := by
    linarith [(div_le_iff₀ hmF).mp (le_max_right (1 : ℝ) ((B + Real.log 2 + 1) / μ.real F))]
  obtain ⟨U, hFU, hU_open, hνU⟩ := Set.exists_isOpen_lt_of_lt F (ENNReal.ofReal (Real.exp (-M)))
    (by rw [measure_mono_null hFA hνA]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  obtain ⟨ψ, hψ_zero, hψ_one, hψ_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hU_open.isClosed_compl hF_closed (Set.disjoint_compl_left_iff_subset.mpr hFU)
  have hf_bdd : ∀ x, |M * ψ x| ≤ M := fun x ↦ by
    rw [abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hψ_Icc x).1]
    exact mul_le_of_le_one_right hM_pos.le (hψ_Icc x).2
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ M * ψ x)
    (continuous_const.mul ψ.continuous) M hf_bdd
  have hμ_lb : M * μ.real F ≤ ∫ x, f x ∂μ := by
    rw [← show ∫ x in F, f x ∂μ = M * μ.real F by
      rw [setIntegral_congr_fun hF_closed.measurableSet fun x hx ↦ by
        change M * ψ x = M; rw [hψ_one hx, Pi.one_apply, mul_one]]; simp [Measure.real, mul_comm]]
    exact setIntegral_le_integral (integrable_of_abs_le μ f.continuous.measurable hf_bdd)
      (ae_of_all μ fun x ↦ mul_nonneg hM_pos.le (hψ_Icc x).1)
  have hexp_int := integrable_exp_of_abs_le ν f.continuous.measurable hf_bdd
  have hexp_lb : 1 ≤ ∫ x, Real.exp (f x) ∂ν := by
    rw [← show (∫ _ : E, (1 : ℝ) ∂ν) = 1 by simp [Measure.real]]
    exact integral_mono (integrable_const 1) hexp_int fun x ↦
      Real.one_le_exp (mul_nonneg hM_pos.le (hψ_Icc x).1)
  have hexp_ub : ∫ x, Real.exp (f x) ∂ν ≤ 2 := by
    rw [← integral_add_compl hU_open.measurableSet hexp_int]
    have hU_le : ∫ x in U, Real.exp (f x) ∂ν ≤ 1 := calc
      ∫ x in U, Real.exp (f x) ∂ν ≤ Real.exp M * ν.real U :=
        (setIntegral_mono_on hexp_int.integrableOn (integrable_const (Real.exp M))
          hU_open.measurableSet fun x _ ↦ Real.exp_le_exp.mpr
            (mul_le_of_le_one_right hM_pos.le (hψ_Icc x).2)).trans_eq
          (by simp [Measure.real, mul_comm])
      _ ≤ Real.exp M * Real.exp (-M) := mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hνU.le) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hUc_le : ∫ x in Uᶜ, Real.exp (f x) ∂ν ≤ 1 := by
      rw [setIntegral_congr_fun hU_open.isClosed_compl.measurableSet fun x hx ↦
        by change Real.exp (M * ψ x) = 1; rw [hψ_zero hx, Pi.zero_apply, mul_zero, Real.exp_zero]]
      simpa [Measure.real] using measureReal_mono (μ := ν) (Set.subset_univ Uᶜ)
    linarith
  linarith [hvar f, Real.log_le_log (by linarith) hexp_ub]

private lemma abs_exp_sub_exp_le_of_le {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
  calc Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    _ ≤ Real.exp C * (b - a) := (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_pos b).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab))

private lemma variational_trunc_le_of_bcf {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {B : ℝ} (hvar : ∀ f : BoundedContinuousFunction E ℝ,
      (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν) ≤ B)
    (φ : E → ℝ) (hφ_meas : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ_bdd : ∀ x, |φ x| ≤ C) :
    (∫ x, φ x ∂μ) - Real.log (∫ x, Real.exp (φ x) ∂ν) ≤ B := by
  let ρ : Measure E := μ + ν; have _ : IsFiniteMeasure ρ := inferInstance
  have _ := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ρ
  have hφ_memLp : MemLp φ 1 ρ := MemLp.of_bound hφ_meas.aestronglyMeasurable C
    (ae_of_all ρ fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bdd x)
  have hdense := Lp.boundedContinuousFunction_dense ℝ ρ (p := 1) (by norm_num)
  have h_abs_int : ∀ (h : BoundedContinuousFunction E ℝ) (K : ℝ), (∀ x, |h x| ≤ K) →
      Integrable (fun x ↦ |h x - φ x|) ρ := fun h K hK ↦
    integrable_of_abs_le ρ (continuous_abs.measurable.comp (h.continuous.measurable.sub hφ_meas))
      (C := K + C) fun x ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hK x) (hφ_bdd x))
  have hseq : ∀ k : ℕ, ∃ f : BoundedContinuousFunction E ℝ,
      (∀ x, |f x| ≤ C) ∧ ∫ x, |f x - φ x| ∂ρ < 1 / (k + 1 : ℝ) := fun k ↦ by
    obtain ⟨h_lp, hh_mem, hdist⟩ := hdense.exists_dist_lt (hφ_memLp.toLp φ)
      (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
    obtain ⟨h₀, hh₀⟩ := Lp.mem_boundedContinuousFunction_iff.mp hh_mem
    have hf_bdd : ∀ x, |max (-C) (min C (h₀ x))| ≤ C := fun x ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩
    let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max (-C) (min C (h₀ x)))
      (continuous_const.max (continuous_const.min h₀.continuous)) C hf_bdd
    refine ⟨f, hf_bdd, ?_⟩
    have hpt : ∀ x, |f x - φ x| ≤ |h₀ x - φ x| := fun x ↦ by
      have hx := abs_le.mp (hφ_bdd x); change |max (-C) (min C (h₀ x)) - φ x| ≤ |h₀ x - φ x|
      rcases le_total (h₀ x) C with hleC | hC_le
      · rw [min_eq_right hleC]; rcases le_total (-C) (h₀ x) with hge | hle
        · rw [max_eq_right hge]
        · rw [max_eq_left hle, abs_of_nonpos (by linarith), neg_sub]
          linarith [neg_le_abs (h₀ x - φ x)]
      · rw [min_eq_left hC_le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        exact le_trans (by linarith) (le_abs_self (h₀ x - φ x))
    have h_int_sub := h_abs_int h₀ ‖h₀‖ fun x ↦ h₀.norm_coe_le_norm x
    have hle_lp : ∫ x, |h₀ x - φ x| ∂ρ = dist (hφ_memLp.toLp φ) h_lp := by
      rw [dist_comm, dist_eq_norm, Lp.norm_def]
      have hae : (fun x ↦ h₀ x - φ x) =ᵐ[ρ] ↑(h_lp - hφ_memLp.toLp φ) := by
        have h1 : (↑h_lp : E → ℝ) =ᵐ[ρ] h₀ := by
          have := ContinuousMap.coeFn_toAEEqFun ρ h₀.toContinuousMap; rwa [hh₀] at this
        filter_upwards [h1.symm, hφ_memLp.coeFn_toLp, Lp.coeFn_sub h_lp (hφ_memLp.toLp φ)]
          with x hx1 hx2 hx3; rw [hx3, Pi.sub_apply, hx1, hx2]
      rw [show eLpNorm (↑(h_lp - hφ_memLp.toLp φ)) 1 ρ = ∫⁻ x, ‖h₀ x - φ x‖ₑ ∂ρ by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          exact lintegral_congr_ae (hae.symm.mono fun x hx ↦ by
            change ‖(↑(h_lp - hφ_memLp.toLp φ) : E → ℝ) x‖ₑ = _; rw [hx]),
        show (∫⁻ x, ‖h₀ x - φ x‖ₑ ∂ρ) = ∫⁻ x, ENNReal.ofReal |h₀ x - φ x| ∂ρ from
          lintegral_congr fun x ↦ by simp [Real.eNorm_eq_ofReal_abs],
        ← ofReal_integral_eq_lintegral_ofReal h_int_sub (ae_of_all ρ fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact (integral_mono (h_abs_int f C hf_bdd) h_int_sub hpt).trans_lt (hle_lp.trans_lt hdist)
  choose fk hfk_bdd hfk_int using hseq
  have hρ_tend : Tendsto (fun k ↦ ∫ x, |fk k x - φ x| ∂ρ) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun k ↦ (hfk_int k).le)
  have hμ_tend : Tendsto (fun k ↦ ∫ x, fk k x ∂μ) atTop (nhds (∫ x, φ x ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hρ_tend (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, ← integral_sub (integrable_of_abs_le μ (fk k).continuous.measurable
      (hfk_bdd k)) (integrable_of_abs_le μ hφ_meas hφ_bdd)]
    exact abs_integral_le_integral_abs.trans (integral_mono_measure (Measure.le_add_right le_rfl)
      (ae_of_all _ fun _ ↦ abs_nonneg _) (h_abs_int (fk k) C (hfk_bdd k)))
  have hν_tend : Tendsto (fun k ↦ ∫ x, Real.exp (fk k x) ∂ν) atTop
      (nhds (∫ x, Real.exp (φ x) ∂ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hρ_tend.const_mul (Real.exp C))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, ← integral_sub (integrable_exp_of_abs_le ν (fk k).continuous.measurable
      (hfk_bdd k)) (integrable_exp_of_abs_le ν hφ_meas hφ_bdd)]
    have hexp_le : Integrable (fun x ↦ |Real.exp (fk k x) - Real.exp (φ x)|) ν :=
      integrable_of_abs_le ν (continuous_abs.measurable.comp
        ((Real.measurable_exp.comp (fk k).continuous.measurable).sub
          (Real.measurable_exp.comp hφ_meas))) (C := Real.exp C + Real.exp C) fun x ↦ by
        rw [abs_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
          [rw [abs_of_pos (Real.exp_pos _)]; rw [abs_of_pos (Real.exp_pos _)]] <;>
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
            first | exact hfk_bdd k x | exact hφ_bdd x))
    have h2 := integral_mono hexp_le (((h_abs_int (fk k) C (hfk_bdd k)).mono_measure
      (Measure.le_add_left le_rfl)).const_mul (Real.exp C)) fun x ↦ abs_exp_sub_exp_le_of_le
        ((le_abs_self _).trans (hfk_bdd k x)) ((le_abs_self _).trans (hφ_bdd x))
    exact abs_integral_le_integral_abs.trans (h2.trans ((le_of_eq (integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.le_add_left le_rfl)
        (ae_of_all _ fun _ ↦ abs_nonneg _) (h_abs_int (fk k) C (hfk_bdd k))) (Real.exp_pos C).le)))
  have hpos_int : 0 < ∫ x, Real.exp (φ x) ∂ν := lt_of_lt_of_le (Real.exp_pos (-C)) <| by
    rw [← show (∫ _ : E, Real.exp (-C) ∂ν) = Real.exp (-C) by simp [Measure.real]]
    exact integral_mono (integrable_const _) (integrable_exp_of_abs_le ν hφ_meas hφ_bdd) fun x ↦
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hφ_bdd x)).1])
  exact le_of_tendsto (hμ_tend.sub ((Real.continuousAt_log hpos_int.ne').tendsto.comp hν_tend))
    (Eventually.of_forall fun k ↦ hvar (fk k))

/-- **Weak lower semicontinuity of Kullback–Leibler divergence** on a second-countable metric
space: if probability measures `μ_n` converge weakly to `μ` (`∫ f dμ_n → ∫ f dμ` for every
`f : BoundedContinuousFunction E ℝ`) and `klDiv (μ_n n) ν ≤ ENNReal.ofReal B` with `0 ≤ B`,
then `klDiv μ ν ≤ ENNReal.ofReal B`. -/
theorem klDiv_le_of_tendsto_integral_bcf {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ_n : ℕ → Measure E) (μ ν : Measure E)
    [∀ n, IsProbabilityMeasure (μ_n n)] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B)
    (htend : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μ_n n)) atTop (nhds (∫ x, f x ∂μ)))
    (hkl : ∀ n, _root_.InformationTheory.klDiv (μ_n n) ν ≤ ENNReal.ofReal B) :
    _root_.InformationTheory.klDiv μ ν ≤ ENNReal.ofReal B := by
  have hvar := variational_bcf_le_of_tendsto μ_n μ ν hB htend hkl
  have h_ac : μ ≪ ν := ac_of_variational_bcf_le μ ν hvar
  let g : E → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal; have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦
    ENNReal.toReal_nonneg
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hg_int_ν : ∫ x, g x ∂ν = 1 := by
    rw [integral_toReal (Measure.measurable_rnDeriv μ ν).aemeasurable (Measure.rnDeriv_lt_top μ ν),
      Measure.lintegral_rnDeriv h_ac]; simp
  have hg_pos_ae : ∀ᵐ x ∂μ, 0 < g x := by
    have h_nz : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≠ 0 := by
      rw [ae_iff, show μ {x | ¬ μ.rnDeriv ν x ≠ 0} =
          ∫⁻ x in {x | μ.rnDeriv ν x = 0}, μ.rnDeriv ν x ∂ν by
        simpa using (Measure.setLIntegral_rnDeriv h_ac {x | μ.rnDeriv ν x = 0}).symm]
      have hS : MeasurableSet {x | μ.rnDeriv ν x = 0} :=
        (Measure.measurable_rnDeriv μ ν) (measurableSet_singleton 0)
      rw [setLIntegral_eq_zero_iff' hS (Measure.measurable_rnDeriv μ ν).aemeasurable]
      exact ae_of_all _ fun _ hx ↦ hx
    filter_upwards [h_ac ((Measure.rnDeriv_lt_top μ ν).mono fun _ hx ↦ hx.ne), h_nz]
      with x hnt hnz; exact ENNReal.toReal_pos hnz hnt
  let c : ℕ → E → ℝ := fun n x ↦ min (n + 1 : ℝ) (max (1 / (n + 1 : ℝ)) (g x))
  let φ : ℕ → E → ℝ := fun n x ↦ Real.log (c n x)
  have inv_le_one : ∀ k : ℕ, 1 / (k + 1 : ℝ) ≤ 1 := fun k ↦
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos k)
  have hc_pos : ∀ (n : ℕ) (x : E), 0 < c n x := fun _ _ ↦
    lt_min (by positivity) (lt_max_of_lt_left (by positivity))
  have hc_Icc : ∀ (n : ℕ) (x : E), c n x ∈ Icc (1 / (n + 1 : ℝ)) (n + 1 : ℝ) := fun n _ ↦
    ⟨le_min ((inv_le_one n).trans (by exact_mod_cast Nat.succ_pos n)) (le_max_left _ _),
      min_le_left _ _⟩
  have hφ_bdd : ∀ (n : ℕ) (x : E), |φ n x| ≤ Real.log (n + 1 : ℝ) := fun n x ↦ by
    have hlo : -Real.log (n + 1 : ℝ) ≤ φ n x := by
      rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) (hc_Icc n x).1
    exact abs_le.mpr ⟨hlo, Real.log_le_log (hc_pos n x) (hc_Icc n x).2⟩
  have hφ_meas : ∀ n, Measurable (φ n) := fun _ ↦
    Real.measurable_log.comp (measurable_const.min (measurable_const.max hg_meas))
  have hc_ev : ∀ x, 0 < g x → ∀ᶠ n : ℕ in atTop, c n x = g x := fun x hgx ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hgx; obtain ⟨N₂, hN₂⟩ := exists_nat_gt (g x)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hlo : 1 / (n + 1 : ℝ) ≤ g x := (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_of_max_le_left hn))).trans hN₁.le
    have hhi : g x ≤ (n + 1 : ℝ) :=
      hN₂.le.trans (by exact_mod_cast (le_of_max_le_right hn).trans (Nat.le_succ n))
    simp only [c, max_eq_right hlo, min_eq_right hhi]
  have hφ_var : ∀ n, (∫ x, φ n x ∂μ) - Real.log (∫ x, c n x ∂ν) ≤ B := fun n ↦ by
    have h := variational_trunc_le_of_bcf μ ν hvar (φ n) (hφ_meas n)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (hφ_bdd n)
    rwa [show (fun x ↦ Real.exp (φ n x)) = c n from funext fun x ↦ Real.exp_log (hc_pos n x)] at h
  have hc_tend : Tendsto (fun n ↦ ∫ x, c n x ∂ν) atTop (nhds 1) := by
    rw [← hg_int_ν]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 1 + g x)
      (fun _ ↦ (measurable_const.min (measurable_const.max hg_meas)).aestronglyMeasurable)
      ((integrable_const 1).add Measure.integrable_toReal_rnDeriv)
      (fun n ↦ ae_of_all ν fun x ↦ ?_) (ae_of_all ν fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (hc_pos n x)]
      exact (min_le_right _ _).trans (max_le (by linarith [inv_le_one n, hg_nn x]) (by linarith))
    · by_cases hgx : g x = 0
      · simp_rw [show ∀ n, c n x = 1 / (n + 1 : ℝ) from fun n ↦ by
          simp only [c, hgx, max_eq_left (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))]
          rw [min_eq_right ((hc_Icc n x).1.trans (hc_Icc n x).2)], hgx]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact tendsto_const_nhds.congr' ((hc_ev x (lt_of_le_of_ne (hg_nn x)
          (Ne.symm hgx))).mono fun n hn ↦ hn.symm)
  have hlog_tend : Tendsto (fun n ↦ Real.log (∫ x, c n x ∂ν)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hc_tend
  let φ_neg : ℕ → E → ℝ := fun n x ↦ max (-φ n x) 0
  let g_neg : E → ℝ := fun x ↦ max (-Real.log (g x)) 0
  have hg_neg_int : Integrable g_neg μ := by
    have hgm : Measurable g_neg := (Real.measurable_log.comp hg_meas).neg.max measurable_const
    refine integrable_of_nonneg_ofReal_lt hgm (fun _ ↦ le_max_right _ _)
      (lt_of_le_of_lt ?_ (by simp : ∫⁻ _ : E, ENNReal.ofReal (Real.exp (-1)) ∂ν < ∞))
    conv_lhs => rw [(Measure.withDensity_rnDeriv_eq μ ν h_ac).symm]
    rw [show ∫⁻ x, ENNReal.ofReal (g_neg x) ∂ν.withDensity (μ.rnDeriv ν) =
        ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (g_neg x) ∂ν from
      lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv μ ν)
        (ENNReal.measurable_ofReal.comp hgm)]
    refine lintegral_mono_ae ?_; filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hnt
    by_cases hx0 : μ.rnDeriv ν x = 0
    · simp [hx0]
    · have hgx_pos : 0 < g x := ENNReal.toReal_pos hx0 hnt.ne
      rw [(ENNReal.ofReal_toReal hnt.ne).symm, ← ENNReal.ofReal_mul hgx_pos.le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hgx1 : g x ≤ 1
      · simp only [g_neg, max_eq_left (neg_nonneg.mpr (Real.log_nonpos hgx_pos.le hgx1))]
        have h1 := Real.add_one_le_exp (-1 - Real.log (g x))
        rw [Real.exp_sub, Real.exp_log hgx_pos, le_div_iff₀ hgx_pos] at h1; linarith
      · simp only [g_neg, max_eq_right (neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge hgx1))),
          mul_zero]; exact (Real.exp_pos _).le
  have hφ_neg_tend : Tendsto (fun n ↦ ∫ x, φ_neg n x ∂μ) atTop (nhds (∫ x, g_neg x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g_neg
      (fun n ↦ ((hφ_meas n).neg.max measurable_const).aestronglyMeasurable) hg_neg_int
      (fun n ↦ ?_) ?_
    · filter_upwards [hg_pos_ae] with x hgx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      by_cases hgx1 : g x ≤ 1
      · exact max_le ((neg_le_neg (Real.log_le_log hgx (le_min (hgx1.trans (by
          exact_mod_cast Nat.succ_pos n)) (le_max_right _ _)))).trans (le_max_left _ _))
          (le_max_right _ _)
      · have h1 : (1 : ℝ) ≤ c n x :=
          le_min (by exact_mod_cast Nat.succ_pos n) (le_max_of_le_right (le_of_not_ge hgx1))
        exact max_le (by linarith [Real.log_nonneg h1, le_max_right (-Real.log (g x)) 0])
          (le_max_right _ _)
    · filter_upwards [hg_pos_ae] with x hgx
      exact tendsto_const_nhds.congr' ((hc_ev x hgx).mono fun n hn ↦ by simp [φ_neg, g_neg, φ, hn])
  let φ_pos : ℕ → E → ℝ := fun n x ↦ max (φ n x) 0
  let g_pos : E → ℝ := fun x ↦ max (Real.log (g x)) 0; let I_neg : ℝ := ∫ x, g_neg x ∂μ
  have hφ_pos_mono : Monotone φ_pos := fun m n hmn x ↦ by
    by_cases hgx1 : 1 ≤ g x
    · apply max_le_max _ le_rfl; simp only [φ, c, max_eq_right ((inv_le_one m).trans hgx1),
        max_eq_right ((inv_le_one n).trans hgx1)]
      exact Real.log_le_log (lt_min (by positivity) (by positivity))
        (min_le_min (by exact_mod_cast Nat.add_le_add_right hmn 1) le_rfl)
    · change max (φ m x) 0 ≤ max (φ n x) 0
      rw [max_eq_right (Real.log_nonpos (hc_pos m x).le (min_le_of_right_le (max_le
          (inv_le_one m) (le_of_not_ge hgx1)))), max_eq_right (Real.log_nonpos (hc_pos n x).le
            (min_le_of_right_le (max_le (inv_le_one n) (le_of_not_ge hgx1))))]
  have hφ_pm_int : ∀ n, Integrable (φ_pos n) μ ∧ Integrable (φ_neg n) μ := fun n ↦
    ⟨integrable_of_abs_le μ ((hφ_meas n).max measurable_const) fun x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hφ_bdd n x))
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)),
    integrable_of_abs_le μ ((hφ_meas n).neg.max measurable_const) fun x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [(abs_le.mp (hφ_bdd n x)).1])
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))⟩
  have hφ_pos_ub : ∀ n, ∫ x, φ_pos n x ∂μ ≤ B + I_neg := fun n ↦ by
    have h_le_rhs : ∀ k, ∫ x, φ_pos k x ∂μ ≤ B + Real.log (∫ x, c k x ∂ν) + ∫ x, φ_neg k x ∂μ :=
      fun k ↦ by
        have hsplit : φ_pos k = fun x ↦ φ k x + φ_neg k x := funext fun x ↦ by
          simp only [φ_pos, φ_neg]
          cases le_total (φ k x) 0 with | inl h => simp [h] | inr h => simp [h]
        rw [hsplit, integral_add (integrable_of_abs_le μ (hφ_meas k) (hφ_bdd k)) (hφ_pm_int k).2]
        linarith [hφ_var k]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using (tendsto_const_nhds.add hlog_tend).add hφ_neg_tend)
      ((eventually_ge_atTop n).mono fun k hk ↦ (integral_mono (hφ_pm_int n).1
        (hφ_pm_int k).1 (hφ_pos_mono hk)).trans (h_le_rhs k))
  have hg_pos_lint : ∫⁻ x, ENNReal.ofReal (g_pos x) ∂μ ≤ ENNReal.ofReal (B + I_neg) := by
    have h_ae_sup : (fun x ↦ ENNReal.ofReal (g_pos x)) =ᵐ[μ]
        fun x ↦ ⨆ n, ENNReal.ofReal (φ_pos n x) := by
      filter_upwards [hg_pos_ae] with x hgx
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
      · obtain ⟨n, hn⟩ := (hc_ev x hgx).exists; exact (show φ_pos n x = g_pos x by
          simp [φ_pos, g_pos, φ, hn]) ▸ le_iSup (fun m ↦ ENNReal.ofReal (φ_pos m x)) n
      · by_cases hgx1 : 1 ≤ g x
        · exact max_le_max (Real.log_le_log (hc_pos n x)
            (min_le_of_right_le (max_le ((inv_le_one n).trans hgx1) le_rfl))) le_rfl
        · exact (max_le (Real.log_nonpos (hc_pos n x).le (min_le_of_right_le (max_le
            (inv_le_one n) (le_of_not_ge hgx1)))) le_rfl).trans (le_max_right _ _)
    rw [lintegral_congr_ae h_ae_sup, lintegral_iSup (f := fun n x ↦ ENNReal.ofReal (φ_pos n x))
      (fun n ↦ ENNReal.measurable_ofReal.comp ((hφ_meas n).max measurable_const))
      (fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (hφ_pos_mono hmn x))]
    exact iSup_le fun n ↦ by rw [← ofReal_integral_eq_lintegral_ofReal (hφ_pm_int n).1
      (ae_of_all μ fun _ ↦ le_max_right _ _)]; exact ENNReal.ofReal_le_ofReal (hφ_pos_ub n)
  have hg_pos_int : Integrable g_pos μ := integrable_of_nonneg_ofReal_lt
    ((Real.measurable_log.comp hg_meas).max measurable_const) (fun _ ↦ le_max_right _ _)
    (lt_of_le_of_lt hg_pos_lint ENNReal.ofReal_lt_top)
  have h_llr_eq : llr μ ν = fun x ↦ g_pos x - g_neg x := by
    ext x; rw [llr_def]; simp only [g_pos, g_neg, g]
    cases le_total (Real.log (μ.rnDeriv ν x).toReal) 0 with | inl h => simp [h] | inr h => simp [h]
  have h_llr_le : ∫ x, llr μ ν x ∂μ ≤ B := by
    rw [h_llr_eq, integral_sub hg_pos_int hg_neg_int]
    have hI_nn : 0 ≤ I_neg := integral_nonneg fun _ ↦ le_max_right _ _
    linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith)).mp <|
      (ofReal_integral_eq_lintegral_ofReal hg_pos_int (ae_of_all μ fun _ ↦ le_max_right _ _)) ▸
        hg_pos_lint]
  rw [_root_.InformationTheory.klDiv_of_ac_of_integrable h_ac
      (h_llr_eq ▸ hg_pos_int.sub hg_neg_int), show ν.real univ = 1 from by simp [Measure.real],
    show μ.real univ = 1 from by simp [Measure.real], add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal h_llr_le

/-- Convergence of integrals of bounded continuous functions on a metric Borel space from
convergence in probability. -/
theorem tendsto_integral_bcf_of_tendsto_inProb {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (X_n : ℕ → Ω → E) (X : Ω → E)
    (hXn_meas : ∀ n, Measurable (X_n n)) (hX_meas : Measurable X)
    (hinProb : ∀ ε > 0, Tendsto (fun n ↦ P {ω | ε ≤ dist (X_n n ω) (X ω)}) atTop (nhds 0))
    (f : BoundedContinuousFunction E ℝ) :
    Tendsto (fun n ↦ ∫ ω, f (X_n n ω) ∂P) atTop (nhds (∫ ω, f (X ω) ∂P)) := by
  have _ := hX_meas; refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hprob : ∀ k : ℕ, ∃ m : ℕ,
      P {ω | (1 / 2 : ℝ) ^ k ≤ dist (X_n (ns m) ω) (X ω)} < (1 / 2 : ℝ≥0∞) ^ k := fun k ↦
    ((hinProb ((1 / 2 : ℝ) ^ k) (by positivity)).comp hns |>.eventually
      (eventually_lt_nhds (ENNReal.pow_pos (by simp) k))).exists
  choose ms hms using hprob; refine ⟨ms, ?_⟩
  let A : ℕ → Set Ω := fun k ↦ {ω | (1 / 2 : ℝ) ^ k ≤ dist (X_n (ns (ms k)) ω) (X ω)}
  have hsum_ne_top : ∑' k, P (A k) ≠ ∞ := by
    have hgeom : ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k = 2 := by rw [ENNReal.tsum_geometric]; norm_num
    exact ((tsum_le_tsum fun k ↦ (hms k).le).trans_eq hgeom).trans_lt (by norm_num) |>.ne
  have hae_tend : ∀ᵐ ω ∂P, Tendsto (fun k ↦ f (X_n (ns (ms k)) ω)) atTop (nhds (f (X ω))) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_limsup_atTop_eq_zero hsum_ne_top)] with ω hω
    have hnot : ∃ K, ∀ k ≥ K, dist (X_n (ns (ms k)) ω) (X ω) < (1 / 2 : ℝ) ^ k := by
      simpa [A, Filter.limsup_eq_iInf_iSup_of_nat, not_forall, not_exists] using hω
    have hlim : Tendsto (fun k ↦ X_n (ns (ms k)) ω) atTop (nhds (X ω)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨K₂, hK₂⟩ := hnot; refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      calc dist (X_n (ns (ms k)) ω) (X ω) < (1 / 2 : ℝ) ^ k := hK₂ k (le_of_max_le_right hk)
        _ ≤ (1 / 2 : ℝ) ^ K₁ := pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (le_of_max_le_left hk)
        _ < ε := hK₁
    exact (f.continuous.tendsto (X ω)).comp hlim
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.measurable.comp (hXn_meas (ns (ms k)))).aestronglyMeasurable)
    (integrable_const ‖f‖) (fun k ↦ ae_of_all P fun ω ↦ f.norm_coe_le_norm (X_n (ns (ms k)) ω))
    hae_tend

private lemma klDiv_le_of_le_smul {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (hC : 1 ≤ C)
    (hle : μ ≤ ENNReal.ofReal C • ν) :
    _root_.InformationTheory.klDiv μ ν ≤ ENNReal.ofReal (Real.log C) := by
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    simpa [hs] using Measure.le_iff'.mp hle s
  have hrn : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal C := by
    by_contra hnot; let S := {x | ENNReal.ofReal C < μ.rnDeriv ν x}
    have h_diff : 0 < ∫⁻ x in S, (μ.rnDeriv ν x - ENNReal.ofReal C) ∂ν := by
      rw [MeasureTheory.setLIntegral_pos_iff (f := fun x ↦ μ.rnDeriv ν x - ENNReal.ofReal C)
        ((Measure.measurable_rnDeriv _ _).sub measurable_const)]
      exact lt_of_lt_of_le (by rw [ae_iff] at hnot; simpa [S, not_le, pos_iff_ne_zero] using hnot)
        (measure_mono fun x hx ↦ ⟨(tsub_pos_iff_lt.mpr hx).ne', hx⟩)
    have h_lt : ENNReal.ofReal C * ν S < μ S := by
      rw [← Measure.setLIntegral_rnDeriv hac S, setLIntegral_congr_fun
        (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _))
        (fun _ hx ↦ (add_tsub_cancel_of_le (le_of_lt hx)).symm),
        lintegral_add_left measurable_const, setLIntegral_const]
      exact ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν S))
        h_diff.ne'
    exact (h_lt.trans_le (by simpa using Measure.le_iff'.mp hle S)).false
  rw [_root_.InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  have h_pt : ∀ᵐ x ∂ν, 0 ≤ (Real.log C - 1) * (μ.rnDeriv ν x).toReal + 1 ∧
      _root_.InformationTheory.klFun ((μ.rnDeriv ν x).toReal) ≤
        (Real.log C - 1) * (μ.rnDeriv ν x).toReal + 1 := by
    filter_upwards [hrn] with x hleC
    set u := (μ.rnDeriv ν x).toReal; have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
    have hkl := _root_.InformationTheory.klFun_nonneg hu_nn
    rw [_root_.InformationTheory.klFun_apply] at hkl ⊢
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hlog := Real.log_le_log (lt_of_le_of_ne hu_nn (Ne.symm hu0))
        (ENNReal.toReal_le_of_le_ofReal (by linarith) hleC); exact ⟨by nlinarith, by nlinarith⟩
  calc ∫⁻ x, ENNReal.ofReal (_root_.InformationTheory.klFun ((μ.rnDeriv ν x).toReal)) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal ((Real.log C - 1) * (μ.rnDeriv ν x).toReal + 1) ∂ν :=
        lintegral_mono_ae (h_pt.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2)
    _ = ENNReal.ofReal (∫ x, ((Real.log C - 1) * (μ.rnDeriv ν x).toReal + 1) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal ((Measure.integrable_toReal_rnDeriv.const_mul _).add
          (integrable_const 1)) (h_pt.mono fun _ h ↦ h.1)).symm
    _ = ENNReal.ofReal (Real.log C) := by
        have h_rn : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
          rw [integral_toReal (Measure.measurable_rnDeriv μ ν).aemeasurable
            (Measure.rnDeriv_lt_top μ ν), Measure.lintegral_rnDeriv hac]; simp
        rw [integral_add (Measure.integrable_toReal_rnDeriv.const_mul _) (integrable_const 1),
          integral_const_mul, h_rn]; simp [Measure.real]

private theorem witness_klDiv_weakLowerSemicont :
    ∃ (μ_n : ℕ → Measure ℝ) (μ ν : Measure ℝ),
      (∀ n, IsProbabilityMeasure (μ_n n)) ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ_n 0 ≠ μ ∧ μ ≠ ν ∧ _root_.InformationTheory.klDiv μ ν ≤ ENNReal.ofReal (Real.log 3) := by
  let mkP : ℝ → ℝ → Measure ℝ := fun a b ↦
    ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1
  have hprob : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → IsProbabilityMeasure (mkP a b) :=
    fun ha hb hab ↦ ⟨by
      simp only [mkP, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_of_mem (mem_univ _), Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  let ν := mkP (1 / 3) (2 / 3); let μ := mkP (1 / 2) (1 / 2)
  let μ_n : ℕ → Measure ℝ := fun n ↦ mkP (1 / 2 + 1 / (n + 4 : ℝ)) (1 / 2 - 1 / (n + 4 : ℝ))
  have hbn : ∀ n : ℕ, 1 / (n + 4 : ℝ) ≤ 1 / 4 := fun n ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hprob_n : ∀ n, IsProbabilityMeasure (μ_n n) := fun n ↦
    hprob (by positivity) (by linarith [hbn n]) (by ring)
  have hprob_μ : IsProbabilityMeasure μ := hprob (by norm_num) (by norm_num) (by norm_num)
  have hprob_ν : IsProbabilityMeasure ν := hprob (by norm_num) (by norm_num) (by norm_num)
  have htend : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μ_n n)) atTop (nhds (∫ x, f x ∂μ)) := fun f ↦ by
    have hint : ∀ a b, 0 ≤ a → 0 ≤ b → ∫ x, f x ∂(mkP a b) = a * f 0 + b * f 1 := fun a b ha hb ↦ by
      simp only [mkP, integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    have hn : ∀ n, ∫ x, f x ∂(μ_n n) = (1 / 2 + 1 / (n + 4 : ℝ)) * f 0 +
        (1 / 2 - 1 / (n + 4 : ℝ)) * f 1 := fun n ↦ hint _ _ (by positivity) (by linarith [hbn n])
    rw [show ∫ x, f x ∂μ = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 from
      hint _ _ (by norm_num) (by norm_num)]; simp_rw [hn]
    simpa only [add_zero, sub_zero] using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (f 0)).add
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (f 1))
  have hkl : ∀ n, _root_.InformationTheory.klDiv (μ_n n) ν ≤ ENNReal.ofReal (Real.log 3) := fun n ↦
    klDiv_le_of_le_smul (μ_n n) ν (by norm_num : (1 : ℝ) ≤ 3) <| by
      rw [Measure.le_iff']; intro s; simp only [μ_n, ν, mkP, add_apply, smul_apply, smul_eq_mul]
      rw [mul_add, ← mul_assoc, ← mul_assoc]; gcongr <;> rw [← ENNReal.ofReal_mul (by norm_num)] <;>
        exact ENNReal.ofReal_le_ofReal (by linarith [hbn n,
          show (0 : ℝ) ≤ 1 / (n + 4 : ℝ) by positivity])
  refine ⟨μ_n, μ, ν, hprob_n, hprob_μ, hprob_ν, ?_, ?_,
    klDiv_le_of_tendsto_integral_bcf μ_n μ ν (Real.log_nonneg (by norm_num)) htend hkl⟩
  · intro heq; have h1 := congrArg ENNReal.toReal (congrArg (fun m ↦ m {0}) heq)
    simp only [μ_n, μ, mkP, add_apply, smul_apply, smul_eq_mul] at h1; norm_num at h1
  · intro heq; have h1 := congrArg ENNReal.toReal (congrArg (fun m ↦ m {0}) heq)
    simp only [μ, ν, mkP, add_apply, smul_apply, smul_eq_mul] at h1; norm_num at h1
end PaperLib.InformationTheory
