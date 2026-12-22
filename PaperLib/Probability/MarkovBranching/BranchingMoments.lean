module

public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.MarkovBranching.Tree
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Non-Explosion and First Moment of Continuous-Time Markov Branching Trees

Proves almost-sure finiteness (`ProbabilityTheory.ae_lt_top_continuousBranchingCountENN`),
integrability (`ProbabilityTheory.integrable_continuousBranchingCount`), and the exact exponential
first-moment formula $\mathbb{E}_{\mu, \nu}[Z(t)] = \mathrm{e}^{(m(\nu) - 1)\mu t}$
(`ProbabilityTheory.integral_continuousBranchingCount`) for continuous-time Ulam–Harris Markov
branching processes under finite offspring mean.

## Main declarations

- `ProbabilityTheory.ae_lt_top_continuousBranchingCountENN`
- `ProbabilityTheory.integrable_continuousBranchingCount`
- `ProbabilityTheory.hasDerivAt_intervalIntegral_Icc`,
  `ProbabilityTheory.hasDerivWithinAt_intervalIntegral_Icc_right`
- `ProbabilityTheory.integral_continuousBranchingCount`

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory
private lemma enat_toENNReal_iSup (f : ℕ → ℕ∞) :
    ((⨆ N : ℕ, f N : ℕ∞) : ℝ≥0∞) = ⨆ N : ℕ, ((f N : ℕ∞) : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ ENat.toENNReal_mono (le_iSup f N))
  cases h : (⨆ N : ℕ, f N : ℕ∞) with
  | top =>
    rw [ENat.toENNReal_top, top_le_iff, iSup_eq_top]; intro b hb
    rcases ENNReal.exists_nat_gt hb.ne with ⟨M, hM⟩; by_contra hnot; push Not at hnot
    exact (ENat.natCast_lt_top M).not_ge
      (h ▸ iSup_le fun N ↦ by exact_mod_cast ((hnot N).trans_lt hM).le)
  | coe k =>
    have hk_le : ∀ N : ℕ, f N ≤ k := fun N ↦ h ▸ le_iSup f N
    by_cases hex : ∃ N : ℕ, f N = k
    · rcases hex with ⟨N, hN⟩; exact le_iSup_of_le N (by rw [hN])
    · push Not at hex
      have hlt : (⨆ N : ℕ, f N : ℕ∞) < k := by
        cases k with
        | zero => exact (hex 0 (nonpos_iff_eq_zero.mp (hk_le 0))).elim
        | succ m =>
          refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (Nat.cast_lt.mpr (Nat.lt_succ_self m))
          have hlt_k : f N < ((m + 1 : ℕ) : ℕ∞) := lt_of_le_of_ne (hk_le N) (hex N)
          cases hfn : f N with
          | top => simp [hfn] at hlt_k
          | coe a => rw [hfn,
            Nat.cast_lt] at hlt_k; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt_k)
      rw [h] at hlt; exact (lt_irrefl _ hlt).elim

private lemma lintegral_branchSplitRoot_exp {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t)
    (c : ℝ≥0∞) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x : ℝ, (if t < max x 0 then c else H (max x 0)) ∂expMeasure μ) =
      ENNReal.ofReal (Real.exp (-μ * t)) * c +
        ∫⁻ x in Ioc (0 : ℝ) t, ENNReal.ofReal (μ * Real.exp (-μ * x)) * H x := by
  have h_meas : Measurable (fun x : ℝ ↦ if t < max x 0 then c else H (max x 0)) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_id.max measurable_const))
      measurable_const (hH.comp (measurable_id.max measurable_const))
  have h_pdf : Measurable (exponentialPDF μ) := by
    rw [funext (exponentialPDF_eq μ)]
    exact ENNReal.continuous_ofReal.measurable.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi μ,
    lintegral_withDensity_eq_lintegral_mul _ h_pdf h_meas]
  change (∫⁻ x : ℝ in Ioi 0, exponentialPDF μ x * (if t < max x 0 then c else H (max x 0))) = _
  rw [← Ioc_union_Ioi_eq_Ioi ht, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h_Ioc : (∫⁻ x in Ioc (0 : ℝ) t,
      exponentialPDF μ x * (if t < max x 0 then c else H (max x 0))) =
      ∫⁻ x in Ioc (0 : ℝ) t, ENNReal.ofReal (μ * Real.exp (-μ * x)) * H x :=
    setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [exponentialPDF_of_nonneg hx.1.le, neg_mul, max_eq_left hx.1.le,
        ite_eq_right (fun h ↦ hx.2.not_gt h)]
  have h_Ioi_val : (∫⁻ x in Ioi t, exponentialPDF μ x) = ENNReal.ofReal (Real.exp (-μ * t)) := by
    have h1 := TauCeti.Probability.measure_Ioi_expMeasure hμ t
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi μ,
      withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht)] at h1
    simpa [ht, neg_mul] using h1
  rw [h_Ioc, setLIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
      rw [ite_eq_left ((max_eq_left (ht.trans_lt hx).le).symm ▸ hx)]),
    lintegral_mul_const _ h_pdf, h_Ioi_val, add_comm]

private lemma lintegral_natCast_pmf {ν : PMF ℕ} (hν : HasFiniteOffspringMean ν.toMeasure) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν.toMeasure = ENNReal.ofReal (offspringMean ν.toMeasure) := by
  rw [offspringMean_def, ofReal_integral_eq_lintegral_ofReal hν.integrable_natCast
    (Eventually.of_forall fun k ↦ Nat.cast_nonneg k)]
  exact lintegral_congr fun k ↦ by simp

private lemma lintegral_branchAliveCountLe_succ_eq {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, (branchAliveCountLe (N + 1) t ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν) =
      ENNReal.ofReal (Real.exp (-μ * t)) +
        (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν.toMeasure) *
          ∫⁻ x in Ioc (0 : ℝ) t, ENNReal.ofReal (μ * Real.exp (-μ * x)) *
            ∫⁻ ω, (branchAliveCountLe N (t - x) ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν := by
  let M := Measure.infinitePi fun _ : ℕ ↦ continuousBranchingMeasure μ ν
  have hprobP := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  let G : ℝ × ℕ × (ℕ → ContinuousBranchingSample) → ℕ := fun p ↦
    if t < max p.1 0 then 1
    else ∑ i ∈ Finset.range p.2.1, branchAliveCountLe N (t - max p.1 0) (p.2.2 i)
  have hG_meas : Measurable G := by
    have hτ : Measurable (fun p : ℝ × ℕ × (ℕ → ContinuousBranchingSample) ↦ max p.1 0) :=
      measurable_fst.max measurable_const
    have h_pair : Measurable (fun q : (ℝ × (ℕ → ContinuousBranchingSample)) × ℕ ↦
        ∑ i ∈ Finset.range q.2, branchAliveCountLe N (t - max q.1.1 0) (q.1.2 i)) :=
      measurable_from_prod_countable_left fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
        (measurable_uncurry_branchAliveCountLe N).comp
          ((measurable_const.sub (measurable_fst.max measurable_const)).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
    exact Measurable.ite (measurableSet_lt measurable_const hτ) measurable_const
      (h_pair.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst))
  have hG_enn : Measurable (fun p ↦ (G p : ℝ≥0∞)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hG_meas
  have hcomp : (fun ω ↦ (branchAliveCountLe (N + 1) t ω : ℝ≥0∞)) =
      fun ω ↦ (G (branchSplitRoot ω) : ℝ≥0∞) := by
    ext ω; dsimp only [G]; rw [branchSplitRoot_def, branchAliveCountLe_succ]
    split_ifs <;> simp_all
  rw [hcomp, ← lintegral_map hG_enn measurable_branchSplitRoot,
    map_branchSplitRoot_continuousBranchingMeasure hμ ν, lintegral_prod _ hG_enn.aemeasurable]
  let H : ℝ → ℝ≥0∞ := fun x ↦ (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν.toMeasure) *
    ∫⁻ ω, (branchAliveCountLe N (t - x) ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν
  have hH_meas : Measurable H := measurable_const.mul
    ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      ((measurable_uncurry_branchAliveCountLe N).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have h_inner : ∀ x : ℝ,
      (∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample), (G (x, q) : ℝ≥0∞) ∂(ν.toMeasure.prod M)) =
        if t < max x 0 then 1 else H (max x 0) := by
    intro x
    rw [lintegral_prod (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦ (G (x, q) : ℝ≥0∞))
      (hG_enn.comp measurable_prodMk_left).aemeasurable]
    by_cases hx : t < max x 0
    · have h_one : ∀ q : ℕ × (ℕ → ContinuousBranchingSample), (G (x, q) : ℝ≥0∞) = 1 :=
        fun q ↦ by dsimp only [G]; rw [ite_eq_left hx, Nat.cast_one]
      simp [h_one, hx]
    · simp only [G, hx, ↓reduceIte, Nat.cast_sum]
      let τ := t - max x 0
      have h_term : ∀ i : ℕ, (∫⁻ g : ℕ → ContinuousBranchingSample,
          (branchAliveCountLe N τ (g i) : ℝ≥0∞) ∂M) =
          ∫⁻ ω, (branchAliveCountLe N τ ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν := fun i ↦ by
        have hmap_i : M.map ((branchAliveCountLe N τ) ∘ fun g ↦ g i) =
            (continuousBranchingMeasure μ ν).map (branchAliveCountLe N τ) := by
          rw [← Measure.map_map (measurable_branchAliveCountLe N _) (measurable_pi_apply i),
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ continuousBranchingMeasure μ ν) i]
        have h_lhs_map : (∫⁻ g : ℕ → ContinuousBranchingSample,
            (branchAliveCountLe N τ (g i) : ℝ≥0∞) ∂M) =
            ∫⁻ a : ℕ, (a : ℝ≥0∞) ∂(M.map ((branchAliveCountLe N τ) ∘ fun g ↦ g i)) :=
          (lintegral_map (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))
            ((measurable_branchAliveCountLe N _).comp (measurable_pi_apply i))).symm
        have h_rhs_map : (∫⁻ ω : ContinuousBranchingSample,
            (branchAliveCountLe N τ ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν) =
            ∫⁻ a : ℕ, (a : ℝ≥0∞) ∂((continuousBranchingMeasure μ ν).map (branchAliveCountLe N τ)) :=
          (lintegral_map (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))
            (measurable_branchAliveCountLe N _)).symm
        rw [h_lhs_map, h_rhs_map, hmap_i]
      have h_sum_eq : ∀ k : ℕ, (∫⁻ g : ℕ → ContinuousBranchingSample,
          ∑ i ∈ Finset.range k, (branchAliveCountLe N τ (g i) : ℝ≥0∞) ∂M) =
          (k : ℝ≥0∞) * ∫⁻ ω, (branchAliveCountLe N τ ω : ℝ≥0∞)
            ∂continuousBranchingMeasure μ ν := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have h_add : (∫⁻ g : ℕ → ContinuousBranchingSample,
              ∑ i ∈ Finset.range (k + 1), (branchAliveCountLe N τ (g i) : ℝ≥0∞) ∂M) =
              (∫⁻ g : ℕ → ContinuousBranchingSample,
                ∑ i ∈ Finset.range k, (branchAliveCountLe N τ (g i) : ℝ≥0∞) ∂M) +
              (∫⁻ g : ℕ → ContinuousBranchingSample, (branchAliveCountLe N τ (g k) : ℝ≥0∞) ∂M) := by
            simp_rw [Finset.sum_range_succ]
            exact lintegral_add_left (Finset.measurable_sum (Finset.range k) fun i _ ↦
              (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
                ((measurable_branchAliveCountLe N _).comp (measurable_pi_apply i))) _
          rw [h_add, ih, h_term k, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      dsimp only [τ] at h_sum_eq
      simp_rw [h_sum_eq]; rw [lintegral_mul_const _ (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))]
  change (∫⁻ x : ℝ, ∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample),
    (G (x, q) : ℝ≥0∞) ∂(ν.toMeasure.prod M) ∂expMeasure μ) = _
  simp_rw [h_inner]; rw [lintegral_branchSplitRoot_exp hμ ht 1 hH_meas, mul_one]; congr 1
  have h_meas_prod : Measurable (fun x : ℝ ↦ ENNReal.ofReal (μ * Real.exp (-μ * x)) *
      ∫⁻ ω, (branchAliveCountLe N (t - x) ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_const.mul measurable_id).exp)).mul
      ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
        ((measurable_uncurry_branchAliveCountLe N).comp
          ((measurable_const.sub measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  rw [← lintegral_const_mul _ h_meas_prod]
  exact setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by dsimp only [H]; rw [mul_left_comm]

private lemma lintegral_branchAliveCountLe_le {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, (branchAliveCountLe N t ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν ≤
      ENNReal.ofReal (Real.exp (offspringMean ν.toMeasure * μ * t)) := by
  let P := continuousBranchingMeasure μ ν; let m := offspringMean ν.toMeasure
  have hm_nn := offspringMean_nonneg ν.toMeasure
  induction N generalizing t with
  | zero =>
    have hprobP := isProbabilityMeasure_continuousBranchingMeasure hμ ν
    refine (lintegral_mono (fun ω : ContinuousBranchingSample ↦
      (by rw [branchAliveCountLe_zero]; split_ifs <;> simp :
        (branchAliveCountLe 0 t ω : ℝ≥0∞) ≤ 1))).trans ?_
    rw [lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  | succ N ih =>
    rw [lintegral_branchAliveCountLe_succ_eq hμ ν N ht, lintegral_natCast_pmf hν]
    have h_int_le : (∫⁻ x in Ioc (0 : ℝ) t, ENNReal.ofReal (μ * Real.exp (-μ * x)) *
          ∫⁻ ω, (branchAliveCountLe N (t - x) ω : ℝ≥0∞) ∂P) ≤
        ENNReal.ofReal (∫ x in (0 : ℝ)..t, μ * Real.exp (-μ * x) * Real.exp (m * μ * (t - x))) :=
      (setLIntegral_mono' measurableSet_Ioc
        (g := fun x ↦ ENNReal.ofReal (μ * Real.exp (-μ * x) * Real.exp (m * μ * (t - x))))
        fun x hx ↦ by
          rw [ENNReal.ofReal_mul (mul_nonneg hμ.le (Real.exp_pos _).le)]
          gcongr; exact ih (sub_nonneg.mpr hx.2)).trans_eq
        (by rw [intervalIntegral.integral_of_le ht,
          ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
            (ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg hμ.le (Real.exp_pos _).le)
              (Real.exp_pos _).le)])
    have hm1_pos : (0 : ℝ) < m + 1 := by linarith
    have h_eval : (∫ x in (0 : ℝ)..t, μ * Real.exp (-μ * x) * Real.exp (m * μ * (t - x))) =
        (Real.exp (m * μ * t) - Real.exp (-μ * t)) / (m + 1) := by
      let F : ℝ → ℝ := fun x ↦ -Real.exp (m * μ * t) / (m + 1) * Real.exp (-(m + 1) * μ * x)
      have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) t,
          HasDerivAt F (μ * Real.exp (-μ * x) * Real.exp (m * μ * (t - x))) x := fun x _ ↦ by
        refine (((hasDerivAt_id x).const_mul (-(m + 1) * μ)).exp.const_mul
          (-Real.exp (m * μ * t) / (m + 1))).congr_deriv ?_
        have hexp : Real.exp (m * μ * t) * Real.exp (-(μ * (m + 1) * id x)) =
            Real.exp (-(μ * x)) * Real.exp (m * μ * (t - x)) := by
          simp only [id_eq]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        field_simp [hm1_pos.ne']; rw [hexp]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      dsimp only [F]
      have hexp_t : Real.exp (m * μ * t) * Real.exp (-(m + 1) * μ * t) = Real.exp (-μ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc -Real.exp (m * μ * t) / (m + 1) * Real.exp (-(m + 1) * μ * t) -
            -Real.exp (m * μ * t) / (m + 1) * Real.exp (-(m + 1) * μ * 0)
          = -(Real.exp (m * μ * t) * Real.exp (-(m + 1) * μ * t)) / (m + 1) +
              Real.exp (m * μ * t) / (m + 1) := by simp; ring
        _ = (Real.exp (m * μ * t) - Real.exp (-μ * t)) / (m + 1) := by rw [hexp_t]; ring
    have h_step : ENNReal.ofReal (Real.exp (-μ * t)) + ENNReal.ofReal m *
        (∫⁻ x in Ioc (0 : ℝ) t, ENNReal.ofReal (μ * Real.exp (-μ * x)) *
          ∫⁻ ω, (branchAliveCountLe N (t - x) ω : ℝ≥0∞) ∂P) ≤
        ENNReal.ofReal (Real.exp (-μ * t)) + ENNReal.ofReal m *
          ENNReal.ofReal ((Real.exp (m * μ * t) - Real.exp (-μ * t)) / (m + 1)) := by
      gcongr; exact h_int_le.trans_eq (congrArg ENNReal.ofReal h_eval)
    refine h_step.trans ?_
    have hexp_le : Real.exp (-μ * t) ≤ Real.exp (m * μ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hm_nn hμ.le, mul_nonneg hμ.le ht])
    have hdiff_nn : 0 ≤ (Real.exp (m * μ * t) - Real.exp (-μ * t)) / (m + 1) :=
      div_nonneg (sub_nonneg.mpr hexp_le) (by linarith)
    rw [← ENNReal.ofReal_mul hm_nn,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hm_nn hdiff_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_alg : Real.exp (-μ * t) + m * ((Real.exp (m * μ * t) - Real.exp (-μ * t)) / (m + 1)) =
        (m * Real.exp (m * μ * t) + Real.exp (-μ * t)) / (m + 1) := by
      field_simp [hm1_pos.ne']; ring
    rw [h_alg, div_le_iff₀ hm1_pos]; nlinarith

private lemma lintegral_continuousBranchingCountENN_eq {μ : ℝ} (ν : PMF ℕ) (t : ℝ) :
    (∫⁻ ω, (continuousBranchingCountENN t ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν) =
      ⨆ N : ℕ, ∫⁻ ω, (branchAliveCountLe N t ω : ℝ≥0∞) ∂continuousBranchingMeasure μ ν := by
  have h_eq : (fun ω ↦ (continuousBranchingCountENN t ω : ℝ≥0∞)) =
      fun ω ↦ ⨆ N : ℕ, (branchAliveCountLe N t ω : ℝ≥0∞) := by
    ext ω; rw [continuousBranchingCountENN_def, enat_toENNReal_iSup]; rfl
  rw [h_eq]
  exact lintegral_iSup (fun N ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
    (measurable_branchAliveCountLe N t))
    (fun _ _ hmn ω ↦ Nat.cast_le.mpr (branchAliveCountLe_mono_nat t ω hmn))

/-- Almost sure finiteness of `ProbabilityTheory.continuousBranchingCountENN` under $\mu > 0$
and finite offspring mean. -/
theorem ae_lt_top_continuousBranchingCountENN {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) (t : ℝ) :
    ∀ᵐ ω ∂continuousBranchingMeasure μ ν, continuousBranchingCountENN t ω < ⊤ := by
  by_cases ht : t < 0
  · exact Eventually.of_forall fun ω ↦ by simp [continuousBranchingCountENN_of_neg ht ω]
  · have h_lint : ∫⁻ ω, (continuousBranchingCountENN t ω : ℝ≥0∞)
        ∂continuousBranchingMeasure μ ν < ⊤ := by
      rw [lintegral_continuousBranchingCountENN_eq]
      exact (iSup_le fun N ↦ lintegral_branchAliveCountLe_le hμ ν hν N (not_lt.mp ht)).trans_lt
        ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top ((measurable_of_countable (ENat.toENNReal : ℕ∞ → ℝ≥0∞)).comp
      (measurable_continuousBranchingCountENN t)) h_lint.ne] with ω hω
    exact ENat.toENNReal_lt_top.mp hω

/-- Integrability of `ProbabilityTheory.continuousBranchingCount` $t$ under $\mu > 0$ and
finite offspring mean. -/
theorem integrable_continuousBranchingCount {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) (t : ℝ) :
    Integrable (fun ω ↦ (continuousBranchingCount t ω : ℝ)) (continuousBranchingMeasure μ ν) := by
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_continuousBranchingCount t)).aestronglyMeasurable, ?_⟩
  have h_le : (fun ω ↦ ‖(continuousBranchingCount t ω : ℝ)‖ₑ) ≤
      fun ω ↦ (continuousBranchingCountENN t ω : ℝ≥0∞) := fun ω ↦ by
    dsimp only; rw [Real.eNorm_natCast, continuousBranchingCount_def, ← ENat.toENNReal_coe]
    exact ENat.toENNReal_mono (ENat.natCast_toNat_le_self (continuousBranchingCountENN t ω))
  by_cases ht : t < 0
  · exact (lintegral_mono h_le).trans_lt (by simp [continuousBranchingCountENN_of_neg ht])
  · refine (lintegral_mono h_le).trans_lt ?_
    rw [lintegral_continuousBranchingCountENN_eq]
    exact (iSup_le fun N ↦ lintegral_branchAliveCountLe_le hμ ν hν N (not_lt.mp ht)).trans_lt
      ENNReal.ofReal_lt_top

private lemma continuous_clamped_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T)) : Continuous (fun x : ℝ ↦ g (max 0 (min x T))) :=
  hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun _ ↦ ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

/-- Interior differentiability of an interval integral with continuous integrand on $[0, T]$. -/
theorem hasDerivAt_intervalIntegral_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun x ↦ ∫ v in (0 : ℝ)..x, g v) (g u) u := by
  let g₁ : ℝ → ℝ := fun x ↦ g (max 0 (min x T))
  have h_eq : (fun x ↦ ∫ v in (0 : ℝ)..x, g₁ v) =ᶠ[𝓝 u] fun x ↦ ∫ v in (0 : ℝ)..x, g v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rcases Set.mem_uIcc.mp hv with ⟨hv0, hvx⟩ | ⟨hvx, hv0⟩
    · dsimp only [g₁]; rw [min_eq_left (hvx.trans hx.2.le), max_eq_right hv0]
    · exact absurd (hvx.trans hv0) (not_le.mpr hx.1)
  have hu₁ : g₁ u = g u := by dsimp only [g₁]; rw [min_eq_left hu.2.le, max_eq_right hu.1.le]
  exact (((continuous_clamped_Icc hT hg).integral_hasStrictDerivAt
    0 u).hasDerivAt.congr_of_eventuallyEq h_eq.symm).congr_deriv hu₁

/-- Right-hand differentiability of an interval integral with continuous integrand on $[0, T]$. -/
theorem hasDerivWithinAt_intervalIntegral_Icc_right {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T)) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) T) :
    HasDerivWithinAt (fun x ↦ ∫ v in (0 : ℝ)..x, g v) (g u) (Ici u) u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · let g₁ : ℝ → ℝ := fun x ↦ g (max 0 (min x T))
    have h_eq : (fun x ↦ ∫ v in (0 : ℝ)..x, g₁ v) =ᶠ[𝓝[≥] 0] fun x ↦ ∫ v in (0 : ℝ)..x, g v := by
      filter_upwards [Icc_mem_nhdsGE hT] with x hx
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rcases Set.mem_uIcc.mp hv with ⟨hv0, hvx⟩ | ⟨hvx, hv0⟩
      · dsimp only [g₁]; rw [min_eq_left (hvx.trans hx.2), max_eq_right hv0]
      · obtain rfl : v = 0 := le_antisymm hv0 (hx.1.trans hvx)
        dsimp only [g₁]; rw [min_eq_left hT.le, max_eq_right le_rfl]
    have hu₀ : g₁ 0 = g 0 := by dsimp only [g₁]; rw [min_eq_left hT.le, max_eq_right le_rfl]
    exact (((continuous_clamped_Icc hT hg).integral_hasStrictDerivAt 0
      0).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq h_eq.symm (by simp)).congr_deriv hu₀
  · exact (hasDerivAt_intervalIntegral_Icc hT hg ⟨hu_pos, hu.2⟩).hasDerivWithinAt

/-- Exact first-moment formula $\mathbb{E}_{\mu, \nu}[Z(t)] = \mathrm{e}^{(m(\nu) - 1)\mu t}$
for all $t \ge 0$. -/
theorem integral_continuousBranchingCount {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (continuousBranchingCount t ω : ℝ) ∂continuousBranchingMeasure μ ν =
      Real.exp ((offspringMean ν.toMeasure - 1) * μ * t) := by
  let P := continuousBranchingMeasure μ ν
  have hprobP := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  let m := offspringMean ν.toMeasure; have hm_nn := offspringMean_nonneg ν.toMeasure
  let E : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ ω, (continuousBranchingCountENN u ω : ℝ≥0∞) ∂P
  have hE_eq : ∀ u : ℝ, E u = ⨆ N : ℕ, ∫⁻ ω, (branchAliveCountLe N u ω : ℝ≥0∞) ∂P :=
    lintegral_continuousBranchingCountENN_eq ν
  have hE_le : ∀ {u : ℝ}, 0 ≤ u → E u ≤ ENNReal.ofReal (Real.exp (m * μ * u)) := fun {u} hu ↦
    (hE_eq u).symm ▸ iSup_le fun N ↦ lintegral_branchAliveCountLe_le hμ ν hν N hu
  have hE_rec : ∀ {u : ℝ}, 0 ≤ u → E u = ENNReal.ofReal (Real.exp (-μ * u)) +
      ENNReal.ofReal m * ∫⁻ x in Ioc (0 : ℝ) u, ENNReal.ofReal (μ * Real.exp (-μ * x)) *
        E (u - x) := by
    intro u hu
    have h_shift : E u = ⨆ N : ℕ, ∫⁻ ω, (branchAliveCountLe (N + 1) u ω : ℝ≥0∞) ∂P :=
      (hE_eq u).symm ▸ le_antisymm (iSup_le fun N ↦ le_iSup_of_le N
        (lintegral_mono fun ω ↦ Nat.cast_le.mpr branchAliveCountLe_mono))
        (iSup_le fun N ↦ le_iSup (fun k ↦ ∫⁻ ω, (branchAliveCountLe k u ω : ℝ≥0∞) ∂P) (N + 1))
    rw [h_shift]; dsimp only [P]
    simp_rw [lintegral_branchAliveCountLe_succ_eq hμ ν _ hu, lintegral_natCast_pmf hν]
    rw [← ENNReal.add_iSup, ← ENNReal.mul_iSup]; congr 2
    have h_mono : Monotone (fun (N : ℕ) (x : ℝ) ↦ ENNReal.ofReal (μ * Real.exp (-μ * x)) *
        ∫⁻ ω, (branchAliveCountLe N (u - x) ω : ℝ≥0∞) ∂P) := fun a b hab x ↦
      mul_le_mul_of_nonneg_left
        (lintegral_mono fun ω ↦
          Nat.cast_le.mpr (branchAliveCountLe_mono_nat _ ω hab)) (by positivity)
    have h_meas : ∀ N : ℕ, Measurable (fun x : ℝ ↦ ENNReal.ofReal (μ * Real.exp (-μ * x)) *
        ∫⁻ ω, (branchAliveCountLe N (u - x) ω : ℝ≥0∞) ∂P) := fun N ↦
      Measurable.mul (by fun_prop) (Measurable.lintegral_prod_right'
        ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
          ((measurable_uncurry_branchAliveCountLe N).comp
            ((measurable_const.sub measurable_fst).prodMk measurable_snd))))
    rw [← lintegral_iSup h_meas h_mono]
    exact setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦
      by rw [← ENNReal.mul_iSup, hE_eq (u - x)]
  let M : ℝ → ℝ := fun u ↦ ∫ ω, (continuousBranchingCount u ω : ℝ) ∂P
  have hM_eq : ∀ u : ℝ, M u = (E u).toReal := fun u ↦ by
    have hae : (fun ω ↦ (continuousBranchingCount u ω : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ (continuousBranchingCountENN u ω : ℝ≥0∞) :=
      (ae_lt_top_continuousBranchingCountENN hμ ν hν u).mono fun ω hlt ↦ by
        dsimp only; rw [continuousBranchingCount_def, ← ENat.toENNReal_coe,
          ENat.natCast_toNat hlt.ne]
    dsimp only [M]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Nat.cast_nonneg (continuousBranchingCount u ω))
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_continuousBranchingCount u)).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (hae.mono fun ω hω ↦ by simp [hω]))
  have hM_nonneg : ∀ u : ℝ, 0 ≤ M u := fun u ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hM_le : ∀ {u : ℝ}, 0 ≤ u → M u ≤ Real.exp (m * μ * u) := fun {u} hu ↦
    (hM_eq u).symm ▸ (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm ▸
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE_le hu)
  have hM_meas : Measurable M := (StronglyMeasurable.integral_prod_right
    (f := fun (u : ℝ) (ω : ContinuousBranchingSample) ↦ (continuousBranchingCount u ω : ℝ))
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      measurable_uncurry_continuousBranchingCount).stronglyMeasurable).measurable
  have hM_int_on : ∀ u ≥ (0 : ℝ),
      IntegrableOn (fun x ↦ μ * Real.exp (-μ * x) * M (u - x)) (Ioc 0 u) volume := fun u hu ↦ by
    refine (integrableOn_const (C := μ * Real.exp (m * μ * u))
      (hs := measure_Ioc_lt_top.ne)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hμ.le (Real.exp_pos _).le)
      (hM_nonneg _))]
    have h1 : Real.exp (-μ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have h2 : M (u - x) ≤ Real.exp (m * μ * u) :=
      (hM_le (sub_nonneg.mpr hx.2)).trans (Real.exp_le_exp.mpr
        (by nlinarith [hx.1, mul_nonneg hm_nn hμ.le]))
    calc μ * Real.exp (-μ * x) * M (u - x) ≤ μ * 1 * Real.exp (m * μ * u) := by gcongr
      _ = μ * Real.exp (m * μ * u) := by ring
  have hM_rec : ∀ {u : ℝ}, 0 ≤ u →
      M u = Real.exp (-μ * u) + m * ∫ x in (0 : ℝ)..u, μ * Real.exp (-μ * x) * M (u - x) := by
    intro u hu; rw [hM_eq u, hE_rec hu]
    have h_congr : EqOn (fun x ↦ ENNReal.ofReal (μ * Real.exp (-μ * x)) * E (u - x))
        (fun x ↦ ENNReal.ofReal (μ * Real.exp (-μ * x) * M (u - x))) (Ioc 0 u) := fun x hx ↦ by
      have h_toReal : E (u - x) = ENNReal.ofReal (M (u - x)) := by
        rw [hM_eq (u - x), ENNReal.ofReal_toReal
          ((hE_le (sub_nonneg.mpr hx.2)).trans_lt ENNReal.ofReal_lt_top).ne]
      dsimp only; rw [h_toReal, ← ENNReal.ofReal_mul (mul_nonneg hμ.le (Real.exp_pos _).le)]
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..u, μ * Real.exp (-μ * x) * M (u - x) :=
      intervalIntegral.integral_nonneg hu fun x _ ↦
        mul_nonneg (mul_nonneg hμ.le (Real.exp_pos _).le) (hM_nonneg _)
    rw [setLIntegral_congr_fun measurableSet_Ioc h_congr,
      ← ofReal_integral_eq_lintegral_ofReal (hM_int_on u hu)
        (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg hμ.le (Real.exp_pos _).le)
          (hM_nonneg _)),
      ← intervalIntegral.integral_of_le hu, ← ENNReal.ofReal_mul hm_nn,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hm_nn hint_nn),
      ENNReal.toReal_ofReal (add_nonneg (Real.exp_pos _).le (mul_nonneg hm_nn hint_nn))]
  let g : ℝ → ℝ := fun u ↦ M u * Real.exp (μ * u)
  have hg_int_on : ∀ T ≥ (0 : ℝ), IntegrableOn g (Icc 0 T) volume := fun T _ ↦ by
    refine (integrableOn_const (C := Real.exp (m * μ * T) * Real.exp (μ * T))
      (hs := measure_Icc_lt_top.ne)).mono' (hM_meas.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hM_nonneg v) (Real.exp_pos _).le)]
    exact mul_le_mul ((hM_le hv.1).trans (Real.exp_le_exp.mpr
      (by nlinarith [hv.2, mul_nonneg hm_nn hμ.le])))
      (Real.exp_le_exp.mpr (by nlinarith [hv.2])) (Real.exp_pos _).le (Real.exp_pos _).le
  have hg_eq : ∀ {u : ℝ}, 0 ≤ u → g u = 1 + m * μ * ∫ v in (0 : ℝ)..u, g v := by
    intro u hu; dsimp only [g]; rw [hM_rec hu]
    have h_sub : ∫ x in (0 : ℝ)..u, μ * Real.exp (-μ * x) * M (u - x) =
        μ * Real.exp (-μ * u) * ∫ v in (0 : ℝ)..u, g v := by
      have h_cov := intervalIntegral.integral_comp_sub_left
        (fun x ↦ μ * Real.exp (-μ * x) * M (u - x)) u (a := 0) (b := u)
      simp only [sub_self, sub_zero] at h_cov
      have h_simp : (fun x ↦ μ * Real.exp (-μ * (u - x)) * M (u - (u - x))) =
          fun v ↦ (μ * Real.exp (-μ * u)) * g v := by
        ext v; dsimp only [g]
        have hexp : Real.exp (-μ * (u - v)) = Real.exp (-μ * u) * Real.exp (μ * v) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [sub_sub_cancel, hexp]; ring
      rw [← h_cov, h_simp, intervalIntegral.integral_const_mul]
    rw [h_sub]
    have hexp1 : Real.exp (-μ * u) * Real.exp (μ * u) = 1 := by rw [← Real.exp_add]; simp
    calc (Real.exp (-μ * u) + m * (μ * Real.exp (-μ * u) * ∫ v in (0 : ℝ)..u, g v)) *
            Real.exp (μ * u)
        = (Real.exp (-μ * u) * Real.exp (μ * u)) +
            m * μ * (Real.exp (-μ * u) * Real.exp (μ * u)) * ∫ v in (0 : ℝ)..u, g v := by ring
      _ = 1 + m * μ * ∫ v in (0 : ℝ)..u, g v := by rw [hexp1]; ring
  let T : ℝ := t + 1; have hT_pos : 0 < T := by linarith
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have h_int_uIcc : IntegrableOn g (uIcc 0 T) volume := by
      rw [uIcc_of_le hT_pos.le]; exact hg_int_on T hT_pos.le
    have h_prim0 : ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, g v) (Icc 0 T) := by
      simpa [uIcc_of_le hT_pos.le] using intervalIntegral.continuousOn_primitive_interval h_int_uIcc
    exact (continuousOn_const.add (continuousOn_const.mul h_prim0)).congr fun u hu ↦ hg_eq hu.1
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt g (m * μ * g u) (Ici u) u := by
    intro u hu
    have h_ev : g =ᶠ[𝓝[≥] u] fun x ↦ 1 + m * μ * ∫ v in (0 : ℝ)..x, g v := by
      filter_upwards [Icc_mem_nhdsGE hu.2] with x hx; exact hg_eq (hu.1.trans hx.1)
    exact (by simpa using ((hasDerivWithinAt_intervalIntegral_Icc_right hT_pos hg_cont hu).const_mul
      (m * μ)).const_add 1 :
      HasDerivWithinAt (fun x ↦ 1 + m * μ * ∫ v in (0 : ℝ)..x, g v) (m * μ * g u) (Ici u) u
    ).congr_of_eventuallyEq h_ev (hg_eq hu.1)
  let h : ℝ → ℝ := fun u ↦ Real.exp (m * μ * u)
  have hh_deriv : ∀ u ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt h (m * μ * h u) (Ici u) u := fun u _ ↦
    (((hasDerivAt_id u).const_mul (m * μ)).exp.congr_deriv
      (by dsimp only [h]; simp; ring)).hasDerivWithinAt
  have hdiff_zero : (g - h) 0 = 0 := by change g 0 - h 0 = 0; rw [hg_eq le_rfl]; simp [h]
  have hdiff_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |m * μ|)
    (hg_cont.sub (Continuous.continuousOn (by fun_prop)))
    (fun u hu ↦ (hg_deriv u hu).sub (hh_deriv u hu)) hdiff_zero
    (fun u _ ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]; rfl)
    t ⟨ht, by linarith⟩
  have hgt : g t = Real.exp (m * μ * t) := sub_eq_zero.mp hdiff_eq
  calc M t = g t * Real.exp (-μ * t) := by
        dsimp only [g]; rw [mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring,
          Real.exp_zero, mul_one]
    _ = Real.exp (m * μ * t) * Real.exp (-μ * t) := by rw [hgt]
    _ = Real.exp ((m - 1) * μ * t) := by rw [← Real.exp_add]; congr 1; ring

end ProbabilityTheory
