module

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Independence.Limit

/-!
# Global Finite-Dimensional Vector `C²` Itô Formulas

This module extends one-dimensional stochastic calculus to general finite-dimensional continuous
Brownian semimartingales taking values in `EuclideanSpace ℝ d` (`[Fintype d]`) driven by an
arbitrary finite family of mutually independent filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` (`[Fintype κ]`) on a raw filtration `ℱ`:

1. **Right-continuity preservation and canonical product Wiener bridge**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.rightCont` lifts `IsFilteredIndepPreBrownian` to
   `ℱ.rightCont` for right-continuous paths over countable index sets, and
   `ProbabilityTheory.isFilteredIndepPreBrownian_multiWiener` connects `multiWienerCoord` on
   `MultiWienerSpace κ` to `IsFilteredIndepPreBrownian`.
2. **Vector chain-rule integrability and pathwise continuity**:
   `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp`,
   `ProbabilityTheory.integrableOn_vector_ito_drift`, and
   `ProbabilityTheory.ae_continuousOn_vector_ito_rhs`.
3. **Global `C²` vector Itô formulas**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_vector` and
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_vector_predictable`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.rightCont`,
  `ProbabilityTheory.isFilteredIndepPreBrownian_multiWiener`.
* `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp`,
  `ProbabilityTheory.integrableOn_vector_ito_drift`,
  `ProbabilityTheory.ae_continuousOn_vector_ito_rhs`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_vector`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_vector_predictable`.

## References

* Yunian Pan, Tao Li, Quanyan Zhu, *A Unified Variational Design of Predictive Mirror Descent in
  Convex Games under Stochastic Feedback*, arXiv:2606.01729 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Right-continuity preservation and `MultiWienerSpace` bridge -/

section RightContAndWiener

namespace ProbabilityTheory

/-- A filtered independent pre-Brownian family over a countable index set whose coordinate paths
are almost surely right-continuous at each fixed time remains filtered independent pre-Brownian on
the right-continuation `ℱ.rightCont`. -/
theorem IsFilteredIndepPreBrownian.rightCont
    {ι Ω : Type*} [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcont : ∀ i s, ∀ᵐ ω ∂P, ContinuousWithinAt (B i · ω) (Ioi s) s) :
    IsFilteredIndepPreBrownian ℱ.rightCont B P := by
  have := hB.isProbabilityMeasure
  refine ⟨hB.isProbabilityMeasure, hB.2.1,
    fun i t ↦ (hB.2.2.1 i t).mono (ℱ.le_rightCont t) le_rfl,
    fun s t hst ↦ ⟨(hB.2.2.2 hst).1, ?_⟩⟩
  apply Indep.symm
  rcases hst.eq_or_lt with rfl | hst
  · have hzero : (fun ω (i : ι) ↦ B i s ω - B i s ω) = fun _ _ ↦ (0 : ℝ) := by
      ext ω i; exact sub_self _
    rw [hzero, MeasurableSpace.comap_const]
    exact indep_bot_right (ℱ.rightCont s)
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hst
  have hind (n : ℕ) :
      Indep (ℱ.rightCont s)
        (MeasurableSpace.comap (fun ω (i : ι) ↦ B i t ω - B i (u n) ω) inferInstance) P :=
    indep_of_indep_of_le_left (hB.2.2.2 (hu n).2.le).2.symm (ℱ.rightCont_le_of_lt (hu n).1)
  have hm (r : ℝ≥0) : Measurable (fun ω (i : ι) ↦ B i t ω - B i r ω) :=
    measurable_pi_iff.mpr fun i ↦
      ((hB.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hB.2.2.1 i r).mono (ℱ.le r) le_rfl)
  refine indep_comap_of_ae_tendsto (ℱ.rightCont.le s) (fun n ↦ (hm (u n)).aemeasurable)
    (hm s).aemeasurable hind ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ hcont i s] with ω hω
  have hu' : Tendsto u atTop (𝓝[Ioi s] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ (hu n).1⟩
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.sub ((hω i).tendsto.comp hu')

/-- The canonical coordinate Brownian family `multiWienerCoord` on `MultiWienerSpace κ` satisfies
`IsFilteredIndepPreBrownian` relative to `multiWienerFiltration κ` and `multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWiener (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ)
      (fun k : κ ↦ multiWienerCoord k) (multiWienerMeasure κ) := by
  refine ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · exact iIndepFun_sub_multiWienerCoord
  · rw [show (fun (ω : MultiWienerSpace κ) (k : κ) ↦
          multiWienerCoord k t ω - multiWienerCoord k s ω) =
        fun ω k ↦ (multiWienerCoord k t - multiWienerCoord k s) ω from rfl]
    have hcomap : MeasurableSpace.comap
        (fun (ω : MultiWienerSpace κ) (k : κ) ↦
          (multiWienerCoord k t - multiWienerCoord k s) ω) inferInstance =
        ⨆ k : κ, MeasurableSpace.comap
          (multiWienerCoord k t - multiWienerCoord k s) inferInstance := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hcomap]
    exact indep_iSup_comap_sub_multiWienerFiltration hst

end ProbabilityTheory

end RightContAndWiener

/-! ### Section 2: Multi-Brownian localization and deterministic vector Taylor bounds -/

section VectorQuadraticAndTaylor

private lemma nnvolume_restrict_Iic_eq_Ioc' (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc' {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc']

private lemma integrableOn_Iic_iff_Ioc' {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc']

private lemma exists_finset_localizing_stopping {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ k, LocallyBrownianIntegrable ℱ P (H k)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧ Monotone ν ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧
      (∀ R k, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then H k s ω else 0)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose τ hτ_loc hτ_mono _ hτ_bi using fun k ↦
    (hH k).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun R ω ↦ Finset.univ.inf fun k ↦ τ k R ω
  have hlt_inf_iff {R : ℕ} {ω : Ω} {u : WithTop ℝ≥0} :
      u < ν R ω ↔ u < ⊤ ∧ ∀ k : ι, u < τ k R ω := by
    by_cases hu : u = ⊤
    · subst hu; simp [not_top_lt]
    · simp only [hu, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h k ↦ h.trans_le (Finset.inf_le (Finset.mem_univ k)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ τ k R ω) hne
        have hinf : ν R ω = τ k₀ R ω :=
          le_antisymm (Finset.inf_le (Finset.mem_univ k₀))
            (Finset.le_inf fun k _ ↦ hk₀ k (Finset.mem_univ k))
        exact hinf.symm ▸ h k₀
      · have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        dsimp only [ν]; rw [hempty, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr hu
  have hν_st (R : ℕ) : IsStoppingTime ℱ (ν R) := by
    intro t
    have heq : {ω | ν R ω ≤ (t : WithTop ℝ≥0)} =
        ⋃ k : ι, {ω | τ k R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ (Finset.inf_le (Finset.mem_univ k)).trans hk⟩
      by_contra hno; push Not at hno
      exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun k ↦ (hτ_loc k).isStoppingTime R t
  have hν_mono : Monotone ν := fun _ _ hnm ω ↦
    Finset.le_inf fun k _ ↦ (Finset.inf_le (Finset.mem_univ k)).trans (hτ_mono k hnm ω)
  have hν_ev (u : ℝ≥0) : ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hτ_loc k).tendsto_top] with ω hω
    have hev : ∀ k : ι, ∀ᶠ R in atTop, (u : WithTop ℝ≥0) < τ k R ω := fun k ↦
      (tendsto_order.mp (hω k)).1 (u : WithTop ℝ≥0) (WithTop.coe_lt_top u)
    obtain ⟨R, hR⟩ := (Filter.eventually_all.mpr hev).exists
    exact ⟨R, hlt_inf_iff.mpr ⟨WithTop.coe_lt_top u, hR⟩⟩
  refine ⟨ν, hν_st, hν_mono, hν_ev, fun R k ↦ ?_⟩
  have heq : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then H k s ω else 0) =
      fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then
        (if (s : WithTop ℝ≥0) ≤ τ k R ω then H k s ω else 0) else 0 := by
    ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ ν R ω
    · rw [ite_eq_left h, ite_eq_left h,
        ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j R ω) (Finset.mem_univ k)))]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]; exact (hτ_bi k R).ite_le (hν_st R)

private lemma exists_pos_vector_taylor_bound {d : Type*} [Fintype d]
    {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R, ‖y - x‖ ≤ δ →
        |F y - F x - fderiv ℝ F x (y - x) -
          (1 / 2) * fderiv ℝ (fderiv ℝ F) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ d) R) := isCompact_closedBall 0 R
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have huc : UniformContinuousOn (fderiv ℝ (fderiv ℝ F))
      (Metric.closedBall (0 : EuclideanSpace ℝ d) R) :=
    hK.uniformContinuousOn_of_continuous hcont2.continuousOn
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp huc (2 * ε) (by positivity)
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  let v : EuclideanSpace ℝ d := y - x
  let γ : ℝ → EuclideanSpace ℝ d := fun s ↦ x + s • v
  let g : ℝ → ℝ := F ∘ γ
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_c2 : ContDiff ℝ 2 g := hF.comp hγ_c2
  have hγ_deriv (s : ℝ) : HasDerivAt γ v s := by
    simpa only [γ, id, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
  have hg_deriv (s : ℝ) : HasDerivAt g (fderiv ℝ F (γ s) v) s :=
    ((hF.differentiable (by norm_num) (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
  have hg_deriv_eq : deriv g = fun s ↦ fderiv ℝ F (γ s) v := funext fun s ↦ (hg_deriv s).deriv
  have hg_deriv2 (s : ℝ) :
      HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) (γ s) v v) s := by
    rw [hg_deriv_eq]
    have hfd : DifferentiableAt ℝ (fderiv ℝ F) (γ s) :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (γ s)
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ s) hfd.hasFDerivAt
    exact hcomp.comp_hasDerivAt s (hγ_deriv s)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := 1)
    (n := 1) zero_ne_one (hg_c2.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) g (uIcc 0 1))
  have htaylor : taylorWithinEval g 1 (uIcc 0 1) 0 1 = g 0 + deriv g 0 * (1 - 0) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      iteratedDerivWithin_one, smul_eq_mul]
    rw [((hg_c2.differentiable two_ne_zero) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc)]; ring
  rw [htaylor] at hrem
  change g 1 - (g 0 + deriv g 0 * (1 - 0)) =
    iteratedDeriv 2 g ξ * (1 - 0) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, sub_zero, one_pow, mul_one, mul_one] at hrem
  have hg1 : g 1 = F y := by simp [g, γ, v]
  have hg0 : g 0 = F x := by simp [g, γ]
  have hg'0 : deriv g 0 = fderiv ℝ F x v := by simp [hg_deriv_eq, γ]
  have hg''ξ : deriv (deriv g) ξ = fderiv ℝ (fderiv ℝ F) (γ ξ) v v := (hg_deriv2 ξ).deriv
  rw [hg1, hg0, hg'0] at hrem
  have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) 1 := by simpa [uIoo_of_lt zero_lt_one] using hξ
  have hγξ_ball : γ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R := by
    have hconv := convex_closedBall (0 : EuclideanSpace ℝ d) R
    have hline : γ ξ = AffineMap.lineMap x y ξ := by
      simp only [γ, v, AffineMap.lineMap_apply_module, smul_sub, sub_smul, one_smul]
      abel
    rw [hline]
    exact hconv.lineMap_mem hx hy ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩
  have hdist : dist (γ ξ) x ≤ δ := by
    rw [dist_eq_norm, show γ ξ - x = ξ • v by simp [γ], norm_smul, Real.norm_of_nonneg hξ_Ioo.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg v) hξ_Ioo.2.le).trans hxy
  have hosc_ξ : ‖fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x‖ ≤ 2 * ε := by
    simpa [dist_eq_norm] using hosc (γ ξ) hγξ_ball x hx hdist
  have hdiff : F y - F x - fderiv ℝ F x v - (1 / 2) * fderiv ℝ (fderiv ℝ F) x v v =
      (1 / 2) * (fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x) v v := by
    rw [sub_apply, sub_apply]
    linarith [hrem, hg''ξ]
  rw [show y - x = v from rfl, hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hop : |((fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x) v) v| ≤
      (2 * ε) * ‖v‖ ^ 2 := by
    calc |((fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x) v) v|
        = ‖((fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x) v) v‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖(fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x) v‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((2 * ε) * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hosc_ξ (norm_nonneg _))
            (norm_nonneg _)
      _ = (2 * ε) * ‖v‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖v‖]

private lemma euclidean_eq_sum_single {d : Type*} [Fintype d] [DecidableEq d]
    (v : EuclideanSpace ℝ d) :
    v = ∑ j : d, (v.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_euclidean_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    (L : EuclideanSpace ℝ d →L[ℝ] ℝ) (v : EuclideanSpace ℝ d) :
    L v = ∑ j : d, L (EuclideanSpace.single j (1 : ℝ)) * v.ofLp j := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma bilinear_fderiv_euclidean_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    (B : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ d) :
    B v w = ∑ j₁ : d, ∑ j₂ : d,
      B (EuclideanSpace.single j₁ (1 : ℝ)) (EuclideanSpace.single j₂ (1 : ℝ)) *
        (v.ofLp j₁ * w.ofLp j₂) := by
  conv_lhs => rw [euclidean_eq_sum_single v, euclidean_eq_sum_single w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ by ring

private lemma tendsto_weighted_cross_of_add_sub_qv
    {X Y : ℝ → ℝ} {Vp Vm : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hadd : HasPathwiseQuadVarAlong (fun s ↦ X s + Y s) Vp a b l τ)
    (hsub : HasPathwiseQuadVarAlong (fun s ↦ X s - Y s) Vm a b l τ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
      ((X (τ k i.succ) - X (τ k i.castSucc)) * (Y (τ k i.succ) - Y (τ k i.castSucc))))
      l (𝓝 (((∫ s in Ioc a b, h s ∂Vp.measure) - ∫ s in Ioc a b, h s ∂Vm.measure) / 4)) := by
  have hdiff := (((hasPathwiseQuadVarAlong_iff.mp hadd).2.2.2.2 h hh).sub
    ((hasPathwiseQuadVarAlong_iff.mp hsub).2.2.2.2 h hh)).div_const 4
  refine hdiff.congr fun k ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tendsto_leftItoSum_vector_pathwise
    {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ]
    {X : ℝ≥0 → EuclideanSpace ℝ d} {M : d → ℝ≥0 → ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → EuclideanSpace ℝ d}
    {t : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition t (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0))
    (hcX : Continuous X) (hb : ∀ j : d, IntegrableOn (fun s ↦ (b s).ofLp j) (Iic t) nnvolume)
    (hX_eq : ∀ j : d, ∀ s ≤ t,
      (X s).ofLp j = (X 0).ofLp j + M j s + ∫ u in Iic s, (b u).ofLp j ∂nnvolume)
    (hσsq_diag : ∀ j : d, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ ∑ k : κ, ((σ k s).ofLp j) ^ 2) (Ioc 0 S) nnvolume)
    (hσsq_plus : ∀ j₁ j₂ : d, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ ∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2) (Ioc 0 S) nnvolume)
    (hσsq_minus : ∀ j₁ j₂ : d, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ ∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2) (Ioc 0 S) nnvolume)
    (hqv_diag : ∀ j : d, HasPathwiseQuadVarAlong (fun r ↦ M j r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσsq_diag j))
      0 (t : ℝ) atTop (fun m l ↦ (grid m l : ℝ)))
    (hqv_plus : ∀ j₁ j₂ : d, HasPathwiseQuadVarAlong (fun r ↦ M j₁ r.toNNReal + M j₂ r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσsq_plus j₁ j₂))
      0 (t : ℝ) atTop (fun m l ↦ (grid m l : ℝ)))
    (hqv_minus : ∀ j₁ j₂ : d, HasPathwiseQuadVarAlong (fun r ↦ M j₁ r.toNNReal - M j₂ r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσsq_minus j₁ j₂))
      0 (t : ℝ) atTop (fun m l ↦ (grid m l : ℝ)))
    {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F) :
    Tendsto (fun m ↦ ∑ j : d,
        leftItoSum (fun s ↦ fderiv ℝ F (X s) (EuclideanSpace.single j (1 : ℝ)))
          (fun s ↦ (X s).ofLp j) (grid m))
      atTop (𝓝 (F (X t) - F (X 0) - (1 / 2) * ∫ s in Iic t,
        (∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s) (σ k s) (σ k s)) ∂nnvolume)) := by
  let x : ℝ → EuclideanSpace ℝ d := fun r ↦ X r.toNNReal
  have hx_cont : Continuous x := hcX.comp continuous_real_toNNReal
  let τ : ∀ m, Fin (N m + 1) → ℝ := fun m l ↦ (grid m l : ℝ)
  have hτ_mono (m : ℕ) : Monotone (τ m) :=
    fun _ _ h ↦ NNReal.coe_le_coe.mpr ((hgrid m).monotone h)
  have hτ_zero (m : ℕ) : τ m 0 = 0 := by simp [τ, (hgrid m).zero_eq]
  have hτ_last (m : ℕ) : τ m (Fin.last (N m)) = (t : ℝ) := by simp [τ, (hgrid m).last_eq]
  have hXr (j : d) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      (x r).ofLp j = (M j r.toNNReal) +
        ((X 0).ofLp j + ∫ u in Ioc 0 (min r.toNNReal t), (b u).ofLp j ∂nnvolume) := by
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [show (x r).ofLp j = (X r.toNNReal).ofLp j from rfl, hX_eq j r.toNNReal hr_le,
      min_eq_left hr_le, integral_Iic_eq_Ioc']; ring
  have hAbv_j (j : d) := continuousOn_and_bv_real_integral ((X 0).ofLp j)
    ((integrableOn_Iic_iff_Ioc' t).mp (hb j))
  have hqv_X (j : d) : HasPathwiseQuadVarAlong (fun r ↦ (x r).ofLp j)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσsq_diag j))
      0 (t : ℝ) atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      ((hqv_diag j).add_of_boundedVariationOn t.coe_nonneg (hAbv_j j).1 (hAbv_j j).2)
      fun r hr ↦ (hXr j r hr).symm
  have hAbv_add (j₁ j₂ : d) := continuousOn_and_bv_real_integral ((X 0).ofLp j₁ + (X 0).ofLp j₂)
    (((integrableOn_Iic_iff_Ioc' t).mp (hb j₁)).add ((integrableOn_Iic_iff_Ioc' t).mp (hb j₂)))
  have hAbv_sub (j₁ j₂ : d) := continuousOn_and_bv_real_integral ((X 0).ofLp j₁ - (X 0).ofLp j₂)
    (((integrableOn_Iic_iff_Ioc' t).mp (hb j₁)).sub ((integrableOn_Iic_iff_Ioc' t).mp (hb j₂)))
  have hqv_X_plus (j₁ j₂ : d) :
      HasPathwiseQuadVarAlong (fun r ↦ (x r).ofLp j₁ + (x r).ofLp j₂)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσsq_plus j₁ j₂))
        0 (t : ℝ) atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      ((hqv_plus j₁ j₂).add_of_boundedVariationOn t.coe_nonneg
        (hAbv_add j₁ j₂).1 (hAbv_add j₁ j₂).2)
      fun r hr ↦ by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        dsimp only [Pi.add_apply]
        rw [hXr j₁ r hr, hXr j₂ r hr, min_eq_left hr_le,
          integral_add
            (((integrableOn_Iic_iff_Ioc' t).mp (hb j₁)).mono_set (Ioc_subset_Ioc_right hr_le))
            (((integrableOn_Iic_iff_Ioc' t).mp (hb j₂)).mono_set (Ioc_subset_Ioc_right hr_le))]
        ring
  have hqv_X_minus (j₁ j₂ : d) :
      HasPathwiseQuadVarAlong (fun r ↦ (x r).ofLp j₁ - (x r).ofLp j₂)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσsq_minus j₁ j₂))
        0 (t : ℝ) atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      ((hqv_minus j₁ j₂).add_of_boundedVariationOn t.coe_nonneg
        (hAbv_sub j₁ j₂).1 (hAbv_sub j₁ j₂).2)
      fun r hr ↦ by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [hXr j₁ r hr, hXr j₂ r hr, min_eq_left hr_le,
          integral_sub
            (((integrableOn_Iic_iff_Ioc' t).mp (hb j₁)).mono_set (Ioc_subset_Ioc_right hr_le))
            (((integrableOn_Iic_iff_Ioc' t).mp (hb j₂)).mono_set (Ioc_subset_Ioc_right hr_le))]
        ring
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  let H (j₁ j₂ : d) (z : EuclideanSpace ℝ d) : ℝ :=
    fderiv ℝ (fderiv ℝ F) z (EuclideanSpace.single j₁ (1 : ℝ)) (EuclideanSpace.single j₂ (1 : ℝ))
  have hH_cont (j₁ j₂ : d) : Continuous (H j₁ j₂) := by
    let ev1 := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ d →L[ℝ] ℝ)
      (EuclideanSpace.single j₁ (1 : ℝ))
    let ev2 := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j₂ (1 : ℝ))
    exact ev2.continuous.comp (ev1.continuous.comp hcont2)
  have hcross (j₁ j₂ : d) :
      Tendsto (fun m ↦ ∑ l : Fin (N m), H j₁ j₂ (x (τ m l.castSucc)) *
        (((x (τ m l.succ)).ofLp j₁ - (x (τ m l.castSucc)).ofLp j₁) *
          ((x (τ m l.succ)).ofLp j₂ - (x (τ m l.castSucc)).ofLp j₂)))
        atTop (𝓝 (∫ s in Ioc 0 t, H j₁ j₂ (X s) *
          (∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂) ∂nnvolume)) := by
    have hlim := tendsto_weighted_cross_of_add_sub_qv (hqv_X_plus j₁ j₂) (hqv_X_minus j₁ j₂)
      ((hH_cont j₁ j₂).comp hx_cont).continuousOn
    rw [setIntegral_densityStieltjes_eq _ (hσsq_plus j₁ j₂) t
        ((hH_cont j₁ j₂).comp hx_cont).continuousOn,
      setIntegral_densityStieltjes_eq _ (hσsq_minus j₁ j₂) t
        ((hH_cont j₁ j₂).comp hx_cont).continuousOn] at hlim
    have hval : ((∫ s in Ioc 0 t, (H j₁ j₂ ∘ x) (s : ℝ) *
        ∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2 ∂nnvolume) -
        ∫ s in Ioc 0 t, (H j₁ j₂ ∘ x) (s : ℝ) *
        ∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2 ∂nnvolume) / 4 =
        ∫ s in Ioc 0 t, H j₁ j₂ (X s) *
          (∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂) ∂nnvolume := by
      have hi_plus : IntegrableOn (fun s ↦ H j₁ j₂ (X s) *
          ∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (((hH_cont j₁ j₂).comp hcX).continuousOn (s := Icc 0 t))
        refine ((hσsq_plus j₁ j₂ t).const_mul C).mono'
          ((((hH_cont j₁ j₂).comp hcX).continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
            (hσsq_plus j₁ j₂ t).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have hnn : 0 ≤ ∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩) hnn)
      have hi_minus : IntegrableOn (fun s ↦ H j₁ j₂ (X s) *
          ∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (((hH_cont j₁ j₂).comp hcX).continuousOn (s := Icc 0 t))
        refine ((hσsq_minus j₁ j₂ t).const_mul C).mono'
          ((((hH_cont j₁ j₂).comp hcX).continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
            (hσsq_minus j₁ j₂ t).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have hnn : 0 ≤ ∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩) hnn)
      dsimp only [Function.comp_apply, x]; simp_rw [Real.toNNReal_coe]
      rw [← integral_sub hi_plus hi_minus, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hval] at hlim
  have hsecond : Tendsto (fun m ↦ (1 / 2 : ℝ) * ∑ l : Fin (N m),
      fderiv ℝ (fderiv ℝ F) (x (τ m l.castSucc))
        (x (τ m l.succ) - x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc)))
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ s in Iic t,
        (∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s) (σ k s) (σ k s)) ∂nnvolume)) := by
    have hsum_lim := tendsto_finsetSum Finset.univ fun j₁ _ ↦
      tendsto_finsetSum Finset.univ fun j₂ _ ↦ hcross j₁ j₂
    have hint_eq : (∑ j₁ : d, ∑ j₂ : d, ∫ s in Ioc 0 t, H j₁ j₂ (X s) *
        (∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂) ∂nnvolume) =
        ∫ s in Iic t, (∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s) (σ k s) (σ k s)) ∂nnvolume := by
      have hi_term (j₁ j₂ : d) : IntegrableOn (fun s ↦ H j₁ j₂ (X s) *
          (∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂)) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (((hH_cont j₁ j₂).comp hcX).continuousOn (s := Icc 0 t))
        have hdom_i : IntegrableOn (fun s ↦ C *
            ((∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2) +
              (∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2))) (Ioc 0 t) nnvolume :=
          ((hσsq_plus j₁ j₂ t).add (hσsq_minus j₁ j₂ t)).const_mul C
        have hsm_sig : AEStronglyMeasurable
            (fun s ↦ ∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂)
            (nnvolume.restrict (Ioc 0 t)) := by
          have heq : (fun s ↦ ∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂) =
              fun s ↦ ((∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2) -
                (∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2)) * (4⁻¹ : ℝ) := by
            ext s; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [heq]
          exact ((hσsq_plus j₁ j₂ t).aestronglyMeasurable.sub
            (hσsq_minus j₁ j₂ t).aestronglyMeasurable).mul_const (4⁻¹ : ℝ)
        refine hdom_i.mono'
          ((((hH_cont j₁ j₂).comp hcX).continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
            hsm_sig)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s ⟨zero_le, hs.2⟩)
        have hCs : |H j₁ j₂ (X s)| ≤ C := by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩
        have hsum_abs : |∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂| ≤
            (∑ k : κ, ((σ k s).ofLp j₁ + (σ k s).ofLp j₂) ^ 2) +
              (∑ k : κ, ((σ k s).ofLp j₁ - (σ k s).ofLp j₂) ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rcases abs_choice ((σ k s).ofLp j₁ * (σ k s).ofLp j₂) with hpos | hneg
          · rw [hpos]; nlinarith [sq_nonneg ((σ k s).ofLp j₁ - (σ k s).ofLp j₂),
              sq_nonneg ((σ k s).ofLp j₁ + (σ k s).ofLp j₂)]
          · rw [hneg]; nlinarith [sq_nonneg ((σ k s).ofLp j₁ - (σ k s).ofLp j₂),
              sq_nonneg ((σ k s).ofLp j₁ + (σ k s).ofLp j₂)]
        exact mul_le_mul hCs hsum_abs (abs_nonneg _) hC0
      rw [integral_Iic_eq_Ioc']
      simp_rw [← integral_finsetSum Finset.univ fun j₂ _ ↦ hi_term _ j₂]
      rw [← integral_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun j₂ _ ↦ hi_term j₁ j₂]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have heq_s : (∑ j₁ : d, ∑ j₂ : d, H j₁ j₂ (X s) *
          (∑ k : κ, (σ k s).ofLp j₁ * (σ k s).ofLp j₂)) =
          ∑ k : κ, ∑ j₁ : d, ∑ j₂ : d,
            H j₁ j₂ (X s) * ((σ k s).ofLp j₁ * (σ k s).ofLp j₂) := by
        simp_rw [Finset.mul_sum]
        calc ∑ j₁ : d, ∑ j₂ : d, ∑ k : κ, H j₁ j₂ (X s) * ((σ k s).ofLp j₁ * (σ k s).ofLp j₂)
            = ∑ j₁ : d, ∑ k : κ, ∑ j₂ : d, H j₁ j₂ (X s) * ((σ k s).ofLp j₁ * (σ k s).ofLp j₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k : κ, ∑ j₁ : d, ∑ j₂ : d, H j₁ j₂ (X s) * ((σ k s).ofLp j₁ * (σ k s).ofLp j₂) :=
              Finset.sum_comm
      rw [heq_s]
      exact Finset.sum_congr rfl fun k _ ↦
        (bilinear_fderiv_euclidean_eq_sum (fderiv ℝ (fderiv ℝ F) (X s)) (σ k s) (σ k s)).symm
    rw [hint_eq] at hsum_lim
    refine (hsum_lim.const_mul (1 / 2)).congr fun m ↦ ?_
    congr 1
    have hpt (l : Fin (N m)) :
        fderiv ℝ (fderiv ℝ F) (x (τ m l.castSucc))
          (x (τ m l.succ) - x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc)) =
        ∑ j₁ : d, ∑ j₂ : d, H j₁ j₂ (x (τ m l.castSucc)) *
          (((x (τ m l.succ)).ofLp j₁ - (x (τ m l.castSucc)).ofLp j₁) *
            ((x (τ m l.succ)).ofLp j₂ - (x (τ m l.castSucc)).ofLp j₂)) := by
      simpa only [PiLp.sub_apply] using
        bilinear_fderiv_euclidean_eq_sum (fderiv ℝ (fderiv ℝ F) (x (τ m l.castSucc)))
          (x (τ m l.succ) - x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc))
    simp_rw [hpt]
    calc ∑ j₁ : d, ∑ j₂ : d, ∑ l : Fin (N m), H j₁ j₂ (x (τ m l.castSucc)) *
          (((x (τ m l.succ)).ofLp j₁ - (x (τ m l.castSucc)).ofLp j₁) *
            ((x (τ m l.succ)).ofLp j₂ - (x (τ m l.castSucc)).ofLp j₂))
        = ∑ j₁ : d, ∑ l : Fin (N m), ∑ j₂ : d, H j₁ j₂ (x (τ m l.castSucc)) *
          (((x (τ m l.succ)).ofLp j₁ - (x (τ m l.castSucc)).ofLp j₁) *
            ((x (τ m l.succ)).ofLp j₂ - (x (τ m l.castSucc)).ofLp j₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin (N m), ∑ j₁ : d, ∑ j₂ : d, H j₁ j₂ (x (τ m l.castSucc)) *
          (((x (τ m l.succ)).ofLp j₁ - (x (τ m l.castSucc)).ofLp j₁) *
            ((x (τ m l.succ)).ofLp j₂ - (x (τ m l.castSucc)).ofLp j₂)) :=
          Finset.sum_comm
  let totQV (m : ℕ) : ℝ := ∑ j : d, covariationSum (fun r ↦ (x r).ofLp j)
    (fun r ↦ (x r).ofLp j) (τ m)
  let Vlim : ℝ := ∑ j : d, (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (hσsq_diag j) (t : ℝ) - densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (hσsq_diag j) 0)
  have htotQV : Tendsto totQV atTop (𝓝 Vlim) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ (hqv_X j).tendsto_covariationSum_self t.coe_nonneg
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx_cont.continuousOn (s := Icc 0 (t : ℝ)))
  have hmem (m : ℕ) (l : Fin (N m + 1)) : τ m l ∈ Icc 0 (t : ℝ) :=
    ⟨hτ_zero m ▸ hτ_mono m (Fin.zero_le l), hτ_last m ▸ hτ_mono m (Fin.le_last l)⟩
  let rem (m : ℕ) : ℝ := ∑ l : Fin (N m),
    (F (x (τ m l.succ)) - F (x (τ m l.castSucc)) -
      fderiv ℝ F (x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc)) -
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (x (τ m l.castSucc))
        (x (τ m l.succ) - x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc)))
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := Vlim + 1
    have hL_pos : 0 < L := by
      have hV_nn : 0 ≤ Vlim := Finset.sum_nonneg fun j _ ↦
        sub_nonneg.mpr ((densityStieltjes _ (hσsq_diag j)).mono t.coe_nonneg)
      linarith
    obtain ⟨δ_F, hδ_F, hbound⟩ := exists_pos_vector_taylor_bound hF Cx (div_pos hε (by positivity :
      (0 : ℝ) < 2 * L))
    obtain ⟨η_x, hη_x, hosc_x⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont.continuousOn) δ_F hδ_F
    filter_upwards [hmesh.eventually (Iio_mem_nhds hη_x),
      htotQV.eventually (Iio_mem_nhds (lt_add_one Vlim))] with m hm htot_m
    rw [Real.dist_eq, sub_zero]
    calc |rem m|
        ≤ ∑ l : Fin (N m), (ε / (2 * L)) * ‖x (τ m l.succ) - x (τ m l.castSucc)‖ ^ 2 := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          have hdist_τ : dist (τ m l.succ) (τ m l.castSucc) ≤ η_x := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono m (Fin.castSucc_le_succ l)))]
            have hle_mesh : τ m l.succ - τ m l.castSucc ≤ (partitionMesh (grid m) : ℝ) := by
              simpa only [τ, NNReal.coe_sub ((hgrid m).monotone (Fin.castSucc_le_succ l))] using
                coe_sub_coe_le_partitionMesh (hgrid m).monotone l
            exact hle_mesh.trans hm.le
          exact hbound _ (mem_closedBall_zero_iff.mpr (hCx _ (hmem m l.castSucc)))
            _ (mem_closedBall_zero_iff.mpr (hCx _ (hmem m l.succ)))
            (by simpa [dist_eq_norm] using hosc_x _ (hmem m l.succ) _ (hmem m l.castSucc) hdist_τ)
      _ = (ε / (2 * L)) * totQV m := by
          rw [← Finset.mul_sum]; congr 1
          have hnsq (l : Fin (N m)) : ‖x (τ m l.succ) - x (τ m l.castSucc)‖ ^ 2 =
              ∑ j : d, ((x (τ m l.succ)).ofLp j - (x (τ m l.castSucc)).ofLp j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          simp_rw [hnsq, totQV, covariationSum_self]
          exact Finset.sum_comm
      _ ≤ (ε / (2 * L)) * L :=
          mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (div_nonneg hε.le (by positivity))
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (m : ℕ) : (∑ j : d, leftItoSum
      (fun s ↦ fderiv ℝ F (X s) (EuclideanSpace.single j (1 : ℝ)))
      (fun s ↦ (X s).ofLp j) (grid m)) =
      F (X t) - F (X 0) -
        (1 / 2 : ℝ) * ∑ l : Fin (N m), fderiv ℝ (fderiv ℝ F) (x (τ m l.castSucc))
          (x (τ m l.succ) - x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc)) - rem m := by
    have hsum_F : ∑ l : Fin (N m), (F (x (τ m l.succ)) - F (x (τ m l.castSucc))) =
        F (X t) - F (X 0) := by
      have h := Fin.sum_univ_succ_sub_castSucc (fun k : Fin (N m + 1) ↦ F (x (τ m k)))
      simpa only [hτ_last m, hτ_zero m, x, Real.toNNReal_coe, Real.toNNReal_zero] using h
    have hfirst (l : Fin (N m)) :
        fderiv ℝ F (x (τ m l.castSucc)) (x (τ m l.succ) - x (τ m l.castSucc)) =
          ∑ j : d, fderiv ℝ F (X (grid m l.castSucc)) (EuclideanSpace.single j (1 : ℝ)) *
            ((X (grid m l.succ)).ofLp j - (X (grid m l.castSucc)).ofLp j) := by
      simpa only [x, τ, Real.toNNReal_coe, PiLp.sub_apply] using
        fderiv_euclidean_eq_sum (fderiv ℝ F (x (τ m l.castSucc)))
          (x (τ m l.succ) - x (τ m l.castSucc))
    rw [← hsum_F]; dsimp only [rem]
    simp_rw [leftItoSum_def]
    rw [Finset.sum_comm]
    simp_rw [← hfirst]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [htel]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hsecond).sub hrem_zero

end VectorQuadraticAndTaylor

/-! ### Section 3: Global `C²` vector Itô formulas and chain-rule integrability -/

section VectorItoFormulas

private lemma locallyBrownianIntegrable_vec_continuous_mul
    {Ω E : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace.IsCompletelyMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {σ : ℝ≥0 → Ω → ℝ} {g : E → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (predictableLeftSample X s ω) * σ s ω) := by
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ (fun s ω ↦ g (predictableLeftSample X s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable hpredX.measurable
  exact hσ.mul_continuous_predictable hg_pred (by
    filter_upwards [hX_cont] with ω hcX
    exact (hg.comp hcX).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcX s])

private lemma locallyBrownianIntegrable_finsetSum {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i : ι, H i s ω) := by
  classical
  have hsub (S : Finset ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ S, H i s ω) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hH a).add ih
  exact hsub Finset.univ

private lemma localItoIntegral_finsetSum_indist {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun s ω ↦ ∑ i : ι, H i s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i : ι, hW.localItoIntegral (H i) t ω := by
  classical
  have hsub (S : Finset ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ S, H i s ω) ∧
      hW.localItoIntegral (fun s ω ↦ ∑ i ∈ S, H i s ω) ≡ᵐ[P]
        fun t ω ↦ ∑ i ∈ S, hW.localItoIntegral (H i) t ω := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩,
        hW.localItoIntegral_zero_indist hcW⟩
    | insert a S ha ih =>
      have heq : (fun s ω ↦ ∑ i ∈ insert a S, H i s ω) =
          H a + fun s ω ↦ ∑ i ∈ S, H i s ω := by ext s ω; simp [Finset.sum_insert ha]
      refine ⟨heq ▸ (hH a).add ih.1, ?_⟩
      filter_upwards [heq ▸ hW.localItoIntegral_add_indist hcW (hH a) ih.1, ih.2] with ω h1 h2 t
      have h1t := h1 t
      simp only [Pi.add_apply] at h1t
      rw [h1t, h2 t, Finset.sum_insert ha]
  exact (hsub Finset.univ).2

private lemma multiLocalItoIntegral_finsetSum_indist {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {H : ι → κ → ℝ≥0 → Ω → ℝ} (hH : ∀ i k, LocallyBrownianIntegrable ℱ P (H i k)) :
    multiLocalItoIntegral hB (fun k s ω ↦ ∑ i : ι, H i k s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i : ι, multiLocalItoIntegral hB (H i) t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦
      localItoIntegral_finsetSum_indist (hB.coord_isFilteredPreBrownianReal k) (hcB k)
        (fun i ↦ hH i k)] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simpa [Finset.sum_comm] using hω k t

private lemma integrableOn_continuousOn_mul_vec {g h : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 T)) (hh : IntegrableOn h (Iic T) nnvolume) :
    IntegrableOn (fun s ↦ g s * h s) (Iic T) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (hh.norm.const_mul C).mono'
    (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
      hh.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))

namespace ProbabilityTheory

/-- Chain-rule local Brownian integrability for the Fréchet derivative of a global `C²` function
`F : EuclideanSpace ℝ d → ℝ` evaluated at `predictableLeftSample X` and applied to a
coordinatewise locally Brownian integrable vector diffusion coefficient `σ`. -/
theorem locallyBrownianIntegrable_fderiv_comp
    {d Ω : Type*} [Fintype d] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X σ : ℝ≥0 → Ω → EuclideanSpace ℝ d} {F : EuclideanSpace ℝ d → ℝ}
    (hF : ContDiff ℝ 2 F) (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ s ω).ofLp j)) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) := by
  classical
  have heq : (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) =
      fun s ω ↦ ∑ j : d,
        fderiv ℝ F (predictableLeftSample X s ω) (EuclideanSpace.single j (1 : ℝ)) *
          (σ s ω).ofLp j := by
    ext s ω; exact fderiv_euclidean_eq_sum _ _
  rw [heq]
  refine locallyBrownianIntegrable_finsetSum fun j ↦ ?_
  have hcont_j : Continuous (fun z : EuclideanSpace ℝ d ↦
      fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      ((hF.fderiv_right (m := 1) (by norm_num)).continuous)
  exact locallyBrownianIntegrable_vec_continuous_mul hcont_j hX_ad hX_cont (hσ j)

/-- Pathwise Lebesgue integrability on `[0, T]` of the first- and second-order drift integrand
appearing in the finite-dimensional vector `C²` Itô formula. -/
theorem integrableOn_vector_ito_drift
    {d κ : Type*} [Fintype d] [Fintype κ] {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F)
    {X b : ℝ≥0 → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → EuclideanSpace ℝ d} {T : ℝ≥0}
    (hcX : Continuous X)
    (hb : ∀ j : d, IntegrableOn (fun s ↦ (b s).ofLp j) (Iic T) nnvolume)
    (hσ : ∀ k : κ, ∀ j : d, MemLp (fun s ↦ (σ k s).ofLp j) 2 (nnvolume.restrict (Ioc 0 T))) :
    IntegrableOn (fun s ↦ fderiv ℝ F (X s) (b s) +
      (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s) (σ k s) (σ k s)) (Iic T) nnvolume := by
  classical
  have hcont1 : Continuous (fderiv ℝ F) := (hF.fderiv_right (m := 1) (by norm_num)).continuous
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have h1 : IntegrableOn (fun s ↦ fderiv ℝ F (X s) (b s)) (Iic T) nnvolume := by
    have heq : (fun s ↦ fderiv ℝ F (X s) (b s)) =
        fun s ↦ ∑ j : d, fderiv ℝ F (X s) (EuclideanSpace.single j (1 : ℝ)) * (b s).ofLp j := by
      ext s; exact fderiv_euclidean_eq_sum _ _
    rw [heq]
    refine integrable_finsetSum Finset.univ fun j _ ↦ integrableOn_continuousOn_mul_vec ?_ (hb j)
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).continuous.comp (hcont1.comp hcX)).continuousOn
  have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) *
      ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s) (σ k s) (σ k s)) (Iic T) nnvolume := by
    have heq : (fun s ↦ ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s) (σ k s) (σ k s)) =
        fun s ↦ ∑ k : κ, ∑ j₁ : d, ∑ j₂ : d,
          fderiv ℝ (fderiv ℝ F) (X s) (EuclideanSpace.single j₁ (1 : ℝ))
            (EuclideanSpace.single j₂ (1 : ℝ)) * ((σ k s).ofLp j₁ * (σ k s).ofLp j₂) := by
      ext s; exact Finset.sum_congr rfl fun k _ ↦ bilinear_fderiv_euclidean_eq_sum _ _ _
    refine Integrable.const_mul ?_ (1 / 2)
    rw [heq]
    refine integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun j₂ _ ↦ integrableOn_continuousOn_mul_vec ?_ ?_
    · exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j₂ (1 : ℝ))).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ d →L[ℝ] ℝ)
          (EuclideanSpace.single j₁ (1 : ℝ))).continuous.comp (hcont2.comp hcX))).continuousOn
    · rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc']
      exact (hσ k j₁).integrable_mul (hσ k j₂)
  exact h1.add h2

/-- Almost sure continuity on `[0, T]` of the sum of a continuous martingale part `M` and the
indefinite Lebesgue integral of an almost surely `L¹([0, T])` drift process `a`. -/
theorem ae_continuousOn_vector_ito_rhs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {M a : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (ha : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ a s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, a s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, ha] with ω hcM haω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc' T).mp haω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc'])

end ProbabilityTheory

private lemma multiLocalItoIntegral_predictableLeftSample_vec_congr
    {d κ Ω : Type*} [Finite d] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} {g : EuclideanSpace ℝ d → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {σ : κ → ℝ≥0 → Ω → ℝ} (hσ : ∀ k, LocallyBrownianIntegrable ℱ P (σ k)) :
    multiLocalItoIntegral hB
      (fun k s ω' ↦ predictableLeftSample (fun u ω'' ↦ g (X u ω'')) s ω' * σ k s ω') ≡ᵐ[P]
    multiLocalItoIntegral hB (fun k s ω' ↦ g (predictableLeftSample X s ω') * σ k s ω') := by
  have : Fintype d := Fintype.ofFinite d
  filter_upwards [ae_all_iff.mpr fun k ↦
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      ((hσ k).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ g (X u ω))
          fun u ↦ (hg.measurable.comp (hX_ad u)).stronglyMeasurable)
        (hX_cont.mono fun _ hcX ↦ (hg.comp hcX).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          exact (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ g (X u ω'))
            (hg.comp hcX) s).symm))
      (locallyBrownianIntegrable_vec_continuous_mul hg hX_ad hX_cont (hσ k)).isStronglyPredictable
      fun _ ↦ hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ g (X u ω')) (hg.comp hcX) s,
          predictableLeftSample_eq_of_continuous hcX s]] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

private lemma exists_strictMono_ae_quadVar_vector
    {d κ Ω : Type*} [Finite d] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {η : κ → d → ℝ≥0 → Ω → ℝ} (hη : ∀ k j, BrownianIntegrable ℱ P (η k j))
    {t : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition t (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∃ (hg_diag : ∀ j : d, ∀ S : ℝ≥0,
          IntegrableOn (fun s ↦ ∑ k : κ, (η k j s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hg_plus : ∀ j₁ j₂ : d, ∀ S : ℝ≥0,
          IntegrableOn (fun s ↦ ∑ k : κ, (η k j₁ s ω + η k j₂ s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hg_minus : ∀ j₁ j₂ : d, ∀ S : ℝ≥0,
          IntegrableOn (fun s ↦ ∑ k : κ, (η k j₁ s ω - η k j₂ s ω) ^ 2) (Ioc 0 S) nnvolume),
        (∀ j : d, HasPathwiseQuadVarAlong
          (fun r ↦ indepMultiIto hB (fun k ↦ η k j) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg_diag j))
          0 (t : ℝ) atTop (fun m l ↦ (grid (φ m) l : ℝ))) ∧
        (∀ j₁ j₂ : d, HasPathwiseQuadVarAlong
          (fun r ↦ indepMultiIto hB (fun k ↦ η k j₁) r.toNNReal ω +
            indepMultiIto hB (fun k ↦ η k j₂) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg_plus j₁ j₂))
          0 (t : ℝ) atTop (fun m l ↦ (grid (φ m) l : ℝ))) ∧
        (∀ j₁ j₂ : d, HasPathwiseQuadVarAlong
          (fun r ↦ indepMultiIto hB (fun k ↦ η k j₁) r.toNNReal ω -
            indepMultiIto hB (fun k ↦ η k j₂) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg_minus j₁ j₂))
          0 (t : ℝ) atTop (fun m l ↦ (grid (φ m) l : ℝ))) := by
  have := hB.isProbabilityMeasure
  let K := d ⊕ (d × d) ⊕ (d × d)
  let H : K → κ → ℝ≥0 → Ω → ℝ
    | Sum.inl j => fun k ↦ η k j
    | Sum.inr (Sum.inl (j₁, j₂)) => fun k s ω ↦ η k j₁ s ω + η k j₂ s ω
    | Sum.inr (Sum.inr (j₁, j₂)) => fun k s ω ↦ η k j₁ s ω - η k j₂ s ω
  have hH_bi (p : K) (k : κ) : BrownianIntegrable ℱ P (H p k) := by
    rcases p with j | ⟨j₁, j₂⟩ | ⟨j₁, j₂⟩
    · exact hη k j
    · exact (hη k j₁).add (hη k j₂)
    · exact (hη k j₁).sub (hη k j₂)
  let g (p : K) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ k : κ, (H p k s ω) ^ 2
  have hg_int : ∀ᵐ ω ∂P, ∀ p : K, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ g p s ω) (Ioc 0 S) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun p : K ↦
      ae_all_iff.mpr fun k : κ ↦ (hH_bi p k).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hω p S
    exact integrable_finsetSum Finset.univ fun k _ ↦ hω p k S
  let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (t : ℝ)}
  let uqt : Unit ⊕ Q_rat → ℝ≥0 := Sum.elim (fun _ ↦ t) (fun q ↦ ⟨q.val, q.property.1⟩)
  have hu_le (qt : Unit ⊕ Q_rat) : uqt qt ≤ t := by
    cases qt with
    | inl _ => exact le_rfl
    | inr q => exact NNReal.coe_le_coe.mp q.property.2
  let f (idx : K × (Unit ⊕ Q_rat)) (m : ℕ) (ω : Ω) : ℝ :=
    covariationSum (fun s ↦ indepMultiIto hB (H idx.1) s ω)
      (fun s ↦ indepMultiIto hB (H idx.1) s ω) (fun i ↦ min (grid m i) (uqt idx.2))
  let lim (idx : K × (Unit ⊕ Q_rat)) (ω : Ω) : ℝ :=
    ∫ s in Ioc 0 (uqt idx.2), g idx.1 s ω ∂nnvolume
  have hclip (idx : K × (Unit ⊕ Q_rat)) : TendstoInMeasure P (f idx) atTop (lim idx) := by
    have hprob := hB.tendstoInMeasure_covariationSum_indepMultiIto hcB (hH_bi idx.1)
      (fun m ↦ isGridPartition_min (hu_le idx.2) (hgrid m))
      (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
        (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hgrid m).monotone (uqt idx.2)))
        hmesh)
    refine hprob.congr_right ?_
    filter_upwards [ae_all_iff.mpr fun k : κ ↦
      (hH_bi idx.1 k).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
    simp only [multiItoQuadVar_apply, itoQuadVar_apply, lim, g]
    exact (integral_finsetSum Finset.univ fun k _ ↦ hω k (uqt idx.2)).symm
  obtain ⟨φ, hφ, hae⟩ := exists_strictMono_ae_forall_countable (f := f) (g := lim) hclip
  have hM_add (j₁ j₂ : d) : indepMultiIto hB (H (Sum.inr (Sum.inl (j₁, j₂)))) ≡ᵐ[P]
      fun s ω ↦ indepMultiIto hB (fun k ↦ η k j₁) s ω +
        indepMultiIto hB (fun k ↦ η k j₂) s ω := by
    filter_upwards [ae_all_iff.mpr fun k ↦
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral_add_indist (hcB k) (hη k j₁) (hη k j₂)]
      with ω hω s
    simp only [indepMultiIto_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hω k s
  have hM_sub (j₁ j₂ : d) : indepMultiIto hB (H (Sum.inr (Sum.inr (j₁, j₂)))) ≡ᵐ[P]
      fun s ω ↦ indepMultiIto hB (fun k ↦ η k j₁) s ω -
        indepMultiIto hB (fun k ↦ η k j₂) s ω := by
    filter_upwards [ae_all_iff.mpr fun k ↦
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hcB k) (hη k j₁) (hη k j₂)]
      with ω hω s
    simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hω k s
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hg_int, hae, ae_all_iff.mpr fun p : K ↦ hB.ae_continuous_indepMultiIto hcB
      (hH_bi p), ae_all_iff.mpr fun j₁ ↦ ae_all_iff.mpr fun j₂ ↦ hM_add j₁ j₂,
    ae_all_iff.mpr fun j₁ ↦ ae_all_iff.mpr fun j₂ ↦ hM_sub j₁ j₂]
    with ω hgω hω hcont hadd hsub
  have hqv (p : K) : HasPathwiseQuadVarAlong
      (fun r ↦ indepMultiIto hB (H p) r.toNNReal ω)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hgω p))
      0 (t : ℝ) atTop (fun m l ↦ (grid (φ m) l : ℝ)) := by
    refine hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcont p)
      (continuous_densityStieltjes _ (hgω p)) (by simp) (fun m ↦ hgrid (φ m))
      (hmesh.comp hφ.tendsto_atTop) ?_ fun q hq ↦ ?_
    · have h0 := hω (p, Sum.inl ())
      dsimp only [f, lim, uqt, Sum.elim] at h0
      simpa only [densityStieltjes_apply, Real.toNNReal_coe] using h0
    · have h0 := hω (p, Sum.inr ⟨q, hq⟩)
      dsimp only [f, lim, uqt, Sum.elim] at h0
      have hq_nn : (q : ℝ).toNNReal = ⟨(q : ℝ), hq.1⟩ := by ext; exact Real.coe_toNNReal _ hq.1
      simpa only [densityStieltjes_apply, hq_nn] using h0
  refine ⟨fun j ↦ hgω (Sum.inl j), fun j₁ j₂ ↦ hgω (Sum.inr (Sum.inl (j₁, j₂))),
    fun j₁ j₂ ↦ hgω (Sum.inr (Sum.inr (j₁, j₂))), fun j ↦ hqv (Sum.inl j),
    fun j₁ j₂ ↦ hasPathwiseQuadVarAlong_congr_Icc (hqv (Sum.inr (Sum.inl (j₁, j₂))))
      fun r _ ↦ hadd j₁ j₂ r.toNNReal,
    fun j₁ j₂ ↦ hasPathwiseQuadVarAlong_congr_Icc (hqv (Sum.inr (Sum.inr (j₁, j₂))))
      fun r _ ↦ hsub j₁ j₂ r.toNNReal⟩

private lemma ito_formula_contDiff_vector_fixed_time
    {d κ Ω : Type*} [Fintype d] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → Ω → EuclideanSpace ℝ d}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j))
    (hb : ∀ j, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s ω).ofLp j) (Iic t) nnvolume)
    (hX : ∀ j, ∀ᵐ ω ∂P, ∀ s ≤ t, (X s ω).ofLp j = (X 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k u ω' ↦ (σ k u ω').ofLp j) s ω +
      ∫ u in Iic s, (b u ω).ofLp j ∂nnvolume) :
    (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let e (j : d) : EuclideanSpace ℝ d := EuclideanSpace.single j (1 : ℝ)
  let G (j : d) (s : ℝ≥0) (ω : Ω) : ℝ := fderiv ℝ F (X s ω) (e j)
  have hg_cont (j : d) : Continuous (fun z : EuclideanSpace ℝ d ↦ fderiv ℝ F z (e j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
      ((hF.fderiv_right (m := 1) (by norm_num)).continuous)
  have hX_ad_j (j : d) : Adapted ℱ (fun s ω ↦ (X s ω).ofLp j) :=
    fun s ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).measurable.comp (hX_ad s)
  have hX_cont_j (j : d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ (X s ω).ofLp j) :=
    hX_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc
  have hSj (j : d) : TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        G j (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω *
          (((X ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω).ofLp j -
            (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω).ofLp j)))
      atTop (fun ω ↦ multiLocalItoIntegral hB
          (fun k s ω' ↦ predictableLeftSample (G j) s ω' * (σ k s ω').ofLp j) t ω +
        ∫ s in Iic t, G j s ω * (b s ω).ofLp j ∂nnvolume) :=
    hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hcB
      (fun s ↦ (hg_cont j).measurable.comp (hX_ad s))
      (hX_cont.mono fun _ hc ↦ (hg_cont j).comp hc)
      (hX_ad_j j) (fun k ↦ hσ k j) (hb j) (hX j)
  have hS := tendstoInMeasure_finset_sum_real Finset.univ fun j _ ↦ hSj j
  have hG_eq : (fun ω ↦ ∑ j : d, multiLocalItoIntegral hB
      (fun k s ω' ↦ predictableLeftSample (G j) s ω' * (σ k s ω').ofLp j) t ω) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω')) t ω := by
    have h1 := ae_all_iff.mpr fun j ↦
      (multiLocalItoIntegral_predictableLeftSample_vec_congr hB hcB (hg_cont j) hX_ad hX_cont
        (fun k ↦ hσ k j)).ae_eq_eval t
    have h2 := (multiLocalItoIntegral_finsetSum_indist hB hcB
      (H := fun j k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (e j) * (σ k s ω').ofLp j)
      fun j k ↦ locallyBrownianIntegrable_vec_continuous_mul (hg_cont j) hX_ad hX_cont
        (hσ k j)).ae_eq_eval t
    have hsum_fn : (fun k s ω' ↦ ∑ j : d, fderiv ℝ F (predictableLeftSample X s ω') (e j) *
        (σ k s ω').ofLp j) =
        fun k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω') := by
      ext k s ω'; exact (fderiv_euclidean_eq_sum _ _).symm
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [Finset.sum_congr rfl fun j _ ↦ hω1 j, ← hω2, hsum_fn]
  obtain ⟨ν, hν_st, _, hν_ev, hσ_bi⟩ :=
    exists_finset_localizing_stopping (H := fun (p : κ × d) s ω ↦ (σ p.1 s ω).ofLp p.2)
      fun p ↦ hσ p.1 p.2
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      F (X t ω) - F (X 0 ω) =
        multiLocalItoIntegral hB
          (fun k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω')) t ω +
        ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
    let ηR (k : κ) (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ ν R ω then (σ k s ω).ofLp j else 0
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_quadVar_vector hB hcB (η := ηR)
      (fun k j ↦ hσ_bi R (k, j)) hπ hmesh
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    have hstop (j : d) := hB.stoppedProcess_multiLocalItoIntegral_indist hcB (fun k ↦ hσ k j)
      (hν_st R)
    have hloc (j : d) := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB
      (fun k ↦ hσ_bi R (k, j))
    filter_upwards [hX_cont, ae_all_iff.mpr hb, ae_all_iff.mpr hX,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ (hσ k j).ae_memLp,
      hqv, hS_ae, hG_eq, ae_all_iff.mpr hstop, ae_all_iff.mpr hloc] with
      ω hcX hbω hXω hσlp ⟨hdiag, hplus, hminus, hqv_d, hqv_p, hqv_m⟩ hSω hGeq hst hl htν
    let σR_vec (k : κ) (s : ℝ≥0) : EuclideanSpace ℝ d :=
      WithLp.toLp 2 fun j ↦ ηR k j s ω
    have hσR_eq (k : κ) {s : ℝ≥0} (hs : s ≤ t) : σR_vec k s = σ k s ω := by
      ext j; dsimp only [σR_vec, ηR]; exact ite_eq_left ((WithTop.coe_le_coe.mpr hs).trans htν.le)
    have hM_eq (j : d) {s : ℝ≥0} (hs : s ≤ t) :
        (X s ω).ofLp j = (X 0 ω).ofLp j + indepMultiIto hB (fun k ↦ ηR k j) s ω +
          ∫ u in Iic s, (b u ω).ofLp j ∂nnvolume := by
      have hs1 := hst j s
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le)] at hs1
      rw [hXω j s hs, hs1, hl j s]
    have hpath := tendsto_leftItoSum_vector_pathwise
      (M := fun j s ↦ indepMultiIto hB (fun k ↦ ηR k j) s ω)
      (σ := σR_vec) (fun m ↦ hπ (φ (ψ m))) (hmesh.comp (hφ.comp hψ).tendsto_atTop)
      hcX hbω (fun j s hs ↦ hM_eq j hs) hdiag hplus hminus
      (fun j ↦ hasPathwiseQuadVarAlong_comp_nat (hqv_d j) hψ)
      (fun j₁ j₂ ↦ hasPathwiseQuadVarAlong_comp_nat (hqv_p j₁ j₂) hψ)
      (fun j₁ j₂ ↦ hasPathwiseQuadVarAlong_comp_nat (hqv_m j₁ j₂) hψ) hF
    have hSω' : Tendsto (fun m ↦ ∑ j : d,
        leftItoSum (fun s ↦ fderiv ℝ F (X s ω) (e j)) (fun s ↦ (X s ω).ofLp j)
          (uniformNNRealGrid t (φ (ψ m)))) atTop
        (𝓝 (multiLocalItoIntegral hB
            (fun k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω')) t ω +
          ∑ j : d, ∫ s in Iic t, G j s ω * (b s ω).ofLp j ∂nnvolume)) := by
      rw [← hGeq, ← Finset.sum_add_distrib]
      refine hSω.congr fun m ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [G, uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hI1 (j : d) : IntegrableOn (fun s ↦ G j s ω * (b s ω).ofLp j) (Iic t) nnvolume :=
      integrableOn_continuousOn_mul_vec ((hg_cont j).comp hcX).continuousOn (hbω j)
    have hdrift1 : (∑ j : d, ∫ s in Iic t, G j s ω * (b s ω).ofLp j ∂nnvolume) =
        ∫ s in Iic t, fderiv ℝ F (X s ω) (b s ω) ∂nnvolume := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hI1 j]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (fderiv_euclidean_eq_sum _ _).symm
    have hdrift2 : ∫ s in Iic t, (∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σR_vec k s) (σR_vec k s))
        ∂nnvolume = ∫ s in Iic t,
          (∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Iic fun s hs ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [hσR_eq k hs]
    have hσ_mem (k : κ) (j : d) :
        MemLp (fun s ↦ (σ k s ω).ofLp j) 2 (nnvolume.restrict (Ioc 0 t)) := by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using
        hσlp k j t
    have hi_tot := integrableOn_vector_ito_drift hF hcX hbω hσ_mem
    have hi1 : IntegrableOn (fun s ↦ fderiv ℝ F (X s ω) (b s ω)) (Iic t) nnvolume := by
      rw [show (fun s ↦ fderiv ℝ F (X s ω) (b s ω)) =
        fun s ↦ ∑ j : d, G j s ω * (b s ω).ofLp j by ext s; exact fderiv_euclidean_eq_sum _ _]
      exact integrable_finsetSum Finset.univ fun j _ ↦ hI1 j
    have hi2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) *
        ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) (Iic t) nnvolume :=
      (hi_tot.sub hi1).congr (Filter.Eventually.of_forall fun s ↦ by
        simp only [Pi.sub_apply, add_sub_cancel_left])
    rw [hdrift1] at heq; rw [hdrift2] at heq
    rw [integral_add hi1 hi2, show ∫ s in Iic t, (1 / 2 : ℝ) *
        ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω) ∂nnvolume =
        (1 / 2) * ∫ s in Iic t,
          ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω) ∂nnvolume by
      exact integral_const_mul _ _]
    linarith
  filter_upwards [hν_ev t, ae_all_iff.mpr hon_R] with _ ⟨R, hR⟩ hon
  exact hon R hR

end VectorItoFormulas

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section VectorItoPublic

variable {d κ Ω : Type*} [Fintype d] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}

/-- **Global vector `C²` Itô formula (`ContDiff ℝ 2`)** for finite-dimensional continuous
Brownian semimartingales driven by a finite family of independent filtered Brownian motions on a raw
filtration `ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_contDiff_vector
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → Ω → EuclideanSpace ℝ d}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j))
    (hb : ∀ j, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s ω).ofLp j) (Iic T) nnvolume)
    (hX : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp j = (X 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
      ∫ s in Iic t, (b s ω).ofLp j ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
  have hM_cont := hB.ae_continuous_multiLocalItoIntegral hcB
    fun k ↦ locallyBrownianIntegrable_fderiv_comp hF hX_ad hX_cont (hσ k)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ fderiv ℝ F (X s ω) (b s ω) +
      (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) (Iic T) nnvolume := by
    filter_upwards [hX_cont, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ (hσ k j).ae_memLp] with ω hcX hbω hσlp
    exact integrableOn_vector_ito_drift hF hcX hbω fun k j ↦ by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using
        hσlp k j T
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_vector_fixed_time hB hcB hF t hX_ad
    hX_cont hσ (fun j ↦ (hb j).mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    fun j ↦ (hX j).mono fun _ h s hs ↦ h s (hs.trans ht)
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ hc ↦ ((hF.continuous.comp hc).sub continuous_const).continuousOn)
    (ae_continuousOn_vector_ito_rhs hM_cont hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_vector` where `X` appears directly
inside `multiLocalItoIntegral`. -/
theorem ito_formula_contDiff_vector_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {F : EuclideanSpace ℝ d → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → Ω → EuclideanSpace ℝ d}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j))
    (hb : ∀ j, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s ω).ofLp j) (Iic T) nnvolume)
    (hX : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp j = (X 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
      ∫ s in Iic t, (b s ω).ofLp j ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB (fun k s ω' ↦ fderiv ℝ F (X s ω') (σ k s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
  classical
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hcongr (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ k s ω')) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (X s ω') (σ k s ω')) := by
    have hsm : IsStronglyPredictable ℱ (fun s ω' ↦ fderiv ℝ F (X s ω') (σ k s ω')) := by
      have heq : (fun s ω' ↦ fderiv ℝ F (X s ω') (σ k s ω')) = fun s ω' ↦ ∑ j : d,
          fderiv ℝ F (X s ω') (EuclideanSpace.single j (1 : ℝ)) * (σ k s ω').ofLp j := by
        ext s ω'; exact fderiv_euclidean_eq_sum (fderiv ℝ F (X s ω')) (σ k s ω')
      rw [heq]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hc : Continuous (fun z : EuclideanSpace ℝ d ↦
          fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hF.fderiv_right (m := 1) (by norm_num)).continuous
      exact (hc.stronglyMeasurable.comp_measurable hX_pred.measurable).mul
        (hσ k j).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      (locallyBrownianIntegrable_fderiv_comp hF hX_ad hX_cont (hσ k)) hsm fun _ ↦
        hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
          rw [predictableLeftSample_eq_of_continuous hcX s]
  filter_upwards [hB.ito_formula_contDiff_vector hcB hF hX_ad hX_cont hσ hb hX,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  rw [hito t ht]; congr 1
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ heq k t

end VectorItoPublic

end ProbabilityTheory.IsFilteredIndepPreBrownian

end
end
