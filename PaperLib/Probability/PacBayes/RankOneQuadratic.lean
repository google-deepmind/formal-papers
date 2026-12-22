module

public import PaperLib.Probability.PacBayes.RankOneRademacher

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Rank-One Quadratic Concentration on the Euclidean Unit Ball

Non-asymptotic rank-aware (`min n d`) concentration inequalities for empirical averages of
rank-one positive-semidefinite quadratic forms on `EuclideanSpace ℝ (Fin d)` (Oliveira 2010),
built on `PaperLib.Probability.PacBayes.RankOneRademacher`:

1. **Ghost symmetrization and finite downward induction**:
   `ProbabilityTheory.oliveira_rankOne_quadratic_tail` and
   `ProbabilityTheory.oliveira_rankOne_quadratic_tail_pi`.
2. **High-probability uniform bounds and expected discrepancy**:
   `ProbabilityTheory.oliveira_rankOne_quadratic_highProb`,
   `ProbabilityTheory.oliveira_rankOne_quadratic_highProb_sqrt`,
   `ProbabilityTheory.oliveira_rankOne_quadratic_highProb_pi`, and
   `ProbabilityTheory.integral_empiricalQuadDiscrepancy_le`.
3. **Planar Rademacher witness**:
   `ProbabilityTheory.exists_fin_two_rankOne_and_lowerTail_witness` exhibits a planar Rademacher
   product law on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying the bounded-norm and
   second-moment hypotheses of `oliveira_rankOne_quadratic_tail` and the `L⁴`–`L²`
   hypercontractivity hypotheses of `oliveira_sampleCov_lower_tail`.

## Main declarations

* `ProbabilityTheory.oliveira_rankOne_quadratic_tail`
* `ProbabilityTheory.oliveira_rankOne_quadratic_tail_pi`
* `ProbabilityTheory.oliveira_rankOne_quadratic_highProb`
* `ProbabilityTheory.oliveira_rankOne_quadratic_highProb_sqrt`
* `ProbabilityTheory.oliveira_rankOne_quadratic_highProb_pi`
* `ProbabilityTheory.integral_empiricalQuadDiscrepancy_le`
* `ProbabilityTheory.exists_fin_two_rankOne_and_lowerTail_witness`

## References

* Tomas Vaškevičius, Nikita Zhivotovskiy, *Suboptimality of Constrained Least Squares and
  Improvements via Non-Linear Predictors*, arXiv:2009.09304 (2020) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Ghost Symmetrization, Downward Induction, and Tail Bounds -/

section GhostSymmetrizationAndInduction

private lemma rankOne_half_measure_le_prod {n d : ℕ}
    (P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (P_i i)]
    {M u : ℝ} (hsupp : ∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M)
    (popMat : Matrix (Fin d) (Fin d) ℝ)
    (V_sel : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hV_meas : Measurable V_sel) (hV_norm : ∀ w, ‖V_sel w‖ ≤ 1)
    (hq2u : (Measure.pi P_i).real
      {w : Fin n → EuclideanSpace ℝ (Fin d) | 2 * u < ‖rankOneOuterMean w - popMat‖} ≤
      (4⁻¹ : ℝ))
    (hcheb_fixed : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 →
      (Measure.pi P_i).real
        {w' | u / 4 < |⟪v, ((rankOneOuterMean w' - popMat).toEuclideanLin) v⟫|} ≤ (4⁻¹ : ℝ)) :
    let Pn := Measure.pi P_i
    let B_norm : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {w | ∀ i : Fin n, ‖w i‖ ≤ M}
    let E_u : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {w | u < ‖rankOneOuterMean w - popMat‖}
    let E_2u : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {w' | ‖rankOneOuterMean w' - popMat‖ ≤ 2 * u}
    let G : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
      {p | p.1 ∈ E_u ∩ B_norm ∧ p.2 ∈ E_2u ∩ B_norm ∧
        |⟪V_sel p.1, ((rankOneOuterMean p.2 - popMat).toEuclideanLin) (V_sel p.1)⟫| ≤ u / 4}
    2⁻¹ * Pn.real E_u ≤ (Pn.prod Pn).real G := by
  intro Pn B_norm E_u E_2u G
  have hEu_meas : MeasurableSet E_u :=
    measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_rankOneOuterMean.sub continuous_const)).measurable
  have hE2u_meas : MeasurableSet E_2u :=
    measurableSet_le
      (continuous_norm.comp (continuous_rankOneOuterMean.sub continuous_const)).measurable
      measurable_const
  have hB_meas : MeasurableSet B_norm := by
    rw [show B_norm = ⋂ i : Fin n, {w | ‖w i‖ ≤ M} by ext w; simp [B_norm]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_norm.comp (continuous_apply i)).measurable measurable_const
  have hB_ae : ∀ᵐ w ∂Pn, w ∈ B_norm :=
    eventually_all.mpr fun i ↦ (measurePreserving_eval P_i i).quasiMeasurePreserving.ae (hsupp i)
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = (Prod.fst ⁻¹' (E_u ∩ B_norm)) ∩ ((Prod.snd ⁻¹' (E_2u ∩ B_norm)) ∩
        {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          |⟪V_sel p.1, ((rankOneOuterMean p.2 - popMat).toEuclideanLin) (V_sel p.1)⟫| ≤
            u / 4}) := rfl
    rw [hG_eq]
    refine ((hEu_meas.inter hB_meas).preimage measurable_fst).inter
      (((hE2u_meas.inter hB_meas).preimage measurable_snd).inter ?_)
    have hquad_meas : Measurable fun p :
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        |⟪V_sel p.1, ((rankOneOuterMean p.2 - popMat).toEuclideanLin) (V_sel p.1)⟫| := by
      have hsum_eq : (fun p :
          (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          |⟪V_sel p.1, ((rankOneOuterMean p.2 - popMat).toEuclideanLin) (V_sel p.1)⟫|) =
          fun p ↦ |∑ j : Fin d, (V_sel p.1).ofLp j *
            ∑ k : Fin d, (rankOneOuterMean p.2 - popMat) j k * (V_sel p.1).ofLp k| := by
        ext p
        congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum_eq]
      refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      have hvj : Measurable fun p :
          (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (V_sel p.1).ofLp j :=
        ((EuclideanSpace.proj j).continuous.measurable.comp hV_meas).comp measurable_fst
      refine hvj.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hA : Measurable fun p :
          (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (rankOneOuterMean p.2 - popMat) j k :=
        (((continuous_apply k).comp ((continuous_apply j).comp
          (continuous_rankOneOuterMean.sub continuous_const))).measurable).comp measurable_snd
      have hvk : Measurable fun p :
          (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (V_sel p.1).ofLp k :=
        ((EuclideanSpace.proj k).continuous.measurable.comp hV_meas).comp measurable_fst
      exact hA.mul hvk
    exact measurableSet_le hquad_meas measurable_const
  have hEuB : Pn.real E_u = Pn.real (E_u ∩ B_norm) := by
    refine measureReal_congr ?_
    filter_upwards [hB_ae] with w hw; simp [hw]
  have hslice : ∀ w ∈ E_u ∩ B_norm, (2⁻¹ : ℝ) ≤ Pn.real (Prod.mk w ⁻¹' G) := fun w hw ↦ by
    have hpre_eq : Prod.mk w ⁻¹' G =
        (E_2u ∩ {w' | |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫| ≤
          u / 4}) ∩ B_norm := by
      ext w'
      exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨⟨h2.1, h3⟩, h2.2⟩,
        fun ⟨⟨h2, h3⟩, hB⟩ ↦ ⟨hw, ⟨h2, hB⟩, h3⟩⟩
    have hcongr : Pn.real (Prod.mk w ⁻¹' G) =
        Pn.real (E_2u ∩
          {w' | |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫| ≤
            u / 4}) := by
      rw [hpre_eq]
      refine measureReal_congr ?_
      filter_upwards [hB_ae] with w' hw'; simp [hw']
    rw [hcongr]
    let C₁ := E_2u
    let C₂ := {w' : Fin n → EuclideanSpace ℝ (Fin d) |
      |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫| ≤ u / 4}
    have hC₂_meas : MeasurableSet C₂ := by
      refine measurableSet_le ?_ measurable_const
      have hcont : Continuous fun w' : Fin n → EuclideanSpace ℝ (Fin d) ↦
          |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫| :=
        continuous_abs.comp (continuous_const.inner
          ((continuous_toEuclideanLin_eval (V_sel w)).comp
            (continuous_rankOneOuterMean.sub continuous_const)))
      exact hcont.measurable
    have hc1 : Pn.real C₁ᶜ ≤ (4⁻¹ : ℝ) := by
      have hceq : C₁ᶜ = {w' | 2 * u < ‖rankOneOuterMean w' - popMat‖} := by
        ext w'; simp [C₁, E_2u]
      rw [hceq]; exact hq2u
    have hc2 : Pn.real C₂ᶜ ≤ (4⁻¹ : ℝ) := by
      have hceq : C₂ᶜ =
          {w' | u / 4 <
            |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫|} := by
        ext w'; simp [C₂]
      rw [hceq]; exact hcheb_fixed (V_sel w) (hV_norm w)
    have hcompl : Pn.real (C₁ ∩ C₂)ᶜ ≤ (2⁻¹ : ℝ) := by
      rw [Set.compl_inter]
      exact (measureReal_union_le _ _).trans (by linarith)
    rw [measureReal_compl (hE2u_meas.inter hC₂_meas), probReal_univ] at hcompl
    linarith
  have hprod_int : (Pn.prod Pn).real G = ∫ w, Pn.real (Prod.mk w ⁻¹' G) ∂Pn := by
    rw [Measure.real_def, Measure.prod_apply hG_meas,
      ← integral_toReal (Measurable.aemeasurable (measurable_measure_prodMk_left hG_meas))
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    rfl
  rw [hEuB, hprod_int]
  have hf_int : Integrable (fun w ↦ Pn.real (Prod.mk w ⁻¹' G)) Pn :=
    Integrable.of_bound
      ((ENNReal.measurable_toReal.comp
        (measurable_measure_prodMk_left hG_meas)).aestronglyMeasurable) 1
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hind_int : Integrable ((E_u ∩ B_norm).indicator fun _ ↦ (2⁻¹ : ℝ)) Pn :=
    (integrable_const (2⁻¹ : ℝ)).indicator (hEu_meas.inter hB_meas)
  calc 2⁻¹ * Pn.real (E_u ∩ B_norm)
      = ∫ w, (E_u ∩ B_norm).indicator (fun _ ↦ (2⁻¹ : ℝ)) w ∂Pn := by
        rw [integral_indicator_const _ (hEu_meas.inter hB_meas), smul_eq_mul, mul_comm]
    _ ≤ ∫ w, Pn.real (Prod.mk w ⁻¹' G) ∂Pn :=
        integral_mono hind_int hf_int fun w ↦ by
          by_cases hw : w ∈ E_u ∩ B_norm
          · rw [Set.indicator_of_mem hw]; exact hslice w hw
          · rw [Set.indicator_of_notMem hw]; exact measureReal_nonneg

private lemma rankOne_step_downward {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ i, IsProbabilityMeasure (P_i i)]
    {M σ : ℝ} (hM : 0 < M) (hσ : 0 ≤ σ)
    (hsupp : ∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M)
    (hpop : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i ≤ σ ^ 2 * ‖v‖ ^ 2)
    {u : ℝ} (hu_pos : 0 < u)
    (hu_cheb : 8 * M * σ / Real.sqrt (n : ℝ) ≤ u)
    (hq2u : (Measure.pi P_i).real
      {w : Fin n → EuclideanSpace ℝ (Fin d) |
        2 * u < ‖rankOneOuterMean w -
          (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i‖} ≤ (4⁻¹ : ℝ)) :
    (Measure.pi P_i).real
      {w : Fin n → EuclideanSpace ℝ (Fin d) |
        u < ‖rankOneOuterMean w -
          (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i‖} ≤
      8 * (min n d : ℝ) *
        Real.exp (-((n : ℝ) * u ^ 2) / (38 * M ^ 2 * (σ ^ 2 + u))) := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi P_i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let popMat : Matrix (Fin d) (Fin d) ℝ :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i
  obtain ⟨hPop_symm, hPop_quad, _⟩ := empiricalQuadDiscrepancy_pi_eq_norm P_i hsupp
  obtain ⟨v_star, hv_meas, hv_norm, hv_spec⟩ := exists_measurable_unitBall_witness hPop_symm u
  let V_sel : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ v_star (rankOneOuterMean w)
  have hV_meas : Measurable V_sel := hv_meas.comp continuous_rankOneOuterMean.measurable
  let E_u : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {w | u < ‖rankOneOuterMean w - popMat‖}
  let E_2u : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {w' | ‖rankOneOuterMean w' - popMat‖ ≤ 2 * u}
  have hcheb_fixed : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 →
      Pn.real {w' | u / 4 < |⟪v, ((rankOneOuterMean w' - popMat).toEuclideanLin) v⟫|} ≤
        (4⁻¹ : ℝ) :=
    fun v hv1 ↦
      rankOne_cheb_fixed_dir hn hM hσ hu_pos hsupp hpop hu_cheb hPop_quad v hv1
  let B_norm : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {w | ∀ i : Fin n, ‖w i‖ ≤ M}
  let G : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∈ E_u ∩ B_norm ∧ p.2 ∈ E_2u ∩ B_norm ∧
      |⟪V_sel p.1, ((rankOneOuterMean p.2 - popMat).toEuclideanLin) (V_sel p.1)⟫| ≤ u / 4}
  have hhalf_qu : 2⁻¹ * Pn.real E_u ≤ (Pn.prod Pn).real G :=
    rankOne_half_measure_le_prod P_i hsupp popMat V_sel hV_meas
      (fun w ↦ hv_norm (rankOneOuterMean w)) hq2u hcheb_fixed
  let S_mat : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Matrix (Fin d) (Fin d) ℝ :=
    fun w w' ↦ (2⁻¹ : ℝ) • (rankOneOuterMean w + rankOneOuterMean w')
  let τ_fn : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun w w' ↦ max (3 * u / 4) ((2⁻¹ : ℝ) * (‖S_mat w w'‖ - σ ^ 2 - u))
  let H_sym : Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∈ B_norm ∧ p.2 ∈ B_norm ∧
      τ_fn p.1 p.2 < ‖rankOneOuterMean p.1 - rankOneOuterMean p.2‖}
  have hPop_norm : ‖popMat‖ ≤ σ ^ 2 := by
    refine norm_symm_le_of_abs_inner_le hPop_symm (sq_nonneg σ) fun v ↦ ?_
    rw [hPop_quad v]
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    rw [abs_of_nonneg hnn]
    exact hpop v
  have hG_sub_H : G ⊆ H_sym := by
    rintro ⟨w, w'⟩ ⟨⟨hw_u, hw_B⟩, ⟨hw'_2u, hw'_B⟩, hghost⟩
    refine ⟨hw_B, hw'_B, max_lt ?_ ?_⟩
    · have hv_gt := hv_spec (rankOneOuterMean w) (isSymm_rankOneOuterMean w) hw_u
      have hv_le1 : ‖V_sel w‖ ≤ 1 := hv_norm (rankOneOuterMean w)
      have hdiff_quad :
          |⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫| ≤
            ‖rankOneOuterMean w - rankOneOuterMean w'‖ := by
        calc |⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫|
            ≤ ‖rankOneOuterMean w - rankOneOuterMean w'‖ * ‖V_sel w‖ ^ 2 :=
              abs_inner_toEuclideanLin_le_norm _ _
          _ ≤ ‖rankOneOuterMean w - rankOneOuterMean w'‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv_le1) (norm_nonneg _)
          _ = ‖rankOneOuterMean w - rankOneOuterMean w'‖ := mul_one _
      have hsplit_quad :
          ⟪V_sel w, ((rankOneOuterMean w - popMat).toEuclideanLin) (V_sel w)⟫ =
            ⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫ +
              ⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫ := by
        have hm : rankOneOuterMean w - popMat =
            (rankOneOuterMean w - rankOneOuterMean w') + (rankOneOuterMean w' - popMat) := by
          abel
        rw [hm, map_add, LinearMap.add_apply, inner_add_right]
      have habs_tri : |⟪V_sel w, ((rankOneOuterMean w - popMat).toEuclideanLin) (V_sel w)⟫| ≤
          |⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫| +
            |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫| := by
        rw [hsplit_quad]; exact abs_add_le _ _
      change u < |⟪V_sel w, ((rankOneOuterMean w - popMat).toEuclideanLin) (V_sel w)⟫| at hv_gt
      linarith
    · let Dw : ℝ := ‖rankOneOuterMean w - popMat‖
      let Dw' : ℝ := ‖rankOneOuterMean w' - popMat‖
      have hS_decomp : S_mat w w' =
          (2⁻¹ : ℝ) • (rankOneOuterMean w - popMat) +
            (2⁻¹ : ℝ) • (rankOneOuterMean w' - popMat) + popMat := by
        dsimp only [S_mat]; ext j k
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
      have hS_le : ‖S_mat w w'‖ ≤ (2⁻¹ : ℝ) * Dw + u + σ ^ 2 := by
        have h1 : ‖S_mat w w'‖ ≤
            ‖(2⁻¹ : ℝ) • (rankOneOuterMean w - popMat) +
              (2⁻¹ : ℝ) • (rankOneOuterMean w' - popMat)‖ + ‖popMat‖ := by
          rw [hS_decomp]; exact norm_add_le _ _
        have h2 : ‖(2⁻¹ : ℝ) • (rankOneOuterMean w - popMat) +
              (2⁻¹ : ℝ) • (rankOneOuterMean w' - popMat)‖ ≤
            (2⁻¹ : ℝ) * Dw + (2⁻¹ : ℝ) * Dw' :=
          (norm_add_le _ _).trans_eq (by simp [Dw, Dw', norm_smul])
        change Dw' ≤ 2 * u at hw'_2u
        linarith [hPop_norm]
      by_cases hDw_lt : Dw < 3 * u
      · have hv_gt := hv_spec (rankOneOuterMean w) (isSymm_rankOneOuterMean w) hw_u
        have hv_le1 : ‖V_sel w‖ ≤ 1 := hv_norm (rankOneOuterMean w)
        have hdiff_quad :
            |⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫| ≤
              ‖rankOneOuterMean w - rankOneOuterMean w'‖ :=
          (abs_inner_toEuclideanLin_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv_le1)
              (norm_nonneg _)).trans_eq (mul_one _))
        have hsplit_quad :
            ⟪V_sel w, ((rankOneOuterMean w - popMat).toEuclideanLin) (V_sel w)⟫ =
              ⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫ +
                ⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫ := by
          have hm : rankOneOuterMean w - popMat =
              (rankOneOuterMean w - rankOneOuterMean w') + (rankOneOuterMean w' - popMat) := by
            abel
          rw [hm, map_add, LinearMap.add_apply, inner_add_right]
        have habs_tri : |⟪V_sel w, ((rankOneOuterMean w - popMat).toEuclideanLin) (V_sel w)⟫| ≤
            |⟪V_sel w, ((rankOneOuterMean w - rankOneOuterMean w').toEuclideanLin) (V_sel w)⟫| +
              |⟪V_sel w, ((rankOneOuterMean w' - popMat).toEuclideanLin) (V_sel w)⟫| := by
          rw [hsplit_quad]; exact abs_add_le _ _
        change u < |⟪V_sel w, ((rankOneOuterMean w - popMat).toEuclideanLin) (V_sel w)⟫| at hv_gt
        linarith
      · push Not at hDw_lt
        have hrev : Dw ≤ ‖rankOneOuterMean w - rankOneOuterMean w'‖ + Dw' := by
          have hm : rankOneOuterMean w - popMat =
              (rankOneOuterMean w - rankOneOuterMean w') + (rankOneOuterMean w' - popMat) := by
            abel
          dsimp only [Dw, Dw']
          rw [hm]; exact norm_add_le _ _
        change Dw' ≤ 2 * u at hw'_2u
        change u < Dw at hw_u
        linarith
  have hsymm_bd := rankOne_symm_rademacher_bound hn hd P_i hM hσ hu_pos
  have hchain : 2⁻¹ * Pn.real E_u ≤
      4 * (min n d : ℝ) * Real.exp (-((n : ℝ) * u ^ 2) / (38 * M ^ 2 * (σ ^ 2 + u))) :=
    hhalf_qu.trans ((measureReal_mono hG_sub_H).trans hsymm_bd)
  linarith

private lemma oliveira_rankOne_strict_tail_pi_bdd {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ i, IsProbabilityMeasure (P_i i)]
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hsupp : ∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M)
    (hpop : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i ≤ σ ^ 2 * ‖v‖ ^ 2)
    {s : ℝ} (hs : 0 < s) :
    (Measure.pi P_i).real
      {w : Fin n → EuclideanSpace ℝ (Fin d) | s < empiricalQuadDiscrepancy (fun i w ↦ w i)
        (Measure.pi P_i) w} ≤
      32 * (min n d : ℝ) * Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi P_i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin_ge1 : (1 : ℝ) ≤ (min n d : ℝ) := by
    have hm1 : 1 ≤ min n d := le_min hn hd
    exact_mod_cast hm1
  have houter_int : ∀ i : Fin n, Integrable rankOneOuterMatrix (P_i i) := fun i ↦
    Integrable.of_bound continuous_rankOneOuterMatrix.aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hsupp i] with x hx
      exact (norm_rankOneOuterMatrix_le x).trans (pow_le_pow_left₀ (norm_nonneg x) hx 2))
  let popMat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i
  obtain ⟨_, _, hdisc_eq⟩ := empiricalQuadDiscrepancy_pi_eq_norm P_i hsupp
  simp_rw [hdisc_eq]
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hae0 : ∀ᵐ w ∂Pn, ‖rankOneOuterMean w - popMat‖ = 0 := by
      have hall0 : ∀ᵐ w ∂Pn, ∀ i : Fin n, w i = 0 :=
        eventually_all.mpr fun i ↦ by
          filter_upwards [(measurePreserving_eval P_i i).quasiMeasurePreserving.ae (hsupp i)]
            with w hw using norm_le_zero_iff.mp hw
      have hPop0 : popMat = 0 := by
        dsimp only [popMat]
        have hsum0 : ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (by
            filter_upwards [hsupp i] with x hx
            rw [norm_le_zero_iff.mp hx, rankOneOuterMatrix_zero, Pi.zero_apply])
        rw [hsum0, smul_zero]
      filter_upwards [hall0] with w hw
      have hemp0 : rankOneOuterMean w = 0 := by
        rw [show w = fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d)) from funext hw,
          rankOneOuterMean_zero]
      simp [hemp0, hPop0]
    have hmeas0 : Pn.real {w | s < ‖rankOneOuterMean w - popMat‖} = 0 := by
      rw [Measure.real_def, measure_mono_null (s := {w | s < ‖rankOneOuterMean w - popMat‖})
        (t := {w | ‖rankOneOuterMean w - popMat‖ ≠ 0})
        (fun w (hw : s < _) h0 ↦ absurd (hs.trans (h0 ▸ hw)) (lt_irrefl 0))
        (ae_iff.mp hae0), ENNReal.toReal_zero]
    change Pn.real {w | s < ‖rankOneOuterMean w - popMat‖} ≤ _
    rw [hmeas0]; positivity
  · by_cases hcheb : s < 8 * M * σ / Real.sqrt (n : ℝ)
    · have hexp_ge : -1 ≤ -((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s)) := by
        rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
        have h1 : s * Real.sqrt (n : ℝ) < 8 * M * σ :=
          (lt_div_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hcheb
        have h2 : (s * Real.sqrt (n : ℝ)) ^ 2 ≤ (8 * M * σ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1.le 2
        rw [mul_pow, Real.sq_sqrt hn_pos.le] at h2
        nlinarith [mul_pos (sq_pos_of_pos hM_pos) hs]
      have he_quarter : (4⁻¹ : ℝ) ≤ Real.exp (-1) := by
        have hhalf : (2⁻¹ : ℝ) ≤ Real.exp (-2⁻¹) := by linarith [Real.add_one_le_exp (-2⁻¹ : ℝ)]
        have heq : Real.exp (-1) = Real.exp (-2⁻¹) * Real.exp (-2⁻¹) := by
          rw [← Real.exp_add]; norm_num
        rw [heq]
        nlinarith
      have h1_le : (1 : ℝ) ≤ 32 * (min n d : ℝ) *
          Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) := by
        have hexp_q : (4⁻¹ : ℝ) ≤ Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) :=
          he_quarter.trans (Real.exp_le_exp.mpr hexp_ge)
        nlinarith
      exact measureReal_le_one.trans h1_le
    · push Not at hcheb
      by_cases hquarter :
          (4⁻¹ : ℝ) < 8 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s)))
      · have h1_le : (1 : ℝ) ≤ 32 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) := by linarith
        exact measureReal_le_one.trans h1_le
      · push Not at hquarter
        have hb38 : 8 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * s ^ 2) / (38 * M ^ 2 * (σ ^ 2 + s))) ≤ (4⁻¹ : ℝ) := by
          refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hquarter
          have hd38 : 0 < 38 * M ^ 2 * (σ ^ 2 + s) := by positivity
          have hd64 : 0 < 64 * M ^ 2 * (σ ^ 2 + s) := by positivity
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity) hd38 (by linarith)
        have hquot_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ ≤ u₂ →
            u₁ ^ 2 / (σ ^ 2 + u₁) ≤ u₂ ^ 2 / (σ ^ 2 + u₂) := fun {u₁ u₂} hu₁ hle ↦ by
          have hu₂ : 0 < u₂ := hu₁.trans_le hle
          rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg σ) hu₁)
            (add_pos_of_nonneg_of_pos (sq_nonneg σ) hu₂)]
          have hd : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hle
          have h1 : 0 ≤ u₂ * (u₁ * (u₂ - u₁)) := mul_nonneg hu₂.le (mul_nonneg hu₁.le hd)
          nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) hd]
        have hb_k : ∀ k : ℕ, 8 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * ((2 : ℝ) ^ k * s) ^ 2) /
              (38 * M ^ 2 * (σ ^ 2 + (2 : ℝ) ^ k * s))) ≤ (4⁻¹ : ℝ) := fun k ↦ by
          refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hb38
          have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hs_le : s ≤ (2 : ℝ) ^ k * s := by nlinarith
          have hq := hquot_mono hs hs_le
          have hc_pos : 0 < (n : ℝ) / (38 * M ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hq hc_pos.le
          have heq1 : ((n : ℝ) / (38 * M ^ 2)) * (s ^ 2 / (σ ^ 2 + s)) =
              ((n : ℝ) * s ^ 2) / (38 * M ^ 2 * (σ ^ 2 + s)) := by
            field_simp [hM_pos.ne']
          have heq2 : ((n : ℝ) / (38 * M ^ 2)) *
              (((2 : ℝ) ^ k * s) ^ 2 / (σ ^ 2 + (2 : ℝ) ^ k * s)) =
              ((n : ℝ) * ((2 : ℝ) ^ k * s) ^ 2) /
                (38 * M ^ 2 * (σ ^ 2 + (2 : ℝ) ^ k * s)) := by
            field_simp [hM_pos.ne']
          rw [neg_div, neg_div, neg_le_neg_iff]
          linarith
        obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * M ^ 2 ≤ (2 : ℝ) ^ K * s := by
          obtain ⟨K, hK⟩ := exists_nat_gt (2 * M ^ 2 / s)
          refine ⟨K, ?_⟩
          have h1 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
            have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) K
            norm_num at hb
            linarith
          have h2 : 2 * M ^ 2 < (K : ℝ) * s := (div_lt_iff₀ hs).mp hK
          nlinarith
        have hae_cap : ∀ᵐ w ∂Pn, ‖rankOneOuterMean w - popMat‖ ≤ 2 * M ^ 2 := by
          have hall_bdd : ∀ᵐ w ∂Pn, ∀ i : Fin n, ‖w i‖ ≤ M :=
            eventually_all.mpr fun i ↦
              (measurePreserving_eval P_i i).quasiMeasurePreserving.ae (hsupp i)
          have hPop_le : ‖popMat‖ ≤ M ^ 2 := by
            dsimp only [popMat]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i‖
                ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖∫ x, rankOneOuterMatrix x ∂P_i i‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
              _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, M ^ 2 := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                    (inv_nonneg.mpr hn_pos.le)
                  refine (norm_integral_le_integral_norm _).trans ?_
                  refine (integral_mono_ae (houter_int i).norm
                    (integrable_const (M ^ 2)) ?_).trans_eq (by simp)
                  filter_upwards [hsupp i] with x hx
                  exact (norm_rankOneOuterMatrix_le x).trans (pow_le_pow_left₀ (norm_nonneg x) hx 2)
              _ = M ^ 2 := by simp [hn_pos.ne']
          filter_upwards [hall_bdd] with w hw
          have hemp_le : ‖rankOneOuterMean w‖ ≤ M ^ 2 :=
            norm_rankOneOuterMean_le hn hM_pos.le hw
          exact (norm_sub_le _ _).trans (by linarith)
        have hdown : ∀ m : ℕ, m ≤ K →
            Pn.real {w | (2 : ℝ) ^ (K - m) * s < ‖rankOneOuterMean w - popMat‖} ≤
              8 * (min n d : ℝ) *
                Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (K - m) * s) ^ 2) /
                  (38 * M ^ 2 * (σ ^ 2 + (2 : ℝ) ^ (K - m) * s))) := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero]
            have h0 : Pn.real {w | (2 : ℝ) ^ K * s < ‖rankOneOuterMean w - popMat‖} = 0 := by
              rw [Measure.real_def, measure_mono_null
                (s := {w | (2 : ℝ) ^ K * s < ‖rankOneOuterMean w - popMat‖})
                (t := {w | ¬ ‖rankOneOuterMean w - popMat‖ ≤ 2 * M ^ 2})
                (fun w (hw : (2 : ℝ) ^ K * s < _) hle ↦ by linarith)
                (ae_iff.mp hae_cap), ENNReal.toReal_zero]
            rw [h0]; positivity
          | succ m ih =>
            have hm_le : m ≤ K := Nat.le_of_succ_le hm
            let k : ℕ := K - (m + 1)
            have hk_succ : K - m = k + 1 := by omega
            have hprev := (ih hm_le).trans (hb_k (K - m))
            rw [hk_succ, pow_succ', mul_assoc] at hprev
            have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have hu_pos : 0 < (2 : ℝ) ^ k * s := by positivity
            have hu_cheb : 8 * M * σ / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ k * s :=
              hcheb.trans (by nlinarith)
            exact rankOne_step_downward hn hd hM_pos hσ hsupp hpop hu_pos hu_cheb hprev
        have h0 := hdown K le_rfl
        simp only [Nat.sub_self, pow_zero, one_mul] at h0
        refine h0.trans ?_
        have hexp_le : Real.exp (-((n : ℝ) * s ^ 2) / (38 * M ^ 2 * (σ ^ 2 + s))) ≤
            Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) := by
          apply Real.exp_le_exp.mpr
          have hd38 : 0 < 38 * M ^ 2 * (σ ^ 2 + s) := by positivity
          have hd64 : 0 < 64 * M ^ 2 * (σ ^ 2 + s) := by positivity
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity) hd38 (by linarith)
        calc 8 * (min n d : ℝ) * Real.exp (-((n : ℝ) * s ^ 2) / (38 * M ^ 2 * (σ ^ 2 + s)))
            ≤ 8 * (min n d : ℝ) * Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ ≤ 32 * (min n d : ℝ) * Real.exp (-((n : ℝ) * s ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s))) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma truncate_indep_vectors {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ}
    {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i : Fin n, AEMeasurable (W i) μ)
    {M : ℝ} (hM : 0 ≤ M) (hW_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M) :
    ∃ W_tr : Fin n → Ω → EuclideanSpace ℝ (Fin d),
      (∀ i, Measurable (W_tr i)) ∧
      (∀ i, W i =ᵐ[μ] W_tr i) ∧
      (∀ i ω, ‖W_tr i ω‖ ≤ M) ∧
      let P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ μ.map (W_tr i)
      (∀ i, IsProbabilityMeasure (P_i i)) ∧
      HasLaw (fun ω i ↦ W_tr i ω) (Measure.pi P_i) μ ∧
      (∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M) ∧
      (∀ i (v : EuclideanSpace ℝ (Fin d)),
        ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i = ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ) := by
  let W_mk : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ↦ (hW_meas i).mk (W i)
  have hmk_meas : ∀ i, Measurable (W_mk i) := fun i ↦ (hW_meas i).measurable_mk
  have hmk_ae : ∀ i, W i =ᵐ[μ] W_mk i := fun i ↦ (hW_meas i).ae_eq_mk
  let W_tr : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    if ‖W_mk i ω‖ ≤ M then W_mk i ω else 0
  have htr_meas : ∀ i, Measurable (W_tr i) := fun i ↦
    Measurable.ite
      (measurableSet_le (continuous_norm.measurable.comp (hmk_meas i)) measurable_const)
      (hmk_meas i) measurable_const
  have htr_ae : ∀ i, W i =ᵐ[μ] W_tr i := fun i ↦ by
    filter_upwards [hmk_ae i, hW_bdd i] with ω hmk hbdd
    dsimp only [W_tr]
    rw [← hmk, ite_eq_left_iff.mpr fun h ↦ absurd hbdd h]
  have htr_bdd : ∀ i ω, ‖W_tr i ω‖ ≤ M := fun i ω ↦ by
    dsimp only [W_tr]; split_ifs with h
    · exact h
    · rw [norm_zero]; exact hM
  let P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ μ.map (W_tr i)
  have hprob : ∀ i, IsProbabilityMeasure (P_i i) := fun i ↦
    ⟨by rw [Measure.map_apply (htr_meas i) MeasurableSet.univ]; simp⟩
  have hpi_law : HasLaw (fun ω i ↦ W_tr i ω) (Measure.pi P_i) μ :=
    (hW_ind.congr htr_ae).hasLaw_pi fun i ↦ ⟨(htr_meas i).aemeasurable, rfl⟩
  have hP_supp : ∀ i, ∀ᵐ x ∂P_i i, ‖x‖ ≤ M := fun i ↦ by
    rw [ae_iff]
    have hset : {x : EuclideanSpace ℝ (Fin d) | ¬ ‖x‖ ≤ M} = {x | ‖x‖ ≤ M}ᶜ := rfl
    rw [hset]
    dsimp only [P_i]
    rw [Measure.map_apply (htr_meas i)
      (measurableSet_le continuous_norm.measurable measurable_const).compl]
    have hempty : W_tr i ⁻¹' {x | ‖x‖ ≤ M}ᶜ = ∅ := by ext ω; simp [htr_bdd i ω]
    simp [hempty]
  have hpop_eq : ∀ i (v : EuclideanSpace ℝ (Fin d)),
      ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i = ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ := fun i v ↦ by
    rw [integral_map (htr_meas i).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae ?_
    filter_upwards [htr_ae i] with ω hω using by rw [hω]
  exact ⟨W_tr, htr_meas, htr_ae, htr_bdd, hprob, hpi_law, hP_supp, hpop_eq⟩

/-- **Oliveira's rank-aware (`min n d`) quadratic-form tail inequality**: for mutually independent
random vectors `W : Fin n → Ω → EuclideanSpace ℝ (Fin d)` (`0 < n`, `0 < d`) satisfying
`‖W i ω‖ ≤ M` `μ`-a.e. (`0 ≤ M`) and `(n : ℝ)⁻¹ * ∑ i, ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖v‖ ^ 2`
(`0 ≤ σ`), for every `t ≥ 0`,
`μ.real {ω | t ≤ empiricalQuadDiscrepancy W μ ω} ≤`
`32 * min n d * exp (-n * t ^ 2 / (64 * M ^ 2 * (σ ^ 2 + t)))`.
In the degenerate cases `M = 0` or `σ = t = 0`, Lean's division-by-zero convention evaluates
the exponent to `0` and the bound trivially to `32 * min n d ≥ 1`. -/
theorem oliveira_rankOne_quadratic_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i : Fin n, AEMeasurable (W i) μ)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hW_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M)
    (hW_cov : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖v‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ empiricalQuadDiscrepancy W μ ω} ≤
      32 * (min n d : ℝ) * Real.exp (-((n : ℝ) * t ^ 2) / (64 * M ^ 2 * (σ ^ 2 + t))) := by
  have hmin_ge1 : (1 : ℝ) ≤ (min n d : ℝ) := by
    have hm1 : 1 ≤ min n d := le_min hn hd
    exact_mod_cast hm1
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by linarith)
  · obtain ⟨W_tr, htr_meas, htr_ae, _, hprob, hpi_law, hP_supp, hpop_eq⟩ :=
      truncate_indep_vectors hW_ind hW_meas hM hW_bdd
    let P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ μ.map (W_tr i)
    have _ : ∀ i, IsProbabilityMeasure (P_i i) := hprob
    have hP_pop : ∀ v : EuclideanSpace ℝ (Fin d),
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i ≤ σ ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
      dsimp only [P_i]; simp_rw [hpop_eq]; exact hW_cov v
    obtain ⟨hPop_symm, hPop_quad, hdisc_pi_eq⟩ := empiricalQuadDiscrepancy_pi_eq_norm P_i hP_supp
    have hdisc_pull : ∀ ω, (∀ i, W i ω = W_tr i ω) →
        empiricalQuadDiscrepancy W μ ω =
          empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) (fun i ↦ W_tr i ω) :=
      fun ω hω ↦ by
        rw [hdisc_pi_eq, empiricalQuadDiscrepancy_def,
          ← sSup_abs_inner_closedBall_eq_norm ((isSymm_rankOneOuterMean _).sub hPop_symm)]
        congr 1; refine congrArg (· '' Metric.closedBall 0 1) (funext fun v ↦ ?_)
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, inner_rankOneOuterMean, hPop_quad]
        dsimp only [P_i]; simp_rw [hω, hpop_eq]
    have hmeas_disc_pi : Measurable
        (empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i)) := by
      have heq : empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) =
          fun w ↦ ‖rankOneOuterMean w -
            ((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i)‖ := by
        ext w; exact hdisc_pi_eq w
      rw [heq]
      exact (continuous_norm.comp (continuous_rankOneOuterMean.sub continuous_const)).measurable
    let T_tr : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun ω i ↦ W_tr i ω
    have hT_meas : Measurable T_tr := Measurable.of_eval htr_meas
    have hpull_eq : μ.real {ω | t ≤ empiricalQuadDiscrepancy W μ ω} =
        (Measure.pi P_i).real
          {w | t ≤ empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w} := by
      have hae_set : ({ω | t ≤ empiricalQuadDiscrepancy W μ ω} : Set Ω) =ᵐ[μ]
          T_tr ⁻¹' {w | t ≤ empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w} := by
        filter_upwards [eventually_all.mpr htr_ae] with ω hω
        simp [T_tr, hdisc_pull ω hω]
      rw [measureReal_congr hae_set, Measure.real_def, Measure.real_def,
        ← Measure.map_apply hT_meas (measurableSet_le measurable_const hmeas_disc_pi),
        hpi_law.map_eq]
    rw [hpull_eq]
    let s_seq : ℕ → ℝ := fun j ↦ (1 - ((j : ℝ) + 2)⁻¹) * t
    have hs_pos : ∀ j : ℕ, 0 < s_seq j := fun j ↦ by
      dsimp only [s_seq]
      have hlt : ((j : ℝ) + 2)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact mul_pos (sub_pos.mpr hlt) ht_pos
    have hs_lt : ∀ j : ℕ, s_seq j < t := fun j ↦ by
      dsimp only [s_seq]
      have hpos : 0 < ((j : ℝ) + 2)⁻¹ * t := by positivity
      linarith
    have hs_tendsto : Tendsto s_seq atTop (𝓝 t) := by
      have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).mul
        (tendsto_const_nhds (x := t))
      simpa [s_seq] using hmul
    have hbound_j : ∀ j : ℕ,
        (Measure.pi P_i).real
          {w | t ≤ empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w} ≤
          32 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * (s_seq j) ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s_seq j))) := fun j ↦ by
      have hsub : {w | t ≤ empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w} ⊆
          {w | s_seq j < empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w} :=
        fun w (hw : t ≤ _) ↦ lt_of_lt_of_le (hs_lt j) hw
      exact (measureReal_mono hsub).trans
        (oliveira_rankOne_strict_tail_pi_bdd hn hd hM hσ hP_supp hP_pop (hs_pos j))
    rcases hM.eq_or_lt with rfl | hM_pos
    · have hb0 := hbound_j 0
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, div_zero,
        Real.exp_zero, mul_one] at hb0 ⊢
      exact hb0
    · have hrhs_tendsto : Tendsto (fun j : ℕ ↦
          32 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * (s_seq j) ^ 2) / (64 * M ^ 2 * (σ ^ 2 + s_seq j)))) atTop
          (𝓝 (32 * (min n d : ℝ) *
            Real.exp (-((n : ℝ) * t ^ 2) / (64 * M ^ 2 * (σ ^ 2 + t))))) := by
        refine Tendsto.const_mul _ (Real.continuous_exp.continuousAt.tendsto.comp ?_)
        refine Tendsto.div (Tendsto.neg (hs_tendsto.pow 2 |>.const_mul _)) ?_ (by positivity)
        exact (tendsto_const_nhds.add hs_tendsto).const_mul _
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tendsto hbound_j

/-- Product-measure (`Measure.pi`) specialization of `oliveira_rankOne_quadratic_tail`. -/
theorem oliveira_rankOne_quadratic_tail_pi {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (h_bdd : ∀ᵐ x ∂P_X, ‖x‖ ≤ M)
    (h_cov : ∀ v : EuclideanSpace ℝ (Fin d), ∫ x, ⟪x, v⟫ ^ 2 ∂P_X ≤ σ ^ 2 * ‖v‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P_X).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        t ≤ empiricalQuadDiscrepancy (fun i x ↦ x i) (Measure.pi fun _ : Fin n ↦ P_X) x} ≤
      32 * (min n d : ℝ) * Real.exp (-((n : ℝ) * t ^ 2) / (64 * M ^ 2 * (σ ^ 2 + t))) := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ P_X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine oliveira_rankOne_quadratic_tail hn hd
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P_X) (fun _ ↦ aemeasurable_id))
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hM hσ
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P_X) i).quasiMeasurePreserving.ae h_bdd)
    (fun v ↦ ?_) ht
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫ ^ 2) P_X :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (M ^ 2 * ‖v‖ ^ 2) (by
      filter_upwards [h_bdd] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
      calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = M ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2)
  have heq : ∀ i : Fin n, ∫ x, ⟪x i, v⟫ ^ 2 ∂Pn = ∫ z, ⟪z, v⟫ ^ 2 ∂P_X := fun i ↦ by
    have hlaw := (measurePreserving_eval (fun _ : Fin n ↦ P_X) i).hasLaw
    change ∫ x, ((fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, v⟫ ^ 2) ∘ fun x ↦ x i) x ∂Pn = _
    exact hlaw.integral_comp hint.1
  dsimp only [Pn] at heq; simp_rw [id_eq, heq]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  exact h_cov v

private lemma exists_good_event_of_strict_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i : Fin n, AEMeasurable (W i) μ)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hW_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M)
    (hW_cov : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖v‖ ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := Real.log (32 * (min n d : ℝ) / δ)
    let t := 12 * M * σ * Real.sqrt (L / (n : ℝ)) + 128 * M ^ 2 * L / (n : ℝ)
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, empiricalQuadDiscrepancy W μ ω ≤ t := by
  intro L t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin_ge1 : (1 : ℝ) ≤ (min n d : ℝ) := by
    have hm1 : 1 ≤ min n d := le_min hn hd
    exact_mod_cast hm1
  have h32_ge1 : 1 < 32 * (min n d : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL_pos : 0 < L := Real.log_pos h32_ge1
  have ht_nn : 0 ≤ t := by positivity
  obtain ⟨W_tr, htr_meas, htr_ae, _, hprob, hpi_law, hP_supp, hpop_eq⟩ :=
    truncate_indep_vectors hW_ind hW_meas hM hW_bdd
  let P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ μ.map (W_tr i)
  have _ : ∀ i, IsProbabilityMeasure (P_i i) := hprob
  have hP_pop : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ⟪x, v⟫ ^ 2 ∂P_i i ≤ σ ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
    dsimp only [P_i]; simp_rw [hpop_eq]; exact hW_cov v
  obtain ⟨hPop_symm, hPop_quad, hdisc_pi_eq⟩ := empiricalQuadDiscrepancy_pi_eq_norm P_i hP_supp
  let popMat : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i
  let E_pi : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {w | ‖rankOneOuterMean w - popMat‖ ≤ t}
  have hE_pi_meas : MeasurableSet E_pi :=
    measurableSet_le
      (continuous_norm.comp (continuous_rankOneOuterMean.sub continuous_const)).measurable
      measurable_const
  have hE_pi_compl : (Measure.pi P_i).real E_piᶜ ≤ δ := by
    rcases ht_nn.eq_or_lt with ht0 | ht_pos
    · have hM0 : M = 0 := by
        by_contra hM_ne
        have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM_ne)
        have ht_gt : 0 < t := by dsimp [t]; positivity
        linarith
      subst hM0
      have hPop0 : popMat = 0 := by
        dsimp only [popMat]
        have hs0 : ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (by
            filter_upwards [hP_supp i] with x hx
            rw [norm_le_zero_iff.mp hx, rankOneOuterMatrix_zero, Pi.zero_apply])
        rw [hs0, smul_zero]
      have hae0 : ∀ᵐ w ∂Measure.pi P_i, ‖rankOneOuterMean w - popMat‖ ≤ t := by
        rw [← ht0, hPop0]
        simp only [sub_zero]
        have hall0 : ∀ᵐ w ∂Measure.pi P_i, ∀ i : Fin n, w i = 0 :=
          eventually_all.mpr fun i ↦ by
            filter_upwards [(measurePreserving_eval P_i i).quasiMeasurePreserving.ae (hP_supp i)]
              with w hw using norm_le_zero_iff.mp hw
        filter_upwards [hall0] with w hw
        have hemp0 : rankOneOuterMean w = 0 := by
          rw [show w = fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d)) from funext hw,
            rankOneOuterMean_zero]
        simp [hemp0]
      have h0 : (Measure.pi P_i).real E_piᶜ = 0 := by
        have hEq : E_piᶜ = {w | ¬ ‖rankOneOuterMean w - popMat‖ ≤ t} := rfl
        rw [Measure.real_def, hEq, ae_iff.mp hae0, ENNReal.toReal_zero]
      rw [h0]; exact hδ0.le
    · have hM_pos : 0 < M := by
        by_contra hM_np; push Not at hM_np
        have hM0 : M = 0 := le_antisymm hM_np hM
        have ht0 : t = 0 := by dsimp [t]; simp [hM0]
        linarith
      have hceq : E_piᶜ =
          {w | t < empiricalQuadDiscrepancy (fun i w ↦ w i) (Measure.pi P_i) w} := by
        ext w; dsimp only [E_pi, popMat]
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hdisc_pi_eq w]
      rw [hceq]
      refine (oliveira_rankOne_strict_tail_pi_bdd hn hd hM hσ hP_supp hP_pop ht_pos).trans ?_
      have halg : 64 * M ^ 2 * (σ ^ 2 + t) * L ≤ (n : ℝ) * t ^ 2 := by
        let a : ℝ := 12 * M * σ * Real.sqrt (L / (n : ℝ))
        let b : ℝ := 128 * M ^ 2 * L / (n : ℝ)
        have ha_nn : 0 ≤ a := by positivity
        have hb_nn : 0 ≤ b := by positivity
        have ha2 : (n : ℝ) * a ^ 2 = 144 * M ^ 2 * σ ^ 2 * L := by
          dsimp only [a]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hn_pos.ne']; ring
        have hb2 : (n : ℝ) * b ^ 2 = 128 * M ^ 2 * b * L := by
          dsimp only [b]; field_simp [hn_pos.ne']
        have hab : 64 * M ^ 2 * a * L ≤ (n : ℝ) * (2 * a * b) := by
          have h1 : 64 * M ^ 2 * L = (n : ℝ) * (b / 2) := by
            dsimp only [b]; field_simp [hn_pos.ne']; ring
          have h2 : 64 * M ^ 2 * L ≤ (n : ℝ) * (2 * b) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
          have h3 := mul_le_mul_of_nonneg_left h2 ha_nn
          linarith
        have hsum : t = a + b := rfl
        rw [hsum]; nlinarith
      have hexp_le : Real.exp (-((n : ℝ) * t ^ 2) / (64 * M ^ 2 * (σ ^ 2 + t))) ≤
          δ / (32 * (min n d : ℝ)) := by
        have hlog_eq : Real.exp (-L) = δ / (32 * (min n d : ℝ)) := by
          dsimp only [L]
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        rw [← hlog_eq]
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        linarith
      calc 32 * (min n d : ℝ) * Real.exp (-((n : ℝ) * t ^ 2) / (64 * M ^ 2 * (σ ^ 2 + t)))
          ≤ 32 * (min n d : ℝ) * (δ / (32 * (min n d : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = δ := by field_simp [(by positivity : (0 : ℝ) < 32 * (min n d : ℝ)).ne']
  obtain ⟨S_ae, hS_sub, hS_meas, hS_compl0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (eventually_all.mpr htr_ae))
  let T_tr : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun ω i ↦ W_tr i ω
  have hT_meas : Measurable T_tr := Measurable.of_eval htr_meas
  let E : Set Ω := (T_tr ⁻¹' E_pi) \ S_ae
  refine ⟨E, (hE_pi_meas.preimage hT_meas).diff hS_meas, ?_, ?_⟩
  · have hE_pi_prob : 1 - δ ≤ (Measure.pi P_i).real E_pi := by
      rw [measureReal_compl hE_pi_meas, probReal_univ] at hE_pi_compl; linarith
    have hpre : μ.real (T_tr ⁻¹' E_pi) = (Measure.pi P_i).real E_pi := by
      rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hT_meas hE_pi_meas,
        hpi_law.map_eq]
    have hdiff : μ.real E = μ.real (T_tr ⁻¹' E_pi) := by
      refine measureReal_congr ?_
      filter_upwards [compl_mem_ae_iff.mpr hS_compl0] with ω hω using and_iff_left hω
    rw [hdiff, hpre]; exact hE_pi_prob
  · rintro ω ⟨hω_pi, hω_notS⟩
    have hω_eq : ∀ i : Fin n, W i ω = W_tr i ω := by
      by_contra hnot; exact hω_notS (hS_sub hnot)
    have hdisc_pull : empiricalQuadDiscrepancy W μ ω = ‖rankOneOuterMean (T_tr ω) - popMat‖ := by
      rw [empiricalQuadDiscrepancy_def,
        ← sSup_abs_inner_closedBall_eq_norm ((isSymm_rankOneOuterMean _).sub hPop_symm)]
      congr 1; refine congrArg (· '' Metric.closedBall 0 1) (funext fun v ↦ ?_)
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, inner_rankOneOuterMean, hPop_quad]
      dsimp only [P_i, T_tr]; simp_rw [hω_eq, hpop_eq]
    rw [hdisc_pull]; exact hω_pi

/-- **Oliveira's rank-aware (`min n d`) high-probability uniform quadratic-form bound**: under the
hypotheses of `oliveira_rankOne_quadratic_tail`, for every `δ ∈ (0, 1]`, with probability at least
`1 - δ`, simultaneously for all `v : EuclideanSpace ℝ (Fin d)`, the empirical quadratic deviation is
at most `(12 * M * σ * √(L / n) + 128 * M ^ 2 * L / n) * ‖v‖ ^ 2` where
`L = log (32 * min n d / δ)`. -/
theorem oliveira_rankOne_quadratic_highProb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i : Fin n, AEMeasurable (W i) μ)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hW_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M)
    (hW_cov : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖v‖ ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ v : EuclideanSpace ℝ (Fin d),
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ| ≤
          (12 * M * σ * Real.sqrt (Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) +
            128 * M ^ 2 * Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) * ‖v‖ ^ 2 := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    exists_good_event_of_strict_tail hn hd hW_ind hW_meas hM hσ hW_bdd hW_cov hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun ω hω v ↦ ?_⟩
  exact (abs_empirical_quadForm_sub_le_empiricalQuadDiscrepancy W μ (sq_nonneg σ) hW_cov ω v).trans
    (mul_le_mul_of_nonneg_right (hE_bd ω hω) (sq_nonneg ‖v‖))

/-- Moderate-deviation (`M * √(log (32 * min n d / δ) / n) ≤ σ`) single-square-root specialization
of `oliveira_rankOne_quadratic_highProb` with constant `140`. -/
theorem oliveira_rankOne_quadratic_highProb_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i : Fin n, AEMeasurable (W i) μ)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hW_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M)
    (hW_cov : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖v‖ ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hmod : M * Real.sqrt (Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) ≤ σ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ v : EuclideanSpace ℝ (Fin d),
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i ω, v⟫ ^ 2 -
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', ⟪W i ω', v⟫ ^ 2 ∂μ| ≤
          140 * M * σ * Real.sqrt (Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) * ‖v‖ ^ 2 := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    oliveira_rankOne_quadratic_highProb hn hd hW_ind hW_meas hM hσ hW_bdd hW_cov hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun ω hω v ↦ (hE_bd ω hω v).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖v‖)
  let L := Real.log (32 * (min n d : ℝ) / δ)
  have hmin_ge1 : (1 : ℝ) ≤ (min n d : ℝ) := by
    have hm1 : 1 ≤ min n d := le_min hn hd
    exact_mod_cast hm1
  have hL_nn : 0 ≤ L / (n : ℝ) := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg n)
    rw [one_le_div hδ0]; linarith
  have hsq : M ^ 2 * (L / (n : ℝ)) ≤ M * σ * Real.sqrt (L / (n : ℝ)) := by
    have h1 : (M * Real.sqrt (L / (n : ℝ))) * (M * Real.sqrt (L / (n : ℝ))) ≤
        (M * Real.sqrt (L / (n : ℝ))) * σ :=
      mul_le_mul_of_nonneg_left hmod (by positivity)
    have h2 : (M * Real.sqrt (L / (n : ℝ))) * (M * Real.sqrt (L / (n : ℝ))) =
        M ^ 2 * (L / (n : ℝ)) := by
      rw [mul_mul_mul_comm, ← sq, Real.mul_self_sqrt hL_nn]
    linarith
  have hrew : 128 * M ^ 2 * L / (n : ℝ) = 128 * (M ^ 2 * (L / (n : ℝ))) := by ring
  change 12 * M * σ * Real.sqrt (L / (n : ℝ)) + 128 * M ^ 2 * L / (n : ℝ) ≤
    140 * M * σ * Real.sqrt (L / (n : ℝ))
  linarith

/-- Product-measure (`Measure.pi`) specialization of `oliveira_rankOne_quadratic_highProb`. -/
theorem oliveira_rankOne_quadratic_highProb_pi {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (h_bdd : ∀ᵐ x ∂P_X, ‖x‖ ≤ M)
    (h_cov : ∀ v : EuclideanSpace ℝ (Fin d), ∫ x, ⟪x, v⟫ ^ 2 ∂P_X ≤ σ ^ 2 * ‖v‖ ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d)), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ v : EuclideanSpace ℝ (Fin d),
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, v⟫ ^ 2 - ∫ y, ⟪y, v⟫ ^ 2 ∂P_X| ≤
          (12 * M * σ * Real.sqrt (Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) +
            128 * M ^ 2 * Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) * ‖v‖ ^ 2 := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ P_X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_v : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, v⟫ ^ 2) P_X := fun v ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (M ^ 2 * ‖v‖ ^ 2) (by
      filter_upwards [h_bdd] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := (abs_real_inner_le_norm z v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg v))
      calc ⟪z, v⟫ ^ 2 = |⟪z, v⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = M ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2)
  have hmean_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ x, ⟪x i, v⟫ ^ 2 ∂Pn) = ∫ y, ⟪y, v⟫ ^ 2 ∂P_X := fun v ↦ by
    have hi : ∀ i : Fin n, ∫ x, ⟪x i, v⟫ ^ 2 ∂Pn = ∫ y, ⟪y, v⟫ ^ 2 ∂P_X := fun i ↦ by
      have hlaw := (measurePreserving_eval (fun _ : Fin n ↦ P_X) i).hasLaw
      change ∫ x, ((fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, v⟫ ^ 2) ∘ fun x ↦ x i) x ∂Pn = _
      exact hlaw.integral_comp (hint_v v).1
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    oliveira_rankOne_quadratic_highProb hn hd
      (iIndepFun_pi (μ := fun _ : Fin n ↦ P_X) (fun _ ↦ aemeasurable_id))
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hM hσ
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P_X) i).quasiMeasurePreserving.ae h_bdd)
      (fun v ↦ (hmean_eq v).le.trans (h_cov v)) hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun x hx v ↦ ?_⟩
  dsimp only [Pn] at hmean_eq
  simpa only [id_eq, hmean_eq v] using hE_bd x hx v

/-- **Expected rank-one quadratic discrepancy bound**: integrating the sub-exponential tail of
`oliveira_rankOne_quadratic_highProb` yields
`∫ ω, empiricalQuadDiscrepancy W μ ω ∂μ ≤`
`24 * M * σ * √(log (32 * min n d) / n) + 256 * M ^ 2 * log (32 * min n d) / n`. -/
theorem integral_empiricalQuadDiscrepancy_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i : Fin n, AEMeasurable (W i) μ)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hW_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M)
    (hW_cov : ∀ v : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ⟪W i ω, v⟫ ^ 2 ∂μ ≤ σ ^ 2 * ‖v‖ ^ 2) :
    ∫ ω, empiricalQuadDiscrepancy W μ ω ∂μ ≤
      24 * M * σ * Real.sqrt (Real.log (32 * (min n d : ℝ)) / (n : ℝ)) +
        256 * M ^ 2 * Real.log (32 * (min n d : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin_ge1 : (1 : ℝ) ≤ (min n d : ℝ) := by
    have hm1 : 1 ≤ min n d := le_min hn hd
    exact_mod_cast hm1
  let L₀ : ℝ := Real.log (32 * (min n d : ℝ))
  have hL₀_gt1 : 1 ≤ L₀ := by
    have hexp1 : Real.exp 1 ≤ 32 * (min n d : ℝ) := by
      have hhalf : (2⁻¹ : ℝ) ≤ Real.exp (-2⁻¹) := by linarith [Real.add_one_le_exp (-2⁻¹ : ℝ)]
      have he_m1 : (4⁻¹ : ℝ) ≤ Real.exp (-1) := by
        have heq : Real.exp (-1) = Real.exp (-2⁻¹) * Real.exp (-2⁻¹) := by
          rw [← Real.exp_add]; norm_num
        rw [heq]; nlinarith
      have he1_le4 : Real.exp 1 ≤ 4 := by
        rw [Real.exp_neg] at he_m1
        have h := inv_anti₀ (by positivity) he_m1
        norm_num at h; exact h
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1
  have hZ_int : Integrable (empiricalQuadDiscrepancy W μ) μ := by
    obtain ⟨W_tr, htr_meas, htr_ae, htr_bdd, hprob, _, hP_supp, hpop_eq⟩ :=
      truncate_indep_vectors hW_ind hW_meas hM hW_bdd
    let P_i : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ μ.map (W_tr i)
    have _ : ∀ i, IsProbabilityMeasure (P_i i) := hprob
    obtain ⟨hPop_symm, hPop_quad, _⟩ := empiricalQuadDiscrepancy_pi_eq_norm P_i hP_supp
    let popMat : Matrix (Fin d) (Fin d) ℝ :=
      (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ x, rankOneOuterMatrix x ∂P_i i
    let g_tr : Ω → ℝ := fun ω ↦ ‖rankOneOuterMean (fun i ↦ W_tr i ω) - popMat‖
    have hg_meas : Measurable g_tr :=
      (continuous_norm.comp
        (continuous_rankOneOuterMean.sub continuous_const)).measurable.comp
        (Measurable.of_eval htr_meas)
    have hg_int : Integrable g_tr μ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (M ^ 2 + ‖popMat‖)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_rankOneOuterMean_le hn hM (fun i ↦ htr_bdd i ω)
    refine hg_int.congr ?_
    filter_upwards [eventually_all.mpr htr_ae] with ω hω
    dsimp only [g_tr]
    rw [empiricalQuadDiscrepancy_def, ← sSup_abs_inner_closedBall_eq_norm
      ((isSymm_rankOneOuterMean _).sub hPop_symm)]
    congr 1; refine congrArg (· '' Metric.closedBall 0 1) (funext fun v ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, inner_rankOneOuterMean, hPop_quad]
    dsimp only [P_i]; simp_rw [hω, hpop_eq]
  let A : ℝ := 12 * M * σ / Real.sqrt (n : ℝ) + 128 * M ^ 2 / (n : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hM2 : M ^ 2 = 0 := by
      have h1 : 0 ≤ 12 * M * σ / Real.sqrt (n : ℝ) := by positivity
      have h2 : 0 ≤ 128 * M ^ 2 / (n : ℝ) := by positivity
      have h2_0 : 128 * M ^ 2 / (n : ℝ) = 0 := by dsimp [A] at hA0; linarith
      linarith [(div_eq_zero_iff.mp h2_0).resolve_right hn_pos.ne']
    have hM0 : M = 0 := sq_eq_zero_iff.mp hM2
    have htail0 : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        μ.real {ω | 0 * (0 + Real.log (1 / δ)) < empiricalQuadDiscrepancy W μ ω} ≤ δ := by
      rintro δ ⟨hδ0, hδ1⟩
      obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
        exists_good_event_of_strict_tail hn hd hW_ind hW_meas hM hσ hW_bdd hW_cov hδ0 hδ1
      have hsub : {ω | 0 * (0 + Real.log (1 / δ)) < empiricalQuadDiscrepancy W μ ω} ⊆ Eᶜ := by
        intro ω hω hmem
        have hle := hE_bd ω hmem
        simp [hM0] at hω hle
        linarith
      have hc : μ.real Eᶜ ≤ δ := by rw [measureReal_compl hE_meas, probReal_univ]; linarith
      exact (measureReal_mono hsub).trans hc
    have hint0 := integral_le_of_measureReal_gt_le_exp hZ_int
      (ae_of_all _ (empiricalQuadDiscrepancy_nonneg W μ)) le_rfl le_rfl htail0
    simp only [hM0, zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      add_zero] at hint0 ⊢
    exact hint0
  · let α₀ : ℝ := 12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) +
        6 * M * σ / Real.sqrt (n : ℝ) + 128 * M ^ 2 * L₀ / (n : ℝ)
    let α₁ : ℝ := 6 * M * σ / Real.sqrt (n : ℝ) + 128 * M ^ 2 / (n : ℝ)
    have hα₁_pos : 0 < α₁ := by
      have hM_pos : 0 < M := by
        by_contra hnp; push Not at hnp
        have hM0 : M = 0 := le_antisymm hnp hM
        dsimp [A] at hA_pos; simp [hM0] at hA_pos
      dsimp only [α₁]; positivity
    have hα₀_nn : 0 ≤ α₀ := by dsimp only [α₀]; positivity
    let B : ℝ := α₀ / α₁
    have hB_nn : 0 ≤ B := div_nonneg hα₀_nn hα₁_pos.le
    have htail : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        μ.real {ω | α₁ * (B + Real.log (1 / δ)) < empiricalQuadDiscrepancy W μ ω} ≤ δ := by
      rintro δ ⟨hδ0, hδ1⟩
      obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
        exists_good_event_of_strict_tail hn hd hW_ind hW_meas hM hσ hW_bdd hW_cov hδ0 hδ1
      have ht_le : 12 * M * σ * Real.sqrt (Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ)) +
          128 * M ^ 2 * Real.log (32 * (min n d : ℝ) / δ) / (n : ℝ) ≤
          α₁ * (B + Real.log (1 / δ)) := by
        have hlog_split : Real.log (32 * (min n d : ℝ) / δ) = L₀ + Real.log (1 / δ) := by
          dsimp only [L₀]
          rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
        have hlog_nn : 0 ≤ Real.log (1 / δ) :=
          Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
        have hsqrt_le : Real.sqrt ((L₀ + Real.log (1 / δ)) / (n : ℝ)) ≤
            Real.sqrt (L₀ / (n : ℝ)) +
              (2⁻¹ : ℝ) * (1 + Real.log (1 / δ)) / Real.sqrt (n : ℝ) := by
          have hsub_add : Real.sqrt ((L₀ + Real.log (1 / δ)) / (n : ℝ)) ≤
              Real.sqrt (L₀ / (n : ℝ)) + Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by
            rw [add_div]
            have h1 : 0 ≤ Real.sqrt (L₀ / (n : ℝ)) := Real.sqrt_nonneg _
            have h2 : 0 ≤ Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := Real.sqrt_nonneg _
            rw [← Real.sqrt_sq (add_nonneg h1 h2)]
            refine Real.sqrt_le_sqrt ?_
            rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            nlinarith [mul_nonneg h1 h2]
          have hamgm : Real.sqrt (Real.log (1 / δ)) ≤ (2⁻¹ : ℝ) * (1 + Real.log (1 / δ)) := by
            nlinarith [sq_nonneg (Real.sqrt (Real.log (1 / δ)) - 1), Real.sq_sqrt hlog_nn]
          rw [Real.sqrt_div hlog_nn] at hsub_add
          have hdiv := div_le_div_of_nonneg_right hamgm (Real.sqrt_nonneg (n : ℝ))
          linarith
        have hmul_B : α₁ * (B + Real.log (1 / δ)) = α₀ + α₁ * Real.log (1 / δ) := by
          dsimp only [B]; field_simp [hα₁_pos.ne']
        rw [hmul_B, hlog_split]
        dsimp only [α₀, α₁]
        have hterm1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 12 * M * σ)
        have hrew1 : 12 * M * σ * (Real.sqrt (L₀ / (n : ℝ)) +
            2⁻¹ * (1 + Real.log (1 / δ)) / Real.sqrt (n : ℝ)) =
            12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) + 6 * M * σ / Real.sqrt (n : ℝ) +
              (6 * M * σ / Real.sqrt (n : ℝ)) * Real.log (1 / δ) := by ring
        have hrew2 : 128 * M ^ 2 * (L₀ + Real.log (1 / δ)) / (n : ℝ) =
            128 * M ^ 2 * L₀ / (n : ℝ) + (128 * M ^ 2 / (n : ℝ)) * Real.log (1 / δ) := by ring
        linarith
      have hsub : {ω | α₁ * (B + Real.log (1 / δ)) < empiricalQuadDiscrepancy W μ ω} ⊆ Eᶜ := by
        intro ω (hω : α₁ * (B + Real.log (1 / δ)) < _) hmem
        linarith [hE_bd ω hmem]
      have hc : μ.real Eᶜ ≤ δ := by rw [measureReal_compl hE_meas, probReal_univ]; linarith
      exact (measureReal_mono hsub).trans hc
    have hint := integral_le_of_measureReal_gt_le_exp hZ_int
      (ae_of_all _ (empiricalQuadDiscrepancy_nonneg W μ)) hα₁_pos.le hB_nn htail
    refine hint.trans ?_
    have hmul_B1 : α₁ * (B + 1) = α₀ + α₁ := by dsimp only [B]; field_simp [hα₁_pos.ne']
    rw [hmul_B1]
    dsimp only [α₀, α₁]
    have h1_le_sqrt : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (L₀ / (n : ℝ)) := by
      rw [Real.sqrt_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.sqrt_one.symm.le).trans (Real.sqrt_le_sqrt hL₀_gt1)) (Real.sqrt_nonneg _)
    have h12 : 12 * M * σ / Real.sqrt (n : ℝ) ≤ 12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) := by
      rw [show 12 * M * σ / Real.sqrt (n : ℝ) = 12 * M * σ * (1 / Real.sqrt (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left h1_le_sqrt (by positivity)
    have h128 : 128 * M ^ 2 / (n : ℝ) ≤ 128 * M ^ 2 * L₀ / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      nlinarith [sq_nonneg M]
    calc 12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) + 6 * M * σ / Real.sqrt (n : ℝ) +
          128 * M ^ 2 * L₀ / (n : ℝ) + (6 * M * σ / Real.sqrt (n : ℝ) + 128 * M ^ 2 / (n : ℝ))
        = 12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) + 12 * M * σ / Real.sqrt (n : ℝ) +
            128 * M ^ 2 * L₀ / (n : ℝ) + 128 * M ^ 2 / (n : ℝ) := by ring
      _ ≤ 12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) + 12 * M * σ * Real.sqrt (L₀ / (n : ℝ)) +
            128 * M ^ 2 * L₀ / (n : ℝ) + 128 * M ^ 2 * L₀ / (n : ℝ) := by gcongr
      _ = 24 * M * σ * Real.sqrt (Real.log (32 * (min n d : ℝ)) / (n : ℝ)) +
            256 * M ^ 2 * Real.log (32 * (min n d : ℝ)) / (n : ℝ) := by
          dsimp only [L₀]; ring

end GhostSymmetrizationAndInduction

/-! ### 4. Joint Planar Rademacher Witness -/

section PlanarRademacherWitness

private def vec2Rad (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma inner_vec2Rad (x y : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪vec2Rad x y, v⟫ = x * v.ofLp 0 + y * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2Rad, mul_comm]

/-- **Joint planar Rademacher witness**: the uniform distribution `P_Rad` on `{±1}²` in
`EuclideanSpace ℝ (Fin 2)` satisfies `‖x‖ ≤ √2` `P_Rad`-a.e., `MemLp id 4 P_Rad`, exact isotropy
`∫ x, ⟪x, v⟫ ^ 2 ∂P_Rad = ‖v‖ ^ 2`, and `L⁴`–`L²` hypercontractivity
`∫ x, ⟪x, v⟫ ^ 4 ∂P_Rad ≤ 3 * (∫ x, ⟪x, v⟫ ^ 2 ∂P_Rad) ^ 2` for all `v : EuclideanSpace ℝ (Fin 2)`,
simultaneously witnessing the hypotheses of `oliveira_rankOne_quadratic_tail_pi` and
`oliveira_sampleCov_lower_tail_pi`. -/
theorem exists_fin_two_rankOne_and_lowerTail_witness :
    ∃ P_Rad : Measure (EuclideanSpace ℝ (Fin 2)), ∃ _ : IsProbabilityMeasure P_Rad,
      (∀ᵐ x ∂P_Rad, ‖x‖ ≤ Real.sqrt 2) ∧
      MemLp id 4 P_Rad ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ∫ x, ⟪x, v⟫ ^ 2 ∂P_Rad = ‖v‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        ∫ x, ⟪x, v⟫ ^ 4 ∂P_Rad ≤ 3 * (∫ x, ⟪x, v⟫ ^ 2 ∂P_Rad) ^ 2) := by
  classical
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![vec2Rad 1 1, vec2Rad 1 (-1), vec2Rad (-1) 1, vec2Rad (-1) (-1)]
  let μ₀ : Measure (Fin 4) :=
    (1 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0) • Measure.dirac 2 + (1 / 4 : ℝ≥0) • Measure.dirac 3
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one]
    have hsum : (1 / 4 : ℝ≥0) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by norm_num
    simp only [← ENNReal.coe_add, hsum, ENNReal.coe_one]
  have hpts_meas : Measurable pts := measurable_of_finite pts
  let P_Rad : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map pts
  have hprob : IsProbabilityMeasure P_Rad :=
    ⟨by rw [Measure.map_apply hpts_meas MeasurableSet.univ]; simp⟩
  have hμ₀_apply : ∀ s : Set (Fin 4),
      μ₀.real s =
        (if (0 : Fin 4) ∈ s then (4⁻¹ : ℝ) else 0) +
        (if (1 : Fin 4) ∈ s then (4⁻¹ : ℝ) else 0) +
        (if (2 : Fin 4) ∈ s then (4⁻¹ : ℝ) else 0) +
        (if (3 : Fin 4) ∈ s then (4⁻¹ : ℝ) else 0) := fun s ↦ by
    rw [Measure.real_def]
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete), ENNReal.smul_def, smul_eq_mul]
    simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [apply_ite ENNReal.toReal, ENNReal.coe_toReal, ENNReal.toReal_zero]
    norm_num
  have hint_sum : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous f →
      ∫ x, f x ∂P_Rad =
        (4⁻¹ : ℝ) * (f (vec2Rad 1 1) + f (vec2Rad 1 (-1)) +
          f (vec2Rad (-1) 1) + f (vec2Rad (-1) (-1))) := fun f hf ↦ by
    rw [integral_map hpts_meas.aemeasurable hf.aestronglyMeasurable,
      integral_fintype (f := fun k ↦ f (pts k)) Integrable.of_finite, Fin.sum_univ_four]
    simp only [hμ₀_apply, smul_eq_mul]
    have h0 : pts 0 = vec2Rad 1 1 := rfl
    have h1 : pts 1 = vec2Rad 1 (-1) := rfl
    have h2 : pts 2 = vec2Rad (-1) 1 := rfl
    have h3 : pts 3 = vec2Rad (-1) (-1) := rfl
    rw [h0, h1, h2, h3]
    norm_num; ring
  have hnorm_pts : ∀ k : Fin 4, ‖pts k‖ ≤ Real.sqrt 2 := fun k ↦ by
    have hsq : ‖pts k‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases k <;> simp [pts, vec2Rad] <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hbdd_ae : ∀ᵐ x ∂P_Rad, ‖x‖ ≤ Real.sqrt 2 := by
    rw [ae_iff]
    have hset : {x : EuclideanSpace ℝ (Fin 2) | ¬ ‖x‖ ≤ Real.sqrt 2} =
        {x | ‖x‖ ≤ Real.sqrt 2}ᶜ := rfl
    rw [hset]
    dsimp only [P_Rad]
    rw [Measure.map_apply hpts_meas
      (measurableSet_le continuous_norm.measurable measurable_const).compl]
    have hempty : pts ⁻¹' {x | ‖x‖ ≤ Real.sqrt 2}ᶜ = ∅ := by ext k; simp [hnorm_pts k]
    simp [hempty]
  have hlp4 : MemLp id 4 P_Rad :=
    MemLp.of_bound aestronglyMeasurable_id (Real.sqrt 2) hbdd_ae
  have hiso : ∀ v : EuclideanSpace ℝ (Fin 2), ∫ x, ⟪x, v⟫ ^ 2 ∂P_Rad = ‖v‖ ^ 2 := fun v ↦ by
    rw [hint_sum (fun x ↦ ⟪x, v⟫ ^ 2) (by fun_prop), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [inner_vec2Rad, Real.norm_eq_abs, sq_abs]
    ring
  have hl4 : ∀ v : EuclideanSpace ℝ (Fin 2),
      ∫ x, ⟪x, v⟫ ^ 4 ∂P_Rad ≤ 3 * (∫ x, ⟪x, v⟫ ^ 2 ∂P_Rad) ^ 2 := fun v ↦ by
    rw [hiso v, hint_sum (fun x ↦ ⟪x, v⟫ ^ 4) (by fun_prop),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [inner_vec2Rad, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v.ofLp 0 ^ 2), sq_nonneg (v.ofLp 1 ^ 2)]
  exact ⟨P_Rad, hprob, hbdd_ae, hlp4, hiso, hl4⟩

end PlanarRademacherWitness

end ProbabilityTheory

