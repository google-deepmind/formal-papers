module

public import PaperLib.Statistics.HighDimensional.MEstimator.GaussianChiSquare

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Scale-Free Ratio Gaussian Chi-Square Moment Inequality

Derives the scale-free ratio form of the Gaussian chi-square moment inequality (Bellec & Shen
2022; Bellec 2023, Theorem 7.4) for pairs of locally Lipschitz matrix maps
`h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)` and
`ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)` from
`ProbabilityTheory.chiSquare_moment_bound_l2`.

## Main declarations

* `ProbabilityTheory.integrable_chiSquare_moment_ratio`
* `ProbabilityTheory.chiSquare_moment_bound_ratio`
* `ProbabilityTheory.chiSquare_moment_bound_ratio_softClip_witness`

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
  NNReal Topology

namespace ProbabilityTheory

private abbrev μG (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  TauCeti.Probability.stdGaussianMatrix n p

private instance instSecondCountableMatrixFrob (n p : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin p → ℝ))

private instance instBorelSpaceMatrixFrob (n p : ℕ) :
    let : TopologicalSpace (Matrix (Fin n) (Fin p) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    BorelSpace (Matrix (Fin n) (Fin p) ℝ) :=
  let hB : @BorelSpace (Matrix (Fin n) (Fin p) ℝ) Pi.topologicalSpace inferInstance :=
    inferInstanceAs (BorelSpace (Fin n → Fin p → ℝ))
  ⟨hB.measurable_eq⟩

/-! ### 1. Zero-set derivative vanishing, Rademacher lift, and `δ`-perturbation -/

section RatioChiSquare

private def matToEuc (n p : ℕ) :
    Matrix (Fin n) (Fin p) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin p) where
  toFun G := WithLp.toLp 2 fun q : Fin n × Fin p ↦ G q.1 q.2
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv G := by ext i j; rfl
  right_inv x := by ext q; rfl
  map_add' G H := by ext q; rfl
  map_smul' c G := by ext q; rfl
  norm_map' G := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Fintype.sum_prod_type]

private lemma ae_differentiableAt_matrix {n p : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {f : Matrix (Fin n) (Fin p) ℝ → Y}
    (hf : LocallyLipschitz f) : ∀ᵐ G ∂μG n p, DifferentiableAt ℝ f G := by
  let e := matToEuc n p
  let fE : EuclideanSpace ℝ (Fin n × Fin p) → Y := fun x ↦ f (e.symm x)
  have hfE : LocallyLipschitz fE := hf.comp e.symm.lipschitzWith.locallyLipschitz
  have hvol : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n × Fin p))),
      DifferentiableAt ℝ fE x := by
    simpa [mem_univ] using
      (locallyLipschitzOn_univ.mpr hfE).ae_differentiableAt_of_mem isOpen_univ
  have hac : stdGaussian (EuclideanSpace ℝ (Fin n × Fin p)) ≪ volume := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hmp : MeasurePreserving e (μG n p) (stdGaussian (EuclideanSpace ℝ (Fin n × Fin p))) :=
    TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n p
  filter_upwards [hmp.quasiMeasurePreserving.ae (hac.ae_le hvol)] with G hG
  have heq : f = fE ∘ e := by funext M; simp [fE, e]
  rw [heq]
  exact hG.comp G e.toContinuousLinearEquiv.differentiableAt

private lemma countable_zero_and_deriv_ne_zero {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (φ : ℝ → Y) :
    {t : ℝ | φ t = 0 ∧ DifferentiableAt ℝ φ t ∧ deriv φ t ≠ 0}.Countable := by
  let S : Set ℝ := {t : ℝ | φ t = 0 ∧ DifferentiableAt ℝ φ t ∧ deriv φ t ≠ 0}
  have h_isol : ∀ t ∈ S, ∃ q : ℚ × ℚ, t ∈ Ioo (q.1 : ℝ) (q.2 : ℝ) ∧
      Ioo (q.1 : ℝ) (q.2 : ℝ) ∩ S = {t} := by
    rintro t ⟨hφ0, hdiff, hne⟩
    have htend : Tendsto (fun s ↦ ‖slope φ t s‖) (𝓝[≠] t) (𝓝 ‖deriv φ t‖) :=
      hdiff.hasDerivAt.tendsto_slope.norm
    have hpos : 0 < ‖deriv φ t‖ := norm_pos_iff.mpr hne
    have hev : ∀ᶠ s in 𝓝[≠] t, 0 < ‖slope φ t s‖ := htend.eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self t hδ_pos)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ_pos)
    refine ⟨(a, b), ⟨ha2, hb1⟩, ?_⟩
    ext s
    constructor
    · rintro ⟨hsI, hsS⟩
      by_contra hst
      have hs_dist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      have hsl : 0 < ‖slope φ t s‖ := hball hs_dist hst
      have hsl0 : slope φ t s = 0 := by simp [slope, hsS.1, hφ0]
      rw [hsl0, norm_zero] at hsl
      exact lt_irrefl 0 hsl
    · intro hst
      rw [mem_singleton_iff] at hst
      subst hst
      exact ⟨⟨ha2, hb1⟩, hφ0, hdiff, hne⟩
  choose q hq_mem hq_eq using h_isol
  let g : S → ℚ × ℚ := fun t ↦ q t.val t.property
  have hinj : Function.Injective g := by
    intro t₁ t₂ h₁₂
    have hm : (t₂ : ℝ) ∈ Ioo ((g t₁).1 : ℝ) ((g t₁).2 : ℝ) ∩ S := by
      rw [h₁₂]; exact ⟨hq_mem t₂.val t₂.property, t₂.property⟩
    rw [hq_eq t₁.val t₁.property, mem_singleton_iff] at hm
    exact Subtype.ext hm.symm
  exact hinj.countable

private lemma ae_fderiv_zero_of_eq_zero {n p : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Matrix (Fin n) (Fin p) ℝ → Y} (hf_cont : Continuous f) :
    ∀ᵐ G ∂μG n p, f G = 0 → ∀ (r : Fin n) (j : Fin p),
      fderiv ℝ f G (Matrix.single r j 1) = 0 := by
  have hsingle (r : Fin n) (j : Fin p) :
      ∀ᵐ G ∂μG n p, f G = 0 → fderiv ℝ f G (Matrix.single r j 1) = 0 := by
    let γ : Measure ℝ := gaussianReal 0 1
    let μpi : Measure (Fin n × Fin p → ℝ) := Measure.pi fun _ ↦ γ
    let eMat : (Fin n × Fin p → ℝ) ≃ᵐ Matrix (Fin n) (Fin p) ℝ :=
      { toFun := fun x ↦ Matrix.of fun i k ↦ x (i, k)
        invFun := fun G q ↦ G q.1 q.2
        left_inv := fun x ↦ by funext ⟨i, k⟩; rfl
        right_inv := fun G ↦ by ext i k; rfl
        measurable_toFun :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (i, k)
        measurable_invFun := measurable_pi_iff.mpr fun q ↦ Matrix.measurable_apply }
    have hmp_eMat : MeasurePreserving eMat μpi (μG n p) :=
      TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n p
    have hmp_symm : MeasurePreserving eMat.symm (μG n p) μpi := hmp_eMat.symm eMat
    let upd : Matrix (Fin n) (Fin p) ℝ × ℝ → Matrix (Fin n) (Fin p) ℝ :=
      fun q ↦ eMat (Function.update (eMat.symm q.1) (r, j) q.2)
    have hmp_upd : MeasurePreserving upd ((μG n p).prod γ) (μG n p) :=
      hmp_eMat.comp ((TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n × Fin p ↦ γ)
        (r, j)).comp (hmp_symm.prod (MeasurePreserving.id γ)))
    let E : Set (Matrix (Fin n) (Fin p) ℝ) :=
      {G | f G = 0 ∧ fderiv ℝ f G (Matrix.single r j 1) ≠ 0}
    have hE_meas : MeasurableSet E := by
      have hm1 : MeasurableSet {G : Matrix (Fin n) (Fin p) ℝ | f G = 0} :=
        (isClosed_singleton.preimage hf_cont).measurableSet
      have hm2 : MeasurableSet
          {G : Matrix (Fin n) (Fin p) ℝ | fderiv ℝ f G (Matrix.single r j 1) ≠ 0} := by
        have hm : Measurable (fun G ↦ ‖fderiv ℝ f G (Matrix.single r j 1)‖) :=
          (measurable_fderiv_apply_const ℝ f (Matrix.single r j 1)).norm
        convert (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))).preimage hm using 1
        ext G; simp [norm_pos_iff]
      exact hm1.inter hm2
    have hupd_eq (G : Matrix (Fin n) (Fin p) ℝ) (t : ℝ) :
        upd (G, t) = G + (t - G r j) • Matrix.single r j 1 := by
      ext i k
      change Function.update (fun q : Fin n × Fin p ↦ G q.1 q.2) (r, j) t (i, k) =
        G i k + (t - G r j) * Matrix.single r j (1 : ℝ) i k
      by_cases hik : (i, k) = (r, j)
      · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
        rw [Function.update_self]
        simp
      · have hne : ¬ (r = i ∧ j = k) := fun h ↦ hik (Prod.ext h.1.symm h.2.symm)
        rw [Function.update_of_ne hik]
        simp [hne]
    have hμE : (μG n p) E = 0 := by
      rw [← hmp_upd.measure_preimage hE_meas.nullMeasurableSet,
        Measure.prod_apply (hE_meas.preimage hmp_upd.measurable)]
      have hslice (G : Matrix (Fin n) (Fin p) ℝ) : γ {t : ℝ | upd (G, t) ∈ E} = 0 := by
        let φ : ℝ → Y := fun t ↦ f (upd (G, t))
        have hsub : {t : ℝ | upd (G, t) ∈ E} ⊆
            {t : ℝ | φ t = 0 ∧ DifferentiableAt ℝ φ t ∧ deriv φ t ≠ 0} := by
          rintro t ⟨hf0, hfd⟩
          have hdiff_f : DifferentiableAt ℝ f (upd (G, t)) := by
            by_contra hnd
            exact hfd (by simp [fderiv_zero_of_not_differentiableAt hnd])
          have hder_upd : HasDerivAt (fun s : ℝ ↦ upd (G, s)) (Matrix.single r j 1) t := by
            have heq : (fun s : ℝ ↦ upd (G, s)) =
                fun s ↦ (G + (-G r j) • Matrix.single r j 1) + s • Matrix.single r j 1 := by
              funext s
              rw [hupd_eq, sub_eq_add_neg, add_smul, add_assoc,
                add_comm ((-G r j) • Matrix.single r j 1), ← add_assoc]
            rw [heq]
            have hd0 := ((hasDerivAt_id t).smul_const (Matrix.single r j (1 : ℝ))).const_add
              (G + (-G r j) • Matrix.single r j 1)
            rwa [one_smul] at hd0
          have hder_φ : HasDerivAt φ (fderiv ℝ f (upd (G, t)) (Matrix.single r j 1)) t :=
            hdiff_f.hasFDerivAt.comp_hasDerivAt t hder_upd
          exact ⟨hf0, hder_φ.differentiableAt, by rw [hder_φ.deriv]; exact hfd⟩
        have hγ_ac : γ ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
        exact measure_mono_null hsub (hγ_ac ((countable_zero_and_deriv_ne_zero φ).measure_zero _))
      simp_rw [Set.preimage, Set.mem_ofPred_eq, hslice, lintegral_zero]
    rw [ae_iff]
    refine measure_mono_null (fun G hG ↦ ?_) hμE
    push Not at hG
    exact hG
  filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j ↦ hsingle r j] with G hG hzero r j
  exact hG r j hzero

private lemma norm_proj_quotient_deriv_sq_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u du : H₁} {v dv : H₂} {d : ℝ} (hd : 0 < d) (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ d ^ 2) :
    ‖d⁻¹ • dv - ((d ^ 3)⁻¹ * (⟪u, du⟫_ℝ + ⟪v, dv⟫_ℝ)) • v‖ ^ 2 ≤
      (‖du‖ ^ 2 + ‖dv‖ ^ 2) / d ^ 2 := by
  set a := ⟪u, du⟫_ℝ
  set b := ⟪v, dv⟫_ℝ
  set α := a + b
  set c := (d ^ 3)⁻¹ * α
  have h1 : ‖d⁻¹ • dv - c • v‖ ^ 2 =
      d⁻¹ ^ 2 * ‖dv‖ ^ 2 - 2 * d⁻¹ * c * b + c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
      show ⟪dv, v⟫_ℝ = b from real_inner_comm v dv]
    ring
  have h2 : c ^ 2 * ‖v‖ ^ 2 ≤ α ^ 2 / d ^ 4 := by
    have hv_le : ‖v‖ ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg ‖u‖]
    have hmul : c ^ 2 * ‖v‖ ^ 2 ≤ c ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left hv_le (sq_nonneg c)
    refine hmul.trans_eq ?_
    dsimp [c]; field_simp [hd.ne']
  have h3 : -2 * d⁻¹ * c * b + α ^ 2 / d ^ 4 = (a ^ 2 - b ^ 2) / d ^ 4 := by
    dsimp [c, α]; field_simp [hd.ne']; ring
  have ha_cs : a ^ 2 ≤ d ^ 2 * ‖du‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm u du
    have hsq : a ^ 2 ≤ ‖u‖ ^ 2 * ‖du‖ ^ 2 := by
      rw [← sq_abs a, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg a) hcs 2
    have hu_le : ‖u‖ ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg ‖v‖]
    exact hsq.trans (mul_le_mul_of_nonneg_right hu_le (sq_nonneg _))
  have h4 : (a ^ 2 - b ^ 2) / d ^ 4 ≤ ‖du‖ ^ 2 / d ^ 2 := by
    have hd4 : 0 < d ^ 4 := pow_pos hd 4
    rw [div_le_div_iff₀ hd4 (sq_pos_of_pos hd)]
    nlinarith [sq_nonneg b, sq_nonneg d]
  have h5 : d⁻¹ ^ 2 * ‖dv‖ ^ 2 = ‖dv‖ ^ 2 / d ^ 2 := by field_simp
  rw [add_div]
  linarith

private lemma measurable_ratio_integrand {n p : ℕ}
    {h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    {ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_cont : Continuous h) (hψ_cont : Continuous ψ) :
    Measurable (fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))) := by
  have hm_h : Measurable h := hh_cont.measurable
  have hm_ψ : Measurable ψ := hψ_cont.measurable
  have hm_col (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (fun i : Fin n ↦ G i j)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (Matrix.measurable_apply : Measurable fun G : Matrix (Fin n) (Fin p) ℝ ↦ G i j))
  have hm_fd (i : Fin n) (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) :=
    (continuous_apply i).measurable.comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      (measurable_fderiv_apply_const ℝ ψ (Matrix.single i j 1)))
  have hm_num : Measurable (fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2|) := by
    refine continuous_abs.measurable.comp (Measurable.sub
      (measurable_const.mul (hm_ψ.norm.pow_const 2)) (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)))
    have hm_inn : Measurable (fun G ↦ ⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ) :=
      Continuous.measurable continuous_inner |>.comp (hm_ψ.prodMk (hm_col j))
    exact (hm_inn.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hm_fd i j)).pow_const 2
  have hm_den : Measurable (fun G ↦ ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ)) :=
    (hm_h.norm.pow_const 2).add ((hm_ψ.norm.pow_const 2).div_const _)
  exact hm_num.div hm_den

private lemma measurable_ratio_perturbed {n p : ℕ} (δ : ℝ)
    {h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    {ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_cont : Continuous h) (hψ_cont : Continuous ψ) :
    Measurable (fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2)) := by
  have hm_h : Measurable h := hh_cont.measurable
  have hm_ψ : Measurable ψ := hψ_cont.measurable
  have hm_col (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (fun i : Fin n ↦ G i j)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (Matrix.measurable_apply : Measurable fun G : Matrix (Fin n) (Fin p) ℝ ↦ G i j))
  have hm_fd (i : Fin n) (j : Fin p) :
      Measurable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) :=
    (continuous_apply i).measurable.comp ((PiLp.continuous_ofLp 2 _).measurable.comp
      (measurable_fderiv_apply_const ℝ ψ (Matrix.single i j 1)))
  have hm_num : Measurable (fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2|) := by
    refine continuous_abs.measurable.comp (Measurable.sub
      (measurable_const.mul (hm_ψ.norm.pow_const 2)) (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)))
    have hm_inn : Measurable (fun G ↦ ⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ) :=
      Continuous.measurable continuous_inner |>.comp (hm_ψ.prodMk (hm_col j))
    exact (hm_inn.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hm_fd i j)).pow_const 2
  have hm_den : Measurable (fun G ↦ ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2) :=
    ((hm_h.norm.pow_const 2).add ((hm_ψ.norm.pow_const 2).div_const _)).add measurable_const
  exact hm_num.div hm_den

private lemma ratio_bound_arith {n p Xi R B : ℝ} (_hn1 : 1 ≤ n) (hp : 0 ≤ p) (hXi : 0 ≤ Xi)
    (hR_nn : 0 ≤ R) (_hB_nn : 0 ≤ B) (hB_le : B ≤ Xi)
    (hR_le : R ≤ 9 * (Real.sqrt p * Real.sqrt (1 + Xi) + Xi)) :
    9 * (Real.sqrt (n + p) * (1 + Real.sqrt Xi) + Xi) + B +
        2 * Real.sqrt R * Real.sqrt Xi + 2 * Real.sqrt p * Real.sqrt Xi ≤
      18 * (Real.sqrt (n + p) * (1 + Real.sqrt Xi) + Xi) := by
  have hnp : 0 ≤ n + p := by linarith
  have hsqrt_np : Real.sqrt p ≤ Real.sqrt (n + p) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_1Xi : Real.sqrt (1 + Xi) ≤ 1 + Real.sqrt Xi := by
    rw [Real.sqrt_le_left (by positivity), add_pow_two, one_pow, Real.sq_sqrt hXi]
    nlinarith [Real.sqrt_nonneg Xi]
  have hp_amgm : Real.sqrt p * Real.sqrt (1 + Xi) ≤ (n + p) / 2 + Xi / 2 := by
    have h1X : 0 ≤ 1 + Xi := by linarith
    have h2 : 2 * (Real.sqrt p * Real.sqrt (1 + Xi)) ≤ p + (1 + Xi) := by
      nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt (1 + Xi)),
        Real.sq_sqrt hp, Real.sq_sqrt h1X]
    linarith
  have hR_lin : R ≤ 9 * ((n + p) / 2 + 3 / 2 * Xi) := by nlinarith
  have hprod_le : Real.sqrt R * Real.sqrt Xi ≤
      Real.sqrt (9 * ((n + p) / 2 + 3 / 2 * Xi) * Xi) := by
    rw [← Real.sqrt_mul hR_nn]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hR_lin hXi)
  have hsplit : Real.sqrt (9 * ((n + p) / 2 + 3 / 2 * Xi) * Xi) ≤
      3 * (Real.sqrt ((n + p) / 2 * Xi) + Real.sqrt (3 / 2 * Xi ^ 2)) := by
    have ha_nn : 0 ≤ (n + p) / 2 * Xi := mul_nonneg (by linarith) hXi
    have hb_nn : 0 ≤ 3 / 2 * Xi ^ 2 := mul_nonneg (by norm_num) (sq_nonneg Xi)
    have heq : 9 * ((n + p) / 2 + 3 / 2 * Xi) * Xi =
        3 ^ 2 * ((n + p) / 2 * Xi + 3 / 2 * Xi ^ 2) := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.sqrt_le_left (by positivity), add_pow_two, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    nlinarith [Real.sqrt_nonneg ((n + p) / 2 * Xi), Real.sqrt_nonneg (3 / 2 * Xi ^ 2)]
  have ha1 : 6 * Real.sqrt ((n + p) / 2 * Xi) ≤ 5 * (Real.sqrt (n + p) * Real.sqrt Xi) := by
    have heq : Real.sqrt ((n + p) / 2 * Xi) =
        Real.sqrt (1 / 2) * (Real.sqrt (n + p) * Real.sqrt Xi) := by
      rw [← Real.sqrt_mul hnp, ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have h12 : 6 * Real.sqrt (1 / 2) ≤ 5 := by
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    set t := Real.sqrt (n + p) * Real.sqrt Xi
    have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [heq]
    nlinarith
  have ha2 : 6 * Real.sqrt (3 / 2 * Xi ^ 2) ≤ 8 * Xi := by
    have heq : Real.sqrt (3 / 2 * Xi ^ 2) = Real.sqrt (3 / 2) * Xi := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hXi]
    have h32 : 6 * Real.sqrt (3 / 2) ≤ 8 := by
      nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [heq]
    nlinarith
  have hRB :
      2 * Real.sqrt R * Real.sqrt Xi ≤ 5 * (Real.sqrt (n + p) * Real.sqrt Xi) + 8 * Xi := by
    linarith
  have h2 : 2 * Real.sqrt p * Real.sqrt Xi ≤ 2 * (Real.sqrt (n + p) * Real.sqrt Xi) := by
    rw [mul_assoc]
    nlinarith [Real.sqrt_nonneg Xi]
  have h_term : Real.sqrt (n + p) * Real.sqrt Xi ≤ Real.sqrt (n + p) * (1 + Real.sqrt Xi) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  have hu : 0 ≤ Real.sqrt (n + p) * (1 + Real.sqrt Xi) := by positivity
  linarith [hu, h_term]

private lemma chiSquare_ratio_delta_bound {n p : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    {ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_lip : LocallyLipschitz h) (hψ_lip : LocallyLipschitz ψ)
    (hΞ_int : Integrable (fun G ↦
      (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))) (μG n p)) :
    let ξ : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
      (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
    let Ξ : ℝ := ∫ G, ξ G ∂μG n p
    Integrable (fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2)) (μG n p) ∧
      ∫ G, |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
          (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2) ∂μG n p ≤
        18 * (Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt Ξ) + Ξ) := by
  intro ξ Ξ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hξ_nn (G : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ ξ G := by
    dsimp [ξ]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hΞ_nn : 0 ≤ Ξ := integral_nonneg hξ_nn
  let d : Matrix (Fin n) (Fin p) ℝ → ℝ :=
    fun G ↦ Real.sqrt (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2)
  let f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) :=
    fun G ↦ (d G)⁻¹ • ((Real.sqrt n)⁻¹ • ψ G)
  have hd2_pos (G : Matrix (Fin n) (Fin p) ℝ) :
      0 < ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2 := by positivity
  have hd_pos (G : Matrix (Fin n) (Fin p) ℝ) : 0 < d G := Real.sqrt_pos.mpr (hd2_pos G)
  have hd_sq (G : Matrix (Fin n) (Fin p) ℝ) :
      (d G) ^ 2 = ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2 := Real.sq_sqrt (hd2_pos G).le
  have hf1 (G : Matrix (Fin n) (Fin p) ℝ) : ‖f G‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _)]
    dsimp [f]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos G).le),
      Real.norm_of_nonneg (inv_nonneg.mpr hsn_pos.le), mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt hn_pos.le, hd_sq G]
    have hnum : (n : ℝ)⁻¹ * ‖ψ G‖ ^ 2 = ‖ψ G‖ ^ 2 / (n : ℝ) := by ring
    rw [hnum, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖h G‖, sq_nonneg δ]) (hd2_pos G).le
  have hf_lip : LocallyLipschitz f := by
    let g : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ (Real.sqrt (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 / (n : ℝ) + δ ^ 2))⁻¹ •
        ((Real.sqrt n)⁻¹ • q.2)
    have hg_cd : ContDiff ℝ 1 g := by
      have h1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
          ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 / (n : ℝ) + δ ^ 2) :=
        ((contDiff_norm_sq ℝ).comp contDiff_fst).add
          ((contDiff_norm_sq ℝ).comp contDiff_snd |>.div_const (n : ℝ)) |>.add contDiff_const
      have hne : ∀ q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n),
          ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 / (n : ℝ) + δ ^ 2 ≠ 0 := fun q ↦ by positivity
      have h2 := (h1.sqrt hne).inv fun q ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      exact h2.smul ((contDiff_const (c := (Real.sqrt n)⁻¹)).smul contDiff_snd)
    have heq : f = g ∘ fun G ↦ (h G, ψ G) := rfl
    rw [heq]
    exact hg_cd.locallyLipschitz.comp (hh_lip.prodMk hψ_lip)
  have hf_fderiv {G : Matrix (Fin n) (Fin p) ℝ} (hdh : DifferentiableAt ℝ h G)
      (hdψ : DifferentiableAt ℝ ψ G) (V : Matrix (Fin n) (Fin p) ℝ) :
      fderiv ℝ f G V = (d G)⁻¹ • ((Real.sqrt n)⁻¹ • fderiv ℝ ψ G V) -
        ((d G ^ 3)⁻¹ * (⟪h G, fderiv ℝ h G V⟫_ℝ +
          ⟪(Real.sqrt n)⁻¹ • ψ G, (Real.sqrt n)⁻¹ • fderiv ℝ ψ G V⟫_ℝ)) •
          ((Real.sqrt n)⁻¹ • ψ G) := by
    let Lh := 2 • (innerSL ℝ (h G)).comp (fderiv ℝ h G)
    let Lψ := (n : ℝ)⁻¹ • (2 • (innerSL ℝ (ψ G)).comp (fderiv ℝ ψ G))
    have hS : HasFDerivAt (fun M ↦ ‖h M‖ ^ 2 + ‖ψ M‖ ^ 2 / (n : ℝ) + δ ^ 2) (Lh + Lψ) G := by
      have h1 : HasFDerivAt (fun M ↦ ‖h M‖ ^ 2) Lh G := hdh.hasFDerivAt.norm_sq
      have h2 : HasFDerivAt (fun M ↦ (n : ℝ)⁻¹ * ‖ψ M‖ ^ 2) Lψ G :=
        hdψ.hasFDerivAt.norm_sq.const_mul (n : ℝ)⁻¹
      have h3 : HasFDerivAt (fun M ↦ ‖h M‖ ^ 2 + ‖ψ M‖ ^ 2 / (n : ℝ) + δ ^ 2)
          (Lh + Lψ + 0) G :=
        ((h1.add h2).add (hasFDerivAt_const (δ ^ 2) G)).congr_of_eventuallyEq
          (Eventually.of_forall fun M ↦ by simp [div_eq_inv_mul])
      rwa [add_zero] at h3
    have hd_fderiv : HasFDerivAt d ((1 / (2 * d G)) • (Lh + Lψ)) G :=
      hS.sqrt (hd2_pos G).ne'
    have hdinv_fderiv : HasFDerivAt (fun M ↦ (d M)⁻¹)
        ((toSpanSingleton ℝ (-(d G ^ 2)⁻¹)).comp ((1 / (2 * d G)) • (Lh + Lψ))) G :=
      (hasFDerivAt_inv (hd_pos G).ne').comp G hd_fderiv
    have hv_fderiv : HasFDerivAt (fun M ↦ (Real.sqrt n)⁻¹ • ψ M)
        ((Real.sqrt n)⁻¹ • fderiv ℝ ψ G) G := hdψ.hasFDerivAt.const_smul (Real.sqrt n)⁻¹
    have hf_fd : HasFDerivAt f
        ((d G)⁻¹ • ((Real.sqrt n)⁻¹ • fderiv ℝ ψ G) +
          ((toSpanSingleton ℝ (-(d G ^ 2)⁻¹)).comp ((1 / (2 * d G)) • (Lh + Lψ))).smulRight
            ((Real.sqrt n)⁻¹ • ψ G)) G := hdinv_fderiv.smul hv_fderiv
    rw [hf_fd.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_apply, add_apply, toSpanSingleton_apply]
    have hLhV : Lh V = 2 * ⟪h G, fderiv ℝ h G V⟫_ℝ := by simp [Lh, two_smul]; ring
    have hLψV : Lψ V = (n : ℝ)⁻¹ * (2 * ⟪ψ G, fderiv ℝ ψ G V⟫_ℝ) := by
      simp [Lψ, two_smul]; ring
    have hinner : ⟪(Real.sqrt n)⁻¹ • ψ G, (Real.sqrt n)⁻¹ • fderiv ℝ ψ G V⟫_ℝ =
        (n : ℝ)⁻¹ * ⟪ψ G, fderiv ℝ ψ G V⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
        ← sq, Real.sq_sqrt hn_pos.le]
    rw [hLhV, hLψV, hinner, smul_eq_mul, smul_eq_mul, sub_eq_add_neg, ← neg_smul]
    congr 2
    have hd_ne : d G ≠ 0 := (hd_pos G).ne'
    field_simp [hd_ne]
  have h_good_ae : ∀ᵐ G ∂μG n p, DifferentiableAt ℝ h G ∧ DifferentiableAt ℝ ψ G ∧
      (h G = 0 → ∀ (r : Fin n) (j : Fin p), fderiv ℝ h G (Matrix.single r j 1) = 0) ∧
      (ψ G = 0 → ∀ (r : Fin n) (j : Fin p), fderiv ℝ ψ G (Matrix.single r j 1) = 0) :=
    (ae_differentiableAt_matrix hh_lip).and ((ae_differentiableAt_matrix hψ_lip).and
      ((ae_fderiv_zero_of_eq_zero hh_lip.continuous).and
        (ae_fderiv_zero_of_eq_zero hψ_lip.continuous)))
  have h_grad_ae : ∀ᵐ G ∂μG n p, ∑ k : Fin n, ∑ j : Fin p,
      ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ≤ ξ G := by
    filter_upwards [h_good_ae] with G ⟨hdh, hdψ, hh0, hψ0⟩
    by_cases hzero : h G = 0 ∧ ψ G = 0
    · have hterm (k : Fin n) (j : Fin p) : ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 = 0 := by
        have hdh0 := hh0 hzero.1 k j
        have hdψ0 := hψ0 hzero.2 k j
        rw [hf_fderiv hdh hdψ (Matrix.single k j 1), hdh0, hdψ0, hzero.2]
        simp
      simp_rw [hterm, Finset.sum_const_zero]
      exact hξ_nn G
    · have hden_pos : 0 < ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) := by
        rw [not_and_or] at hzero
        rcases hzero with hne | ψne
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by positivity)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (div_pos (sq_pos_of_pos (norm_pos_iff.mpr ψne)) hn_pos)
      have huv_le (G' : Matrix (Fin n) (Fin p) ℝ) :
          ‖h G'‖ ^ 2 + ‖(Real.sqrt n)⁻¹ • ψ G'‖ ^ 2 ≤ (d G') ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsn_pos.le), mul_pow, inv_pow,
          Real.sq_sqrt hn_pos.le, hd_sq G']
        have heq : (n : ℝ)⁻¹ * ‖ψ G'‖ ^ 2 = ‖ψ G'‖ ^ 2 / (n : ℝ) := by ring
        linarith [sq_nonneg δ]
      have hterm (k : Fin n) (j : Fin p) :
          ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ≤
            (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
              ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) / (d G) ^ 2 := by
        rw [hf_fderiv hdh hdψ (Matrix.single k j 1)]
        have hle := norm_proj_quotient_deriv_sq_le (hd_pos G) (huv_le G)
          (du := fderiv ℝ h G (Matrix.single k j 1))
          (dv := (Real.sqrt n)⁻¹ • fderiv ℝ ψ G (Matrix.single k j 1))
        refine hle.trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsn_pos.le), mul_pow, inv_pow,
          Real.sq_sqrt hn_pos.le]
        ring
      calc ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2
          ≤ ∑ k : Fin n, ∑ j : Fin p,
              (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) / (d G) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm k j
        _ = ((d G) ^ 2)⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
              (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) := by
            simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
        _ ≤ ξ G := by
            dsimp [ξ]
            rw [hd_sq G]
            refine mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            exact inv_anti₀ hden_pos (by linarith [sq_nonneg δ])
  have hD_int : Integrable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
      ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (μG n p) := by
    refine hΞ_int.mono ?_ ?_
    · exact (Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ
        fun j _ ↦ ((measurable_fderiv_apply_const ℝ f
          (Matrix.single k j 1)).norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards [h_grad_ae] with G hG
      rw [Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.norm_of_nonneg (hξ_nn G)]
      exact hG
  have hD_le : ∫ G, ∑ k : Fin n, ∑ j : Fin p,
      ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂μG n p ≤ Ξ :=
    integral_mono_ae hD_int hΞ_int h_grad_ae
  have hL2_int := integrable_chiSquare_moment_l2 hf_lip hf1 hD_int
  have hL2_bd := chiSquare_moment_bound_l2 hf_lip hf1 hD_int
  let Rf : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
      (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|
  let S : Fin p → Matrix (Fin n) (Fin p) ℝ → ℝ := fun j G ↦
    ⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
      ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i
  let A : Fin p → Matrix (Fin n) (Fin p) ℝ → ℝ := fun j G ↦
    (d G)⁻¹ * (Real.sqrt n)⁻¹ * (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
      ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i)
  let c : Fin n → Fin p → Matrix (Fin n) (Fin p) ℝ → ℝ := fun i j G ↦
    (d G ^ 2)⁻¹ * (⟪h G, fderiv ℝ h G (Matrix.single i j 1)⟫_ℝ +
      (n : ℝ)⁻¹ * ⟪ψ G, fderiv ℝ ψ G (Matrix.single i j 1)⟫_ℝ)
  let B : Fin p → Matrix (Fin n) (Fin p) ℝ → ℝ := fun j G ↦
    ∑ i : Fin n, c i j G * (f G).ofLp i
  have hS_eq : ∀ᵐ G ∂μG n p, ∀ j : Fin p, S j G = A j G + B j G := by
    filter_upwards [h_good_ae] with G ⟨hdh, hdψ, _, _⟩ j
    dsimp [S, A, B, c]
    have h1 : ⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ =
        (d G)⁻¹ * (Real.sqrt n)⁻¹ * ⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ := by
      dsimp [f]
      rw [real_inner_smul_left, real_inner_smul_left, mul_assoc]
    have h2 (i : Fin n) : (fderiv ℝ f G (Matrix.single i j 1)).ofLp i =
        (d G)⁻¹ * (Real.sqrt n)⁻¹ * (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i -
          c i j G * (f G).ofLp i := by
      rw [hf_fderiv hdh hdψ (Matrix.single i j 1)]
      have hf_i : (f G).ofLp i = (d G)⁻¹ * ((Real.sqrt n)⁻¹ * (ψ G).ofLp i) := rfl
      have hinner : ⟪(Real.sqrt n)⁻¹ • ψ G,
          (Real.sqrt n)⁻¹ • fderiv ℝ ψ G (Matrix.single i j 1)⟫_ℝ =
          (n : ℝ)⁻¹ * ⟪ψ G, fderiv ℝ ψ G (Matrix.single i j 1)⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
          ← sq, Real.sq_sqrt hn_pos.le]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hinner, hf_i, c]
      have hd_ne : d G ≠ 0 := (hd_pos G).ne'
      field_simp [hd_ne]
    simp_rw [h2, Finset.sum_sub_distrib, Finset.mul_sum] at *
    rw [h1]
    simp_rw [← Finset.mul_sum]
    ring
  have hB2_ae : ∀ᵐ G ∂μG n p, ∑ j : Fin p, (B j G) ^ 2 ≤ ξ G := by
    filter_upwards [h_good_ae] with G ⟨_, _, hh0, hψ0⟩
    by_cases hzero : h G = 0 ∧ ψ G = 0
    · have hB0 (j : Fin p) : B j G = 0 := by
        dsimp [B, c]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hh0 hzero.1 i j, hψ0 hzero.2 i j]
        simp
      simp_rw [hB0, zero_pow two_ne_zero, Finset.sum_const_zero]
      exact hξ_nn G
    · have hden_pos : 0 < ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) := by
        rw [not_and_or] at hzero
        rcases hzero with hne | ψne
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by positivity)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (div_pos (sq_pos_of_pos (norm_pos_iff.mpr ψne)) hn_pos)
      have hc2 (i : Fin n) (j : Fin p) :
          (c i j G) ^ 2 ≤ (‖fderiv ℝ h G (Matrix.single i j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single i j 1)‖ ^ 2 / (n : ℝ)) / (d G) ^ 2 := by
        dsimp [c]
        set du := fderiv ℝ h G (Matrix.single i j 1)
        set dv := (Real.sqrt n)⁻¹ • fderiv ℝ ψ G (Matrix.single i j 1)
        set u := h G
        set v := (Real.sqrt n)⁻¹ • ψ G
        have hinner : (n : ℝ)⁻¹ * ⟪ψ G, fderiv ℝ ψ G (Matrix.single i j 1)⟫_ℝ = ⟪v, dv⟫_ℝ := by
          dsimp [v, dv]
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
            ← sq, Real.sq_sqrt hn_pos.le]
        have hcs1 : |⟪u, du⟫_ℝ + ⟪v, dv⟫_ℝ| ≤ ‖u‖ * ‖du‖ + ‖v‖ * ‖dv‖ :=
          (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm u du)
            (abs_real_inner_le_norm v dv))
        have hcs2 : (‖u‖ * ‖du‖ + ‖v‖ * ‖dv‖) ^ 2 ≤
            (‖u‖ ^ 2 + ‖v‖ ^ 2) * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
          nlinarith [sq_nonneg (‖u‖ * ‖dv‖ - ‖v‖ * ‖du‖)]
        have hnum_sq : (⟪u, du⟫_ℝ + ⟪v, dv⟫_ℝ) ^ 2 ≤
            (d G) ^ 2 * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
          rw [← sq_abs (⟪u, du⟫_ℝ + ⟪v, dv⟫_ℝ)]
          have h1 := (pow_le_pow_left₀ (abs_nonneg _) hcs1 2).trans hcs2
          have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (d G) ^ 2 := by
            dsimp [u, v]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsn_pos.le), mul_pow, inv_pow,
              Real.sq_sqrt hn_pos.le, hd_sq G]
            have heq : (n : ℝ)⁻¹ * ‖ψ G‖ ^ 2 = ‖ψ G‖ ^ 2 / (n : ℝ) := by ring
            linarith [sq_nonneg δ]
          exact h1.trans (mul_le_mul_of_nonneg_right huv (by positivity))
        have hdv_sq : ‖dv‖ ^ 2 = ‖fderiv ℝ ψ G (Matrix.single i j 1)‖ ^ 2 / (n : ℝ) := by
          dsimp [dv]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsn_pos.le), mul_pow, inv_pow,
            Real.sq_sqrt hn_pos.le]
          ring
        rw [hinner, mul_pow, inv_pow, ← pow_mul, ← hdv_sq]
        have hd_ne : d G ≠ 0 := (hd_pos G).ne'
        have hd4_pos : 0 < (d G) ^ 4 := pow_pos (hd_pos G) 4
        rw [show (2 * 2 : ℕ) = 4 by norm_num, inv_mul_eq_div, div_le_div_iff₀ hd4_pos
          (sq_pos_of_pos (hd_pos G))]
        nlinarith [sq_pos_of_pos (hd_pos G)]
      have hBj (j : Fin p) : (B j G) ^ 2 ≤ ∑ i : Fin n, (c i j G) ^ 2 := by
        dsimp [B]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ c i j G)
          (fun i ↦ (f G).ofLp i)
        have hf_sq : ∑ i : Fin n, (f G).ofLp i ^ 2 ≤ 1 := by
          rw [← EuclideanSpace.real_norm_sq_eq]
          nlinarith [hf1 G, norm_nonneg (f G)]
        exact hcs.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hf_sq)
      calc ∑ j : Fin p, (B j G) ^ 2
          ≤ ∑ j : Fin p, ∑ i : Fin n, (c i j G) ^ 2 := Finset.sum_le_sum fun j _ ↦ hBj j
        _ = ∑ i : Fin n, ∑ j : Fin p, (c i j G) ^ 2 := Finset.sum_comm
        _ ≤ ∑ i : Fin n, ∑ j : Fin p,
              (‖fderiv ℝ h G (Matrix.single i j 1)‖ ^ 2 +
                ‖fderiv ℝ ψ G (Matrix.single i j 1)‖ ^ 2 / (n : ℝ)) / (d G) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hc2 i j
        _ = ((d G) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
              (‖fderiv ℝ h G (Matrix.single i j 1)‖ ^ 2 +
                ‖fderiv ℝ ψ G (Matrix.single i j 1)‖ ^ 2 / (n : ℝ)) := by
            simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
        _ ≤ ξ G := by
            dsimp [ξ]
            rw [hd_sq G]
            refine mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            exact inv_anti₀ hden_pos (by linarith [sq_nonneg δ])
  have hm_B (j : Fin p) : Measurable (B j) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hm_c : Measurable (c i j) := by
      have hm_d2 : Measurable (fun G ↦ (d G ^ 2)⁻¹) :=
        ((hh_lip.continuous.measurable.norm.pow_const 2).add
          ((hψ_lip.continuous.measurable.norm.pow_const 2).div_const _)).add
          measurable_const |>.sqrt |>.pow_const 2 |>.inv
      have hm_ih : Measurable (fun G ↦ ⟪h G, fderiv ℝ h G (Matrix.single i j 1)⟫_ℝ) :=
        Continuous.measurable continuous_inner |>.comp
          (hh_lip.continuous.measurable.prodMk (measurable_fderiv_apply_const ℝ h
            (Matrix.single i j 1)))
      have hm_iψ : Measurable (fun G ↦ ⟪ψ G, fderiv ℝ ψ G (Matrix.single i j 1)⟫_ℝ) :=
        Continuous.measurable continuous_inner |>.comp
          (hψ_lip.continuous.measurable.prodMk (measurable_fderiv_apply_const ℝ ψ
            (Matrix.single i j 1)))
      exact hm_d2.mul (hm_ih.add (measurable_const.mul hm_iψ))
    have hm_fi : Measurable (fun G ↦ (f G).ofLp i) :=
      (continuous_apply i).measurable.comp ((PiLp.continuous_ofLp 2 _).measurable.comp
        hf_lip.continuous.measurable)
    exact hm_c.mul hm_fi
  have hm_B2 : Measurable (fun G ↦ ∑ j : Fin p, (B j G) ^ 2) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (hm_B j).pow_const 2
  have hB2_int : Integrable (fun G ↦ ∑ j : Fin p, (B j G) ^ 2) (μG n p) := by
    refine hΞ_int.mono hm_B2.aestronglyMeasurable ?_
    filter_upwards [hB2_ae] with G hG
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (hξ_nn G)]
    exact hG
  have hB2_le : ∫ G, ∑ j : Fin p, (B j G) ^ 2 ∂μG n p ≤ Ξ := integral_mono_ae hB2_int hΞ_int hB2_ae
  let Iδ : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
    |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
      (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
        ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
      (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ) + δ ^ 2)
  have hIδ_eq (G : Matrix (Fin n) (Fin p) ℝ) :
      Iδ G = |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p, (A j G) ^ 2| := by
    have hpf : (p : ℝ) * ‖f G‖ ^ 2 = ((p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2) / (d G) ^ 2 := by
      dsimp [f]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos G).le),
        Real.norm_of_nonneg (inv_nonneg.mpr hsn_pos.le), mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt hn_pos.le]
      ring
    have hAs : ∑ j : Fin p, (A j G) ^ 2 =
        ((n : ℝ)⁻¹ * ∑ j : Fin p, (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2) / (d G) ^ 2 := by
      dsimp [A]
      have hterm (j : Fin p) : ((d G)⁻¹ * (Real.sqrt n)⁻¹ *
            (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
              ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i)) ^ 2 =
          ((d G) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2) := by
        rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        ring
      simp_rw [hterm, ← Finset.mul_sum, div_eq_mul_inv]
      ring
    rw [hpf, hAs, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos (hd_pos G)), hd_sq G]
  have hIδ_ae : ∀ᵐ G ∂μG n p, Iδ G ≤ Rf G + ∑ j : Fin p, (B j G) ^ 2 +
      2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) +
      2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) := by
    filter_upwards [hS_eq] with G hSG
    rw [hIδ_eq G]
    have htri : |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p, (A j G) ^ 2| ≤
        Rf G + |∑ j : Fin p, (S j G) ^ 2 - ∑ j : Fin p, (A j G) ^ 2| := by
      simpa [Rf, S] using abs_sub_le ((p : ℝ) * ‖f G‖ ^ 2) (∑ j : Fin p, (S j G) ^ 2)
        (∑ j : Fin p, (A j G) ^ 2)
    have hdiff_sq : |∑ j : Fin p, (S j G) ^ 2 - ∑ j : Fin p, (A j G) ^ 2| ≤
        2 * ∑ j : Fin p, |S j G| * |B j G| + ∑ j : Fin p, (B j G) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : Fin p) :
          |(S j G) ^ 2 - (A j G) ^ 2| ≤ 2 * (|S j G| * |B j G|) + (B j G) ^ 2 := by
        have hAj : A j G = S j G - B j G := eq_sub_of_add_eq (hSG j).symm
        rw [hAj, show (S j G) ^ 2 - (S j G - B j G) ^ 2 =
          2 * (S j G * B j G) - (B j G) ^ 2 by ring]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_two, abs_sq]
      calc ∑ j : Fin p, |(S j G) ^ 2 - (A j G) ^ 2|
          ≤ ∑ j : Fin p, (2 * (|S j G| * |B j G|) + (B j G) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 2 * ∑ j : Fin p, |S j G| * |B j G| + ∑ j : Fin p, (B j G) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs_SB : ∑ j : Fin p, |S j G| * |B j G| ≤
        Real.sqrt (∑ j : Fin p, (S j G) ^ 2) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |S j G|) (fun j ↦ |B j G|)
      simp_rw [sq_abs] at hcs
      have hrt := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrt
    have hS_bound : ∑ j : Fin p, (S j G) ^ 2 ≤ Rf G + p := by
      have h1 : ∑ j : Fin p, (S j G) ^ 2 - (p : ℝ) * ‖f G‖ ^ 2 ≤ Rf G := by
        dsimp [Rf, S]
        rw [abs_sub_comm]
        exact le_abs_self _
      have hpf : (p : ℝ) * ‖f G‖ ^ 2 ≤ p := by
        have hf_sq : ‖f G‖ ^ 2 ≤ 1 := by nlinarith [hf1 G, norm_nonneg (f G)]
        nlinarith [Nat.cast_nonneg (α := ℝ) p]
      linarith
    have hsqrt_S : Real.sqrt (∑ j : Fin p, (S j G) ^ 2) ≤ Real.sqrt (Rf G) + Real.sqrt p := by
      refine (Real.sqrt_le_sqrt hS_bound).trans ?_
      rw [Real.sqrt_le_left (by positivity), add_pow_two,
        Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [Real.sqrt_nonneg (Rf G), Real.sqrt_nonneg (p : ℝ)]
    have hB_nn : 0 ≤ Real.sqrt (∑ j : Fin p, (B j G) ^ 2) := Real.sqrt_nonneg _
    nlinarith [hcs_SB, hsqrt_S]
  have hMem_R : MemLp (fun G ↦ Real.sqrt (Rf G)) 2 (μG n p) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hL2_int.aestronglyMeasurable
    · simpa only [Rf, Real.sq_sqrt (abs_nonneg _)] using hL2_int
  have hMem_B : MemLp (fun G ↦ Real.sqrt (∑ j : Fin p, (B j G) ^ 2)) 2 (μG n p) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact hm_B2.sqrt.aestronglyMeasurable
    · simpa only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hB2_int
  have hint_RB : Integrable (fun G ↦ 2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2))
      (μG n p) := by
    simpa only [mul_assoc, Pi.mul_apply] using (hMem_R.integrable_mul hMem_B).const_mul 2
  have hint_pB : Integrable (fun G ↦ 2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2))
      (μG n p) :=
    (hMem_B.integrable one_le_two).const_mul (2 * Real.sqrt p)
  have hint_rhs : Integrable (fun G ↦ Rf G + ∑ j : Fin p, (B j G) ^ 2 +
      2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) +
      2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2)) (μG n p) :=
    ((hL2_int.add hB2_int).add hint_RB).add hint_pB
  have hint_Iδ : Integrable Iδ (μG n p) := by
    refine hint_rhs.mono (measurable_ratio_perturbed δ hh_lip.continuous
      hψ_lip.continuous).aestronglyMeasurable ?_
    filter_upwards [hIδ_ae] with G hG
    have hIδ_nn : 0 ≤ Iδ G := div_nonneg (abs_nonneg _) (by positivity)
    have hrhs_nn : 0 ≤ Rf G + ∑ j : Fin p, (B j G) ^ 2 +
        2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) +
        2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) := by
      have hr1 : 0 ≤ Rf G := abs_nonneg _
      have hb1 : 0 ≤ ∑ j : Fin p, (B j G) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    rw [Real.norm_of_nonneg hIδ_nn, Real.norm_of_nonneg hrhs_nn]
    exact hG
  have hIδ_mono : ∫ G, Iδ G ∂μG n p ≤ ∫ G, Rf G ∂μG n p + ∫ G, ∑ j : Fin p, (B j G) ^ 2 ∂μG n p +
      ∫ G, 2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p +
      ∫ G, 2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p := by
    have hmono := integral_mono_ae hint_Iδ hint_rhs hIδ_ae
    have h1 := integral_add ((hL2_int.add hB2_int).add hint_RB) hint_pB
    have h2 := integral_add (hL2_int.add hB2_int) hint_RB
    have h3 := integral_add hL2_int hB2_int
    dsimp only [Pi.add_apply] at h1 h2 h3
    linarith
  have hD_int_le : ∫ G, Rf G ∂μG n p ≤ 9 * (Real.sqrt p * Real.sqrt (1 + Ξ) + Ξ) := by
    have h1 : Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
        ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂μG n p) ≤ Real.sqrt (1 + Ξ) :=
      Real.sqrt_le_sqrt (by linarith)
    nlinarith [hL2_bd, Real.sqrt_nonneg (p : ℝ)]
  have hcs_RB : ∫ G, 2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p ≤
      2 * Real.sqrt (∫ G, Rf G ∂μG n p) * Real.sqrt Ξ := by
    have h1 : ∫ G, 2 * Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p =
        2 * ∫ G, Real.sqrt (Rf G) * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p := by
      simp_rw [mul_assoc, integral_const_mul]
    have h2 := integral_mul_le_sqrt_sq_mul_sq hMem_R hMem_B
    have hsqR : ∫ G, Real.sqrt (Rf G) ^ 2 ∂μG n p = ∫ G, Rf G ∂μG n p :=
      integral_congr_ae (ae_of_all _ fun G ↦ Real.sq_sqrt (abs_nonneg _))
    have hsqB : ∫ G, Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ^ 2 ∂μG n p =
        ∫ G, ∑ j : Fin p, (B j G) ^ 2 ∂μG n p :=
      integral_congr_ae (ae_of_all _ fun G ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hsqR, hsqB] at h2
    have hB_rt : Real.sqrt (∫ G, ∑ j : Fin p, (B j G) ^ 2 ∂μG n p) ≤ Real.sqrt Ξ :=
      Real.sqrt_le_sqrt hB2_le
    nlinarith [Real.sqrt_nonneg (∫ G, Rf G ∂μG n p), h2, hB_rt]
  have hcs_pB : ∫ G, 2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p ≤
      2 * Real.sqrt p * Real.sqrt Ξ := by
    have h1 : ∫ G, 2 * Real.sqrt p * Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p =
        2 * Real.sqrt p * ∫ G, Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p := by
      rw [integral_const_mul]
    have h2 := integral_abs_le_sqrt_sq_of_memLp hMem_B
    have h2' : ∫ G, Real.sqrt (∑ j : Fin p, (B j G) ^ 2) ∂μG n p ≤
        Real.sqrt (∫ G, ∑ j : Fin p, (B j G) ^ 2 ∂μG n p) := by
      simpa only [abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using h2
    have hB_rt : Real.sqrt (∫ G, ∑ j : Fin p, (B j G) ^ 2 ∂μG n p) ≤ Real.sqrt Ξ :=
      Real.sqrt_le_sqrt hB2_le
    rw [h1]
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  refine ⟨hint_Iδ, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfin := ratio_bound_arith hn1 (Nat.cast_nonneg p) hΞ_nn
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB2_le hD_int_le
  have hR_le : ∫ G, Rf G ∂μG n p ≤ 9 * (Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt Ξ) + Ξ) := by
    have hsqrt_np : Real.sqrt p ≤ Real.sqrt ((n : ℝ) + p) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsqrt_1Xi : Real.sqrt (1 + Ξ) ≤ 1 + Real.sqrt Ξ := by
      rw [Real.sqrt_le_left (by positivity), add_pow_two, one_pow, Real.sq_sqrt hΞ_nn]
      nlinarith [Real.sqrt_nonneg Ξ]
    have hm1 : Real.sqrt p * Real.sqrt (1 + Ξ) ≤ Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt Ξ) :=
      mul_le_mul hsqrt_np hsqrt_1Xi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  linarith [hIδ_mono, hcs_RB, hcs_pB, hfin, hR_le,
    Real.sqrt_nonneg ((n : ℝ) + p), Real.sqrt_nonneg Ξ]

/-! ### 2. Limit passage (`δ → 0+`), main ratio theorem, and soft-clipping witness -/

private lemma chiSquare_ratio_integrable_and_bound {n p : ℕ}
    {h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    {ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_lip : LocallyLipschitz h) (hψ_lip : LocallyLipschitz ψ)
    (hΞ_int : Integrable (fun G ↦
      (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))) (μG n p)) :
    Integrable (fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))) (μG n p) ∧
      ∫ G, |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
          (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ)) ∂μG n p ≤
        20 * (Real.sqrt ((n : ℝ) + p) *
            (1 + Real.sqrt (∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ *
              ∑ k : Fin n, ∑ j : Fin p,
                (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                  ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) ∂μG n p)) +
          ∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
            (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
              ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) ∂μG n p) := by
  by_cases hn : n = 0
  · subst hn
    have hzero (G : Matrix (Fin 0) (Fin p) ℝ) :
        |(p : ℝ) / ((0 : ℕ) : ℝ) * ‖ψ G‖ ^ 2 - ((0 : ℕ) : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ G, WithLp.toLp 2 (fun i : Fin 0 ↦ G i j)⟫_ℝ -
            ∑ i : Fin 0, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
          (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / ((0 : ℕ) : ℝ)) = 0 := by
      simp
    refine ⟨(integrable_zero _ _ _).congr (ae_of_all _ fun G ↦ (hzero G).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ hzero), integral_zero]
    have hΞ_nn : 0 ≤ ∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / ((0 : ℕ) : ℝ))⁻¹ * ∑ k : Fin 0, ∑ j : Fin p,
        (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / ((0 : ℕ) : ℝ)) ∂μG 0 p :=
      integral_nonneg fun G ↦ by simp
    positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_rpos : (0 : ℝ) < n := by exact_mod_cast hn_pos
    let num : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
      |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
        (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2|
    let den : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦ ‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ)
    let Rlim : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦ num G / den G
    let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let Rk : ℕ → Matrix (Fin n) (Fin p) ℝ → ℝ := fun k G ↦ num G / (den G + (δ k) ^ 2)
    set Ξ : ℝ := ∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
      (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
        ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) ∂μG n p
    set B := 18 * (Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt Ξ) + Ξ)
    have hΞ_nn : 0 ≤ Ξ := integral_nonneg fun G ↦ mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hB_nn : 0 ≤ B := by positivity
    have hstep (k : ℕ) : Integrable (Rk k) (μG n p) ∧ ∫ G, Rk k G ∂μG n p ≤ B :=
      chiSquare_ratio_delta_bound hn_pos (by dsimp [δ]; positivity) hh_lip hψ_lip hΞ_int
    let gk : ℕ → Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞ := fun k G ↦ ENNReal.ofReal (Rk k G)
    let gInf : Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞ := fun G ↦ ENNReal.ofReal (Rlim G)
    have hgk_meas (k : ℕ) : AEMeasurable (gk k) (μG n p) :=
      ((measurable_ratio_perturbed (δ k) hh_lip.continuous
        hψ_lip.continuous).ennreal_ofReal).aemeasurable
    have hgk_mono : ∀ᵐ G ∂μG n p, Monotone fun k ↦ gk k G := by
      refine ae_of_all _ fun G a b hab ↦ ENNReal.ofReal_le_ofReal ?_
      have hnum_nn : 0 ≤ num G := abs_nonneg _
      have hda_pos : 0 < den G + (δ b) ^ 2 := by dsimp [den, δ]; positivity
      have hδ_le : δ b ≤ δ a := by
        dsimp [δ]
        exact inv_anti₀ (by positivity) (by gcongr)
      have hden_le : den G + (δ b) ^ 2 ≤ den G + (δ a) ^ 2 := by
        have h1 : (δ b) ^ 2 ≤ (δ a) ^ 2 :=
          pow_le_pow_left₀ (by dsimp [δ]; positivity) hδ_le 2
        linarith
      exact div_le_div_of_nonneg_left hnum_nn hda_pos hden_le
    have h_ae_zero : ∀ᵐ G ∂μG n p,
        (h G = 0 → ∀ (r : Fin n) (j : Fin p), fderiv ℝ h G (Matrix.single r j 1) = 0) ∧
        (ψ G = 0 → ∀ (r : Fin n) (j : Fin p), fderiv ℝ ψ G (Matrix.single r j 1) = 0) :=
      (ae_fderiv_zero_of_eq_zero hh_lip.continuous).and
        (ae_fderiv_zero_of_eq_zero hψ_lip.continuous)
    have hgk_tendsto : ∀ᵐ G ∂μG n p, Tendsto (fun k ↦ gk k G) atTop (𝓝 (gInf G)) := by
      filter_upwards [h_ae_zero] with G ⟨_, hψ0⟩
      by_cases hden0 : den G = 0
      · have h_parts : ‖h G‖ ^ 2 = 0 ∧ ‖ψ G‖ ^ 2 / (n : ℝ) = 0 := by
          have ha : 0 ≤ ‖h G‖ ^ 2 := sq_nonneg _
          have hb : 0 ≤ ‖ψ G‖ ^ 2 / (n : ℝ) := by positivity
          exact ⟨by linarith, by linarith⟩
        have hψG : ψ G = 0 := by
          have : ‖ψ G‖ ^ 2 = 0 := by
            have := congrArg (· * (n : ℝ)) h_parts.2
            simpa [hn_rpos.ne'] using this
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hnum0 : num G = 0 := by
          dsimp [num]
          have hfd0 (i : Fin n) (j : Fin p) :
              (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i = 0 := by
            rw [hψ0 hψG i j]; simp
          simp [hψG, hfd0]
        simp [gk, gInf, Rk, Rlim, hnum0]
      · have hden_pos : 0 < den G :=
          lt_of_le_of_ne (by dsimp [den]; positivity) (Ne.symm hden0)
        have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hden_tend : Tendsto (fun k ↦ den G + (δ k) ^ 2) atTop (𝓝 (den G)) := by
          simpa using tendsto_const_nhds.add (hδ_tend.pow 2)
        have hR_tend : Tendsto (fun k ↦ Rk k G) atTop (𝓝 (Rlim G)) :=
          tendsto_const_nhds.div hden_tend hden_pos.ne'
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_tend
    have hlint := lintegral_tendsto_of_tendsto_of_monotone hgk_meas hgk_mono hgk_tendsto
    have hlint_le : ∫⁻ G, gInf G ∂μG n p ≤ ENNReal.ofReal B := by
      refine le_of_tendsto hlint (Eventually.of_forall fun k ↦ ?_)
      have hof : ∫⁻ G, gk k G ∂μG n p = ENNReal.ofReal (∫ G, Rk k G ∂μG n p) :=
        (ofReal_integral_eq_lintegral_ofReal (hstep k).1
          (ae_of_all _ fun G ↦ div_nonneg (abs_nonneg _) (by dsimp [den, δ]; positivity))).symm
      rw [hof]
      exact ENNReal.ofReal_le_ofReal (hstep k).2
    have hRlim_meas : Measurable Rlim :=
      measurable_ratio_integrand hh_lip.continuous hψ_lip.continuous
    have hRlim_nn (G : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ Rlim G :=
      div_nonneg (abs_nonneg _) (by dsimp [den]; positivity)
    have hfin : HasFiniteIntegral Rlim (μG n p) := by
      rw [hasFiniteIntegral_def]
      have heq : (fun G ↦ ‖Rlim G‖ₑ) = gInf := by
        funext G
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hRlim_nn G)]
      rw [heq]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    have hint : Integrable Rlim (μG n p) := ⟨hRlim_meas.aestronglyMeasurable, hfin⟩
    have hint_le : ∫ G, Rlim G ∂μG n p ≤ 20 * (Real.sqrt ((n : ℝ) + p) *
        (1 + Real.sqrt Ξ) + Ξ) := by
      have hof : ENNReal.ofReal (∫ G, Rlim G ∂μG n p) = ∫⁻ G, gInf G ∂μG n p :=
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hRlim_nn)
      have hB_le : ∫ G, Rlim G ∂μG n p ≤ B :=
        (ENNReal.ofReal_le_ofReal_iff hB_nn).mp (hof ▸ hlint_le)
      have hS_nn : 0 ≤ Real.sqrt ((n : ℝ) + p) * (1 + Real.sqrt Ξ) + Ξ := by positivity
      linarith
    exact ⟨hint, hint_le⟩

/-- Integrability of the scale-free ratio Gaussian chi-square residual for pairs of locally
Lipschitz matrix maps under `stdGaussianMatrix n p`. -/
theorem integrable_chiSquare_moment_ratio {n p : ℕ}
    {h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    {ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_lip : LocallyLipschitz h) (hψ_lip : LocallyLipschitz ψ)
    (hΞ_int : Integrable (fun G ↦
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
          (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)))
      (TauCeti.Probability.stdGaussianMatrix n p)) :
    Integrable (fun G ↦
        |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
          (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ)))
      (TauCeti.Probability.stdGaussianMatrix n p) :=
  (chiSquare_ratio_integrable_and_bound hh_lip hψ_lip hΞ_int).1

/-- **Scale-free ratio Gaussian chi-square moment inequality (Bellec & Shen 2022 / Bellec 2023,
Theorem 7.4).**
For any locally Lipschitz `h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)` and
`ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)` with `μ`-integrable normalized gradient
energy `Ξ := 𝔼[(‖h‖² + ‖ψ‖²/n)⁻¹ ∑_{k,j} (‖∂_{kj} h‖² + ‖∂_{kj} ψ‖²/n)]`,
`𝔼[|(p/n)‖ψ‖² - n⁻¹ ∑_j (⟨ψ, G_{·,j}⟩ - ∑_i ∂_{ij} ψ_i)²| / (‖h‖² + ‖ψ‖²/n)] ≤
  20 * (√(n + p) * (1 + √Ξ) + Ξ)`. -/
theorem chiSquare_moment_bound_ratio {n p : ℕ}
    {h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    {ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_lip : LocallyLipschitz h) (hψ_lip : LocallyLipschitz ψ)
    (hΞ_int : Integrable (fun G ↦
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
          (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)))
      (TauCeti.Probability.stdGaussianMatrix n p)) :
    ∫ G, |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
          (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))
        ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
      20 * (Real.sqrt ((n : ℝ) + p) *
          (1 + Real.sqrt (∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ *
            ∑ k : Fin n, ∑ j : Fin p,
              (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
            ∂(TauCeti.Probability.stdGaussianMatrix n p))) +
        ∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
          (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
          ∂(TauCeti.Probability.stdGaussianMatrix n p)) :=
  (chiSquare_ratio_integrable_and_bound hh_lip hψ_lip hΞ_int).2

/-- Non-degenerate witness for `chiSquare_moment_bound_ratio`: taking a constant unit-norm vector
`h` and the coordinatewise soft-clipping score `ψ` on the first column of `G` yields locally
Lipschitz maps with finite gradient-energy integral `Ξ` and satisfies both
`integrable_chiSquare_moment_ratio` and `chiSquare_moment_bound_ratio`. -/
theorem chiSquare_moment_bound_ratio_softClip_witness (n p : ℕ) (hp : 0 < p) :
    let h : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p) :=
      fun _ ↦ WithLp.toLp 2 (Pi.single ⟨0, hp⟩ (1 : ℝ))
    let ψ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) :=
      fun G ↦ WithLp.toLp 2 fun i : Fin n ↦ max (-1 : ℝ) (min 1 (G i ⟨0, hp⟩))
    LocallyLipschitz h ∧ LocallyLipschitz ψ ∧
      Integrable (fun G ↦
        (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
          (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)))
        (TauCeti.Probability.stdGaussianMatrix n p) ∧
      Integrable (fun G ↦
        |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
          (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
            ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
          (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ)))
        (TauCeti.Probability.stdGaussianMatrix n p) ∧
      ∫ G, |(p : ℝ) / (n : ℝ) * ‖ψ G‖ ^ 2 - (n : ℝ)⁻¹ * ∑ j : Fin p,
            (⟪ψ G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
              ∑ i : Fin n, (fderiv ℝ ψ G (Matrix.single i j 1)).ofLp i) ^ 2| /
            (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))
          ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
        20 * (Real.sqrt ((n : ℝ) + p) *
            (1 + Real.sqrt (∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ *
              ∑ k : Fin n, ∑ j : Fin p,
                (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                  ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
              ∂(TauCeti.Probability.stdGaussianMatrix n p))) +
          ∫ G, (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
            (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
              ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
            ∂(TauCeti.Probability.stdGaussianMatrix n p)) := by
  intro h ψ
  have hh_lip : LocallyLipschitz h := (LipschitzWith.const _).locallyLipschitz
  have hclip_lip : LipschitzWith 1 (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
  have hψ_lip1 : LipschitzWith 1 ψ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro A B
    rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, ← (matToEuc n p).norm_map (A - B),
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    calc ∑ i : Fin n, ((ψ A - ψ B).ofLp i) ^ 2
        ≤ ∑ i : Fin n, (A i ⟨0, hp⟩ - B i ⟨0, hp⟩) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ((ψ A).ofLp i - (ψ B).ofLp i) ^ 2 ≤ _
          dsimp [ψ]
          have h1 := hclip_lip.dist_le_mul (A i ⟨0, hp⟩) (B i ⟨0, hp⟩)
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
          rw [← sq_abs (max (-1 : ℝ) (min 1 (A i ⟨0, hp⟩)) - max (-1 : ℝ) (min 1 (B i ⟨0, hp⟩))),
            ← sq_abs (A i ⟨0, hp⟩ - B i ⟨0, hp⟩)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ ∑ i : Fin n, ∑ j : Fin p, ((A - B) i j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (fun j _ ↦ sq_nonneg ((A - B) i j)) (Finset.mem_univ (⟨0, hp⟩ : Fin p))
      _ = ∑ i : Fin n, ∑ j : Fin p, ((matToEuc n p (A - B)).ofLp (i, j)) ^ 2 := by simp [matToEuc]
  have hψ_lip : LocallyLipschitz ψ := hψ_lip1.locallyLipschitz
  have hh_norm (G : Matrix (Fin n) (Fin p) ℝ) : ‖h G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    dsimp [h]
    simp [Pi.single_apply]
  have hsingle_norm (k : Fin n) (j : Fin p) : ‖Matrix.single k j (1 : ℝ)‖ ≤ 1 := by
    rw [← (matToEuc n p).norm_map, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    have hite (i : Fin n) (r : Fin p) :
        ((matToEuc n p (Matrix.single k j (1 : ℝ))).ofLp (i, r)) ^ 2 =
          if k = i then if j = r then 1 else 0 else 0 := by
      change (Matrix.single k j (1 : ℝ) i r) ^ 2 = _
      rw [Matrix.single_apply]
      split_ifs <;> simp_all
    simp_rw [hite]
    simp
  have hΞ_int : Integrable (fun G ↦
      (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
        (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
          ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))) (μG n p) := by
    refine Integrable.of_bound ?_ ((n : ℝ) * (p : ℝ)) (ae_of_all _ fun G ↦ ?_)
    · have hm_den : Measurable (fun G ↦ (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹) :=
        ((hh_lip.continuous.measurable.norm.pow_const 2).add
          ((hψ_lip.continuous.measurable.norm.pow_const 2).div_const _)).inv
      have hm_sum : Measurable (fun G ↦ ∑ k : Fin n, ∑ j : Fin p,
          (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))) :=
        Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_fderiv_apply_const ℝ h (Matrix.single k j 1)).norm.pow_const 2).add
            (((measurable_fderiv_apply_const ℝ ψ
              (Matrix.single k j 1)).norm.pow_const 2).div_const _)
      exact (hm_den.mul hm_sum).aestronglyMeasurable
    · have hinv_le : (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ ≤ 1 := by
        rw [hh_norm G]
        exact inv_le_one_of_one_le₀ (by linarith [show 0 ≤ ‖ψ G‖ ^ 2 / (n : ℝ) by positivity])
      have hfd_h (k : Fin n) (j : Fin p) : fderiv ℝ h G (Matrix.single k j 1) = 0 := by
        simp [h]
      have hfd_ψ (k : Fin n) (j : Fin p) :
          ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ≤ 1 :=
        ((fderiv ℝ ψ G).le_opNorm _).trans
          ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hψ_lip1) (hsingle_norm k j)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have hnn : 0 ≤ (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
          (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
            ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      rw [Real.norm_of_nonneg hnn]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hsum_le : ∑ k : Fin n, ∑ j : Fin p,
            (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
              ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ)) ≤ (n : ℝ) * (p : ℝ) := by
          calc ∑ k : Fin n, ∑ j : Fin p,
                (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                  ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
              ≤ ∑ _ : Fin n, ∑ _ : Fin p, (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                rw [hfd_h k j, norm_zero, zero_pow two_ne_zero, zero_add]
                have h1 : ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 ≤ 1 :=
                  pow_le_one₀ (norm_nonneg _) (hfd_ψ k j)
                exact div_le_one_of_le₀ (h1.trans hn_ge1) (by positivity)
            _ = (n : ℝ) * (p : ℝ) := by simp
        calc (‖h G‖ ^ 2 + ‖ψ G‖ ^ 2 / (n : ℝ))⁻¹ * ∑ k : Fin n, ∑ j : Fin p,
              (‖fderiv ℝ h G (Matrix.single k j 1)‖ ^ 2 +
                ‖fderiv ℝ ψ G (Matrix.single k j 1)‖ ^ 2 / (n : ℝ))
            ≤ 1 * ((n : ℝ) * (p : ℝ)) :=
              mul_le_mul hinv_le hsum_le
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one
          _ = (n : ℝ) * (p : ℝ) := one_mul _
  exact ⟨hh_lip, hψ_lip, hΞ_int,
    integrable_chiSquare_moment_ratio hh_lip hψ_lip hΞ_int,
    chiSquare_moment_bound_ratio hh_lip hψ_lip hΞ_int⟩

end RatioChiSquare

end ProbabilityTheory
