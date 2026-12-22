/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergZeta.Defs
public import PaperLib.NumberTheory.LSeries.SelbergZeta.ResolventOperator
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Injectivity of the Automorphic Resolvent Operator

For a cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`, this module proves that the compact
self-adjoint automorphic resolvent operator `resolventOp Γ (by norm_num : (1 : ℝ) < 2)` on
`L²(dirichletMeasure Γ)` has trivial kernel (`ker_resolventOp_eq_bot`).

## Proof outline

1. By the Hilbert resolvent identity (`resolventOp_sub_resolventOp`), any `f` in the kernel of
   `R_2` lies in the kernel of `R_s` for all `s > 1`.
2. For any smooth compactly supported test function `φ : ℝ × ℝ → ℝ` with
   `tsupport φ ⊆ ℝ × (0, ∞)`, form its Poincaré sum `Φ(z) = ∑' γ : Γ, φ(γ • z)`. By proper
   discontinuity, `Φ` is continuous, bounded, and `Γ`-invariant.
3. By the `s → ∞` approximate-identity localization (`tendsto_integral_greenKernel_outside_ball`)
   and dominated convergence on the finite measure space `dirichletMeasure Γ`,
   `⟪f, Φ_Lp⟫_ℂ = lim_{s → ∞} s(s - 1) ⟪R_s f, Φ_Lp⟫_ℂ = 0`.
4. Unfolding `⟪f, Φ_Lp⟫_ℂ = 0` against the measurable `Γ`-invariant extension of `conj ∘ f` on
   `ℍ` and applying `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on `ℝ × (0, ∞)` shows
   `f = 0` almost everywhere on `dirichletDomain Γ I`, hence `f = 0` in `L²(dirichletMeasure Γ)`.

## Main results

- `PaperLib.NumberTheory.SelbergZeta.ker_resolventOp_eq_bot`

## References

- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), Chapters 4 and 10, DOI `10.1090/gsm/053`.
- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 1.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane TauCeti TauCeti.Fuchsian
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Pointwise Real

namespace PaperLib.NumberTheory.SelbergZeta

private theorem continuousOn_upperHalfPlaneOfProd :
    ContinuousOn upperHalfPlaneOfProd (univ ×ˢ Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (UpperHalfPlane.coe ∘ upperHalfPlaneOfProd) (univ ×ˢ Ioi (0 : ℝ)) := by
    have heq : EqOn (UpperHalfPlane.coe ∘ upperHalfPlaneOfProd)
        (fun p : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm p) (univ ×ˢ Ioi (0 : ℝ)) := fun p hp ↦ by
      apply Complex.ext
      · change (upperHalfPlaneOfProd p).re = p.1
        exact upperHalfPlaneOfProd_re hp.2
      · change (upperHalfPlaneOfProd p).im = p.2
        exact upperHalfPlaneOfProd_im hp.2
    exact Complex.equivRealProdCLM.symm.continuous.continuousOn.congr heq
  rw [continuousOn_iff_continuous_domRestrict] at h1 ⊢
  exact continuous_induced_rng.2 h1

private theorem resolventFun_eq_integral_greenKernel_of_invariant
    (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s)
    {Φ : ℍ → ℂ} (hΦ_meas : Measurable Φ) {C : ℝ} (_hC : 0 ≤ C) (hΦ_bd : ∀ z, ‖Φ z‖ ≤ C)
    (hΦ_inv : ∀ (γ : Γ) (z : ℍ), Φ (γ • z) = Φ z)
    {Φ_Lp : Lp ℂ 2 (dirichletMeasure Γ)}
    (hΦ_ae : Φ_Lp =ᵐ[dirichletMeasure Γ] Φ) (z : ℍ) :
    resolventFun Γ s Φ_Lp z = ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * Φ w := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hfd := isFundamentalDomain_dirichletDomain_I Γ
  have h1 : resolventFun Γ s Φ_Lp z =
      ∫ ζ in dirichletDomain Γ UpperHalfPlane.I, (automorphicKernel Γ s z ζ : ℂ) * Φ ζ := by
    rw [resolventFun_def, ← dirichletMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_ae] with ζ hζ
    rw [hζ]
  rw [h1]
  have hker_sum : ∀ ζ : ℍ,
      (automorphicKernel Γ s z ζ : ℂ) * Φ ζ =
        ∑' γ : Γ, (greenKernel s (dist z (γ • ζ)) : ℂ) * Φ (γ • ζ) := by
    intro ζ
    rw [automorphicKernel_def, Complex.ofReal_tsum, ← tsum_mul_right]
    exact tsum_congr fun γ ↦ by rw [hΦ_inv γ ζ]
  simp_rw [hker_sum]
  have hterm_meas : ∀ γ : Γ,
      AEStronglyMeasurable (fun ζ : ℍ ↦ (greenKernel s (dist z (γ • ζ)) : ℂ) * Φ (γ • ζ))
        (dirichletMeasure Γ) := fun γ ↦ by
    have hm1 : Measurable fun ζ : ℍ ↦ (greenKernel s (dist z (γ • ζ)) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_greenKernel hs0).comp
          (measurable_const.dist (continuous_const_smul γ).measurable))
    exact (hm1.mul (hΦ_meas.comp (continuous_const_smul γ).measurable)).aestronglyMeasurable
  have hfin : ∑' γ : Γ,
      ∫⁻ ζ, ‖(greenKernel s (dist z (γ • ζ)) : ℂ) * Φ (γ • ζ)‖ₑ
        ∂(dirichletMeasure Γ) ≠ ∞ := by
    have hle : ∀ γ : Γ,
        ∫⁻ ζ, ‖(greenKernel s (dist z (γ • ζ)) : ℂ) * Φ (γ • ζ)‖ₑ ∂(dirichletMeasure Γ) ≤
          ENNReal.ofReal C *
            ∫⁻ ζ in dirichletDomain Γ UpperHalfPlane.I,
              ENNReal.ofReal (greenKernel s (dist z (γ • ζ))) := by
      intro γ
      have hmeas_g : Measurable fun ζ : ℍ ↦ ENNReal.ofReal (greenKernel s (dist z (γ • ζ))) :=
        ((measurable_greenKernel hs0).comp
          (measurable_const.dist (continuous_const_smul γ).measurable)).ennreal_ofReal
      rw [dirichletMeasure_def, ← lintegral_const_mul (ENNReal.ofReal C) hmeas_g]
      refine lintegral_mono fun ζ ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (greenKernel_nonneg hs0), mul_comm]
      exact mul_le_mul_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hΦ_bd _)) _
    have hsum_le : ∑' γ : Γ,
        ∫⁻ ζ, ‖(greenKernel s (dist z (γ • ζ)) : ℂ) * Φ (γ • ζ)‖ₑ ∂(dirichletMeasure Γ) ≤
      ∑' γ : Γ, ENNReal.ofReal C *
        ∫⁻ ζ in dirichletDomain Γ UpperHalfPlane.I,
          ENNReal.ofReal (greenKernel s (dist z (γ • ζ))) :=
      tsum_le_tsum hle
    rw [ENNReal.tsum_mul_left,
      ← hfd.lintegral_eq_tsum'' (fun w ↦ ENNReal.ofReal (greenKernel s (dist z w)))] at hsum_le
    refine ne_top_of_le_ne_top ?_ hsum_le
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hint := integrable_greenKernel_dist hs z
    have hlt := hint.2
    rw [hasFiniteIntegral_iff_eNorm] at hlt
    refine (lt_of_eq_of_lt ?_ hlt).ne
    refine lintegral_congr fun w ↦ ?_
    rw [Real.eNorm_eq_ofReal (greenKernel_nonneg hs0)]
  rw [← dirichletMeasure_def, integral_tsum hterm_meas hfin]
  have hint_tot : Integrable (fun w : ℍ ↦ (greenKernel s (dist z w) : ℂ) * Φ w) volume := by
    refine Integrable.mono' ((integrable_greenKernel_dist hs z).const_mul C) ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
        ((measurable_greenKernel hs0).comp (measurable_const.dist measurable_id))).mul
        hΦ_meas).aestronglyMeasurable
    · refine .of_forall fun w ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenKernel_nonneg hs0), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΦ_bd w) (greenKernel_nonneg hs0)
  simp_rw [dirichletMeasure_def]
  exact (hfd.integral_eq_tsum'' (fun w ↦ (greenKernel s (dist z w) : ℂ) * Φ w) hint_tot).symm

private theorem tendsto_resolventFun_of_invariant
    (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {Φ : ℍ → ℂ} (hΦ_cont : Continuous Φ) {C : ℝ} (hC : 0 ≤ C) (hΦ_bd : ∀ z, ‖Φ z‖ ≤ C)
    (hΦ_inv : ∀ (γ : Γ) (z : ℍ), Φ (γ • z) = Φ z)
    {Φ_Lp : Lp ℂ 2 (dirichletMeasure Γ)}
    (hΦ_ae : Φ_Lp =ᵐ[dirichletMeasure Γ] Φ) (z : ℍ) :
    Tendsto (fun s : ℝ ↦ ((s * (s - 1) : ℝ) : ℂ) * resolventFun Γ s Φ_Lp z) atTop (𝓝 (Φ z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ :=
    Metric.continuousAt_iff.1 hΦ_cont.continuousAt (ε / 2) (half_pos hε)
  have hloc := tendsto_integral_greenKernel_outside_ball hδ z
  have htail : ∀ᶠ s : ℝ in atTop,
      2 * (C + 1) * (s * (s - 1) * ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w)) <
        ε / 2 := by
    have hmul := hloc.const_mul (2 * (C + 1))
    rw [mul_zero] at hmul
    exact (tendsto_order.1 hmul).2 (ε / 2) (half_pos hε)
  rw [eventually_atTop] at htail
  obtain ⟨S₀, hS₀⟩ := htail
  refine ⟨max S₀ 2, fun s hs_ge ↦ ?_⟩
  have hs : 1 < s := by linarith [le_max_right S₀ 2]
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hs1 : 0 < s * (s - 1) := by nlinarith
  have hS : S₀ ≤ s := le_trans (le_max_left S₀ 2) hs_ge
  rw [dist_eq_norm,
    resolventFun_eq_integral_greenKernel_of_invariant Γ hs hΦ_cont.measurable hC hΦ_bd hΦ_inv
      hΦ_ae z]
  have hmass : ((s * (s - 1) : ℝ) : ℂ) * ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) = 1 := by
    rw [integral_complex_ofReal, integral_greenKernel_dist hs z, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hs1.ne', Complex.ofReal_one]
  have hint1 : Integrable (fun w : ℍ ↦ (greenKernel s (dist z w) : ℂ) * Φ w) volume := by
    refine Integrable.mono' ((integrable_greenKernel_dist hs z).const_mul C)
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_greenKernel hs0).comp (measurable_const.dist measurable_id))).mul
        hΦ_cont.measurable).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenKernel_nonneg hs0), mul_comm]
    exact mul_le_mul_of_nonneg_right (hΦ_bd w) (greenKernel_nonneg hs0)
  have hint2 : Integrable (fun w : ℍ ↦ (greenKernel s (dist z w) : ℂ) * Φ z) volume :=
    (integrable_greenKernel_dist hs z).ofReal.mul_const (Φ z)
  have hsub : (((s * (s - 1) : ℝ) : ℂ) * ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * Φ w) - Φ z =
      ((s * (s - 1) : ℝ) : ℂ) * ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * (Φ w - Φ z) := by
    calc
      (((s * (s - 1) : ℝ) : ℂ) * ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * Φ w) - Φ z
          = (((s * (s - 1) : ℝ) : ℂ) * ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * Φ w) -
              (((s * (s - 1) : ℝ) : ℂ) * ∫ w : ℍ, (greenKernel s (dist z w) : ℂ)) * Φ z := by
            rw [hmass, one_mul]
      _ = ((s * (s - 1) : ℝ) : ℂ) *
            ((∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * Φ w) -
              (∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * Φ z)) := by
            rw [integral_mul_const]; ring
      _ = ((s * (s - 1) : ℝ) : ℂ) *
            ∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * (Φ w - Φ z) := by
            rw [← integral_sub hint1 hint2]
            congr 1
            exact integral_congr_ae (.of_forall fun w ↦ by ring)
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1.le]
  have hnorm_le : ‖∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * (Φ w - Φ z)‖ ≤
      ∫ w : ℍ, greenKernel s (dist z w) * ‖Φ w - Φ z‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenKernel_nonneg hs0)]
  have hint_abs : Integrable (fun w : ℍ ↦ greenKernel s (dist z w) * ‖Φ w - Φ z‖) volume := by
    refine Integrable.mono' ((integrable_greenKernel_dist hs z).mul_const (2 * C))
      (((measurable_greenKernel hs0).comp (measurable_const.dist measurable_id)).mul
        (hΦ_cont.sub continuous_const).norm.measurable).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg hs0) (norm_nonneg _))]
    have htri : ‖Φ w - Φ z‖ ≤ 2 * C := by
      calc ‖Φ w - Φ z‖ ≤ ‖Φ w‖ + ‖Φ z‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hΦ_bd w) (hΦ_bd z)
        _ = 2 * C := by ring
    exact mul_le_mul_of_nonneg_left htri (greenKernel_nonneg hs0)
  have hsplit : ∫ w : ℍ, greenKernel s (dist z w) * ‖Φ w - Φ z‖ =
      (∫ w in Metric.ball z δ, greenKernel s (dist z w) * ‖Φ w - Φ z‖) +
      (∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w) * ‖Φ w - Φ z‖) := by
    rw [← integral_add_compl measurableSet_ball hint_abs]
  have hball : ∫ w in Metric.ball z δ, greenKernel s (dist z w) * ‖Φ w - Φ z‖ ≤
      (ε / 2) * ∫ w : ℍ, greenKernel s (dist z w) := by
    have h1 : ∫ w in Metric.ball z δ, greenKernel s (dist z w) * ‖Φ w - Φ z‖ ≤
        ∫ w in Metric.ball z δ, greenKernel s (dist z w) * (ε / 2) := by
      refine setIntegral_mono_on hint_abs.integrableOn
        ((integrable_greenKernel_dist hs z).mul_const (ε / 2)).integrableOn
        measurableSet_ball fun w hw ↦ ?_
      have hdw : dist w z < δ := by simpa [Metric.mem_ball] using hw
      have hne := hδ_cont hdw
      rw [dist_eq_norm] at hne
      exact mul_le_mul_of_nonneg_left hne.le (greenKernel_nonneg hs0)
    have h2 : ∫ w in Metric.ball z δ, greenKernel s (dist z w) * (ε / 2) ≤
        (ε / 2) * ∫ w : ℍ, greenKernel s (dist z w) := by
      rw [mul_comm, ← integral_mul_const]
      exact setIntegral_le_integral ((integrable_greenKernel_dist hs z).mul_const (ε / 2))
        (.of_forall fun _ ↦ mul_nonneg (greenKernel_nonneg hs0) (half_pos hε).le)
    exact h1.trans h2
  have hcompl : ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w) * ‖Φ w - Φ z‖ ≤
      2 * (C + 1) * ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_abs.integrableOn
      ((integrable_greenKernel_dist hs z).const_mul (2 * (C + 1))).integrableOn
      measurableSet_ball.compl fun w _ ↦ ?_
    have htri : ‖Φ w - Φ z‖ ≤ 2 * (C + 1) := by
      calc ‖Φ w - Φ z‖ ≤ ‖Φ w‖ + ‖Φ z‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hΦ_bd w) (hΦ_bd z)
        _ ≤ 2 * (C + 1) := by linarith
    rw [mul_comm (2 * (C + 1))]
    exact mul_le_mul_of_nonneg_left htri (greenKernel_nonneg hs0)
  calc
    s * (s - 1) * ‖∫ w : ℍ, (greenKernel s (dist z w) : ℂ) * (Φ w - Φ z)‖
        ≤ s * (s - 1) * ∫ w : ℍ, greenKernel s (dist z w) * ‖Φ w - Φ z‖ :=
          mul_le_mul_of_nonneg_left hnorm_le hs1.le
    _ = s * (s - 1) * ((∫ w in Metric.ball z δ, greenKernel s (dist z w) * ‖Φ w - Φ z‖) +
          (∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w) * ‖Φ w - Φ z‖)) := by
          rw [hsplit]
    _ ≤ s * (s - 1) * (((ε / 2) * ∫ w : ℍ, greenKernel s (dist z w)) +
          2 * (C + 1) * ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w)) :=
          mul_le_mul_of_nonneg_left (add_le_add hball hcompl) hs1.le
    _ = ε / 2 + 2 * (C + 1) * (s * (s - 1) *
          ∫ w in (Metric.ball z δ)ᶜ, greenKernel s (dist z w)) := by
          rw [integral_greenKernel_dist hs z]
          have hne : s * (s - 1) ≠ 0 := hs1.ne'
          field_simp [hne]
    _ < ε / 2 + ε / 2 := by linarith [hS₀ s hS]
    _ = ε := add_halves ε

/-- **Injectivity of the automorphic resolvent** `resolventOp Γ (by norm_num : (1 : ℝ) < 2)` on
`L²(dirichletMeasure Γ)`. -/
theorem ker_resolventOp_eq_bot (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    LinearMap.ker
      (resolventOp Γ (by norm_num : (1 : ℝ) < 2) :
        Lp ℂ 2 (dirichletMeasure Γ) →ₗ[ℂ] Lp ℂ 2 (dirichletMeasure Γ)) = ⊥ := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  change resolventOp Γ h2 f = 0 at hf
  have hRs_zero : ∀ {s : ℝ} (hs : 1 < s), resolventOp Γ hs f = 0 := by
    intro s hs
    have hid := congrArg (fun T ↦ T f) (resolventOp_sub_resolventOp Γ hs h2)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hf, sub_zero, map_zero, smul_zero] at hid
    exact hid
  have hfd := isFundamentalDomain_dirichletDomain_I Γ
  have hF_comp : IsCompact (dirichletDomain Γ UpperHalfPlane.I) := isCompact_dirichletDomain_I Γ
  have hF_meas : MeasurableSet (dirichletDomain Γ UpperHalfPlane.I) :=
    hF_comp.isClosed.measurableSet
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat Γ
  let A : Γ → Set ℍ := fun γ ↦
    (γ • dirichletDomain Γ UpperHalfPlane.I) \
      ⋃ (δ : Γ) (_ : ι δ < ι γ), (δ • dirichletDomain Γ UpperHalfPlane.I)
  have hA_meas : ∀ γ : Γ, MeasurableSet (A γ) := fun γ ↦
    (hF_meas.const_smul γ).diff
      (MeasurableSet.iUnion fun δ ↦ MeasurableSet.iUnion fun _ ↦ hF_meas.const_smul δ)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro γ₁ γ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hlt : ι γ₁ < ι γ₂ ∨ ι γ₂ < ι γ₁ := lt_or_gt_of_ne (fun h ↦ hne (hι h))
    rcases hlt with h | h
    · exact hx2.2 (Set.mem_iUnion₂.2 ⟨γ₁, h, hx1.1⟩)
    · exact hx1.2 (Set.mem_iUnion₂.2 ⟨γ₂, h, hx2.1⟩)
  have hA_ae : ∀ γ : Γ, A γ =ᵐ[volume] γ • dirichletDomain Γ UpperHalfPlane.I := by
    intro γ
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.2 Set.sdiff_subset, measure_empty]
    · have hsub : (γ • dirichletDomain Γ UpperHalfPlane.I) \ A γ ⊆
          ⋃ (δ : Γ) (_ : δ ≠ γ),
            (γ • dirichletDomain Γ UpperHalfPlane.I) ∩
              (δ • dirichletDomain Γ UpperHalfPlane.I) := by
        intro x hx
        have hxU : x ∈ ⋃ (δ : Γ) (_ : ι δ < ι γ), δ • dirichletDomain Γ UpperHalfPlane.I := by
          by_contra hnot
          exact hx.2 ⟨hx.1, hnot⟩
        rcases Set.mem_iUnion₂.1 hxU with ⟨δ, hδlt, hxδ⟩
        have hne : δ ≠ γ := fun h ↦ by subst h; exact lt_irrefl _ hδlt
        exact Set.mem_iUnion₂.2 ⟨δ, hne, hx.1, hxδ⟩
      refine measure_mono_null hsub ?_
      rw [measure_iUnion_null_iff]
      intro δ
      rw [measure_iUnion_null_iff]
      intro hne
      exact hfd.aedisjoint hne.symm
  have hcov_F : ∀ w : ℍ, ∃ γ : Γ, γ • w ∈ dirichletDomain Γ UpperHalfPlane.I := by
    intro w
    have hmem : w ∈ ⋃ γ : Γ, γ • dirichletDomain Γ UpperHalfPlane.I := by
      rw [iUnion_smul_dirichletDomain]
      exact mem_univ w
    rcases mem_iUnion.1 hmem with ⟨γ, x, hx, hgx⟩
    exact ⟨γ⁻¹, by rwa [← hgx, inv_smul_smul]⟩
  let Ftilde : ℍ → ℂ := fun w ↦
    ∑' γ : Γ, (A γ).indicator (fun u ↦ starRingEnd ℂ (f (γ⁻¹ • u))) w
  have hFtilde_on : ∀ (γ : Γ) {w : ℍ}, w ∈ A γ →
      Ftilde w = starRingEnd ℂ (f (γ⁻¹ • w)) := by
    intro γ w hw
    dsimp only [Ftilde]
    rw [tsum_eq_single γ]
    · exact Set.indicator_of_mem hw _
    · intro δ hδ
      exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.1 (hA_disj hδ) h hw) _
  have hFtilde_ae_smul : ∀ γ : Γ,
      ∀ᵐ w ∂((volume : Measure ℍ).restrict (γ • dirichletDomain Γ UpperHalfPlane.I)),
        Ftilde w = starRingEnd ℂ (f (γ⁻¹ • w)) := by
    intro γ
    have hmem : ∀ᵐ w ∂((volume : Measure ℍ).restrict (γ • dirichletDomain Γ UpperHalfPlane.I)),
        w ∈ A γ := by
      have heq := Measure.restrict_congr_set (hA_ae γ)
      rw [← heq]
      exact ae_restrict_mem (hA_meas γ)
    filter_upwards [hmem] with w hw
    exact hFtilde_on γ hw
  have hf_int : Integrable (fun z : ℍ ↦ starRingEnd ℂ (f z)) (dirichletMeasure Γ) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp f).integrable one_le_two)
  have hmp_smul : ∀ γ : Γ,
      MeasurePreserving (fun w : ℍ ↦ γ⁻¹ • w)
        ((volume : Measure ℍ).restrict (γ • dirichletDomain Γ UpperHalfPlane.I))
        (dirichletMeasure Γ) := by
    intro γ
    have hmp0 := measurePreserving_smul (γ⁻¹ : Γ) (volume : Measure ℍ)
    have himg : (fun w : ℍ ↦ γ⁻¹ • w) ⁻¹' (dirichletDomain Γ UpperHalfPlane.I) =
        γ • dirichletDomain Γ UpperHalfPlane.I := by
      ext w
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
    have hres := hmp0.restrict_preimage (s := dirichletDomain Γ UpperHalfPlane.I) hF_meas
    rw [himg, ← dirichletMeasure_def] at hres
    exact hres
  have hFtilde_int_smul : ∀ γ : Γ,
      IntegrableOn Ftilde (γ • dirichletDomain Γ UpperHalfPlane.I) volume := by
    intro γ
    have hint_comp : Integrable (fun w : ℍ ↦ starRingEnd ℂ (f (γ⁻¹ • w)))
        ((volume : Measure ℍ).restrict (γ • dirichletDomain Γ UpperHalfPlane.I)) :=
      ((hmp_smul γ).integrable_comp_emb (MeasurableEquiv.smul (γ⁻¹ : Γ)).measurableEmbedding).2
        hf_int
    exact hint_comp.congr (by filter_upwards [hFtilde_ae_smul γ] with w hw; exact hw.symm)
  have hFtilde_int_compact : ∀ K : Set ℍ, IsCompact K → IntegrableOn Ftilde K volume := by
    intro K hK
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hF_comp hK
    let S : Finset Γ := hfin.toFinset
    have hK_sub : K ⊆ ⋃ γ ∈ S, γ • dirichletDomain Γ UpperHalfPlane.I := by
      intro w hw
      obtain ⟨γ, hγ⟩ := hcov_F w
      have hw_mem : w ∈ γ⁻¹ • dirichletDomain Γ UpperHalfPlane.I := ⟨γ • w, hγ, inv_smul_smul γ w⟩
      have hγ_S : γ⁻¹ ∈ S := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨w, hw_mem, hw⟩
      exact Set.mem_biUnion hγ_S hw_mem
    have hU : IntegrableOn Ftilde (⋃ γ ∈ S, γ • dirichletDomain Γ UpperHalfPlane.I) volume :=
      integrableOn_finset_iUnion.2 fun γ _ ↦ hFtilde_int_smul γ
    exact hU.mono_set hK_sub
  let U : Set (ℝ × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioi
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  let G : ℝ × ℝ → ℂ := fun p ↦
    if p ∈ U then ((p.2 ^ 2)⁻¹ : ℝ) • Ftilde (upperHalfPlaneOfProd p) else 0
  have hG_loc : LocallyIntegrableOn G U volume := by
    intro x hx
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.1 hU_open x hx
    let K : Set (ℝ × ℝ) := Metric.closedBall x (r / 2)
    have hK_comp : IsCompact K := isCompact_closedBall x (r / 2)
    have hK_sub : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball_sub
    have hK_nhds : K ∈ 𝓝[U] x :=
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (half_pos hr))
    refine ⟨K, hK_nhds, ?_⟩
    let KH : Set ℍ := upperHalfPlaneOfProd '' K
    have hKH_comp : IsCompact KH :=
      hK_comp.image_of_continuousOn (continuousOn_upperHalfPlaneOfProd.mono hK_sub)
    have hKH_int : Integrable (KH.indicator Ftilde) volume :=
      (integrable_indicator_iff hKH_comp.isClosed.measurableSet).2
        (hFtilde_int_compact KH hKH_comp)
    have hprod_int := integrable_upperHalfPlane_iff.1 hKH_int
    have hprod_K : IntegrableOn
        (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • (KH.indicator Ftilde) (upperHalfPlaneOfProd p))
        K volume :=
      hprod_int.mono_set hK_sub
    refine hprod_K.congr_fun (fun p hp ↦ ?_) hK_comp.isClosed.measurableSet
    have hpU : p ∈ U := hK_sub hp
    have hpKH : upperHalfPlaneOfProd p ∈ KH := Set.mem_image_of_mem upperHalfPlaneOfProd hp
    simp only [G, hpU, ite_true, Set.indicator_of_mem hpKH]
  have hG_zero : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ p : ℝ × ℝ, φ p • G p = 0 := by
    intro φ hφ_sm hφ_cs hφ_sub
    let K : Set (ℝ × ℝ) := tsupport φ
    have hK_comp : IsCompact K := hφ_cs
    let KH : Set ℍ := upperHalfPlaneOfProd '' K
    have hKH_comp : IsCompact KH :=
      hK_comp.image_of_continuousOn (continuousOn_upperHalfPlaneOfProd.mono hφ_sub)
    let ψ : ℍ → ℝ := fun z ↦ φ (z.re, z.im)
    have hψ_cont : Continuous ψ :=
      hφ_sm.continuous.comp (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
    have hψ_zero : ∀ z : ℍ, z ∉ KH → ψ z = 0 := by
      intro z hz
      have hnot : (z.re, z.im) ∉ K := fun h ↦
        hz ⟨(z.re, z.im), h, upperHalfPlaneOfProd_re_im z⟩
      exact image_eq_zero_of_notMem_tsupport (f := φ) hnot
    obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hφ_sm.continuous.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right M₀ 0
    have hψ_bd : ∀ z : ℍ, |ψ z| ≤ M := by
      intro z
      by_cases hz : (z.re, z.im) ∈ K
      · exact (hM₀ (z.re, z.im) hz).trans (le_max_left M₀ 0)
      · rw [show ψ z = 0 from image_eq_zero_of_notMem_tsupport (f := φ) hz, abs_zero]
        exact hM_nn
    let Φ : ℍ → ℂ := fun z ↦ ∑' γ : Γ, ((ψ (γ • z) : ℝ) : ℂ)
    have hΦ_inv : ∀ (γ : Γ) (z : ℍ), Φ (γ • z) = Φ z := by
      intro γ z
      dsimp only [Φ]
      have heq : (fun δ : Γ ↦ ((ψ (δ • (γ • z)) : ℝ) : ℂ)) =
          fun δ : Γ ↦ ((ψ ((δ * γ) • z) : ℝ) : ℂ) := funext fun δ ↦ by rw [mul_smul]
      rw [heq]
      exact (Equiv.mulRight γ).tsum_eq (fun δ : Γ ↦ ((ψ (δ • z) : ℝ) : ℂ))
    have hΦ_fin : ∀ (B : Set ℍ), IsCompact B →
        ∃ S : Finset Γ, ∀ z ∈ B, Φ z = ∑ γ ∈ S, ((ψ (γ • z) : ℝ) : ℂ) := by
      intro B hB
      have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hB hKH_comp
      refine ⟨hfin.toFinset, fun z hz ↦ ?_⟩
      dsimp only [Φ]
      refine tsum_eq_sum fun γ hγ ↦ ?_
      have hnot : γ • z ∉ KH := fun hmem ↦
        hγ (hfin.mem_toFinset.2 ⟨γ • z, ⟨z, hz, rfl⟩, hmem⟩)
      rw [hψ_zero _ hnot, Complex.ofReal_zero]
    have hΦ_cont : Continuous Φ := by
      rw [continuous_iff_continuousAt]
      intro z₀
      obtain ⟨B, hB_comp, hB_nhds⟩ := exists_compact_mem_nhds z₀
      obtain ⟨S, hS⟩ := hΦ_fin B hB_comp
      have hsum_cont : Continuous fun z : ℍ ↦ ∑ γ ∈ S, ((ψ (γ • z) : ℝ) : ℂ) := by
        clear hS
        induction S using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          exact (Complex.continuous_ofReal.comp
            (hψ_cont.comp (continuous_const_smul a))).add ih
      refine hsum_cont.continuousAt.congr ?_
      filter_upwards [hB_nhds] with z hz
      exact (hS z hz).symm
    have hfin_cov :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hF_comp hKH_comp
    let T : Finset Γ := hfin_cov.toFinset
    have hT_eq : ∀ z ∈ dirichletDomain Γ UpperHalfPlane.I,
        Φ z = ∑ γ ∈ T, ((ψ (γ • z) : ℝ) : ℂ) := by
      intro z hz
      dsimp only [Φ]
      refine tsum_eq_sum fun γ hγ ↦ ?_
      have hnot : γ • z ∉ KH := fun hmem ↦
        hγ (hfin_cov.mem_toFinset.2 ⟨γ • z, ⟨z, hz, rfl⟩, hmem⟩)
      rw [hψ_zero _ hnot, Complex.ofReal_zero]
    let C : ℝ := (T.card : ℝ) * M
    have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hM_nn
    have hΦ_bd : ∀ z : ℍ, ‖Φ z‖ ≤ C := by
      intro z
      obtain ⟨γ₀, hγ₀⟩ := hcov_F z
      rw [← hΦ_inv γ₀ z, hT_eq _ hγ₀]
      calc
        ‖∑ γ ∈ T, ((ψ (γ • (γ₀ • z)) : ℝ) : ℂ)‖
            ≤ ∑ γ ∈ T, ‖((ψ (γ • (γ₀ • z)) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _γ ∈ T, M := Finset.sum_le_sum fun γ _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hψ_bd _
        _ = C := by simp [C]
    have hΦ_memLp : MemLp Φ 2 (dirichletMeasure Γ) :=
      MemLp.of_bound hΦ_cont.aestronglyMeasurable C (.of_forall hΦ_bd)
    let Φ_Lp : Lp ℂ 2 (dirichletMeasure Γ) := hΦ_memLp.toLp Φ
    have hΦ_ae : Φ_Lp =ᵐ[dirichletMeasure Γ] Φ := hΦ_memLp.coeFn_toLp
    have hinner_zero : ⟪f, Φ_Lp⟫_ℂ = 0 := by
      let sSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
      have hsSeq_gt : ∀ n : ℕ, 1 < sSeq n := fun n ↦ by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        dsimp only [sSeq]; linarith
      have hsSeq_top : Tendsto sSeq atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      let gSeq : ℕ → ℍ → ℂ := fun n z ↦
        starRingEnd ℂ (f z) *
          (((sSeq n * (sSeq n - 1) : ℝ) : ℂ) * resolventFun Γ (sSeq n) Φ_Lp z)
      have hg_int_zero : ∀ n : ℕ, ∫ z, gSeq n z ∂(dirichletMeasure Γ) = 0 := by
        intro n
        have hsym := inner_resolventOp_left Γ (hsSeq_gt n) f Φ_Lp
        rw [hRs_zero (hsSeq_gt n), inner_zero_left] at hsym
        have hR_ae := resolventOp_ae_eq Γ (hsSeq_gt n) Φ_Lp
        have hlin : ∫ z, gSeq n z ∂(dirichletMeasure Γ) =
            ((sSeq n * (sSeq n - 1) : ℝ) : ℂ) *
              ∫ z, inner ℂ (f z) (resolventOp Γ (hsSeq_gt n) Φ_Lp z)
                ∂(dirichletMeasure Γ) := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hR_ae] with z hz
          dsimp only [gSeq]
          rw [hz, RCLike.inner_apply, mul_comm (resolventFun Γ (sSeq n) Φ_Lp z)]
          ring
        rw [hlin, ← L2.inner_def, ← hsym, mul_zero]
      have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (gSeq n) (dirichletMeasure Γ) := by
        intro n
        have h1 : AEStronglyMeasurable (fun z : ℍ ↦ starRingEnd ℂ (f z))
            (dirichletMeasure Γ) := hf_int.aestronglyMeasurable
        have h2 : AEStronglyMeasurable
            (fun z : ℍ ↦ ((sSeq n * (sSeq n - 1) : ℝ) : ℂ) *
              resolventFun Γ (sSeq n) Φ_Lp z)
            (dirichletMeasure Γ) :=
          (memLp_resolventFun Γ (hsSeq_gt n) Φ_Lp).aestronglyMeasurable.const_mul _
        exact h1.mul h2
      have hg_bound : ∀ n : ℕ, ∀ᵐ z ∂(dirichletMeasure Γ), ‖gSeq n z‖ ≤ C * ‖f z‖ := by
        intro n
        refine .of_forall fun z ↦ ?_
        have hs1 : 0 < sSeq n * (sSeq n - 1) := by have := hsSeq_gt n; nlinarith
        have hres_le : ‖((sSeq n * (sSeq n - 1) : ℝ) : ℂ) *
            resolventFun Γ (sSeq n) Φ_Lp z‖ ≤ C := by
          rw [resolventFun_eq_integral_greenKernel_of_invariant Γ (hsSeq_gt n)
            hΦ_cont.measurable hC_nn hΦ_bd hΦ_inv hΦ_ae z,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1.le]
          have h0 : 0 < sSeq n := lt_trans zero_lt_one (hsSeq_gt n)
          calc
            sSeq n * (sSeq n - 1) *
                ‖∫ w : ℍ, (greenKernel (sSeq n) (dist z w) : ℂ) * Φ w‖
                ≤ sSeq n * (sSeq n - 1) *
                    ∫ w : ℍ, ‖(greenKernel (sSeq n) (dist z w) : ℂ) * Φ w‖ :=
                  mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs1.le
            _ ≤ sSeq n * (sSeq n - 1) *
                    ∫ w : ℍ, greenKernel (sSeq n) (dist z w) * C := by
                  refine mul_le_mul_of_nonneg_left ?_ hs1.le
                  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                    ((integrable_greenKernel_dist (hsSeq_gt n) z).mul_const C)
                    (.of_forall fun w ↦ ?_)
                  dsimp only
                  rw [norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (greenKernel_nonneg h0)]
                  exact mul_le_mul_of_nonneg_left (hΦ_bd w) (greenKernel_nonneg h0)
            _ = sSeq n * (sSeq n - 1) * ((sSeq n * (sSeq n - 1))⁻¹ * C) := by
                  rw [integral_mul_const, integral_greenKernel_dist (hsSeq_gt n) z]
            _ = C := by rw [← mul_assoc, mul_inv_cancel₀ hs1.ne', one_mul]
        dsimp only [gSeq]
        rw [norm_mul, Complex.norm_conj, mul_comm C]
        exact mul_le_mul_of_nonneg_left hres_le (norm_nonneg _)
      have hg_lim : ∀ᵐ z ∂(dirichletMeasure Γ),
          Tendsto (fun n : ℕ ↦ gSeq n z) atTop (𝓝 (starRingEnd ℂ (f z) * Φ z)) := by
        refine .of_forall fun z ↦ ?_
        exact tendsto_const_nhds.mul
          ((tendsto_resolventFun_of_invariant Γ hΦ_cont hC_nn hΦ_bd hΦ_inv hΦ_ae z).comp
            hsSeq_top)
      have hdom_int : Integrable (fun z : ℍ ↦ C * ‖f z‖) (dirichletMeasure Γ) :=
        ((Lp.memLp f).integrable one_le_two).norm.const_mul C
      have hlim := tendsto_integral_of_dominated_convergence (fun z ↦ C * ‖f z‖)
        hg_meas hdom_int hg_bound hg_lim
      have hlim0 : Tendsto (fun n : ℕ ↦ ∫ z, gSeq n z ∂(dirichletMeasure Γ)) atTop (𝓝 0) := by
        simpa only [hg_int_zero] using tendsto_const_nhds (x := (0 : ℂ))
      have hint_eq0 : ∫ z, starRingEnd ℂ (f z) * Φ z ∂(dirichletMeasure Γ) = 0 :=
        tendsto_nhds_unique hlim hlim0
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans hint_eq0
      filter_upwards [hΦ_ae] with z hz
      rw [hz, RCLike.inner_apply, mul_comm]
    have hstep1 : ∫ z in dirichletDomain Γ UpperHalfPlane.I, starRingEnd ℂ (f z) * Φ z = 0 := by
      rw [← dirichletMeasure_def]
      have h1 : ⟪f, Φ_Lp⟫_ℂ = ∫ z, starRingEnd ℂ (f z) * Φ z ∂(dirichletMeasure Γ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hΦ_ae] with z hz
        rw [hz, RCLike.inner_apply, mul_comm]
      rw [← h1, hinner_zero]
    have hstep2 : ∑ γ ∈ T,
        ∫ w in γ • dirichletDomain Γ UpperHalfPlane.I, ((ψ w : ℝ) : ℂ) * Ftilde w = 0 := by
      have hsum_F : ∫ z in dirichletDomain Γ UpperHalfPlane.I, starRingEnd ℂ (f z) * Φ z =
          ∑ γ ∈ T, ∫ z in dirichletDomain Γ UpperHalfPlane.I,
            starRingEnd ℂ (f z) * ((ψ (γ • z) : ℝ) : ℂ) := by
        have hcongr : ∫ z in dirichletDomain Γ UpperHalfPlane.I, starRingEnd ℂ (f z) * Φ z =
            ∫ z in dirichletDomain Γ UpperHalfPlane.I,
              ∑ γ ∈ T, starRingEnd ℂ (f z) * ((ψ (γ • z) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun hF_meas fun z hz ↦ ?_
          rw [hT_eq z hz, Finset.mul_sum]
        rw [hcongr]
        have hint_term : ∀ γ : Γ,
            Integrable (fun z : ℍ ↦ starRingEnd ℂ (f z) * ((ψ (γ • z) : ℝ) : ℂ))
              (dirichletMeasure Γ) := fun γ ↦ by
          refine Integrable.mono' (hf_int.norm.const_mul M)
            (hf_int.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp
                (hψ_cont.comp (continuous_const_smul γ))).aestronglyMeasurable)
            (.of_forall fun z ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hψ_bd _) (norm_nonneg _)
        rw [← dirichletMeasure_def]
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          have hint_s : Integrable
              (fun z : ℍ ↦ ∑ γ ∈ s, starRingEnd ℂ (f z) * ((ψ (γ • z) : ℝ) : ℂ))
              (dirichletMeasure Γ) := by
            clear ih ha
            induction s using Finset.cons_induction with
            | empty => simp
            | cons b t hb iht =>
              simp_rw [Finset.sum_cons]
              exact (hint_term b).add iht
          rw [integral_add (hint_term a) hint_s, ih]
      rw [← hstep1, hsum_F]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hchg : ∫ z in dirichletDomain Γ UpperHalfPlane.I,
            starRingEnd ℂ (f z) * ((ψ (γ • z) : ℝ) : ℂ) =
          ∫ w in γ • dirichletDomain Γ UpperHalfPlane.I,
            starRingEnd ℂ (f (γ⁻¹ • w)) * ((ψ w : ℝ) : ℂ) := by
        have hmp := hmp_smul γ
        have hemb : MeasurableEmbedding (fun w : ℍ ↦ γ⁻¹ • w) :=
          (MeasurableEquiv.smul (γ⁻¹ : Γ)).measurableEmbedding
        have heq := (hmp.integral_comp hemb
          (fun z ↦ starRingEnd ℂ (f z) * ((ψ (γ • z) : ℝ) : ℂ))).symm
        rw [← dirichletMeasure_def, heq]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        simp only [smul_inv_smul]
      rw [hchg]
      refine integral_congr_ae ?_
      filter_upwards [hFtilde_ae_smul γ] with w hw
      rw [hw, mul_comm]
    have hstep3 : ∫ w : ℍ, ((ψ w : ℝ) : ℂ) * Ftilde w = 0 := by
      have hIntA : ∀ γ ∈ T,
          IntegrableOn (fun w : ℍ ↦ ((ψ w : ℝ) : ℂ) * Ftilde w) (A γ) volume := by
        intro γ _
        rw [IntegrableOn, Measure.restrict_congr_set (hA_ae γ)]
        refine Integrable.mono' ((hFtilde_int_smul γ).norm.const_mul M)
          ((Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable.mul
            (hFtilde_int_smul γ).aestronglyMeasurable) (.of_forall fun w ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bd w) (norm_nonneg _)
      have hbiUnion : ∫ w in ⋃ γ ∈ T, A γ, ((ψ w : ℝ) : ℂ) * Ftilde w =
          ∑ γ ∈ T, ∫ w in γ • dirichletDomain Γ UpperHalfPlane.I,
            ((ψ w : ℝ) : ℂ) * Ftilde w := by
        rw [integral_biUnion_finset T (fun γ _ ↦ hA_meas γ)
          (fun γ₁ _ γ₂ _ hne ↦ hA_disj hne) hIntA]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Measure.restrict_congr_set (hA_ae γ)]
      have hcov_ae : ∀ᵐ w ∂(volume : Measure ℍ),
          w ∉ (⋃ γ ∈ T, A γ) → ((ψ w : ℝ) : ℂ) * Ftilde w = 0 := by
        have hnull : volume ((⋃ γ ∈ T, γ • dirichletDomain Γ UpperHalfPlane.I) \
            (⋃ γ ∈ T, A γ)) = 0 := by
          have hsub : (⋃ γ ∈ T, γ • dirichletDomain Γ UpperHalfPlane.I) \ (⋃ γ ∈ T, A γ) ⊆
              ⋃ γ ∈ (T : Set Γ), (γ • dirichletDomain Γ UpperHalfPlane.I) \ A γ := by
            intro w hw
            rcases Set.mem_iUnion₂.1 hw.1 with ⟨γ, hγT, hwγ⟩
            exact Set.mem_iUnion₂.2 ⟨γ, Finset.mem_coe.2 hγT, hwγ,
              fun hA ↦ hw.2 (Set.mem_iUnion₂.2 ⟨γ, hγT, hA⟩)⟩
          refine measure_mono_null hsub ?_
          rw [measure_biUnion_null_iff T.countable_toSet]
          intro γ _
          exact (ae_eq_set.1 (hA_ae γ)).2
        filter_upwards [compl_mem_ae_iff.2 hnull] with w hw hnotA
        have hnotU : w ∉ ⋃ γ ∈ T, γ • dirichletDomain Γ UpperHalfPlane.I :=
          fun hU ↦ hw ⟨hU, hnotA⟩
        have hnotKH : w ∉ KH := by
          intro hwKH
          obtain ⟨γ, hγ⟩ := hcov_F w
          have hw_mem : w ∈ γ⁻¹ • dirichletDomain Γ UpperHalfPlane.I :=
            ⟨γ • w, hγ, inv_smul_smul γ w⟩
          have hγT : γ⁻¹ ∈ T := hfin_cov.mem_toFinset.2 ⟨w, hw_mem, hwKH⟩
          exact hnotU (Set.mem_iUnion₂.2 ⟨γ⁻¹, hγT, hw_mem⟩)
        rw [hψ_zero w hnotKH, Complex.ofReal_zero, zero_mul]
      rw [← hstep2, ← hbiUnion]
      have hU_measT : MeasurableSet (⋃ γ ∈ T, A γ) :=
        MeasurableSet.biUnion T.countable_toSet fun γ _ ↦ hA_meas γ
      rw [← integral_indicator hU_measT]
      refine integral_congr_ae ?_
      filter_upwards [hcov_ae] with w hw
      by_cases hmem : w ∈ ⋃ γ ∈ T, A γ
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hw hmem]
    have hint_H : Integrable (fun w : ℍ ↦ ((ψ w : ℝ) : ℂ) * Ftilde w) volume := by
      have hKH_int : Integrable (KH.indicator Ftilde) volume :=
        (integrable_indicator_iff hKH_comp.isClosed.measurableSet).2
          (hFtilde_int_compact KH hKH_comp)
      refine Integrable.mono' (hKH_int.norm.const_mul M) ?_ ?_
      · have hsm : AEStronglyMeasurable (fun w : ℍ ↦ ((ψ w : ℝ) : ℂ) * KH.indicator Ftilde w)
            volume :=
          (Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable.mul
            hKH_int.aestronglyMeasurable
        refine hsm.congr (.of_forall fun w ↦ ?_)
        dsimp only
        by_cases hw : w ∈ KH
        · rw [Set.indicator_of_mem hw]
        · rw [hψ_zero w hw, Complex.ofReal_zero, zero_mul, zero_mul]
      · refine .of_forall fun w ↦ ?_
        by_cases hw : w ∈ KH
        · rw [Set.indicator_of_mem hw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bd w) (norm_nonneg _)
        · rw [hψ_zero w hw, Complex.ofReal_zero, zero_mul, norm_zero]
          exact mul_nonneg hM_nn (norm_nonneg _)
    have hprod_eq : ∫ p : ℝ × ℝ, φ p • G p = ∫ w : ℍ, ((ψ w : ℝ) : ℂ) * Ftilde w := by
      have h1 : ∫ p : ℝ × ℝ, φ p • G p =
          ∫ p in U, (p.2 ^ 2)⁻¹ • (((ψ (upperHalfPlaneOfProd p) : ℝ) : ℂ) *
            Ftilde (upperHalfPlaneOfProd p)) := by
        rw [← integral_indicator hU_meas]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ U
        · have hy : 0 < p.2 := hp.2
          rw [Set.indicator_of_mem hp]
          dsimp only [G, ψ]
          simp only [hp, ite_true]
          rw [upperHalfPlaneOfProd_re hy, upperHalfPlaneOfProd_im hy,
            Complex.real_smul, Complex.real_smul, Complex.real_smul]
          ring
        · rw [Set.indicator_of_notMem hp]
          dsimp only [G]
          simp only [hp, ite_false, smul_zero]
      rw [h1, integral_upperHalfPlane hint_H]
      have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict U =
          (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hint_prod : Integrable
          (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • (((ψ (upperHalfPlaneOfProd p) : ℝ) : ℂ) *
            Ftilde (upperHalfPlaneOfProd p)))
          ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        rw [← hprod_meas]
        exact integrable_upperHalfPlane_iff.1 hint_H
      rw [hprod_meas, integral_prod_symm _ hint_prod]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_smul]
    rw [hprod_eq, hstep3]
  have hG_ae0 := hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG_loc hG_zero
  have hFtilde_ae0 : ∀ᵐ z : ℍ ∂volume, Ftilde z = 0 := by
    let Zset : Set ℍ := {z : ℍ | Ftilde z = 0}
    have hZset_eq : Zset = ⋂ γ : Γ, (A γ)ᶜ ∪ {u : ℍ | starRingEnd ℂ (f (γ⁻¹ • u)) = 0} := by
      ext z
      simp only [Zset, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro h0 γ
        by_cases hmem : z ∈ A γ
        · right; rwa [← hFtilde_on γ hmem]
        · left; exact hmem
      · intro hall
        by_cases hex : ∃ γ : Γ, z ∈ A γ
        · obtain ⟨γ, hγ⟩ := hex
          rw [hFtilde_on γ hγ]
          exact (hall γ).resolve_left (not_not.2 hγ)
        · push Not at hex
          dsimp only [Ftilde]
          simp [Set.indicator_of_notMem (hex _)]
    have hZset_meas : MeasurableSet Zset := by
      rw [hZset_eq]
      refine MeasurableSet.iInter fun γ ↦ (hA_meas γ).compl.union ?_
      have hm : Measurable fun u : ℍ ↦ starRingEnd ℂ (f (γ⁻¹ • u)) :=
        Complex.continuous_conj.measurable.comp
          ((Lp.stronglyMeasurable f).measurable.comp (continuous_const_smul γ⁻¹).measurable)
      exact measurableSet_eq_fun hm measurable_const
    let ind : ℍ → ℝ≥0∞ := fun z ↦ if z ∈ Zset then 0 else 1
    have hind_meas : Measurable ind :=
      Measurable.ite hZset_meas measurable_const measurable_const
    have hlint0 : ∫⁻ z : ℍ, ind z = 0 := by
      rw [lintegral_upperHalfPlane hind_meas]
      have hprod_ae : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
          ∀ᵐ x ∂(volume : Measure ℝ), (x, y) ∈ U → G (x, y) = 0 := by
        have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict U =
            (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hae_prod : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))),
            p ∈ U → G p = 0 := by
          rw [← hprod_meas]
          exact ae_restrict_of_ae hG_ae0
        have hae_swap : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)),
            (p.2, p.1) ∈ U → G (p.2, p.1) = 0 :=
          Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod
        exact Measure.ae_ae_of_ae_prod hae_swap
      refine (lintegral_eq_zero_iff' (by
        have hcomp : Measurable fun p : ℝ × ℝ ↦
            ind (upperHalfPlaneOfProd p) * ENNReal.ofReal ((p.2 ^ 2)⁻¹) :=
          (hind_meas.comp measurable_upperHalfPlaneOfProd).mul
            (measurable_snd.pow_const 2 |>.inv.ennreal_ofReal)
        exact (hcomp.lintegral_prod_left').aemeasurable)).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod_ae] with y hy hy_ae
      refine (lintegral_eq_zero_iff' (by
        have hm : Measurable fun x : ℝ ↦
            ind (upperHalfPlaneOfProd (x, y)) * ENNReal.ofReal ((y ^ 2)⁻¹) :=
          (hind_meas.comp (measurable_upperHalfPlaneOfProd.comp
            (measurable_id.prodMk measurable_const))).mul measurable_const
        exact hm.aemeasurable)).2 ?_
      filter_upwards [hy_ae] with x hx
      have hpU : (x, y) ∈ U := ⟨trivial, hy⟩
      have hG0 := hx hpU
      dsimp only [G] at hG0
      simp only [hpU, ite_true, Complex.real_smul, mul_eq_zero] at hG0
      have hne : (((y ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (inv_ne_zero (pow_ne_zero 2 hy.ne'))
      have hF0 : Ftilde (upperHalfPlaneOfProd (x, y)) = 0 := hG0.resolve_left hne
      simp [ind, Zset, hF0]
    have hae_ind := (lintegral_eq_zero_iff hind_meas).1 hlint0
    filter_upwards [hae_ind] with z hz
    by_contra hne
    have hnot : z ∉ Zset := hne
    have : ind z = 1 := by simp [ind, hnot]
    rw [this] at hz
    exact one_ne_zero hz
  have hf_ae0 : (f : ℍ → ℂ) =ᵐ[dirichletMeasure Γ] 0 := by
    have h1 := hFtilde_ae_smul 1
    simp only [one_smul, inv_one] at h1
    rw [← dirichletMeasure_def] at h1
    have hres0 : ∀ᵐ z ∂(dirichletMeasure Γ), Ftilde z = 0 := by
      rw [dirichletMeasure_def]
      exact ae_restrict_of_ae hFtilde_ae0
    filter_upwards [h1, hres0] with z hz1 hz0
    rw [hz0] at hz1
    exact (starRingEnd ℂ).injective (by simpa using hz1.symm)
  exact Lp.ext_iff.2 (hf_ae0.trans (Lp.coeFn_zero ℂ 2 (dirichletMeasure Γ)).symm)

end PaperLib.NumberTheory.SelbergZeta
