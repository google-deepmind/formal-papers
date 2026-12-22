module

public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier

/-!
# Inner Functions, Schwarz–Pick Distortion, Doering–Mañé Measure Preservation, and Ryff Composition

Reusable complex-analytic infrastructure for holomorphic self-maps of the open unit disc
$B(0, 1) \subset \mathbb{C}$ and inner elements of $H^\infty_b(B(0, 1))$
(`Complex.HInftyBanachAlg`), built on Mathlib, TauCeti, and Hardy boundary theory:

1. **Quantitative Schwarz–Pick bounds for origin-fixing disc self-maps**: sharp upper and lower
   modulus bounds in terms of $\lambda = |g'(0)|$ and $|z|$ together with their linearized forms
   and the zero-location lower bound $|g'(0)| \le |z|$ whenever $g(z) = 0$ with $z \ne 0$.
2. **Doering–Mañé measure preservation**: the radial boundary value of every origin-fixing inner
   element $f \in H^\infty_b(B(0, 1))$ pushes normalized Haar measure on $\mathbb{T}$ forward to
   the canonical arc-length probability measure on the unit circle $S^1 \subset \mathbb{C}$, so
   integration of any measurable observable composed with $f^*$ agrees with integration over $S^1$.
3. **Composition in $H^\infty_b(B(0, 1))$, Littlewood subordination, and Ryff's theorem**:
   contractive composition `PaperLib.Complex.compHInfty`, Littlewood's $H^2$ subordination
   inequality $\|f \circ g\|_{H^2}^2 \le \|f\|_{H^2}^2$ when $g(0) = 0$, the $L^2$-norm
   characterization of inner elements, and Ryff's theorem that composing inner functions with an
   origin-fixing inner function produces an inner function.
4. **Strong $L^2$ and $L^1$ convergence for locally uniformly convergent inner functions**:
   locally uniform convergence on $B(0, 1)$ of a sequence of inner functions to an inner limit
   forces strong convergence of radial boundary values in both $L^2(\mathbb{T})$ and
   $L^1(\mathbb{T})$.

## Main declarations

- `PaperLib.Complex.norm_deriv_zero_le_one_of_mapsTo_ball`,
  `PaperLib.Complex.norm_apply_le_mul_div_of_mapsTo_ball_zero`,
  `PaperLib.Complex.norm_le_mul_one_sub_of_mapsTo_ball_zero`,
  `PaperLib.Complex.norm_ge_mul_div_of_mapsTo_ball_zero`,
  `PaperLib.Complex.norm_ge_mul_one_sub_of_mapsTo_ball_zero`,
  `PaperLib.Complex.norm_deriv_zero_le_norm_of_apply_eq_zero`: sharp Schwarz–Pick distortion bounds
  for origin-fixing holomorphic self-maps of $B(0, 1)$.
- `PaperLib.Complex.aemeasurable_radialBoundaryValue`,
  `PaperLib.Complex.integral_radialBoundaryValue_eq_apply_zero`,
  `PaperLib.Complex.integral_pow_radialBoundaryValue_eq_zero_of_apply_zero`,
  `PaperLib.Complex.map_radialBoundaryValue_eq_map_toCircle`,
  `PaperLib.Complex.integral_comp_radialBoundaryValue_eq`: radial mean-value identity and
  Doering–Mañé measure preservation for origin-fixing inner functions.
- `PaperLib.Complex.compHInfty`, `PaperLib.Complex.compHInfty_def`,
  `PaperLib.Complex.coe_compHInfty_apply`, `PaperLib.Complex.norm_compHInfty_le`,
  `PaperLib.Complex.mapsTo_ball_of_norm_le_one_apply_zero`,
  `PaperLib.Complex.integral_norm_sq_radialBoundaryValue_comp_le`,
  `PaperLib.Complex.isInnerElement_iff_norm_le_one_and_integral_norm_sq_eq_one`,
  `PaperLib.Complex.IsInnerElement.comp`: $H^\infty$ composition, Littlewood $H^2$ subordination,
  the $L^2$-norm innerness criterion, and Ryff's composition theorem.
- `PaperLib.Complex.tendsto_integral_norm_sq_sub_of_tendstoLocallyUniformlyOn_isInnerElement`,
  `PaperLib.Complex.tendsto_integral_norm_sub_of_tendstoLocallyUniformlyOn_isInnerElement`:
  Radon–Riesz strong $L^2$ and $L^1$ boundary convergence for locally uniformly convergent inner
  functions.

## References

* Gustavo Rodrigues Ferreira, *A note on forward iteration of inner functions*, arXiv:2206.00374
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Metric Filter MeasureTheory BoundedContinuousFunction Complex
open scoped ComplexConjugate Topology ENNReal NNReal InnerProductSpace

namespace PaperLib.Complex

/-! ### Private Hardy-space and Poisson-integral helpers -/

section PrivateHelpers

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma continuous_toCircle_coe :
    Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma mul_toCircle_mem_ball_aux {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

private lemma continuous_poissonKernel_unit_aux {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
    continuous_toCircle_coe fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma poissonKernel_unit_nonneg_aux {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
  TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hw).le)

private lemma integral_poissonKernel_unit_aux {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) = 1 := by
  rw [volume_unitAddCircle_eq_haar]
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma integrable_poissonKernel_smul_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : UnitAddCircle → E} (hg : Integrable g volume) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦
      poissonKernel 0 w (AddCircle.toCircle s : ℂ) • g s) volume := by
  have hK := continuous_poissonKernel_unit_aux hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma integrable_norm_sq_radialBoundaryValue (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Integrable (fun t : UnitAddCircle ↦ ‖radialBoundaryValue f t‖ ^ 2) volume :=
  Integrable.of_bound
    ((integrable_radialBoundaryValue f).aestronglyMeasurable.norm.pow 2) (‖f‖ ^ 2)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_radialBoundaryValue_le_norm f t) 2)

private lemma exists_hardySpace_of_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ x : TauCeti.HardySpace,
      (∀ w ∈ ball (0 : ℂ) 1, x.diskFunction w = bcfZeroExtend f.val w) ∧
      ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ)
        =ᵐ[AddCircle.haarAddCircle] radialBoundaryValue f := by
  have hmeas : AEStronglyMeasurable (radialBoundaryValue f) (AddCircle.haarAddCircle (T := 1)) :=
    volume_unitAddCircle_eq_haar ▸ (integrable_radialBoundaryValue f).aestronglyMeasurable
  have hmem : MemLp (radialBoundaryValue f) 2 (AddCircle.haarAddCircle (T := 1)) :=
    MemLp.of_bound hmeas ‖f‖ (Eventually.of_forall (norm_radialBoundaryValue_le_norm f))
  let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := hmem.toLp (radialBoundaryValue f)
  have hcoe : (gL2 : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] radialBoundaryValue f :=
    hmem.coeFn_toLp
  let F : ℂ → ℂ := bcfZeroExtend f.val
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries F 0 (1 / 2 : ℝ≥0)
  have hfp_half : HasFPowerSeriesOnBall F p 0 (1 / 2 : ℝ≥0) :=
    (f.property.mono (closedBall_subset_ball
      (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) < 1))).hasFPowerSeriesOnBall (by norm_num)
  have hfp_all : ∀ R : ℝ≥0, 0 < R → (R : ℝ) < 1 → HasFPowerSeriesOnBall F p 0 R :=
    fun R hR0 hR1 ↦ by
      have hR := (f.property.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0
      rwa [hR.hasFPowerSeriesAt.eq_formalMultilinearSeries hfp_half.hasFPowerSeriesAt] at hR
  let c : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hp_apply : ∀ (n : ℕ) (w : ℂ), p n (fun _ ↦ w) = c n * w ^ n := fun n w ↦ by
    have h := (p n).map_smul_univ (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, mul_comm]
  have hsum_F : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (F w) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
    simpa [hp_apply] using (hfp_all R (by change (0 : ℝ) < (‖w‖ + 1) / 2; positivity)
      (by change (‖w‖ + 1) / 2 < 1; linarith)).hasSum (by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
        change ‖w‖ < (‖w‖ + 1) / 2; linarith)
  have hsum_abs : ∀ {r : ℝ}, 0 < r → r < 1 → Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) := by
    intro r hr0 hr1
    let r' : ℝ≥0 := ⟨r, hr0.le⟩; let R : ℝ≥0 := ⟨(r + 1) / 2, by positivity⟩
    have hrad : (r' : ℝ≥0∞) < p.radius :=
      (ENNReal.coe_lt_coe.mpr (show r' < R from by change r < (r + 1) / 2; linarith)).trans_le
        (hfp_all R (by change (0 : ℝ) < (r + 1) / 2; positivity)
          (by change (r + 1) / 2 < 1; linarith)).r_le
    refine (p.summable_norm_mul_pow hrad).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (((p n).le_opNorm _).trans_eq (by simp)) (by positivity)
  have hfc_r : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ m : ℤ,
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ))) m =
        if 0 ≤ m then c m.toNat * (r : ℂ) ^ m.toNat else 0 := by
    intro r hr0 hr1 m
    let g_r : C(UnitAddCircle, ℂ) := ⟨fun t ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ)),
      f.property.continuousOn.comp_continuous (continuous_const.mul continuous_toCircle_coe)
        fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t⟩
    let g_rL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_r
    have hsumm : Summable (fun n : ℕ ↦ (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ)) :=
      Summable.of_norm_bounded (hsum_abs hr0 hr1) fun n ↦ by
        rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg
            hr0.le]
    have hg_series : g_r = ∑' n : ℕ, (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ) := by
      ext t; rw [tsum_apply hsumm t]
      refine ((hsum_F _ (mul_toCircle_mem_ball_aux hr0.le hr1 t)).tsum_eq.symm).trans ?_
      congr 1; funext n
      simp only [smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
        AddCircle.toCircle_nsmul, Circle.coe_pow]; ring
    have htoLp : g_rL2 = ∑' k : ℕ, (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T :=
        1) (k : ℤ) := by
      dsimp [g_rL2]; rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm]
      congr 1; funext k; simp [AddCircle.coe_fourierBasis]
    have hsumm_L2 : Summable (fun k : ℕ ↦ (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T :=
        1) (k : ℤ)) :=
      Summable.of_norm_bounded (hsum_abs hr0 hr1) fun k ↦ by
        rw [norm_smul, (AddCircle.fourierBasis (T :=
            1)).orthonormal.1 (k : ℤ), mul_one, norm_mul, norm_pow,
          Complex.norm_of_nonneg hr0.le]
    have hcoeff_L2 : AddCircle.fourierCoeff (g_r : UnitAddCircle →
        ℂ) m = AddCircle.fourierCoeff g_rL2 m :=
      (AddCircle.fourierCoeff_toLp (T := 1) (f := g_r) m).symm
    change AddCircle.fourierCoeff (g_r : UnitAddCircle → ℂ) m = _
    rw [hcoeff_L2, ← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply, htoLp,
      ← innerSL_apply_apply ℂ, ContinuousLinearMap.map_tsum _ hsumm_L2]
    split_ifs with hm
    · lift m to ℕ using hm
      rw [tsum_eq_single m fun k hk ↦ by
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
          (orthonormal_iff_ite.mp
            (AddCircle.fourierBasis (T := 1)).orthonormal (m : ℤ) (k : ℤ)).trans
            (ite_eq_right (by omega)), mul_zero],
        innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
        inner_self_eq_one_of_norm_eq_one
          ((AddCircle.fourierBasis (T := 1)).orthonormal.1 (m : ℤ)),
        mul_one, Int.toNat_natCast]
    · simp_rw [show ∀ k : ℕ,
        innerSL ℂ (AddCircle.fourierBasis (T := 1) m)
          ((c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T := 1) (k : ℤ)) = 0 from fun k ↦ by
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
          (orthonormal_iff_ite.mp (AddCircle.fourierBasis (T := 1)).orthonormal m (k : ℤ)).trans
            (ite_eq_right (by omega)), mul_zero], tsum_zero]
  have hfc_gL2 : ∀ m : ℤ, AddCircle.fourierCoeff gL2 m = if 0 ≤ m then c m.toNat else 0 :=
      fun m ↦ by
    have hlim_L : Tendsto (fun r : ℝ ↦
        AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ))) m)
        (𝓝[<] (1 : ℝ)) (𝓝 (AddCircle.fourierCoeff gL2 m)) := by
      simp_rw [AddCircle.fourierCoeff]
      have hcongr_int :
          ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-m) t • radialBoundaryValue f t
            ∂AddCircle.haarAddCircle =
          ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-m) t • gL2 t ∂AddCircle.haarAddCircle :=
        integral_congr_ae (hcoe.symm.mono fun t ht ↦ by
          change AddCircle.fourier (T := 1) (-m) t • radialBoundaryValue f t = _
          rw [ht])
      rw [← hcongr_int]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact ((AddCircle.fourier (-m)).continuous.smul (f.property.continuousOn.comp_continuous
          (continuous_const.mul continuous_toCircle_coe)
          fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        exact Eventually.of_forall fun t ↦ by
          rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
          exact norm_bcfZeroExtend_le_norm f _
      · filter_upwards [volume_unitAddCircle_eq_haar ▸ fatouRadialLimitProperty f] with t ⟨L, hL⟩
        rw [hL.radialBoundaryValue_eq]
        exact tendsto_const_nhds.smul (hasRadialBoundaryLimitAt_iff.mp hL)
    have hlim_R : Tendsto (fun r : ℝ ↦
        AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ))) m)
        (𝓝[<] (1 : ℝ)) (𝓝 (if 0 ≤ m then c m.toNat else 0)) := by
      have hcont : Tendsto (fun r : ℝ ↦ if 0 ≤ m then c m.toNat * (r : ℂ) ^ m.toNat else 0)
          (𝓝[<] (1 : ℝ)) (𝓝 (if 0 ≤ m then c m.toNat else 0)) := by
        split_ifs with hm
        · have hc : Continuous (fun r : ℝ ↦ c m.toNat * (r : ℂ) ^ m.toNat) := by fun_prop
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        · exact tendsto_const_nhds
      refine hcont.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (hfc_r hr0 hr1 m).symm
    exact tendsto_nhds_unique hlim_L hlim_R
  have hgL2_mem : gL2 ∈ TauCeti.hardySubmodule :=
    (TauCeti.mem_hardySubmodule_iff gL2).mpr fun m hm ↦ by
      rw [hfc_gL2 m, ite_eq_right (not_le.mpr hm)]
  refine ⟨⟨gL2, hgL2_mem⟩, fun w hw ↦ ?_, hcoe⟩
  rw [TauCeti.HardySpace.diskFunction_def]
  simp_rw [show ∀ n : ℕ, AddCircle.fourierCoeff gL2 (n : ℤ) = c n from fun n ↦ by
    rw [hfc_gL2 (n : ℤ), ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast]]
  exact (hsum_F w hw).tsum_eq

private lemma bcfZeroExtend_eq_poissonIntegral_radial (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend f.val w =
      ∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) • radialBoundaryValue f s := by
  obtain ⟨x, hx, _⟩ := exists_hardySpace_of_hInfty f
  rw [← hx w hw]
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_poissonKernel_unit_aux hw).continuousOn
  have hlim_L : Tendsto (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * w)) (𝓝[<] (1 : ℝ))
      (𝓝 (x.diskFunction w)) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * w)) 1 :=
      (x.analyticOnNhd_diskFunction w hw).continuousAt.comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul w)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun ρ : ℝ ↦
      ∫ s : UnitAddCircle, K s • x.diskFunction ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ s : UnitAddCircle, K s • radialBoundaryValue f s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MK * ‖f‖) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      exact ((continuous_poissonKernel_unit_aux hw).smul
        (x.analyticOnNhd_diskFunction.continuousOn.comp_continuous
          (continuous_const.mul continuous_toCircle_coe)
          fun s ↦ mul_toCircle_mem_ball_aux hρ0.le hρ1 s)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      exact Eventually.of_forall fun s ↦ by
        rw [norm_smul, hx _ (mul_toCircle_mem_ball_aux hρ0.le hρ1 s)]
        exact mul_le_mul (hMK s (mem_univ s)) (norm_bcfZeroExtend_le_norm f _)
          (norm_nonneg _) ((norm_nonneg _).trans (hMK s (mem_univ s)))
    · filter_upwards [fatouRadialLimitProperty f] with s ⟨L, hL⟩
      rw [hL.radialBoundaryValue_eq]
      refine (tendsto_const_nhds.smul (hasRadialBoundaryLimitAt_iff.mp hL)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      rw [hx _ (mul_toCircle_mem_ball_aux hρ0.le hρ1 s)]
  refine tendsto_nhds_unique hlim_L (hlim_R.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
  have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ x.diskFunction ((ρ : ℂ) * z)) (ball 0 1) :=
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball 0 one_ne_zero]
      exact x.differentiableOn_diskFunction.comp (by fun_prop) fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
  rw [volume_unitAddCircle_eq_haar]
  have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z : ℂ ↦ poissonKernel 0 w z • x.diskFunction ((ρ : ℂ) * z)) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at htr
  rw [htr, ← hdiff.circleAverage_re_herglotzRieszKernel_smul hw]
  exact Real.circleAverage_congr_sphere fun z _ ↦ by simp [poissonKernel_eq_re_herglotzRieszKernel]

private lemma norm_sq_le_integral_poissonKernel_norm_sq (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖bcfZeroExtend f.val w‖ ^ 2 ≤
      ∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) * ‖radialBoundaryValue f s‖ ^ 2 := by
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)
  let c : ℝ := ∫ s : UnitAddCircle, K s * ‖radialBoundaryValue f s‖
  have hK_nn : ∀ s, 0 ≤ K s := poissonKernel_unit_nonneg_aux hw
  have hK_int : Integrable K volume :=
    (continuous_poissonKernel_unit_aux hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun s : UnitAddCircle ↦ K s * ‖radialBoundaryValue f s‖ ^ 2) volume :=
    integrable_poissonKernel_smul_aux (integrable_norm_sq_radialBoundaryValue f) hw
  have h2 : Integrable
      (fun s : UnitAddCircle ↦ (2 * c) * (K s * ‖radialBoundaryValue f s‖)) volume :=
    (integrable_poissonKernel_smul_aux (integrable_radialBoundaryValue f).norm hw).const_mul _
  have h12 : Integrable (fun s : UnitAddCircle ↦
      K s * ‖radialBoundaryValue f s‖ ^ 2 - (2 * c) * (K s * ‖radialBoundaryValue f s‖)) volume :=
    h1.sub h2
  have hfw_le : ‖bcfZeroExtend f.val w‖ ≤ c := by
    rw [bcfZeroExtend_eq_poissonIntegral_radial f hw]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun s ↦ by dsimp only; rw [norm_smul, Real.norm_of_nonneg (hK_nn s)]))
  have hvar : 0 ≤ ∫ s : UnitAddCircle, K s * (‖radialBoundaryValue f s‖ - c) ^ 2 :=
    integral_nonneg fun s ↦ mul_nonneg (hK_nn s) (sq_nonneg _)
  have hexp : ∫ s : UnitAddCircle, K s * (‖radialBoundaryValue f s‖ - c) ^ 2 =
      (∫ s : UnitAddCircle, K s * ‖radialBoundaryValue f s‖ ^ 2) - c ^ 2 := by
    have hsplit : (fun s : UnitAddCircle ↦ K s * (‖radialBoundaryValue f s‖ - c) ^ 2) =
        fun s ↦ (K s * ‖radialBoundaryValue f s‖ ^ 2 -
          (2 * c) * (K s * ‖radialBoundaryValue f s‖)) + K s * c ^ 2 :=
      funext fun _ ↦ by ring
    rw [hsplit, integral_add h12 (hK_int.mul_const (c ^ 2)), integral_sub h1 h2,
      integral_const_mul, integral_mul_const, integral_poissonKernel_unit_aux hw, one_mul]
    change (∫ s, K s * ‖radialBoundaryValue f s‖ ^ 2) - 2 * c * c + c ^ 2 = _; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hfw_le 2).trans (by linarith)

end PrivateHelpers

/-! ### Quantitative Schwarz–Pick distortion bounds for origin-fixing disc self-maps -/

section SchwarzPickOriginBounds

/-- For a holomorphic self-map $g : B(0, 1) \to B(0, 1)$ fixing the origin, $|g'(0)| \le 1$. -/
theorem norm_deriv_zero_le_one_of_mapsTo_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0) :
    ‖deriv g 0‖ ≤ 1 := by
  have hclosed : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := by
    rw [h0]; exact hmaps.mono_right ball_subset_closedBall
  exact Complex.norm_deriv_le_one_of_mapsTo_ball hg hclosed zero_lt_one

private lemma dslope_bounds_of_mapsTo_ball_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖dslope g 0 z‖ ≤ (‖deriv g 0‖ + ‖z‖) / (1 + ‖deriv g 0‖ * ‖z‖) ∧
      (‖deriv g 0‖ - ‖z‖) / (1 - ‖deriv g 0‖ * ‖z‖) ≤ ‖dslope g 0 z‖ := by
  set h : ℂ → ℂ := dslope g 0
  have hclosed : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := by
    rw [h0]; exact hmaps.mono_right ball_subset_closedBall
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg
  have hh_le_one : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := fun w hw ↦ by
    simpa [h] using Complex.norm_dslope_le_div_of_mapsTo_ball hg hclosed hw
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlam_le : ‖deriv g 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_ball hg hmaps h0
  by_cases hmax : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖h z₀‖ = 1
  · rcases hmax with ⟨z₀, hz₀, hnorm_z₀⟩
    have hconst : EqOn h (Function.const ℂ (h z₀)) (ball (0 : ℂ) 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hh_diff hz₀ (isMaxOn_iff.mpr fun w hw ↦ by
          simpa [Function.comp_apply, hnorm_z₀] using hh_le_one w hw)
    have hlam1 : ‖deriv g 0‖ = 1 := by
      rw [← dslope_same g 0]; change ‖h 0‖ = 1
      rw [hconst (mem_ball_self zero_lt_one)]; exact hnorm_z₀
    have hhz1 : ‖h z‖ = 1 := by rw [hconst hz]; exact hnorm_z₀
    have hpos1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hpos2 : (0 : ℝ) < 1 - ‖z‖ := sub_pos.mpr hz_lt
    rw [hlam1, hhz1, one_mul, div_self hpos1.ne', div_self hpos2.ne']
    exact ⟨le_rfl, le_rfl⟩
  · push Not at hmax
    have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hh_le_one w hw) (hmax w hw))
    have hsp : TauCeti.pseudoHyperbolicExpr (h z) (h 0) ≤ ‖z‖ := by
      simpa using TauCeti.pseudoHyperbolicExpr_map_le hh_diff hh_maps hz (mem_ball_self zero_lt_one)
    have hhz_lt : ‖h z‖ < 1 := mem_ball_zero_iff.mp (hh_maps hz)
    have hh0_lt : ‖h 0‖ < 1 := mem_ball_zero_iff.mp (hh_maps (mem_ball_self zero_lt_one))
    have hrev :=
      (TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one hhz_lt hh0_lt).trans
        hsp
    have hlam_eq : ‖h 0‖ = ‖deriv g 0‖ := by simp [h, dslope_same]
    rw [hlam_eq] at hrev hh0_lt
    set a : ℝ := ‖h z‖; set lam : ℝ := ‖deriv g 0‖; set r : ℝ := ‖z‖
    have hden_pos : 0 < 1 - a * lam := by nlinarith [norm_nonneg (h z), norm_nonneg (deriv g 0)]
    have hle_both := abs_le.mp ((div_le_iff₀ hden_pos).mp hrev)
    have hpos_add : 0 < 1 + lam * r := by positivity
    have hpos_sub : 0 < 1 - lam * r := by nlinarith [norm_nonneg (deriv g 0), norm_nonneg z]
    refine ⟨(le_div_iff₀ hpos_add).mpr ?_, (div_le_iff₀ hpos_sub).mpr ?_⟩
    · nlinarith [hle_both.2]
    · nlinarith [hle_both.1]

/-- Sharp Schwarz–Pick upper modulus bound for an origin-fixing holomorphic self-map of
$B(0, 1)$: for every $z \in B(0, 1)$,
$|g(z)| \le |z| \frac{|g'(0)| + |z|}{1 + |g'(0)| |z|}$. -/
theorem norm_apply_le_mul_div_of_mapsTo_ball_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖g z‖ ≤ ‖z‖ * (‖deriv g 0‖ + ‖z‖) / (1 + ‖deriv g 0‖ * ‖z‖) := by
  have hprod : g z = z * dslope g 0 z := by
    simpa [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero h0 z).symm
  rw [hprod, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (dslope_bounds_of_mapsTo_ball_zero hg hmaps h0 hz).1
    (norm_nonneg z)

/-- Linearized Schwarz–Pick upper modulus bound for an origin-fixing holomorphic self-map of
$B(0, 1)$: for every $z \in B(0, 1)$,
$|g(z)| \le |z| \left(1 - \frac{1 - |z|}{2}(1 - |g'(0)|)\right)$. -/
theorem norm_le_mul_one_sub_of_mapsTo_ball_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖g z‖ ≤ ‖z‖ * (1 - ((1 - ‖z‖) / 2) * (1 - ‖deriv g 0‖)) := by
  have h1 := norm_apply_le_mul_div_of_mapsTo_ball_zero hg hmaps h0 hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlam_le : ‖deriv g 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_ball hg hmaps h0
  have hden_pos : 0 < 1 + ‖deriv g 0‖ * ‖z‖ := by positivity
  have hden_le : 1 + ‖deriv g 0‖ * ‖z‖ ≤ 2 := by nlinarith [norm_nonneg (deriv g 0), norm_nonneg z]
  have hfrac : (‖deriv g 0‖ + ‖z‖) / (1 + ‖deriv g 0‖ * ‖z‖) ≤
      1 - ((1 - ‖z‖) / 2) * (1 - ‖deriv g 0‖) := by
    rw [div_le_iff₀ hden_pos]
    have hdiff : (1 - ((1 - ‖z‖) / 2) * (1 - ‖deriv g 0‖)) * (1 + ‖deriv g 0‖ * ‖z‖) -
        (‖deriv g 0‖ + ‖z‖) =
        (1 - ‖z‖) * (1 - ‖deriv g 0‖) * (2 - (1 + ‖deriv g 0‖ * ‖z‖)) / 2 := by ring
    have hnn : 0 ≤ (1 - ‖z‖) * (1 - ‖deriv g 0‖) * (2 - (1 + ‖deriv g 0‖ * ‖z‖)) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
    linarith
  rw [mul_div_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hfrac (norm_nonneg z))

/-- Sharp Schwarz–Pick lower modulus bound for an origin-fixing holomorphic self-map of
$B(0, 1)$: for every $z \in B(0, 1)$,
$|z| \frac{|g'(0)| - |z|}{1 - |g'(0)| |z|} \le |g(z)|$. -/
theorem norm_ge_mul_div_of_mapsTo_ball_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ * (‖deriv g 0‖ - ‖z‖) / (1 - ‖deriv g 0‖ * ‖z‖) ≤ ‖g z‖ := by
  have hprod : g z = z * dslope g 0 z := by
    simpa [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero h0 z).symm
  rw [hprod, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (dslope_bounds_of_mapsTo_ball_zero hg hmaps h0 hz).2
    (norm_nonneg z)

/-- Linearized Schwarz–Pick lower modulus bound for an origin-fixing holomorphic self-map of
$B(0, 1)$: for every $z \in B(0, 1)$,
$|z| \left(1 - (1 - |g'(0)|) \frac{1 + |z|}{1 - |z|}\right) \le |g(z)|$. -/
theorem norm_ge_mul_one_sub_of_mapsTo_ball_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ * (1 - (1 - ‖deriv g 0‖) * ((1 + ‖z‖) / (1 - ‖z‖))) ≤ ‖g z‖ := by
  have h1 := norm_ge_mul_div_of_mapsTo_ball_zero hg hmaps h0 hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlam_le : ‖deriv g 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_ball hg hmaps h0
  have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hden_pos : 0 < 1 - ‖deriv g 0‖ * ‖z‖ := by
    nlinarith [norm_nonneg (deriv g 0), norm_nonneg z]
  have hfrac : 1 - (1 - ‖deriv g 0‖) * ((1 + ‖z‖) / (1 - ‖z‖)) ≤
      (‖deriv g 0‖ - ‖z‖) / (1 - ‖deriv g 0‖ * ‖z‖) := by
    rw [le_div_iff₀ hden_pos]
    have hdiff : (‖deriv g 0‖ - ‖z‖) -
        (1 - (1 - ‖deriv g 0‖) * ((1 + ‖z‖) / (1 - ‖z‖))) * (1 - ‖deriv g 0‖ * ‖z‖) =
        ‖z‖ * (1 - ‖deriv g 0‖) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) := by
      field_simp [h1mz_pos.ne']; ring
    have hnn : 0 ≤ ‖z‖ * (1 - ‖deriv g 0‖) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) := by positivity
    linarith
  rw [mul_div_assoc] at h1
  exact (mul_le_mul_of_nonneg_left hfrac (norm_nonneg z)).trans h1

/-- Zero-location lower bound for origin-fixing disc self-maps: if $g(0) = 0$ and $g(z) = 0$ at
some nonzero $z \in B(0, 1)$, then $|g'(0)| \le |z|$. -/
theorem norm_deriv_zero_le_norm_of_apply_eq_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) (hgz : g z = 0) :
    ‖deriv g 0‖ ≤ ‖z‖ := by
  have hlow := norm_ge_mul_div_of_mapsTo_ball_zero hg hmaps h0 hz
  rw [hgz, norm_zero] at hlow
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlam_le : ‖deriv g 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_ball hg hmaps h0
  have hden_pos : 0 < 1 - ‖deriv g 0‖ * ‖z‖ := by
    nlinarith [norm_nonneg (deriv g 0), norm_nonneg z]
  have hmul : ‖z‖ * (‖deriv g 0‖ - ‖z‖) ≤ 0 := by
    simpa [zero_mul] using (div_le_iff₀ hden_pos).mp hlow
  linarith [nonpos_of_mul_nonpos_right hmul hz_pos]

end SchwarzPickOriginBounds

/-! ### Doering–Mañé measure preservation for origin-fixing inner functions -/

section DoeringMane

/-- The radial boundary value of every element $f \in H^\infty_b(B(0, 1))$ is a.e.-measurable on
$\mathbb{T}$ with respect to normalized Haar probability measure. -/
theorem aemeasurable_radialBoundaryValue (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    AEMeasurable (radialBoundaryValue f) volume :=
  (integrable_radialBoundaryValue f).aemeasurable

/-- Mean-value identity for radial boundary values: for every $f \in H^\infty_b(B(0, 1))$,
$\int_{\mathbb{T}} f^*(t)\,dt = f(0)$. -/
theorem integral_radialBoundaryValue_eq_apply_zero (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∫ t : UnitAddCircle, radialBoundaryValue f t =
      f.val ⟨0, mem_ball_self zero_lt_one⟩ := by
  have h0 := bcfZeroExtend_eq_poissonIntegral_radial f (mem_ball_self zero_lt_one)
  rw [bcfZeroExtend_of_mem f.val (mem_ball_self zero_lt_one)] at h0
  rw [h0]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by
    simp [poissonKernel_def, Circle.norm_coe])

private lemma hasRadialBoundaryLimitAt_pow {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {t : UnitAddCircle} {L : ℂ} (h : HasRadialBoundaryLimitAt f t L) (k : ℕ) :
    HasRadialBoundaryLimitAt (f ^ k) t (L ^ k) := by
  induction k with
  | zero => simpa using hasRadialBoundaryLimitAt_one t
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

private lemma coe_pow_apply_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (z : ball (0 : ℂ) 1) (k : ℕ) : (f ^ k).val z = (f.val z) ^ k := by
  induction k with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ]; change (f ^ n).val z * f.val z = _; rw [ih]

/-- Positive power moments of an origin-fixing $f \in H^\infty_b(B(0, 1))$ vanish: if $f(0) = 0$
and $1 \le k$, then $\int_{\mathbb{T}} f^*(t)^k\,dt = 0$. -/
theorem integral_pow_radialBoundaryValue_eq_zero_of_apply_zero
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf0 : f.val ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : UnitAddCircle, (radialBoundaryValue f t) ^ k = 0 := by
  have hae : (fun t : UnitAddCircle ↦ (radialBoundaryValue f t) ^ k) =ᵐ[volume]
      radialBoundaryValue (f ^ k) := by
    filter_upwards [fatouRadialLimitProperty f] with t ⟨L, hL⟩
    rw [hL.radialBoundaryValue_eq, (hasRadialBoundaryLimitAt_pow hL k).radialBoundaryValue_eq]
  rw [integral_congr_ae hae, integral_radialBoundaryValue_eq_apply_zero, coe_pow_apply_hInfty,
    hf0, zero_pow (by omega)]

/-- **Doering–Mañé Measure Preservation Theorem**: if $f \in H^\infty_b(B(0, 1))$ is an inner
element fixing the origin ($f(0) = 0$), then the pushforward of normalized Haar probability
measure on $\mathbb{T}$ by $f^*$ equals the canonical arc-length probability measure on the unit
circle $S^1 \subset \mathbb{C}$. -/
theorem map_radialBoundaryValue_eq_map_toCircle {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : IsInnerElement f) (hf0 : f.val ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    Measure.map (radialBoundaryValue f) (volume : Measure UnitAddCircle) =
      Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
        (volume : Measure UnitAddCircle) := by
  classical
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let proj : ℂ → Circle := fun z ↦
    if hz : z ∈ sphere (0 : ℂ) 1 then (⟨z, hz⟩ : Circle) else (1 : Circle)
  have hproj_meas : Measurable proj := by
    have hS : MeasurableSet (sphere (0 : ℂ) 1) :=
      (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).measurableSet
    exact Measurable.dite (f := fun z : sphere (0 : ℂ) 1 ↦ (⟨z.val, z.property⟩ : Circle))
      (g := fun _ : ↑((sphere (0 : ℂ) 1)ᶜ) ↦ (1 : Circle))
      (measurable_subtypeVal.subtype_mk) measurable_const hS
  let ψ : UnitAddCircle → UnitAddCircle := fun t ↦ e.symm (proj (radialBoundaryValue f t))
  have hψ_aemeas : AEMeasurable ψ volume :=
    e.symm.continuous.measurable.comp_aemeasurable
      (hproj_meas.comp_aemeasurable (aemeasurable_radialBoundaryValue f))
  have hψ_ae_eq : (fun t : UnitAddCircle ↦ (AddCircle.toCircle (ψ t) : ℂ)) =ᵐ[volume]
      radialBoundaryValue f := by
    filter_upwards [hf.2] with t ⟨L, hL, hLnorm⟩
    have hmem : radialBoundaryValue f t ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hL.radialBoundaryValue_eq, hLnorm]
    have h1 : (AddCircle.toCircle (ψ t) : ℂ) = (e (ψ t) : ℂ) := by
      rw [AddCircle.homeomorphCircle_apply]
    rw [h1]
    dsimp only [ψ]
    rw [e.apply_symm_apply]
    have hproj_eq : proj (radialBoundaryValue f t) = ⟨radialBoundaryValue f t, hmem⟩ := by
      dsimp only [proj]; exact dite_eq_left hmem
    rw [hproj_eq]
  have hprob : IsProbabilityMeasure (Measure.map ψ (volume : Measure UnitAddCircle)) :=
    (Measure.isProbabilityMeasure_map_iff hψ_aemeas).mpr inferInstance
  let μψ : ProbabilityMeasure UnitAddCircle :=
    (Measure.map ψ (volume : Measure UnitAddCircle)).toProbabilityMeasure
  let μ0 : ProbabilityMeasure UnitAddCircle := AddCircle.haarAddCircle.toProbabilityMeasure
  have hmoments : ∀ n : ℤ,
      ∫ x, AddCircle.fourier (T := 1) n x ∂(μψ : Measure UnitAddCircle) =
        ∫ x, AddCircle.fourier (T := 1) n x ∂(μ0 : Measure UnitAddCircle) := by
    intro n
    simp only [μψ, μ0, Measure.coe_toProbabilityMeasure]
    rw [integral_map hψ_aemeas (AddCircle.fourier (T := 1) n).continuous.aestronglyMeasurable]
    have hhaar : ∫ x, AddCircle.fourier (T := 1) n x ∂(AddCircle.haarAddCircle (T := 1)) =
        if n = 0 then 1 else 0 := by
      simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, Pi.single_apply, eq_comm] using
        congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) 0
    rw [hhaar]
    cases n with
    | ofNat m =>
      cases m with
      | zero => simp
      | succ k =>
        have hpos : Int.ofNat (k + 1) ≠ 0 := by intro h; cases h
        rw [ite_eq_right hpos]
        have hcongr : (fun t : UnitAddCircle ↦
            AddCircle.fourier (T := 1) (Int.ofNat (k + 1)) (ψ t)) =ᵐ[volume]
            fun t ↦ (radialBoundaryValue f t) ^ (k + 1) := by
          filter_upwards [hψ_ae_eq] with t ht
          rw [Int.ofNat_eq_natCast, AddCircle.fourier_apply, natCast_zsmul,
              AddCircle.toCircle_nsmul,
            Circle.coe_pow, ht]
        rw [integral_congr_ae hcongr]
        exact integral_pow_radialBoundaryValue_eq_zero_of_apply_zero hf0 (Nat.succ_pos k)
    | negSucc k =>
      rw [ite_eq_right (Int.negSucc_ne_zero k)]
      have hcongr : (fun t : UnitAddCircle ↦ AddCircle.fourier (T :=
          1) (Int.negSucc k) (ψ t)) =ᵐ[volume]
          fun t ↦ starRingEnd ℂ ((radialBoundaryValue f t) ^ (k + 1)) := by
        filter_upwards [hψ_ae_eq] with t ht
        have h1 : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
        rw [h1, AddCircle.fourier_neg, AddCircle.fourier_apply, natCast_zsmul,
          AddCircle.toCircle_nsmul, Circle.coe_pow, ht]
      rw [integral_congr_ae hcongr, integral_conj,
        integral_pow_radialBoundaryValue_eq_zero_of_apply_zero hf0 (Nat.succ_pos k), map_zero]
  have hμ_eq : μψ = μ0 :=
    MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_fourier_eq hmoments
  have hmap_ψ : Measure.map ψ (volume : Measure UnitAddCircle) =
      (volume : Measure UnitAddCircle) := by
    have hcoe_eq :=
      congrArg (fun ν : ProbabilityMeasure UnitAddCircle ↦ (ν : Measure UnitAddCircle)) hμ_eq
    simpa [μψ, μ0, volume_unitAddCircle_eq_haar] using hcoe_eq
  calc Measure.map (radialBoundaryValue f) (volume : Measure UnitAddCircle)
      = Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle (ψ t) : ℂ))
          (volume : Measure UnitAddCircle) := Measure.map_congr hψ_ae_eq.symm
    _ = Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
          (Measure.map ψ (volume : Measure UnitAddCircle)) :=
        (AEMeasurable.map_map_of_aemeasurable continuous_toCircle_coe.aemeasurable hψ_aemeas).symm
    _ = Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
          (volume : Measure UnitAddCircle) := by rw [hmap_ψ]

/-- Integral change-of-variables corollary of Doering–Mañé measure preservation: for every
origin-fixing inner function $f \in H^\infty_b(B(0, 1))$ and every observable $\varphi : \mathbb{C}
\to E$ strongly measurable with respect to the circle pushforward measure,
$\int_{\mathbb{T}} \varphi(f^*(t))\,dt = \int_{\mathbb{T}} \varphi(e^{2\pi i t})\,dt$. -/
theorem integral_comp_radialBoundaryValue_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : IsInnerElement f)
    (hf0 : f.val ⟨0, mem_ball_self zero_lt_one⟩ = 0) {φ : ℂ → E}
    (hφ : AEStronglyMeasurable φ
      (Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
        (volume : Measure UnitAddCircle))) :
    ∫ t : UnitAddCircle, φ (radialBoundaryValue f t) =
      ∫ t : UnitAddCircle, φ (AddCircle.toCircle t : ℂ) := by
  have hmap := map_radialBoundaryValue_eq_map_toCircle hf hf0
  rw [← integral_map (aemeasurable_radialBoundaryValue f) (hmap.symm ▸ hφ), hmap,
    integral_map continuous_toCircle_coe.aemeasurable hφ]

end DoeringMane

/-! ### Composition in $H^\infty_b(B(0, 1))$, Littlewood subordination, and Ryff's theorem -/

section CompositionLittlewoodAndRyff

/-- Composition $f \circ g \in H^\infty_b(B(0, 1))$ of $f, g \in H^\infty_b(B(0, 1))$ when $g$ maps
the open unit disc into itself. -/
noncomputable def compHInfty (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hg : ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1) :
    HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg
    ⟨f.property.comp g.property fun z hz ↦ by
        rw [bcfZeroExtend_of_mem g.val hz]; exact hg ⟨z, hz⟩,
      ‖f‖, norm_nonneg f, fun z _ ↦ norm_bcfZeroExtend_le_norm f _⟩

/-- Explicit definition of `PaperLib.Complex.compHInfty`. -/
theorem compHInfty_def (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hg : ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1) :
    compHInfty f g hg =
      toHInftyBanachAlg
        ⟨f.property.comp g.property fun z hz ↦ by
            rw [bcfZeroExtend_of_mem g.val hz]; exact hg ⟨z, hz⟩,
          ‖f‖, norm_nonneg f, fun z _ ↦ norm_bcfZeroExtend_le_norm f _⟩ := by rfl

/-- Pointwise evaluation of `PaperLib.Complex.compHInfty` on $B(0, 1)$. -/
@[simp, grind =]
theorem coe_compHInfty_apply (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hg : ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1) (z : ball (0 : ℂ) 1) :
    (compHInfty f g hg).val z = f.val ⟨g.val z, hg z⟩ := by
  change bcfZeroExtend f.val (bcfZeroExtend g.val z.val) = f.val ⟨g.val z, hg z⟩
  rw [bcfZeroExtend_of_mem g.val z.property, bcfZeroExtend_of_mem f.val (hg z)]

/-- Composition in $H^\infty_b(B(0, 1))$ is norm-contractive: $\|f \circ g\| \le \|f\|$. -/
theorem norm_compHInfty_le (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hg : ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1) :
    ‖compHInfty f g hg‖ ≤ ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_
  change ‖(compHInfty f g hg).val z‖ ≤ ‖f‖
  rw [coe_compHInfty_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨g.val z, hg z⟩

/-- Schwarz-lemma self-map criterion: any $g \in H^\infty_b(B(0, 1))$ with $\|g\| \le 1$ and
$g(0) = 0$ maps $B(0, 1)$ into $B(0, 1)$. -/
theorem mapsTo_ball_of_norm_le_one_apply_zero {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg_norm : ‖g‖ ≤ 1) (hg0 : g.val ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1 := fun z ↦ by
  have hmaps : MapsTo (bcfZeroExtend g.val) (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun w _ ↦
    mem_closedBall_zero_iff.mpr ((norm_bcfZeroExtend_le_norm g w).trans hg_norm)
  have h0 : bcfZeroExtend g.val 0 = 0 := by
    rw [bcfZeroExtend_of_mem g.val (mem_ball_self zero_lt_one), hg0]
  have hle := Complex.norm_le_norm_of_mapsTo_ball g.property hmaps h0
      (mem_ball_zero_iff.mp z.property)
  rw [bcfZeroExtend_of_mem g.val z.property] at hle
  exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp z.property))

/-- **Littlewood Subordination Principle ($H^2$ form)**: if $f, g \in H^\infty_b(B(0, 1))$ with
$g(B(0, 1)) \subseteq B(0, 1)$ and $g(0) = 0$, then
$\int_{\mathbb{T}} \|(f \circ g)^*(t)\|^2\,dt \le \int_{\mathbb{T}} \|f^*(t)\|^2\,dt$. -/
theorem integral_norm_sq_radialBoundaryValue_comp_le
    (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hg : ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1)
    (hg0 : g.val ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    ∫ t : UnitAddCircle, ‖radialBoundaryValue (compHInfty f g hg) t‖ ^ 2 ≤
      ∫ t : UnitAddCircle, ‖radialBoundaryValue f t‖ ^ 2 := by
  have hdens_int := integrable_norm_sq_radialBoundaryValue f
  have hdens_meas : AEMeasurable
      (fun s : UnitAddCircle ↦ ENNReal.ofReal (‖radialBoundaryValue f s‖ ^ 2)) volume :=
    hdens_int.aemeasurable.ennreal_ofReal
  let νT : Measure UnitAddCircle :=
    volume.withDensity fun s ↦ ENNReal.ofReal (‖radialBoundaryValue f s‖ ^ 2)
  have hνT_fin : IsFiniteMeasure νT :=
    isFiniteMeasure_withDensity_ofReal hdens_int.hasFiniteIntegral
  let μ : Measure Circle := νT.map AddCircle.toCircle
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map νT AddCircle.toCircle
  let H : ℂ → ℂ := μ.herglotzTransform
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := μ.differentiableOn_herglotzTransform
  have hH_re : ∀ w ∈ ball (0 : ℂ) 1, (H w).re =
      ∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) * ‖radialBoundaryValue f s‖ ^ 2 := by
    intro w hw
    have hcontK : Continuous fun ζ : Circle ↦ ((ζ : ℂ) + w) / ((ζ : ℂ) - w) :=
      (continuous_subtypeVal.add continuous_const).div
        (continuous_subtypeVal.sub continuous_const) fun ζ h0 ↦ by
          rw [sub_eq_zero] at h0
          have h1 : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
          have h2 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
          rw [h0] at h1; linarith
    have hintK : Integrable (fun ζ : Circle ↦ ((ζ : ℂ) + w) / ((ζ : ℂ) - w)) μ :=
      hcontK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show H w = ∫ ζ : Circle, ((ζ : ℂ) + w) / ((ζ : ℂ) - w) ∂μ from μ.herglotzTransform_def w,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintK]
    have hre_eq : ∀ ζ : Circle, (((ζ : ℂ) + w) / ((ζ : ℂ) - w)).re = poissonKernel 0 w (ζ : ℂ) :=
      fun ζ ↦ by rw [poissonKernel_eq_re_herglotzRieszKernel]; simp [herglotzRieszKernel_def]
    simp_rw [Complex.reCLM_apply, hre_eq]
    have hcontP : Continuous fun ζ : Circle ↦ poissonKernel 0 w (ζ : ℂ) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
        (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
        continuous_subtypeVal fun ζ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    rw [integral_map AddCircle.continuous_toCircle.aemeasurable hcontP.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    change (ENNReal.ofReal (‖radialBoundaryValue f s‖ ^ 2)).toReal *
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) = _
    rw [ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
  have hH0_re : (H 0).re = ∫ s : UnitAddCircle, ‖radialBoundaryValue f s‖ ^ 2 := by
    rw [hH_re 0 (mem_ball_self zero_lt_one)]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp [poissonKernel_def, Circle.norm_coe])
  have hrad_le : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t : UnitAddCircle,
        ‖bcfZeroExtend (compHInfty f g hg).val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2 ≤
          ∫ s : UnitAddCircle, ‖radialBoundaryValue f s‖ ^ 2 := by
    intro r ⟨hr0, hr1⟩
    let F : ℂ → ℂ := fun z ↦ H (bcfZeroExtend g.val z)
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
      hH_diff.comp g.property fun z hz ↦ by
        rw [bcfZeroExtend_of_mem g.val hz]; exact hg ⟨z, hz⟩
    have hF_cl : DiffContOnCl ℂ F (ball (0 : ℂ) |r|) := by
      rw [abs_of_pos hr0]
      exact (hF_diff.mono (closedBall_subset_ball hr1)).diffContOnCl_ball Subset.rfl
    have hmean : ∫ t : UnitAddCircle, F ((r : ℂ) * (AddCircle.toCircle t : ℂ)) = H 0 := by
      rw [volume_unitAddCircle_eq_haar]
      have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) F 0 r
      simp only [add_zero] at htr
      rw [htr, hF_cl.circleAverage]; dsimp [F]
      rw [bcfZeroExtend_of_mem g.val (mem_ball_self zero_lt_one), hg0]
    have hcont_F : Continuous (fun t : UnitAddCircle ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ))) :=
      hF_diff.continuousOn.comp_continuous (continuous_const.mul continuous_toCircle_coe)
        fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t
    have hre_mean : ∫ t : UnitAddCircle, (F ((r : ℂ) * (AddCircle.toCircle t : ℂ))).re =
        ∫ s : UnitAddCircle, ‖radialBoundaryValue f s‖ ^ 2 := by
      rw [← hH0_re, ← hmean, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (hcont_F.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]; rfl
    have hcont_fg : Continuous (fun t : UnitAddCircle ↦
        ‖bcfZeroExtend (compHInfty f g hg).val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2) :=
      (((compHInfty f g hg).property.continuousOn.comp_continuous
        (continuous_const.mul continuous_toCircle_coe)
        fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t).norm.pow 2)
    rw [← hre_mean]
    refine integral_mono
      (hcont_fg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((Complex.continuous_re.comp hcont_F).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun t ↦ ?_
    have hrt : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 :=
      mul_toCircle_mem_ball_aux hr0.le hr1 t
    have hgt : g.val ⟨(r : ℂ) * (AddCircle.toCircle t : ℂ), hrt⟩ ∈ ball (0 : ℂ) 1 := hg _
    dsimp only [F]
    rw [bcfZeroExtend_of_mem (compHInfty f g hg).val hrt, coe_compHInfty_apply,
      bcfZeroExtend_of_mem g.val hrt, hH_re _ hgt, ← bcfZeroExtend_of_mem f.val hgt]
    exact norm_sq_le_integral_poissonKernel_norm_sq f hgt
  have hlim : Tendsto (fun r : ℝ ↦
      ∫ t : UnitAddCircle,
        ‖bcfZeroExtend (compHInfty f g hg).val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ t : UnitAddCircle, ‖radialBoundaryValue (compHInfty f g hg) t‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖compHInfty f g hg‖ ^ 2) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (((compHInfty f g hg).property.continuousOn.comp_continuous
        (continuous_const.mul continuous_toCircle_coe)
        fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t).norm.pow 2).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
      exact Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_bcfZeroExtend_le_norm _ _) 2
    · filter_upwards [fatouRadialLimitProperty (compHInfty f g hg)] with t ⟨L, hL⟩
      rw [hL.radialBoundaryValue_eq]
      exact (tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL)).pow 2
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact hrad_le r hr)

/-- $L^2$-norm characterization of inner elements: $f \in H^\infty_b(B(0, 1))$ is inner if and
only if $\|f\| \le 1$ and $\int_{\mathbb{T}} \|f^*(t)\|^2\,dt = 1$. -/
theorem isInnerElement_iff_norm_le_one_and_integral_norm_sq_eq_one
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsInnerElement f ↔
      ‖f‖ ≤ 1 ∧ ∫ t : UnitAddCircle, ‖radialBoundaryValue f t‖ ^ 2 = 1 := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    have hae : (fun t : UnitAddCircle ↦ ‖radialBoundaryValue f t‖ ^ 2) =ᵐ[volume]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hf.2] with t ⟨L, hL, hL1⟩
      rw [hL.radialBoundaryValue_eq, hL1, one_pow]
    rw [integral_congr_ae hae]; simp [volume_unitAddCircle_eq_haar]
  · rintro ⟨hf1, hint1⟩
    refine ⟨hf1, ?_⟩
    have hsq_int := integrable_norm_sq_radialBoundaryValue f
    have hnn : 0 ≤ᵐ[volume] fun t : UnitAddCircle ↦ 1 - ‖radialBoundaryValue f t‖ ^ 2 :=
      Eventually.of_forall fun t ↦ by
        change (0 : ℝ) ≤ 1 - ‖radialBoundaryValue f t‖ ^ 2
        have hle : ‖radialBoundaryValue f t‖ ≤ 1 := (norm_radialBoundaryValue_le_norm f t).trans hf1
        nlinarith [norm_nonneg (radialBoundaryValue f t)]
    have hzero_int : ∫ t : UnitAddCircle, (1 - ‖radialBoundaryValue f t‖ ^ 2) = 0 := by
      rw [integral_sub (integrable_const 1) hsq_int, hint1]; simp [volume_unitAddCircle_eq_haar]
    have hae_zero : (fun t : UnitAddCircle ↦ 1 - ‖radialBoundaryValue f t‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hsq_int)).mp hzero_int
    filter_upwards [fatouRadialLimitProperty f, hae_zero] with t ⟨L, hL⟩ ht0
    refine ⟨L, hL, ?_⟩
    have h1 : 1 - ‖radialBoundaryValue f t‖ ^ 2 = 0 := ht0
    rw [hL.radialBoundaryValue_eq] at h1; nlinarith [norm_nonneg L]

private noncomputable def dilateHInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg
    ⟨f.property.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun z hz ↦ by
        change (r : ℂ) * z ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z],
      ‖f‖, norm_nonneg f, fun z _ ↦ norm_bcfZeroExtend_le_norm f _⟩

private lemma radialBoundaryValue_dilateHInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : UnitAddCircle) :
    radialBoundaryValue (dilateHInfty f hr0 hr1) t =
      bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ bcfZeroExtend f.val ((r : ℂ) * z))
      (AddCircle.toCircle t : ℂ) :=
    (f.property.differentiableAt (isOpen_ball.mem_nhds
      (mul_toCircle_mem_ball_aux hr0.le hr1 t))).continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt
  exact (hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
    _ hcont).radialBoundaryValue_eq

private lemma sqrt_radial_norm_sq_le_comp_add_err
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg_in : IsInnerElement g)
    (hg0 : g.val ⟨0, mem_ball_self zero_lt_one⟩ = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let hg := mapsTo_ball_of_norm_le_one_apply_zero hg_in.1 hg0
    Real.sqrt (∫ t : UnitAddCircle,
        ‖bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2) ≤
      Real.sqrt (∫ t : UnitAddCircle, ‖radialBoundaryValue (compHInfty f g hg) t‖ ^ 2) +
        Real.sqrt (∫ t : UnitAddCircle,
          ‖radialBoundaryValue f t -
            bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2) := by
  classical
  intro hg
  let fg := compHInfty f g hg
  let dr := dilateHInfty f hr0 hr1
  let dgr := compHInfty dr g hg
  have hdil_comp_radial : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue dgr t = bcfZeroExtend f.val ((r : ℂ) * radialBoundaryValue g t) := by
    filter_upwards [hg_in.2] with t ⟨L, hL, hL1⟩
    have hrL_mem : (r : ℂ) * L ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, hL1, mul_one]; exact hr1
    have hcont : ContinuousAt (fun z : ℂ ↦ bcfZeroExtend f.val ((r : ℂ) * z)) L :=
      (f.property.differentiableAt (isOpen_ball.mem_nhds hrL_mem)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    have hlim : HasRadialBoundaryLimitAt dgr t (bcfZeroExtend f.val ((r : ℂ) * L)) := by
      rw [hasRadialBoundaryLimitAt_iff]
      refine (hcont.tendsto.comp (hasRadialBoundaryLimitAt_iff.mp hL)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      have hmem := mul_toCircle_mem_ball_aux hρ0.le hρ1 t
      change bcfZeroExtend f.val
          ((r : ℂ) * bcfZeroExtend g.val ((ρ : ℂ) * (AddCircle.toCircle t : ℂ))) =
        bcfZeroExtend dgr.val ((ρ : ℂ) * (AddCircle.toCircle t : ℂ))
      rw [bcfZeroExtend_of_mem g.val hmem, bcfZeroExtend_of_mem dgr.val hmem, coe_compHInfty_apply]
      rfl
    rw [hlim.radialBoundaryValue_eq, hL.radialBoundaryValue_eq]
  have hdm : ∫ t : UnitAddCircle, ‖radialBoundaryValue dgr t‖ ^ 2 =
      ∫ t : UnitAddCircle, ‖bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2 := by
    have hcongr : ∫ t : UnitAddCircle, ‖radialBoundaryValue dgr t‖ ^ 2 =
        ∫ t : UnitAddCircle, ‖bcfZeroExtend f.val ((r : ℂ) * radialBoundaryValue g t)‖ ^ 2 :=
      integral_congr_ae (hdil_comp_radial.mono fun t ht ↦ by
        change ‖radialBoundaryValue dgr t‖ ^ 2 = _; rw [ht])
    rw [hcongr]
    let U : Set ℂ := ball (0 : ℂ) (1 / r)
    have hcont_φ : ContinuousOn (fun z : ℂ ↦ ‖bcfZeroExtend f.val ((r : ℂ) * z)‖ ^ 2) U :=
      ((f.property.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
        change (r : ℂ) * z ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        have hlt : ‖z‖ < 1 / r := mem_ball_zero_iff.mp hz
        exact (mul_lt_mul_of_pos_left hlt hr0).trans_eq (mul_one_div_cancel hr0.ne')).norm.pow 2)
    have hmeas_φ : AEStronglyMeasurable (fun z : ℂ ↦ ‖bcfZeroExtend f.val ((r : ℂ) * z)‖ ^ 2)
        (Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
          (volume : Measure UnitAddCircle)) := by
      have hsupp : ∀ᵐ z ∂Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
          (volume : Measure UnitAddCircle), z ∈ U := by
        refine (ae_map_iff continuous_toCircle_coe.aemeasurable isOpen_ball.measurableSet).mpr ?_
        exact Eventually.of_forall fun t ↦ by
          change (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) (1 / r)
          rw [mem_ball_zero_iff, Circle.norm_coe, lt_div_iff₀ hr0, one_mul]; exact hr1
      have hpiece : Measurable
          (U.piecewise (fun z : ℂ ↦ ‖bcfZeroExtend f.val ((r : ℂ) * z)‖ ^ 2) (fun _ ↦ 0)) :=
        hcont_φ.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
      exact hpiece.stronglyMeasurable.aestronglyMeasurable.congr
        (hsupp.mono fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz)
    exact integral_comp_radialBoundaryValue_eq hg_in hg0 hmeas_φ
  have hsub_comp : compHInfty (f - dr) g hg = fg - dgr := by
    apply Subtype.ext; ext z
    change (compHInfty (f - dr) g hg).val z = fg.val z - dgr.val z
    simp [fg, dgr]
  have hdiff_rad : (fun t : UnitAddCircle ↦ radialBoundaryValue (f - dr) t) =ᵐ[volume]
      fun t ↦ radialBoundaryValue f t -
        bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
    filter_upwards [fatouRadialLimitProperty f, fatouRadialLimitProperty dr]
      with t ⟨Lf, hLf⟩ ⟨Ld, hLd⟩
    have hsub_L : HasRadialBoundaryLimitAt (f - dr) t (Lf - Ld) := by
      simpa [sub_eq_add_neg, neg_one_smul] using hLf.add (hLd.smul (-1))
    rw [hsub_L.radialBoundaryValue_eq, hLf.radialBoundaryValue_eq,
      ← hLd.radialBoundaryValue_eq, radialBoundaryValue_dilateHInfty f hr0 hr1 t]
  have hdiff_comp_rad :
      (fun t : UnitAddCircle ↦ radialBoundaryValue (compHInfty (f - dr) g hg) t) =ᵐ[volume]
        fun t ↦ radialBoundaryValue fg t - radialBoundaryValue dgr t := by
    rw [hsub_comp]
    filter_upwards [fatouRadialLimitProperty fg, fatouRadialLimitProperty dgr]
      with t ⟨L1, hL1⟩ ⟨L2, hL2⟩
    have hsub_L : HasRadialBoundaryLimitAt (fg - dgr) t (L1 - L2) := by
      simpa [sub_eq_add_neg, neg_one_smul] using hL1.add (hL2.smul (-1))
    rw [hsub_L.radialBoundaryValue_eq, hL1.radialBoundaryValue_eq, hL2.radialBoundaryValue_eq]
  have hmem_fg : MemLp (radialBoundaryValue fg) 2 volume :=
    MemLp.of_bound (integrable_radialBoundaryValue fg).aestronglyMeasurable ‖fg‖
      (Eventually.of_forall (norm_radialBoundaryValue_le_norm fg))
  have hmem_dgr : MemLp (radialBoundaryValue dgr) 2 volume :=
    MemLp.of_bound (integrable_radialBoundaryValue dgr).aestronglyMeasurable ‖dgr‖
      (Eventually.of_forall (norm_radialBoundaryValue_le_norm dgr))
  let u1 : Lp ℂ 2 (volume : Measure UnitAddCircle) := hmem_fg.toLp (radialBoundaryValue fg)
  let u2 : Lp ℂ 2 (volume : Measure UnitAddCircle) := hmem_dgr.toLp (radialBoundaryValue dgr)
  have htri : ‖u2‖ ≤ ‖u1‖ + ‖u1 - u2‖ := by
    rw [norm_sub_rev u1 u2]; exact norm_le_norm_add_norm_sub' u2 u1
  have hnorm_eq (h : HInftyBanachAlg (ball (0 : ℂ) 1))
      (hm : MemLp (radialBoundaryValue h) 2 volume) :
      ‖hm.toLp (radialBoundaryValue h)‖ =
        Real.sqrt (∫ t : UnitAddCircle, ‖radialBoundaryValue h t‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    congr 1
    exact integral_congr_ae (hm.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hnorm_sub : ‖u1 - u2‖ =
      Real.sqrt (∫ t : UnitAddCircle,
        ‖radialBoundaryValue (compHInfty (f - dr) g hg) t‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u1 u2, hmem_fg.coeFn_toLp, hmem_dgr.coeFn_toLp,
      hdiff_comp_rad] with t hsub h1 h2 h3
    change ‖(u1 - u2) t‖ ^ 2 = _
    rw [hsub, Pi.sub_apply, h1, h2, h3]
  rw [hnorm_eq fg hmem_fg, hnorm_eq dgr hmem_dgr, hnorm_sub, hdm] at htri
  have hsub_le := integral_norm_sq_radialBoundaryValue_comp_le (f - dr) g hg hg0
  have hdiff_int : ∫ t : UnitAddCircle, ‖radialBoundaryValue (f - dr) t‖ ^ 2 =
      ∫ t : UnitAddCircle,
        ‖radialBoundaryValue f t -
          bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2 :=
    integral_congr_ae (hdiff_rad.mono fun t ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)
  rw [hdiff_int] at hsub_le
  exact htri.trans (add_le_add_right (Real.sqrt_le_sqrt hsub_le) _)

/-- **Ryff's Composition Theorem**: if $f, g \in H^\infty_b(B(0, 1))$ are inner elements with
$g(0) = 0$, then the composition $f \circ g$ is also an inner element. -/
theorem IsInnerElement.comp {f g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : IsInnerElement f) (hg_in : IsInnerElement g)
    (hg0 : g.val ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    IsInnerElement (compHInfty f g (mapsTo_ball_of_norm_le_one_apply_zero hg_in.1 hg0)) := by
  let hg := mapsTo_ball_of_norm_le_one_apply_zero hg_in.1 hg0
  let fg := compHInfty f g hg
  rw [isInnerElement_iff_norm_le_one_and_integral_norm_sq_eq_one]
  refine ⟨(norm_compHInfty_le f g hg).trans hf.1, le_antisymm ?_ ?_⟩
  · have hsub := integral_norm_sq_radialBoundaryValue_comp_le f g hg hg0
    rwa [(isInnerElement_iff_norm_le_one_and_integral_norm_sq_eq_one.mp hf).2] at hsub
  · have hfg_nn : 0 ≤ ∫ t : UnitAddCircle, ‖radialBoundaryValue fg t‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hlim_L : Tendsto (fun r : ℝ ↦
        Real.sqrt (∫ t : UnitAddCircle,
          ‖bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hint : Tendsto (fun r : ℝ ↦
          ∫ t : UnitAddCircle, ‖bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 (∫ t : UnitAddCircle, ‖radialBoundaryValue f t‖ ^ 2)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖ ^ 2) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          exact ((f.property.continuousOn.comp_continuous
              (continuous_const.mul continuous_toCircle_coe)
            fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t).norm.pow 2).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
          exact Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_bcfZeroExtend_le_norm f _) 2
        · filter_upwards [fatouRadialLimitProperty f] with t ⟨L, hL⟩
          rw [hL.radialBoundaryValue_eq]
          exact (tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL)).pow 2
      rw [(isInnerElement_iff_norm_le_one_and_integral_norm_sq_eq_one.mp hf).2] at hint
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hint
    have hlim_err : Tendsto (fun r : ℝ ↦
        Real.sqrt (∫ t : UnitAddCircle,
          ‖radialBoundaryValue f t -
            bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hint : Tendsto (fun r : ℝ ↦
          ∫ t : UnitAddCircle,
            ‖radialBoundaryValue f t -
              bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 (∫ _ : UnitAddCircle, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * ‖f‖) ^ 2) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          have hc : Continuous (fun t : UnitAddCircle ↦
              bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))) :=
            f.property.continuousOn.comp_continuous (continuous_const.mul continuous_toCircle_coe)
              fun t ↦ mul_toCircle_mem_ball_aux hr0.le hr1 t
          exact (((integrable_radialBoundaryValue f).aestronglyMeasurable.sub
            hc.aestronglyMeasurable).norm.pow 2)
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
          exact Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hle : ‖radialBoundaryValue f t -
                bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ≤ 2 * ‖f‖ :=
              (norm_sub_le _ _).trans (by
                linarith [norm_radialBoundaryValue_le_norm f t, norm_bcfZeroExtend_le_norm f
                  ((r : ℂ) * (AddCircle.toCircle t : ℂ))])
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        · filter_upwards [fatouRadialLimitProperty f] with t ⟨L, hL⟩
          rw [hL.radialBoundaryValue_eq]
          have hsub : Tendsto (fun r : ℝ ↦
              L - bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
              (𝓝[<] (1 : ℝ)) (𝓝 (L - L)) :=
            tendsto_const_nhds.sub (hasRadialBoundaryLimitAt_iff.mp hL)
          simpa using (hsub.norm).pow 2
      simp only [integral_zero] at hint
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hint
    have hsqrt_ge : 1 ≤ Real.sqrt (∫ t : UnitAddCircle, ‖radialBoundaryValue fg t‖ ^ 2) := by
      have hlim_R : Tendsto (fun r : ℝ ↦
          Real.sqrt (∫ t : UnitAddCircle, ‖radialBoundaryValue fg t‖ ^ 2) +
            Real.sqrt (∫ t : UnitAddCircle,
              ‖radialBoundaryValue f t -
                bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2))
          (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt (∫ t : UnitAddCircle, ‖radialBoundaryValue fg t‖ ^ 2))) := by
        simpa using tendsto_const_nhds.add hlim_err
      exact le_of_tendsto_of_tendsto hlim_L hlim_R (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact sqrt_radial_norm_sq_le_comp_add_err hg_in hg0 hr0 hr1)
    have hsq := pow_le_pow_left₀ zero_le_one hsqrt_ge 2
    rwa [one_pow, Real.sq_sqrt hfg_nn] at hsq

end CompositionLittlewoodAndRyff

/-! ### Strong $L^2$ and $L^1$ convergence for locally uniformly convergent inner functions -/

section RadonRieszBoundaryConvergence

private lemma fourierCoeff_eq_circleIntegral_half (x : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr x k =
      ((2 : ℝ) ^ k : ℂ) *
        ∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (-(k : ℤ)) t •
            x.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ))
          ∂AddCircle.haarAddCircle := by
  have h12_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hsum_abs : Summable (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr x n‖ * (1 / 2 : ℝ) ^ n) := by
    refine (summable_geometric_of_lt_one h12_pos.le h12_lt).mul_left ‖x‖ |>.of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    rw [TauCeti.hardyBasis_repr]
    exact mul_le_mul_of_nonneg_right (x.norm_fourierCoeff_le n) (by positivity)
  let g : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ x.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)),
      x.analyticOnNhd_diskFunction.continuousOn.comp_continuous
        (continuous_const.mul continuous_toCircle_coe)
        fun t ↦ mul_toCircle_mem_ball_aux h12_pos.le h12_lt t⟩
  have hsumm : Summable (fun n : ℕ ↦ (TauCeti.hardyBasis.repr x n * ((1 / 2 : ℝ) : ℂ) ^ n) •
      AddCircle.fourier (T := 1) (n : ℤ)) :=
    Summable.of_norm_bounded hsum_abs fun n ↦ by
      rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg
          h12_pos.le]
  have hg_eq : g = ∑' n : ℕ, (TauCeti.hardyBasis.repr x n * ((1 / 2 : ℝ) : ℂ) ^ n) •
      AddCircle.fourier (T := 1) (n : ℤ) := by
    ext t; rw [tsum_apply hsumm t]
    have hdisk := (x.hasSum_diskFunction (mem_ball_zero_iff.mp
      (mul_toCircle_mem_ball_aux h12_pos.le h12_lt t))).tsum_eq
    change x.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)) = _
    rw [← hdisk]
    refine tsum_congr fun n ↦ ?_
    simp only [smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow, TauCeti.hardyBasis_repr]; ring
  have htoLp : ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ g =
      ∑' n : ℕ, (TauCeti.hardyBasis.repr x n * ((1 / 2 : ℝ) : ℂ) ^ n) •
        AddCircle.fourierBasis (T := 1) (n : ℤ) := by
    rw [hg_eq, ContinuousLinearMap.map_tsum _ hsumm]
    congr 1; funext n; simp [AddCircle.coe_fourierBasis]
  have hsumm_L2 : Summable (fun n : ℕ ↦ (TauCeti.hardyBasis.repr x n * ((1 / 2 : ℝ) : ℂ) ^ n) •
      AddCircle.fourierBasis (T := 1) (n : ℤ)) :=
    Summable.of_norm_bounded hsum_abs fun n ↦ by
      rw [norm_smul, (AddCircle.fourierBasis (T :=
          1)).orthonormal.1 (n : ℤ), mul_one, norm_mul, norm_pow,
        Complex.norm_of_nonneg h12_pos.le]
  have hfc : ∫ t : UnitAddCircle, AddCircle.fourier (T :=
      1) (-(k : ℤ)) t • g t ∂AddCircle.haarAddCircle =
      TauCeti.hardyBasis.repr x k * ((1 / 2 : ℝ) : ℂ) ^ k := by
    change AddCircle.fourierCoeff (g : UnitAddCircle → ℂ) (k : ℤ) = _
    rw [← AddCircle.fourierCoeff_toLp (T := 1) (f := g) (k : ℤ), ← AddCircle.fourierBasis_repr,
      HilbertBasis.repr_apply_apply, htoLp, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hsumm_L2,
      tsum_eq_single k fun m hm ↦ by
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
          (orthonormal_iff_ite.mp
            (AddCircle.fourierBasis (T := 1)).orthonormal (k : ℤ) (m : ℤ)).trans
            (ite_eq_right (by omega)), mul_zero],
      innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
      inner_self_eq_one_of_norm_eq_one
        ((AddCircle.fourierBasis (T := 1)).orthonormal.1 (k : ℤ)),
      mul_one]
  change _ = ((2 : ℝ) ^ k : ℂ) *
    ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-(k : ℤ)) t • g t ∂AddCircle.haarAddCircle
  rw [hfc, ← mul_assoc, mul_comm (((2 : ℝ) ^ k : ℂ)), mul_assoc]
  have hcancel : (((1 / 2 : ℝ) : ℂ) ^ k) * ((2 : ℝ) ^ k : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow]; norm_num
  rw [mul_comm (((2 : ℝ) ^ k : ℂ)), hcancel, mul_one]

private lemma norm_hardySpace_eq_one_of_isInnerElement
    {H : HInftyBanachAlg (ball (0 : ℂ) 1)} {x : TauCeti.HardySpace}
    (hH : IsInnerElement H)
    (hx_ae : ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ)
      =ᵐ[AddCircle.haarAddCircle] radialBoundaryValue H) : ‖x‖ = 1 := by
  have hsq : ‖x‖ ^ 2 = 1 := by
    rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
    have h1 : ∫ t : UnitAddCircle,
        ‖((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) t‖ ^ 2
        ∂AddCircle.haarAddCircle =
        ∫ t : UnitAddCircle, ‖radialBoundaryValue H t‖ ^ 2 ∂AddCircle.haarAddCircle :=
      integral_congr_ae (hx_ae.mono fun t ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)
    rw [h1, ← volume_unitAddCircle_eq_haar]
    exact (isInnerElement_iff_norm_le_one_and_integral_norm_sq_eq_one.mp hH).2
  nlinarith [norm_nonneg x]

private lemma tendsto_inner_of_unit_and_tendsto_repr
    {xF : ℕ → TauCeti.HardySpace} {xG : TauCeti.HardySpace}
    (hnorm_xF : ∀ n, ‖xF n‖ = 1) (hnorm_xG : ‖xG‖ = 1)
    (hcoeff_lim : ∀ k : ℕ,
      Tendsto (fun n ↦ TauCeti.hardyBasis.repr (xF n) k) atTop
        (𝓝 (TauCeti.hardyBasis.repr xG k))) :
    Tendsto (fun n ↦ ⟪xF n, xG⟫_ℂ) atTop (𝓝 (1 : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := ((TauCeti.hardyBasis.hasSum_repr xG).eventually
    (Metric.ball_mem_nhds xG (show 0 < ε / 4 by positivity))).exists
  let pS : TauCeti.HardySpace := ∑ k ∈ s, (TauCeti.hardyBasis.repr xG k) • TauCeti.hardyBasis k
  have hpS_norm : ‖xG - pS‖ < ε / 4 := by
    rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hs
  have hfin_lim : Tendsto (fun n ↦ ⟪xF n, pS⟫_ℂ) atTop (𝓝 ⟪xG, pS⟫_ℂ) := by
    have hexp (y : TauCeti.HardySpace) :
        ⟪y, pS⟫_ℂ = ∑ k ∈ s,
          TauCeti.hardyBasis.repr xG k * starRingEnd ℂ (TauCeti.hardyBasis.repr y k) := by
      dsimp only [pS]
      rw [inner_sum (𝕜 := ℂ) (E := TauCeti.HardySpace)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
        ← inner_conj_symm (𝕜 := ℂ) (E := TauCeti.HardySpace), ← HilbertBasis.repr_apply_apply]
    simp_rw [hexp]
    clear hexp hpS_norm pS hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (tendsto_const_nhds.mul
        (Complex.continuous_conj.continuousAt.tendsto.comp (hcoeff_lim a))).add ih
  filter_upwards [Metric.tendsto_nhds.mp hfin_lim (ε / 2) (half_pos hε)] with n hn
  have hG1 : ⟪xG, xG⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm_xG]; norm_num
  rw [dist_eq_norm, ← hG1]
  have hsplit : ⟪xF n, xG⟫_ℂ - ⟪xG, xG⟫_ℂ =
      ⟪xF n, xG - pS⟫_ℂ + (⟪xF n, pS⟫_ℂ - ⟪xG, pS⟫_ℂ) - ⟪xG, xG - pS⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right]; ring
  rw [hsplit]
  have h1 : ‖⟪xF n, xG - pS⟫_ℂ‖ < ε / 4 :=
    (norm_inner_le_norm (xF n) (xG - pS)).trans_lt (by rw [hnorm_xF n, one_mul]; exact hpS_norm)
  have h2 : ‖⟪xF n, pS⟫_ℂ - ⟪xG, pS⟫_ℂ‖ < ε / 2 := by simpa [dist_eq_norm] using hn
  have h3 : ‖⟪xG, xG - pS⟫_ℂ‖ < ε / 4 :=
    (norm_inner_le_norm xG (xG - pS)).trans_lt (by rw [hnorm_xG, one_mul]; exact hpS_norm)
  have htri1 : ‖⟪xF n, xG - pS⟫_ℂ + (⟪xF n, pS⟫_ℂ - ⟪xG, pS⟫_ℂ) - ⟪xG, xG - pS⟫_ℂ‖ ≤
      ‖⟪xF n, xG - pS⟫_ℂ + (⟪xF n, pS⟫_ℂ - ⟪xG, pS⟫_ℂ)‖ + ‖⟪xG, xG - pS⟫_ℂ‖ := norm_sub_le _ _
  have htri2 : ‖⟪xF n, xG - pS⟫_ℂ + (⟪xF n, pS⟫_ℂ - ⟪xG, pS⟫_ℂ)‖ ≤
      ‖⟪xF n, xG - pS⟫_ℂ‖ + ‖⟪xF n, pS⟫_ℂ - ⟪xG, pS⟫_ℂ‖ := norm_add_le _ _
  linarith

/-- **Radon–Riesz Strong $L^2$ Boundary Convergence for Inner Functions**: if a sequence of inner
elements $F_n \in H^\infty_b(B(0, 1))$ converges locally uniformly on $B(0, 1)$ to an inner element
$G$, then the radial boundary values $F_n^*$ converge strongly to $G^*$ in $L^2(\mathbb{T})$. -/
theorem tendsto_integral_norm_sq_sub_of_tendstoLocallyUniformlyOn_isInnerElement
    {F : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {G : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hF : ∀ n, IsInnerElement (F n)) (hG : IsInnerElement G)
    (hlim : TendstoLocallyUniformlyOn (fun n z ↦ bcfZeroExtend (F n).val z)
      (bcfZeroExtend G.val) atTop (ball (0 : ℂ) 1)) :
    Tendsto (fun n : ℕ ↦
        ∫ t : UnitAddCircle, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2)
      atTop (𝓝 0) := by
  choose xF hxF_disk hxF_ae using fun n ↦ exists_hardySpace_of_hInfty (F n)
  obtain ⟨xG, hxG_disk, hxG_ae⟩ := exists_hardySpace_of_hInfty G
  have hnorm_xF : ∀ n, ‖xF n‖ = 1 :=
    fun n ↦ norm_hardySpace_eq_one_of_isInnerElement (hF n) (hxF_ae n)
  have hnorm_xG : ‖xG‖ = 1 := norm_hardySpace_eq_one_of_isInnerElement hG hxG_ae
  have hunif_half : TendstoUniformlyOn (fun n z ↦ bcfZeroExtend (F n).val z)
      (bcfZeroExtend G.val) atTop (sphere (0 : ℂ) (1 / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim _
      (sphere_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)) (isCompact_sphere 0 (1 / 2))
  have hcoeff_lim : ∀ k : ℕ,
      Tendsto (fun n ↦ TauCeti.hardyBasis.repr (xF n) k) atTop
        (𝓝 (TauCeti.hardyBasis.repr xG k)) := by
    intro k
    simp_rw [fourierCoeff_eq_circleIntegral_half]
    refine tendsto_const_nhds.mul ?_
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_half ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hcont_F : Continuous (fun t : UnitAddCircle ↦
        AddCircle.fourier (T := 1) (-(k : ℤ)) t •
          (xF n).diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ))) :=
      (AddCircle.fourier (-(k : ℤ))).continuous.smul
        ((xF n).analyticOnNhd_diskFunction.continuousOn.comp_continuous
          (continuous_const.mul continuous_toCircle_coe)
          fun t ↦ mul_toCircle_mem_ball_aux (by norm_num) (by norm_num) t)
    have hcont_G : Continuous (fun t : UnitAddCircle ↦
        AddCircle.fourier (T := 1) (-(k : ℤ)) t •
          xG.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ))) :=
      (AddCircle.fourier (-(k : ℤ))).continuous.smul
        (xG.analyticOnNhd_diskFunction.continuousOn.comp_continuous
          (continuous_const.mul continuous_toCircle_coe)
          fun t ↦ mul_toCircle_mem_ball_aux (by norm_num) (by norm_num) t)
    rw [← integral_sub
      (hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_G.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hpt : ∀ t : UnitAddCircle,
        ‖AddCircle.fourier (T := 1) (-(k : ℤ)) t •
            (xF n).diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)) -
          AddCircle.fourier (T := 1) (-(k : ℤ)) t •
            xG.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ))‖ < ε := by
      intro t
      have hmem : ((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 :=
        mul_toCircle_mem_ball_aux (by norm_num) (by norm_num) t
      have hsph : ((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) (1 / 2) := by
        rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg (by norm_num)]
      rw [← smul_sub, norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul,
        hxF_disk n _ hmem, hxG_disk _ hmem, ← dist_eq_norm, dist_comm]
      exact hn _ hsph
    obtain ⟨t0, _, ht0_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (hcont_F.sub hcont_G).norm.continuousOn
    have hle_max : ‖∫ t : UnitAddCircle,
        (AddCircle.fourier (T := 1) (-(k : ℤ)) t •
            (xF n).diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)) -
          AddCircle.fourier (T := 1) (-(k : ℤ)) t •
            xG.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)))
        ∂AddCircle.haarAddCircle‖ ≤
        ‖AddCircle.fourier (T := 1) (-(k : ℤ)) t0 •
            (xF n).diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t0 : ℂ)) -
          AddCircle.fourier (T := 1) (-(k : ℤ)) t0 •
            xG.diskFunction (((1 / 2 : ℝ) : ℂ) * (AddCircle.toCircle t0 : ℂ))‖ := by
      simpa using norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle (T := 1))
        (Eventually.of_forall fun t ↦ ht0_max (mem_univ t))
    exact hle_max.trans_lt (hpt t0)
  have hinner_lim := tendsto_inner_of_unit_and_tendsto_repr hnorm_xF hnorm_xG hcoeff_lim
  have hsq_eq : ∀ n : ℕ,
      ∫ t : UnitAddCircle, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2 =
        2 - 2 * (⟪xF n, xG⟫_ℂ).re := by
    intro n
    have h1 : ∫ t : UnitAddCircle, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2 =
        ‖xF n - xG‖ ^ 2 := by
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq, volume_unitAddCircle_eq_haar]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
        (xF n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        (xG : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))), hxF_ae n, hxG_ae] with t hsub h1 h2
      change ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2 =
        ‖((xF n - xG : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2
      rw [Submodule.coe_sub, hsub, Pi.sub_apply, h1, h2]
    rw [h1, norm_sub_sq (𝕜 := ℂ), hnorm_xF n, hnorm_xG]
    change 1 ^ 2 - 2 * (⟪xF n, xG⟫_ℂ).re + 1 ^ 2 = _; ring
  simp_rw [hsq_eq]
  have hre_lim : Tendsto (fun n ↦ (⟪xF n, xG⟫_ℂ).re) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hinner_lim
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hre_lim.const_mul 2)

/-- **Radon–Riesz Strong $L^1$ Boundary Convergence for Inner Functions**: if a sequence of inner
elements $F_n \in H^\infty_b(B(0, 1))$ converges locally uniformly on $B(0, 1)$ to an inner element
$G$, then the radial boundary values $F_n^*$ converge strongly to $G^*$ in $L^1(\mathbb{T})$. -/
theorem tendsto_integral_norm_sub_of_tendstoLocallyUniformlyOn_isInnerElement
    {F : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {G : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hF : ∀ n, IsInnerElement (F n)) (hG : IsInnerElement G)
    (hlim : TendstoLocallyUniformlyOn (fun n z ↦ bcfZeroExtend (F n).val z)
      (bcfZeroExtend G.val) atTop (ball (0 : ℂ) 1)) :
    Tendsto (fun n : ℕ ↦
        ∫ t : UnitAddCircle, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖)
      atTop (𝓝 0) := by
  have hL2 := tendsto_integral_norm_sq_sub_of_tendstoLocallyUniformlyOn_isInnerElement hF hG hlim
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hL2)
  set c : ℝ := ∫ t : UnitAddCircle, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖
  have hsub_int : Integrable
      (fun t : UnitAddCircle ↦ ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖) volume :=
    ((integrable_radialBoundaryValue (F n)).sub (integrable_radialBoundaryValue G)).norm
  have hsq_int : Integrable
      (fun t : UnitAddCircle ↦ ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2)
      volume :=
    Integrable.of_bound (hsub_int.aestronglyMeasurable.pow 2) ((‖F n‖ + ‖G‖) ^ 2)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (norm_radialBoundaryValue_le_norm _ _)
            (norm_radialBoundaryValue_le_norm _ _))) 2)
  have h12 : Integrable (fun t : UnitAddCircle ↦
      ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2 -
        (2 * c) * ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖) volume :=
    hsq_int.sub (hsub_int.const_mul (2 * c))
  have hvar : 0 ≤ ∫ t : UnitAddCircle,
      (‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ - c) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ t : UnitAddCircle,
      (‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ - c) ^ 2 =
      (∫ t : UnitAddCircle, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2) -
        c ^ 2 := by
    have hsplit : (fun t : UnitAddCircle ↦
        (‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ - c) ^ 2) =
        fun t ↦ (‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2 -
          (2 * c) * ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖) + c ^ 2 :=
      funext fun _ ↦ by ring
    rw [hsplit, integral_add h12 (integrable_const (c ^ 2)),
      integral_sub hsq_int (hsub_int.const_mul (2 * c)), integral_const_mul]
    have hc1 : ∫ _ : UnitAddCircle, c ^ 2 = c ^ 2 := by
      simp [volume_unitAddCircle_eq_haar]
    rw [hc1]
    change (∫ t, ‖radialBoundaryValue (F n) t - radialBoundaryValue G t‖ ^ 2) -
      2 * c * c + c ^ 2 = _
    ring
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← Real.sqrt_sq hc_nn]
  exact Real.sqrt_le_sqrt (by linarith)

end RadonRieszBoundaryConvergence

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness: `hInftyCoord` ($z \mapsto z$) is an origin-fixing inner element whose
self-composition `compHInfty hInftyCoord hInftyCoord _` is again inner. -/
theorem isInnerElement_compHInfty_hInftyCoord_self :
    IsInnerElement (compHInfty hInftyCoord hInftyCoord
      (mapsTo_ball_of_norm_le_one_apply_zero isInnerElement_hInftyCoord.1 (by simp))) :=
  IsInnerElement.comp isInnerElement_hInftyCoord isInnerElement_hInftyCoord (by simp)

/-- Positive non-constant witness for composition of distinct inner elements: composing
`hInftyCoord ^ 2` with `hInftyCoord` yields an inner element. -/
theorem exists_isInnerElement_comp_apply_zero :
    ∃ (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
      (hg : ∀ z : ball (0 : ℂ) 1, g.val z ∈ ball (0 : ℂ) 1),
      f ≠ 1 ∧ g ≠ 1 ∧ g.val ⟨0, mem_ball_self zero_lt_one⟩ = 0 ∧
        IsInnerElement (compHInfty f g hg) := by
  have hsq : IsInnerElement (hInftyCoord ^ 2) := by
    rw [sq]; exact isInnerElement_hInftyCoord.mul isInnerElement_hInftyCoord
  have hg0 : hInftyCoord.val ⟨0, mem_ball_self zero_lt_one⟩ = 0 := by simp
  refine ⟨hInftyCoord ^ 2, hInftyCoord,
    mapsTo_ball_of_norm_le_one_apply_zero isInnerElement_hInftyCoord.1 hg0,
    fun h ↦ ?_, fun h ↦ ?_, hg0, IsInnerElement.comp hsq isInnerElement_hInftyCoord hg0⟩
  · have hval := congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      u.val ⟨0, mem_ball_self zero_lt_one⟩) h
    have h0 : (hInftyCoord ^ 2).val ⟨0, mem_ball_self zero_lt_one⟩ = 0 := by
      rw [sq]; change hInftyCoord.val _ * hInftyCoord.val _ = 0; simp
    rw [h0] at hval; exact zero_ne_one hval
  · have hval := congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      u.val ⟨0, mem_ball_self zero_lt_one⟩) h
    rw [hg0] at hval; exact zero_ne_one hval

/-- Negative witness: `compHInfty ((1 / 2 : ℂ) • hInftyCoord) hInftyCoord _` is not inner,
showing that innerness of the outer factor cannot be dropped in Ryff's theorem. -/
theorem not_isInnerElement_compHInfty_half_coord :
    ¬ IsInnerElement (compHInfty (((1 / 2 : ℝ) : ℂ) • hInftyCoord) hInftyCoord
      (mapsTo_ball_of_norm_le_one_apply_zero isInnerElement_hInftyCoord.1 (by simp))) := by
  intro hin
  have hnorm1 : ‖compHInfty (((1 / 2 : ℝ) : ℂ) • hInftyCoord) hInftyCoord
      (mapsTo_ball_of_norm_le_one_apply_zero isInnerElement_hInftyCoord.1 (by simp))‖ = 1 :=
    hin.norm_eq_one
  have hle := norm_compHInfty_le (((1 / 2 : ℝ) : ℂ) • hInftyCoord) hInftyCoord
    (mapsTo_ball_of_norm_le_one_apply_zero isInnerElement_hInftyCoord.1 (by simp))
  rw [hnorm1, norm_smul, Complex.norm_of_nonneg (by norm_num), norm_hInftyCoord, mul_one] at hle
  norm_num at hle

end Witnesses

end PaperLib.Complex
