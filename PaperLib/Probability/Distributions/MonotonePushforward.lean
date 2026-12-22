module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Monotone Pushforward Densities and Isotropic Complex Gaussian Norms

Reusable calculus for monotone/antitone pushforwards on `(0, ∞)` and squared Euclidean norms of
isotropic proper complex Gaussian vectors on canonical `Mathlib` and `TauCeti` carriers:

1. **Strictly monotone & antitone $C^1$ pushforwards on `(0, ∞)`**: CDF/survival laws (requiring
   `[NullSingletonClass μ]` in the antitone case), Jacobian `withDensity` formulas, `HasPDF`/`pdf`,
   unconditional `lintegral`, `Integrable`, Bochner `integral`, and Gamma specializations.
2. **Inverse-function regularity on `(0, ∞)`**: `Function.invFunOn f (Set.Ioi 0)` for continuous
   strictly antitone/monotone maps with matching endpoint limits (bijection, monotonicity,
   continuity, piecewise measurability, and `HasDerivAt` with derivative `f'⁻¹`).
3. **Isotropic proper complex Gaussian vectors**: `stdComplexGaussianMeasure` ($\mathcal{CN}(0,1)$),
   product-measure identification of `properComplexGaussianMeasure 0 1`, and Gamma laws for
   `∑ i, ‖z i‖ ^ 2`.
4. **Active witnesses and sharpness**: `expMeasure 1` under `x ↦ 1 / x` and `x ↦ 2 * x`,
   `properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1`, and a Dirac sharpness witness for
   `[NullSingletonClass μ]` in `cdf_map_of_strictAntiOn_Ioi`.

## Main declarations

- General: `map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt`,
  `map_withDensity_eq_withDensity_of_hasDerivAt_Ioi`, `cdf_map_of_pos_Ioi_of_nonpos`.
- Monotone / antitone pushforwards: `cdf_map_of_strict{Mono,Anti}On_Ioi`,
  `cdf_map_of_strict{Mono,Anti}On_Ioi_eq`, `measureReal_Ioi_map_of_strictAntiOn_Ioi`,
  `HasLaw.measureReal_le_comp_of_strict{Mono,Anti}On_Ioi`,
  `HasLaw.measureReal_gt_comp_of_strictAntiOn_Ioi`,
  `map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_{nonneg,nonpos}_Ioi`,
  `map_withDensity_eq_withDensity_of_hasDerivAt_{nonneg,nonpos}_Ioi`,
  `HasLaw.hasPDF_comp_of_hasDerivAt_{nonneg,nonpos}_Ioi`,
  `HasLaw.pdf_comp_ae_eq_of_hasDerivAt_{nonneg,nonpos}_Ioi`,
  `lintegral_map_withDensity_of_hasDerivAt_{nonneg,nonpos}_Ioi`,
  `integrable_map_withDensity_of_hasDerivAt_{nonneg,nonpos}_Ioi_iff`,
  `integral_map_withDensity_of_hasDerivAt_{nonneg,nonpos}_Ioi`.
- Gamma: `cdf_map_gammaMeasure_of_strict{Mono,Anti}On_Ioi`,
  `measureReal_Ioi_map_gammaMeasure_of_strictAntiOn_Ioi`,
  `map_gammaMeasure_eq_withDensity_of_hasDerivAt_{nonneg,nonpos}_Ioi`,
  `integral_map_gammaMeasure_of_hasDerivAt_{nonneg,nonpos}_Ioi`.
- Inverses: `image_Ioi_of_strict{Anti,Mono}On`, `invFunOn_strict{Anti,Mono}On_Ioi_{left,right}`,
  `strict{Anti,Mono}On_invFunOn_Ioi`, `continuousOn_invFunOn_of_strict{Anti,Mono}On_Ioi`,
  `measurable_ite_invFunOn_of_strict{Anti,Mono}On_Ioi`,
  `hasDerivAt_invFunOn_of_strict{Anti,Mono}On_Ioi`.
- Complex Gaussian: `stdComplexGaussianMeasure`, `stdComplexGaussianMeasure_def`,
  `map_re_im_stdComplexGaussianMeasure`, `map_norm_sq_stdComplexGaussianMeasure`,
  `integral_norm_sq_stdComplexGaussianMeasure`, `hasLaw_mul_norm_sq_of_stdComplexGaussian`,
  `properComplexGaussianMeasure_zero_one_eq_pi`, `map_sum_norm_sq_pi_stdComplexGaussianMeasure`,
  `map_sum_norm_sq_properComplexGaussianMeasure`,
  `hasLaw_mul_sum_norm_sq_properComplexGaussianMeasure`,
  `iIndepFun.hasLaw_sum_norm_sq_of_stdComplexGaussian`,
  `iIndepFun.hasLaw_mul_sum_norm_sq_of_stdComplexGaussian`.

## References

* Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, Arumugam Nallanathan, *Joint Pilot and
  Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*, arXiv:1912.12438
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. General Jacobian pushforward and density-integration helpers -/

section GeneralJacobian

private lemma image_inv_inter_Ioi {g h : ℝ → ℝ}
    (hg_inv : ∀ x > 0, 0 < g x ∧ h (g x) = x) (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y)
    (s : Set ℝ) : h '' (s ∩ Ioi 0) = g ⁻¹' s ∩ Ioi 0 := by
  ext x; constructor
  · rintro ⟨y, ⟨hys, hy0⟩, rfl⟩; exact ⟨by simpa [(hh_inv y hy0).2] using hys, (hh_inv y hy0).1⟩
  · rintro ⟨hxs, hx0⟩; exact ⟨g x, ⟨hxs, (hg_inv x hx0).1⟩, (hg_inv x hx0).2⟩

private lemma injOn_Ioi_of_right_inv {g h : ℝ → ℝ}
    (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y) : InjOn h (Ioi 0) := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
  have := congrArg g hEq; rwa [(hh_inv y₁ hy₁).2, (hh_inv y₂ hy₂).2] at this

private lemma lintegral_split_Ioi {s : Set ℝ} (hs : MeasurableSet s) {F : ℝ → ℝ≥0∞}
    (hzero : ∫⁻ x in s \ Ioi (0 : ℝ), F x = 0) :
    ∫⁻ x in s, F x = ∫⁻ x in s ∩ Ioi (0 : ℝ), F x := by
  have hunion : (s ∩ Ioi (0 : ℝ)) ∪ (s \ Ioi 0) = s := by ext x; by_cases hx : 0 < x <;> simp
  nth_rw 1 [← hunion]
  rw [lintegral_union (hs.diff measurableSet_Ioi)
    (disjoint_sdiff_self_right.mono_left inter_subset_right), hzero, add_zero]

private lemma withDensity_eq_restrict_Ioi {f : ℝ → ℝ} (hf_neg : ∀ x < 0, f x = 0) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  refine lintegral_split_Ioi hs ?_
  have hae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume.restrict (s \ Ioi (0 : ℝ))] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_mem (hs.diff measurableSet_Ioi),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0 : ℝ))] with x hx hx0
    simp [hf_neg x (lt_of_le_of_ne (not_lt.mp hx.2) hx0)]
  rw [lintegral_congr_ae hae, lintegral_zero]

private lemma measurable_ite_Ioi_of_continuousOn {h : ℝ → ℝ} (hh : ContinuousOn h (Ioi 0)) :
    Measurable (fun y : ℝ ↦ if 0 < y then h y else 0) := by
  have hm : Measurable ((Ioi (0 : ℝ)).piecewise h fun _ ↦ 0) :=
    hh.measurable_piecewise continuousOn_const measurableSet_Ioi
  rwa [show (fun y : ℝ ↦ if 0 < y then h y else 0) = (Ioi (0 : ℝ)).piecewise h fun _ ↦ 0 by
    ext y; simp [Set.piecewise]]

private lemma measurable_ite_deriv {f h h' : ℝ → ℝ} (hf : Measurable f)
    (hh_deriv : ∀ y > 0, HasDerivAt h (h' y) y) :
    Measurable (fun y : ℝ ↦ if 0 < y then f (h y) * h' y else 0) := by
  have hh_m := measurable_ite_Ioi_of_continuousOn fun y hy ↦
    (hh_deriv y hy).continuousAt.continuousWithinAt
  have hh'_m : Measurable (fun y : ℝ ↦ if 0 < y then h' y else 0) := by
    rw [show (fun y : ℝ ↦ if 0 < y then h' y else 0) = fun y ↦ if 0 < y then deriv h y else 0 by
      ext y; by_cases hy : 0 < y <;> simp [hy, fun h ↦ (hh_deriv y h).deriv]]
    exact Measurable.ite measurableSet_Ioi (measurable_deriv h) measurable_const
  have hm : Measurable (fun y : ℝ ↦ if 0 < y then
      f (if 0 < y then h y else 0) * (if 0 < y then h' y else 0) else 0) :=
    Measurable.ite measurableSet_Ioi ((hf.comp hh_m).mul hh'_m) measurable_const
  rwa [show (fun y : ℝ ↦ if 0 < y then f (h y) * h' y else 0) = fun y ↦ if 0 < y then
      f (if 0 < y then h y else 0) * (if 0 < y then h' y else 0) else 0 by
    ext y; by_cases hy : 0 < y <;> simp [hy]]

private lemma measurable_ite_neg_deriv {f h h' : ℝ → ℝ} (hf : Measurable f)
    (hh_deriv : ∀ y > 0, HasDerivAt h (h' y) y) :
    Measurable (fun y : ℝ ↦ if 0 < y then f (h y) * (-h' y) else 0) := by
  have hm := (measurable_ite_deriv hf hh_deriv).neg
  rwa [show (fun y : ℝ ↦ if 0 < y then f (h y) * (-h' y) else 0) =
      fun y ↦ -(if 0 < y then f (h y) * h' y else 0) by
    ext y; by_cases hy : 0 < y <;> simp [hy, mul_neg]]

private lemma lintegral_withDensity_ite_Ioi {ρ : ℝ → ℝ}
    (hρ : Measurable (fun y : ℝ ↦ if 0 < y then ρ y else 0)) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ y, φ y ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then ρ y else 0))) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (ρ y) * φ y := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) φ,
    ← setLIntegral_univ, ← union_compl_self (Ioi (0 : ℝ)),
    lintegral_union measurableSet_Ioi.compl disjoint_compl_right,
    setLIntegral_eq_zero measurableSet_Ioi.compl (fun y hy ↦ by simp [mem_Ioi.not.mp hy]),
    add_zero]
  exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
    rw [Pi.mul_apply, ite_eq_left (mem_Ioi.mp hy)]

private lemma ae_nonneg_ite_Ioi {ρ : ℝ → ℝ} (hρ_nn : ∀ y > 0, 0 ≤ ρ y) :
    0 ≤ᵐ[volume] fun y : ℝ ↦ if 0 < y then ρ y else 0 :=
  ae_of_all _ fun y ↦ by dsimp; split_ifs with hy; exacts [hρ_nn y hy, le_rfl]

private lemma integrable_withDensity_ite_Ioi_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ : ℝ → ℝ} (hρ : Measurable (fun y : ℝ ↦ if 0 < y then ρ y else 0))
    (hρ_nn : ∀ y > 0, 0 ≤ ρ y) (φ : ℝ → F) :
    Integrable φ (volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then ρ y else 0))) ↔
      IntegrableOn (fun y ↦ ρ y • φ y) (Ioi 0) := by
  rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρ.aemeasurable
      (ae_nonneg_ite_Ioi hρ_nn), ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    integrableOn_union]
  have hleft : IntegrableOn (fun y : ℝ ↦ (if 0 < y then ρ y else 0) • φ y) (Iic 0) :=
    integrableOn_zero.congr_fun (fun y hy ↦ by simp [not_lt.mpr hy]) measurableSet_Iic
  have hright := integrableOn_congr_fun (μ := volume) (s := Ioi (0 : ℝ))
    (f := fun y ↦ (if 0 < y then ρ y else 0) • φ y) (g := fun y ↦ ρ y • φ y)
    (fun y hy ↦ by simp [mem_Ioi.mp hy]) measurableSet_Ioi
  exact ⟨fun h ↦ hright.mp h.2, fun h ↦ ⟨hleft, hright.mpr h⟩⟩

private lemma integral_withDensity_ite_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ : Measurable (fun y : ℝ ↦ if 0 < y then ρ y else 0))
    (hρ_nn : ∀ y > 0, 0 ≤ ρ y) (φ : ℝ → F) :
    ∫ y, φ y ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then ρ y else 0))) =
      ∫ y in Ioi 0, ρ y • φ y := by
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable (ae_nonneg_ite_Ioi hρ_nn),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun y hy ↦ by simp [mem_Ioi.not.mp hy])]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by simp [mem_Ioi.mp hy]

/-- General Jacobian pushforward for a density on `(0, ∞)` under a measurable bijection
`g : (0, ∞) → (0, ∞)` with differentiable inverse `h`. -/
theorem map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt {f g h h' : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_inv : ∀ x > 0, 0 < g x ∧ h (g x) = x)
    (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y) (hh_deriv : ∀ y > 0, HasDerivAt h (h' y) y) :
    ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then f (h y) * |h' y| else 0)) := by
  ext s hs
  rw [Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hg_meas hs), ← image_inv_inter_Ioi hg_inv hh_inv s,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi)
      (fun y hy ↦ (hh_deriv y hy.2).hasDerivWithinAt)
      ((injOn_Ioi_of_right_inv hh_inv).mono inter_subset_right),
    lintegral_split_Ioi hs (setLIntegral_eq_zero (hs.diff measurableSet_Ioi) fun y hy ↦ by
      simp [mem_Ioi.not.mp hy.2])]
  exact setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun y hy ↦ by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |h' y|, ite_eq_left (mem_Ioi.mp hy.2)]

/-- General Jacobian pushforward for a density on `volume` vanishing on `(-∞, 0)`. -/
theorem map_withDensity_eq_withDensity_of_hasDerivAt_Ioi {f g h h' : ℝ → ℝ}
    (hf_neg : ∀ x < 0, f x = 0) (hg_meas : Measurable g)
    (hg_inv : ∀ x > 0, 0 < g x ∧ h (g x) = x) (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y)
    (hh_deriv : ∀ y > 0, HasDerivAt h (h' y) y) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then f (h y) * |h' y| else 0)) :=
  withDensity_eq_restrict_Ioi hf_neg ▸
    map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt hg_meas hg_inv hh_inv hh_deriv

/-- CDF vanishes at `y ≤ 0` when `μ` is supported on `(0, ∞)` and `g` maps `(0, ∞)` to `(0, ∞)`. -/
theorem cdf_map_of_pos_Ioi_of_nonpos {μ : Measure ℝ} {g : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hg_meas : AEMeasurable g μ) (hg_pos : ∀ x > 0, 0 < g x)
    {y : ℝ} (hy : y ≤ 0) : cdf (μ.map g) y = 0 := by
  rw [Measure.cdf_map μ g hg_meas y, ← measureReal_empty (μ := μ)]
  refine measureReal_congr ?_
  filter_upwards [hμ] with x hx
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
  exact hy.trans_lt (hg_pos x hx)

end GeneralJacobian

/-! ### 2. Strictly increasing pushforwards on `Set.Ioi 0` -/

section StrictMonoCdf
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {g h : ℝ → ℝ} (hμ : ∀ᵐ x ∂μ, 0 < x)
  (hg_meas : AEMeasurable g μ) (hg_mono : StrictMonoOn g (Ioi 0))
  (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y)
include hμ hg_meas hg_mono hh_inv

/-- CDF at `y > 0` under a strictly increasing map `g` on `(0, ∞)` with right inverse `h`. -/
theorem cdf_map_of_strictMonoOn_Ioi {y : ℝ} (hy : 0 < y) : cdf (μ.map g) y = cdf μ (h y) := by
  rw [Measure.cdf_map μ g hg_meas y, cdf_eq_real]
  refine measureReal_congr ?_
  filter_upwards [hμ] with x hx
  simp only [Set.mem_preimage, Set.mem_Iic]
  have ⟨hhpos, hgh⟩ := hh_inv y hy
  refine ⟨fun hgx ↦ by by_contra hlt; push Not at hlt; linarith [hg_mono hhpos hx hlt],
    fun hxh ↦ (eq_or_lt_of_le hxh).elim (fun h ↦ h ▸ hgh.le)
      (fun hlt ↦ (hg_mono hx hhpos hlt).le.trans hgh.le)⟩

/-- Combined CDF formula for a strictly increasing map `g : (0, ∞) → (0, ∞)`. -/
theorem cdf_map_of_strictMonoOn_Ioi_eq (hg_pos : ∀ x > 0, 0 < g x) (y : ℝ) :
    cdf (μ.map g) y = if 0 < y then cdf μ (h y) else 0 := by
  by_cases hy : 0 < y
  · rw [ite_eq_left hy]; exact cdf_map_of_strictMonoOn_Ioi hμ hg_meas hg_mono hh_inv hy
  · rw [ite_eq_right hy]; exact cdf_map_of_pos_Ioi_of_nonpos hμ hg_meas hg_pos (not_lt.mp hy)

/-- Random-variable lower-tail identity for a strictly increasing map `g` on `(0, ∞)`. -/
theorem HasLaw.measureReal_le_comp_of_strictMonoOn_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X μ P) {y : ℝ} (hy : 0 < y) :
    P.real {ω | g (X ω) ≤ y} = cdf μ (h y) := by
  rw [← cdf_map_of_strictMonoOn_Ioi hμ hg_meas hg_mono hh_inv hy, cdf_eq_real]
  exact ((hasLaw_map hg_meas).comp hX).measureReal_eq (p := fun t : ℝ ↦ t ≤ y) measurableSet_Iic

end StrictMonoCdf

section StrictMonoDensity
variable {f g h h' : ℝ → ℝ} (hg_meas : Measurable g) (hg_inv : ∀ x > 0, 0 < g x ∧ h (g x) = x)
  (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y) (hh_deriv : ∀ y > 0, HasDerivAt h (h' y) y)
  (hh'_nonneg : ∀ y > 0, 0 ≤ h' y)
include hg_meas hg_inv hh_inv hh_deriv hh'_nonneg

/-- Pushforward density on `volume.restrict (Ioi 0)` for inverse `h` with `0 ≤ h'`. -/
theorem map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi :
    ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then f (h y) * h' y else 0)) := by
  rw [map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt hg_meas hg_inv hh_inv hh_deriv]
  congr 1; funext y; by_cases hy : 0 < y <;> simp [hy, fun h ↦ abs_of_nonneg (hh'_nonneg y h)]

/-- Pushforward density on `volume` (with `f x = 0` for `x < 0`) for inverse `h` with `0 ≤ h'`. -/
theorem map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi (hf_neg : ∀ x < 0, f x = 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then f (h y) * h' y else 0)) :=
  withDensity_eq_restrict_Ioi hf_neg ▸
    map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      hg_meas hg_inv hh_inv hh_deriv hh'_nonneg

/-- `g ∘ X` admits a Lebesgue PDF when `X` has density `f` on `(0, ∞)` and `0 ≤ h'`. -/
theorem HasLaw.hasPDF_comp_of_hasDerivAt_nonneg_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ}
    (hX : HasLaw X ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hf_meas : Measurable f) : HasPDF (fun ω ↦ g (X ω)) P :=
  (map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonneg ▸ (hasLaw_map hg_meas.aemeasurable).comp hX).hasPDF
    (measurable_ite_deriv hf_meas hh_deriv).ennreal_ofReal.aemeasurable

/-- Almost-everywhere PDF formula for `g ∘ X` when `0 ≤ h'`. -/
theorem HasLaw.pdf_comp_ae_eq_of_hasDerivAt_nonneg_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hf_meas : Measurable f) :
    pdf (fun ω ↦ g (X ω)) P =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (if 0 < y then f (h y) * h' y else 0) :=
  (map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonneg ▸ (hasLaw_map hg_meas.aemeasurable).comp hX).pdf_eq
    (measurable_ite_deriv hf_meas hh_deriv).ennreal_ofReal.aemeasurable

/-- Unconditional `lintegral` transfer for the pushforward measure when `0 ≤ h'`. -/
theorem lintegral_map_withDensity_of_hasDerivAt_nonneg_Ioi (hf_meas : Measurable f) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ y, φ y ∂(((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (f (h y) * h' y) * φ y :=
  map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonneg ▸
    lintegral_withDensity_ite_Ioi (measurable_ite_deriv hf_meas hh_deriv) φ

/-- Bochner integrability equivalence for the pushforward measure when `0 ≤ h'`. -/
theorem integrable_map_withDensity_of_hasDerivAt_nonneg_Ioi_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hf_meas : Measurable f) (hf_nonneg : ∀ x > 0, 0 ≤ f x) (φ : ℝ → F) :
    Integrable φ (((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g) ↔
      IntegrableOn (fun y ↦ (f (h y) * h' y) • φ y) (Ioi 0) :=
  map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonneg ▸
    integrable_withDensity_ite_Ioi_iff (measurable_ite_deriv hf_meas hh_deriv)
      (fun y hy ↦ mul_nonneg (hf_nonneg (h y) (hh_inv y hy).1) (hh'_nonneg y hy)) φ

/-- Unconditional Bochner integral transfer for the pushforward measure when `0 ≤ h'`. -/
theorem integral_map_withDensity_of_hasDerivAt_nonneg_Ioi {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hf_meas : Measurable f) (hf_nonneg : ∀ x > 0, 0 ≤ f x) (φ : ℝ → F) :
    ∫ y, φ y ∂(((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g) =
      ∫ y in Ioi 0, (f (h y) * h' y) • φ y :=
  map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonneg ▸
    integral_withDensity_ite_Ioi (measurable_ite_deriv hf_meas hh_deriv)
      (fun y hy ↦ mul_nonneg (hf_nonneg (h y) (hh_inv y hy).1) (hh'_nonneg y hy)) φ

end StrictMonoDensity

/-! ### 3. Strictly decreasing pushforwards on `Set.Ioi 0` -/

section StrictAntiCdf
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {g h : ℝ → ℝ}
  (hμ : ∀ᵐ x ∂μ, 0 < x) (hg_meas : AEMeasurable g μ) (hg_anti : StrictAntiOn g (Ioi 0))
  (hh_inv : ∀ t > 0, 0 < h t ∧ g (h t) = t)
include hμ hg_meas hg_anti hh_inv

/-- CDF at `t > 0` under a strictly decreasing map `g` on `(0, ∞)` with right inverse `h`. -/
theorem cdf_map_of_strictAntiOn_Ioi {t : ℝ} (ht : 0 < t) : cdf (μ.map g) t = 1 - cdf μ (h t) := by
  rw [Measure.cdf_map μ g hg_meas t, ← Measure.measureReal_Ioi_eq_one_sub_cdf μ (h t)]
  have hpre : g ⁻¹' Iic t =ᵐ[μ] Ici (h t) := by
    filter_upwards [hμ] with x hx
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    have ⟨hhpos, hgh⟩ := hh_inv t ht
    refine ⟨fun hgx ↦ by by_contra hlt; push Not at hlt; linarith [hg_anti hx hhpos hlt],
      fun htx ↦ (eq_or_lt_of_le htx).elim (fun h ↦ h ▸ hgh.le)
        (fun hlt ↦ (hg_anti hhpos hx hlt).le.trans hgh.le)⟩
  rw [measureReal_congr hpre, measureReal_congr Ioi_ae_eq_Ici.symm]

/-- Combined CDF formula for a strictly decreasing map `g : (0, ∞) → (0, ∞)`. -/
theorem cdf_map_of_strictAntiOn_Ioi_eq (hg_pos : ∀ x > 0, 0 < g x) (t : ℝ) :
    cdf (μ.map g) t = if 0 < t then 1 - cdf μ (h t) else 0 := by
  by_cases ht : 0 < t
  · rw [ite_eq_left ht]; exact cdf_map_of_strictAntiOn_Ioi hμ hg_meas hg_anti hh_inv ht
  · rw [ite_eq_right ht]; exact cdf_map_of_pos_Ioi_of_nonpos hμ hg_meas hg_pos (not_lt.mp ht)

/-- Upper-tail identity `(μ.map g).real (Ioi t) = cdf μ (h t)` for `0 < t`. -/
theorem measureReal_Ioi_map_of_strictAntiOn_Ioi {t : ℝ} (ht : 0 < t) :
    (μ.map g).real (Ioi t) = cdf μ (h t) := by
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_map_of_strictAntiOn_Ioi hμ hg_meas hg_anti hh_inv ht]; ring

/-- Random-variable upper-tail identity `P.real {ω | t < g (X ω)} = cdf μ (h t)` for `0 < t`. -/
theorem HasLaw.measureReal_gt_comp_of_strictAntiOn_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X μ P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < g (X ω)} = cdf μ (h t) := by
  rw [← measureReal_Ioi_map_of_strictAntiOn_Ioi hμ hg_meas hg_anti hh_inv ht]
  exact ((hasLaw_map hg_meas).comp hX).measureReal_eq (p := fun y : ℝ ↦ t < y) measurableSet_Ioi

/-- Random-variable lower-tail identity `P.real {ω | g (X ω) ≤ t} = 1 - cdf μ (h t)` for `0 < t`. -/
theorem HasLaw.measureReal_le_comp_of_strictAntiOn_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X μ P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | g (X ω) ≤ t} = 1 - cdf μ (h t) := by
  rw [← cdf_map_of_strictAntiOn_Ioi hμ hg_meas hg_anti hh_inv ht, cdf_eq_real]
  exact ((hasLaw_map hg_meas).comp hX).measureReal_eq (p := fun y : ℝ ↦ y ≤ t) measurableSet_Iic

end StrictAntiCdf

section StrictAntiDensity
variable {f g h h' : ℝ → ℝ} (hg_meas : Measurable g) (hg_inv : ∀ x > 0, 0 < g x ∧ h (g x) = x)
  (hh_inv : ∀ t > 0, 0 < h t ∧ g (h t) = t) (hh_deriv : ∀ t > 0, HasDerivAt h (h' t) t)
  (hh'_nonpos : ∀ t > 0, h' t ≤ 0)
include hg_meas hg_inv hh_inv hh_deriv hh'_nonpos

/-- Pushforward density on `volume.restrict (Ioi 0)` for inverse `h` with `h' ≤ 0`. -/
theorem map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi :
    ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun t ↦ ENNReal.ofReal (if 0 < t then f (h t) * (-h' t) else 0)) := by
  rw [map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt hg_meas hg_inv hh_inv hh_deriv]
  congr 1; funext t; by_cases ht : 0 < t <;> simp [ht, fun h ↦ abs_of_nonpos (hh'_nonpos t h)]

/-- Pushforward density on `volume` (with `f x = 0` for `x < 0`) for inverse `h` with `h' ≤ 0`. -/
theorem map_withDensity_eq_withDensity_of_hasDerivAt_nonpos_Ioi (hf_neg : ∀ x < 0, f x = 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun t ↦ ENNReal.ofReal (if 0 < t then f (h t) * (-h' t) else 0)) :=
  withDensity_eq_restrict_Ioi hf_neg ▸
    map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
      hg_meas hg_inv hh_inv hh_deriv hh'_nonpos

/-- `g ∘ X` admits a Lebesgue PDF when `X` has density `f` on `(0, ∞)` and `h' ≤ 0`. -/
theorem HasLaw.hasPDF_comp_of_hasDerivAt_nonpos_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ}
    (hX : HasLaw X ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hf_meas : Measurable f) : HasPDF (fun ω ↦ g (X ω)) P :=
  (map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonpos ▸ (hasLaw_map hg_meas.aemeasurable).comp hX).hasPDF
    (measurable_ite_neg_deriv hf_meas hh_deriv).ennreal_ofReal.aemeasurable

/-- Almost-everywhere PDF formula for `g ∘ X` when `h' ≤ 0`. -/
theorem HasLaw.pdf_comp_ae_eq_of_hasDerivAt_nonpos_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hf_meas : Measurable f) :
    pdf (fun ω ↦ g (X ω)) P =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (if 0 < t then f (h t) * (-h' t) else 0) :=
  (map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonpos ▸ (hasLaw_map hg_meas.aemeasurable).comp hX).pdf_eq
    (measurable_ite_neg_deriv hf_meas hh_deriv).ennreal_ofReal.aemeasurable

/-- Unconditional `lintegral` transfer for the pushforward measure when `h' ≤ 0`. -/
theorem lintegral_map_withDensity_of_hasDerivAt_nonpos_Ioi (hf_meas : Measurable f) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ t, φ t ∂(((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (f (h t) * (-h' t)) * φ t :=
  map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonpos ▸
    lintegral_withDensity_ite_Ioi (measurable_ite_neg_deriv hf_meas hh_deriv) φ

/-- Bochner integrability equivalence for the pushforward measure when `h' ≤ 0`. -/
theorem integrable_map_withDensity_of_hasDerivAt_nonpos_Ioi_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hf_meas : Measurable f) (hf_nonneg : ∀ x > 0, 0 ≤ f x) (φ : ℝ → F) :
    Integrable φ (((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g) ↔
      IntegrableOn (fun t ↦ (f (h t) * (-h' t)) • φ t) (Ioi 0) :=
  map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonpos ▸
    integrable_withDensity_ite_Ioi_iff (measurable_ite_neg_deriv hf_meas hh_deriv)
      (fun t ht ↦ mul_nonneg (hf_nonneg (h t) (hh_inv t ht).1) (neg_nonneg.mpr (hh'_nonpos t ht)))
      φ

/-- Unconditional Bochner integral transfer for the pushforward measure when `h' ≤ 0`. -/
theorem integral_map_withDensity_of_hasDerivAt_nonpos_Ioi {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hf_meas : Measurable f) (hf_nonneg : ∀ x > 0, 0 ≤ f x) (φ : ℝ → F) :
    ∫ t, φ t ∂(((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))).map g) =
      ∫ t in Ioi 0, (f (h t) * (-h' t)) • φ t :=
  map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
    hg_meas hg_inv hh_inv hh_deriv hh'_nonpos ▸
    integral_withDensity_ite_Ioi (measurable_ite_neg_deriv hf_meas hh_deriv)
      (fun t ht ↦ mul_nonneg (hf_nonneg (h t) (hh_inv t ht).1) (neg_nonneg.mpr (hh'_nonpos t ht)))
      φ

end StrictAntiDensity

/-! ### 4. Gamma-measure specializations -/

section GammaCdf
variable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {g h : ℝ → ℝ}
  (hg_meas : AEMeasurable g (gammaMeasure a r)) (hh_inv : ∀ y > 0, 0 < h y ∧ g (h y) = y)
include ha hr hg_meas hh_inv

/-- CDF of `gammaMeasure a r` pushed forward by a strictly increasing map `g` on `(0, ∞)`. -/
theorem cdf_map_gammaMeasure_of_strictMonoOn_Ioi (hg_mono : StrictMonoOn g (Ioi 0)) {y : ℝ}
    (hy : 0 < y) : cdf ((gammaMeasure a r).map g) y = TauCeti.regularizedGamma a (r * h y) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  rw [cdf_map_of_strictMonoOn_Ioi (TauCeti.Probability.ae_pos_gammaMeasure a r) hg_meas hg_mono
    hh_inv hy, TauCeti.Probability.cdf_gammaMeasure_eq ha hr]

/-- CDF of `gammaMeasure a r` pushed forward by a strictly decreasing map `g` on `(0, ∞)`. -/
theorem cdf_map_gammaMeasure_of_strictAntiOn_Ioi (hg_anti : StrictAntiOn g (Ioi 0)) {t : ℝ}
    (ht : 0 < t) :
    cdf ((gammaMeasure a r).map g) t = 1 - TauCeti.regularizedGamma a (r * h t) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  rw [cdf_map_of_strictAntiOn_Ioi (TauCeti.Probability.ae_pos_gammaMeasure a r) hg_meas hg_anti
    hh_inv ht, TauCeti.Probability.cdf_gammaMeasure_eq ha hr]

/-- Upper tail of `gammaMeasure a r` pushed forward by a strictly decreasing map `g` on `(0, ∞)`. -/
theorem measureReal_Ioi_map_gammaMeasure_of_strictAntiOn_Ioi (hg_anti : StrictAntiOn g (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    ((gammaMeasure a r).map g).real (Ioi t) = TauCeti.regularizedGamma a (r * h t) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  rw [measureReal_Ioi_map_of_strictAntiOn_Ioi (TauCeti.Probability.ae_pos_gammaMeasure a r) hg_meas
    hg_anti hh_inv ht, TauCeti.Probability.cdf_gammaMeasure_eq ha hr]

end GammaCdf

section GammaDensity
variable {a r : ℝ} {g h h' : ℝ → ℝ} (hg_meas : Measurable g)
  (hg_inv : ∀ x > 0, 0 < g x ∧ h (g x) = x) (hh_inv : ∀ t > 0, 0 < h t ∧ g (h t) = t)
  (hh_deriv : ∀ t > 0, HasDerivAt h (h' t) t)
include hg_meas hg_inv hh_inv hh_deriv

/-- Pushforward density of `gammaMeasure a r` for inverse `h` with `0 ≤ h'` on `(0, ∞)`. -/
theorem map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonneg_Ioi (hh'_nonneg : ∀ y > 0, 0 ≤ h' y) :
    (gammaMeasure a r).map g = volume.withDensity (fun y ↦
      ENNReal.ofReal (if 0 < y then gammaPDFReal a r (h y) * h' y else 0)) :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r ▸
    map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      hg_meas hg_inv hh_inv hh_deriv hh'_nonneg

/-- Pushforward density of `gammaMeasure a r` for inverse `h` with `h' ≤ 0` on `(0, ∞)`. -/
theorem map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonpos_Ioi (hh'_nonpos : ∀ t > 0, h' t ≤ 0) :
    (gammaMeasure a r).map g = volume.withDensity (fun t ↦
      ENNReal.ofReal (if 0 < t then gammaPDFReal a r (h t) * (-h' t) else 0)) :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r ▸
    map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
      hg_meas hg_inv hh_inv hh_deriv hh'_nonpos

/-- Bochner integral transfer for `gammaMeasure a r` under inverse `h` with `0 ≤ h'`. -/
theorem integral_map_gammaMeasure_of_hasDerivAt_nonneg_Ioi
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ha : 0 < a) (hr : 0 < r)
    (hh'_nonneg : ∀ y > 0, 0 ≤ h' y) (φ : ℝ → F) :
    ∫ y, φ y ∂((gammaMeasure a r).map g) =
      ∫ y in Ioi 0, (gammaPDFReal a r (h y) * h' y) • φ y :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r ▸
    integral_map_withDensity_of_hasDerivAt_nonneg_Ioi hg_meas hg_inv hh_inv hh_deriv hh'_nonneg
      (measurable_gammaPDFReal a r) (fun x _ ↦ gammaPDFReal_nonneg ha hr x) φ

/-- Bochner integral transfer for `gammaMeasure a r` under inverse `h` with `h' ≤ 0`. -/
theorem integral_map_gammaMeasure_of_hasDerivAt_nonpos_Ioi
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ha : 0 < a) (hr : 0 < r)
    (hh'_nonpos : ∀ t > 0, h' t ≤ 0) (φ : ℝ → F) :
    ∫ t, φ t ∂((gammaMeasure a r).map g) =
      ∫ t in Ioi 0, (gammaPDFReal a r (h t) * (-h' t)) • φ t :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r ▸
    integral_map_withDensity_of_hasDerivAt_nonpos_Ioi hg_meas hg_inv hh_inv hh_deriv hh'_nonpos
      (measurable_gammaPDFReal a r) (fun x _ ↦ gammaPDFReal_nonneg ha hr x) φ

end GammaDensity

/-! ### 5. Inverses of continuous strictly antitone and monotone maps on `Set.Ioi 0` -/

private lemma continuousOn_of_bracket_inv {h : ℝ → ℝ}
    (hs : ∀ y > 0, ∀ ε > 0, ∃ x₁ x₂ a b, 0 < a ∧ a < y ∧ y < b ∧
      h y - ε < x₁ ∧ x₂ < h y + ε ∧ ∀ z, a < z → z < b → x₁ < h z ∧ h z < x₂) :
    ContinuousOn h (Ioi 0) :=
  fun y hy ↦ ContinuousAt.continuousWithinAt <| Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨x₁, x₂, a, b, _, ha, hb, hx₁, hx₂, hbound⟩ := hs y hy ε hε
    refine ⟨min (y - a) (b - y), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have ⟨hl, hr⟩ := hbound z (by linarith [(abs_lt.mp (hz.trans_le (min_le_left _ _))).1])
      (by linarith [(abs_lt.mp (hz.trans_le (min_le_right _ _))).2])
    rw [abs_lt]; constructor <;> linarith

private lemma hasDerivAt_invFunOn_aux {f : ℝ → ℝ} {y f' : ℝ} (hy : 0 < y)
    (hcont : ContinuousOn (invFunOn f (Ioi 0)) (Ioi 0))
    (hright : ∀ z > 0, f (invFunOn f (Ioi 0) z) = z)
    (hf_deriv : HasDerivAt f f' (invFunOn f (Ioi 0) y)) (hf' : f' ≠ 0) :
    HasDerivAt (invFunOn f (Ioi 0)) f'⁻¹ y :=
  hf_deriv.of_local_left_inverse (hcont.continuousAt (Ioi_mem_nhds hy)) hf'
    (by filter_upwards [Ioi_mem_nhds hy] with z hz; exact hright z hz)

private lemma pos_of_strictAntiOn_tendsto_zero {f : ℝ → ℝ} (hf_anti : StrictAntiOn f (Ioi 0))
    (hf_top : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  exact (le_of_tendsto_of_tendsto hf_top tendsto_const_nhds <| by
    filter_upwards [eventually_ge_atTop (x + 1)] with t ht
    exact hf_anti.antitoneOn hx1 (hx1.trans_le ht) ht).trans_lt (hf_anti hx hx1 (lt_add_one x))

/-- Left-inverse property for `Function.invFunOn f (Ioi 0)` of strictly antitone `f`. -/
theorem invFunOn_strictAntiOn_Ioi_left {f : ℝ → ℝ} (hf_anti : StrictAntiOn f (Ioi 0))
    (hf_top : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 < f x ∧ Function.invFunOn f (Ioi 0) (f x) = x :=
  ⟨pos_of_strictAntiOn_tendsto_zero hf_anti hf_top hx, hf_anti.injOn.leftInvOn_invFunOn hx⟩

section InverseStrictAntiOn
variable {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0)) (hf_anti : StrictAntiOn f (Ioi 0))
  (hf_zero : Tendsto f (𝓝[>] 0) atTop) (hf_top : Tendsto f atTop (𝓝 0))
include hf_cont hf_anti hf_zero hf_top

/-- Continuous strictly antitone `f` on `(0, ∞)` with `f(0⁺) = +∞`, `f(+∞) = 0` maps `(0, ∞)` onto
`(0, ∞)`. -/
theorem image_Ioi_of_strictAntiOn : f '' Ioi 0 = Ioi 0 := by
  have _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  exact Subset.antisymm (fun _ ⟨_, hx, h⟩ ↦ h ▸ pos_of_strictAntiOn_tendsto_zero hf_anti hf_top hx)
    (isPreconnected_Ioi.intermediate_value_Ioi (l₁ := atTop) (l₂ := 𝓝[>] 0)
      (le_principal_iff.mpr (eventually_gt_atTop 0)) inf_le_right hf_cont hf_top hf_zero)

/-- Right-inverse property for `Function.invFunOn f (Ioi 0)` of strictly antitone `f`. -/
theorem invFunOn_strictAntiOn_Ioi_right {y : ℝ} (hy : 0 < y) :
    0 < Function.invFunOn f (Ioi 0) y ∧ f (Function.invFunOn f (Ioi 0) y) = y :=
  invFunOn_pos (show y ∈ f '' Ioi 0 by
    rw [image_Ioi_of_strictAntiOn hf_cont hf_anti hf_zero hf_top]; exact hy)

/-- `Function.invFunOn f (Ioi 0)` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_invFunOn_Ioi : StrictAntiOn (Function.invFunOn f (Ioi 0)) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have ⟨h1p, h1e⟩ := invFunOn_strictAntiOn_Ioi_right hf_cont hf_anti hf_zero hf_top hy₁
  have ⟨h2p, h2e⟩ := invFunOn_strictAntiOn_Ioi_right hf_cont hf_anti hf_zero hf_top hy₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with hEq | hlt'
  · exact hlt.ne (by rw [← h1e, ← h2e, hEq])
  · have := hf_anti h1p h2p hlt'; rw [h1e, h2e] at this; exact hlt.asymm this

/-- `Function.invFunOn f (Ioi 0)` is continuous on `(0, ∞)` for continuous strictly antitone `f`. -/
theorem continuousOn_invFunOn_of_strictAntiOn_Ioi :
    ContinuousOn (Function.invFunOn f (Ioi 0)) (Ioi 0) := by
  have hh := strictAntiOn_invFunOn_Ioi hf_cont hf_anti hf_zero hf_top
  refine continuousOn_of_bracket_inv fun y hy ε hε ↦ ?_
  have ⟨hx, hfy⟩ := invFunOn_strictAntiOn_Ioi_right hf_cont hf_anti hf_zero hf_top hy
  let x := Function.invFunOn f (Ioi 0) y
  let x₁ := max (x / 2) (x - ε / 2)
  have hx₁ : 0 < x₁ := (half_pos hx).trans_le (le_max_left _ _)
  have hx₂ : 0 < x + ε / 2 := by linarith
  have ha : f (x + ε / 2) < y := hfy ▸ hf_anti hx hx₂ (by linarith)
  have hb : y < f x₁ :=
    hfy ▸ hf_anti hx₁ hx (max_lt (half_lt_self hx) (sub_lt_self x (half_pos hε)))
  have hfa : 0 < f (x + ε / 2) := pos_of_strictAntiOn_tendsto_zero hf_anti hf_top hx₂
  refine ⟨x₁, x + ε / 2, f (x + ε / 2), f x₁, hfa, ha, hb,
    by linarith [le_max_right (x / 2) (x - ε / 2)], by linarith, fun z hza hzb ↦
      ⟨(invFunOn_strictAntiOn_Ioi_left hf_anti hf_top hx₁).2 ▸
        hh (hfa.trans hza) (hfa.trans (ha.trans hb)) hzb,
      (invFunOn_strictAntiOn_Ioi_left hf_anti hf_top hx₂).2 ▸ hh hfa (hfa.trans hza) hza⟩⟩

/-- Extending `Function.invFunOn f (Ioi 0)` by `0` off `(0, ∞)` is Borel measurable. -/
theorem measurable_ite_invFunOn_of_strictAntiOn_Ioi :
    Measurable (fun y : ℝ ↦ if 0 < y then Function.invFunOn f (Ioi 0) y else 0) :=
  measurable_ite_Ioi_of_continuousOn
    (continuousOn_invFunOn_of_strictAntiOn_Ioi hf_cont hf_anti hf_zero hf_top)

/-- Inverse-function derivative for `Function.invFunOn f (Ioi 0)` of strictly antitone `f`. -/
theorem hasDerivAt_invFunOn_of_strictAntiOn_Ioi {y f' : ℝ} (hy : 0 < y)
    (hf_deriv : HasDerivAt f f' (Function.invFunOn f (Ioi 0) y)) (hf' : f' ≠ 0) :
    HasDerivAt (Function.invFunOn f (Ioi 0)) f'⁻¹ y :=
  hasDerivAt_invFunOn_aux hy
    (continuousOn_invFunOn_of_strictAntiOn_Ioi hf_cont hf_anti hf_zero hf_top)
    (fun _ hz ↦ (invFunOn_strictAntiOn_Ioi_right hf_cont hf_anti hf_zero hf_top hz).2)
    hf_deriv hf'

end InverseStrictAntiOn

private lemma pos_of_strictMonoOn_tendsto_zero {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 < f x :=
  (le_of_tendsto_of_tendsto hf_zero tendsto_const_nhds <| by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with t ht
    exact hf_mono.monotoneOn ht.1 (half_pos hx) ht.2.le).trans_lt
    (hf_mono (half_pos hx) hx (half_lt_self hx))

/-- Left-inverse property for `Function.invFunOn f (Ioi 0)` of strictly monotone `f`. -/
theorem invFunOn_strictMonoOn_Ioi_left {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 < f x ∧ Function.invFunOn f (Ioi 0) (f x) = x :=
  ⟨pos_of_strictMonoOn_tendsto_zero hf_mono hf_zero hx, hf_mono.injOn.leftInvOn_invFunOn hx⟩

section InverseStrictMonoOn
variable {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0)) (hf_mono : StrictMonoOn f (Ioi 0))
  (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop atTop)
include hf_cont hf_mono hf_zero hf_top

/-- Continuous strictly monotone `f` on `(0, ∞)` with `f(0⁺) = 0`, `f(+∞) = +∞` maps `(0, ∞)` onto
`(0, ∞)`. -/
theorem image_Ioi_of_strictMonoOn : f '' Ioi 0 = Ioi 0 := by
  have _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  exact Subset.antisymm (fun _ ⟨_, hx, h⟩ ↦ h ▸ pos_of_strictMonoOn_tendsto_zero hf_mono hf_zero hx)
    (isPreconnected_Ioi.intermediate_value_Ioi (l₁ := 𝓝[>] 0) (l₂ := atTop)
      inf_le_right (le_principal_iff.mpr (eventually_gt_atTop 0)) hf_cont hf_zero hf_top)

/-- Right-inverse property for `Function.invFunOn f (Ioi 0)` of strictly monotone `f`. -/
theorem invFunOn_strictMonoOn_Ioi_right {y : ℝ} (hy : 0 < y) :
    0 < Function.invFunOn f (Ioi 0) y ∧ f (Function.invFunOn f (Ioi 0) y) = y :=
  invFunOn_pos (show y ∈ f '' Ioi 0 by
    rw [image_Ioi_of_strictMonoOn hf_cont hf_mono hf_zero hf_top]; exact hy)

/-- `Function.invFunOn f (Ioi 0)` is strictly monotone on `(0, ∞)`. -/
theorem strictMonoOn_invFunOn_Ioi : StrictMonoOn (Function.invFunOn f (Ioi 0)) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have ⟨h1p, h1e⟩ := invFunOn_strictMonoOn_Ioi_right hf_cont hf_mono hf_zero hf_top hy₁
  have ⟨h2p, h2e⟩ := invFunOn_strictMonoOn_Ioi_right hf_cont hf_mono hf_zero hf_top hy₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with hEq | hlt'
  · exact hlt.ne (by rw [← h1e, ← h2e, hEq])
  · have := hf_mono h2p h1p hlt'; rw [h1e, h2e] at this; exact hlt.asymm this

/-- `Function.invFunOn f (Ioi 0)` is continuous on `(0, ∞)` for continuous strictly monotone `f`. -/
theorem continuousOn_invFunOn_of_strictMonoOn_Ioi :
    ContinuousOn (Function.invFunOn f (Ioi 0)) (Ioi 0) := by
  have hh := strictMonoOn_invFunOn_Ioi hf_cont hf_mono hf_zero hf_top
  refine continuousOn_of_bracket_inv fun y hy ε hε ↦ ?_
  have ⟨hx, hfy⟩ := invFunOn_strictMonoOn_Ioi_right hf_cont hf_mono hf_zero hf_top hy
  let x := Function.invFunOn f (Ioi 0) y
  let x₁ := max (x / 2) (x - ε / 2)
  have hx₁ : 0 < x₁ := (half_pos hx).trans_le (le_max_left _ _)
  have hx₂ : 0 < x + ε / 2 := by linarith
  have ha : f x₁ < y :=
    hfy ▸ hf_mono hx₁ hx (max_lt (half_lt_self hx) (sub_lt_self x (half_pos hε)))
  have hb : y < f (x + ε / 2) := hfy ▸ hf_mono hx hx₂ (by linarith)
  have hfa : 0 < f x₁ := pos_of_strictMonoOn_tendsto_zero hf_mono hf_zero hx₁
  refine ⟨x₁, x + ε / 2, f x₁, f (x + ε / 2), hfa, ha, hb,
    by linarith [le_max_right (x / 2) (x - ε / 2)], by linarith, fun z hza hzb ↦
      ⟨(invFunOn_strictMonoOn_Ioi_left hf_mono hf_zero hx₁).2 ▸ hh hfa (hfa.trans hza) hza,
      (invFunOn_strictMonoOn_Ioi_left hf_mono hf_zero hx₂).2 ▸
        hh (hfa.trans hza) (hfa.trans (ha.trans hb)) hzb⟩⟩

/-- Extending `Function.invFunOn f (Ioi 0)` by `0` off `(0, ∞)` is Borel measurable. -/
theorem measurable_ite_invFunOn_of_strictMonoOn_Ioi :
    Measurable (fun y : ℝ ↦ if 0 < y then Function.invFunOn f (Ioi 0) y else 0) :=
  measurable_ite_Ioi_of_continuousOn
    (continuousOn_invFunOn_of_strictMonoOn_Ioi hf_cont hf_mono hf_zero hf_top)

/-- Inverse-function derivative for `Function.invFunOn f (Ioi 0)` of strictly monotone `f`. -/
theorem hasDerivAt_invFunOn_of_strictMonoOn_Ioi {y f' : ℝ} (hy : 0 < y)
    (hf_deriv : HasDerivAt f f' (Function.invFunOn f (Ioi 0) y)) (hf' : f' ≠ 0) :
    HasDerivAt (Function.invFunOn f (Ioi 0)) f'⁻¹ y :=
  hasDerivAt_invFunOn_aux hy
    (continuousOn_invFunOn_of_strictMonoOn_Ioi hf_cont hf_mono hf_zero hf_top)
    (fun _ hz ↦ (invFunOn_strictMonoOn_Ioi_right hf_cont hf_mono hf_zero hf_top hz).2)
    hf_deriv hf'

end InverseStrictMonoOn

/-! ### 6. Isotropic Proper Complex Gaussian Squared Euclidean Norms -/

section ComplexGaussianNormSq

open TauCeti TauCeti.Probability
open scoped ComplexOrder

/-- Standard circularly symmetric complex Gaussian measure $\mathcal{CN}(0, 1)$ on `ℂ`
(independent `N(0, 1/2)` real and imaginary parts, so `E[‖z‖^2] = 1`). -/
noncomputable def stdComplexGaussianMeasure : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)

/-- Definitional expansion of `stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_def :
    stdComplexGaussianMeasure =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0) := rfl

/-- `stdComplexGaussianMeasure` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_stdComplexGaussianMeasure :
    IsProbabilityMeasure stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]; infer_instance

/-- Real and imaginary parts of `stdComplexGaussianMeasure` are independent `N(0, 1/2)`. -/
@[simp, grind =]
theorem map_re_im_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
  rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hval : ((1 : ℝ) / 2).toNNReal = (2⁻¹ : ℝ≥0) := by ext; norm_num
  simpa only [Function.comp_def, Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero,
    Matrix.one_apply_eq, Complex.one_re, hval] using
    map_re_im_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0

/-- Squared modulus of `stdComplexGaussianMeasure` is `expMeasure 1`. -/
@[simp, grind =]
theorem map_norm_sq_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 := by
  rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re,
    one_mul, Measure.map_id'] using map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0

/-- Expected squared modulus of `stdComplexGaussianMeasure` equals `1`. -/
@[simp, grind =]
theorem integral_norm_sq_stdComplexGaussianMeasure :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂stdComplexGaussianMeasure = 1 := by
  have h := integral_map (μ := stdComplexGaussianMeasure)
    (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (f := id) (by fun_prop) (by fun_prop)
  rw [map_norm_sq_stdComplexGaussianMeasure] at h
  refine h.symm.trans ?_
  change ∫ x : ℝ, x ∂gammaMeasure 1 1 = 1
  simp [integral_id_gammaMeasure (a := (1 : ℝ)) (r := (1 : ℝ)) one_pos one_pos]

private lemma hasLaw_const_mul_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {a c : ℝ} (hY : HasLaw Y (gammaMeasure a 1) P) (hc : 0 < c) :
    HasLaw (fun ω ↦ c * Y ω) (gammaMeasure a c⁻¹) P :=
  (HasLaw.mk (measurable_const_mul c).aemeasurable
    (by simpa [one_div] using gammaMeasure_map_const_mul (a := a) (r := 1) hc)).fun_comp hY

/-- Scaling the squared modulus of a `stdComplexGaussianMeasure` variable by `ρ > 0` gives
`expMeasure ρ⁻¹`. -/
theorem hasLaw_mul_norm_sq_of_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} (hh : HasLaw h stdComplexGaussianMeasure P) {ρ : ℝ} (hρ : 0 < ρ) :
    HasLaw (fun ω ↦ ρ * ‖h ω‖ ^ 2) (expMeasure ρ⁻¹) P :=
  hasLaw_const_mul_gamma (a := 1)
    ((HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).fun_comp hh) hρ

/-- `properComplexGaussianMeasure 0 1` equals the product measure
`Measure.pi (fun _ : ι ↦ stdComplexGaussianMeasure)`. -/
theorem properComplexGaussianMeasure_zero_one_eq_pi (ι : Type*) [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
      Measure.pi (fun _ : ι ↦ stdComplexGaussianMeasure) := by
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hS := (posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2 h1
  let μ := multivariateGaussian (complexToRealEuclidean ι 0)
    (complexGaussianRealCovariance (1 : Matrix ι ι ℂ))
  let X : ι → Bool → EuclideanSpace ℝ (ι ⊕ ι) → ℝ :=
    fun i b x ↦ bif b then x (Sum.inr i) else x (Sum.inl i)
  have hX_gauss : HasGaussianLaw (fun x i b ↦ X i b x) μ := by
    let L : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι → Bool → ℝ) := ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun b ↦
        bif b then EuclideanSpace.proj (Sum.inr i) else EuclideanSpace.proj (Sum.inl i)
    convert (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L using 1
    ext x i b; cases b <;> rfl
  have hX_ind : iIndepFun (fun i x b ↦ X i b x) μ := by
    refine hX_gauss.iIndepFun_of_covariance_eval fun i j hij b c ↦ ?_
    cases b <;> cases c
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean ι 0) hS (Sum.inl i) (Sum.inl j)
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean ι 0) hS (Sum.inl i) (Sum.inr j)
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean ι 0) hS (Sum.inr i) (Sum.inl j)
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean ι 0) hS (Sum.inr i) (Sum.inr j)
  let combine : (Bool → ℝ) → ℂ := fun u ↦ (u false : ℂ) + (u true : ℂ) * Complex.I
  have hlaw_μ (i : ι) :
      HasLaw (fun x ↦ combine (fun b ↦ X i b x)) stdComplexGaussianMeasure μ := by
    rw [show (fun x ↦ combine (fun b ↦ X i b x)) =
      (fun z : ι → ℂ ↦ z i) ∘ (complexToRealEuclidean ι).symm by
        ext x; simp [combine, X, complexToRealEuclidean_symm_apply]]
    refine ⟨((measurable_pi_apply i).comp
      (complexToRealEuclidean ι).symm.continuous.measurable).aemeasurable, ?_⟩
    have hc := map_comp_properComplexGaussianMeasure (0 : ι → ℂ) h1 (fun _ : Fin 1 ↦ i)
    have hsub : (1 : Matrix ι ι ℂ).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) = 1 := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [show (0 : ι → ℂ) ∘ (fun _ : Fin 1 ↦ i) = 0 from rfl, hsub] at hc
    rw [← Measure.map_map (measurable_pi_apply i)
      (complexToRealEuclidean ι).symm.continuous.measurable,
      ← properComplexGaussianMeasure_def (0 : ι → ℂ) (1 : Matrix ι ι ℂ),
      stdComplexGaussianMeasure_def, ← hc, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
    rfl
  have hpi := ((hX_ind.comp (fun _ ↦ combine) (fun _ ↦ by fun_prop)).hasLaw_pi hlaw_μ).map_eq
  rw [show (fun x i ↦ combine (fun b ↦ X i b x)) = (complexToRealEuclidean ι).symm by
    ext x i; simp [combine, X, complexToRealEuclidean_symm_apply]] at hpi
  exact (properComplexGaussianMeasure_def (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).trans hpi

/-- Sum of squared norms of independent `stdComplexGaussianMeasure` variables over a nonempty
finite index type `ι` has law `gammaMeasure (Fintype.card ι) 1`. -/
theorem iIndepFun.hasLaw_sum_norm_sq_of_stdComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {h : ι → Ω → ℂ} (hind : iIndepFun h P)
    (hlaw : ∀ i : ι, HasLaw (h i) stdComplexGaussianMeasure P) :
    HasLaw (fun ω ↦ ∑ i : ι, ‖h i ω‖ ^ 2) (gammaMeasure (Fintype.card ι : ℝ) 1) P := by
  have hind_sq : iIndepFun (fun i ω ↦ ‖h i ω‖ ^ 2) P :=
    hind.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hlaw_sq (i : ι) : HasLaw (fun ω ↦ ‖h i ω‖ ^ 2) (gammaMeasure 1 1) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).fun_comp (hlaw i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    hind_sq.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ : ι ↦ (1 : ℝ))
      one_pos Finset.univ_nonempty (fun _ _ ↦ one_pos) (fun i _ ↦ hlaw_sq i)

/-- Scaled sum of squared norms of independent `stdComplexGaussianMeasure` variables has law
`gammaMeasure (Fintype.card ι) c⁻¹` for `0 < c`. -/
theorem iIndepFun.hasLaw_mul_sum_norm_sq_of_stdComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {h : ι → Ω → ℂ} (hind : iIndepFun h P)
    (hlaw : ∀ i : ι, HasLaw (h i) stdComplexGaussianMeasure P) {c : ℝ} (hc : 0 < c) :
    HasLaw (fun ω ↦ c * ∑ i : ι, ‖h i ω‖ ^ 2) (gammaMeasure (Fintype.card ι : ℝ) c⁻¹) P :=
  hasLaw_const_mul_gamma (hind.hasLaw_sum_norm_sq_of_stdComplexGaussian hlaw) hc

/-- Squared Euclidean norm under `Measure.pi (fun _ : ι ↦ stdComplexGaussianMeasure)` has law
`gammaMeasure (Fintype.card ι) 1` (no `[DecidableEq ι]` required). -/
@[simp, grind =]
theorem map_sum_norm_sq_pi_stdComplexGaussianMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    (Measure.pi (fun _ : ι ↦ stdComplexGaussianMeasure)).map (fun z ↦ ∑ i : ι, ‖z i‖ ^ 2) =
      gammaMeasure (Fintype.card ι : ℝ) 1 :=
  ((iIndepFun_pi (μ := fun _ : ι ↦ stdComplexGaussianMeasure)
    (fun _ ↦ aemeasurable_id)).hasLaw_sum_norm_sq_of_stdComplexGaussian fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (MeasureTheory.measurePreserving_eval
      (fun _ : ι ↦ stdComplexGaussianMeasure) i).map_eq⟩).map_eq

/-- Squared Euclidean norm under `properComplexGaussianMeasure 0 1` has law
`gammaMeasure (Fintype.card ι) 1`. -/
@[simp, grind =]
theorem map_sum_norm_sq_properComplexGaussianMeasure (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map
        (fun z ↦ ∑ i : ι, ‖z i‖ ^ 2) = gammaMeasure (Fintype.card ι : ℝ) 1 := by
  rw [properComplexGaussianMeasure_zero_one_eq_pi, map_sum_norm_sq_pi_stdComplexGaussianMeasure]

/-- Positively scaled squared Euclidean norm of a `properComplexGaussianMeasure 0 1` vector has
law `gammaMeasure (Fintype.card ι) c⁻¹`. -/
theorem hasLaw_mul_sum_norm_sq_properComplexGaussianMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] {P : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    {c : ℝ} (hc : 0 < c) :
    HasLaw (fun ω ↦ c * ∑ i : ι, ‖Z ω i‖ ^ 2) (gammaMeasure (Fintype.card ι : ℝ) c⁻¹) P :=
  hasLaw_const_mul_gamma
    ((HasLaw.mk (by fun_prop : Measurable fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2).aemeasurable
      (map_sum_norm_sq_properComplexGaussianMeasure ι)).fun_comp hZ) hc

end ComplexGaussianNormSq

/-! ### 7. Active Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open TauCeti.Probability

/-- Active witness for antitone pushforward: `expMeasure 1` under `x ↦ 1 / x` has density
`exp (-t⁻¹) * t⁻²` on `(0, ∞)` and CDF `exp (-t⁻¹)` for `0 < t`. -/
theorem witness_expMeasure_map_inv :
    (expMeasure 1).map (fun x : ℝ ↦ 1 / x) = volume.withDensity (fun t : ℝ ↦
        ENNReal.ofReal (if 0 < t then Real.exp (-t⁻¹) * t⁻¹ ^ 2 else 0)) ∧
      ∀ t > 0, cdf ((expMeasure 1).map (fun x : ℝ ↦ 1 / x)) t = Real.exp (-t⁻¹) := by
  have hg_inv : ∀ x > (0 : ℝ), 0 < 1 / x ∧ 1 / (1 / x) = x :=
    fun x hx ↦ ⟨one_div_pos.mpr hx, one_div_one_div x⟩
  have hh_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t :=
    fun t ht ↦ by simpa only [one_div] using hasDerivAt_inv ht.ne'
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hmap := map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonpos_Ioi (a := 1) (r := 1)
      (g := fun x : ℝ ↦ 1 / x) (h := fun t : ℝ ↦ 1 / t) (h' := fun t : ℝ ↦ -(t ^ 2)⁻¹)
      (by fun_prop) hg_inv hg_inv hh_deriv (fun t ht ↦ neg_nonpos.mpr (by positivity))
    change (gammaMeasure 1 1).map (fun x : ℝ ↦ 1 / x) = _
    rw [hmap]; congr 1; funext t; by_cases ht : 0 < t
    · rw [ite_eq_left ht, ite_eq_left ht, gammaPDFReal_of_nonneg (one_div_pos.mpr ht).le]
      simp [one_div, neg_neg, inv_pow]
    · simp [ht]
  · let _ := isProbabilityMeasure_expMeasure one_pos
    rw [cdf_map_of_strictAntiOn_Ioi (ae_pos_expMeasure 1) (by fun_prop)
      (fun a ha _ _ hab ↦ one_div_lt_one_div_of_lt ha hab) hg_inv ht, cdf_expMeasure_eq one_pos]
    simp [one_div, (inv_pos.mpr ht).le]

/-- Active witness for monotone pushforward: `expMeasure 1` under `x ↦ 2 * x` has density
`exp (-(y / 2)) / 2` on `(0, ∞)` and CDF `1 - exp (-(y / 2))` for `0 < y`. -/
theorem witness_expMeasure_map_two_mul :
    (expMeasure 1).map (fun x : ℝ ↦ 2 * x) = volume.withDensity (fun y : ℝ ↦
        ENNReal.ofReal (if 0 < y then Real.exp (-(y / 2)) * (1 / 2) else 0)) ∧
      ∀ y > 0, cdf ((expMeasure 1).map (fun x : ℝ ↦ 2 * x)) y = 1 - Real.exp (-(y / 2)) := by
  have hg_inv : ∀ x > (0 : ℝ), 0 < 2 * x ∧ (2 * x) / 2 = x := fun x hx ↦ ⟨by linarith, by ring⟩
  have hh_inv : ∀ y > (0 : ℝ), 0 < y / 2 ∧ 2 * (y / 2) = y := fun y hy ↦ ⟨by linarith, by ring⟩
  refine ⟨?_, fun y hy ↦ ?_⟩
  · have hmap := map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonneg_Ioi (a := 1) (r := 1)
      (g := fun x : ℝ ↦ 2 * x) (h := fun y : ℝ ↦ y / 2) (h' := fun _ ↦ 1 / 2) (by fun_prop)
      hg_inv hh_inv (fun y _ ↦ (hasDerivAt_id' y).div_const 2) (fun _ _ ↦ by norm_num)
    change (gammaMeasure 1 1).map (fun x : ℝ ↦ 2 * x) = _
    rw [hmap]; congr 1; funext y; by_cases hy : 0 < y
    · rw [ite_eq_left hy, ite_eq_left hy, gammaPDFReal_of_nonneg (by linarith)]; simp
    · simp [hy]
  · let _ := isProbabilityMeasure_expMeasure one_pos
    rw [cdf_map_of_strictMonoOn_Ioi (ae_pos_expMeasure 1) (by fun_prop)
      (fun _ _ _ _ hab ↦ by linarith) hh_inv hy, cdf_expMeasure_eq one_pos]
    simp [show (0 : ℝ) ≤ y / 2 by linarith]

/-- Active witness for `properComplexGaussianMeasure` on `Fin 2 → ℂ`: the squared Euclidean norm
`‖z 0‖ ^ 2 + ‖z 1‖ ^ 2` has law `gammaMeasure 2 1`. -/
theorem witness_properComplexGaussianMeasure_finTwo :
    (properComplexGaussianMeasure (0 : Fin 2 → ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)).map
        (fun z ↦ ∑ i : Fin 2, ‖z i‖ ^ 2) = gammaMeasure 2 1 := by
  simpa using map_sum_norm_sq_properComplexGaussianMeasure (Fin 2)

/-- Sharpness witness showing `[NullSingletonClass μ]` cannot be omitted in
`cdf_map_of_strictAntiOn_Ioi`: for `μ = Measure.dirac 1` and `g x = 1 / x`, every other hypothesis
holds, yet `cdf (μ.map g) 1 = 1 ≠ 0 = 1 - cdf μ 1`. -/
theorem witness_strictAntiOn_cdf_fails_without_nullSingleton :
    let μ : Measure ℝ := Measure.dirac 1
    let g : ℝ → ℝ := fun x ↦ 1 / x
    (∀ᵐ x ∂μ, 0 < x) ∧ StrictAntiOn g (Ioi 0) ∧ cdf (μ.map g) 1 ≠ 1 - cdf μ (g 1) := by
  refine ⟨by simp, fun a ha _ _ hab ↦ one_div_lt_one_div_of_lt ha hab, ?_⟩
  have hmap : (Measure.dirac (1 : ℝ)).map (fun x : ℝ ↦ 1 / x) = Measure.dirac 1 := by
    rw [Measure.map_dirac' (by fun_prop)]; norm_num
  have hcdf1 : cdf (Measure.dirac (1 : ℝ)) 1 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]; simp
  rw [hmap]; norm_num [hcdf1]

end Witnesses

end ProbabilityTheory
