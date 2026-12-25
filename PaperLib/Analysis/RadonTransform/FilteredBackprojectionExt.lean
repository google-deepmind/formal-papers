module

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.RadonTransform.FilteredBackprojection
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Fourier.RieszPotential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.Fourier.Decay

/-!
# Two-Dimensional Fourier-Slice Inversion and Hilbert-Derivative Integrability

Develops polar Fourier-slice inversion and $C^3_c$ Fourier-analytic Hilbert-derivative identities
on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), complementing and re-exporting
`PaperLib.Analysis.RadonTransform.FilteredBackprojection`:

1. **Half-circle polar reduction and Fourier-slice Radon inversion**
   (`integral_eq_intervalIntegral_unitCircleMap`, `radonTransform_fourier_inversion`,
   `realRadonTransform_fourier_inversion`).
2. **$C^3_c$ Fourier decay, Hilbert transform of derivatives, and 2D Fourier integrability**
   (`exists_one_add_norm_pow_mul_norm_fourier_le_of_contDiff`,
   `deriv_sub_deriv_add_eq_fourier_integral`, `hilbertTransformPV_deriv_eq_fourier`,
   `integrable_fourier_euclideanTwo_of_contDiff_three`,
   `integrable_fourier_ofReal_of_contDiff_three`).

## References

* Matvei Fedin, Kirill Gubarev, Andrey Morozov, *Limits of the inverse scattering problem*,
  arXiv:2608.13105 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter InnerProductSpace Real Set Topology
open scoped FourierTransform

section PolarFourierInversion

private noncomputable def planeProdEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_planeProdEquiv :
    MeasurePreserving planeProdEquiv (volume.prod volume) volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))

private lemma planeProdEquiv_polarCoord_symm (r θ : ℝ) :
    planeProdEquiv (polarCoord.symm (r, θ)) = r • (unitCircleMap θ).val := by
  ext i; fin_cases i <;>
    simp [planeProdEquiv, polarCoord_symm_apply, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]

private lemma unitCircleMap_add_pi (θ : ℝ) :
    (unitCircleMap (θ + Real.pi)).val = -(unitCircleMap θ).val := by
  ext i; fin_cases i <;>
    simp [unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one, Real.cos_add_pi, Real.sin_add_pi]

private lemma unitCircleMap_sub_pi (θ : ℝ) :
    (unitCircleMap (θ - Real.pi)).val = -(unitCircleMap θ).val := by
  have h := unitCircleMap_add_pi (θ - Real.pi)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-- Half-circle polar coordinate integral reduction on $\mathbb{R}^2$: for any integrable
function $G \colon \mathbb{R}^2 \to E$, $\int_{\mathbb{R}^2} G(\xi)\,d\xi =
\int_0^\pi \int_{\mathbb{R}} |r| \cdot G(r \omega(\theta))\,dr\,d\theta$. -/
theorem integral_eq_intervalIntegral_unitCircleMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : EuclideanSpace ℝ (Fin 2) → E} (hG : Integrable G volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ r : ℝ, |r| • G (r • (unitCircleMap θ).val) := by
  have hG_prod : Integrable (fun p : ℝ × ℝ ↦ G (planeProdEquiv p)) volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_planeProdEquiv.integrable_comp_emb
      planeProdEquiv.measurableEmbedding).mpr hG
  let H : ℝ × ℝ → E := fun p ↦ |p.1| • G (p.1 • (unitCircleMap p.2).val)
  have hH_polar : IntegrableOn H (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have h_im := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := (volume : Measure (ℝ × ℝ))) polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn (fun p ↦ G (planeProdEquiv p))).mp
      (by simpa only [OpenPartialHomeomorph.symm_image_target_eq_source]
        using hG_prod.integrableOn)
    refine h_im.congr (ae_restrict_of_forall_mem polarCoord.open_target.measurableSet
      fun p hp ↦ ?_)
    rw [polarCoord_target, Set.mem_prod] at hp; dsimp only [H]
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1, planeProdEquiv_polarCoord_symm]
  have hH_prod_polar : Integrable H ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hH_polar
  have h_polar_int : ∫ p : ℝ × ℝ, G (planeProdEquiv p) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioi (0 : ℝ), H (r, θ) := by
    rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ G (planeProdEquiv p)), polarCoord_target,
      show (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • G (planeProdEquiv (polarCoord.symm p))) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, H p from
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ by
        dsimp only [H]; rw [abs_of_pos hp.1, planeProdEquiv_polarCoord_symm],
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hH_prod_polar]
  have hH_split_Ioo : (∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioi (0 : ℝ), H (r, θ)) =
      (∫ θ in Set.Ioo (-Real.pi) 0, ∫ r in Set.Ioi (0 : ℝ), H (r, θ)) +
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ r in Set.Ioi (0 : ℝ), H (r, θ) := by
    have h_ae_set : (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo (0 : ℝ) Real.pi : Set ℝ) =ᵐ[volume]
        Set.Ioo (-Real.pi) Real.pi := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_singleton (a := (0 : ℝ)))] with θ hθ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioo] at hθ ⊢
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans Real.pi_pos⟩)
        (fun h2 ↦ ⟨(neg_lt_zero.mpr Real.pi_pos).trans h2.1, h2.2⟩),
        fun h ↦ (lt_or_gt_of_ne hθ).elim (fun hlt ↦ .inl ⟨h.1, hlt⟩)
          (fun hgt ↦ .inr ⟨hgt, h.2⟩)⟩
    have hInt_Ioo : IntegrableOn (fun θ ↦ ∫ r in Set.Ioi (0 : ℝ), H (r, θ))
        (Set.Ioo (-Real.pi) Real.pi) := hH_prod_polar.integral_prod_right
    rw [← setIntegral_congr_set h_ae_set,
      setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo (-Real.pi) 0)
        (h2 : _ ∈ Set.Ioo (0 : ℝ) Real.pi) ↦ lt_asymm h1.2 h2.1) measurableSet_Ioo
        (hInt_Ioo.mono_set (Set.Ioo_subset_Ioo_right Real.pi_pos.le))
        (hInt_Ioo.mono_set (Set.Ioo_subset_Ioo_left (neg_lt_zero.mpr Real.pi_pos).le))]
  have h_neg_side : (∫ θ in Set.Ioo (-Real.pi) 0, ∫ r in Set.Ioi (0 : ℝ), H (r, θ)) =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ r in Set.Iio (0 : ℝ), H (r, θ) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_sub_right_eq_self _ Real.pi]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    have hmem : θ - Real.pi ∈ Set.Ioo (-Real.pi) 0 ↔ θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    dsimp only; by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem (hmem.mpr hθ), Set.indicator_of_mem hθ,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only; by_cases hr : r ∈ Set.Iio (0 : ℝ)
      · rw [Set.indicator_of_mem (neg_pos.mpr hr), Set.indicator_of_mem hr]
        dsimp only [H]; rw [abs_neg, neg_smul, unitCircleMap_sub_pi, smul_neg, neg_neg]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iio, not_lt] using hr),
          Set.indicator_of_notMem hr]
    · rw [Set.indicator_of_notMem (mt hmem.mp hθ), Set.indicator_of_notMem hθ]
  have h_pos_prod : Integrable H
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hH_polar.mono_set (Set.prod_mono Subset.rfl
      (Set.Ioo_subset_Ioo_left (neg_lt_zero.mpr Real.pi_pos).le))
  have h_neg_prod : Integrable H
      ((volume.restrict (Set.Iio (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) := by
    let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.neg ℝ).prodCongr (Homeomorph.subRight Real.pi).toMeasurableEquiv
    have hpre : φ ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) 0) =
        Set.Iio (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi := by
      ext ⟨r, θ⟩; change 0 < -r ∧ -Real.pi < θ - Real.pi ∧ θ - Real.pi < 0 ↔
        r < 0 ∧ 0 < θ ∧ θ < Real.pi
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    have h_pull : IntegrableOn (H ∘ φ) (φ ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) 0))
        (volume.prod volume) :=
      (((Measure.measurePreserving_neg volume).prod
        (measurePreserving_sub_right volume Real.pi)).integrableOn_comp_preimage
        φ.measurableEmbedding (f := H) (s := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) 0)).mpr (by
          rw [← Measure.volume_eq_prod]
          exact hH_polar.mono_set (Set.prod_mono Subset.rfl
            (Set.Ioo_subset_Ioo_right Real.pi_pos.le)))
    rw [hpre] at h_pull
    change Integrable (H ∘ φ)
      ((volume.prod volume).restrict (Set.Iio (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi)) at h_pull
    rw [← Measure.prod_restrict] at h_pull
    refine h_pull.congr (ae_of_all _ fun ⟨r, θ⟩ ↦ ?_)
    change |(-r)| • G ((-r) • (unitCircleMap (θ - Real.pi)).val) = H (r, θ)
    dsimp only [H]; rw [abs_neg, neg_smul, unitCircleMap_sub_pi, smul_neg, neg_neg]
  have h_combine : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ r in Set.Iio (0 : ℝ), H (r, θ)) +
        (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ r in Set.Ioi (0 : ℝ), H (r, θ)) =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ r : ℝ, H (r, θ) := by
    rw [← integral_add h_neg_prod.integral_prod_right h_pos_prod.integral_prod_right]
    refine integral_congr_ae ?_
    filter_upwards [h_neg_prod.prod_left_ae, h_pos_prod.prod_left_ae] with θ h1 h2
    have hr_ae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_singleton (a := (0 : ℝ)))] with r hr
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi, Set.mem_univ] at hr ⊢
      exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_gt_of_ne hr⟩
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ ha hb ↦ lt_asymm ha hb)
      measurableSet_Ioi h1 h2, setIntegral_congr_set hr_ae, setIntegral_univ]
  rw [← measurePreserving_planeProdEquiv.integral_comp' G, ← Measure.volume_eq_prod,
    h_polar_int, hH_split_Ioo, h_neg_side, h_combine, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Complex-valued 2D polar Fourier-slice Radon inversion formula: if $f \colon \mathbb{R}^2 \to
\mathbb{C}$ is continuous, integrable, and has integrable Fourier transform $\mathcal{F} f$, then
for every $x \in \mathbb{R}^2$,
$f(x) = \int_0^\pi \int_{\mathbb{R}} |r|\,\mathcal{F}(R f(\omega(\theta), \cdot))(r)\,
e^{2\pi i r \langle x, \omega(\theta)\rangle}\,dr\,d\theta$. -/
theorem radonTransform_fourier_inversion {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hfF_int : Integrable (𝓕 f) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    f x = ∫ θ in (0 : ℝ)..Real.pi, ∫ r : ℝ,
      ((|r| : ℝ) : ℂ) * 𝓕 (radonTransform f (unitCircleMap θ).val) r *
        Complex.exp (2 * Real.pi * Complex.I * r * ⟪x, (unitCircleMap θ).val⟫_ℝ) := by
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) • 𝓕 f ξ
  have hG_int : Integrable G volume := hfF_int.norm.mono'
    (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable).smul
      hfF_int.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
      dsimp only [G]; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hfF_int).symm x
  rw [Real.fourierInv_eq'] at hinv
  change f x = ∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ at hinv
  rw [hinv, integral_eq_intervalIntegral_unitCircleMap hG_int]
  refine intervalIntegral.integral_congr fun θ _ ↦ integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only [G]
  rw [Complex.real_smul, smul_eq_mul,
    fourier_radonTransform (unitCircleMap θ).val (by simp) hf_int r,
    show Complex.exp (↑(2 * Real.pi * ⟪r • (unitCircleMap θ).val, x⟫_ℝ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (⟪x, (unitCircleMap θ).val⟫_ℝ : ℂ)) by
      congr 1; rw [real_inner_smul_left, real_inner_comm (unitCircleMap θ).val x]; push_cast; ring]
  ring

/-- Real-valued 2D polar Fourier-slice Radon inversion formula: if $f \colon \mathbb{R}^2 \to
\mathbb{R}$ is continuous, integrable, and $\mathcal{F}(f_\mathbb{C})$ is integrable, then for
every $x \in \mathbb{R}^2$,
$(f(x) : \mathbb{C}) = \int_0^\pi \int_{\mathbb{R}} |r|\,
\mathcal{F}(R f(\omega(\theta), \cdot))(r)\,
e^{2\pi i r \langle x, \omega(\theta)\rangle}\,dr\,d\theta$. -/
theorem realRadonTransform_fourier_inversion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hfF_int : Integrable (𝓕 (fun y ↦ (f y : ℂ))) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (f x : ℂ) = ∫ θ in (0 : ℝ)..Real.pi, ∫ r : ℝ,
      ((|r| : ℝ) : ℂ) * 𝓕 (fun s ↦ (realRadonTransform f (unitCircleMap θ) s : ℂ)) r *
        Complex.exp (2 * Real.pi * Complex.I * r * ⟪x, (unitCircleMap θ).val⟫_ℝ) := by
  have h := radonTransform_fourier_inversion (Complex.continuous_ofReal.comp hf_cont)
    (Complex.ofRealCLM.integrable_comp hf_int) hfF_int x
  refine h.trans (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [show radonTransform (Complex.ofReal ∘ f) (unitCircleMap θ).val =
    fun s ↦ (realRadonTransform f (unitCircleMap θ) s : ℂ) from
    funext fun s ↦ radonTransform_ofReal_eq_realRadonTransform f (unitCircleMap θ) s]

end PolarFourierInversion

section HilbertDerivFourier

private lemma norm_exp_two_pi_I_rs (r s : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) * (s : ℂ) = ↑(2 * Real.pi * r * s) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_fourier_of_compact {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {g : V → E}
    (hsupp : HasCompactSupport g) (hg : Continuous g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (hg.integrable_of_hasCompactSupport hsupp)

/-- Explicit polynomial Fourier decay of order $N$ for any compactly supported $C^N$ function on
a finite-dimensional real inner product space $V$. -/
theorem exists_one_add_norm_pow_mul_norm_fourier_le_of_contDiff
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : V → E} (hsupp : HasCompactSupport f) {N : ℕ} (hf : ContDiff ℝ N f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V, (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ C := by
  have h_bd : ∀ p : ℕ, p ≤ N → ∃ Cp : ℝ, ∀ x : V, ‖iteratedFDeriv ℝ p f x‖ ≤ Cp := fun p hp ↦ by
    obtain ⟨Cp, hCp⟩ := hsupp.isCompact.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hp)).continuousOn
    refine ⟨max Cp 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact (hCp x hx).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp fun h ↦ hx (support_iteratedFDeriv_subset p h), norm_zero]
      exact le_max_right _ _
  choose Cp hCp using h_bd
  let M : ℝ := max ((Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩
    fun p ↦ if hp : p ≤ N then Cp p hp else 0) 0
  have hM : ∀ p ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ p f x‖ ≤ M := fun p hp x ↦ by
    have hsup := Finset.le_sup' (fun q ↦ if hq : q ≤ N then Cp q hq else 0)
      (Finset.mem_Iic.mpr hp)
    simp only [hp, ↓reduceDIte] at hsup
    exact (hCp p hp x).trans (hsup.trans (le_max_left _ _))
  exact ⟨2 ^ N * (M * volume.real (tsupport f)), by positivity, fun w ↦
    TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf
      hsupp.isCompact.measure_lt_top.ne Subset.rfl hM w⟩

/-- For compactly supported $C^3$ data $u \colon \mathbb{R} \to \mathbb{C}$, the weighted Fourier
norm $r \mapsto (1 + |r|) \|\mathcal{F} u(r)\|$ is integrable on $\mathbb{R}$. -/
theorem integrable_one_add_abs_mul_norm_fourier_of_contDiff_three {u : ℝ → ℂ}
    (hsupp : HasCompactSupport u) (hu : ContDiff ℝ 3 u) :
    Integrable (fun r : ℝ ↦ (1 + |r|) * ‖𝓕 u r‖) volume := by
  obtain ⟨C, _, hC⟩ := exists_one_add_norm_pow_mul_norm_fourier_le_of_contDiff
    hsupp (N := 3) (by simpa using hu)
  have hFu_cont := continuous_fourier_of_compact hsupp hu.continuous
  have h_dom : Integrable (fun r : ℝ ↦ C * (1 + ‖r‖) ^ (-(2 : ℝ))) volume :=
    (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul C
  refine h_dom.mono'
    ((continuous_const.add continuous_abs).mul hFu_cont.norm).aestronglyMeasurable
    (ae_of_all _ fun r ↦ ?_)
  have h1r : 0 < 1 + |r| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg h1r.le (norm_nonneg _)), Real.norm_eq_abs,
    Real.rpow_neg h1r.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos h1r)]
  calc (1 + |r|) * ‖𝓕 u r‖ * (1 + |r|) ^ 2
      = (1 + ‖r‖) ^ 3 * ‖𝓕 u r‖ := by rw [Real.norm_eq_abs]; ring
    _ ≤ C := hC r

/-- For compactly supported $C^3$ data $u \colon \mathbb{R} \to \mathbb{C}$, the first-moment
Fourier norm $r \mapsto |r| \|\mathcal{F} u(r)\|$ is integrable on $\mathbb{R}$. -/
theorem integrable_abs_mul_norm_fourier_of_contDiff_three {u : ℝ → ℂ}
    (hsupp : HasCompactSupport u) (hu : ContDiff ℝ 3 u) :
    Integrable (fun r : ℝ ↦ |r| * ‖𝓕 u r‖) volume := by
  have hFu_cont := continuous_fourier_of_compact hsupp hu.continuous
  refine (integrable_one_add_abs_mul_norm_fourier_of_contDiff_three hsupp hu).mono'
    (continuous_abs.mul hFu_cont.norm).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg r) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

/-- Fourier-inversion representation of the symmetric difference of $\partial_s u$ for compactly
supported $C^3$ data $u \colon \mathbb{R} \to \mathbb{C}$. -/
theorem deriv_sub_deriv_add_eq_fourier_integral {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 3 u) (s t : ℝ) :
    deriv u (s - t) - deriv u (s + t) =
      (4 * Real.pi : ℂ) * ∫ r : ℝ,
        (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
          (Real.sin (2 * Real.pi * r * t) : ℂ) := by
  have hdu_cd : ContDiff ℝ 2 (deriv u) := by simpa using hu.iterate_deriv' 2 1
  have hu_int : Integrable u volume := hu.continuous.integrable_of_hasCompactSupport hsupp
  have hdu_int : Integrable (deriv u) volume :=
    hdu_cd.continuous.integrable_of_hasCompactSupport hsupp.deriv
  have hFdu_eq : 𝓕 (deriv u) = fun r : ℝ ↦ (2 * Real.pi * Complex.I * (r : ℂ)) * 𝓕 u r := by
    rw [Real.fourier_deriv hu_int (hu.differentiable (by norm_num)) hdu_int]
    ext r; rw [smul_eq_mul]
  have hFdu_int : Integrable (𝓕 (deriv u)) volume := by
    rw [hFdu_eq]
    refine ((integrable_abs_mul_norm_fourier_of_contDiff_three hsupp hu).const_mul
      (2 * Real.pi)).mono' ?_ (ae_of_all _ fun r ↦ ?_)
    · exact ((continuous_const.mul Complex.continuous_ofReal).mul
        (continuous_fourier_of_compact hsupp hu.continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I]
      exact le_of_eq (by ring)
  have hinv := hdu_cd.continuous.fourierInv_fourier_eq hdu_int hFdu_int
  have h_eval (y : ℝ) : deriv u y = ∫ r : ℝ,
      Complex.exp (↑(2 * Real.pi * (r * y)) * Complex.I) *
        ((2 * Real.pi * Complex.I * (r : ℂ)) * 𝓕 u r) := by
    have := congr_fun hinv.symm y
    rw [Real.fourierInv_eq'] at this
    simpa [hFdu_eq, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm y _] using this
  have hint_shift (y : ℝ) : Integrable (fun r : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (r * y)) * Complex.I) *
        ((2 * Real.pi * Complex.I * (r : ℂ)) * 𝓕 u r)) volume :=
    hFdu_int.norm.mono' (((by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (r * y)) * Complex.I)).aestronglyMeasurable).mul
      (hFdu_eq ▸ hFdu_int.aestronglyMeasurable))
      (ae_of_all _ fun r ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hFdu_eq])
  rw [h_eval (s - t), h_eval (s + t), ← integral_sub (hint_shift (s - t)) (hint_shift (s + t)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only
  rw [show Complex.exp (↑(2 * Real.pi * (r * (s - t))) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (s : ℂ)) *
        Complex.exp (↑(-(2 * Real.pi * r * t)) * Complex.I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring,
    show Complex.exp (↑(2 * Real.pi * (r * (s + t))) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (s : ℂ)) *
        Complex.exp (↑(2 * Real.pi * r * t) * Complex.I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring_nf; rw [Complex.I_sq]; ring

private lemma abs_sin_mul_div_le (a t : ℝ) : |Real.sin (a * t) / t| ≤ |a| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr ht)]
    exact (Real.abs_sin_le_abs).trans_eq (abs_mul a t)

private lemma intervalIntegrable_sin_mul_div (a x y : ℝ) :
    IntervalIntegrable (fun t ↦ Real.sin (a * t) / t) volume x y :=
  (intervalIntegrable_const (c := |a|)).mono_fun
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
      measurable_id).aestronglyMeasurable
    (.of_forall fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact abs_sin_mul_div_le a t)

private lemma continuous_intervalIntegral_sin_mul_div (a b : ℝ) :
    Continuous fun r : ℝ ↦ ∫ t in a..b, Real.sin (2 * Real.pi * r * t) / t := by
  rw [continuous_iff_continuousAt]; intro r₀
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun r t ↦ Real.sin (2 * Real.pi * r * t) / t)
    (bound := fun _ ↦ 2 * Real.pi * (|r₀| + 1)) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun r ↦
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
        measurable_id).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds r₀ one_pos] with r hr
    filter_upwards with t _
    rw [Real.norm_eq_abs]
    refine (abs_sin_mul_div_le (2 * Real.pi * r) t).trans ?_
    rw [abs_mul, abs_of_pos (by positivity)]
    have hle : |r| ≤ |r₀| + 1 := by
      have := abs_sub_abs_le_abs_sub r r₀; rw [Metric.mem_ball, Real.dist_eq] at hr; linarith
    nlinarith [Real.pi_pos]
  · filter_upwards with t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [continuousAt_const]
    · fun_prop (disch := exact ht)

private lemma aestronglyMeasurable_fourier_mul_sin {u : ℝ → ℂ} (hFu : Continuous (𝓕 u))
    (s a b : ℝ) :
    AEStronglyMeasurable (fun r : ℝ ↦ (r : ℂ) * 𝓕 u r *
      Complex.exp (2 * Real.pi * Complex.I * r * s) *
        ((∫ t in a..b, Real.sin (2 * Real.pi * r * t) / t : ℝ) : ℂ)) volume :=
  ((((Complex.continuous_ofReal.comp continuous_id).mul hFu).mul
    (by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (s : ℂ)))).mul
    (Complex.continuous_ofReal.comp
      (continuous_intervalIntegral_sin_mul_div a b))).aestronglyMeasurable

private lemma integrableOn_folded_Ioi_of_contDiff {v : ℝ → ℂ} (hv_supp : HasCompactSupport v)
    (hv : ContDiff ℝ 1 v) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (v (s - t) - v (s + t)) / (t : ℂ)) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨R, _, hR⟩ := hv_supp.exists_pos_le_norm
  obtain ⟨L, hL⟩ := (hv.continuous_deriv le_rfl).bounded_above_of_compact_support hv_supp.deriv
  let M : ℝ := max L 0
  have hLip : ∀ x y : ℝ, ‖v x - v y‖ ≤ M * |x - y| := fun x y ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hv.differentiable one_ne_zero) z) (fun z _ ↦ (hL z).trans (le_max_left _ _))
      convex_univ (mem_univ y) (mem_univ x)
  have hcont : ContinuousOn (fun t : ℝ ↦ (v (s - t) - v (s + t)) / (t : ℂ)) (Set.Ioi 0) :=
    (((hv.continuous.comp (continuous_const.sub continuous_id)).sub
      (hv.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ ht ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  refine ((integrableOn_const (C := 2 * M) (s := Set.Ioc (0 : ℝ) (|s| + R))
    measure_Ioc_lt_top.ne).integrable_indicator
    measurableSet_Ioc).integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  by_cases htM : t ≤ |s| + R
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) (|s| + R) from ⟨ht, htM⟩),
      norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
    have h1 := hLip (s - t) (s + t)
    rw [show s - t - (s + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)] at h1
    linarith
  · push Not at htM
    have h1 : R ≤ |s - t| := by
      have := abs_sub_abs_le_abs_sub t s; rw [abs_sub_comm, abs_of_pos ht] at this; linarith
    have h2 : R ≤ |s + t| := by
      have := abs_sub_abs_le_abs_sub t (-s)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht] at this; linarith
    rw [Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) (|s| + R) from fun h ↦ htM.not_ge h.2),
      hR _ (by simpa [Real.norm_eq_abs] using h1),
      hR _ (by simpa [Real.norm_eq_abs] using h2), sub_self, zero_div, norm_zero]

private lemma integral_Ioc_deriv_folded_eq {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 3 u) (s : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    (∫ t in Set.Ioc δ R, (deriv u (s - t) - deriv u (s + t)) / (t : ℂ)) =
      (4 * Real.pi : ℂ) * ∫ r : ℝ,
        (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
          ((∫ t in δ..R, Real.sin (2 * Real.pi * r * t) / t : ℝ) : ℂ) := by
  have hFu_cont := continuous_fourier_of_compact hsupp hu.continuous
  let K : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * 𝓕 u p.2 *
    Complex.exp (2 * Real.pi * Complex.I * p.2 * s) *
    ((Real.sin (2 * Real.pi * p.2 * p.1) / p.1 : ℝ) : ℂ)
  have hK_meas : Measurable K :=
    (((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
      (hFu_cont.measurable.comp measurable_snd)).mul (Continuous.measurable (by fun_prop))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.sin (2 * Real.pi * p.2 * p.1))).div measurable_fst))
  have hK_int : Integrable K ((volume.restrict (Set.Ioc δ R)).prod volume) := by
    refine ((integrableOn_const (C := 1 / δ) (hs := measure_Ioc_lt_top.ne)).mul_prod
      (integrable_abs_mul_norm_fourier_of_contDiff_three hsupp hu)).mono
      hK_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc δ R)).prod volume),
        p.1 ∈ Set.Ioc δ R := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ h ↦ h.1
    filter_upwards [hae] with ⟨t, r⟩ ht
    simp only [K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (hδ.trans ht.1), norm_exp_two_pi_I_rs r s, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / δ),
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg r) (norm_nonneg _))]
    rw [mul_comm (1 / δ)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hδ ht.1.le) (by positivity)
  rw [show (∫ t in Set.Ioc δ R, (deriv u (s - t) - deriv u (s + t)) / (t : ℂ)) =
      ∫ t in Set.Ioc δ R, (4 * Real.pi : ℂ) * ∫ r : ℝ, K (t, r) from
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        rw [deriv_sub_deriv_add_eq_fourier_integral hsupp hu s t, div_eq_mul_inv, mul_assoc,
          ← integral_mul_const]
        refine congr_arg _ (integral_congr_ae (ae_of_all _ fun r ↦ ?_))
        dsimp only [K]; rw [Complex.ofReal_div, div_eq_mul_inv]; ring,
    integral_const_mul, integral_integral_swap hK_int]
  refine congr_arg _ (integral_congr_ae (ae_of_all _ fun r ↦ ?_))
  dsimp only [K]
  rw [integral_const_mul, integral_complex_ofReal, ← intervalIntegral.integral_of_le hδR]

private lemma integral_Ioc_zero_deriv_folded_eq {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 3 u) (s : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ t in Set.Ioc (0 : ℝ) R, (deriv u (s - t) - deriv u (s + t)) / (t : ℂ)) =
      (4 * Real.pi : ℂ) * ∫ r : ℝ,
        (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
          ((∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t : ℝ) : ℂ) := by
  have hdu_cd : ContDiff ℝ 2 (deriv u) := by simpa using hu.iterate_deriv' 2 1
  have hFu_cont := continuous_fourier_of_compact hsupp hu.continuous
  let g : ℝ → ℂ := fun t ↦ (deriv u (s - t) - deriv u (s + t)) / (t : ℂ)
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) R) :=
    (integrableOn_folded_Ioi_of_contDiff hsupp.deriv (hdu_cd.of_le (by norm_num)) s).mono_set
      Set.Ioc_subset_Ioi_self
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ ∫ t in Set.Ioc δ R, g t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) R, g t)) :=
    (tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hg_int.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
        exact (Set.indicator_of_mem (s := Set.Ioc δ R) ⟨hδ.2, ht.2⟩ g).symm)).congr'
      (by filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hδ.1.le)])
  obtain ⟨C, _, hC⟩ := exists_bound_integral_sin_div
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ (4 * Real.pi : ℂ) * ∫ r : ℝ,
        (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
          ((∫ t in δ..R, Real.sin (2 * Real.pi * r * t) / t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((4 * Real.pi : ℂ) * ∫ r : ℝ, (r : ℂ) * 𝓕 u r *
        Complex.exp (2 * Real.pi * Complex.I * r * s) *
        ((∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ (2 * C) * (|r| * ‖𝓕 u r‖))
      (Eventually.of_forall fun δ ↦ aestronglyMeasurable_fourier_mul_sin hFu_cont s δ R) ?_
      ((integrable_abs_mul_norm_fourier_of_contDiff_three hsupp hu).const_mul (2 * C)) ?_)
    · filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
      filter_upwards with r
      have hbd : |∫ t in δ..R, Real.sin (2 * Real.pi * r * t) / t| ≤ 2 * C := by
        rw [← intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_sin_mul_div _ _ _) (intervalIntegrable_sin_mul_div _ _ _)]
        exact (abs_sub _ _).trans
          ((add_le_add (hC (2 * Real.pi * r) R hR.le) (hC (2 * Real.pi * r) δ hδ.1.le)).trans_eq
            (two_mul C).symm)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_two_pi_I_rs r s, mul_one]
      calc |r| * ‖𝓕 u r‖ * |∫ t in δ..R, Real.sin (2 * Real.pi * r * t) / t|
          ≤ |r| * ‖𝓕 u r‖ * (2 * C) := by gcongr
        _ = 2 * C * (|r| * ‖𝓕 u r‖) := by ring
    · filter_upwards with r
      have h0 := ((intervalIntegral.continuous_primitive
        (fun x y ↦ intervalIntegrable_sin_mul_div (2 * Real.pi * r) x y) 0).continuousAt
        (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hsub : Tendsto (fun δ : ℝ ↦ ∫ t in δ..R, Real.sin (2 * Real.pi * r * t) / t)
          (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t)) := by
        simpa [intervalIntegral.integral_same] using ((tendsto_const_nhds (x :=
          ∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t)).sub h0).congr fun δ ↦
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_sin_mul_div _ _ _) (intervalIntegrable_sin_mul_div _ _ _)
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hsub)
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  exact (integral_Ioc_deriv_folded_eq hsupp hu s hδ.1 hδ.2.le).symm

/-- Fourier representation of the principal-value Hilbert transform of $\partial_s u$ for
compactly supported $C^3$ data $u \colon \mathbb{R} \to \mathbb{C}$:
`Complex.hilbertTransformPV (deriv u) s = 2π ∫ r, |r| 𝓕 u r exp(2π i r s)`. -/
theorem hilbertTransformPV_deriv_eq_fourier {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 3 u) (s : ℝ) :
    Complex.hilbertTransformPV (deriv u) s =
      (2 * Real.pi : ℂ) * ∫ r : ℝ,
        ((|r| : ℝ) : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) := by
  have hdu_cd : ContDiff ℝ 2 (deriv u) := by simpa using hu.iterate_deriv' 2 1
  have hFu_cont := continuous_fourier_of_compact hsupp hu.continuous
  let g : ℝ → ℂ := fun t ↦ (deriv u (s - t) - deriv u (s + t)) / (t : ℂ)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_folded_Ioi_of_contDiff hsupp.deriv (hdu_cd.of_le (by norm_num)) s
  have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, g t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) :=
    (tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hg_int.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop t] with R hR
        exact (Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) R) ⟨ht, hR⟩ g).symm)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self])
  obtain ⟨C, _, hC⟩ := exists_bound_integral_sin_div
  have hlim_rhs : Tendsto (fun R : ℝ ↦ (4 * Real.pi : ℂ) * ∫ r : ℝ,
        (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
          ((∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t : ℝ) : ℂ))
      atTop (𝓝 ((4 * Real.pi : ℂ) * ∫ r : ℝ, (r : ℂ) * 𝓕 u r *
        Complex.exp (2 * Real.pi * Complex.I * r * s) *
        ((Real.sign r * (Real.pi / 2) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ C * (|r| * ‖𝓕 u r‖))
      (Eventually.of_forall fun R ↦ aestronglyMeasurable_fourier_mul_sin hFu_cont s 0 R) ?_
      ((integrable_abs_mul_norm_fourier_of_contDiff_three hsupp hu).const_mul C) ?_)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      filter_upwards with r
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_two_pi_I_rs r s, mul_one]
      calc |r| * ‖𝓕 u r‖ * |∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t|
          ≤ |r| * ‖𝓕 u r‖ * C := by gcongr; exact hC _ _ hR
        _ = C * (|r| * ‖𝓕 u r‖) := by ring
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with r hr
      have hsin_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin (2 * Real.pi * r * t) / t)
          atTop (𝓝 (Real.sign r * (Real.pi / 2))) := by
        rcases lt_or_gt_of_ne (by simpa using hr : r ≠ 0) with hneg | hpos
        · rw [Real.sign_of_neg hneg, neg_one_mul]
          refine (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop
            (mul_pos Real.two_pi_pos (neg_pos.mpr hneg))).neg.congr fun R ↦ ?_
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [show 2 * Real.pi * (-r) * t = -(2 * Real.pi * r * t) by ring,
            Real.sin_neg, neg_div, neg_neg]
        · rw [Real.sign_of_pos hpos, one_mul]
          simpa [mul_assoc] using TauCeti.Contour.tendsto_integral_sin_mul_div_atTop
            (mul_pos Real.two_pi_pos hpos)
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hsin_lim)
  have heq_Ioi : (∫ t in Set.Ioi (0 : ℝ), g t) = (4 * Real.pi : ℂ) * ∫ r : ℝ,
      (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
        ((Real.sign r * (Real.pi / 2) : ℝ) : ℂ) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (integral_Ioc_zero_deriv_folded_eq hsupp hu s hR).symm))
  rw [Complex.hilbertTransformPV_eq_folded_integral hsupp.deriv (hdu_cd.of_le (by norm_num)) s,
    heq_Ioi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_sign_abs (r : ℝ) : r * Real.sign r = |r| := by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [Real.sign_of_neg hr, abs_of_neg hr, mul_neg_one]
    · simp
    · rw [Real.sign_of_pos hr, abs_of_pos hr, mul_one]
  rw [show (∫ r : ℝ, (r : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) *
      ((Real.sign r * (Real.pi / 2) : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * ∫ r : ℝ,
      ((|r| : ℝ) : ℂ) * 𝓕 u r * Complex.exp (2 * Real.pi * Complex.I * r * s) by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only; rw [← h_sign_abs r]; push_cast; ring, ← mul_assoc, ← mul_assoc]
  congr 1; field_simp [hpi]; ring

/-- If $g \colon \mathbb{R}^2 \to \mathbb{C}$ has compact support and is $C^3$, then its 2D
Fourier transform $\mathcal{F} g$ is integrable on $\mathbb{R}^2$. -/
theorem integrable_fourier_euclideanTwo_of_contDiff_three {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hsupp : HasCompactSupport g) (hg : ContDiff ℝ 3 g) :
    Integrable (𝓕 g) volume := by
  obtain ⟨C, _, hC⟩ := exists_one_add_norm_pow_mul_norm_fourier_le_of_contDiff
    hsupp (N := 3) (by simpa using hg)
  have hFg_cont := continuous_fourier_of_compact hsupp hg.continuous
  have h_dom : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      C * (1 + ‖ξ‖) ^ (-(3 : ℝ))) volume :=
    (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin 2)) (r := 3)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).const_mul C
  refine h_dom.mono' hFg_cont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < 1 + ‖ξ‖ := by positivity
  rw [Real.rpow_neg hpos.le, show (1 + ‖ξ‖) ^ (3 : ℝ) = (1 + ‖ξ‖) ^ (3 : ℕ) from by norm_cast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 3), mul_comm]
  exact hC ξ

/-- If $f \colon \mathbb{R}^2 \to \mathbb{R}$ has compact support and is $C^3$, then
$\mathcal{F}(f_\mathbb{C})$ is integrable on $\mathbb{R}^2$. -/
theorem integrable_fourier_ofReal_of_contDiff_three {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) (hf : ContDiff ℝ 3 f) :
    Integrable (𝓕 (fun x ↦ (f x : ℂ))) volume :=
  integrable_fourier_euclideanTwo_of_contDiff_three (hsupp.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp hf)

end HilbertDerivFourier

end MeasureTheory
