module

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Real Planar Radon Transform and $L^{4/3} \to L^2$ Bounds

This module develops the foundational theory of the real-valued planar Radon transform $R$ and dual
backprojection $R^*$ on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), equipped with the product
measure $\sigma \otimes \mathrm{vol}$ on $\mathbb{S}^1 \times \mathbb{R}$:
1. Real planar Radon transform `MeasureTheory.realRadonTransform`, dual
   `MeasureTheory.realDualRadonTransform`, product measure `MeasureTheory.radonMeasure2`, exact
   evaluation $\sigma(\mathbb{S}^1) = 2\pi$, angular parametrization `MeasureTheory.unitCircleMap`,
   bridges to complex `radonTransform`/`dualRadonTransform`, orthogonal equivariance, dilation
   scaling, a.e. congruence and measurability, and adjoint duality.
2. Planar $L^{4/3}(\mathbb{R}^2) \to L^2(\mathbb{S}^1 \times \mathbb{R})$ bound via the exact
   Tonelli–polar identity $\|R f\|_{L^2}^2 = 2 \int f \cdot I_1 f$ and Hardy–Littlewood–Sobolev.

## Main declarations

- `MeasureTheory.realRadonTransform`, `MeasureTheory.realDualRadonTransform`,
  `MeasureTheory.radonMeasure2`, `MeasureTheory.unitCircleMap`,
  `MeasureTheory.toSphere_volume_two_univ`.
- `MeasureTheory.lintegral_sq_radonTransform_eq_two_mul_rieszPotential`,
  `MeasureTheory.exists_eLpNorm_realRadonTransform_l43_to_l2`.

## References

* Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, Filippo Zanetti,
  *Material-separating regularizer for multi-energy X-ray tomography*, arXiv:2107.03535 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal

section RealPlanarRadon

/-- The real-valued planar Radon transform
$R f(\omega, s) = \int_{\mathbb{R}} f(s \omega + t \omega^\perp)\,dt$. -/
noncomputable def realRadonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) : ℝ :=
  ∫ t : ℝ, f (s • ω.val + t • perpUnit2 ω.val)

/-- Function-level unfolding of `MeasureTheory.realRadonTransform`. -/
lemma realRadonTransform_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    realRadonTransform f ω = fun s : ℝ ↦ ∫ t : ℝ, f (s • ω.val + t • perpUnit2 ω.val) := rfl

/-- Pointwise evaluation of `MeasureTheory.realRadonTransform`. -/
@[simp, grind =]
theorem realRadonTransform_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform f ω s = ∫ t : ℝ, f (s • ω.val + t • perpUnit2 ω.val) := rfl

/-- The real-valued planar dual Radon transform
$R^* g(x) = \int_{\mathbb{S}^1} g(\omega, \langle x, \omega \rangle)\,d\sigma(\omega)$. -/
noncomputable def realDualRadonTransform
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    g ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume

/-- Function-level unfolding of `MeasureTheory.realDualRadonTransform`. -/
lemma realDualRadonTransform_def
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) :
    realDualRadonTransform g = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume := rfl

/-- Pointwise evaluation of `MeasureTheory.realDualRadonTransform`. -/
@[simp, grind =]
theorem realDualRadonTransform_apply
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform g x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume := rfl

/-- Canonical product measure $\sigma \otimes \mathrm{vol}$ on $\mathbb{S}^1 \times \mathbb{R}$. -/
noncomputable def radonMeasure2 :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) :=
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod volume

/-- Definitional unfolding of `MeasureTheory.radonMeasure2`. -/
lemma radonMeasure2_def :
    radonMeasure2 =
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod volume := rfl

instance instSigmaFiniteRadonMeasure2 : SigmaFinite radonMeasure2 := by
  rw [radonMeasure2_def]; infer_instance

/-- The total spherical surface measure of $\mathbb{S}^1 \subset \mathbb{R}^2$ is $2\pi$. -/
theorem toSphere_volume_two_univ :
    Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
    EuclideanSpace.volume_ball, Fintype.card_fin]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, one_mul]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hgam,
    Real.sq_sqrt Real.pi_pos.le, div_one]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]

/-- The real-valued spherical surface measure of $\mathbb{S}^1 \subset \mathbb{R}^2$ is $2\pi$. -/
theorem toSphere_volume_two_real_univ :
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))).real Set.univ =
      2 * Real.pi := by
  rw [Measure.real_def, toSphere_volume_two_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]

theorem radonTransform_ofReal_eq_realRadonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    radonTransform (fun x ↦ (f x : ℂ)) ω.val s = (realRadonTransform f ω s : ℂ) := by
  rw [radonTransform_two_eq_integral _ ω.val (by simp) s, realRadonTransform_apply]
  exact integral_ofReal (𝕜 := ℂ)

theorem realRadonTransform_eq_re_radonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform f ω s = (radonTransform (fun x ↦ (f x : ℂ)) ω.val s).re := by
  rw [radonTransform_ofReal_eq_realRadonTransform, Complex.ofReal_re]

theorem dualRadonTransform_ofReal_eq_realDualRadonTransform
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dualRadonTransform (fun ω s ↦ (g ω s : ℂ)) x = (realDualRadonTransform g x : ℂ) := by
  rw [dualRadonTransform_apply, realDualRadonTransform_apply]; exact integral_ofReal (𝕜 := ℂ)

theorem realDualRadonTransform_eq_re_dualRadonTransform
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform g x = (dualRadonTransform (fun ω s ↦ (g ω s : ℂ)) x).re := by
  rw [dualRadonTransform_ofReal_eq_realDualRadonTransform, Complex.ofReal_re]

theorem realRadonTransform_zero (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ω s = 0 := by
  simp [realRadonTransform_apply]

theorem realRadonTransform_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) volume)
    (hg : Integrable (fun t : ℝ ↦ g (s • ω.val + t • perpUnit2 ω.val)) volume) :
    realRadonTransform (f + g) ω s = realRadonTransform f ω s + realRadonTransform g ω s :=
  integral_add hf hg

theorem realRadonTransform_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (c • f) ω s = c * realRadonTransform f ω s := by
  simp only [realRadonTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Antipodal symmetry of `realRadonTransform`: $R f(-\omega, -s) = R f(\omega, s)$. -/
theorem realRadonTransform_neg (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform f ⟨-ω.val, by simp⟩ (-s) = realRadonTransform f ω s := by
  rw [realRadonTransform_apply, realRadonTransform_apply]
  have hperp : perpUnit2 (-ω.val) = -perpUnit2 ω.val := by
    ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  simp_rw [hperp, neg_smul, smul_neg, neg_neg]
  simpa only [neg_smul] using
    MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) volume

theorem realRadonTransform_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    0 ≤ realRadonTransform f ω s := integral_nonneg fun _ ↦ hf _

theorem realRadonTransform_mono {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) volume)
    (hg : Integrable (fun t : ℝ ↦ g (s • ω.val + t • perpUnit2 ω.val)) volume)
    (hfg : ∀ x, f x ≤ g x) :
    realRadonTransform f ω s ≤ realRadonTransform g ω s := integral_mono hf hg fun _ ↦ hfg _

theorem abs_realRadonTransform_le (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    |realRadonTransform f ω s| ≤ realRadonTransform (fun x ↦ |f x|) ω s := by
  simpa only [realRadonTransform_apply, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val))

theorem realDualRadonTransform_zero (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) x = 0 := by
  simp [realDualRadonTransform_apply]

theorem realDualRadonTransform_add
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin 2))
    (h₁ : Integrable (fun ω ↦ g₁ ω ⟪x, ω.val⟫_ℝ) (Measure.toSphere volume))
    (h₂ : Integrable (fun ω ↦ g₂ ω ⟪x, ω.val⟫_ℝ) (Measure.toSphere volume)) :
    realDualRadonTransform (g₁ + g₂) x =
      realDualRadonTransform g₁ x + realDualRadonTransform g₂ x := integral_add h₁ h₂

theorem realDualRadonTransform_smul (c : ℝ)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (c • g) x = c * realDualRadonTransform g x := by
  simp only [realDualRadonTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem realDualRadonTransform_nonneg
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : ∀ ω s, 0 ≤ g ω s) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ realDualRadonTransform g x := integral_nonneg fun _ ↦ hg _ _

theorem realDualRadonTransform_mono
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin 2))
    (h₁ : Integrable (fun ω ↦ g₁ ω ⟪x, ω.val⟫_ℝ) (Measure.toSphere volume))
    (h₂ : Integrable (fun ω ↦ g₂ ω ⟪x, ω.val⟫_ℝ) (Measure.toSphere volume))
    (h : ∀ ω s, g₁ ω s ≤ g₂ ω s) :
    realDualRadonTransform g₁ x ≤ realDualRadonTransform g₂ x := integral_mono h₁ h₂ fun _ ↦ h _ _

theorem abs_realDualRadonTransform_le
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |realDualRadonTransform g x| ≤ realDualRadonTransform (fun ω s ↦ |g ω s|) x := by
  simpa only [realDualRadonTransform_apply, Real.norm_eq_abs] using
    norm_integral_le_integral_norm
      (μ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (fun ω ↦ g ω ⟪x, ω.val⟫_ℝ)

/-- Standard angular parametrization $\theta \mapsto (\cos\theta, \sin\theta)$ of $\mathbb{S}^1$. -/
noncomputable def unitCircleMap (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 fun | 0 => Real.cos θ | 1 => Real.sin θ, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]⟩

lemma unitCircleMap_def (θ : ℝ) :
    (unitCircleMap θ : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 fun | 0 => Real.cos θ | 1 => Real.sin θ := rfl

@[simp, grind =]
theorem unitCircleMap_ofLp_zero (θ : ℝ) : (unitCircleMap θ).val.ofLp 0 = Real.cos θ := rfl

@[simp, grind =]
theorem unitCircleMap_ofLp_one (θ : ℝ) : (unitCircleMap θ).val.ofLp 1 = Real.sin θ := rfl

theorem continuous_unitCircleMap : Continuous unitCircleMap := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ ?_)) _
  fin_cases i <;> dsimp <;> fun_prop

theorem unitCircleMap_add_two_pi (θ : ℝ) : unitCircleMap (θ + 2 * Real.pi) = unitCircleMap θ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private noncomputable def prodToPlaneEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_prodToPlaneEquiv :
    MeasurePreserving prodToPlaneEquiv (volume.prod volume) volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))

open scoped Pointwise in
private lemma measurableSet_Ioo_smul_sphere {n : ℕ}
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hs : MeasurableSet s) :
    MeasurableSet (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  have heq : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
      Subtype.val '' ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm ''
        (s ×ˢ Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)))) := by
    ext x; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨⟨ω, hω, rfl⟩, rfl⟩⟩
      exact ⟨⟨r • ω.val, smul_ne_zero hr0.ne' (ne_zero_of_mem_unit_sphere ω)⟩,
        ⟨(ω, ⟨r, hr0⟩), ⟨hω, hr1⟩, Subtype.ext rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, ⟨⟨ω, ⟨r, hr0⟩⟩, ⟨hω, hr1⟩, hxeq⟩, rfl⟩
      exact ⟨r, ⟨hr0, hr1⟩, ω.val, ⟨ω, hω, rfl⟩, congr_arg Subtype.val hxeq⟩
  rw [heq]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).measurableSet_image.mpr
    ((homeomorphUnitSphereProd _).symm.measurableEmbedding.measurableSet_image.mpr
      (hs.prod measurableSet_Iio))

/-- Pushforward of Lebesgue measure on $(-\pi, \pi)$ along `unitCircleMap` equals
`Measure.toSphere volume` on $\mathbb{S}^1 \subset \mathbb{R}^2$. -/
theorem map_unitCircleMap_Ioo_eq_toSphere :
    Measure.map unitCircleMap (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) =
      Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  classical
  open scoped Pointwise in
  ext s hs
  rw [Measure.map_apply continuous_unitCircleMap.measurable hs,
    Measure.restrict_apply (continuous_unitCircleMap.measurable hs), toSphere_volume_apply hs]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have hC_meas : MeasurableSet C := measurableSet_Ioo_smul_sphere hs
  have hvol : volume C = ∫⁻ p : ℝ × ℝ, (prodToPlaneEquiv ⁻¹' C).indicator 1 p := by
    rw [← measurePreserving_prodToPlaneEquiv.measure_preimage hC_meas.nullMeasurableSet,
      Measure.volume_eq_prod, lintegral_indicator_one (prodToPlaneEquiv.measurable hC_meas)]
  rw [hvol, ← lintegral_comp_polarCoord_symm]
  have h_ind : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • (prodToPlaneEquiv ⁻¹' C).indicator 1 (polarCoord.symm p) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal r) p.1 *
          (unitCircleMap ⁻¹' s).indicator 1 p.2 := fun p hp ↦ by
    have hvec : prodToPlaneEquiv (polarCoord.symm p) = p.1 • (unitCircleMap p.2).val := by
      ext i; fin_cases i <;> simp [prodToPlaneEquiv, polarCoord_symm_apply]
    have hmem : polarCoord.symm p ∈ prodToPlaneEquiv ⁻¹' C ↔
        p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ unitCircleMap p.2 ∈ s := by
      simp only [Set.mem_preimage, hvec, C, Set.mem_smul, Set.mem_image]
      refine ⟨?_, fun ⟨hr, hs'⟩ ↦ ⟨p.1, hr, (unitCircleMap p.2).val, ⟨_, hs', rfl⟩, rfl⟩⟩
      rintro ⟨r, hr, y, ⟨⟨ω, hωs, rfl⟩, heq⟩⟩
      have hnr : r = p.1 := by
        simpa [norm_smul, abs_of_pos hr.1, abs_of_pos hp.1] using congr_arg norm heq
      subst hnr
      exact ⟨hr, (Subtype.ext (smul_right_injective _ hp.1.ne' heq) : ω = unitCircleMap p.2) ▸ hωs⟩
    rw [smul_eq_mul]
    by_cases h1 : p.1 ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases h2 : unitCircleMap p.2 ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr ⟨h1, h2⟩), Set.indicator_of_mem h1,
        Set.indicator_of_mem (show p.2 ∈ unitCircleMap ⁻¹' s from h2)]; simp
    · rw [Set.indicator_of_notMem (fun h ↦ h2 (hmem.mp h).2), Set.indicator_of_mem h1,
        Set.indicator_of_notMem (show p.2 ∉ unitCircleMap ⁻¹' s from h2), mul_zero]
    · rw [Set.indicator_of_notMem (fun h ↦ h1 (hmem.mp h).1), Set.indicator_of_notMem h1,
        mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem (fun h ↦ h1 (hmem.mp h).1), Set.indicator_of_notMem h1,
        mul_zero, zero_mul]
  change volume (unitCircleMap ⁻¹' s ∩ Set.Ioo (-Real.pi) Real.pi) =
    2 * ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • (prodToPlaneEquiv ⁻¹' C).indicator 1 (polarCoord.symm p)
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h_ind,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · have h_cm : ∀ r : ℝ,
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal r) r *
            (unitCircleMap ⁻¹' s).indicator 1 θ) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal r) r *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, (unitCircleMap ⁻¹' s).indicator 1 θ := fun r ↦
      lintegral_const_mul _ (measurable_const.indicator (continuous_unitCircleMap.measurable hs))
    simp_rw [h_cm]
    rw [lintegral_mul_const _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioo)]
    have hrad : ∫⁻ r in Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal r) r = ENNReal.ofReal (1 / 2) := by
      have hhi : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioo 0 1) volume :=
        (continuousOn_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_left
        (s := Set.Ioo (0 : ℝ) 1) (t := Set.Ioi (0 : ℝ)) (fun _ hx ↦ hx.1),
        ← ofReal_integral_eq_lintegral_ofReal hhi
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr ↦ hr.1.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    rw [hrad, lintegral_indicator_one (continuous_unitCircleMap.measurable hs),
      Measure.restrict_apply (continuous_unitCircleMap.measurable hs), ← mul_assoc,
      show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul]
  · exact ((ENNReal.measurable_ofReal.indicator measurableSet_Ioo).comp measurable_fst).mul
      ((measurable_const.indicator (continuous_unitCircleMap.measurable hs)).comp
        measurable_snd) |>.aemeasurable

theorem lintegral_toSphere_two_eq_Ioo {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, f (unitCircleMap θ) := by
  rw [← map_unitCircleMap_Ioo_eq_toSphere, lintegral_map hf continuous_unitCircleMap.measurable]

/-- Pushforward of Lebesgue measure on $(0, 2\pi)$ along `unitCircleMap` also equals
`Measure.toSphere volume`. -/
theorem map_unitCircleMap_Ioo_zero_two_pi_eq_toSphere :
    Measure.map unitCircleMap (volume.restrict (Set.Ioo 0 (2 * Real.pi))) =
      Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [← map_unitCircleMap_Ioo_eq_toSphere]
  ext s hs
  rw [Measure.map_apply continuous_unitCircleMap.measurable hs,
    Measure.map_apply continuous_unitCircleMap.measurable hs,
    Measure.restrict_apply (continuous_unitCircleMap.measurable hs),
    Measure.restrict_apply (continuous_unitCircleMap.measurable hs)]
  have hsplit : ∀ a b c : ℝ, a < b → b < c →
      volume (unitCircleMap ⁻¹' s ∩ Set.Ioo a c) =
        volume (unitCircleMap ⁻¹' s ∩ Set.Ioo a b) +
          volume (unitCircleMap ⁻¹' s ∩ Set.Ioo b c) := fun a b c hab hbc ↦ by
    have hsub : unitCircleMap ⁻¹' s ∩ Set.Ioo a c =ᵐ[volume]
        (unitCircleMap ⁻¹' s ∩ Set.Ioo a b) ∪ (unitCircleMap ⁻¹' s ∩ Set.Ioo b c) :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (volume_singleton (a := b))) fun θ hθ ↦ by
        simp only [Set.mem_singleton_iff] at hθ
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_or_gt_of_ne hθ with hlt | hgt
          · exact Or.inl ⟨h1, h2, hlt⟩
          · exact Or.inr ⟨h1, hgt, h3⟩
        · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact ⟨h1, h2, h3.trans hbc⟩
          · exact ⟨h1, hab.trans h2, h3⟩
    rw [measure_congr hsub, measure_union
      (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Set.Ioo_disjoint_Ioo.mpr (by simp)))
      ((continuous_unitCircleMap.measurable hs).inter measurableSet_Ioo)]
  have hshift : volume (unitCircleMap ⁻¹' s ∩ Set.Ioo Real.pi (2 * Real.pi)) =
      volume (unitCircleMap ⁻¹' s ∩ Set.Ioo (-Real.pi) 0) := by
    have hpre : (fun θ : ℝ ↦ θ + 2 * Real.pi) ⁻¹'
        (unitCircleMap ⁻¹' s ∩ Set.Ioo Real.pi (2 * Real.pi)) =
        unitCircleMap ⁻¹' s ∩ Set.Ioo (-Real.pi) 0 := by
      ext θ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, unitCircleMap_add_two_pi]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [← hpre, measure_preimage_add_right]
  rw [hsplit 0 Real.pi (2 * Real.pi) Real.pi_pos (by linarith [Real.pi_pos]),
    hsplit (-Real.pi) 0 Real.pi (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos, hshift, add_comm]

/-- Bochner integration against `Measure.toSphere volume` on $\mathbb{S}^1$ reduces unconditionally
to an interval integral over $[0, 2\pi]$ via `unitCircleMap`. -/
theorem integral_toSphere_two_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    (∫ ω, f ω ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (unitCircleMap θ) := by
  have hmap_sub : Measure.map (fun θ : Set.Ioo (-Real.pi) Real.pi ↦ unitCircleMap θ.val)
      (Measure.comap (Subtype.val : Set.Ioo (-Real.pi) Real.pi → ℝ) volume) =
      Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [← map_unitCircleMap_Ioo_eq_toSphere]
    have hcomp : Measure.map (fun θ : Set.Ioo (-Real.pi) Real.pi ↦ unitCircleMap θ.val)
        (Measure.comap (Subtype.val : Set.Ioo (-Real.pi) Real.pi → ℝ) volume) =
        Measure.map unitCircleMap (Measure.map (Subtype.val : Set.Ioo (-Real.pi) Real.pi → ℝ)
          (Measure.comap (Subtype.val : Set.Ioo (-Real.pi) Real.pi → ℝ) volume)) := by
      rw [Measure.map_map continuous_unitCircleMap.measurable measurable_subtypeVal]; rfl
    rw [hcomp, map_comap_subtypeVal measurableSet_Ioo]
  let g : Set.Ioo (-Real.pi) Real.pi → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ unitCircleMap θ.val
  let toPair : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ × ℝ :=
    fun ω ↦ (ω.val.ofLp 0, ω.val.ofLp 1)
  have htoPair_cont : Continuous toPair :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal).prodMk
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal)
  have hrange_eq : Set.range g = toPair ⁻¹' polarCoord.source := by
    ext ω
    simp only [Set.mem_range, Set.mem_preimage, g, toPair]
    constructor
    · rintro ⟨⟨θ, hθ⟩, rfl⟩
      have hmem : ((1 : ℝ), θ) ∈ polarCoord.target := ⟨zero_lt_one, hθ⟩
      simpa [unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one, polarCoord] using
        polarCoord.map_target hmem
    · intro hsrc
      have htgt := polarCoord.map_source hsrc
      have hsq : ω.val.ofLp 0 ^ 2 + ω.val.ofLp 1 ^ 2 = 1 := by
        have hω : ‖ω.val‖ = 1 := by simp
        have := congrArg (· ^ 2) hω
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      refine ⟨⟨(polarCoord (ω.val.ofLp 0, ω.val.ofLp 1)).2, htgt.2⟩, ?_⟩
      have hlinv := polarCoord.left_inv hsrc
      apply Subtype.ext; apply PiLp.ext; intro i
      fin_cases i
      · have h0 := congrArg Prod.fst hlinv
        simpa [polarCoord, hsq, unitCircleMap_ofLp_zero] using h0
      · have h1 := congrArg Prod.snd hlinv
        simpa [polarCoord, hsq, unitCircleMap_ofLp_one] using h1
  have hmem_src : ∀ p : Set.range g, toPair p.val ∈ polarCoord.source := fun p ↦
    (Set.ext_iff.mp hrange_eq p.val).mp p.property
  let heq_homeo : Set.Ioo (-Real.pi) Real.pi ≃ₜ Set.range g :=
    { toFun := Set.rangeFactorization g
      invFun := fun p ↦ ⟨(polarCoord (toPair p.val)).2, (polarCoord.map_source (hmem_src p)).2⟩
      left_inv := fun ⟨θ, hθ⟩ ↦ by
        apply Subtype.ext
        have hrinv := polarCoord.right_inv (⟨zero_lt_one, hθ⟩ : ((1 : ℝ), θ) ∈ polarCoord.target)
        have h2 := congrArg Prod.snd hrinv
        simpa [Set.subtypeVal_rangeFactorization, g, toPair, polarCoord,
          unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one] using h2
      right_inv := fun ⟨ω, hω⟩ ↦ by
        apply Subtype.ext
        have hsrc : toPair ω ∈ polarCoord.source := hmem_src ⟨ω, hω⟩
        have hlinv := polarCoord.left_inv hsrc
        have hsq : ω.val.ofLp 0 ^ 2 + ω.val.ofLp 1 ^ 2 = 1 := by
          have h1 : ‖ω.val‖ = 1 := by simp
          have := congrArg (· ^ 2) h1
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        apply Subtype.ext; apply PiLp.ext; intro i
        fin_cases i
        · have h0 := congrArg Prod.fst hlinv
          simpa [Set.subtypeVal_rangeFactorization, g, toPair, polarCoord, hsq,
            unitCircleMap_ofLp_zero] using h0
        · have h1 := congrArg Prod.snd hlinv
          simpa [Set.subtypeVal_rangeFactorization, g, toPair, polarCoord, hsq,
            unitCircleMap_ofLp_one] using h1
      continuous_toFun := (continuous_unitCircleMap.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (continuous_snd.comp (continuous_iff_continuousAt.mpr fun p ↦
          ContinuousAt.comp (g := polarCoord) (f := fun q : Set.range g ↦ toPair q.val)
            (polarCoord.continuousAt (hmem_src p))
            (htoPair_cont.comp continuous_subtypeVal).continuousAt)) _ }
  have hcomp_eq : (Subtype.val ∘ (heq_homeo : Set.Ioo (-Real.pi) Real.pi → Set.range g)) = g := rfl
  have hemb : MeasurableEmbedding g := by
    rw [← hcomp_eq]
    refine (Topology.IsEmbedding.subtypeVal.comp heq_homeo.isEmbedding).measurableEmbedding ?_
    rw [hcomp_eq, hrange_eq]
    exact polarCoord.open_source.measurableSet.preimage htoPair_cont.measurable
  rw [← hmap_sub, hemb.integral_map,
    integral_subtype_comap measurableSet_Ioo (fun θ ↦ f (unitCircleMap θ)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift : (∫ θ in (-Real.pi)..(0 : ℝ), f (unitCircleMap θ)) =
      ∫ θ in Real.pi..(2 * Real.pi), f (unitCircleMap θ) := by
    have h1 := intervalIntegral.integral_comp_add_right (fun θ ↦ f (unitCircleMap θ)) (2 * Real.pi)
      (a := -Real.pi) (b := 0)
    have h2 : (∫ θ in (-Real.pi)..(0 : ℝ), f (unitCircleMap (θ + 2 * Real.pi))) =
        ∫ θ in (-Real.pi)..(0 : ℝ), f (unitCircleMap θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [unitCircleMap_add_two_pi]
    rw [h2, zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    exact h1
  by_cases hint : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume (-Real.pi) Real.pi
  · have h1 : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume (-Real.pi) 0 :=
      hint.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)))
    have h2 : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume 0 Real.pi :=
      hint.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩))
        (Set.right_mem_uIcc))
    have h3 : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume Real.pi (2 * Real.pi) := by
      have hc := h1.comp_sub_right (2 * Real.pi)
      have heq : (fun θ ↦ f (unitCircleMap (θ - 2 * Real.pi))) = fun θ ↦ f (unitCircleMap θ) := by
        ext θ; have := unitCircleMap_add_two_pi (θ - 2 * Real.pi); simpa using congrArg f this.symm
      rw [heq, show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hc
      exact hc
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      ← intervalIntegral.integral_add_adjacent_intervals h2 h3, hshift, add_comm]
  · have hnot : ¬ IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume 0 (2 * Real.pi) := by
      intro h02
      apply hint
      have h2 : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume 0 Real.pi :=
        h02.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))
      have h3 : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume Real.pi (2 * Real.pi) :=
        h02.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
          (Set.right_mem_uIcc))
      have h1 : IntervalIntegrable (fun θ ↦ f (unitCircleMap θ)) volume (-Real.pi) 0 := by
        have hc := h3.comp_add_right (2 * Real.pi)
        have heq : (fun θ ↦ f (unitCircleMap (θ + 2 * Real.pi))) = fun θ ↦ f (unitCircleMap θ) :=
          funext fun θ ↦ by rw [unitCircleMap_add_two_pi]
        rw [heq, show Real.pi - 2 * Real.pi = -Real.pi by ring, sub_self] at hc
        exact hc
      exact h1.trans h2
    rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hnot]

private noncomputable def sphereEquiv {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun ω := ⟨O ω.val, by simp⟩
  invFun ω := ⟨O.symm ω.val, by simp⟩
  left_inv ω := Subtype.ext (O.symm_apply_apply ω.val)
  right_inv ω := Subtype.ext (O.apply_symm_apply ω.val)
  measurable_toFun := (O.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  measurable_invFun := (O.symm.continuous.comp continuous_subtypeVal).measurable.subtype_mk

/-- Every linear isometry equivalence of $\mathbb{R}^n$ preserves `Measure.toSphere volume`. -/
theorem measurePreserving_toSphere_linearIsometryEquiv {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (⟨O ω.val, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (Measure.toSphere volume) (Measure.toSphere volume) := by
  open scoped Pointwise in
  refine ⟨(sphereEquiv O).measurable, ?_⟩
  ext s hs
  change Measure.map (sphereEquiv O) (Measure.toSphere volume) s = Measure.toSphere volume s
  rw [Measure.map_apply (sphereEquiv O).measurable hs,
    toSphere_volume_apply ((sphereEquiv O).measurable hs), toSphere_volume_apply hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereEquiv O ⁻¹' s)) =
      O ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x; simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨⟨ω, hωs, rfl⟩, rfl⟩⟩
      exact ⟨r, hr, O ω.val, ⟨⟨sphereEquiv O ω, hωs, rfl⟩, (O.map_smul r ω.val).symm⟩⟩
    · rintro ⟨r, hr, z, ⟨⟨η, hηs, rfl⟩, heq⟩⟩
      exact ⟨r, hr, O.symm η.val, ⟨⟨(sphereEquiv O).symm η, by simpa [sphereEquiv] using hηs, rfl⟩,
        O.injective (by rw [O.map_smul, O.apply_symm_apply, heq])⟩⟩
  rw [hpre]
  exact O.measurePreserving.measure_preimage (measurableSet_Ioo_smul_sphere hs).nullMeasurableSet

/-- Orthogonal equivariance of `realRadonTransform`: $R(f \circ O)(\omega, s) = R f(O\omega, s)$. -/
theorem realRadonTransform_comp_linearIsometryEquiv
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x ↦ f (O x)) ω s = realRadonTransform f ⟨O ω.val, by simp⟩ s := by
  rw [realRadonTransform_apply, realRadonTransform_apply]
  have hOω : ‖O ω.val‖ = 1 := by simp
  have h_mem : O (perpUnit2 ω.val) ∈ orthogonalHyperplane (O ω.val) :=
    (mem_orthogonalHyperplane_iff _ _).mpr (by rw [O.inner_map_map, inner_perpUnit2_left])
  let c : ℝ := (orthogonalHyperplaneEquivReal (O ω.val) hOω).symm ⟨O (perpUnit2 ω.val), h_mem⟩
  have hc_eq : c • perpUnit2 (O ω.val) = O (perpUnit2 ω.val) :=
    congr_arg Subtype.val
      ((orthogonalHyperplaneEquivReal (O ω.val) hOω).apply_symm_apply ⟨O (perpUnit2 ω.val), h_mem⟩)
  have hc_abs : |c| = 1 := by simpa [norm_smul, hOω] using congr_arg norm hc_eq
  have h_rewrite : ∀ t : ℝ, O (s • ω.val + t • perpUnit2 ω.val) =
      s • O ω.val + (t * c) • perpUnit2 (O ω.val) := fun t ↦ by
    rw [map_add, map_smul, map_smul, ← hc_eq, mul_smul]
  simp_rw [h_rewrite]
  rcases eq_or_eq_neg_of_abs_eq hc_abs with hc1 | hcm1
  · simp [hc1]
  · simp_rw [hcm1, mul_neg_one, neg_smul]
    simpa only [neg_smul] using
      MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦ f (s • O ω.val +
          t • perpUnit2 (O ω.val))) volume

/-- Orthogonal equivariance of `realDualRadonTransform`: $R^*(g(O\cdot, \cdot))(x) = R^*g(Ox)$. -/
theorem realDualRadonTransform_comp_linearIsometryEquiv
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (fun ω s ↦ g ⟨O ω.val, by simp⟩ s) x =
      realDualRadonTransform g (O x) := by
  have hmp := measurePreserving_toSphere_linearIsometryEquiv O
  rw [realDualRadonTransform_apply, realDualRadonTransform_apply,
    ← hmp.integral_comp (sphereEquiv O).measurableEmbedding (fun ω ↦ g ω ⟪O x, ω.val⟫_ℝ)]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp [O.inner_map_map])

/-- Dilation scaling of `realRadonTransform`:
$R(f(\mu \cdot))(\omega, s) = |\mu|^{-1} R f(\omega, \mu s)$. -/
theorem realRadonTransform_comp_smul (μ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x ↦ f (μ • x)) ω s = |μ|⁻¹ * realRadonTransform f ω (μ * s) := by
  rw [realRadonTransform_apply, realRadonTransform_apply]
  have h_eq : (fun t : ℝ ↦ f (μ • (s • ω.val + t • perpUnit2 ω.val))) =
      fun t : ℝ ↦ f ((μ * s) • ω.val + (μ * t) • perpUnit2 ω.val) := by
    ext t; rw [smul_add, smul_smul, smul_smul]
  rw [h_eq, Measure.integral_comp_mul_left (fun u : ℝ ↦ f ((μ * s) • ω.val +
      u • perpUnit2 ω.val)) μ,
    smul_eq_mul, abs_inv]

/-- Dilation scaling of `realDualRadonTransform`: $R^*(g(\cdot, \mu \cdot))(x) = (R^* g)(\mu x)$. -/
theorem realDualRadonTransform_comp_smul (μ : ℝ)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (fun ω s ↦ g ω (μ * s)) x = realDualRadonTransform g (μ • x) := by
  simp only [realDualRadonTransform_apply, inner_smul_left, RCLike.conj_to_real]

/-- Measurable orthonormal frame equivalence `(s, t) ↦ s • ω + t • ω⊥` on `ℝ²`. -/
noncomputable def planarFrameEquiv
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  let hω : ‖ω.val‖ = 1 := by simp
  (MeasurableEquiv.refl ℝ |>.prodCongr
    (orthogonalHyperplaneEquivReal ω.val hω).toHomeomorph.toMeasurableEquiv).trans
    (orthogonalSliceMeasurableEquiv ω.val hω)

theorem measurePreserving_planarFrameEquiv
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    MeasurePreserving (planarFrameEquiv ω) (volume.prod volume) volume :=
  ((MeasurePreserving.id volume).prod
    (orthogonalHyperplaneEquivReal ω.val (by simp)).measurePreserving).trans
    (measurePreserving_orthogonalSliceMeasurableEquiv ω.val (by simp))

theorem continuous_perpUnit2 :
    Continuous (perpUnit2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 1).neg
  · exact PiLp.continuous_apply 2 _ 0

/-- If $f = g$ a.e. on $\mathbb{R}^2$, then $R f = R g$ a.e. with respect to `radonMeasure2`. -/
theorem ae_realRadonTransform_congr {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : f =ᵐ[volume] g) :
    Function.uncurry (realRadonTransform f) =ᵐ[radonMeasure2]
      Function.uncurry (realRadonTransform g) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
  let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have h_lint_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, indN (p.2 • p.1.val + t • perpUnit2 p.1.val)) :=
    (hindN.comp ((measurable_fst.snd.smul (measurable_subtypeVal.comp measurable_fst.fst)).add
      (measurable_snd.smul (continuous_perpUnit2.measurable.comp
        (measurable_subtypeVal.comp measurable_fst.fst))))).lintegral_prod_right'
  have h_zero : ∫⁻ p, (∫⁻ t : ℝ, indN (p.2 • p.1.val + t • perpUnit2 p.1.val)) ∂radonMeasure2 =
      0 := by
    rw [radonMeasure2_def, lintegral_prod _ h_lint_meas.aemeasurable]
    refine (lintegral_eq_zero_iff h_lint_meas.lintegral_prod_right').mpr (.of_forall fun ω ↦ ?_)
    have hm : Measurable (fun p : ℝ × ℝ ↦ indN (planarFrameEquiv ω p)) :=
      hindN.comp (planarFrameEquiv ω).measurable
    change ∫⁻ s : ℝ, (∫⁻ t : ℝ, indN (planarFrameEquiv ω (s, t))) = 0
    rw [← lintegral_prod _ hm.aemeasurable,
      (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
        (planarFrameEquiv ω).measurableEmbedding indN, lintegral_indicator_one hN_meas, hN_zero]
  refine ((lintegral_eq_zero_iff h_lint_meas).mp h_zero).mono fun p hp ↦ ?_
  have h_ae_t := (lintegral_eq_zero_iff (hindN.comp
    (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.val))))).mp hp
  exact integral_congr_ae (h_ae_t.mono fun t ht ↦ by_contra fun hne ↦ by
    simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht)

theorem aestronglyMeasurable_realRadonTransform {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (Function.uncurry (realRadonTransform f)) radonMeasure2 := by
  have h_joint : StronglyMeasurable
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
        hf.mk f (q.1.2 • q.1.1.val + q.2 • perpUnit2 q.1.1.val)) :=
    hf.stronglyMeasurable_mk.comp_measurable
      ((continuous_fst.snd.smul (continuous_subtypeVal.comp continuous_fst.fst)).add
        (continuous_snd.smul (continuous_perpUnit2.comp
          (continuous_subtypeVal.comp continuous_fst.fst)))).measurable
  exact h_joint.aestronglyMeasurable.integral_prod_right'.congr
    (ae_realRadonTransform_congr hf.ae_eq_mk.symm)

/-- If $g_1 = g_2$ a.e. with respect to `radonMeasure2`, then $R^* g_1 = R^* g_2$ a.e. -/
theorem ae_realDualRadonTransform_congr
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : Function.uncurry g₁ =ᵐ[radonMeasure2] Function.uncurry g₂) :
    realDualRadonTransform g₁ =ᵐ[volume] realDualRadonTransform g₂ := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg
  let indN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have h_ind_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        indN (q.2, ⟪q.1, q.2.val⟫_ℝ)) :=
    hindN.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))
  have h_zero : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        indN (ω, ⟪x, ω.val⟫_ℝ) ∂Measure.toSphere volume) = 0 := by
    rw [lintegral_lintegral_swap h_ind_meas.aemeasurable]
    have hN_slices : ∀ᵐ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
        ∫⁻ s : ℝ, indN (ω, s) = 0 :=
      (lintegral_eq_zero_iff hindN.lintegral_prod_right').mp <| by
        rw [← lintegral_prod _ hindN.aemeasurable, ← radonMeasure2_def,
          lintegral_indicator_one hN_meas, hN_zero]
    refine (lintegral_eq_zero_iff (h_ind_meas.comp measurable_swap).lintegral_prod_right').mpr
      (hN_slices.mono fun ω hω ↦ ?_)
    change ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.val⟫_ℝ) = 0
    rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
      (planarFrameEquiv ω).measurableEmbedding (fun x ↦ indN (ω, ⟪x, ω.val⟫_ℝ))]
    have h_in : ∀ q : ℝ × ℝ, ⟪planarFrameEquiv ω q, ω.val⟫_ℝ = q.1 := fun q ↦ by
      change ⟪q.1 • ω.val + q.2 • perpUnit2 ω.val, ω.val⟫_ℝ = q.1
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
        inner_perpUnit2_left, mul_zero, add_zero]
    simp_rw [h_in]
    have h_pm : Measurable (fun a : ℝ × ℝ ↦ indN (ω, a.1)) :=
      hindN.comp (measurable_const.prodMk measurable_fst)
    rw [lintegral_prod _ h_pm.aemeasurable]
    exact (lintegral_eq_zero_iff h_pm.lintegral_prod_right').mpr
      (((lintegral_eq_zero_iff (hindN.comp (measurable_const.prodMk measurable_id))).mp hω).mono
        fun s hs ↦ by simpa using hs)
  refine ((lintegral_eq_zero_iff h_ind_meas.lintegral_prod_right').mp h_zero).mono fun x hx ↦ ?_
  have h_ae_ω := (lintegral_eq_zero_iff (hindN.comp
    (measurable_id.prodMk (Continuous.measurable (by fun_prop))))).mp hx
  exact integral_congr_ae (h_ae_ω.mono fun ω hω ↦ by_contra fun hne ↦ by
    have hmem : (ω, ⟪x, ω.val⟫_ℝ) ∈ N := hN_sub hne
    simp [indN, Set.indicator_of_mem hmem] at hω)

theorem aestronglyMeasurable_realDualRadonTransform
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : AEStronglyMeasurable (Function.uncurry g) radonMeasure2) :
    AEStronglyMeasurable (realDualRadonTransform g) volume := by
  let g₀ := Function.curry (hg.mk (Function.uncurry g))
  have hmap : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (q.2, ⟪q.1, q.2.val⟫_ℝ)) :=
    measurable_snd.prodMk (Continuous.measurable (by fun_prop))
  have h_m : AEStronglyMeasurable (realDualRadonTransform g₀) volume :=
    (hg.stronglyMeasurable_mk.comp_measurable hmap).aestronglyMeasurable.integral_prod_right'
  exact h_m.congr (ae_realDualRadonTransform_congr (by simpa [g₀] using hg.ae_eq_mk.symm))

/-- Real planar adjoint duality (iterated form). -/
theorem integral_mul_realDualRadonTransform_iterated
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hfg : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        f p.1 * g p.2 ⟪p.1, p.2.val⟫_ℝ) (volume.prod (Measure.toSphere volume))) :
    ∫ x, f x * realDualRadonTransform g x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ s : ℝ, realRadonTransform f ω s * g ω s) ∂Measure.toSphere volume := by
  have hC := integral_mul_dualRadonTransform
    (f := fun x ↦ (f x : ℂ)) (ρ := fun ω s ↦ (g ω s : ℂ))
    (by convert hfg.ofReal (𝕜 := ℂ) using 1; ext p; simp)
  apply Complex.ofReal_injective
  calc
    ((∫ x, f x * realDualRadonTransform g x : ℝ) : ℂ)
      = ∫ x, (f x : ℂ) * dualRadonTransform (fun ω s ↦ (g ω s : ℂ)) x := by
          simp_rw [dualRadonTransform_ofReal_eq_realDualRadonTransform, ← Complex.ofReal_mul]
          exact (integral_ofReal (𝕜 := ℂ)).symm
    _ = ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ s : ℝ, radonTransform (fun x ↦ (f x : ℂ)) ω.val s * (g ω s : ℂ))
            ∂Measure.toSphere volume := hC
    _ = ((∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ s : ℝ, realRadonTransform f ω s * g ω s) ∂Measure.toSphere volume : ℝ) : ℂ) := by
          have hin : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (∫ s : ℝ, radonTransform (fun x ↦ (f x : ℂ)) ω.val s * (g ω s : ℂ)) =
                ((∫ s : ℝ, realRadonTransform f ω s * g ω s : ℝ) : ℂ) := fun ω ↦ by
            simp_rw [radonTransform_ofReal_eq_realRadonTransform, ← Complex.ofReal_mul]
            exact integral_ofReal (𝕜 := ℂ)
          simp_rw [hin]; exact integral_ofReal (𝕜 := ℂ)

/-- Real planar adjoint duality (product-measure form). -/
theorem integral_mul_realDualRadonTransform
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hfg : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        f p.1 * g p.2 ⟪p.1, p.2.val⟫_ℝ) (volume.prod (Measure.toSphere volume)))
    (hRfg : Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        realRadonTransform f p.1 p.2 * g p.1 p.2) radonMeasure2) :
    ∫ x, f x * realDualRadonTransform g x =
      ∫ p, realRadonTransform f p.1 p.2 * g p.1 p.2 ∂radonMeasure2 := by
  rw [integral_mul_realDualRadonTransform_iterated hfg, radonMeasure2_def, integral_prod _ hRfg]

/-- Real planar adjoint duality for $f \in L^1(\mathbb{R}^2)$ and bounded measurable $g$. -/
theorem integral_mul_realDualRadonTransform_of_bdd
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) {M : ℝ} (hg_bdd : ∀ ω s, |g ω s| ≤ M) :
    ∫ x, f x * realDualRadonTransform g x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ s : ℝ, realRadonTransform f ω s * g ω s) ∂Measure.toSphere volume := by
  apply integral_mul_realDualRadonTransform_iterated
  have hmeas : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g p.2 ⟪p.1, p.2.val⟫_ℝ) :=
    hg_meas.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))
  exact (hf.comp_fst _).mul_bdd hmeas.aestronglyMeasurable
    (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hg_bdd p.2 ⟪p.1, p.2.val⟫_ℝ)

end RealPlanarRadon

section PlanarRadonL43ToL2

private noncomputable def perpUnit2LinearIsometryEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := perpUnit2
  map_add' x y := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  invFun x := -perpUnit2 x
  left_inv x := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  right_inv x := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  norm_map' := norm_perpUnit2

private lemma lintegral_sphere_Ioi_eq_lintegral_inv_norm_mul
    {G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ), G (r • ω.val)) ∂Measure.toSphere volume) =
      ∫⁻ z : EuclideanSpace ℝ (Fin 2), ‖z‖ₑ ^ (-1 : ℝ) * G z := by
  have h_compl : (∫⁻ z : EuclideanSpace ℝ (Fin 2), ‖z‖ₑ ^ (-1 : ℝ) * G z) =
      ∫⁻ z : ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖z.val‖ₑ ^ (-1 : ℝ) * G z.val ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ₑ ^ (-1 : ℝ) * G z), restrict_compl_singleton]
  rw [h_compl]
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).measurePreserving_homeomorphUnitSphereProd
  let H : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p ↦ (ENNReal.ofReal p.2.val)⁻¹ * G (p.2.val • p.1.val)
  have h_push : (∫⁻ z : ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖z.val‖ₑ ^ (-1 : ℝ) * G z.val ∂(volume.comap Subtype.val)) =
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ),
        H p ∂((Measure.toSphere volume).prod (Measure.volumeIoiPow 1)) := by
    rw [show (1 : ℕ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 by
      rw [finrank_euclideanSpace, Fintype.card_fin]]
    rw [← hmp.lintegral_comp_emb (homeomorphUnitSphereProd _).measurableEmbedding H]
    refine lintegral_congr fun z ↦ ?_
    have hnorm : ‖((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2))) z).2.val‖ = ‖z.val‖ := by
      simp [homeomorphUnitSphereProd]
    have hval : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2))) z).2.val •
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2))) z).1.val = z.val :=
      congr_arg Subtype.val ((homeomorphUnitSphereProd _).symm_apply_apply z)
    simp only [H, hval, ENNReal.rpow_neg_one, ← ofReal_norm, ← hnorm, Real.norm_eq_abs,
      abs_of_pos ((homeomorphUnitSphereProd _) z).2.property.out]
  have hH_meas : Measurable H :=
    ((ENNReal.measurable_ofReal.comp measurable_subtypeVal).comp measurable_snd).inv.mul
      (hG.comp ((measurable_subtypeVal.comp measurable_snd).smul
        (measurable_subtypeVal.comp measurable_fst)))
  rw [h_push, lintegral_prod _ hH_meas.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [H]
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul
    (μ := Measure.comap Subtype.val volume)
    (f := fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ 1))
    (g := fun r : Set.Ioi (0 : ℝ) ↦ (ENNReal.ofReal r.val)⁻¹ * G (r.val • ω.val))
    (ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const 1))
    ((ENNReal.measurable_ofReal.comp measurable_subtypeVal).inv.mul
      (hG.comp (measurable_subtypeVal.smul_const ω.val)))]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ ENNReal.ofReal (r ^ 1) * ((ENNReal.ofReal r)⁻¹ * G (r • ω.val)))]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).symm
  simp only [pow_one, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma lintegral_sphere_line_eq_two_mul_rieszPotential
    {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hF : Measurable F) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ u : ℝ, F (x + u • perpUnit2 ω.val)) ∂Measure.toSphere volume) =
      2 * TauCeti.rieszPotential volume 1 F x := by
  have h_rot : (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ u : ℝ, F (x + u • perpUnit2 ω.val)) ∂Measure.toSphere volume) =
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ u : ℝ, F (x + u • ω.val)) ∂Measure.toSphere volume :=
    (measurePreserving_toSphere_linearIsometryEquiv perpUnit2LinearIsometryEquiv).lintegral_comp_emb
      (sphereEquiv perpUnit2LinearIsometryEquiv).measurableEmbedding
      (fun ω ↦ ∫⁻ u : ℝ, F (x + u • ω.val))
  rw [h_rot]
  have h_split : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ u : ℝ, F (x + u • ω.val)) =
        (∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • ω.val)) +
          ∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • (-ω.val)) := fun ω ↦ by
    have hunion : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) =ᵐ[volume] Set.univ :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (volume_singleton (a := (0 : ℝ)))) fun u hu ↦ by
        simp only [Set.mem_singleton_iff] at hu
        exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_gt_of_ne (Ne.symm hu)⟩
    have hneg_Iio : (∫⁻ u in Set.Iio (0 : ℝ), F (x + u • ω.val)) =
        ∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • (-ω.val)) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext u; simp
      have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (measurableSet_Iio (a := (0 : ℝ)))).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u ↦ F (x + u • ω.val))
      rw [hpre] at h1; simpa [neg_smul, smul_neg] using h1.symm
    rw [← setLIntegral_univ, ← setLIntegral_congr hunion,
      lintegral_union measurableSet_Iio (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2),
      hneg_Iio]
  simp_rw [h_split]
  have hm1 : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • ω.val)) :=
    (hF.comp (measurable_const.add
      (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst)))).lintegral_prod_right'
  rw [lintegral_add_left hm1]
  have h_neg_eq : (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • (-ω.val))) ∂Measure.toSphere volume) =
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • ω.val)) ∂Measure.toSphere volume := by
    let Oneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))
    simpa [sphereEquiv, Oneg] using
      (measurePreserving_toSphere_linearIsometryEquiv Oneg).lintegral_comp_emb
        (sphereEquiv Oneg).measurableEmbedding (fun ω ↦ ∫⁻ u in Set.Ioi (0 : ℝ), F (x + u • ω.val))
  rw [h_neg_eq, ← two_mul]
  congr 1
  rw [lintegral_sphere_Ioi_eq_lintegral_inv_norm_mul (G := fun z ↦ F (x + z))
    (hF.comp (measurable_const.add measurable_id)),
    TauCeti.rieszPotential_def, finrank_euclideanSpace, Fintype.card_fin,
    show (1 : ℝ) - (2 : ℕ) = -1 by norm_num]
  have hneg := (Measure.measurePreserving_neg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))).lintegral_comp_emb
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ₑ ^ (-1 : ℝ) * F (x + z))
  have hsub := lintegral_sub_left_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ₑ ^ (-1 : ℝ) * F (x - z)) x
  calc
    ∫⁻ z : EuclideanSpace ℝ (Fin 2), ‖z‖ₑ ^ (-1 : ℝ) * F (x + z)
      = ∫⁻ z : EuclideanSpace ℝ (Fin 2), ‖z‖ₑ ^ (-1 : ℝ) * F (x - z) := by
          rw [← hneg]; exact lintegral_congr fun z ↦ by rw [eNorm_neg, sub_eq_add_neg]
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin 2), ‖x - y‖ₑ ^ (-1 : ℝ) * ‖F y‖ₑ := by
          rw [← hsub]; exact lintegral_congr fun y ↦ by simp [sub_sub_cancel]

/-- Tonelli–polar identity for the planar Radon transform on measurable `ℝ≥0∞`-valued functions:
$\int_{\mathbb{S}^1} \int_{\mathbb{R}} (\int_{\mathbb{R}} F(s\omega + t\omega^\perp)\,dt)^2
\,ds\,d\sigma(\omega) = 2 \int_{\mathbb{R}^2} F(x)\,(I_1 F)(x)\,dx$. -/
theorem lintegral_sq_radonTransform_eq_two_mul_rieszPotential
    {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        (∫⁻ t : ℝ, F (p.2 • p.1.val + t • perpUnit2 p.1.val)) ^ 2 ∂radonMeasure2) =
      2 * ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        F x * TauCeti.rieszPotential volume 1 F x := by
  have hperp_meas := continuous_perpUnit2.measurable
  have h_inner_meas : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ∫⁻ t : ℝ, F (p.2 • p.1.val + t • perpUnit2 p.1.val)) :=
    (hF.comp ((measurable_fst.snd.smul (measurable_subtypeVal.comp measurable_fst.fst)).add
      (measurable_snd.smul (hperp_meas.comp
        (measurable_subtypeVal.comp measurable_fst.fst))))).lintegral_prod_right'
  rw [radonMeasure2_def, lintegral_prod _ (h_inner_meas.pow_const 2).aemeasurable]
  have h_step1 : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ s : ℝ, (∫⁻ t : ℝ, F (s • ω.val + t • perpUnit2 ω.val)) ^ 2) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), F x * ∫⁻ u : ℝ, F (x + u • perpUnit2 ω.val) := fun ω ↦ by
    have hsq : ∀ s : ℝ, (∫⁻ t : ℝ, F (s • ω.val + t • perpUnit2 ω.val)) ^ 2 =
        ∫⁻ t₁ : ℝ, ∫⁻ u : ℝ,
          F (s • ω.val + t₁ • perpUnit2 ω.val) *
            F ((s • ω.val + t₁ • perpUnit2 ω.val) + u • perpUnit2 ω.val) := fun s ↦ by
      have hFs : Measurable (fun t : ℝ ↦ F (s • ω.val + t • perpUnit2 ω.val)) :=
        hF.comp (measurable_const.add (measurable_id.smul_const (perpUnit2 ω.val)))
      rw [sq, ← lintegral_mul_const _ hFs]
      refine lintegral_congr fun t₁ ↦ ?_
      rw [← lintegral_const_mul _ hFs,
        ← lintegral_add_left_eq_self (fun u ↦ F (s • ω.val + t₁ • perpUnit2 ω.val) *
          F (s • ω.val + u • perpUnit2 ω.val)) t₁]
      exact lintegral_congr fun u ↦ by rw [add_smul, add_assoc]
    simp_rw [hsq]
    have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        F (planarFrameEquiv ω q.1) * F (planarFrameEquiv ω q.1 + q.2 • perpUnit2 ω.val)) :=
      (hF.comp ((planarFrameEquiv ω).measurable.comp measurable_fst)).mul
        (hF.comp (((planarFrameEquiv ω).measurable.comp measurable_fst).add
          (measurable_snd.smul_const (perpUnit2 ω.val))))
    have hprod : (∫⁻ s : ℝ, ∫⁻ t₁ : ℝ, ∫⁻ u : ℝ,
        F (s • ω.val + t₁ • perpUnit2 ω.val) *
          F ((s • ω.val + t₁ • perpUnit2 ω.val) + u • perpUnit2 ω.val)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ u : ℝ, F x * F (x + u • perpUnit2 ω.val) := by
      rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
        (planarFrameEquiv ω).measurableEmbedding
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫⁻ u : ℝ, F x * F (x + u • perpUnit2 ω.val)),
        lintegral_prod _ h3.lintegral_prod_right'.aemeasurable]; rfl
    rw [hprod]
    exact lintegral_congr fun x ↦ lintegral_const_mul _
      (hF.comp (measurable_const.add (measurable_id.smul_const (perpUnit2 ω.val))))
  simp_rw [h_step1]
  have h_joint2 : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) ↦
        F p.2 * ∫⁻ u : ℝ, F (p.2 + u • perpUnit2 p.1.val)) :=
    (hF.comp measurable_snd).mul
      ((hF.comp (measurable_fst.snd.add
        (measurable_snd.smul (hperp_meas.comp
          (measurable_subtypeVal.comp measurable_fst.fst))))).lintegral_prod_right')
  rw [lintegral_lintegral_swap h_joint2.aemeasurable]
  have h_rewrite : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F x * (∫⁻ u : ℝ, F (x + u • perpUnit2 ω.val)) ∂Measure.toSphere volume) =
      2 * (F x * TauCeti.rieszPotential volume 1 F x) := fun x ↦ by
    have hm : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ∫⁻ u : ℝ, F (x + u • perpUnit2 ω.val)) :=
      (hF.comp (measurable_const.add
        (measurable_snd.smul (hperp_meas.comp
          (measurable_subtypeVal.comp measurable_fst))))).lintegral_prod_right'
    rw [lintegral_const_mul _ hm,
      lintegral_sphere_line_eq_two_mul_rieszPotential hF x, mul_left_comm]
  simp_rw [h_rewrite]
  rw [lintegral_const_mul' 2 _ (by simp)]

/-- Planar $L^{4/3}(\mathbb{R}^2) \to L^2(\mathbb{S}^1 \times \mathbb{R})$ estimate for the real
planar Radon transform, proved under standard Lean axioms via the Tonelli–polar identity and HLS.
-/
theorem exists_eLpNorm_realRadonTransform_l43_to_l2 :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      AEStronglyMeasurable f volume →
      eLpNorm (Function.uncurry (realRadonTransform f)) 2 radonMeasure2 ≤
        (C : ℝ≥0∞) * eLpNorm f ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume := by
  have hp : (1 : ℝ≥0) < (4 / 3 : ℝ≥0) := by norm_num
  have hpq : ((4 : ℝ≥0) : ℝ)⁻¹ = ((4 / 3 : ℝ≥0) : ℝ)⁻¹ -
      (1 : ℝ) / Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  obtain ⟨C_hls, h_hls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) volume zero_lt_one hp hpq
  let C : ℝ≥0 := NNReal.sqrt (2 * (C_hls + 1))
  refine ⟨C, NNReal.sqrt_pos.mpr (mul_pos two_pos
      (add_pos_of_nonneg_of_pos C_hls.val_nonneg zero_lt_one)),
    fun f hf ↦ ?_⟩
  let f₀ := hf.mk f
  have hf₀_sm : AEStronglyMeasurable f₀ volume := hf.stronglyMeasurable_mk.aestronglyMeasurable
  have hf₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) := hf.stronglyMeasurable_mk.measurable.eNorm
  rw [eLpNorm_congr_ae (ae_realRadonTransform_congr hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk]
  have hRf₀_sm : AEStronglyMeasurable (Function.uncurry (realRadonTransform f₀)) radonMeasure2 :=
    aestronglyMeasurable_realRadonTransform hf₀_sm
  have h_sq_le : (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
      ‖Function.uncurry (realRadonTransform f₀) p‖ₑ ^ (2 : ℝ) ∂radonMeasure2) ≤
      (2 * (C_hls + 1) : ℝ≥0∞) * (eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume) ^ (2 : ℝ) := by
    have h1 : (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        ‖Function.uncurry (realRadonTransform f₀) p‖ₑ ^ (2 : ℝ) ∂radonMeasure2) ≤
        ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
          (∫⁻ t : ℝ, ‖f₀ (p.2 • p.1.val + t • perpUnit2 p.1.val)‖ₑ) ^ 2 ∂radonMeasure2 :=
      lintegral_mono fun p ↦ by
        rw [← ENNReal.rpow_natCast _ 2]
        exact ENNReal.rpow_le_rpow (by simpa [Function.uncurry, realRadonTransform_apply] using
          eNorm_integral_le_lintegral_eNorm (fun t : ℝ ↦ f₀ (p.2 • p.1.val +
              t • perpUnit2 p.1.val)))
          (by norm_num)
    refine h1.trans ?_
    rw [lintegral_sq_radonTransform_eq_two_mul_rieszPotential hf₀_meas,
      TauCeti.rieszPotential_enorm]
    have h_riesz_ae : AEMeasurable (TauCeti.rieszPotential volume 1 f₀) volume :=
      TauCeti.aemeasurable_rieszPotential (μ := volume) (α := 1) hf₀_meas.aemeasurable
    have h_holder : (∫⁻ x, ‖f₀ x‖ₑ * TauCeti.rieszPotential volume 1 f₀ x) ≤
        eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume *
          eLpNorm (TauCeti.rieszPotential volume 1 f₀) ((4 : ℝ≥0) : ℝ≥0∞) volume := by
      have hconj : Real.HolderConjugate (4 / 3 : ℝ) 4 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        hf₀_meas.aemeasurable h_riesz_ae
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top hf₀_sm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
          h_riesz_ae.aestronglyMeasurable]
      simpa [ENNReal.toReal_div, ENNReal.toReal_ofNat] using hh
    calc
      2 * ∫⁻ x, ‖f₀ x‖ₑ * TauCeti.rieszPotential volume 1 f₀ x
        ≤ 2 * (eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume *
            eLpNorm (TauCeti.rieszPotential volume 1 f₀) ((4 : ℝ≥0) : ℝ≥0∞) volume) := by gcongr
      _ ≤ 2 * (eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume *
            (((C_hls + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume)) := by
          gcongr; exact (h_hls f₀).trans (by gcongr; exact le_self_add)
      _ = (2 * (C_hls + 1) : ℝ≥0∞) * (eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, sq]; push_cast; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hRf₀_sm]
  simp only [ENNReal.toReal_ofNat, one_div]
  calc
    (∫⁻ p, ‖Function.uncurry (realRadonTransform f₀) p‖ₑ ^ (2 : ℝ) ∂radonMeasure2) ^ (2 : ℝ)⁻¹
      ≤ ((2 * (C_hls + 1) : ℝ≥0∞) *
          (eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow h_sq_le (by norm_num)
    _ = (C : ℝ≥0∞) * eLpNorm f₀ ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
        congr 1
        have hC_sq : ((C : ℝ≥0∞) ^ (2 : ℝ)) = (2 * (C_hls + 1) : ℝ≥0∞) := by
          rw [ENNReal.rpow_two, ← ENNReal.coe_pow, NNReal.sq_sqrt]; push_cast; rfl
        rw [← hC_sq, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

end PlanarRadonL43ToL2

end MeasureTheory
