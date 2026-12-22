module

public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Schwartz Slab Wave Packets in $\mathbb{R}^3$

Under standard Lean axioms, this module constructs nonnegative real-valued band-limited Schwartz
slab wave packets in $\mathbb{R}^3$ used in restricted projection theory:

* Explicit nonnegative real-valued Schwartz bumps $\eta_1 \in \mathcal{S}(\mathbb{R}, \mathbb{C})$
  and $\chi_3 \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$ with compact Fourier supports
  (`slabFreqRadius1`, `slabFreqRadius3`).
* The slab wave packet `slabPacket v A δ` associated to a direction $v \in \mathbb{R}^3$, a finite
  index set $A \subset \mathbb{Z}$, and a scale $\delta > 0$, together with its nonnegativity
  (`slabPacket_real_nonneg`), lower bound on the slab union (`one_le_re_slabPacket_of_mem`),
  Fourier support localization (`tsupport_fourier_slabPacket_subset`), uniform $L^\infty$ bound
  (`exists_norm_slabPacket_le`), $L^2$ norm estimate (`exists_eLpNorm_two_slabPacket_le`), and
  low-frequency multiplier $L^\infty$ estimate (`exists_norm_schwartzFreqMult_slabPacket_low_le`).

## Main declarations

* `PaperLib.MeasureTheory.slabFreqRadius1`, `PaperLib.MeasureTheory.slabFreqRadius1_pos`
* `PaperLib.MeasureTheory.slabFreqRadius3`, `PaperLib.MeasureTheory.slabFreqRadius3_pos`
* `PaperLib.MeasureTheory.slabPacket`, `PaperLib.MeasureTheory.slabPacket_real_nonneg`
* `PaperLib.MeasureTheory.one_le_re_slabPacket_of_mem`,
  `PaperLib.MeasureTheory.tsupport_fourier_slabPacket_subset`
* `PaperLib.MeasureTheory.exists_norm_slabPacket_le`,
  `PaperLib.MeasureTheory.exists_eLpNorm_two_slabPacket_le`
* `PaperLib.MeasureTheory.exists_norm_schwartzFreqMult_slabPacket_low_le`
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal NNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Nonnegative Real-Valued Band-Limited Schwartz Bumps -/

section BandLimitedBumps

private noncomputable def scaleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (a • ContinuousLinearMap.id ℝ E)
    (a⁻¹ • ContinuousLinearMap.id ℝ E)
    (by ext x; simp [smul_smul, inv_mul_cancel₀ ha])
    (by ext x; simp [smul_smul, mul_inv_cancel₀ ha])

private lemma scaleCLE_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (x : E) : scaleCLE E ha x = a • x := rfl

private lemma scaleCLE_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (x : E) : (scaleCLE E ha).symm x = a⁻¹ • x := rfl

private lemma fourierInv_im_eq_zero_of_real_even {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (heven : ∀ y, f (-y) = f y) (x : E) :
    (𝓕⁻ (fun y ↦ (f y : ℂ)) x).im = 0 := by
  have hconj : starRingEnd ℂ (𝓕⁻ (fun y ↦ (f y : ℂ)) x) = 𝓕⁻ (fun y ↦ (f y : ℂ)) x := by
    rw [Real.fourierInv_eq, ← integral_conj]
    have hneg := integral_neg_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ 𝐞 ⟪y, x⟫ • (f y : ℂ))
    rw [← hneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Real.fourierChar_apply, ← Complex.exp_conj, Complex.conj_I, inner_neg_left, heven y]
    push_cast
    ring_nf
  exact Complex.conj_eq_iff_im.mp hconj

private lemma bump1D_hasCompactSupport :
    HasCompactSupport (fun t : ℝ ↦ ((std1DBump t : ℝ) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(3 / 4 : ℝ)) (b := (3 / 4 : ℝ))) (fun t ht ↦ ?_)
  rw [Function.mem_support, Complex.ofReal_ne_zero] at ht
  have hrOut : std1DBump.rOut = 3 / 4 := rfl
  have hlt : ‖t‖ < 3 / 4 := by
    rw [← hrOut]
    simpa [Metric.mem_ball] using
      std1DBump.support_eq.subset (Function.mem_support.mpr ht)
  rw [Real.norm_eq_abs, abs_lt] at hlt
  exact ⟨hlt.1.le, hlt.2.le⟩

private lemma bump1D_contDiff :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ((std1DBump t : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (std1DBump.contDiff (n := (⊤ : ℕ∞)))

private noncomputable def bump1D : 𝓢(ℝ, ℂ) :=
  bump1D_hasCompactSupport.toSchwartzMap bump1D_contDiff

private lemma bump1D_apply (t : ℝ) : bump1D t = ((std1DBump t : ℝ) : ℂ) := rfl

private lemma bump1D_eq_zero_of_abs_gt {t : ℝ} (ht : 3 / 4 < |t|) : bump1D t = 0 := by
  rw [bump1D_apply, Complex.ofReal_eq_zero]
  by_contra hne
  have hrOut : std1DBump.rOut = 3 / 4 := rfl
  have hlt : ‖t‖ < 3 / 4 := by
    rw [← hrOut]
    simpa [Metric.mem_ball] using
      std1DBump.support_eq.subset (Function.mem_support.mpr hne)
  rw [Real.norm_eq_abs] at hlt
  linarith

private noncomputable def rawSlabBump1D : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.convolution (.mul ℂ ℂ) bump1D bump1D)

private lemma rawSlabBump1D_apply (u : ℝ) :
    rawSlabBump1D u = (𝓕⁻ bump1D : 𝓢(ℝ, ℂ)) u * (𝓕⁻ bump1D : 𝓢(ℝ, ℂ)) u := by
  simpa [rawSlabBump1D] using
    SchwartzMap.fourierInv_convolution_apply (.mul ℂ ℂ) bump1D bump1D u

private lemma rawSlabBump1D_real_nonneg (u : ℝ) :
    0 ≤ (rawSlabBump1D u).re ∧ (rawSlabBump1D u).im = 0 := by
  have him : ((𝓕⁻ bump1D : 𝓢(ℝ, ℂ)) u).im = 0 := by
    rw [SchwartzMap.fourierInv_coe]
    exact fourierInv_im_eq_zero_of_real_even (f := fun t : ℝ ↦ (std1DBump t : ℝ))
      (fun t ↦ by simpa using std1DBump.neg t) u
  rw [rawSlabBump1D_apply]
  simp [Complex.mul_re, Complex.mul_im, him, mul_self_nonneg]

private lemma one_le_re_rawSlabBump1D_zero : 1 ≤ (rawSlabBump1D 0).re := by
  have him : ((𝓕⁻ bump1D : 𝓢(ℝ, ℂ)) 0).im = 0 := by
    rw [SchwartzMap.fourierInv_coe]
    exact fourierInv_im_eq_zero_of_real_even (f := fun t : ℝ ↦ (std1DBump t : ℝ))
      (fun t ↦ by simpa using std1DBump.neg t) 0
  have hint : Integrable (fun t : ℝ ↦ (std1DBump t : ℝ)) volume :=
    std1DBump.continuous.integrable_of_hasCompactSupport std1DBump.hasCompactSupport
  have hre : ((𝓕⁻ bump1D : 𝓢(ℝ, ℂ)) 0).re = ∫ t : ℝ, (std1DBump t : ℝ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    have heq : (fun t : ℝ ↦ 𝐞 ⟪t, (0 : ℝ)⟫ • bump1D t) = fun t : ℝ ↦ ((std1DBump t : ℝ) : ℂ) := by
      ext t
      simp [bump1D_apply]
    rw [heq]
    simpa using (integral_re (hint.ofReal (𝕜 := ℂ))).symm
  have hge1 : 1 ≤ ∫ t : ℝ, (std1DBump t : ℝ) := by
    have hset : ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (std1DBump t : ℝ) ≤
        ∫ t : ℝ, (std1DBump t : ℝ) :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall fun t ↦ std1DBump.nonneg)
    have heq : ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (std1DBump t : ℝ) = 1 := by
      have hrIn : std1DBump.rIn = 1 / 2 := rfl
      have h1 : Set.EqOn (fun t : ℝ ↦ (std1DBump t : ℝ)) (fun _ ↦ (1 : ℝ))
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := fun t ht ↦ by
        exact std1DBump.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hrIn, abs_le]
          exact ht)
      rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc]
      norm_num
    linarith
  rw [rawSlabBump1D_apply, Complex.mul_re, him, mul_zero, sub_zero, hre]
  nlinarith

private lemma exists_slabRadius1Raw :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, |u| ≤ r → (1 / 2 : ℝ) ≤ (rawSlabBump1D u).re := by
  have hcont : ContinuousAt (fun u : ℝ ↦ (rawSlabBump1D u).re) 0 :=
    (Complex.continuous_re.comp rawSlabBump1D.continuous).continuousAt
  have hmem : Set.Ioi (1 / 2 : ℝ) ∈ nhds ((rawSlabBump1D 0).re) :=
    isOpen_Ioi.mem_nhds (show (1 / 2 : ℝ) < (rawSlabBump1D 0).re by
      linarith [one_le_re_rawSlabBump1D_zero])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont hmem)
  refine ⟨r / 2, half_pos hr, fun u hu ↦ ?_⟩
  have hlt : dist u 0 < r := by
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith
  exact (hball hlt).le

private noncomputable def slabRadius1Raw : ℝ :=
  Classical.choose exists_slabRadius1Raw

private lemma slabRadius1Raw_pos : 0 < slabRadius1Raw :=
  (Classical.choose_spec exists_slabRadius1Raw).1

private lemma half_le_re_rawSlabBump1D {u : ℝ} (hu : |u| ≤ slabRadius1Raw) :
    (1 / 2 : ℝ) ≤ (rawSlabBump1D u).re :=
  (Classical.choose_spec exists_slabRadius1Raw).2 u hu

private noncomputable def slabBump1D : 𝓢(ℝ, ℂ) :=
  (2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (scaleCLE ℝ (half_pos slabRadius1Raw_pos).ne') rawSlabBump1D

private lemma slabBump1D_apply (u : ℝ) :
    slabBump1D u = 2 * rawSlabBump1D ((slabRadius1Raw / 2) * u) := by
  simp [slabBump1D, scaleCLE_apply, smul_eq_mul]

private lemma slabBump1D_real_nonneg (u : ℝ) :
    0 ≤ (slabBump1D u).re ∧ (slabBump1D u).im = 0 := by
  have h := rawSlabBump1D_real_nonneg ((slabRadius1Raw / 2) * u)
  rw [slabBump1D_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, add_zero]
  exact ⟨by linarith [h.1], by simp [h.2]⟩

private lemma one_le_re_slabBump1D {u : ℝ} (hu : |u| ≤ 2) :
    1 ≤ (slabBump1D u).re := by
  have hle : |(slabRadius1Raw / 2) * u| ≤ slabRadius1Raw := by
    rw [abs_mul, abs_of_pos (half_pos slabRadius1Raw_pos)]
    nlinarith [slabRadius1Raw_pos]
  have h := half_le_re_rawSlabBump1D hle
  rw [slabBump1D_apply]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith

/-- Explicit positive Fourier support radius for the 1D Schwartz slab bump. -/
noncomputable def slabFreqRadius1 : ℝ :=
  3 * slabRadius1Raw / 4

/-- The 1D slab bump Fourier support radius `slabFreqRadius1` is strictly positive. -/
theorem slabFreqRadius1_pos : 0 < slabFreqRadius1 := by
  unfold slabFreqRadius1
  linarith [slabRadius1Raw_pos]

private lemma fourier_rawSlabBump1D_eq_zero {ξ : ℝ} (hξ : 3 / 2 < |ξ|) :
    𝓕 (rawSlabBump1D : ℝ → ℂ) ξ = 0 := by
  rw [← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ (SchwartzMap.convolution (.mul ℂ ℂ) bump1D bump1D)) : 𝓢(ℝ, ℂ)) ξ = 0
  rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.convolution_apply, convolution]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply']
  by_cases ht : 3 / 4 < |t|
  · simp [bump1D_eq_zero_of_abs_gt ht]
  · push Not at ht
    have hsub : 3 / 4 < |ξ - t| := by
      have htri : |ξ| ≤ |ξ - t| + |t| := by
        simpa [sub_add_cancel] using abs_add_le (ξ - t) t
      linarith
    simp [bump1D_eq_zero_of_abs_gt hsub]

private lemma fourier_slabBump1D_apply (ξ : ℝ) :
    𝓕 (slabBump1D : ℝ → ℂ) ξ =
      (2 : ℂ) * ((slabRadius1Raw / 2)⁻¹ : ℝ) *
        𝓕 (rawSlabBump1D : ℝ → ℂ) ((slabRadius1Raw / 2)⁻¹ * ξ) := by
  let a : ℝ := slabRadius1Raw / 2
  have ha : 0 < a := half_pos slabRadius1Raw_pos
  have hfn : (slabBump1D : ℝ → ℂ) = fun u ↦ (2 : ℂ) * rawSlabBump1D (a * u) :=
    funext slabBump1D_apply
  rw [hfn, Real.fourier_eq, Real.fourier_eq]
  have hpull : (∫ u : ℝ, 𝐞 (-⟪u, ξ⟫) • ((2 : ℂ) * rawSlabBump1D (a * u))) =
      (2 : ℂ) * ∫ u : ℝ, 𝐞 (-⟪a * u, a⁻¹ * ξ⟫) • rawSlabBump1D (a * u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hinner : ⟪a * u, a⁻¹ * ξ⟫ = ⟪u, ξ⟫ := by
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp [ha.ne']
    rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hpull]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ 𝐞 (-⟪y, a⁻¹ * ξ⟫) • rawSlabBump1D y) a
  rw [hcov, abs_of_pos (inv_pos.mpr ha)]
  simp only [Complex.real_smul]
  ring

private lemma tsupport_fourier_slabBump1D_subset :
    tsupport (𝓕 (slabBump1D : ℝ → ℂ)) ⊆ Set.Icc (-slabFreqRadius1) slabFreqRadius1 := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at hξ
  rw [Set.mem_Icc, ← abs_le]
  by_contra hgt
  push Not at hgt
  have ha : 0 < slabRadius1Raw / 2 := half_pos slabRadius1Raw_pos
  have harg : 3 / 2 < |(slabRadius1Raw / 2)⁻¹ * ξ| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
    rw [slabFreqRadius1] at hgt
    rw [lt_inv_mul_iff₀ ha]
    linarith
  exact hξ (by rw [fourier_slabBump1D_apply, fourier_rawSlabBump1D_eq_zero harg, mul_zero])

private lemma stdCubeCutoff3_eq_zero_of_norm_gt {x : EuclideanSpace ℝ (Fin 3)} (hx : 2 < ‖x‖) :
    stdCubeCutoff 3 x = 0 := by
  by_contra hne
  have hmem : x ∈ hypersurfaceCube 0 (3 / 2) :=
    tsupport_stdCubeCutoff_subset 3 (subset_tsupport _ (Function.mem_support.mpr hne))
  have hsq : ‖x‖ ^ 2 ≤ 3 * (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin 3, (3 / 4 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |x i| ≤ 3 / 4 := by
            simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hmem i
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i)]
      _ = 3 * (3 / 4 : ℝ) ^ 2 := by simp
  nlinarith [norm_nonneg x]

private noncomputable def rawSlabCutoff3D : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  𝓕⁻ (SchwartzMap.convolution (.mul ℂ ℂ) (stdCubeCutoff 3) (stdCubeCutoff 3))

private lemma rawSlabCutoff3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    rawSlabCutoff3D x =
      (𝓕⁻ (stdCubeCutoff 3) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x *
        (𝓕⁻ (stdCubeCutoff 3) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x := by
  simpa [rawSlabCutoff3D] using
    SchwartzMap.fourierInv_convolution_apply (.mul ℂ ℂ) (stdCubeCutoff 3) (stdCubeCutoff 3) x

private lemma stdCubeCutoff3_ofReal (y : EuclideanSpace ℝ (Fin 3)) :
    stdCubeCutoff 3 y = ((∏ i : Fin 3, (std1DBump (y i) : ℝ) : ℝ) : ℂ) := by
  rw [stdCubeCutoff_apply, Complex.ofReal_prod]

private lemma rawSlabCutoff3D_real_nonneg (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (rawSlabCutoff3D x).re ∧ (rawSlabCutoff3D x).im = 0 := by
  have him : ((𝓕⁻ (stdCubeCutoff 3) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x).im = 0 := by
    rw [SchwartzMap.fourierInv_coe]
    have hfn : (stdCubeCutoff 3 : EuclideanSpace ℝ (Fin 3) → ℂ) =
        fun y ↦ ((∏ i : Fin 3, (std1DBump (y i) : ℝ) : ℝ) : ℂ) :=
      funext stdCubeCutoff3_ofReal
    rw [hfn]
    refine fourierInv_im_eq_zero_of_real_even (fun y ↦ ?_) x
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa using std1DBump.neg (y i)
  rw [rawSlabCutoff3D_apply]
  simp [Complex.mul_re, Complex.mul_im, him, mul_self_nonneg]

private lemma one_le_re_rawSlabCutoff3D_zero : 1 ≤ (rawSlabCutoff3D 0).re := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ∏ i : Fin 3, (std1DBump (y i) : ℝ)
  have him : ((𝓕⁻ (stdCubeCutoff 3) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) 0).im = 0 := by
    rw [SchwartzMap.fourierInv_coe]
    have hfn : (stdCubeCutoff 3 : EuclideanSpace ℝ (Fin 3) → ℂ) = fun y ↦ (g y : ℂ) :=
      funext stdCubeCutoff3_ofReal
    rw [hfn]
    refine fourierInv_im_eq_zero_of_real_even (fun y ↦ ?_) 0
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa using std1DBump.neg (y i)
  have hint : Integrable g volume := by
    have h1 := (stdCubeCutoff 3).integrable (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    have h2 : Integrable (fun y ↦ ((stdCubeCutoff 3 y).re)) volume := h1.re
    exact h2.congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [stdCubeCutoff3_ofReal, Complex.ofReal_re])
  have hre : ((𝓕⁻ (stdCubeCutoff 3) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) 0).re = ∫ y, g y := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ 𝐞 ⟪y, (0 : EuclideanSpace ℝ (Fin 3))⟫ •
        stdCubeCutoff 3 y) = fun y ↦ (g y : ℂ) := by
      ext y
      simp [g]
    rw [heq]
    simpa using (integral_re (hint.ofReal (𝕜 := ℂ))).symm
  have hge1 : 1 ≤ ∫ y, g y := by
    have hnonneg : ∀ y, 0 ≤ g y := fun y ↦ Finset.prod_nonneg fun i _ ↦ std1DBump.nonneg
    have hcube_meas : MeasurableSet (hypersurfaceCube (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (isClosed_hypersurfaceCube 0 1).measurableSet
    have hset : ∫ y in hypersurfaceCube 0 1, g y ≤ ∫ y, g y :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall hnonneg)
    have hone : Set.EqOn g (fun _ ↦ (1 : ℝ)) (hypersurfaceCube 0 1) := fun y hy ↦ by
      have h1 := stdCubeCutoff_eq_one_of_mem hy
      rw [stdCubeCutoff3_ofReal] at h1
      exact Complex.ofReal_injective h1
    have hvol : volume (hypersurfaceCube (0 : EuclideanSpace ℝ (Fin 3)) 1) = 1 := by
      have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume := by
        simpa using (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm
      have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' hypersurfaceCube 0 1 =
          Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
        ext y
        simp [mem_hypersurfaceCube_iff, abs_le, Pi.le_def, forall_and]
      rw [← hmp.measure_preimage hcube_meas.nullMeasurableSet, hpre,
        show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 ↦ volume) from rfl,
        Measure.pi_pi]
      simp [Real.volume_Icc]
      norm_num
    rw [setIntegral_congr_fun hcube_meas hone, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hvol] at hset
    simpa using hset
  rw [rawSlabCutoff3D_apply, Complex.mul_re, him, mul_zero, sub_zero, hre]
  nlinarith

private lemma exists_slabRadius3Raw :
    ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ r →
      (1 / 2 : ℝ) ≤ (rawSlabCutoff3D x).re := by
  have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (rawSlabCutoff3D x).re) 0 :=
    (Complex.continuous_re.comp rawSlabCutoff3D.continuous).continuousAt
  have hmem : Set.Ioi (1 / 2 : ℝ) ∈ nhds ((rawSlabCutoff3D 0).re) :=
    isOpen_Ioi.mem_nhds (show (1 / 2 : ℝ) < (rawSlabCutoff3D 0).re by
      linarith [one_le_re_rawSlabCutoff3D_zero])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcont hmem)
  refine ⟨r / 2, half_pos hr, fun x hx ↦ ?_⟩
  have hlt : dist x 0 < r := by
    rw [dist_zero_right]
    linarith
  exact (hball hlt).le

private noncomputable def slabRadius3Raw : ℝ :=
  Classical.choose exists_slabRadius3Raw

private lemma slabRadius3Raw_pos : 0 < slabRadius3Raw :=
  (Classical.choose_spec exists_slabRadius3Raw).1

private lemma half_le_re_rawSlabCutoff3D {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ slabRadius3Raw) : (1 / 2 : ℝ) ≤ (rawSlabCutoff3D x).re :=
  (Classical.choose_spec exists_slabRadius3Raw).2 x hx

private noncomputable def slabCutoff3D : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  (2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (scaleCLE (EuclideanSpace ℝ (Fin 3)) slabRadius3Raw_pos.ne') rawSlabCutoff3D

private lemma slabCutoff3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    slabCutoff3D x = 2 * rawSlabCutoff3D (slabRadius3Raw • x) := by
  simp [slabCutoff3D, scaleCLE_apply]

private lemma slabCutoff3D_real_nonneg (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (slabCutoff3D x).re ∧ (slabCutoff3D x).im = 0 := by
  have h := rawSlabCutoff3D_real_nonneg (slabRadius3Raw • x)
  rw [slabCutoff3D_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, add_zero]
  exact ⟨by linarith [h.1], by simp [h.2]⟩

private lemma one_le_re_slabCutoff3D {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    1 ≤ (slabCutoff3D x).re := by
  have hle : ‖slabRadius3Raw • x‖ ≤ slabRadius3Raw := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos slabRadius3Raw_pos]
    nlinarith [slabRadius3Raw_pos]
  have h := half_le_re_rawSlabCutoff3D hle
  rw [slabCutoff3D_apply]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith

/-- Explicit positive Fourier support radius for the 3D Schwartz spatial cutoff. -/
noncomputable def slabFreqRadius3 : ℝ :=
  4 * slabRadius3Raw

/-- The 3D cutoff Fourier support radius `slabFreqRadius3` is strictly positive. -/
theorem slabFreqRadius3_pos : 0 < slabFreqRadius3 := by
  unfold slabFreqRadius3
  linarith [slabRadius3Raw_pos]

private lemma fourier_rawSlabCutoff3D_eq_zero {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : 4 < ‖ξ‖) :
    𝓕 (rawSlabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) ξ = 0 := by
  rw [← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ (SchwartzMap.convolution (.mul ℂ ℂ) (stdCubeCutoff 3) (stdCubeCutoff 3))) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ = 0
  rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.convolution_apply, convolution]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply']
  by_cases ht : 2 < ‖t‖
  · simp [stdCubeCutoff3_eq_zero_of_norm_gt ht]
  · push Not at ht
    have hsub : 2 < ‖ξ - t‖ := by
      have htri : ‖ξ‖ ≤ ‖ξ - t‖ + ‖t‖ := by
        simpa [sub_add_cancel] using norm_add_le (ξ - t) t
      linarith
    simp [stdCubeCutoff3_eq_zero_of_norm_gt hsub]

private lemma fourier_slabCutoff3D_apply (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) ξ =
      (2 : ℂ) * ((slabRadius3Raw⁻¹ ^ 3 : ℝ) : ℂ) *
        𝓕 (rawSlabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (slabRadius3Raw⁻¹ • ξ) := by
  let a : ℝ := slabRadius3Raw
  have ha : 0 < a := slabRadius3Raw_pos
  have hfn : (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun x ↦ (2 : ℂ) * rawSlabCutoff3D (a • x) :=
    funext slabCutoff3D_apply
  rw [hfn, Real.fourier_eq, Real.fourier_eq]
  have hpull : (∫ x : EuclideanSpace ℝ (Fin 3), 𝐞 (-⟪x, ξ⟫) • ((2 : ℂ) * rawSlabCutoff3D (a • x))) =
      (2 : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 3),
        𝐞 (-⟪a • x, a⁻¹ • ξ⟫) • rawSlabCutoff3D (a • x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : ⟪a • x, a⁻¹ • ξ⟫ = ⟪x, ξ⟫ := by
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hpull]
  have hcov := Measure.integral_comp_smul_of_nonneg (μ :=
    (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ 𝐞 (-⟪y, a⁻¹ • ξ⟫) • rawSlabCutoff3D y) a (hR := ha.le)
  rw [hcov, finrank_euclideanSpace_fin]
  simp only [Complex.real_smul, inv_pow]
  ring

private lemma tsupport_fourier_slabCutoff3D_subset :
    tsupport (𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆
      Metric.closedBall 0 slabFreqRadius3 := by
  refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have ha : 0 < slabRadius3Raw := slabRadius3Raw_pos
  rw [slabFreqRadius3] at hgt
  have harg : 4 < ‖slabRadius3Raw⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    rw [lt_inv_mul_iff₀ ha]
    linarith
  exact hξ (by rw [fourier_slabCutoff3D_apply, fourier_rawSlabCutoff3D_eq_zero harg, mul_zero])

end BandLimitedBumps

/-! ### Section 2: Slab Wave Packets and Pointwise / Fourier / $L^2$ / Low-Frequency Bounds -/

section SlabPackets

private noncomputable def slabTerm (v : EuclideanSpace ℝ (Fin 3)) (n : ℤ) (δ : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun x ↦ slabBump1D ((inner ℝ v x - (n : ℝ) * δ) / δ)

private lemma slabTerm_hasTemperateGrowth (v : EuclideanSpace ℝ (Fin 3)) (n : ℤ) {δ : ℝ}
    (hδ : 0 < δ) : (slabTerm v n δ).HasTemperateGrowth := by
  have hlin : Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (δ⁻¹ • innerSL ℝ v) x + (-(n : ℝ))) :=
    (δ⁻¹ • innerSL ℝ v).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
  have heq : slabTerm v n δ = (slabBump1D : ℝ → ℂ) ∘
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (δ⁻¹ • innerSL ℝ v) x + (-(n : ℝ))) := by
    ext x
    simp only [slabTerm, Function.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    congr 1
    field_simp [hδ.ne']
    ring
  rw [heq]
  exact slabBump1D.hasTemperateGrowth.comp hlin

/-- Schwartz slab wave packet in $\mathbb{R}^3$ associated to direction `v`, integer slab indices
`A`, and slab thickness `δ > 0` (vanishing when `δ ≤ 0`). -/
noncomputable def slabPacket (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) (δ : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  if 0 < δ then
    ∑ n ∈ A, SchwartzMap.smulLeftCLM ℂ (slabTerm v n δ) slabCutoff3D
  else 0

/-- The slab wave packet associated to the empty index set vanishes identically. -/
@[simp]
theorem slabPacket_empty (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    slabPacket v ∅ δ = 0 := by
  simp [slabPacket]

/-- The slab wave packet vanishes identically whenever `δ ≤ 0`. -/
@[simp]
theorem slabPacket_of_nonpos (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ : ℝ}
    (hδ : δ ≤ 0) : slabPacket v A δ = 0 := by
  simp [slabPacket, not_lt.mpr hδ]

private lemma slabPacket_apply_of_pos (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ : ℝ}
    (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 3)) :
    slabPacket v A δ x =
      (∑ n ∈ A, slabBump1D ((inner ℝ v x - (n : ℝ) * δ) / δ)) * slabCutoff3D x := by
  rw [slabPacket, ite_eq_left_iff.mpr (fun h ↦ (h hδ).elim), sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (slabTerm_hasTemperateGrowth v n hδ)]
  rfl

private lemma slabPacket_apply_of_nonpos (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ : ℝ}
    (hδ : ¬ 0 < δ) (x : EuclideanSpace ℝ (Fin 3)) :
    slabPacket v A δ x = 0 := by
  simp [slabPacket, hδ]

/-- Every slab wave packet takes nonnegative real values everywhere on $\mathbb{R}^3$. -/
theorem slabPacket_real_nonneg (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (slabPacket v A δ x).re ∧ (slabPacket v A δ x).im = 0 := by
  by_cases hδ : 0 < δ
  · rw [slabPacket_apply_of_pos v A hδ]
    have hχ := slabCutoff3D_real_nonneg x
    have hsum_re : 0 ≤ (∑ n ∈ A, slabBump1D ((inner ℝ v x - (n : ℝ) * δ) / δ)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun n _ ↦ (slabBump1D_real_nonneg _).1
    have hsum_im : (∑ n ∈ A, slabBump1D ((inner ℝ v x - (n : ℝ) * δ) / δ)).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun n _ ↦ (slabBump1D_real_nonneg _).2
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, hsum_im, hχ.2, mul_zero, sub_zero]
      exact mul_nonneg hsum_re hχ.1
    · simp only [Complex.mul_im, hsum_im, hχ.2, mul_zero, zero_mul, add_zero]
  · rw [slabPacket_apply_of_nonpos v A hδ]
    simp

/-- Lower bound `1 ≤ (slabPacket v A δ x).re` on the unit ball inside any `2δ`-thickened slab
from `A`. -/
theorem one_le_re_slabPacket_of_mem {v x : EuclideanSpace ℝ (Fin 3)} {A : Finset ℤ} {δ : ℝ}
    (hδ : 0 < δ) (hx : ‖x‖ ≤ 1) {n : ℤ} (hn : n ∈ A)
    (hdist : |inner ℝ v x - (n : ℝ) * δ| < 2 * δ) :
    1 ≤ (slabPacket v A δ x).re := by
  rw [slabPacket_apply_of_pos v A hδ]
  have hχ_nn := slabCutoff3D_real_nonneg x
  have hχ_ge : 1 ≤ (slabCutoff3D x).re := one_le_re_slabCutoff3D hx
  have hsum_im : (∑ m ∈ A, slabBump1D ((inner ℝ v x - (m : ℝ) * δ) / δ)).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun m _ ↦ (slabBump1D_real_nonneg _).2
  rw [Complex.mul_re, hsum_im, hχ_nn.2, mul_zero, sub_zero, Complex.re_sum]
  have harg : |(inner ℝ v x - (n : ℝ) * δ) / δ| ≤ 2 := by
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    exact hdist.le
  have hterm : 1 ≤ (slabBump1D ((inner ℝ v x - (n : ℝ) * δ) / δ)).re :=
    one_le_re_slabBump1D harg
  have hsum_ge : (slabBump1D ((inner ℝ v x - (n : ℝ) * δ) / δ)).re ≤
      ∑ m ∈ A, (slabBump1D ((inner ℝ v x - (m : ℝ) * δ) / δ)).re :=
    Finset.single_le_sum
      (f := fun m : ℤ ↦ (slabBump1D ((inner ℝ v x - (m : ℝ) * δ) / δ)).re)
      (fun m _ ↦ (slabBump1D_real_nonneg _).1) hn
  nlinarith

private noncomputable def slabProfileTerm1D (n : ℤ) {δ : ℝ} (hδ : 0 < δ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun u : ℝ ↦ u - (n : ℝ) * δ)
    (by fun_prop)
    (Isometry.of_dist_eq fun a b ↦ by simp [Real.dist_eq]).antilipschitzWith
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE ℝ (inv_ne_zero hδ.ne')) slabBump1D)

private lemma slabProfileTerm1D_apply (n : ℤ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    slabProfileTerm1D n hδ u = slabBump1D ((u - (n : ℝ) * δ) / δ) := by
  simp [slabProfileTerm1D, scaleCLE_apply, div_eq_inv_mul, mul_sub]

private noncomputable def slabProfile1D (A : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) : 𝓢(ℝ, ℂ) :=
  ∑ n ∈ A, slabProfileTerm1D n hδ

private lemma slabProfile1D_apply (A : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    slabProfile1D A hδ u = ∑ n ∈ A, slabBump1D ((u - (n : ℝ) * δ) / δ) := by
  rw [slabProfile1D, sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ slabProfileTerm1D_apply n hδ u

private lemma fourier_slabProfileTerm1D_apply (n : ℤ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    𝓕 (slabProfileTerm1D n hδ : ℝ → ℂ) t =
      (δ : ℂ) * 𝐞 (-((n : ℝ) * δ * t)) • 𝓕 (slabBump1D : ℝ → ℂ) (δ * t) := by
  have hfn : (slabProfileTerm1D n hδ : ℝ → ℂ) = fun u ↦ slabBump1D ((u - (n : ℝ) * δ) / δ) :=
    funext (slabProfileTerm1D_apply n hδ)
  rw [hfn, Real.fourier_eq, Real.fourier_eq]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ 𝐞 (-⟪u, t⟫) • slabBump1D ((u - (n : ℝ) * δ) / δ)) ((n : ℝ) * δ)
  rw [← hshift]
  simp_rw [add_sub_cancel_right]
  have hpull : (∫ u : ℝ, 𝐞 (-⟪u + (n : ℝ) * δ, t⟫) • slabBump1D (u / δ)) =
      𝐞 (-((n : ℝ) * δ * t)) •
        ∫ u : ℝ, 𝐞 (-⟪δ⁻¹ * u, δ * t⟫) • slabBump1D (δ⁻¹ * u) := by
    rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [div_eq_inv_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Real.fourierChar_apply, Real.fourierChar_apply,
      Real.fourierChar_apply, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [hδ.ne']
    push_cast
    ring
  rw [hpull]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ 𝐞 (-⟪y, δ * t⟫) • slabBump1D y) δ⁻¹
  rw [hcov, inv_inv, abs_of_pos hδ]
  simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul]
  ring

private lemma fourier_slabProfile1D_eq_zero {A : Finset ℤ} {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : slabFreqRadius1 / δ < |t|) :
    𝓕 (slabProfile1D A hδ : ℝ → ℂ) t = 0 := by
  have hsum : 𝓕 (slabProfile1D A hδ) = ∑ n ∈ A, 𝓕 (slabProfileTerm1D n hδ) := by
    simp [slabProfile1D]
  rw [← SchwartzMap.fourier_coe, hsum, sum_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [SchwartzMap.fourier_coe, fourier_slabProfileTerm1D_apply]
  have hnotmem : δ * t ∉ tsupport (𝓕 (slabBump1D : ℝ → ℂ)) := by
    intro hmem
    have hle := tsupport_fourier_slabBump1D_subset hmem
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hδ] at hle
    have : |t| ≤ slabFreqRadius1 / δ := (le_div_iff₀' hδ).mpr hle
    linarith
  have h0 : 𝓕 (slabBump1D : ℝ → ℂ) (δ * t) = 0 := image_eq_zero_of_notMem_tsupport hnotmem
  simp [h0]

private lemma fourier_slabPacket_eq_integral (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (slabPacket v A δ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ =
      ∫ t : ℝ, 𝓕 (slabProfile1D A hδ : ℝ → ℂ) t *
        𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v) := by
  let g : 𝓢(ℝ, ℂ) := slabProfile1D A hδ
  have hfg : ∀ u : ℝ, g u = ∫ t : ℝ, 𝐞 (u * t) • 𝓕 (g : ℝ → ℂ) t := fun u ↦ by
    have hinv : (𝓕⁻ (𝓕 g) : 𝓢(ℝ, ℂ)) u = g u := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [SchwartzMap.fourier_coe]
    simp [RCLike.inner_apply, conj_trivial]
  have hfn : (slabPacket v A δ : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun x ↦ g (inner ℝ v x) * slabCutoff3D x := by
    ext x
    rw [slabPacket_apply_of_pos v A hδ, slabProfile1D_apply]
  rw [hfn, Real.fourier_eq]
  have hstep1 :
      (∫ x : EuclideanSpace ℝ (Fin 3), 𝐞 (-⟪x, ξ⟫) • (g (inner ℝ v x) * slabCutoff3D x)) =
      ∫ x : EuclideanSpace ℝ (Fin 3), ∫ t : ℝ,
        𝐞 (-⟪x, ξ⟫) • (𝐞 (inner ℝ v x * t) • 𝓕 (g : ℝ → ℂ) t * slabCutoff3D x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hfg (inner ℝ v x), ← integral_mul_const, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    simp only [Circle.smul_def, smul_eq_mul]
  rw [hstep1]
  have hint_prod : Integrable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      𝐞 (-⟪x, ξ⟫) • (𝐞 (inner ℝ v x * t) • 𝓕 (g : ℝ → ℂ) t * slabCutoff3D x))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
          𝐞 (-⟪x, ξ⟫) • (𝐞 (inner ℝ v x * t) • 𝓕 (g : ℝ → ℂ) t * slabCutoff3D x))
        (volume.prod volume) := by
      have hcont : Continuous (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
          𝐞 (-⟪x, ξ⟫) • (𝐞 (inner ℝ v x * t) • 𝓕 (g : ℝ → ℂ) t * slabCutoff3D x)) := by
        have hfg_cont : Continuous (𝓕 (g : ℝ → ℂ)) := by
          simpa only [← SchwartzMap.fourier_coe] using (𝓕 g).continuous
        fun_prop
      exact hcont.aestronglyMeasurable
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ‖slabCutoff3D p.1‖ * ‖𝓕 (g : ℝ → ℂ) p.2‖) (volume.prod volume) := by
      have hg_int : Integrable (fun t : ℝ ↦ ‖𝓕 (g : ℝ → ℂ) t‖) volume := by
        simpa only [← SchwartzMap.fourier_coe] using (𝓕 g).integrable.norm
      exact slabCutoff3D.integrable.norm.mul_prod hg_int
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, Circle.norm_smul, norm_mul]
    rw [mul_comm]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  conv_rhs => rw [Real.fourier_eq (f := (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ))]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have hexp : Complex.exp (↑(2 * π * -⟪x, ξ⟫) * I) *
      Complex.exp (↑(2 * π * (⟪v, x⟫ * t)) * I) =
      Complex.exp (↑(2 * π * -⟪x, ξ - t • v⟫) * I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_right, inner_smul_right, real_inner_comm x v]
    push_cast
    ring
  calc Complex.exp (↑(2 * π * -⟪x, ξ⟫) * I) *
        (Complex.exp (↑(2 * π * (⟪v, x⟫ * t)) * I) * 𝓕 (g : ℝ → ℂ) t * slabCutoff3D x)
      = 𝓕 (g : ℝ → ℂ) t * ((Complex.exp (↑(2 * π * -⟪x, ξ⟫) * I) *
          Complex.exp (↑(2 * π * (⟪v, x⟫ * t)) * I)) * slabCutoff3D x) := by ring
    _ = 𝓕 (g : ℝ → ℂ) t * (Complex.exp (↑(2 * π * -⟪x, ξ - t • v⟫) * I) * slabCutoff3D x) := by
        rw [hexp]

/-- The Fourier support of `slabPacket v A δ` lies inside the `slabFreqRadius3`-neighborhood of
the dual line segment `{t • v | |t| ≤ slabFreqRadius1 / δ}`. -/
theorem tsupport_fourier_slabPacket_subset {v : EuclideanSpace ℝ (Fin 3)} {A : Finset ℤ} {δ : ℝ}
    (hδ : 0 < δ) :
    tsupport (𝓕 (slabPacket v A δ : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆
      {ξ | ∃ t : ℝ, |t| ≤ slabFreqRadius1 / δ ∧ ‖ξ - t • v‖ ≤ slabFreqRadius3} := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {ξ | ∃ t : ℝ, |t| ≤ slabFreqRadius1 / δ ∧ ‖ξ - t • v‖ ≤ slabFreqRadius3}
  have hclosed : IsClosed S := by
    have hcomp : IsCompact (Set.Icc (-(slabFreqRadius1 / δ)) (slabFreqRadius1 / δ) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) slabFreqRadius3) :=
      isCompact_Icc.prod (isCompact_closedBall 0 slabFreqRadius3)
    have himg : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1 • v + p.2) ''
        (Set.Icc (-(slabFreqRadius1 / δ)) (slabFreqRadius1 / δ) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) slabFreqRadius3) = S := by
      ext ξ
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall,
        dist_zero_right, Prod.exists, S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, w, ⟨ht, hw⟩, rfl⟩
        exact ⟨t, abs_le.mpr ht, by simpa using hw⟩
      · rintro ⟨t, ht, hξ⟩
        exact ⟨t, ξ - t • v, ⟨abs_le.mp ht, hξ⟩, by abel⟩
    rw [← himg]
    exact (hcomp.image (by fun_prop)).isClosed
  refine closure_minimal (fun ξ hξ ↦ ?_) hclosed
  rw [Function.mem_support] at hξ
  by_contra hnot
  apply hξ
  rw [fourier_slabPacket_eq_integral v A hδ ξ]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : |t| ≤ slabFreqRadius1 / δ
  · have hnorm : ¬ ‖ξ - t • v‖ ≤ slabFreqRadius3 := fun hle ↦ hnot ⟨t, ht, hle⟩
    have hnotmem : ξ - t • v ∉ tsupport (𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ)) :=
      fun hm ↦ hnorm (by simpa [Metric.mem_closedBall, dist_zero_right] using
        tsupport_fourier_slabCutoff3D_subset hm)
    simp [image_eq_zero_of_notMem_tsupport hnotmem]
  · push Not at ht
    simp [fourier_slabProfile1D_eq_zero hδ ht]

private lemma exists_slabBump1D_quadratic_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖slabBump1D u‖ ≤ C / (1 + |u|) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := slabBump1D.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := slabBump1D.decay' 2 0
  refine ⟨max 1 (4 * (max C₀ C₂)), by positivity, fun u ↦ ?_⟩
  have h0 : ‖slabBump1D u‖ ≤ max C₀ C₂ := by
    have := hC₀ u
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have h2 : |u| ^ 2 * ‖slabBump1D u‖ ≤ max C₀ C₂ := by
    have := hC₂ u
    simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  have hpos : 0 < (1 + |u|) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have hsq : (1 + |u|) ^ 2 ≤ 2 * (1 + |u| ^ 2) := by nlinarith [sq_nonneg (1 - |u|)]
  have hnn : 0 ≤ max C₀ C₂ := (norm_nonneg _).trans h0
  calc ‖slabBump1D u‖ * (1 + |u|) ^ 2
      ≤ ‖slabBump1D u‖ * (2 * (1 + |u| ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    _ = 2 * (‖slabBump1D u‖ + |u| ^ 2 * ‖slabBump1D u‖) := by ring
    _ ≤ 2 * (max C₀ C₂ + max C₀ C₂) := by linarith
    _ = 4 * max C₀ C₂ := by ring
    _ ≤ max 1 (4 * max C₀ C₂) := le_max_right _ _

private lemma exists_slabProfile1D_sup_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) {δ : ℝ}, 0 < δ → ∀ u : ℝ,
      ‖∑ n ∈ A, slabBump1D ((u - (n : ℝ) * δ) / δ)‖ ≤ C := by
  obtain ⟨Cη, hCη, hdec⟩ := exists_slabBump1D_quadratic_decay
  have hsum_nat : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) := by
    simp
  have hsum_int : Summable (fun m : ℤ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_nat, ?_⟩
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hsum_nat
  let S : ℝ := 1 + ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2)
  have hS_pos : 0 < S := by
    have hnn : 0 ≤ ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2) := tsum_nonneg fun m ↦ by positivity
    linarith
  refine ⟨Cη * S, mul_pos hCη hS_pos, fun A {δ} hδ u ↦ ?_⟩
  let y : ℝ := u / δ
  let k : ℤ := ⌊y⌋
  have hk0 : 0 ≤ y - (k : ℝ) := sub_nonneg.mpr (Int.floor_le y)
  have hk1 : y - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
  let B : Finset ℤ := A.image (fun n ↦ n - k)
  calc ‖∑ n ∈ A, slabBump1D ((u - (n : ℝ) * δ) / δ)‖
      ≤ ∑ n ∈ A, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ A, Cη / (1 + |(u - (n : ℝ) * δ) / δ|) ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ hdec _
    _ = Cη * ∑ n ∈ A, 1 / (1 + |y - (n : ℝ)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have harg : (u - (n : ℝ) * δ) / δ = y - (n : ℝ) := by
          simp only [y]; field_simp [hδ.ne']
        rw [harg, div_eq_mul_one_div]
    _ ≤ Cη * S := by
        refine mul_le_mul_of_nonneg_left ?_ hCη.le
        have hshift : ∑ n ∈ A, (1 : ℝ) / (1 + |y - (n : ℝ)|) ^ 2 =
            ∑ m ∈ B, (1 : ℝ) / (1 + |y - ((k + m : ℤ) : ℝ)|) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have heq : y - (n : ℝ) = y - ((k + (n - k) : ℤ) : ℝ) := by push_cast; ring
          rw [heq]
        rw [hshift]
        have hpt : ∀ m : ℤ,
            (1 : ℝ) / (1 + |y - ((k + m : ℤ) : ℝ)|) ^ 2 ≤
              (if m = 0 then (1 : ℝ) else 0) + (1 : ℝ) / ((m : ℝ) ^ 2) := fun m ↦ by
          by_cases hm : m = 0
          · subst hm
            have h1 : (1 : ℝ) ≤ (1 + |y - (k : ℝ)|) ^ 2 := by
              nlinarith [abs_nonneg (y - (k : ℝ))]
            have hdiv : (1 : ℝ) / (1 + |y - (k : ℝ)|) ^ 2 ≤ 1 :=
              div_le_one_of_le₀ h1 (by positivity)
            simpa [one_div] using hdiv
          · simp only [hm, ↓reduceIte, zero_add]
            have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
            have hge : |(m : ℝ)| ≤ 1 + |y - ((k + m : ℤ) : ℝ)| := by
              have htri : |(m : ℝ)| ≤ |y - (k : ℝ)| + |y - ((k + m : ℤ) : ℝ)| := by
                have hdiff : (m : ℝ) = (y - (k : ℝ)) - (y - ((k + m : ℤ) : ℝ)) := by
                  push_cast; ring
                rw [hdiff]
                exact abs_sub _ _
              rw [abs_of_nonneg hk0] at htri
              linarith
            have hsq : (m : ℝ) ^ 2 ≤ (1 + |y - ((k + m : ℤ) : ℝ)|) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hge 2
            exact one_div_le_one_div_of_le hm_pos hsq
        calc ∑ m ∈ B, (1 : ℝ) / (1 + |y - ((k + m : ℤ) : ℝ)|) ^ 2
            ≤ ∑ m ∈ B, ((if m = 0 then (1 : ℝ) else 0) + (1 : ℝ) / ((m : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun m _ ↦ hpt m
          _ = (∑ m ∈ B, if m = 0 then (1 : ℝ) else 0) + ∑ m ∈ B, (1 : ℝ) / ((m : ℝ) ^ 2) :=
              Finset.sum_add_distrib
          _ ≤ 1 + ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2) := by
              gcongr
              · by_cases h0 : (0 : ℤ) ∈ B <;> simp [h0]
              · exact hsum_int.sum_le_tsum B (fun m _ ↦ by positivity)

/-- Uniform $L^\infty$ bound for `slabPacket v A δ` independent of `v`, `A`, and `δ > 0`. -/
theorem exists_norm_slabPacket_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ : ℝ}, 0 < δ →
      ∀ x, ‖slabPacket v A δ x‖ ≤ C := by
  obtain ⟨C₁, hC₁, hsup⟩ := exists_slabProfile1D_sup_bound
  obtain ⟨C₃, hC₃⟩ := slabCutoff3D.decay' 0 0
  let M₃ : ℝ := max 1 C₃
  have hM₃ : 0 < M₃ := by positivity
  refine ⟨C₁ * M₃, mul_pos hC₁ hM₃, fun v A {δ} hδ x ↦ ?_⟩
  rw [slabPacket_apply_of_pos v A hδ, norm_mul]
  have hχ : ‖slabCutoff3D x‖ ≤ M₃ := by
    have := hC₃ x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  exact mul_le_mul (hsup A hδ _) hχ (norm_nonneg _) hC₁.le

private lemma exists_slabCutoff3D_quadratic_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin 3), ‖slabCutoff3D z‖ ≤ C / (1 + ‖z‖) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := slabCutoff3D.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := slabCutoff3D.decay' 2 0
  refine ⟨max 1 (4 * max C₀ C₂), by positivity, fun z ↦ ?_⟩
  have h0 : ‖slabCutoff3D z‖ ≤ max C₀ C₂ := by
    have := hC₀ z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have h2 : ‖z‖ ^ 2 * ‖slabCutoff3D z‖ ≤ max C₀ C₂ := by
    have := hC₂ z
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  have hpos : 0 < (1 + ‖z‖) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have hsq : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖z‖)]
  calc ‖slabCutoff3D z‖ * (1 + ‖z‖) ^ 2
      ≤ ‖slabCutoff3D z‖ * (2 * (1 + ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    _ = 2 * (‖slabCutoff3D z‖ + ‖z‖ ^ 2 * ‖slabCutoff3D z‖) := by ring
    _ ≤ 2 * (max C₀ C₂ + max C₀ C₂) := by linarith
    _ = 4 * max C₀ C₂ := by ring
    _ ≤ max 1 (4 * max C₀ C₂) := le_max_right _ _

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2) := by
    refine Continuous.div continuous_const ?_ (fun t ↦ by positivity)
    fun_prop
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2) (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2) (Set.Ioi 1) volume := by
    have hp : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ))) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hp.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / (1 + |t|) ^ 2),
      Real.rpow_neg (by linarith), Real.rpow_two, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [abs_of_pos (by linarith)]
    nlinarith
  have h3 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2) (Set.Iio (-1)) volume := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
      ext t; simp [lt_neg]
    have hneg : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (1 + |-t|) ^ 2) (Set.Iio (-1)) volume := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr h2
    exact hneg.congr_fun (fun t _ ↦ by simp [abs_neg]) measurableSet_Iio
  have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hlt : t < -1
    · exact Or.inl (Or.inl hlt)
    · by_cases hle : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, hle⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← hunion]
  exact (h3.union h1).union h2

private lemma integral_slabProfile1D_norm_le (A : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ≤
      ((A.card : ℝ) * δ) * ∫ t : ℝ, ‖slabBump1D t‖ := by
  have hint_term : ∀ n ∈ A, Integrable (fun u : ℝ ↦ ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖) volume :=
    fun n _ ↦ by
      have := ((slabProfileTerm1D n hδ).integrable (μ := volume)).norm
      exact this.congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [slabProfileTerm1D_apply])
  have hint_sum : ∀ S : Finset ℤ,
      (∀ n ∈ S, Integrable (fun u : ℝ ↦ ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖) volume) →
      Integrable (fun u : ℝ ↦ ∑ n ∈ S, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖) volume ∧
        ∫ u : ℝ, (∑ n ∈ S, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖) =
          ∑ n ∈ S, ∫ u : ℝ, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖ := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)
      have hfn : (fun u : ℝ ↦ ∑ n ∈ insert a s, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖) =
          fun u : ℝ ↦ ‖slabBump1D ((u - (a : ℝ) * δ) / δ)‖ +
            ∑ n ∈ s, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖ := by
        ext u; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩
  obtain ⟨hsum_int, hsum_eq⟩ := hint_sum A hint_term
  have hpt : ∀ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ≤
      ∑ n ∈ A, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖ := fun u ↦ by
    rw [slabProfile1D_apply]
    exact norm_sum_le _ _
  calc ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖
      ≤ ∫ u : ℝ, ∑ n ∈ A, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖ :=
        integral_mono ((slabProfile1D A hδ).integrable (μ := volume)).norm hsum_int hpt
    _ = ∑ n ∈ A, ∫ u : ℝ, ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖ := hsum_eq
    _ = ∑ _n ∈ A, (δ * ∫ t : ℝ, ‖slabBump1D t‖) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun u : ℝ ↦ ‖slabBump1D ((u - (n : ℝ) * δ) / δ)‖) ((n : ℝ) * δ)
        rw [← hshift]
        simp_rw [add_sub_cancel_right, div_eq_inv_mul]
        have hcov := Measure.integral_comp_mul_left (fun t : ℝ ↦ ‖slabBump1D t‖) δ⁻¹
        rw [hcov, inv_inv, abs_of_pos hδ, smul_eq_mul]
    _ = ((A.card : ℝ) * δ) * ∫ t : ℝ, ‖slabBump1D t‖ := by
        simp [mul_assoc]

/-- $L^2$ norm estimate for `slabPacket v A δ` along any unit direction `v`. -/
theorem exists_eLpNorm_two_slabPacket_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : EuclideanSpace ℝ (Fin 3)}, ‖v‖ = 1 →
      ∀ (A : Finset ℤ) {δ : ℝ}, 0 < δ →
        eLpNorm (slabPacket v A δ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ≤
          ENNReal.ofReal (C * Real.sqrt ((A.card : ℝ) * δ)) := by
  obtain ⟨C_sup, hC_sup, hsup⟩ := exists_slabProfile1D_sup_bound
  obtain ⟨C_χ, hC_χ, hdecχ⟩ := exists_slabCutoff3D_quadratic_decay
  let I₁ : ℝ := ∫ t : ℝ, (1 : ℝ) / (1 + |t|) ^ 2
  have hI₁_nonneg : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  let Jη : ℝ := ∫ t : ℝ, ‖slabBump1D t‖
  have hJη_nonneg : 0 ≤ Jη := integral_nonneg fun _ ↦ norm_nonneg _
  let K : ℝ := C_χ ^ 2 * I₁ ^ 2 * C_sup * Jη
  have hK_nonneg : 0 ≤ K := by positivity
  let C : ℝ := Real.sqrt (max 1 K)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun {v} hv A {δ} hδ ↦ ?_⟩
  -- Build a linear isometry U sending e₀ ↦ v via orthonormal basis extension.
  have horth : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict
      (fun _ : Fin 3 ↦ v)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({(0 : Fin 3)} : Set (Fin 3))) = ⟨j, hj⟩ :=
      Subtype.ext (hi.trans hj.symm)
    simp [hij, hv]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by
    simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = v := hb 0 (Set.mem_singleton 0)
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := b.repr.symm
  have hinnerU : ∀ y : EuclideanSpace ℝ (Fin 3), inner ℝ v (U y) = y 0 := fun y ↦ by
    have h1 : v = U (EuclideanSpace.single 0 1) := by
      simp [U, hb0]
    rw [h1, U.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  -- Change of variables x = U y, then split ℝ³ = ℝ × ℝ².
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖slabPacket v A δ x‖ ^ 2) volume :=
    (((slabPacket v A δ).memLp 2 (by norm_num) volume).integrable_norm_rpow
      (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hU_mp : MeasurePreserving U.toHomeomorph.toMeasurableEquiv volume volume :=
    U.measurePreserving
  have hcovU : ∫ x : EuclideanSpace ℝ (Fin 3), ‖slabPacket v A δ x‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin 3),
        ‖(slabProfile1D A hδ : ℝ → ℂ) (y 0)‖ ^ 2 * ‖slabCutoff3D (U y)‖ ^ 2 := by
    rw [← hU_mp.integral_comp' (g := fun x ↦ ‖slabPacket v A δ x‖ ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    change ‖slabPacket v A δ (U y)‖ ^ 2 =
      ‖(slabProfile1D A hδ : ℝ → ℂ) (y 0)‖ ^ 2 * ‖slabCutoff3D (U y)‖ ^ 2
    rw [slabPacket_apply_of_pos v A hδ, hinnerU y, slabProfile1D_apply, norm_mul, mul_pow]
  -- Pull back to ℝ × (Fin 2 → ℝ) via volume-preserving equivalences.
  let e₁ : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e₂ : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := e₂.trans e₁
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm.comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have he0 : ∀ (u : ℝ) (w : Fin 2 → ℝ), e (u, w) 0 = u := fun u w ↦ by
    simp [e, e₁, e₂]
  have he_bound : ∀ (u : ℝ) (w : Fin 2 → ℝ),
      ‖slabCutoff3D (U (e (u, w)))‖ ^ 2 ≤
        C_χ ^ 2 * ((1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2)) := fun u w ↦ by
    have hnormU : ‖U (e (u, w))‖ = ‖e (u, w)‖ := U.norm_map _
    have hw0 : |w 0| ≤ ‖e (u, w)‖ := by
      have hcoord : e (u, w) 1 = w 0 := by simp [e, e₁, e₂]
      rw [← hcoord]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e (u, w)) 1
    have hw1 : |w 1| ≤ ‖e (u, w)‖ := by
      have hcoord : e (u, w) 2 = w 1 := rfl
      rw [← hcoord]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e (u, w)) 2
    have hprod_le : (1 + |w 0|) * (1 + |w 1|) ≤ (1 + ‖U (e (u, w))‖) ^ 2 := by
      rw [hnormU]
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), norm_nonneg (e (u, w))]
    have hsq_le : (1 + |w 0|) ^ 2 * (1 + |w 1|) ^ 2 ≤ (1 + ‖U (e (u, w))‖) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hprod_le 2
      simpa [mul_pow, ← pow_mul] using h1
    have hdec := hdecχ (U (e (u, w)))
    have hdec_sq : ‖slabCutoff3D (U (e (u, w)))‖ ^ 2 ≤ C_χ ^ 2 / (1 + ‖U (e (u, w))‖) ^ 4 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdec 2
      simpa [div_pow, ← pow_mul] using h1
    refine hdec_sq.trans ?_
    have hrhs : C_χ ^ 2 * ((1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2)) =
        C_χ ^ 2 / ((1 + |w 0|) ^ 2 * (1 + |w 1|) ^ 2) := by
      rw [one_div_mul_one_div, mul_one_div]
    rw [hrhs]
    exact div_le_div_of_nonneg_left (sq_nonneg C_χ) (by positivity) hsq_le
  -- Integrate the product majorant on ℝ × (Fin 2 → ℝ).
  let f_dom : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦
    (C_χ ^ 2 * ‖(slabProfile1D A hδ : ℝ → ℂ) p.1‖ ^ 2) *
      ((1 : ℝ) / (1 + |p.2 0|) ^ 2 * ((1 : ℝ) / (1 + |p.2 1|) ^ 2))
  have hint_g2 : Integrable (fun u : ℝ ↦ ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2) volume :=
    (((slabProfile1D A hδ).memLp 2 (by norm_num) volume).integrable_norm_rpow
      (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun u ↦ by simp)
  have hint_w : Integrable (fun w : Fin 2 → ℝ ↦
      (1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2)) volume := by
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have he2 : MeasurePreserving e2 volume (volume.prod volume) :=
      volume_preserving_finTwoArrow ℝ
    have hprod : Integrable (fun q : ℝ × ℝ ↦
        (1 : ℝ) / (1 + |q.1|) ^ 2 * ((1 : ℝ) / (1 + |q.2|) ^ 2)) (volume.prod volume) :=
      integrable_inv_one_add_abs_sq.mul_prod integrable_inv_one_add_abs_sq
    exact (he2.integrable_comp_emb e2.measurableEmbedding).mpr hprod
  have hint_w_eq : ∫ w : Fin 2 → ℝ,
      (1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2) = I₁ ^ 2 := by
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have he2 : MeasurePreserving e2 volume (volume.prod volume) :=
      volume_preserving_finTwoArrow ℝ
    have hcomp := he2.integral_comp' (g := fun q : ℝ × ℝ ↦
      (1 : ℝ) / (1 + |q.1|) ^ 2 * ((1 : ℝ) / (1 + |q.2|) ^ 2))
    refine hcomp.trans ?_
    rw [integral_prod_mul (f := fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2)
      (g := fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) ^ 2), sq]
  have hdom_int : Integrable f_dom (volume.prod volume) :=
    (hint_g2.const_mul (C_χ ^ 2)).mul_prod hint_w
  have hint_pull : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦
      ‖(slabProfile1D A hδ : ℝ → ℂ) (e p 0)‖ ^ 2 * ‖slabCutoff3D (U (e p))‖ ^ 2)
      (volume.prod volume) := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ‖(slabProfile1D A hδ : ℝ → ℂ) (y 0)‖ ^ 2 * ‖slabCutoff3D (U y)‖ ^ 2) volume := by
      have hU_int := (hU_mp.integrable_comp_emb U.toHomeomorph.measurableEmbedding).mpr hint_sq
      refine hU_int.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]
      change ‖slabPacket v A δ (U y)‖ ^ 2 =
        ‖(slabProfile1D A hδ : ℝ → ℂ) (y 0)‖ ^ 2 * ‖slabCutoff3D (U y)‖ ^ 2
      rw [slabPacket_apply_of_pos v A hδ, hinnerU y, slabProfile1D_apply, norm_mul, mul_pow]
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr h1
  have hint_sq_le : ∫ x : EuclideanSpace ℝ (Fin 3), ‖slabPacket v A δ x‖ ^ 2 ≤
      C ^ 2 * ((A.card : ℝ) * δ) := by
    have hstep : ∫ x : EuclideanSpace ℝ (Fin 3), ‖slabPacket v A δ x‖ ^ 2 ≤
        C_χ ^ 2 * I₁ ^ 2 * ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2 := by
      rw [hcovU, ← he_mp.integral_comp']
      calc ∫ p : ℝ × (Fin 2 → ℝ),
            ‖(slabProfile1D A hδ : ℝ → ℂ) (e p 0)‖ ^ 2 * ‖slabCutoff3D (U (e p))‖ ^ 2
          ≤ ∫ p : ℝ × (Fin 2 → ℝ), f_dom p := by
            refine integral_mono hint_pull hdom_int fun ⟨u, w⟩ ↦ ?_
            simp only [f_dom, he0]
            calc ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2 * ‖slabCutoff3D (U (e (u, w)))‖ ^ 2
                ≤ ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2 *
                    (C_χ ^ 2 * ((1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2))) :=
                  mul_le_mul_of_nonneg_left (he_bound u w) (sq_nonneg _)
              _ = (C_χ ^ 2 * ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2) *
                    ((1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2)) := by ring
        _ = (∫ u : ℝ, C_χ ^ 2 * ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2) * I₁ ^ 2 := by
            dsimp only [f_dom]
            rw [Measure.volume_eq_prod,
              integral_prod_mul (f := fun u : ℝ ↦ C_χ ^ 2 * ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2)
                (g := fun w : Fin 2 → ℝ ↦
                  (1 : ℝ) / (1 + |w 0|) ^ 2 * ((1 : ℝ) / (1 + |w 1|) ^ 2)),
              hint_w_eq]
        _ = C_χ ^ 2 * I₁ ^ 2 * ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2 := by
            rw [integral_const_mul]; ring
    have hg2_le : ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2 ≤
        C_sup * (((A.card : ℝ) * δ) * Jη) := by
      calc ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ ^ 2
          ≤ ∫ u : ℝ, C_sup * ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ := by
            refine integral_mono hint_g2
              (((slabProfile1D A hδ).integrable (μ := volume)).norm.const_mul C_sup)
              fun u ↦ ?_
            rw [sq]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [slabProfile1D_apply]
            exact hsup A hδ u
        _ = C_sup * ∫ u : ℝ, ‖(slabProfile1D A hδ : ℝ → ℂ) u‖ := integral_const_mul _ _
        _ ≤ C_sup * (((A.card : ℝ) * δ) * Jη) :=
            mul_le_mul_of_nonneg_left (integral_slabProfile1D_norm_le A hδ) hC_sup.le
    calc ∫ x : EuclideanSpace ℝ (Fin 3), ‖slabPacket v A δ x‖ ^ 2
        ≤ C_χ ^ 2 * I₁ ^ 2 * (C_sup * (((A.card : ℝ) * δ) * Jη)) :=
          hstep.trans (mul_le_mul_of_nonneg_left hg2_le (by positivity))
      _ = K * ((A.card : ℝ) * δ) := by simp only [K]; ring
      _ ≤ max 1 K * ((A.card : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity)
      _ = C ^ 2 * ((A.card : ℝ) * δ) := by
          rw [show C ^ 2 = max 1 K from Real.sq_sqrt (by positivity)]
  -- Convert the L² integral bound into an eLpNorm bound.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)]
  · simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖slabPacket v A δ x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), ‖slabPacket v A δ x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _),
        ← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      congr 1
      ext
      simp
    rw [hlint]
    calc ENNReal.ofReal (∫ x, ‖slabPacket v A δ x‖ ^ 2) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (C ^ 2 * ((A.card : ℝ) * δ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_sq_le) (by norm_num)
      _ = ENNReal.ofReal ((C ^ 2 * ((A.card : ℝ) * δ)) ^ (1 / (2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = ENNReal.ofReal (C * Real.sqrt ((A.card : ℝ) * δ)) := by
          congr 1
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le]
  · exact (slabPacket v A δ).continuous.aestronglyMeasurable

/-- Low-frequency $L^\infty$ estimate for a Fourier multiplier `ψ` supported in `closedBall 0 (2*R)`
applied to `slabPacket v A δ`. -/
theorem exists_norm_schwartzFreqMult_slabPacket_low_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : EuclideanSpace ℝ (Fin 3)}, ‖v‖ = 1 →
      ∀ (A : Finset ℤ) {δ R M : ℝ}, 0 < δ → 1 ≤ R → 0 ≤ M →
      ∀ (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
        (∀ ξ ∈ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℂ), ‖ξ‖ ≤ 2 * R) →
        (∀ ξ, ‖ψ ξ‖ ≤ M) →
        ∀ x, ‖schwartzFreqMult ψ (slabPacket v A δ) x‖ ≤
          C * M * R * ((A.card : ℝ) * δ) := by
  let Jη : ℝ := ∫ t : ℝ, ‖slabBump1D t‖
  let Jχ : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin 3),
    ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖
  have hJη_nn : 0 ≤ Jη := integral_nonneg fun _ ↦ norm_nonneg _
  have hJχ_nn : 0 ≤ Jχ := integral_nonneg fun _ ↦ norm_nonneg _
  let C₀ : ℝ := 2 * (slabFreqRadius3 + 2) * Jη * Jχ
  let C : ℝ := max 1 C₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {v} hv A {δ R M} hδ hR hM ψ hsupp hMψ x ↦ ?_⟩
  let f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := slabPacket v A δ
  let g : 𝓢(ℝ, ℂ) := slabProfile1D A hδ
  let L : ℝ := (slabFreqRadius3 + 2) * R
  have hL_pos : 0 < L := by
    have := slabFreqRadius3_pos
    positivity
  -- Step 1: Fourier inversion for schwartzFreqMult ψ f.
  have hinv : schwartzFreqMult ψ f x =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), 𝐞 ⟪x, ξ⟫ • (ψ ξ * 𝓕 (f : EuclideanSpace ℝ (Fin 3) →
        ℂ) ξ) := by
    have h1 : (𝓕⁻ (𝓕 (schwartzFreqMult ψ f)) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x =
        schwartzFreqMult ψ f x := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [real_inner_comm ξ x, ← SchwartzMap.fourier_coe, fourier_schwartzFreqMult_apply]
  -- Step 2: Uniform bound on ‖𝓕 g t‖ via L¹ norm of g.
  have hFg_le : ∀ t : ℝ, ‖𝓕 (g : ℝ → ℂ) t‖ ≤ ((A.card : ℝ) * δ) * Jη := fun t ↦ by
    rw [Real.fourier_eq]
    calc ‖∫ u : ℝ, 𝐞 (-⟪u, t⟫) • g u‖
        ≤ ∫ u : ℝ, ‖𝐞 (-⟪u, t⟫) • g u‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, ‖g u‖ := by simp [Circle.norm_smul]
      _ ≤ ((A.card : ℝ) * δ) * Jη := integral_slabProfile1D_norm_le A hδ
  -- Step 3: Pointwise bound on ‖ψ ξ * 𝓕 f ξ‖ via restricted integral over t ∈ [-L, L].
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖𝐞 ⟪x, ξ⟫ • (ψ ξ * 𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)‖ ≤
        (M * (((A.card : ℝ) * δ) * Jη)) *
          ∫ t in Set.Icc (-L) L, ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ := by
    intro ξ
    rw [Circle.norm_smul, norm_mul]
    by_cases hmem : ξ ∈ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    · have hξR : ‖ξ‖ ≤ 2 * R := hsupp ξ hmem
      have hFf_le : ‖𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ≤
          (((A.card : ℝ) * δ) * Jη) *
            ∫ t in Set.Icc (-L) L,
              ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ := by
        rw [fourier_slabPacket_eq_integral v A hδ ξ]
        have hrestrict : (∫ t : ℝ, 𝓕 (g : ℝ → ℂ) t *
              𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)) =
            ∫ t in Set.Icc (-L) L, 𝓕 (g : ℝ → ℂ) t *
              𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v) := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
          rw [Set.mem_Icc, ← abs_le, not_le] at ht
          have hfar : slabFreqRadius3 < ‖ξ - t • v‖ := by
            have htv : |t| = ‖t • v‖ := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
            have htri : ‖t • v‖ ≤ ‖ξ - t • v‖ + ‖ξ‖ := by
              have : t • v = -(ξ - t • v) + ξ := by abel
              calc ‖t • v‖ = ‖-(ξ - t • v) + ξ‖ := congrArg norm this
                _ ≤ ‖-(ξ - t • v)‖ + ‖ξ‖ := norm_add_le _ _
                _ = ‖ξ - t • v‖ + ‖ξ‖ := by rw [norm_neg]
            have hLR : slabFreqRadius3 + 2 * R ≤ L := by
              simp only [L]
              nlinarith [slabFreqRadius3_pos]
            linarith
          have hnotmem : ξ - t • v ∉ tsupport (𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ)) :=
            fun hm ↦ not_le.mpr hfar (by simpa [Metric.mem_closedBall, dist_zero_right] using
              tsupport_fourier_slabCutoff3D_subset hm)
          simp [image_eq_zero_of_notMem_tsupport hnotmem]
        rw [hrestrict, ← integral_const_mul]
        have hint_dom : IntegrableOn (fun t : ℝ ↦
            ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖)
            (Set.Icc (-L) L) volume := by
          have hcont : Continuous (fun t : ℝ ↦
              ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖) := by
            have hFχ : Continuous (𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ)) := by
              simpa only [← SchwartzMap.fourier_coe] using (𝓕 slabCutoff3D).continuous
            fun_prop
          exact hcont.continuousOn.integrableOn_Icc
        calc ‖∫ t in Set.Icc (-L) L, 𝓕 (g : ℝ → ℂ) t *
              𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖
            ≤ ∫ t in Set.Icc (-L) L,
                ‖𝓕 (g : ℝ → ℂ) t * 𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t in Set.Icc (-L) L,
                (((A.card : ℝ) * δ) * Jη) *
                  ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hint_dom.const_mul _) (Filter.Eventually.of_forall fun t ↦ ?_)
              dsimp only
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hFg_le t) (norm_nonneg _)
      calc ‖ψ ξ‖ * ‖𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖
          ≤ M * ((((A.card : ℝ) * δ) * Jη) *
              ∫ t in Set.Icc (-L) L,
                ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖) :=
            mul_le_mul (hMψ ξ) hFf_le (norm_nonneg _) hM
        _ = (M * (((A.card : ℝ) * δ) * Jη)) *
              ∫ t in Set.Icc (-L) L,
                ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ := by ring
    · have h0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hmem
      rw [h0, norm_zero, zero_mul]
      refine mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  -- Step 4: Integrate over ξ and swap integrals via Fubini/Tonelli.
  have hFχ_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖) volume := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 slabCutoff3D).integrable.norm
  have hint_prod : Integrable (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖)
      (volume.prod (volume.restrict (Set.Icc (-L) L))) := by
    have hcont : Continuous (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
        ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖) := by
      have hFχ : Continuous (𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ)) := by
        simpa only [← SchwartzMap.fourier_coe] using (𝓕 slabCutoff3D).continuous
      fun_prop
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact hFχ_int.comp_sub_right (t • v)
    · simp only [Function.uncurry_apply_pair]
      have heq : (fun t : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖‖) = fun _ ↦ Jχ := by
        ext t
        simp only [Real.norm_eq_abs, abs_norm]
        exact integral_sub_right_eq_self
          (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
            ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖) (t • v)
      rw [heq]
      exact integrable_const Jχ
  have hswap : ∫ ξ : EuclideanSpace ℝ (Fin 3),
      ∫ t in Set.Icc (-L) L, ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ =
      2 * L * Jχ := by
    rw [integral_integral_swap hint_prod]
    have hinner : ∀ t : ℝ,
        ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ = Jχ := fun t ↦
      integral_sub_right_eq_self
        (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖) (t • v)
    simp_rw [hinner]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖𝐞 ⟪x, ξ⟫ • (ψ ξ * 𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)‖) volume := by
    have h1 := ((𝓕 (schwartzFreqMult ψ f)).integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))).norm
    refine h1.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_schwartzFreqMult_apply, SchwartzMap.fourier_coe, Circle.norm_smul]
  calc ‖schwartzFreqMult ψ f x‖
      ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖𝐞 ⟪x, ξ⟫ • (ψ ξ * 𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)‖ := by
        rw [hinv]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3), (M * (((A.card : ℝ) * δ) * Jη)) *
          ∫ t in Set.Icc (-L) L,
            ‖𝓕 (slabCutoff3D : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ - t • v)‖ :=
        integral_mono hint_lhs (hint_prod.integral_prod_left.const_mul _) hpt
    _ = (M * (((A.card : ℝ) * δ) * Jη)) * (2 * L * Jχ) := by
        rw [integral_const_mul, hswap]
    _ = C₀ * M * R * ((A.card : ℝ) * δ) := by simp only [C₀, L]; ring
    _ ≤ C * M * R * ((A.card : ℝ) * δ) := by
        have h1 : C₀ ≤ C := le_max_right 1 C₀
        have hnn : 0 ≤ M * R * ((A.card : ℝ) * δ) := by positivity
        nlinarith

end SlabPackets

end PaperLib.MeasureTheory
