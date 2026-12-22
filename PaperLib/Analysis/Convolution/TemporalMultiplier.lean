module

public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Neumann Invertibility of Spatial-Multiplier Temporal Convolutions

This module develops Banach-space Neumann continuous linear equivalences over nontrivially normed
fields together with space-time $L^1(\mathbb{R}) * L^2(\mathbb{R} \times Y)$ boundedness,
contractive Neumann invertibility, causal viscoelastic memory representations, and exponential
kernel threshold sharpness on space-time cylinders $\mathbb{R} \times Y$:

1. **Banach Neumann isomorphism (`ContinuousLinearMap.oneSubCLE`)**: for $\|G\| < 1$ on a Banach
   space $X$, $1 - G$ is a continuous linear equivalence with inverse $\sum_{n=0}^\infty G^n$,
   norm bound $\|(1 - G)^{-1}\| \le (1 - \|G\|)^{-1}$, and $\|x\| \le (1 - \|G\|)^{-1}\|(1 - G)x\|$.
2. **Temporal convolutions (`MeasureTheory.causalHalfLineExt`, `MeasureTheory.temporalConv`,
   `MeasureTheory.spatialMultiplierTemporalConv`)**: causal extensions, history rewrites, and
   `MeasureTheory.IsContractiveTemporalMultiplier`.
3. **Space-time Young $L^1 * L^2$ operator and viscoelastic invertibility**: on $\mathrm{volume}
   \otimes \nu$ for $s$-finite $\nu$, Young's inequality induces
   `MeasureTheory.spatialMultiplierTemporalConvL2CLM`,
   `MeasureTheory.oneSubSpatialMultiplierTemporalConvCLE`,
   and `MeasureTheory.oneSubViscoelasticMemoryCLE`.
4. **Exponential memory kernels (`MeasureTheory.expMemoryKernel`)**: $\int_0^\infty \alpha e^{-s}
   \mathrm{d}s = \alpha$, giving an isomorphism at $\alpha = 1/2$ and failure at $\alpha = 2$.

## Main declarations

- `ContinuousLinearMap.oneSubCLE`, `ContinuousLinearMap.coe_oneSubCLE_symm`,
  `ContinuousLinearMap.hasSum_oneSubCLE_symm`, `ContinuousLinearMap.norm_oneSubCLE_symm_le`,
  `ContinuousLinearMap.norm_le_inv_one_sub_mul_norm_one_sub`
- `MeasureTheory.causalHalfLineExt`, `MeasureTheory.temporalConv`,
  `MeasureTheory.spatialMultiplierTemporalConv`, `MeasureTheory.IsContractiveTemporalMultiplier`
- `MeasureTheory.eLpNorm_two_temporalConv_le`, `MeasureTheory.spatialMultiplierTemporalConvL2CLM`,
  `MeasureTheory.oneSubSpatialMultiplierTemporalConvCLE`,
  `MeasureTheory.viscoelasticMemoryL2CLM`, `MeasureTheory.oneSubViscoelasticMemoryCLE`,
  `MeasureTheory.expMemoryKernel`
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal Ring
/-! ### Banach Neumann Continuous Linear Equivalence -/

namespace ContinuousLinearMap
section Stability
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Apriori stability estimate: if $\|G\| < 1$, then $\|x\| \le (1 - \|G\|)^{-1}\|(1 - G)x\|$. -/
theorem norm_le_inv_one_sub_mul_norm_one_sub (G : X →L[𝕜] X) (hG : ‖G‖ < 1) (x : X) :
    ‖x‖ ≤ (1 - ‖G‖)⁻¹ * ‖(1 - G) x‖ := by
  have hsub : ‖(1 - G) x‖ = ‖x - G x‖ := by simp
  exact (le_inv_mul_iff₀ (sub_pos.mpr hG)).mpr
    (by linarith [norm_sub_norm_le x (G x), G.le_opNorm x, hsub])
end Stability

section Complete
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Banach Neumann continuous linear equivalence** $1 - G \colon X \simeq_L X$ for $\|G\| < 1$. -/
def oneSubCLE (G : X →L[𝕜] X) (hG : ‖G‖ < 1) : X ≃L[𝕜] X :=
  ContinuousLinearEquiv.unitsEquiv 𝕜 X (Units.oneSub G hG)

/-- Definitional formula for `ContinuousLinearMap.oneSubCLE`. -/
lemma oneSubCLE_def (G : X →L[𝕜] X) (hG : ‖G‖ < 1) :
    oneSubCLE G hG = ContinuousLinearEquiv.unitsEquiv 𝕜 X (Units.oneSub G hG) := by rfl

/-- Pointwise evaluation of `ContinuousLinearMap.oneSubCLE`. -/
@[simp, grind =] theorem oneSubCLE_apply (G : X →L[𝕜] X) (hG : ‖G‖ < 1) (x : X) :
    oneSubCLE G hG x = x - G x := by rfl

/-- Underlying continuous linear map of `ContinuousLinearMap.oneSubCLE` equals $1 - G$. -/
@[simp, grind =] theorem coe_oneSubCLE (G : X →L[𝕜] X) (hG : ‖G‖ < 1) :
    (oneSubCLE G hG : X →L[𝕜] X) = 1 - G := by rfl

/-- At $G = 0$, `ContinuousLinearMap.oneSubCLE` is the identity equivalence. -/
@[simp] theorem oneSubCLE_zero :
    oneSubCLE (0 : X →L[𝕜] X) (by simp) = ContinuousLinearEquiv.refl 𝕜 X := by ext x; simp

/-- The inverse of `ContinuousLinearMap.oneSubCLE` equals `Ring.inverse (1 - G)`. -/
theorem coe_oneSubCLE_symm (G : X →L[𝕜] X) (hG : ‖G‖ < 1) :
    ((oneSubCLE G hG).symm : X →L[𝕜] X) = Ring.inverse (1 - G) :=
  ContinuousLinearMap.ext fun x ↦ congr($(geom_series_eq_inverse G hG) x)

/-- Operator-norm convergence of the Neumann series $\sum_{n=0}^\infty G^n$ to $(1 - G)^{-1}$. -/
theorem hasSum_oneSubCLE_symm (G : X →L[𝕜] X) (hG : ‖G‖ < 1) :
    HasSum (fun n : ℕ ↦ G ^ n) ((oneSubCLE G hG).symm : X →L[𝕜] X) :=
  coe_oneSubCLE_symm G hG ▸ hasSum_geom_series_inverse G hG

/-- Operator-norm `tsum` identity $\sum_{n=0}^\infty G^n = (1 - G)^{-1}$ for $\|G\| < 1$. -/
theorem tsum_pow_eq_oneSubCLE_symm (G : X →L[𝕜] X) (hG : ‖G‖ < 1) :
    (∑' n : ℕ, G ^ n) = ((oneSubCLE G hG).symm : X →L[𝕜] X) :=
  (hasSum_oneSubCLE_symm G hG).tsum_eq

/-- Bound $\|(1 - G)^{-1}\| \le (1 - \|G\|)^{-1}$ for $\|G\| < 1$ (valid on subsingleton $X$). -/
theorem norm_oneSubCLE_symm_le (G : X →L[𝕜] X) (hG : ‖G‖ < 1) :
    ‖((oneSubCLE G hG).symm : X →L[𝕜] X)‖ ≤ (1 - ‖G‖)⁻¹ := by
  rw [coe_oneSubCLE_symm]
  have h1 : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith [NormedRing.norm_inverse_one_sub_le hG]
end Complete
end ContinuousLinearMap

/-! ### Causal Half-Line Extension and Spatial-Multiplier Temporal Convolutions -/

namespace MeasureTheory
section CausalHalfLineExt
/-- Causal half-line extension $g_+(s) = \mathbf{1}_{[0, \infty)}(s)\,g(s)$. -/
def causalHalfLineExt (g : ℝ → ℝ) : ℝ → ℝ := (Ici (0 : ℝ)).indicator g

/-- Definitional formula for `MeasureTheory.causalHalfLineExt`. -/
lemma causalHalfLineExt_def (g : ℝ → ℝ) : causalHalfLineExt g = (Ici (0 : ℝ)).indicator g := by rfl

/-- Pointwise evaluation of `MeasureTheory.causalHalfLineExt`. -/
@[simp, grind =] theorem causalHalfLineExt_apply (g : ℝ → ℝ) (s : ℝ) :
    causalHalfLineExt g s = if 0 ≤ s then g s else 0 := by
  by_cases hs : 0 ≤ s <;> simp [causalHalfLineExt_def, hs]

/-- On $[0, \infty)$, `MeasureTheory.causalHalfLineExt` agrees with $g$. -/
theorem causalHalfLineExt_of_nonneg (g : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    causalHalfLineExt g s = g s := by simp [hs]

/-- On $(-\infty, 0)$, `MeasureTheory.causalHalfLineExt` vanishes. -/
theorem causalHalfLineExt_of_neg (g : ℝ → ℝ) {s : ℝ} (hs : s < 0) :
    causalHalfLineExt g s = 0 := by simp [not_le.mpr hs]

/-- The causal half-line extension of the zero function is zero. -/
@[simp] theorem causalHalfLineExt_zero : causalHalfLineExt 0 = 0 := by ext s; simp

/-- Absolute value commutes with `MeasureTheory.causalHalfLineExt`. -/
theorem abs_causalHalfLineExt (g : ℝ → ℝ) (s : ℝ) :
    |causalHalfLineExt g s| = causalHalfLineExt (fun t ↦ |g t|) s := by
  by_cases hs : 0 ≤ s <;> simp [hs]

/-- Equivalence of integrability of `causalHalfLineExt` with `IntegrableOn` on $[0, \infty)$. -/
@[simp] theorem integrable_causalHalfLineExt_iff {g : ℝ → ℝ} :
    Integrable (causalHalfLineExt g) volume ↔ IntegrableOn g (Ici (0 : ℝ)) volume := by
  rw [causalHalfLineExt_def, integrable_indicator_iff measurableSet_Ici]

/-- Equivalence of integrability of `causalHalfLineExt` with `IntegrableOn` on $(0, \infty)$. -/
theorem integrable_causalHalfLineExt_iff_Ioi {g : ℝ → ℝ} :
    Integrable (causalHalfLineExt g) volume ↔ IntegrableOn g (Ioi (0 : ℝ)) volume := by
  rw [integrable_causalHalfLineExt_iff, IntegrableOn, IntegrableOn, restrict_Ioi_eq_restrict_Ici]

/-- Integral of `MeasureTheory.causalHalfLineExt` over $\mathbb{R}$ as $\int_{[0, \infty)} g$. -/
theorem integral_causalHalfLineExt (g : ℝ → ℝ) :
    ∫ s : ℝ, causalHalfLineExt g s = ∫ s in Ici (0 : ℝ), g s := integral_indicator measurableSet_Ici

/-- Identity $\int_{\mathbb{R}} |g_+(s)|\,\mathrm{d}s = \int_{[0, \infty)} |g(s)|\,\mathrm{d}s$. -/
theorem integral_abs_causalHalfLineExt (g : ℝ → ℝ) :
    ∫ s : ℝ, |causalHalfLineExt g s| = ∫ s in Ici (0 : ℝ), |g s| := by
  simp_rw [abs_causalHalfLineExt]; exact integral_causalHalfLineExt fun t ↦ |g t|

/-- For $g \ge 0$ a.e. on $[0, \infty)$, $\int_{\mathbb{R}} |g_+| = \int_{[0, \infty)} g$. -/
theorem integral_abs_causalHalfLineExt_eq_Ici {g : ℝ → ℝ}
    (hg : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) :
    ∫ s : ℝ, |causalHalfLineExt g s| = ∫ s in Ici (0 : ℝ), g s :=
  (integral_abs_causalHalfLineExt g).trans (integral_congr_ae (hg.mono fun _ hs ↦ abs_of_nonneg hs))

/-- For $g \ge 0$ a.e. on $[0, \infty)$, $\int_{\mathbb{R}} |g_+| = \int_{(0, \infty)} g$. -/
theorem integral_abs_causalHalfLineExt_eq_Ioi {g : ℝ → ℝ}
    (hg : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) :
    ∫ s : ℝ, |causalHalfLineExt g s| = ∫ s in Ioi (0 : ℝ), g s := by
  rw [integral_abs_causalHalfLineExt_eq_Ici hg, restrict_Ioi_eq_restrict_Ici]
end CausalHalfLineExt

section PointwiseConvolutions
variable {Y : Type*}

/-- Temporal convolution $(T_K f)(t, y) = \int_{\mathbb{R}} K(s)\,f(t - s, y)\,\mathrm{d}s$. -/
def temporalConv (K : ℝ → ℝ) (f : ℝ × Y → ℝ) (p : ℝ × Y) : ℝ := ∫ s : ℝ, K s * f (p.1 - s, p.2)

/-- Definitional formula for `MeasureTheory.temporalConv`. -/
lemma temporalConv_def (K : ℝ → ℝ) (f : ℝ × Y → ℝ) :
    temporalConv K f = fun p ↦ ∫ s : ℝ, K s * f (p.1 - s, p.2) := by rfl

/-- Pointwise evaluation of `MeasureTheory.temporalConv`. -/
@[simp, grind =] theorem temporalConv_apply (K : ℝ → ℝ) (f : ℝ × Y → ℝ) (p : ℝ × Y) :
    temporalConv K f p = ∫ s : ℝ, K s * f (p.1 - s, p.2) := by rfl

/-- Temporal convolution with the zero kernel vanishes identically. -/
@[simp] theorem temporalConv_zero_left (f : ℝ × Y → ℝ) : temporalConv 0 f = 0 := by ext p; simp

/-- Temporal convolution of the zero space-time function vanishes identically. -/
@[simp] theorem temporalConv_zero_right (K : ℝ → ℝ) :
    temporalConv K (0 : ℝ × Y → ℝ) = 0 := by ext p; simp

/-- Scalar homogeneity of `MeasureTheory.temporalConv` in the space-time function. -/
theorem temporalConv_smul_right (c : ℝ) (K : ℝ → ℝ) (f : ℝ × Y → ℝ) :
    temporalConv K (c • f) = c • temporalConv K f := by
  ext p
  simp only [temporalConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- Slicewise agreement of `MeasureTheory.temporalConv` with `MeasureTheory.convolution`. -/
theorem temporalConv_eq_convolution (K : ℝ → ℝ) (f : ℝ × Y → ℝ) (t : ℝ) (y : Y) :
    temporalConv K f (t, y) =
      MeasureTheory.convolution K (fun s ↦ f (s, y)) (ContinuousLinearMap.lsmul ℝ ℝ) volume t := by
  rw [temporalConv_apply, convolution_lsmul]; rfl

/-- Spatial-multiplier temporal convolution $(G_{K, b} f)(t, y) = b(y)\,(T_K f)(t, y)$. -/
def spatialMultiplierTemporalConv (K : ℝ → ℝ) (b : Y → ℝ) (f : ℝ × Y → ℝ) (p : ℝ × Y) : ℝ :=
  b p.2 * temporalConv K f p

/-- Definitional formula for `MeasureTheory.spatialMultiplierTemporalConv`. -/
lemma spatialMultiplierTemporalConv_def (K : ℝ → ℝ) (b : Y → ℝ) (f : ℝ × Y → ℝ) :
    spatialMultiplierTemporalConv K b f = fun p ↦ b p.2 * temporalConv K f p := by rfl

/-- Pointwise evaluation of `MeasureTheory.spatialMultiplierTemporalConv`. -/
@[simp, grind =] theorem spatialMultiplierTemporalConv_apply (K : ℝ → ℝ) (b : Y → ℝ)
    (f : ℝ × Y → ℝ) (p : ℝ × Y) :
    spatialMultiplierTemporalConv K b f p = b p.2 * temporalConv K f p := by rfl

/-- Spatial-multiplier temporal convolution of the zero function vanishes identically. -/
@[simp] theorem spatialMultiplierTemporalConv_zero_right (K : ℝ → ℝ) (b : Y → ℝ) :
    spatialMultiplierTemporalConv K b (0 : ℝ × Y → ℝ) = 0 := by ext p; simp

/-- With unit spatial multiplier $b = 1$, `spatialMultiplierTemporalConv` reduces to
`temporalConv`. -/
@[simp] theorem spatialMultiplierTemporalConv_one_multiplier (K : ℝ → ℝ) (f : ℝ × Y → ℝ) :
    spatialMultiplierTemporalConv K 1 f = temporalConv K f := by ext p; simp

/-- Scalar homogeneity of `MeasureTheory.spatialMultiplierTemporalConv` in the input function. -/
theorem spatialMultiplierTemporalConv_smul_right (K : ℝ → ℝ) (b : Y → ℝ) (c : ℝ)
    (f : ℝ × Y → ℝ) :
    spatialMultiplierTemporalConv K b (c • f) = c • spatialMultiplierTemporalConv K b f := by
  ext p; simp only [spatialMultiplierTemporalConv_apply, temporalConv_smul_right, Pi.smul_apply,
    smul_eq_mul, mul_left_comm]

/-- Causal rewrite $(T_{g_+} f)(t, y) = \int_{(-\infty, t]} g(t - s)\,f(s, y)\,\mathrm{d}s$. -/
theorem temporalConv_causalHalfLineExt_apply (g : ℝ → ℝ) (f : ℝ × Y → ℝ) (t : ℝ) (y : Y) :
    temporalConv (causalHalfLineExt g) f (t, y) = ∫ s in Iic t, g (t - s) * f (s, y) := by
  rw [temporalConv_apply]
  have hind : (fun s : ℝ ↦ causalHalfLineExt g s * f (t - s, y)) =
      (Ici (0 : ℝ)).indicator (fun s ↦ g s * f (t - s, y)) := by
    ext s; by_cases hs : 0 ≤ s <;> simp [hs]
  rw [hind, integral_indicator measurableSet_Ici]
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft t)
  have he : ∀ s : ℝ, e s = t - s := fun s ↦ by simp [e, sub_eq_add_neg]
  have hpre : e ⁻¹' Ici 0 = Iic t := by ext s; simp [he]
  have hmp : MeasurePreserving e (volume.restrict (Iic t)) (volume.restrict (Ici 0)) :=
    hpre ▸ (Measure.measurePreserving_sub_left volume t).restrict_preimage_emb
      e.measurableEmbedding (Ici 0)
  rw [← hmp.integral_comp e.measurableEmbedding (fun u ↦ g u * f (t - u, y))]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [he]

/-- Identity $(G_{g_+, b} f)(t, y) = b(y) \int_{(-\infty, t]} g(t - s)\,f(s, y)\,\mathrm{d}s$. -/
theorem spatialMultiplierTemporalConv_causalHalfLineExt_apply (g : ℝ → ℝ) (b : Y → ℝ)
    (f : ℝ × Y → ℝ) (t : ℝ) (y : Y) :
    spatialMultiplierTemporalConv (causalHalfLineExt g) b f (t, y) =
      b y * ∫ s in Iic t, g (t - s) * f (s, y) := by
  rw [spatialMultiplierTemporalConv_apply, temporalConv_causalHalfLineExt_apply]
end PointwiseConvolutions

section ContractivePredicate
variable {Y : Type*} [MeasurableSpace Y]

/-- Kernel-multiplier $\nu$-contractivity: $K \in L^1(\mathbb{R})$, $b$ $\nu$-a.e. strongly
measurable, and $\exists M \ge 0$ with $|b| \le M$ $\nu$-a.e. and $M \int_{\mathbb{R}} |K| < 1$. -/
def IsContractiveTemporalMultiplier (ν : Measure Y) (K : ℝ → ℝ) (b : Y → ℝ) : Prop :=
  Integrable K volume ∧ AEStronglyMeasurable b ν ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ y ∂ν, |b y| ≤ M) ∧ M * (∫ s : ℝ, |K s|) < 1

/-- Definitional characterization of `MeasureTheory.IsContractiveTemporalMultiplier`. -/
@[simp, grind =] theorem isContractiveTemporalMultiplier_iff {ν : Measure Y} {K : ℝ → ℝ}
    {b : Y → ℝ} : IsContractiveTemporalMultiplier ν K b ↔
      Integrable K volume ∧ AEStronglyMeasurable b ν ∧
        ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ y ∂ν, |b y| ≤ M) ∧ M * (∫ s : ℝ, |K s|) < 1 := Iff.rfl

/-- Extract kernel integrability $K \in L^1(\mathbb{R})$ from
`MeasureTheory.IsContractiveTemporalMultiplier`. -/
theorem IsContractiveTemporalMultiplier.integrable {ν : Measure Y} {K : ℝ → ℝ} {b : Y → ℝ}
    (h : IsContractiveTemporalMultiplier ν K b) : Integrable K volume := h.1

/-- Extract $\nu$-a.e. strong measurability of the spatial multiplier from
`MeasureTheory.IsContractiveTemporalMultiplier`. -/
theorem IsContractiveTemporalMultiplier.aestronglyMeasurable {ν : Measure Y} {K : ℝ → ℝ}
    {b : Y → ℝ} (h : IsContractiveTemporalMultiplier ν K b) : AEStronglyMeasurable b ν := h.2.1

/-- Chosen nonnegative essential multiplier bound $M \ge 0$ witnessing contractivity. -/
def IsContractiveTemporalMultiplier.multiplierBound {ν : Measure Y} {K : ℝ → ℝ} {b : Y → ℝ}
    (h : IsContractiveTemporalMultiplier ν K b) : ℝ := h.2.2.choose

/-- Nonnegativity of the chosen essential multiplier bound `multiplierBound`. -/
theorem IsContractiveTemporalMultiplier.multiplierBound_nonneg {ν : Measure Y} {K : ℝ → ℝ}
    {b : Y → ℝ} (h : IsContractiveTemporalMultiplier ν K b) : 0 ≤ h.multiplierBound :=
  h.2.2.choose_spec.1

/-- Almost-everywhere bound $|b(y)| \le M$ by `multiplierBound`. -/
theorem IsContractiveTemporalMultiplier.ae_abs_le_multiplierBound {ν : Measure Y} {K : ℝ → ℝ}
    {b : Y → ℝ} (h : IsContractiveTemporalMultiplier ν K b) :
    ∀ᵐ y ∂ν, |b y| ≤ h.multiplierBound := h.2.2.choose_spec.2.1

/-- Strict contractivity $M \int_{\mathbb{R}} |K(s)|\,\mathrm{d}s < 1$ for `multiplierBound`. -/
theorem IsContractiveTemporalMultiplier.multiplierBound_mul_integral_abs_lt_one {ν : Measure Y}
    {K : ℝ → ℝ} {b : Y → ℝ} (h : IsContractiveTemporalMultiplier ν K b) :
    h.multiplierBound * (∫ s : ℝ, |K s|) < 1 := h.2.2.choose_spec.2.2

/-- Almost-everywhere congruence invariance of `MeasureTheory.IsContractiveTemporalMultiplier`. -/
theorem IsContractiveTemporalMultiplier.congr_ae {ν : Measure Y} {K₁ K₂ : ℝ → ℝ} {b₁ b₂ : Y → ℝ}
    (h : IsContractiveTemporalMultiplier ν K₁ b₁) (hK : K₁ =ᵐ[volume] K₂) (hb : b₁ =ᵐ[ν] b₂) :
    IsContractiveTemporalMultiplier ν K₂ b₂ := by
  have hint : (∫ s : ℝ, |K₂ s|) = ∫ s : ℝ, |K₁ s| :=
    integral_congr_ae (hK.symm.mono fun _ hs ↦ congrArg abs hs)
  refine ⟨h.integrable.congr hK, h.aestronglyMeasurable.congr hb, h.multiplierBound,
    h.multiplierBound_nonneg, ?_, hint ▸ h.multiplierBound_mul_integral_abs_lt_one⟩
  filter_upwards [h.ae_abs_le_multiplierBound, hb] with y hy hby; rwa [← hby]

/-- Equivalence of `MeasureTheory.IsContractiveTemporalMultiplier` under a.e. equality. -/
theorem isContractiveTemporalMultiplier_congr {ν : Measure Y} {K₁ K₂ : ℝ → ℝ} {b₁ b₂ : Y → ℝ}
    (hK : K₁ =ᵐ[volume] K₂) (hb : b₁ =ᵐ[ν] b₂) :
    IsContractiveTemporalMultiplier ν K₁ b₁ ↔ IsContractiveTemporalMultiplier ν K₂ b₂ :=
  ⟨fun h ↦ h.congr_ae hK hb, fun h ↦ h.congr_ae hK.symm hb.symm⟩

/-- Nonnegative $g \in L^1([0, \infty))$ with $1 - (\int_0^\infty g)M > 0$ is $\nu$-contractive. -/
theorem isContractiveTemporalMultiplier_causalHalfLineExt {ν : Measure Y} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ici (0 : ℝ)) volume) (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g)
    {b : Y → ℝ} (hb : AEStronglyMeasurable b ν) {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ᵐ y ∂ν, |b y| ≤ M)
    (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M) :
    IsContractiveTemporalMultiplier ν (causalHalfLineExt g) b := by
  refine ⟨integrable_causalHalfLineExt_iff.mpr hg, hb, M, hM, hbM, ?_⟩
  rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm]; linarith
end ContractivePredicate

/-! ### Space-Time Young $L^1(\mathbb{R}) * L^2(\mathbb{R} \times Y)$ Operator and Invertibility -/

section SpaceTimeYoung
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]

private lemma measurePreserving_temporalShear_slice (s : ℝ) :
    MeasurePreserving (fun p : ℝ × Y ↦ (p.1 - s, p.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) :=
  (measurePreserving_sub_right (volume : Measure ℝ) s).prod (MeasurePreserving.id ν)

private lemma quasiMeasurePreserving_temporalShear :
    QuasiMeasurePreserving (fun q : (ℝ × Y) × ℝ ↦ (q.1.1 - q.2, q.1.2))
      (((volume : Measure ℝ).prod ν).prod (volume : Measure ℝ)) ((volume : Measure ℝ).prod ν) := by
  let φ : (ℝ × Y) × ℝ → ℝ × Y := fun q ↦ (q.1.1 - q.2, q.1.2)
  have hφ : Measurable φ := (measurable_fst.fst.sub measurable_snd).prodMk measurable_fst.snd
  refine ⟨hφ.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_⟩
  rw [Measure.map_apply hφ hE, Measure.prod_apply_symm (hE.preimage hφ)]
  have hslice : ∀ s : ℝ, ((volume : Measure ℝ).prod ν)
      ((fun p : ℝ × Y ↦ (p, s)) ⁻¹' (φ ⁻¹' E)) = 0 := fun s ↦ by
    change ((volume : Measure ℝ).prod ν) ((fun p : ℝ × Y ↦ (p.1 - s, p.2)) ⁻¹' E) = 0
    rw [(measurePreserving_temporalShear_slice s).measure_preimage hE.nullMeasurableSet, hE0]
  simp [hslice]

/-- Almost-everywhere congruence of `MeasureTheory.temporalConv` on $\mathbb{R} \times Y$. -/
theorem temporalConv_congr_ae (K : ℝ → ℝ) {f₁ f₂ : ℝ × Y → ℝ} (hf : f₁ =ᵐ[volume.prod ν] f₂) :
    temporalConv K f₁ =ᵐ[volume.prod ν] temporalConv K f₂ := by
  filter_upwards [Measure.ae_ae_of_ae_prod (quasiMeasurePreserving_temporalShear.ae hf)] with p hp
  exact integral_congr_ae (hp.mono fun s hs ↦ by dsimp only; rw [hs])

/-- Almost-everywhere congruence of `MeasureTheory.spatialMultiplierTemporalConv`. -/
theorem spatialMultiplierTemporalConv_congr_ae (K : ℝ → ℝ) {b₁ b₂ : Y → ℝ} (hb : b₁ =ᵐ[ν] b₂)
    {f₁ f₂ : ℝ × Y → ℝ} (hf : f₁ =ᵐ[volume.prod ν] f₂) :
    spatialMultiplierTemporalConv K b₁ f₁ =ᵐ[volume.prod ν]
      spatialMultiplierTemporalConv K b₂ f₂ := by
  have hb_prod : (fun p : ℝ × Y ↦ b₁ p.2) =ᵐ[volume.prod ν] fun p ↦ b₂ p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := ν)).ae hb
  filter_upwards [hb_prod, temporalConv_congr_ae K hf] with p hbp hfp
  change b₁ p.2 * temporalConv K f₁ p = b₂ p.2 * temporalConv K f₂ p; rw [hbp, hfp]

/-- Product-measure a.e. strong measurability of `MeasureTheory.temporalConv`. -/
theorem aestronglyMeasurable_temporalConv {K : ℝ → ℝ} (hK : AEStronglyMeasurable K volume)
    {f : ℝ × Y → ℝ} (hf : AEStronglyMeasurable f (volume.prod ν)) :
    AEStronglyMeasurable (temporalConv K f) (volume.prod ν) :=
  (hK.comp_snd.mul (hf.comp_quasiMeasurePreserving
    quasiMeasurePreserving_temporalShear)).integral_prod_right'

private lemma lintegral_enorm_temporalConv_integrand_sq_le {K : ℝ → ℝ}
    (hK : AEStronglyMeasurable K volume) {f : ℝ × Y → ℝ}
    (hf : AEStronglyMeasurable f (volume.prod ν)) :
    (∫⁻ p : ℝ × Y, (∫⁻ s : ℝ, ‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ ∂volume) ^ (2 : ℝ)
        ∂(volume.prod ν)) ^ (1 / (2 : ℝ)) ≤
      (∫⁻ s : ℝ, ‖K s‖ₑ ∂volume) *
        (∫⁻ p : ℝ × Y, ‖f p‖ₑ ^ (2 : ℝ) ∂(volume.prod ν)) ^ (1 / (2 : ℝ)) := by
  let μ : Measure (ℝ × Y) := (volume : Measure ℝ).prod ν
  have haemeas : AEMeasurable
      (Function.uncurry fun (p : ℝ × Y) (s : ℝ) ↦ ‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ)
      (μ.prod (volume : Measure ℝ)) :=
    hK.eNorm.comp_snd.mul
      (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_temporalShear).eNorm
  calc (∫⁻ p, (∫⁻ s : ℝ, ‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ ∂volume) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      ≤ ∫⁻ s : ℝ, (∫⁻ p, (‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ∂volume :=
        TauCeti.lintegral_Lp_lintegral_le haemeas (by norm_num)
    _ = ∫⁻ s : ℝ, ‖K s‖ₑ * (∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ∂volume := by
        refine lintegral_congr fun s ↦ ?_
        have htr : ∫⁻ p, ‖f (p.1 - s, p.2)‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂μ :=
          (measurePreserving_temporalShear_slice s).lintegral_comp_emb
            ((MeasurableEquiv.addRight (-s)).prodCongr (MeasurableEquiv.refl Y)).measurableEmbedding
            (fun p ↦ ‖f p‖ₑ ^ (2 : ℝ))
        have hpull : ∫⁻ p, (‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ) ^ (2 : ℝ) ∂μ =
            ‖K s‖ₑ ^ (2 : ℝ) * ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [← htr, ← lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top)]
          exact lintegral_congr fun p ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; norm_num
    _ = (∫⁻ s : ℝ, ‖K s‖ₑ ∂volume) * (∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        lintegral_mul_const'' _ hK.eNorm

/-- **Space-time Young $L^1(\mathbb{R}) * L^2(\mathbb{R} \times Y)$ inequality** in `ℝ≥0∞`. -/
theorem eLpNorm_two_temporalConv_le {K : ℝ → ℝ} (hK : AEStronglyMeasurable K volume)
    {f : ℝ × Y → ℝ} (hf : AEStronglyMeasurable f (volume.prod ν)) :
    eLpNorm (temporalConv K f) 2 (volume.prod ν) ≤
      eLpNorm K 1 volume * eLpNorm f 2 (volume.prod ν) := by
  let μ : Measure (ℝ × Y) := (volume : Measure ℝ).prod ν
  rw [eLpNorm_one_eq_lintegral_eNorm hK,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_temporalConv hK hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  refine (?_ : _ ≤ (∫⁻ p : ℝ × Y,
      (∫⁻ s : ℝ, ‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ ∂volume) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).trans
    (lintegral_enorm_temporalConv_integrand_sq_le hK hf)
  gcongr with p; rw [temporalConv_apply]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun s ↦ eNorm_mul _ _)

/-- Slice integrability of $s \mapsto K(s)\,f(t - s, y)$ a.e. for $K \in L^1$ and $f \in L^2$. -/
theorem ae_integrable_temporalConv_integrand {K : ℝ → ℝ} (hK : Integrable K volume)
    {f : ℝ × Y → ℝ} (hf : MemLp f 2 (volume.prod ν)) :
    ∀ᵐ p ∂(volume.prod ν), Integrable (fun s : ℝ ↦ K s * f (p.1 - s, p.2)) volume := by
  let μ : Measure (ℝ × Y) := (volume : Measure ℝ).prod ν
  have hmeas_prod : AEStronglyMeasurable
      (Function.uncurry fun (p : ℝ × Y) (s : ℝ) ↦ K s * f (p.1 - s, p.2))
      (μ.prod (volume : Measure ℝ)) :=
    hK.aestronglyMeasurable.comp_snd.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_temporalShear)
  have hlt_rhs : (∫⁻ s : ℝ, ‖K s‖ₑ ∂volume) *
      (∫⁻ p : ℝ × Y, ‖f p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) < ∞ := by
    have hf_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat] at hf_eq
    rw [← hf_eq]; exact ENNReal.mul_lt_top hK.hasFiniteIntegral hf.eLpNorm_lt_top
  have hlt_sq : ∫⁻ p : ℝ × Y,
      (∫⁻ s : ℝ, ‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ ∂volume) ^ (2 : ℝ) ∂μ < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (2 : ℝ))).mp
      ((lintegral_enorm_temporalConv_integrand_sq_le hK.aestronglyMeasurable
        hf.aestronglyMeasurable).trans_lt hlt_rhs)
  have haemeas_sq : AEMeasurable
      (fun p : ℝ × Y ↦ (∫⁻ s : ℝ, ‖K s‖ₑ * ‖f (p.1 - s, p.2)‖ₑ ∂volume) ^ (2 : ℝ)) μ :=
    ((hK.aestronglyMeasurable.eNorm.comp_snd.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_temporalShear).eNorm).lintegral_prod_right').pow_const (2 : ℝ)
  filter_upwards [hmeas_prod.prodMk_left, ae_lt_top' haemeas_sq hlt_sq.ne] with p hp_meas hp_lt_sq
  exact ⟨hp_meas, by simpa [HasFiniteIntegral, eNorm_mul] using
    (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 2)).mp hp_lt_sq⟩

/-- Almost-everywhere additivity of `MeasureTheory.spatialMultiplierTemporalConv` on $L^2(\mu)$. -/
theorem spatialMultiplierTemporalConv_add_ae {K : ℝ → ℝ} (hK : Integrable K volume) (b : Y → ℝ)
    {f₁ f₂ : ℝ × Y → ℝ} (hf₁ : MemLp f₁ 2 (volume.prod ν)) (hf₂ : MemLp f₂ 2 (volume.prod ν)) :
    spatialMultiplierTemporalConv K b (f₁ + f₂) =ᵐ[volume.prod ν]
      spatialMultiplierTemporalConv K b f₁ + spatialMultiplierTemporalConv K b f₂ := by
  filter_upwards [ae_integrable_temporalConv_integrand hK hf₁,
    ae_integrable_temporalConv_integrand hK hf₂] with p hp₁ hp₂
  simp only [spatialMultiplierTemporalConv_apply, temporalConv_apply, Pi.add_apply, mul_add,
    integral_add hp₁ hp₂]

/-- Space-time $L^2$ membership of `MeasureTheory.temporalConv`. -/
theorem MemLp.temporalConv {K : ℝ → ℝ} (hK : Integrable K volume) {f : ℝ × Y → ℝ}
    (hf : MemLp f 2 (volume.prod ν)) :
    MemLp (MeasureTheory.temporalConv K f) 2 (volume.prod ν) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  have hK1 : eLpNorm K 1 volume < ∞ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable]; exact hK.hasFiniteIntegral
  exact (eLpNorm_two_temporalConv_le hK.aestronglyMeasurable hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hK1 hf.eLpNorm_lt_top)

/-- Space-time $L^2$ seminorm bound for `MeasureTheory.spatialMultiplierTemporalConv`. -/
theorem eLpNorm_two_spatialMultiplierTemporalConv_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {b : Y → ℝ} (hb : AEStronglyMeasurable b ν) {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ᵐ y ∂ν, |b y| ≤ M)
    {f : ℝ × Y → ℝ} (hf : AEStronglyMeasurable f (volume.prod ν)) :
    eLpNorm (spatialMultiplierTemporalConv K b f) 2 (volume.prod ν) ≤
      ENNReal.ofReal (M * ∫ s : ℝ, |K s|) * eLpNorm f 2 (volume.prod ν) := by
  let μ : Measure (ℝ × Y) := (volume : Measure ℝ).prod ν
  have hmeas_smtc : AEStronglyMeasurable (spatialMultiplierTemporalConv K b f) μ :=
    hb.comp_snd.mul (aestronglyMeasurable_temporalConv hK.aestronglyMeasurable hf)
  have hb_prod : ∀ᵐ p : ℝ × Y ∂μ, ‖spatialMultiplierTemporalConv K b f p‖ₑ ≤
      ENNReal.ofReal M * ‖temporalConv K f p‖ₑ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := ν)).ae hbM] with p (hp : |b p.2| ≤ M)
    rw [spatialMultiplierTemporalConv_apply, eNorm_mul, Real.eNorm_eq_ofReal_abs (b p.2)]; gcongr
  have hK_eq : eLpNorm K 1 volume = ENNReal.ofReal (∫ s : ℝ, |K s|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK]; simp_rw [Real.norm_eq_abs]
  calc eLpNorm (spatialMultiplierTemporalConv K b f) 2 μ
      ≤ ENNReal.ofReal M * eLpNorm (temporalConv K f) 2 μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hmeas_smtc hb_prod
    _ ≤ ENNReal.ofReal M * (eLpNorm K 1 volume * eLpNorm f 2 μ) := by
        gcongr; exact eLpNorm_two_temporalConv_le hK.aestronglyMeasurable hf
    _ = ENNReal.ofReal (M * ∫ s : ℝ, |K s|) * eLpNorm f 2 μ := by
        rw [hK_eq, ← mul_assoc, ← ENNReal.ofReal_mul hM]

/-- Space-time $L^2$ membership of `MeasureTheory.spatialMultiplierTemporalConv`. -/
theorem MemLp.spatialMultiplierTemporalConv {K : ℝ → ℝ} (hK : Integrable K volume)
    {b : Y → ℝ} (hb : AEStronglyMeasurable b ν) {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ᵐ y ∂ν, |b y| ≤ M)
    {f : ℝ × Y → ℝ} (hf : MemLp f 2 (volume.prod ν)) :
    MemLp (MeasureTheory.spatialMultiplierTemporalConv K b f) 2 (volume.prod ν) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  exact (eLpNorm_two_spatialMultiplierTemporalConv_le hK hb hM hbM
    hf.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
end SpaceTimeYoung

section SpaceTimeBoundedCLM
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {K : ℝ → ℝ} (hK : Integrable K volume) {b : Y → ℝ} (hb : AEStronglyMeasurable b ν)
  {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ᵐ y ∂ν, |b y| ≤ M)

/-- Bounded operator $\mathcal{G}_{K, b}$ on $L^2(\mathrm{volume} \otimes \nu)$. -/
def spatialMultiplierTemporalConvL2CLM :
    Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  LinearMap.mkContinuous
    { toFun u := (MemLp.spatialMultiplierTemporalConv hK hb hM hbM (Lp.memLp u)).toLp
        (spatialMultiplierTemporalConv K b u)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((spatialMultiplierTemporalConv_congr_ae K EventuallyEq.rfl
          (Lp.coeFn_add u v)).trans
          (spatialMultiplierTemporalConv_add_ae hK b (Lp.memLp u) (Lp.memLp v)))
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((spatialMultiplierTemporalConv_congr_ae K EventuallyEq.rfl
          (Lp.coeFn_smul c u)).trans (Eventually.of_forall fun p ↦
            congrFun (spatialMultiplierTemporalConv_smul_right K b c u) p)) }
    (M * ∫ s : ℝ, |K s|) fun u ↦ by
      have hC_nn : 0 ≤ M * ∫ s : ℝ, |K s| := mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have h_tr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne)
        (eLpNorm_two_spatialMultiplierTemporalConv_le hK hb hM hbM (Lp.aestronglyMeasurable u))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at h_tr

/-- Definitional formula for `MeasureTheory.spatialMultiplierTemporalConvL2CLM`. -/
lemma spatialMultiplierTemporalConvL2CLM_def (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    spatialMultiplierTemporalConvL2CLM hK hb hM hbM u =
      (MemLp.spatialMultiplierTemporalConv hK hb hM hbM (Lp.memLp u)).toLp
        (spatialMultiplierTemporalConv K b u) := by rfl

/-- Almost-everywhere evaluation of `MeasureTheory.spatialMultiplierTemporalConvL2CLM`. -/
theorem coeFn_spatialMultiplierTemporalConvL2CLM (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    (spatialMultiplierTemporalConvL2CLM hK hb hM hbM u : ℝ × Y → ℝ) =ᵐ[volume.prod ν]
      spatialMultiplierTemporalConv K b u :=
  MemLp.coeFn_toLp (MemLp.spatialMultiplierTemporalConv hK hb hM hbM (Lp.memLp u))

/-- Space-time Young operator norm bound $\|\mathcal{G}_{K, b}\| \le M \int_{\mathbb{R}} |K|$. -/
theorem norm_spatialMultiplierTemporalConvL2CLM_le :
    ‖spatialMultiplierTemporalConvL2CLM hK hb hM hbM‖ ≤ M * ∫ s : ℝ, |K s| :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)) _

/-- **Contractive space-time Neumann isomorphism** $I - \mathcal{G}_{K, b}$ on $L^2(\mu)$. -/
def oneSubSpatialMultiplierTemporalConvCLE (hcontr : M * (∫ s : ℝ, |K s|) < 1) :
    Lp ℝ 2 ((volume : Measure ℝ).prod ν) ≃L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  ContinuousLinearMap.oneSubCLE (spatialMultiplierTemporalConvL2CLM hK hb hM hbM)
    ((norm_spatialMultiplierTemporalConvL2CLM_le hK hb hM hbM).trans_lt hcontr)

/-- Definitional formula for `MeasureTheory.oneSubSpatialMultiplierTemporalConvCLE`. -/
lemma oneSubSpatialMultiplierTemporalConvCLE_def (hcontr : M * (∫ s : ℝ, |K s|) < 1) :
    oneSubSpatialMultiplierTemporalConvCLE hK hb hM hbM hcontr =
      ContinuousLinearMap.oneSubCLE (spatialMultiplierTemporalConvL2CLM hK hb hM hbM)
        ((norm_spatialMultiplierTemporalConvL2CLM_le hK hb hM hbM).trans_lt hcontr) := by rfl

/-- Pointwise evaluation of `MeasureTheory.oneSubSpatialMultiplierTemporalConvCLE`. -/
@[simp, grind =] theorem oneSubSpatialMultiplierTemporalConvCLE_apply
    (hcontr : M * (∫ s : ℝ, |K s|) < 1) (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    oneSubSpatialMultiplierTemporalConvCLE hK hb hM hbM hcontr u =
      u - spatialMultiplierTemporalConvL2CLM hK hb hM hbM u := by rfl

/-- Underlying continuous linear map of `oneSubSpatialMultiplierTemporalConvCLE` equals
$1 - \mathcal{G}_{K, b}$. -/
@[simp, grind =] theorem coe_oneSubSpatialMultiplierTemporalConvCLE
    (hcontr : M * (∫ s : ℝ, |K s|) < 1) :
    (oneSubSpatialMultiplierTemporalConvCLE hK hb hM hbM hcontr :
        Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν)) =
      1 - spatialMultiplierTemporalConvL2CLM hK hb hM hbM := by rfl

/-- Almost-everywhere evaluation of `MeasureTheory.oneSubSpatialMultiplierTemporalConvCLE`. -/
theorem coeFn_oneSubSpatialMultiplierTemporalConvCLE (hcontr : M * (∫ s : ℝ, |K s|) < 1)
    (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    (oneSubSpatialMultiplierTemporalConvCLE hK hb hM hbM hcontr u : ℝ × Y → ℝ) =ᵐ[volume.prod ν]
      fun p ↦ u p - spatialMultiplierTemporalConv K b u p := by
  rw [oneSubSpatialMultiplierTemporalConvCLE_apply]
  filter_upwards [Lp.coeFn_sub u (spatialMultiplierTemporalConvL2CLM hK hb hM hbM u),
    coeFn_spatialMultiplierTemporalConvL2CLM hK hb hM hbM u] with p hsub hG
  rw [hsub, Pi.sub_apply, hG]

/-- Inverse bound $\|(I - \mathcal{G}_{K, b})^{-1}\| \le (1 - M \int_{\mathbb{R}} |K|)^{-1}$. -/
theorem norm_oneSubSpatialMultiplierTemporalConvCLE_symm_le (hcontr : M * (∫ s : ℝ, |K s|) < 1) :
    ‖((oneSubSpatialMultiplierTemporalConvCLE hK hb hM hbM hcontr).symm :
        Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν))‖ ≤
      (1 - M * ∫ s : ℝ, |K s|)⁻¹ :=
  (ContinuousLinearMap.norm_oneSubCLE_symm_le _ _).trans (inv_anti₀ (sub_pos.mpr hcontr)
    (sub_le_sub_left (norm_spatialMultiplierTemporalConvL2CLM_le hK hb hM hbM) 1))

/-- Stability bound $\|u\| \le (1 - M \int_{\mathbb{R}} |K|)^{-1}\|u - \mathcal{G}_{K, b} u\|$. -/
theorem norm_le_inv_one_sub_mul_norm_sub_spatialMultiplierTemporalConvL2CLM
    (hcontr : M * (∫ s : ℝ, |K s|) < 1) (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    ‖u‖ ≤ (1 - M * ∫ s : ℝ, |K s|)⁻¹ *
      ‖u - spatialMultiplierTemporalConvL2CLM hK hb hM hbM u‖ := by
  let e := oneSubSpatialMultiplierTemporalConvCLE hK hb hM hbM hcontr
  conv_lhs => rw [(e.symm_apply_apply u).symm]
  exact (e.symm : Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ]
    Lp ℝ 2 ((volume : Measure ℝ).prod ν)).le_of_opNorm_le
    (norm_oneSubSpatialMultiplierTemporalConvCLE_symm_le hK hb hM hbM hcontr) _
end SpaceTimeBoundedCLM

section SpaceTimePackaged
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {K : ℝ → ℝ} {b : Y → ℝ}

/-- Contractive isomorphism $I - \mathcal{G}_{K, b}$ from `IsContractiveTemporalMultiplier`. -/
def IsContractiveTemporalMultiplier.oneSubCLE (h : IsContractiveTemporalMultiplier ν K b) :
    Lp ℝ 2 ((volume : Measure ℝ).prod ν) ≃L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  oneSubSpatialMultiplierTemporalConvCLE h.integrable h.aestronglyMeasurable
    h.multiplierBound_nonneg h.ae_abs_le_multiplierBound
    h.multiplierBound_mul_integral_abs_lt_one

/-- Inverse operator-norm bound under `MeasureTheory.IsContractiveTemporalMultiplier`. -/
theorem IsContractiveTemporalMultiplier.norm_oneSubCLE_symm_le
    (h : IsContractiveTemporalMultiplier ν K b) : ‖(h.oneSubCLE.symm :
        Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν))‖ ≤
      (1 - h.multiplierBound * ∫ s : ℝ, |K s|)⁻¹ :=
  norm_oneSubSpatialMultiplierTemporalConvCLE_symm_le h.integrable h.aestronglyMeasurable
    h.multiplierBound_nonneg h.ae_abs_le_multiplierBound
    h.multiplierBound_mul_integral_abs_lt_one
end SpaceTimePackaged

/-! ### Causal Viscoelastic Memory Specialization -/

section ViscoelasticMemory
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {g : ℝ → ℝ} (hg : IntegrableOn g (Ici (0 : ℝ)) volume)
  {b : Y → ℝ} (hb : AEStronglyMeasurable b ν) {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ᵐ y ∂ν, |b y| ≤ M)

/-- Bounded causal viscoelastic memory operator $\mathcal{G}_{g_+, b}$ on $L^2(\mu)$. -/
def viscoelasticMemoryL2CLM :
    Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  spatialMultiplierTemporalConvL2CLM (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM

/-- Definitional formula for `MeasureTheory.viscoelasticMemoryL2CLM`. -/
lemma viscoelasticMemoryL2CLM_def : viscoelasticMemoryL2CLM hg hb hM hbM =
      spatialMultiplierTemporalConvL2CLM (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM := by
  rfl

/-- History integral $(\mathcal{G}_{g_+, b} u)(t, y) = b(y)\int_{-\infty}^t g(t - s)u(s, y)$. -/
theorem coeFn_viscoelasticMemoryL2CLM (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    (viscoelasticMemoryL2CLM hg hb hM hbM u : ℝ × Y → ℝ) =ᵐ[volume.prod ν]
      fun p ↦ b p.2 * ∫ s in Iic p.1, g (p.1 - s) * u (s, p.2) := by
  filter_upwards [coeFn_spatialMultiplierTemporalConvL2CLM
    (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM u] with p hp
  rw [viscoelasticMemoryL2CLM_def, hp, ← Prod.eta p,
    spatialMultiplierTemporalConv_causalHalfLineExt_apply]

/-- Operator-norm bound $\|\mathcal{G}_{g_+, b}\| \le (\int_{(0, \infty)} g)\,M$. -/
theorem norm_viscoelasticMemoryL2CLM_le (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) :
    ‖viscoelasticMemoryL2CLM hg hb hM hbM‖ ≤ (∫ s in Ioi (0 : ℝ), g s) * M := by
  rw [viscoelasticMemoryL2CLM_def, mul_comm, ← integral_abs_causalHalfLineExt_eq_Ioi hg_nn]
  exact norm_spatialMultiplierTemporalConvL2CLM_le (integrable_causalHalfLineExt_iff.mpr hg) hb
    hM hbM

/-- **Causal viscoelastic $L^2$ isomorphism** $I - \mathcal{G}_{g_+, b}$ for $1 - k_0 M > 0$. -/
def oneSubViscoelasticMemoryCLE (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g)
    (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M) :
    Lp ℝ 2 ((volume : Measure ℝ).prod ν) ≃L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  oneSubSpatialMultiplierTemporalConvCLE (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM
    (by rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm]; linarith)

/-- Definitional formula for `MeasureTheory.oneSubViscoelasticMemoryCLE`. -/
lemma oneSubViscoelasticMemoryCLE_def (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g)
    (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M) :
    oneSubViscoelasticMemoryCLE hg hb hM hbM hg_nn hl =
      oneSubSpatialMultiplierTemporalConvCLE (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM
        (by rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm]; linarith) := by rfl

/-- Pointwise evaluation of `MeasureTheory.oneSubViscoelasticMemoryCLE`. -/
@[simp, grind =] theorem oneSubViscoelasticMemoryCLE_apply
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M)
    (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    oneSubViscoelasticMemoryCLE hg hb hM hbM hg_nn hl u =
      u - viscoelasticMemoryL2CLM hg hb hM hbM u := by rfl

/-- Underlying continuous linear map of `oneSubViscoelasticMemoryCLE` equals
$1 - \mathcal{G}_{g_+, b}$. -/
@[simp, grind =] theorem coe_oneSubViscoelasticMemoryCLE
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M) :
    (oneSubViscoelasticMemoryCLE hg hb hM hbM hg_nn hl :
        Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν)) =
      1 - viscoelasticMemoryL2CLM hg hb hM hbM := by rfl

/-- Viscoelastic inverse norm bound $\|(I - \mathcal{G}_{g_+, b})^{-1}\| \le (1 - k_0 M)^{-1}$. -/
theorem norm_oneSubViscoelasticMemoryCLE_symm_le (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g)
    (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M) :
    ‖((oneSubViscoelasticMemoryCLE hg hb hM hbM hg_nn hl).symm :
        Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν))‖ ≤
      (1 - (∫ s in Ioi (0 : ℝ), g s) * M)⁻¹ := by
  rw [oneSubViscoelasticMemoryCLE_def]
  refine (norm_oneSubSpatialMultiplierTemporalConvCLE_symm_le
    (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM
    (by rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm]; linarith)).trans_eq ?_
  rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm]

/-- Viscoelastic stability bound $\|u\| \le (1 - k_0 M)^{-1}\|u - \mathcal{G}_{g_+, b} u\|$. -/
theorem norm_le_inv_one_sub_mul_norm_sub_viscoelasticMemoryL2CLM
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) (hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), g s) * M)
    (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) : ‖u‖ ≤ (1 - (∫ s in Ioi (0 : ℝ), g s) * M)⁻¹ *
      ‖u - viscoelasticMemoryL2CLM hg hb hM hbM u‖ := by
  rw [viscoelasticMemoryL2CLM_def]
  refine (norm_le_inv_one_sub_mul_norm_sub_spatialMultiplierTemporalConvL2CLM
    (integrable_causalHalfLineExt_iff.mpr hg) hb hM hbM
    (by rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm]; linarith) u).trans_eq ?_
  rw [integral_abs_causalHalfLineExt_eq_Ioi hg_nn, mul_comm M]
end ViscoelasticMemory

/-! ### Exponential Memory Kernels and Unit Solidness Threshold Witnesses -/

section ExponentialMemoryThresholds
/-- Exponential viscoelastic memory kernel $g_\alpha(s) = \alpha e^{-s}$. -/
def expMemoryKernel (α : ℝ) (s : ℝ) : ℝ := α * Real.exp (-s)

/-- Definitional formula for `MeasureTheory.expMemoryKernel`. -/
lemma expMemoryKernel_def (α : ℝ) : expMemoryKernel α = fun s ↦ α * Real.exp (-s) := by rfl

/-- Pointwise evaluation of `MeasureTheory.expMemoryKernel`. -/
@[simp, grind =] theorem expMemoryKernel_apply (α : ℝ) (s : ℝ) :
    expMemoryKernel α s = α * Real.exp (-s) := by rfl

/-- Integrability of `MeasureTheory.expMemoryKernel` on $(0, \infty)$. -/
theorem integrableOn_Ioi_expMemoryKernel (α : ℝ) :
    IntegrableOn (expMemoryKernel α) (Ioi (0 : ℝ)) volume :=
  (integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul α

/-- Integrability of `MeasureTheory.expMemoryKernel` on $[0, \infty)$. -/
theorem integrableOn_Ici_expMemoryKernel (α : ℝ) :
    IntegrableOn (expMemoryKernel α) (Ici (0 : ℝ)) volume := by
  rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]; exact integrableOn_Ioi_expMemoryKernel α

/-- Exact half-line integral $\int_{(0, \infty)} \alpha e^{-s}\,\mathrm{d}s = \alpha$. -/
theorem integral_Ioi_expMemoryKernel (α : ℝ) : ∫ s in Ioi (0 : ℝ), expMemoryKernel α s = α := by
  simp_rw [expMemoryKernel_apply, integral_const_mul, integral_exp_neg_Ioi, neg_zero, Real.exp_zero,
    mul_one]

/-- Exact half-line integral $\int_{[0, \infty)} \alpha e^{-s}\,\mathrm{d}s = \alpha$. -/
theorem integral_Ici_expMemoryKernel (α : ℝ) : ∫ s in Ici (0 : ℝ), expMemoryKernel α s = α := by
  rw [← restrict_Ioi_eq_restrict_Ici]; exact integral_Ioi_expMemoryKernel α

/-- Exact $L^1(\mathbb{R})$ norm $\int_{\mathbb{R}} |(g_\alpha)_+(s)|\,\mathrm{d}s = |\alpha|$. -/
theorem integral_abs_causalHalfLineExt_expMemoryKernel (α : ℝ) :
    ∫ s : ℝ, |causalHalfLineExt (expMemoryKernel α) s| = |α| := by
  rw [integral_abs_causalHalfLineExt]
  have h_abs : (fun s : ℝ ↦ |expMemoryKernel α s|) = expMemoryKernel |α| := by
    ext s; rw [expMemoryKernel_apply, expMemoryKernel_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [h_abs, integral_Ici_expMemoryKernel]

/-- Subcritical kernel $g(s) = \tfrac{1}{2}e^{-s}$ with $b \equiv 1$ is $\nu$-contractive. -/
theorem isContractiveTemporalMultiplier_expMemoryKernel_half {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) : IsContractiveTemporalMultiplier ν
      (causalHalfLineExt (fun s ↦ (1 / 2 : ℝ) * Real.exp (-s))) (fun _ ↦ 1) := by
  change IsContractiveTemporalMultiplier ν (causalHalfLineExt (expMemoryKernel (1 / 2)))
    (fun _ ↦ (1 : ℝ))
  refine ⟨integrable_causalHalfLineExt_iff.mpr (integrableOn_Ici_expMemoryKernel (1 / 2)),
    aestronglyMeasurable_const, 1, zero_le_one, Eventually.of_forall fun _ ↦ by norm_num, ?_⟩
  rw [integral_abs_causalHalfLineExt_expMemoryKernel]; norm_num

/-- For any $\sigma$-finite $\nu \neq 0$, $L^2(\mathrm{volume} \otimes \nu)$ is nontrivial. -/
theorem nontrivial_Lp_two_volume_prod {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SigmaFinite ν] (hν : ν ≠ 0) :
    Nontrivial (Lp ℝ 2 ((volume : Measure ℝ).prod ν)) := by
  have h_univ : ν univ ≠ 0 := fun h0 ↦ hν (Measure.measure_univ_eq_zero.mp h0)
  have h_union : ν (⋃ n : ℕ, spanningSets ν n) ≠ 0 := by rwa [iUnion_spanningSets]
  obtain ⟨n, hn_pos⟩ : ∃ n : ℕ, ν (spanningSets ν n) ≠ 0 := by
    by_contra! hall; exact h_union (measure_iUnion_null hall)
  let S : Set (ℝ × Y) := Ioo 0 1 ×ˢ spanningSets ν n
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod (measurableSet_spanningSets ν n)
  have hS_eq : ((volume : Measure ℝ).prod ν) S = ν (spanningSets ν n) := by
    simp [S, Measure.prod_prod, Real.volume_Ioo]
  have hS_lt : ((volume : Measure ℝ).prod ν) S < ⊤ := hS_eq ▸ measure_spanningSets_lt_top ν n
  have hS_ne : ((volume : Measure ℝ).prod ν) S ≠ 0 := hS_eq ▸ hn_pos
  let u : Lp ℝ 2 ((volume : Measure ℝ).prod ν) := indicatorConstLp 2 hS_meas hS_lt.ne (1 : ℝ)
  refine ⟨⟨u, 0, fun hu0 ↦ ?_⟩⟩
  have hnorm : ‖u‖ = 0 := by rw [hu0, norm_zero]
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Measure.real_def] at hnorm
  simp only [norm_one, ENNReal.toReal_ofNat, one_div, one_mul] at hnorm
  linarith [Real.rpow_pos_of_pos (ENNReal.toReal_pos hS_ne hS_lt.ne) (2 : ℝ)⁻¹]

/-- Non-vacuous viscoelastic isomorphism witness at $\alpha = 1/2$ for $\nu \neq 0$. -/
theorem exists_ne_zero_viscoelastic_expMemoryKernel_half {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SigmaFinite ν] (hν : ν ≠ 0) :
    ∃ (e : Lp ℝ 2 ((volume : Measure ℝ).prod ν) ≃L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν))
      (u : Lp ℝ 2 ((volume : Measure ℝ).prod ν)), u ≠ 0 ∧ e u ≠ 0 ∧
      ‖(e.symm :
        Lp ℝ 2 ((volume : Measure ℝ).prod ν) →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν))‖ ≤ 2 := by
  have hnt : Nontrivial (Lp ℝ 2 ((volume : Measure ℝ).prod ν)) := nontrivial_Lp_two_volume_prod hν
  obtain ⟨u, hu⟩ := exists_ne (0 : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] expMemoryKernel (1 / 2) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hl : 0 < 1 - (∫ s in Ioi (0 : ℝ), expMemoryKernel (1 / 2) s) * (1 : ℝ) := by
    rw [integral_Ioi_expMemoryKernel]; norm_num
  let e := oneSubViscoelasticMemoryCLE (ν := ν) (integrableOn_Ici_expMemoryKernel (1 / 2))
    (b := fun _ : Y ↦ (1 : ℝ)) aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ ↦ by norm_num) hg_nn hl
  refine ⟨e, u, hu, fun heu ↦ hu (e.injective (by simpa using heu)), ?_⟩
  refine (norm_oneSubViscoelasticMemoryCLE_symm_le (ν := ν)
    (integrableOn_Ici_expMemoryKernel (1 / 2)) aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ ↦ by norm_num) hg_nn hl).trans ?_
  rw [integral_Ioi_expMemoryKernel]; norm_num

/-- **Supercritical threshold violation** at $\alpha = 2$, $b \equiv 1$ whenever $\nu \neq 0$. -/
theorem not_isContractiveTemporalMultiplier_expMemoryKernel_two {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (hν : ν ≠ 0) : ¬ IsContractiveTemporalMultiplier ν
      (causalHalfLineExt (fun s ↦ (2 : ℝ) * Real.exp (-s))) (fun _ ↦ 1) := by
  rintro ⟨-, -, M, -, hbM, hcontr⟩
  have hne : Filter.NeBot (ae ν) := ae_neBot.mpr hν
  obtain ⟨_, hy⟩ := hbM.exists
  have hM1 : 1 ≤ M := by simpa using hy
  have hint : (∫ s : ℝ, |causalHalfLineExt (fun s ↦ (2 : ℝ) * Real.exp (-s)) s|) = 2 := by
    simpa [expMemoryKernel] using integral_abs_causalHalfLineExt_expMemoryKernel (2 : ℝ)
  rw [hint] at hcontr; linarith

/-- Positive witness of `IsContractiveTemporalMultiplier` on $(\mathbb{R}, \mathrm{volume})$. -/
theorem exists_isContractiveTemporalMultiplier_volume :
    ∃ (K : ℝ → ℝ) (b : ℝ → ℝ), IsContractiveTemporalMultiplier (volume : Measure ℝ) K b :=
  ⟨causalHalfLineExt (fun s ↦ (1 / 2 : ℝ) * Real.exp (-s)), fun _ ↦ 1,
    isContractiveTemporalMultiplier_expMemoryKernel_half (volume : Measure ℝ)⟩

/-- Negative witness of `IsContractiveTemporalMultiplier` on $(\mathbb{R}, \mathrm{volume})$. -/
theorem exists_not_isContractiveTemporalMultiplier_volume :
    ∃ (K : ℝ → ℝ) (b : ℝ → ℝ), ¬ IsContractiveTemporalMultiplier (volume : Measure ℝ) K b :=
  ⟨causalHalfLineExt (fun s ↦ (2 : ℝ) * Real.exp (-s)), fun _ ↦ 1,
    not_isContractiveTemporalMultiplier_expMemoryKernel_two
      (Measure.measure_univ_ne_zero.mp (by simp))⟩
end ExponentialMemoryThresholds
end MeasureTheory
