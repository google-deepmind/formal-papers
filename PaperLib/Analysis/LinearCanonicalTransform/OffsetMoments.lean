/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.Offset
public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Higher-Order Moments, Reductions, and PPR Identity for the 1D OLCT

This module extends `PaperLib.Analysis.LinearCanonicalTransform.Offset` with:

1. **Degenerate `M 0 1 = 0` Schwartz and `L²(ℝ)` evaluations**
   (`MeasureTheory.olct1DSchwartz_apply_of_eq_zero`,
   `MeasureTheory.coeFn_olct1DLIE_toLp_of_eq_zero`), plus Parseval energy conservation
   (`MeasureTheory.integral_norm_sq_olct1D`, `MeasureTheory.integral_norm_sq_olct1DSchwartz`).
2. **Classical zero-offset LCT and Fourier reductions**
   (`MeasureTheory.olct1D_zero_offset`, `MeasureTheory.olct1DSchwartz_zero_offset`,
   `MeasureTheory.olct1DLIE_zero_offset`, `MeasureTheory.olct1D_fourierMatrix`,
   `MeasureTheory.olct1DSchwartz_fourierMatrix`, `MeasureTheory.olct1DLIE_fourierMatrix`).
3. **Higher-order OLCT Plancherel–Parseval–Rayleigh (PPR) identity**
   (`MeasureTheory.olct1D_ppr_identity`, `MeasureTheory.olct1DSchwartz_ppr_identity`,
   `MeasureTheory.exists_olct1D_ppr_witness`) relating `2n`-th frequency moments of `olct1D M p q f`
   to `L²` norms of `n`-th derivatives of chirp-modulated signals.

## Main declarations

* `MeasureTheory.olct1DSchwartz_apply_of_eq_zero`: degenerate (`M 0 1 = 0`) pointwise evaluation of
  `olct1DSchwartz M p q`.
* `MeasureTheory.coeFn_olct1DLIE_toLp_of_eq_zero`: almost-everywhere representation of
  `olct1DLIE M p q` in the degenerate case `M 0 1 = 0`.
* `MeasureTheory.integral_norm_sq_olct1D`, `MeasureTheory.integral_norm_sq_olct1DSchwartz`:
  Parseval energy conservation `∫ w, ‖olct1D M p q f w‖ ^ 2 = ∫ t, ‖f t‖ ^ 2` on `L¹ ∩ L²` (when
  `M 0 1 ≠ 0`) and on `𝓢(ℝ, ℂ)` (for all `M : SL(2, ℝ)`).
* `MeasureTheory.olct1D_zero_offset`, `MeasureTheory.olct1DSchwartz_zero_offset`,
  `MeasureTheory.olct1DLIE_zero_offset`: reduction of the 1D OLCT at zero offsets `(0, 0)` to the
  1D LCT.
* `MeasureTheory.olct1D_fourierMatrix`, `MeasureTheory.olct1DSchwartz_fourierMatrix`,
  `MeasureTheory.olct1DLIE_fourierMatrix`: reduction at `Matrix.SpecialLinearGroup.fourierMatrix`
  and zero offsets `(0, 0)` to the unitary angular Fourier transform.
* `MeasureTheory.olct1D_ppr_identity`, `MeasureTheory.olct1DSchwartz_ppr_identity`,
  `MeasureTheory.exists_olct1D_ppr_witness`: OLCT Plancherel–Parseval–Rayleigh (PPR) identity and
  non-vacuity witness.

## References

* Jia-Yin Peng, Bing-Zhao Li, *The 2p order Heisenberg-Pauli-Weyl uncertainty principles related
  to the offset linear canonical transform*, arXiv:2507.00010 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv MatrixGroups NNReal Real Topology

namespace MeasureTheory

/-! ### Private helpers -/

private lemma lp2_eq_of_schwartz_m
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : 𝓢(ℝ, ℂ), T₁ (φ.toLp 2) = T₂ (φ.toLp 2))
    (f : Lp ℂ 2 (volume : Measure ℝ)) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

private lemma sl2_det_eq_one_m (M : SL(2, ℝ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]

private lemma sl2_entry_one_one_ne_zero_m {M : SL(2, ℝ)} (hb : M 0 1 = 0) : M 1 1 ≠ 0 := by
  have hdet : M 0 0 * M 1 1 = 1 := by simpa [hb] using sl2_det_eq_one_m M
  exact right_ne_zero_of_mul_eq_one hdet

private lemma lp_norm_sq_eq_integral_m (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)

private lemma bochnerFourier_real_eq_m (g : ℝ → ℂ) (σ : ℝ) :
    bochnerFourier g σ =
      ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
        ∫ x : ℝ, Complex.exp (-(((x * σ : ℝ) : ℂ) * Complex.I)) * g x := by
  rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one, Complex.real_smul]
  congr 1
  · have hr : (2 * π : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * π))⁻¹ := by
      rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg Real.two_pi_pos.le, ← Real.sqrt_eq_rpow]
    exact_mod_cast hr
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm σ x, neg_mul]

/-! ### Degenerate case, `L²` representation, and Parseval energy conservation -/

section DegenerateAndParseval

/-- Pointwise evaluation of `olct1DSchwartz M p q` in the degenerate case `M 0 1 = 0`. -/
theorem olct1DSchwartz_apply_of_eq_zero {M : SL(2, ℝ)} (hb : M 0 1 = 0) (p q : ℝ)
    (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    olct1DSchwartz M p q f w =
      (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 + w * q : ℝ) : ℂ) * Complex.I) *
        f (M 1 1 * w - M 1 1 * p) := by
  rw [olct1DSchwartz_apply, lct1DSchwartz_apply_of_eq_zero hb]
  have harg : M 1 1 * (w - p) = M 1 1 * w - M 1 1 * p := by ring
  rw [harg]
  have hexp :
      Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 + w * q : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        ((((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
          f (M 1 1 * w - M 1 1 * p))
      = (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          (Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
          f (M 1 1 * w - M 1 1 * p) := by ring
    _ = _ := by rw [hexp]

private lemma coeFn_lct1DLIE_of_eq_zero_m {M : SL(2, ℝ)} (hb : M 0 1 = 0)
    {f : ℝ → ℂ} (hf₂ : MemLp f 2 volume) :
    ⇑(lct1DLIE M (hf₂.toLp f)) =ᵐ[volume]
      fun u : ℝ ↦ (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((M 1 0 * M 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f (M 1 1 * u) := by
  have hd : M 1 1 ≠ 0 := sl2_entry_one_one_ne_zero_m hb
  let c : ℂ := (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|M 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hcomp : lct1DLIE M (hf₂.toLp f) =
      c • chirpMulLIE (M 1 0 * M 1 1) (scaleLIE (M 1 1)⁻¹ (inv_ne_zero hd) (hf₂.toLp f)) := by
    have hfn := lct1DLIE_unique M
      (U := fun g ↦ c • chirpMulLIE (M 1 0 * M 1 1) (scaleLIE (M 1 1)⁻¹ (inv_ne_zero hd) g))
      (Continuous.const_smul
        ((chirpMulLIE (M 1 0 * M 1 1)).continuous.comp
          (scaleLIE (M 1 1)⁻¹ (inv_ne_zero hd)).continuous) c)
      (fun φ ↦ by
        have hs := scaleLIE_toLp (M 1 1)⁻¹ (inv_ne_zero hd) φ
        have hc' := chirpMulLIE_toLp (M 1 0 * M 1 1) (scaleCLE (M 1 1)⁻¹ (inv_ne_zero hd) φ)
        have hsmul := (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul c
          (chirpMulCLE (M 1 0 * M 1 1) (scaleCLE (M 1 1)⁻¹ (inv_ne_zero hd) φ))
        rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at hsmul
        rw [hs, hc', ← hsmul]
        congr 1
        ext u
        rw [lct1DSchwartz_apply_of_eq_zero hb, smul_apply, smul_eq_mul, chirpMulCLE_apply,
          scaleCLE_apply, div_inv_eq_mul, mul_comm u (M 1 1)]
        have habs_inv : |((M 1 1)⁻¹)| ^ (-(1 / 2 : ℝ)) = |M 1 1| ^ (1 / 2 : ℝ) := by
          rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), neg_neg]
        rw [habs_inv]
        have hne : ((|M 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hd) _).ne'
        dsimp only [c]
        field_simp [hne])
    exact (congrFun hfn (hf₂.toLp f)).symm
  rw [hcomp]
  have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ (M 1 1)⁻¹⁻¹ • u) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (inv_ne_zero hd))
  have hsmul := Lp.coeFn_smul c
    (chirpMulLIE (M 1 0 * M 1 1) (scaleLIE (M 1 1)⁻¹ (inv_ne_zero hd) (hf₂.toLp f)))
  have hchirp := coeFn_chirpMulLIE (M 1 0 * M 1 1)
    (scaleLIE (M 1 1)⁻¹ (inv_ne_zero hd) (hf₂.toLp f))
  have hscale_eq : scaleLIE (M 1 1)⁻¹ (inv_ne_zero hd) (hf₂.toLp f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (M 1 1)⁻¹⁻¹ (inv_ne_zero (inv_ne_zero hd)) (hf₂.toLp f) :=
    scaleLIE_eq_dilateLinearIsometryEquiv (M 1 1)⁻¹ (inv_ne_zero hd) ▸ rfl
  have hscale := hscale_eq ▸
    Lp.coeFn_dilateLinearIsometryEquiv (M 1 1)⁻¹⁻¹ (inv_ne_zero (inv_ne_zero hd)) (hf₂.toLp f)
  have hf_comp := hqmp.ae_eq_comp hf₂.coeFn_toLp
  filter_upwards [hsmul, hchirp, hscale, hf_comp] with u h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h4
  rw [h1, Pi.smul_apply, h2, h3, h4, inv_inv, Module.finrank_self, Nat.cast_one, smul_eq_mul,
    Complex.real_smul, smul_eq_mul]
  have hpow : (|M 1 1| ^ (1 / 2 : ℝ) : ℝ) = |M 1 1| ^ ((1 : ℝ) / 2) := rfl
  have hne : ((|M 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hd) _).ne'
  dsimp only [c]
  rw [hpow]
  field_simp [hne]

/-- Almost-everywhere representation of `olct1DLIE M p q (hf₂.toLp f)` in the degenerate case
`M 0 1 = 0`. -/
theorem coeFn_olct1DLIE_toLp_of_eq_zero {M : SL(2, ℝ)} (hb : M 0 1 = 0) (p q : ℝ)
    {f : ℝ → ℂ} (hf₂ : MemLp f 2 volume) :
    ⇑(olct1DLIE M p q (hf₂.toLp f)) =ᵐ[volume] fun w : ℝ ↦
      (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 + w * q : ℝ) : ℂ) * Complex.I) *
        f (M 1 1 * w - M 1 1 * p) := by
  have hqmp : QuasiMeasurePreserving (fun w : ℝ ↦ w - p) volume volume := by
    simpa only [← sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-p)).quasiMeasurePreserving
  have hmod := coeFn_modulateLIE q (translateLIE p (lct1DLIE M (hf₂.toLp f)))
  have htr := coeFn_translateLIE p (lct1DLIE M (hf₂.toLp f))
  have hlct := hqmp.ae_eq_comp (coeFn_lct1DLIE_of_eq_zero_m hb hf₂)
  rw [olct1DLIE_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  filter_upwards [hmod, htr, hlct] with w h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3]
  have harg : M 1 1 * (w - p) = M 1 1 * w - M 1 1 * p := by ring
  rw [harg]
  have hexp :
      Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 + w * q : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        ((((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
          f (M 1 1 * w - M 1 1 * p))
      = (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          (Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((M 1 0 * M 1 1 * (w - p) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
          f (M 1 1 * w - M 1 1 * p) := by ring
    _ = _ := by rw [hexp]

/-- **Parseval Energy Conservation** for `olct1D` in the nondegenerate case `M 0 1 ≠ 0`: for every
`f ∈ L¹(ℝ) ∩ L²(ℝ)`, `∫ w, ‖olct1D M p q f w‖ ^ 2 = ∫ t, ‖f t‖ ^ 2`. -/
theorem integral_norm_sq_olct1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ w : ℝ, ‖olct1D M p q f w‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hL : ∫ w : ℝ, ‖olct1D M p q f w‖ ^ 2 =
      ∫ w : ℝ, ‖(olct1DLIE M p q (hf₂.toLp f)) w‖ ^ 2 :=
    integral_congr_ae ((coeFn_olct1DLIE_toLp hb p q hf₁ hf₂).symm.mono fun w hw ↦ by
      dsimp only; rw [hw])
  have hR : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ t : ℝ, ‖(hf₂.toLp f) t‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.symm.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hL, hR, ← lp_norm_sq_eq_integral_m, ← lp_norm_sq_eq_integral_m, norm_olct1DLIE]

/-- **Parseval Energy Conservation on Schwartz Space** for `olct1DSchwartz M p q` across all
`M : SL(2, ℝ)` and `p q : ℝ`. -/
theorem integral_norm_sq_olct1DSchwartz (M : SL(2, ℝ)) (p q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ∫ w : ℝ, ‖olct1DSchwartz M p q f w‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hL : ∫ w : ℝ, ‖olct1DSchwartz M p q f w‖ ^ 2 =
      ∫ w : ℝ, ‖(olct1DLIE M p q (f.toLp 2)) w‖ ^ 2 := by
    rw [olct1DLIE_toLp]
    exact integral_congr_ae
      (((olct1DSchwartz M p q f).coeFn_toLp (p := 2) (by norm_num) volume).symm.mono fun w hw ↦
        by dsimp only; rw [hw])
  have hR : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ t : ℝ, ‖(f.toLp 2) t‖ ^ 2 :=
    integral_congr_ae
      ((f.coeFn_toLp (p := 2) (by norm_num) volume).symm.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hL, hR, ← lp_norm_sq_eq_integral_m, ← lp_norm_sq_eq_integral_m, norm_olct1DLIE]

end DegenerateAndParseval

/-! ### Classical zero-offset LCT and Fourier reductions -/

section ClassicalReductions

/-- At zero offsets `(0, 0)` with `M 0 1 ≠ 0`, `olct1D M 0 0 f w` reduces to the LCT integral
against `lctKernel1D M`. -/
theorem olct1D_zero_offset (M : SL(2, ℝ)) (f : ℝ → ℂ) (w : ℝ) :
    olct1D M 0 0 f w = ∫ t : ℝ, f t * lctKernel1D M t w := by
  rw [olct1D_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [olctKernel1D_def]
  simp

/-- On `𝓢(ℝ, ℂ)`, `olct1DSchwartz M 0 0` equals `lct1DSchwartz M`. -/
theorem olct1DSchwartz_zero_offset (M : SL(2, ℝ)) :
    olct1DSchwartz M 0 0 = lct1DSchwartz M := by
  ext f w
  rw [olct1DSchwartz_apply]
  simp

/-- On `Lp ℂ 2 (volume : Measure ℝ)`, `olct1DLIE M 0 0` equals `lct1DLIE M`. -/
theorem olct1DLIE_zero_offset (M : SL(2, ℝ)) :
    olct1DLIE M 0 0 = lct1DLIE M :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz_m
    (olct1DLIE M 0 0).continuous (lct1DLIE M).continuous
    (fun φ ↦ by rw [olct1DLIE_toLp, lct1DLIE_toLp, olct1DSchwartz_zero_offset])

/-- At `Matrix.SpecialLinearGroup.fourierMatrix` and zero offsets `(0, 0)`, `olct1D` reduces to
`exp(-i π / 4) * bochnerFourier f w`. -/
theorem olct1D_fourierMatrix (f : ℝ → ℂ) (w : ℝ) :
    olct1D Matrix.SpecialLinearGroup.fourierMatrix 0 0 f w =
      Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) * bochnerFourier f w := by
  rw [olct1D_zero_offset, bochnerFourier_real_eq_m, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [lctKernel1D_def, Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one,
    lctNormConst_eq one_ne_zero, lctPhaseFactor_of_pos one_pos,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_one_one]
  simp only [abs_one, Real.one_rpow, Complex.ofReal_one, mul_one, zero_mul, zero_div, div_one,
    Complex.ofReal_zero, Complex.exp_zero]
  rw [mul_comm w t]
  ring

/-- On `𝓢(ℝ, ℂ)`, `olct1DSchwartz fourierMatrix 0 0` reduces to
`exp(-i π / 4) • angularFourierCLE`. -/
theorem olct1DSchwartz_fourierMatrix (f : 𝓢(ℝ, ℂ)) :
    olct1DSchwartz Matrix.SpecialLinearGroup.fourierMatrix 0 0 f =
      Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) • angularFourierCLE f := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  ext w
  rw [olct1DSchwartz_apply_of_ne_zero hb, ← olct1D_def, olct1D_fourierMatrix, smul_apply,
    smul_eq_mul, angularFourierCLE_apply, bochnerFourier_real_eq_m, Module.finrank_self, pow_one]
  congr 2
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm t w, mul_comm]

/-- On `Lp ℂ 2 (volume : Measure ℝ)`, `olct1DLIE fourierMatrix 0 0` reduces to
`exp(-i π / 4) • angularFourierLIE`. -/
theorem olct1DLIE_fourierMatrix (f : Lp ℂ 2 (volume : Measure ℝ)) :
    olct1DLIE Matrix.SpecialLinearGroup.fourierMatrix 0 0 f =
      Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) • angularFourierLIE f :=
  lp2_eq_of_schwartz_m (olct1DLIE Matrix.SpecialLinearGroup.fourierMatrix 0 0).continuous
    (Continuous.const_smul angularFourierLIE.continuous
      (Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I))))
    (fun φ ↦ by
      have hsmul := (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul
        (Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I))) (angularFourierCLE φ)
      rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at hsmul
      rw [Pi.smul_apply, olct1DLIE_toLp, olct1DSchwartz_fourierMatrix, hsmul,
        angularFourierLIE_toLp])
    f

end ClassicalReductions

/-! ### OLCT Plancherel–Parseval–Rayleigh (PPR) identity -/

section PPRIdentity

private lemma coeFn_bochnerPlancherelEquiv_iteratedDeriv_m
    {G : ℝ → ℂ} {n : ℕ} (hG₁ : Integrable G volume) (hcd : ContDiff ℝ n G)
    (hder : ∀ k ≤ n, MemLp (iteratedDeriv k G) 2 volume) :
    ∀ k (hk : k ≤ n),
      ⇑(Lp.bochnerPlancherelEquiv ℝ ℂ ((hder k hk).toLp (iteratedDeriv k G))) =ᵐ[volume]
        fun σ : ℝ ↦ ((σ : ℂ) * Complex.I) ^ k * bochnerFourier G σ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 := hG₁.coeFn_bochnerPlancherelEquiv_toLp (hder 0 hk)
    filter_upwards [h0] with σ hσ
    simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hσ
  | succ k ih =>
    intro hkn
    have hk : k ≤ n := Nat.le_of_succ_le hkn
    have hk_lt : (k : WithTop ℕ∞) < n := by exact_mod_cast Nat.lt_of_succ_le hkn
    have hdiff : Differentiable ℝ (iteratedDeriv k G) :=
      hcd.differentiable_iteratedDeriv k hk_lt
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ iteratedDeriv k G (x + t • (1 : ℝ)))
          (iteratedDeriv (k + 1) G x) 0 := fun x ↦ by
      have hx : HasDerivAt (iteratedDeriv k G) (iteratedDeriv (k + 1) G x) x := by
        rw [iteratedDeriv_succ]
        exact (hdiff x).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add x
      have hcomp_deriv := hx.scomp_of_eq 0 hlin (add_zero x).symm
      rw [one_smul] at hcomp_deriv
      simpa only [Function.comp_def, smul_eq_mul, mul_one] using hcomp_deriv
    have hfour_step := coeFn_fourier_toLp_of_hasDerivAt_line (E := ℝ) (v := (1 : ℝ))
      (hder k hk) (hder (k + 1) hkn) hderiv
    let c : ℝ := (2 * π)⁻¹
    have hc : c ≠ 0 := by positivity
    have hqmp : QuasiMeasurePreserving (fun σ : ℝ ↦ c • σ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hc
    let g₁ : Lp ℂ 2 (volume : Measure ℝ) := (hder (k + 1) hkn).toLp (iteratedDeriv (k + 1) G)
    let g₀ : Lp ℂ 2 (volume : Measure ℝ) := (hder k hk).toLp (iteratedDeriv k G)
    have h1 : ⇑(Lp.bochnerPlancherelEquiv ℝ ℂ g₁) =ᵐ[volume]
        fun σ : ℝ ↦ (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          ⇑(𝓕 g₁ : Lp ℂ 2 (volume : Measure ℝ)) (c • σ) := by
      rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
      exact Lp.coeFn_dilateLinearIsometryEquiv c hc (𝓕 g₁)
    have h0 : ⇑(Lp.bochnerPlancherelEquiv ℝ ℂ g₀) =ᵐ[volume]
        fun σ : ℝ ↦ (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          ⇑(𝓕 g₀ : Lp ℂ 2 (volume : Measure ℝ)) (c • σ) := by
      rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
      exact Lp.coeFn_dilateLinearIsometryEquiv c hc (𝓕 g₀)
    have hstep := hqmp.ae_eq_comp hfour_step
    have hIH := ih hk
    filter_upwards [h1, h0, hstep, hIH] with σ hσ1 hσ0 hσs hσih
    dsimp only [Function.comp_apply] at hσs
    rw [hσ1, hσs]
    have hcomm :
        (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          ((2 * π * Complex.I * ⟪c • σ, (1 : ℝ)⟫_ℝ) *
            ⇑(𝓕 g₀ : Lp ℂ 2 (volume : Measure ℝ)) (c • σ)) =
          (2 * π * Complex.I * ⟪c • σ, (1 : ℝ)⟫_ℝ) *
            ((|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
              ⇑(𝓕 g₀ : Lp ℂ 2 (volume : Measure ℝ)) (c • σ)) := by
      rw [Complex.real_smul, Complex.real_smul]
      ring
    rw [hcomm, ← hσ0, hσih]
    have hinner : (2 * π * Complex.I * (⟪c • σ, (1 : ℝ)⟫_ℝ : ℂ)) = (σ : ℂ) * Complex.I := by
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      dsimp only [c]
      have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast
      field_simp [hpi]
    rw [hinner, pow_succ]
    ring

private lemma integral_pow_mul_norm_bochnerFourier_sq_m
    {G : ℝ → ℂ} {n : ℕ} (hG₁ : Integrable G volume) (hcd : ContDiff ℝ n G)
    (hder : ∀ k ≤ n, MemLp (iteratedDeriv k G) 2 volume) :
    ∫ σ : ℝ, σ ^ (2 * n) * ‖bochnerFourier G σ‖ ^ 2 =
      ∫ t : ℝ, ‖iteratedDeriv n G t‖ ^ 2 := by
  let gn : Lp ℂ 2 (volume : Measure ℝ) := (hder n le_rfl).toLp (iteratedDeriv n G)
  have hfour := coeFn_bochnerPlancherelEquiv_iteratedDeriv_m hG₁ hcd hder n le_rfl
  have hL : ∫ σ : ℝ, σ ^ (2 * n) * ‖bochnerFourier G σ‖ ^ 2 =
      ∫ σ : ℝ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ gn) σ‖ ^ 2 := by
    refine integral_congr_ae (hfour.symm.mono fun σ hσ ↦ ?_)
    dsimp only [gn] at hσ ⊢
    rw [← hσ, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm n 2, (even_two_mul n).pow_abs]
  have hR : ∫ t : ℝ, ‖iteratedDeriv n G t‖ ^ 2 = ∫ t : ℝ, ‖gn t‖ ^ 2 :=
    integral_congr_ae ((hder n le_rfl).coeFn_toLp.symm.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hL, hR, ← lp_norm_sq_eq_integral_m, ← lp_norm_sq_eq_integral_m,
    Lp.norm_bochnerPlancherelEquiv]

private lemma norm_olct1D_apply_add_mul_sq_m {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (f : ℝ → ℂ) (ξₘ σ : ℝ) :
    let G : ℝ → ℂ := fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s
    ‖olct1D M p q f (ξₘ + M 0 1 * σ)‖ ^ 2 =
      |M 0 1|⁻¹ * ‖bochnerFourier G σ‖ ^ 2 := by
  intro G
  let ξ : ℝ := ξₘ + M 0 1 * σ
  let pre : ℂ :=
    Complex.exp (((q * ξ : ℝ) : ℂ) * Complex.I) *
      lctPhaseFactor (M 0 1) *
      Complex.exp (((M 1 1 * (ξ - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
      ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have holct : olct1D M p q f ξ = pre * bochnerFourier G σ := by
    rw [olct1D_def, bochnerFourier_real_eq_m, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [G, pre]
    rw [olctKernel1D_def, lctKernel1D_def, lctNormConst_eq hb]
    have hexp_t :
        Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((((ξ - p) * t / M 0 1 : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((t * σ : ℝ) : ℂ) * Complex.I)) *
            (Complex.exp (-((ξₘ - p) / M 0 1 * t : ℝ) * Complex.I) *
              Complex.exp ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hreal :
          M 0 0 * t ^ 2 / (2 * M 0 1) + -((ξ - p) * t / M 0 1) =
            -(t * σ) + (-((ξₘ - p) / M 0 1 * t)) + M 0 0 / (2 * M 0 1) * t ^ 2 := by
        dsimp only [ξ]
        field_simp [hb]
        ring
      have hcast := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
      simpa only [Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul, add_assoc] using hcast
    calc f t *
          (Complex.exp (((q * ξ : ℝ) : ℂ) * Complex.I) *
            (lctPhaseFactor (M 0 1) *
              ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((((ξ - p) * t / M 0 1 : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((M 1 1 * (ξ - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)))
        = (Complex.exp (((q * ξ : ℝ) : ℂ) * Complex.I) *
            lctPhaseFactor (M 0 1) *
            Complex.exp (((M 1 1 * (ξ - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
            ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹) *
            ((Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((((ξ - p) * t / M 0 1 : ℝ) : ℂ) * Complex.I))) * f t) := by
          ring
      _ = _ := by rw [hexp_t]; ring
  have hpre_norm : ‖pre‖ = |M 0 1| ^ (-(1 / 2 : ℝ)) := by
    dsimp only [pre]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_lctPhaseFactor hb,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb) _), one_mul, one_mul, one_mul]
  rw [holct, norm_mul, mul_pow, hpre_norm, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg _)]
  have hexp_neg1 : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
  rw [hexp_neg1, Real.rpow_neg_one]

/-- **OLCT Plancherel–Parseval–Rayleigh (PPR) Identity** on `L¹(ℝ)` in the nondegenerate regime
`M 0 1 ≠ 0`: for any `n : ℕ` and `ξₘ : ℝ`, if `f ∈ L¹(ℝ)` and the chirp-modulated signal
`g_β(s) = exp(-i ((ξₘ - p) / b) s) exp(i (a / (2b)) s²) f(s)` is `C^n` with square-integrable
derivatives through order `n` (which in particular gives `f ∈ L²(ℝ)` at `k = 0`), then
`∫ ξ, (ξ - ξₘ) ^ (2 * n) * ‖olct1D M p q f ξ‖ ^ 2 =`
`b ^ (2 * n) * ∫ t, ‖iteratedDeriv n g_β t‖ ^ 2`. -/
theorem olct1D_ppr_identity {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ} (ξₘ : ℝ)
    (n : ℕ) (hf₁ : Integrable f volume)
    (hcd : ContDiff ℝ n (fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s))
    (hder : ∀ k ≤ n, MemLp (iteratedDeriv k (fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s))
      2 volume) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * n) * ‖olct1D M p q f ξ‖ ^ 2 =
      (M 0 1) ^ (2 * n) * ∫ t : ℝ, ‖iteratedDeriv n (fun s : ℝ ↦
        Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
          Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) *
          f s) t‖ ^ 2 := by
  let G : ℝ → ℂ := fun s : ℝ ↦
    Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
      Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s
  have hG_cont : Continuous (fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I)) := by
    fun_prop
  have hG₁ : Integrable G volume :=
    hf₁.norm.mono' (hG_cont.aestronglyMeasurable.mul hf₁.aestronglyMeasurable)
      (.of_forall fun s ↦ by
        dsimp only [G]
        rw [norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, one_mul, one_mul])
  have hppr_fourier := integral_pow_mul_norm_bochnerFourier_sq_m hG₁ hcd hder
  rw [← integral_add_left_eq_self (fun ξ : ℝ ↦ (ξ - ξₘ) ^ (2 * n) * ‖olct1D M p q f ξ‖ ^ 2) ξₘ]
  have hshift :
      ∫ y : ℝ, ((ξₘ + y) - ξₘ) ^ (2 * n) * ‖olct1D M p q f (ξₘ + y)‖ ^ 2 =
        ∫ y : ℝ, y ^ (2 * n) * ‖olct1D M p q f (ξₘ + y)‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left]
  rw [hshift]
  have hcomp := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ y ^ (2 * n) * ‖olct1D M p q f (ξₘ + y)‖ ^ 2) (M 0 1)
  have habs_ne : |M 0 1| ≠ 0 := abs_ne_zero.mpr hb
  have hscale_eq :
      ∫ y : ℝ, y ^ (2 * n) * ‖olct1D M p q f (ξₘ + y)‖ ^ 2 =
        |M 0 1| *
          ∫ σ : ℝ, (M 0 1 * σ) ^ (2 * n) * ‖olct1D M p q f (ξₘ + M 0 1 * σ)‖ ^ 2 := by
    rw [hcomp, smul_eq_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ habs_ne, one_mul]
  rw [hscale_eq, ← integral_const_mul]
  have hint_eq :
      ∫ σ : ℝ, |M 0 1| *
          ((M 0 1 * σ) ^ (2 * n) * ‖olct1D M p q f (ξₘ + M 0 1 * σ)‖ ^ 2) =
        ∫ σ : ℝ, (M 0 1) ^ (2 * n) * (σ ^ (2 * n) * ‖bochnerFourier G σ‖ ^ 2) := by
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    dsimp only
    rw [norm_olct1D_apply_add_mul_sq_m hb p q f ξₘ σ, mul_pow]
    calc |M 0 1| *
          ((M 0 1) ^ (2 * n) * σ ^ (2 * n) *
            (|M 0 1|⁻¹ * ‖bochnerFourier G σ‖ ^ 2))
        = (|M 0 1| * |M 0 1|⁻¹) *
            ((M 0 1) ^ (2 * n) * (σ ^ (2 * n) * ‖bochnerFourier G σ‖ ^ 2)) := by ring
      _ = (M 0 1) ^ (2 * n) * (σ ^ (2 * n) * ‖bochnerFourier G σ‖ ^ 2) := by
          rw [mul_inv_cancel₀ habs_ne, one_mul]
  rw [hint_eq, integral_const_mul, hppr_fourier]

private lemma iterate_lineDerivOp_one_eq_iteratedDeriv_m (φ : 𝓢(ℝ, ℂ)) (k : ℕ) :
    (⇑((∂_{(1 : ℝ)})^[k] φ) : ℝ → ℂ) = iteratedDeriv k (φ : ℝ → ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, ih, fderiv_eq_smul_deriv]
    simp

private noncomputable def pprModChirpSchwartz (M : SL(2, ℝ)) (p ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) :=
  modulateCLE (-((ξₘ - p) / M 0 1)) (chirpMulCLE (M 0 0 / M 0 1) f)

private lemma pprModChirpSchwartz_coe (M : SL(2, ℝ)) (p ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (pprModChirpSchwartz M p ξₘ f : ℝ → ℂ) = fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s := by
  ext s
  dsimp only [pprModChirpSchwartz]
  rw [modulateCLE_apply, chirpMulCLE_apply, ← mul_assoc]
  congr 1
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- **OLCT Plancherel–Parseval–Rayleigh (PPR) Identity on Schwartz Space** `𝓢(ℝ, ℂ)` in the
nondegenerate regime `M 0 1 ≠ 0`. -/
theorem olct1DSchwartz_ppr_identity {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) (f : 𝓢(ℝ, ℂ))
    (ξₘ : ℝ) (n : ℕ) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * n) * ‖olct1DSchwartz M p q f ξ‖ ^ 2 =
      (M 0 1) ^ (2 * n) * ∫ t : ℝ, ‖iteratedDeriv n (fun s : ℝ ↦
        Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
          Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) *
          f s) t‖ ^ 2 := by
  have heq_pt : ∀ ξ : ℝ, (ξ - ξₘ) ^ (2 * n) * ‖olct1DSchwartz M p q f ξ‖ ^ 2 =
      (ξ - ξₘ) ^ (2 * n) * ‖olct1D M p q f ξ‖ ^ 2 := fun ξ ↦ by
    rw [olct1DSchwartz_apply_of_ne_zero hb, ← olct1D_def]
  simp_rw [heq_pt]
  let φ : 𝓢(ℝ, ℂ) := pprModChirpSchwartz M p ξₘ f
  have hφ_coe : (φ : ℝ → ℂ) = _ := pprModChirpSchwartz_coe M p ξₘ f
  have hcd : ContDiff ℝ n (fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s) :=
    hφ_coe ▸ φ.smooth n
  have hder : ∀ k ≤ n, MemLp (iteratedDeriv k (fun s : ℝ ↦
      Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s))
      2 volume := fun k _ ↦ by
    rw [← hφ_coe, ← iterate_lineDerivOp_one_eq_iteratedDeriv_m φ k]
    exact ((∂_{(1 : ℝ)})^[k] φ).memLp 2 (by norm_num) volume
  exact olct1D_ppr_identity hb p q ξₘ n f.integrable hcd hder

/-- Non-vacuity witness for `olct1D_ppr_identity`: for every matrix `M : SL(2, ℝ)`, offset
`p : ℝ`, center `ξₘ : ℝ`, and order `n : ℕ`, the standard Gaussian `s ↦ exp(-s²)` has strictly
positive energy and satisfies all regularity and integrability hypotheses of
`olct1D_ppr_identity`. -/
theorem exists_olct1D_ppr_witness (M : SL(2, ℝ)) (p ξₘ : ℝ) (n : ℕ) :
    ∃ f : 𝓢(ℝ, ℂ),
      (0 < ∫ t : ℝ, ‖f t‖ ^ 2) ∧
      Integrable (f : ℝ → ℂ) volume ∧
      MemLp (f : ℝ → ℂ) 2 volume ∧
      ContDiff ℝ n (fun s : ℝ ↦
        Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
          Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s) ∧
      (∀ k ≤ n, MemLp (iteratedDeriv k (fun s : ℝ ↦
        Complex.exp (-((ξₘ - p) / M 0 1 * s : ℝ) * Complex.I) *
          Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s))
        2 volume) := by
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  let φ : 𝓢(ℝ, ℂ) := pprModChirpSchwartz M p ξₘ f
  have hφ_coe : (φ : ℝ → ℂ) = _ := pprModChirpSchwartz_coe M p ξₘ f
  have hpos : 0 < ∫ t : ℝ, ‖f t‖ ^ 2 := by
    have hcont : Continuous (fun t : ℝ ↦ ‖f t‖ ^ 2) := f.continuous.norm.pow 2
    have hint : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume :=
      (f.memLp 2 (by norm_num) volume).integrable_norm_pow two_ne_zero
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hcont hint
      (fun _ ↦ sq_nonneg _) ?_
    simp [f]
  refine ⟨f, hpos, f.integrable, f.memLp 2 (by norm_num) volume, hφ_coe ▸ φ.smooth n,
    fun k _ ↦ ?_⟩
  rw [← hφ_coe, ← iterate_lineDerivOp_one_eq_iteratedDeriv_m φ k]
  exact ((∂_{(1 : ℝ)})^[k] φ).memLp 2 (by norm_num) volume

end PPRIdentity

end MeasureTheory

end
