module

public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp
public import PaperLib.Analysis.PseudodifferentialHyperbolic.LatticeSymbol
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.Comp
import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Laplacian
import TauCeti.Analysis.Pseudodifferential.Symbol.WeightedSlice
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Global Uniform Composition Symbol Calculus

This module extends TauCeti's compact-spatial-support composition calculus (`Symbol.sharp`,
`Symbol.sharpRemainder`, and `ClassicalSymbol.sharp`) and uniform composition symbol
(`Symbol.uniformSharp`) to global uniform composition remainders, lattice-piece series
representations, and classicality for uniform Hörmander symbols
`a ∈ S^{m'}_{\mathrm{unif}}(ℝⁿ; 𝓛(W, U))` and `b ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))`:

1. **Uniform spatial decay of localized composition slices**: for a smooth compactly supported
   cutoff `φ`, the shifted composition integral `scaledSharp a (cutoffSymbol φ c b) t x ξ` is
   rewritten as the Fourier transform at `c - x` of a smooth `η`-slice `compSlice`. Integrating by
   parts `2n` times yields `(1 + ‖x - c‖)^(2n)` spatial decay uniformly in `c`, `|t| ≤ 2`, `x`,
   and `ξ`.
2. **Uniform spatial decay of remainder derivatives**: differentiating the interpolating family in
   `t` and applying the Leibniz rules for `cutoffSymbol` and `sharpRemainder` lifts the
   `(1 + ‖x - c‖)^(2n)` decay to all mixed derivatives of `a.sharpRemainder (cutoffSymbol φ c b) N`.
3. **Global uniform composition remainders and classicality**: summing over the lattice partition
   `b.latticePiece k` via `Symbol.symbolTsum` defines `Symbol.uniformSharpRemainder` of order
   `m' + m - N`, establishes the lattice-piece series representation
   `Symbol.coefficient_uniformSharp_eq_tsum_latticePiece` and exact asymptotic expansion of
   `Symbol.uniformSharp`, and proves preservation of classicality and principal symbols.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### Smoothness and decay of the translated composition slice -/

section CompSlice

/-- The `η`-slice `a(x, ξ + sη) ∘ 𝓕 (z ↦ φ z • b(z + c, ξ)) η` whose Fourier transform at `c - x`
equals the shifted composition integral `∫ sharpIntegrand a (cutoffSymbol φ c b) s (x, ξ) η dη`. -/
private def compSlice (φ : CoordinateSpace n → ℝ) (c : CoordinateSpace n)
    (a : Symbol n W U m') (b : Symbol n V W m) (s : ℝ) (x ξ η : CoordinateSpace n) :
    V →L[ℂ] U :=
  (a.coefficient (x, ξ + s • η)).comp (𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η)

/-- The shifted composition integral for `cutoffSymbol φ c b` equals the Fourier transform of
`compSlice` evaluated at `c - x`. -/
private lemma integral_sharpIntegrand_cutoffSymbol_eq_fourier_compSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n W U m') (b : Symbol n V W m)
    (s : ℝ) (x ξ : CoordinateSpace n) :
    ∫ η, sharpIntegrand a (cutoffSymbol φ hφ hφs c b) s (x, ξ) η =
      𝓕 (compSlice φ c a b s x ξ) (c - x) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [sharpIntegrand_apply, fourier_cutoffSymbol_slice, compSlice,
    ContinuousLinearMap.comp_smul, Circle.smul_def, smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul]
  congr 3
  rw [real_inner_comm η c, inner_sub_right]
  ring

/-- The translated slice Fourier transform `η ↦ 𝓕 (z ↦ φ z • b(z + c, ξ)) η` is smooth. -/
private lemma contDiff_fourier_translated
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (b : Symbol n V W m) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ fun η ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η := by
  have heq : (fun η ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η) =
      fun η ↦ ∫ z, (𝐞 (-⟪z, η⟫) : ℂ) • (φ z • b.coefficient (z + c, ξ)) := by
    funext η
    rw [Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [Circle.smul_def]
  rw [heq]
  have hchar : ContDiff ℝ ∞ fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) := by
    have h1 : (fun q : CoordinateSpace n × CoordinateSpace n ↦ (𝐞 (-⟪q.2, q.1⟫) : ℂ)) =
        fun q ↦ Complex.exp (↑(2 * π * (-⟪q.2, q.1⟫)) * Complex.I) :=
      funext fun q ↦ Real.fourierChar_apply _
    rw [h1]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const (c := (2 * π : ℝ))).mul
          (ContDiff.inner ℝ contDiff_snd contDiff_fst).neg)).mul contDiff_const)
  refine contDiff_integral_of_compact_support (K := tsupport φ)
    (F := fun q : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 (-⟪q.2, q.1⟫) : ℂ) • (φ q.2 • b.coefficient (q.2 + c, ξ)))
    hφs ?_ fun η z hz ↦ ?_
  · exact hchar.smul ((hφ.comp contDiff_snd).smul
      (b.contDiff_coefficient.comp ((contDiff_snd.add contDiff_const).prodMk contDiff_const)))
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]

/-- `compSlice` is smooth in the integration variable `η`. -/
private lemma contDiff_compSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n W U m') (b : Symbol n V W m)
    (s : ℝ) (x ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ (compSlice φ c a b s x ξ) := by
  let Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  have h1 : ContDiff ℝ ∞ fun η ↦ a.coefficient (x, ξ + s • η) :=
    a.contDiff_coefficient.comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.const_smul s)))
  have h2 : ContDiff ℝ ∞ fun η ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η :=
    contDiff_fourier_translated φ hφ hφs c b ξ
  exact (Φ.contDiff.comp h1).clm_apply h2

/-- First coordinate derivative of `compSlice` in `η`. -/
private lemma coordinateDeriv_singleton_compSlice
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n W U m') (b : Symbol n V W m)
    (s : ℝ) (x ξ η : CoordinateSpace n) (j : Fin n) :
    coordinateDeriv [j] (compSlice φ c a b s x ξ) η =
      s • compSlice φ c (frequencyDeriv j a) b s x ξ η +
        (-(2 * π * Complex.I)) • compSlice (fun z ↦ z j * φ z) c a b s x ξ η := by
  let Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  let f1 : CoordinateSpace n → W →L[ℂ] U := fun η' ↦ a.coefficient (x, ξ + s • η')
  let f2 : CoordinateSpace n → V →L[ℂ] W :=
    fun η' ↦ 𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η'
  have hf1_cd : ContDiff ℝ ∞ f1 :=
    a.contDiff_coefficient.comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.const_smul s)))
  have hf2_cd : ContDiff ℝ ∞ f2 := contDiff_fourier_translated φ hφ hφs c b ξ
  have h1 : HasFDerivAt f1 (fderiv ℝ f1 η) η := (hf1_cd.differentiable (by simp) η).hasFDerivAt
  have h2 : HasFDerivAt f2 (fderiv ℝ f2 η) η := (hf2_cd.differentiable (by simp) η).hasFDerivAt
  have hcomp : HasFDerivAt (compSlice φ c a b s x ξ) _ η := (Φ.hasFDerivAt.comp η h1).clm_apply h2
  have hd1 : fderiv ℝ f1 η (EuclideanSpace.single j 1) =
      s • (frequencyDeriv j a).coefficient (x, ξ + s • η) := by
    have hg : HasFDerivAt (fun ζ ↦ a.coefficient (x, ζ))
        (fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) (ξ + s • η)) (ξ + s • η) :=
      ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable (by simp)
        _).hasFDerivAt
    have hl : HasFDerivAt (fun η' : CoordinateSpace n ↦ ξ + s • η')
        (s • ContinuousLinearMap.id ℝ (CoordinateSpace n)) η := by
      simpa using ((hasFDerivAt_id η).const_smul s).const_add ξ
    have hcomp1 : HasFDerivAt f1
        ((fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) (ξ + s • η)).comp
          (s • ContinuousLinearMap.id ℝ (CoordinateSpace n))) η :=
      by simpa only [Function.comp_def] using hg.comp η hl
    rw [hcomp1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  have hd2 : fderiv ℝ f2 η (EuclideanSpace.single j 1) =
      (-(2 * π * Complex.I)) • 𝓕 (fun z ↦ (z j * φ z) • b.coefficient (z + c, ξ)) η := by
    rw [← coordinateDeriv_nil (f := f2), ← coordinateDeriv_cons]
    exact coordinateDeriv_fourier_translated φ hφ hφs c b ξ η j
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, hd1, hd2, Φ, f1, f2,
    ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    compSlice]
  rw [add_comm]

/-- Uniform-in-`c`, `|s| ≤ R`, `x`, `ξ` rapid decay of `compSlice` in `η`. -/
private lemma exists_norm_compSlice_le
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    {a : Symbol n W U m'} (ha : a.IsUniform) {b : Symbol n V W m} (hb : b.IsUniform)
    {R r : ℝ} (hR : 1 ≤ R) (_hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
      ∀ (x ξ η : CoordinateSpace n),
        ‖compSlice φ c a b s x ξ η‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
  let N : ℕ := ⌈r + |m'|⌉₊
  obtain ⟨Ca, hCa0, hCa⟩ := isUniform_iff.1 ha [] []
  obtain ⟨Cb, hCb0, hCb⟩ := exists_one_add_norm_pow_mul_norm_fourier_translated_le φ hφ hφs hb N
  refine ⟨Ca * 2 ^ (|m'| / 2) * R ^ |m'| * Cb, by positivity, fun c s hs x ξ η ↦ ?_⟩
  have ha_le : ‖a.coefficient (x, ξ + s • η)‖ ≤
      Ca * 2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖) ^ |m'| := by
    have h1 : ‖a.coefficient (x, ξ + s • η)‖ ≤ Ca * (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) := by
      simpa [mixedDeriv_nil_nil] using hCa x (ξ + s • η)
    have h2 : (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) ≤
        2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖s • η‖ ^ 2) ^ (|m'| / 2) :=
      one_add_norm_add_sq_rpow_le_mul m' ξ (s • η)
    have h3 : (1 + ‖s • η‖ ^ 2) ^ (|m'| / 2) ≤ R ^ |m'| * (1 + ‖η‖ ^ 2) ^ (|m'| / 2) := by
      have hsn : ‖s • η‖ ≤ ‖R • η‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hR)]
        gcongr
      refine (Real.rpow_le_rpow (by positivity)
        (show 1 + ‖s • η‖ ^ 2 ≤ 1 + ‖R • η‖ ^ 2 by gcongr) (by positivity)).trans ?_
      simpa only [abs_abs] using one_add_norm_smul_sq_rpow_le hR |m'| η
    have h4 : (1 + ‖η‖ ^ 2) ^ (|m'| / 2) ≤ (1 + ‖η‖) ^ |m'| :=
      one_add_norm_sq_rpow_le_one_add_norm_rpow η (abs_nonneg m')
    calc ‖a.coefficient (x, ξ + s • η)‖
        ≤ Ca * (1 + ‖ξ + s • η‖ ^ 2) ^ (m' / 2) := h1
      _ ≤ Ca * (2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) *
            (R ^ |m'| * (1 + ‖η‖) ^ |m'|)) := by
          gcongr
          exact h2.trans (by gcongr; exact h3.trans (by gcongr))
      _ = Ca * 2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖) ^ |m'| := by
          ring
  have hb_le : ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ ≤
      Cb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖) ^ (-(r + |m'|)) := by
    have hpos : (0 : ℝ) < 1 + ‖η‖ := by positivity
    have hge1 : (1 : ℝ) ≤ 1 + ‖η‖ := by linarith [norm_nonneg η]
    have hN : r + |m'| ≤ (N : ℝ) := Nat.le_ceil _
    have hpow : (1 + ‖η‖) ^ (r + |m'|) ≤ (1 + ‖η‖) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hge1 hN
    have h1 := hCb c η ξ
    have h2 : (1 + ‖η‖) ^ (r + |m'|) * ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ ≤
        Cb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h1
    rw [Real.rpow_neg hpos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hpos _), mul_comm]
    exact h2
  have hξ : (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hη : (1 + ‖η‖) ^ |m'| * (1 + ‖η‖) ^ (-(r + |m'|)) = (1 + ‖η‖) ^ (-r) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  calc ‖compSlice φ c a b s x ξ η‖
      ≤ ‖a.coefficient (x, ξ + s • η)‖ * ‖𝓕 (fun z ↦ φ z • b.coefficient (z + c, ξ)) η‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Ca * 2 ^ (|m'| / 2) * R ^ |m'| * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖η‖) ^ |m'|) *
          (Cb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖) ^ (-(r + |m'|))) := by
        gcongr
    _ = Ca * 2 ^ (|m'| / 2) * R ^ |m'| * Cb *
          ((1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) *
          ((1 + ‖η‖) ^ |m'| * (1 + ‖η‖) ^ (-(r + |m'|))) := by ring
    _ = _ := by rw [hξ, hη]

/-- Rapid `η`-decay for all coordinate derivatives of `compSlice`, uniformly in `c`, `|s| ≤ R`,
`x`, and `ξ`. -/
private lemma exists_norm_coordinateDeriv_compSlice_le (α : List (Fin n)) :
    ∀ (m m' : ℝ) (φ : CoordinateSpace n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
        ∀ {R r : ℝ}, 1 ≤ R → 0 ≤ r →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (s : ℝ), |s| ≤ R →
            ∀ (x ξ η : CoordinateSpace n),
              ‖coordinateDeriv α (compSlice φ c a b s x ξ) η‖ ≤
                C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
  refine List.reverseRecOn α ?_ ?_
  · intro m m' φ hφ hφs a ha b hb R r hR hr
    simpa [coordinateDeriv_nil] using exists_norm_compSlice_le φ hφ hφs ha hb hR hr
  · intro ws j ih m m' φ hφ hφs a ha b hb R r hR hr
    have hψ_cd : ContDiff ℝ ∞ fun z : CoordinateSpace n ↦ z j * φ z :=
      (EuclideanSpace.proj j).contDiff.mul hφ
    have hψ_supp : HasCompactSupport fun z : CoordinateSpace n ↦ z j * φ z := hφs.mul_left
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih m (m' - 1) φ hφ hφs (ha.frequencyDeriv j) hb hR hr
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih m m' (fun z ↦ z j * φ z) hψ_cd hψ_supp ha hb hR hr
    refine ⟨R * C₁ + (2 * π) * C₂, by positivity, fun c s hs x ξ η ↦ ?_⟩
    have hfun : coordinateDeriv [j] (compSlice φ c a b s x ξ) =
        s • compSlice φ c (frequencyDeriv j a) b s x ξ +
          (-(2 * π * Complex.I)) • compSlice (fun z ↦ z j * φ z) c a b s x ξ := by
      funext η'
      exact coordinateDeriv_singleton_compSlice φ hφ hφs c a b s x ξ η' j
    have hcd1 : ContDiff ℝ ws.length (s • compSlice φ c (frequencyDeriv j a) b s x ξ) :=
      ((contDiff_compSlice φ hφ hφs c (frequencyDeriv j a) b s x ξ).const_smul s).of_le
        (by exact_mod_cast le_top)
    have hcd2 : ContDiff ℝ ws.length
        ((-(2 * π * Complex.I)) • compSlice (fun z ↦ z j * φ z) c a b s x ξ) :=
      ((contDiff_compSlice (fun z ↦ z j * φ z) hψ_cd hψ_supp c a b s x ξ).const_smul
        (-(2 * π * Complex.I))).of_le (by exact_mod_cast le_top)
    rw [coordinateDeriv_append, hfun, coordinateDeriv_add ws hcd1 hcd2, Pi.add_apply,
      coordinateDeriv_const_smul, coordinateDeriv_const_smul, Pi.smul_apply, Pi.smul_apply]
    have hord : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) :=
      rpow_weight_le_rpow_weight ξ (by linarith)
    have hnormI : ‖-(2 * π * Complex.I)‖ = 2 * π := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hterm1 : ‖s • coordinateDeriv ws (compSlice φ c (frequencyDeriv j a) b s x ξ) η‖ ≤
        R * C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖coordinateDeriv ws (compSlice φ c (frequencyDeriv j a) b s x ξ) η‖
          ≤ R * (C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2) * (1 + ‖η‖) ^ (-r)) := by
            gcongr
            exact hC₁ c s hs x ξ η
        _ ≤ R * (C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r)) := by gcongr
        _ = R * C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by ring
    have hterm2 :
        ‖(-(2 * π * Complex.I)) •
            coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖ ≤
          (2 * π) * C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
      rw [norm_smul, hnormI]
      calc (2 * π) * ‖coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖
          ≤ (2 * π) * (C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r)) := by
            gcongr
            exact hC₂ c s hs x ξ η
        _ = (2 * π) * C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by ring
    calc ‖s • coordinateDeriv ws (compSlice φ c (frequencyDeriv j a) b s x ξ) η +
            (-(2 * π * Complex.I)) •
              coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖
        ≤ ‖s • coordinateDeriv ws (compSlice φ c (frequencyDeriv j a) b s x ξ) η‖ +
            ‖(-(2 * π * Complex.I)) •
              coordinateDeriv ws (compSlice (fun z ↦ z j * φ z) c a b s x ξ) η‖ :=
          norm_add_le _ _
      _ ≤ R * C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) +
            (2 * π) * C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) :=
          add_le_add hterm1 hterm2
      _ = (R * C₁ + (2 * π) * C₂) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-r) := by
          ring

end CompSlice

/-! ### Interpolating family and spatial decay of localized composition remainders -/

section LocalizedRemainder

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a b) in
/-- The family `(a #_t b)(x, ξ) = ∫ exp(2πi ⟪η, x⟫) a(x, ξ + 2π t η) ∘ b̂(η, ξ) dη` interpolating
between pointwise composition (`t = 0`) and `a # b` (`t = 1`). -/
private def scaledSharp (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  ∫ η, sharpIntegrand a b (t * (2 * π)) (x, ξ) η

private lemma abs_mul_two_pi_le {t : ℝ} (ht : |t| ≤ 2) : |t * (2 * π)| ≤ 4 * π := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

private lemma scaledSharp_one (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 1 x ξ = (a.sharp b hb).coefficient (x, ξ) := by
  simp only [scaledSharp, sharpIntegrand_apply, one_mul, coefficient_sharp]

private lemma scaledSharp_zero [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 0 x ξ = (a.coefficient (x, ξ)).comp (b.coefficient (x, ξ)) := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun y ↦ b.coefficient (y, ξ)
  set ψ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := hb.sliceSchwartz ξ
  have hfS : ⇑ψ = f := hb.coe_sliceSchwartz ξ
  have hFS : 𝓕 f = ⇑(𝓕 ψ : 𝓢(CoordinateSpace n, V →L[ℂ] W)) := by
    rw [SchwartzMap.fourier_coe, hfS]
  have hint : Integrable (𝓕 f) := hb.integrable_fourier_slice ξ
  have hinv : 𝓕⁻ (𝓕 f) = f := hb.fourierInv_fourier_slice ξ
  have hint' : Integrable fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η :=
    hint.norm.mono' ((by fun_prop : Continuous fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ)).smul
      (hFS ▸ (𝓕 ψ : 𝓢(CoordinateSpace n, V →L[ℂ] W)).continuous)).aestronglyMeasurable
      (.of_forall fun η ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
  calc scaledSharp a b 0 x ξ
      = ∫ η, ContinuousLinearMap.compL ℂ V W U (a.coefficient (x, ξ))
          ((𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η) := by
        simp only [scaledSharp, sharpIntegrand_apply, zero_mul, zero_smul, add_zero, map_smul,
          ContinuousLinearMap.compL_apply, f]
    _ = (a.coefficient (x, ξ)).comp (𝓕⁻ (𝓕 f) x) := by
        rw [ContinuousLinearMap.integral_comp_comm _ hint', Real.fourierInv_eq,
          ContinuousLinearMap.compL_apply]
        simp only [Circle.smul_def]
    _ = _ := by rw [hinv]

private lemma scaledSharp_add_right {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport)
    (t : ℝ) (x ξ : CoordinateSpace n) :
    scaledSharp a (b₁ + b₂) t x ξ = scaledSharp a b₁ t x ξ + scaledSharp a b₂ t x ξ := by
  rw [scaledSharp, scaledSharp, scaledSharp,
    ← integral_add (hb₁.integrable_sharpIntegrand _ _) (hb₂.integrable_sharpIntegrand _ _)]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [sharpIntegrand_apply, hb₁.fourier_slice_add hb₂, ContinuousLinearMap.comp_add,
    smul_add]

/-- Uniform `(1 + ‖x - c‖)^(2n)` spatial decay of `scaledSharp a (cutoffSymbol φ c b) t x ξ`. -/
private lemma exists_decay_scaledSharp_cutoffSymbol
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    {a : Symbol n W U m'} (ha : a.IsUniform) {b : Symbol n V W m} (hb : b.IsUniform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (t : ℝ), |t| ≤ 2 →
      ∀ (x ξ : CoordinateSpace n),
        (1 + ‖x - c‖) ^ (2 * n) *
          ‖scaledSharp a (cutoffSymbol φ hφ hφs c b) t x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  choose D hD0 hD using fun (w : List (Fin n)) ↦
    exists_norm_coordinateDeriv_compSlice_le w m m' φ hφ hφs ha hb
      (R := 4 * π) (r := (n : ℝ) + 1) (by linarith [Real.two_le_pi]) (by positivity)
  set I : ℝ := ∫ η : CoordinateSpace n, (1 + ‖η‖) ^ (-((n : ℝ) + 1))
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  let M : ℕ → ℝ := fun p ↦ ∑ w : Fin p → Fin n, D (List.ofFn w)
  have hM0 (p : ℕ) : 0 ≤ M p := Finset.sum_nonneg fun _ _ ↦ hD0 _
  let C₀ : ℝ := ∑ p ∈ range (2 * n + 1), M p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ (2 * n) * (C₀ * I), by positivity, fun c t ht x ξ ↦ ?_⟩
  set f := compSlice φ c a b (t * (2 * π)) x ξ
  have hf_cd : ContDiff ℝ (2 * n : ℕ) f :=
    (contDiff_compSlice φ hφ hφs c a b (t * (2 * π)) x ξ).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hpt (p : ℕ) (hp : p ≤ 2 * n) (η : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ p f η‖ ≤
        C₀ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-((n : ℝ) + 1)) := by
    have h1 : ‖iteratedFDeriv ℝ p f η‖ ≤
        M p * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-((n : ℝ) + 1)) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hf_cd.of_le (by exact_mod_cast hp)) η).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ ↦ hD (List.ofFn w) c _ (abs_mul_two_pi_le ht) x ξ η
    refine h1.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hint (p : ℕ) (hp : p ≤ 2 * n) : Integrable (iteratedFDeriv ℝ p f) := by
    have hcont : Continuous (iteratedFDeriv ℝ p f) :=
      hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hp)
    refine (integrable_one_add_norm_rpow_neg_add_one.const_mul
      (C₀ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))).mono' hcont.aestronglyMeasurable
      (.of_forall fun η ↦ hpt p hp η)
  have hB (p : ℕ) (hp : p ≤ 2 * n) :
      ∫ η, ‖iteratedFDeriv ℝ p f η‖ ≤ C₀ * I * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
    refine (integral_mono (hint p hp).norm
      (integrable_one_add_norm_rpow_neg_add_one.const_mul _) (hpt p hp)).trans_eq ?_
    rw [integral_const_mul]
    ring
  have hdec := one_add_norm_pow_mul_norm_fourier_le_of_integral_iteratedFDeriv hf_cd hint hB (c - x)
  rw [norm_sub_rev, ← integral_sharpIntegrand_cutoffSymbol_eq_fourier_compSlice] at hdec
  exact hdec.trans_eq (by ring)

private lemma hasDerivAt_sharpIntegrand (hb : b.HasCompactSpatialSupport) (t : ℝ)
    (x ξ η : CoordinateSpace n) :
    HasDerivAt (fun t ↦ sharpIntegrand a b (t * (2 * π)) (x, ξ) η)
      (∑ j, (-Complex.I) •
        sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t * (2 * π)) (x, ξ) η) t := by
  set c : CoordinateSpace n := (2 * π) • η
  set B := 𝓕 (fun y ↦ b.coefficient (y, ξ)) η
  set Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  set g : CoordinateSpace n → W →L[ℂ] U := fun ζ ↦ a.coefficient (x, ζ)
  have hg : HasFDerivAt g (fderiv ℝ g (ξ + (t * (2 * π)) • η)) (ξ + (t * (2 * π)) • η) :=
    ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable (by simp)
      _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ ξ + (t * (2 * π)) • η) c t := by
    simpa using (((hasDerivAt_id t).mul_const (2 * π)).smul_const η).const_add ξ
  have h := ((Φ.flip B).hasFDerivAt.comp_hasDerivAt t (hg.comp_hasDerivAt t hl)).const_smul
    (𝐞 ⟪η, x⟫ : ℂ)
  have hgj (j : Fin n) (ζ : CoordinateSpace n) : fderiv ℝ g ζ (EuclideanSpace.single j 1) =
      (frequencyDeriv j a).coefficient (x, ζ) := by
    rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [sharpIntegrand_apply, Pi.smul_apply, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.compL_apply, Φ, g, B]
  rw [ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ g (ξ + (t * (2 * π)) • η)) c, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sharpIntegrand_apply, hb.fourier_spatialDeriv_slice, hgj, map_smul, Φ, c, B,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_smul, PiLp.smul_apply,
    smul_smul, EuclideanSpace.inner_single_right, ← Complex.coe_smul]
  rw [smul_apply, ContinuousLinearMap.compL_apply, smul_smul]
  congr 1
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, one_mul]
  push_cast
  linear_combination (↑(𝐞 ⟪η, x⟫) * 2 * ↑π * ↑(η.ofLp j) : ℂ) * Complex.I_sq

private lemma hasDerivAt_scaledSharp (hb : b.HasCompactSpatialSupport) {t₀ : ℝ} (ht₀ : |t₀| ≤ 1)
    (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ scaledSharp a b t x ξ)
      (∑ j, (-Complex.I) • scaledSharp (frequencyDeriv j a) (spatialDeriv j b) t₀ x ξ) t₀ := by
  choose C hC0 hC using fun j ↦ (hb.spatialDeriv j).exists_norm_sharpIntegrand_le
    ((frequencyDeriv j a).exists_bound_coefficient {x} isCompact_singleton) ((n : ℝ) + 1)
    (R := 4 * π) (by linarith [Real.two_le_pi])
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t * (2 * π)| ≤ 4 * π := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    exact abs_mul_two_pi_le (by linarith)
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] U := fun t η ↦
    ∑ j, (-Complex.I) •
      sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t * (2 * π)) (x, ξ) η
  set bound : CoordinateSpace n → ℝ := fun η ↦
    (∑ j, C j * (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2)) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hint (j : Fin n) : Integrable fun η ↦ (-Complex.I) •
      sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t₀ * (2 * π)) (x, ξ) η :=
    ((hb.spatialDeriv j).integrable_sharpIntegrand _ _).fun_smul _
  have hcont {m₁ m₂ : ℝ} (a' : Symbol n W U m₁) {b' : Symbol n V W m₂}
      (hb' : b'.HasCompactSpatialSupport) (s : ℝ) :
      Continuous (sharpIntegrand a' b' s (x, ξ)) :=
    Continuous.comp (g := fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      sharpIntegrand a' b' s q.1 q.2) (f := fun η ↦ ((x, ξ), η))
      (hb'.continuous_sharpIntegrand s) (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (sharpIntegrand a b (t * (2 * π)) (x, ξ))
      (volume : Measure (CoordinateSpace n)) :=
    .of_forall fun t ↦ (hcont a hb _).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t₀) (volume : Measure (CoordinateSpace n)) :=
    (continuous_finsetSum _ fun j _ ↦
      (hcont _ (hb.spatialDeriv j) _).const_smul (-Complex.I)).aestronglyMeasurable
  have hbound : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t η‖ ≤ bound η := .of_forall fun η t ht ↦ by
    simp only [F', bound, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hC j _ (hball t ht) x rfl ξ η
  have hdiff : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun t ↦ sharpIntegrand a b (t * (2 * π)) (x, ξ) η) (F' t η) t :=
    .of_forall fun η t _ ↦ hasDerivAt_sharpIntegrand hb t x ξ η
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ one_pos) hmeas (hb.integrable_sharpIntegrand _ _) hF'meas
    hbound (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul _) hdiff
  refine h.congr_deriv ?_
  simp only [F']
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp only [integral_smul, scaledSharp]

variable (a b) in
/-- The remainder `a #_t b - ∑_{k < N} t^k sharpTerm a b k` along the interpolating family. -/
private def remainderAt (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  scaledSharp a b t x ξ - ∑ k ∈ range N, t ^ k • (a.sharpTerm b k).coefficient (x, ξ)

private lemma remainderAt_add_right {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport)
    (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) :
    remainderAt a (b₁ + b₂) N t x ξ = remainderAt a b₁ N t x ξ + remainderAt a b₂ N t x ξ := by
  simp only [remainderAt, scaledSharp_add_right hb₁ hb₂]
  have hsum : ∑ k ∈ range N, t ^ k • (a.sharpTerm (b₁ + b₂) k).coefficient (x, ξ) =
      (∑ k ∈ range N, t ^ k • (a.sharpTerm b₁ k).coefficient (x, ξ)) +
        ∑ k ∈ range N, t ^ k • (a.sharpTerm b₂ k).coefficient (x, ξ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff := congrFun (coefficient_sharpTerm_eq_add_right (b₀ := b₁ + b₂) rfl a k) (x, ξ)
    simp only [Pi.add_apply] at hcoeff
    rw [hcoeff, smul_add]
  rw [hsum]
  abel

private lemma hasDerivAt_sum_pow_smul_sharpTerm (N : ℕ) (a : Symbol n W U m')
    (b : Symbol n V W m) (x ξ : CoordinateSpace n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1), t ^ k • (a.sharpTerm b k).coefficient (x, ξ))
      (∑ k ∈ range N, t ^ k • ((-Complex.I) •
        ∑ j, ((frequencyDeriv j a).sharpTerm (spatialDeriv j b) k).coefficient (x, ξ))) t := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
    (hasDerivAt_pow k t).smul_const ((a.sharpTerm b k).coefficient (x, ξ))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficient_sharpTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

private lemma hasDerivAt_remainderAt (hb : b.HasCompactSpatialSupport) (N : ℕ) {t : ℝ}
    (ht : |t| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ remainderAt a b (N + 1) t x ξ)
      ((-Complex.I) • ∑ j, remainderAt (frequencyDeriv j a) (spatialDeriv j b) N t x ξ) t := by
  refine ((hasDerivAt_scaledSharp (a := a) hb ht x ξ).fun_sub
    (hasDerivAt_sum_pow_smul_sharpTerm N a b x ξ t)).congr_deriv ?_
  simp only [remainderAt, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (t ^ _)]
  rw [Finset.sum_comm]

private lemma remainderAt_zero [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (N : ℕ) (x ξ : CoordinateSpace n) :
    remainderAt a b (N + 1) 0 x ξ = 0 := by
  rw [remainderAt, scaledSharp_zero hb, Finset.sum_range_succ']
  simp

/-- Uniform `(1 + ‖x - c‖)^(2n)` spatial decay for `remainderAt a (cutoffSymbol φ c b) N t x ξ`. -/
private lemma exists_decay_remainderAt_cutoffSymbol [CompleteSpace W] [CompleteSpace U] (N : ℕ) :
    ∀ {m m' : ℝ} (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
      {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : CoordinateSpace n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          ∀ x ξ, (1 + ‖x - c‖) ^ (2 * n) *
            ‖remainderAt a (cutoffSymbol φ hφ hφs c b) N t x ξ‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  induction N with
  | zero =>
    intro m m' φ hφ hφs a ha b hb
    obtain ⟨C, hC0, hC⟩ := exists_decay_scaledSharp_cutoffSymbol φ hφ hφs ha hb
    refine ⟨C, hC0, fun c t ht x ξ ↦ ?_⟩
    have ht2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [remainderAt] using hC c t ht2 x ξ
  | succ N ih =>
    intro m m' φ hφ hφs a ha b hb
    choose C₁ hC₁0 hC₁ using fun j ↦ ih (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
      (hasCompactSupport_coordinateDeriv hφs [j]) (ha.frequencyDeriv j) hb
    choose C₂ hC₂0 hC₂ using fun j ↦ ih φ hφ hφs (ha.frequencyDeriv j) (hb.spatialDeriv j)
    refine ⟨∑ j, (C₁ j + C₂ j), Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j),
      fun c t ht x ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) := by
      congr 1
      push_cast
      ring
    have hpos : 0 < (1 + ‖x - c‖) ^ (2 * n) := by positivity
    let B : ℝ := (∑ j, (C₁ j + C₂ j)) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
      ((1 + ‖x - c‖) ^ (2 * n))⁻¹
    have hB0 : 0 ≤ B := mul_nonneg
      (mul_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j)) (by positivity))
      (by positivity)
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖(-Complex.I) • ∑ j, remainderAt (frequencyDeriv j a)
            (spatialDeriv j (cutoffSymbol φ hφ hφs c b)) N s x ξ‖ ≤ B := by
      intro s hs
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ?_
      have hBsplit : B = ∑ j, ((C₁ j + C₂ j) *
          (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
            ((1 + ‖x - c‖) ^ (2 * n))⁻¹) := by
        simp only [B, Finset.sum_mul]
      rw [hBsplit]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [spatialDeriv_cutoffSymbol, remainderAt_add_right
        (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
        (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)]
      have h1 : ‖remainderAt (frequencyDeriv j a)
          (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
            (hasCompactSupport_coordinateDeriv hφs [j]) c b) N s x ξ‖ ≤
          C₁ j * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
            ((1 + ‖x - c‖) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm, ← hw]
        exact hC₁ j c s (Set.Ico_subset_Icc_self hs) x ξ
      have h2 : ‖remainderAt (frequencyDeriv j a)
          (cutoffSymbol φ hφ hφs c (spatialDeriv j b)) N s x ξ‖ ≤
          C₂ j * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
            ((1 + ‖x - c‖) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm, ← hw]
        exact hC₂ j c s (Set.Ico_subset_Icc_self hs) x ξ
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hbc := hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hasDerivAt_remainderAt hbc N (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) x
        ξ).hasDerivWithinAt) hbound t ht
    rw [remainderAt_zero hbc, sub_zero, sub_zero] at hmv
    have hle := hmv.trans (mul_le_of_le_one_right hB0 ht.2)
    rw [le_mul_inv_iff₀ hpos, mul_comm] at hle
    exact hle

/-- Uniform `(1 + ‖x - c‖)^(2n)` spatial decay for all mixed derivatives of the localized
composition remainder `a.sharpRemainder (cutoffSymbol φ c b) N`. -/
private lemma exists_decay_mixedDeriv_sharpRemainder_cutoffSymbol
    [CompleteSpace W] [CompleteSpace U] (N : ℕ) (α β : List (Fin n)) :
    ∀ {m m' : ℝ} (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
      {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x ξ : CoordinateSpace n),
          (1 + ‖x - c‖) ^ (2 * n) *
            ‖mixedDeriv α β (a.sharpRemainder (cutoffSymbol φ hφ hφs c b)
              (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N).coefficient x ξ‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    intro m m' φ hφ hφs a ha b hb
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by
      simpa [List.length_eq_zero_iff] using hD
    obtain ⟨C, hC0, hC⟩ := exists_decay_remainderAt_cutoffSymbol N φ hφ hφs ha hb
    refine ⟨C, hC0, fun c x ξ ↦ ?_⟩
    have hcoeff : (a.sharpRemainder (cutoffSymbol φ hφ hφs c b)
        (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N).coefficient (x, ξ) =
        remainderAt a (cutoffSymbol φ hφ hφs c b) N 1 x ξ := by
      simp [coefficient_sharpRemainder, remainderAt,
        scaledSharp_one (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b)]
    rw [mixedDeriv_nil_nil, hcoeff]
    simpa only [List.length_nil, CharP.cast_eq_zero, sub_zero] using
      hC c 1 ⟨zero_le_one, le_rfl⟩ x ξ
  | succ D ih =>
    intro m m' φ hφ hφs a ha b hb
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · have hlen : α'.length + ([] : List (Fin n)).length = D := by simpa using hD
        obtain ⟨C₁, hC₁0, hC₁⟩ := ih α' [] hlen φ hφ hφs (ha.spatialDeriv j) hb
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih α' [] hlen (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) ha hb
        obtain ⟨C₃, hC₃0, hC₃⟩ := ih α' [] hlen φ hφ hφs ha (hb.spatialDeriv j)
        refine ⟨C₁ + (C₂ + C₃), add_nonneg hC₁0 (add_nonneg hC₂0 hC₃0), fun c x ξ ↦ ?_⟩
        set s0 := a.sharpRemainder (cutoffSymbol φ hφ hφs c b)
          (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
        set s1 := (spatialDeriv j a).sharpRemainder (cutoffSymbol φ hφ hφs c b)
          (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
        set s2 := a.sharpRemainder (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) c b)
          (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        set s3 := a.sharpRemainder (cutoffSymbol φ hφ hφs c (spatialDeriv j b))
          (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
            coordinateDeriv [j] (fun y ↦ s0.coefficient (y, q.2)) q.1) =
            s1.coefficient + (s2.coefficient + s3.coefficient) := by
          funext ⟨y, η⟩
          have hsp : coordinateDeriv [j] (fun z ↦ s0.coefficient (z, η)) y =
              (spatialDeriv j s0).coefficient (y, η) := by
            rw [coefficient_spatialDeriv]
          rw [hsp, Pi.add_apply, Pi.add_apply]
          have hsub : (spatialDeriv j s0).coefficient (y, η) =
              (spatialDeriv j (a.sharp (cutoffSymbol φ hφ hφs c b)
                (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b))).coefficient (y, η) -
              ∑ k ∈ range N, (spatialDeriv j
                (a.sharpTerm (cutoffSymbol φ hφ hφs c b) k)).coefficient (y, η) := by
            have hcoef : s0.coefficient =
                (a.sharp (cutoffSymbol φ hφ hφs c b)
                  (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) -
                ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k))
                  (a.sharpTerm (cutoffSymbol φ hφ hφs c b) k)).coefficient := by
              funext p
              simp [s0, coefficient_sharpRemainder]
            rw [coefficient_spatialDeriv, hcoef, ← coefficient_spatialDeriv]
            simp [map_sub, map_sum, spatialDeriv_inclusion]
          have hsharp_split :
              (a.sharp (spatialDeriv j (cutoffSymbol φ hφ hφs c b))
                ((hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b).spatialDeriv j)).coefficient
                (y, η) =
              (a.sharp (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c b)
                (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) +
              (a.sharp (cutoffSymbol φ hφ hφs c (spatialDeriv j b))
                (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) := by
            have h1 :
                (a.sharp (spatialDeriv j (cutoffSymbol φ hφ hφs c b))
                  ((hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b).spatialDeriv j)).coefficient
                  (y, η) =
                (a.sharp (cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                    (hasCompactSupport_coordinateDeriv hφs [j]) c b +
                  cutoffSymbol φ hφ hφs c (spatialDeriv j b))
                  ((hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _).add
                    (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _))).coefficient (y, η) := by
              simp only [coefficient_sharp, spatialDeriv_cutoffSymbol]
            rw [h1, sharp_add]
            rfl
          rw [hsub, spatialDeriv_sharp]
          simp only [coefficient_add, Pi.add_apply]
          rw [hsharp_split]
          simp only [s1, s2, s3, coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply,
            spatialDeriv_sharpTerm, coefficient_add, Pi.add_apply]
          have hsum : ∑ k ∈ range N, (((spatialDeriv j a).sharpTerm
                (cutoffSymbol φ hφ hφs c b) k).coefficient (y, η) +
                (a.sharpTerm (spatialDeriv j (cutoffSymbol φ hφ hφs c b)) k).coefficient (y, η)) =
              (∑ k ∈ range N, ((spatialDeriv j a).sharpTerm
                (cutoffSymbol φ hφ hφs c b) k).coefficient (y, η)) +
              ((∑ k ∈ range N, (a.sharpTerm (cutoffSymbol (coordinateDeriv [j] φ)
                (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j]) c b)
                k).coefficient (y, η)) +
              ∑ k ∈ range N, (a.sharpTerm (cutoffSymbol φ hφ hφs c (spatialDeriv j b))
                k).coefficient (y, η)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := congrFun (coefficient_sharpTerm_eq_add_right
              (b₀ := spatialDeriv j (cutoffSymbol φ hφ hφs c b))
              (b₁ := cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c b)
              (b₂ := cutoffSymbol φ hφ hφs c (spatialDeriv j b))
              (by rw [spatialDeriv_cutoffSymbol]; rfl) a k) (y, η)
            simpa using hk
          rw [hsum]
          abel
        rw [← mixedDeriv_coordinateDeriv_fst s0.contDiff_coefficient, hfun]
        have hle : ‖mixedDeriv α' [] (s1.coefficient + (s2.coefficient + s3.coefficient)) x ξ‖ ≤
            ‖mixedDeriv α' [] s1.coefficient x ξ‖ +
              (‖mixedDeriv α' [] s2.coefficient x ξ‖ + ‖mixedDeriv α' [] s3.coefficient x ξ‖) := by
          have hs23 : ContDiff ℝ ∞ (s2.coefficient + s3.coefficient) :=
            s2.contDiff_coefficient.add s3.contDiff_coefficient
          rw [mixedDeriv_add s1.contDiff_coefficient hs23,
            mixedDeriv_add s2.contDiff_coefficient s3.contDiff_coefficient]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        have hpos : (0 : ℝ) ≤ (1 + ‖x - c‖) ^ (2 * n) := by positivity
        calc (1 + ‖x - c‖) ^ (2 * n) *
              ‖mixedDeriv α' [] (s1.coefficient + (s2.coefficient + s3.coefficient)) x ξ‖
            ≤ (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s1.coefficient x ξ‖ +
              ((1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s2.coefficient x ξ‖ +
                (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s3.coefficient x ξ‖) := by
              nlinarith [hle]
          _ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2) +
              (C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2) +
                C₃ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2)) :=
              add_le_add (hC₁ c x ξ) (add_le_add (hC₂ c x ξ) (hC₃ c x ξ))
          _ = (C₁ + (C₂ + C₃)) *
                (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2) := by ring
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih α β' hlen φ hφ hφs (ha.frequencyDeriv j) hb
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih α β' hlen φ hφ hφs ha (hb.frequencyDeriv j)
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun c x ξ ↦ ?_⟩
      set s0 := a.sharpRemainder (cutoffSymbol φ hφ hφs c b)
        (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
      set s1 := (frequencyDeriv j a).sharpRemainder (cutoffSymbol φ hφ hφs c b)
        (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
      set s2 := a.sharpRemainder (cutoffSymbol φ hφ hφs c (frequencyDeriv j b))
        (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c (frequencyDeriv j b)) N
      have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          coordinateDeriv [j] (fun η ↦ s0.coefficient (q.1, η)) q.2) =
          s1.coefficient + s2.coefficient := by
        funext ⟨y, η⟩
        have hfr : coordinateDeriv [j] (fun ζ ↦ s0.coefficient (y, ζ)) η =
            (frequencyDeriv j s0).coefficient (y, η) := by
          rw [coefficient_frequencyDeriv]
        rw [hfr, Pi.add_apply]
        have hcoef : s0.coefficient =
            (a.sharp (cutoffSymbol φ hφ hφs c b)
              (hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) -
            ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k))
              (a.sharpTerm (cutoffSymbol φ hφ hφs c b) k)).coefficient := by
          funext p
          simp [s0, coefficient_sharpRemainder]
        rw [coefficient_frequencyDeriv, hcoef, ← coefficient_frequencyDeriv]
        simp only [map_sub, map_sum, coefficient_sub, coefficient_sum, Pi.sub_apply,
          Finset.sum_apply, frequencyDeriv_inclusion, coefficient_inclusion,
          coefficient_frequencyDeriv_sharp, coefficient_frequencyDeriv_sharpTerm,
          frequencyDeriv_cutoffSymbol, s1, s2, coefficient_sharpRemainder, Finset.sum_add_distrib]
        abel
      have e₁ : (m' - 1 + m - N - β'.length) / 2 =
          (m' + m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have e₂ : (m' + (m - 1) - N - β'.length) / 2 =
          (m' + m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have h1 := hC₁ c x ξ
      have h2 := hC₂ c x ξ
      rw [e₁] at h1
      rw [e₂] at h2
      rw [← mixedDeriv_coordinateDeriv_snd, hfun]
      have htri : ‖mixedDeriv α β' (s1.coefficient + s2.coefficient) x ξ‖ ≤
          ‖mixedDeriv α β' s1.coefficient x ξ‖ + ‖mixedDeriv α β' s2.coefficient x ξ‖ := by
        rw [mixedDeriv_add s1.contDiff_coefficient s2.contDiff_coefficient]
        exact norm_add_le _ _
      have hpos : (0 : ℝ) ≤ (1 + ‖x - c‖) ^ (2 * n) := by positivity
      calc (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α β' (s1.coefficient + s2.coefficient) x ξ‖
          ≤ (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α β' s1.coefficient x ξ‖ +
              (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α β' s2.coefficient x ξ‖ := by
            nlinarith [htri]
        _ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - (β' ++ [j]).length) / 2) +
              C₂ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - (β' ++ [j]).length) / 2) :=
            add_le_add h1 h2
        _ = (C₁ + C₂) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - (β' ++ [j]).length) / 2) := by ring

/-- `latticePiece` equals `cutoffSymbol (latticeBump n) ... (latticePoint k)`. -/
private lemma latticePiece_eq_cutoffSymbol (k : Fin n → ℤ) (b : Symbol n V W m) :
    b.latticePiece k = cutoffSymbol (latticeBump n) contDiff_latticeBump
      hasCompactSupport_latticeBump (latticePoint k) b := by
  ext1
  funext p
  rw [Symbol.coefficient_latticePiece, coefficient_cutoffSymbol]

/-- Specialization of the localized remainder decay to the lattice pieces `b.latticePiece k`. -/
private lemma exists_decay_mixedDeriv_sharpRemainder_latticePiece
    [CompleteSpace W] [CompleteSpace U]
    (a : Symbol n W U m') (ha : a.IsUniform) (b : Symbol n V W m) (hb : b.IsUniform) (N : ℕ)
    (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin n → ℤ) (x ξ : CoordinateSpace n),
      (1 + ‖x - latticePoint k‖) ^ (2 * n) *
        ‖mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
          (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_sharpRemainder_cutoffSymbol N α β
    (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump ha hb
  refine ⟨C, hC0, fun k x ξ ↦ ?_⟩
  have hcoef : (a.sharpRemainder (b.latticePiece k)
      (b.hasCompactSpatialSupport_latticePiece k) N).coefficient =
      (a.sharpRemainder (cutoffSymbol (latticeBump n) contDiff_latticeBump
        hasCompactSupport_latticeBump (latticePoint k) b)
        (hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N).coefficient := by
    simp only [coefficient_sharpRemainder, latticePiece_eq_cutoffSymbol]
  rw [hcoef]
  exact hC (latticePoint k) x ξ

end LocalizedRemainder

/-! ### Global uniform composition symbol, remainder, quantization, and classicality -/

section UniformSharp

variable [CompleteSpace W] [CompleteSpace U]

/-- The global uniform composition remainder of order `m' + m - N` for uniform symbols `a` and `b`,
constructed by summing the localized remainders `a.sharpRemainder (b.latticePiece k) N`. -/
def uniformSharpRemainder (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (N : ℕ) : Symbol n V U (m' + m - N) :=
  symbolTsum
    (fun k ↦ a.sharpRemainder (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k) N)
    (exists_decay_mixedDeriv_sharpRemainder_latticePiece a ha b hb N)

/-- `uniformSharpRemainder` satisfies uniform symbol estimates. -/
theorem isUniform_uniformSharpRemainder (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (N : ℕ) :
    (uniformSharpRemainder a ha b hb N).IsUniform :=
  isUniform_symbolTsum _ _

private lemma coefficient_uniformSharpRemainder_zero (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (p : CoordinateSpace n × CoordinateSpace n) :
    (uniformSharpRemainder a ha b hb 0).coefficient p =
      ∑' k : Fin n → ℤ,
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient p := by
  rw [uniformSharpRemainder, coefficient_symbolTsum]
  refine tsum_congr fun k ↦ ?_
  simp [coefficient_sharpRemainder]

private lemma summable_coefficient_sharp_latticePiece (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (p : CoordinateSpace n × CoordinateSpace n) :
    Summable fun k : Fin n → ℤ ↦
      (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_sharpRemainder_latticePiece a ha b hb 0 [] []
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_inv_one_add_norm_pow x).mul_left (C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))))
  have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
  rw [le_mul_inv_iff₀ hpos, mul_comm]
  simpa [mixedDeriv_nil_nil, coefficient_sharpRemainder] using hC k x ξ

private lemma quantizeSchwartzValue_uniformSharpRemainder_zero (a : Symbol n W U m')
    (ha : a.IsUniform) (b : Symbol n V W m) (hb : b.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (uniformSharpRemainder a ha b hb 0).coefficient u x =
      quantizeSchwartzValue a.coefficient (b.quantizeUniformCLM hb u) x := by
  let w : 𝓢(CoordinateSpace n, W) := b.quantizeUniformCLM hb u
  have hpiece (k : Fin n → ℤ) :
      quantizeSchwartzValue
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient u x =
        a.quantizeUniformCLM ha (latticeBumpSchwartzSmul k w) x := by
    rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue, a.quantizeUniformCLM_apply]
    congr 1
    ext y
    rw [HasCompactSupport.toSchwartzMap_toFun, latticeBumpSchwartzSmul_apply,
      latticePiece_eq_cutoffSymbol, quantizeSchwartzValue_cutoffSymbol, b.quantizeUniformCLM_apply]
  -- Side 1: convergence from the Schwartz lattice partition `∑_k χ_k w = w`.
  let ev : 𝓢(CoordinateSpace n, U) →L[ℂ] U :=
    BoundedContinuousFunction.evalCLM ℂ x ∘L
      SchwartzMap.toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) U
  have hsum_rhs : HasSum (fun k : Fin n → ℤ ↦
      quantizeSchwartzValue
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient u x)
      (quantizeSchwartzValue a.coefficient w x) := by
    have h := (ev ∘L a.quantizeUniformCLM ha).hasSum (hasSum_latticeBumpSchwartzSmul w)
    have hev_w : (ev ∘L a.quantizeUniformCLM ha) w = quantizeSchwartzValue a.coefficient w x := by
      simp [ev, a.quantizeUniformCLM_apply]
    rw [hev_w] at h
    refine h.congr_fun fun k ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ev, BoundedContinuousFunction.evalCLM_apply,
      SchwartzMap.toBoundedContinuousFunctionCLM_apply, hpiece]
  -- Side 2: convergence from dominated convergence in the quantization integral.
  obtain ⟨C, hC0, hC⟩ :=
    exists_decay_mixedDeriv_sharpRemainder_latticePiece a ha b hb 0 [] []
  let F : (Fin n → ℤ) → CoordinateSpace n → U := fun k ζ ↦
    𝐞 ⟪ζ, x⟫ • (a.sharp (b.latticePiece k)
      (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ) (𝓕 u ζ)
  let bound : (Fin n → ℤ) → CoordinateSpace n → ℝ := fun k ζ ↦
    C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
      ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) * ‖𝓕 u ζ‖)
  have hF_meas (k : Fin n → ℤ) : AEStronglyMeasurable (F k) volume :=
    ((Real.continuous_fourierChar.comp (by fun_prop)).smul
      ((((a.sharp (b.latticePiece k)
        (b.hasCompactSpatialSupport_latticePiece k)).contDiff_coefficient.continuous.comp
        (by fun_prop)).clm_apply (𝓕 u).continuous))).aestronglyMeasurable
  have hF_bound (k : Fin n → ℤ) : ∀ᵐ ζ ∂volume, ‖F k ζ‖ ≤ bound k ζ := .of_forall fun ζ ↦ by
    have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
    have hcoeff : ‖(a.sharp (b.latticePiece k)
        (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ)‖ ≤
        C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      simpa [mixedDeriv_nil_nil, coefficient_sharpRemainder] using hC k x ((2 * π) • ζ)
    simp only [F, bound, Circle.norm_smul]
    calc ‖(a.sharp (b.latticePiece k)
            (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ) (𝓕 u ζ)‖
        ≤ ‖(a.sharp (b.latticePiece k)
            (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ)‖ *
            ‖𝓕 u ζ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) *
            ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) * ‖𝓕 u ζ‖ := by gcongr
      _ = C * ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ *
            ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) * ‖𝓕 u ζ‖) := by ring
  have hbound_sum : ∀ᵐ ζ ∂volume, Summable fun k ↦ bound k ζ := .of_forall fun ζ ↦
    ((summable_inv_one_add_norm_pow x).mul_left C).mul_right _
  have hbound_int : Integrable fun ζ ↦ ∑' k, bound k ζ := by
    have heq : (fun ζ ↦ ∑' k, bound k ζ) = fun ζ ↦
        (C * ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) *
          ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) * ‖𝓕 u ζ‖) := by
      funext ζ
      simp only [bound, tsum_mul_right, tsum_mul_left]
    rw [heq]
    exact ((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) (m' + m)).const_mul _
  have hlim : ∀ᵐ ζ ∂volume, HasSum (fun k ↦ F k ζ)
      (𝐞 ⟪ζ, x⟫ • (uniformSharpRemainder a ha b hb 0).coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) :=
    .of_forall fun ζ ↦ by
      have hhs_op : HasSum (fun k : Fin n → ℤ ↦
          (a.sharp (b.latticePiece k)
            (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, (2 * π) • ζ))
          ((uniformSharpRemainder a ha b hb 0).coefficient (x, (2 * π) • ζ)) := by
        rw [coefficient_uniformSharpRemainder_zero]
        exact (summable_coefficient_sharp_latticePiece a ha b hb (x, (2 * π) • ζ)).hasSum
      exact ((ContinuousLinearMap.apply ℂ U (𝓕 u ζ)).hasSum hhs_op).const_smul (𝐞 ⟪ζ, x⟫)
  have hsum_lhs : HasSum (fun k : Fin n → ℤ ↦
      quantizeSchwartzValue
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient u x)
      (quantizeSchwartzValue (uniformSharpRemainder a ha b hb 0).coefficient u x) := by
    simpa only [quantizeSchwartzValue_def, F] using
      hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_sum hbound_int hlim
  exact hsum_lhs.unique hsum_rhs

private lemma coefficient_uniformSharp_eq_tsum_latticePiece_of_completeSpace [CompleteSpace V]
    (a : Symbol n W U m') (ha : a.IsUniform) (b : Symbol n V W m) (hb : b.IsUniform)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.uniformSharp b hb).coefficient p =
      ∑' k : Fin n → ℤ,
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient p := by
  have hcoef : (uniformSharpRemainder a ha b hb 0).coefficient =
      (a.uniformSharp b hb).coefficient :=
    coefficient_eq_uniformSharp_of_forall_quantizeSchwartzValue_eq hb fun u _ x ↦
      quantizeSchwartzValue_uniformSharpRemainder_zero a ha b hb u x
  rw [← hcoef, coefficient_uniformSharpRemainder_zero]

omit [CompleteSpace W] [CompleteSpace U] in
private lemma integrable_comp_fourier_weightedSlice
    (a' : Symbol n W U m') (ha' : a'.IsUniform) (b : Symbol n V W m) (hb : b.IsUniform)
    (x ξ : CoordinateSpace n) :
    Integrable fun η : CoordinateSpace n ↦
      (a'.coefficient (x, ξ + (2 * π) • η)).comp (𝓕 (weightedSlice b x ξ) η) := by
  obtain ⟨Ca, hCa0, hCa⟩ := ha'.exists_bound_coefficient
  obtain ⟨Cb, hCb0, hCb⟩ := hb.exists_norm_fourier_weightedSlice_le (|m'| + (n : ℝ) + 1)
  have hcont1 : Continuous fun η : CoordinateSpace n ↦ a'.coefficient (x, ξ + (2 * π) • η) :=
    a'.contDiff_coefficient.continuous.comp
      (continuous_const.prodMk (continuous_const.add (continuous_const_smul _)))
  have hcont2 : Continuous fun η : CoordinateSpace n ↦ 𝓕 (weightedSlice b x ξ) η :=
    Continuous.comp
      (g := fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
        𝓕 (weightedSlice b q.1.1 q.1.2) q.2)
      (f := fun η ↦ ((x, ξ), η))
      hb.continuous_fourier_weightedSlice (continuous_const.prodMk continuous_id)
  have hcont : Continuous fun η : CoordinateSpace n ↦
      (a'.coefficient (x, ξ + (2 * π) • η)).comp (𝓕 (weightedSlice b x ξ) η) :=
    hcont1.clm_comp hcont2
  refine (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul
    (Ca * 2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (2 * π) ^ |m'| *
      (Cb * (1 + ‖ξ‖ ^ 2) ^ (m / 2)))).mono' hcont.aestronglyMeasurable
    (.of_forall fun η ↦ ?_)
  have h1 : ‖a'.coefficient (x, ξ + (2 * π) • η)‖ ≤
      Ca * (1 + ‖ξ + (2 * π) • η‖ ^ 2) ^ (m' / 2) := hCa x (ξ + (2 * π) • η)
  have h2 : (1 + ‖ξ + (2 * π) • η‖ ^ 2) ^ (m' / 2) ≤
      2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) *
        (1 + ‖(2 * π) • η‖ ^ 2) ^ (|m'| / 2) :=
    one_add_norm_add_sq_rpow_le_mul m' ξ ((2 * π) • η)
  have h3 : (1 + ‖(2 * π) • η‖ ^ 2) ^ (|m'| / 2) ≤
      (2 * π) ^ |m'| * (1 + ‖η‖ ^ 2) ^ (|m'| / 2) := by
    simpa only [abs_abs] using
      one_add_norm_smul_sq_rpow_le (by linarith [Real.two_le_pi]) |m'| η
  have hη : (1 + ‖η‖ ^ 2) ^ (|m'| / 2) *
      (1 + ‖η‖ ^ 2) ^ (-(|m'| + (n : ℝ) + 1) / 2) =
      (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  calc ‖(a'.coefficient (x, ξ + (2 * π) • η)).comp (𝓕 (weightedSlice b x ξ) η)‖
      ≤ ‖a'.coefficient (x, ξ + (2 * π) • η)‖ * ‖𝓕 (weightedSlice b x ξ) η‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Ca * (2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) *
          ((2 * π) ^ |m'| * (1 + ‖η‖ ^ 2) ^ (|m'| / 2)))) *
          (Cb * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
            (1 + ‖η‖ ^ 2) ^ (-(|m'| + (n : ℝ) + 1) / 2)) := by
        gcongr
        · exact h1.trans (by gcongr; exact h2.trans (by gcongr))
        · exact hCb x ξ η
    _ = Ca * 2 ^ (|m'| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m' / 2) * (2 * π) ^ |m'| *
          (Cb * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) *
          ((1 + ‖η‖ ^ 2) ^ (|m'| / 2) *
            (1 + ‖η‖ ^ 2) ^ (-(|m'| + (n : ℝ) + 1) / 2)) := by ring
    _ = _ := by rw [hη]

private lemma coefficient_uniformSharp_comp_const
    (a : Symbol n W U m') (ha : a.IsUniform) (b : Symbol n V W m) (hb : b.IsUniform)
    (L : ℂ →L[ℂ] V) (x ξ : CoordinateSpace n) :
    (a.uniformSharp (b.comp (Symbol.const L)) (hb.comp (isUniform_const L))).coefficient (x, ξ) =
      ((a.uniformSharp b hb).coefficient (x, ξ)).comp L := by
  let preW : (V →L[ℂ] W) →L[ℂ] (ℂ →L[ℂ] W) := (ContinuousLinearMap.compL ℂ ℂ V W).flip L
  let preU : (V →L[ℂ] U) →L[ℂ] (ℂ →L[ℂ] U) := (ContinuousLinearMap.compL ℂ ℂ V U).flip L
  change (a.uniformSharp (b.comp (Symbol.const L))
      (hb.comp (isUniform_const L))).coefficient (x, ξ) =
    preU ((a.uniformSharp b hb).coefficient (x, ξ))
  rw [Symbol.coefficient_uniformSharp (hb.comp (isUniform_const L)),
    Symbol.coefficient_uniformSharp hb]
  have hfw (η : CoordinateSpace n) :
      𝓕 (weightedSlice (b.comp (Symbol.const L)) x ξ) η = preW (𝓕 (weightedSlice b x ξ) η) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    simp only [Circle.smul_def]
    have hint : Integrable fun z : CoordinateSpace n ↦
        (𝐞 (-⟪z, η⟫) : ℂ) • weightedSlice b x ξ z :=
      (hb.integrable_weightedSlice x ξ).norm.mono'
        ((continuous_subtypeVal.comp
          (Real.continuous_fourierChar.comp (by fun_prop))).smul
          (contDiff_weightedSlice b x ξ).continuous).aestronglyMeasurable
        (.of_forall fun z ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
    rw [← preW.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    simp only [map_smul, preW, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, weightedSlice_apply, coefficient_comp,
      coefficient_const, ContinuousLinearMap.smul_comp]
  have hint_comp := integrable_comp_fourier_weightedSlice
    ((oneSubFrequencyLaplacian (m := m'))^[n + 1] a)
    (ha.iterate_oneSubFrequencyLaplacian (n + 1)) b hb x ξ
  rw [← preU.integral_comp_comm hint_comp]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [hfw η]
  rfl

private lemma coefficient_sharp_latticePiece_comp_const
    (a : Symbol n W U m') (b : Symbol n V W m) (L : ℂ →L[ℂ] V)
    (k : Fin n → ℤ) (x ξ : CoordinateSpace n) :
    (a.sharp ((b.comp (Symbol.const L)).latticePiece k)
      ((b.comp (Symbol.const L)).hasCompactSpatialSupport_latticePiece k)).coefficient (x, ξ) =
      ((a.sharp (b.latticePiece k)
        (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, ξ)).comp L := by
  let preW : (V →L[ℂ] W) →L[ℂ] (ℂ →L[ℂ] W) := (ContinuousLinearMap.compL ℂ ℂ V W).flip L
  let preU : (V →L[ℂ] U) →L[ℂ] (ℂ →L[ℂ] U) := (ContinuousLinearMap.compL ℂ ℂ V U).flip L
  change (a.sharp ((b.comp (Symbol.const L)).latticePiece k)
      ((b.comp (Symbol.const L)).hasCompactSpatialSupport_latticePiece k)).coefficient (x, ξ) =
    preU ((a.sharp (b.latticePiece k)
      (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, ξ))
  rw [Symbol.coefficient_sharp, Symbol.coefficient_sharp]
  have hfb (η : CoordinateSpace n) :
      𝓕 (fun y ↦ ((b.comp (Symbol.const L)).latticePiece k).coefficient (y, ξ)) η =
        preW (𝓕 (fun y ↦ (b.latticePiece k).coefficient (y, ξ)) η) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    simp only [Circle.smul_def]
    have hbk := b.hasCompactSpatialSupport_latticePiece k
    have hint0 : Integrable fun y : CoordinateSpace n ↦
        (b.latticePiece k).coefficient (y, ξ) := by
      rw [← hbk.coe_sliceSchwartz ξ]
      exact (hbk.sliceSchwartz ξ).integrable
    have hint : Integrable fun y : CoordinateSpace n ↦
        (𝐞 (-⟪y, η⟫) : ℂ) • (b.latticePiece k).coefficient (y, ξ) :=
      hint0.norm.mono'
        ((continuous_subtypeVal.comp
          (Real.continuous_fourierChar.comp (by fun_prop))).smul
          ((b.latticePiece k).contDiff_coefficient.continuous.comp
            (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        (.of_forall fun y ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
    rw [← preW.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    simp only [map_smul, preW, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, Symbol.coefficient_latticePiece, coefficient_comp,
      coefficient_const, ContinuousLinearMap.smul_comp]
  have hint_sharp : Integrable fun η : CoordinateSpace n ↦
      (𝐞 ⟪η, x⟫ : ℂ) • (a.coefficient (x, ξ + (2 * π) • η)).comp
        (𝓕 (fun y ↦ (b.latticePiece k).coefficient (y, ξ)) η) :=
    ((b.hasCompactSpatialSupport_latticePiece k).integrable_sharpIntegrand (a := a) (2 * π)
      (x, ξ)).congr (.of_forall fun η ↦
        sharpIntegrand_apply a (b.latticePiece k) (2 * π) (x, ξ) η)
  rw [← preU.integral_comp_comm hint_sharp]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [hfb η]
  simp only [map_smul, preW, preU, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_assoc]

/-- Pointwise lattice-piece series representation of `Symbol.uniformSharp`. -/
theorem coefficient_uniformSharp_eq_tsum_latticePiece (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (p : CoordinateSpace n × CoordinateSpace n) :
    (a.uniformSharp b hb).coefficient p =
      ∑' k : Fin n → ℤ,
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  ext v
  let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let preU : (V →L[ℂ] U) →L[ℂ] (ℂ →L[ℂ] U) := (ContinuousLinearMap.compL ℂ ℂ V U).flip L
  have hL := coefficient_uniformSharp_eq_tsum_latticePiece_of_completeSpace a ha
    (b.comp (Symbol.const L)) (hb.comp (isUniform_const L)) (x, ξ)
  rw [coefficient_uniformSharp_comp_const a ha b hb L x ξ] at hL
  have htsum :
      (∑' k : Fin n → ℤ, (a.sharp ((b.comp (Symbol.const L)).latticePiece k)
        ((b.comp (Symbol.const L)).hasCompactSpatialSupport_latticePiece k)).coefficient (x, ξ)) =
        (∑' k : Fin n → ℤ, (a.sharp (b.latticePiece k)
          (b.hasCompactSpatialSupport_latticePiece k)).coefficient (x, ξ)).comp L := by
    change _ = preU _
    rw [preU.map_tsum (summable_coefficient_sharp_latticePiece a ha b hb (x, ξ))]
    exact tsum_congr fun k ↦ coefficient_sharp_latticePiece_comp_const a b L k x ξ
  rw [htsum] at hL
  have h1 := congrArg (fun T : ℂ →L[ℂ] U ↦ T (1 : ℂ)) hL
  simpa only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul] using h1

/-- Pointwise asymptotic expansion identity for `uniformSharpRemainder`. -/
theorem coefficient_uniformSharpRemainder (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (N : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (uniformSharpRemainder a ha b hb N).coefficient p =
      (a.uniformSharp b hb).coefficient p -
        ∑ j ∈ range N, (a.sharpTerm b j).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  rw [uniformSharpRemainder, coefficient_symbolTsum,
    coefficient_uniformSharp_eq_tsum_latticePiece a ha b hb]
  have hsum_sharp := summable_coefficient_sharp_latticePiece a ha b hb (x, ξ)
  have hterm_zero (j : ℕ) {k : Fin n → ℤ} (hk : k ∉ localLatticeFinset x) :
      (a.sharpTerm (b.latticePiece k) j).coefficient (x, ξ) = 0 := by
    rw [coefficient_sharpTerm]
    simp [Symbol.mixedDeriv_latticePiece_eq_zero b hk]
  have hsum_poly : Summable fun k : Fin n → ℤ ↦
      ∑ j ∈ range N, (a.sharpTerm (b.latticePiece k) j).coefficient (x, ξ) :=
    summable_of_ne_finset_zero (s := localLatticeFinset x) fun k hk ↦
      Finset.sum_eq_zero fun j _ ↦ hterm_zero j hk
  have htsum_poly :
      (∑' k : Fin n → ℤ, ∑ j ∈ range N, (a.sharpTerm (b.latticePiece k) j).coefficient (x, ξ)) =
        ∑ j ∈ range N, (a.sharpTerm b j).coefficient (x, ξ) := by
    rw [tsum_eq_sum (s := localLatticeFinset x) fun k hk ↦
      Finset.sum_eq_zero fun j _ ↦ hterm_zero j hk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coefficient_sharpTerm, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← ContinuousLinearMap.comp_finsetSum]
    congr 1
    have hts := Symbol.tsum_mixedDeriv_latticePiece b (List.ofFn w) [] x ξ
    rw [tsum_eq_sum (s := localLatticeFinset x) fun k hk ↦
      Symbol.mixedDeriv_latticePiece_eq_zero b hk (List.ofFn w) [] ξ] at hts
    exact hts
  have hpoint (k : Fin n → ℤ) :
      (a.sharpRemainder (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)
          N).coefficient (x, ξ) =
        (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient
            (x, ξ) -
          ∑ j ∈ range N, (a.sharpTerm (b.latticePiece k) j).coefficient (x, ξ) := by
    have h := congrFun (coefficient_sharpRemainder (a := a)
      (b.hasCompactSpatialSupport_latticePiece k) N) (x, ξ)
    simpa only [Pi.sub_apply, Finset.sum_apply] using h
  simp_rw [hpoint]
  rw [hsum_sharp.tsum_sub hsum_poly, htsum_poly]

/-- First-order remainder identity: `a #_u b - a ∘ b = uniformSharpRemainder a b 1`. -/
theorem coefficient_uniformSharp_sub_comp (a : Symbol n W U m') (ha : a.IsUniform)
    (b : Symbol n V W m) (hb : b.IsUniform) (p : CoordinateSpace n × CoordinateSpace n) :
    (a.uniformSharp b hb).coefficient p - (a.comp b).coefficient p =
      (uniformSharpRemainder a ha b hb 1).coefficient p := by
  rw [coefficient_uniformSharpRemainder]
  simp

end UniformSharp

end Symbol

namespace ClassicalSymbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]

/-- **Classicality of global uniform composition:** if `a` and `b` are classical symbols whose
full symbols are uniform, then their global uniform composition `a #_u b` is classical with
principal symbol `a.principal.comp b.principal`. -/
theorem exists_classicalSymbol_uniformSharp
    (a : ClassicalSymbol n W U m') (ha : a.toSymbol.IsUniform)
    (b : ClassicalSymbol n V W m) (hb : b.toSymbol.IsUniform) :
    ∃ c : ClassicalSymbol n V U (m' + m),
      c.toSymbol = Symbol.uniformSharp a.toSymbol b.toSymbol hb ∧
        c.principal = a.principal.comp b.principal := by
  have hex : ∀ N : ℕ, ∃ r : Symbol n V U (m' + m - N), ∀ p, r.coefficient p =
      (Symbol.uniformSharp a.toSymbol b.toSymbol hb).coefficient p -
        ∑ j ∈ range N, (default : FrequencyCutoff (CoordinateSpace n)) p.2 •
          (sharpTerms a.term b.term j).coefficient p := by
    intro N
    have hord (k : ℕ) : m' + m - k - ((N - k : ℕ) : ℝ) ≤ m' + m - N := by
      have : (N : ℝ) ≤ k + ((N - k : ℕ) : ℝ) := by exact_mod_cast le_add_tsub
      linarith
    refine ⟨Symbol.uniformSharpRemainder a.toSymbol ha b.toSymbol hb N +
      ∑ k ∈ range N, Symbol.inclusion (hord k) ((a.sharpTerm b k).remainder default (N - k)),
      fun p ↦ ?_⟩
    simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Symbol.coefficient_inclusion,
      Symbol.coefficient_uniformSharpRemainder, Pi.add_apply, Finset.sum_apply,
      coefficient_remainder, toSymbol_sharpTerm, coefficient_sharpTerms_eq_sum_term_sharpTerm,
      Finset.smul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_range_diag_flip N
      fun k i ↦ (default : FrequencyCutoff (CoordinateSpace n)) p.2 •
        ((a.sharpTerm b k).term i).coefficient p]
    abel
  let c : ClassicalSymbol n V U (m' + m) :=
    { toSymbol := Symbol.uniformSharp a.toSymbol b.toSymbol hb
      term := sharpTerms a.term b.term
      exists_remainder' := ⟨default, hex⟩ }
  refine ⟨c, rfl, ?_⟩
  ext1
  funext z
  simp [c, principal_def]

end ClassicalSymbol

end TauCeti
