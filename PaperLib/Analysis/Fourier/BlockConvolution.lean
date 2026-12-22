/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Continuous

/-!
# Real Fourier Transform, Iterated Block Convolutions, and Orthant Folding

Real-valued Fourier transform (`Real.realFourier`), non-vacuous support-radius predicates
(`Real.HasSupportRadii`, `Real.HasSupportRadiusSumLT`, `Real.HasSupportRadiusSumLE`), real
convolution (`Real.realConv`), iterated `Real.blockConvolution`, the exact Fourier--convolution
bridge `Real.realFourier_blockProd_eq_blockConvolution`, block-partition hyperplane integration
(`Real.integral_mul_prod_blockConvolution_eq`), orthant and half-line folding
(`Real.integral_mul_prod_eq_sum_nonnegOrthant`, `Real.integral_Ioi_mul_eq_half_integral_abs_mul`),
and explicit non-vacuity and Gaussian witnesses.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped FourierTransform Convolution SchwartzMap Real Pointwise

namespace Real

section RealFourier

/-- The real Fourier transform of `f : ℝ → ℝ`: real part of `𝓕 (fun x ↦ (f x : ℂ))`. -/
noncomputable def realFourier (f : ℝ → ℝ) (t : ℝ) : ℝ := (𝓕 (fun x : ℝ ↦ (f x : ℂ)) t).re

lemma realFourier_def (f : ℝ → ℝ) (t : ℝ) :
    realFourier f t = (𝓕 (fun x : ℝ ↦ (f x : ℂ)) t).re := rfl

@[simp] lemma realFourier_zero : realFourier 0 = 0 := by ext t; simp [realFourier, Real.fourier_eq]

/-- Cosine integral formula for `realFourier` on integrable functions. -/
theorem realFourier_eq_integral_cos {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    realFourier f t = ∫ x : ℝ, f x * Real.cos (2 * π * x * t) := by
  rw [realFourier, Real.fourier_real_eq_integral_exp_smul]
  have hint : Integrable
      (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * t) * Complex.I) • (f x : ℂ)) :=
    (hf.ofReal (𝕜 := ℂ)).bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.reCLM_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [show -2 * π * x * t = -(2 * π * x * t) by ring, Real.cos_neg, mul_comm]

theorem abs_realFourier_le_integral_abs {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    |realFourier f t| ≤ ∫ x : ℝ, |f x| := by
  rw [realFourier_eq_integral_cos hf t]
  exact abs_integral_le_integral_abs.trans <| integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) hf.abs (ae_of_all _ fun _ ↦ by
      dsimp only; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

theorem continuous_realFourier {f : ℝ → ℝ} (hf : Integrable f) : Continuous (realFourier f) :=
  Complex.continuous_re.comp (hf.ofReal (𝕜 := ℂ)).continuous_fourier

private lemma fourier_ofReal_even_neg {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    𝓕 (fun x : ℝ ↦ (f x : ℂ)) (-t) = 𝓕 (fun x : ℝ ↦ (f x : ℂ)) t := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self]
  congr 1; ext x; rw [hf x]; congr 2; ring_nf

theorem even_realFourier {f : ℝ → ℝ} (hf : Function.Even f) : Function.Even (realFourier f) :=
  fun t ↦ by simp only [realFourier, fourier_ofReal_even_neg hf t]

/-- For even `f : ℝ → ℝ`, the complex Fourier transform is purely real (unconditionally). -/
theorem fourier_ofReal_eq_ofReal_realFourier {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    𝓕 (fun x : ℝ ↦ (f x : ℂ)) t = (realFourier f t : ℂ) := by
  have hneg : 𝓕 (fun x : ℝ ↦ (f x : ℂ)) (-t) = star (𝓕 (fun x : ℝ ↦ (f x : ℂ)) t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      RCLike.star_def, ← integral_conj]
    congr 1; ext x; simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_I]
  have him := congrArg Complex.im (hneg.symm.trans (fourier_ofReal_even_neg hf t))
  refine Complex.ext rfl ?_
  simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith

theorem fourierInv_ofReal_eq_ofReal_realFourier {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    𝓕⁻ (fun x : ℝ ↦ (f x : ℂ)) t = (realFourier f t : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_ofReal_even_neg hf t,
    fourier_ofReal_eq_ofReal_realFourier hf t]

/-- **Real Fourier inversion for even functions**: `realFourier (realFourier f) = f` whenever `f`
is continuous, even, and integrable with integrable `realFourier f`. -/
theorem realFourier_realFourier_eq_of_even {f : ℝ → ℝ} (hcont : Continuous f)
    (heven : Function.Even f) (hf : Integrable f) (hfhat : Integrable (realFourier f)) :
    realFourier (realFourier f) = f := by
  ext x
  have hcontℂ : Continuous (fun y : ℝ ↦ (f y : ℂ)) := Complex.continuous_ofReal.comp hcont
  have hF : 𝓕 (fun y : ℝ ↦ (f y : ℂ)) = fun t ↦ (realFourier f t : ℂ) :=
    funext (fourier_ofReal_eq_ofReal_realFourier heven)
  have hx := congrFun (hcontℂ.fourierInv_fourier_eq hf.ofReal (by rw [hF]; exact hfhat.ofReal)) x
  rw [hF, fourierInv_ofReal_eq_ofReal_realFourier (even_realFourier heven) x] at hx
  exact Complex.ofReal_injective hx

/-- The real Fourier transform restricted to the real Schwartz space `𝓢(ℝ, ℝ)`. -/
noncomputable def schwartzRealFourier (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM f))

@[simp] lemma schwartzRealFourier_apply (f : 𝓢(ℝ, ℝ)) (t : ℝ) :
    schwartzRealFourier f t = realFourier f t := rfl

theorem integrable_realFourier_schwartz (f : 𝓢(ℝ, ℝ)) : Integrable (realFourier f) := by
  rw [show realFourier f = ⇑(schwartzRealFourier f) from funext fun _ ↦ rfl]
  exact (schwartzRealFourier f).integrable (μ := volume)

theorem continuous_realFourier_schwartz (f : 𝓢(ℝ, ℝ)) : Continuous (realFourier f) :=
  continuous_realFourier f.integrable

theorem realFourier_realFourier_schwartz {f : 𝓢(ℝ, ℝ)} (hf : Function.Even (f : ℝ → ℝ)) :
    realFourier (realFourier f) = f :=
  realFourier_realFourier_eq_of_even f.continuous hf f.integrable
    (integrable_realFourier_schwartz f)

end RealFourier

section SupportRadii
variable {ι : Type*}

/-- Non-vacuous support-radius predicate: `s i ≥ 0` and every nonzero point `x` of `fhat i`
satisfies `|x| ≤ s i`. Zero components are handled seamlessly with `s i = 0`. -/
def HasSupportRadii (fhat : ι → ℝ → ℝ) (s : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧ (∀ i x, fhat i x ≠ 0 → |x| ≤ s i)

@[simp, grind =] lemma hasSupportRadii_iff (fhat : ι → ℝ → ℝ) (s : ι → ℝ) :
    HasSupportRadii fhat s ↔ (∀ i, 0 ≤ s i) ∧ (∀ i x, fhat i x ≠ 0 → |x| ≤ s i) := Iff.rfl

lemma HasSupportRadii.mono {fhat : ι → ℝ → ℝ} {s s' : ι → ℝ}
    (hs : HasSupportRadii fhat s) (hle : ∀ i, s i ≤ s' i) : HasSupportRadii fhat s' :=
  ⟨fun i ↦ (hs.1 i).trans (hle i), fun i x hx ↦ (hs.2 i x hx).trans (hle i)⟩

variable [Fintype ι]
/-- Strict total support-radius bound: `∃ s, HasSupportRadii fhat s ∧ ∑ i, s i < B`. -/
def HasSupportRadiusSumLT (fhat : ι → ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ s : ι → ℝ, HasSupportRadii fhat s ∧ ∑ i, s i < B

@[simp, grind =] lemma hasSupportRadiusSumLT_iff (fhat : ι → ℝ → ℝ) (B : ℝ) :
    HasSupportRadiusSumLT fhat B ↔ ∃ s : ι → ℝ, HasSupportRadii fhat s ∧ ∑ i, s i < B := Iff.rfl

/-- Closed total support-radius bound: `∃ s, HasSupportRadii fhat s ∧ ∑ i, s i ≤ B`. -/
def HasSupportRadiusSumLE (fhat : ι → ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ s : ι → ℝ, HasSupportRadii fhat s ∧ ∑ i, s i ≤ B

@[simp, grind =] lemma hasSupportRadiusSumLE_iff (fhat : ι → ℝ → ℝ) (B : ℝ) :
    HasSupportRadiusSumLE fhat B ↔ ∃ s : ι → ℝ, HasSupportRadii fhat s ∧ ∑ i, s i ≤ B := Iff.rfl

lemma HasSupportRadiusSumLT.mono {fhat : ι → ℝ → ℝ} {B B' : ℝ}
    (h : HasSupportRadiusSumLT fhat B) (hle : B ≤ B') : HasSupportRadiusSumLT fhat B' :=
  let ⟨s, hs, hsum⟩ := h; ⟨s, hs, hsum.trans_le hle⟩

lemma HasSupportRadiusSumLE.mono {fhat : ι → ℝ → ℝ} {B B' : ℝ}
    (h : HasSupportRadiusSumLE fhat B) (hle : B ≤ B') : HasSupportRadiusSumLE fhat B' :=
  let ⟨s, hs, hsum⟩ := h; ⟨s, hs, hsum.trans hle⟩

lemma HasSupportRadiusSumLT.toLE {fhat : ι → ℝ → ℝ} {B : ℝ}
    (h : HasSupportRadiusSumLT fhat B) : HasSupportRadiusSumLE fhat B :=
  let ⟨s, hs, hsum⟩ := h; ⟨s, hs, hsum.le⟩

lemma HasSupportRadiusSumLT.pos {fhat : ι → ℝ → ℝ} {B : ℝ}
    (h : HasSupportRadiusSumLT fhat B) : 0 < B :=
  let ⟨_, hs, hsum⟩ := h; lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hs.1 i) hsum

theorem HasSupportRadiusSumLT.sum_abs_lt {fhat : ι → ℝ → ℝ} {B : ℝ}
    (h : HasSupportRadiusSumLT fhat B) {u : ι → ℝ} (hu : ∀ i, fhat i (u i) ≠ 0) :
    ∑ i, |u i| < B :=
  let ⟨_, hs, hsum⟩ := h; (Finset.sum_le_sum fun i _ ↦ hs.2 i (u i) (hu i)).trans_lt hsum

theorem HasSupportRadiusSumLE.sum_abs_le {fhat : ι → ℝ → ℝ} {B : ℝ}
    (h : HasSupportRadiusSumLE fhat B) {u : ι → ℝ} (hu : ∀ i, fhat i (u i) ≠ 0) :
    ∑ i, |u i| ≤ B :=
  let ⟨_, hs, hsum⟩ := h; (Finset.sum_le_sum fun i _ ↦ hs.2 i (u i) (hu i)).trans hsum

theorem HasSupportRadii.sum_disjoint_lt {fhat : ι → ℝ → ℝ} {s : ι → ℝ} {L : ℝ}
    (hs : HasSupportRadii fhat s) (hsum : ∑ i, s i < L) {S T : Finset ι} (hdisj : Disjoint S T) :
    (∑ i ∈ S, s i) + (∑ i ∈ T, s i) < L := by
  classical
  rw [← Finset.sum_union hdisj]; exact (Finset.sum_le_univ_sum_of_nonneg hs.1).trans_lt hsum

theorem HasSupportRadii.sum_disjoint_lt_one_or {fhat : ι → ℝ → ℝ} {s : ι → ℝ}
    (hs : HasSupportRadii fhat s) (hsum : ∑ i, s i < 2) {S T : Finset ι} (hdisj : Disjoint S T) :
    (∑ i ∈ S, s i) < 1 ∨ (∑ i ∈ T, s i) < 1 := by
  have h := hs.sum_disjoint_lt hsum hdisj; by_contra hnot; push Not at hnot; linarith

end SupportRadii

section RealConvolution

/-- The pointwise product `∏ i ∈ B, f i x` over `B : Finset ι`. -/
def blockProd {ι : Type*} (f : ι → ℝ → ℝ) (B : Finset ι) (x : ℝ) : ℝ := ∏ i ∈ B, f i x

lemma blockProd_def {ι : Type*} (f : ι → ℝ → ℝ) (B : Finset ι) (x : ℝ) :
    blockProd f B x = ∏ i ∈ B, f i x := rfl

@[simp] lemma blockProd_empty {ι : Type*} (f : ι → ℝ → ℝ) (x : ℝ) : blockProd f ∅ x = 1 := by
  simp [blockProd]

@[simp] lemma blockProd_singleton {ι : Type*} (f : ι → ℝ → ℝ) (i : ι) (x : ℝ) :
    blockProd f {i} x = f i x := by simp [blockProd]

lemma blockProd_insert {ι : Type*} [DecidableEq ι] (f : ι → ℝ → ℝ) {a : ι} {B : Finset ι}
    (ha : a ∉ B) (x : ℝ) : blockProd f (insert a B) x = f a x * blockProd f B x :=
  Finset.prod_insert ha

lemma even_blockProd {ι : Type*} {f : ι → ℝ → ℝ} {B : Finset ι}
    (heven : ∀ i ∈ B, Function.Even (f i)) : Function.Even (blockProd f B) :=
  fun x ↦ Finset.prod_congr rfl fun i hi ↦ heven i hi x

lemma continuous_blockProd {ι : Type*} {f : ι → ℝ → ℝ} {B : Finset ι}
    (hcont : ∀ i ∈ B, Continuous (f i)) : Continuous (blockProd f B) := by
  unfold blockProd; fun_prop (disch := assumption)

/-- Real-valued convolution `(realConv f g) u = ∫ x : ℝ, f x * g (u - x)`. -/
noncomputable def realConv (f g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ x : ℝ, f x * g (u - x)

lemma realConv_def (f g : ℝ → ℝ) (u : ℝ) : realConv f g u = ∫ x : ℝ, f x * g (u - x) := rfl

@[simp] lemma zero_realConv (g : ℝ → ℝ) : realConv 0 g = 0 := by ext u; simp [realConv]

@[simp] lemma realConv_zero (f : ℝ → ℝ) : realConv f 0 = 0 := by ext u; simp [realConv]

theorem realConv_eq_convolution (f g : ℝ → ℝ) :
    realConv f g = f ⋆[ContinuousLinearMap.mul ℝ ℝ] g := by ext u; simp [realConv, convolution_mul]

theorem realConv_comm (f g : ℝ → ℝ) : realConv f g = realConv g f := by
  ext u; rw [realConv, realConv, ← integral_sub_left_eq_self (fun x ↦ f x * g (u - x)) volume u]
  congr 1; ext x; simp [mul_comm]

theorem even_realConv {f g : ℝ → ℝ} (hf : Function.Even f) (hg : Function.Even g) :
    Function.Even (realConv f g) := fun u ↦ by
  rw [realConv, realConv, ← integral_neg_eq_self]
  congr 1; ext x; rw [hf x, show -u - -x = -(u - x) by ring, hg (u - x)]

theorem integrable_realConv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (realConv f g) := by
  rw [realConv_eq_convolution]; exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg

theorem abs_realConv_le {f g : ℝ → ℝ} {C : ℝ} (hf : Integrable f)
    (hg : ∀ x, |g x| ≤ C) (u : ℝ) : |realConv f g u| ≤ C * ∫ x : ℝ, |f x| := by
  rw [realConv, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans <| integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) (hf.abs.const_mul C) (ae_of_all _ fun x ↦ by
      dsimp only; rw [abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hg (u - x)) (abs_nonneg _))

theorem continuous_realConv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Continuous g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) : Continuous (realConv f g) := by
  rw [realConv_eq_convolution]; rcases hg_bdd with ⟨C, hC⟩
  exact BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩ hf hg

theorem support_realConv_subset (f g : ℝ → ℝ) :
    Function.support (realConv f g) ⊆ Function.support f + Function.support g := by
  rw [realConv_eq_convolution]; exact support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)

theorem abs_le_add_of_realConv_ne_zero {f g : ℝ → ℝ} {a b u : ℝ}
    (hf : ∀ x, f x ≠ 0 → |x| ≤ a) (hg : ∀ y, g y ≠ 0 → |y| ≤ b)
    (hu : realConv f g u ≠ 0) : |u| ≤ a + b := by
  rcases Set.mem_add.mp (support_realConv_subset f g hu) with ⟨x, hx, y, hy, rfl⟩
  exact (abs_add_le x y).trans (add_le_add (hf x hx) (hg y hy))

/-- Pointwise associativity of `realConv` when `f, g, h` are integrable and `g` is bounded. -/
theorem realConv_assoc {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) : realConv (realConv f g) h = realConv f (realConv g h) := by
  rcases hg_bdd with ⟨C, hC⟩; ext u
  have hF_dom : Integrable (fun p : ℝ × ℝ ↦ C * (|f p.2| * |h (u - p.1)|)) (volume.prod volume) :=
    ((hh.comp_sub_left u).abs.mul_prod hf.abs).const_mul C |>.congr (ae_of_all _ fun _ ↦ by ring)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2) * h (u - p.1))
      (volume.prod volume) :=
    hF_dom.mono' ((hf.aestronglyMeasurable.comp_snd.mul
      (hg.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
        (measurePreserving_sub_prod volume volume).quasiMeasurePreserving)).mul
      (hh.comp_sub_left u).aestronglyMeasurable.comp_fst) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |f p.2| * |g (p.1 - p.2)| * |h (u - p.1)| ≤ |f p.2| * C * |h (u - p.1)| := by
              gcongr; exact hC _
          _ = C * (|f p.2| * |h (u - p.1)|) := by ring)
  calc realConv (realConv f g) h u
      = ∫ y : ℝ, ∫ x : ℝ, f x * g (y - x) * h (u - y) := by
          simp only [realConv]; congr 1; ext y; exact (integral_mul_const _ _).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, f x * g (y - x) * h (u - y) := integral_integral_swap hF_int
    _ = ∫ x : ℝ, ∫ z : ℝ, f x * g z * h (u - (z + x)) := by
          congr 1; ext x; rw [← integral_add_right_eq_self (fun y ↦ f x * g (y - x) * h (u - y)) x]
          simp [add_sub_cancel_right]
    _ = realConv f (realConv g h) u := by
          simp only [realConv]; congr 1; ext x; rw [← integral_const_mul]
          congr 1; ext z; rw [show u - (z + x) = (u - x) - z by ring, mul_assoc]

/-- For even integrable `f, g : ℝ → ℝ`, `realFourier` turns `realConv` into product. -/
theorem realFourier_realConv_eq_mul {f g : ℝ → ℝ} (hf_even : Function.Even f)
    (hg_even : Function.Even g) (hf : Integrable f) (hg : Integrable g) :
    realFourier (realConv f g) = realFourier f * realFourier g := by
  ext ξ; rw [realFourier, Pi.mul_apply]
  have hfun : (fun u : ℝ ↦ (realConv f g u : ℂ)) =
      (fun x : ℝ ↦ (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x : ℝ ↦ (g x : ℂ)) :=
    funext fun u ↦ by rw [realConv, convolution_mul]; simpa [Complex.ofReal_mul] using
      (integral_ofReal (𝕜 := ℂ) (f := fun x ↦ f x * g (u - x))).symm
  rw [hfun, Real.fourier_mul_convolution_eq (f₁ := fun x ↦ (f x : ℂ)) (f₂ := fun x ↦ (g x : ℂ))
      hf.ofReal hg.ofReal ξ, fourier_ofReal_eq_ofReal_realFourier hf_even ξ,
    fourier_ofReal_eq_ofReal_realFourier hg_even ξ]; simp

theorem abs_le_integral_abs_realFourier {f : ℝ → ℝ} (hcont : Continuous f) (heven : Function.Even f)
    (hf : Integrable f) (hfhat : Integrable (realFourier f)) (x : ℝ) :
    |f x| ≤ ∫ t : ℝ, |realFourier f t| := by
  rw [← congrFun (realFourier_realFourier_eq_of_even hcont heven hf hfhat) x]
  exact abs_realFourier_le_integral_abs hfhat x

theorem integrable_mul_of_integrable_realFourier {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_even : Function.Even f)
    (hf_int : Integrable f) (hfhat_int : Integrable (realFourier f)) (hg_int : Integrable g) :
    Integrable (f * g) :=
  hg_int.bdd_mul hf_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs] using
      abs_le_integral_abs_realFourier hf_cont hf_even hf_int hfhat_int x)

/-- **Fourier--convolution identity for even functions**: for continuous, even, integrable
`f, g : ℝ → ℝ` with integrable real Fourier transforms,
`realFourier (f * g) = realConv (realFourier f) (realFourier g)` everywhere. -/
theorem realFourier_mul_eq_convolution {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hfhat_int : Integrable (realFourier f)) (hghat_int : Integrable (realFourier g)) :
    realFourier (f * g) = realConv (realFourier f) (realFourier g) := by
  set h := realConv (realFourier f) (realFourier g)
  have hh_fourier : realFourier h = f * g := by
    rw [realFourier_realConv_eq_mul (even_realFourier hf_even) (even_realFourier hg_even)
        hfhat_int hghat_int,
      realFourier_realFourier_eq_of_even hf_cont hf_even hf_int hfhat_int,
      realFourier_realFourier_eq_of_even hg_cont hg_even hg_int hghat_int]
  rw [← hh_fourier]
  exact realFourier_realFourier_eq_of_even
    (continuous_realConv hfhat_int (continuous_realFourier hg_int)
      ⟨∫ x : ℝ, |g x|, abs_realFourier_le_integral_abs hg_int⟩)
    (even_realConv (even_realFourier hf_even) (even_realFourier hg_even))
    (integrable_realConv hfhat_int hghat_int)
    (hh_fourier ▸ integrable_mul_of_integrable_realFourier hf_cont hf_even hf_int hfhat_int hg_int)

theorem realFourier_mul_schwartz {f g : 𝓢(ℝ, ℝ)}
    (hf : Function.Even (f : ℝ → ℝ)) (hg : Function.Even (g : ℝ → ℝ)) :
    realFourier ((f : ℝ → ℝ) * (g : ℝ → ℝ)) = realConv (realFourier f) (realFourier g) :=
  realFourier_mul_eq_convolution f.continuous g.continuous hf hg f.integrable g.integrable
    (integrable_realFourier_schwartz f) (integrable_realFourier_schwartz g)

end RealConvolution

section BlockConvolution

/-- Iterated convolution of a list of functions `ℝ → ℝ` via `realConv`. -/
noncomputable def convList : List (ℝ → ℝ) → ℝ → ℝ
  | [] => 0
  | [g] => g
  | g :: g' :: gs => realConv g (convList (g' :: gs))

@[simp] lemma convList_nil : convList [] = 0 := rfl

@[simp] lemma convList_singleton (g : ℝ → ℝ) : convList [g] = g := rfl

lemma convList_cons_of_ne_nil (g : ℝ → ℝ) {gs : List (ℝ → ℝ)} (hgs : gs ≠ []) :
    convList (g :: gs) = realConv g (convList gs) := by cases gs <;> [contradiction; rfl]

private lemma convList_append_pair (l : List (ℝ → ℝ)) (f g : ℝ → ℝ) :
    convList (l ++ [f, g]) = convList (l ++ [realConv f g]) := by
  induction l with
  | nil => rfl
  | cons h _ ih => rw [List.cons_append, List.cons_append,
      convList_cons_of_ne_nil h (by simp), convList_cons_of_ne_nil h (by simp), ih]

lemma even_convList : ∀ {ls : List (ℝ → ℝ)}, (∀ g ∈ ls, Function.Even g) →
    Function.Even (convList ls)
  | [], _ => Function.Even.zero
  | [g], h => h g (by simp)
  | g :: g' :: gs, h =>
      even_realConv (h g (by simp)) (even_convList (ls := g' :: gs) fun f hf ↦ h f (by simp [hf]))

lemma integrable_convList : ∀ {ls : List (ℝ → ℝ)}, (∀ g ∈ ls, Integrable g) →
    Integrable (convList ls)
  | [], _ => integrable_zero _ _ _
  | [g], h => h g (by simp)
  | g :: g' :: gs, h => integrable_realConv (h g (by simp))
      (integrable_convList (ls := g' :: gs) fun f hf ↦ h f (by simp [hf]))

/-- Permutation invariance of `convList` everywhere for bounded integrable functions. -/
theorem convList_perm {l₁ l₂ : List (ℝ → ℝ)} (hp : l₁.Perm l₂)
    (hint : ∀ g ∈ l₁, Integrable g) (hbdd : ∀ g ∈ l₁, ∃ C, ∀ x, |g x| ≤ C) :
    convList l₁ = convList l₂ := by
  induction hp with
  | nil => rfl
  | @cons a t₁ t₂ hpt ih => cases t₁ with
    | nil => have ht₂ : t₂ = [] := (List.Perm.nil_eq hpt).symm; subst ht₂; rfl
    | cons b t₁' =>
      have ht₂_ne : t₂ ≠ [] := fun h ↦ List.cons_ne_nil b t₁' (List.Perm.nil_eq (h ▸ hpt).symm).symm
      rw [convList_cons_of_ne_nil a (List.cons_ne_nil b t₁'), convList_cons_of_ne_nil a ht₂_ne,
        ih (fun g hg ↦ hint g (by simp [hg])) (fun g hg ↦ hbdd g (by simp [hg]))]
  | @swap x y l => cases l with
    | nil => exact realConv_comm y x
    | cons z l' =>
      have hl := integrable_convList (ls := z :: l') fun g hg ↦ hint g (by simp [hg])
      change realConv y (realConv x (convList (z :: l'))) =
        realConv x (realConv y (convList (z :: l')))
      rw [← realConv_assoc (hint y (by simp)) (hint x (by simp)) hl (hbdd x (by simp)),
        realConv_comm y x,
        realConv_assoc (hint x (by simp)) (hint y (by simp)) hl (hbdd y (by simp))]
  | @trans _ _ _ hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hint hbdd).trans
      (ih₂ (fun g hg ↦ hint g (hp₁.mem_iff.mpr hg)) (fun g hg ↦ hbdd g (hp₁.mem_iff.mpr hg)))

private lemma abs_le_sum_of_convList_map_ne_zero {ι : Type*} (fhat : ι → ℝ → ℝ) (s : ι → ℝ) :
    ∀ {l : List ι}, (∀ i ∈ l, ∀ x, fhat i x ≠ 0 → |x| ≤ s i) →
      ∀ w : ℝ, convList (l.map fhat) w ≠ 0 → |w| ≤ (l.map s).sum
  | [], _, _, hw => by simp at hw
  | [a], hs, w, hw => by simpa using hs a (by simp) w hw
  | a :: b :: t, hs, w, hw => by
    simp only [List.map_cons, List.sum_cons] at hw ⊢
    exact abs_le_add_of_realConv_ne_zero (hs a (by simp))
      (abs_le_sum_of_convList_map_ne_zero fhat s (l := b :: t) (fun i hi ↦ hs i (by simp [hi]))) hw

private lemma forall_mem_sort_map {ι : Type*} [LinearOrder ι] {P : (ℝ → ℝ) → Prop}
    {fhat : ι → ℝ → ℝ} {B : Finset ι} (h : ∀ i ∈ B, P (fhat i)) :
    ∀ g ∈ (B.sort (· ≤ ·)).map fhat, P g := fun _ hg ↦ by
  rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩; exact h i ((Finset.mem_sort _).mp hi)

private lemma sort_map_ne_nil {ι : Type*} [LinearOrder ι] (fhat : ι → ℝ → ℝ) {B : Finset ι}
    (hB : B.Nonempty) : (B.sort (· ≤ ·)).map fhat ≠ [] := by
  simp only [ne_eq, List.map_eq_nil_iff]
  exact fun h ↦ hB.ne_empty (Finset.card_eq_zero.mp (by rw [← Finset.length_sort (· ≤ ·), h]; rfl))

variable {ι : Type*} [LinearOrder ι]

/-- Iterated block convolution over `B : Finset ι`, computed by sorting `B` in increasing order
and folding `realConv`. -/
noncomputable def blockConvolution (fhat : ι → ℝ → ℝ) (B : Finset ι) (w : ℝ) : ℝ :=
  convList ((B.sort (· ≤ ·)).map fhat) w

lemma blockConvolution_def (fhat : ι → ℝ → ℝ) (B : Finset ι) (w : ℝ) :
    blockConvolution fhat B w = convList ((B.sort (· ≤ ·)).map fhat) w := rfl

@[simp] lemma blockConvolution_empty (fhat : ι → ℝ → ℝ) :
    blockConvolution fhat (∅ : Finset ι) = 0 := by ext w; simp [blockConvolution]

@[simp] lemma blockConvolution_singleton (fhat : ι → ℝ → ℝ) (i : ι) :
    blockConvolution fhat {i} = fhat i := by ext w; simp [blockConvolution]

lemma blockConvolution_pair (fhat : ι → ℝ → ℝ) {a b : ι} (hab : a ≠ b) :
    blockConvolution fhat {a, b} = realConv (fhat a) (fhat b) := by
  have hlt : ∀ {x y : ι}, x < y → blockConvolution fhat {x, y} = realConv (fhat x) (fhat y) :=
    fun {x y} hxy ↦ by
      have hs : ({x, y} : Finset ι).sort (· ≤ ·) = [x, y] := by
        simpa using Finset.sort_insert (s := {y}) (a := x) (r := (· ≤ ·))
          (by simp [hxy.le]) (by simp [hxy.ne])
      ext w; simp [blockConvolution, hs, convList]
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt h
  · rw [Finset.pair_comm a b, hlt h, realConv_comm]

theorem even_blockConvolution {fhat : ι → ℝ → ℝ} {B : Finset ι}
    (heven : ∀ i ∈ B, Function.Even (fhat i)) : Function.Even (blockConvolution fhat B) :=
  even_convList (forall_mem_sort_map heven)

theorem integrable_blockConvolution {fhat : ι → ℝ → ℝ} {B : Finset ι}
    (hint : ∀ i ∈ B, Integrable (fhat i)) : Integrable (blockConvolution fhat B) :=
  integrable_convList (forall_mem_sort_map hint)

theorem abs_le_sum_of_blockConvolution_ne_zero {fhat : ι → ℝ → ℝ} {s : ι → ℝ} {B : Finset ι}
    {w : ℝ} (hs : ∀ i ∈ B, ∀ x, fhat i x ≠ 0 → |x| ≤ s i) (hw : blockConvolution fhat B w ≠ 0) :
    |w| ≤ ∑ i ∈ B, s i := by
  rw [show ∑ i ∈ B, s i = ((B.sort (· ≤ ·)).map s).sum by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl]
  exact abs_le_sum_of_convList_map_ne_zero fhat s
    (fun i hi ↦ hs i ((Finset.mem_sort _).mp hi)) w hw

theorem blockConvolution_insert_of_bdd {fhat : ι → ℝ → ℝ} {a : ι} {B : Finset ι}
    (ha : a ∉ B) (hB : B.Nonempty) (hint : ∀ i ∈ insert a B, Integrable (fhat i))
    (hbdd : ∀ i ∈ insert a B, ∃ C, ∀ x, |fhat i x| ≤ C) :
    blockConvolution fhat (insert a B) = realConv (fhat a) (blockConvolution fhat B) := by
  have hperm : ((insert a B).sort (· ≤ ·)).Perm (a :: B.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe]
    change (((insert a B).sort (· ≤ ·) : Multiset ι)) = a ::ₘ (B.sort (· ≤ ·) : Multiset ι)
    rw [Finset.sort_eq, Finset.sort_eq, Finset.insert_val, Multiset.ndinsert_of_notMem ha]
  ext w
  have heq := convList_perm (hperm.map fhat) (forall_mem_sort_map hint) (forall_mem_sort_map hbdd)
  rw [blockConvolution_def, congrFun heq w, List.map_cons,
    convList_cons_of_ne_nil _ (sort_map_ne_nil fhat hB)]; rfl

theorem blockConvolution_map_of_bdd {ι' : Type*} [LinearOrder ι'] (e : ι' ≃ ι)
    {fhat : ι → ℝ → ℝ} {B : Finset ι'} (hint : ∀ i ∈ B, Integrable (fhat (e i)))
    (hbdd : ∀ i ∈ B, ∃ C, ∀ x, |fhat (e i) x| ≤ C) :
    blockConvolution fhat (B.map e.toEmbedding) = blockConvolution (fhat ∘ e) B := by
  have hperm : ((B.map e.toEmbedding).sort (· ≤ ·)).Perm ((B.sort (· ≤ ·)).map e) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sort_eq]; rfl
  ext w; exact congrFun (convList_perm (by simpa [List.map_map] using hperm.map fhat)
    (forall_mem_sort_map fun _ hj ↦ by
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hint i hi)
    (forall_mem_sort_map fun _ hj ↦ by
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hbdd i hi)) w

private theorem blockProd_fourier_package {f : ι → ℝ → ℝ} {B : Finset ι} (hB : B.Nonempty)
    (hcont : ∀ i ∈ B, Continuous (f i)) (heven : ∀ i ∈ B, Function.Even (f i))
    (hint : ∀ i ∈ B, Integrable (f i)) (hhat : ∀ i ∈ B, Integrable (realFourier (f i))) :
    Continuous (blockProd f B) ∧ Function.Even (blockProd f B) ∧ Integrable (blockProd f B) ∧
      Integrable (realFourier (blockProd f B)) ∧
      realFourier (blockProd f B) = blockConvolution (fun i ↦ realFourier (f i)) B := by
  induction hB using Finset.Nonempty.cons_induction with
  | singleton a =>
    have ha : a ∈ ({a} : Finset ι) := Finset.mem_singleton_self a
    rw [show blockProd f {a} = f a from funext (blockProd_singleton f a),
      blockConvolution_singleton]
    exact ⟨hcont a ha, heven a ha, hint a ha, hhat a ha, rfl⟩
  | cons a s ha hs ih =>
    have ha_m : a ∈ Finset.cons a s ha := Finset.mem_cons_self a s
    have hsub : ∀ i ∈ s, i ∈ Finset.cons a s ha := fun _ hi ↦ Finset.mem_cons.mpr (.inr hi)
    obtain ⟨sc, se, si, sh, seq⟩ := ih (fun i hi ↦ hcont i (hsub i hi))
      (fun i hi ↦ heven i (hsub i hi)) (fun i hi ↦ hint i (hsub i hi))
      (fun i hi ↦ hhat i (hsub i hi))
    have hprod : blockProd f (Finset.cons a s ha) = f a * blockProd f s :=
      funext fun _ ↦ Finset.prod_cons ha
    have hconv_eq := hprod ▸ realFourier_mul_eq_convolution (hcont a ha_m) sc (heven a ha_m) se
      (hint a ha_m) si (hhat a ha_m) sh
    have hce : Finset.cons a s ha = insert a s := Finset.cons_eq_insert a s ha
    have hblock_eq : blockConvolution (fun i ↦ realFourier (f i)) (Finset.cons a s ha) =
        realConv (realFourier (f a)) (blockConvolution (fun i ↦ realFourier (f i)) s) := by
      rw [hce]; exact blockConvolution_insert_of_bdd ha hs (fun i hi ↦ hhat i (by rwa [hce]))
        (fun i hi ↦ ⟨∫ x : ℝ, |f i x|, abs_realFourier_le_integral_abs (hint i (by rwa [hce]))⟩)
    exact ⟨hprod ▸ (hcont a ha_m).mul sc, hprod ▸ fun x ↦ by simp [heven a ha_m x, se x],
      hprod ▸ integrable_mul_of_integrable_realFourier (hcont a ha_m) (heven a ha_m)
        (hint a ha_m) (hhat a ha_m) si,
      hconv_eq ▸ integrable_realConv (hhat a ha_m) sh, by rw [hconv_eq, seq, hblock_eq]⟩

/-- **End-to-end Fourier--convolution bridge for block products**: for any nonempty `B : Finset ι`
and even continuous integrable `f i` with integrable real Fourier transforms,
`realFourier (blockProd f B) = blockConvolution (fun i ↦ realFourier (f i)) B` everywhere. -/
theorem realFourier_blockProd_eq_blockConvolution {f : ι → ℝ → ℝ} {B : Finset ι} (hB : B.Nonempty)
    (hcont : ∀ i ∈ B, Continuous (f i)) (heven : ∀ i ∈ B, Function.Even (f i))
    (hint : ∀ i ∈ B, Integrable (f i)) (hhat : ∀ i ∈ B, Integrable (realFourier (f i))) :
    realFourier (blockProd f B) = blockConvolution (fun i ↦ realFourier (f i)) B :=
  (blockProd_fourier_package hB hcont heven hint hhat).2.2.2.2

theorem integrable_blockProd_of_integrable_realFourier {f : ι → ℝ → ℝ} {B : Finset ι}
    (hB : B.Nonempty) (hcont : ∀ i ∈ B, Continuous (f i)) (heven : ∀ i ∈ B, Function.Even (f i))
    (hint : ∀ i ∈ B, Integrable (f i)) (hhat : ∀ i ∈ B, Integrable (realFourier (f i))) :
    Integrable (blockProd f B) := (blockProd_fourier_package hB hcont heven hint hhat).2.2.1

theorem realFourier_blockProd_schwartz_eq_blockConvolution {f : ι → 𝓢(ℝ, ℝ)} {B : Finset ι}
    (hB : B.Nonempty) (heven : ∀ i ∈ B, Function.Even (f i : ℝ → ℝ)) :
    realFourier (blockProd (fun i x ↦ f i x) B) =
      blockConvolution (fun i ↦ realFourier (f i)) B :=
  realFourier_blockProd_eq_blockConvolution hB (fun i _ ↦ (f i).continuous) heven
    (fun i _ ↦ (f i).integrable) (fun i _ ↦ integrable_realFourier_schwartz (f i))

end BlockConvolution

section BlockPartition

/-- A family `B : ι → Finset κ` is a block partition of `κ` if every block is nonempty, distinct
blocks are disjoint, and every `k : κ` belongs to some block. -/
def IsBlockPartition {ι κ : Type*} (B : ι → Finset κ) : Prop :=
  (∀ r, (B r).Nonempty) ∧ Pairwise (fun r s ↦ Disjoint (B r) (B s)) ∧ ∀ k, ∃ r, k ∈ B r

@[simp, grind =] lemma isBlockPartition_iff {ι κ : Type*} (B : ι → Finset κ) :
    IsBlockPartition B ↔
      (∀ r, (B r).Nonempty) ∧ Pairwise (fun r s ↦ Disjoint (B r) (B s)) ∧ ∀ k, ∃ r, k ∈ B r :=
  Iff.rfl

theorem isBlockPartition_iff_biUnion_eq_univ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : ι → Finset κ) :
    IsBlockPartition B ↔ (∀ r, (B r).Nonempty) ∧
      Pairwise (fun r s ↦ Disjoint (B r) (B s)) ∧ Finset.univ.biUnion B = Finset.univ := by
  simp only [IsBlockPartition, Finset.ext_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    iff_true]

/-- The block-sum projection `blockSumVec B u r = ∑ i ∈ B r, u i`. -/
def blockSumVec {ι κ : Type*} (B : ι → Finset κ) (u : κ → ℝ) (r : ι) : ℝ := ∑ i ∈ B r, u i

lemma blockSumVec_def {ι κ : Type*} (B : ι → Finset κ) (u : κ → ℝ) (r : ι) :
    blockSumVec B u r = ∑ i ∈ B r, u i := rfl

lemma measurable_blockSumVec {ι κ : Type*} (B : ι → Finset κ) : Measurable (blockSumVec B) :=
  Measurable.of_eval fun r ↦ Finset.measurable_sum (B r) fun i _ ↦ measurable_pi_apply i

lemma IsBlockPartition.sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : ι → Finset κ} (hB : IsBlockPartition B) (a : κ → ℝ) :
    ∑ r : ι, ∑ i ∈ B r, a i = ∑ i : κ, a i := by
  classical
  rw [← ((isBlockPartition_iff_biUnion_eq_univ B).mp hB).2.2,
    Finset.sum_biUnion fun r _ s _ hrs ↦ hB.2.1 hrs]

private lemma integrable_and_integral_realConv_param {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] {f g : ℝ → ℝ} {H : α × ℝ → ℝ}
    (hint : Integrable (fun p : (α × ℝ) × ℝ ↦ H (p.1.1, p.1.2 + p.2) * (f p.1.2 * g p.2))
      ((ν.prod volume).prod volume)) :
    Integrable (fun p : α × ℝ ↦ H p * realConv f g p.2) (ν.prod volume) ∧
      ∫ p : α × ℝ, H p * realConv f g p.2 ∂(ν.prod volume) =
        ∫ p : (α × ℝ) × ℝ, H (p.1.1, p.1.2 + p.2) * (f p.1.2 * g p.2)
          ∂((ν.prod volume).prod volume) := by
  let eInv : (α × ℝ) × ℝ ≃ᵐ (α × ℝ) × ℝ :=
    { toFun := fun q ↦ ((q.1.1, q.2), q.1.2 - q.2), invFun := fun p ↦ ((p.1.1, p.1.2 + p.2), p.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst) }
  have hmp_inv : MeasurePreserving eInv ((ν.prod volume).prod volume)
      ((ν.prod volume).prod volume) := by
    have h1 := measurePreserving_prodAssoc ν (volume : Measure ℝ) (volume : Measure ℝ)
    have h2 := h1.symm.comp (((MeasurePreserving.id ν).prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).comp (measurePreserving_sub_prod volume volume))).comp h1)
    rwa [show (⇑eInv : (α × ℝ) × ℝ → (α × ℝ) × ℝ) = ⇑MeasurableEquiv.prodAssoc.symm ∘
      (Prod.map id fun z : ℝ × ℝ ↦ (z.2, z.1 - z.2)) ∘ ⇑MeasurableEquiv.prodAssoc by
      ext ⟨⟨_, _⟩, _⟩ <;> rfl]
  have hinv_int : Integrable (fun q : (α × ℝ) × ℝ ↦ H q.1 * (f q.2 * g (q.1.2 - q.2)))
      ((ν.prod volume).prod volume) :=
    ((hmp_inv.integrable_comp_emb eInv.measurableEmbedding).mpr hint).congr
      (ae_of_all _ fun ⟨⟨_, _⟩, _⟩ ↦ by simp [eInv])
  have hproj : (fun p : α × ℝ ↦ ∫ x : ℝ, H p * (f x * g (p.2 - x))) =
      fun p : α × ℝ ↦ H p * realConv f g p.2 := funext fun ⟨a, w⟩ ↦ integral_const_mul (H (a, w)) _
  refine ⟨hproj ▸ hinv_int.integral_prod_left, ?_⟩
  rw [← hproj, ← integral_prod _ hinv_int]
  simpa [eInv] using hmp_inv.integral_comp eInv.measurableEmbedding
    (fun p : (α × ℝ) × ℝ ↦ H (p.1.1, p.1.2 + p.2) * (f p.1.2 * g p.2))

private noncomputable def splitCoord {κ : Type*} [DecidableEq κ] (b : κ) :
    (κ → ℝ) ≃ᵐ ({i : κ // i ≠ b} → ℝ) × ℝ :=
  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) (fun i ↦ i = b)).trans
    MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique {i : κ // i = b} ℝ))

private lemma splitCoord_symm_self {κ : Type*} [DecidableEq κ] (b : κ)
    (v : {i : κ // i ≠ b} → ℝ) (y : ℝ) : (splitCoord b).symm (v, y) b = y := by
  simp [splitCoord]; rfl

private lemma splitCoord_symm_ne {κ : Type*} [DecidableEq κ] (b : κ)
    (v : {i : κ // i ≠ b} → ℝ) (y : ℝ) {k : κ} (hk : k ≠ b) :
    (splitCoord b).symm (v, y) k = v ⟨k, hk⟩ := by simp [splitCoord, hk]; rfl

private lemma measurePreserving_splitCoord {κ : Type*} [Fintype κ] [DecidableEq κ] (b : κ) :
    MeasurePreserving (splitCoord b) volume (volume.prod volume) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) (fun i ↦ i = b))
      volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) (fun i ↦ i = b)
  exact ((MeasurePreserving.id _).prod
    (volume_preserving_funUnique {i : κ // i = b} ℝ)).comp (Measure.measurePreserving_swap.comp h1)

private lemma collapse_pair_step {ι κ : Type*} [Fintype κ] [LinearOrder κ]
    {fhat : κ → ℝ → ℝ} {B : ι → Finset κ} (hB : IsBlockPartition B) {g : (ι → ℝ) → ℝ}
    {r₀ : ι} {a b : κ} (hab : a < b) (ha : a ∈ B r₀) (hb : b ∈ B r₀)
    (hsort_last : ∃ p : List κ, (B r₀).sort (· ≤ ·) = p ++ [a, b])
    (hint : Integrable (fun u : κ → ℝ ↦ g (blockSumVec B u) * ∏ i, fhat i (u i)) volume) :
    let κ' := {i : κ // i ≠ b}
    let B' : ι → Finset κ' := fun r ↦ Finset.univ.filter fun x ↦ x.val ∈ B r
    let fhat' : κ' → ℝ → ℝ := fun x ↦ if x.val = a then realConv (fhat a) (fhat b) else fhat x.val
    IsBlockPartition B' ∧ (∀ r, blockConvolution fhat' (B' r) = blockConvolution fhat (B r)) ∧
      Integrable (fun u' : κ' → ℝ ↦ g (blockSumVec B' u') * ∏ i, fhat' i (u' i)) volume ∧
      ∫ u' : κ' → ℝ, g (blockSumVec B' u') * ∏ i, fhat' i (u' i) =
        ∫ u : κ → ℝ, g (blockSumVec B u) * ∏ i, fhat i (u i) := by
  classical
  let κ' := {i : κ // i ≠ b}; let a' : κ' := ⟨a, hab.ne⟩
  let B' : ι → Finset κ' := fun r ↦ Finset.univ.filter fun x ↦ x.val ∈ B r
  let fhat' : κ' → ℝ → ℝ := fun x ↦ if x.val = a then realConv (fhat a) (fhat b) else fhat x.val
  have hmem_B' : ∀ r (x : κ'), x ∈ B' r ↔ x.val ∈ B r := fun r x ↦ by simp [B']
  have hB'_part : IsBlockPartition B' := ⟨fun r ↦ by
    by_cases hr : r = r₀
    · subst hr; exact ⟨a', (hmem_B' r a').mpr ha⟩
    · obtain ⟨k, hk⟩ := hB.1 r
      exact ⟨⟨k, fun h ↦ Finset.disjoint_left.mp (hB.2.1 hr) (h ▸ hk) hb⟩, by simp [B', hk]⟩,
    fun r s hrs ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
      Finset.disjoint_left.mp (hB.2.1 hrs) ((hmem_B' r x).mp h1) ((hmem_B' s x).mp h2),
    fun x ↦ let ⟨r, hr⟩ := hB.2.2 x.val; ⟨r, (hmem_B' r x).mpr hr⟩⟩
  have hsort_val : ∀ r, ((B' r).sort (· ≤ ·)).map Subtype.val =
      ((B r).sort (· ≤ ·)).filter (fun k ↦ decide (k ≠ b)) := fun r ↦ by
    have hperm : (((B' r).sort (· ≤ ·)).map Subtype.val).Perm
        (((B r).sort (· ≤ ·)).filter (fun k ↦ decide (k ≠ b))) :=
      (List.perm_ext_iff_of_nodup (((B' r).sort_nodup (· ≤ ·)).map Subtype.val_injective)
        (((B r).sort_nodup (· ≤ ·)).filter _)).mpr fun k ↦ by
        simp only [List.mem_map, Finset.mem_sort, hmem_B', List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨x, hx, hxk⟩ ↦ ⟨hxk ▸ hx, hxk ▸ x.property⟩, fun ⟨hk, hkb⟩ ↦ ⟨⟨k, hkb⟩, hk, rfl⟩⟩
    exact hperm.eq_of_pairwise'
      (List.pairwise_map.mpr (((B' r).pairwise_sort (· ≤ ·)).imp fun h ↦ h) :
        (((B' r).sort (· ≤ ·)).map Subtype.val).Pairwise (· ≤ ·))
      (((B r).pairwise_sort (· ≤ ·)).filter _ : (((B r).sort (· ≤ ·)).filter _).Pairwise (· ≤ ·))
  have hconv_eq : ∀ r, blockConvolution fhat' (B' r) = blockConvolution fhat (B r) := fun r ↦ by
    have hcomp : ((B' r).sort (· ≤ ·)).map fhat' = (((B' r).sort (· ≤ ·)).map Subtype.val).map
        (fun k ↦ if k = a then realConv (fhat a) (fhat b) else fhat k) := by rw [List.map_map]; rfl
    by_cases hr : r = r₀
    · subst hr; rcases hsort_last with ⟨p, hp⟩
      have hnd := (B r).sort_nodup (· ≤ ·); rw [hp, List.nodup_append] at hnd
      have hp_f : p.filter (fun k ↦ decide (k ≠ b)) = p :=
        List.filter_eq_self.mpr fun k hk ↦ decide_eq_true (fun h ↦ hnd.2.2 k hk b (by simp) h)
      have hmap : ((B' r).sort (· ≤ ·)).map fhat' = p.map fhat ++ [realConv (fhat a) (fhat b)] := by
        rw [hcomp, hsort_val r, show ((B r).sort (· ≤ ·)).filter (fun k ↦ decide (k ≠ b)) = p ++ [a]
          by rw [hp, List.filter_append, hp_f]; simp [hab.ne], List.map_append]; congr 1
        · exact List.map_congr_left fun k hk ↦ by
            have hka : k ≠ a := fun h ↦ hnd.2.2 k hk a (by simp) h; simp [hka]
        · simp
      ext w; rw [blockConvolution_def, blockConvolution_def, hmap, hp, List.map_append]
      exact congrFun (convList_append_pair (p.map fhat) (fhat a) (fhat b)).symm w
    · have hb_not : b ∉ B r := Finset.disjoint_left.mp (hB.2.1 (Ne.symm hr)) hb
      have ha_not : a ∉ B r := Finset.disjoint_left.mp (hB.2.1 (Ne.symm hr)) ha
      have hfilt : ((B r).sort (· ≤ ·)).filter (fun k ↦ decide (k ≠ b)) = (B r).sort (· ≤ ·) :=
        List.filter_eq_self.mpr fun k hk ↦ decide_eq_true fun h ↦
          hb_not (h ▸ (Finset.mem_sort _).mp hk)
      ext w; rw [blockConvolution_def, blockConvolution_def, show ((B' r).sort (· ≤ ·)).map fhat' =
        ((B r).sort (· ≤ ·)).map fhat by
        rw [hcomp, hsort_val r, hfilt]; exact List.map_congr_left fun k hk ↦ by
          have hka : k ≠ a := fun h ↦ ha_not (h ▸ (Finset.mem_sort _).mp hk); simp [hka]]
  let e1 := splitCoord b; let e2 := splitCoord a'; let α := {i : κ' // i ≠ a'} → ℝ
  let eAll : (κ → ℝ) ≃ᵐ (α × ℝ) × ℝ := e1.trans (e2.prodCongr (MeasurableEquiv.refl ℝ))
  have hmpAll : MeasurePreserving eAll volume ((volume.prod volume).prod volume) :=
    ((measurePreserving_splitCoord a').prod (MeasurePreserving.id _)).comp
      (measurePreserving_splitCoord b)
  let restSum (v : α) (r : ι) : ℝ := ∑ i : {i : κ' // i ≠ a'}, if i.val.val ∈ B r then v i else 0
  let restProd (v : α) : ℝ := ∏ i : {i : κ' // i ≠ a'}, fhat i.val.val (v i)
  let H : α × ℝ → ℝ :=
    fun p ↦ g (fun r ↦ if r = r₀ then p.2 + restSum p.1 r₀ else restSum p.1 r) * restProd p.1
  have hsum_u' : ∀ (v : α) (w : ℝ) (r : ι), blockSumVec B' (e2.symm (v, w)) r =
      if r = r₀ then w + restSum v r₀ else restSum v r := fun v w r ↦ by
    rw [blockSumVec_def, show ∑ x ∈ B' r, e2.symm (v, w) x =
        ∑ x : κ', if x.val ∈ B r then e2.symm (v, w) x else 0 by simp [B', Finset.sum_filter],
      Fintype.sum_eq_add_sum_subtype_ne _ a', splitCoord_symm_self a' v w,
      Finset.sum_congr rfl fun i _ ↦ by rw [splitCoord_symm_ne a' v w i.property]]
    by_cases hr : r = r₀
    · subst hr; simp [restSum, a', ha]
    · simp [hr, a', Finset.disjoint_left.mp (hB.2.1 (Ne.symm hr)) ha, restSum]
  have hprod_u' : ∀ (v : α) (w : ℝ), ∏ x : κ', fhat' x (e2.symm (v, w) x) =
      restProd v * realConv (fhat a) (fhat b) w := fun v w ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ a', splitCoord_symm_self a' v w,
      show fhat' a' w = realConv (fhat a) (fhat b) w by simp [fhat', a'], mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hne : i.val.val ≠ a := fun h ↦ i.property (Subtype.ext h)
    rw [splitCoord_symm_ne a' v w i.property]; simp [fhat', hne]
  have hsum_u : ∀ (v : α) (x y : ℝ) (r : ι), blockSumVec B (eAll.symm ((v, x), y)) r =
      if r = r₀ then (x + y) + restSum v r₀ else restSum v r := fun v x y r ↦ by
    change blockSumVec B (e1.symm (e2.symm (v, x), y)) r = _
    rw [blockSumVec_def, show ∑ k ∈ B r, e1.symm (e2.symm (v, x), y) k =
        ∑ k : κ, if k ∈ B r then e1.symm (e2.symm (v, x), y) k else 0 by
          rw [← Finset.sum_filter]; simp,
      Fintype.sum_eq_add_sum_subtype_ne _ b, splitCoord_symm_self b _ y,
      show ∑ k : κ', (if k.val ∈ B r then e1.symm (e2.symm (v, x), y) k.val else 0) =
        blockSumVec B' (e2.symm (v, x)) r by
        rw [blockSumVec_def, show ∑ k ∈ B' r, e2.symm (v, x) k =
            ∑ k : κ', if k.val ∈ B r then e2.symm (v, x) k else 0 by simp [B', Finset.sum_filter]]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [splitCoord_symm_ne b _ y k.property],
          hsum_u' v x r]
    by_cases hr : r = r₀
    · subst hr; simp [hb]; ring
    · simp [hr, Finset.disjoint_left.mp (hB.2.1 (Ne.symm hr)) hb]
  have hprod_u : ∀ (v : α) (x y : ℝ), ∏ k : κ, fhat k (eAll.symm ((v, x), y) k) =
      restProd v * (fhat a x * fhat b y) := fun v x y ↦ by
    change ∏ k : κ, fhat k (e1.symm (e2.symm (v, x), y) k) = _
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ b, splitCoord_symm_self b _ y,
      Finset.prod_congr rfl fun k _ ↦ by rw [splitCoord_symm_ne b _ y k.property],
      Fintype.prod_eq_mul_prod_subtype_ne _ a', splitCoord_symm_self a' v x,
      Finset.prod_congr rfl fun i _ ↦ by rw [splitCoord_symm_ne a' v x i.property]]
    change fhat b y * (fhat a x * restProd v) = _; ring
  have h_all : ∀ p : (α × ℝ) × ℝ, g (blockSumVec B (eAll.symm p)) * ∏ i, fhat i (eAll.symm p i) =
      H (p.1.1, p.1.2 + p.2) * (fhat a p.1.2 * fhat b p.2) := fun ⟨⟨v, x⟩, y⟩ ↦ by
    simp only [H, show blockSumVec B (eAll.symm ((v, x), y)) = _ from funext (hsum_u v x y),
      hprod_u v x y]; ring
  obtain ⟨hrc_int, hrc_eq⟩ := integrable_and_integral_realConv_param
    (((hmpAll.symm.integrable_comp_emb eAll.symm.measurableEmbedding).mpr hint).congr
      (ae_of_all _ h_all))
  have h_e2 : ∀ p : α × ℝ, H p * realConv (fhat a) (fhat b) p.2 =
      g (blockSumVec B' (e2.symm p)) * ∏ i : κ', fhat' i (e2.symm p i) := fun ⟨v, w⟩ ↦ by
    simp only [H, show blockSumVec B' (e2.symm (v, w)) = _ from funext (hsum_u' v w),
      hprod_u' v w]; ring
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) := measurePreserving_splitCoord a'
  refine ⟨hB'_part, hconv_eq,
    (hmp2.symm.integrable_comp_emb e2.symm.measurableEmbedding).mp
      (hrc_int.congr (ae_of_all _ h_e2)), ?_⟩
  rw [← hmp2.symm.integral_comp e2.symm.measurableEmbedding,
    ← hmpAll.symm.integral_comp eAll.symm.measurableEmbedding]
  exact (integral_congr_ae (ae_of_all _ fun p ↦ (h_e2 p).symm)).trans <|
    hrc_eq.trans (integral_congr_ae (ae_of_all _ fun p ↦ (h_all p).symm))

private lemma integrable_and_integral_blockPartition_aux :
    ∀ (N : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ], Fintype.card κ = N →
      ∀ {fhat : κ → ℝ → ℝ} {B : ι → Finset κ}, IsBlockPartition B → ∀ {g : (ι → ℝ) → ℝ},
        Integrable (fun u : κ → ℝ ↦ g (blockSumVec B u) * ∏ i, fhat i (u i)) volume →
        Integrable (fun w : ι → ℝ ↦ g w * ∏ r : ι, blockConvolution fhat (B r) (w r)) volume ∧
          ∫ w : ι → ℝ, g w * ∏ r : ι, blockConvolution fhat (B r) (w r) =
            ∫ u : κ → ℝ, g (blockSumVec B u) * ∏ i, fhat i (u i) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ι κ _ _ _ hN fhat B hB g hint
    by_cases hall : ∀ r : ι, (B r).card = 1
    · have hex : ∀ r : ι, ∃ k : κ, B r = {k} := fun r ↦ Finset.card_eq_one.mp (hall r)
      let e : ι ≃ κ :=
        { toFun := fun r ↦ (hex r).choose, invFun := fun k ↦ (hB.2.2 k).choose
          left_inv := fun r ↦ by
            have hm : (hex r).choose ∈ B r := Eq.mp (congrArg ((hex r).choose ∈ ·)
              (hex r).choose_spec.symm) (Finset.mem_singleton_self _)
            by_contra hne
            exact Finset.disjoint_left.mp (hB.2.1 hne) (hB.2.2 (hex r).choose).choose_spec hm
          right_inv := fun k ↦ by
            have hk := (hB.2.2 k).choose_spec
            rw [(hex (hB.2.2 k).choose).choose_spec, Finset.mem_singleton] at hk; exact hk.symm }
      have hBe : ∀ r, B r = {e r} := fun r ↦ (hex r).choose_spec
      let eqv := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
      have hmp := volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
      have htrans : ∀ w : ι → ℝ, g w * ∏ r : ι, blockConvolution fhat (B r) (w r) =
          g (blockSumVec B (eqv w)) * ∏ k : κ, fhat k (eqv w k) := fun w ↦ by
        rw [show blockSumVec B (eqv w) = w by
          ext r; simp [blockSumVec_def, hBe r, eqv, MeasurableEquiv.piCongrLeft]]
        congr 1; rw [← Equiv.prod_comp e]; exact (Finset.prod_congr rfl fun r _ ↦ by
          simp [hBe r, blockConvolution_singleton, eqv, MeasurableEquiv.piCongrLeft]).symm
      refine ⟨((hmp.integrable_comp_emb eqv.measurableEmbedding).mpr hint).congr
        (ae_of_all _ fun w ↦ (htrans w).symm), ?_⟩
      rw [← hmp.integral_comp eqv.measurableEmbedding]; congr 1; ext w; exact htrans w
    · push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
      have hlen : 2 ≤ ((B r₀).sort (· ≤ ·)).length := by
        rw [Finset.length_sort]; have := (hB.1 r₀).card_pos; omega
      have ⟨p, a, b, hsort⟩ : ∃ p a b, (B r₀).sort (· ≤ ·) = p ++ [a, b] := by
        match h : ((B r₀).sort (· ≤ ·)).reverse with
        | [] => rw [← List.length_reverse, h] at hlen; simp at hlen
        | [_] => rw [← List.length_reverse, h] at hlen; simp at hlen
        | b :: a :: rest => exact ⟨rest.reverse, a, b, by
            simpa [List.reverse_reverse, List.append_assoc] using congrArg List.reverse h⟩
      have hab : a < b := by
        have hs := (B r₀).pairwise_sort (· ≤ ·); rw [hsort, List.pairwise_append] at hs
        have hnd := (B r₀).sort_nodup (· ≤ ·); rw [hsort, List.nodup_append] at hnd
        exact lt_of_le_of_ne (by simpa using hs.2.1) (by simpa using hnd.2.1)
      obtain ⟨hB', hconv', hint', heq'⟩ := collapse_pair_step hB hab
        ((Finset.mem_sort _).mp (by rw [hsort]; simp))
        ((Finset.mem_sort _).mp (by rw [hsort]; simp)) ⟨p, hsort⟩ hint
      obtain ⟨h1, h2⟩ := ih _ (hN ▸ Fintype.card_subtype_lt (x := b) (by simp)) rfl hB' hint'
      have heq_fn : (fun w : ι → ℝ ↦ g w * ∏ r : ι, blockConvolution fhat (B r) (w r)) =
          (fun w : ι → ℝ ↦ g w * ∏ r : ι, blockConvolution
            (fun x : {i : κ // i ≠ b} ↦ if x.val =
              a then realConv (fhat a) (fhat b) else fhat x.val)
            (Finset.univ.filter fun x : {i : κ // i ≠ b} ↦ x.val ∈ B r) (w r)) := by
        ext w; congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [hconv' r]
      exact ⟨heq_fn ▸ h1, by rw [heq_fn, h2, heq']⟩

theorem integrable_mul_prod_blockConvolution {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    {fhat : κ → ℝ → ℝ} {B : ι → Finset κ} (hB : IsBlockPartition B) {g : (ι → ℝ) → ℝ}
    (hint : Integrable (fun u : κ → ℝ ↦ g (blockSumVec B u) * ∏ i, fhat i (u i)) volume) :
    Integrable (fun w : ι → ℝ ↦ g w * ∏ r : ι, blockConvolution fhat (B r) (w r)) volume :=
  (integrable_and_integral_blockPartition_aux (Fintype.card κ) rfl hB hint).1

/-- **Block-partition hyperplane integration identity**: for any block partition `B : ι → Finset κ`,
`∫ w, g w * ∏ r, blockConvolution fhat (B r) (w r) = ∫ u, g (blockSumVec B u) * ∏ i, fhat i (u i)`
under the sole joint integrability hypothesis. -/
theorem integral_mul_prod_blockConvolution_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    {fhat : κ → ℝ → ℝ} {B : ι → Finset κ} (hB : IsBlockPartition B) {g : (ι → ℝ) → ℝ}
    (hint : Integrable (fun u : κ → ℝ ↦ g (blockSumVec B u) * ∏ i, fhat i (u i)) volume) :
    ∫ w : ι → ℝ, g w * ∏ r : ι, blockConvolution fhat (B r) (w r) =
      ∫ u : κ → ℝ, g (blockSumVec B u) * ∏ i, fhat i (u i) :=
  (integrable_and_integral_blockPartition_aux (Fintype.card κ) rfl hB hint).2

theorem integral_mul_prod_blockConvolution_eq_of_bdd {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder κ] {fhat : κ → ℝ → ℝ} {B : ι → Finset κ} (hB : IsBlockPartition B)
    (hf : ∀ i, Integrable (fhat i)) {g : (ι → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ w, |g w| ≤ C) :
    ∫ w : ι → ℝ, g w * ∏ r : ι, blockConvolution fhat (B r) (w r) =
      ∫ u : κ → ℝ, g (blockSumVec B u) * ∏ i, fhat i (u i) := by
  rcases hg_bdd with ⟨C, hC⟩
  exact integral_mul_prod_blockConvolution_eq hB ((Integrable.fintype_prod hf).bdd_mul
    (hg_meas.comp (measurable_blockSumVec B)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hC _))

theorem hasSupportRadii_blockConvolution_of_isBlockPartition {ι κ : Type*} [LinearOrder κ]
    {fhat : κ → ℝ → ℝ} {s : κ → ℝ} (B : ι → Finset κ) (hs : HasSupportRadii fhat s) :
    HasSupportRadii (fun r ↦ blockConvolution fhat (B r)) (fun r ↦ ∑ i ∈ B r, s i) :=
  ⟨fun _ ↦ Finset.sum_nonneg fun i _ ↦ hs.1 i,
   fun _ _ hw ↦ abs_le_sum_of_blockConvolution_ne_zero (fun i _ x hx ↦ hs.2 i x hx) hw⟩

theorem hasSupportRadiusSumLT_blockConvolution_of_isBlockPartition {ι κ : Type*} [Fintype ι]
    [Fintype κ] [LinearOrder κ] {fhat : κ → ℝ → ℝ} {B : ι → Finset κ} {L : ℝ}
    (hB : IsBlockPartition B) (h : HasSupportRadiusSumLT fhat L) :
    HasSupportRadiusSumLT (fun r ↦ blockConvolution fhat (B r)) L :=
  let ⟨s, hs, hsum⟩ := h
  ⟨fun r ↦ ∑ i ∈ B r, s i, hasSupportRadii_blockConvolution_of_isBlockPartition B hs,
    by rwa [hB.sum_eq s]⟩

theorem hasSupportRadiusSumLE_blockConvolution_of_isBlockPartition {ι κ : Type*} [Fintype ι]
    [Fintype κ] [LinearOrder κ] {fhat : κ → ℝ → ℝ} {B : ι → Finset κ} {L : ℝ}
    (hB : IsBlockPartition B) (h : HasSupportRadiusSumLE fhat L) :
    HasSupportRadiusSumLE (fun r ↦ blockConvolution fhat (B r)) L :=
  let ⟨s, hs, hsum⟩ := h
  ⟨fun r ↦ ∑ i ∈ B r, s i, hasSupportRadii_blockConvolution_of_isBlockPartition B hs,
    by rwa [hB.sum_eq s]⟩

end BlockPartition

section OrthantFolding

/-- Sign factor `boolSign true = 1`, `boolSign false = -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma boolSign_true : boolSign true = 1 := rfl

@[simp] lemma boolSign_false : boolSign false = -1 := rfl

@[simp] lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> norm_num

@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num

lemma boolSign_ne_zero (b : Bool) : boolSign b ≠ 0 := by cases b <;> norm_num

/-- Coordinatewise sign reflection `signVec ε u i = boolSign (ε i) * u i`. -/
def signVec {n : ℕ} (ε : Fin n → Bool) (u : Fin n → ℝ) : Fin n → ℝ := fun i ↦ boolSign (ε i) * u i

@[simp] lemma signVec_apply {n : ℕ} (ε : Fin n → Bool) (u : Fin n → ℝ) (i : Fin n) :
    signVec ε u i = boolSign (ε i) * u i := rfl

@[simp] lemma signVec_signVec {n : ℕ} (ε : Fin n → Bool) (u : Fin n → ℝ) :
    signVec ε (signVec ε u) = u := by ext i; simp [signVec, ← mul_assoc]

/-- Coordinatewise sign-flip involution `signVec ε` as a measurable automorphism of `Fin n → ℝ`. -/
def signVecMeasurableEquiv {n : ℕ} (ε : Fin n → Bool) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun := signVec ε; invFun := signVec ε; left_inv := signVec_signVec ε
  right_inv := signVec_signVec ε
  measurable_toFun := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)

theorem measurePreserving_signVec {n : ℕ} (ε : Fin n → Bool) :
    MeasurePreserving (signVec ε) volume volume := by
  refine volume_preserving_pi fun i ↦ ?_; cases ε i
  · convert Measure.measurePreserving_neg (volume : Measure ℝ) using 1; ext x; simp [boolSign]
  · convert MeasurePreserving.id (volume : Measure ℝ) using 1; ext x; simp [boolSign]

theorem measurableEmbedding_signVec {n : ℕ} (ε : Fin n → Bool) :
    MeasurableEmbedding (signVec ε) := (signVecMeasurableEquiv ε).measurableEmbedding

/-- The closed nonnegative orthant `{u : Fin n → ℝ | ∀ i, 0 ≤ u i}`. -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {u | ∀ i, 0 ≤ u i}

@[simp, grind =] lemma mem_nonnegOrthant_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ u i := Iff.rfl

theorem measurableSet_nonnegOrthant (n : ℕ) : MeasurableSet (nonnegOrthant n) := by
  rw [show nonnegOrthant n = ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' Set.Ici 0 by
    ext u; simp [nonnegOrthant]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)

/-- The closed orthant indexed by `ε : Fin n → Bool`: `{u | ∀ i, 0 ≤ boolSign (ε i) * u i}`. -/
def orthant {n : ℕ} (ε : Fin n → Bool) : Set (Fin n → ℝ) := {u | ∀ i, 0 ≤ boolSign (ε i) * u i}

@[simp, grind =] lemma mem_orthant_iff {n : ℕ} {ε : Fin n → Bool} {u : Fin n → ℝ} :
    u ∈ orthant ε ↔ ∀ i, 0 ≤ boolSign (ε i) * u i := Iff.rfl

lemma orthant_eq_preimage_nonnegOrthant {n : ℕ} (ε : Fin n → Bool) :
    orthant ε = signVec ε ⁻¹' nonnegOrthant n := rfl

theorem measurableSet_orthant {n : ℕ} (ε : Fin n → Bool) : MeasurableSet (orthant ε) :=
  (measurableSet_nonnegOrthant n).preimage (signVecMeasurableEquiv ε).measurable

theorem iUnion_orthant_eq_univ (n : ℕ) : (⋃ ε : Fin n → Bool, orthant ε) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, mem_orthant_iff, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ decide (0 ≤ u i), fun i ↦ ?_⟩
  by_cases h : 0 ≤ u i <;> [simp [h, boolSign]; (simp [h, boolSign]; linarith)]

private lemma volume_coord_hyperplane_eq_zero {n : ℕ} (i : Fin n) :
    volume {u : Fin n → ℝ | u i = 0} = 0 := by
  let L : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i)
  have hne : L ≠ ⊤ := fun htop ↦ by
    have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ L := htop ▸ Submodule.mem_top; simp [L] at hmem
  rw [show ({u : Fin n → ℝ | u i = 0} : Set (Fin n → ℝ)) = (L : Set _) by ext u; simp [L]]
  exact Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) L hne

/-- **Orthant folding identity**: for any integrable `F : (Fin n → ℝ) → ℝ`, the integral over
`ℝ^n` equals the sum over sign vectors `ε : Fin n → Bool` of the integral over `nonnegOrthant n`. -/
theorem integral_eq_sum_nonnegOrthant {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hint : Integrable F) :
    ∫ u : Fin n → ℝ, F u = ∑ ε : Fin n → Bool, ∫ u in nonnegOrthant n, F (signVec ε u) := by
  let pos (ε : Fin n → Bool) : Set (Fin n → ℝ) := {u | ∀ i, 0 < boolSign (ε i) * u i}
  have hnull : volume (⋃ i : Fin n, {u : Fin n → ℝ | u i = 0}) = 0 :=
    measure_iUnion_null volume_coord_hyperplane_eq_zero
  have hmeas : ∀ ε, MeasurableSet (pos ε) := fun ε ↦ by
    rw [show pos ε = ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ boolSign (ε i) * u i) ⁻¹' Set.Ioi 0 by
      ext u; simp [pos]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioi.preimage (measurable_const.mul (measurable_pi_apply i))
  have hdisj : Pairwise fun ε₁ ε₂ ↦ Disjoint (pos ε₁) (pos ε₂) := fun ε₁ ε₂ hne ↦
    Set.disjoint_left.mpr fun u h1 h2 ↦ by
      have ⟨i, _⟩ : ∃ i, ε₁ i ≠ ε₂ i := by by_contra h; push Not at h; exact hne (funext h)
      have := h1 i; have := h2 i
      cases hε1 : ε₁ i <;> cases hε2 : ε₂ i <;> simp_all [boolSign] <;> linarith
  have hae_orth : ∀ ε, pos ε =ᵐ[volume] orthant ε := fun ε ↦ by
    have hemp : pos ε \ orthant ε = ∅ := Set.sdiff_eq_empty.mpr fun _ hu i ↦ (hu i).le
    refine ae_eq_set.mpr ⟨by simp [hemp], measure_mono_null (fun u ⟨h1, h2⟩ ↦ ?_) hnull⟩
    simp only [pos, Set.mem_ofPred_eq, not_forall, not_lt] at h2; rcases h2 with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr
      ⟨i, (mul_eq_zero.mp (le_antisymm hi (h1 i))).resolve_left (boolSign_ne_zero _)⟩
  have hae_univ : (⋃ ε ∈ (Finset.univ : Finset (Fin n → Bool)), pos ε) =ᵐ[volume] Set.univ := by
    refine ae_eq_set.mpr ⟨by simp, measure_mono_null (fun u hu ↦ ?_) hnull⟩
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    refine hu.2 (Set.mem_iUnion₂.mpr ⟨fun i ↦ decide (0 < u i), Finset.mem_univ _, fun i ↦ ?_⟩)
    rcases lt_or_gt_of_ne (hnot i) with hlt | hgt <;> [simp [boolSign, not_lt.mpr hlt.le, hlt];
      simp [boolSign, hgt]]
  calc ∫ u : Fin n → ℝ, F u
      = ∫ u in ⋃ ε ∈ (Finset.univ : Finset (Fin n → Bool)), pos ε, F u := by
          rw [← setIntegral_univ, setIntegral_congr_set hae_univ]
    _ = ∑ ε : Fin n → Bool, ∫ u in pos ε, F u := integral_biUnion_finset Finset.univ
          (fun ε _ ↦ hmeas ε) (fun _ _ _ _ h ↦ hdisj h) (fun _ _ ↦ hint.integrableOn)
    _ = ∑ ε : Fin n → Bool, ∫ u in orthant ε, F u :=
          Finset.sum_congr rfl fun ε _ ↦ setIntegral_congr_set (hae_orth ε)
    _ = ∑ ε : Fin n → Bool, ∫ u in nonnegOrthant n, F (signVec ε u) :=
          Finset.sum_congr rfl fun ε _ ↦ by
            have h := (measurePreserving_signVec ε).setIntegral_preimage_emb
              (measurableEmbedding_signVec ε) F (orthant ε)
            rw [show signVec ε ⁻¹' orthant ε = nonnegOrthant n by
              ext u; simp [orthant_eq_preimage_nonnegOrthant]] at h; exact h.symm

/-- **Even-product orthant folding**: for even `fhat : Fin n → ℝ → ℝ` and integrable
`u ↦ g u * ∏ i, fhat i (u i)`, folding into `nonnegOrthant n` moves all signs onto `g`. -/
theorem integral_mul_prod_eq_sum_nonnegOrthant {n : ℕ} {fhat : Fin n → ℝ → ℝ}
    (heven : ∀ i, Function.Even (fhat i)) {g : (Fin n → ℝ) → ℝ}
    (hint : Integrable (fun u : Fin n → ℝ ↦ g u * ∏ i, fhat i (u i)) volume) :
    ∫ u : Fin n → ℝ, g u * ∏ i, fhat i (u i) =
      ∑ ε : Fin n → Bool, ∫ u in nonnegOrthant n, g (signVec ε u) * ∏ i, fhat i (u i) := by
  rw [integral_eq_sum_nonnegOrthant hint]
  refine Finset.sum_congr rfl fun ε _ ↦ congrArg _ (funext fun u ↦ congrArg (g (signVec ε u) * ·)
    (Finset.prod_congr rfl fun i _ ↦ ?_))
  cases hε : ε i
  · simp only [signVec, boolSign, hε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    exact heven i (u i)
  · simp [signVec, boolSign, hε]

/-- Unconditional half-line folding for any even function `h : ℝ → ℝ`. -/
theorem integral_Ioi_eq_half_integral_of_even {h : ℝ → ℝ} (heven : Function.Even h) :
    ∫ u in Set.Ioi (0 : ℝ), h u = (1 / 2 : ℝ) * ∫ u : ℝ, h u := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
  have hsym : ∫ u in Set.Iio (0 : ℝ), h u = ∫ u in Set.Ioi (0 : ℝ), h u := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding h (Ioi 0)
    rw [hpre] at h1; simpa only [show ∀ u, h (-u) = h u from heven] using h1
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) =ᵐ[volume] (Set.univ : Set ℝ) := by
    refine ae_eq_set.mpr ⟨by simp, ?_⟩
    rw [show (Set.univ : Set ℝ) \ (Set.Iio 0 ∪ Set.Ioi 0) = {0} by ext x; simp [le_antisymm_iff]]
    exact Real.volume_singleton
  by_cases hi : Integrable h volume
  · have hsplit : ∫ u : ℝ, h u = (∫ u in Set.Iio (0 : ℝ), h u) + ∫ u in Set.Ioi (0 : ℝ), h u := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hae, setIntegral_union
        (Set.Ioi_disjoint_Iio_same).symm measurableSet_Ioi hi.integrableOn hi.integrableOn]
    linarith
  · have hnot : ¬ IntegrableOn h (Set.Ioi (0 : ℝ)) := fun hpos ↦ by
      have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
        hpos
      rw [hpre] at h1
      exact hi (integrableOn_univ.mp
        (((h1.congr_fun (fun x _ ↦ heven x) measurableSet_Iio).union hpos).congr_set_ae hae.symm))
    rw [integral_undef hi, integral_undef hnot]; ring

/-- Unconditional half-line folding for `u * f u * g u` with even `f, g`. -/
theorem integral_Ioi_mul_eq_half_integral_abs_mul {f g : ℝ → ℝ}
    (hf : Function.Even f) (hg : Function.Even g) :
    ∫ u in Set.Ioi (0 : ℝ), u * f u * g u = (1 / 2 : ℝ) * ∫ u : ℝ, |u| * f u * g u := by
  rw [← integral_Ioi_eq_half_integral_of_even (fun u ↦ by simp [abs_neg, hf u, hg u])]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu]

end OrthantFolding

section Witnesses

/-- Positive witness for `HasSupportRadiusSumLT` with an identically zero component. -/
theorem hasSupportRadiusSumLT_witness_with_zero :
    HasSupportRadiusSumLT ![(0 : ℝ → ℝ), Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ)] 2 := by
  refine ⟨![0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, fun i x hx ↦ ?_⟩,
    by norm_num [Fin.sum_univ_two]⟩
  fin_cases i
  · simp at hx
  · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)
    exact abs_le.mpr ⟨hmem.1, hmem.2⟩

/-- Negative witness proving non-vacuity of `HasSupportRadiusSumLT` even with a zero component. -/
theorem not_hasSupportRadiusSumLT_witness_with_zero :
    ¬ HasSupportRadiusSumLT ![(0 : ℝ → ℝ), Set.indicator (Set.Icc (-3 : ℝ) 3) (1 : ℝ → ℝ)] 2 := by
  rintro ⟨s, ⟨hnn, hrad⟩, hsum⟩
  have h1 : (3 : ℝ) ≤ s 1 := by simpa using hrad 1 3 (by simp [Set.indicator_of_mem])
  have h0 : 0 ≤ s 0 := hnn 0; rw [Fin.sum_univ_two] at hsum; linarith

theorem isBlockPartition_witness :
    IsBlockPartition (![{0, 2}, {1}] : Fin 2 → Finset (Fin 3)) :=
  ⟨fun r ↦ by fin_cases r <;> decide, fun r s hrs ↦ by fin_cases r <;> fin_cases s <;> simp_all,
   fun k ↦ by fin_cases k <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]⟩

theorem not_isBlockPartition_witness :
    ¬ IsBlockPartition (![{0, 1}, {1, 2}] : Fin 2 → Finset (Fin 3)) := fun ⟨_, hd, _⟩ ↦
  Finset.disjoint_left.mp (hd (show (0 : Fin 2) ≠ 1 by decide))
    (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
    (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))

/-- Self-duality of the unit Gaussian under `realFourier`. -/
theorem realFourier_gaussian_unit (t : ℝ) :
    realFourier (fun x : ℝ ↦ Real.exp (-π * x ^ 2)) t = Real.exp (-π * t ^ 2) := by
  have hf := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) t
  rw [show (fun x : ℝ ↦ Complex.exp (-↑π * (1 : ℂ) * (x : ℂ) ^ 2)) =
    fun x : ℝ ↦ ((Real.exp (-π * x ^ 2) : ℝ) : ℂ) by
    ext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring] at hf
  rw [realFourier, hf, show (1 : ℂ) / (1 : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-↑π / 1 * (t : ℂ) ^ 2) =
    ((Real.exp (-π * t ^ 2) : ℝ) : ℂ) by
    rw [Complex.ofReal_exp]; simp only [Complex.one_cpow, div_one, one_mul]
    congr 1; push_cast; ring, Complex.ofReal_re]

/-- Two-fold Gaussian product witness illustrating `realFourier_mul_eq_convolution`. -/
theorem realFourier_gaussian_unit_mul :
    realFourier ((fun x : ℝ ↦ Real.exp (-π * x ^ 2)) * (fun x : ℝ ↦ Real.exp (-π * x ^ 2))) =
      realConv (fun x : ℝ ↦ Real.exp (-π * x ^ 2)) (fun x : ℝ ↦ Real.exp (-π * x ^ 2)) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-π * x ^ 2)
  have hhat : realFourier g = g := funext realFourier_gaussian_unit
  have hint : Integrable g := by simpa [g, neg_mul] using integrable_exp_neg_mul_sq Real.pi_pos
  have h := realFourier_mul_eq_convolution (by fun_prop) (by fun_prop)
    (fun x ↦ by simp [g]) (fun x ↦ by simp [g]) hint hint (by rwa [hhat]) (by rwa [hhat])
  rwa [hhat] at h

end Witnesses

end Real
