/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.PositiveSphere.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Topology.ContinuousMap.BanachStone
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complexification and $L^\infty$ $C^*$-Algebra Order Rigidity

This module connects real and complex `Lp` spaces (`MeasureTheory.Lp ℝ p μ` and
`MeasureTheory.Lp ℂ p μ` under `ComplexOrder`) and establishes the Gelfand–Banach–Stone
characterization of complex-linear isometric order isomorphisms on $L^\infty$:

1. **Real/imaginary decomposition & positive cone on `Lp ℂ p μ`**:
   - `MeasureTheory.Lp.ofRealLI_le_iff`, `MeasureTheory.Lp.ofRealLI_nonneg_iff`,
     `MeasureTheory.Lp.nonneg_iff_re_nonneg_im_eq_zero`, `MeasureTheory.Lp.eq_ofReal_re_of_nonneg`.
   - `MeasureTheory.Lp.eq_of_eqOn_positiveUnitSphere`: two `ℂ`-linear maps from `Lp ℂ p μ₁`
     agreeing on `NormedSpace.positiveUnitSphere (Lp ℂ p μ₁)` are equal.
2. **Complexification and real restriction of isometric order isomorphisms (`1 ≤ p ≤ ∞`)**:
   - `MeasureTheory.Lp.complexifyOrderIso`: every real-linear isometric order isomorphism
     `T₀ : Lp ℝ p μ₁ ≃ₗᵢ[ℝ] Lp ℝ p μ₂` extends uniquely to a complex-linear isometric order
     isomorphism `Lp ℂ p μ₁ ≃ₗᵢ[ℂ] Lp ℂ p μ₂`, proved for arbitrary measures and all `1 ≤ p ≤ ∞`
     via the rational-angle supremum `|u + i v| = sup_{q ∈ ℚ} (cos q • u + sin q • v)`.
   - `MeasureTheory.Lp.realRestrictOrderIso`: restriction of a complex-linear isometric order
     isomorphism `Lp ℂ p μ₁ ≃ₗᵢ[ℂ] Lp ℂ p μ₂` to `Lp ℝ p`.
3. **$L^\infty$ Gelfand–Banach–Stone characterization**:
   - `MeasureTheory.Lp.gelfand_nonneg_iff`: positivity on `Lp ℂ ∞ μ` matches pointwise positivity
     on `C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), ℂ)`.
   - `MeasureTheory.Lp.isComplexLinearIsometricOrderIso_of_starAlgEquiv` and
     `MeasureTheory.Lp.starAlgEquivOfIsComplexLinearIsometricOrderIso`: a map
     `Lp ℂ ∞ μ₁ → Lp ℂ ∞ μ₂` is a `*`-isomorphism if and only if it is a complex-linear isometric
     order isomorphism.

## Main declarations

* `MeasureTheory.Lp.ofRealLI_le_iff`, `MeasureTheory.Lp.ofRealLI_nonneg_iff`
* `MeasureTheory.Lp.nonneg_iff_re_nonneg_im_eq_zero`, `MeasureTheory.Lp.eq_ofReal_re_of_nonneg`
* `MeasureTheory.Lp.eq_of_eqOn_positiveUnitSphere`
* `MeasureTheory.Lp.complexifyOrderIso`, `MeasureTheory.Lp.complexifyOrderIso_isOrderIso`
* `MeasureTheory.Lp.realRestrictOrderIso`, `MeasureTheory.Lp.realRestrictOrderIso_isOrderIso`
* `MeasureTheory.Lp.gelfand_nonneg_iff`
* `MeasureTheory.Lp.isComplexLinearIsometricOrderIso_of_starAlgEquiv`
* `MeasureTheory.Lp.starAlgEquivOfIsComplexLinearIsometricOrderIso`

## References

* Min-Ruei Lin, *Metric Rigidity in Anchored Sobolev Spaces on Intervals*, arXiv:2607.27646
  (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory Set WeakDual
open scoped ComplexOrder ENNReal

namespace MeasureTheory.Lp

section RealImagDecomp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp]
theorem ofRealLI_le_iff {u v : Lp ℝ p μ} : ofRealLI ℂ p μ u ≤ ofRealLI ℂ p μ v ↔ u ≤ v := by
  rw [← Lp.coeFn_le, ← Lp.coeFn_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, coeFn_ofRealLI (𝕜 := ℂ) u, coeFn_ofRealLI (𝕜 := ℂ) v] with x hx hu hv
    simpa [hu, hv, Complex.real_le_real] using hx
  · filter_upwards [h, coeFn_ofRealLI (𝕜 := ℂ) u, coeFn_ofRealLI (𝕜 := ℂ) v] with x hx hu hv
    simpa [hu, hv, Complex.real_le_real] using hx

@[simp]
theorem ofRealLI_nonneg_iff {u : Lp ℝ p μ} : 0 ≤ ofRealLI ℂ p μ u ↔ 0 ≤ u := by
  simpa only [map_zero] using ofRealLI_le_iff (p := p) (μ := μ) (u := 0) (v := u)

/-- An element `f : Lp ℂ p μ` is non-negative if and only if its real part is non-negative and
its imaginary part vanishes. -/
theorem nonneg_iff_re_nonneg_im_eq_zero (f : Lp ℂ p μ) :
    0 ≤ f ↔ 0 ≤ reCLM ℂ p μ f ∧ imCLM ℂ p μ f = 0 := by
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  refine ⟨fun hf ↦ ⟨?_, ?_⟩, fun ⟨hr, hi⟩ ↦ ?_⟩
  · filter_upwards [hf, coeFn_reCLM f] with x hx hrx
    rw [hrx, RCLike.re_to_complex]
    exact (Complex.nonneg_iff.mp hx).1
  · ext1
    filter_upwards [hf, coeFn_imCLM f, Lp.coeFn_zero ℝ p μ] with x hx hix h0
    rw [hix, RCLike.im_to_complex, h0, Pi.zero_apply]
    exact (Complex.nonneg_iff.mp hx).2.symm
  · have hcoe : ⇑(imCLM ℂ p μ f) =ᵐ[μ] ⇑(0 : Lp ℝ p μ) := by rw [hi]
    filter_upwards [hr, coeFn_reCLM f, coeFn_imCLM f, hcoe, Lp.coeFn_zero ℝ p μ]
      with x hrx hr_eq hi_eq hi0 h0r
    change (0 : ℂ) ≤ f x
    rw [RCLike.re_to_complex] at hr_eq
    rw [RCLike.im_to_complex] at hi_eq
    rw [Complex.nonneg_iff]
    refine ⟨hr_eq ▸ hrx, ?_⟩
    rw [← hi_eq, hi0, h0r, Pi.zero_apply]

theorem eq_ofReal_re_of_nonneg {f : Lp ℂ p μ} (hf : 0 ≤ f) :
    f = ofRealLI ℂ p μ (reCLM ℂ p μ f) := by
  obtain ⟨_, him⟩ := (nonneg_iff_re_nonneg_im_eq_zero f).mp hf
  conv_lhs => rw [← ofRealLI_reCLM_add_I_smul_imCLM f, him, map_zero, smul_zero, add_zero]

/-- Two `ℂ`-linear maps out of `Lp ℂ p μ` that agree on `NormedSpace.positiveUnitSphere` are
equal everywhere. -/
theorem eq_of_eqOn_positiveUnitSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₁ T₂ : Lp ℂ p μ →ₗ[ℂ] E)
    (h : ∀ u ∈ NormedSpace.positiveUnitSphere (Lp ℂ p μ), T₁ u = T₂ u) :
    T₁ = T₂ := by
  have hnonneg : ∀ x : Lp ℂ p μ, 0 ≤ x → T₁ x = T₂ x := fun x hx ↦ by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let c : ℂ := ((‖x‖ : ℝ) : ℂ)
      let u : Lp ℂ p μ := (‖x‖⁻¹ : ℝ) • x
      have hu_mem : u ∈ NormedSpace.positiveUnitSphere (Lp ℂ p μ) := by
        refine ⟨?_, smul_nonneg (inv_nonneg.mpr hn.le) hx⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      have hxu : x = c • u := by
        change x = ((‖x‖ : ℝ) : ℂ) • ((‖x‖⁻¹ : ℝ) • x)
        rw [Complex.coe_smul (‖x‖ : ℝ)]
        exact (smul_inv_smul₀ hn.ne' x).symm
      calc T₁ x = T₁ (c • u) := by rw [hxu]
        _ = c • T₁ u := map_smul T₁ c u
        _ = c • T₂ u := by rw [h u hu_mem]
        _ = T₂ (c • u) := (map_smul T₂ c u).symm
        _ = T₂ x := by rw [← hxu]
  have hreal : ∀ u : Lp ℝ p μ, T₁ (ofRealLI ℂ p μ u) = T₂ (ofRealLI ℂ p μ u) := fun u ↦ by
    let up : Lp ℝ p μ := u ⊔ 0
    let un : Lp ℝ p μ := (-u) ⊔ 0
    have hup : 0 ≤ up := le_sup_right
    have hun : 0 ≤ un := le_sup_right
    have hu_eq : u = up - un := by
      ext1
      filter_upwards [Lp.coeFn_sub up un, Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
        Lp.coeFn_zero ℝ p μ, Lp.coeFn_neg u] with x hs h1 h2 h0 hneg
      rw [hs, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
        Pi.zero_apply]
      rcases le_total 0 (u x) with hux | hux
      · rw [max_eq_left hux, max_eq_right (neg_nonpos.mpr hux), sub_zero]
      · rw [max_eq_right hux, max_eq_left (neg_nonneg.mpr hux), zero_sub, neg_neg]
    rw [hu_eq, map_sub, map_sub, map_sub, hnonneg _ (ofRealLI_nonneg_iff.mpr hup),
      hnonneg _ (ofRealLI_nonneg_iff.mpr hun)]
  ext f
  rw [← ofRealLI_reCLM_add_I_smul_imCLM f, map_add, map_add, map_smul, map_smul, hreal, hreal]

end RealImagDecomp

section Complexification

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma cos_mul_add_sin_mul_le_norm (θ a b : ℝ) :
    Real.cos θ * a + Real.sin θ * b ≤ ‖(⟨a, b⟩ : ℂ)‖ := by
  have hsq : (Real.cos θ * a + Real.sin θ * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hid : (Real.cos θ * a + Real.sin θ * b) ^ 2 + (Real.sin θ * a - Real.cos θ * b) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (a ^ 2 + b ^ 2) := by ring
    rw [Real.cos_sq_add_sin_sq, one_mul] at hid
    nlinarith [sq_nonneg (Real.sin θ * a - Real.cos θ * b)]
  have hnorm_sq : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    simpa [Complex.normSq_apply, ← sq] using Complex.sq_norm (⟨a, b⟩ : ℂ)
  have hle_sq : (Real.cos θ * a + Real.sin θ * b) ^ 2 ≤ ‖(⟨a, b⟩ : ℂ)‖ ^ 2 := hnorm_sq ▸ hsq
  exact le_of_sq_le_sq hle_sq (norm_nonneg _)

private lemma norm_le_of_forall_rat_cos_sin {a b M : ℝ}
    (h : ∀ q : ℚ, Real.cos (q : ℝ) * a + Real.sin (q : ℝ) * b ≤ M) :
    ‖(⟨a, b⟩ : ℂ)‖ ≤ M := by
  by_cases hz : (⟨a, b⟩ : ℂ) = 0
  · have ha : a = 0 := congrArg Complex.re hz
    have hb : b = 0 := congrArg Complex.im hz
    have h0 := h 0
    simp [ha, hb] at h0
    simpa [hz] using h0
  · set z : ℂ := ⟨a, b⟩
    let θ : ℝ := Complex.arg z
    have htrig : Real.cos θ * a + Real.sin θ * b = ‖z‖ := by
      have ha : ‖z‖ * Real.cos θ = a := Complex.norm_mul_cos_arg z
      have hb : ‖z‖ * Real.sin θ = b := Complex.norm_mul_sin_arg z
      calc Real.cos θ * a + Real.sin θ * b
          = Real.cos θ * (‖z‖ * Real.cos θ) + Real.sin θ * (‖z‖ * Real.sin θ) := by rw [ha, hb]
        _ = ‖z‖ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = ‖z‖ := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hcont : Continuous (fun t : ℝ ↦ Real.cos t * a + Real.sin t * b) :=
      (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
    have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
    have hclosed : IsClosed {t : ℝ | Real.cos t * a + Real.sin t * b ≤ M} :=
      isClosed_le hcont continuous_const
    have hsub : range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | Real.cos t * a + Real.sin t * b ≤ M} := by
      rintro _ ⟨q, rfl⟩
      exact h q
    have hle : ∀ t : ℝ, Real.cos t * a + Real.sin t * b ≤ M := fun t ↦ by
      have ht : t ∈ closure (range ((↑) : ℚ → ℝ)) := hd.closure_eq.symm ▸ Set.mem_univ t
      exact hclosed.closure_subset_iff.mpr hsub ht
    exact htrig ▸ hle θ

private lemma complexify_norm_le
    (T₀ : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν) (hT₀ : ∀ x : Lp ℝ p μ, 0 ≤ T₀ x ↔ 0 ≤ x)
    (f : Lp ℂ p μ) :
    ‖ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)) +
        Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))‖ ≤ ‖f‖ := by
  let M : Lp ℝ p μ := (Lp.memLp f).norm.toLp fun x ↦ ‖f x‖
  have hM_ae : ⇑M =ᵐ[μ] fun x ↦ ‖f x‖ := (Lp.memLp f).norm.coeFn_toLp
  have hM_norm : ‖M‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable M) (Lp.aestronglyMeasurable f)
      (hM_ae.mono fun x hx ↦ by simp [hx])
  have hT₀_mono : Monotone T₀ := fun a b hab ↦ by
    rw [← sub_nonneg, ← map_sub, hT₀]
    exact sub_nonneg.mpr hab
  have hrat_le :
      ∀ q : ℚ, Real.cos (q : ℝ) • reCLM ℂ p μ f + Real.sin (q : ℝ) • imCLM ℂ p μ f ≤ M :=
    fun q ↦ by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_add (Real.cos (q : ℝ) • reCLM ℂ p μ f)
          (Real.sin (q : ℝ) • imCLM ℂ p μ f),
        Lp.coeFn_smul (Real.cos (q : ℝ)) (reCLM ℂ p μ f),
        Lp.coeFn_smul (Real.sin (q : ℝ)) (imCLM ℂ p μ f),
        coeFn_reCLM f, coeFn_imCLM f, hM_ae] with x ha hs1 hs2 hr hi hm
      rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hr, hi, hm,
        smul_eq_mul, smul_eq_mul]
      simpa using cos_mul_add_sin_mul_le_norm (q : ℝ) (f x).re (f x).im
  have hrat_T₀ : ∀ q : ℚ,
      ∀ᵐ y ∂ν,
        Real.cos (q : ℝ) * (T₀ (reCLM ℂ p μ f)) y +
          Real.sin (q : ℝ) * (T₀ (imCLM ℂ p μ f)) y ≤ (T₀ M) y := fun q ↦ by
    have hle := hT₀_mono (hrat_le q)
    rw [map_add, map_smul, map_smul, ← Lp.coeFn_le] at hle
    filter_upwards [hle, Lp.coeFn_add (Real.cos (q : ℝ) • T₀ (reCLM ℂ p μ f))
        (Real.sin (q : ℝ) • T₀ (imCLM ℂ p μ f)),
      Lp.coeFn_smul (Real.cos (q : ℝ)) (T₀ (reCLM ℂ p μ f)),
      Lp.coeFn_smul (Real.sin (q : ℝ)) (T₀ (imCLM ℂ p μ f))] with y hy ha hs1 hs2
    rwa [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hy
  let g : Lp ℂ p ν :=
    ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)) + Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))
  have hg_le : ∀ᵐ y ∂ν, ‖g y‖ ≤ ‖(T₀ M) y‖ := by
    filter_upwards [ae_all_iff.mpr hrat_T₀,
      Lp.coeFn_add (ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)))
        (Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))),
      coeFn_ofRealLI (𝕜 := ℂ) (T₀ (reCLM ℂ p μ f)),
      Lp.coeFn_smul Complex.I (ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))),
      coeFn_ofRealLI (𝕜 := ℂ) (T₀ (imCLM ℂ p μ f))] with y hy ha h1 hs h2
    have hgy : g y = ⟨(T₀ (reCLM ℂ p μ f)) y, (T₀ (imCLM ℂ p μ f)) y⟩ := by
      rw [ha, Pi.add_apply, h1, hs, Pi.smul_apply, h2, smul_eq_mul]
      apply Complex.ext <;> simp
    rw [hgy]
    exact (norm_le_of_forall_rat_cos_sin hy).trans (Real.le_norm_self _)
  calc ‖g‖ ≤ ‖T₀ M‖ := Lp.norm_le_norm_of_ae_le hg_le
    _ = ‖M‖ := T₀.norm_map M
    _ = ‖f‖ := hM_norm

private lemma real_smul_ofRealLI (r : ℝ) (u : Lp ℝ p ν) :
    ofRealLI ℂ p ν (r • u) = (r : ℂ) • ofRealLI ℂ p ν u := by
  ext1
  filter_upwards [coeFn_ofRealLI (𝕜 := ℂ) (r • u), Lp.coeFn_smul (r : ℂ) (ofRealLI ℂ p ν u),
    coeFn_ofRealLI (𝕜 := ℂ) u, Lp.coeFn_smul r u] with x a b d e
  rw [a, b, Pi.smul_apply, d, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  apply Complex.ext <;> simp

private lemma reCLM_ofRealLI_add_I_smul (a b : Lp ℝ p ν) :
    reCLM ℂ p ν (ofRealLI ℂ p ν a + Complex.I • ofRealLI ℂ p ν b) = a := by
  rw [map_add, reCLM_ofRealLI, ← RCLike.I_to_complex, reCLM_I_smul_ofRealLI, add_zero]

private lemma imCLM_ofRealLI_add_I_smul (a b : Lp ℝ p ν) :
    imCLM ℂ p ν (ofRealLI ℂ p ν a + Complex.I • ofRealLI ℂ p ν b) = b := by
  rw [map_add, imCLM_ofRealLI, ← RCLike.I_to_complex, imCLM_I_smul_ofRealLI Complex.I_im,
    zero_add]

/-- Complexify a real-linear isometric order isomorphism `T₀ : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν` into
a complex-linear isometric order isomorphism `Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν` for arbitrary measures and
all `1 ≤ p ≤ ∞`. -/
noncomputable def complexifyOrderIso (T₀ : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν)
    (hT₀ : ∀ x : Lp ℝ p μ, 0 ≤ T₀ x ↔ 0 ≤ x) :
    Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν where
  toFun f :=
    ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)) + Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))
  invFun g :=
    ofRealLI ℂ p μ (T₀.symm (reCLM ℂ p ν g)) +
      Complex.I • ofRealLI ℂ p μ (T₀.symm (imCLM ℂ p ν g))
  left_inv f := by
    dsimp only
    rw [reCLM_ofRealLI_add_I_smul, imCLM_ofRealLI_add_I_smul,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    exact ofRealLI_reCLM_add_I_smul_imCLM f
  right_inv g := by
    dsimp only
    rw [reCLM_ofRealLI_add_I_smul, imCLM_ofRealLI_add_I_smul,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    exact ofRealLI_reCLM_add_I_smul_imCLM g
  map_add' f₁ f₂ := by
    simp only [map_add, smul_add]
    abel
  map_smul' c f := by
    have hre_smul : reCLM ℂ p μ (c • f) = c.re • reCLM ℂ p μ f - c.im • imCLM ℂ p μ f := by
      ext1
      filter_upwards [coeFn_reCLM (c • f), Lp.coeFn_smul c f,
        Lp.coeFn_sub (c.re • reCLM ℂ p μ f) (c.im • imCLM ℂ p μ f),
        Lp.coeFn_smul c.re (reCLM ℂ p μ f), Lp.coeFn_smul c.im (imCLM ℂ p μ f),
        coeFn_reCLM f, coeFn_imCLM f] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, RCLike.re_to_complex, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_re, h3,
        Pi.sub_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, RCLike.re_to_complex,
        RCLike.im_to_complex, smul_eq_mul, smul_eq_mul]
    have him_smul : imCLM ℂ p μ (c • f) = c.re • imCLM ℂ p μ f + c.im • reCLM ℂ p μ f := by
      ext1
      filter_upwards [coeFn_imCLM (c • f), Lp.coeFn_smul c f,
        Lp.coeFn_add (c.re • imCLM ℂ p μ f) (c.im • reCLM ℂ p μ f),
        Lp.coeFn_smul c.re (imCLM ℂ p μ f), Lp.coeFn_smul c.im (reCLM ℂ p μ f),
        coeFn_reCLM f, coeFn_imCLM f] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, RCLike.im_to_complex, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, h3,
        Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, RCLike.re_to_complex,
        RCLike.im_to_complex, smul_eq_mul, smul_eq_mul, add_comm]
    rw [RingHom.id_apply, hre_smul, him_smul, map_sub, map_add, map_smul, map_smul, map_smul,
      map_smul, map_sub, map_add, real_smul_ofRealLI, real_smul_ofRealLI, real_smul_ofRealLI,
      real_smul_ofRealLI, smul_add]
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    conv_rhs => rw [hc, add_smul, smul_add, smul_add]
    have h1 : ((c.im : ℂ) * Complex.I) • ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)) =
        Complex.I • ((c.im : ℂ) • ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f))) := by
      rw [smul_smul, mul_comm, ← smul_smul]
    have h2 : (c.re : ℂ) • (Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))) =
        Complex.I • ((c.re : ℂ) • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))) := by
      rw [smul_smul, mul_comm, ← smul_smul]
    have h3 : ((c.im : ℂ) * Complex.I) • (Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))) =
        -((c.im : ℂ) • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))) := by
      rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]
    rw [h1, h2, h3]
    abel
  norm_map' f := by
    refine le_antisymm (complexify_norm_le T₀ hT₀ f) ?_
    let g := ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)) + Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f))
    have hT₀_symm : ∀ y : Lp ℝ p ν, 0 ≤ T₀.symm y ↔ 0 ≤ y := fun y ↦ by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using (hT₀ (T₀.symm y)).symm
    have hback :
        ofRealLI ℂ p μ (T₀.symm (reCLM ℂ p ν g)) +
          Complex.I • ofRealLI ℂ p μ (T₀.symm (imCLM ℂ p ν g)) = f := by
      rw [show reCLM ℂ p ν g = T₀ (reCLM ℂ p μ f) from reCLM_ofRealLI_add_I_smul _ _,
        show imCLM ℂ p ν g = T₀ (imCLM ℂ p μ f) from imCLM_ofRealLI_add_I_smul _ _,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
      exact ofRealLI_reCLM_add_I_smul_imCLM f
    change ‖f‖ ≤ ‖g‖
    simpa only [hback] using complexify_norm_le T₀.symm hT₀_symm g

@[simp]
theorem complexifyOrderIso_apply (T₀ : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν)
    (hT₀ : ∀ x : Lp ℝ p μ, 0 ≤ T₀ x ↔ 0 ≤ x) (f : Lp ℂ p μ) :
    complexifyOrderIso T₀ hT₀ f =
      ofRealLI ℂ p ν (T₀ (reCLM ℂ p μ f)) + Complex.I • ofRealLI ℂ p ν (T₀ (imCLM ℂ p μ f)) :=
  rfl

theorem complexifyOrderIso_ofReal (T₀ : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν)
    (hT₀ : ∀ x : Lp ℝ p μ, 0 ≤ T₀ x ↔ 0 ≤ x) (u : Lp ℝ p μ) :
    complexifyOrderIso T₀ hT₀ (ofRealLI ℂ p μ u) = ofRealLI ℂ p ν (T₀ u) := by
  rw [complexifyOrderIso_apply, reCLM_ofRealLI, imCLM_ofRealLI, map_zero, map_zero, smul_zero,
    add_zero]

theorem complexifyOrderIso_isOrderIso (T₀ : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν)
    (hT₀ : ∀ x : Lp ℝ p μ, 0 ≤ T₀ x ↔ 0 ≤ x) :
    NormedSpace.IsComplexLinearIsometricOrderIso (complexifyOrderIso T₀ hT₀) := by
  intro f
  rw [complexifyOrderIso_apply, nonneg_iff_re_nonneg_im_eq_zero, nonneg_iff_re_nonneg_im_eq_zero,
    reCLM_ofRealLI_add_I_smul, imCLM_ofRealLI_add_I_smul, hT₀, T₀.map_eq_zero_iff]

private lemma eq_ofReal_re_apply_ofReal (Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν)
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) (u : Lp ℝ p μ) :
    ofRealLI ℂ p ν (reCLM ℂ p ν (Φ (ofRealLI ℂ p μ u))) = Φ (ofRealLI ℂ p μ u) := by
  have hpos : ∀ z : Lp ℝ p μ, 0 ≤ z → imCLM ℂ p ν (Φ (ofRealLI ℂ p μ z)) = 0 := fun z hz ↦
    ((nonneg_iff_re_nonneg_im_eq_zero _).mp ((hΦ _).mpr (ofRealLI_nonneg_iff.mpr hz))).2
  let up : Lp ℝ p μ := u ⊔ 0
  let un : Lp ℝ p μ := (-u) ⊔ 0
  have hu : u = up - un := by
    ext1
    filter_upwards [Lp.coeFn_sub up un, Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
      Lp.coeFn_zero ℝ p μ, Lp.coeFn_neg u] with x hs h1 h2 h0 hneg
    rw [hs, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
    rcases le_total 0 (u x) with hux | hux
    · rw [max_eq_left hux, max_eq_right (neg_nonpos.mpr hux), sub_zero]
    · rw [max_eq_right hux, max_eq_left (neg_nonneg.mpr hux), zero_sub, neg_neg]
  have him : imCLM ℂ p ν (Φ (ofRealLI ℂ p μ u)) = 0 := by
    rw [hu, map_sub, map_sub, map_sub, hpos up le_sup_right, hpos un le_sup_right, sub_zero]
  conv_rhs =>
    rw [← ofRealLI_reCLM_add_I_smul_imCLM (Φ (ofRealLI ℂ p μ u)), him, map_zero, smul_zero,
      add_zero]

/-- Restrict a complex-linear isometric order isomorphism `Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν` to
a real-linear isometric order isomorphism `Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν`. -/
noncomputable def realRestrictOrderIso (Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν)
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν where
  toFun u := reCLM ℂ p ν (Φ (ofRealLI ℂ p μ u))
  invFun v := reCLM ℂ p μ (Φ.symm (ofRealLI ℂ p ν v))
  left_inv u := by
    dsimp only
    rw [eq_ofReal_re_apply_ofReal Φ hΦ u, Φ.symm_apply_apply, reCLM_ofRealLI]
  right_inv v := by
    dsimp only
    rw [eq_ofReal_re_apply_ofReal Φ.symm hΦ.symm v, Φ.apply_symm_apply, reCLM_ofRealLI]
  map_add' u₁ u₂ := by simp only [map_add]
  map_smul' r u := by
    have hcoe : ofRealLI ℂ p μ (r • u) = (r : ℂ) • ofRealLI ℂ p μ u := real_smul_ofRealLI r u
    have hsm : Φ ((r : ℂ) • ofRealLI ℂ p μ u) = (r : ℂ) • Φ (ofRealLI ℂ p μ u) :=
      map_smul Φ (r : ℂ) _
    rw [hcoe, hsm, Complex.coe_smul, map_smul, RingHom.id_apply]
  norm_map' u := by
    change ‖reCLM ℂ p ν (Φ (ofRealLI ℂ p μ u))‖ = ‖u‖
    rw [← (ofRealLI ℂ p ν).norm_map, eq_ofReal_re_apply_ofReal Φ hΦ u, Φ.norm_map,
      (ofRealLI ℂ p μ).norm_map]

@[simp]
theorem realRestrictOrderIso_apply (Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν)
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) (u : Lp ℝ p μ) :
    realRestrictOrderIso Φ hΦ u = reCLM ℂ p ν (Φ (ofRealLI ℂ p μ u)) :=
  rfl

theorem realRestrictOrderIso_isOrderIso (Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν)
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    ∀ u : Lp ℝ p μ, 0 ≤ realRestrictOrderIso Φ hΦ u ↔ 0 ≤ u := fun u ↦ by
  rw [← ofRealLI_nonneg_iff (p := p) (μ := ν), realRestrictOrderIso_apply,
    eq_ofReal_re_apply_ofReal Φ hΦ u, hΦ, ofRealLI_nonneg_iff]

end Complexification

section LinftyGelfandBanachStone

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private lemma memLp_sqrt_re_top (f : Lp ℂ ∞ μ) :
    MemLp (fun x ↦ ((Real.sqrt (f x).re : ℝ) : ℂ)) ∞ μ := by
  have hm : AEStronglyMeasurable (fun x ↦ ((Real.sqrt (f x).re : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (Complex.reCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
  refine memLp_top_of_bound hm (Real.sqrt ‖f‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top f] with x hx
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((Real.le_norm_self _).trans ((Complex.abs_re_le_norm (f x)).trans hx))

private lemma nonneg_iff_exists_star_mul_self (f : Lp ℂ ∞ μ) :
    0 ≤ f ↔ ∃ g : Lp ℂ ∞ μ, f = star g * g := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hmem := memLp_sqrt_re_top f
    refine ⟨hmem.toLp _, ?_⟩
    set g : Lp ℂ ∞ μ := hmem.toLp _
    ext1
    filter_upwards [Lp.coeFn_mul (star g) g, Lp.coeFn_star g, hmem.coeFn_toLp,
      (Lp.coeFn_nonneg f).2 hf] with x hm hs hg h0
    have hgre : (g x).re = Real.sqrt (f x).re := by rw [hg, Complex.ofReal_re]
    have hgim : (g x).im = 0 := by rw [hg, Complex.ofReal_im]
    have hf0 := Complex.nonneg_iff.mp h0
    rw [hm, Pi.mul_apply, hs, Pi.star_apply]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hgre, hgim]
      simp [Real.mul_self_sqrt hf0.1]
    · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hgre, hgim, ← hf0.2]
      ring
  · rintro ⟨g, rfl⟩
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_mul (star g) g, Lp.coeFn_star g] with x hm hs
    change (0 : ℂ) ≤ (star g * g) x
    rw [hm, Pi.mul_apply, hs, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩

/-- On `Lp ℂ ∞ μ`, positivity `0 ≤ f` matches pointwise positivity of its Gelfand transform on
`C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), ℂ)`. -/
theorem gelfand_nonneg_iff (f : Lp ℂ ∞ μ) :
    0 ≤ gelfandStarTransform (Lp ℂ ∞ μ) f ↔ 0 ≤ f := by
  refine ⟨fun hG ↦ ?_, fun hf ↦ ?_⟩
  · let G : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ) := gelfandStarTransform (Lp ℂ ∞ μ) f
    have hG_re : ∀ φ, 0 ≤ (G φ).re := fun φ ↦ (Complex.nonneg_iff.mp (hG φ)).1
    have hG_im : ∀ φ, (G φ).im = 0 := fun φ ↦ (Complex.nonneg_iff.mp (hG φ)).2.symm
    let H : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ) :=
      { toFun := fun φ ↦ ((Real.sqrt (G φ).re : ℝ) : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (Complex.continuous_re.comp G.continuous)) }
    have hHH : star H * H = G := by
      ext φ
      rw [mul_apply, ContinuousMap.star_apply]
      apply Complex.ext
      · simp [H, Real.mul_self_sqrt (hG_re φ)]
      · simp [H, hG_im φ]
    let h : Lp ℂ ∞ μ := (gelfandStarTransform (Lp ℂ ∞ μ)).symm H
    have hf_eq : f = star h * h := by
      apply (gelfandStarTransform (Lp ℂ ∞ μ)).injective
      change G = gelfandStarTransform (Lp ℂ ∞ μ) (star h * h)
      rw [map_mul, map_star]
      have hh : gelfandStarTransform (Lp ℂ ∞ μ) h = H :=
        (gelfandStarTransform (Lp ℂ ∞ μ)).apply_symm_apply H
      rw [hh, hHH]
    exact (nonneg_iff_exists_star_mul_self f).mpr ⟨h, hf_eq⟩
  · obtain ⟨g, rfl⟩ := (nonneg_iff_exists_star_mul_self f).mp hf
    intro φ
    change 0 ≤ gelfandStarTransform (Lp ℂ ∞ μ) (star g * g) φ
    rw [map_mul, map_star, mul_apply, ContinuousMap.star_apply,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.nonneg_iff,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩

/-- Every `ℂ`-algebra `*`-isomorphism `e : Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν` is a complex-linear
isometric order isomorphism. -/
theorem isComplexLinearIsometricOrderIso_of_starAlgEquiv (e : Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν) :
    NormedSpace.IsComplexLinearIsometricOrderIso e.toLinearIsometryEquiv := by
  intro f
  rw [StarAlgEquiv.toLinearIsometryEquiv_apply]
  change 0 ≤ e f ↔ 0 ≤ f
  rw [nonneg_iff_exists_star_mul_self, nonneg_iff_exists_star_mul_self]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨e.symm h, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨e g, ?_⟩⟩
  · apply e.injective
    have hm : e (star (e.symm h) * e.symm h) = star h * h := by
      change e.toStarAlgHom (star (e.symm h) * e.symm h) = star h * h
      rw [map_mul, map_star]
      change star (e (e.symm h)) * e (e.symm h) = star h * h
      rw [e.apply_symm_apply]
    exact hh.trans hm.symm
  · subst hg
    change e.toStarAlgHom (star g * g) = star (e.toStarAlgHom g) * e.toStarAlgHom g
    rw [map_mul, map_star]

private lemma isStarHom_of_isComplexLinearIsometricOrderIso
    (Φ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν) (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    (∀ f g : Lp ℂ ∞ μ, Φ (f * g) = Φ f * Φ g) ∧
      (∀ f : Lp ℂ ∞ μ, Φ (star f) = star (Φ f)) := by
  let g₁ := gelfandStarTransform (Lp ℂ ∞ μ)
  let g₂ := gelfandStarTransform (Lp ℂ ∞ ν)
  let G₁ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ) := g₁.toLinearIsometryEquiv
  let G₂ : Lp ℂ ∞ ν ≃ₗᵢ[ℂ] C(characterSpace ℂ (Lp ℂ ∞ ν), ℂ) := g₂.toLinearIsometryEquiv
  let T : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ) ≃ₗᵢ[ℂ] C(characterSpace ℂ (Lp ℂ ∞ ν), ℂ) :=
    G₁.symm.trans (Φ.trans G₂)
  have hTdef : ∀ F : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ), T F = g₂ (Φ (g₁.symm F)) := fun F ↦ by
    simp only [T, G₁, G₂, LinearIsometryEquiv.trans_apply,
      StarAlgEquiv.toLinearIsometryEquiv_symm, StarAlgEquiv.toLinearIsometryEquiv_apply]
  have hT_nonneg : ∀ F : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ), 0 ≤ T F ↔ 0 ≤ F := fun F ↦ by
    rw [hTdef, gelfand_nonneg_iff, hΦ]
    have hF : F = g₁ (g₁.symm F) := (g₁.apply_symm_apply F).symm
    conv_rhs => rw [hF, gelfand_nonneg_iff]
  let φ := ContinuousMap.banachStoneHomeomorph T
  let u := ContinuousMap.banachStoneWeight T
  have hu_one : ∀ y, u y = 1 := fun y ↦ by
    have h1_nonneg : (0 : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ)) ≤ 1 := fun _ ↦ zero_le_one
    have hu_nonneg : 0 ≤ u y := by
      have hT1 := (hT_nonneg 1).mpr h1_nonneg y
      rwa [← ContinuousMap.banachStoneWeight_eq_apply_one T] at hT1
    have hre : 0 ≤ (u y).re := (Complex.nonneg_iff.mp hu_nonneg).1
    have him : (u y).im = 0 := (Complex.nonneg_iff.mp hu_nonneg).2.symm
    have hnorm : ‖u y‖ = 1 := ContinuousMap.norm_banachStoneWeight T y
    have hsq : (u y).re ^ 2 = 1 := by
      have hc := Complex.sq_norm (u y)
      rw [Complex.normSq_apply, him, hnorm] at hc
      linarith
    have hre1 : (u y).re = 1 := by nlinarith [sq_nonneg ((u y).re - 1)]
    exact Complex.ext hre1 him
  have hT_apply : ∀ (F : C(characterSpace ℂ (Lp ℂ ∞ μ), ℂ)) (y : characterSpace ℂ (Lp ℂ ∞ ν)),
      T F y = F (φ y) := fun F y ↦ by
    rw [ContinuousMap.apply_eq_banachStoneWeight_mul T F y, hu_one y, one_mul]
  have hΦ_eq : ∀ f : Lp ℂ ∞ μ, Φ f = g₂.symm (T (g₁ f)) := fun f ↦ by
    rw [hTdef, g₁.symm_apply_apply, g₂.symm_apply_apply]
  refine ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
  · have hTmul : T (g₁ (f * g)) = T (g₁ f) * T (g₁ g) := by
      ext y
      simp [hT_apply, map_mul]
    rw [hΦ_eq (f * g), hTmul, map_mul, hΦ_eq f, hΦ_eq g]
  · have hTstar : T (g₁ (star f)) = star (T (g₁ f)) := by
      ext y
      simp [hT_apply, map_star]
    rw [hΦ_eq (star f), hTstar, map_star, hΦ_eq f]

/-- Every complex-linear isometric order isomorphism `Φ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν` is a
`*`-isomorphism of commutative `C*`-algebras. -/
noncomputable def starAlgEquivOfIsComplexLinearIsometricOrderIso
    (Φ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν) (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν where
  toFun := Φ
  invFun := Φ.symm
  left_inv := Φ.left_inv
  right_inv := Φ.right_inv
  map_mul' := fun f g ↦ by exact (isStarHom_of_isComplexLinearIsometricOrderIso Φ hΦ).1 f g
  map_add' := Φ.map_add
  map_smul' := Φ.map_smul
  map_star' := fun f ↦ by exact (isStarHom_of_isComplexLinearIsometricOrderIso Φ hΦ).2 f

@[simp]
theorem starAlgEquivOfIsComplexLinearIsometricOrderIso_apply
    (Φ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν) (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ)
    (f : Lp ℂ ∞ μ) :
    starAlgEquivOfIsComplexLinearIsometricOrderIso Φ hΦ f = Φ f :=
  rfl

end LinftyGelfandBanachStone

end MeasureTheory.Lp
