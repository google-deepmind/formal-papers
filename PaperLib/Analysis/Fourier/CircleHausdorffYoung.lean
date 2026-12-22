/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# The Hausdorff–Young Inequality on the Additive Circle (`AddCircle T`)

This module proves the full analysis and synthesis Hausdorff–Young inequalities on the additive
circle `AddCircle T` (`[Fact (0 < T)]`) under standard Lean axioms, building on the `L¹ → ℓ^∞`
and `L² → ℓ²` endpoint bounds in `TauCeti.Analysis.Fourier.AddCircle`
(`TauCeti.eNorm_fourierCoeff_le_eLpNorm_one`, `TauCeti.eLpNorm_fourierCoeff_top_le`,
`MeasureTheory.MemLp.eLpNorm_fourierCoeff_two_eq`) and Riesz–Thorin interpolation in
`TauCeti.MeasureTheory.Integral.RieszThorin`:

* **Endpoint `p = 1 → p' = ∞`:** `AddCircle.integrable_fourier_smul_iff`,
  `AddCircle.norm_fourierCoeff_le_integral_norm`, and `AddCircle.memℓp_infty_fourierCoeff`.
* **Endpoint `p = 2 → p' = 2`:** `AddCircle.tsum_norm_fourierCoeff_sq_eq`,
  `AddCircle.memLp_fourierCoeff_two`, `AddCircle.fourierTransformL2ₗᵢ`, and
  `AddCircle.fourierTransformL2`.
* **Analysis (`1 ≤ p ≤ 2`):** `AddCircle.eLpNorm_fourierCoeff_le`,
  `AddCircle.fourierTransformLp : Lp ℂ p haarAddCircle →L[ℂ] Lp ℂ p.conjExponent Measure.count`,
  exact operator norm `1`, real-exponent `tsum` and Bochner-integral forms, `Memℓp`, and
  sequence-space contraction `AddCircle.fourierCoeffSeqCLM`.
* **Synthesis (`1 ≤ p' ≤ 2 ≤ p`, `(p')⁻¹ + p⁻¹ = 1`):**
  `AddCircle.eLpNorm_fourierBasis_repr_symm_le`, `AddCircle.memLp_fourierBasis_repr_symm`,
  pointwise summable Fourier series and finite trigonometric polynomials
  (`AddCircle.eLpNorm_tsum_fourier_le`, `AddCircle.eLpNorm_sum_fourier_le`), and scaled
  real-interval transfers to `(a, a + T)` and `(-π, π)` (`AddCircle.eLpNorm_tsum_exp_Ioo_le`,
  `AddCircle.eLpNorm_tsum_cexp_Ioo_neg_pi_pi_le`).
* **Sharpness and endpoint separation:** exact equality witnesses on `fourier n`, `1`, and
  `Pi.single n 1`, plus a `p = 1` vs `p = 2` separation witness on `1 + fourier 1`.

## Main declarations

* `AddCircle.integrable_fourier_smul_iff`, `AddCircle.norm_fourierCoeff_le_integral_norm`,
  `AddCircle.memℓp_infty_fourierCoeff`: `L¹ → ℓ^∞` endpoint helpers.
* `AddCircle.tsum_norm_fourierCoeff_sq_eq`, `AddCircle.memLp_fourierCoeff_two`,
  `AddCircle.fourierTransformL2ₗᵢ`, `AddCircle.fourierTransformL2`: `L² → ℓ²` Parseval isometry
  via `fourierBasis`.
* `AddCircle.eLpNorm_fourierCoeff_le`, `AddCircle.memLp_fourierCoeff`,
  `AddCircle.fourierTransformLp`, `AddCircle.opNorm_fourierTransformLp`: Hausdorff–Young
  inequality and continuous linear contraction `L^p(AddCircle T) →L[ℂ] L^{p'}(ℤ, count)` for
  `1 ≤ p ≤ 2`.
* `AddCircle.summable_norm_fourierCoeff_rpow`, `AddCircle.tsum_norm_fourierCoeff_rpow_le`,
  `AddCircle.rpow_inv_tsum_norm_fourierCoeff_rpow_le`, `AddCircle.rpow_tsum_norm_fourierCoeff_le`,
  `AddCircle.memℓp_fourierCoeff`, `AddCircle.memℓp_fourierCoeff_of_ennreal`,
  `AddCircle.fourierCoeffSeqCLM`: `∑' n, ‖fourierCoeff f n‖ ^ q`, `Memℓp`, and `lp` contraction
  forms.
* `AddCircle.continuous_tsum_fourier`, `AddCircle.memLp_tsum_fourier`,
  `AddCircle.eLpNorm_fourierBasis_repr_symm_le`, `AddCircle.memLp_fourierBasis_repr_symm`,
  `AddCircle.eLpNorm_tsum_fourier_le`, `AddCircle.eLpNorm_sum_fourier_le`: synthesis
  Hausdorff–Young inequalities on `AddCircle T`.
* `AddCircle.memLp_tsum_exp_Ioo`, `AddCircle.eLpNorm_tsum_exp_Ioo_le`,
  `AddCircle.memLp_tsum_cexp_Ioo_neg_pi_pi`, `AddCircle.eLpNorm_tsum_cexp_Ioo_neg_pi_pi_le`:
  real-interval transfers on `(a, a + T)` and `(-π, π)`.
* `AddCircle.eLpNorm_fourierCoeff_fourier_eq_of_ne_zero`,
  `AddCircle.eLpNorm_fourierCoeff_fourier_eq`, `AddCircle.eLpNorm_tsum_fourier_single_eq`,
  `AddCircle.eLpNorm_fourierCoeff_const_one_eq`, `AddCircle.witness_p1_vs_p2`: sharpness equality
  and `p = 1` vs `p = 2` separation witnesses.

## References

* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press (2002), Vol. II,
  Chapter XII, §2.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press
  (2004), Chapter IV, §2.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer (2014), Chapter 3.
* Zhen Rong, *Hypercyclic and mixing composition operators on $H^{p}$*, arXiv:2207.05274 (2022)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace AddCircle

/-- Every conjugate exponent `p.conjExponent = 1 + (p - 1)⁻¹` satisfies `1 ≤ p.conjExponent`. -/
local instance instFactOneLeConjExponent (p : ℝ≥0∞) : Fact (1 ≤ p.conjExponent) :=
  ⟨le_self_add⟩

variable {T : ℝ} [hT : Fact (0 < T)]

/-! ### 1. Endpoint `p = 1 → p' = ∞` -/

section EndpointOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiplying a function on `AddCircle T` by a Fourier monomial `fourier k` preserves
Haar integrability in both directions. -/
theorem integrable_fourier_smul_iff {f : AddCircle T → E} (k : ℤ) :
    Integrable (fun t : AddCircle T ↦ fourier k t • f t) haarAddCircle ↔
      Integrable f haarAddCircle := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.fourier_smul k⟩
  have h' := h.fourier_smul (-k)
  refine h'.congr (ae_of_all _ fun t ↦ ?_)
  simp only [smul_smul, ← fourier_add, neg_add_cancel, fourier_zero, one_smul]

/-- **Pointwise `L¹` bound for circle Fourier coefficients:** for any `f : AddCircle T → E` and
frequency `n : ℤ`, `‖fourierCoeff f n‖ ≤ ∫ θ, ‖f θ‖ ∂haarAddCircle`. -/
theorem norm_fourierCoeff_le_integral_norm (f : AddCircle T → E) (n : ℤ) :
    ‖fourierCoeff (T := T) f n‖ ≤ ∫ θ : AddCircle T, ‖f θ‖ ∂haarAddCircle := by
  by_cases hf : Integrable f haarAddCircle
  · rw [fourierCoeff]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  · have hni : ¬ Integrable (fun θ : AddCircle T ↦ fourier (-n) θ • f θ) haarAddCircle := by
      rwa [integrable_fourier_smul_iff]
    rw [fourierCoeff, integral_undef hni, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Every `f : AddCircle T → E` has bounded Fourier coefficients (`Memℓp (fourierCoeff f) ∞`). -/
theorem memℓp_infty_fourierCoeff (f : AddCircle T → E) :
    Memℓp (fourierCoeff (T := T) f) ∞ :=
  memℓp_infty ⟨∫ θ : AddCircle T, ‖f θ‖ ∂haarAddCircle, by
    rintro _ ⟨n, rfl⟩
    exact norm_fourierCoeff_le_integral_norm f n⟩

end EndpointOne

/-! ### 2. Endpoint `p = 2 → p' = 2` via `fourierBasis` -/

section EndpointTwo

/-- **Parseval's identity in `tsum` form** for `f ∈ L²(AddCircle T)`:
`∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂haarAddCircle`. -/
theorem tsum_norm_fourierCoeff_sq_eq {f : AddCircle T → ℂ}
    (hf : MemLp f 2 (haarAddCircle (T := T))) :
    ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ 2 =
      ∫ θ : AddCircle T, ‖f θ‖ ^ 2 ∂haarAddCircle := by
  let g : Lp ℂ 2 (haarAddCircle (T := T)) := hf.toLp f
  have hcoeff : ∀ n : ℤ, fourierCoeff (T := T) f n = fourierBasis.repr g n := fun n ↦ by
    rw [fourierBasis_repr]
    exact congrFun (fourierCoeff_congr_ae hf.coeFn_toLp.symm) n
  simp_rw [hcoeff]
  have hnorm_sq : ∑' n : ℤ, ‖fourierBasis.repr g n‖ ^ 2 = ‖fourierBasis.repr g‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (show (0 : ℝ) < (2 : ℝ≥0∞).toReal by norm_num)
      (fourierBasis.repr g)
    simpa [Real.rpow_two] using h.symm
  rw [hnorm_sq, LinearIsometryEquiv.norm_map, Lp.norm_def,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g),
    eLpNorm', ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_two,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (by norm_num), Real.rpow_one]
  have hcongr : ∫⁻ θ : AddCircle T, ‖g θ‖ₑ ^ (2 : ℝ) ∂haarAddCircle =
      ∫⁻ θ : AddCircle T, ENNReal.ofReal (‖f θ‖ ^ 2) ∂haarAddCircle := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with θ hθ
    rw [hθ, ← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- For `f ∈ L²(AddCircle T)`, the Fourier coefficient sequence `fourierCoeff f` lies in
`L²(ℤ, Measure.count)`. -/
theorem memLp_fourierCoeff_two (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    MemLp (fourierCoeff (T := T) f) 2 Measure.count := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, (Lp.memLp f).eLpNorm_fourierCoeff_two_eq]
  exact Lp.eLpNorm_lt_top f

/-- **The `L²` Fourier coefficient linear isometry** from `Lp ℂ 2 haarAddCircle` into
`Lp ℂ 2 Measure.count`. -/
@[expose]
def fourierTransformL2ₗᵢ :
    Lp ℂ 2 (haarAddCircle (T := T)) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ) where
  toFun f := (memLp_fourierCoeff_two f).toLp (fourierCoeff (T := T) f)
  map_add' f g := Lp.ext <| by
    have hf := (Lp.memLp f).integrable one_le_two
    have hg := (Lp.memLp g).integrable one_le_two
    filter_upwards [(memLp_fourierCoeff_two (f + g)).coeFn_toLp,
      (memLp_fourierCoeff_two f).coeFn_toLp, (memLp_fourierCoeff_two g).coeFn_toLp,
      Lp.coeFn_add ((memLp_fourierCoeff_two f).toLp _) ((memLp_fourierCoeff_two g).toLp _)]
      with n h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, fourierCoeff_congr_ae (Lp.coeFn_add f g),
      fourierCoeff_add hf hg, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_fourierCoeff_two (c • f)).coeFn_toLp,
      (memLp_fourierCoeff_two f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourierCoeff_two f).toLp _)] with n h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2,
      fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff_const_smul, smul_eq_mul]
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    change (eLpNorm ((memLp_fourierCoeff_two f).toLp (fourierCoeff (T := T) f)) 2
      Measure.count).toReal = _
    rw [eLpNorm_congr_ae (memLp_fourierCoeff_two f).coeFn_toLp,
      (Lp.memLp f).eLpNorm_fourierCoeff_two_eq]

/-- Definitional formula for `AddCircle.fourierTransformL2ₗᵢ`. -/
theorem fourierTransformL2ₗᵢ_def (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    fourierTransformL2ₗᵢ f = (memLp_fourierCoeff_two f).toLp (fourierCoeff (T := T) f) := rfl

/-- Pointwise identity `(fourierTransformL2ₗᵢ f : ℤ → ℂ) n = fourierCoeff f n`. -/
@[simp, grind =]
theorem coeFn_fourierTransformL2ₗᵢ_apply (f : Lp ℂ 2 (haarAddCircle (T := T))) (n : ℤ) :
    (fourierTransformL2ₗᵢ f : ℤ → ℂ) n = fourierCoeff (T := T) f n :=
  Measure.ae_count_iff.mp (memLp_fourierCoeff_two f).coeFn_toLp n

/-- **The `L²` Fourier coefficient bounded linear operator**
`Lp ℂ 2 haarAddCircle →L[ℂ] Lp ℂ 2 Measure.count`. -/
@[expose]
def fourierTransformL2 :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ) :=
  (fourierTransformL2ₗᵢ (T := T)).toContinuousLinearMap

/-- Definitional formula for `AddCircle.fourierTransformL2`. -/
theorem fourierTransformL2_def :
    (fourierTransformL2 (T := T)) = (fourierTransformL2ₗᵢ (T := T)).toContinuousLinearMap := rfl

/-- Pointwise evaluation `(fourierTransformL2 f : ℤ → ℂ) n = fourierCoeff f n`. -/
@[simp, grind =]
theorem coeFn_fourierTransformL2_apply (f : Lp ℂ 2 (haarAddCircle (T := T))) (n : ℤ) :
    (fourierTransformL2 f : ℤ → ℂ) n = fourierCoeff (T := T) f n :=
  coeFn_fourierTransformL2ₗᵢ_apply f n

/-- Almost-everywhere evaluation `(fourierTransformL2 f : ℤ → ℂ) =ᵐ[Measure.count] fourierCoeff f`.
-/
theorem coeFn_fourierTransformL2_ae (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    (fourierTransformL2 f : ℤ → ℂ) =ᵐ[Measure.count] fourierCoeff (T := T) f :=
  (memLp_fourierCoeff_two f).coeFn_toLp

/-- `AddCircle.fourierTransformL2` is an isometry: `‖fourierTransformL2 f‖ = ‖f‖`. -/
@[simp]
theorem norm_fourierTransformL2_apply (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖fourierTransformL2 f‖ = ‖f‖ :=
  (fourierTransformL2ₗᵢ (T := T)).norm_map f

/-- Operator norm bound `‖fourierTransformL2‖ ≤ 1`. -/
theorem norm_fourierTransformL2_le : ‖fourierTransformL2 (T := T)‖ ≤ (1 : ℝ≥0) :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp

/-- Exact operator norm `‖fourierTransformL2‖ = 1`. -/
@[simp]
theorem opNorm_fourierTransformL2 : ‖fourierTransformL2 (T := T)‖ = 1 := by
  refine le_antisymm norm_fourierTransformL2_le ?_
  have h1 : ‖fourierLp (T := T) 2 0‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_fourierLp (T := T) 2 0)]
    have hnorm : ∀ᵐ θ ∂haarAddCircle (T := T), ‖fourier (T := T) 0 θ‖ = ‖(1 : ℂ)‖ :=
      ae_of_all _ fun θ ↦ by simp
    rw [eLpNorm_congr_norm_ae (((fourier (T := T) 0).continuous).aestronglyMeasurable)
      aestronglyMeasurable_const hnorm,
      eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]
    simp [measure_univ]
  have hle := ContinuousLinearMap.le_opNorm (fourierTransformL2 (T := T)) (fourierLp (T := T) 2 0)
  rw [norm_fourierTransformL2_apply, h1, mul_one] at hle
  exact hle

end EndpointTwo

/-! ### 3. Hausdorff–Young Inequality by Riesz–Thorin Interpolation (`1 ≤ p ≤ 2`) -/

section HausdorffYoung

private theorem eLpNorm_fourierCoeff_le_of_memLp_two {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf₂ : MemLp f 2 (haarAddCircle (T := T))) :
    eLpNorm (fourierCoeff (T := T) f) p.conjExponent Measure.count ≤
      eLpNorm f p (haarAddCircle (T := T)) := by
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hq₂ : 2 ≤ p.conjExponent := by
    rw [ENNReal.conjExponent]
    have hsub : p - 1 ≤ 1 := tsub_le_iff_left.mpr (by rwa [one_add_one_eq_two])
    have hinv : (1 : ℝ≥0∞) ≤ (p - 1)⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hsub
    rw [← one_add_one_eq_two]
    exact add_le_add le_rfl hinv
  let g : Lp ℂ 2 (haarAddCircle (T := T)) := hf₂.toLp f
  have h0 : ∀ u : Lp ℂ 2 (haarAddCircle (T := T)), Integrable u haarAddCircle →
      eLpNorm (fourierTransformL2 u) ∞ Measure.count ≤
        (1 : ℝ≥0) * eLpNorm u 1 haarAddCircle := fun u _ ↦ by
    rw [eLpNorm_congr_ae (coeFn_fourierTransformL2_ae u), ENNReal.coe_one, one_mul]
    exact TauCeti.eLpNorm_fourierCoeff_top_le u
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (fourierTransformL2 (T := T)) h0 norm_fourierTransformL2_le (p := p) hq₂ g
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul,
    eLpNorm_congr_ae (coeFn_fourierTransformL2_ae g), eLpNorm_congr_ae hf₂.coeFn_toLp] at hRT
  have hfg : fourierCoeff (T := T) f = fourierCoeff (T := T) g :=
    fourierCoeff_congr_ae hf₂.coeFn_toLp.symm
  rwa [hfg]

/-- **Hausdorff–Young inequality on `AddCircle T`:** for `1 ≤ p ≤ 2` and `f ∈ L^p(AddCircle T)`,
`eLpNorm (fourierCoeff f) p.conjExponent Measure.count ≤ eLpNorm f p haarAddCircle`. -/
theorem eLpNorm_fourierCoeff_le {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f p (haarAddCircle (T := T))) :
    eLpNorm (fourierCoeff (T := T) f) p.conjExponent Measure.count ≤
      eLpNorm f p (haarAddCircle (T := T)) := by
  have hfm := hf.aestronglyMeasurable
  set f' := hfm.mk f
  have hff' : f =ᵐ[haarAddCircle] f' := hfm.ae_eq_mk
  have hf'p : MemLp f' p haarAddCircle := hf.ae_eq hff'
  have hf'₁ : Integrable f' haarAddCircle := hf'p.integrable hp₁
  have hf'm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  rw [fourierCoeff_congr_ae hff', eLpNorm_congr_ae hff']
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  set g : ℕ → SimpleFunc (AddCircle T) ℂ := fun n ↦
    SimpleFunc.approxOn f' hf'm.measurable (range f' ∪ {0}) 0 (by simp) n
  have hcl : ∀ᵐ θ ∂haarAddCircle (T := T), f' θ ∈ closure (range f' ∪ {0}) :=
    ae_of_all _ fun θ ↦ subset_closure (Or.inl (mem_range_self θ))
  have hg₁ : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') 1 (haarAddCircle (T := T)))
      atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ ENNReal.one_ne_top hcl
      (by simpa using (memLp_one_iff_integrable.mpr hf'₁).eLpNorm_lt_top)
  have hgp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') p (haarAddCircle (T := T)))
      atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ hp_top hcl
      (by simpa using hf'p.eLpNorm_lt_top)
  have hlim : ∀ n : ℤ, Tendsto (fun k ↦ fourierCoeff (T := T) (g k) n) atTop
      (𝓝 (fourierCoeff (T := T) f' n)) := by
    intro n
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hg₁ (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hgk_int : Integrable (g k) haarAddCircle := (g k).integrable_of_isFiniteMeasure
    have hdiff : fourierCoeff (T := T) (g k) n - fourierCoeff (T := T) f' n =
        fourierCoeff (T := T) (⇑(g k) - f') n := by
      have hsum := congrFun (fourierCoeff_add (hgk_int.sub hf'₁) hf'₁) n
      simp only [Pi.add_apply, sub_add_cancel] at hsum
      exact (eq_sub_of_add_eq hsum.symm).symm
    rw [hdiff]
    have hle : ‖fourierCoeff (T := T) (⇑(g k) - f') n‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
      (TauCeti.eNorm_fourierCoeff_le_eLpNorm_one _ n).trans (hN k hk)
    have hreal : ‖fourierCoeff (T := T) (⇑(g k) - f') n‖ ≤ ε / 2 := by
      rw [← ofReal_norm] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle
    linarith
  have hm : ∀ u : ℤ → ℂ, AEStronglyMeasurable u Measure.count :=
    fun u ↦ (measurable_of_countable u).aestronglyMeasurable
  calc
    eLpNorm (fourierCoeff (T := T) f') p.conjExponent Measure.count
      ≤ atTop.liminf fun k ↦ eLpNorm (fourierCoeff (T := T) (g k)) p.conjExponent Measure.count :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ hm _) _ (hm _) (ae_of_all _ hlim)
    _ ≤ atTop.liminf fun k ↦ eLpNorm f' p (haarAddCircle (T := T)) +
          eLpNorm (⇑(g k) - f') p (haarAddCircle (T := T)) := by
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        have hgk₂ : MemLp (g k) 2 (haarAddCircle (T := T)) :=
          ((g k).memLp_top haarAddCircle).mono_exponent le_top
        refine (eLpNorm_fourierCoeff_le_of_memLp_two hp₁ hp₂ hgk₂).trans ?_
        calc
          eLpNorm (g k) p (haarAddCircle (T := T))
            = eLpNorm (f' + (⇑(g k) - f')) p (haarAddCircle (T := T)) := by rw [add_sub_cancel]
          _ ≤ _ := eLpNorm_add_le hp₁
    _ = eLpNorm f' p (haarAddCircle (T := T)) := by
        simpa using (tendsto_const_nhds.add hgp).liminf_eq

/-- For `1 ≤ p ≤ 2` and `f ∈ L^p(AddCircle T)`, `fourierCoeff f` lies in
`L^{p'}(ℤ, Measure.count)`. -/
theorem memLp_fourierCoeff {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f p (haarAddCircle (T := T))) :
    MemLp (fourierCoeff (T := T) f) p.conjExponent Measure.count := by
  have hq : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hq]
  exact (eLpNorm_fourierCoeff_le hp₁ hp₂ hf).trans_lt hf.eLpNorm_lt_top

/-- **Hausdorff–Young Fourier coefficient operator on `L^p(AddCircle T)`** (`1 ≤ p ≤ 2`), as a
continuous `ℂ`-linear contraction `Lp ℂ p haarAddCircle →L[ℂ] Lp ℂ p.conjExponent Measure.count`.
-/
def fourierTransformLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p.conjExponent (Measure.count : Measure ℤ) := by
  have hp₁ : 1 ≤ p := Fact.out
  have hmem := fun f : Lp ℂ p (haarAddCircle (T := T)) ↦
    memLp_fourierCoeff hp₁ hp₂ (Lp.memLp f)
  let Lmap : Lp ℂ p (haarAddCircle (T := T)) →ₗ[ℂ]
      Lp ℂ p.conjExponent (Measure.count : Measure ℤ) :=
    { toFun := fun f ↦ (hmem f).toLp (fourierCoeff (T := T) f)
      map_add' := fun f g ↦ Lp.ext <| by
        have hf := (Lp.memLp f).integrable hp₁
        have hg := (Lp.memLp g).integrable hp₁
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with n h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, fourierCoeff_congr_ae (Lp.coeFn_add f g),
          fourierCoeff_add hf hg, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _)] with n h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2,
          fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff_const_smul, smul_eq_mul] }
  refine Lmap.mkContinuous 1 fun f ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  change (eLpNorm ((hmem f).toLp (fourierCoeff (T := T) f)) p.conjExponent Measure.count).toReal ≤ _
  rw [eLpNorm_congr_ae (hmem f).coeFn_toLp]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_fourierCoeff_le hp₁ hp₂ (Lp.memLp f))

/-- Almost-everywhere evaluation `(fourierTransformLp p hp₂ f : ℤ → ℂ) =ᵐ[count] fourierCoeff f`. -/
theorem coeFn_fourierTransformLp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    (fourierTransformLp p hp₂ f : ℤ → ℂ) =ᵐ[Measure.count] fourierCoeff (T := T) f :=
  (memLp_fourierCoeff Fact.out hp₂ (Lp.memLp f)).coeFn_toLp

/-- Pointwise evaluation `(fourierTransformLp p hp₂ f : ℤ → ℂ) n = fourierCoeff f n`. -/
@[simp, grind =]
theorem coeFn_fourierTransformLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) (n : ℤ) :
    (fourierTransformLp p hp₂ f : ℤ → ℂ) n = fourierCoeff (T := T) f n :=
  Measure.ae_count_iff.mp (coeFn_fourierTransformLp_ae hp₂ f) n

/-- Norm contraction `‖fourierTransformLp p hp₂ f‖ ≤ ‖f‖`. -/
theorem norm_fourierTransformLp_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ‖fourierTransformLp p hp₂ f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_fourierTransformLp_ae hp₂ f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_fourierCoeff_le Fact.out hp₂ (Lp.memLp f))

/-- Operator norm bound `‖fourierTransformLp p hp₂‖ ≤ 1`. -/
theorem norm_fourierTransformLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp (T := T) p hp₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_fourierTransformLp_apply_le hp₂ f

/-- `eLpNorm` bound for `AddCircle.fourierTransformLp`. -/
theorem eLpNorm_fourierTransformLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    eLpNorm (fourierTransformLp p hp₂ f) p.conjExponent Measure.count ≤
      eLpNorm f p (haarAddCircle (T := T)) := by
  rw [eLpNorm_congr_ae (coeFn_fourierTransformLp_ae hp₂ f)]
  exact eLpNorm_fourierCoeff_le Fact.out hp₂ (Lp.memLp f)

/-- At `p = 2`, `AddCircle.fourierTransformLp 2 le_rfl` agrees with `AddCircle.fourierTransformL2`
pointwise on `ℤ`. -/
theorem fourierTransformLp_two_eq_coe (f : Lp ℂ 2 (haarAddCircle (T := T))) (n : ℤ) :
    (fourierTransformLp 2 le_rfl f : ℤ → ℂ) n = (fourierTransformL2 f : ℤ → ℂ) n := by
  rw [coeFn_fourierTransformLp_apply, coeFn_fourierTransformL2_apply]

/-- On a monomial `fourierLp p n`, `fourierTransformLp p hp₂` evaluates to `1` at `n` and `0`
elsewhere. -/
theorem coeFn_fourierTransformLp_fourierLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) (n k : ℤ) :
    (fourierTransformLp p hp₂ (fourierLp (T := T) p n) : ℤ → ℂ) k =
      if k = n then 1 else 0 := by
  rw [coeFn_fourierTransformLp_apply, fourierCoeff_congr_ae (coeFn_fourierLp p n),
    fourierCoeff_fourier, Pi.single_apply]

/-- Exact operator norm `‖fourierTransformLp p hp₂‖ = 1` for every `1 ≤ p ≤ 2`. -/
@[simp]
theorem opNorm_fourierTransformLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp (T := T) p hp₂‖ = 1 := by
  refine le_antisymm (norm_fourierTransformLp_le hp₂) ?_
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have h1_dom : ‖fourierLp (T := T) p 0‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_fourierLp (T := T) p 0)]
    have hnorm : ∀ᵐ θ ∂haarAddCircle (T := T), ‖fourier (T := T) 0 θ‖ = ‖(1 : ℂ)‖ :=
      ae_of_all _ fun θ ↦ by simp
    rw [eLpNorm_congr_norm_ae (((fourier (T := T) 0).continuous).aestronglyMeasurable)
      aestronglyMeasurable_const hnorm, eLpNorm_const' (1 : ℂ) hp_ne_zero hp_ne_top]
    simp [measure_univ]
  have hq_ne_zero : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have h1_cod : ‖fourierTransformLp (T := T) p hp₂ (fourierLp (T := T) p 0)‖ = 1 := by
    rw [Lp.norm_def]
    have he : eLpNorm (fourierTransformLp (T := T) p hp₂ (fourierLp (T := T) p 0))
        p.conjExponent Measure.count = 1 := by
      have hae : (fourierTransformLp (T := T) p hp₂ (fourierLp (T := T) p 0) : ℤ → ℂ) =ᵐ[
          Measure.count] fun k ↦ if k = (0 : ℤ) then (1 : ℂ) else 0 :=
        ae_of_all _ fun k ↦ coeFn_fourierTransformLp_fourierLp hp₂ 0 k
      rw [eLpNorm_congr_ae hae]
      rcases eq_or_ne p.conjExponent ∞ with hq | hq
      · rw [hq, eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
          eLpNormEssSup_count]
        refine le_antisymm (ciSup_le fun k ↦ by split_ifs <;> simp) ?_
        simpa using le_ciSup (f := fun k : ℤ ↦ ‖if k = (0 : ℤ) then (1 : ℂ) else 0‖ₑ)
          (OrderTop.bddAbove _) 0
      · have hqpos : 0 < p.conjExponent.toReal := ENNReal.toReal_pos hq_ne_zero hq
        rw [eLpNorm_eq_eLpNorm' hq_ne_zero hq (measurable_of_countable _).aestronglyMeasurable,
          eLpNorm', lintegral_count]
        have htsum : ∑' k : ℤ, ‖if k = (0 : ℤ) then (1 : ℂ) else 0‖ₑ ^ p.conjExponent.toReal =
            1 := by
          rw [tsum_eq_single (0 : ℤ)]
          · simp
          · intro k hk
            simp [hk, ENNReal.zero_rpow_of_pos hqpos]
        rw [htsum, ENNReal.one_rpow]
    rw [he, ENNReal.toReal_one]
  have hle := ContinuousLinearMap.le_opNorm (fourierTransformLp (T := T) p hp₂)
    (fourierLp (T := T) p 0)
  rw [h1_dom, h1_cod, mul_one] at hle
  exact hle

end HausdorffYoung

/-! ### 4. Series (`tsum`) and `Memℓp` Forms -/

section SeriesAndMemLp

private theorem ennreal_holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
  ENNReal.holderConjugate_iff.mpr <| by
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]

private theorem ofReal_conjExponent_eq {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q := by
  have := ennreal_holderConjugate_ofReal hpq
  exact ENNReal.HolderConjugate.conjExponent_eq

/-- For conjugate real exponents `1 < p ≤ 2` and `q = p / (p - 1)`, the `q`-th powers of the
Fourier coefficients of `f ∈ L^p(AddCircle T)` are summable over `ℤ`. -/
theorem summable_norm_fourierCoeff_rpow {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Summable fun n : ℤ ↦ ‖fourierCoeff (T := T) f n‖ ^ q := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂
  have hhy := eLpNorm_fourierCoeff_le hp1 hp2 hf
  rw [ofReal_conjExponent_eq hpq] at hhy
  have hlt : eLpNorm (fourierCoeff (T := T) f) (ENNReal.ofReal q) Measure.count < ∞ :=
    hhy.trans_lt hf.eLpNorm_lt_top
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hm : AEStronglyMeasurable (fourierCoeff (T := T) f) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hm, eLpNorm',
    ENNReal.toReal_ofReal hpq.symm.pos.le, lintegral_count] at hlt
  have htsum_lt : (∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ₑ ^ q) < ∞ := by
    by_contra htop
    push Not at htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.symm.pos)] at hlt
    exact lt_irrefl ∞ hlt
  refine (ENNReal.summable_toReal htsum_lt.ne).congr fun n ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- **Series form of the Hausdorff–Young inequality on `AddCircle T`:** for real Hölder conjugate
exponents `1 < p ≤ 2` and `q = p / (p - 1)`,
`∑' n : ℤ, ‖fourierCoeff f n‖ ^ q ≤ (∫ θ, ‖f θ‖ ^ p ∂haarAddCircle) ^ (q / p)`. -/
theorem tsum_norm_fourierCoeff_rpow_le {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ q ≤
      (∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle) ^ (q / p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp₂
  have hhy := eLpNorm_fourierCoeff_le hp1 hp2 hf
  rw [ofReal_conjExponent_eq hpq] at hhy
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hm : AEStronglyMeasurable (fourierCoeff (T := T) f) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm', eLpNorm', ENNReal.toReal_ofReal hpq.symm.pos.le,
    ENNReal.toReal_ofReal hpq.pos.le, lintegral_count] at hhy
  have hpow := ENNReal.rpow_le_rpow hhy hpq.symm.pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
  have hsumm := summable_norm_fourierCoeff_rpow hpq hp₂ hf
  have hint : Integrable (fun θ : AddCircle T ↦ ‖f θ‖ ^ p) haarAddCircle := by
    simpa [ENNReal.toReal_ofReal hpq.pos.le] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hL : ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ₑ ^ q =
      ENNReal.ofReal (∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm]
    exact tsum_congr fun n ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le]
  have hR : ∫⁻ θ : AddCircle T, ‖f θ‖ₑ ^ p ∂haarAddCircle =
      ENNReal.ofReal (∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr_ae (ae_of_all _ fun θ ↦ by
      dsimp only
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le])
  rw [hL, hR] at hpow
  have hR_nn : 0 ≤ ∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg hR_nn (div_nonneg hpq.symm.pos.le hpq.pos.le)] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hR_nn _)).mp hpow

/-- **Norm-power series form of the Hausdorff–Young inequality on `AddCircle T`:** for real Hölder
conjugate exponents `1 < p ≤ 2` and `q = p / (p - 1)`,
`(∑' n : ℤ, ‖fourierCoeff f n‖ ^ q) ^ (1 / q) ≤ (∫ θ, ‖f θ‖ ^ p ∂haarAddCircle) ^ (1 / p)`. -/
theorem rpow_inv_tsum_norm_fourierCoeff_rpow_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp₂ : p ≤ 2) {f : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    (∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ q) ^ (1 / q) ≤
      (∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle) ^ (1 / p) := by
  have hle := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (tsum_norm_fourierCoeff_rpow_le hpq hp₂ hf) (one_div_nonneg.mpr hpq.symm.pos.le)
  have hI_nn : 0 ≤ ∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hexp : q / p * (1 / q) = 1 / p := by field_simp [hpq.symm.pos.ne']
  rwa [← Real.rpow_mul hI_nn, hexp] at hle

/-- Real-exponent Hausdorff–Young inequality for Fourier coefficients on `AddCircle T`: for real
Hölder conjugate exponents `1 < p ≤ 2` and `q = p / (p - 1)`,
`(∑' k : ℤ, ‖fourierCoeff f k‖ ^ q) ^ (1 / q) ≤ ‖f‖_{L^p(haarAddCircle)}`. -/
theorem rpow_tsum_norm_fourierCoeff_le {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    (∑' k : ℤ, ‖fourierCoeff (T := T) f k‖ ^ q) ^ (1 / q) ≤
      (eLpNorm f (ENNReal.ofReal p) (haarAddCircle (T := T))).toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp2 : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp₂
  have hhy := eLpNorm_fourierCoeff_le hp1 hp2 hf
  rw [ofReal_conjExponent_eq hpq] at hhy
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hsumm := summable_norm_fourierCoeff_rpow hpq hp₂ hf
  have hLHS : eLpNorm (fourierCoeff (T := T) f) (ENNReal.ofReal q) Measure.count =
      ENNReal.ofReal ((∑' k : ℤ, ‖fourierCoeff (T := T) f k‖ ^ q) ^ (1 / q)) := by
    rw [eLpNorm_count_eq_tsum hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.symm.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (one_div_nonneg.mpr hpq.symm.pos.le),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm]
    congr 1
    exact tsum_congr fun k ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.pos.le]
  rw [hLHS] at hhy
  have hle := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hhy
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)] at hle

/-- **Sequence-space (`Memℓp`) Hausdorff–Young theorem on `AddCircle T`:** for all real `1 ≤ p ≤ 2`
and `f ∈ L^p(AddCircle T)`, `Memℓp (fourierCoeff f) (ENNReal.ofReal p).conjExponent`, covering
both the endpoint `p = 1` (`p' = ∞`) and `1 < p ≤ 2`. -/
theorem memℓp_fourierCoeff {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {f : AddCircle T → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Memℓp (fourierCoeff (T := T) f) (ENNReal.ofReal p).conjExponent := by
  rcases hp₁.eq_or_lt with rfl | hp₁'
  · rw [ENNReal.ofReal_one, ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)]
    exact memℓp_infty_fourierCoeff f
  · set q := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp₁'
    rw [ofReal_conjExponent_eq hpq]
    have hqpos : 0 < (ENNReal.ofReal q).toReal := by
      rw [ENNReal.toReal_ofReal hpq.symm.pos.le]
      exact hpq.symm.pos
    rw [memℓp_gen_iff hqpos, ENNReal.toReal_ofReal hpq.symm.pos.le]
    exact summable_norm_fourierCoeff_rpow hpq hp₂ hf

/-- Extended-real exponent `Memℓp` Hausdorff–Young theorem on `AddCircle T`: for `1 ≤ p ≤ 2` in
`ℝ≥0∞` and `f ∈ L^p(AddCircle T)`, `Memℓp (fourierCoeff f) p.conjExponent`. -/
theorem memℓp_fourierCoeff_of_ennreal {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {f : AddCircle T → ℂ} (hf : MemLp f p (haarAddCircle (T := T))) :
    Memℓp (fourierCoeff (T := T) f) p.conjExponent := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_ne_top
  have hp₁' : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_ne_top hp₁
    simpa using this
  have hp₂' : p.toReal ≤ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofNat_ne_top hp₂
    simpa using this
  rw [← hp_eq] at hf ⊢
  exact memℓp_fourierCoeff hp₁' hp₂' hf

/-! ### 5. `Lp` Space Forms and `ℓ^{p'}(ℤ, ℂ)` Sequence Contraction -/

/-- `Lp` version of `AddCircle.eLpNorm_fourierCoeff_le`. -/
theorem eLpNorm_fourierCoeff_lp_le {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    eLpNorm (fourierCoeff (T := T) f) p.conjExponent Measure.count ≤
      eLpNorm (⇑f) p (haarAddCircle (T := T)) :=
  eLpNorm_fourierCoeff_le hp₁ hp₂ (Lp.memLp f)

/-- `Lp` version of `AddCircle.summable_norm_fourierCoeff_rpow`. -/
theorem summable_norm_fourierCoeff_rpow_lp {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Summable fun n : ℤ ↦ ‖fourierCoeff (T := T) f n‖ ^ q :=
  summable_norm_fourierCoeff_rpow hpq hp₂ (Lp.memLp f)

/-- `Lp` version of `AddCircle.tsum_norm_fourierCoeff_rpow_le` against `∫ ‖f‖ ^ p`. -/
theorem tsum_norm_fourierCoeff_rpow_le_lp {p q : ℝ} (hpq : p.HolderConjugate q) (hp₂ : p ≤ 2)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ q ≤
      (∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle) ^ (q / p) :=
  tsum_norm_fourierCoeff_rpow_le hpq hp₂ (Lp.memLp f)

/-- `Lp` norm version of the Hausdorff–Young series bound: for `p.HolderConjugate q`, `p ≤ 2`, and
`f : Lp ℂ (ENNReal.ofReal p) haarAddCircle`, `∑' n : ℤ, ‖fourierCoeff f n‖ ^ q ≤ ‖f‖ ^ q`. -/
theorem tsum_norm_fourierCoeff_rpow_le_norm_rpow {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp₂ : p ≤ 2) (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ q ≤ ‖f‖ ^ q := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  have hint_eq : ∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle = ‖f‖ ^ p := by
    rw [Lp.norm_def,
      eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f),
      eLpNorm', ENNReal.toReal_ofReal hpq.pos.le, ← ENNReal.toReal_rpow,
      ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
    have hlin : ∫⁻ θ : AddCircle T, ‖f θ‖ₑ ^ p ∂haarAddCircle =
        ENNReal.ofReal (∫ θ : AddCircle T, ‖f θ‖ ^ p ∂haarAddCircle) := by
      have hint : Integrable (fun θ : AddCircle T ↦ ‖f θ‖ ^ p) haarAddCircle := by
        simpa [ENNReal.toReal_ofReal hpq.pos.le] using
          (Lp.memLp f).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le])
    rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine (tsum_norm_fourierCoeff_rpow_le_lp hpq hp₂ f).trans_eq ?_
  rw [hint_eq, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hpq.pos.ne']

/-- `Lp` version of `AddCircle.memℓp_fourierCoeff`. -/
theorem memℓp_fourierCoeff_lp {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Memℓp (fourierCoeff (T := T) f) (ENNReal.ofReal p).conjExponent :=
  memℓp_fourierCoeff hp₁ hp₂ (Lp.memLp f)

private theorem lp_norm_eq_toReal_eLpNorm_count {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : lp (fun _ : ℤ ↦ ℂ) q) :
    ‖x‖ = (eLpNorm (⇑x) q Measure.count).toReal := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [lp.eLpNorm_count, toReal_eNorm]

/-- Norm bound in the sequence space `ℓ^{p'}(ℤ, ℂ)` for `f : Lp ℂ (ENNReal.ofReal p) haarAddCircle`
when `1 ≤ p ≤ 2`. -/
theorem norm_fourierCoeffSeq_le {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖(⟨fourierCoeff (T := T) f, memℓp_fourierCoeff_lp hp₁ hp₂ f⟩ :
        lp (fun _ : ℤ ↦ ℂ) (ENNReal.ofReal p).conjExponent)‖ ≤ ‖f‖ := by
  have hp₁' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp₁
  have hp₂' : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp₂
  refine (lp_norm_eq_toReal_eLpNorm_count le_self_add _).trans_le ?_
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_fourierCoeff_le hp₁' hp₂' (Lp.memLp f))

/-- Extended-real exponent norm bound in `ℓ^{p'}(ℤ, ℂ)` for `f : Lp ℂ p haarAddCircle`
when `1 ≤ p ≤ 2`. -/
theorem norm_fourierCoeffSeq_ennreal_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ‖(⟨fourierCoeff (T := T) f, memℓp_fourierCoeff_of_ennreal Fact.out hp₂ (Lp.memLp f)⟩ :
        lp (fun _ : ℤ ↦ ℂ) p.conjExponent)‖ ≤ ‖f‖ := by
  refine (lp_norm_eq_toReal_eLpNorm_count le_self_add _).trans_le ?_
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_fourierCoeff_le Fact.out hp₂ (Lp.memLp f))

/-- **Bounded Hausdorff–Young Fourier coefficient operator into sequence space `ℓ^{p'}(ℤ, ℂ)`**
for `1 ≤ p ≤ 2`. -/
@[expose]
def fourierCoeffSeqCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] lp (fun _ : ℤ ↦ ℂ) p.conjExponent :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fourierCoeff (T := T) f, memℓp_fourierCoeff_of_ennreal Fact.out hp₂ (Lp.memLp f)⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        have hf := (Lp.memLp f).integrable Fact.out
        have hg := (Lp.memLp g).integrable Fact.out
        change fourierCoeff (T := T) (f + g) n =
          fourierCoeff (T := T) f n + fourierCoeff (T := T) g n
        rw [fourierCoeff_congr_ae (Lp.coeFn_add f g), fourierCoeff_add hf hg, Pi.add_apply]
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        change fourierCoeff (T := T) (c • f) n = c * fourierCoeff (T := T) f n
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff_const_smul, smul_eq_mul] }
    1 fun f ↦ by simpa using norm_fourierCoeffSeq_ennreal_le hp₂ f

/-- Definitional coordinate formula for `AddCircle.fourierCoeffSeqCLM`. -/
@[simp, grind =]
theorem fourierCoeffSeqCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) (n : ℤ) :
    fourierCoeffSeqCLM p hp₂ f n = fourierCoeff (T := T) f n := rfl

/-- Norm contraction `‖fourierCoeffSeqCLM p hp₂ f‖ ≤ ‖f‖`. -/
theorem norm_fourierCoeffSeqCLM_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ‖fourierCoeffSeqCLM p hp₂ f‖ ≤ ‖f‖ :=
  norm_fourierCoeffSeq_ennreal_le hp₂ f

/-- Operator norm bound `‖fourierCoeffSeqCLM p hp₂‖ ≤ 1`. -/
theorem norm_fourierCoeffSeqCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierCoeffSeqCLM (T := T) p hp₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_fourierCoeffSeqCLM_apply_le hp₂ f

end SeriesAndMemLp

/-! ### 6. Synthesis Hausdorff–Young Inequality on `AddCircle T` -/

section Synthesis

private theorem le_two_of_holderConjugate_real {p' p : ℝ} (hpq : p'.HolderConjugate p)
    (hp : 2 ≤ p) : p' ≤ 2 := by
  have hp_inv : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp
  have hp'_inv : (2 : ℝ)⁻¹ ≤ p'⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  have hmul := mul_le_mul_of_nonneg_right hp'_inv hpq.pos.le
  rw [inv_mul_cancel₀ hpq.pos.ne'] at hmul
  linarith

private theorem memℓp_of_summable {c : ℤ → ℂ} (hc : Summable c) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Memℓp c r := by
  have h1 : Memℓp c 1 := (memℓp_gen_iff (by simp)).mpr (by simpa using hc.norm)
  exact h1.of_exponent_ge hr

private def lpCountLinearIsometry :
    Lp ℂ 2 (Measure.count : Measure ℤ) →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun c := ⟨⇑c, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr (Lp.eLpNorm_lt_top c)⟩
  map_add' c₁ c₂ := lp.ext <| funext <| Measure.ae_count_iff.mp (Lp.coeFn_add c₁ c₂)
  map_smul' α c := lp.ext <| funext <| Measure.ae_count_iff.mp (Lp.coeFn_smul α c)
  norm_map' c := by
    let clp : lp (fun _ : ℤ ↦ ℂ) 2 :=
      ⟨⇑c, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr (Lp.eLpNorm_lt_top c)⟩
    have heq : eLpNorm (⇑c) 2 Measure.count = ‖clp‖ₑ := lp.eLpNorm_count (E := ℂ) clp
    rw [Lp.norm_def, heq, toReal_eNorm]
    rfl

private def fourierSynthesisL2 :
    Lp ℂ 2 (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  ((fourierBasis (T := T)).repr.symm.toLinearIsometry.comp
    lpCountLinearIsometry).toContinuousLinearMap

private theorem fourierSynthesisL2_apply (c : Lp ℂ 2 (Measure.count : Measure ℤ)) :
    fourierSynthesisL2 (T := T) c =
      (fourierBasis (T := T)).repr.symm (lpCountLinearIsometry c) :=
  rfl

private theorem norm_fourierSynthesisL2_le :
    ‖fourierSynthesisL2 (T := T)‖ ≤ (1 : ℝ≥0) :=
  LinearIsometry.norm_toContinuousLinearMap_le _

omit hT in
/-- If `c : ℤ → ℂ` is summable, then the Fourier series `x ↦ ∑' k : ℤ, c k * fourier k x` defines
a continuous function on `AddCircle T`. -/
theorem continuous_tsum_fourier {c : ℤ → ℂ} (hc : Summable c) :
    Continuous fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
  continuous_tsum (fun k ↦ continuous_const.mul (fourier k).continuous) hc.norm fun k x ↦ by
    rw [norm_mul, show ‖fourier (T := T) k x‖ = 1 from Circle.norm_coe _, mul_one]

/-- If `c : ℤ → ℂ` is summable, then the pointwise Fourier series
`x ↦ ∑' k : ℤ, c k * fourier k x` belongs to `L^p(haarAddCircle)` for every `p : ℝ≥0∞`. -/
theorem memLp_tsum_fourier {c : ℤ → ℂ} (hc : Summable c) (p : ℝ≥0∞) :
    MemLp (fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) p
      (haarAddCircle (T := T)) :=
  (continuous_tsum_fourier hc).memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem fourierBasis_repr_symm_ae_eq_tsum {c : lp (fun _ : ℤ ↦ ℂ) 2}
    (hc : Summable (⇑c)) :
    ((fourierBasis (T := T)).repr.symm c : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x := by
  set g : AddCircle T → ℂ := fun x ↦ ∑' k : ℤ, c k * fourier (T := T) k x
  have hg₂ : MemLp g 2 (haarAddCircle (T := T)) := memLp_tsum_fourier hc 2
  have hg_smul : g = fun x : AddCircle T ↦ ∑' k : ℤ, fourier (T := T) k x • c k := by
    funext x
    exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]
  have hcoeff : fourierCoeff (T := T) g = ⇑c := by
    rw [hg_smul]
    exact fourierCoeff_tsum_fourier_smul hc.norm
  have heq : (fourierBasis (T := T)).repr.symm c = hg₂.toLp g := by
    apply (fourierBasis (T := T)).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    rw [fourierBasis_repr, fourierCoeff_congr_ae hg₂.coeFn_toLp, hcoeff]
  rw [heq]
  exact hg₂.coeFn_toLp

private theorem eLpNorm_fourierSynthesisL2_top_le (c : Lp ℂ 2 (Measure.count : Measure ℤ))
    (hc : Integrable c Measure.count) :
    eLpNorm (fourierSynthesisL2 (T := T) c) ∞ (haarAddCircle (T := T)) ≤
      (1 : ℝ≥0) * eLpNorm c 1 Measure.count := by
  have hsum_norm : Summable fun k : ℤ ↦ ‖c k‖ := integrable_count_iff.mp hc
  have hsum : Summable (⇑c) := hsum_norm.of_norm
  have hae : (fourierSynthesisL2 (T := T) c : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
    fourierBasis_repr_symm_ae_eq_tsum hsum
  rw [ENNReal.coe_one, one_mul, eLpNorm_congr_ae hae]
  refine (eLpNorm_le_of_ae_bound (C := ∑' k : ℤ, ‖c k‖)
      (continuous_tsum_fourier hsum).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)).trans ?_
  · refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
    · exact hsum_norm.congr fun k ↦ by
        rw [norm_mul, show ‖fourier (T := T) k x‖ = 1 from Circle.norm_coe _, mul_one]
    · rw [norm_mul, show ‖fourier (T := T) k x‖ = 1 from Circle.norm_coe _, mul_one]
  · simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_norm]
    exact le_of_eq (tsum_congr fun k ↦ ofReal_norm (c k))

/-- **Synthesis Hausdorff–Young inequality on `AddCircle T` (`L²` isometry form).** For Hölder
conjugate exponents `p', p : ℝ≥0∞` with `2 ≤ p` and every `c ∈ ℓ²(ℤ, ℂ)`, the synthesized
function `(fourierBasis (T := T)).repr.symm c` satisfies
`‖(fourierBasis (T := T)).repr.symm c‖_{L^p(haarAddCircle)} ≤ ‖c‖_{ℓ^{p'}(ℤ)}`. -/
theorem eLpNorm_fourierBasis_repr_symm_le {p' p : ℝ≥0∞} [p'.HolderConjugate p] (hp : 2 ≤ p)
    (c : lp (fun _ : ℤ ↦ ℂ) 2) :
    eLpNorm ((fourierBasis (T := T)).repr.symm c) p (haarAddCircle (T := T)) ≤
      eLpNorm (⇑c) p' Measure.count := by
  have hc₂ : MemLp (⇑c) 2 Measure.count := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, lp.eLpNorm_count (E := ℂ)]
    exact eNorm_lt_top
  let C := hc₂.toLp (⇑c)
  have hC_eq : (C : ℤ → ℂ) = ⇑c := funext (Measure.ae_count_iff.mp hc₂.coeFn_toLp)
  have hsym : fourierSynthesisL2 (T := T) C = (fourierBasis (T := T)).repr.symm c := by
    rw [fourierSynthesisL2_apply]
    congr 1
    ext k
    exact congrFun hC_eq k
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (fourierSynthesisL2 (T := T)) eLpNorm_fourierSynthesisL2_top_le norm_fourierSynthesisL2_le
    (p := p') hp C
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul, hsym, hC_eq] at hRT
  exact hRT

/-- For real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞` and `c : ℤ → ℂ` with
`Summable (fun k ↦ ‖c k‖ ^ p')`, we have `c ∈ ℓ²(ℤ)` and the `L²` Fourier synthesis of `c` belongs
to `L^p(haarAddCircle)`. -/
theorem memLp_fourierBasis_repr_symm {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ p') :
    ∃ hc₂ : Memℓp c 2,
      MemLp ((fourierBasis (T := T)).repr.symm ⟨c, hc₂⟩) (ENNReal.ofReal p)
        (haarAddCircle (T := T)) := by
  let _ : (ENNReal.ofReal p').HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq
  have hp'_le_two : p' ≤ 2 := le_two_of_holderConjugate_real hpq hp
  have hmem_p' : Memℓp c (ENNReal.ofReal p') :=
    (memℓp_gen_iff (by simpa [ENNReal.toReal_ofReal hpq.pos.le] using hpq.pos)).mpr
      (by simpa [ENNReal.toReal_ofReal hpq.pos.le] using hc)
  have hc₂ : Memℓp c 2 :=
    hmem_p'.of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hp'_le_two)
  refine ⟨hc₂, (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne').mpr ?_⟩
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hlt : eLpNorm c (ENNReal.ofReal p') Measure.count < ∞ :=
    (memℓp_iff_eLpNorm_count_lt_top (ENNReal.ofReal_pos.mpr hpq.pos).ne').mp hmem_p'
  exact (eLpNorm_fourierBasis_repr_symm_le (p' := ENNReal.ofReal p') hp2 ⟨c, hc₂⟩).trans_lt hlt

/-- **Synthesis Hausdorff–Young inequality for summable Fourier series on `AddCircle T`.** For
real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞` and any summable sequence `c : ℤ → ℂ`,
`‖x ↦ ∑' k : ℤ, c k * fourier k x‖_{L^p(haarAddCircle)} ≤ (∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')`. -/
theorem eLpNorm_tsum_fourier_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    {c : ℤ → ℂ} (hc : Summable c) :
    eLpNorm (fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) (ENNReal.ofReal p)
      (haarAddCircle (T := T)) ≤ ENNReal.ofReal ((∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')) := by
  let _ : (ENNReal.ofReal p').HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq
  have hc₂ : Memℓp c 2 := memℓp_of_summable hc one_le_two
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p' := by
    simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hmem_p' : Memℓp c (ENNReal.ofReal p') := memℓp_of_summable hc hp1'
  have hsumm_p' : Summable fun k : ℤ ↦ ‖c k‖ ^ p' := by
    have h := (memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hpq.pos.le]; exact hpq.pos)).mp hmem_p'
    simpa [ENNReal.toReal_ofReal hpq.pos.le] using h
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hae : ((fourierBasis (T := T)).repr.symm ⟨c, hc₂⟩ : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
    fourierBasis_repr_symm_ae_eq_tsum (T := T) (c := ⟨c, hc₂⟩) hc
  rw [← eLpNorm_congr_ae hae]
  refine (eLpNorm_fourierBasis_repr_symm_le (p' := ENNReal.ofReal p') hp2 ⟨c, hc₂⟩).trans_eq ?_
  change eLpNorm c (ENNReal.ofReal p') Measure.count = _
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  rw [eLpNorm_count_eq_tsum hp'0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_nonneg.mpr hpq.pos.le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm_p']
  congr 1
  exact tsum_congr fun k ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le]

/-- **Synthesis Hausdorff–Young inequality for finite trigonometric sums on `AddCircle T`.** For
real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞`, any finite frequency set `s : Finset ℤ`, and
any coefficients `c : ℤ → ℂ`,
`‖x ↦ ∑ k ∈ s, c k * fourier k x‖_{L^p(haarAddCircle)} ≤ (∑ k ∈ s, ‖c k‖ ^ p') ^ (1 / p')`. -/
theorem eLpNorm_sum_fourier_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    eLpNorm (fun x : AddCircle T ↦ ∑ k ∈ s, c k * fourier (T := T) k x) (ENNReal.ofReal p)
      (haarAddCircle (T := T)) ≤ ENNReal.ofReal ((∑ k ∈ s, ‖c k‖ ^ p') ^ (1 / p')) := by
  classical
  let c' : ℤ → ℂ := fun k ↦ if k ∈ s then c k else 0
  have hc'_zero : ∀ k ∉ s, c' k = 0 := fun k hk ↦
    ite_eq_right_iff.mpr fun hks ↦ False.elim (hk hks)
  have hc' : Summable c' := summable_of_ne_finset_zero hc'_zero
  have hfn : (fun x : AddCircle T ↦ ∑ k ∈ s, c k * fourier (T := T) k x) =
      fun x : AddCircle T ↦ ∑' k : ℤ, c' k * fourier (T := T) k x := by
    funext x
    rw [tsum_eq_sum fun k hk ↦ by rw [hc'_zero k hk, zero_mul]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  have hsum_rhs : ∑' k : ℤ, ‖c' k‖ ^ p' = ∑ k ∈ s, ‖c k‖ ^ p' := by
    rw [tsum_eq_sum fun k hk ↦ by rw [hc'_zero k hk, norm_zero, Real.zero_rpow hpq.pos.ne']]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  rw [hfn, ← hsum_rhs]
  exact eLpNorm_tsum_fourier_le hpq hp hc'

end Synthesis

/-! ### 7. Real-Interval Transfers on `(a, a + T)` and `(-π, π)` -/

section RealInterval

/-- For any period `T > 0`, interval basepoint `a : ℝ`, exponent `p : ℝ≥0∞`, and summable
coefficients `c : ℤ → ℂ`, the lifted Fourier series `θ ↦ ∑' k : ℤ, c k * fourier k θ` belongs to
`L^p` on `Set.Ioo a (a + T)` with respect to Lebesgue measure. -/
theorem memLp_tsum_exp_Ioo (a : ℝ) {c : ℤ → ℂ} (hc : Summable c) (p : ℝ≥0∞) :
    MemLp (fun θ : ℝ ↦ ∑' k : ℤ, c k * fourier (T := T) k (θ : AddCircle T)) p
      (volume.restrict (Ioo a (a + T))) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hmem_vol : MemLp (fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) p volume :=
    (memLp_haarAddCircle_iff (T := T)).mp (memLp_tsum_fourier hc p)
  exact hmem_vol.comp_measurePreserving (AddCircle.measurePreserving_mk T a)

/-- **Synthesis Hausdorff–Young inequality on `(a, a + T)`.** For real Hölder conjugate exponents
`1 < p' ≤ 2 ≤ p < ∞`, period `T > 0`, `a : ℝ`, and summable `c : ℤ → ℂ`,
`‖θ ↦ ∑' k : ℤ, c k * fourier k θ‖_{L^p(Ioo a (a + T))} ≤ T ^ (1 / p) * ‖c‖_{ℓ^{p'}(ℤ)}`. -/
theorem eLpNorm_tsum_exp_Ioo_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    (a : ℝ) {c : ℤ → ℂ} (hc : Summable c) :
    eLpNorm (fun θ : ℝ ↦ ∑' k : ℤ, c k * fourier (T := T) k (θ : AddCircle T))
      (ENNReal.ofReal p) (volume.restrict (Ioo a (a + T))) ≤
      ENNReal.ofReal (T ^ (1 / p) * (∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')) := by
  have hg_cont : Continuous fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x :=
    continuous_tsum_fourier hc
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hcomp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    hg_cont.aestronglyMeasurable (AddCircle.measurePreserving_mk T a)
  change eLpNorm ((fun x : AddCircle T ↦ ∑' k : ℤ, c k * fourier (T := T) k x) ∘
    ((↑) : ℝ → AddCircle T)) (ENNReal.ofReal p) (volume.restrict (Ioc a (a + T))) ≤ _
  rw [hcomp, AddCircle.volume_eq_smul_haarAddCircle,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hT.out).ne', smul_eq_mul,
    ENNReal.ofReal_mul (Real.rpow_nonneg hT.out.le _)]
  have hexp : (1 / ENNReal.ofReal p).toReal = 1 / p := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpq.symm.pos.le, one_div]
  rw [hexp, ← ENNReal.ofReal_rpow_of_pos hT.out]
  have hhy := eLpNorm_tsum_fourier_le (T := T) hpq hp hc
  gcongr

omit hT in
private theorem fourier_two_pi_coe_apply (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

omit hT in
/-- For summable `c : ℤ → ℂ` and any `p : ℝ≥0∞`, the `2π`-periodic exponential series
`θ ↦ ∑' k : ℤ, c k * Complex.exp (k * θ * I)` belongs to `L^p((-π, π))`. -/
theorem memLp_tsum_cexp_Ioo_neg_pi_pi {c : ℤ → ℂ} (hc : Summable c) (p : ℝ≥0∞) :
    MemLp (fun θ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) p
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h := memLp_tsum_exp_Ioo (T := 2 * Real.pi) (-Real.pi) hc p
  have hIoo : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hIoo] at h
  exact h.ae_eq (ae_of_all _ fun θ ↦ tsum_congr fun k ↦ by rw [fourier_two_pi_coe_apply])

omit hT in
/-- **Synthesis Hausdorff–Young inequality for `2π`-periodic exponential series on `(-π, π)`.**
For real Hölder conjugate exponents `1 < p' ≤ 2 ≤ p < ∞` and summable `c : ℤ → ℂ`,
`‖θ ↦ ∑' k : ℤ, c k * exp(k θ i)‖_{L^p((-π, π))} ≤ (2π) ^ (1 / p) * ‖c‖_{ℓ^{p'}(ℤ)}`. -/
theorem eLpNorm_tsum_cexp_Ioo_neg_pi_pi_le {p' p : ℝ} (hpq : p'.HolderConjugate p) (hp : 2 ≤ p)
    {c : ℤ → ℂ} (hc : Summable c) :
    eLpNorm (fun θ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      (ENNReal.ofReal p) (volume.restrict (Ioo (-Real.pi) Real.pi)) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p) * (∑' k : ℤ, ‖c k‖ ^ p') ^ (1 / p')) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h := eLpNorm_tsum_exp_Ioo_le (T := 2 * Real.pi) hpq hp (-Real.pi) hc
  have hIoo : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hIoo] at h
  have hfn : (fun θ : ℝ ↦ ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      fun θ : ℝ ↦ ∑' k : ℤ, c k * fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) :=
    funext fun θ ↦ tsum_congr fun k ↦ by rw [fourier_two_pi_coe_apply]
  rwa [hfn]

end RealInterval

/-! ### 8. Concrete Equality, Sharpness, and `p = 1` vs `p = 2` Witnesses -/

section Witnesses

private theorem eLpNorm_single_one_count {q : ℝ≥0∞} (hq : q ≠ 0) (n : ℤ) :
    eLpNorm (Pi.single n (1 : ℂ) : ℤ → ℂ) q Measure.count = 1 := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_count_top]
    refine le_antisymm (iSup_le fun k ↦ by rcases eq_or_ne k n with rfl | hkn <;> simp [*]) ?_
    exact le_iSup_of_le n (by simp)
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    rw [eLpNorm_count_eq_tsum hq hq_top,
      tsum_eq_single n fun k hkn ↦ by simp [Pi.single_eq_of_ne hkn, ENNReal.zero_rpow_of_pos hqpos]]
    simp

/-- Every Fourier monomial `fourier n` has unit `L^q(haarAddCircle)` norm for `q ≠ 0`. -/
theorem eLpNorm_fourier_eq_one {q : ℝ≥0∞} (hq : q ≠ 0) (n : ℤ) :
    eLpNorm (fourier (T := T) n) q (haarAddCircle (T := T)) = 1 := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top (fourier n).continuous.aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    simp
  · have hnorm : ∀ᵐ θ ∂haarAddCircle (T := T), ‖fourier n θ‖ = ‖(1 : ℂ)‖ :=
      ae_of_all _ fun θ ↦ by rw [fourier_apply, Circle.norm_coe, norm_one]
    rw [eLpNorm_congr_norm_ae (fourier n).continuous.aestronglyMeasurable
      aestronglyMeasurable_const hnorm, eLpNorm_const' (1 : ℂ) hq hq_top]
    simp [measure_univ]

/-- **General nonzero-exponent sharpness witness on `fourier n`:** every pure Fourier character
`fourier n` attains exact equality
`‖fourierCoeff (fourier n)‖_{ℓ^q(ℤ)} = ‖fourier n‖_{L^p(haarAddCircle)} = 1` for all nonzero
exponents `p, q : ℝ≥0∞`. -/
theorem eLpNorm_fourierCoeff_fourier_eq_of_ne_zero {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (n : ℤ) :
    eLpNorm (fourierCoeff (T := T) (fourier n)) q Measure.count =
        eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) ∧
      eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) = 1 := by
  rw [fourierCoeff_fourier, eLpNorm_single_one_count hq0 n, eLpNorm_fourier_eq_one hp0 n]
  exact ⟨rfl, rfl⟩

/-- **Sharpness witness on `fourier n`:** for every `1 ≤ p ≤ 2` and every frequency `n : ℤ`,
`fourier n` achieves exact equality `1 = 1` in `AddCircle.eLpNorm_fourierCoeff_le`. -/
theorem eLpNorm_fourierCoeff_fourier_eq {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (n : ℤ) :
    eLpNorm (fourierCoeff (T := T) (fourier n)) p.conjExponent Measure.count =
        eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) ∧
      eLpNorm (fourier (T := T) n) p (haarAddCircle (T := T)) = 1 :=
  eLpNorm_fourierCoeff_fourier_eq_of_ne_zero
    (zero_lt_one.trans_le hp₁).ne' (zero_lt_one.trans_le le_self_add).ne' n

/-- **Sharpness of the synthesis Hausdorff–Young inequality:** for Hölder conjugate real exponents
`1 < p' ≤ 2 ≤ p < ∞` and any frequency `n : ℤ`, the single-mode sequence `c = Pi.single n 1`
attains exact equality in `AddCircle.eLpNorm_tsum_fourier_le`, with both sides equal to `1`. -/
theorem eLpNorm_tsum_fourier_single_eq {p' p : ℝ} (hpq : p'.HolderConjugate p) (n : ℤ) :
    eLpNorm (fun x : AddCircle T ↦
        ∑' k : ℤ, (Pi.single n (1 : ℂ) : ℤ → ℂ) k * fourier (T := T) k x)
      (ENNReal.ofReal p) (haarAddCircle (T := T)) =
      ENNReal.ofReal ((∑' k : ℤ, ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ p') ^ (1 / p')) ∧
      ENNReal.ofReal ((∑' k : ℤ, ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ p') ^ (1 / p')) = 1 := by
  have hfn : (fun x : AddCircle T ↦
      ∑' k : ℤ, (Pi.single n (1 : ℂ) : ℤ → ℂ) k * fourier (T := T) k x) =
      fourier (T := T) n := by
    funext x
    rw [tsum_eq_single n fun k hk ↦ by simp [hk], Pi.single_eq_same, one_mul]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
  have hLHS : eLpNorm (fourier (T := T) n) (ENNReal.ofReal p) (haarAddCircle (T := T)) = 1 :=
    eLpNorm_fourier_eq_one hp0 n
  have hRHS : ENNReal.ofReal ((∑' k : ℤ,
      ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ p') ^ (1 / p')) = 1 := by
    rw [tsum_eq_single n fun k hk ↦ by simp [hk, Real.zero_rpow hpq.pos.ne']]
    simp
  rw [hfn]
  exact ⟨hLHS.trans hRHS.symm, hRHS⟩

/-- **Sharpness series witness on `fourier n`:** for every real conjugate pair `p.HolderConjugate q`
with `p ≤ 2`, `fourier n` achieves equality `1 = 1` in `AddCircle.tsum_norm_fourierCoeff_rpow_le`.
-/
theorem tsum_norm_fourierCoeff_fourier_rpow_eq {p q : ℝ} (hpq : p.HolderConjugate q) (n : ℤ) :
    ∑' k : ℤ, ‖fourierCoeff (T := T) (fourier n) k‖ ^ q =
        (∫ θ : AddCircle T, ‖fourier (T := T) n θ‖ ^ p ∂haarAddCircle) ^ (q / p) ∧
      (∫ θ : AddCircle T, ‖fourier (T := T) n θ‖ ^ p ∂haarAddCircle) ^ (q / p) = 1 := by
  rw [fourierCoeff_fourier]
  have hL : ∑' k : ℤ, ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) k‖ ^ q = 1 := by
    rw [tsum_eq_single n]
    · simp
    · intro k hkn
      simp [Pi.single_eq_of_ne hkn, Real.zero_rpow hpq.symm.pos.ne']
  have hR : (∫ θ : AddCircle T, ‖fourier (T := T) n θ‖ ^ p ∂haarAddCircle) ^ (q / p) = 1 := by
    have hint : ∫ θ : AddCircle T, ‖fourier (T := T) n θ‖ ^ p ∂haarAddCircle = 1 := by
      simp_rw [fourier_apply, Circle.norm_coe, Real.one_rpow]
      simp [measureReal_def]
    rw [hint, Real.one_rpow]
  exact ⟨hL.trans hR.symm, hR⟩

/-- **Sharpness witness on the constant function `1`:** for every `1 ≤ p ≤ 2`, `fun _ ↦ (1 : ℂ)`
achieves equality `1 = 1` in `AddCircle.eLpNorm_fourierCoeff_le`. -/
theorem eLpNorm_fourierCoeff_const_one_eq {p : ℝ≥0∞} (hp₁ : 1 ≤ p) :
    eLpNorm (fourierCoeff (T := T) (fun _ : AddCircle T ↦ (1 : ℂ))) p.conjExponent Measure.count =
        eLpNorm (fun _ : AddCircle T ↦ (1 : ℂ)) p (haarAddCircle (T := T)) ∧
      eLpNorm (fun _ : AddCircle T ↦ (1 : ℂ)) p (haarAddCircle (T := T)) = 1 := by
  have h0 : (fun _ : AddCircle T ↦ (1 : ℂ)) = ⇑(fourier (T := T) 0) := by
    ext θ; simp
  simpa only [h0] using eLpNorm_fourierCoeff_fourier_eq (T := T) hp₁ 0

/-- Exact Fourier coefficients of `θ ↦ 1 + fourier 1 θ`. -/
theorem fourierCoeff_one_add_fourier_one (n : ℤ) :
    fourierCoeff (T := T) (fun θ : AddCircle T ↦ (1 : ℂ) + fourier 1 θ) n =
      (if n = 0 then (1 : ℂ) else 0) + (if n = 1 then (1 : ℂ) else 0) := by
  have hf0 : Integrable (fun θ : AddCircle T ↦ fourier (T := T) 0 θ) haarAddCircle :=
    (fourier 0).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf1 : Integrable (fun θ : AddCircle T ↦ fourier (T := T) 1 θ) haarAddCircle :=
    (fourier 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf : (fun θ : AddCircle T ↦ (1 : ℂ) + fourier 1 θ) =
      (fun θ : AddCircle T ↦ fourier (T := T) 0 θ) + fun θ ↦ fourier (T := T) 1 θ := by
    ext θ; simp
  rw [hf, congrFun (fourierCoeff_add hf0 hf1) n, fourierCoeff_fourier, fourierCoeff_fourier]
  simp [Pi.single_apply]

/-- **`p = 1` vs `p = 2` separation witness on `θ ↦ 1 + fourier 1 θ`:**
1. At `p = 1` (`p' = ∞`), Hausdorff–Young is strict: `‖f̂‖_{ℓ^∞} = 1 < ‖f‖_{L¹}`.
2. At `p = 2` (`p' = 2`), Parseval gives exact equality: `‖f̂‖_{ℓ²} = ‖f‖_{L²} = √2`.
3. Comparing the dual coefficient norms gives `‖f̂‖_{ℓ^∞} = 1 < √2 = ‖f̂‖_{ℓ²}`. -/
theorem witness_p1_vs_p2 :
    let f : AddCircle T → ℂ := fun θ ↦ (1 : ℂ) + fourier 1 θ
    eLpNorm (fourierCoeff (T := T) f) (1 : ℝ≥0∞).conjExponent Measure.count = 1 ∧
    eLpNorm (fourierCoeff (T := T) f) (1 : ℝ≥0∞).conjExponent Measure.count <
      eLpNorm f 1 (haarAddCircle (T := T)) ∧
    eLpNorm (fourierCoeff (T := T) f) (2 : ℝ≥0∞).conjExponent Measure.count =
      eLpNorm f 2 (haarAddCircle (T := T)) ∧
    eLpNorm f 2 (haarAddCircle (T := T)) = ENNReal.ofReal (Real.sqrt 2) ∧
    eLpNorm (fourierCoeff (T := T) f) (1 : ℝ≥0∞).conjExponent Measure.count <
      eLpNorm (fourierCoeff (T := T) f) (2 : ℝ≥0∞).conjExponent Measure.count := by
  intro f
  have h1c : (1 : ℝ≥0∞).conjExponent = ∞ := ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
  have h2c : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
  have hcoeff : ∀ n : ℤ, fourierCoeff (T := T) f n =
      (if n = 0 then (1 : ℂ) else 0) + (if n = 1 then (1 : ℂ) else 0) :=
    fourierCoeff_one_add_fourier_one
  have htop : eLpNorm (fourierCoeff (T := T) f) ∞ Measure.count = 1 := by
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable, eLpNormEssSup_count]
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · rw [hcoeff n]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rcases eq_or_ne n 1 with rfl | hn1 <;> simp [*]
    · have h0 : ‖fourierCoeff (T := T) f 0‖ₑ = 1 := by simp [hcoeff 0]
      exact h0.symm.trans_le
        (le_ciSup (f := fun n : ℤ ↦ ‖fourierCoeff (T := T) f n‖ₑ) (OrderTop.bddAbove _) 0)
  have hsq : ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ 2 = 2 := by
    have hfin : ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ 2 =
        ∑ n ∈ ({0, 1} : Finset ℤ), ‖fourierCoeff (T := T) f n‖ ^ 2 := by
      refine tsum_eq_sum fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hcoeff n, hn.1, hn.2]
    rw [hfin, Finset.sum_pair (by norm_num), hcoeff 0, hcoeff 1]
    norm_num
  have h2_coeff :
      eLpNorm (fourierCoeff (T := T) f) 2 Measure.count = ENNReal.ofReal (Real.sqrt 2) := by
    have hm : AEStronglyMeasurable (fourierCoeff (T := T) f) Measure.count :=
      (measurable_of_countable _).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm, eLpNorm',
      ENNReal.toReal_ofNat, lintegral_count]
    have hsumm : Summable fun n : ℤ ↦ ‖fourierCoeff (T := T) f n‖ ^ 2 := by
      refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hcoeff n, hn.1, hn.2]
    have hesum : ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ₑ ^ (2 : ℝ) = ENNReal.ofReal 2 := by
      have htsum : ∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∑' n : ℤ, ‖fourierCoeff (T := T) f n‖ ^ 2) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
        exact tsum_congr fun n ↦ by
          rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [htsum, hsq]
    rw [hesum, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  have hf_cont : Continuous f := continuous_const.add (fourier 1).continuous
  have hf_two : eLpNorm f 2 (haarAddCircle (T := T)) = ENNReal.ofReal (Real.sqrt 2) := by
    have hf2 : MemLp f 2 (haarAddCircle (T := T)) :=
      (hf_cont.memLp_top_of_hasCompactSupport (.of_compactSpace _) haarAddCircle).mono_exponent
        le_top
    rw [← hf2.eLpNorm_fourierCoeff_two_eq, h2_coeff]
  have h_one_lt : 1 < eLpNorm f 1 (haarAddCircle (T := T)) := by
    have hf1 : Integrable f haarAddCircle :=
      hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [eLpNorm_one_eq_lintegral_eNorm hf1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf1, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff (integral_pos_of_integrable_nonneg_ne_zero hf_cont.norm hf1.norm
        (fun θ ↦ norm_nonneg _) (x := (0 : AddCircle T)) (by simp [f])).gt]
    let g : AddCircle T → ℝ := fun θ ↦ ‖f θ‖ - ((1 : ℂ) + fourier (-1) θ).re
    have hg_cont : Continuous g :=
      hf_cont.norm.sub (Complex.continuous_re.comp (continuous_const.add (fourier (-1)).continuous))
    have hg_int : Integrable g haarAddCircle :=
      hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg_nn : 0 ≤ g := fun θ ↦ by
      change 0 ≤ ‖f θ‖ - ((1 : ℂ) + fourier (-1) θ).re
      have hmul : ‖f θ‖ = ‖(1 : ℂ) + fourier (-1) θ‖ := by
        calc ‖f θ‖ = ‖fourier (-1) θ‖ * ‖f θ‖ := by rw [fourier_apply, Circle.norm_coe, one_mul]
          _ = ‖fourier (-1) θ * f θ‖ := (norm_mul _ _).symm
          _ = ‖fourier (-1) θ + 1‖ := by
              congr 1
              simp only [f, mul_add, mul_one, ← fourier_add, neg_add_cancel, fourier_zero]
          _ = ‖(1 : ℂ) + fourier (-1) θ‖ := by rw [add_comm]
      rw [hmul]
      exact sub_nonneg.mpr (Complex.re_le_norm _)
    have hθ0 : g ((T / 4 : ℝ) : AddCircle T) ≠ 0 := by
      have harg : 2 * Real.pi * (T / 4) / T = Real.pi / 2 := by
        have hT0 : T ≠ 0 := hT.out.ne'
        field_simp
        ring
      have hval : fourier (-1) (((T / 4 : ℝ) : AddCircle T)) = -Complex.I := by
        rw [TauCeti.fourier_neg_coe_apply_eq_cos_sub_sin 1 (T / 4), Int.cast_one, mul_one, harg,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hfval : f (((T / 4 : ℝ) : AddCircle T)) = 1 + Complex.I := by
        have hval1 : fourier 1 (((T / 4 : ℝ) : AddCircle T)) = Complex.I := by
          rw [TauCeti.fourier_coe_apply_eq_cos_add_sin 1 (T / 4), Int.cast_one, mul_one, harg,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp
        dsimp only [f]
        rw [hval1]
      have hnorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, show (1 : ℂ) + Complex.I = ((1 : ℝ) : ℂ) + (1 : ℝ) * Complex.I by
          norm_num, Complex.normSq_add_mul_I]
        norm_num
      have hre : ((1 : ℂ) + (-Complex.I)).re = 1 := by simp
      dsimp only [g]
      rw [hfval, hval, hnorm, hre]
      intro hzero
      have hsqrt : Real.sqrt 2 = 1 := sub_eq_zero.mp hzero
      have hsq2 : (Real.sqrt 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsqrt
      norm_num at hsq2
    have hpos : 0 < ∫ θ : AddCircle T, g θ ∂haarAddCircle :=
      integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nn hθ0
    have hre_cont : Continuous fun θ : AddCircle T ↦ ((1 : ℂ) + fourier (-1) θ).re :=
      Complex.continuous_re.comp (continuous_const.add (fourier (-1)).continuous)
    have hre_int : ∫ θ : AddCircle T, ((1 : ℂ) + fourier (-1) θ).re ∂haarAddCircle = 1 := by
      have hint_c : Integrable (fun θ : AddCircle T ↦ (1 : ℂ) + fourier (-1) θ) haarAddCircle :=
        (continuous_const.add (fourier (-1)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hre_comm : (∫ θ : AddCircle T, ((1 : ℂ) + fourier (-1) θ).re ∂haarAddCircle) =
          (∫ θ : AddCircle T, ((1 : ℂ) + fourier (-1) θ) ∂haarAddCircle).re := by
        change (∫ θ : AddCircle T, Complex.reCLM ((1 : ℂ) + fourier (-1) θ) ∂haarAddCircle) =
          Complex.reCLM (∫ θ : AddCircle T, ((1 : ℂ) + fourier (-1) θ) ∂haarAddCircle)
        exact Complex.reCLM.integral_comp_comm hint_c
      rw [hre_comm]
      have hint_add : ∫ θ : AddCircle T, ((1 : ℂ) + fourier (-1) θ) ∂haarAddCircle =
          (∫ θ : AddCircle T, (1 : ℂ) ∂haarAddCircle) +
            ∫ θ : AddCircle T, fourier (-1) θ ∂haarAddCircle :=
        integral_add (integrable_const 1)
          ((fourier (-1)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      have hfour : ∫ θ : AddCircle T, fourier (T := T) (-1) θ ∂haarAddCircle = 0 := by
        have hc := fourierCoeff_fourier (T := T) (-1)
        have hc0 := congrFun hc 0
        simpa [fourierCoeff] using hc0
      rw [hint_add, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        hfour, add_zero]
      simp
    have hsub_int : ∫ θ : AddCircle T, g θ ∂haarAddCircle =
        (∫ θ : AddCircle T, ‖f θ‖ ∂haarAddCircle) -
          ∫ θ : AddCircle T, ((1 : ℂ) + fourier (-1) θ).re ∂haarAddCircle :=
      integral_sub hf1.norm (hre_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
    linarith
  have h1_lt_sqrt2 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [h1c, h2c]
  refine ⟨htop, ?_, h2_coeff.trans hf_two.symm, hf_two, ?_⟩
  · rwa [htop]
  · rwa [htop, h2_coeff]

end Witnesses

end AddCircle
