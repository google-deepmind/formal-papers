module

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Cosine Gagliardo Normalization, Schwartz Fractional Laplacian Bridge, and Lipschitz Composition

This module extends the Fourier--Gagliardo, exterior Dirichlet, and pointwise fractional Laplacian
frameworks (`PaperLib.Analysis.FractionalSobolev.Gagliardo`,
`PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet`,
`PaperLib.Analysis.FractionalSobolev.FractionalLaplacian`) for `PaperLib.RealFracSobolev E s`
with:

1. **Cosine normalization constant and polarized Bochner Gagliardo identities**:
   for a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`
   and `0 < s < 1`, `cosineGagliardoConst E s` satisfies
   `cosineGagliardoConst E s = (∫ ξ : E, (1 - Real.cos ⟪ξ, e⟫_ℝ) / ‖ξ‖ ^ (N + 2 * s))⁻¹`
   for every unit vector `e : E`, evaluates on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with `ξ 0`,
   is strictly positive, and bridges both to `gagliardoConst E s` via
   `cosineGagliardoConst E s = 2 * (gagliardoConst E s).toReal⁻¹` and to
   `MeasureTheory.fractionalKernelConst N (2 * s)`. Combining with
   `integral_gagliardo_sq_eq` and `integral_gagliardo_mul_eq` from `ExteriorDirichlet` yields
   `u.fracDirichletForm v =`
   `(cosineGagliardoConst E s / 2) *`
   `∫ p, (u p.1 - u p.2) * (v p.1 - v p.2) / ‖p.1 - p.2‖ ^ (N + 2 * s)`.
2. **Schwartz embedding and integration by parts for `fracLaplacianPointwise`**:
   `ofSchwartz` embeds `𝓢(E, ℝ)` into `RealFracSobolev E s`, `fracLaplacianPointwise` from
   `FractionalLaplacian` agrees with the `-(cosineGagliardoConst E s / 2)` normalization, and
   `∫ x, fracLaplacianPointwise s φ x * ψ x = (ofSchwartz φ).fracDirichletForm (ofSchwartz ψ)` for
   all `φ ψ : 𝓢(E, ℝ)`.
3. **Lipschitz superposition**:
   for any `K`-Lipschitz `Φ : ℝ → ℝ` with `Φ 0 = 0`, `u.compLipschitz ...` belongs to
   `RealFracSobolev E s` and contracts the squared fractional seminorm by at most `K ^ 2`.

## Main declarations

* `TauCeti.RealFracSobolev.cosineGagliardoConst`,
  `TauCeti.RealFracSobolev.cosineGagliardoConst_def`,
  `TauCeti.RealFracSobolev.cosineGagliardoConst_eq`,
  `TauCeti.RealFracSobolev.cosineGagliardoConst_eq_two_mul_inv_gagliardoConst`,
  `TauCeti.RealFracSobolev.cosineGagliardoConst_eq_fractionalKernelConst`,
  `TauCeti.RealFracSobolev.cosineGagliardoConst_pos`,
  `TauCeti.RealFracSobolev.cosineGagliardoConst_euclidean`:
  cosine normalization constant, positivity, Euclidean coordinate evaluation, and bridges to
  `gagliardoConst` and `MeasureTheory.fractionalKernelConst`.
* `TauCeti.RealFracSobolev.fracSeminormSq_eq_cosineGagliardoConst_mul_integral`,
  `TauCeti.RealFracSobolev.fracDirichletForm_eq_cosineGagliardoConst_mul_integral`:
  diagonal and polarized Bochner Gagliardo integral identities on `E × E` with cosine constant.
* `TauCeti.RealFracSobolev.ofSchwartz`, `TauCeti.RealFracSobolev.ofSchwartz_toLp_ae`,
  `TauCeti.RealFracSobolev.ofSchwartz_zero`,
  `TauCeti.RealFracSobolev.fracLaplacianPointwise_eq_cosineGagliardoConst`,
  `TauCeti.RealFracSobolev.integral_fracLaplacianPointwise_schwartz_mul_eq`:
  Schwartz embedding, cosine normalization bridge for `fracLaplacianPointwise`, and Schwartz
  integration by parts.
* `TauCeti.RealFracSobolev.compLipschitz`, `TauCeti.RealFracSobolev.compLipschitz_toLp_ae`,
  `TauCeti.RealFracSobolev.compLipschitz_zero`,
  `TauCeti.RealFracSobolev.fracSeminormSq_compLipschitz_le`:
  Lipschitz composition in `RealFracSobolev E s`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section CosineNormalization

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_unit_vec [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_isometry_unit {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R e₁ = e₂ :=
  ⟨(ℝ ∙ (e₁ - e₂))ᗮ.reflection, Submodule.reflection_sub (h1.trans h2.symm)⟩

private theorem one_sub_cos_eq_two_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- Cosine kernel integral along a direction `e` equals `(gagliardoConst E s).toReal / 2`
for `0 < s < 1` and `‖e‖ = 1`. -/
private theorem integral_one_sub_cos_div_norm_rpow [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {e : E} (he : ‖e‖ = 1) :
    Integrable (fun ξ : E ↦
        (1 - Real.cos ⟪ξ, e⟫_ℝ) / ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume ∧
      (∫ ξ : E, (1 - Real.cos ⟪ξ, e⟫_ℝ) / ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
        (gagliardoConst E s).toReal / 2 := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := 2 * π
  have hc : 0 < c := by positivity
  have hgag := gagliardoConst_eq (E := E) (s := s) he
  have hgag_ne_top : gagliardoConst E s ≠ ⊤ := gagliardoConst_ne_top hs₀ hs₁
  set f : E → ℝ := fun ξ ↦ (1 - Real.cos ⟪ξ, e⟫_ℝ) / ‖ξ‖ ^ (N + 2 * s)
  have hf_nn : ∀ ξ : E, 0 ≤ f ξ := fun ξ ↦ by
    dsimp only [f]
    rw [one_sub_cos_eq_two_sin_sq]
    positivity
  have hf_meas : Measurable f := by fun_prop
  have hlint : (∫⁻ ξ : E, ENNReal.ofReal (f ξ)) = gagliardoConst E s / 2 := by
    have hmap := Measure.map_addHaar_smul (volume : Measure E) hc.ne'
    have hchg : (∫⁻ h : E, ENNReal.ofReal (f (c • h))) =
        ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹) * ∫⁻ ξ : E, ENNReal.ofReal (f ξ) := by
      have hl := lintegral_map (hf_meas.ennreal_ofReal) (measurable_const_smul c)
        (μ := (volume : Measure E))
      rw [hmap, lintegral_smul_measure, abs_of_pos (inv_pos.mpr (pow_pos hc _))] at hl
      exact hl.symm
    have hpt : ∀ h : E, ENNReal.ofReal (f (c • h)) =
        ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹ * c ^ (-(2 * s)) / 2) *
          (‖h‖ₑ ^ (-(N + 2 * s)) * ENNReal.ofReal (4 * Real.sin (π * ⟪h, e⟫_ℝ) ^ 2)) := fun h ↦ by
      by_cases h0 : h = 0
      · subst h0; simp [f]
      · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
        have h1 : f (c • h) =
            ((c ^ Module.finrank ℝ E)⁻¹ * c ^ (-(2 * s)) / 2) *
              (‖h‖ ^ (-(N + 2 * s)) * (4 * Real.sin (π * ⟪h, e⟫_ℝ) ^ 2)) := by
          simp only [f, inner_smul_left, conj_trivial, one_sub_cos_eq_two_sin_sq,
            norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le hnp.le,
            show c * ⟪h, e⟫_ℝ / 2 = π * ⟪h, e⟫_ℝ by simp [c]; ring]
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hc.le, ← Real.rpow_neg hnp.le,
            show -(N + 2 * s) = -N + -(2 * s) by ring, Real.rpow_add hc,
            Real.rpow_neg hc.le, Real.rpow_natCast]
          ring
        rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnp]
    simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchg
    have hsplit : ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹ * c ^ (-(2 * s)) / 2) =
        ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹) *
          (ENNReal.ofReal (c ^ (-(2 * s))) * ENNReal.ofReal ((2 : ℝ)⁻¹)) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        mul_assoc]
    rw [hsplit, mul_assoc] at hchg
    have hne0 : ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hc _))).ne'
    have hcancel := (ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hchg
    rw [← hcancel, hgag, ENNReal.div_eq_inv_mul,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
    ring
  have hfin : (∫⁻ ξ : E, ENNReal.ofReal (f ξ)) < ⊤ := by
    rw [hlint]
    exact ENNReal.div_lt_top hgag_ne_top two_ne_zero
  have hint : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)]
    exact hfin
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf_nn)
  rw [hlint] at hof
  have hto := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (integral_nonneg hf_nn), ENNReal.toReal_div,
    ENNReal.toReal_ofNat] at hto
  exact hto

variable (E) in
/-- The cosine Gagliardo normalization constant `C(E, s)` for a finite-dimensional real inner
product space `E` and order `s : ℝ`, satisfying
`cosineGagliardoConst E s = (∫ ξ : E, (1 - Real.cos ⟪ξ, e⟫_ℝ) / ‖ξ‖ ^ (dim E + 2 * s))⁻¹`
for every unit vector `e : E` when `Nontrivial E` and `0 < s < 1`. Defaults to `0` when
`Subsingleton E`. -/
def cosineGagliardoConst (s : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ e : E, ‖e‖ = 1 then
      (∫ ξ : E, (1 - Real.cos ⟪ξ, h.choose⟫_ℝ) /
        ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹
    else 0

/-- Definitional formula for `cosineGagliardoConst`. -/
theorem cosineGagliardoConst_def (s : ℝ) :
    cosineGagliardoConst E s =
      by
        classical
        exact if h : ∃ e : E, ‖e‖ = 1 then
          (∫ ξ : E, (1 - Real.cos ⟪ξ, h.choose⟫_ℝ) /
            ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹
        else 0 := by rfl

/-- Evaluation of `cosineGagliardoConst E s` along any unit vector `e : E`. -/
theorem cosineGagliardoConst_eq {s : ℝ} {e : E} (he : ‖e‖ = 1) :
    cosineGagliardoConst E s =
      (∫ ξ : E, (1 - Real.cos ⟪ξ, e⟫_ℝ) / ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ := by
  have hex : ∃ e₀ : E, ‖e₀‖ = 1 := ⟨e, he⟩
  classical
  simp only [cosineGagliardoConst_def, hex, ↓reduceDIte]
  congr 1
  obtain ⟨R, hR⟩ := exists_isometry_unit he hex.choose_spec
  have hmp : MeasurePreserving R.toMeasurableEquiv volume volume := R.measurePreserving
  rw [← hmp.integral_comp' (g := fun ξ : E ↦
    (1 - Real.cos ⟪ξ, hex.choose⟫_ℝ) / ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  change (1 - Real.cos ⟪R ξ, hex.choose⟫_ℝ) /
    ‖R ξ‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = _
  rw [R.norm_map, ← hR, R.inner_map_map]

/-- Exact bridge between `cosineGagliardoConst` and `gagliardoConst`: for `[Nontrivial E]` and
`0 < s < 1`, `cosineGagliardoConst E s = 2 * (gagliardoConst E s).toReal⁻¹`. -/
theorem cosineGagliardoConst_eq_two_mul_inv_gagliardoConst [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    cosineGagliardoConst E s = 2 * (gagliardoConst E s).toReal⁻¹ := by
  obtain ⟨e, he⟩ := exists_unit_vec (E := E)
  rw [cosineGagliardoConst_eq he, (integral_one_sub_cos_div_norm_rpow hs₀ hs₁ he).2,
    inv_div, div_eq_mul_inv]

/-- Exact bridge between `cosineGagliardoConst` and `MeasureTheory.fractionalKernelConst`:
for `[Nontrivial E]` and `0 < s < 1`,
`cosineGagliardoConst E s = MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)`. -/
theorem cosineGagliardoConst_eq_fractionalKernelConst [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    cosineGagliardoConst E s =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) := by
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  rw [cosineGagliardoConst_eq_two_mul_inv_gagliardoConst hs₀ hs₁,
    gagliardoConst_eq_two_div_fractionalKernelConst hs₀ hs₁,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- Positivity of `cosineGagliardoConst E s` for `[Nontrivial E]` and `0 < s < 1`. -/
theorem cosineGagliardoConst_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < cosineGagliardoConst E s := by
  rw [cosineGagliardoConst_eq_two_mul_inv_gagliardoConst hs₀ hs₁]
  have hpos : 0 < (gagliardoConst E s).toReal :=
    ENNReal.toReal_pos (gagliardoConst_pos (E := E) s).ne' (gagliardoConst_ne_top hs₀ hs₁)
  positivity

/-- Concrete coordinate evaluation of `cosineGagliardoConst` on `EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`) using the first coordinate `ξ 0`. -/
theorem cosineGagliardoConst_euclidean {d : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    cosineGagliardoConst (EuclideanSpace ℝ (Fin d)) s =
      (∫ ξ : EuclideanSpace ℝ (Fin d),
        (1 - Real.cos (ξ ⟨0, hd⟩)) / ‖ξ‖ ^ ((d : ℝ) + 2 * s))⁻¹ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  rw [cosineGagliardoConst_eq he, finrank_euclideanSpace_fin]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hinner : ⟪ξ, e⟫_ℝ = ξ ⟨0, hd⟩ := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [hinner]

/-- **Diagonal Bochner Gagliardo identity**: for `[Nontrivial E]`, `0 < s < 1`, and
`u : RealFracSobolev E s`,
`u.fracSeminormSq = (cosineGagliardoConst E s / 2) * ∫ p, (u p.1 - u p.2)² / ‖p.1 - p.2‖^{N+2s}`. -/
theorem fracSeminormSq_eq_cosineGagliardoConst_mul_integral [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    u.fracSeminormSq =
      (cosineGagliardoConst E s / 2) *
        ∫ p : E × E, (u p.1 - u p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume) := by
  have hgag_pos : 0 < (gagliardoConst E s).toReal :=
    ENNReal.toReal_pos (gagliardoConst_pos (E := E) s).ne' (gagliardoConst_ne_top hs₀ hs₁)
  rw [cosineGagliardoConst_eq_two_mul_inv_gagliardoConst hs₀ hs₁,
    show (∫ p : E × E, (u p.1 - u p.2) ^ 2 /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume)) =
      (gagliardoConst E s).toReal * u.fracSeminormSq from integral_gagliardo_sq_eq hs₀ hs₁ u]
  field_simp [hgag_pos.ne']

/-- **Polarized Bochner Gagliardo identity**: for `[Nontrivial E]`, `0 < s < 1`, and
`u v : RealFracSobolev E s`,
`u.fracDirichletForm v =`
`(cosineGagliardoConst E s / 2) * ∫ p, (u p.1 - u p.2) * (v p.1 - v p.2) / ‖p.1 - p.2‖^{N+2s}`. -/
theorem fracDirichletForm_eq_cosineGagliardoConst_mul_integral [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u v : RealFracSobolev E s) :
    u.fracDirichletForm v =
      (cosineGagliardoConst E s / 2) *
        ∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume) := by
  have hgag_pos : 0 < (gagliardoConst E s).toReal :=
    ENNReal.toReal_pos (gagliardoConst_pos (E := E) s).ne' (gagliardoConst_ne_top hs₀ hs₁)
  rw [cosineGagliardoConst_eq_two_mul_inv_gagliardoConst hs₀ hs₁,
    show (∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume)) =
      (gagliardoConst E s).toReal * u.fracDirichletForm v from
        integral_gagliardo_mul_eq hs₀ hs₁ u v]
  field_simp [hgag_pos.ne']

end CosineNormalization

section PointwiseFracLaplacian

/-- Embed a real-valued Schwartz function `φ : 𝓢(E, ℝ)` into `RealFracSobolev E s`. -/
def ofSchwartz {s : ℝ} (φ : 𝓢(E, ℝ)) : RealFracSobolev E s where
  toLp := φ.toLp 2 volume
  mem_sobolev := by
    let φℂ : 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM φ
    have hlp : Complex.ofRealCLM.compLp (φ.toLp 2 (volume : Measure E)) = φℂ.toLp 2 volume := by
      refine Lp.ext ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2 volume),
        φ.coeFn_toLp (p := 2) two_ne_zero volume, φℂ.coeFn_toLp (p := 2) two_ne_zero volume]
        with x h1 h2 h3
      rw [h1, Complex.ofRealCLM_apply, h2, h3]
      rfl
    rw [hlp, Lp.toTemperedDistribution_toLp_eq]
    exact φℂ.memSobolev

/-- The `L²` representative of `ofSchwartz φ` agrees almost everywhere with `φ`. -/
theorem ofSchwartz_toLp_ae {s : ℝ} (φ : 𝓢(E, ℝ)) :
    ((ofSchwartz (s := s) φ).toLp : E → ℝ) =ᵐ[volume] φ :=
  φ.coeFn_toLp two_ne_zero volume

@[simp]
theorem ofSchwartz_zero (s : ℝ) : ofSchwartz (0 : 𝓢(E, ℝ)) = (0 : RealFracSobolev E s) := by
  ext1
  refine Lp.ext ?_
  filter_upwards [ofSchwartz_toLp_ae (s := s) 0, Lp.coeFn_zero ℝ 2 (volume : Measure E)]
    with x h1 h2
  rw [h1, toLp_zero, h2]
  rfl

/-- Cosine normalization formula for `fracLaplacianPointwise`: for `[Nontrivial E]` and
`0 < s < 1`,
`fracLaplacianPointwise s u x =`
`-(cosineGagliardoConst E s / 2) *`
`∫ h, (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ (dim E + 2 * s)`. -/
theorem fracLaplacianPointwise_eq_cosineGagliardoConst [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s u x =
      -(cosineGagliardoConst E s / 2) *
        ∫ h : E, (u (x + h) + u (x - h) - 2 * u x) /
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  rw [fracLaplacianPointwise_def, cosineGagliardoConst_eq_fractionalKernelConst hs₀ hs₁]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Second-order symmetric difference bound for a `C²` function with bounded second Fréchet
derivative: `|u (x + y) + u (x - y) - 2 * u x| ≤ M * ‖y‖ ^ 2`. -/
private theorem abs_secondDiff_le_of_iteratedFDeriv_two_le {u : E → ℝ} {M : ℝ}
    (hu : ContDiff ℝ 2 u) (hbd : ∀ z : E, ‖iteratedFDeriv ℝ 2 u z‖ ≤ M) (x y : E) :
    |u (x + y) + u (x - y) - 2 * u x| ≤ M * ‖y‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ u (x + t • y) + u (x - t • y) - 2 * u x
  have hg_cont : ContDiff ℝ 2 g := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ x + t • y) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ x - t • y) :=
      contDiff_const.sub (contDiff_id.smul contDiff_const)
    exact ((hu.comp h1).add (hu.comp h2)).sub contDiff_const
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hderiv_g : ∀ t : ℝ, HasDerivAt g
      (fderiv ℝ u (x + t • y) y - fderiv ℝ u (x - t • y) y) t := fun t ↦ by
    have hp : HasDerivAt (fun τ : ℝ ↦ x + τ • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x
    have hm : HasDerivAt (fun τ : ℝ ↦ x - τ • y) (-y) t := by
      convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const y) using 1
      · ext τ; simp
      · simp
    have hu1 := (hu.differentiable (by decide) (x + t • y)).hasFDerivAt.comp_hasDerivAt t hp
    have hu2 := (hu.differentiable (by decide) (x - t • y)).hasFDerivAt.comp_hasDerivAt t hm
    convert (hu1.add hu2).sub (hasDerivAt_const t (2 * u x)) using 1
    · ext τ; simp [g]
    · simp [sub_eq_add_neg]
  have hderiv_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ 2 * M * ‖y‖ ^ 2 * t := fun t ht ↦ by
    rw [(hderiv_g t).deriv, Real.norm_eq_abs]
    have hdiff_f : Differentiable ℝ (fderiv ℝ u) := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ u) := by
        simpa [show (1 : ℕ∞) + 1 = 2 by rfl] using hu.fderiv_right (m := 1) le_rfl
      exact h1.differentiable (by decide)
    have hf_lip : ∀ z : E, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M := fun z ↦ by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
      exact hbd z
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ u)
      (fun z _ ↦ hdiff_f z) (fun z _ ↦ hf_lip z) convex_univ (mem_univ (x - t • y))
      (mem_univ (x + t • y))
    have hstep : ‖(fderiv ℝ u (x + t • y) - fderiv ℝ u (x - t • y)) y‖ ≤
        ‖fderiv ℝ u (x + t • y) - fderiv ℝ u (x - t • y)‖ * ‖y‖ :=
      ContinuousLinearMap.le_opNorm _ y
    have hdiff_pt : (x + t • y) - (x - t • y) = (2 * t) • y := by module
    rw [hdiff_pt, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])] at hmv
    have h1 : |fderiv ℝ u (x + t • y) y - fderiv ℝ u (x - t • y) y| ≤
        M * (2 * t * ‖y‖) * ‖y‖ := by
      simpa [sub_apply, Real.norm_eq_abs] using
        hstep.trans (mul_le_mul_of_nonneg_right hmv (norm_nonneg y))
    nlinarith
  have hle : |g 1 - g 0| ≤ M * ‖y‖ ^ 2 := by
    have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, deriv g t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hderiv_g t).deriv ▸ hderiv_g t) ?_).symm
      exact (hg_cont.continuous_deriv (by decide)).intervalIntegrable 0 1
    rw [hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, deriv g t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖deriv g t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, 2 * M * ‖y‖ ^ 2 * t :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hg_cont.continuous_deriv (by decide)).norm.intervalIntegrable 0 1)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
            (fun t ht ↦ hderiv_bound t ht)
      _ = M * ‖y‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  simpa [g, hg0] using hle

/-- Uniform integrable radial majorant for the second-difference quotient of a Schwartz map. -/
private theorem exists_integrable_secondDiff_majorant [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : 𝓢(E, ℝ)) :
    ∃ w : E → ℝ, Integrable w volume ∧
      ∀ x y : E,
        |(φ (x + y) + φ (x - y) - 2 * φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)| ≤ w y := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set M₂ : ℝ := SchwartzMap.seminorm ℝ 0 2 φ
  have hM₂ : 0 ≤ M₂ := apply_nonneg _ _
  have hbd2 : ∀ z : E, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M₂ := fun z ↦ by
    simpa [M₂] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 2 z
  set M₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  have hM₀ : 0 ≤ M₀ := apply_nonneg _ _
  have hbd0 : ∀ z : E, |φ z| ≤ M₀ := fun z ↦ by
    have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 0 z
    simpa [M₀, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  let w : E → ℝ := fun y ↦
    if ‖y‖ < 1 then M₂ * ‖y‖ ^ (-(N + 2 * s - 2))
    else (4 * M₀ * 2 ^ (N + 2 * s)) * (1 + ‖y‖) ^ (-(N + 2 * s))
  have hw_nn : ∀ y : E, 0 ≤ w y := fun y ↦ by dsimp only [w]; split_ifs <;> positivity
  have hw_int : Integrable w volume := by
    have h1_meas : Measurable (fun y : E ↦ M₂ * ‖y‖ ^ (-(N + 2 * s - 2))) :=
      measurable_const.mul (measurable_norm.pow_const _)
    have hb : IntegrableOn w (ball 0 1) volume := by
      have h1 : IntegrableOn (fun y : E ↦ M₂ * ‖y‖ ^ (-(N + 2 * s - 2))) (ball 0 1) volume :=
        integrableOn_ball_of_norm_le_rpow hd (C := M₂) (α := N + 2 * s - 2) (by linarith)
          (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (by positivity)])
          h1_meas.aestronglyMeasurable
      refine h1.congr_fun (fun y hy ↦ ?_) isOpen_ball.measurableSet
      have hy' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
      simp [w, hy']
    have hc : IntegrableOn w (ball 0 1)ᶜ volume := by
      have hdom : IntegrableOn (fun y : E ↦
          (4 * M₀ * 2 ^ (N + 2 * s)) * (1 + ‖y‖) ^ (-(N + 2 * s))) (ball 0 1)ᶜ volume :=
        ((integrable_one_add_norm (μ := (volume : Measure E)) (r := N + 2 * s)
          (by linarith)).const_mul _).integrableOn
      refine hdom.congr_fun (fun y hy ↦ ?_) isOpen_ball.isClosed_compl.measurableSet
      have hy' : ¬ ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
      simp [w, hy']
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
    exact hb.union hc
  refine ⟨w, hw_int, fun x y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    simp only [add_zero, sub_zero, norm_zero, Real.zero_rpow (by positivity : N + 2 * s ≠ 0),
      div_zero, abs_zero]
    exact hw_nn 0
  · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _)]
    dsimp only [w]
    split_ifs with hlt
    · have hsec := abs_secondDiff_le_of_iteratedFDeriv_two_le (φ.smooth 2) hbd2 x y
      calc |φ (x + y) + φ (x - y) - 2 * φ x| / ‖y‖ ^ (N + 2 * s)
          ≤ (M₂ * ‖y‖ ^ 2) / ‖y‖ ^ (N + 2 * s) := by gcongr
        _ = M₂ * ‖y‖ ^ (-(N + 2 * s - 2)) := by
            rw [mul_div_assoc, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_sub hnp]
            congr 2; push_cast; ring
    · have hge1 : 1 ≤ ‖y‖ := le_of_not_gt hlt
      have hnum : |φ (x + y) + φ (x - y) - 2 * φ x| ≤ 4 * M₀ := by
        have h1 := hbd0 (x + y); have h2 := hbd0 (x - y); have h3 := hbd0 x
        have h2x : |2 * φ x| = 2 * |φ x| := by rw [abs_mul, abs_of_pos zero_lt_two]
        linarith [abs_sub (φ (x + y) + φ (x - y)) (2 * φ x), abs_add_le (φ (x + y)) (φ (x - y))]
      have hrpow : (‖y‖ ^ (N + 2 * s))⁻¹ ≤ 2 ^ (N + 2 * s) * (1 + ‖y‖) ^ (-(N + 2 * s)) := by
        have h1 : (2 * ‖y‖) ^ (-(N + 2 * s)) ≤ (1 + ‖y‖) ^ (-(N + 2 * s)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
        rw [Real.mul_rpow zero_le_two hnp.le, Real.rpow_neg zero_le_two,
          Real.rpow_neg hnp.le] at h1
        calc (‖y‖ ^ (N + 2 * s))⁻¹
            = 2 ^ (N + 2 * s) * ((2 ^ (N + 2 * s))⁻¹ * (‖y‖ ^ (N + 2 * s))⁻¹) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          _ ≤ 2 ^ (N + 2 * s) * (1 + ‖y‖) ^ (-(N + 2 * s)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      calc |φ (x + y) + φ (x - y) - 2 * φ x| / ‖y‖ ^ (N + 2 * s)
          = |φ (x + y) + φ (x - y) - 2 * φ x| * (‖y‖ ^ (N + 2 * s))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (4 * M₀) * (2 ^ (N + 2 * s) * (1 + ‖y‖) ^ (-(N + 2 * s))) :=
            mul_le_mul hnum hrpow (by positivity) (by positivity)
        _ = (4 * M₀ * 2 ^ (N + 2 * s)) * (1 + ‖y‖) ^ (-(N + 2 * s)) := by ring

/-- **Integration by parts for `fracLaplacianPointwise` on Schwartz functions**:
for `[Nontrivial E]`, `0 < s < 1`, and `φ ψ : 𝓢(E, ℝ)`,
`∫ x, fracLaplacianPointwise s φ x * ψ x = (ofSchwartz φ).fracDirichletForm (ofSchwartz ψ)`. -/
theorem integral_fracLaplacianPointwise_schwartz_mul_eq [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ ψ : 𝓢(E, ℝ)) :
    (∫ x : E, fracLaplacianPointwise s φ x * ψ x) =
      (ofSchwartz (s := s) φ).fracDirichletForm (ofSchwartz (s := s) ψ) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨w, hw_int, hpt_dom⟩ := exists_integrable_secondDiff_majorant hs₀ hs₁ φ
  let K : E × E → ℝ := fun p ↦
    ((φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) / ‖p.2‖ ^ (N + 2 * s)) * ψ p.1
  have hK_int : Integrable K ((volume : Measure E).prod volume) := by
    have hdom : Integrable (fun p : E × E ↦ |ψ p.1| * w p.2) ((volume : Measure E).prod volume) :=
      (ψ.integrable (μ := volume)).norm.mul_prod hw_int
    have hmeas_K : AEStronglyMeasurable K ((volume : Measure E).prod volume) := by
      have hφ : Continuous φ := φ.continuous
      have hψ : Continuous ψ := ψ.continuous
      have hc1 : Continuous (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by
        fun_prop
      exact (hc1.aestronglyMeasurable.div₀
        (measurable_snd.norm.pow_const _).aestronglyMeasurable).mul
        (hψ.comp continuous_fst).aestronglyMeasurable
    refine hdom.mono' hmeas_K (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hpt_dom p.1 p.2) (abs_nonneg _)
  have hlhs : (∫ x : E, fracLaplacianPointwise s φ x * ψ x) =
      (cosineGagliardoConst E s / 2) *
        ∫ y : E, (∫ x : E, (φ (x + y) - φ x) * (ψ (x + y) - ψ x)) / ‖y‖ ^ (N + 2 * s) := by
    have hpt_eq : (fun x : E ↦ fracLaplacianPointwise s φ x * ψ x) =
        fun x : E ↦ (cosineGagliardoConst E s / 2) *
          (-(∫ y : E, K (x, y))) := by
      ext x
      rw [fracLaplacianPointwise_eq_cosineGagliardoConst hs₀ hs₁, neg_mul, neg_mul, mul_assoc,
        ← integral_mul_const]
      dsimp only [K]
      ring
    rw [hpt_eq, integral_const_mul]
    congr 1
    rw [integral_neg, integral_integral_swap hK_int, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [K]
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div, ← neg_div]
    congr 1
    have h1 : Integrable (fun x : E ↦ φ (x + y) * ψ x) volume :=
      ((φ.memLp 2 two_ne_zero volume).comp_measurePreserving
        (measurePreserving_add_right volume y)).integrable_mul (ψ.memLp 2 two_ne_zero volume)
    have h2 : Integrable (fun x : E ↦ φ (x - y) * ψ x) volume :=
      ((φ.memLp 2 two_ne_zero volume).comp_measurePreserving
        (measurePreserving_sub_right volume y)).integrable_mul (ψ.memLp 2 two_ne_zero volume)
    have h3 : Integrable (fun x : E ↦ φ x * ψ x) volume :=
      (φ.memLp 2 two_ne_zero volume).integrable_mul (ψ.memLp 2 two_ne_zero volume)
    have h4 : Integrable (fun x : E ↦ φ (x + y) * ψ (x + y)) volume :=
      h3.comp_add_right y
    have h5 : Integrable (fun x : E ↦ φ x * ψ (x + y)) volume :=
      (φ.memLp 2 two_ne_zero volume).integrable_mul
        ((ψ.memLp 2 two_ne_zero volume).comp_measurePreserving
          (measurePreserving_add_right volume y))
    have hshift1 : (∫ x : E, φ (x - y) * ψ x) = ∫ x : E, φ x * ψ (x + y) := by
      have h := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun x : E ↦ φ (x - y) * ψ x) y
      simpa [add_sub_cancel_right] using h.symm
    have hshift2 : (∫ x : E, φ (x + y) * ψ (x + y)) = ∫ x : E, φ x * ψ x :=
      integral_add_right_eq_self (μ := (volume : Measure E)) (fun x : E ↦ φ x * ψ x) y
    have hexp1 : (fun x : E ↦ (φ (x + y) + φ (x - y) - 2 * φ x) * ψ x) =
        fun x : E ↦ (φ (x + y) * ψ x + φ (x - y) * ψ x) - 2 * (φ x * ψ x) := by
      ext x; ring
    have hexp2 : (fun x : E ↦ (φ (x + y) - φ x) * (ψ (x + y) - ψ x)) =
        fun x : E ↦ (φ (x + y) * ψ (x + y) + φ x * ψ x) - (φ (x + y) * ψ x + φ x * ψ (x + y)) := by
      ext x; ring
    have h12 : Integrable (fun x : E ↦ φ (x + y) * ψ x + φ (x - y) * ψ x) volume := h1.add h2
    have h32 : Integrable (fun x : E ↦ 2 * (φ x * ψ x)) volume := h3.const_mul 2
    have h43 : Integrable (fun x : E ↦ φ (x + y) * ψ (x + y) + φ x * ψ x) volume := h4.add h3
    have h15 : Integrable (fun x : E ↦ φ (x + y) * ψ x + φ x * ψ (x + y)) volume := h1.add h5
    rw [hexp1, integral_sub h12 h32, integral_add h1 h2, integral_const_mul, hshift1,
      hexp2, integral_sub h43 h15, integral_add h4 h3, integral_add h1 h5, hshift2]
    ring
  rw [hlhs, fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁
    (ofSchwartz (s := s) φ) (ofSchwartz (s := s) ψ)]
  congr 1
  have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E)
      ((volume : Measure E).prod volume) volume := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E)
      ((volume : Measure E).prod volume) volume := Measure.quasiMeasurePreserving_snd
  have hprod_ae : (fun p : E × E ↦
      ((ofSchwartz (s := s) φ) p.1 - (ofSchwartz (s := s) φ) p.2) *
        ((ofSchwartz (s := s) ψ) p.1 - (ofSchwartz (s := s) ψ) p.2) / ‖p.1 - p.2‖ ^ (N + 2 * s)) =ᵐ[
      (volume : Measure E).prod volume]
      fun p : E × E ↦ (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) / ‖p.1 - p.2‖ ^ (N + 2 * s) := by
    filter_upwards [hfst.ae (ofSchwartz_toLp_ae (s := s) φ),
      hsnd.ae (ofSchwartz_toLp_ae (s := s) φ),
      hfst.ae (ofSchwartz_toLp_ae (s := s) ψ),
      hsnd.ae (ofSchwartz_toLp_ae (s := s) ψ)] with p h1 h2 h3 h4
    simp only [h1, h2, h3, h4]
  have hint_prod : Integrable
      (fun p : E × E ↦ (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) / ‖p.1 - p.2‖ ^ (N + 2 * s))
      ((volume : Measure E).prod volume) :=
    (integrable_gagliardo_mul hs₀ hs₁ (ofSchwartz φ) (ofSchwartz ψ)).congr hprod_ae
  rw [integral_congr_ae hprod_ae]
  let Φ : E × E ≃ᵐ E × E :=
    { toFun := fun p ↦ (p.2, p.1 + p.2)
      invFun := fun p ↦ (p.2 - p.1, p.1)
      left_inv := fun ⟨h, x⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      measurable_toFun := measurable_snd.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst }
  have hmp : MeasurePreserving Φ ((volume : Measure E).prod volume)
      ((volume : Measure E).prod volume) :=
    Measure.measurePreserving_swap.comp (measurePreserving_add_prod (volume : Measure E) volume)
  rw [← hmp.integral_comp' (g := fun p : E × E ↦
    (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) / ‖p.1 - p.2‖ ^ (N + 2 * s))]
  have hint_comp : Integrable (fun p : E × E ↦
      (φ (Φ p).1 - φ (Φ p).2) * (ψ (Φ p).1 - ψ (Φ p).2) / ‖(Φ p).1 - (Φ p).2‖ ^ (N + 2 * s))
      ((volume : Measure E).prod volume) :=
    (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hint_prod
  rw [integral_prod _ hint_comp]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [Φ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  have heq : (fun x : E ↦
      (φ x - φ (y + x)) * (ψ x - ψ (y + x)) / ‖x - (y + x)‖ ^ (N + 2 * s)) =
      fun x : E ↦ (φ (x + y) - φ x) * (ψ (x + y) - ψ x) / ‖y‖ ^ (N + 2 * s) := by
    ext x
    rw [sub_add_cancel_right, norm_neg, add_comm y x]
    ring
  rw [heq, integral_div]

end PointwiseFracLaplacian

section LipschitzComp

private theorem ennreal_le_of_mul_le_mul_left' {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

private theorem memLp_comp_lipschitz {Φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h0 : Φ 0 = 0)
    (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|) (f : Lp ℝ 2 (volume : Measure E)) :
    MemLp (fun x : E ↦ Φ (f x)) 2 (volume : Measure E) := by
  have hcont : Continuous Φ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun a b ↦ by
      simpa only [Real.dist_eq, Real.coe_toNNReal K hK] using hlip a b).continuous
  refine ((Lp.memLp f).norm.const_mul K).mono
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) (.of_forall fun x ↦ ?_)
  have h1 := hlip (f x) 0
  rw [h0, sub_zero, sub_zero] at h1
  simpa [Real.norm_eq_abs, abs_of_nonneg hK] using h1

private def compLipschitzLp {Φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h0 : Φ 0 = 0)
    (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|) (f : Lp ℝ 2 (volume : Measure E)) :
    Lp ℝ 2 (volume : Measure E) :=
  (memLp_comp_lipschitz hK h0 hlip f).toLp _

private theorem coeFn_compLipschitzLp {Φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h0 : Φ 0 = 0)
    (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|) (f : Lp ℝ 2 (volume : Measure E)) :
    (compLipschitzLp hK h0 hlip f : E → ℝ) =ᵐ[volume] fun x : E ↦ Φ (f x) :=
  (memLp_comp_lipschitz hK h0 hlip f).coeFn_toLp

private theorem gagliardoLIntegral_compLipschitzLp_le (s : ℝ) {Φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h0 : Φ 0 = 0) (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|)
    (f : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s (compLipschitzLp hK h0 hlip f) ≤
      ENNReal.ofReal (K ^ 2) * gagliardoLIntegral s f := by
  rw [gagliardoLIntegral_def, gagliardoLIntegral_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun h ↦ ?_
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [coeFn_compLipschitzLp hK h0 hlip f,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (coeFn_compLipschitzLp hK h0 hlip f)] with x hx hxh
  simp only [Function.comp_apply] at hxh
  rw [hxh, hx]
  have h1 := hlip (f (x + h)) (f x)
  have h2 : (Φ (f (x + h)) - Φ (f x)) ^ 2 ≤ K ^ 2 * (f (x + h) - f x) ^ 2 := by
    rw [← sq_abs (Φ (f (x + h)) - Φ (f x)), ← sq_abs (f (x + h) - f x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcast : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hcast, hcast, ← ENNReal.ofReal_mul (sq_nonneg K)]
  exact ENNReal.ofReal_le_ofReal h2

/-- Lipschitz composition `Φ ∘ u` in `RealFracSobolev E s` (`0 < s < 1`) for any `K`-Lipschitz
function `Φ : ℝ → ℝ` with `Φ 0 = 0`. -/
def compLipschitz {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h0 : Φ 0 = 0) (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|) (u : RealFracSobolev E s) :
    RealFracSobolev E s where
  toLp := compLipschitzLp hK h0 hlip u.toLp
  mem_sobolev := by
    rw [memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
    set F : Lp ℂ 2 (volume : Measure E) :=
      𝓕 (Complex.ofRealCLM.compLp (compLipschitzLp hK h0 hlip u.toLp))
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
      ((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
        ext ξ
        have hξ : ξ = 0 := Subsingleton.elim ξ 0
        simp [hξ, Real.zero_rpow hs₀.ne']
      rw [hzero]
      exact MemLp.zero
    · have hle_gag := gagliardoLIntegral_compLipschitzLp_le s hK h0 hlip u.toLp
      rw [gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ (compLipschitzLp hK h0 hlip u.toLp),
        gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u, mul_left_comm] at hle_gag
      have hle_four :
          (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) ≤
            ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (fracSeminormSq u) :=
        ennreal_le_of_mul_le_mul_left' (gagliardoConst_pos (E := E) s).ne'
          (gagliardoConst_ne_top hs₀ hs₁) hle_gag
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
          ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
        rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
          ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
      simp_rw [hpt]
      exact hle_four.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- The `L²` representative of `u.compLipschitz ...` agrees almost everywhere with `x ↦ Φ (u x)`. -/
theorem compLipschitz_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Φ : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h0 : Φ 0 = 0) (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|)
    (u : RealFracSobolev E s) :
    ((compLipschitz hs₀ hs₁ hK h0 hlip u).toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ Φ (u x) :=
  coeFn_compLipschitzLp hK h0 hlip u.toLp

@[simp]
theorem compLipschitz_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Φ : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h0 : Φ 0 = 0) (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|) :
    compLipschitz hs₀ hs₁ hK h0 hlip (0 : RealFracSobolev E s) = 0 := by
  ext1
  refine Lp.ext ?_
  filter_upwards [compLipschitz_toLp_ae hs₀ hs₁ hK h0 hlip (0 : RealFracSobolev E s),
    Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2
  rw [h1, coe_apply, toLp_zero, h2, Pi.zero_apply, h0]

/-- **Fractional Dirichlet Lipschitz contraction**: for `0 < s < 1` and any `K`-Lipschitz
`Φ : ℝ → ℝ` with `Φ 0 = 0`, `(u.compLipschitz ...).fracSeminormSq ≤ K ^ 2 * u.fracSeminormSq`. -/
theorem fracSeminormSq_compLipschitz_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Φ : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h0 : Φ 0 = 0) (hlip : ∀ a b : ℝ, |Φ a - Φ b| ≤ K * |a - b|)
    (u : RealFracSobolev E s) :
    (compLipschitz hs₀ hs₁ hK h0 hlip u).fracSeminormSq ≤ K ^ 2 * u.fracSeminormSq := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ w : RealFracSobolev E s, fracSeminormSq w = 0 := fun w ↦ by
      rw [fracSeminormSq_eq_integral hs₀.le]
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    rw [hzero, hzero, mul_zero]
  · have hle_gag := gagliardoLIntegral_compLipschitzLp_le s hK h0 hlip u.toLp
    change gagliardoLIntegral s (compLipschitz hs₀ hs₁ hK h0 hlip u).toLp ≤ _ at hle_gag
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (compLipschitz hs₀ hs₁ hK h0 hlip u),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u, mul_left_comm,
      ← ENNReal.ofReal_mul (sq_nonneg K)] at hle_gag
    have hof := ennreal_le_of_mul_le_mul_left' (gagliardoConst_pos (E := E) s).ne'
      (gagliardoConst_ne_top hs₀ hs₁) hle_gag
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg K) (fracSeminormSq_nonneg u))).mp hof

end LipschitzComp

end TauCeti.RealFracSobolev
