/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

import PaperLib.Analysis.Complex.AngularDerivative
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Foundations of Half-Plane Iteration: Cayley Transforms, Hyperbolic Metric, and Denjoy–Wolff

This module establishes the foundational infrastructure for iteration of holomorphic self-maps of
the upper half-plane `ℍ = {z ∈ ℂ : 0 < z.im}` (`UpperHalfPlane.upperHalfPlaneSet`):

1. **Cayley conjugation between `𝔻` and `ℍ`**: the unimodular-parameterized Cayley transform
   `cayleyToUHP τ w = I * (τ + w) / (τ - w)` sending `τ` to `∞` and its inverse
   `uhpToDisc τ z = τ * ((z - I) / (z + I))`, together with conjugations `discToUHPConj` and
   `uhpToDiscConj`, iteration conjugation identities, and the boundary difference identity
   `uhpToDisc_sub_eq`.
2. **Hyperbolic geometry on `ℍ`**: `uhpPseudoHyperbolicDist` and `uhpPoincareDist`, Cayley
   isometry to `TauCeti.pseudoHyperbolicExpr` and `TauCeti.hyperbolicDist`, bridge to Mathlib's
   `UpperHalfPlane.dist` (`two_mul_uhpPoincareDist_eq_dist`), Schwarz–Pick contraction, and the
   hyperbolic Harnack inequality.
3. **Denjoy–Wolff theorem on `ℍ`**: `IsNonEllipticUHP`, `denjoy_wolff_uhp` (spherical convergence
   via `OnePoint.homeomorphSphere`, locally uniform convergence for real Denjoy–Wolff points, and
   uniform divergence to `∞` on compact subsets), `uhpDenjoyWolffPt`, and explicit parabolic,
   elliptic, and hyperbolic-type witnesses.

## Main declarations

- `Complex.cayleyToUHP`, `Complex.uhpToDisc`, `Complex.discToUHPConj`, `Complex.uhpToDiscConj`,
  `Complex.uhpToDisc_sub_eq`, `Complex.iterate_sub_eq_div_discToUHPConj`
- `Complex.uhpPseudoHyperbolicDist`, `Complex.uhpPoincareDist`,
  `Complex.pseudoHyperbolicExpr_uhpToDisc`, `Complex.hyperbolicDist_uhpToDisc`,
  `Complex.two_mul_uhpPoincareDist_eq_dist`, `Complex.cosh_two_mul_uhpPoincareDist`,
  `Complex.uhpPseudoHyperbolicDist_map_le`, `Complex.uhpPoincareDist_map_le`,
  `Complex.im_le_im_mul_exp_two_mul_uhpPoincareDist`
- `Complex.IsNonEllipticUHP`, `Complex.denjoy_wolff_uhp`, `Complex.uhpDenjoyWolffPt`,
  `Complex.IsNonEllipticUHP.uhpDenjoyWolffPt_spec`, `Complex.IsNonEllipticUHP.uhpDenjoyWolffPt_eq`
- `Complex.isNonEllipticUHP_add_real`, `Complex.uhpDenjoyWolffPt_add_real`,
  `Complex.not_isNonEllipticUHP_neg_one_div`, `Complex.isNonEllipticUHP_half`,
  `Complex.uhpDenjoyWolffPt_half`

## References

* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate OnePoint

namespace Complex

/-! ### Section 1: Cayley Transforms and Conjugation Between `𝔻` and `ℍ` -/

section CayleyTransforms

/-- The **Cayley transform** `S_τ(w) = i * (τ + w) / (τ - w)` mapping the open unit disc
`Metric.ball (0 : ℂ) 1` biholomorphically onto `UpperHalfPlane.upperHalfPlaneSet` and sending the
unimodular boundary point `τ` to `∞`. -/
@[expose] noncomputable def cayleyToUHP (τ w : ℂ) : ℂ :=
  I * (τ + w) / (τ - w)

/-- Definitional formula for `Complex.cayleyToUHP`. -/
theorem cayleyToUHP_def (τ w : ℂ) : cayleyToUHP τ w = I * (τ + w) / (τ - w) := rfl

/-- The **inverse Cayley transform** `S_τ⁻¹(z) = τ * ((z - i) / (z + i))` mapping
`UpperHalfPlane.upperHalfPlaneSet` biholomorphically onto `Metric.ball (0 : ℂ) 1` and sending `∞` to
`τ`. -/
@[expose] noncomputable def uhpToDisc (τ z : ℂ) : ℂ :=
  τ * ((z - I) / (z + I))

/-- Definitional formula for `Complex.uhpToDisc`. -/
theorem uhpToDisc_def (τ z : ℂ) : uhpToDisc τ z = τ * ((z - I) / (z + I)) := rfl

/-- Conjugation of a disc map `g : ℂ → ℂ` to the upper half-plane via `cayleyToUHP τ`:
`S_τ ∘ g ∘ S_τ⁻¹`. -/
@[expose] noncomputable def discToUHPConj (τ : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  cayleyToUHP τ (g (uhpToDisc τ z))

/-- Definitional formula for `Complex.discToUHPConj`. -/
theorem discToUHPConj_def (τ : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    discToUHPConj τ g z = cayleyToUHP τ (g (uhpToDisc τ z)) := rfl

/-- Conjugation of an upper half-plane map `f : ℂ → ℂ` to the unit disc via `uhpToDisc τ`:
`S_τ⁻¹ ∘ f ∘ S_τ`. -/
@[expose] noncomputable def uhpToDiscConj (τ : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  uhpToDisc τ (f (cayleyToUHP τ w))

/-- Definitional formula for `Complex.uhpToDiscConj`. -/
theorem uhpToDiscConj_def (τ : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    uhpToDiscConj τ f w = uhpToDisc τ (f (cayleyToUHP τ w)) := rfl

@[simp]
theorem cayleyToUHP_one (w : ℂ) : cayleyToUHP 1 w = I * (1 + w) / (1 - w) := rfl

@[simp]
theorem uhpToDisc_one (z : ℂ) : uhpToDisc 1 z = (z - I) / (z + I) := by
  simp [uhpToDisc_def]

@[simp]
theorem uhpToDisc_I (τ : ℂ) : uhpToDisc τ I = 0 := by
  simp [uhpToDisc_def]

@[simp]
theorem cayleyToUHP_zero {τ : ℂ} (hτ : τ ≠ 0) : cayleyToUHP τ 0 = I := by
  simp [cayleyToUHP_def, hτ]

private lemma norm_ne_zero_of_norm_eq_one {τ : ℂ} (hτ : ‖τ‖ = 1) : τ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)

private lemma sub_ne_zero_of_mem_ball {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    τ - w ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ (mem_ball_zero_iff.mp hw).ne (by rw [← h, hτ])

private lemma conj_mul_self_eq_one {τ : ℂ} (hτ : ‖τ‖ = 1) : starRingEnd ℂ τ * τ = 1 := by
  rw [Complex.conj_mul', hτ]; norm_num

private lemma mul_conj_self_eq_one {τ : ℂ} (hτ : ‖τ‖ = 1) : τ * starRingEnd ℂ τ = 1 := by
  rw [Complex.mul_conj', hτ]; norm_num

/-- For unimodular `τ`, `cayleyToUHP τ w = cayleyToUHP 1 (conj τ * w)`. -/
theorem cayleyToUHP_eq_one_conj_mul {τ w : ℂ} (hτ : ‖τ‖ = 1) :
    cayleyToUHP τ w = cayleyToUHP 1 (starRingEnd ℂ τ * w) := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_of_norm_eq_one hτ
  have hconj := mul_conj_self_eq_one hτ
  have h1 : τ + w = τ * (1 + starRingEnd ℂ τ * w) := by linear_combination -w * hconj
  have h2 : τ - w = τ * (1 - starRingEnd ℂ τ * w) := by linear_combination w * hconj
  rw [cayleyToUHP_def, cayleyToUHP_one, h1, h2, ← mul_assoc, mul_comm I τ, mul_assoc,
    mul_div_mul_left _ _ hτ0]

/-- For every `τ, w : ℂ`, `(cayleyToUHP τ w).im = ((τ + w) / (τ - w)).re`. -/
theorem im_cayleyToUHP_eq_re (τ w : ℂ) :
    (cayleyToUHP τ w).im = ((τ + w) / (τ - w)).re := by
  rw [cayleyToUHP_def, mul_div_assoc]
  simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add]

/-- Explicit imaginary part formula for `cayleyToUHP τ w` when `‖τ‖ = 1` and `w ≠ τ`. -/
theorem im_cayleyToUHP_eq {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ≠ τ) :
    (cayleyToUHP τ w).im = (1 - ‖w‖ ^ 2) / ‖τ - w‖ ^ 2 := by
  rw [im_cayleyToUHP_eq_re]
  have hden : τ - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hns : 0 < Complex.normSq (τ - w) := Complex.normSq_pos.mpr hden
  have h1 : (τ + w) / (τ - w) * (Complex.normSq (τ - w) : ℂ) =
      (τ + w) * starRingEnd ℂ (τ - w) := by
    rw [← Complex.mul_conj (τ - w), ← mul_assoc]; field_simp [hden]
  have hre := congrArg Complex.re h1
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre
  have hτ2 : τ.re * τ.re + τ.im * τ.im = 1 := by
    have := congrArg (· ^ 2) hτ
    simpa [Complex.sq_norm, normSq_apply] using this
  have hmul : ((τ + w) / (τ - w)).re * ‖τ - w‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hre, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, map_sub, conj_re, conj_im, sub_re, sub_im]
    nlinarith [hτ2]
  exact eq_div_of_mul_eq (by rw [← Complex.normSq_eq_norm_sq]; exact hns.ne') hmul

/-- For `‖τ‖ = 1`, `cayleyToUHP τ` maps `ball 0 1` into `upperHalfPlaneSet`. -/
theorem im_cayleyToUHP_pos {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (cayleyToUHP τ w).im := by
  rw [im_cayleyToUHP_eq hτ (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hw)).symm]
  have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hden := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_mem_ball hτ hw)) 2
  exact div_pos h1 hden

/-- Right-inverse identity `cayleyToUHP τ (uhpToDisc τ z) = z` for `‖τ‖ = 1` and `z + I ≠ 0`. -/
theorem cayleyToUHP_uhpToDisc {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z + I ≠ 0) :
    cayleyToUHP τ (uhpToDisc τ z) = z := by
  have hτ0 := norm_ne_zero_of_norm_eq_one hτ
  rw [cayleyToUHP_def, uhpToDisc_def]
  field_simp [hτ0, hz]
  ring

/-- Left-inverse identity `uhpToDisc τ (cayleyToUHP τ w) = w` for `τ ≠ 0` and `w ≠ τ`. -/
theorem uhpToDisc_cayleyToUHP {τ w : ℂ} (hτ : τ ≠ 0) (hw : w ≠ τ) :
    uhpToDisc τ (cayleyToUHP τ w) = w := by
  have h1 : τ - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hden : I * (τ + w) / (τ - w) + I = 2 * I * τ / (τ - w) := by
    field_simp [h1]; ring
  have hnum : I * (τ + w) / (τ - w) - I = 2 * I * w / (τ - w) := by
    field_simp [h1]; ring
  rw [uhpToDisc_def, cayleyToUHP_def, hden, hnum]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  field_simp [hτ, h1, h2I]

/-- `cayleyToUHP τ` is a bijection from `ball 0 1` onto `upperHalfPlaneSet` when `‖τ‖ = 1`. -/
theorem bijOn_cayleyToUHP {τ : ℂ} (hτ : ‖τ‖ = 1) :
    BijOn (cayleyToUHP τ) (ball (0 : ℂ) 1) upperHalfPlaneSet := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_of_norm_eq_one hτ
  refine ⟨fun w hw ↦ im_cayleyToUHP_pos hτ hw, fun u hu v hv heq ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 := uhpToDisc_cayleyToUHP hτ0 (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hu)).symm
    have h2 := uhpToDisc_cayleyToUHP hτ0 (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hv)).symm
    rw [← h1, ← h2, heq]
  · refine ⟨uhpToDisc τ z, ?_, cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)⟩
    have hu : uhpToDisc 1 z ∈ ball (0 : ℂ) 1 := by
      simpa [uhpToDisc_one] using TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz
    rw [mem_ball_zero_iff, uhpToDisc_def, norm_mul, hτ, one_mul]
    exact mem_ball_zero_iff.mp (by simpa [uhpToDisc_one] using hu)

/-- `uhpToDisc τ` is a bijection from `upperHalfPlaneSet` onto `ball 0 1` when `‖τ‖ = 1`. -/
theorem bijOn_uhpToDisc {τ : ℂ} (hτ : ‖τ‖ = 1) :
    BijOn (uhpToDisc τ) upperHalfPlaneSet (ball (0 : ℂ) 1) :=
  (bijOn_cayleyToUHP hτ).symm
    ⟨fun _ hz ↦ cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz.le),
     fun _ hw ↦ uhpToDisc_cayleyToUHP (norm_ne_zero_of_norm_eq_one hτ)
       (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hw)).symm⟩

/-- `cayleyToUHP τ` is holomorphic away from its pole `τ`. -/
theorem differentiableOn_cayleyToUHP (τ : ℂ) :
    DifferentiableOn ℂ (cayleyToUHP τ) {w : ℂ | τ - w ≠ 0} :=
  ((differentiableOn_const I).mul ((differentiableOn_const τ).add differentiableOn_id)).div
    ((differentiableOn_const τ).sub differentiableOn_id) fun _ hw ↦ hw

/-- `cayleyToUHP τ` is holomorphic on `ball 0 1` when `‖τ‖ = 1`. -/
theorem differentiableOn_cayleyToUHP_ball {τ : ℂ} (hτ : ‖τ‖ = 1) :
    DifferentiableOn ℂ (cayleyToUHP τ) (ball (0 : ℂ) 1) :=
  (differentiableOn_cayleyToUHP τ).mono fun _ hw ↦ sub_ne_zero_of_mem_ball hτ hw

/-- `uhpToDisc τ` is holomorphic on `{z : ℂ | z + I ≠ 0}` (in particular on
`upperHalfPlaneSet`). -/
theorem differentiableOn_uhpToDisc (τ : ℂ) :
    DifferentiableOn ℂ (uhpToDisc τ) {z : ℂ | z + I ≠ 0} :=
  (differentiableOn_const τ).mul (TauCeti.differentiableOn_sub_I_div_add_I)

/-- `uhpToDisc τ` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_uhpToDisc_uhp (τ : ℂ) :
    DifferentiableOn ℂ (uhpToDisc τ) upperHalfPlaneSet :=
  (differentiableOn_uhpToDisc τ).mono fun _ hz ↦ TauCeti.add_I_ne_zero_of_im_nonneg hz.le

/-- `cayleyToUHP τ` tends to infinity inside `upperHalfPlaneSet` as `w → τ` inside `ball 0 1`. -/
theorem tendsto_cayleyToUHP_nhdsWithin_ball {τ : ℂ} (hτ : ‖τ‖ = 1) :
    Tendsto (cayleyToUHP τ) (𝓝[ball (0 : ℂ) 1] τ) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
  have hmaps : Tendsto (fun w : ℂ ↦ starRingEnd ℂ τ * w) (𝓝[ball (0 : ℂ) 1] τ)
      (𝓝[ball (0 : ℂ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦ ?_⟩
    · have hlim : Tendsto (fun w : ℂ ↦ starRingEnd ℂ τ * w) (𝓝 τ) (𝓝 (starRingEnd ℂ τ * τ)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [conj_mul_self_eq_one hτ] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · rw [mem_ball_zero_iff, norm_mul, RCLike.norm_conj, hτ, one_mul]
      exact mem_ball_zero_iff.mp hw
  have h1 := TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsWithin_one.comp hmaps
  exact h1.congr fun w ↦ (cayleyToUHP_eq_one_conj_mul hτ).symm

/-- `discToUHPConj τ g` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_discToUHPConj {τ : ℂ} (hτ : ‖τ‖ = 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1)) :
    DifferentiableOn ℂ (discToUHPConj τ g) upperHalfPlaneSet :=
  (differentiableOn_cayleyToUHP_ball hτ).comp
    (hg.comp (differentiableOn_uhpToDisc_uhp τ) (bijOn_uhpToDisc hτ).mapsTo)
    (hmaps.comp (bijOn_uhpToDisc hτ).mapsTo)

/-- `discToUHPConj τ g` maps `upperHalfPlaneSet` into `upperHalfPlaneSet`. -/
theorem mapsTo_discToUHPConj {τ : ℂ} (hτ : ‖τ‖ = 1) {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) :
    MapsTo (discToUHPConj τ g) upperHalfPlaneSet upperHalfPlaneSet :=
  fun _ hz ↦ (bijOn_cayleyToUHP hτ).mapsTo (hmaps ((bijOn_uhpToDisc hτ).mapsTo hz))

/-- `uhpToDiscConj τ f` is holomorphic on `ball 0 1`. -/
theorem differentiableOn_uhpToDiscConj {τ : ℂ} (hτ : ‖τ‖ = 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    DifferentiableOn ℂ (uhpToDiscConj τ f) (ball 0 1) :=
  (differentiableOn_uhpToDisc_uhp τ).comp
    (hf.comp (differentiableOn_cayleyToUHP_ball hτ) (bijOn_cayleyToUHP hτ).mapsTo)
    (hmaps.comp (bijOn_cayleyToUHP hτ).mapsTo)

/-- `uhpToDiscConj τ f` maps `ball 0 1` into `ball 0 1`. -/
theorem mapsTo_uhpToDiscConj {τ : ℂ} (hτ : ‖τ‖ = 1) {f : ℂ → ℂ}
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    MapsTo (uhpToDiscConj τ f) (ball 0 1) (ball 0 1) :=
  fun _ hw ↦ (bijOn_uhpToDisc hτ).mapsTo (hmaps ((bijOn_cayleyToUHP hτ).mapsTo hw))

/-- Iterates of `discToUHPConj τ g` are conjugates of iterates of `g`. -/
theorem iterate_discToUHPConj {τ : ℂ} (hτ : ‖τ‖ = 1) {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) :
    ∀ n : ℕ, ∀ z ∈ upperHalfPlaneSet,
      (discToUHPConj τ g)^[n] z = cayleyToUHP τ (g^[n] (uhpToDisc τ z))
  | 0, z, hz => by
      simp only [Function.iterate_zero, id_eq]
      exact (cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)).symm
  | n + 1, z, hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_discToUHPConj hτ hmaps n z hz, discToUHPConj_def,
        uhpToDisc_cayleyToUHP (norm_ne_zero_of_norm_eq_one hτ)
          (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ
            (hmaps.iterate n ((bijOn_uhpToDisc hτ).mapsTo hz)))).symm]

/-- Iterates of `uhpToDiscConj τ f` are conjugates of iterates of `f`. -/
theorem iterate_uhpToDiscConj {τ : ℂ} (hτ : ‖τ‖ = 1) {f : ℂ → ℂ}
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) 1,
      (uhpToDiscConj τ f)^[n] w = uhpToDisc τ (f^[n] (cayleyToUHP τ w))
  | 0, w, hw => by
      simp only [Function.iterate_zero, id_eq]
      exact (uhpToDisc_cayleyToUHP (norm_ne_zero_of_norm_eq_one hτ)
        (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hw)).symm).symm
  | n + 1, w, hw => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_uhpToDiscConj hτ hmaps n w hw, uhpToDiscConj_def,
        cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg
          (hmaps.iterate n ((bijOn_cayleyToUHP hτ).mapsTo hw)).le)]

/-- `uhpToDiscConj τ f` commutes with rotation by `τ`:
`(uhpToDiscConj τ f)^[n] (τ * u) = τ * (uhpToDiscConj 1 f)^[n] u`. -/
theorem iterate_uhpToDiscConj_mul {τ : ℂ} (hτ : ‖τ‖ = 1) {f : ℂ → ℂ}
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) :
    (uhpToDiscConj τ f)^[n] (τ * u) = τ * (uhpToDiscConj 1 f)^[n] u := by
  have hτu : τ * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hτ, one_mul]; exact mem_ball_zero_iff.mp hu
  rw [iterate_uhpToDiscConj hτ hmaps n _ hτu, iterate_uhpToDiscConj norm_one hmaps n _ hu,
    cayleyToUHP_eq_one_conj_mul hτ, ← mul_assoc, conj_mul_self_eq_one hτ, one_mul,
    uhpToDisc_def, uhpToDisc_one]

/-- Exact Cayley boundary-distance identity `S_τ⁻¹(z) - τ = -2 i τ / (z + i)`. -/
theorem uhpToDisc_sub_eq {τ z : ℂ} (hz : z + I ≠ 0) :
    uhpToDisc τ z - τ = -2 * I * τ / (z + I) := by
  rw [uhpToDisc_def]
  field_simp [hz]
  ring

/-- Cayley iteration boundary identity: if `f = discToUHPConj τ g` with `‖τ‖ = 1`, then
`g^[n] w - τ = -2 i τ / (f^[n] (cayleyToUHP τ w) + i)` for all `w ∈ ball 0 1`. -/
theorem iterate_sub_eq_div_discToUHPConj {τ : ℂ} (hτ : ‖τ‖ = 1) {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    g^[n] w - τ = -2 * I * τ / ((discToUHPConj τ g)^[n] (cayleyToUHP τ w) + I) := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_of_norm_eq_one hτ
  have hz : cayleyToUHP τ w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw
  have hf_mem : (discToUHPConj τ g)^[n] (cayleyToUHP τ w) ∈ upperHalfPlaneSet :=
    (mapsTo_discToUHPConj hτ hmaps).iterate n hz
  have hden : (discToUHPConj τ g)^[n] (cayleyToUHP τ w) + I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg hf_mem.le
  have hit := iterate_discToUHPConj hτ hmaps n (cayleyToUHP τ w) hz
  rw [uhpToDisc_cayleyToUHP hτ0 (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hw)).symm] at hit
  have hgn : g^[n] w = uhpToDisc τ ((discToUHPConj τ g)^[n] (cayleyToUHP τ w)) := by
    rw [hit, uhpToDisc_cayleyToUHP hτ0
      (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ (hmaps.iterate n hw))).symm]
  rw [hgn]
  exact uhpToDisc_sub_eq hden

end CayleyTransforms

/-! ### Section 2: Hyperbolic Metric and Schwarz–Pick Contraction on `ℍ` -/

section HyperbolicMetricUHP

/-- The **pseudo-hyperbolic distance** on the upper half-plane: `‖(z - w) / (z - conj w)‖`. -/
@[expose] noncomputable def uhpPseudoHyperbolicDist (z w : ℂ) : ℝ :=
  ‖(z - w) / (z - starRingEnd ℂ w)‖

/-- Definitional formula for `Complex.uhpPseudoHyperbolicDist`. -/
theorem uhpPseudoHyperbolicDist_def (z w : ℂ) :
    uhpPseudoHyperbolicDist z w = ‖(z - w) / (z - starRingEnd ℂ w)‖ := rfl

/-- The **curvature-(-4) hyperbolic distance** on the upper half-plane:
`Real.artanh (uhpPseudoHyperbolicDist z w)` (equal to half Mathlib's `UpperHalfPlane.dist`). -/
@[expose] noncomputable def uhpPoincareDist (z w : ℂ) : ℝ :=
  Real.artanh (uhpPseudoHyperbolicDist z w)

/-- Definitional formula for `Complex.uhpPoincareDist`. -/
theorem uhpPoincareDist_def (z w : ℂ) :
    uhpPoincareDist z w = Real.artanh (uhpPseudoHyperbolicDist z w) := rfl

@[simp]
theorem uhpPseudoHyperbolicDist_self (z : ℂ) : uhpPseudoHyperbolicDist z z = 0 := by
  simp [uhpPseudoHyperbolicDist_def]

@[simp]
theorem uhpPoincareDist_self (z : ℂ) : uhpPoincareDist z z = 0 := by
  simp [uhpPoincareDist_def]

/-- Nonnegativity of `Complex.uhpPseudoHyperbolicDist`. -/
theorem uhpPseudoHyperbolicDist_nonneg (z w : ℂ) : 0 ≤ uhpPseudoHyperbolicDist z w :=
  norm_nonneg _

/-- Nonnegativity of `Complex.uhpPoincareDist`. -/
theorem uhpPoincareDist_nonneg (z w : ℂ) : 0 ≤ uhpPoincareDist z w :=
  Real.artanh_nonneg (uhpPseudoHyperbolicDist_nonneg z w)

/-- Symmetry of `Complex.uhpPseudoHyperbolicDist`. -/
theorem uhpPseudoHyperbolicDist_comm (z w : ℂ) :
    uhpPseudoHyperbolicDist z w = uhpPseudoHyperbolicDist w z := by
  rw [uhpPseudoHyperbolicDist_def, uhpPseudoHyperbolicDist_def, norm_div, norm_div,
    norm_sub_rev z w, ← Complex.norm_conj (z - starRingEnd ℂ w), map_sub, Complex.conj_conj,
    norm_sub_rev (starRingEnd ℂ z) w]

/-- Symmetry of `Complex.uhpPoincareDist`. -/
theorem uhpPoincareDist_comm (z w : ℂ) : uhpPoincareDist z w = uhpPoincareDist w z := by
  rw [uhpPoincareDist_def, uhpPoincareDist_def, uhpPseudoHyperbolicDist_comm]

/-- On `upperHalfPlaneSet`, the denominator `z - conj w` is nonzero. -/
theorem sub_conj_ne_zero_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    z - starRingEnd ℂ w ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, sub_neg_eq_add, zero_im] at this
  linarith

/-- On `upperHalfPlaneSet`, `uhpPseudoHyperbolicDist z w < 1`. -/
theorem uhpPseudoHyperbolicDist_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    uhpPseudoHyperbolicDist z w < 1 := by
  rw [uhpPseudoHyperbolicDist_def, norm_div,
    div_lt_one (norm_pos_iff.mpr (sub_conj_ne_zero_of_im_pos hz hw)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sub_re, sub_im, conj_re, conj_im]
  nlinarith [mul_pos hz hw]

/-- `uhpPseudoHyperbolicDist z w = 0` iff `z = w` on `upperHalfPlaneSet`. -/
theorem uhpPseudoHyperbolicDist_eq_zero_iff {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    uhpPseudoHyperbolicDist z w = 0 ↔ z = w := by
  rw [uhpPseudoHyperbolicDist_def, norm_div, div_eq_zero_iff, norm_eq_zero, norm_eq_zero,
    or_iff_left (sub_conj_ne_zero_of_im_pos hz hw), sub_eq_zero]

/-- `uhpPoincareDist z w = 0` iff `z = w` on `upperHalfPlaneSet`. -/
theorem uhpPoincareDist_eq_zero_iff {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    uhpPoincareDist z w = 0 ↔ z = w := by
  rw [uhpPoincareDist_def, Real.artanh_eq_zero_iff, uhpPseudoHyperbolicDist_eq_zero_iff hz hw]
  have hlt := uhpPseudoHyperbolicDist_lt_one hz hw
  have hnn := uhpPseudoHyperbolicDist_nonneg z w
  exact ⟨by rintro (h | h | h); exacts [by linarith, h, by linarith], fun h ↦ Or.inr (Or.inl h)⟩

/-- Cayley isometry between `uhpPseudoHyperbolicDist` and `TauCeti.pseudoHyperbolicExpr`. -/
theorem pseudoHyperbolicExpr_uhpToDisc {τ z w : ℂ} (hτ : ‖τ‖ = 1)
    (hz : 0 < z.im) (hw : 0 < w.im) :
    TauCeti.pseudoHyperbolicExpr (uhpToDisc τ z) (uhpToDisc τ w) =
      uhpPseudoHyperbolicDist z w := by
  have hzI : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz.le
  have hwI : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw.le
  have hcw : starRingEnd ℂ w - I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [sub_im, conj_im, I_im, zero_im] at this
    linarith
  have hzcw : z - starRingEnd ℂ w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw
  have hconj := conj_mul_self_eq_one hτ
  have hnum : uhpToDisc τ z - uhpToDisc τ w =
      2 * I * τ * (z - w) / ((z + I) * (w + I)) := by
    rw [uhpToDisc_def, uhpToDisc_def]; field_simp [hzI, hwI]; ring
  have hconj_u : starRingEnd ℂ (uhpToDisc τ w) =
      starRingEnd ℂ τ * ((starRingEnd ℂ w + I) / (starRingEnd ℂ w - I)) := by
    rw [uhpToDisc_def, map_mul, map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add,
      ← sub_eq_add_neg]
  have hden : 1 - starRingEnd ℂ (uhpToDisc τ w) * uhpToDisc τ z =
      2 * I * (starRingEnd ℂ w - z) / ((starRingEnd ℂ w - I) * (z + I)) := by
    rw [hconj_u, uhpToDisc_def]
    have hm1 : 1 - starRingEnd ℂ τ * ((starRingEnd ℂ w + I) / (starRingEnd ℂ w - I)) *
        (τ * ((z - I) / (z + I))) =
        1 - ((starRingEnd ℂ w + I) / (starRingEnd ℂ w - I)) * ((z - I) / (z + I)) := by
      calc 1 - starRingEnd ℂ τ * ((starRingEnd ℂ w + I) / (starRingEnd ℂ w - I)) *
              (τ * ((z - I) / (z + I)))
          = 1 - (starRingEnd ℂ τ * τ) *
              (((starRingEnd ℂ w + I) / (starRingEnd ℂ w - I)) * ((z - I) / (z + I))) := by ring
        _ = 1 - ((starRingEnd ℂ w + I) / (starRingEnd ℂ w - I)) * ((z - I) / (z + I)) := by
            rw [hconj, one_mul]
    rw [hm1]
    field_simp [hcw, hzI]
    ring
  rw [TauCeti.pseudoHyperbolicExpr_def, hnum, hden, uhpPseudoHyperbolicDist_def, norm_div]
  have hcw_eq : ‖starRingEnd ℂ w - I‖ = ‖w + I‖ := by
    rw [← Complex.norm_conj (w + I), map_add, Complex.conj_I, sub_eq_add_neg]
  have h1 : ‖2 * I * τ * (z - w) / ((z + I) * (w + I))‖ =
      2 * ‖z - w‖ / (‖z + I‖ * ‖w + I‖) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, hτ]
    ring
  have h2 : ‖2 * I * (starRingEnd ℂ w - z) / ((starRingEnd ℂ w - I) * (z + I))‖ =
      2 * ‖z - starRingEnd ℂ w‖ / (‖w + I‖ * ‖z + I‖) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      norm_sub_rev (starRingEnd ℂ w) z, hcw_eq]
    ring
  rw [h1, h2, norm_div]
  have hnorm_wI : ‖w + I‖ ≠ 0 := norm_ne_zero_iff.mpr hwI
  have hnorm_zI : ‖z + I‖ ≠ 0 := norm_ne_zero_iff.mpr hzI
  have hnorm_zcw : ‖z - starRingEnd ℂ w‖ ≠ 0 := norm_ne_zero_iff.mpr hzcw
  field_simp [hnorm_wI, hnorm_zI, hnorm_zcw]

/-- Cayley isometry between `uhpPoincareDist` and `TauCeti.hyperbolicDist`. -/
theorem hyperbolicDist_uhpToDisc {τ z w : ℂ} (hτ : ‖τ‖ = 1) (hz : 0 < z.im) (hw : 0 < w.im) :
    TauCeti.hyperbolicDist (uhpToDisc τ z) (uhpToDisc τ w) = uhpPoincareDist z w := by
  rw [TauCeti.hyperbolicDist_def, uhpPoincareDist_def, pseudoHyperbolicExpr_uhpToDisc hτ hz hw]

/-- Cayley isometry in the reverse direction `cayleyToUHP τ`. -/
theorem uhpPoincareDist_cayleyToUHP {τ u v : ℂ} (hτ : ‖τ‖ = 1)
    (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    uhpPoincareDist (cayleyToUHP τ u) (cayleyToUHP τ v) = TauCeti.hyperbolicDist u v := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_of_norm_eq_one hτ
  have hu' := im_cayleyToUHP_pos hτ hu
  have hv' := im_cayleyToUHP_pos hτ hv
  rw [← hyperbolicDist_uhpToDisc hτ hu' hv',
    uhpToDisc_cayleyToUHP hτ0 (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hu)).symm,
    uhpToDisc_cayleyToUHP hτ0 (sub_ne_zero.mp (sub_ne_zero_of_mem_ball hτ hv)).symm]

/-- Bridge between `Complex.uhpPoincareDist` and Mathlib's `UpperHalfPlane.dist`:
`2 * uhpPoincareDist z w = dist z w`. -/
theorem two_mul_uhpPoincareDist_eq_dist (z w : ℍ) :
    2 * uhpPoincareDist (z : ℂ) (w : ℂ) = dist z w := by
  have hlt := uhpPseudoHyperbolicDist_lt_one z.im_pos w.im_pos
  have hnn := uhpPseudoHyperbolicDist_nonneg (z : ℂ) (w : ℂ)
  have htanh : Real.tanh (dist z w / 2) = Real.tanh (uhpPoincareDist (z : ℂ) (w : ℂ)) := by
    rw [UpperHalfPlane.tanh_half_dist, uhpPoincareDist_def, Real.tanh_artanh ⟨by linarith, hlt⟩,
      uhpPseudoHyperbolicDist_def, norm_div, Complex.dist_eq, Complex.dist_eq]
  have heq := Real.tanh_injective htanh
  linarith

/-- Closed form `cosh (2 * uhpPoincareDist z w) = 1 + ‖z - w‖ ^ 2 / (2 * z.im * w.im)`. -/
theorem cosh_two_mul_uhpPoincareDist {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Real.cosh (2 * uhpPoincareDist z w) = 1 + ‖z - w‖ ^ 2 / (2 * z.im * w.im) := by
  rw [two_mul_uhpPoincareDist_eq_dist ⟨z, hz⟩ ⟨w, hw⟩,
    UpperHalfPlane.cosh_dist ⟨z, hz⟩ ⟨w, hw⟩, Complex.dist_eq]
  rfl

/-- Closed form `sinh (uhpPoincareDist z w) = ‖z - w‖ / (2 * √(z.im * w.im))`. -/
theorem sinh_uhpPoincareDist {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Real.sinh (uhpPoincareDist z w) = ‖z - w‖ / (2 * Real.sqrt (z.im * w.im)) := by
  have h := UpperHalfPlane.sinh_half_dist ⟨z, hz⟩ ⟨w, hw⟩
  rw [← two_mul_uhpPoincareDist_eq_dist ⟨z, hz⟩ ⟨w, hw⟩,
    mul_div_cancel_left₀ _ two_ne_zero] at h
  simpa [Complex.dist_eq] using h

/-- Triangle inequality for `Complex.uhpPoincareDist` on `ℍ`. -/
theorem uhpPoincareDist_triangle {z u w : ℂ} (hz : 0 < z.im) (hu : 0 < u.im) (hw : 0 < w.im) :
    uhpPoincareDist z w ≤ uhpPoincareDist z u + uhpPoincareDist u w := by
  have h := UpperHalfPlane.dist_triangle ⟨z, hz⟩ ⟨u, hu⟩ ⟨w, hw⟩
  rw [← two_mul_uhpPoincareDist_eq_dist, ← two_mul_uhpPoincareDist_eq_dist,
    ← two_mul_uhpPoincareDist_eq_dist] at h
  linarith

/-- **Schwarz–Pick contraction for `uhpPseudoHyperbolicDist`**: a holomorphic self-map of `ℍ` does
not increase `uhpPseudoHyperbolicDist`. -/
theorem uhpPseudoHyperbolicDist_map_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet)
    {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    uhpPseudoHyperbolicDist (f z) (f w) ≤ uhpPseudoHyperbolicDist z w := by
  have hg_diff := differentiableOn_uhpToDiscConj norm_one hf hmaps
  have hg_maps := mapsTo_uhpToDiscConj norm_one hmaps
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps
    ((bijOn_uhpToDisc norm_one).mapsTo hz) ((bijOn_uhpToDisc norm_one).mapsTo hw)
  rw [uhpToDiscConj_def, uhpToDiscConj_def,
    cayleyToUHP_uhpToDisc norm_one (TauCeti.add_I_ne_zero_of_im_nonneg hz.le),
    cayleyToUHP_uhpToDisc norm_one (TauCeti.add_I_ne_zero_of_im_nonneg hw.le)] at hsp
  rwa [pseudoHyperbolicExpr_uhpToDisc norm_one (hmaps hz) (hmaps hw),
    pseudoHyperbolicExpr_uhpToDisc norm_one hz hw] at hsp

/-- **Schwarz–Pick contraction for `uhpPoincareDist`**: a holomorphic self-map of `ℍ` does not
increase `uhpPoincareDist`. -/
theorem uhpPoincareDist_map_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet)
    {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    uhpPoincareDist (f z) (f w) ≤ uhpPoincareDist z w := by
  rw [uhpPoincareDist_def, uhpPoincareDist_def]
  exact Real.artanh_le_artanh (by linarith [uhpPseudoHyperbolicDist_nonneg (f z) (f w)])
    (uhpPseudoHyperbolicDist_lt_one hz hw) (uhpPseudoHyperbolicDist_map_le hf hmaps hz hw)

/-- **Hyperbolic Harnack inequality** on `ℍ`:
`w.im ≤ z.im * Real.exp (2 * uhpPoincareDist z w)`. -/
theorem im_le_im_mul_exp_two_mul_uhpPoincareDist {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    w.im ≤ z.im * Real.exp (2 * uhpPoincareDist z w) := by
  rw [two_mul_uhpPoincareDist_eq_dist ⟨z, hz⟩ ⟨w, hw⟩,
    UpperHalfPlane.dist_comm ⟨z, hz⟩ ⟨w, hw⟩]
  exact UpperHalfPlane.im_le_im_mul_exp_dist ⟨w, hw⟩ ⟨z, hz⟩

/-- Quotient form of the hyperbolic Harnack inequality on `ℍ`. -/
theorem im_div_im_le_exp_two_mul_uhpPoincareDist {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    w.im / z.im ≤ Real.exp (2 * uhpPoincareDist z w) :=
  (div_le_iff₀ hz).mpr (by rw [mul_comm]; exact im_le_im_mul_exp_two_mul_uhpPoincareDist hz hw)

/-- Real horizontal translations preserve `uhpPseudoHyperbolicDist`. -/
@[simp]
theorem uhpPseudoHyperbolicDist_add_real (a : ℝ) (z w : ℂ) :
    uhpPseudoHyperbolicDist (z + (a : ℂ)) (w + (a : ℂ)) = uhpPseudoHyperbolicDist z w := by
  simp only [uhpPseudoHyperbolicDist_def, map_add, Complex.conj_ofReal]
  congr 2 <;> ring

/-- Real horizontal translations preserve `uhpPoincareDist`. -/
@[simp]
theorem uhpPoincareDist_add_real (a : ℝ) (z w : ℂ) :
    uhpPoincareDist (z + (a : ℂ)) (w + (a : ℂ)) = uhpPoincareDist z w := by
  simp [uhpPoincareDist_def]

/-- Positive real dilations preserve `uhpPseudoHyperbolicDist`. -/
theorem uhpPseudoHyperbolicDist_mul_pos {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    uhpPseudoHyperbolicDist ((r : ℂ) * z) ((r : ℂ) * w) = uhpPseudoHyperbolicDist z w := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [uhpPseudoHyperbolicDist_def, uhpPseudoHyperbolicDist_def, map_mul, Complex.conj_ofReal,
    ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hr0]

/-- Positive real dilations preserve `uhpPoincareDist`. -/
theorem uhpPoincareDist_mul_pos {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    uhpPoincareDist ((r : ℂ) * z) ((r : ℂ) * w) = uhpPoincareDist z w := by
  simp [uhpPoincareDist_def, uhpPseudoHyperbolicDist_mul_pos hr]

/-- Closed-form benchmark for `uhpPseudoHyperbolicDist (I + b) I`:
`‖b / (2I + b)‖ = |b| / √(b ^ 2 + 4)`. -/
theorem uhpPseudoHyperbolicDist_I_add_real (b : ℝ) :
    uhpPseudoHyperbolicDist (I + (b : ℂ)) I = |b| / Real.sqrt (b ^ 2 + 4) := by
  rw [uhpPseudoHyperbolicDist_def, add_sub_cancel_left, Complex.conj_I, sub_neg_eq_add, norm_div,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_def]
  congr 2
  simp only [Complex.normSq_apply, add_re, I_re, zero_add, ofReal_re, add_im, I_im, ofReal_im,
    add_zero]
  ring

end HyperbolicMetricUHP

/-! ### Section 3: Denjoy–Wolff Theorem on `ℍ` -/

section DenjoyWolffUHP

/-- A holomorphic self-map `f : ℂ → ℂ` of `upperHalfPlaneSet` is **non-elliptic**
(`IsNonEllipticUHP f`) if it is holomorphic on `upperHalfPlaneSet`, maps `upperHalfPlaneSet` into
itself, and has no fixed point in `upperHalfPlaneSet`. -/
@[expose] def IsNonEllipticUHP (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f upperHalfPlaneSet ∧
    MapsTo f upperHalfPlaneSet upperHalfPlaneSet ∧
    ∀ z ∈ upperHalfPlaneSet, f z ≠ z

/-- Definitional formula for `Complex.IsNonEllipticUHP`. -/
theorem isNonEllipticUHP_def (f : ℂ → ℂ) :
    IsNonEllipticUHP f ↔
      DifferentiableOn ℂ f upperHalfPlaneSet ∧
        MapsTo f upperHalfPlaneSet upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, f z ≠ z := Iff.rfl

/-- Characterization of `Complex.IsNonEllipticUHP`. -/
@[simp, grind =]
theorem isNonEllipticUHP_iff {f : ℂ → ℂ} :
    IsNonEllipticUHP f ↔
      DifferentiableOn ℂ f upperHalfPlaneSet ∧
        MapsTo f upperHalfPlaneSet upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, f z ≠ z := Iff.rfl

private lemma uhpToDiscConj_not_isEllipticAut {f : ℂ → ℂ} (hf : IsNonEllipticUHP f) {τ : ℂ}
    (hτ : ‖τ‖ = 1) :
    ¬ IsEllipticAut (uhpToDiscConj τ f) := by
  intro h
  obtain ⟨_, _, w, hw, hfw⟩ := isEllipticAut_iff.mp h
  have hz : cayleyToUHP τ w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw
  have hne := hf.2.2 _ hz
  rw [uhpToDiscConj_def] at hfw
  have hc := congrArg (cayleyToUHP τ) hfw
  rw [cayleyToUHP_uhpToDisc hτ (TauCeti.add_I_ne_zero_of_im_nonneg (hf.2.1 hz).le)] at hc
  exact hne hc

private lemma iterate_apply_eq_cayley_uhpToDiscConj {f : ℂ → ℂ}
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    f^[n] z = cayleyToUHP 1 ((uhpToDiscConj 1 f)^[n] (uhpToDisc 1 z)) := by
  have hu_ball : uhpToDisc 1 z ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc norm_one).mapsTo hz
  have hg_it := iterate_uhpToDiscConj norm_one hmaps n (uhpToDisc 1 z) hu_ball
  rw [cayleyToUHP_uhpToDisc norm_one (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)] at hg_it
  rw [hg_it, cayleyToUHP_uhpToDisc norm_one
    (TauCeti.add_I_ne_zero_of_im_nonneg (hmaps.iterate n hz).le)]

private lemma tendstoLocallyUniformlyOn_sphere_of_infty {f : ℂ → ℂ}
    (hdiv : ∀ K ⊆ upperHalfPlaneSet, IsCompact K → ∀ M : ℝ,
      ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, M < ‖f^[n] z‖) :
    TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
      (fun _ ↦ OnePoint.homeomorphSphere ∞) atTop upperHalfPlaneSet := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
  intro K hK hKcpt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let U : Set (OnePoint ℂ) :=
    OnePoint.homeomorphSphere ⁻¹' Metric.ball (OnePoint.homeomorphSphere ∞) ε
  have hU_mem : U ∈ 𝓝 (∞ : OnePoint ℂ) :=
    OnePoint.homeomorphSphere.continuous.continuousAt (Metric.ball_mem_nhds _ hε)
  have hU_cocomp : ((↑) : ℂ → OnePoint ℂ) ⁻¹' U ∈ cocompact ℂ := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact Filter.preimage_mem_comap hU_mem
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hU_cocomp (0 : ℂ)
  obtain ⟨N, hN⟩ := hdiv K hK hKcpt (max R 0)
  rw [eventually_atTop]
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  have hgt := hN n hn z hz
  have hnot : f^[n] z ∉ closedBall (0 : ℂ) R := fun hmem ↦ by
    have hnorm := mem_closedBall_zero_iff.mp hmem
    linarith [le_max_left R 0]
  have hmemU : ((f^[n] z : ℂ) : OnePoint ℂ) ∈ U := hR hnot
  rw [dist_comm]
  exact Metric.mem_ball.mp hmemU

private lemma tendstoLocallyUniformlyOn_sphere_of_coe {f : ℂ → ℂ} {t : ℝ}
    (htend : TendstoLocallyUniformlyOn (fun n z ↦ f^[n] z) (fun _ ↦ (t : ℂ))
      atTop upperHalfPlaneSet) :
    TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
      (fun _ ↦ OnePoint.homeomorphSphere ((t : ℂ) : OnePoint ℂ)) atTop upperHalfPlaneSet := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
  intro K hK hKcpt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hφ_cont : ContinuousAt
      (fun z : ℂ ↦ OnePoint.homeomorphSphere (z : OnePoint ℂ)) (t : ℂ) :=
    (OnePoint.homeomorphSphere.continuous.comp OnePoint.continuous_coe).continuousAt
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hφ_cont ε hε
  have hK_unif := (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet).mp
      htend K hK hKcpt)) δ hδ
  refine hK_unif.mono fun n hn z hz ↦ ?_
  have hdz : dist (f^[n] z) (t : ℂ) < δ := by
    rw [dist_comm]
    exact hn z hz
  rw [dist_comm]
  exact hδ_spec hdz

/-- **Denjoy–Wolff Theorem on `ℍ`**: every non-elliptic holomorphic self-map `f` of `ℍ` admits a
unique boundary point `τ ∈ ℝ ∪ {∞}` (`OnePoint ℂ`) such that `f^[n] → τ` uniformly on compact
subsets of `ℍ` in the spherical topology (`OnePoint.homeomorphSphere`), locally uniformly in `ℂ`
when `τ ∈ ℝ`, and uniformly escaping every ball when `τ = ∞`. -/
theorem denjoy_wolff_uhp {f : ℂ → ℂ} (hf : IsNonEllipticUHP f) :
    ∃! τ : OnePoint ℂ,
      (τ = ∞ ∨ ∃ t : ℝ, τ = ((t : ℂ) : OnePoint ℂ)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
        (fun _ ↦ OnePoint.homeomorphSphere τ) atTop upperHalfPlaneSet ∧
      (∀ t : ℝ, τ = ((t : ℂ) : OnePoint ℂ) →
        TendstoLocallyUniformlyOn (fun n z ↦ f^[n] z) (fun _ ↦ (t : ℂ)) atTop upperHalfPlaneSet) ∧
      (τ = ∞ → ∀ K ⊆ upperHalfPlaneSet, IsCompact K → ∀ M : ℝ,
        ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, M < ‖f^[n] z‖) := by
  let g := uhpToDiscConj 1 f
  have hgd := differentiableOn_uhpToDiscConj norm_one hf.1 hf.2.1
  have hgm := mapsTo_uhpToDiscConj norm_one hf.2.1
  have hnot := uhpToDiscConj_not_isEllipticAut hf norm_one
  obtain ⟨w, ⟨hw_cl, hw_conv, hw_ball, _⟩, _⟩ := Complex.denjoy_wolff hgd hgm hnot
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    by_contra hns
    have hlt : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw_cl).lt_of_ne
      fun h ↦ hns (mem_sphere_zero_iff_norm.mpr h)
    have hfw := (hw_ball (mem_ball_zero_iff.mpr hlt)).1
    have hz : cayleyToUHP 1 w ∈ upperHalfPlaneSet :=
      (bijOn_cayleyToUHP norm_one).mapsTo (mem_ball_zero_iff.mpr hlt)
    have hfe := hf.2.2 _ hz
    have hc := congrArg (cayleyToUHP 1) hfw
    rw [uhpToDiscConj_def, cayleyToUHP_uhpToDisc norm_one
      (TauCeti.add_I_ne_zero_of_im_nonneg (hf.2.1 hz).le)] at hc
    exact hfe hc
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
  have hI : I ∈ upperHalfPlaneSet := by simp
  have huniq : ∀ τ₁ τ₂ : OnePoint ℂ,
      TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
        (fun _ ↦ OnePoint.homeomorphSphere τ₁) atTop upperHalfPlaneSet →
      TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
        (fun _ ↦ OnePoint.homeomorphSphere τ₂) atTop upperHalfPlaneSet → τ₁ = τ₂ := by
    intro τ₁ τ₂ h1 h2
    exact OnePoint.homeomorphSphere.injective
      (tendsto_nhds_unique (h1.tendsto_at hI) (h2.tendsto_at hI))
  by_cases hw1 : w = 1
  · subst hw1
    have hdiv : ∀ K ⊆ upperHalfPlaneSet, IsCompact K → ∀ M : ℝ,
        ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, M < ‖f^[n] z‖ := by
      intro K hK hKcpt M
      have hcK : IsCompact (uhpToDisc 1 '' K) :=
        hKcpt.image_of_continuousOn ((differentiableOn_uhpToDisc_uhp 1).continuousOn.mono hK)
      have hcK_sub : uhpToDisc 1 '' K ⊆ ball (0 : ℂ) 1 := fun _ ⟨z, hzK, hz⟩ ↦
        hz ▸ (bijOn_uhpToDisc norm_one).mapsTo (hK hzK)
      let R : ℝ := max M 0 + 1
      have hR_pos : 0 < R := by dsimp [R]; positivity
      let δ : ℝ := min 1 R⁻¹
      have hδ_pos : 0 < δ := lt_min one_pos (inv_pos.mpr hR_pos)
      have hK_unif := (Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
          hw_conv (uhpToDisc 1 '' K) hcK_sub hcK)) δ hδ_pos
      obtain ⟨N, hN⟩ := eventually_atTop.mp hK_unif
      refine ⟨N, fun n hn z hzK ↦ ?_⟩
      have hz_uhp : z ∈ upperHalfPlaneSet := hK hzK
      have hu_mem : uhpToDisc 1 z ∈ uhpToDisc 1 '' K := ⟨z, hzK, rfl⟩
      have hu_ball : uhpToDisc 1 z ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc norm_one).mapsTo hz_uhp
      have hdist : ‖1 - g^[n] (uhpToDisc 1 z)‖ < δ := by
        simpa [Complex.dist_eq] using hN n hn (uhpToDisc 1 z) hu_mem
      have hgn_ball : g^[n] (uhpToDisc 1 z) ∈ ball (0 : ℂ) 1 := hgm.iterate n hu_ball
      have hden_ne : 1 - g^[n] (uhpToDisc 1 z) ≠ 0 := sub_ne_zero_of_mem_ball norm_one hgn_ball
      have hden_pos : 0 < ‖1 - g^[n] (uhpToDisc 1 z)‖ := norm_pos_iff.mpr hden_ne
      have hden_lt_inv : ‖1 - g^[n] (uhpToDisc 1 z)‖ < R⁻¹ :=
        hdist.trans_le (min_le_right _ _)
      have hden_lt_one : ‖1 - g^[n] (uhpToDisc 1 z)‖ < 1 :=
        hdist.trans_le (min_le_left _ _)
      have hnum_gt : 1 < ‖1 + g^[n] (uhpToDisc 1 z)‖ := by
        have hsum : (2 : ℂ) = (1 + g^[n] (uhpToDisc 1 z)) + (1 - g^[n] (uhpToDisc 1 z)) := by
          ring
        have htri : (2 : ℝ) ≤ ‖1 + g^[n] (uhpToDisc 1 z)‖ + ‖1 - g^[n] (uhpToDisc 1 z)‖ := by
          calc (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
            _ ≤ ‖1 + g^[n] (uhpToDisc 1 z)‖ + ‖1 - g^[n] (uhpToDisc 1 z)‖ := by
                rw [hsum]; exact norm_add_le _ _
        linarith
      have hit := iterate_apply_eq_cayley_uhpToDiscConj hf.2.1 n hz_uhp
      have hnorm_fn : ‖f^[n] z‖ =
          ‖1 + g^[n] (uhpToDisc 1 z)‖ / ‖1 - g^[n] (uhpToDisc 1 z)‖ := by
        rw [hit, cayleyToUHP_one, norm_div, norm_mul, Complex.norm_I, one_mul]
      have hR_lt : R < 1 / ‖1 - g^[n] (uhpToDisc 1 z)‖ := by
        rw [lt_div_iff₀ hden_pos]
        calc R * ‖1 - g^[n] (uhpToDisc 1 z)‖ < R * R⁻¹ :=
              mul_lt_mul_of_pos_left hden_lt_inv hR_pos
          _ = 1 := mul_inv_cancel₀ hR_pos.ne'
      have hdiv_lt : 1 / ‖1 - g^[n] (uhpToDisc 1 z)‖ <
          ‖1 + g^[n] (uhpToDisc 1 z)‖ / ‖1 - g^[n] (uhpToDisc 1 z)‖ :=
        div_lt_div_of_pos_right hnum_gt hden_pos
      have hM_lt : M < R := by dsimp [R]; linarith [le_max_left M 0]
      linarith
    have hsph := tendstoLocallyUniformlyOn_sphere_of_infty hdiv
    refine ⟨∞, ⟨Or.inl rfl, hsph, fun t ht ↦ (OnePoint.infty_ne_coe (t : ℂ) ht).elim,
      fun _ ↦ hdiv⟩, ?_⟩
    exact fun τ' ⟨_, hsph', _, _⟩ ↦ huniq τ' ∞ hsph' hsph
  · have him : (cayleyToUHP 1 w).im = 0 := by
      rw [im_cayleyToUHP_eq norm_one hw1, hw_norm, one_pow, sub_self, zero_div]
    let t : ℝ := (cayleyToUHP 1 w).re
    have hct : cayleyToUHP 1 w = (t : ℂ) := Complex.ext rfl (by rw [him, Complex.ofReal_im])
    have htend : TendstoLocallyUniformlyOn (fun n z ↦ f^[n] z) (fun _ ↦ (t : ℂ))
        atTop upperHalfPlaneSet := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
      intro K hK hKcpt
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hden_w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
      have hcont_w : ContinuousAt (cayleyToUHP 1) w :=
        ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
          (continuousAt_const.sub continuousAt_id) hden_w)
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont_w ε hε
      have hcK : IsCompact (uhpToDisc 1 '' K) :=
        hKcpt.image_of_continuousOn ((differentiableOn_uhpToDisc_uhp 1).continuousOn.mono hK)
      have hcK_sub : uhpToDisc 1 '' K ⊆ ball (0 : ℂ) 1 := fun _ ⟨z, hzK, hz⟩ ↦
        hz ▸ (bijOn_uhpToDisc norm_one).mapsTo (hK hzK)
      have hK_unif := (Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
          hw_conv (uhpToDisc 1 '' K) hcK_sub hcK)) δ hδ_pos
      refine hK_unif.mono fun n hn z hzK ↦ ?_
      have hz_uhp : z ∈ upperHalfPlaneSet := hK hzK
      have hu_mem : uhpToDisc 1 z ∈ uhpToDisc 1 '' K := ⟨z, hzK, rfl⟩
      have hit := iterate_apply_eq_cayley_uhpToDiscConj hf.2.1 n hz_uhp
      have hdist_u : dist (g^[n] (uhpToDisc 1 z)) w < δ := by
        simpa [dist_comm] using hn (uhpToDisc 1 z) hu_mem
      have hdist_f := hδ_spec hdist_u
      rw [← hit, hct, dist_comm] at hdist_f
      exact hdist_f
    have hsph := tendstoLocallyUniformlyOn_sphere_of_coe htend
    refine ⟨((t : ℂ) : OnePoint ℂ), ⟨Or.inr ⟨t, rfl⟩, hsph, fun t' ht' ↦ ?_,
      fun hinf ↦ (OnePoint.coe_ne_infty _ hinf).elim⟩, ?_⟩
    · have hteq : (t' : ℂ) = (t : ℂ) := OnePoint.coe_injective ht'.symm
      rwa [hteq]
    · exact fun τ' ⟨_, hsph', _, _⟩ ↦ huniq τ' ((t : ℂ) : OnePoint ℂ) hsph' hsph

/-- The unique boundary **Denjoy–Wolff point** `uhpDenjoyWolffPt f ∈ OnePoint ℂ` (lying in
`ℝ ∪ {∞}`) of a non-elliptic holomorphic self-map `f` of `upperHalfPlaneSet` (defaulting to `∞`
when `¬ IsNonEllipticUHP f`). -/
@[expose] noncomputable def uhpDenjoyWolffPt (f : ℂ → ℂ) : OnePoint ℂ := by
  classical
  exact if h : IsNonEllipticUHP f then Classical.choose (denjoy_wolff_uhp h).exists else ∞

/-- Definitional formula for `Complex.uhpDenjoyWolffPt`. -/
theorem uhpDenjoyWolffPt_def (f : ℂ → ℂ) :
    uhpDenjoyWolffPt f =
      @dite (OnePoint ℂ) (IsNonEllipticUHP f) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (denjoy_wolff_uhp h).exists) (fun _ ↦ ∞) := rfl

/-- Specification of `Complex.uhpDenjoyWolffPt` for any `IsNonEllipticUHP f`. -/
theorem IsNonEllipticUHP.uhpDenjoyWolffPt_spec {f : ℂ → ℂ} (hf : IsNonEllipticUHP f) :
    (uhpDenjoyWolffPt f = ∞ ∨ ∃ t : ℝ, uhpDenjoyWolffPt f = ((t : ℂ) : OnePoint ℂ)) ∧
    TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
      (fun _ ↦ OnePoint.homeomorphSphere (uhpDenjoyWolffPt f)) atTop upperHalfPlaneSet ∧
    (∀ t : ℝ, uhpDenjoyWolffPt f = ((t : ℂ) : OnePoint ℂ) →
      TendstoLocallyUniformlyOn (fun n z ↦ f^[n] z) (fun _ ↦ (t : ℂ)) atTop upperHalfPlaneSet) ∧
    (uhpDenjoyWolffPt f = ∞ → ∀ K ⊆ upperHalfPlaneSet, IsCompact K → ∀ M : ℝ,
      ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, M < ‖f^[n] z‖) := by
  classical
  have heq : uhpDenjoyWolffPt f = Classical.choose (denjoy_wolff_uhp hf).exists :=
    dite_eq_left_of_eq_true (eq_true hf)
  rw [heq]
  exact Classical.choose_spec (denjoy_wolff_uhp hf).exists

/-- Uniqueness characterization of `Complex.uhpDenjoyWolffPt` from pointwise spherical
convergence at a single point `z ∈ upperHalfPlaneSet`. -/
theorem IsNonEllipticUHP.uhpDenjoyWolffPt_eq_of_tendsto {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {τ : OnePoint ℂ}
    (htend : Tendsto (fun n : ℕ ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
      atTop (𝓝 (OnePoint.homeomorphSphere τ))) :
    uhpDenjoyWolffPt f = τ :=
  OnePoint.homeomorphSphere.injective
    (tendsto_nhds_unique (hf.uhpDenjoyWolffPt_spec.2.1.tendsto_at hz) htend)

/-- Uniqueness characterization of `Complex.uhpDenjoyWolffPt` from locally uniform spherical
convergence on `upperHalfPlaneSet`. -/
theorem IsNonEllipticUHP.uhpDenjoyWolffPt_eq {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    {τ : OnePoint ℂ}
    (hτ : TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
      (fun _ ↦ OnePoint.homeomorphSphere τ) atTop upperHalfPlaneSet) :
    uhpDenjoyWolffPt f = τ :=
  hf.uhpDenjoyWolffPt_eq_of_tendsto (show I ∈ upperHalfPlaneSet by simp) (hτ.tendsto_at (by simp))

/-- Positive infinite-limit Denjoy–Wolff witness: for any nonzero real `β`, the translation
`z ↦ z + β` is non-elliptic on `upperHalfPlaneSet`. -/
theorem isNonEllipticUHP_add_real {β : ℝ} (hβ : β ≠ 0) :
    IsNonEllipticUHP (fun z : ℂ ↦ z + (β : ℂ)) := by
  refine ⟨(differentiable_id.add_const (β : ℂ)).differentiableOn, ?_, ?_⟩
  · intro z hz
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hz
  · intro z _ h
    exact hβ (Complex.ofReal_injective (add_eq_left.mp h))

/-- For any nonzero real `β`, the Denjoy–Wolff point of `z ↦ z + β` is `∞`. -/
theorem uhpDenjoyWolffPt_add_real {β : ℝ} (hβ : β ≠ 0) :
    uhpDenjoyWolffPt (fun z : ℂ ↦ z + (β : ℂ)) = ∞ := by
  have hf := isNonEllipticUHP_add_real hβ
  rcases hf.uhpDenjoyWolffPt_spec.1 with hinf | ⟨t, ht⟩
  · exact hinf
  · exfalso
    have hlim := (hf.uhpDenjoyWolffPt_spec.2.2.1 t ht).tendsto_at
      (show I ∈ upperHalfPlaneSet by simp)
    have hit : ∀ n : ℕ, (fun z : ℂ ↦ z + (β : ℂ))^[n] I = I + ((n : ℕ) : ℂ) * (β : ℂ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 one_pos)
    obtain ⟨m, hm⟩ := exists_nat_gt ((|t| + 1) / |β|)
    set n : ℕ := max N m
    have hn_N : N ≤ n := le_max_left _ _
    have hn_m : m ≤ n := le_max_right _ _
    have hlt1 : ‖(fun z : ℂ ↦ z + (β : ℂ))^[n] I - (t : ℂ)‖ < 1 := by
      simpa [Complex.dist_eq] using hN n hn_N
    have hre_le : |((fun z : ℂ ↦ z + (β : ℂ))^[n] I - (t : ℂ)).re| < 1 :=
      (Complex.abs_re_le_norm _).trans_lt hlt1
    have hre_eq : ((fun z : ℂ ↦ z + (β : ℂ))^[n] I - (t : ℂ)).re = (n : ℝ) * β - t := by
      rw [hit n]
      simp
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_m
    have hbig : |t| + 1 < (n : ℝ) * |β| := by
      have h1 : (|t| + 1) / |β| < (n : ℝ) := hm.trans_le hm_le
      exact (div_lt_iff₀ hβ_pos).mp h1
    have hre_ge : 1 < |(n : ℝ) * β - t| := by
      have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * β) t
      rw [abs_mul, Nat.abs_cast] at htri
      linarith
    rw [hre_eq] at hre_le
    linarith

/-- Sharpness witness for `Complex.isNonEllipticUHP_add_real`: at `β = 0`, the identity map on
`upperHalfPlaneSet` is not non-elliptic. -/
theorem not_isNonEllipticUHP_id : ¬ IsNonEllipticUHP id := fun h ↦
  h.2.2 I (by simp) rfl

/-- Negative witness for `Complex.IsNonEllipticUHP`: the inversion `z ↦ -1 / z` maps
`upperHalfPlaneSet` holomorphically into itself, yet fixes `I ∈ upperHalfPlaneSet`, so it is
elliptic (`¬ IsNonEllipticUHP`). -/
theorem not_isNonEllipticUHP_neg_one_div :
    DifferentiableOn ℂ (fun z : ℂ ↦ -1 / z) upperHalfPlaneSet ∧
      MapsTo (fun z : ℂ ↦ -1 / z) upperHalfPlaneSet upperHalfPlaneSet ∧
      ¬ IsNonEllipticUHP (fun z : ℂ ↦ -1 / z) := by
  have hne : ∀ z ∈ upperHalfPlaneSet, z ≠ 0 := fun z hz h0 ↦ by
    have : 0 < z.im := hz
    simp [h0] at this
  refine ⟨(differentiableOn_const (-1 : ℂ)).div differentiableOn_id hne, fun z hz ↦ ?_, fun h ↦ ?_⟩
  · have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr (hne z hz)
    have him : 0 < (-1 / z).im := by
      rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hz hns
    exact him
  · have hfix := h.2.2 I (by simp)
    apply hfix
    field_simp [Complex.I_ne_zero]
    simp

/-- Finite real Denjoy–Wolff witness: `z ↦ z / 2` is non-elliptic on `upperHalfPlaneSet`. -/
theorem isNonEllipticUHP_half : IsNonEllipticUHP (fun z : ℂ ↦ z / 2) := by
  refine ⟨(differentiable_id.div_const 2).differentiableOn, fun z hz ↦ ?_, fun z hz h ↦ ?_⟩
  · change 0 < (z / 2).im
    rw [Complex.div_ofNat_im]
    exact half_pos hz
  · dsimp only at h
    have hz0 : z = 0 := by linear_combination -2 * h
    have him : 0 < z.im := hz
    simp [hz0] at him

/-- The Denjoy–Wolff point of `z ↦ z / 2` is `((0 : ℂ) : OnePoint ℂ)`. -/
theorem uhpDenjoyWolffPt_half :
    uhpDenjoyWolffPt (fun z : ℂ ↦ z / 2) = ((0 : ℂ) : OnePoint ℂ) := by
  have hit : ∀ n : ℕ, (fun z : ℂ ↦ z / 2)^[n] I = I / (2 : ℂ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; ring
  have hlim_c : Tendsto (fun n : ℕ ↦ (fun z : ℂ ↦ z / 2)^[n] I) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun n : ℕ ↦ ‖(fun z : ℂ ↦ z / 2)^[n] I‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
      ext n
      rw [hit n, norm_div, Complex.norm_I, norm_pow, Complex.norm_ofNat, one_div_pow]
    rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous (fun z : ℂ ↦ OnePoint.homeomorphSphere (z : OnePoint ℂ)) :=
    OnePoint.homeomorphSphere.continuous.comp OnePoint.continuous_coe
  exact isNonEllipticUHP_half.uhpDenjoyWolffPt_eq_of_tendsto (show I ∈ upperHalfPlaneSet by simp)
    (hcont.continuousAt.tendsto.comp hlim_c)

end DenjoyWolffUHP

end Complex
