/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.Symmetrization
public import PaperLib.Geometry.Convex.StarDualMixed.Dilation

import PaperLib.MeasureTheory.Function.RieszRearrangement
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Anisotropic Fractional and Endpoint Pólya–Szegő Inequalities

Anisotropic `s`-Hölder seminorms, the anisotropic hinge Riesz rearrangement inequality, endpoint
`L^∞` anisotropic Hölder Pólya–Szegő inequalities, Haddad–Ludwig `L^p` anisotropic fractional
Pólya–Szegő inequalities (`1 < p < ∞`, `0 < s < 1`), and aligned volume-preserving affine (`SL(E)`
plus translation) equality theorems on `W^{1,1}(E) ∩ W^{1,∞}(E)`.

## Main declarations

* `AnisotropicSobolev.continuousRep_eq_zero_iff`: `continuousRep u = 0 ↔ u = 0` on `W1p mu ⊤ ∞`.
* `Convex.anisoHolderPosSeminorm`, `Convex.anisoHolderNegSeminorm`,
  `Convex.anisoHolderSeminorm`, `Convex.anisoHolderNegSeminorm_eq_pos_neg_set`,
  `AnisotropicSobolev.anisoHolderSeminorm_eq_max`,
  `AnisotropicSobolev.bddAbove_anisoHolderPosSeminorm`, `bddAbove_anisoHolderNegSeminorm`,
  `bddAbove_anisoHolderSeminorm`, `max_continuousRep_sub_le_anisoHolderPosSeminorm`,
  `max_neg_continuousRep_sub_le_anisoHolderNegSeminorm`,
  `abs_continuousRep_sub_le_anisoHolderSeminorm`, `anisoHolderPosSeminorm_le_iff`,
  `anisoHolderNegSeminorm_le_iff`, `anisoHolderSeminorm_le_iff`.
* `Convex.setOf_toReal_erayGauge_lt_eq_interior_smul`,
  `Convex.volume_setOf_toReal_erayGauge_lt_eq`,
  `Convex.symmetrizedBall_setOf_toReal_erayGauge_lt`,
  `AnisotropicSobolev.volume_setOf_lt_continuousRep_lt_top`,
  `AnisotropicSobolev.lintegral_anisoHinge_schwarzFun_le`.
* `AnisotropicSobolev.anisoHolderPosSeminorm_schwarzFun_le`,
  `AnisotropicSobolev.anisoHolderNegSeminorm_schwarzFun_le`,
  `AnisotropicSobolev.anisoHolderSeminorm_schwarzFun_le`,
  `AnisotropicSobolev.lintegral_anisoGagliardoPos_schwarzFun_le`,
  `AnisotropicSobolev.lintegral_anisoGagliardoNeg_schwarzFun_le`,
  `AnisotropicSobolev.lintegral_anisoGagliardo_schwarzFun_le`.
* `AnisotropicSobolev.schwarzFun_schwarzSymmTop`,
  `Convex.isBoundedStarBody_symm_image_closedBall_aligned`,
  `AnisotropicSobolev.anisoHolderPosSeminorm_compAffineSL_schwarzSymmTop_eq`,
  `AnisotropicSobolev.anisoHolderNegSeminorm_compAffineSL_schwarzSymmTop_eq`,
  `AnisotropicSobolev.anisoHolderSeminorm_compAffineSL_schwarzSymmTop_eq`,
  `AnisotropicSobolev.lintegral_anisoGagliardo_compAffineSL_schwarzSymmTop_eq`.

## References

* Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*,
  arXiv:2601.05153 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace NNReal Pointwise

namespace AnisotropicSobolev

open TauCeti
open TauCeti (W1p)

/-! ### 1. Zero characterization for `continuousRep` -/

section ContinuousRepZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The canonical continuous representative of `u : W1p mu ⊤ ∞` vanishes identically if and only if
`u = 0`. -/
@[simp, grind =]
theorem continuousRep_eq_zero_iff (u : W1p mu ⊤ ∞) : continuousRep u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ W1p.ext_value (Lp.ext ?_), fun h ↦ by rw [h, continuousRep_zero]⟩
  have hv0 : (W1p.value (0 : W1p mu ⊤ ∞) : E → ℝ) =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)]
      (0 : E → ℝ) := by
    have hv : W1p.value (0 : W1p mu ⊤ ∞) = 0 := map_zero _
    rw [hv]; exact Lp.coeFn_zero ℝ ∞ (mu.restrict ((⊤ : Opens E) : Set E))
  have h1 := (continuousRep_ae_eq u).symm; rw [h0] at h1
  exact (h1.filter_mono (ae_mono Measure.restrict_le_self)).trans hv0.symm

end ContinuousRepZero
end AnisotropicSobolev

namespace Convex
/-! ### 2. Anisotropic `s`-Hölder seminorms and basic API -/

section AnisoHolderDefs
variable {E : Type*} [AddCommGroup E] [SMul ℝ E]

/-- Positive one-sided anisotropic `s`-Hölder seminorm of `f : E → ℝ` with respect to `K : Set E`:
`sSup { max (f x - f y) 0 / (erayGauge K (x - y)).toReal ^ s | x ≠ y }`. -/
def anisoHolderPosSeminorm (s : ℝ) (K : Set E) (f : E → ℝ) : ℝ :=
  sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
    max (f p.val.1 - f p.val.2) 0 / (erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ)

/-- Negative one-sided anisotropic `s`-Hölder seminorm of `f : E → ℝ` with respect to `K : Set E`:
`sSup { max (-(f x - f y)) 0 / (erayGauge K (x - y)).toReal ^ s | x ≠ y }`. -/
def anisoHolderNegSeminorm (s : ℝ) (K : Set E) (f : E → ℝ) : ℝ :=
  sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
    max (-(f p.val.1 - f p.val.2)) 0 / (erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ)

/-- Symmetric anisotropic `s`-Hölder seminorm of `f : E → ℝ` with respect to `K : Set E`:
`sSup { |f x - f y| / (erayGauge K (x - y)).toReal ^ s | x ≠ y }`. -/
def anisoHolderSeminorm (s : ℝ) (K : Set E) (f : E → ℝ) : ℝ :=
  sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
    |f p.val.1 - f p.val.2| / (erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ)

/-- Definitional formula for `Convex.anisoHolderPosSeminorm`. -/
theorem anisoHolderPosSeminorm_def (s : ℝ) (K : Set E) (f : E → ℝ) :
    anisoHolderPosSeminorm s K f = sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      max (f p.val.1 - f p.val.2) 0 /
        (erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := rfl

/-- Definitional formula for `Convex.anisoHolderNegSeminorm`. -/
theorem anisoHolderNegSeminorm_def (s : ℝ) (K : Set E) (f : E → ℝ) :
    anisoHolderNegSeminorm s K f = sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      max (-(f p.val.1 - f p.val.2)) 0 /
        (erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := rfl

/-- Definitional formula for `Convex.anisoHolderSeminorm`. -/
theorem anisoHolderSeminorm_def (s : ℝ) (K : Set E) (f : E → ℝ) :
    anisoHolderSeminorm s K f = sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      |f p.val.1 - f p.val.2| / (erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := rfl

/-- `anisoHolderPosSeminorm` is always nonnegative. -/
theorem anisoHolderPosSeminorm_nonneg (s : ℝ) (K : Set E) (f : E → ℝ) :
    0 ≤ anisoHolderPosSeminorm s K f := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- `anisoHolderNegSeminorm` is always nonnegative. -/
theorem anisoHolderNegSeminorm_nonneg (s : ℝ) (K : Set E) (f : E → ℝ) :
    0 ≤ anisoHolderNegSeminorm s K f := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- `anisoHolderSeminorm` is always nonnegative. -/
theorem anisoHolderSeminorm_nonneg (s : ℝ) (K : Set E) (f : E → ℝ) :
    0 ≤ anisoHolderSeminorm s K f := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

end AnisoHolderDefs

section AnisoHolderReflection
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Central-reflection duality between negative and positive anisotropic Hölder seminorms:
`anisoHolderNegSeminorm s K f = anisoHolderPosSeminorm s (-K) f`. -/
theorem anisoHolderNegSeminorm_eq_pos_neg_set (s : ℝ) (K : Set E) (f : E → ℝ) :
    anisoHolderNegSeminorm s K f = anisoHolderPosSeminorm s (-K) f := by
  rw [anisoHolderNegSeminorm_def, anisoHolderPosSeminorm_def]
  congr 1; ext q; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, hq⟩ ↦ ⟨⟨⟨y, x⟩, hxy.symm⟩, by simpa [neg_sub] using hq⟩,
    fun ⟨⟨⟨x, y⟩, hxy⟩, hq⟩ ↦ ⟨⟨⟨y, x⟩, hxy.symm⟩, by simpa [neg_sub] using hq⟩⟩

end AnisoHolderReflection

end Convex

namespace AnisotropicSobolev

open TauCeti (W1p)
open Convex

section AnisoHolderBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- For `u : W1p mu ⊤ ∞`, `s ∈ Ioo (0 : ℝ) 1`, and a bounded star body `K`, the off-diagonal
quotient set defining `anisoHolderSeminorm s K (continuousRep u)` is bounded above. -/
theorem bddAbove_anisoHolderSeminorm (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) :
    BddAbove ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      |continuousRep u p.val.1 - continuousRep u p.val.2| /
        (Convex.erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_continuousRep u
  obtain ⟨R, hR_pos, hR_sub⟩ := hK.exists_subset_closedBall
  refine ⟨max ((L : ℝ) * R) (2 * ‖W1p.value u‖), ?_⟩
  rintro _ ⟨⟨⟨x, y⟩, hxy⟩, -, rfl⟩; dsimp only
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set d : ℝ := ‖x - y‖ / R
  have hd_pos : 0 < d := div_pos hnorm_pos hR_pos
  have hgauge_ge : d ≤ (Convex.erayGauge K (x - y)).toReal := by
    have hle : ENNReal.ofReal d ≤ Convex.erayGauge K (x - y) :=
      (Convex.erayGauge_closedBall hR_pos (x - y)).symm.trans_le
        (Convex.erayGauge_anti hR_sub (x - y))
    exact (ENNReal.toReal_ofReal hd_pos.le).symm.trans_le
      (ENNReal.toReal_mono (hK.erayGauge_ne_top _) hle)
  have hrpow_ge : d ^ s ≤ (Convex.erayGauge K (x - y)).toReal ^ s :=
    Real.rpow_le_rpow hd_pos.le hgauge_ge hs.1.le
  rcases le_or_gt d 1 with hd1 | hd1
  · refine le_trans ?_ (le_max_left _ _)
    have hlip_xy : |continuousRep u x - continuousRep u y| ≤ (L : ℝ) * ‖x - y‖ := by
      have h := hL.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at h
    have hnorm_eq : ‖x - y‖ = R * d := by dsimp [d]; field_simp [hR_pos.ne']
    calc |continuousRep u x - continuousRep u y| / (Convex.erayGauge K (x - y)).toReal ^ s
        ≤ ((L : ℝ) * (R * d)) / d ^ s := by
          rw [← hnorm_eq]
          exact div_le_div₀ (mul_nonneg L.coe_nonneg hnorm_pos.le) hlip_xy
            (Real.rpow_pos_of_pos hd_pos s) hrpow_ge
      _ = (L : ℝ) * R * (d / d ^ s) := by ring
      _ = (L : ℝ) * R * d ^ (1 - s) := by
          congr 1
          rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
          nth_rw 1 [← Real.rpow_one d]
          rw [← Real.rpow_add hd_pos, sub_eq_add_neg]
      _ ≤ (L : ℝ) * R * 1 := by
          gcongr; exact Real.rpow_le_one hd_pos.le hd1 (sub_nonneg.2 hs.2.le)
      _ = (L : ℝ) * R := mul_one _
  · refine le_trans ?_ (le_max_right _ _)
    have hsup_xy : |continuousRep u x - continuousRep u y| ≤ 2 * ‖W1p.value u‖ := by
      calc |continuousRep u x - continuousRep u y|
          ≤ |continuousRep u x| + |continuousRep u y| := abs_sub _ _
        _ ≤ ‖W1p.value u‖ + ‖W1p.value u‖ :=
          add_le_add (abs_continuousRep_le u x) (abs_continuousRep_le u y)
        _ = 2 * ‖W1p.value u‖ := by ring
    exact (div_le_div₀ (by positivity) hsup_xy zero_lt_one
      ((Real.one_le_rpow hd1.le hs.1.le).trans hrpow_ge)).trans_eq (div_one _)

/-- For `u : W1p mu ⊤ ∞`, `s ∈ Ioo (0 : ℝ) 1`, and a bounded star body `K`, the off-diagonal
quotient set defining `anisoHolderPosSeminorm s K (continuousRep u)` is bounded above. -/
theorem bddAbove_anisoHolderPosSeminorm (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) :
    BddAbove ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      max (continuousRep u p.val.1 - continuousRep u p.val.2) 0 /
        (Convex.erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := by
  obtain ⟨M, hM⟩ := bddAbove_anisoHolderSeminorm u hs hK
  refine ⟨M, ?_⟩; rintro _ ⟨p, -, rfl⟩
  exact (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans (hM ⟨p, trivial, rfl⟩)

/-- For `u : W1p mu ⊤ ∞`, `s ∈ Ioo (0 : ℝ) 1`, and a bounded star body `K`, the off-diagonal
quotient set defining `anisoHolderNegSeminorm s K (continuousRep u)` is bounded above. -/
theorem bddAbove_anisoHolderNegSeminorm (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) :
    BddAbove ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      max (-(continuousRep u p.val.1 - continuousRep u p.val.2)) 0 /
        (Convex.erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := by
  obtain ⟨M, hM⟩ := bddAbove_anisoHolderSeminorm u hs hK
  refine ⟨M, ?_⟩; rintro _ ⟨p, -, rfl⟩
  exact (div_le_div_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans (hM ⟨p, trivial, rfl⟩)

/-- Decomposition of the symmetric anisotropic Hölder seminorm into the maximum of the positive and
negative one-sided seminorms. -/
theorem anisoHolderSeminorm_eq_max (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) :
    anisoHolderSeminorm s K (continuousRep u) =
      max (anisoHolderPosSeminorm s K (continuousRep u))
        (anisoHolderNegSeminorm s K (continuousRep u)) := by
  have hbdd_abs := bddAbove_anisoHolderSeminorm u hs hK
  have hbdd_pos := bddAbove_anisoHolderPosSeminorm u hs hK
  have hbdd_neg := bddAbove_anisoHolderNegSeminorm u hs hK
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [anisoHolderSeminorm_def]
    refine Real.sSup_le ?_ (le_trans (anisoHolderPosSeminorm_nonneg _ _ _) (le_max_left _ _))
    rintro _ ⟨p, -, rfl⟩; dsimp only
    rcases le_total 0 (continuousRep u p.val.1 - continuousRep u p.val.2) with h | h
    · rw [abs_of_nonneg h, ← max_eq_left h]
      exact (le_csSup hbdd_pos ⟨p, trivial, rfl⟩).trans (le_max_left _ _)
    · rw [abs_of_nonpos h, ← max_eq_left (neg_nonneg.2 h)]
      exact (le_csSup hbdd_neg ⟨p, trivial, rfl⟩).trans (le_max_right _ _)
  · rw [anisoHolderPosSeminorm_def]
    refine Real.sSup_le ?_ (anisoHolderSeminorm_nonneg _ _ _)
    rintro _ ⟨p, -, rfl⟩
    exact (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans (le_csSup hbdd_abs ⟨p, trivial, rfl⟩)
  · rw [anisoHolderNegSeminorm_def]
    refine Real.sSup_le ?_ (anisoHolderSeminorm_nonneg _ _ _)
    rintro _ ⟨p, -, rfl⟩
    exact (div_le_div_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans (le_csSup hbdd_abs ⟨p, trivial, rfl⟩)

/-- Sharp pointwise upper bound for positive increments of `continuousRep u` in terms of
`anisoHolderPosSeminorm`. -/
theorem max_continuousRep_sub_le_anisoHolderPosSeminorm (u : W1p mu ⊤ ∞) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K) (x y : E) :
    max (continuousRep u x - continuousRep u y) 0 ≤
      anisoHolderPosSeminorm s K (continuousRep u) * (Convex.erayGauge K (x - y)).toReal ^ s := by
  by_cases hxy : x = y
  · subst hxy; simp [Convex.erayGauge_zero_of_zero_mem hK.zero_mem, Real.zero_rpow hs.1.ne']
  · rw [← div_le_iff₀ (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos (sub_ne_zero.2 hxy)) s),
      anisoHolderPosSeminorm_def]
    exact le_csSup (bddAbove_anisoHolderPosSeminorm u hs hK) ⟨⟨(x, y), hxy⟩, trivial, rfl⟩

/-- Sharp pointwise upper bound for negative increments of `continuousRep u` in terms of
`anisoHolderNegSeminorm`. -/
theorem max_neg_continuousRep_sub_le_anisoHolderNegSeminorm (u : W1p mu ⊤ ∞) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K) (x y : E) :
    max (-(continuousRep u x - continuousRep u y)) 0 ≤
      anisoHolderNegSeminorm s K (continuousRep u) * (Convex.erayGauge K (x - y)).toReal ^ s := by
  have h := max_continuousRep_sub_le_anisoHolderPosSeminorm u hs hK.neg y x
  rwa [← anisoHolderNegSeminorm_eq_pos_neg_set, Convex.erayGauge_neg_set, neg_sub,
    ← neg_sub (continuousRep u x)] at h

/-- Sharp pointwise upper bound for symmetric increments of `continuousRep u` in terms of
`anisoHolderSeminorm`. -/
theorem abs_continuousRep_sub_le_anisoHolderSeminorm (u : W1p mu ⊤ ∞) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K) (x y : E) :
    |continuousRep u x - continuousRep u y| ≤
      anisoHolderSeminorm s K (continuousRep u) * (Convex.erayGauge K (x - y)).toReal ^ s := by
  by_cases hxy : x = y
  · subst hxy; simp [Convex.erayGauge_zero_of_zero_mem hK.zero_mem, Real.zero_rpow hs.1.ne']
  · rw [← div_le_iff₀ (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos (sub_ne_zero.2 hxy)) s),
      anisoHolderSeminorm_def]
    exact le_csSup (bddAbove_anisoHolderSeminorm u hs hK) ⟨⟨(x, y), hxy⟩, trivial, rfl⟩

/-- Characterization of upper bounds `anisoHolderPosSeminorm s K (continuousRep u) ≤ M` (`0 ≤ M`)
via pointwise anisotropic Hölder bounds on `E × E`. -/
theorem anisoHolderPosSeminorm_le_iff (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {M : ℝ} (hM : 0 ≤ M) :
    anisoHolderPosSeminorm s K (continuousRep u) ≤ M ↔
      ∀ x y : E, max (continuousRep u x - continuousRep u y) 0 ≤
        M * (Convex.erayGauge K (x - y)).toReal ^ s := by
  refine ⟨fun hle x y ↦ (max_continuousRep_sub_le_anisoHolderPosSeminorm u hs hK x y).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ENNReal.toReal_nonneg _)), fun hpt ↦ ?_⟩
  rw [anisoHolderPosSeminorm_def]; refine Real.sSup_le ?_ hM
  rintro _ ⟨⟨⟨x, y⟩, hxy⟩, -, rfl⟩; dsimp only
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos (sub_ne_zero.2 hxy)) s)]
  exact hpt x y

/-- Characterization of upper bounds `anisoHolderNegSeminorm s K (continuousRep u) ≤ M` (`0 ≤ M`)
via pointwise anisotropic Hölder bounds on `E × E`. -/
theorem anisoHolderNegSeminorm_le_iff (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {M : ℝ} (hM : 0 ≤ M) :
    anisoHolderNegSeminorm s K (continuousRep u) ≤ M ↔
      ∀ x y : E, max (-(continuousRep u x - continuousRep u y)) 0 ≤
        M * (Convex.erayGauge K (x - y)).toReal ^ s := by
  rw [anisoHolderNegSeminorm_eq_pos_neg_set, anisoHolderPosSeminorm_le_iff u hs hK.neg hM]
  exact ⟨fun h x y ↦ by simpa [neg_sub] using h y x, fun h x y ↦ by simpa [neg_sub] using h y x⟩

/-- Characterization of upper bounds `anisoHolderSeminorm s K (continuousRep u) ≤ M` (`0 ≤ M`)
via pointwise anisotropic Hölder bounds on `E × E`. -/
theorem anisoHolderSeminorm_le_iff (u : W1p mu ⊤ ∞) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) {M : ℝ} (hM : 0 ≤ M) :
    anisoHolderSeminorm s K (continuousRep u) ≤ M ↔
      ∀ x y : E, |continuousRep u x - continuousRep u y| ≤
        M * (Convex.erayGauge K (x - y)).toReal ^ s := by
  refine ⟨fun hle x y ↦ (abs_continuousRep_sub_le_anisoHolderSeminorm u hs hK x y).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ENNReal.toReal_nonneg _)), fun hpt ↦ ?_⟩
  rw [anisoHolderSeminorm_eq_max u hs hK]
  exact max_le
    ((anisoHolderPosSeminorm_le_iff u hs hK hM).2 fun x y ↦
      (max_le (le_abs_self _) (abs_nonneg _)).trans (hpt x y))
    ((anisoHolderNegSeminorm_le_iff u hs hK hM).2 fun x y ↦
      (max_le (neg_le_abs _) (abs_nonneg _)).trans (hpt x y))

end AnisoHolderBounds

end AnisotropicSobolev

/-! ### 3. Anisotropic Hinge Riesz Rearrangement Inequality -/

namespace Convex

private lemma isBoundedStarBody_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsBoundedStarBody K) {δ : ℝ} (hδ : 0 < δ) :
    IsBoundedStarBody (δ • K) := by
  let φ : E ≃L[ℝ] E :=
    { toFun := fun x ↦ δ • x, invFun := fun x ↦ δ⁻¹ • x
      map_add' := fun x y ↦ smul_add δ x y, map_smul' := fun c x ↦ smul_comm δ c x
      left_inv := fun x ↦ inv_smul_smul₀ hδ.ne' x, right_inv := fun x ↦ smul_inv_smul₀ hδ.ne' x
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have himg : φ '' K = δ • K := by ext x; simp [φ, mem_smul_set]
  rw [← himg]; exact hK.image_continuousLinearEquiv φ

/-- For a bounded star body `K` and `0 < δ`, the strict gauge sublevel set
`{z | (erayGauge K z).toReal < δ}` equals `interior (δ • K)`. -/
theorem setOf_toReal_erayGauge_lt_eq_interior_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsBoundedStarBody K) {δ : ℝ} (hδ : 0 < δ) :
    {z : E | (erayGauge K z).toReal < δ} = interior (δ • K) := by
  have hδK := isBoundedStarBody_smul_pos hK hδ
  rw [hδK.interior_eq_setOf_erayGauge_lt_one]; ext z; simp only [mem_ofPred_eq]
  let c : ℝ≥0 := ⟨δ, hδ.le⟩
  have hsmul : (erayGauge (δ • K) z).toReal = δ⁻¹ * (erayGauge K z).toReal := by
    change (erayGauge ((c : ℝ) • K) z).toReal = (c : ℝ)⁻¹ * (erayGauge K z).toReal
    rw [erayGauge_smul_set_pos K (show 0 < c from hδ) z, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.coe_toReal]
  rw [hsmul, inv_mul_lt_iff₀ hδ, mul_one]

section HingeRieszSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a bounded star body `K` and `0 < δ`, `{z | (erayGauge K z).toReal < δ}` has Lebesgue
measure `volume (δ • K) < ⊤`. -/
theorem volume_setOf_toReal_erayGauge_lt_eq {K : Set E} (hK : IsBoundedStarBody K)
    {δ : ℝ} (hδ : 0 < δ) :
    volume {z : E | (erayGauge K z).toReal < δ} = volume (δ • K) ∧
      volume (δ • K) < ⊤ := by
  have hδK := isBoundedStarBody_smul_pos hK hδ
  refine ⟨?_, hδK.volume_lt_top⟩
  rw [setOf_toReal_erayGauge_lt_eq_interior_smul hK hδ]
  refine le_antisymm (measure_mono interior_subset) ?_
  let c : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    dsimp [c]
    have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have hsub_int : ∀ n, c n • closure (δ • K) ⊆ interior (δ • K) := fun n x ⟨y, hyQ, hxy⟩ ↦ by
    subst hxy
    rw [hδK.closure_eq_setOf_erayGauge_le_one, mem_ofPred_eq] at hyQ
    rw [hδK.interior_eq_setOf_erayGauge_lt_one, mem_ofPred_eq]
    let cn : ℝ≥0 := ⟨c n, (hc_pos n).le⟩
    have hsmul : (erayGauge (δ • K) (c n • y)).toReal =
        c n * (erayGauge (δ • K) y).toReal := by
      change (erayGauge (δ • K) ((cn : ℝ) • y)).toReal =
        (cn : ℝ) * (erayGauge (δ • K) y).toReal
      rw [erayGauge_smul_pos (δ • K) (show 0 < cn from hc_pos n), ENNReal.toReal_mul,
        ENNReal.coe_toReal]
    rw [hsmul]
    exact (mul_le_mul_of_nonneg_left hyQ (hc_pos n).le).trans_lt
      (by simpa [c] using sub_lt_self (1 : ℝ) (by positivity))
  have hvol_smul : ∀ n, ENNReal.ofReal (c n ^ Module.finrank ℝ E) * volume (δ • K) ≤
      volume (interior (δ • K)) := fun n ↦ by
    calc ENNReal.ofReal (c n ^ Module.finrank ℝ E) * volume (δ • K)
        = ENNReal.ofReal |c n ^ Module.finrank ℝ E| * volume (closure (δ • K)) := by
          rw [abs_of_nonneg (pow_nonneg (hc_pos n).le _), hδK.volume_eq_volume_closure]
      _ = volume (c n • closure (δ • K)) := by rw [Measure.addHaar_smul]
      _ ≤ volume (interior (δ • K)) := measure_mono (hsub_int n)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
          fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by ext n; push_cast; ring
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa [c] using tendsto_const_nhds.sub h0
  have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c n ^ Module.finrank ℝ E)) atTop (𝓝 1) := by
    have hpow_real : Tendsto (fun n : ℕ ↦ c n ^ Module.finrank ℝ E) atTop (𝓝 1) := by
      simpa only [one_pow] using hc_lim.pow (Module.finrank ℝ E)
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp hpow_real
    rwa [ENNReal.ofReal_one] at h1
  exact le_of_tendsto'
    (by simpa only [one_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hδK.volume_lt_top.ne))
    hvol_smul

/-- The symmetrized ball of `{z | (erayGauge K z).toReal < δ}` (`0 < δ`) equals
`{z | (erayGauge (symmetrizedBall volume K) z).toReal < δ}`. -/
theorem symmetrizedBall_setOf_toReal_erayGauge_lt {K : Set E} (hK : IsBoundedStarBody K)
    {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.symmetrizedBall volume {z : E | (erayGauge K z).toReal < δ} =
      {z : E | (erayGauge (MeasureTheory.symmetrizedBall volume K) z).toReal < δ} := by
  set V : Set E := {z : E | (erayGauge K z).toReal < δ}
  set Kstar : Set E := MeasureTheory.symmetrizedBall volume K
  set Vstar : Set E := {z : E | (erayGauge Kstar z).toReal < δ}
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hV_univ : V = Set.univ := by
      ext z; rw [Subsingleton.elim z 0]
      simp [V, erayGauge_zero_of_zero_mem hK.zero_mem, hδ]
    have hVstar_univ : Vstar = Set.univ := by
      ext z; rw [Subsingleton.elim z 0]
      have h0 : erayGauge Kstar 0 = 0 :=
        erayGauge_zero_of_zero_mem hK.symmetrizedBall.zero_mem
      simp [Vstar, h0, hδ]
    rw [hV_univ, hVstar_univ]; ext z
    simp [MeasureTheory.mem_symmetrizedBall_iff, norm_of_subsingleton,
      isOpen_univ.measure_pos volume univ_nonempty]
  · obtain ⟨R, hR_nn, hR_eq⟩ :=
      (volume : Measure E).exists_nonneg_addHaar_ball_eq hK.volume_lt_top.ne
    have hR_pos : 0 < R := by
      rcases eq_or_lt_of_le hR_nn with rfl | hpos
      · exfalso; have h0 := hK.volume_pos; rw [← hR_eq, ball_zero, measure_empty] at h0
        exact lt_irrefl 0 h0
      · exact hpos
    have hKstar : Kstar = ball (0 : E) R :=
      MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume hR_eq
    have hVstar_ball : Vstar = ball (0 : E) (δ * R) := by
      ext z; simp only [Vstar, hKstar, mem_ofPred_eq, erayGauge_ball hR_pos,
        ENNReal.toReal_ofReal (div_nonneg (norm_nonneg z) hR_pos.le),
        div_lt_iff₀ hR_pos, mem_ball_zero_iff]
    have hball_smul : ball (0 : E) (δ * R) = δ • ball (0 : E) R := by
      ext z; simp only [mem_ball_zero_iff, mem_smul_set]
      refine ⟨fun hz ↦ ⟨δ⁻¹ • z, ?_, smul_inv_smul₀ hδ.ne' z⟩, fun ⟨w, hw, hwz⟩ ↦ ?_⟩
      · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), inv_mul_lt_iff₀ hδ]
      · rw [← hwz, norm_smul, Real.norm_of_nonneg hδ.le]; exact mul_lt_mul_of_pos_left hw hδ
    have hvol_ball : volume (ball (0 : E) (δ * R)) = volume V := by
      rw [hball_smul, Measure.addHaar_smul, hR_eq, ← Measure.addHaar_smul,
        (volume_setOf_toReal_erayGauge_lt_eq hK hδ).1]
    rw [hVstar_ball]
    exact MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume hvol_ball

end HingeRieszSets

end Convex

namespace AnisotropicSobolev

open TauCeti (W1p)
open Convex

section HingeRiesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Markov's inequality for strict superlevel sets of `continuousRep u` when
`W1p.value u ∈ L¹(volume)`: for every `t > 0`, `volume {z | t < continuousRep u z} < ⊤`. -/
theorem volume_setOf_lt_continuousRep_lt_top (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) {t : ℝ} (ht : 0 < t) :
    volume {z : E | t < continuousRep u z} < ⊤ := by
  have hf1 : Integrable (continuousRep u) volume :=
    memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
  have hsub : {z : E | t < continuousRep u z} ⊆
      {z : E | ENNReal.ofReal t ≤ ‖continuousRep u z‖ₑ} := fun z hz ↦ by
    rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (lt_of_lt_of_le hz (le_abs_self _)).le
  exact ((measure_mono hsub).trans (meas_ge_le_lintegral_div hf1.aestronglyMeasurable.eNorm
    (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top)).trans_lt
    (ENNReal.div_lt_top hf1.hasFiniteIntegral.ne (ENNReal.ofReal_pos.2 ht).ne')

private lemma ofReal_sub_sub_eq_lintegral_indicator {a b r : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (a - b - r) =
      ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | b ≤ s ∧ s + r < a}.indicator (1 : ℝ → ℝ≥0∞) s := by
  have hmeas : MeasurableSet {s : ℝ | b ≤ s ∧ s + r < a} :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt (measurable_id.add_const r) measurable_const)
  rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hset : {s : ℝ | 0 ≤ s ∧ s + r < a} ∩ Ioi 0 = Ioo 0 (a - r) := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨⟨_, h2⟩, h0⟩ ↦ ⟨h0, lt_sub_iff_add_lt.2 h2⟩,
        fun ⟨h0, h2⟩ ↦ ⟨⟨h0.le, lt_sub_iff_add_lt.1 h2⟩, h0⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero, sub_zero]
  · have hset : {s : ℝ | b ≤ s ∧ s + r < a} ∩ Ioi 0 = Ico b (a - r) := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, Set.mem_Ico]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, lt_sub_iff_add_lt.2 h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_sub_iff_add_lt.1 h2⟩, hb_pos.trans_le h1⟩⟩
    rw [hset, Real.volume_Ico, sub_right_comm]

private lemma lintegral_riesz_compl_eq_sub {A W B : Set E} (hA : MeasurableSet A)
    (hW : MeasurableSet W) (hB : MeasurableSet B) (hAfin : volume A ≠ ∞) (hWfin : volume W ≠ ∞) :
    (∫⁻ x : E, ∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * Bᶜ.indicator 1 y) =
      volume A * volume W - ∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * B.indicator 1 y := by
  have hmBc : Measurable fun p : E × E ↦
      A.indicator (1 : E → ℝ≥0∞) p.1 * W.indicator 1 (p.1 - p.2) * Bᶜ.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hW).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hB.compl).comp measurable_snd)
  have hsum :
      (∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * Bᶜ.indicator 1 y) +
      (∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * B.indicator 1 y) =
      volume A * volume W := by
    rw [← lintegral_add_left (Measurable.lintegral_prod_right' hmBc)]
    have hinner : ∀ x : E,
        ((∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * Bᶜ.indicator 1 y) +
         ∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * B.indicator 1 y) =
        A.indicator (1 : E → ℝ≥0∞) x * volume W := fun x ↦ by
      rw [← lintegral_add_left (show Measurable fun y : E ↦
          A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * Bᶜ.indicator 1 y
          from hmBc.comp (measurable_const.prodMk measurable_id))]
      have hpt : ∀ y : E,
          A.indicator (1 : E → ℝ≥0∞) x * W.indicator 1 (x - y) * Bᶜ.indicator 1 y +
          A.indicator 1 x * W.indicator 1 (x - y) * B.indicator 1 y =
          A.indicator 1 x * W.indicator 1 (x - y) := fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]
      simp_rw [hpt]
      rw [lintegral_const_mul _ (show Measurable fun y : E ↦ W.indicator (1 : E → ℝ≥0∞) (x - y)
            from (measurable_const.indicator hW).comp (measurable_const.sub measurable_id)),
        lintegral_sub_left_eq_self (W.indicator (1 : E → ℝ≥0∞)) x, lintegral_indicator_one hW]
    simp_rw [hinner]
    have hmul : (∫⁻ a : E, A.indicator (1 : E → ℝ≥0∞) a * volume W) =
        (∫⁻ a : E, A.indicator (1 : E → ℝ≥0∞) a) * volume W :=
      lintegral_mul_const (volume W) (measurable_const.indicator hA)
    rw [hmul, lintegral_indicator_one hA]
  exact ENNReal.eq_sub_of_add_eq
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hAfin hWfin) (hsum ▸ le_add_self)) hsum

private lemma lintegral_set_hinge_eq {W : Set E} (hW : MeasurableSet W) {g : E → ℝ}
    (hg : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (r : ℝ) :
    (∫⁻ x : E, ∫⁻ y : E, W.indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (g x - g y - r)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ y : E,
        {z | s + r < g z}.indicator (1 : E → ℝ≥0∞) x *
          W.indicator 1 (x - y) * {z | s < g z}ᶜ.indicator 1 y := by
  let F : (E × E) × ℝ → ℝ≥0∞ := fun q ↦ W.indicator (1 : E → ℝ≥0∞) (q.1.1 - q.1.2) *
    {s : ℝ | g q.1.2 ≤ s ∧ s + r < g q.1.1}.indicator (1 : ℝ → ℝ≥0∞) q.2
  have hS : MeasurableSet {q : (E × E) × ℝ | g q.1.2 ≤ q.2 ∧ q.2 + r < g q.1.1} :=
    (measurableSet_le (hg.comp (measurable_snd.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt (measurable_snd.add_const r) (hg.comp (measurable_fst.comp measurable_fst)))
  have hFm : Measurable F := by
    have h2 : (fun q : (E × E) × ℝ ↦
        {s : ℝ | g q.1.2 ≤ s ∧ s + r < g q.1.1}.indicator (1 : ℝ → ℝ≥0∞) q.2) =
        {q : (E × E) × ℝ | g q.1.2 ≤ q.2 ∧ q.2 + r < g q.1.1}.indicator 1 := by
      ext q; simp [Set.indicator]
    exact ((measurable_const.indicator hW).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).mul
      (h2 ▸ measurable_const.indicator hS)
  have hm_lhs : Measurable fun xy : E × E ↦
      W.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) * ENNReal.ofReal (g xy.1 - g xy.2 - r) :=
    ((measurable_const.indicator hW).comp (measurable_fst.sub measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).sub_const r))
  rw [← lintegral_prod _ hm_lhs.aemeasurable]
  have hpt : ∀ xy : E × E,
      W.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) * ENNReal.ofReal (g xy.1 - g xy.2 - r) =
        ∫⁻ s in Ioi (0 : ℝ), F (xy, s) := fun xy ↦ by
    rw [ofReal_sub_sub_eq_lintegral_indicator (hg_nn xy.2),
      ← lintegral_const_mul _ (show Measurable fun s : ℝ ↦
        {s : ℝ | g xy.2 ≤ s ∧ s + r < g xy.1}.indicator (1 : ℝ → ℝ≥0∞) s from
        measurable_const.indicator ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt (measurable_id.add_const r) measurable_const)))]
  rw [lintegral_congr hpt, lintegral_lintegral_swap hFm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [lintegral_prod (fun xy : E × E ↦ F (xy, s))
    (show Measurable fun xy : E × E ↦ F (xy, s) from
      hFm.comp (measurable_id.prodMk measurable_const)).aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_; dsimp only [F]
  by_cases h1 : s + r < g x <;> by_cases h2 : s < g y <;> by_cases h3 : x - y ∈ W <;>
    simp [h1, h2, h3, not_lt.1, not_le.2]

/-- **Anisotropic Hinge Riesz Rearrangement Inequality**: for any bounded star body `K`, scales
`0 < δ` and `0 < r`, and `u : W1p (volume : Measure E) ⊤ ∞` with `W1p.value u ∈ L¹(volume)` and
`0 ≤ᵐ[volume] W1p.value u`, simultaneous Schwarz symmetrization of `u` and `K` decreases the
anisotropic hinge integral. -/
theorem lintegral_anisoHinge_schwarzFun_le {K : Set E} (hK : Convex.IsBoundedStarBody K)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    (∫⁻ x : E, ∫⁻ y : E,
        {z : E | (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) z).toReal < δ}.indicator
          (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (schwarzFun u x - schwarzFun u y - r)) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        {z : E | (Convex.erayGauge K z).toReal < δ}.indicator
          (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (continuousRep u x - continuousRep u y - r) := by
  set V : Set E := {z : E | (Convex.erayGauge K z).toReal < δ}
  set Kstar : Set E := MeasureTheory.symmetrizedBall volume K
  set Vstar : Set E := {z : E | (Convex.erayGauge Kstar z).toReal < δ}
  have hVm : MeasurableSet V :=
    (isOpen_lt hK.continuous_erayGauge_ambient continuous_const).measurableSet
  have hVstarm : MeasurableSet Vstar :=
    (isOpen_lt hK.symmetrizedBall.continuous_erayGauge_ambient continuous_const).measurableSet
  have hV_symm : MeasureTheory.symmetrizedBall volume V = Vstar :=
    symmetrizedBall_setOf_toReal_erayGauge_lt hK hδ
  have hV_vol := volume_setOf_toReal_erayGauge_lt_eq hK hδ
  have hV_fin : volume V ≠ ∞ := (hV_vol.1.trans_lt hV_vol.2).ne
  have hVstar_vol : volume Vstar = volume V := by
    rw [← hV_symm, MeasureTheory.measure_symmetrizedBall]
  have hf_meas : Measurable (continuousRep u) := (continuous_continuousRep u).measurable
  have hfS_meas : Measurable (schwarzFun u) := (continuous_schwarzFun u).measurable
  have hfS_ne_top : ∀ x,
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (continuousRep u y)) x ≠ ∞ := by
    intro x
    have hle : TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (continuousRep u y)) x ≤ ENNReal.ofReal ‖W1p.value u‖ :=
      (TauCeti.schwarzRearrangement_le_essSup volume _ x).trans
        (essSup_le_of_ae_le _ (.of_forall fun y ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_continuousRep_le u y))))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hsuper : ∀ t : ℝ, 0 < t →
      {z : E | t < schwarzFun u z} =
        MeasureTheory.symmetrizedBall volume {z : E | t < continuousRep u z} := fun t ht ↦ by
    ext x
    rw [mem_ofPred_eq, MeasureTheory.mem_symmetrizedBall_iff, schwarzFun_def,
      ← ENNReal.ofReal_lt_iff_lt_toReal ht.le (hfS_ne_top x), TauCeti.lt_schwarzRearrangement_iff]
    refine iff_of_eq (congrArg (fun S ↦ volume (ball (0 : E) ‖x‖) < volume S) ?_)
    ext y; simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  rw [lintegral_set_hinge_eq hVstarm hfS_meas (schwarzFun_nonneg u) r,
    lintegral_set_hinge_eq hVm hf_meas (continuousRep_nonneg_of_ae u hnn) r]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  have hsr : 0 < s + r := add_pos hs hr
  have hA_m : MeasurableSet {z : E | s + r < continuousRep u z} :=
    measurableSet_lt measurable_const hf_meas
  have hB_m : MeasurableSet {z : E | s < continuousRep u z} :=
    measurableSet_lt measurable_const hf_meas
  have hAs_m : MeasurableSet {z : E | s + r < schwarzFun u z} :=
    measurableSet_lt measurable_const hfS_meas
  have hBs_m : MeasurableSet {z : E | s < schwarzFun u z} :=
    measurableSet_lt measurable_const hfS_meas
  have hA_eq := hsuper (s + r) hsr
  have hB_eq := hsuper s hs
  have hA_fin : volume {z : E | s + r < continuousRep u z} ≠ ∞ :=
    (volume_setOf_lt_continuousRep_lt_top u hv1 hsr).ne
  have hAs_vol : volume {z : E | s + r < schwarzFun u z} =
      volume {z : E | s + r < continuousRep u z} := by
    rw [hA_eq, MeasureTheory.measure_symmetrizedBall]
  rw [lintegral_riesz_compl_eq_sub hAs_m hVstarm hBs_m (hAs_vol ▸ hA_fin) (hVstar_vol ▸ hV_fin),
    lintegral_riesz_compl_eq_sub hA_m hVm hB_m hA_fin hV_fin, hAs_vol, hVstar_vol]
  refine tsub_le_tsub_left ?_ _
  have hriesz := MeasureTheory.lintegral_indicator_riesz_le_symmetrizedBall
    hA_m.nullMeasurableSet hVm.nullMeasurableSet hB_m.nullMeasurableSet
  rwa [hV_symm, ← hA_eq, ← hB_eq] at hriesz

end HingeRiesz

/-! ### 4. Endpoint `L^∞` Anisotropic Hölder Pólya–Szegő Inequalities -/

section EndpointPolyaSzego

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[simp]
private lemma neg_symmetrizedBall (K : Set E) :
    -(MeasureTheory.symmetrizedBall (volume : Measure E) K) =
      MeasureTheory.symmetrizedBall volume K := by
  ext x; simp [MeasureTheory.mem_symmetrizedBall_iff]

@[simp]
private lemma symmetrizedBall_neg (K : Set E) :
    MeasureTheory.symmetrizedBall (volume : Measure E) (-K) =
      MeasureTheory.symmetrizedBall volume K := by
  have hneg : (-K : Set E) = (-1 : ℝ) • K := by ext x; simp
  have hvol : (volume : Measure E) (-K) = volume K := by
    rw [hneg, Measure.addHaar_smul, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul]
  simp [MeasureTheory.symmetrizedBall_def, hvol]

/-- **Positive-part endpoint anisotropic Hölder Pólya–Szegő inequality**: for `s ∈ Ioo (0 : ℝ) 1`,
a bounded star body `K`, and a nonnegative `u ∈ W^{1,1}(E) ∩ W^{1,∞}(E)` (`W1p.value u ∈ L¹`),
`anisoHolderPosSeminorm s (symmetrizedBall volume K) (schwarzFun u) ≤
  anisoHolderPosSeminorm s K (continuousRep u)`. -/
theorem anisoHolderPosSeminorm_schwarzFun_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    anisoHolderPosSeminorm s (MeasureTheory.symmetrizedBall volume K) (schwarzFun u) ≤
      anisoHolderPosSeminorm s K (continuousRep u) := by
  set Kstar : Set E := MeasureTheory.symmetrizedBall volume K
  set M : ℝ := anisoHolderPosSeminorm s K (continuousRep u)
  have hM_nn : 0 ≤ M := anisoHolderPosSeminorm_nonneg s K (continuousRep u)
  have hKstar : Convex.IsBoundedStarBody Kstar := hK.symmetrizedBall
  rw [← continuousRep_schwarzSymmTop u]
  refine (anisoHolderPosSeminorm_le_iff (schwarzSymmTop u) hs hKstar hM_nn).2 fun x₀ y₀ ↦ ?_
  rw [continuousRep_schwarzSymmTop]
  by_contra! hgt
  have hpos_diff : 0 < schwarzFun u x₀ - schwarzFun u y₀ := by
    have h0 : 0 ≤ M * (Convex.erayGauge Kstar (x₀ - y₀)).toReal ^ s :=
      mul_nonneg hM_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    rcases le_total (schwarzFun u x₀ - schwarzFun u y₀) 0 with hle | hge
    · rw [max_eq_right hle] at hgt; linarith
    · rw [max_eq_left hge] at hgt; linarith
  rw [max_eq_left hpos_diff.le] at hgt
  set d₀ : ℝ := (Convex.erayGauge Kstar (x₀ - y₀)).toReal
  set η : ℝ := schwarzFun u x₀ - schwarzFun u y₀ - M * d₀ ^ s
  have hη_pos : 0 < η := sub_pos.2 hgt
  have hcont_pow : ContinuousAt (fun t : ℝ ↦ M * t ^ s) d₀ :=
    continuousAt_const.mul (Real.continuousAt_rpow_const d₀ s (Or.inr hs.1.le))
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.continuousAt_iff.1 hcont_pow (η / 2) (half_pos hη_pos)
  set δ : ℝ := d₀ + ρ / 2
  have hδ_gt_d₀ : d₀ < δ := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := ENNReal.toReal_nonneg.trans_lt hδ_gt_d₀
  have hMδ_lt : M * δ ^ s < M * d₀ ^ s + η / 2 := by
    have hdist : dist δ d₀ < ρ := by
      rw [Real.dist_eq, show δ - d₀ = ρ / 2 by ring, abs_of_pos (half_pos hρ_pos)]
      exact half_lt_self hρ_pos
    have h := hρ hdist
    rw [Real.dist_eq, abs_lt] at h; linarith
  set r : ℝ := M * δ ^ s + η / 4
  have hr_pos : 0 < r := by
    have : 0 ≤ M * δ ^ s := mul_nonneg hM_nn (Real.rpow_nonneg hδ_pos.le _)
    dsimp [r]; linarith
  have hx₀_hinge : η / 8 < schwarzFun u x₀ - schwarzFun u y₀ - r := by
    dsimp [r, η] at hMδ_lt ⊢; linarith
  set V : Set E := {z : E | (Convex.erayGauge K z).toReal < δ}
  set Vstar : Set E := {z : E | (Convex.erayGauge Kstar z).toReal < δ}
  have hrhs_zero : (∫⁻ x : E, ∫⁻ y : E, V.indicator (1 : E → ℝ≥0∞) (x - y) *
      ENNReal.ofReal (continuousRep u x - continuousRep u y - r)) = 0 := by
    have hpt : ∀ x y : E, V.indicator (1 : E → ℝ≥0∞) (x - y) *
        ENNReal.ofReal (continuousRep u x - continuousRep u y - r) = 0 := fun x y ↦ by
      by_cases hxy : x - y ∈ V
      · have hle_Mδ : continuousRep u x - continuousRep u y ≤ M * δ ^ s :=
          ((le_max_left _ 0).trans (max_continuousRep_sub_le_anisoHolderPosSeminorm u hs hK x y)
            ).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ENNReal.toReal_nonneg (le_of_lt hxy) hs.1.le) hM_nn)
        rw [ENNReal.ofReal_of_nonpos (by dsimp [r]; linarith), mul_zero]
      · rw [indicator_of_notMem hxy, zero_mul]
    simp_rw [hpt]; simp
  set U : Set (E × E) := {p : E × E | (Convex.erayGauge Kstar (p.1 - p.2)).toReal < δ ∧
    η / 8 < schwarzFun u p.1 - schwarzFun u p.2 - r}
  have hU_open : IsOpen U :=
    (isOpen_lt (hKstar.continuous_erayGauge_ambient.comp (continuous_fst.sub continuous_snd))
      continuous_const).inter (isOpen_lt continuous_const
        ((((continuous_schwarzFun u).comp continuous_fst).sub
          ((continuous_schwarzFun u).comp continuous_snd)).sub continuous_const))
  have hU_pos : 0 < (volume.prod (volume : Measure E)) U :=
    hU_open.measure_pos (volume.prod volume) ⟨(x₀, y₀), hδ_gt_d₀, hx₀_hinge⟩
  have hlhs_pos : 0 < ∫⁻ x : E, ∫⁻ y : E, Vstar.indicator (1 : E → ℝ≥0∞) (x - y) *
      ENNReal.ofReal (schwarzFun u x - schwarzFun u y - r) := by
    have hm_prod : Measurable fun p : E × E ↦ Vstar.indicator (1 : E → ℝ≥0∞) (p.1 - p.2) *
        ENNReal.ofReal (schwarzFun u p.1 - schwarzFun u p.2 - r) :=
      ((measurable_const.indicator
        (isOpen_lt hKstar.continuous_erayGauge_ambient continuous_const).measurableSet).comp
        (measurable_fst.sub measurable_snd)).mul (ENNReal.measurable_ofReal.comp
          ((((continuous_schwarzFun u).measurable.comp measurable_fst).sub
            ((continuous_schwarzFun u).measurable.comp measurable_snd)).sub_const r))
    rw [← lintegral_prod _ hm_prod.aemeasurable]
    have hlow : ∀ p : E × E, U.indicator (fun _ ↦ ENNReal.ofReal (η / 8)) p ≤
        Vstar.indicator (1 : E → ℝ≥0∞) (p.1 - p.2) *
          ENNReal.ofReal (schwarzFun u p.1 - schwarzFun u p.2 - r) := fun p ↦ by
      by_cases hp : p ∈ U
      · rw [indicator_of_mem hp, indicator_of_mem (show p.1 - p.2 ∈ Vstar from hp.1),
          Pi.one_apply, one_mul]
        exact ENNReal.ofReal_le_ofReal hp.2.le
      · rw [indicator_of_notMem hp]; exact zero_le
    refine lt_of_lt_of_le ?_ (lintegral_mono hlow)
    rw [lintegral_indicator_const hU_open.measurableSet]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hU_pos.ne'
  exact lt_irrefl (0 : ℝ≥0∞)
    (hlhs_pos.trans_le ((lintegral_anisoHinge_schwarzFun_le hK hδ_pos hr_pos u hv1 hnn).trans_eq
      hrhs_zero))

/-- **Negative-part endpoint anisotropic Hölder Pólya–Szegő inequality**: for `s ∈ Ioo (0 : ℝ) 1`,
a bounded star body `K`, and a nonnegative `u ∈ W^{1,1}(E) ∩ W^{1,∞}(E)` (`W1p.value u ∈ L¹`),
`anisoHolderNegSeminorm s (symmetrizedBall volume K) (schwarzFun u) ≤
  anisoHolderNegSeminorm s K (continuousRep u)`. -/
theorem anisoHolderNegSeminorm_schwarzFun_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    anisoHolderNegSeminorm s (MeasureTheory.symmetrizedBall volume K) (schwarzFun u) ≤
      anisoHolderNegSeminorm s K (continuousRep u) := by
  rw [anisoHolderNegSeminorm_eq_pos_neg_set, neg_symmetrizedBall, ← symmetrizedBall_neg,
    anisoHolderNegSeminorm_eq_pos_neg_set s K]
  exact anisoHolderPosSeminorm_schwarzFun_le hs hK.neg u hv1 hnn

/-- **Symmetric endpoint anisotropic Hölder Pólya–Szegő inequality**: for `s ∈ Ioo (0 : ℝ) 1`,
a bounded star body `K`, and a nonnegative `u ∈ W^{1,1}(E) ∩ W^{1,∞}(E)` (`W1p.value u ∈ L¹`),
`anisoHolderSeminorm s (symmetrizedBall volume K) (schwarzFun u) ≤
  anisoHolderSeminorm s K (continuousRep u)`. -/
theorem anisoHolderSeminorm_schwarzFun_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set E} (hK : Convex.IsBoundedStarBody K) (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    anisoHolderSeminorm s (MeasureTheory.symmetrizedBall volume K) (schwarzFun u) ≤
      anisoHolderSeminorm s K (continuousRep u) := by
  have h1 : anisoHolderSeminorm s (MeasureTheory.symmetrizedBall volume K) (schwarzFun u) =
      max (anisoHolderPosSeminorm s (MeasureTheory.symmetrizedBall volume K) (schwarzFun u))
        (anisoHolderNegSeminorm s (MeasureTheory.symmetrizedBall volume K) (schwarzFun u)) := by
    rw [← continuousRep_schwarzSymmTop u]
    exact anisoHolderSeminorm_eq_max (schwarzSymmTop u) hs hK.symmetrizedBall
  rw [h1, anisoHolderSeminorm_eq_max u hs hK]
  exact max_le_max (anisoHolderPosSeminorm_schwarzFun_le hs hK u hv1 hnn)
    (anisoHolderNegSeminorm_schwarzFun_le hs hK u hv1 hnn)

end EndpointPolyaSzego

/-! ### 5. Haddad–Ludwig `L^p` Anisotropic Fractional Pólya–Szegő Inequalities -/

private lemma lintegral_Ioi_indicator_rpow_inv {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    (∫⁻ δ in Ioi (0 : ℝ),
      ENNReal.ofReal (α * δ ^ (-α - 1)) * (Ioi γ).indicator (1 : ℝ → ℝ≥0∞) δ) =
      ENNReal.ofReal ((γ ^ α)⁻¹) := by
  have hexp : -α - 1 < -1 := by linarith
  have hcongr : ∀ δ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (α * δ ^ (-α - 1)) * (Ioi γ).indicator (1 : ℝ → ℝ≥0∞) δ =
        (Ioi γ).indicator (fun t : ℝ ↦ ENNReal.ofReal (α * t ^ (-α - 1))) δ := fun δ _ ↦ by
    by_cases h : δ ∈ Ioi γ <;> simp [h]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 fun _ ht ↦ hγ.trans ht]
  have hfactor : ∀ t : ℝ, ENNReal.ofReal (α * t ^ (-α - 1)) =
      ENNReal.ofReal α * ENNReal.ofReal (t ^ (-α - 1)) := fun _ ↦ ENNReal.ofReal_mul hα.le
  simp_rw [hfactor]
  rw [lintegral_const_mul _ (by fun_prop), TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hexp hγ,
    ← ENNReal.ofReal_mul hα.le]
  congr 1; rw [show -α - 1 + 1 = -α by ring, Real.rpow_neg hγ.le]; field_simp [hα.ne']

private lemma measurable_anisoQuotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Set E}
    (hL : Convex.IsBoundedStarBody L) (Φ : ℝ → ℝ) (hΦ : Measurable Φ) {g : E → ℝ}
    (hg : Measurable g) (p α : ℝ) :
    Measurable fun xy : E × E ↦
      ENNReal.ofReal (Φ (g xy.1 - g xy.2) ^ p /
        (Convex.erayGauge L (xy.1 - xy.2)).toReal ^ α) :=
  ENNReal.measurable_ofReal.comp
    (((hΦ.comp ((hg.comp measurable_fst).sub (hg.comp measurable_snd))).pow_const p).div
      ((hL.continuous_erayGauge_ambient.measurable.comp
        (measurable_fst.sub measurable_snd)).pow_const α))

section HaddadLudwigPolyaSzego

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma anisoGagliardoPos_eq_double_hinge {L : Set E} (hL : Convex.IsBoundedStarBody L)
    {g : E → ℝ} (hg : Measurable g) {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    (∫⁻ x : E, ∫⁻ y : E,
      ENNReal.ofReal (max (g x - g y) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α)) =
      ∫⁻ δ in Ioi (0 : ℝ), ENNReal.ofReal (α * δ ^ (-α - 1)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
          ∫⁻ x : E, ∫⁻ y : E,
            {z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (x - y) *
              ENNReal.ofReal (g x - g y - r) := by
  have hgL_m : Measurable fun z : E ↦ (Convex.erayGauge L z).toReal :=
    hL.continuous_erayGauge_ambient.measurable
  let H : (E × E) × (ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (α * q.2.1 ^ (-α - 1)) * (ENNReal.ofReal (p * (p - 1) * q.2.2 ^ (p - 2)) *
      ({z : E × ℝ | (Convex.erayGauge L z.1).toReal < z.2}.indicator (1 : E × ℝ → ℝ≥0∞)
          (q.1.1 - q.1.2, q.2.1) * ENNReal.ofReal (g q.1.1 - g q.1.2 - q.2.2)))
  have hHm : Measurable H := by
    have h1 : Measurable fun q : (E × E) × (ℝ × ℝ) ↦ (q.1.1 - q.1.2, q.2.1) :=
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd)
    have hset : MeasurableSet {z : E × ℝ | (Convex.erayGauge L z.1).toReal < z.2} :=
      measurableSet_lt (hgL_m.comp measurable_fst) measurable_snd
    have hgdiff : Measurable fun q : (E × E) × (ℝ × ℝ) ↦ g q.1.1 - g q.1.2 - q.2.2 :=
      ((hg.comp (measurable_fst.comp measurable_fst)).sub
        (hg.comp (measurable_snd.comp measurable_fst))).sub (measurable_snd.comp measurable_snd)
    exact (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_fst.comp measurable_snd).pow_const (-α - 1)))).mul
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_snd.comp measurable_snd).pow_const (p - 2)))).mul
        (((measurable_const.indicator hset).comp h1).mul (ENNReal.measurable_ofReal.comp hgdiff)))
  have hpt : ∀ xy : E × E,
      ENNReal.ofReal (max (g xy.1 - g xy.2) 0 ^ p / (Convex.erayGauge L (xy.1 - xy.2)).toReal ^ α) =
      ∫⁻ δr : ℝ × ℝ, H (xy, δr)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := fun ⟨x, y⟩ ↦ by
    have hm_slice : Measurable fun δr : ℝ × ℝ ↦ H ((x, y), δr) :=
      hHm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_slice.aemeasurable]
    rcases le_or_gt (g x - g y) 0 with hnonpos | hpos
    · rw [max_eq_right hnonpos, Real.zero_rpow (by linarith), zero_div, ENNReal.ofReal_zero]; symm
      have hinner0 : ∀ δ ∈ Ioi (0 : ℝ), (∫⁻ r in Ioi (0 : ℝ), H ((x, y), (δ, r))) = 0 :=
        fun δ _ ↦ by
          have hr0 : ∀ r ∈ Ioi (0 : ℝ), H ((x, y), (δ, r)) = 0 := fun r hr ↦ by
            have : 0 < r := hr; simp [H, ENNReal.ofReal_of_nonpos (by linarith : g x - g y - r ≤ 0)]
          rw [setLIntegral_congr_fun measurableSet_Ioi hr0]; simp
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner0]; simp
    · have hxy_ne : x ≠ y := fun h ↦ by subst h; simp at hpos
      set d : ℝ := g x - g y
      set γ : ℝ := (Convex.erayGauge L (x - y)).toReal
      have hγ_pos : 0 < γ := hL.toReal_erayGauge_pos (sub_ne_zero.2 hxy_ne)
      rw [max_eq_left hpos.le, div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le p),
        TauCeti.ofReal_rpow_eq_lintegral_mul_ofReal_sub hp hpos.le,
        ← lintegral_Ioi_indicator_rpow_inv hα hγ_pos]
      set Ir : ℝ≥0∞ :=
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * ENNReal.ofReal (d - r)
      have hm_δ : Measurable fun δ : ℝ ↦
          ENNReal.ofReal (α * δ ^ (-α - 1)) * (Ioi γ).indicator (1 : ℝ → ℝ≥0∞) δ :=
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const (-α - 1)))).mul
          (measurable_const.indicator measurableSet_Ioi)
      rw [mul_comm Ir, ← lintegral_mul_const Ir hm_δ]
      refine setLIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
      have hind_eq : (Ioi γ).indicator (1 : ℝ → ℝ≥0∞) δ =
          {z : E × ℝ | (Convex.erayGauge L z.1).toReal < z.2}.indicator 1 (x - y, δ) := by
        by_cases h : γ < δ <;> simp [γ, h]
      have hm_r : Measurable fun r : ℝ ↦
          ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * ENNReal.ofReal (d - r) := by fun_prop
      rw [mul_assoc, ← lintegral_const_mul _ hm_r, ← lintegral_const_mul _ (hm_r.const_mul _)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [H]; rw [hind_eq]; ring
  have hm_lhs := measurable_anisoQuotient hL (fun t ↦ max t 0)
    (measurable_id.max measurable_const) hg p α
  have hm_int : Measurable fun δr : ℝ × ℝ ↦ ∫⁻ xy : E × E, H (xy, δr) ∂(volume.prod volume) :=
    Measurable.lintegral_prod_right' (hHm.comp measurable_swap)
  rw [← lintegral_prod _ hm_lhs.aemeasurable, lintegral_congr hpt,
    lintegral_lintegral_swap hHm.aemeasurable, lintegral_prod _ hm_int.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
  have hV : MeasurableSet {z : E | (Convex.erayGauge L z).toReal < δ} :=
    measurableSet_lt hgL_m measurable_const
  have hm_xy : ∀ r : ℝ, Measurable fun xy : E × E ↦
      {z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
        ENNReal.ofReal (g xy.1 - g xy.2 - r) := fun r ↦
    ((measurable_const.indicator hV).comp (measurable_fst.sub measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).sub_const r))
  have hm_r : Measurable fun q : (E × E) × ℝ ↦
      ENNReal.ofReal (p * (p - 1) * q.2 ^ (p - 2)) *
        ({z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (q.1.1 - q.1.2) *
          ENNReal.ofReal (g q.1.1 - g q.1.2 - q.2)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.pow_const (p - 2)))).mul
      ((((measurable_const.indicator hV).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))).mul
        (ENNReal.measurable_ofReal.comp
          (((hg.comp (measurable_fst.comp measurable_fst)).sub
            (hg.comp (measurable_snd.comp measurable_fst))).sub measurable_snd)))
  have hpull_wδ : ∀ r : ℝ,
      (∫⁻ xy : E × E, H (xy, (δ, r)) ∂(volume.prod volume)) =
        ENNReal.ofReal (α * δ ^ (-α - 1)) * (ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
          ∫⁻ x : E, ∫⁻ y : E,
            {z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (x - y) *
              ENNReal.ofReal (g x - g y - r)) := fun r ↦ by
    have hH_eq : (fun xy : E × E ↦ H (xy, (δ, r))) = fun xy : E × E ↦
        ENNReal.ofReal (α * δ ^ (-α - 1)) * (ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
          ({z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
            ENNReal.ofReal (g xy.1 - g xy.2 - r))) := by
      ext ⟨x, y⟩; dsimp only [H]
      have hind : {z : E × ℝ | (Convex.erayGauge L z.1).toReal < z.2}.indicator
          (1 : E × ℝ → ℝ≥0∞) (x - y, δ) =
          {z : E | (Convex.erayGauge L z).toReal < δ}.indicator 1 (x - y) := by
        by_cases h : (Convex.erayGauge L (x - y)).toReal < δ <;> simp [h]
      rw [hind]
    rw [hH_eq, lintegral_const_mul _ ((hm_xy r).const_mul _), lintegral_const_mul _ (hm_xy r),
      lintegral_prod _ (hm_xy r).aemeasurable]
  simp_rw [hpull_wδ]
  have hm_prod_r : Measurable fun r : ℝ ↦ ∫⁻ xy : E × E,
      ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
        ({z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
          ENNReal.ofReal (g xy.1 - g xy.2 - r)) ∂(volume.prod volume) :=
    Measurable.lintegral_prod_right' (hm_r.comp measurable_swap)
  have heq_f : (fun r : ℝ ↦ ∫⁻ xy : E × E,
        ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
          ({z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
            ENNReal.ofReal (g xy.1 - g xy.2 - r)) ∂(volume.prod volume)) =
      fun r : ℝ ↦ ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * ∫⁻ x : E, ∫⁻ y : E,
        {z : E | (Convex.erayGauge L z).toReal < δ}.indicator (1 : E → ℝ≥0∞) (x - y) *
          ENNReal.ofReal (g x - g y - r) := funext fun r ↦ by
    rw [lintegral_const_mul _ (hm_xy r), lintegral_prod _ (hm_xy r).aemeasurable]
  rw [heq_f] at hm_prod_r
  exact lintegral_const_mul _ hm_prod_r

/-- **Haddad–Ludwig positive-part `L^p` anisotropic fractional Pólya–Szegő inequality**
(`1 < p`, `s ∈ Ioo (0 : ℝ) 1`): simultaneous Schwarz symmetrization of `u` and a bounded star body
`K` decreases the positive-part anisotropic fractional Gagliardo energy. -/
theorem lintegral_anisoGagliardoPos_schwarzFun_le {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : W1p (volume : Measure E) ⊤ ∞) (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (max (schwarzFun u x - schwarzFun u y) 0 ^ p /
          (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (x - y)).toReal ^
            ((Module.finrank ℝ E : ℝ) + p * s))) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (max (continuousRep u x - continuousRep u y) 0 ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)) := by
  have hα : 0 < (Module.finrank ℝ E : ℝ) + p * s :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (zero_lt_one.trans hp) hs.1)
  rw [anisoGagliardoPos_eq_double_hinge hK.symmetrizedBall (continuous_schwarzFun u).measurable
      hp hα,
    anisoGagliardoPos_eq_double_hinge hK (continuous_continuousRep u).measurable hp hα]
  refine setLIntegral_mono' measurableSet_Ioi fun δ hδ ↦ mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ mul_le_mul_right ?_ _
  exact lintegral_anisoHinge_schwarzFun_le hK hδ hr u hv1 hnn

private lemma lintegral_anisoGagliardoNeg_eq_pos_neg_set {L : Set E}
    (hL : Convex.IsBoundedStarBody L) {g : E → ℝ} (hg : Measurable g) (p α : ℝ) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (max (-(g x - g y)) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α)) =
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (max (g x - g y) 0 ^ p / (Convex.erayGauge (-L) (x - y)).toReal ^ α) := by
  have hm := measurable_anisoQuotient hL (fun t ↦ max (-t) 0)
    (measurable_neg.max measurable_const) hg p α
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  simp only [neg_sub, Convex.erayGauge_neg_set]

/-- **Haddad–Ludwig negative-part `L^p` anisotropic fractional Pólya–Szegő inequality**
(`1 < p`, `s ∈ Ioo (0 : ℝ) 1`). -/
theorem lintegral_anisoGagliardoNeg_schwarzFun_le {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : W1p (volume : Measure E) ⊤ ∞) (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (max (-(schwarzFun u x - schwarzFun u y)) 0 ^ p /
          (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (x - y)).toReal ^
            ((Module.finrank ℝ E : ℝ) + p * s))) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (max (-(continuousRep u x - continuousRep u y)) 0 ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)) := by
  rw [lintegral_anisoGagliardoNeg_eq_pos_neg_set hK.symmetrizedBall
      (continuous_schwarzFun u).measurable,
    lintegral_anisoGagliardoNeg_eq_pos_neg_set hK (continuous_continuousRep u).measurable,
    neg_symmetrizedBall, ← symmetrizedBall_neg]
  exact lintegral_anisoGagliardoPos_schwarzFun_le hp hs hK.neg u hv1 hnn

private lemma lintegral_anisoGagliardo_eq_add {L : Set E} (hL : Convex.IsBoundedStarBody L)
    {g : E → ℝ} (hg : Measurable g) {p : ℝ} (hp : 0 < p) (α : ℝ) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (|g x - g y| ^ p / (Convex.erayGauge L (x - y)).toReal ^ α)) =
      (∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (max (g x - g y) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α)) +
        ∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (max (-(g x - g y)) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α) := by
  have hm_pos := measurable_anisoQuotient hL (fun t ↦ max t 0)
    (measurable_id.max measurable_const) hg p α
  have hpt : ∀ x y : E,
      ENNReal.ofReal (|g x - g y| ^ p / (Convex.erayGauge L (x - y)).toReal ^ α) =
        ENNReal.ofReal (max (g x - g y) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α) +
          ENNReal.ofReal (max (-(g x - g y)) 0 ^ p /
            (Convex.erayGauge L (x - y)).toReal ^ α) := fun x y ↦ by
    rcases le_total 0 (g x - g y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h), Real.zero_rpow hp.ne',
        zero_div, ENNReal.ofReal_zero, add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h), Real.zero_rpow hp.ne',
        zero_div, ENNReal.ofReal_zero, zero_add]
  have hinner : ∀ x : E,
      (∫⁻ y : E, ENNReal.ofReal (max (g x - g y) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α) +
          ENNReal.ofReal (max (-(g x - g y)) 0 ^ p / (Convex.erayGauge L (x - y)).toReal ^ α)) =
        (∫⁻ y : E, ENNReal.ofReal (max (g x - g y) 0 ^ p /
            (Convex.erayGauge L (x - y)).toReal ^ α)) +
          ∫⁻ y : E, ENNReal.ofReal (max (-(g x - g y)) 0 ^ p /
            (Convex.erayGauge L (x - y)).toReal ^ α) := fun x ↦
    lintegral_add_left (ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub hg).max measurable_const).pow_const p).div
        ((hL.continuous_erayGauge_ambient.measurable.comp
          (measurable_const.sub measurable_id)).pow_const α))) _
  simp_rw [hpt, hinner]
  exact lintegral_add_left (Measurable.lintegral_prod_right' hm_pos) _

/-- **Haddad–Ludwig symmetric `L^p` anisotropic fractional Pólya–Szegő inequality**
(`1 < p`, `s ∈ Ioo (0 : ℝ) 1`): simultaneous Schwarz symmetrization of `u` and a bounded star body
`K` decreases the symmetric anisotropic fractional Gagliardo energy. -/
theorem lintegral_anisoGagliardo_schwarzFun_le {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Ioo (0 : ℝ) 1) {K : Set E} (hK : Convex.IsBoundedStarBody K)
    (u : W1p (volume : Measure E) ⊤ ∞) (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (|schwarzFun u x - schwarzFun u y| ^ p /
          (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (x - y)).toReal ^
            ((Module.finrank ℝ E : ℝ) + p * s))) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (|continuousRep u x - continuousRep u y| ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [lintegral_anisoGagliardo_eq_add hK.symmetrizedBall (continuous_schwarzFun u).measurable hp0,
    lintegral_anisoGagliardo_eq_add hK (continuous_continuousRep u).measurable hp0]
  exact add_le_add (lintegral_anisoGagliardoPos_schwarzFun_le hp hs hK u hv1 hnn)
    (lintegral_anisoGagliardoNeg_schwarzFun_le hp hs hK u hv1 hnn)

end HaddadLudwigPolyaSzego

/-! ### 6. Aligned Affine `SL(E)` Equality Theorems -/

section AlignedSLEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Idempotence of `schwarzFun` on `schwarzSymmTop`: `schwarzFun (schwarzSymmTop u) = schwarzFun u`
in every dimension. -/
@[simp]
theorem schwarzFun_schwarzSymmTop (u : W1p (volume : Measure E) ⊤ ∞) :
    schwarzFun (schwarzSymmTop u) = schwarzFun u := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · funext x; rw [Subsingleton.elim x 0, schwarzFun_def, continuousRep_schwarzSymmTop]
    have hsup : TauCeti.schwarzRearrangement volume
        (fun y : E ↦ ENNReal.ofReal (schwarzFun u y)) 0 = ENNReal.ofReal (schwarzFun u 0) := by
      refine eq_of_forall_lt_iff fun t ↦ ?_
      rw [TauCeti.lt_schwarzRearrangement_iff, norm_zero, ball_zero, measure_empty]
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hlt.ne'
        rwa [Subsingleton.elim y 0] at hy
      · have huniv : {y : E | t < ENNReal.ofReal (schwarzFun u y)} = Set.univ := by
          ext y; rw [Subsingleton.elim y 0]; simpa using hlt
        rw [huniv]; exact isOpen_univ.measure_pos volume univ_nonempty
    rw [hsup, ENNReal.toReal_ofReal (schwarzFun_nonneg u 0)]
  · have h1 := schwarzFun_eq_continuousRep_of_radial_antitone (schwarzSymmTop u)
      (fun x ↦ by rw [continuousRep_schwarzSymmTop]; exact schwarzFun_nonneg u x)
      (fun x y hxy ↦ by rw [continuousRep_schwarzSymmTop]; exact schwarzFun_le_of_norm_le u hxy)
    rwa [continuousRep_schwarzSymmTop] at h1

end AlignedSLEquality
end AnisotropicSobolev

namespace Convex
section AlignedSLEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `φ : E ≃ₗ[ℝ] E` with `|LinearMap.det φ.toLinearMap| = 1` and `0 < R`, the centered
ellipsoid `K = φ.symm '' closedBall (0 : E) R` is a bounded star body aligned with `φ`:
`volume K = volume (closedBall 0 R)` and
`∀ z : E, (erayGauge K z).toReal = (erayGauge (symmetrizedBall volume K) (φ z)).toReal`. -/
theorem isBoundedStarBody_symm_image_closedBall_aligned (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) {R : ℝ} (hR : 0 < R) :
    IsBoundedStarBody (φ.symm '' closedBall (0 : E) R) ∧
      volume (φ.symm '' closedBall (0 : E) R) = volume (closedBall (0 : E) R) ∧
      ∀ z : E, (erayGauge (φ.symm '' closedBall (0 : E) R) z).toReal =
        (erayGauge (MeasureTheory.symmetrizedBall volume
          (φ.symm '' closedBall (0 : E) R)) (φ z)).toReal := by
  set K : Set E := φ.symm '' closedBall (0 : E) R
  have hB : IsBoundedStarBody (closedBall (0 : E) R) := isBoundedStarBody_closedBall hR
  have hK : IsBoundedStarBody K := hB.image_linearEquiv φ.symm
  have hdet_symm : |LinearMap.det φ.symm.toLinearMap| = 1 := by
    have hcomp : φ.toLinearMap.comp φ.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext φ.apply_symm_apply
    have hmul : |LinearMap.det φ.toLinearMap| * |LinearMap.det φ.symm.toLinearMap| = 1 := by
      rw [← abs_mul, ← LinearMap.det_comp, hcomp, LinearMap.det_id, abs_one]
    rwa [hdet, one_mul] at hmul
  have hvol : volume K = volume (closedBall (0 : E) R) := hB.volume_image_linearEquiv hdet_symm
  refine ⟨hK, hvol, fun z ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim z 0, map_zero, erayGauge_zero_of_zero_mem hK.zero_mem,
      erayGauge_zero_of_zero_mem hK.symmetrizedBall.zero_mem]
  · have hball_eq : volume (ball (0 : E) R) = volume K := by
      rw [hvol, Measure.addHaar_closedBall_eq_addHaar_ball volume 0 R]
    rw [MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume hball_eq,
      erayGauge_image_linearEquiv, LinearEquiv.symm_symm, erayGauge_closedBall hR,
      erayGauge_ball hR]

end AlignedSLEllipsoid
end Convex

namespace AnisotropicSobolev

open TauCeti (W1p)
open Convex

private lemma sSup_offDiag_comp_affine_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : ℝ → ℝ) (φ : E ≃ₗ[ℝ] E) (b : E) (s : ℝ) {K Kstar : Set E}
    (halign : ∀ z : E, (Convex.erayGauge K z).toReal = (Convex.erayGauge Kstar (φ z)).toReal)
    (g : E → ℝ) :
    sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
      Φ (g (φ p.val.1 + b) - g (φ p.val.2 + b)) /
        (Convex.erayGauge K (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) =
      sSup ((fun p : {p : E × E // p.1 ≠ p.2} ↦
        Φ (g p.val.1 - g p.val.2) /
          (Convex.erayGauge Kstar (p.val.1 - p.val.2)).toReal ^ s) '' Set.univ) := by
  congr 1; ext q; simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
    refine ⟨⟨⟨φ x + b, φ y + b⟩, fun h ↦ hxy (φ.injective (add_right_cancel h))⟩, ?_⟩
    dsimp only; rw [add_sub_add_right_eq_sub, ← map_sub, ← halign (x - y)]
  · rintro ⟨⟨⟨x', y'⟩, hxy'⟩, rfl⟩
    set x : E := φ.symm (x' - b); set y : E := φ.symm (y' - b)
    have hx : φ x + b = x' := by simp [x]
    have hy : φ y + b = y' := by simp [y]
    have hxy : x ≠ y := fun h ↦ hxy' (by rw [← hx, ← hy, h])
    refine ⟨⟨⟨x, y⟩, hxy⟩, ?_⟩
    dsimp only; rw [hx, hy, show x' - y' = φ (x - y) by
      rw [← hx, ← hy, add_sub_add_right_eq_sub, map_sub], ← halign (x - y)]

section AlignedSLEqualityCont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Aligned affine `SL(E)` equality for `anisoHolderPosSeminorm`**: when `K` is aligned with `φ`
(`∀ z, (erayGauge K z).toReal = (erayGauge (symmetrizedBall volume K) (φ z)).toReal`), the affine
pullback `w = compAffineSL φ hdet b (schwarzSymmTop u)` achieves exact equality in the positive
anisotropic Hölder Pólya–Szegő inequality. -/
theorem anisoHolderPosSeminorm_compAffineSL_schwarzSymmTop_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) {K : Set E}
    (halign : ∀ z : E, (Convex.erayGauge K z).toReal =
      (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    anisoHolderPosSeminorm s K (continuousRep (compAffineSL φ hdet b (schwarzSymmTop u))) =
      anisoHolderPosSeminorm s (MeasureTheory.symmetrizedBall volume K)
        (schwarzFun (compAffineSL φ hdet b (schwarzSymmTop u))) := by
  have hrep : continuousRep (compAffineSL φ hdet b (schwarzSymmTop u)) =
      fun x ↦ schwarzFun u (φ x + b) := by
    ext x; rw [continuousRep_compAffineSL, continuousRep_schwarzSymmTop]
  rw [hrep, schwarzFun_compAffineSL, schwarzFun_schwarzSymmTop,
    anisoHolderPosSeminorm_def, anisoHolderPosSeminorm_def]
  exact sSup_offDiag_comp_affine_eq (fun t ↦ max t 0) φ b s halign (schwarzFun u)

/-- **Aligned affine `SL(E)` equality for `anisoHolderNegSeminorm`**. -/
theorem anisoHolderNegSeminorm_compAffineSL_schwarzSymmTop_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) {K : Set E}
    (halign : ∀ z : E, (Convex.erayGauge K z).toReal =
      (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    anisoHolderNegSeminorm s K (continuousRep (compAffineSL φ hdet b (schwarzSymmTop u))) =
      anisoHolderNegSeminorm s (MeasureTheory.symmetrizedBall volume K)
        (schwarzFun (compAffineSL φ hdet b (schwarzSymmTop u))) := by
  have hrep : continuousRep (compAffineSL φ hdet b (schwarzSymmTop u)) =
      fun x ↦ schwarzFun u (φ x + b) := by
    ext x; rw [continuousRep_compAffineSL, continuousRep_schwarzSymmTop]
  rw [hrep, schwarzFun_compAffineSL, schwarzFun_schwarzSymmTop,
    anisoHolderNegSeminorm_def, anisoHolderNegSeminorm_def]
  exact sSup_offDiag_comp_affine_eq (fun t ↦ max (-t) 0) φ b s halign (schwarzFun u)

/-- **Aligned affine `SL(E)` equality for `anisoHolderSeminorm`**. -/
theorem anisoHolderSeminorm_compAffineSL_schwarzSymmTop_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (s : ℝ) {K : Set E}
    (halign : ∀ z : E, (Convex.erayGauge K z).toReal =
      (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    anisoHolderSeminorm s K (continuousRep (compAffineSL φ hdet b (schwarzSymmTop u))) =
      anisoHolderSeminorm s (MeasureTheory.symmetrizedBall volume K)
        (schwarzFun (compAffineSL φ hdet b (schwarzSymmTop u))) := by
  have hrep : continuousRep (compAffineSL φ hdet b (schwarzSymmTop u)) =
      fun x ↦ schwarzFun u (φ x + b) := by
    ext x; rw [continuousRep_compAffineSL, continuousRep_schwarzSymmTop]
  rw [hrep, schwarzFun_compAffineSL, schwarzFun_schwarzSymmTop,
    anisoHolderSeminorm_def, anisoHolderSeminorm_def]
  exact sSup_offDiag_comp_affine_eq abs φ b s halign (schwarzFun u)

/-- **Aligned affine `SL(E)` equality for the Haddad–Ludwig anisotropic fractional Gagliardo
energy**. -/
theorem lintegral_anisoGagliardo_compAffineSL_schwarzSymmTop_eq (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (p s : ℝ) {K : Set E}
    (hK : Convex.IsBoundedStarBody K)
    (halign : ∀ z : E, (Convex.erayGauge K z).toReal =
      (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (φ z)).toReal)
    (u : W1p (volume : Measure E) ⊤ ∞) :
    (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (|continuousRep (compAffineSL φ hdet b (schwarzSymmTop u)) x -
            continuousRep (compAffineSL φ hdet b (schwarzSymmTop u)) y| ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ ((Module.finrank ℝ E : ℝ) + p * s))) =
      ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (|schwarzFun (compAffineSL φ hdet b (schwarzSymmTop u)) x -
            schwarzFun (compAffineSL φ hdet b (schwarzSymmTop u)) y| ^ p /
          (Convex.erayGauge (MeasureTheory.symmetrizedBall volume K) (x - y)).toReal ^
            ((Module.finrank ℝ E : ℝ) + p * s)) := by
  set w := compAffineSL φ hdet b (schwarzSymmTop u)
  set Kstar := MeasureTheory.symmetrizedBall volume K
  set α := (Module.finrank ℝ E : ℝ) + p * s
  have hmp := MeasureTheory.measurePreserving_linearEquiv_add φ hdet b
  have hsw : schwarzFun w = schwarzFun u := by
    rw [schwarzFun_compAffineSL, schwarzFun_schwarzSymmTop]
  have hcw : ∀ x : E, continuousRep w x = schwarzFun u (φ x + b) := fun x ↦ by
    rw [continuousRep_compAffineSL, continuousRep_schwarzSymmTop]
  have hm_prod := measurable_anisoQuotient hK.symmetrizedBall abs continuous_abs.measurable
    (continuous_schwarzFun u).measurable p α
  rw [hsw]
  have hinner : ∀ x : E,
      (∫⁻ y : E, ENNReal.ofReal (|continuousRep w x - continuousRep w y| ^ p /
          (Convex.erayGauge K (x - y)).toReal ^ α)) =
        ∫⁻ y' : E, ENNReal.ofReal (|schwarzFun u (φ x + b) - schwarzFun u y'| ^ p /
          (Convex.erayGauge Kstar ((φ x + b) - y')).toReal ^ α) := fun x ↦ by
    have hm_y : Measurable fun y' : E ↦
        ENNReal.ofReal (|schwarzFun u (φ x + b) - schwarzFun u y'| ^ p /
          (Convex.erayGauge Kstar ((φ x + b) - y')).toReal ^ α) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_abs.measurable.comp
          (measurable_const.sub (continuous_schwarzFun u).measurable)).pow_const p).div
          ((hK.symmetrizedBall.continuous_erayGauge_ambient.measurable.comp
            (measurable_const.sub measurable_id)).pow_const α))
    rw [← hmp.lintegral_comp hm_y]
    refine lintegral_congr fun y ↦ ?_
    have hdiff : (φ x + b) - (φ y + b) = φ (x - y) := by rw [add_sub_add_right_eq_sub, map_sub]
    rw [hcw x, hcw y, hdiff, ← halign (x - y)]
  simp_rw [hinner]
  exact hmp.lintegral_comp (Measurable.lintegral_prod_right' hm_prod)

end AlignedSLEqualityCont

end AnisotropicSobolev
