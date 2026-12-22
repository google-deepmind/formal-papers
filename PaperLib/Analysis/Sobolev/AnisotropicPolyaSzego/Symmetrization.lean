/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.Basic
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Endpoint Sobolev Symmetrization and Volume-Preserving Affine Pullbacks

Schwarz symmetrization of endpoint Sobolev functions in `W^{1,∞}(E)` and `W^{1,1}(E) ∩ W^{1,∞}(E)`
on a finite-dimensional real inner product space `E`, together with Brock–Solynin `W^{1,1}`
gradient regularity of the symmetric decreasing rearrangement and volume-preserving affine (`SL(E)`
plus translation) pullbacks on `W^{1,p}(E)`.

## Main declarations

### 1. Pointwise Schwarz symmetral and radial profile on `W^{1,∞}(E)`
* `AnisotropicSobolev.schwarzFun`, `AnisotropicSobolev.schwarzFun_def`: real-valued Schwarz
  symmetral of the canonical continuous representative `continuousRep u` of `u : W1p volume ⊤ ∞`.
* `AnisotropicSobolev.schwarzProfile`, `schwarzProfile_def`, `schwarzProfile_norm`: radial
  profile `r ↦ (⨆ {t | |B(0, r)| < |{u* > t}|}, t).toReal` satisfying
  `schwarzProfile u ‖x‖ = schwarzFun u x`.
* `AnisotropicSobolev.schwarzFun_nonneg`, `schwarzFun_eq_of_norm_eq`,
  `schwarzFun_le_of_norm_le`, `abs_schwarzFun_le`, `lipschitzWith_schwarzFun`,
  `exists_lipschitzWith_schwarzFun`, `continuous_schwarzFun`,
  `lipschitzWith_schwarzProfile_max_zero`, `schwarzFun_eq_continuousRep_of_radial_antitone`.
* `AnisotropicSobolev.eLpNorm_schwarzFun_le`, `eLpNorm_schwarzFun_eq`, `memLp_schwarzFun_iff`:
  `Lᵖ` seminorm contraction and equimeasurable `Lᵖ` norm preservation for `0 ≤ᵐ[volume] u`.

### 2. Brock–Solynin `W^{1,1} ∩ W^{1,∞}` Sobolev regularity of `f*`
* `AnisotropicSobolev.memLp_one_gradient_schwarzFun`: if `W1p.value u ∈ L¹(E)`, then
  `∇ (schwarzFun u) ∈ L¹(E)` in every dimension (`Module.finrank ℝ E = 0`, `1`, and `≥ 2`).
* `AnisotropicSobolev.schwarzSymmTop`, `continuousRep_schwarzSymmTop`, `value_schwarzSymmTop_ae`,
  `gradient_schwarzSymmTop_ae`, `memLp_one_value_schwarzSymmTop`,
  `memLp_one_gradient_schwarzSymmTop`, `eLpNorm_value_schwarzSymmTop`,
  `continuousRep_schwarzSymmTop_ne_zero_of_ne_zero`, `schwarzSymmTop_radial`: bundled
  `W^{1,∞}(E)` Schwarz symmetral and its `W^{1,1}(E) ∩ W^{1,∞}(E)` preservation properties.

### 3. Volume-preserving affine transformations (`SL(E)` and translations)
* `MeasureTheory.measurePreserving_linearEquiv_add`: an affine map `x ↦ φ x + b` with
  `|LinearMap.det φ.toLinearMap| = 1` preserves Lebesgue `volume`.
* `AnisotropicSobolev.compAffineSL`, `value_compAffineSL_ae`, `continuousRep_compAffineSL`,
  `gradient_compAffineSL_ae`, `memLp_one_value_compAffineSL`, `memLp_one_gradient_compAffineSL`,
  `schwarzProfile_compAffineSL`, `schwarzFun_compAffineSL`, `schwarzSymmTop_compAffineSL`.

### 4. Witnesses on `EuclideanSpace ℝ (Fin 2)`
* `AnisotropicSobolev.exists_tent_schwarzSymmTop_fin2`: radial tent witness in
  `W^{1,1}(ℝ²) ∩ W^{1,∞}(ℝ²)` fixed pointwise by `schwarzSymmTop`.
* `AnisotropicSobolev.exists_translated_tent_schwarzSymmTop_fin2`: non-radial translated tent
  witness in `W^{1,1}(ℝ²) ∩ W^{1,∞}(ℝ²)` whose `schwarzSymmTop` recovers the centered tent.

## References

* F. Brock and A. Y. Solynin, *An approach to symmetrization via polarization*, Trans. Amer. Math.
  Soc. **352** (2000), 1759–1796, Theorem 8.2 and Corollary 8.2.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, AMS, 2001,
  Chapter 3.
* Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*,
  arXiv:2601.05153 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Volume-preserving affine maps on finite-dimensional inner product spaces -/

namespace MeasureTheory

section AffineSL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An affine transformation `x ↦ φ x + b` of a finite-dimensional real inner product space whose
linear part satisfies `|LinearMap.det φ.toLinearMap| = 1` preserves Lebesgue `volume`. -/
theorem measurePreserving_linearEquiv_add (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) :
    MeasurePreserving (fun x ↦ φ x + b) volume volume := by
  let A : E ≃L[ℝ] E := φ.toContinuousLinearEquiv
  have hfun : (fun x : E ↦ φ x + b) = fun x : E ↦ b + A x := by
    funext x
    exact add_comm (φ x) b
  refine ⟨(φ.toContinuousLinearMap.continuous.add continuous_const).measurable, ?_⟩
  rw [hfun, Measure.map_affine_addHaar_eq_smul volume A b]
  have hA : (A : E →ₗ[ℝ] E) = φ.toLinearMap := rfl
  rw [hA, abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul]

end AffineSL

end MeasureTheory

namespace AnisotropicSobolev

open TauCeti
open TauCeti (W1p)

/-! ### 2. Pointwise Schwarz symmetral and radial profile on `W^{1,∞}(E)` -/

section SchwarzFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise real-valued Schwarz symmetral of `u : W1p (volume : Measure E) ⊤ ∞`, defined as the
real value of the symmetric decreasing rearrangement of `(continuousRep u)⁺`. -/
def schwarzFun (u : W1p (volume : Measure E) ⊤ ∞) (x : E) : ℝ :=
  (TauCeti.schwarzRearrangement volume
    (fun y ↦ ENNReal.ofReal (continuousRep u y)) x).toReal

/-- Definitional formula for `AnisotropicSobolev.schwarzFun`. -/
theorem schwarzFun_def (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    schwarzFun u x =
      (TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (continuousRep u y)) x).toReal :=
  rfl

/-- One-dimensional radial profile of the Schwarz symmetral of
`u : W1p (volume : Measure E) ⊤ ∞`. -/
def schwarzProfile (u : W1p (volume : Measure E) ⊤ ∞) (r : ℝ) : ℝ :=
  (⨆ (t : ℝ≥0∞)
      (_ : volume (Metric.ball (0 : E) r) <
        volume {y | t < ENNReal.ofReal (continuousRep u y)}), t).toReal

/-- Definitional formula for `AnisotropicSobolev.schwarzProfile`. -/
theorem schwarzProfile_def (u : W1p (volume : Measure E) ⊤ ∞) (r : ℝ) :
    schwarzProfile u r =
      (⨆ (t : ℝ≥0∞)
          (_ : volume (Metric.ball (0 : E) r) <
            volume {y | t < ENNReal.ofReal (continuousRep u y)}), t).toReal :=
  rfl

@[simp]
theorem schwarzProfile_norm (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    schwarzProfile u ‖x‖ = schwarzFun u x := by
  rw [schwarzFun_def, schwarzProfile_def, TauCeti.schwarzRearrangement_def]

private theorem iSup_profile_le_ofReal_norm (u : W1p (volume : Measure E) ⊤ ∞) (r : ℝ) :
    (⨆ (t : ℝ≥0∞)
        (_ : volume (Metric.ball (0 : E) r) <
          volume {y | t < ENNReal.ofReal (continuousRep u y)}), t) ≤
      ENNReal.ofReal ‖W1p.value u‖ := by
  refine iSup₂_le fun t ht ↦ ?_
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt ht).ne'
  exact hy.le.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_continuousRep_le u y)))

private theorem schwarzRearrangement_continuousRep_le_ofReal_norm
    (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (continuousRep u y)) x ≤
      ENNReal.ofReal ‖W1p.value u‖ := by
  rw [TauCeti.schwarzRearrangement_def]
  exact iSup_profile_le_ofReal_norm u ‖x‖

private theorem schwarzRearrangement_continuousRep_ne_top
    (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (continuousRep u y)) x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (schwarzRearrangement_continuousRep_le_ofReal_norm u x)

/-- `schwarzFun u` is nonnegative everywhere on `E`. -/
theorem schwarzFun_nonneg (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    0 ≤ schwarzFun u x :=
  ENNReal.toReal_nonneg

/-- `schwarzProfile u` is nonnegative everywhere on `ℝ`. -/
theorem schwarzProfile_nonneg (u : W1p (volume : Measure E) ⊤ ∞) (r : ℝ) :
    0 ≤ schwarzProfile u r :=
  ENNReal.toReal_nonneg

/-- `schwarzFun u` is radially symmetric: it depends on `x` only through `‖x‖`. -/
theorem schwarzFun_eq_of_norm_eq (u : W1p (volume : Measure E) ⊤ ∞) {x y : E} (h : ‖x‖ = ‖y‖) :
    schwarzFun u x = schwarzFun u y :=
  congrArg ENNReal.toReal (TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ h)

/-- `schwarzFun u` is radially nonincreasing. -/
theorem schwarzFun_le_of_norm_le (u : W1p (volume : Measure E) ⊤ ∞) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    schwarzFun u y ≤ schwarzFun u x :=
  ENNReal.toReal_mono (schwarzRearrangement_continuousRep_ne_top u x)
    (TauCeti.schwarzRearrangement_le_of_norm_le volume _ h)

/-- `schwarzProfile u` is antitone on `ℝ`. -/
theorem antitone_schwarzProfile (u : W1p (volume : Measure E) ⊤ ∞) :
    Antitone (schwarzProfile u) := by
  intro r₁ r₂ hr
  rw [schwarzProfile_def, schwarzProfile_def]
  refine ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_profile_le_ofReal_norm u r₁)) ?_
  refine iSup₂_le fun t ht ↦ ?_
  exact le_iSup₂_of_le t ((measure_mono (ball_subset_ball hr)).trans_lt ht) le_rfl

/-- `schwarzProfile u (max r 0)` agrees with `schwarzProfile u r` for `0 ≤ r`. -/
theorem schwarzProfile_max_zero_of_nonneg (u : W1p (volume : Measure E) ⊤ ∞) {r : ℝ} (hr : 0 ≤ r) :
    schwarzProfile u (max r 0) = schwarzProfile u r := by
  rw [max_eq_left hr]

/-- `schwarzProfile u` is bounded above everywhere by `‖W1p.value u‖`. -/
theorem schwarzProfile_le_norm_value (u : W1p (volume : Measure E) ⊤ ∞) (r : ℝ) :
    schwarzProfile u r ≤ ‖W1p.value u‖ := by
  rw [schwarzProfile_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_profile_le_ofReal_norm u r)).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

/-- `schwarzFun u` is bounded in absolute value everywhere by `‖W1p.value u‖`. -/
theorem abs_schwarzFun_le (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    |schwarzFun u x| ≤ ‖W1p.value u‖ := by
  rw [abs_of_nonneg (schwarzFun_nonneg u x), ← schwarzProfile_norm]
  exact schwarzProfile_le_norm_value u ‖x‖

/-- Any global Lipschitz constant of `continuousRep u` is also a global Lipschitz constant of
`schwarzFun u`. -/
theorem lipschitzWith_schwarzFun (u : W1p (volume : Measure E) ⊤ ∞) {K : ℝ≥0}
    (hK : LipschitzWith K (continuousRep u)) :
    LipschitzWith K (schwarzFun u) :=
  TauCeti.lipschitzWith_toReal_schwarzRearrangement volume hK

/-- `schwarzFun u` is globally Lipschitz on `E`. -/
theorem exists_lipschitzWith_schwarzFun (u : W1p (volume : Measure E) ⊤ ∞) :
    ∃ K : ℝ≥0, LipschitzWith K (schwarzFun u) :=
  let ⟨K, hK⟩ := exists_lipschitzWith_continuousRep u
  ⟨K, lipschitzWith_schwarzFun u hK⟩

/-- `schwarzFun u` is continuous on `E`. -/
theorem continuous_schwarzFun (u : W1p (volume : Measure E) ⊤ ∞) :
    Continuous (schwarzFun u) :=
  let ⟨_, hK⟩ := exists_lipschitzWith_schwarzFun u
  hK.continuous

/-- On a nontrivial space, `r ↦ schwarzProfile u (max r 0)` is globally `K`-Lipschitz on `ℝ`
whenever `continuousRep u` is `K`-Lipschitz on `E`. -/
theorem lipschitzWith_schwarzProfile_max_zero [Nontrivial E] (u : W1p (volume : Measure E) ⊤ ∞)
    {K : ℝ≥0} (hK : LipschitzWith K (continuousRep u)) :
    LipschitzWith K (fun r : ℝ ↦ schwarzProfile u (max r 0)) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hrep : (fun r : ℝ ↦ schwarzProfile u (max r 0)) =
      fun r : ℝ ↦ schwarzFun u (max r 0 • e) := by
    funext r
    have hnorm : ‖max r 0 • e‖ = max r 0 := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (le_max_right r 0)]
    rw [← schwarzProfile_norm, hnorm]
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  have h1 : schwarzProfile u (max r₁ 0) = schwarzFun u (max r₁ 0 • e) :=
    congrFun hrep r₁
  have h2 : schwarzProfile u (max r₂ 0) = schwarzFun u (max r₂ 0 • e) :=
    congrFun hrep r₂
  rw [h1, h2]
  refine ((lipschitzWith_schwarzFun u hK).dist_le_mul (max r₁ 0 • e) (max r₂ 0 • e)).trans ?_
  gcongr
  rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
  exact ((LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul r₁ r₂).trans_eq (one_mul _)

/-- `r ↦ schwarzProfile u (max r 0)` is antitone on `ℝ`. -/
theorem antitone_schwarzProfile_max_zero (u : W1p (volume : Measure E) ⊤ ∞) :
    Antitone (fun r : ℝ ↦ schwarzProfile u (max r 0)) :=
  fun _ _ hr ↦ antitone_schwarzProfile u (max_le_max_right 0 hr)

/-- If `W1p.value u` is `volume`-a.e. nonnegative, then `continuousRep u` is nonnegative
everywhere on `E`. -/
theorem continuousRep_nonneg_of_ae (u : W1p (volume : Measure E) ⊤ ∞)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) :
    ∀ x : E, 0 ≤ continuousRep u x :=
  (Continuous.ae_le_iff_le volume continuous_const (continuous_continuousRep u)).1
    (hnn.trans_eq (continuousRep_ae_eq u).symm)

/-- On a nontrivial space, if `continuousRep u` is nonnegative and radially nonincreasing, then
`schwarzFun u` coincides pointwise everywhere with `continuousRep u`. -/
theorem schwarzFun_eq_continuousRep_of_radial_antitone [Nontrivial E]
    (u : W1p (volume : Measure E) ⊤ ∞) (hnn : ∀ x : E, 0 ≤ continuousRep u x)
    (hanti : ∀ x y : E, ‖x‖ ≤ ‖y‖ → continuousRep u y ≤ continuousRep u x) :
    schwarzFun u = continuousRep u := by
  funext x
  rw [schwarzFun_def,
    MeasureTheory.schwarzRearrangement_eq_of_radial_antitone (continuous_continuousRep u) hanti x,
    ENNReal.toReal_ofReal (hnn x)]

private theorem enorm_schwarzFun_eq (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    ‖schwarzFun u x‖ₑ =
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (continuousRep u y)) x := by
  rw [Real.eNorm_of_nonneg (schwarzFun_nonneg u x), schwarzFun_def,
    ENNReal.ofReal_toReal (schwarzRearrangement_continuousRep_ne_top u x)]

/-- For every `p ∈ [0, ∞]` and every `u : W1p (volume : Measure E) ⊤ ∞` (with no sign assumption),
the `Lᵖ` seminorm of `schwarzFun u` is at most that of `W1p.value u`. -/
theorem eLpNorm_schwarzFun_le (u : W1p (volume : Measure E) ⊤ ∞) (p : ℝ≥0∞) :
    eLpNorm (schwarzFun u) p volume ≤ eLpNorm (W1p.value u : E → ℝ) p volume := by
  let F : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (continuousRep u y)
  have hFm : Measurable F := (continuous_continuousRep u).measurable.ennreal_ofReal
  have h1 : eLpNorm (schwarzFun u) p volume =
      eLpNorm (TauCeti.schwarzRearrangement volume F) p volume :=
    eLpNorm_congr_eNorm_ae (continuous_schwarzFun u).aestronglyMeasurable
      (TauCeti.measurable_schwarzRearrangement volume F).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [eNorm_eq_self, enorm_schwarzFun_eq])
  have h2 : eLpNorm F p volume ≤ eLpNorm (continuousRep u) p volume :=
    eLpNorm_mono_eNorm hFm.aestronglyMeasurable fun y ↦ by
      rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [h1, TauCeti.eLpNorm_schwarzRearrangement volume hFm.aemeasurable p,
    ← eLpNorm_congr_ae (continuousRep_ae_eq u)]
  exact h2

/-- When `0 ≤ᵐ[volume] W1p.value u`, `schwarzFun u` has the same `Lᵖ` seminorm as `W1p.value u`
for every `p ∈ [0, ∞]`. -/
theorem eLpNorm_schwarzFun_eq (u : W1p (volume : Measure E) ⊤ ∞)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (p : ℝ≥0∞) :
    eLpNorm (schwarzFun u) p volume = eLpNorm (W1p.value u : E → ℝ) p volume := by
  have hnn_pt := continuousRep_nonneg_of_ae u hnn
  let F : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (continuousRep u y)
  have hFm : Measurable F := (continuous_continuousRep u).measurable.ennreal_ofReal
  have h1 : eLpNorm (schwarzFun u) p volume =
      eLpNorm (TauCeti.schwarzRearrangement volume F) p volume :=
    eLpNorm_congr_eNorm_ae (continuous_schwarzFun u).aestronglyMeasurable
      (TauCeti.measurable_schwarzRearrangement volume F).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [eNorm_eq_self, enorm_schwarzFun_eq])
  have h2 : eLpNorm F p volume = eLpNorm (continuousRep u) p volume :=
    eLpNorm_congr_eNorm_ae hFm.aestronglyMeasurable
      (continuous_continuousRep u).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [eNorm_eq_self, Real.eNorm_of_nonneg (hnn_pt y)])
  rw [h1, TauCeti.eLpNorm_schwarzRearrangement volume hFm.aemeasurable p, h2,
    eLpNorm_congr_ae (continuousRep_ae_eq u)]

private theorem volume_support_eNorm_schwarzFun (u : W1p (volume : Measure E) ⊤ ∞) :
    volume (Function.support fun x : E ↦ ‖schwarzFun u x‖ₑ) =
      volume {x : E | 0 < continuousRep u x} := by
  have hsupp : (Function.support fun x : E ↦ ‖schwarzFun u x‖ₑ) =
      {x : E | 0 < schwarzFun u x} := by
    ext x
    rw [Function.mem_support, ne_eq, Real.eNorm_of_nonneg (schwarzFun_nonneg u x),
      ENNReal.ofReal_eq_zero, not_le, mem_ofPred_eq]
  rw [hsupp]
  exact TauCeti.addHaar_setOf_lt_toReal_schwarzRearrangement
    (.of_forall (schwarzRearrangement_continuousRep_ne_top u)) le_rfl

/-- If `W1p.value u ∈ Lᵖ(E)`, then `schwarzFun u ∈ Lᵖ(E)` (with no sign assumption on `u`). -/
theorem memLp_schwarzFun_of_memLp (u : W1p (volume : Measure E) ⊤ ∞) {p : ℝ≥0∞}
    (hvp : MemLp (W1p.value u : E → ℝ) p volume) :
    MemLp (schwarzFun u) p volume := by
  by_cases hp : p = 0
  · subst hp
    rw [memLp_zero_iff] at hvp ⊢
    refine ⟨(continuous_schwarzFun u).aestronglyMeasurable, ?_⟩
    rw [volume_support_eNorm_schwarzFun u]
    have hsub : {x : E | 0 < continuousRep u x} ⊆
        Function.support fun x : E ↦ ‖continuousRep u x‖ₑ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.mpr hx.ne'
    have hsupp_ae : (Function.support fun x : E ↦ ‖continuousRep u x‖ₑ) =ᵐ[volume]
        Function.support fun x : E ↦ ‖(W1p.value u : E → ℝ) x‖ₑ := by
      filter_upwards [continuousRep_ae_eq u] with x hx
      simp [hx]
    exact ((measure_mono hsub).trans_eq (measure_congr hsupp_ae)).trans_lt hvp.2
  · rw [memLp_iff_eLpNorm_of_ne_zero hp] at hvp ⊢
    exact (eLpNorm_schwarzFun_le u p).trans_lt hvp

/-- When `0 ≤ᵐ[volume] W1p.value u`, `schwarzFun u ∈ Lᵖ(E)` if and only if `W1p.value u ∈ Lᵖ(E)`. -/
theorem memLp_schwarzFun_iff (u : W1p (volume : Measure E) ⊤ ∞)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) {p : ℝ≥0∞} :
    MemLp (schwarzFun u) p volume ↔ MemLp (W1p.value u : E → ℝ) p volume := by
  by_cases hp : p = 0
  · subst hp
    rw [memLp_zero_iff, memLp_zero_iff, volume_support_eNorm_schwarzFun u]
    have hnn_pt := continuousRep_nonneg_of_ae u hnn
    have hsupp_eq : {x : E | 0 < continuousRep u x} =
        Function.support fun x : E ↦ ‖continuousRep u x‖ₑ := by
      ext x
      rw [Function.mem_support, ne_eq, Real.eNorm_of_nonneg (hnn_pt x), ENNReal.ofReal_eq_zero,
        not_le, mem_ofPred_eq]
    have hsupp_ae : (Function.support fun x : E ↦ ‖continuousRep u x‖ₑ) =ᵐ[volume]
        Function.support fun x : E ↦ ‖(W1p.value u : E → ℝ) x‖ₑ := by
      filter_upwards [continuousRep_ae_eq u] with x hx
      simp [hx]
    rw [hsupp_eq, measure_congr hsupp_ae]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨(continuous_continuousRep u).aestronglyMeasurable.congr
        (continuousRep_ae_eq u), h⟩,
      fun ⟨_, h⟩ ↦ ⟨(continuous_schwarzFun u).aestronglyMeasurable, h⟩⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero hp, memLp_iff_eLpNorm_of_ne_zero hp,
      eLpNorm_schwarzFun_eq u hnn p]

end SchwarzFun

/-! ### 3. Brock–Solynin `W^{1,1} ∩ W^{1,∞}` Sobolev regularity of `f*` -/

section BrockSolynin

private theorem setLIntegral_Ioo_neg_deriv_le {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ) (hφ_anti : Antitone φ) (hφ_nn : ∀ r, 0 ≤ φ r)
    {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (-deriv φ r) ≤ ENNReal.ofReal (φ a) := by
  have hAC : AbsolutelyContinuousOnInterval φ a b :=
    hφ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hint_Ioc : IntegrableOn (deriv φ) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hAC.intervalIntegrable_deriv
  have hint_neg : IntegrableOn (fun r ↦ -deriv φ r) (Ioo a b) volume :=
    (hint_Ioc.mono_set Ioo_subset_Ioc_self).neg
  have hnn_deriv : ∀ r : ℝ, 0 ≤ -deriv φ r := fun r ↦ neg_nonneg.2 (hφ_anti.deriv_nonpos)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_neg (.of_forall hnn_deriv)]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : ∫ r in Ioo a b, -deriv φ r = -(∫ r in a..b, deriv φ r) := by
    rw [integral_neg, intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]
  rw [heq, hAC.integral_deriv_eq_sub, neg_sub]
  linarith [hφ_nn b]

private theorem ofReal_pow_eq_setLIntegral_Ioo {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ k) =
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) r, HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
    fun x _ ↦ hasDerivAt_pow k x
  have hint_cont : Continuous (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1)) := by fun_prop
  have hFTC : ∫ t in (0 : ℝ)..r, (k : ℝ) * t ^ (k - 1) = r ^ k := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable 0 r),
      zero_pow (by omega), sub_zero]
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1)) (Ioo (0 : ℝ) r) volume :=
    hint_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← hFTC, intervalIntegral.integral_of_le hr.le, ← restrict_Ioo_eq_restrict_Ioc,
    ofReal_integral_eq_lintegral_ofReal hint_Ioo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.1.le _)

private theorem setLIntegral_Ioo_pow_mul_neg_deriv_le {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ) (hφ_anti : Antitone φ) (hφ_nn : ∀ r, 0 ≤ φ r)
    {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ k) * ENNReal.ofReal (-deriv φ r) ≤
      ENNReal.ofReal (k : ℝ) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t) := by
  let μR : Measure ℝ := volume.restrict (Ioo (0 : ℝ) R)
  let G : ℝ → ℝ → ℝ≥0∞ := fun r t ↦
    {p : ℝ × ℝ | p.2 < p.1}.indicator
      (fun p ↦ ENNReal.ofReal ((k : ℝ) * p.2 ^ (k - 1)) * ENNReal.ofReal (-deriv φ p.1)) (r, t)
  have hφm : Measurable φ := hφ_lip.continuous.measurable
  have htk_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) :=
    (measurable_const.mul (measurable_id.pow_const (k - 1))).ennreal_ofReal
  have hGm : Measurable (Function.uncurry G) := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact ((measurable_const.mul (measurable_snd.pow_const (k - 1))).ennreal_ofReal).mul
      (((measurable_deriv φ).comp measurable_fst).neg.ennreal_ofReal)
  have hlhs : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ k) * ENNReal.ofReal (-deriv φ r) =
      ∫⁻ r, ∫⁻ t, G r t ∂μR ∂μR := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [ofReal_pow_eq_setLIntegral_Ioo hk hr.1]
    have hmul : (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) *
        ENNReal.ofReal (-deriv φ r) =
        ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) * ENNReal.ofReal (-deriv φ r) :=
      (lintegral_mul_const _ htk_meas).symm
    rw [hmul]
    have hset : Ioo (0 : ℝ) r = Iio r ∩ Ioo (0 : ℝ) R := by
      ext t
      simp only [mem_Ioo, mem_inter_iff, mem_Iio]
      exact ⟨fun ⟨h0, htr⟩ ↦ ⟨htr, h0, htr.trans hr.2⟩, fun ⟨htr, h0, _⟩ ↦ ⟨h0, htr⟩⟩
    have hind : (fun t : ℝ ↦ G r t) =
        (Iio r).indicator
          (fun t ↦ ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) * ENNReal.ofReal (-deriv φ r)) := by
      funext t
      simp only [G, indicator, mem_ofPred_eq, mem_Iio]
    rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      ← hset]
  rw [hlhs, lintegral_lintegral_swap hGm.aemeasurable]
  have hrhs_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t)) :=
    ((measurable_id.pow_const (k - 1)).ennreal_ofReal).mul hφm.ennreal_ofReal
  have hstep : ∫⁻ t, ∫⁻ r, G r t ∂μR ∂μR ≤
      ∫⁻ t in Ioo (0 : ℝ) R,
        ENNReal.ofReal (k : ℝ) *
          (ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hind : (fun r : ℝ ↦ G r t) =
        (Ioi t).indicator
          (fun r ↦ ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) * ENNReal.ofReal (-deriv φ r)) := by
      funext r
      simp only [G, indicator, mem_ofPred_eq, mem_Ioi]
    have hset : Ioi t ∩ Ioo (0 : ℝ) R = Ioo t R := by
      ext r
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨htr, _, hrR⟩ ↦ ⟨htr, hrR⟩, fun ⟨htr, hrR⟩ ↦ ⟨htr, ht.1.trans htr, hrR⟩⟩
    have hm_neg : Measurable fun r : ℝ ↦ ENNReal.ofReal (-deriv φ r) := by fun_prop
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hset, lintegral_const_mul _ hm_neg, ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right
      (setLIntegral_Ioo_neg_deriv_le hφ_lip hφ_anti hφ_nn ht.2.le) _) _
  refine hstep.trans ?_
  rw [lintegral_const_mul _ hrhs_meas]
  exact mul_le_mul_right (lintegral_mono_set Ioo_subset_Ioi_self) _

private theorem setLIntegral_Ioi_eq_iSup_Ioo (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ r in Ioi (0 : ℝ), g r = ⨆ m : ℕ, ∫⁻ r in Ioo (0 : ℝ) ((m : ℝ) + 1), g r := by
  have hcov : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioo (0 : ℝ) ((m : ℝ) + 1) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    refine ⟨fun hr ↦ ?_, fun ⟨_, hr, _⟩ ↦ hr⟩
    obtain ⟨m, hm⟩ := exists_nat_gt r
    exact ⟨m, hr, hm.trans (lt_add_one (m : ℝ))⟩
  have hmono : Monotone fun m : ℕ ↦ (Ioo (0 : ℝ) ((m : ℝ) + 1)).indicator g := by
    intro m₁ m₂ h
    refine indicator_le_indicator_of_subset (Ioo_subset_Ioo_right ?_) (fun _ ↦ zero_le)
    exact_mod_cast Nat.add_le_add_right h 1
  have hiSup : ∀ r : ℝ, (Ioi (0 : ℝ)).indicator g r =
      ⨆ m : ℕ, (Ioo (0 : ℝ) ((m : ℝ) + 1)).indicator g r := by
    intro r
    rw [hcov]
    by_cases hr : ∃ m : ℕ, r ∈ Ioo (0 : ℝ) ((m : ℝ) + 1)
    · obtain ⟨m₀, hm₀⟩ := hr
      rw [indicator_of_mem (mem_iUnion.2 ⟨m₀, hm₀⟩)]
      refine le_antisymm (le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀]))
        (iSup_le fun m ↦ indicator_le_self _ _ r)
    · rw [indicator_of_notMem (by simpa [mem_iUnion] using hr)]
      simp only [not_exists] at hr
      simp [indicator_of_notMem (hr _)]
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [hiSup]
  rw [lintegral_iSup (fun _ ↦ hg.indicator measurableSet_Ioo) hmono]
  congr 1
  funext m
  exact lintegral_indicator measurableSet_Ioo g

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Brock–Solynin `W^{1,1}` gradient regularity of the Schwarz symmetral**: if `u ∈ W^{1,∞}(E)`
has `W1p.value u ∈ L¹(E)`, then `∇ (schwarzFun u) ∈ L¹(E)`. -/
theorem memLp_one_gradient_schwarzFun (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) :
    MemLp (∇ (schwarzFun u)) 1 volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : (∇ (schwarzFun u) : E → E) = 0 :=
      funext fun x ↦ Subsingleton.elim _ _
    rw [hzero]
    exact MemLp.zero
  obtain ⟨K, hK⟩ := exists_lipschitzWith_continuousRep u
  set φ : ℝ → ℝ := fun r ↦ schwarzProfile u (max r 0)
  have hφ_lip : LipschitzWith K φ := lipschitzWith_schwarzProfile_max_zero u hK
  have hφ_anti : Antitone φ := antitone_schwarzProfile_max_zero u
  have hφ_nn : ∀ r : ℝ, 0 ≤ φ r := fun r ↦ schwarzProfile_nonneg u (max r 0)
  have hrep : schwarzFun u = fun x : E ↦ φ ‖x‖ := by
    funext x
    dsimp only [φ]
    rw [max_eq_left (norm_nonneg x), schwarzProfile_norm]
  have hmeas_g : Measurable (∇ (schwarzFun u)) := TauCeti.measurable_gradient (schwarzFun u)
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_one_eq_lintegral_eNorm hmeas_g.aestronglyMeasurable]
  change (∫⁻ x : E, ‖∇ (schwarzFun u) x‖ₑ) < ⊤
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_g.eNorm]
  set n := Module.finrank ℝ E
  have hray : ∀ θ : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ‖∇ (schwarzFun u) (r • (θ : E))‖ₑ) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (-deriv φ r) := by
    intro θ
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae hφ_lip.ae_differentiableAt_real] with r hr hdiff
    have hθ : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
    have hr_pos : 0 < r := hr
    have hnorm_x : ‖r • (θ : E)‖ = r := by
      rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hx_ne : r • (θ : E) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm_x
      exact hr_pos.ne hnorm_x
    have hn_diff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) (r • (θ : E)) :=
      differentiableAt_id.norm ℝ hx_ne
    have hdiff_x : DifferentiableAt ℝ φ ‖r • (θ : E)‖ := hnorm_x.symm ▸ hdiff
    have hfderiv : fderiv ℝ (schwarzFun u) (r • (θ : E)) =
        deriv φ r • fderiv ℝ (fun y : E ↦ ‖y‖) (r • (θ : E)) := by
      have hc : schwarzFun u = φ ∘ norm := hrep
      rw [hc]
      simpa only [hnorm_x] using (hdiff_x.hasDerivAt.comp_hasFDerivAt (r • (θ : E))
        hn_diff.hasFDerivAt).fderiv
    have hgnorm : ‖∇ (schwarzFun u) (r • (θ : E))‖ = -deriv φ r := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hfderiv, norm_smul, norm_fderiv_norm hn_diff,
        mul_one, Real.norm_eq_abs, abs_of_nonpos hφ_anti.deriv_nonpos]
    rw [← ofReal_norm, hgnorm]
  simp_rw [hray]
  rw [lintegral_const]
  refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hmeas_rad : Measurable
      (fun r : ℝ ↦ ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (-deriv φ r)) :=
    ((measurable_id.pow_const (n - 1)).ennreal_ofReal).mul
      (((measurable_deriv φ).neg).ennreal_ofReal)
  rw [setLIntegral_Ioi_eq_iSup_Ioo _ hmeas_rad]
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · have hn0 : n - 1 = 0 := by omega
    simp_rw [hn0, pow_zero, ENNReal.ofReal_one, one_mul]
    refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (φ 0)) fun m ↦ ?_) ENNReal.ofReal_lt_top
    exact setLIntegral_Ioo_neg_deriv_le hφ_lip hφ_anti hφ_nn (by positivity)
  · set k := n - 1
    have hk : 1 ≤ k := by omega
    have htail_fin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k) * ENNReal.ofReal (φ t) < ⊤ := by
      have hs1 : MemLp (schwarzFun u) 1 volume := memLp_schwarzFun_of_memLp u hv1
      have hlint : ∫⁻ x : E, ‖schwarzFun u x‖ₑ < ⊤ := by
        have hlt := hs1.eLpNorm_lt_top
        rwa [eLpNorm_one_eq_lintegral_eNorm (continuous_schwarzFun u).aestronglyMeasurable] at hlt
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (continuous_schwarzFun u).measurable.eNorm] at hlint
      have hpolar : ∀ θ : sphere (0 : E) 1,
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k) * ‖schwarzFun u (t • (θ : E))‖ₑ) =
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k) * ENNReal.ofReal (φ t) := by
        intro θ
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have hpos : 0 < t := ht
        have hnorm_t : ‖t • (θ : E)‖ = t := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hpos.le]
        have hs_eq : schwarzFun u (t • (θ : E)) = φ t := by
          rw [congrFun hrep (t • (θ : E)), hnorm_t]
        rw [Real.eNorm_of_nonneg (schwarzFun_nonneg u _), hs_eq]
      change (∫⁻ θ : sphere (0 : E) 1, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ k) * ‖schwarzFun u (t • (θ : E))‖ₑ) ∂(volume : Measure E).toSphere) <
          ⊤ at hlint
      simp_rw [hpolar] at hlint
      rw [lintegral_const] at hlint
      have hsph_ne : (volume : Measure E).toSphere univ ≠ 0 :=
        Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero volume)
      by_contra htop
      rw [eq_top_iff.2 (not_lt.1 htop), ENNReal.top_mul hsph_ne] at hlint
      exact lt_irrefl ⊤ hlint
    have hint_k1 : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t) < ⊤ := by
      have hdom : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t) ≤
            (Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (φ 0)) t +
              ENNReal.ofReal (t ^ k) * ENNReal.ofReal (φ t) := by
        intro t ht
        have ht0 : 0 < t := ht
        rcases le_or_gt t 1 with ht1 | ht1
        · rw [indicator_of_mem (mem_Ioc.2 ⟨ht0, ht1⟩)]
          refine le_add_of_le_of_nonneg ?_ zero_le
          calc ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t)
              ≤ ENNReal.ofReal 1 * ENNReal.ofReal (φ 0) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_one₀ ht0.le ht1))
                  (ENNReal.ofReal_le_ofReal (hφ_anti ht0.le))
            _ = ENNReal.ofReal (φ 0) := by rw [ENNReal.ofReal_one, one_mul]
        · refine le_add_of_nonneg_of_le zero_le ?_
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (pow_le_pow_right₀ ht1.le (Nat.sub_le k 1))) _
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hdom) ?_
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)]
      refine ENNReal.add_lt_top.2 ⟨?_, htail_fin⟩
      calc ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (φ 0)) t
          ≤ ∫⁻ t : ℝ, (Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (φ 0)) t :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (φ 0) * volume (Ioc (0 : ℝ) 1) :=
            lintegral_indicator_const measurableSet_Ioc _
        _ < ⊤ := by
            rw [Real.volume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (k : ℝ) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (φ t)) fun m ↦ ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_k1)
    exact setLIntegral_Ioo_pow_mul_neg_deriv_le hφ_lip hφ_anti hφ_nn hk ((m : ℝ) + 1)

/-- Bundled `W^{1,∞}(E)` Schwarz symmetral of `u : W1p (volume : Measure E) ⊤ ∞`, constructed
from `schwarzFun u` via `W1p.ofLipschitzMemLp`. -/
def schwarzSymmTop (u : W1p (volume : Measure E) ⊤ ∞) : W1p (volume : Measure E) ⊤ ∞ :=
  ofLipschitzMemLp (schwarzFun u) (exists_lipschitzWith_schwarzFun u)
    ⟨‖W1p.value u‖, abs_schwarzFun_le u⟩

/-- Definitional formula for `AnisotropicSobolev.schwarzSymmTop`. -/
theorem schwarzSymmTop_def (u : W1p (volume : Measure E) ⊤ ∞) :
    schwarzSymmTop u =
      ofLipschitzMemLp (schwarzFun u) (exists_lipschitzWith_schwarzFun u)
        ⟨‖W1p.value u‖, abs_schwarzFun_le u⟩ :=
  rfl

@[simp]
theorem continuousRep_schwarzSymmTop (u : W1p (volume : Measure E) ⊤ ∞) :
    continuousRep (schwarzSymmTop u) = schwarzFun u :=
  continuousRep_ofLipschitzMemLp (schwarzFun u) (exists_lipschitzWith_schwarzFun u)
    ⟨‖W1p.value u‖, abs_schwarzFun_le u⟩

/-- The value component of `schwarzSymmTop u` agrees `volume`-almost everywhere with
`schwarzFun u`. -/
theorem value_schwarzSymmTop_ae (u : W1p (volume : Measure E) ⊤ ∞) :
    W1p.value (schwarzSymmTop u) =ᵐ[volume] schwarzFun u :=
  value_ofLipschitzMemLp_ae (schwarzFun u) (exists_lipschitzWith_schwarzFun u)
    ⟨‖W1p.value u‖, abs_schwarzFun_le u⟩

/-- The weak gradient of `schwarzSymmTop u` agrees `volume`-almost everywhere with
`∇ (schwarzFun u)`. -/
theorem gradient_schwarzSymmTop_ae (u : W1p (volume : Measure E) ⊤ ∞) :
    W1p.gradient (schwarzSymmTop u) =ᵐ[volume] ∇ (schwarzFun u) :=
  gradient_ofLipschitzMemLp_ae (schwarzFun u) (exists_lipschitzWith_schwarzFun u)
    ⟨‖W1p.value u‖, abs_schwarzFun_le u⟩

/-- `W1p.value (schwarzSymmTop u)` is `volume`-almost everywhere nonnegative. -/
theorem value_schwarzSymmTop_nonneg_ae (u : W1p (volume : Measure E) ⊤ ∞) :
    0 ≤ᵐ[volume] (W1p.value (schwarzSymmTop u) : E → ℝ) := by
  filter_upwards [value_schwarzSymmTop_ae u] with x hx
  rw [Pi.zero_apply, hx]
  exact schwarzFun_nonneg u x

/-- If `W1p.value u ∈ L¹(E)`, then `W1p.value (schwarzSymmTop u) ∈ L¹(E)`. -/
theorem memLp_one_value_schwarzSymmTop (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) :
    MemLp (W1p.value (schwarzSymmTop u) : E → ℝ) 1 volume :=
  (memLp_schwarzFun_of_memLp u hv1).ae_eq (value_schwarzSymmTop_ae u).symm

/-- If `W1p.value u ∈ L¹(E)`, then `W1p.gradient (schwarzSymmTop u) ∈ L¹(E)`. -/
theorem memLp_one_gradient_schwarzSymmTop (u : W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) :
    MemLp (W1p.gradient (schwarzSymmTop u) : E → E) 1 volume :=
  (memLp_one_gradient_schwarzFun u hv1).ae_eq (gradient_schwarzSymmTop_ae u).symm

/-- When `0 ≤ᵐ[volume] W1p.value u`, `W1p.value (schwarzSymmTop u)` has the same `Lᵖ` seminorm as
`W1p.value u` for every `p ∈ [0, ∞]`. -/
theorem eLpNorm_value_schwarzSymmTop (u : W1p (volume : Measure E) ⊤ ∞)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (p : ℝ≥0∞) :
    eLpNorm (W1p.value (schwarzSymmTop u) : E → ℝ) p volume =
      eLpNorm (W1p.value u : E → ℝ) p volume := by
  rw [eLpNorm_congr_ae (value_schwarzSymmTop_ae u), eLpNorm_schwarzFun_eq u hnn p]

/-- If `0 ≤ᵐ[volume] W1p.value u` and `continuousRep u ≠ 0`, then
`continuousRep (schwarzSymmTop u) ≠ 0`. -/
theorem continuousRep_schwarzSymmTop_ne_zero_of_ne_zero (u : W1p (volume : Measure E) ⊤ ∞)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : E → ℝ)) (hne : continuousRep u ≠ 0) :
    continuousRep (schwarzSymmTop u) ≠ 0 := by
  intro hzero
  rw [continuousRep_schwarzSymmTop] at hzero
  have htop : eLpNorm (W1p.value u : E → ℝ) ⊤ volume = 0 := by
    rw [← eLpNorm_schwarzFun_eq u hnn ⊤, hzero, eLpNorm_zero]
  have hrep_top : eLpNorm (continuousRep u) ⊤ volume = 0 := by
    rwa [eLpNorm_congr_ae (continuousRep_ae_eq u)]
  have hae : continuousRep u =ᵐ[volume] (0 : E → ℝ) :=
    (eLpNorm_eq_zero_iff (by simp)).1 hrep_top
  exact hne (((continuous_continuousRep u).ae_eq_iff_eq volume continuous_zero).1 hae)

/-- `continuousRep (schwarzSymmTop u)` is radially symmetric. -/
theorem schwarzSymmTop_radial (u : W1p (volume : Measure E) ⊤ ∞) {x y : E} (h : ‖x‖ = ‖y‖) :
    continuousRep (schwarzSymmTop u) x = continuousRep (schwarzSymmTop u) y := by
  rw [continuousRep_schwarzSymmTop]
  exact schwarzFun_eq_of_norm_eq u h

/-- `continuousRep (schwarzSymmTop u)` is radially nonincreasing. -/
theorem schwarzSymmTop_le_of_norm_le (u : W1p (volume : Measure E) ⊤ ∞) {x y : E}
    (h : ‖x‖ ≤ ‖y‖) :
    continuousRep (schwarzSymmTop u) y ≤ continuousRep (schwarzSymmTop u) x := by
  rw [continuousRep_schwarzSymmTop]
  exact schwarzFun_le_of_norm_le u h

end BrockSolynin

/-! ### 4. Volume-preserving affine pullbacks (`SL(E)` + translation) on `W1p` -/

section CompAffineSL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem le_restrict_top_volume :
    (volume : Measure E) ≤ (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
  simp

/-- Precomposition on `W^{1,p}(E)` with a volume-preserving affine map `x ↦ φ x + b`
(`|LinearMap.det φ.toLinearMap| = 1`), bundled as a continuous linear operator. -/
def compAffineSL {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) :
    W1p (volume : Measure E) ⊤ p →L[ℝ] W1p (volume : Measure E) ⊤ p :=
  W1p.compMeasurePreservingL (MeasureTheory.measurePreserving_linearEquiv_add φ hdet b) rfl
    ((LipschitzWith.of_dist_le_mul (K := ‖φ.toContinuousLinearMap‖₊) fun x y ↦ by
      simpa only [dist_eq_norm, add_sub_add_right_eq_sub, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_toLinearMap] using φ.toContinuousLinearMap.lipschitzWith.dist_le_mul x y
      ).locallyLipschitz.locallyLipschitzOn)
    (fun x _ ↦ le_of_eq (congrArg norm (φ.toContinuousLinearMap.hasFDerivAt.add_const b).fderiv))

/-- The value of `compAffineSL φ hdet b u` agrees `volume`-almost everywhere with
`x ↦ W1p.value u (φ x + b)`. -/
theorem value_compAffineSL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ p) :
    W1p.value (compAffineSL φ hdet b u) =ᵐ[volume] fun x ↦ W1p.value u (φ x + b) := by
  unfold compAffineSL
  exact (W1p.value_compMeasurePreservingL_ae
    (MeasureTheory.measurePreserving_linearEquiv_add φ hdet b) rfl _ _ u).filter_mono
    (ae_mono le_restrict_top_volume)

/-- The canonical continuous representative of `compAffineSL φ hdet b u` equals `x ↦ u* (φ x + b)`
everywhere on `E`. -/
theorem continuousRep_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E)
    (u : W1p (volume : Measure E) ⊤ ∞) (x : E) :
    continuousRep (compAffineSL φ hdet b u) x = continuousRep u (φ x + b) := by
  have hmp := MeasureTheory.measurePreserving_linearEquiv_add φ hdet b
  have hcont_rhs : Continuous (fun y : E ↦ continuousRep u (φ y + b)) :=
    (continuous_continuousRep u).comp (φ.toContinuousLinearMap.continuous.add continuous_const)
  have hae : continuousRep (compAffineSL φ hdet b u) =ᵐ[volume]
      fun y : E ↦ continuousRep u (φ y + b) :=
    (continuousRep_ae_eq _).trans ((value_compAffineSL_ae φ hdet b u).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp (continuousRep_ae_eq u).symm))
  exact congrFun
    (((continuous_continuousRep _).ae_eq_iff_eq volume hcont_rhs).1 hae) x

/-- **Chain rule for `compAffineSL`**: the weak gradient of `compAffineSL φ hdet b u` agrees
`volume`-almost everywhere with `x ↦ φ.toContinuousLinearMap.adjoint (W1p.gradient u (φ x + b))`. -/
theorem gradient_compAffineSL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ p) :
    W1p.gradient (compAffineSL φ hdet b u) =ᵐ[volume]
      fun x ↦ φ.toContinuousLinearMap.adjoint (W1p.gradient u (φ x + b)) := by
  unfold compAffineSL
  have hgrad := (W1p.gradient_compMeasurePreservingL_ae
    (MeasureTheory.measurePreserving_linearEquiv_add φ hdet b) rfl
    ((LipschitzWith.of_dist_le_mul (K := ‖φ.toContinuousLinearMap‖₊) fun x y ↦ by
      simpa only [dist_eq_norm, add_sub_add_right_eq_sub, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_toLinearMap] using φ.toContinuousLinearMap.lipschitzWith.dist_le_mul x y
      ).locallyLipschitz.locallyLipschitzOn)
    (fun x _ ↦ le_of_eq (congrArg norm (φ.toContinuousLinearMap.hasFDerivAt.add_const b).fderiv))
    u).filter_mono (ae_mono le_restrict_top_volume)
  filter_upwards [hgrad] with x hx
  have hf : fderiv ℝ (fun y : E ↦ φ y + b) x = φ.toContinuousLinearMap :=
    (φ.toContinuousLinearMap.hasFDerivAt.add_const b).fderiv
  rw [hx, hf]

/-- `compAffineSL` preserves `L¹(E)` membership of the value component. -/
theorem memLp_one_value_compAffineSL {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ p)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 volume) :
    MemLp (W1p.value (compAffineSL φ hdet b u) : E → ℝ) 1 volume :=
  (hv1.comp_measurePreserving (MeasureTheory.measurePreserving_linearEquiv_add φ hdet b)).ae_eq
    (value_compAffineSL_ae φ hdet b u).symm

/-- `compAffineSL` preserves `L¹(E)` membership of the weak gradient. -/
theorem memLp_one_gradient_compAffineSL {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ p)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 volume) :
    MemLp (W1p.gradient (compAffineSL φ hdet b u) : E → E) 1 volume :=
  (φ.toContinuousLinearMap.adjoint.comp_memLp'
    (hg1.comp_measurePreserving (MeasureTheory.measurePreserving_linearEquiv_add φ hdet b))).ae_eq
    (gradient_compAffineSL_ae φ hdet b u).symm

/-- Volume-preserving affine pullbacks preserve the Schwarz radial profile. -/
theorem schwarzProfile_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ ∞) :
    schwarzProfile (compAffineSL φ hdet b u) = schwarzProfile u := by
  have hmp := MeasureTheory.measurePreserving_linearEquiv_add φ hdet b
  funext r
  rw [schwarzProfile_def, schwarzProfile_def]
  congr 1
  refine iSup_congr fun t ↦ ?_
  have hmeas : MeasurableSet {z : E | t < ENNReal.ofReal (continuousRep u z)} :=
    measurableSet_lt measurable_const (continuous_continuousRep u).measurable.ennreal_ofReal
  have hpre : {y : E | t < ENNReal.ofReal (continuousRep (compAffineSL φ hdet b u) y)} =
      (fun y : E ↦ φ y + b) ⁻¹' {z : E | t < ENNReal.ofReal (continuousRep u z)} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, continuousRep_compAffineSL]
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet]

/-- Volume-preserving affine pullbacks preserve `schwarzFun`. -/
theorem schwarzFun_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ ∞) :
    schwarzFun (compAffineSL φ hdet b u) = schwarzFun u := by
  funext x
  rw [← schwarzProfile_norm, ← schwarzProfile_norm, schwarzProfile_compAffineSL]

/-- Volume-preserving affine pullbacks preserve `schwarzSymmTop`. -/
theorem schwarzSymmTop_compAffineSL (φ : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det φ.toLinearMap| = 1) (b : E) (u : W1p (volume : Measure E) ⊤ ∞) :
    schwarzSymmTop (compAffineSL φ hdet b u) = schwarzSymmTop u := by
  refine W1p.ext_value (Lp.ext ?_)
  have hae : (W1p.value (schwarzSymmTop (compAffineSL φ hdet b u)) : E → ℝ) =ᵐ[volume]
      W1p.value (schwarzSymmTop u) :=
    (value_schwarzSymmTop_ae _).trans
      ((EventuallyEq.of_eq (schwarzFun_compAffineSL φ hdet b u)).trans
        (value_schwarzSymmTop_ae u).symm)
  exact hae.filter_mono (ae_mono Measure.restrict_le_self)

end CompAffineSL

/-! ### 5. Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Centered tent witness**: the compactly supported tent `x ↦ max (1 - ‖x‖) 0` on
`EuclideanSpace ℝ (Fin 2)` defines an element of `W^{1,1}(ℝ²) ∩ W^{1,∞}(ℝ²)` whose `schwarzSymmTop`
recovers the tent representative everywhere, is radial, and lies in `W^{1,1}(ℝ²) ∩ W^{1,∞}(ℝ²)`. -/
theorem exists_tent_schwarzSymmTop_fin2 :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ∞,
      continuousRep u = (fun x ↦ max (1 - ‖x‖) 0) ∧
      continuousRep (schwarzSymmTop u) = continuousRep u ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ →
        continuousRep (schwarzSymmTop u) x = continuousRep (schwarzSymmTop u) y) ∧
      MemLp (W1p.value (schwarzSymmTop u) : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ∧
      MemLp (W1p.gradient (schwarzSymmTop u) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 volume ∧
      continuousRep (schwarzSymmTop u) ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨u, hrep, hv1, _, hu0⟩ := exists_tent_w1p_top_memLp_one
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ continuousRep u x := fun x ↦ by
    rw [hrep]
    exact le_max_right _ _
  have hnn_ae : 0 ≤ᵐ[volume] (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    filter_upwards [continuousRep_ae_eq u] with x hx
    rw [Pi.zero_apply, ← hx]
    exact hnn x
  have hanti : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ ‖y‖ →
      continuousRep u y ≤ continuousRep u x := fun x y hxy ↦ by
    rw [hrep]
    exact max_le_max_right 0 (sub_le_sub_left hxy 1)
  have hne : continuousRep u ≠ 0 := fun h0 ↦ by
    rw [h0] at hu0
    exact zero_ne_one hu0
  refine ⟨u, hrep, ?_, fun _ _ hxy ↦ schwarzSymmTop_radial u hxy,
    memLp_one_value_schwarzSymmTop u hv1, memLp_one_gradient_schwarzSymmTop u hv1,
    continuousRep_schwarzSymmTop_ne_zero_of_ne_zero u hnn_ae hne⟩
  rw [continuousRep_schwarzSymmTop]
  exact schwarzFun_eq_continuousRep_of_radial_antitone u hnn hanti

/-- **Non-radial affine-translated tent witness**: translating the tent on
`EuclideanSpace ℝ (Fin 2)` via `compAffineSL` produces a genuinely non-radial element of
`W^{1,1}(ℝ²) ∩ W^{1,∞}(ℝ²)` whose `schwarzSymmTop` recovers the centered tent everywhere. -/
theorem exists_translated_tent_schwarzSymmTop_fin2 :
    ∃ u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ∞,
      (∃ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ ∧ continuousRep v x ≠ continuousRep v y) ∧
      MemLp (W1p.value v : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ∧
      MemLp (W1p.gradient v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 volume ∧
      continuousRep (schwarzSymmTop v) = continuousRep u ∧
      continuousRep u = fun x ↦ max (1 - ‖x‖) 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨u, hrep, hv1, hg1, _⟩ := exists_tent_w1p_top_memLp_one
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hb_norm : ‖b‖ = 1 := by simp [b]
  have hdet : |LinearMap.det (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap| = 1 := by
    simp
  set v := compAffineSL (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) hdet b u
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ continuousRep u x := fun x ↦ by
    rw [hrep]
    exact le_max_right _ _
  have hanti : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ ‖y‖ →
      continuousRep u y ≤ continuousRep u x := fun x y hxy ↦ by
    rw [hrep]
    exact max_le_max_right 0 (sub_le_sub_left hxy 1)
  refine ⟨u, v, ⟨-b, b, norm_neg b, ?_⟩,
    memLp_one_value_compAffineSL _ hdet b u hv1,
    memLp_one_gradient_compAffineSL _ hdet b u hg1, ?_, hrep⟩
  · have h1 : continuousRep v (-b) = 1 := by
      rw [continuousRep_compAffineSL, LinearEquiv.refl_apply, neg_add_cancel, hrep]
      simp
    have h2 : continuousRep v b = 0 := by
      have h2b : ‖b + b‖ = 2 := by
        rw [← two_smul ℝ b, norm_smul, hb_norm, Real.norm_of_nonneg (by positivity), mul_one]
      rw [continuousRep_compAffineSL, LinearEquiv.refl_apply, hrep]
      dsimp only
      rw [h2b]
      norm_num
    rw [h1, h2]
    exact one_ne_zero
  · rw [schwarzSymmTop_compAffineSL, continuousRep_schwarzSymmTop]
    exact schwarzFun_eq_continuousRep_of_radial_antitone u hnn hanti

end Witnesses

end AnisotropicSobolev
