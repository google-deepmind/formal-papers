module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import PaperLib.Geometry.FractionalPerimeter.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.BoundedVariation.Perimeter

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Whole-Space $W^{s,1}$ Gagliardo Interpolation and $L^1$-Continuity of Fractional Perimeter

This module bridges the canonical fractional Sobolev energy `TauCeti.gagliardoEnergy 1 s Set.univ`,
seminorm `TauCeti.gagliardoSeminorm 1 s Set.univ`, and membership predicate
`TauCeti.MemWsp 1 s Set.univ` with the nonlocal interaction functional
`MeasureTheory.nonlocalInteraction` on a finite-dimensional real inner product space `E`, proves
the Brasco--Lindgren--Parini $BV$--$W^{s,1}$ interpolation inequality bounding
`TauCeti.gagliardoEnergy 1 s Set.univ u` and `TauCeti.gagliardoSeminorm 1 s Set.univ u` in terms of
the $L^1$ norm and the distributional total variation `TauCeti.totalVariationOn volume ⊤ u`,
deduces the continuous embedding $L^1(E) \cap BV(E) \hookrightarrow W^{s,1}(E)$, specializes this
interpolation to characteristic functions to obtain fractional-classical perimeter interpolation
and $L^1$-continuity of the fractional perimeter under uniform classical perimeter bounds, and
records benchmark positivity and $s \le 0$ divergence sharpness witnesses on Euclidean balls.

## Main declarations

* `MeasureTheory.gagliardoEnergy_one_univ_eq`,
  `MeasureTheory.abs_toReal_gagliardoEnergy_one_univ_sub_le`, and
  `MeasureTheory.gagliardoEnergy_one_univ_indicator_one`: canonical bridge identities expressing
  `TauCeti.gagliardoEnergy 1 s Set.univ u` as the double Lebesgue integral
  `∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ * (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (dim E + s)`, establishing the
  reverse triangle inequality on `ℝ`, and relating indicator energy to
  `MeasureTheory.nonlocalInteraction s A Aᶜ`.
* `MeasureTheory.w1sGagliardo`, `MeasureTheory.w1sGagliardo_def`, `MeasureTheory.w1sGagliardo_zero`,
  `MeasureTheory.w1sGagliardo_const`, `MeasureTheory.w1sGagliardo_neg`,
  `MeasureTheory.w1sGagliardo_congr_ae`, `MeasureTheory.w1sGagliardo_smul_right`,
  `MeasureTheory.w1sGagliardo_add_le`, `MeasureTheory.w1sGagliardo_sub_le`,
  `MeasureTheory.abs_toReal_w1sGagliardo_sub_le`, and
  `MeasureTheory.w1sGagliardo_indicator_one`: compatibility alias and forwarding shims unifying
  `MeasureTheory.w1sGagliardo` onto `TauCeti.gagliardoEnergy 1 s Set.univ`.
* `MeasureTheory.bvGagliardoConst`, `MeasureTheory.bvGagliardoConst_pos`, and
  `MeasureTheory.bvGagliardoConst_eq_finrank_mul_volume_ball`: the sharp dimensional interpolation
  constant and its unit-ball volume formula via `InnerProductSpace.volume_ball`.
* `MeasureTheory.gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow`,
  `MeasureTheory.exists_gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow`,
  `MeasureTheory.toReal_gagliardoEnergy_one_univ_le_of_integrable`,
  `MeasureTheory.memWsp_one_univ_of_integrable_of_totalVariation_lt_top`, and
  `MeasureTheory.gagliardoSeminorm_one_univ_le_of_integrable` (with forwarding shims
  `MeasureTheory.w1sGagliardo_le_l1_rpow_mul_totalVariation_rpow`,
  `MeasureTheory.exists_w1sGagliardo_le_l1_rpow_mul_totalVariation_rpow`, and
  `MeasureTheory.toReal_w1sGagliardo_le_of_integrable`): explicit and existential $BV$--$W^{s,1}$
  interpolation inequalities and the $L^1 \cap BV \hookrightarrow W^{s,1}$ embedding.
* `MeasureTheory.nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow`,
  `MeasureTheory.exists_nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow`, and
  `MeasureTheory.toReal_nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow`:
  fractional-classical perimeter interpolation for sets of finite volume.
* `MeasureTheory.nonlocalInteraction_compl_lt_top_of_perimeter_lt_top`: finiteness of the global
  fractional perimeter `nonlocalInteraction s A Aᶜ` from finite classical perimeter in dimensions
  `2 ≤ Module.finrank ℝ E`, without assuming `volume A < ⊤`.
* `MeasureTheory.tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1_of_volume_lt_top` and
  `MeasureTheory.tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1`: $L^1$-continuity of the
  global fractional perimeter under a uniform classical perimeter bound.
* `MeasureTheory.toReal_nonlocalInteraction_ball_compl_pos` and
  `MeasureTheory.nonlocalInteraction_unitBall_compl_eq_top_of_nonpos`: benchmark strict positivity
  and finiteness on balls for `0 < s < 1`, and divergence to `⊤` on the unit ball for `s ≤ 0`.

## References

* Vesa Julin, Giampiero Palatucci, *A counterexample to the fractional Michael-Simon
  inequality*, arXiv:2610.27973 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology symmDiff

/-! ### Whole-space $W^{s,1}$ Gagliardo energy bridge and compatibility shims -/

section W1sGagliardo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bridge identity expressing `TauCeti.gagliardoEnergy 1 s Set.univ u` as the double Lebesgue
integral `∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ * (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (dim E + s)`. -/
theorem gagliardoEnergy_one_univ_eq (s : ℝ) (u : E → ℝ) :
    TauCeti.gagliardoEnergy 1 s Set.univ u =
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ * (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rw [ENNReal.rpow_one, one_mul, div_eq_mul_inv, ofReal_norm, ENNReal.inv_rpow]

private theorem measurable_w1sKernel (s : ℝ) :
    Measurable fun p : E × E ↦
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) :=
  (((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).inv
    ).pow_const _

private theorem aemeasurable_w1sIntegrand (s : ℝ) {u : E → ℝ} (hu : AEMeasurable u volume) :
    AEMeasurable (fun p : E × E ↦
      ‖u p.1 - u p.2‖ₑ * (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))
      (volume.prod volume) := by
  have hu1 : AEMeasurable (fun p : E × E ↦ u p.1) (volume.prod volume) :=
    hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hu2 : AEMeasurable (fun p : E × E ↦ u p.2) (volume.prod volume) :=
    hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hu1.sub hu2).eNorm.mul (measurable_w1sKernel s).aemeasurable

private theorem gagliardoEnergy_one_univ_add_le {s : ℝ} {u v : E → ℝ}
    (hu : AEMeasurable u volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ (u + v) ≤
      TauCeti.gagliardoEnergy 1 s Set.univ u + TauCeti.gagliardoEnergy 1 s Set.univ v := by
  let K : E → E → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hu_outer : AEMeasurable (fun x : E ↦ ∫⁻ y, ‖u x - u y‖ₑ * K x y) volume :=
    (aemeasurable_w1sIntegrand s hu).lintegral_prod_right'
  rw [gagliardoEnergy_one_univ_eq, gagliardoEnergy_one_univ_eq, gagliardoEnergy_one_univ_eq,
    ← lintegral_add_left' hu_outer]
  refine lintegral_mono_ae ?_
  filter_upwards with x
  have hu_inner : AEMeasurable (fun y : E ↦ ‖u x - u y‖ₑ * K x y) volume :=
    (aemeasurable_const.sub hu).eNorm.mul
      ((measurable_w1sKernel s).comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [← lintegral_add_left' hu_inner]
  refine lintegral_mono fun y ↦ ?_
  have htri : ‖(u + v) x - (u + v) y‖ₑ ≤ ‖u x - u y‖ₑ + ‖v x - v y‖ₑ := by
    change ‖(u x + v x) - (u y + v y)‖ₑ ≤ ‖u x - u y‖ₑ + ‖v x - v y‖ₑ
    rw [show (u x + v x) - (u y + v y) = (u x - u y) + (v x - v y) by ring]
    exact eNorm_add_le _ _
  calc
    ‖(u + v) x - (u + v) y‖ₑ * K x y
      ≤ (‖u x - u y‖ₑ + ‖v x - v y‖ₑ) * K x y := by gcongr
    _ = ‖u x - u y‖ₑ * K x y + ‖v x - v y‖ₑ * K x y := add_mul _ _ _

private theorem gagliardoEnergy_one_univ_sub_le {s : ℝ} {u v : E → ℝ}
    (hu : AEMeasurable u volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ (u - v) ≤
      TauCeti.gagliardoEnergy 1 s Set.univ u + TauCeti.gagliardoEnergy 1 s Set.univ v := by
  rw [sub_eq_add_neg, ← TauCeti.gagliardoEnergy_neg 1 s Set.univ v]
  exact gagliardoEnergy_one_univ_add_le hu

/-- Reverse triangle inequality for the real-valued whole-space $W^{s,1}$ Gagliardo energy
`TauCeti.gagliardoEnergy 1 s Set.univ` on almost-everywhere measurable functions with finite
energy. -/
theorem abs_toReal_gagliardoEnergy_one_univ_sub_le {s : ℝ} {u v : E → ℝ}
    (hu_meas : AEMeasurable u volume) (hv_meas : AEMeasurable v volume)
    (hu : TauCeti.gagliardoEnergy 1 s Set.univ u ≠ ⊤)
    (hv : TauCeti.gagliardoEnergy 1 s Set.univ v ≠ ⊤) :
    |(TauCeti.gagliardoEnergy 1 s Set.univ u).toReal -
      (TauCeti.gagliardoEnergy 1 s Set.univ v).toReal| ≤
      (TauCeti.gagliardoEnergy 1 s Set.univ (u - v)).toReal := by
  have huv : TauCeti.gagliardoEnergy 1 s Set.univ (u - v) ≠ ⊤ :=
    ((gagliardoEnergy_one_univ_sub_le hu_meas).trans_lt
      (ENNReal.add_lt_top.2 ⟨hu.lt_top, hv.lt_top⟩)).ne
  have h1 : TauCeti.gagliardoEnergy 1 s Set.univ u ≤
      TauCeti.gagliardoEnergy 1 s Set.univ (u - v) + TauCeti.gagliardoEnergy 1 s Set.univ v := by
    simpa [sub_add_cancel] using gagliardoEnergy_one_univ_add_le (v := v) (hu_meas.sub hv_meas)
  have h2 : TauCeti.gagliardoEnergy 1 s Set.univ v ≤
      TauCeti.gagliardoEnergy 1 s Set.univ (u - v) + TauCeti.gagliardoEnergy 1 s Set.univ u := by
    have hsub_sym : TauCeti.gagliardoEnergy 1 s Set.univ (v - u) =
        TauCeti.gagliardoEnergy 1 s Set.univ (u - v) := by
      rw [← TauCeti.gagliardoEnergy_neg 1 s Set.univ (u - v), neg_sub]
    rw [← hsub_sym]
    simpa [sub_add_cancel] using gagliardoEnergy_one_univ_add_le (v := u) (hv_meas.sub hu_meas)
  have h1R : (TauCeti.gagliardoEnergy 1 s Set.univ u).toReal ≤
      (TauCeti.gagliardoEnergy 1 s Set.univ (u - v)).toReal +
        (TauCeti.gagliardoEnergy 1 s Set.univ v).toReal := by
    rw [← ENNReal.toReal_add huv hv]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨huv, hv⟩) h1
  have h2R : (TauCeti.gagliardoEnergy 1 s Set.univ v).toReal ≤
      (TauCeti.gagliardoEnergy 1 s Set.univ (u - v)).toReal +
        (TauCeti.gagliardoEnergy 1 s Set.univ u).toReal := by
    rw [← ENNReal.toReal_add huv hu]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨huv, hu⟩) h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The whole-space $W^{s,1}$ Gagliardo energy of the indicator function `A.indicator 1` of a
null-measurable set `A` equals twice the nonlocal interaction `nonlocalInteraction s A Aᶜ`. -/
theorem gagliardoEnergy_one_univ_indicator_one (s : ℝ) {A : Set E}
    (hA : NullMeasurableSet A volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ (A.indicator (1 : E → ℝ)) =
      2 * nonlocalInteraction s A Aᶜ := by
  let K : E → E → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  let G : E → E → ℝ≥0∞ := fun x y ↦
    ‖A.indicator (1 : E → ℝ) x - A.indicator (1 : E → ℝ) y‖ₑ * K x y
  have hsplit : (Set.univ : Set E) = A ∪ Aᶜ := (Set.union_compl_self A).symm
  have hd : Disjoint A Aᶜ := disjoint_compl_right
  have hAc : NullMeasurableSet Aᶜ volume := hA.compl
  have h_in_A (x : E) (hx : x ∈ A) : (∫⁻ y, G x y) = ∫⁻ y in Aᶜ, K x y := by
    have hae0 : ∀ᵐ y ∂(volume.restrict A), G x y = 0 := by
      filter_upwards [ae_restrict_mem₀ hA] with y hy
      simp [G, indicator_of_mem hx, indicator_of_mem hy]
    have hae1 : ∀ᵐ y ∂(volume.restrict Aᶜ), G x y = K x y := by
      filter_upwards [ae_restrict_mem₀ hAc] with y hy
      have hy' : y ∉ A := hy
      simp [G, indicator_of_mem hx, indicator_of_notMem hy']
    calc
      ∫⁻ y, G x y = ∫⁻ y in Set.univ, G x y := by rw [Measure.restrict_univ]
      _ = (∫⁻ y in A, G x y) + ∫⁻ y in Aᶜ, G x y := by
          rw [hsplit, Measure.restrict_union₀ hd.aedisjoint hAc, lintegral_add_measure]
      _ = ∫⁻ y in Aᶜ, K x y := by
          rw [lintegral_congr_ae hae0, lintegral_zero, zero_add, lintegral_congr_ae hae1]
  have h_in_Ac (x : E) (hx : x ∈ Aᶜ) : (∫⁻ y, G x y) = ∫⁻ y in A, K x y := by
    have hx' : x ∉ A := hx
    have hae0 : ∀ᵐ y ∂(volume.restrict Aᶜ), G x y = 0 := by
      filter_upwards [ae_restrict_mem₀ hAc] with y hy
      have hy' : y ∉ A := hy
      simp [G, indicator_of_notMem hx', indicator_of_notMem hy']
    have hae1 : ∀ᵐ y ∂(volume.restrict A), G x y = K x y := by
      filter_upwards [ae_restrict_mem₀ hA] with y hy
      simp [G, indicator_of_notMem hx', indicator_of_mem hy]
    calc
      ∫⁻ y, G x y = ∫⁻ y in Set.univ, G x y := by rw [Measure.restrict_univ]
      _ = (∫⁻ y in A, G x y) + ∫⁻ y in Aᶜ, G x y := by
          rw [hsplit, Measure.restrict_union₀ hd.aedisjoint hAc, lintegral_add_measure]
      _ = ∫⁻ y in A, K x y := by
          rw [lintegral_congr_ae hae1, lintegral_congr_ae hae0, lintegral_zero, add_zero]
  have h1 : (∫⁻ x in A, ∫⁻ y, G x y) = nonlocalInteraction s A Aᶜ := by
    have hae : ∀ᵐ x ∂(volume.restrict A), (∫⁻ y, G x y) = ∫⁻ y in Aᶜ, K y x := by
      filter_upwards [ae_restrict_mem₀ hA] with x hx
      rw [h_in_A x hx]
      exact lintegral_congr fun y ↦ by dsimp [K]; rw [norm_sub_rev]
    rw [lintegral_congr_ae hae, ← nonlocalInteraction_def, nonlocalInteraction_comm]
  have h2 : (∫⁻ x in Aᶜ, ∫⁻ y, G x y) = nonlocalInteraction s A Aᶜ := by
    have hae : ∀ᵐ x ∂(volume.restrict Aᶜ), (∫⁻ y, G x y) = ∫⁻ y in A, K y x := by
      filter_upwards [ae_restrict_mem₀ hAc] with x hx
      rw [h_in_Ac x hx]
      exact lintegral_congr fun y ↦ by dsimp [K]; rw [norm_sub_rev]
    rw [lintegral_congr_ae hae, ← nonlocalInteraction_def]
  rw [gagliardoEnergy_one_univ_eq]
  change ∫⁻ x, ∫⁻ y, G x y = 2 * nonlocalInteraction s A Aᶜ
  calc
    ∫⁻ x, ∫⁻ y, G x y = ∫⁻ x in Set.univ, ∫⁻ y, G x y := by rw [Measure.restrict_univ]
    _ = (∫⁻ x in A, ∫⁻ y, G x y) + ∫⁻ x in Aᶜ, ∫⁻ y, G x y := by
        rw [hsplit, Measure.restrict_union₀ hd.aedisjoint hAc, lintegral_add_measure]
    _ = 2 * nonlocalInteraction s A Aᶜ := by rw [h1, h2, two_mul]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
whole-space $W^{s,1}$ Gagliardo seminorm unified onto `TauCeti.gagliardoEnergy 1 s Set.univ`. -/
abbrev w1sGagliardo (s : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  TauCeti.gagliardoEnergy 1 s Set.univ u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
unfolding identity for `MeasureTheory.w1sGagliardo`. -/
theorem w1sGagliardo_def (s : ℝ) (u : E → ℝ) :
    w1sGagliardo s u =
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ * (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) :=
  gagliardoEnergy_one_univ_eq s u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
the $W^{s,1}$ Gagliardo seminorm of the zero function is zero. -/
theorem w1sGagliardo_zero (s : ℝ) : w1sGagliardo s (0 : E → ℝ) = 0 :=
  TauCeti.gagliardoEnergy_zero zero_lt_one s Set.univ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
every constant function has vanishing $W^{s,1}$ Gagliardo seminorm. -/
theorem w1sGagliardo_const (s : ℝ) (c : ℝ) : w1sGagliardo s (fun _ : E ↦ c) = 0 :=
  TauCeti.gagliardoEnergy_const zero_lt_one s Set.univ c

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
symmetry of the $W^{s,1}$ Gagliardo seminorm under negation. -/
theorem w1sGagliardo_neg (s : ℝ) (u : E → ℝ) : w1sGagliardo s (-u) = w1sGagliardo s u :=
  TauCeti.gagliardoEnergy_neg 1 s Set.univ u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
almost-everywhere congruence for `MeasureTheory.w1sGagliardo`. -/
theorem w1sGagliardo_congr_ae {s : ℝ} {u v : E → ℝ} (h : u =ᵐ[volume] v) :
    w1sGagliardo s u = w1sGagliardo s v :=
  TauCeti.gagliardoEnergy_congr_ae (by rwa [Measure.restrict_univ])

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
absolute homogeneity of `MeasureTheory.w1sGagliardo` under scalar multiplication. -/
theorem w1sGagliardo_smul_right (s : ℝ) (c : ℝ) (u : E → ℝ) :
    w1sGagliardo s (c • u) = ‖c‖ₑ * w1sGagliardo s u := by
  simpa [w1sGagliardo] using TauCeti.gagliardoEnergy_smul zero_le_one s Set.univ c u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
triangle inequality for `MeasureTheory.w1sGagliardo` when the first summand is
almost-everywhere measurable. -/
theorem w1sGagliardo_add_le {s : ℝ} {u v : E → ℝ} (hu : AEMeasurable u volume) :
    w1sGagliardo s (u + v) ≤ w1sGagliardo s u + w1sGagliardo s v :=
  gagliardoEnergy_one_univ_add_le hu

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
subadditivity of `MeasureTheory.w1sGagliardo` on differences when the first function is
almost-everywhere measurable. -/
theorem w1sGagliardo_sub_le {s : ℝ} {u v : E → ℝ} (hu : AEMeasurable u volume) :
    w1sGagliardo s (u - v) ≤ w1sGagliardo s u + w1sGagliardo s v :=
  gagliardoEnergy_one_univ_sub_le hu

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
reverse triangle inequality for the real-valued $W^{s,1}$ Gagliardo seminorm on
almost-everywhere measurable functions with finite seminorms. -/
theorem abs_toReal_w1sGagliardo_sub_le {s : ℝ} {u v : E → ℝ}
    (hu_meas : AEMeasurable u volume) (hv_meas : AEMeasurable v volume)
    (hu : w1sGagliardo s u ≠ ⊤) (hv : w1sGagliardo s v ≠ ⊤) :
    |(w1sGagliardo s u).toReal - (w1sGagliardo s v).toReal| ≤
      (w1sGagliardo s (u - v)).toReal :=
  abs_toReal_gagliardoEnergy_one_univ_sub_le hu_meas hv_meas hu hv

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
the $W^{s,1}$ Gagliardo seminorm of the indicator function `A.indicator 1` of a null-measurable
set `A` equals twice the nonlocal interaction `nonlocalInteraction s A Aᶜ`. -/
theorem w1sGagliardo_indicator_one (s : ℝ) {A : Set E} (hA : NullMeasurableSet A volume) :
    w1sGagliardo s (A.indicator (1 : E → ℝ)) = 2 * nonlocalInteraction s A Aᶜ :=
  gagliardoEnergy_one_univ_indicator_one s hA

end W1sGagliardo

/-! ### $BV$–$W^{s,1}$ interpolation inequality -/

section BVInterpolation

/-- Sharp dimensional constant `d * ω_d * (1 / (1 - s) + 2 / s)` in the whole-space $BV$–$W^{s,1}$
interpolation inequality for ambient dimension `d` and fractional order `s ∈ (0, 1)`. -/
def bvGagliardoConst (d : ℕ) (s : ℝ) : ℝ :=
  (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
    (1 / (1 - s) + 2 / s)

/-- Unfolding identity for `MeasureTheory.bvGagliardoConst`. -/
theorem bvGagliardoConst_def (d : ℕ) (s : ℝ) :
    bvGagliardoConst d s =
      (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
        (1 / (1 - s) + 2 / s) :=
  rfl

/-- Strict positivity of `MeasureTheory.bvGagliardoConst` for `1 ≤ d` and `s ∈ (0, 1)`. -/
theorem bvGagliardoConst_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < bvGagliardoConst d s := by
  rw [bvGagliardoConst_def]
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Expression of `MeasureTheory.bvGagliardoConst (Module.finrank ℝ E) s` in terms of the unit
ball volume `volume.real (ball (0 : E) 1)` via `InnerProductSpace.volume_ball`. -/
theorem bvGagliardoConst_eq_finrank_mul_volume_ball [Nontrivial E] (s : ℝ) :
    bvGagliardoConst (Module.finrank ℝ E) s =
      (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) * (1 / (1 - s) + 2 / s) := by
  have hpos : 0 ≤ Real.sqrt Real.pi ^ Module.finrank ℝ E /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le
  rw [bvGagliardoConst_def, measureReal_def, InnerProductSpace.volume_ball, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal hpos]

private theorem gagliardoEnergy_one_univ_eq_lintegral_shift (s : ℝ) {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ u =
      ∫⁻ z, (∫⁻ x, ‖u (x + z) - u x‖ₑ) *
        (ENNReal.ofReal ‖z‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  let K : E → ℝ≥0∞ := fun w ↦ (ENNReal.ofReal ‖w‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hK : Measurable K :=
    ((continuous_norm.measurable.ennreal_ofReal).inv).pow_const _
  let F : E → E → ℝ≥0∞ := fun x z ↦ ‖u (x + z) - u x‖ₑ * K z
  have hF_meas : AEMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hu_add : AEMeasurable (fun p : E × E ↦ u (p.1 + p.2)) (volume.prod volume) :=
      hu.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E))).comp
          (measurePreserving_add_prod volume volume).quasiMeasurePreserving)
    have hu1 : AEMeasurable (fun p : E × E ↦ u p.1) (volume.prod volume) :=
      hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hu_add.sub hu1).eNorm.mul (hK.comp measurable_snd).aemeasurable
  have hshift (x : E) :
      (∫⁻ y, ‖u x - u y‖ₑ * K (x - y)) = ∫⁻ z, F x z := by
    rw [← lintegral_add_left_eq_self (fun y ↦ ‖u x - u y‖ₑ * K (x - y)) x]
    refine lintegral_congr fun z ↦ ?_
    have hdiff : u x - u (x + z) = -(u (x + z) - u x) := by ring
    have hsub : x - (x + z) = -z := by abel
    simp only [F, K, hdiff, eNorm_neg, hsub, norm_neg]
  rw [gagliardoEnergy_one_univ_eq]
  calc
    (∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ * K (x - y))
      = ∫⁻ x, ∫⁻ z, F x z := lintegral_congr hshift
    _ = ∫⁻ z, ∫⁻ x, F x z := lintegral_lintegral_swap hF_meas
    _ = ∫⁻ z, (∫⁻ x, ‖u (x + z) - u x‖ₑ) * K z := by
        refine lintegral_congr fun z ↦ ?_
        have hdiff_meas : AEMeasurable (fun x : E ↦ ‖u (x + z) - u x‖ₑ) volume :=
          ((hu.comp_quasiMeasurePreserving
            (measurePreserving_add_right volume z).quasiMeasurePreserving).sub hu).eNorm
        exact lintegral_mul_const'' _ hdiff_meas

private theorem lintegral_enorm_comp_add_sub_le_two_mul_l1 {u : E → ℝ}
    (hu : AEMeasurable u volume) (z : E) :
    (∫⁻ x, ‖u (x + z) - u x‖ₑ) ≤ 2 * ∫⁻ x, ‖u x‖ₑ := by
  have hu_enorm : AEMeasurable (fun x : E ↦ ‖u x‖ₑ) volume := hu.eNorm
  calc
    (∫⁻ x, ‖u (x + z) - u x‖ₑ)
      ≤ ∫⁻ x, (‖u (x + z)‖ₑ + ‖u x‖ₑ) :=
        lintegral_mono fun x ↦ eNorm_sub_le
    _ = (∫⁻ x, ‖u (x + z)‖ₑ) + ∫⁻ x, ‖u x‖ₑ := by
        rw [lintegral_add_right' _ hu_enorm]
    _ = 2 * ∫⁻ x, ‖u x‖ₑ := by
        rw [lintegral_add_right_eq_self (fun x ↦ ‖u x‖ₑ) z, two_mul]

private theorem setLIntegral_ball_norm_mul_kernel_eq [Nontrivial E]
    {s R : ℝ} (hs1 : s < 1) (hR : 0 < R) :
    ∫⁻ z in ball (0 : E) R,
        ‖z‖ₑ * (ENNReal.ofReal ‖z‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        (R ^ (1 - s) / (1 - s))) := by
  let d : ℕ := Module.finrank ℝ E
  have hexp : -(d : ℝ) < 1 - (d : ℝ) - s := by linarith
  have h1 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := (volume : Measure E))
    hexp hR.le (0 : E)
  have hball := (volume : Measure E).addHaar_closedBall_ae_eq_ball (0 : E) R
  rw [Measure.restrict_congr_set hball] at h1
  have hexp_sum : (d : ℝ) + (1 - (d : ℝ) - s) = 1 - s := by ring
  rw [hexp_sum] at h1
  rw [← h1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))]
    with z hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0sub : ‖(0 : E) - z‖ₑ = ‖z‖ₑ := by simp
  rw [h0sub]
  conv_rhs => rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz_pos]
  conv_lhs => rw [← ofReal_norm]
  rw [← ENNReal.ofReal_inv_of_pos hz_pos,
    ENNReal.ofReal_rpow_of_pos (inv_pos.2 hz_pos),
    ← ENNReal.ofReal_mul hz_pos.le,
    Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le]
  conv_lhs => enter [1, 1]; rw [← Real.rpow_one ‖z‖]
  rw [← Real.rpow_add hz_pos]
  congr 2
  dsimp [d]
  ring

private theorem setLIntegral_compl_ball_kernel_eq [Nontrivial E]
    {s R : ℝ} (hs0 : 0 < s) (hR : 0 < R) :
    ∫⁻ z in (ball (0 : E) R)ᶜ,
        (ENNReal.ofReal ‖z‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        (R ^ (-s) / s)) := by
  let d : ℕ := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-((d : ℝ) + s))) (closedBall (0 : E) R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).2 (by dsimp [d]; linarith)
  have hball := ((volume : Measure E).addHaar_closedBall_ae_eq_ball (0 : E) R).compl
  let f : ℝ → ℝ := (Ioi R).indicator (fun r ↦ r ^ (-((d : ℝ) + s)))
  have hnorm : (fun z : E ↦ f ‖z‖) =
      (closedBall (0 : E) R)ᶜ.indicator (fun z ↦ ‖z‖ ^ (-((d : ℝ) + s))) := by
    funext z
    simp [f, Set.indicator, mem_closedBall, not_le]
  have hrad_int : ∫ z in (closedBall (0 : E) R)ᶜ, ‖z‖ ^ (-((d : ℝ) + s)) =
      (d : ℝ) * volume.real (ball (0 : E) 1) * (R ^ (-s) / s) := by
    rw [← integral_indicator measurableSet_closedBall.compl, ← hnorm,
      integral_fun_norm_addHaar (volume : Measure E) f]
    have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
        ((Ioi R).indicator (fun r ↦ r ^ (-1 - s))) (Ioi 0) := by
      intro r hr
      have hr0 : 0 < r := hr
      by_cases h : R < r
      · have hrmem : r ∈ Ioi R := h
        simp only [f, indicator_of_mem hrmem, smul_eq_mul]
        rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr0]
        congr 1
        ring
      · simp [f, h]
    have h1d : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r = R ^ (-s) / s := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.2 (Ioi_subset_Ioi hR.le),
        integral_Ioi_rpow_of_lt (by linarith) hR]
      have hexp : -1 - s + 1 = -s := by ring
      rw [hexp, neg_div_neg_eq]
    rw [h1d, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rw [← Measure.restrict_congr_set hball, ← hrad_int,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine setLIntegral_congr_fun measurableSet_closedBall.compl fun z hz ↦ ?_
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  have hz_pos : 0 < ‖z‖ := hR.trans hz
  rw [← ENNReal.ofReal_inv_of_pos hz_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hz_pos),
    Real.inv_rpow hz_pos.le, Real.rpow_neg hz_pos.le]

private theorem gagliardoEnergy_one_univ_le_of_pos_radius [Nontrivial E] {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {u : E → ℝ} (hu : Integrable u volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ u ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (R ^ (1 - s) / (1 - s))) * TauCeti.totalVariationOn volume ⊤ u +
        ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (R ^ (-s) / s)) * ∫⁻ x, ‖u x‖ₑ := by
  let K : E → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal ‖z‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hK : Measurable K :=
    ((continuous_norm.measurable.ennreal_ofReal).inv).pow_const _
  let G : E → ℝ≥0∞ := fun z ↦ (∫⁻ x, ‖u (x + z) - u x‖ₑ) * K z
  have hu_meas : AEMeasurable u volume := hu.aestronglyMeasurable.aemeasurable
  have hsplit : (Set.univ : Set E) = ball (0 : E) R ∪ (ball (0 : E) R)ᶜ :=
    (Set.union_compl_self _).symm
  have hd : Disjoint (ball (0 : E) R) (ball (0 : E) R)ᶜ := disjoint_compl_right
  have hball_le :
      (∫⁻ z in ball (0 : E) R, G z) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (R ^ (1 - s) / (1 - s))) * TauCeti.totalVariationOn volume ⊤ u := by
    calc
      (∫⁻ z in ball (0 : E) R, G z)
        ≤ ∫⁻ z in ball (0 : E) R,
            (‖z‖ₑ * TauCeti.totalVariationOn volume ⊤ u) * K z := by
          refine lintegral_mono fun z ↦ ?_
          dsimp [G]
          have htr :=
            TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn hu.locallyIntegrable z
          gcongr
      _ = ∫⁻ z in ball (0 : E) R,
            (‖z‖ₑ * K z) * TauCeti.totalVariationOn volume ⊤ u := by
          refine lintegral_congr fun z ↦ by ring
      _ = (∫⁻ z in ball (0 : E) R, ‖z‖ₑ * K z) * TauCeti.totalVariationOn volume ⊤ u := by
          exact lintegral_mul_const _ (measurable_id.eNorm.mul hK)
      _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
            (R ^ (1 - s) / (1 - s))) * TauCeti.totalVariationOn volume ⊤ u := by
          rw [setLIntegral_ball_norm_mul_kernel_eq hs1 hR]
  have hcompl_le :
      (∫⁻ z in (ball (0 : E) R)ᶜ, G z) ≤
        ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (R ^ (-s) / s)) * ∫⁻ x, ‖u x‖ₑ := by
    calc
      (∫⁻ z in (ball (0 : E) R)ᶜ, G z)
        ≤ ∫⁻ z in (ball (0 : E) R)ᶜ, (2 * ∫⁻ x, ‖u x‖ₑ) * K z := by
          refine lintegral_mono fun z ↦ ?_
          dsimp [G]
          have htr := lintegral_enorm_comp_add_sub_le_two_mul_l1 hu_meas z
          gcongr
      _ = (2 * ∫⁻ x, ‖u x‖ₑ) * ∫⁻ z in (ball (0 : E) R)ᶜ, K z :=
          lintegral_const_mul _ hK
      _ = (2 * ∫⁻ x, ‖u x‖ₑ) *
            ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
              (R ^ (-s) / s)) := by
          rw [setLIntegral_compl_ball_kernel_eq hs0 hR]
      _ = ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
            (R ^ (-s) / s)) * ∫⁻ x, ‖u x‖ₑ := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, mul_right_comm, ← ENNReal.ofReal_mul zero_le_two]
          congr 2
          ring
  have hsum : TauCeti.gagliardoEnergy 1 s Set.univ u =
      (∫⁻ z in ball (0 : E) R, G z) + ∫⁻ z in (ball (0 : E) R)ᶜ, G z := by
    rw [gagliardoEnergy_one_univ_eq_lintegral_shift s hu_meas]
    change (∫⁻ z, G z) = (∫⁻ z in ball (0 : E) R, G z) + ∫⁻ z in (ball (0 : E) R)ᶜ, G z
    calc
      (∫⁻ z, G z) = ∫⁻ z in Set.univ, G z := by rw [Measure.restrict_univ]
      _ = (∫⁻ z in ball (0 : E) R, G z) + ∫⁻ z in (ball (0 : E) R)ᶜ, G z := by
          rw [hsplit,
            Measure.restrict_union₀ hd.aedisjoint measurableSet_ball.compl.nullMeasurableSet,
            lintegral_add_measure]
  rw [hsum]
  exact add_le_add hball_le hcompl_le

/-- Whole-space $BV$–$W^{s,1}$ interpolation inequality in `ℝ≥0∞`: for every integrable function
`u : E → ℝ` on a nontrivial space `E` and `s ∈ (0, 1)`, the whole-space $W^{s,1}$ Gagliardo energy
`TauCeti.gagliardoEnergy 1 s Set.univ u` is bounded by
`bvGagliardoConst (dim E) s * ‖u‖_{L^1}^{1-s} * |Du|(E)^s`. -/
theorem gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : Integrable u volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ u ≤
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s) *
        (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) * (TauCeti.totalVariationOn volume ⊤ u) ^ s := by
  let d : ℕ := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hC_pos : 0 < bvGagliardoConst d s := bvGagliardoConst_pos hd hs0 hs1
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  set L : ℝ≥0∞ := ∫⁻ x, ‖u x‖ₑ
  set V : ℝ≥0∞ := TauCeti.totalVariationOn volume ⊤ u
  have hL_lt : L < ⊤ := hu.hasFiniteIntegral
  by_cases hL0 : L = 0
  · have hae : u =ᵐ[volume.restrict Set.univ] 0 := by
      rw [Measure.restrict_univ]
      have h0 : ∀ᵐ x ∂volume, ‖u x‖ₑ = 0 :=
        (lintegral_eq_zero_iff' hu.aestronglyMeasurable.aemeasurable.eNorm).mp hL0
      filter_upwards [h0] with x hx
      exact eNorm_eq_zero.mp hx
    rw [TauCeti.gagliardoEnergy_congr_ae hae, TauCeti.gagliardoEnergy_zero zero_lt_one]
    exact bot_le
  have hL_pos : 0 < L := pos_iff_ne_zero.2 hL0
  by_cases hV_top : V = ⊤
  · have hC_ne : ENNReal.ofReal (bvGagliardoConst d s) ≠ 0 :=
      (ENNReal.ofReal_pos.2 hC_pos).ne'
    have hLr_ne : L ^ (1 - s) ≠ 0 :=
      (ENNReal.rpow_pos hL_pos hL_lt.ne).ne'
    rw [hV_top, ENNReal.top_rpow_of_pos hs0,
      ENNReal.mul_top (mul_ne_zero hC_ne hLr_ne)]
    exact le_top
  by_cases hV0 : V = 0
  · have hG0 : TauCeti.gagliardoEnergy 1 s Set.univ u = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto (x := atTop)
        (f := fun k : ℕ ↦ ENNReal.ofReal (2 * (d : ℝ) * volume.real (ball (0 : E) 1) *
          (((k : ℝ) + 1) ^ (-s) / s)) * L) ?_ ?_
      · have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hs0).comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        have hmul : Tendsto (fun k : ℕ ↦ 2 * (d : ℝ) * volume.real (ball (0 : E) 1) *
            (((k : ℝ) + 1) ^ (-s) / s)) atTop (𝓝 0) := by
          simpa using (hrpow.div_const s).const_mul
            (2 * (d : ℝ) * volume.real (ball (0 : E) 1))
        have hofR : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * (d : ℝ) *
            volume.real (ball (0 : E) 1) * (((k : ℝ) + 1) ^ (-s) / s))) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal hmul
        simpa using ENNReal.Tendsto.mul_const hofR (Or.inr hL_lt.ne)
      · filter_upwards with k
        have hk : 0 < (k : ℝ) + 1 := by positivity
        have hbd := gagliardoEnergy_one_univ_le_of_pos_radius hs0 hs1 hk hu
        simpa [L, V, d, hV0] using hbd
    rw [hG0]
    exact bot_le
  have hV_pos : 0 < V := pos_iff_ne_zero.2 hV0
  let l : ℝ := L.toReal
  let v : ℝ := V.toReal
  have hl_pos : 0 < l := ENNReal.toReal_pos hL0 hL_lt.ne
  have hv_pos : 0 < v := ENNReal.toReal_pos hV0 hV_top
  have hL_eq : L = ENNReal.ofReal l := (ENNReal.ofReal_toReal hL_lt.ne).symm
  have hV_eq : V = ENNReal.ofReal v := (ENNReal.ofReal_toReal hV_top).symm
  let R : ℝ := l / v
  have hR : 0 < R := div_pos hl_pos hv_pos
  have hbd := gagliardoEnergy_one_univ_le_of_pos_radius hs0 hs1 hR hu
  refine hbd.trans_eq ?_
  have hR1 : R ^ (1 - s) * v = l ^ (1 - s) * v ^ s := by
    dsimp [R]
    rw [Real.div_rpow hl_pos.le hv_pos.le, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [div_eq_iff (Real.rpow_pos_of_pos hv_pos _).ne', ← Real.rpow_add hv_pos]
    ring_nf
    exact (Real.rpow_one v).symm
  have hR2 : R ^ (-s) * l = l ^ (1 - s) * v ^ s := by
    dsimp [R]
    rw [Real.div_rpow hl_pos.le hv_pos.le, Real.rpow_neg hl_pos.le, Real.rpow_neg hv_pos.le,
      div_inv_eq_mul, inv_mul_eq_div, div_mul_eq_mul_div,
      div_eq_iff (Real.rpow_pos_of_pos hl_pos _).ne', mul_right_comm, ← Real.rpow_add hl_pos]
    ring_nf
    rw [Real.rpow_one, mul_comm]
  change ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : E) 1) * (R ^ (1 - s) / (1 - s))) * V +
      ENNReal.ofReal (2 * (d : ℝ) * volume.real (ball (0 : E) 1) * (R ^ (-s) / s)) * L =
    ENNReal.ofReal (bvGagliardoConst d s) * L ^ (1 - s) * V ^ s
  rw [hL_eq, hV_eq, ENNReal.ofReal_rpow_of_pos hl_pos, ENNReal.ofReal_rpow_of_pos hv_pos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [d]
  rw [bvGagliardoConst_eq_finrank_mul_volume_ball]
  calc
    (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) * (R ^ (1 - s) / (1 - s)) * v +
        2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) * (R ^ (-s) / s) * l
      = (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          ((1 / (1 - s)) * (R ^ (1 - s) * v) + (2 / s) * (R ^ (-s) * l)) := by ring
    _ = (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (1 / (1 - s) + 2 / s) * l ^ (1 - s) * v ^ s := by
        rw [hR1, hR2]
        ring

/-- Existential form of the whole-space $BV$–$W^{s,1}$ interpolation inequality for `s ∈ (0, 1)` on
a nontrivial finite-dimensional real inner product space `E`. -/
theorem exists_gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Integrable u volume →
      TauCeti.gagliardoEnergy 1 s Set.univ u ≤
        ENNReal.ofReal C * (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) *
          (TauCeti.totalVariationOn volume ⊤ u) ^ s :=
  ⟨bvGagliardoConst (Module.finrank ℝ E) s,
    bvGagliardoConst_pos Module.finrank_pos hs0 hs1,
    fun _ hu ↦ gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hu⟩

/-- Real-valued whole-space $BV$–$W^{s,1}$ interpolation inequality for integrable functions of
bounded variation on a nontrivial finite-dimensional real inner product space `E`. -/
theorem toReal_gagliardoEnergy_one_univ_le_of_integrable [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : Integrable u volume)
    (hV : TauCeti.totalVariationOn volume ⊤ u < ⊤) :
    (TauCeti.gagliardoEnergy 1 s Set.univ u).toReal ≤
      bvGagliardoConst (Module.finrank ℝ E) s * (∫ x, |u x|) ^ (1 - s) *
        (TauCeti.totalVariationOn volume ⊤ u).toReal ^ s := by
  have hC : 0 ≤ bvGagliardoConst (Module.finrank ℝ E) s :=
    (bvGagliardoConst_pos Module.finrank_pos hs0 hs1).le
  have h1s : 0 ≤ 1 - s := (sub_pos.2 hs1).le
  have hL_lt : (∫⁻ x, ‖u x‖ₑ) < ⊤ := hu.hasFiniteIntegral
  have hL_toReal : (∫⁻ x, ‖u x‖ₑ).toReal = ∫ x, |u x| := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ abs_nonneg (u x))
      hu.abs.aestronglyMeasurable]
    congr 2
    ext x
    exact Real.eNorm_eq_ofReal_abs (u x)
  have hrhs_ne_top :
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s) *
          (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) * (TauCeti.totalVariationOn volume ⊤ u) ^ s ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg h1s hL_lt.ne))
      (ENNReal.rpow_ne_top_of_nonneg hs0.le hV.ne)
  have hbd := ENNReal.toReal_mono hrhs_ne_top
    (gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hu)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hL_toReal] at hbd

/-- Every integrable function of bounded variation belongs to the whole-space fractional Sobolev
space `TauCeti.MemWsp 1 s Set.univ` when `0 < s < 1` on a nontrivial finite-dimensional real inner
product space `E`. -/
theorem memWsp_one_univ_of_integrable_of_totalVariation_lt_top [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : Integrable u volume)
    (hV : TauCeti.totalVariationOn volume ⊤ u < ⊤) :
    TauCeti.MemWsp 1 s Set.univ u := by
  rw [TauCeti.memWsp_iff, ENNReal.ofReal_one, Measure.restrict_univ, memLp_one_iff_integrable]
  refine ⟨hu, ?_⟩
  have h1s : 0 ≤ 1 - s := (sub_pos.2 hs1).le
  have hrhs_lt :
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s) *
          (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) * (TauCeti.totalVariationOn volume ⊤ u) ^ s < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg h1s hu.hasFiniteIntegral.ne))
      (ENNReal.rpow_lt_top_of_nonneg hs0.le hV.ne)
  exact ((gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hu).trans_lt
    hrhs_lt).ne

/-- Real-valued whole-space $BV$–$W^{s,1}$ interpolation inequality for the Gagliardo seminorm
`TauCeti.gagliardoSeminorm 1 s Set.univ u` (`0 < s < 1`). -/
theorem gagliardoSeminorm_one_univ_le_of_integrable [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : Integrable u volume)
    (hV : TauCeti.totalVariationOn volume ⊤ u < ⊤) :
    TauCeti.gagliardoSeminorm 1 s Set.univ u ≤
      bvGagliardoConst (Module.finrank ℝ E) s * (∫ x, |u x|) ^ (1 - s) *
        (TauCeti.totalVariationOn volume ⊤ u).toReal ^ s := by
  rw [TauCeti.gagliardoSeminorm_def, div_one, Real.rpow_one]
  exact toReal_gagliardoEnergy_one_univ_le_of_integrable hs0 hs1 hu hV

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
whole-space $BV$–$W^{s,1}$ interpolation inequality in `ℝ≥0∞`. -/
theorem w1sGagliardo_le_l1_rpow_mul_totalVariation_rpow [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : Integrable u volume) :
    w1sGagliardo s u ≤
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s) *
        (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) * (TauCeti.totalVariationOn volume ⊤ u) ^ s :=
  gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hu

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
existential form of the whole-space $BV$–$W^{s,1}$ interpolation inequality. -/
theorem exists_w1sGagliardo_le_l1_rpow_mul_totalVariation_rpow [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Integrable u volume →
      w1sGagliardo s u ≤
        ENNReal.ofReal C * (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) *
          (TauCeti.totalVariationOn volume ⊤ u) ^ s :=
  exists_gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000:
real-valued whole-space $BV$–$W^{s,1}$ interpolation inequality. -/
theorem toReal_w1sGagliardo_le_of_integrable [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : Integrable u volume)
    (hV : TauCeti.totalVariationOn volume ⊤ u < ⊤) :
    (w1sGagliardo s u).toReal ≤
      bvGagliardoConst (Module.finrank ℝ E) s * (∫ x, |u x|) ^ (1 - s) *
        (TauCeti.totalVariationOn volume ⊤ u).toReal ^ s :=
  toReal_gagliardoEnergy_one_univ_le_of_integrable hs0 hs1 hu hV

end BVInterpolation

/-! ### Fractional-classical perimeter interpolation and $L^1$-continuity -/

section PerimeterInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_enorm_indicator_one {A : Set E}
    (hA : NullMeasurableSet A volume) :
    (∫⁻ x, ‖A.indicator (1 : E → ℝ) x‖ₑ) = volume A := by
  have heq : (fun x : E ↦ ‖A.indicator (1 : E → ℝ) x‖ₑ) = A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [heq, lintegral_indicator₀ hA]
  simp

private theorem integrable_indicator_one_of_volume_lt_top {A : Set E}
    (hA : NullMeasurableSet A volume) (hvol : volume A < ⊤) :
    Integrable (A.indicator (1 : E → ℝ)) volume :=
  ⟨aestronglyMeasurable_const.indicator₀ hA,
    by rw [hasFiniteIntegral_iff_eNorm, lintegral_enorm_indicator_one hA]; exact hvol⟩

private theorem lintegral_enorm_indicator_one_sub (A B : Set E) :
    (∫⁻ x, ‖A.indicator (1 : E → ℝ) x - B.indicator (1 : E → ℝ) x‖ₑ) =
      ∫⁻ x, (A ∆ B).indicator (1 : E → ℝ≥0∞) x := by
  refine lintegral_congr fun x ↦ ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [mem_symmDiff, hxA, hxB]

/-- Fractional-classical perimeter interpolation in `ℝ≥0∞`: for a null-measurable set `A ⊆ E` of
finite volume on a nontrivial space `E` and `s ∈ (0, 1)`, the nonlocal interaction
`nonlocalInteraction s A Aᶜ` is bounded by
`(bvGagliardoConst (dim E) s / 2) * (volume A) ^ (1 - s) * (perimeter volume ⊤ A) ^ s`. -/
theorem nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {A : Set E} (hA : NullMeasurableSet A volume)
    (hvol : volume A < ⊤) :
    nonlocalInteraction s A Aᶜ ≤
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s / 2) *
        (volume A) ^ (1 - s) * (TauCeti.perimeter volume ⊤ A) ^ s := by
  have hu : Integrable (A.indicator (1 : E → ℝ)) volume :=
    integrable_indicator_one_of_volume_lt_top hA hvol
  have hbd := gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hu
  rw [gagliardoEnergy_one_univ_indicator_one s hA, lintegral_enorm_indicator_one hA,
    ← TauCeti.perimeter_def] at hbd
  have htwo_mul :
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s) =
        2 * ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s / 2) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [htwo_mul, mul_assoc 2, mul_assoc 2] at hbd
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hbd

/-- Existential form of the fractional-classical perimeter interpolation inequality on a nontrivial
finite-dimensional real inner product space `E` for `s ∈ (0, 1)`. -/
theorem exists_nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow [Nontrivial E]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set E, NullMeasurableSet A volume → volume A < ⊤ →
      nonlocalInteraction s A Aᶜ ≤
        ENNReal.ofReal C * (volume A) ^ (1 - s) * (TauCeti.perimeter volume ⊤ A) ^ s :=
  ⟨bvGagliardoConst (Module.finrank ℝ E) s / 2,
    half_pos (bvGagliardoConst_pos Module.finrank_pos hs0 hs1),
    fun _ hA hvol ↦ nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1 hA hvol⟩

/-- Real-valued fractional-classical perimeter interpolation inequality for a null-measurable set
`A ⊆ E` of finite volume and finite perimeter when `s ∈ (0, 1)`. -/
theorem toReal_nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow [Nontrivial E]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {A : Set E} (hA : NullMeasurableSet A volume)
    (hvol : volume A < ⊤) (hper : TauCeti.perimeter volume ⊤ A < ⊤) :
    (nonlocalInteraction s A Aᶜ).toReal ≤
      bvGagliardoConst (Module.finrank ℝ E) s / 2 *
        (volume.real A) ^ (1 - s) * (TauCeti.perimeter volume ⊤ A).toReal ^ s := by
  have hC : 0 ≤ bvGagliardoConst (Module.finrank ℝ E) s / 2 :=
    div_nonneg (bvGagliardoConst_pos Module.finrank_pos hs0 hs1).le zero_le_two
  have h1s : 0 ≤ 1 - s := (sub_pos.2 hs1).le
  have hrhs_ne_top :
      ENNReal.ofReal (bvGagliardoConst (Module.finrank ℝ E) s / 2) *
          (volume A) ^ (1 - s) * (TauCeti.perimeter volume ⊤ A) ^ s ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg h1s hvol.ne))
      (ENNReal.rpow_ne_top_of_nonneg hs0.le hper.ne)
  have hbd := ENNReal.toReal_mono hrhs_ne_top
    (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1 hA hvol)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← measureReal_def] at hbd

private theorem min_volume_compl_lt_top_of_perimeter_lt_top
    (hd : 2 ≤ Module.finrank ℝ E) {A : Set E} (hA : NullMeasurableSet A volume)
    (hper : TauCeti.perimeter volume ⊤ A < ⊤) :
    min (volume A) (volume Aᶜ) < ⊤ := by
  have hexp : 0 < 1 - (Module.finrank ℝ E : ℝ)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hd))
  let M : ℝ≥0∞ :=
    ENNReal.ofReal (2 ^ (Module.finrank ℝ E + 1) /
      volume.real (ball (0 : E) 1) ^ (Module.finrank ℝ E : ℝ)⁻¹) *
      TauCeti.perimeter volume ⊤ A
  have hM : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hper
  have hstep (k : ℕ) :
      min (volume (A ∩ ball (0 : E) (k : ℝ)))
          (volume (ball (0 : E) (k : ℝ) \ A)) ≤ M ^ (1 - (Module.finrank ℝ E : ℝ)⁻¹)⁻¹ := by
    have hiso := TauCeti.min_measure_inter_measure_sdiff_rpow_le_perimeter
      (μ := (volume : Measure E)) (Ω := ⊤) hd (c := (0 : E)) (r := (k : ℝ))
      (hA.mono Measure.restrict_le_self) (subset_univ _)
    calc
      min (volume (A ∩ ball (0 : E) (k : ℝ))) (volume (ball (0 : E) (k : ℝ) \ A))
        = (min (volume (A ∩ ball (0 : E) (k : ℝ)))
            (volume (ball (0 : E) (k : ℝ) \ A)) ^ (1 - (Module.finrank ℝ E : ℝ)⁻¹)) ^
              (1 - (Module.finrank ℝ E : ℝ)⁻¹)⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hexp.ne', ENNReal.rpow_one]
      _ ≤ M ^ (1 - (Module.finrank ℝ E : ℝ)⁻¹)⁻¹ :=
          ENNReal.rpow_le_rpow hiso (inv_pos.2 hexp).le
  have hunion_A : (⋃ k : ℕ, A ∩ ball (0 : E) (k : ℝ)) = A := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt ‖x‖; ⟨k, hx, hk⟩⟩
  have hunion_Ac : (⋃ k : ℕ, ball (0 : E) (k : ℝ) \ A) = Aᶜ := by
    ext x
    simp only [mem_iUnion, Set.mem_sdiff, mem_ball_zero_iff, mem_compl_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt ‖x‖; ⟨k, hk, hx⟩⟩
  have hmono_A : Monotone (fun k : ℕ ↦ A ∩ ball (0 : E) (k : ℝ)) :=
    fun _ _ hij ↦ inter_subset_inter_right A (ball_subset_ball (Nat.cast_le.2 hij))
  have hmono_Ac : Monotone (fun k : ℕ ↦ ball (0 : E) (k : ℝ) \ A) :=
    fun _ _ hij ↦ sdiff_subset_sdiff (ball_subset_ball (Nat.cast_le.2 hij)) Subset.rfl
  have htend_A : Tendsto (fun k : ℕ ↦ volume (A ∩ ball (0 : E) (k : ℝ)))
      atTop (𝓝 (volume A)) := by
    simpa [Function.comp_def, hunion_A] using tendsto_measure_iUnion_atTop (μ := volume) hmono_A
  have htend_Ac : Tendsto (fun k : ℕ ↦ volume (ball (0 : E) (k : ℝ) \ A))
      atTop (𝓝 (volume Aᶜ)) := by
    simpa [Function.comp_def, hunion_Ac] using tendsto_measure_iUnion_atTop (μ := volume) hmono_Ac
  have htend_min : Tendsto
      (fun k : ℕ ↦ min (volume (A ∩ ball (0 : E) (k : ℝ))) (volume (ball (0 : E) (k : ℝ) \ A)))
      atTop (𝓝 (min (volume A) (volume Aᶜ))) :=
    htend_A.min htend_Ac
  have hle : min (volume A) (volume Aᶜ) ≤ M ^ (1 - (Module.finrank ℝ E : ℝ)⁻¹)⁻¹ :=
    le_of_tendsto' htend_min hstep
  exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (inv_pos.2 hexp).le hM.ne)

/-- In ambient dimension `2 ≤ Module.finrank ℝ E` and for `s ∈ (0, 1)`, any null-measurable set
`A ⊆ E` of finite classical perimeter has finite global fractional perimeter
`nonlocalInteraction s A Aᶜ < ⊤`, without assuming `volume A < ⊤`. -/
theorem nonlocalInteraction_compl_lt_top_of_perimeter_lt_top
    (hd : 2 ≤ Module.finrank ℝ E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {A : Set E} (hA : NullMeasurableSet A volume)
    (hper : TauCeti.perimeter volume ⊤ A < ⊤) :
    nonlocalInteraction s A Aᶜ < ⊤ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hmin := min_volume_compl_lt_top_of_perimeter_lt_top hd hA hper
  rcases min_cases (volume A) (volume Aᶜ) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq] at hmin
    exact (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1 hA hmin).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le hmin.ne))
        (ENNReal.rpow_lt_top_of_nonneg hs0.le hper.ne))
  · rw [hmin_eq] at hmin
    have hper_c : TauCeti.perimeter volume ⊤ Aᶜ < ⊤ := by rwa [TauCeti.perimeter_compl]
    have hcomm : nonlocalInteraction s A Aᶜ = nonlocalInteraction s Aᶜ Aᶜᶜ := by
      rw [compl_compl, nonlocalInteraction_comm]
    rw [hcomm]
    exact (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow
      hs0 hs1 hA.compl hmin).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le hmin.ne))
        (ENNReal.rpow_lt_top_of_nonneg hs0.le hper_c.ne))

private theorem perimeter_le_of_tendsto_l1 {A : Set E} {As : ℕ → Set E}
    (hA : NullMeasurableSet A volume) (hAs : ∀ j, NullMeasurableSet (As j) volume)
    (hl1 : Tendsto (fun j ↦ ∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ)
      atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : ∀ j, TauCeti.perimeter volume ⊤ (As j) ≤ M) :
    TauCeti.perimeter volume ⊤ A ≤ M := by
  have hloc : ∀ K : Set E, IsCompact K → K ⊆ (⊤ : Opens E) →
      Tendsto (fun j ↦ volume ((As j ∆ A) ∩ K)) atTop (𝓝 0) := by
    intro K _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1
      (fun _ ↦ bot_le) fun j ↦ ?_
    rw [lintegral_enorm_indicator_one_sub, lintegral_indicator₀ ((hAs j).symmDiff hA)]
    simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact measure_mono inter_subset_left
  calc
    TauCeti.perimeter volume ⊤ A
      ≤ liminf (fun j ↦ TauCeti.perimeter volume ⊤ (As j)) atTop :=
        TauCeti.perimeter_le_liminf (.of_forall hAs) hA hloc
    _ ≤ M := liminf_le_of_frequently_le' (.of_forall hM)

private theorem tendsto_toReal_nonlocalInteraction_compl_core [Nontrivial E]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {A : Set E} {As : ℕ → Set E}
    (hvol : volume A < ⊤) (hA : NullMeasurableSet A volume)
    (hAs : ∀ j, NullMeasurableSet (As j) volume)
    (hl1 : Tendsto (fun j ↦ ∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ)
      atTop (𝓝 0))
    {M : ℝ≥0∞} (hM_lt : M < ⊤) (hM : ∀ j, TauCeti.perimeter volume ⊤ (As j) ≤ M)
    (hperA : TauCeti.perimeter volume ⊤ A ≤ M) :
    Tendsto (fun j ↦ (nonlocalInteraction s (As j) (As j)ᶜ).toReal) atTop
      (𝓝 (nonlocalInteraction s A Aᶜ).toReal) := by
  have hperA_lt : TauCeti.perimeter volume ⊤ A < ⊤ := hperA.trans_lt hM_lt
  have hLA_lt : nonlocalInteraction s A Aᶜ < ⊤ :=
    (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1 hA hvol).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le hvol.ne))
        (ENNReal.rpow_lt_top_of_nonneg hs0.le hperA_lt.ne))
  have hGA_ne : TauCeti.gagliardoEnergy 1 s Set.univ (A.indicator (1 : E → ℝ)) ≠ ⊤ := by
    rw [gagliardoEnergy_one_univ_indicator_one s hA]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hLA_lt.ne
  have hsym_tendsto : Tendsto (fun j ↦ volume (As j ∆ A)) atTop (𝓝 0) := by
    refine hl1.congr fun j ↦ ?_
    rw [lintegral_enorm_indicator_one_sub, lintegral_indicator₀ ((hAs j).symmDiff hA)]
    simp
  have hsym_ev : ∀ᶠ j in atTop, volume (As j ∆ A) < 1 :=
    hsym_tendsto.eventually (gt_mem_nhds one_pos)
  have hvol_j : ∀ᶠ j in atTop, volume (As j) < ⊤ := by
    filter_upwards [hsym_ev] with j hj
    have hsub : As j ⊆ A ∪ (As j ∆ A) := fun x hx ↦
      by_cases (fun hxA : x ∈ A ↦ Or.inl hxA) (fun hxA ↦ Or.inr (Or.inl ⟨hx, hxA⟩))
    exact (measure_mono hsub).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hvol, hj.trans_le le_top⟩))
  let C : ℝ := bvGagliardoConst (Module.finrank ℝ E) s
  let B : ℕ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal C *
      (∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ) ^ (1 - s) *
      (M + TauCeti.perimeter volume ⊤ A) ^ s
  have hB_tendsto : Tendsto (fun j ↦ (B j).toReal) atTop (𝓝 0) := by
    have h1s_pos : 0 < 1 - s := sub_pos.2 hs1
    have hrpow : Tendsto
        (fun j ↦ (∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ) ^ (1 - s))
        atTop (𝓝 0) := by
      rw [← ENNReal.zero_rpow_of_pos h1s_pos]
      exact (ENNReal.continuous_rpow_const.tendsto 0).comp hl1
    have hMsum_ne : (M + TauCeti.perimeter volume ⊤ A) ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hs0.le (ENNReal.add_ne_top.2 ⟨hM_lt.ne, hperA_lt.ne⟩)
    have hBt : Tendsto B atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul hrpow
        (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h1
      simpa [B] using ENNReal.Tendsto.mul_const h1 (Or.inr hMsum_ne)
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2ε : ∀ᶠ j in atTop, (B j).toReal < 2 * ε :=
    hB_tendsto.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hvol_j, h2ε] with j hvolj hBj
  have hper_j_lt : TauCeti.perimeter volume ⊤ (As j) < ⊤ := (hM j).trans_lt hM_lt
  have hLj_lt : nonlocalInteraction s (As j) (As j)ᶜ < ⊤ :=
    (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1 (hAs j) hvolj).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le hvolj.ne))
        (ENNReal.rpow_lt_top_of_nonneg hs0.le hper_j_lt.ne))
  have hGj_ne : TauCeti.gagliardoEnergy 1 s Set.univ ((As j).indicator (1 : E → ℝ)) ≠ ⊤ := by
    rw [gagliardoEnergy_one_univ_indicator_one s (hAs j)]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hLj_lt.ne
  have hu_j : Integrable ((As j).indicator (1 : E → ℝ)) volume :=
    integrable_indicator_one_of_volume_lt_top (hAs j) hvolj
  have hu_A : Integrable (A.indicator (1 : E → ℝ)) volume :=
    integrable_indicator_one_of_volume_lt_top hA hvol
  have hdiff_int : Integrable ((As j).indicator (1 : E → ℝ) - A.indicator 1) volume :=
    hu_j.sub hu_A
  have hTV_le : TauCeti.totalVariationOn volume ⊤
      ((As j).indicator (1 : E → ℝ) - A.indicator 1) ≤ M + TauCeti.perimeter volume ⊤ A := by
    rw [sub_eq_add_neg]
    calc
      TauCeti.totalVariationOn volume ⊤ ((As j).indicator (1 : E → ℝ) + -A.indicator 1)
        ≤ TauCeti.totalVariationOn volume ⊤ ((As j).indicator 1) +
            TauCeti.totalVariationOn volume ⊤ (-A.indicator 1) :=
          TauCeti.totalVariationOn_add_le (hu_j.locallyIntegrable.locallyIntegrableOn _)
      _ = TauCeti.perimeter volume ⊤ (As j) + TauCeti.perimeter volume ⊤ A := by
          rw [TauCeti.totalVariationOn_neg, ← TauCeti.perimeter_def, ← TauCeti.perimeter_def]
      _ ≤ M + TauCeti.perimeter volume ⊤ A := add_le_add (hM j) le_rfl
  have hGdiff_le : TauCeti.gagliardoEnergy 1 s Set.univ
      ((As j).indicator (1 : E → ℝ) - A.indicator 1) ≤ B j := by
    refine (gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hdiff_int).trans ?_
    dsimp [B, C]
    gcongr
  have hBj_ne : B j ≠ ⊤ := by
    dsimp [B]
    have hl1_j : (∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ) < ⊤ :=
      hdiff_int.hasFiniteIntegral
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_pos.2 hs1).le hl1_j.ne))
      (ENNReal.rpow_ne_top_of_nonneg hs0.le (ENNReal.add_ne_top.2 ⟨hM_lt.ne, hperA_lt.ne⟩))
  have habs_G := abs_toReal_gagliardoEnergy_one_univ_sub_le
    hu_j.aestronglyMeasurable.aemeasurable hu_A.aestronglyMeasurable.aemeasurable hGj_ne hGA_ne
  have hG_toReal_le :
      (TauCeti.gagliardoEnergy 1 s Set.univ
        ((As j).indicator (1 : E → ℝ) - A.indicator 1)).toReal ≤ (B j).toReal :=
    ENNReal.toReal_mono hBj_ne hGdiff_le
  have h2_eq_j : (TauCeti.gagliardoEnergy 1 s Set.univ ((As j).indicator (1 : E → ℝ))).toReal =
      2 * (nonlocalInteraction s (As j) (As j)ᶜ).toReal := by
    rw [gagliardoEnergy_one_univ_indicator_one s (hAs j), ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have h2_eq_A : (TauCeti.gagliardoEnergy 1 s Set.univ (A.indicator (1 : E → ℝ))).toReal =
      2 * (nonlocalInteraction s A Aᶜ).toReal := by
    rw [gagliardoEnergy_one_univ_indicator_one s hA, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [Real.dist_eq]
  have h2dist : 2 * |(nonlocalInteraction s (As j) (As j)ᶜ).toReal -
      (nonlocalInteraction s A Aᶜ).toReal| ≤ (B j).toReal := by
    have hfactor : |(TauCeti.gagliardoEnergy 1 s Set.univ ((As j).indicator (1 : E → ℝ))).toReal -
        (TauCeti.gagliardoEnergy 1 s Set.univ (A.indicator (1 : E → ℝ))).toReal| =
        2 * |(nonlocalInteraction s (As j) (As j)ᶜ).toReal -
          (nonlocalInteraction s A Aᶜ).toReal| := by
      rw [h2_eq_j, h2_eq_A, ← mul_sub, abs_mul, abs_of_pos two_pos]
    linarith
  linarith

/-- $L^1$-continuity of the global fractional perimeter on sets of finite volume under a uniform
classical perimeter bound: if `A j → A` in $L^1(E)$, `volume A < ⊤`, and `perimeter volume ⊤ (A j)`
is uniformly bounded, then `A` has finite classical and fractional perimeter and
`(nonlocalInteraction s (A j) (A j)ᶜ).toReal → (nonlocalInteraction s A Aᶜ).toReal`. -/
theorem tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1_of_volume_lt_top [Nontrivial E]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {A : Set E} {As : ℕ → Set E}
    (hvol : volume A < ⊤) (hA : NullMeasurableSet A volume)
    (hAs : ∀ j : ℕ, NullMeasurableSet (As j) volume)
    (hl1 : Tendsto (fun j ↦ ∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ)
      atTop (𝓝 0))
    (hper_bdd : ∃ M < ⊤, ∀ j, TauCeti.perimeter volume ⊤ (As j) ≤ M) :
    TauCeti.perimeter volume ⊤ A < ⊤ ∧
      nonlocalInteraction s A Aᶜ < ⊤ ∧
      Tendsto (fun j ↦ (nonlocalInteraction s (As j) (As j)ᶜ).toReal) atTop
        (𝓝 (nonlocalInteraction s A Aᶜ).toReal) := by
  rcases hper_bdd with ⟨M, hM_lt, hM⟩
  have hperA : TauCeti.perimeter volume ⊤ A ≤ M :=
    perimeter_le_of_tendsto_l1 hA hAs hl1 hM
  have hperA_lt : TauCeti.perimeter volume ⊤ A < ⊤ := hperA.trans_lt hM_lt
  have hLA_lt : nonlocalInteraction s A Aᶜ < ⊤ :=
    (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1 hA hvol).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le hvol.ne))
        (ENNReal.rpow_lt_top_of_nonneg hs0.le hperA_lt.ne))
  exact ⟨hperA_lt, hLA_lt,
    tendsto_toReal_nonlocalInteraction_compl_core hs0 hs1 hvol hA hAs hl1 hM_lt hM hperA⟩

/-- $L^1$-continuity of the global fractional perimeter in ambient dimension
`2 ≤ Module.finrank ℝ E` under a uniform classical perimeter bound, without assuming
`volume A < ⊤`. -/
theorem tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1
    (hd : 2 ≤ Module.finrank ℝ E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {A : Set E} {As : ℕ → Set E}
    (hA : NullMeasurableSet A volume)
    (hAs : ∀ j : ℕ, NullMeasurableSet (As j) volume)
    (hl1 : Tendsto (fun j ↦ ∫⁻ x, ‖(As j).indicator (1 : E → ℝ) x - A.indicator 1 x‖ₑ)
      atTop (𝓝 0))
    (hper_bdd : ∃ M < ⊤, ∀ j, TauCeti.perimeter volume ⊤ (As j) ≤ M) :
    TauCeti.perimeter volume ⊤ A < ⊤ ∧
      nonlocalInteraction s A Aᶜ < ⊤ ∧
      Tendsto (fun j ↦ (nonlocalInteraction s (As j) (As j)ᶜ).toReal) atTop
        (𝓝 (nonlocalInteraction s A Aᶜ).toReal) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rcases hper_bdd with ⟨M, hM_lt, hM⟩
  have hperA : TauCeti.perimeter volume ⊤ A ≤ M :=
    perimeter_le_of_tendsto_l1 hA hAs hl1 hM
  have hperA_lt : TauCeti.perimeter volume ⊤ A < ⊤ := hperA.trans_lt hM_lt
  have hmin := min_volume_compl_lt_top_of_perimeter_lt_top hd hA hperA_lt
  rcases min_cases (volume A) (volume Aᶜ) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq] at hmin
    exact tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1_of_volume_lt_top
      hs0 hs1 hmin hA hAs hl1 ⟨M, hM_lt, hM⟩
  · rw [hmin_eq] at hmin
    have hl1_c : Tendsto
        (fun j ↦ ∫⁻ x, ‖(As j)ᶜ.indicator (1 : E → ℝ) x - Aᶜ.indicator 1 x‖ₑ)
        atTop (𝓝 0) := by
      refine hl1.congr fun j ↦ lintegral_congr fun x ↦ ?_
      by_cases hx1 : x ∈ As j <;> by_cases hx2 : x ∈ A <;> simp [hx1, hx2]
    have hper_bdd_c : ∃ M < ⊤, ∀ j, TauCeti.perimeter volume ⊤ (As j)ᶜ ≤ M :=
      ⟨M, hM_lt, fun j ↦ by rw [TauCeti.perimeter_compl]; exact hM j⟩
    obtain ⟨_, hLAc_lt, htend_c⟩ :=
      tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1_of_volume_lt_top
        hs0 hs1 hmin hA.compl (fun j ↦ (hAs j).compl) hl1_c hper_bdd_c
    have hcomm (S : Set E) : nonlocalInteraction s S Sᶜ = nonlocalInteraction s Sᶜ Sᶜᶜ := by
      rw [compl_compl, nonlocalInteraction_comm]
    refine ⟨hperA_lt, by rwa [hcomm A], ?_⟩
    rw [hcomm A]
    exact htend_c.congr fun j ↦ by rw [← hcomm (As j)]

end PerimeterInterpolation

/-! ### Benchmark positivity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive benchmark witness: on a nontrivial space `E`, for `s ∈ (0, 1)` and `0 < r`, the real
nonlocal interaction `(nonlocalInteraction s (ball 0 r) (ball 0 r)ᶜ).toReal` is strictly positive
(so `nonlocalInteraction s (ball 0 r) (ball 0 r)ᶜ` is both nonzero and finite). -/
theorem toReal_nonlocalInteraction_ball_compl_pos [Nontrivial E] {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    0 < (nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ).toReal := by
  have hlt_top : nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ < ⊤ :=
    nonlocalInteraction_ball_compl_ball_lt_top hs0 hs1 hr.le
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let y₀ : E := ((2 * r) / ‖v‖) • v
  have hy₀_norm : ‖y₀‖ = 2 * r := by
    dsimp [y₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hB_sub : ball y₀ (r / 2) ⊆ (ball (0 : E) r)ᶜ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    have htri : ‖y₀‖ ≤ ‖y - y₀‖ + ‖y‖ := by
      calc
        ‖y₀‖ = ‖y - (y - y₀)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖y - y₀‖ := norm_sub_le _ _
        _ = ‖y - y₀‖ + ‖y‖ := add_comm _ _
    linarith
  have hdist_le : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball y₀ (r / 2), ‖x - y‖ ≤ 4 * r := by
    intro x hx y hy
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball, dist_eq_norm] at hy
    calc
      ‖x - y‖ = ‖x - y₀ - (y - y₀)‖ := by abel_nf
      _ ≤ ‖x - y₀‖ + ‖y - y₀‖ := norm_sub_le _ _
      _ ≤ (‖x‖ + ‖y₀‖) + ‖y - y₀‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 4 * r := by linarith
  let c : ℝ≥0∞ := (ENNReal.ofReal (4 * r))⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hc_ne : c ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')).ne'
  have hvol1 : volume (ball (0 : E) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hvol2 : volume (ball y₀ (r / 2)) ≠ 0 := (measure_ball_pos volume y₀ (half_pos hr)).ne'
  have hexp : 0 ≤ (Module.finrank ℝ E : ℝ) + s := by positivity
  have hlow : c * volume (ball (0 : E) r) * volume (ball y₀ (r / 2)) ≤
      nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ := by
    calc
      c * volume (ball (0 : E) r) * volume (ball y₀ (r / 2))
        = ∫⁻ _ in ball y₀ (r / 2), ∫⁻ _ in ball (0 : E) r, c := by
            simp_rw [setLIntegral_const]
      _ ≤ ∫⁻ y in ball y₀ (r / 2), ∫⁻ x in ball (0 : E) r,
            (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          exact ENNReal.rpow_le_rpow
            (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hdist_le x hx y hy))) hexp
      _ = nonlocalInteraction s (ball (0 : E) r) (ball y₀ (r / 2)) := rfl
      _ ≤ nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ :=
          nonlocalInteraction_mono Subset.rfl hB_sub
  have hpos : 0 < nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ :=
    lt_of_lt_of_le
      (pos_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero hc_ne hvol1) hvol2)) hlow
  exact ENNReal.toReal_pos hpos.ne' hlt_top.ne

/-- Sharpness witness for `0 < s`: on a nontrivial space `E`, whenever `s ≤ 0`, the unit ball has
finite volume and finite classical perimeter, yet its global nonlocal interaction with its
complement diverges (`nonlocalInteraction s (ball 0 1) (ball 0 1)ᶜ = ⊤`). -/
theorem nonlocalInteraction_unitBall_compl_eq_top_of_nonpos [Nontrivial E] {s : ℝ}
    (hs : s ≤ 0) :
    volume (ball (0 : E) 1) < ⊤ ∧
      TauCeti.perimeter volume ⊤ (ball (0 : E) 1) < ⊤ ∧
      nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ = ⊤ := by
  refine ⟨measure_ball_lt_top, ?_, ?_⟩
  · rw [TauCeti.perimeter_ball one_pos]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top ENNReal.ofReal_lt_top)
      measure_ball_lt_top
  · let d : ℕ := Module.finrank ℝ E
    have hnot_int : ¬ IntegrableOn (fun y : E ↦ ‖y‖ ^ (-((d : ℝ) + s)))
        (closedBall (0 : E) 2)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff two_pos]
      linarith
    have hmeas : AEStronglyMeasurable (fun y : E ↦ ‖y‖ ^ (-((d : ℝ) + s)))
        (volume.restrict (closedBall (0 : E) 2)ᶜ) :=
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict
    have hlint_top :
        ∫⁻ y in (closedBall (0 : E) 2)ᶜ, ‖‖y‖ ^ (-((d : ℝ) + s))‖ₑ = ⊤ := by
      by_contra hlt
      exact hnot_int ⟨hmeas, lt_top_iff_ne_top.2 hlt⟩
    have hsub : (closedBall (0 : E) 2)ᶜ ⊆ (ball (0 : E) 1)ᶜ :=
      compl_subset_compl.2 (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
    have hvol_pos : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
    let c₀ : ℝ := (2 : ℝ) ^ (-|(d : ℝ) + s|)
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos two_pos _
    have hc₀_ne : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.2 hc₀_pos).ne'
    have hpt : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ (closedBall (0 : E) 2)ᶜ,
        ENNReal.ofReal c₀ * ‖‖y‖ ^ (-((d : ℝ) + s))‖ₑ ≤
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + s) := by
      intro x hx y hy
      rw [mem_ball_zero_iff] at hx
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      have hy_pos : 0 < ‖y‖ := two_pos.trans hy
      have hxy_low : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          calc
            ‖y‖ = ‖x - (x - y)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        linarith
      have hxy_pos : 0 < ‖x - y‖ := (half_pos hy_pos).trans_le hxy_low
      have hxy_high : ‖x - y‖ ≤ 2 * ‖y‖ := by
        calc
          ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 2 * ‖y‖ := by linarith
      have hen : ‖‖y‖ ^ (-((d : ℝ) + s))‖ₑ = ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + s))) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
      have hker : (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + s) =
          ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) := by
        rw [← ENNReal.ofReal_inv_of_pos hxy_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hxy_pos),
          Real.inv_rpow hxy_pos.le, Real.rpow_neg hxy_pos.le]
      rw [hen, hker, ← ENNReal.ofReal_mul hc₀_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt ((d : ℝ) + s) 0 with hds | hds
      · have hexp_nonneg : 0 ≤ -((d : ℝ) + s) := neg_nonneg.2 hds
        have hc₀_eq : c₀ = (2 : ℝ) ^ ((d : ℝ) + s) := by
          dsimp [c₀]
          rw [abs_of_nonpos hds, neg_neg]
        calc
          c₀ * ‖y‖ ^ (-((d : ℝ) + s))
            = (‖y‖ / 2) ^ (-((d : ℝ) + s)) := by
              rw [hc₀_eq, Real.div_rpow hy_pos.le zero_le_two,
                Real.rpow_neg zero_le_two, div_eq_mul_inv, inv_inv, mul_comm]
          _ ≤ ‖x - y‖ ^ (-((d : ℝ) + s)) :=
              Real.rpow_le_rpow (half_pos hy_pos).le hxy_low hexp_nonneg
      · have hexp_nonpos : -((d : ℝ) + s) ≤ 0 := neg_nonpos.2 hds.le
        have hc₀_eq : c₀ = (2 : ℝ) ^ (-((d : ℝ) + s)) := by
          dsimp [c₀]
          rw [abs_of_pos hds]
        calc
          c₀ * ‖y‖ ^ (-((d : ℝ) + s))
            = (2 * ‖y‖) ^ (-((d : ℝ) + s)) := by
              rw [hc₀_eq, Real.mul_rpow zero_le_two hy_pos.le]
          _ ≤ ‖x - y‖ ^ (-((d : ℝ) + s)) :=
              Real.rpow_le_rpow_of_nonpos hxy_pos hxy_high hexp_nonpos
    rw [← top_le_iff]
    calc
      (⊤ : ℝ≥0∞)
        = (ENNReal.ofReal c₀ * volume (ball (0 : E) 1)) *
            ∫⁻ y in (closedBall (0 : E) 2)ᶜ, ‖‖y‖ ^ (-((d : ℝ) + s))‖ₑ := by
            rw [hlint_top, ENNReal.mul_top (mul_ne_zero hc₀_ne hvol_pos)]
      _ = ∫⁻ y in (closedBall (0 : E) 2)ᶜ,
            ∫⁻ _ in ball (0 : E) 1,
              ENNReal.ofReal c₀ * ‖‖y‖ ^ (-((d : ℝ) + s))‖ₑ := by
            simp_rw [setLIntegral_const,
              show ∀ a : ℝ≥0∞, ENNReal.ofReal c₀ * a * volume (ball (0 : E) 1) =
                (ENNReal.ofReal c₀ * volume (ball (0 : E) 1)) * a from fun _ ↦ by ring]
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
      _ ≤ ∫⁻ y in (closedBall (0 : E) 2)ᶜ,
            ∫⁻ x in ball (0 : E) 1,
              (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((d : ℝ) + s) := by
            refine setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_
            exact setLIntegral_mono' measurableSet_ball fun x hx ↦ hpt x hx y hy
      _ = nonlocalInteraction s (ball (0 : E) 1) (closedBall (0 : E) 2)ᶜ := rfl
      _ ≤ nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ :=
            nonlocalInteraction_mono Subset.rfl hsub

end Witnesses

end MeasureTheory

end
