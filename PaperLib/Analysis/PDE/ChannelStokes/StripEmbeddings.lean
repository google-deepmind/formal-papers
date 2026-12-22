module

public import PaperLib.Analysis.PDE.ChannelStokes.StripSpaces
public import TauCeti.Data.ENNReal.Inv

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Channel Strip Sobolev Embeddings and Strict-Inclusion Witnesses

Translation-invariant 2D channel-slice Sobolev embeddings (`H^1 ↪ L^4` and `H^2 ↪ L^∞`),
together with explicit nontrivial witnesses proving `H^2(S) ⊊ 𝕏^2(S)` strictly and
`H^2(S) ≠ {0}`.

## Main declarations

* `sliceH1ToL4`, `norm_sliceH1ToL4_le`: translation-invariant unit-slice embedding
  `H^1(S_{a,a+1}) ↪ L^4(S_{a,a+1})` with constant independent of `a : ℝ`.
* `sliceH2ToLInfty`, `norm_sliceH2ToLInfty_le`: translation-invariant unit-slice embedding
  `H^2(S_{a,a+1}) ↪ L^∞(S_{a,a+1})` with constant independent of `a : ℝ`.
* `channelArch`, `channelArchX2`, `norm_channelArchX2_pos`, `not_exists_wkp_zero_channelArch`,
  `not_surjective_ofWkpL_two`, `channelGaussianArch`, `channelGaussianArchH2`,
  `channelGaussianArchH2_ne_zero`: explicit witnesses for `H^2(S) ⊊ 𝕏^2(S)` and
  `H^2(S) ≠ {0}`.

## References

* Giovanni P. Galdi, Filippo Gazzola, Mikhail V. Korobkov, Xiao Ren, Gianmarco Sperone, *On the
  uniqueness and structural stability of Couette-Poiseuille flow in a channel for arbitrary
  values of the flux*, arXiv:2602.16460 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE.ChannelStokes

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Private Measure & Translation Utilities -/

section Helpers

private theorem mpAddRight' {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _)) :
    MeasurePreserving (· + h) (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) :=
  hUV ▸ (measurePreserving_add_right volume h).restrict_preimage V.isOpen.measurableSet

private theorem preimage_horizShift_zero_one (a : ℝ) :
    (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2))) =
      (· + horizShift a) ⁻¹' (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa only [zero_add, add_comm (1 : ℝ) a] using preimage_add_horizShift_channelSlice a 0 1

private theorem preimage_horizShift_unit_zero (a : ℝ) :
    (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))) =
      (· + horizShift (-a)) ⁻¹' (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  rw [mem_preimage, preimage_horizShift_zero_one a, mem_preimage, add_assoc, ← horizShift_add,
    neg_add_cancel, horizShift_zero, add_zero]

end Helpers

/-! ### Section 2a: Translation-Invariant 2D Strip Sobolev Embeddings -/

section Embeddings

private theorem exists_sliceH1ToL4Zero :
    ∃ S : W1p volume (channelSlice 0 1) 2 →L[ℝ]
        Lp ℝ 4 (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))),
      ∀ u, (S u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))]
          W1p.value u := by
  let Ω := channelSlice 0 1
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ (∞ : ℝ≥0∞) :=
    (isBounded_channelSlice 0 1).measure_lt_top.ne
  have hne0 : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
    volume_channelSlice_ne_zero zero_lt_one
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  set C₁ : ℝ≥0∞ :=
    ENNReal.ofReal (diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) /
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) *
      (((1 - (1 / 4 : ℝ)) /
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ - (1 / 4 : ℝ))) ^
          (1 - (1 / 4 : ℝ)) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^
          (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹))) /
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) *
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ - (1 / 4 : ℝ))
  have hC₁ : C₁ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hne0)
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfr]; norm_num) hfin)
  have hvol : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [volume_channelSlice zero_le_one]; norm_num
  have hbound : ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        C * ‖u‖ₑ := by
    refine ⟨(C₁ + 1).toNNReal, fun u ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.one_ne_top⟩)]
    set m : ℝ := ⨍ y in (Ω : Set _), W1p.value u y ∂volume
    have h1 := W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex (mu := volume)
      (Omega := Ω) (p := 2) ENNReal.ofNat_ne_top (convex_channelSlice 0 1)
      (isBounded_channelSlice 0 1) subset_rfl hne0 (q := (4 : ℝ≥0)) (by norm_num)
      (δ := 1 / 4) (by norm_num) (by rw [hfr]; norm_num) u
    have hgrad : ‖W1p.gradient u‖ₑ ≤ ‖u‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le u)
    have hdev : eLpNorm (fun x ↦ W1p.value u x - m) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ C₁ * ‖u‖ₑ :=
      h1.trans (by gcongr)
    have havg_le : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ m) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 * ‖u‖ₑ := by
      have hm_le : ‖m‖ₑ ≤ (volume (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ *
          eLpNorm (W1p.value u) 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
        dsimp only [m]
        rw [setAverage_eq, smul_eq_mul, eNorm_mul, Measure.real,
          eNorm_inv (ENNReal.toReal_ne_zero.2 ⟨hne0, hfin⟩),
          Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
        gcongr
        calc ‖∫ y in (Ω : Set _), W1p.value u y ∂volume‖ₑ
            ≤ ∫⁻ y in (Ω : Set _), ‖W1p.value u y‖ₑ ∂volume :=
              eNorm_integral_le_lintegral_eNorm _
          _ = eLpNorm (W1p.value u) 1
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
              (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)).symm
      have h12 : eLpNorm (W1p.value u) 1
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          eLpNorm (W1p.value u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) univ ^
              (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.aestronglyMeasurable _)
      rw [Measure.restrict_apply_univ, hvol] at h12
      have hμ0 : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero]; exact hne0
      calc eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ m) 4
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
          ≤ ‖m‖ₑ * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) univ ^
              (1 / (4 : ℝ≥0∞).toReal) :=
            le_of_eq (eLpNorm_const m (by norm_num) hμ0)
        _ = ‖m‖ₑ * (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) := by
            rw [Measure.restrict_apply_univ, hvol]; norm_num
        _ ≤ ((2 : ℝ≥0∞)⁻¹ * (eLpNorm (W1p.value u) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
              (2 : ℝ≥0∞) ^ (1 / 2 : ℝ))) * (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) := by
            rw [hvol] at hm_le
            have h12' : eLpNorm (W1p.value u) 1
                  (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
                eLpNorm (W1p.value u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
                  (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
              simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one,
                show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h12
            have hmul : ‖m‖ₑ ≤ (2 : ℝ≥0∞)⁻¹ * (eLpNorm (W1p.value u) 2
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
                (2 : ℝ≥0∞) ^ (1 / 2 : ℝ)) :=
              hm_le.trans (by gcongr)
            gcongr
        _ = ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              (2 : ℝ≥0∞) ^ (1 / 4 : ℝ)) * ‖W1p.value u‖ₑ := by rw [Lp.eNorm_def]; ring
        _ ≤ 1 * ‖u‖ₑ := by
            have hpow : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
                (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) ≤ 1 := by
              have hr : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
                    (2 : ℝ≥0∞) ^ (1 / 4 : ℝ) =
                  ENNReal.ofReal ((2 : ℝ) ^ (-1 + 1 / 2 + 1 / 4 : ℝ)) := by
                rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
                  ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
                  show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
              rw [hr, ENNReal.ofReal_le_one]
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
            have hval : ‖W1p.value u‖ₑ ≤ ‖u‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (W1p.norm_value_le u)
            exact mul_le_mul' hpow hval
    have hsplit : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (fun x ↦ W1p.value u x - m) + fun _ ↦ m := by ext x; simp
    rw [hsplit]
    calc eLpNorm ((fun x ↦ W1p.value u x - m) + fun _ ↦ m) 4
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        ≤ eLpNorm (fun x ↦ W1p.value u x - m) 4
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) +
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ m) 4
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
          eLpNorm_add_le (by norm_num)
      _ ≤ C₁ * ‖u‖ₑ + 1 * ‖u‖ₑ := add_le_add hdev havg_le
      _ = (C₁ + 1) * ‖u‖ₑ := (add_mul _ _ _).symm
  exact W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl hbound

/-- Continuous Sobolev embedding `H^1(S_{0,1}) →L[ℝ] L^4(S_{0,1})`. -/
def sliceH1ToL4Zero :
    W1p volume (channelSlice 0 1) 2 →L[ℝ]
      Lp ℝ 4 (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) :=
  exists_sliceH1ToL4Zero.choose

theorem sliceH1ToL4Zero_ae (u : W1p volume (channelSlice 0 1) 2) :
    (sliceH1ToL4Zero u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice 0 1 : Set _)] W1p.value u :=
  exists_sliceH1ToL4Zero.choose_spec u

/-- Translation-invariant Sobolev embedding `H^1(S_{a,a+1}) →L[ℝ] L^4(S_{a,a+1})`. -/
def sliceH1ToL4 (a : ℝ) :
    W1p volume (channelSlice a (a + 1)) 2 →L[ℝ]
      Lp ℝ 4 (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))) :=
  let T₁ : W1p volume (channelSlice a (a + 1)) 2 →L[ℝ] W1p volume (channelSlice 0 1) 2 :=
    (wkpTranslateLIE (preimage_horizShift_zero_one a) 1).toLinearIsometry.toContinuousLinearMap
  let T₂ :
      Lp ℝ 4 (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 4 (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (· + horizShift (-a))
      (mpAddRight' (preimage_horizShift_unit_zero a))).toContinuousLinearMap
  T₂.comp (sliceH1ToL4Zero.comp T₁)

theorem sliceH1ToL4_ae (a : ℝ) (u : W1p volume (channelSlice a (a + 1)) 2) :
    (sliceH1ToL4 a u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))]
      W1p.value u := by
  unfold sliceH1ToL4
  dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have hshift := preimage_horizShift_zero_one a
  have hback := preimage_horizShift_unit_zero a
  let u1 : Wkp volume (channelSlice a (a + 1)) 2 1 := u
  let tu : W1p volume (channelSlice 0 1) 2 := wkpTranslateLIE hshift 1 u1
  have h1 : ((Lp.compMeasurePreservingₗᵢ ℝ (· + horizShift (-a)) (mpAddRight' hback)
      (sliceH1ToL4Zero tu) :
      Lp ℝ 4 (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))))) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[_]
      (sliceH1ToL4Zero tu : _ → ℝ) ∘ (· + horizShift (-a)) :=
    Lp.coeFn_compMeasurePreserving _ (mpAddRight' hback)
  have h2 := (mpAddRight' hback).quasiMeasurePreserving.ae (sliceH1ToL4Zero_ae tu)
  have h3 := (mpAddRight' hback).quasiMeasurePreserving.ae (value_wkpTranslateLIE_ae hshift 1 u1)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hx3' : (W1p.value tu : _ → ℝ) (x + horizShift (-a)) =
      (W1p.value u : _ → ℝ) (x + horizShift (-a) + horizShift a) := by
    have h := hx3
    rw [Wkp.value_one, Wkp.value_one] at h
    exact h
  change ((Lp.compMeasurePreservingₗᵢ ℝ (· + horizShift (-a)) (mpAddRight' hback)
      (sliceH1ToL4Zero tu) :
      Lp ℝ 4 (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))))) :
      EuclideanSpace ℝ (Fin 2) → ℝ) x = (W1p.value u : _ → ℝ) x
  rw [hx1, Function.comp_apply]
  rw [hx2, hx3', add_assoc, ← horizShift_add, neg_add_cancel, horizShift_zero, add_zero]

/-- **Translation-invariant `H^1 ↪ L^4` unit-slice bound** (constant independent of `a : ℝ`). -/
theorem norm_sliceH1ToL4_le (a : ℝ) (u : W1p volume (channelSlice a (a + 1)) 2) :
    ‖sliceH1ToL4 a u‖ ≤ ‖sliceH1ToL4Zero‖ * ‖u‖ := by
  unfold sliceH1ToL4
  dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometry.norm_map]
  let u1 : Wkp volume (channelSlice a (a + 1)) 2 1 := u
  let tu : W1p volume (channelSlice 0 1) 2 :=
    wkpTranslateLIE (preimage_horizShift_zero_one a) 1 u1
  have hle : ‖sliceH1ToL4Zero tu‖ ≤ ‖sliceH1ToL4Zero‖ * ‖tu‖ :=
    sliceH1ToL4Zero.le_opNorm tu
  have htn : ‖tu‖ = ‖u‖ :=
    LinearIsometryEquiv.norm_map (wkpTranslateLIE (preimage_horizShift_zero_one a) 1) u1
  exact hle.trans (by rw [htn])

private theorem exists_sliceW14ToLInfty_zero :
    ∃ S : W1p volume (channelSlice 0 1) 4 →L[ℝ]
        Lp ℝ (∞ : ℝ≥0∞)
          (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))),
      ∀ u, (S u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))]
          W1p.value u := by
  let Ω := channelSlice 0 1
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ (∞ : ℝ≥0∞) :=
    (isBounded_channelSlice 0 1).measure_lt_top.ne
  have hne0 : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
    volume_channelSlice_ne_zero zero_lt_one
  have hvol : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [volume_channelSlice zero_le_one]; norm_num
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  set C₀ : ℝ≥0∞ :=
    ENNReal.ofReal (diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) /
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) /
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) *
      ENNReal.ofReal ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) * ((4 : ℝ≥0) - 1) /
          ((4 : ℝ≥0) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ^
          (1 - 1 / ((4 : ℝ≥0) : ℝ)) *
        diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^
          (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / ((4 : ℝ≥0) : ℝ)))
  have hC₀ : C₀ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hne0) ENNReal.ofReal_ne_top
  have hmorrey (u : W1p volume Ω 4) :
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Ω : Set _), W1p.value u y ∂volume)
        (∞ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        (C₀.toNNReal : ℝ≥0∞) * ‖W1p.gradient u‖ₑ := by
    refine closure_minimal (fun (w : Wkp volume Ω 4 1) hw ↦ ?_)
      (W1p.isClosed_setOf_eLpNorm_value_sub_setAverage_le subset_rfl
        (∞ : ℝ≥0∞) C₀.toNNReal)
      (Wkp.dense_contDiffOn_representatives (by norm_num) 1 u)
    obtain ⟨f, hf, hwf⟩ := hw
    rw [Wkp.value_one] at hwf
    have havg : (⨍ y in (Ω : Set _), W1p.value w y ∂volume) =
        ⨍ y in (Ω : Set _), f y ∂volume :=
      setAverage_congr_fun (measurableSet_channelSlice 0 1)
        ((ae_restrict_iff' (measurableSet_channelSlice 0 1)).1 hwf)
    have hgrad_ae : (W1p.gradient w : _ → _)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] gradient f := by
      have h := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w (hf.of_le (by simp))
        (by rw [Wkp.value_one]; exact hwf)
      rwa [Wkp.iteratedGradient_zero, iteratedGradientChain_zero] at h
    have hfd_meas : AEStronglyMeasurable (fderiv ℝ f)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (hf.continuousOn_fderiv_of_isOpen (channelSlice 0 1).isOpen
        (by norm_num)).aestronglyMeasurable (measurableSet_channelSlice 0 1)
    have hfd : eLpNorm (fderiv ℝ f) (4 : ℝ≥0)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = ‖W1p.gradient w‖ₑ := by
      rw [Lp.eNorm_def]
      refine eLpNorm_congr_eNorm_ae hfd_meas (Lp.aestronglyMeasurable _)
        (hgrad_ae.mono fun x hx ↦ ?_)
      rw [hx, ← ofReal_norm, ← ofReal_norm, norm_gradient_eq_norm_fderiv]
    let w1 : W1p volume Ω 4 := w
    have hw_mem :
        eLpNorm (fun x ↦ W1p.value w1 x - ⨍ y in (Ω : Set _), W1p.value w1 y ∂volume)
          (∞ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          (C₀.toNNReal : ℝ≥0∞) * ‖W1p.gradient w1‖ₑ := by
      have hcongr :
          eLpNorm (fun x ↦ W1p.value w1 x - ⨍ y in (Ω : Set _), W1p.value w1 y ∂volume)
            (∞ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
            eLpNorm (fun x ↦ f x - ⨍ y in (Ω : Set _), f y ∂volume) (∞ : ℝ≥0∞)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
        eLpNorm_congr_ae (hwf.mono fun x hx ↦ by
          change W1p.value w x - _ = f x - _; rw [hx, havg])
      have hf_meas : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in (Ω : Set _), f y ∂volume)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
        (hf.continuousOn.sub continuousOn_const).aestronglyMeasurable
          (measurableSet_channelSlice 0 1)
      rw [hcongr, ENNReal.coe_toNNReal hC₀, eLpNorm_exponent_top hf_meas]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem (measurableSet_channelSlice 0 1)] with x hx
      have hpt := enorm_sub_setAverage_le_of_convex_of_finrank_lt (μ := volume)
        (p := (4 : ℝ≥0)) (channelSlice 0 1).isOpen (convex_channelSlice 0 1)
        (isBounded_channelSlice 0 1) (hf.of_le (by simp)) hx subset_rfl hne0
        (by rw [hfr]; norm_num)
      change ‖f x - ⨍ y in (Ω : Set _), f y ∂volume‖ₑ ≤
        C₀ * eLpNorm (fderiv ℝ f) (4 : ℝ≥0)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) at hpt
      rwa [hfd] at hpt
    exact hw_mem
  have hbound : ∃ C : ℝ≥0, ∀ u : W1p volume Ω 4,
      eLpNorm (W1p.value u) (∞ : ℝ≥0∞)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ C * ‖u‖ₑ := by
    refine ⟨C₀.toNNReal + 1, fun u ↦ ?_⟩
    set m : ℝ := ⨍ y in (Ω : Set _), W1p.value u y ∂volume
    have hgrad : ‖W1p.gradient u‖ₑ ≤ ‖u‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le u)
    have hdev : eLpNorm (fun x ↦ W1p.value u x - m) (∞ : ℝ≥0∞)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        (C₀.toNNReal : ℝ≥0∞) * ‖u‖ₑ := (hmorrey u).trans (by gcongr)
    have havg_le : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ m) (∞ : ℝ≥0∞)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 * ‖u‖ₑ := by
      have hm_le : ‖m‖ₑ ≤ (2 : ℝ≥0∞)⁻¹ * eLpNorm (W1p.value u) 1
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
        dsimp only [m]
        rw [setAverage_eq, smul_eq_mul, eNorm_mul, Measure.real,
          eNorm_inv (ENNReal.toReal_ne_zero.2 ⟨hne0, hfin⟩),
          Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, hvol]
        gcongr
        calc ‖∫ y in (Ω : Set _), W1p.value u y ∂volume‖ₑ
            ≤ ∫⁻ y in (Ω : Set _), ‖W1p.value u y‖ₑ ∂volume :=
              eNorm_integral_le_lintegral_eNorm _
          _ = eLpNorm (W1p.value u) 1
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
              (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)).symm
      have h14 : eLpNorm (W1p.value u) 1
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          eLpNorm (W1p.value u) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
            (2 : ℝ≥0∞) ^ (3 / 4 : ℝ) := by
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 4) (by norm_num)
          (Lp.aestronglyMeasurable (W1p.value u))
        rw [Measure.restrict_apply_univ, hvol] at h
        simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one,
          show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h
      have hμ0 : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero]; exact hne0
      calc eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ m) (∞ : ℝ≥0∞)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
          ≤ ‖m‖ₑ * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) univ ^
              (1 / (∞ : ℝ≥0∞).toReal) :=
            le_of_eq (eLpNorm_const m (by norm_num) hμ0)
        _ = ‖m‖ₑ := by simp
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (eLpNorm (W1p.value u) 4
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
              (2 : ℝ≥0∞) ^ (3 / 4 : ℝ)) := hm_le.trans (by gcongr)
        _ = ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (3 / 4 : ℝ)) * ‖W1p.value u‖ₑ := by
            rw [Lp.eNorm_def]; ring
        _ ≤ 1 * ‖u‖ₑ := by
            have hpow : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (3 / 4 : ℝ) ≤ 1 := by
              have hr : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (3 / 4 : ℝ) =
                  ENNReal.ofReal ((2 : ℝ) ^ (-1 + 3 / 4 : ℝ)) := by
                rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
                  show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
              rw [hr, ENNReal.ofReal_le_one]
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
            have hval : ‖W1p.value u‖ₑ ≤ ‖u‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (W1p.norm_value_le u)
            exact mul_le_mul' hpow hval
    have hsplit : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (fun x ↦ W1p.value u x - m) + fun _ ↦ m := by ext x; simp
    rw [hsplit, ENNReal.coe_add, ENNReal.coe_one, add_mul]
    exact (eLpNorm_add_le le_top).trans (add_le_add hdev havg_le)
  exact W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl hbound

private theorem exists_sliceH2ToLInftyZero :
    ∃ S : Wkp volume (channelSlice 0 1) 2 2 →L[ℝ]
        Lp ℝ (∞ : ℝ≥0∞)
          (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))),
      ∀ u, (S u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))]
          Wkp.value 2 u := by
  obtain ⟨E14, hE14⟩ := Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl sliceH1ToL4Zero
    sliceH1ToL4Zero_ae 1
  obtain ⟨EInf, hEInf⟩ := exists_sliceW14ToLInfty_zero
  refine ⟨EInf.comp E14, fun u ↦ (hEInf (E14 u)).trans ?_⟩
  have h := hE14 u; rwa [Wkp.value_one] at h

/-- Continuous Sobolev embedding `H^2(S_{0,1}) →L[ℝ] L^∞(S_{0,1})`. -/
def sliceH2ToLInftyZero :
    Wkp volume (channelSlice 0 1) 2 2 →L[ℝ]
      Lp ℝ (∞ : ℝ≥0∞)
        (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) :=
  exists_sliceH2ToLInftyZero.choose

theorem sliceH2ToLInftyZero_ae (u : Wkp volume (channelSlice 0 1) 2 2) :
    (sliceH2ToLInftyZero u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice 0 1 : Set _)] Wkp.value 2 u :=
  exists_sliceH2ToLInftyZero.choose_spec u

/-- Translation-invariant Sobolev embedding `H^2(S_{a,a+1}) →L[ℝ] L^∞(S_{a,a+1})`. -/
def sliceH2ToLInfty (a : ℝ) :
    Wkp volume (channelSlice a (a + 1)) 2 2 →L[ℝ]
      Lp ℝ (∞ : ℝ≥0∞)
        (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))) :=
  let T₁ : Wkp volume (channelSlice a (a + 1)) 2 2 →L[ℝ] Wkp volume (channelSlice 0 1) 2 2 :=
    (wkpTranslateLIE (preimage_horizShift_zero_one a) 2).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℝ (∞ : ℝ≥0∞)
      (volume.restrict (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ (∞ : ℝ≥0∞)
      (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (· + horizShift (-a))
      (mpAddRight' (preimage_horizShift_unit_zero a))).toContinuousLinearMap
  T₂.comp (sliceH2ToLInftyZero.comp T₁)

theorem sliceH2ToLInfty_ae (a : ℝ) (u : Wkp volume (channelSlice a (a + 1)) 2 2) :
    (sliceH2ToLInfty a u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))]
      Wkp.value 2 u := by
  unfold sliceH2ToLInfty
  dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have hshift := preimage_horizShift_zero_one a
  have hback := preimage_horizShift_unit_zero a
  have h1 : ((Lp.compMeasurePreservingₗᵢ ℝ (· + horizShift (-a)) (mpAddRight' hback)
      (sliceH2ToLInftyZero (wkpTranslateLIE hshift 2 u)) :
      Lp ℝ (∞ : ℝ≥0∞)
        (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))))) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[_]
      (sliceH2ToLInftyZero (wkpTranslateLIE hshift 2 u) : _ → ℝ) ∘ (· + horizShift (-a)) :=
    Lp.coeFn_compMeasurePreserving _ (mpAddRight' hback)
  filter_upwards [h1,
    (mpAddRight' hback).quasiMeasurePreserving.ae (sliceH2ToLInftyZero_ae _),
    (mpAddRight' hback).quasiMeasurePreserving.ae (value_wkpTranslateLIE_ae hshift 2 u)]
    with x hx1 hx2 hx3
  rw [hx1, Function.comp_apply, hx2, hx3, add_assoc, ← horizShift_add, neg_add_cancel,
    horizShift_zero, add_zero]

/-- **Translation-invariant `H^2 ↪ L^∞` unit-slice bound**
(constant independent of `a : ℝ`). -/
theorem norm_sliceH2ToLInfty_le (a : ℝ) (u : Wkp volume (channelSlice a (a + 1)) 2 2) :
    ‖sliceH2ToLInfty a u‖ ≤ ‖sliceH2ToLInftyZero‖ * ‖u‖ := by
  unfold sliceH2ToLInfty
  dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometry.norm_map]
  exact (sliceH2ToLInftyZero.le_opNorm _).trans (by rw [LinearIsometryEquiv.norm_map])

end Embeddings

/-! ### Section 3: Nontrivial Witnesses (`H^2(S) ⊊ 𝕏^2(S)` and `H^2(S) ≠ {0}`) -/

section Witnesses

/-- Smooth horizontal-translation-invariant arch `(1 - y^2)^2` on the channel strip. -/
def channelArch (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 - (p 1) ^ 2) ^ 2

@[simp] theorem channelArch_apply (p : EuclideanSpace ℝ (Fin 2)) :
    channelArch p = (1 - (p 1) ^ 2) ^ 2 := by rfl

theorem contDiff_channelArch : ContDiff ℝ (⊤ : ℕ∞ω) channelArch :=
  ((contDiff_const (c := (1 : ℝ))).sub
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)).pow 2

private theorem archY_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ 2, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ‖iteratedDeriv j (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) y‖ ≤ M := by
  let ψ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ 2
  have hψ : ContDiff ℝ (⊤ : ℕ∞ω) ψ := (contDiff_const.sub (contDiff_id.pow 2)).pow 2
  have hbd (j : ℕ) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Ioo (-1 : ℝ) 1, ‖iteratedDeriv j ψ y‖ ≤ M := by
    have hcont : ContinuousOn (fun y ↦ ‖iteratedDeriv j ψ y‖) (Icc (-1 : ℝ) 1) :=
      (hψ.continuous_iteratedDeriv j (by simp)).norm.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max M 0, le_max_right _ _, fun y hy ↦ by
      have h1 : ‖iteratedDeriv j ψ y‖ ≤ M := by
        simpa only [Real.norm_eq_abs, abs_abs] using hM y (Ioo_subset_Icc_self hy)
      exact h1.trans (le_max_left _ _)⟩
  choose M hM_nn hM using fun j : Fin 3 ↦ hbd j.val
  refine ⟨max (M 0) (max (M 1) (M 2)), (hM_nn 0).trans (le_max_left _ _), fun j hj y hy ↦ ?_⟩
  have hj3 : j < 3 := Nat.lt_succ_of_le hj
  have hfin : M ⟨j, hj3⟩ ≤ max (M 0) (max (M 1) (M 2)) := by
    interval_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact (hM ⟨j, hj3⟩ y hy).trans hfin

private theorem smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ j ≤ 2, ∀ t : ℝ, ‖iteratedDeriv j Real.smoothTransition t‖ ≤ M := by
  let τ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hbd (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedDeriv j τ t‖ ≤ M := by
    have hcont : ContinuousOn (fun t ↦ ‖iteratedDeriv j τ t‖) (Icc 0 1) :=
      (hτ.continuous_iteratedDeriv j (by simp)).norm.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hM' : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j τ t‖ ≤ M := fun t ht ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hM t ht
    refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases hlt : t < 0
    · have hnh : (τ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (Iio_mem_nhds hlt) fun r hr ↦ Real.smoothTransition.zero_of_nonpos hr.le
      rw [(hnh.iteratedDeriv j).eq_of_nhds, iteratedDeriv_const]
      split_ifs <;> simp
    · by_cases hgt : 1 < t
      · have hnh : (τ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
          Eventually.mono (Ioi_mem_nhds hgt) fun r hr ↦ Real.smoothTransition.one_of_one_le hr.le
        rw [(hnh.iteratedDeriv j).eq_of_nhds, iteratedDeriv_const]
        cases j with
        | zero =>
            simp only [↓reduceIte, norm_one]
            have h1 := hM' 1 (right_mem_Icc.2 zero_le_one)
            rw [iteratedDeriv_zero] at h1
            have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
            rw [hτ1, norm_one] at h1
            exact h1.trans (le_max_left _ _)
        | succ k => simp
      · exact (hM' t ⟨not_lt.1 hlt, not_lt.1 hgt⟩).trans (le_max_left _ _)
  choose M hM_nn hM using fun j : Fin 3 ↦ hbd j.val
  refine ⟨max (M 0) (max (M 1) (M 2)), (hM_nn 0).trans (le_max_left _ _), fun j hj t ↦ ?_⟩
  have hj3 : j < 3 := Nat.lt_succ_of_le hj
  have hfin : M ⟨j, hj3⟩ ≤ max (M 0) (max (M 1) (M 2)) := by
    interval_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact (hM ⟨j, hj3⟩ t).trans hfin

private theorem isInLocalWkp_channelArch : IsInLocalWkp 2 channelArch :=
  (isInLocalWkp_def 2 channelArch).2 fun a b _ ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.1
      (isBounded_channelSlice a b)
    exact Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ
      (contDiff_channelArch.contDiffOn.of_le (le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ⊤))
      (isCompact_closedBall 0 R) hR (subset_univ _)

private theorem exists_channelArchX2 :
    ∃ u : UniformLocalSobolev 2,
      (u.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict channelStrip] channelArch := by
  let ψ : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
  have hψ : ContDiff ℝ (⊤ : ℕ∞ω) ψ := (contDiff_const.sub (contDiff_id.pow 2)).pow 2
  let τ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  obtain ⟨Mτ, hMτ_nn, hMτ⟩ := smoothTransition_deriv_bound
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := archY_bound
  let C_unif : ℝ := 4 * (4 * Mτ ^ 2) * Mψ
  have hcutoff_bd (N j : ℕ) (hj : j ≤ 2) (x : ℝ) :
      ‖iteratedDeriv j (cutoffXFn (N + 1 : ℝ)) x‖ ≤ 4 * Mτ ^ 2 := by
    have hfn : cutoffXFn (N + 1 : ℝ) =
        fun t ↦ τ ((N + 2 : ℝ) - t) * τ ((N + 2 : ℝ) + t) := by
      ext t; simp only [cutoffXFn_def, τ]; ring_nf
    rw [hfn]
    have h1 : ContDiff ℝ ∞ (fun t ↦ τ ((N + 2 : ℝ) - t)) :=
      hτ.comp (contDiff_const.sub contDiff_id)
    have h2 : ContDiff ℝ ∞ (fun t ↦ τ ((N + 2 : ℝ) + t)) :=
      hτ.comp (contDiff_const.add contDiff_id)
    have hmul := norm_iteratedFDeriv_mul_le h1 h2 x
      (show ((j : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hmul
    refine hmul.trans ?_
    have hterm (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
        (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun t ↦ τ ((N + 2 : ℝ) - t)) x‖ *
          ‖iteratedFDeriv ℝ (j - k) (fun t ↦ τ ((N + 2 : ℝ) + t)) x‖ ≤
        (j.choose k : ℝ) * Mτ ^ 2 := by
      have hk_le : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have ha : ‖iteratedFDeriv ℝ k (fun t ↦ τ ((N + 2 : ℝ) - t)) x‖ ≤ Mτ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hcomp : (fun t ↦ τ ((N + 2 : ℝ) - t)) =
            (fun t ↦ (fun z ↦ τ (z + (N + 2 : ℝ))) (-t)) := by
          ext t; simp [sub_eq_neg_add]
        rw [hcomp]
        have hneg : iteratedDeriv k (fun t ↦ (fun z ↦ τ (z + (N + 2 : ℝ))) (-t)) x =
            (-1 : ℝ) ^ k • iteratedDeriv k (fun z ↦ τ (z + (N + 2 : ℝ))) (-x) :=
          iteratedDeriv_comp_neg k (fun z ↦ τ (z + (N + 2 : ℝ))) x
        rw [hneg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          iteratedDeriv_comp_add_const]
        exact hMτ k (hk_le.trans hj) _
      have hb : ‖iteratedFDeriv ℝ (j - k) (fun t ↦ τ ((N + 2 : ℝ) + t)) x‖ ≤ Mτ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          show (fun t ↦ τ ((N + 2 : ℝ) + t)) = fun t ↦ τ (t + (N + 2 : ℝ)) from by
            ext t; rw [add_comm],
          iteratedDeriv_comp_add_const]
        exact hMτ (j - k) (by omega) _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul ha hb (norm_nonneg _) hMτ_nn).trans
        (by rw [sq])) (Nat.cast_nonneg _)
    calc ∑ k ∈ Finset.range (j + 1), _
        ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * Mτ ^ 2 := Finset.sum_le_sum hterm
      _ = (2 ^ j : ℝ) * Mτ ^ 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ 4 * Mτ ^ 2 := by
          have : (2 ^ j : ℝ) ≤ 4 := by
            exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hj : 2 ^ j ≤ 2 ^ 2)
          nlinarith [sq_nonneg Mτ]
  have hpiece (N : ℕ) :
      ∃ w : Wkp volume channelStrip 2 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (channelBox (N + 1 : ℝ))] channelArch ∧
        ∀ a : ℝ, ‖Wkp.restrictL (channelSlice_le_channelStrip a (a + 1)) 2 w‖ ≤
          3 * (C_unif * Real.sqrt 2) := by
    let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ cutoffXFn (N + 1 : ℝ) (p 0) * channelArch p
    have hp0_cd : ContDiff ℝ (⊤ : ℕ∞ω) (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1_cd : ContDiff ℝ (⊤ : ℕ∞ω) (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hproj_norm (i : Fin 2) : ‖(EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact PiLp.norm_apply_le v i
    have h1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        cutoffXFn (N + 1 : ℝ) (EuclideanSpace.proj (0 : Fin 2) q)) :=
      (contDiff_cutoffXFn (N + 1 : ℝ)).comp (hp0_cd.of_le le_top)
    have h2 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        ψ (EuclideanSpace.proj (1 : Fin 2) q)) :=
      (hψ.of_le le_top).comp (hp1_cd.of_le le_top)
    have hχ : ContDiff ℝ ∞ χ := h1.mul h2
    have hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), N + 2 ≤ |p 0| → χ p = 0 := fun p hp ↦ by
      simp [χ, cutoffXFn_eq_zero (by linarith : (N + 1 : ℝ) + 1 ≤ |p 0|)]
    have hχ_bd : ∀ i ≤ 2, ∀ p ∈ (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
        ‖iteratedFDeriv ℝ i χ p‖ ≤ C_unif := fun i hi p hp ↦ by
      have hmul := norm_iteratedFDeriv_mul_le h1 h2 p
        (show (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
      refine hmul.trans ?_
      have hterm (k : ℕ) (hk : k ∈ Finset.range (i + 1)) :
          (i.choose k : ℝ) *
            ‖iteratedFDeriv ℝ k (fun q ↦ cutoffXFn (N + 1 : ℝ)
              (EuclideanSpace.proj (0 : Fin 2) q)) p‖ *
            ‖iteratedFDeriv ℝ (i - k)
              (fun q ↦ ψ (EuclideanSpace.proj (1 : Fin 2) q)) p‖ ≤
          (i.choose k : ℝ) * ((4 * Mτ ^ 2) * Mψ) := by
        have hk_le : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have ha : ‖iteratedFDeriv ℝ k (fun q ↦ cutoffXFn (N + 1 : ℝ)
            (EuclideanSpace.proj (0 : Fin 2) q)) p‖ ≤ 4 * Mτ ^ 2 := by
          have hcomp := (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).iteratedFDeriv_comp_right
            (contDiff_cutoffXFn (N + 1 : ℝ)) p (show (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
          change ‖iteratedFDeriv ℝ k (cutoffXFn (N + 1 : ℝ) ∘
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p‖ ≤ _
          rw [hcomp]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (hproj_norm 0))).trans
            (hcutoff_bd N k (hk_le.trans hi) (p 0))
        have hb : ‖iteratedFDeriv ℝ (i - k)
            (fun q ↦ ψ (EuclideanSpace.proj (1 : Fin 2) q)) p‖ ≤ Mψ := by
          have hcomp := (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).iteratedFDeriv_comp_right
            hψ p (show ((i - k : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞ω) by simp)
          change ‖iteratedFDeriv ℝ (i - k) (ψ ∘
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p‖ ≤ _
          rw [hcomp]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          rw [SetLike.mem_coe, mem_channelStrip_iff] at hp
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (hproj_norm 1))).trans
            (hMψ (i - k) (by omega) (p 1) hp)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) (by positivity))
          (Nat.cast_nonneg _)
      calc ∑ k ∈ Finset.range (i + 1), _
          ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ((4 * Mτ ^ 2) * Mψ) :=
            Finset.sum_le_sum hterm
        _ = (2 ^ i : ℝ) * ((4 * Mτ ^ 2) * Mψ) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
        _ ≤ C_unif := by
            have h2i : (2 ^ i : ℝ) ≤ 4 := by
              exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hi : 2 ^ i ≤ 2 ^ 2)
            have hnn : 0 ≤ 4 * Mτ ^ 2 * Mψ := by positivity
            exact (mul_le_mul_of_nonneg_right h2i hnn).trans_eq (by ring)
    have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i χ) 2
        (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) := fun i hi ↦ by
      have hcont : Continuous (iteratedFDeriv ℝ i χ) := hχ.continuous_iteratedFDeriv (by simp)
      have hsupp_ae : iteratedFDeriv ℝ i χ =ᵐ[volume.restrict (channelStrip : Set _)]
          (channelBox (N + 3 : ℝ) : Set _).indicator (iteratedFDeriv ℝ i χ) := by
        filter_upwards [ae_restrict_mem measurableSet_channelStrip] with p hpS
        by_cases hpB : p ∈ (channelBox (N + 3 : ℝ) : Set _)
        · rw [indicator_of_mem hpB]
        · rw [indicator_of_notMem hpB]
          have hgt : (N + 2 : ℝ) < |p 0| := by
            by_contra hle; push Not at hle; apply hpB
            rw [SetLike.mem_coe, mem_channelStrip_iff] at hpS
            exact mem_channelSlice_iff.2
              ⟨by linarith [neg_abs_le (p 0)], by linarith [le_abs_self (p 0)], hpS⟩
          have hev : (fun q ↦ χ q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
            filter_upwards
              [((EuclideanSpace.proj (0 : Fin 2)).continuous.abs.continuousAt.eventually
                (Ioi_mem_nhds hgt))] with q hq
            exact hsupp q hq.le
          rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
      refine MemLp.ae_eq hsupp_ae.symm ?_
      rw [memLp_indicator_iff_restrict (measurableSet_channelSlice _ _).nullMeasurableSet,
        Measure.restrict_restrict (measurableSet_channelSlice _ _),
        inter_eq_left.2 (channelSlice_subset_channelStrip _ _)]
      have hfin : IsFiniteMeasure (volume.restrict (channelBox (N + 3 : ℝ) :
          Set (EuclideanSpace ℝ (Fin 2)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_channelSlice _ _).measure_lt_top⟩
      exact MemLp.of_bound
        (hcont.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set volume
          (channelSlice_subset_channelStrip (-(N + 3 : ℝ)) (N + 3 : ℝ)))) C_unif
        (by
          filter_upwards [ae_restrict_mem (measurableSet_channelSlice _ _)] with p hpB
          exact hχ_bd i hi p (channelSlice_subset_channelStrip _ _ hpB))
    obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn 2
      (hχ.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) hmem
    refine ⟨w, ?_, fun a ↦ ?_⟩
    · filter_upwards
        [ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _) hw,
        ae_restrict_mem (measurableSet_channelSlice (-(N + 1 : ℝ)) (N + 1 : ℝ))] with p hp hpB
      rw [hp]; rw [SetLike.mem_coe, mem_channelSlice_iff] at hpB
      simp [χ, cutoffXFn_eq_one (abs_le.2 ⟨hpB.1.le, hpB.2.1.le⟩)]
    · have hw_res : (Wkp.value 2 (Wkp.restrictL (channelSlice_le_channelStrip a (a + 1)) 2 w) :
          EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)] χ :=
        (Wkp.value_restrictL_ae (channelSlice_le_channelStrip a (a + 1)) 2 w).trans
          (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a (a + 1)) hw)
      have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2
        (Wkp.restrictL (channelSlice_le_channelStrip a (a + 1)) 2 w)
        (hχ.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) hw_res
      have hvol : volume (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
        rw [volume_channelSlice (by linarith)]; norm_num
      have hC_nn : 0 ≤ C_unif := by positivity
      have hterm (i : ℕ) (hi : i ∈ Finset.range 3) :
          lpNorm (iteratedFDeriv ℝ i χ) 2 (volume.restrict (channelSlice a (a + 1) : Set _)) ≤
            C_unif * Real.sqrt 2 := by
        have hi2 : i ≤ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h_ae : ∀ᵐ p ∂volume.restrict (channelSlice a (a + 1) : Set _),
            ‖iteratedFDeriv ℝ i χ p‖ ≤ C_unif := by
          filter_upwards [ae_restrict_mem (measurableSet_channelSlice a (a + 1))] with p hp
          exact hχ_bd i hi2 p (channelSlice_subset_channelStrip a (a + 1) hp)
        have h_elp : eLpNorm (iteratedFDeriv ℝ i χ) 2
              (volume.restrict (channelSlice a (a + 1) : Set _)) ≤
            ENNReal.ofReal C_unif *
              (volume (channelSlice a (a + 1) :
                Set (EuclideanSpace ℝ (Fin 2)))) ^ (1 / (2 : ℝ)) := by
          simpa [Measure.restrict_apply_univ, mul_comm] using eLpNorm_le_of_ae_bound
            (p := (2 : ℝ≥0∞))
            ((hχ.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable) h_ae
        rw [hvol] at h_elp; rw [lpNorm]
        have hr : (ENNReal.ofReal C_unif * (2 : ℝ≥0∞) ^ (1 / (2 : ℝ))).toReal =
            C_unif * Real.sqrt 2 := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn,
            ← ENNReal.toReal_rpow,
            show ((2 : ℝ≥0∞)).toReal = (2 : ℝ) by simp,
            ← Real.sqrt_eq_rpow]
        rw [← hr]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))) h_elp
      calc ‖Wkp.restrictL (channelSlice_le_channelStrip a (a + 1)) 2 w‖
          ≤ ∑ i ∈ Finset.range 3, lpNorm (iteratedFDeriv ℝ i χ) 2
              (volume.restrict (channelSlice a (a + 1) : Set _)) := hsum
        _ ≤ ∑ _ ∈ Finset.range 3, C_unif * Real.sqrt 2 := Finset.sum_le_sum hterm
        _ = 3 * (C_unif * Real.sqrt 2) := by simp
  choose w hw_ae hw_bd using hpiece
  let seq : ℕ → UniformLocalSobolev 2 := fun N ↦ UniformLocalSobolev.ofWkpL 2 (w N)
  have hseq_bd : IsBounded (Set.range seq) := by
    refine isBounded_iff_forall_norm_le.2 ⟨3 * (C_unif * Real.sqrt 2), ?_⟩
    rintro _ ⟨N, rfl⟩
    refine UniformLocalSobolev.norm_le_of_forall_unitSlice fun a ↦ ?_
    rw [UniformLocalSobolev.slice_ofWkpL]
    exact hw_bd N a
  obtain ⟨uLim, φ, hφ_mono, hweak⟩ := exists_subseq_tendsto_toWeakSpace_channelBox 2 hseq_bd
  refine ⟨uLim, ?_⟩
  have hpiece_eq (N : ℕ) : (uLim.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelBox ((N + 1 : ℕ) : ℝ) : Set _)] channelArch := by
    have hev : ∀ᶠ k in atTop,
        (seq (φ k)).slice (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) =
          sliceWkp isInLocalWkp_channelArch (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := by
      refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      have hNk : (N + 1 : ℝ) ≤ (φ k + 1 : ℝ) := by
        have : N ≤ φ k := hk.trans (hφ_mono.id_le k)
        exact_mod_cast Nat.succ_le_succ this
      have hsub : channelBox ((N + 1 : ℕ) : ℝ) ≤ channelBox ((φ k : ℝ) + 1) := by
        push_cast; exact channelSlice_mono (by linarith) (by linarith)
      rw [UniformLocalSobolev.slice_ofWkpL]
      refine (sliceWkp_eq_of_value_ae_eq isInLocalWkp_channelArch ?_).symm
      exact (Wkp.value_restrictL_ae (channelSlice_le_channelStrip _ _) 2 (w (φ k))).trans
        (ae_restrict_of_ae_restrict_of_subset hsub (hw_ae (φ k)))
    have hconst : Tendsto (fun k ↦
          toWeakSpace ℝ (Wkp volume (channelBox ((N + 1 : ℕ) : ℝ)) 2 2)
            ((seq (φ k)).slice (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)))
        atTop (𝓝 (toWeakSpace ℝ _ (sliceWkp isInLocalWkp_channelArch
          (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)))) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by dsimp only; rw [hk])
    have hlim : uLim.slice (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) =
        sliceWkp isInLocalWkp_channelArch (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
      (toWeakSpace ℝ _).injective (tendsto_nhds_unique (hweak (N + 1)) hconst)
    refine (uLim.value_slice_ae _ _).symm.trans ?_
    rw [hlim]
    exact value_sliceWkp_ae isInLocalWkp_channelArch _ _
  have hS_eq : (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ n : ℕ, (channelBox ((n + 1 : ℕ) : ℝ) : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [Nat.cast_add, Nat.cast_one] using iUnion_channelBox_eq_channelStrip.symm
  have h_ae : ∀ᵐ p ∂volume.restrict
      (⋃ n : ℕ, (channelBox ((n + 1 : ℕ) : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))),
      (uLim.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ) p = channelArch p :=
    (ae_restrict_iUnion_iff _ _).2 hpiece_eq
  rwa [← hS_eq] at h_ae

/-- Canonical witness `channelArchX2 ∈ 𝕏^2(S)` represented by `(1 - y^2)^2`. -/
def channelArchX2 : UniformLocalSobolev 2 := exists_channelArchX2.choose

theorem toAEEqFun_channelArchX2_ae :
    (channelArchX2.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] channelArch := exists_channelArchX2.choose_spec

private theorem channelArch_not_ae_zero_slice (a : ℝ) :
    ¬ (channelArch =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)] 0) := by
  intro h0
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    ball ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a + 1 / 2, 0]) (1 / 4)
  have hBsub : B ⊆ (channelSlice a (a + 1) : Set _) := by
    intro p hp
    have hd : ‖p - (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a + 1 / 2, 0]‖ < 1 / 4 := by
      simpa [B, dist_eq_norm] using hp
    have h0' : |p 0 - (a + 1 / 2)| < 1 / 4 := by
      simpa [PiLp.sub_apply] using (PiLp.norm_apply_le _ (0 : Fin 2)).trans_lt hd
    have h1' : |p 1 - 0| < 1 / 4 := by
      simpa [PiLp.sub_apply] using (PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hd
    rw [abs_lt] at h0' h1'
    rw [SetLike.mem_coe, mem_channelSlice_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpos : volume B ≠ 0 := (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  have : NeZero (volume.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  obtain ⟨p, hpB, hp0⟩ :=
    ((ae_restrict_mem measurableSet_ball).and
      (ae_restrict_of_ae_restrict_of_subset hBsub h0)).exists
  have h1' : |p 1| < 1 / 4 := by
    have hd : ‖p - (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a + 1 / 2, 0]‖ < 1 / 4 := by
      simpa [B, dist_eq_norm] using hpB
    simpa [sub_zero] using (PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hd
  have hsq : (p 1) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1)]
  have hposArch : 0 < channelArch p := by unfold channelArch; positivity
  have hp0' : channelArch p = 0 := hp0
  linarith

/-- `channelArchX2` has strictly positive `𝕏^2(S)` norm. -/
theorem norm_channelArchX2_pos : 0 < ‖channelArchX2‖ := by
  refine norm_pos_iff.2 fun h0 ↦ channelArch_not_ae_zero_slice 0 ?_
  have h1 : (channelArchX2.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] 0 := by
    rw [h0, UniformLocalSobolev.toAEEqFun_zero]; exact AEEqFun.coeFn_zero
  rw [← show (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2))) =
    (channelSlice 0 (0 + 1) : Set _) by rw [zero_add]]
  exact ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip 0 1)
    (toAEEqFun_channelArchX2_ae.symm.trans h1)

/-- `channelArch` does NOT lie in `L^2(S) = W^{0,2}(S)`. -/
theorem not_exists_wkp_zero_channelArch :
    ¬ ∃ u : Wkp volume channelStrip 2 0,
      (Wkp.value 0 u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict channelStrip] channelArch := by
  rintro ⟨u, hu⟩
  obtain ⟨hs, -⟩ := tsum_norm_sq_intSlice 0 u
  have hshift (n : ℤ) :
      (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2))) =
      (· + horizShift (-(n : ℝ))) ⁻¹' (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
    preimage_horizShift_unit_zero (n : ℝ)
  have hconst (n : ℤ) :
      ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 0 u‖ ^ 2 =
      ‖Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u‖ ^ 2 := by
    have heq : Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 0 u =
        wkpTranslateLIE (hshift n) 0 (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u) := by
      apply Wkp.ext 0; apply Lp.ext
      filter_upwards [Wkp.value_restrictL_ae (channelSlice_le_channelStrip (n : ℝ) _) 0 u,
        ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip (n : ℝ) _) hu,
        value_wkpTranslateLIE_ae (hshift n) 0
          (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u),
        (mpAddRight' (hshift n)).quasiMeasurePreserving.ae
          (Wkp.value_restrictL_ae (channelSlice_le_channelStrip 0 1) 0 u),
        (mpAddRight' (hshift n)).quasiMeasurePreserving.ae
          (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip 0 1) hu)]
        with p h1 h2 h3 h4 h5
      have h12 : ((Wkp.value 0 (Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ)
            ((n : ℝ) + 1)) 0 u) : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin 2) → ℝ) p =
          channelArch p := h1.trans h2
      have h345 : ((Wkp.value 0 (wkpTranslateLIE (hshift n) 0
            (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u)) :
            Lp ℝ 2 _) : EuclideanSpace ℝ (Fin 2) → ℝ) p =
          channelArch (p + horizShift (-(n : ℝ))) := h3.trans (h4.trans h5)
      rw [h12, h345]
      simp [channelArch, PiLp.add_apply, horizShift_apply_one]
    rw [heq, LinearIsometryEquiv.norm_map]
  simp_rw [hconst] at hs
  have hzero : ‖Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero
  have hu0 : Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 hzero)
  refine channelArch_not_ae_zero_slice 0 ?_
  have h3 : (Wkp.value 0 (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 0 u) : _ → ℝ)
      =ᵐ[volume.restrict (channelSlice 0 1 : Set _)] 0 := by
    rw [hu0, Wkp.value_zero]; exact Lp.coeFn_zero ℝ 2 _
  rw [← show (channelSlice 0 1 : Set (EuclideanSpace ℝ (Fin 2))) =
    (channelSlice 0 (0 + 1) : Set _) by rw [zero_add]]
  filter_upwards
    [ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip 0 1) hu.symm,
    (Wkp.value_restrictL_ae (channelSlice_le_channelStrip 0 1) 0 u).symm, h3] with p h1 h2 hp3
  exact h1.trans (h2.trans hp3)

/-- Strict inclusion `H^2(S) ⊊ 𝕏^2(S)`: the embedding `ofWkpL 2` is not surjective. -/
theorem not_surjective_ofWkpL_two : ¬ Function.Surjective (UniformLocalSobolev.ofWkpL 2) := by
  rintro hsurj
  obtain ⟨u, hu⟩ := hsurj channelArchX2
  refine not_exists_wkp_zero_channelArch ⟨Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u), ?_⟩
  have hval : Wkp.value 0 (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u)) = Wkp.value 2 u := by
    rw [← Wkp.value_succ 0, ← Wkp.value_succ 1]
  have h1 : (Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict channelStrip]
      channelArchX2.toAEEqFun := by
    rw [← UniformLocalSobolev.toAEEqFun_ofWkpL 2 u, hu]
  rw [hval]
  exact h1.trans toAEEqFun_channelArchX2_ae

/-- Smooth rapidly decaying channel witness `exp(-x^2) * (1 - y^2)^2 ∈ H^2(S)`. -/
def channelGaussianArch (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(p 0) ^ 2) * (1 - (p 1) ^ 2) ^ 2

@[simp] theorem channelGaussianArch_apply (p : EuclideanSpace ℝ (Fin 2)) :
    channelGaussianArch p = Real.exp (-(p 0) ^ 2) * (1 - (p 1) ^ 2) ^ 2 := by rfl

theorem contDiff_channelGaussianArch : ContDiff ℝ (⊤ : ℕ∞ω) channelGaussianArch :=
  (Real.contDiff_exp.comp ((EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).neg).mul contDiff_channelArch

private theorem memLp_poly_exp_channelStrip (k : ℕ) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ |p 0| ^ k * Real.exp (-(p 0) ^ 2)) 2
      (volume.restrict (channelStrip : Set _)) := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ |p 0| ^ k * Real.exp (-(p 0) ^ 2))
      (volume.restrict (channelStrip : Set _)) :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.abs.pow k).mul
      (Real.continuous_exp.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).neg)
      ).aestronglyMeasurable
  have hfin : eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) ↦ |p 0| ^ k * Real.exp (-(p 0) ^ 2)) 2
      (volume.restrict (channelStrip : Set _)) < (∞ : ℝ≥0∞) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    let g : ℝ → ℝ≥0∞ := fun x ↦ ‖|x| ^ k * Real.exp (-x ^ 2)‖ₑ ^ (2 : ℝ)
    have hg_int : ∫⁻ x : ℝ, g x ∂volume < (∞ : ℝ≥0∞) := by
      have hint :
          Integrable (fun x : ℝ ↦ |x| ^ (2 * k : ℝ) * Real.exp (-2 * x ^ 2)) volume := by
        have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num)
          (s := (2 * k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hfun : (fun x : ℝ ↦ x ^ (2 * k : ℝ) * Real.exp (-2 * x ^ 2)) =
            fun x ↦ |x| ^ (2 * k : ℝ) * Real.exp (-2 * x ^ 2) := by
          ext x
          have h1 : |x| ^ (2 * k : ℝ) = |x| ^ (2 * k : ℕ) := by
            rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          have h2 : x ^ (2 * k : ℝ) = x ^ (2 * k : ℕ) := by
            rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          rw [h1, h2, pow_mul, pow_mul, sq_abs]
        have h' : Integrable
            (fun x : ℝ ↦ x ^ (2 * k : ℝ) * Real.exp (-2 * x ^ 2)) volume := by
          simpa only [neg_mul] using h
        rwa [← hfun]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hint.2
      have hnn : 0 ≤ |x| ^ k * Real.exp (-x ^ 2) := by positivity
      have hgx : g x = ENNReal.ofReal ((|x| ^ k * Real.exp (-x ^ 2)) ^ 2) := by
        dsimp only [g]
        rw [Real.eNorm_of_nonneg hnn,
          show ENNReal.ofReal (|x| ^ k * Real.exp (-x ^ 2)) ^ (2 : ℝ) =
            ENNReal.ofReal (|x| ^ k * Real.exp (-x ^ 2)) ^ (2 : ℕ) from by
              exact_mod_cast ENNReal.rpow_natCast _ 2,
          ← ENNReal.ofReal_pow hnn 2]
      rw [hgx, Real.eNorm_of_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : (|x| ^ k * Real.exp (-x ^ 2)) ^ 2 =
          |x| ^ (2 * k : ℝ) * Real.exp (-2 * x ^ 2) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul,
          show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        ring_nf
      exact hmul.le
    have hvol_eq : ∫⁻ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
          ‖|p 0| ^ k * Real.exp (-(p 0) ^ 2)‖ₑ ^ (2 : ℝ) ∂volume =
        (∫⁻ x : ℝ, g x ∂volume) * volume (Ioo (-1 : ℝ) 1) := by
      let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
      have hpre2 : (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
          e ⁻¹' (Set.univ ×ˢ Ioo (-1 : ℝ) 1) := by
        ext p; simp [e, mem_channelStrip_iff]
      rw [hpre2]
      have hemb := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun q : ℝ × ℝ ↦ g q.1) (Set.univ ×ˢ Ioo (-1 : ℝ) 1)
      have hlhs : (fun p : EuclideanSpace ℝ (Fin 2) ↦
            ‖|p 0| ^ k * Real.exp (-(p 0) ^ 2)‖ₑ ^ (2 : ℝ)) =
          fun p ↦ g (e p).1 := rfl
      have hg_meas : Measurable g :=
        ((continuous_abs.pow k).mul
          (Real.continuous_exp.comp (continuous_pow 2).neg)).measurable.eNorm.pow_const (2 : ℝ)
      rw [hlhs, hemb, MeasureTheory.setLIntegral_prod (fun q : ℝ × ℝ ↦ g q.1)
        (hg_meas.comp measurable_fst).aemeasurable]
      simp [lintegral_const, MeasureTheory.lintegral_mul_const _ hg_meas]
    have hv : volume (Ioo (-1 : ℝ) 1) < (∞ : ℝ≥0∞) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    rw [hvol_eq]
    exact (ENNReal.mul_lt_top hg_int hv).ne
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hfin

private theorem exists_channelGaussianArchH2 :
    ∃ u : Wkp volume channelStrip 2 2,
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict channelStrip] channelGaussianArch := by
  refine Wkp.exists_value_ae_eq_of_contDiffOn 2
    (contDiff_channelGaussianArch.contDiffOn.of_le (le_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ⊤))
    fun i hi ↦ ?_
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  let ψ : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞ω) φ := Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  have hψ : ContDiff ℝ (⊤ : ℕ∞ω) ψ := (contDiff_const.sub (contDiff_id.pow 2)).pow 2
  have hφ_bd (j : ℕ) (hj : j ≤ 2) (x : ℝ) :
      ‖iteratedDeriv j φ x‖ ≤ 4 * (1 + |x| + |x| ^ 2) * Real.exp (-x ^ 2) := by
    have h1 : deriv φ x = -2 * x * Real.exp (-x ^ 2) := by
      have hd : HasDerivAt φ (Real.exp (-x ^ 2) * (-(2 * x ^ 1))) x :=
        (Real.hasDerivAt_exp _).comp x ((hasDerivAt_pow 2 x).neg)
      rw [hd.deriv]; ring
    have h2 : deriv (deriv φ) x = (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
      have hfn : deriv φ = fun t ↦ -2 * t * Real.exp (-t ^ 2) := funext fun t ↦ by
        have hd : HasDerivAt φ (Real.exp (-t ^ 2) * (-(2 * t ^ 1))) t :=
          (Real.hasDerivAt_exp _).comp t ((hasDerivAt_pow 2 t).neg)
        rw [hd.deriv]; ring
      rw [hfn]
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.exp (-t ^ 2))
          ((-2 * 1) * Real.exp (-x ^ 2) +
            (-2 * x) * (Real.exp (-x ^ 2) * (-(2 * x ^ 1)))) x :=
        ((hasDerivAt_id x).const_mul (-2)).mul
          ((Real.hasDerivAt_exp _).comp x ((hasDerivAt_pow 2 x).neg))
      rw [hd.deriv]; ring
    interval_cases j
    · rw [iteratedDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-x ^ 2), abs_nonneg x, sq_nonneg |x|]
    · rw [iteratedDeriv_one, h1, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.exp_pos (-x ^ 2), abs_nonneg x, sq_nonneg |x|]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, h2, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      have habs : |4 * x ^ 2 - 2| ≤ 4 * (1 + |x| + |x| ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [abs_nonneg x, sq_abs x]
      exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := archY_bound
  have hproj_norm (j : Fin 2) : ‖(EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le v j
  let C : ℝ := (2 ^ i : ℝ) * (4 * Mψ)
  have hC_bd (p : EuclideanSpace ℝ (Fin 2))
      (hp : p ∈ (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :
      ‖iteratedFDeriv ℝ i channelGaussianArch p‖ ≤
        C * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2) := by
    have hprod : channelGaussianArch = (fun q ↦ φ (EuclideanSpace.proj (0 : Fin 2) q) *
        ψ (EuclideanSpace.proj (1 : Fin 2) q)) := rfl
    rw [hprod]
    have hp0_cd : ContDiff ℝ (⊤ : ℕ∞ω) (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1_cd : ContDiff ℝ (⊤ : ℕ∞ω) (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hle := norm_iteratedFDeriv_mul_le (n := i)
      (hφ.comp hp0_cd) (hψ.comp hp1_cd) p (show (i : ℕ∞ω) ≤ (⊤ : ℕ∞ω) by simp)
    refine hle.trans ?_
    have hterm (k : ℕ) (hk : k ∈ Finset.range (i + 1)) :
        (i.choose k : ℝ) *
          ‖iteratedFDeriv ℝ k (fun q ↦ φ (EuclideanSpace.proj (0 : Fin 2) q)) p‖ *
          ‖iteratedFDeriv ℝ (i - k) (fun q ↦ ψ (EuclideanSpace.proj (1 : Fin 2) q)) p‖ ≤
        (i.choose k : ℝ) * (4 * Mψ * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2)) := by
      have hk_le : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h1 : ‖iteratedFDeriv ℝ k (fun q ↦ φ (EuclideanSpace.proj (0 : Fin 2) q)) p‖ ≤
          4 * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2) := by
        have hcomp := (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).iteratedFDeriv_comp_right
          hφ p (show (k : ℕ∞ω) ≤ (⊤ : ℕ∞ω) by simp)
        change ‖iteratedFDeriv ℝ k (φ ∘
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p‖ ≤ _
        rw [hcomp]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (hproj_norm 0))).trans
          (hφ_bd k (hk_le.trans hi) (p 0))
      have h2 :
          ‖iteratedFDeriv ℝ (i - k) (fun q ↦ ψ (EuclideanSpace.proj (1 : Fin 2) q)) p‖ ≤
          Mψ := by
        have hcomp := (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).iteratedFDeriv_comp_right
          hψ p (show ((i - k : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞ω) by simp)
        change ‖iteratedFDeriv ℝ (i - k) (ψ ∘
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p‖ ≤ _
        rw [hcomp]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        rw [SetLike.mem_coe, mem_channelStrip_iff] at hp
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (hproj_norm 1))).trans
          (hMψ (i - k) (by omega) (p 1) hp)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ (4 * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2)) * Mψ :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 4 * Mψ * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2) := by ring
    calc ∑ k ∈ Finset.range (i + 1), _
        ≤ ∑ k ∈ Finset.range (i + 1),
            (i.choose k : ℝ) * (4 * Mψ * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = C * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast; dsimp only [C]; ring
  have hdom : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
      C * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2)) 2
      (volume.restrict (channelStrip : Set _)) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        C * (1 + |p 0| + |p 0| ^ 2) * Real.exp (-(p 0) ^ 2)) =
        fun p ↦ C * ((|p 0| ^ 0 * Real.exp (-(p 0) ^ 2) + |p 0| ^ 1 * Real.exp (-(p 0) ^ 2)) +
          |p 0| ^ 2 * Real.exp (-(p 0) ^ 2)) := by
      ext p; simp only [pow_zero, one_mul, pow_one]; ring
    rw [heq]
    exact (((memLp_poly_exp_channelStrip 0).add (memLp_poly_exp_channelStrip 1)).add
      (memLp_poly_exp_channelStrip 2)).const_mul C
  refine hdom.mono
    ((contDiff_channelGaussianArch.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_channelStrip] with p hp
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC_bd p hp

/-- Explicit nonzero global witness `channelGaussianArchH2 ∈ H^2(S)`. -/
def channelGaussianArchH2 : Wkp volume channelStrip 2 2 := exists_channelGaussianArchH2.choose

theorem value_channelGaussianArchH2_ae :
    (Wkp.value 2 channelGaussianArchH2 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] channelGaussianArch :=
  exists_channelGaussianArchH2.choose_spec

/-- `channelGaussianArchH2` is nonzero in `H^2(S)`. -/
theorem channelGaussianArchH2_ne_zero : channelGaussianArchH2 ≠ 0 := by
  intro h0
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hBsub : B ⊆ (channelStrip : Set _) := by
    intro p hp
    have hd : ‖p‖ < 1 / 2 := by simpa [B, dist_eq_norm] using hp
    have h1 := abs_lt.1 ((PiLp.norm_apply_le p (1 : Fin 2)).trans_lt hd)
    rw [SetLike.mem_coe, mem_channelStrip_iff]
    exact ⟨by linarith, by linarith⟩
  have hpos : volume B ≠ 0 := (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  have : NeZero (volume.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hz : (Wkp.value 2 channelGaussianArchH2 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] 0 := by
    rw [h0, ← Wkp.valueL_apply 2 0, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  obtain ⟨p, hpB, hp0⟩ := ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae_restrict_of_subset hBsub
      (value_channelGaussianArchH2_ae.symm.trans hz))).exists
  have h1 : |p 1| < 1 / 2 :=
    (PiLp.norm_apply_le p (1 : Fin 2)).trans_lt (by simpa [B, dist_eq_norm] using hpB)
  have hsq : (p 1) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1)]
  have hgpos : 0 < channelGaussianArch p := by
    unfold channelGaussianArch; exact mul_pos (Real.exp_pos _) (by positivity)
  have hp0' : channelGaussianArch p = 0 := hp0
  linarith

end Witnesses

end TauCeti.PDE.ChannelStokes
