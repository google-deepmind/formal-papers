/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.Homogeneous.Basic
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.Sobolev.D1p0.Dilation
public import TauCeti.Analysis.Sobolev.D1p0.Translation
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Subrepresentation
import PaperLib.MeasureTheory.Function.LorentzEmbedding
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.BoundedVariation.Approximation
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Sobolev–Lorentz Embeddings and Completeness for Homogeneous BV Spaces

This file develops the critical Sobolev–Lorentz embeddings for `BoundedVariation.DotBV` and
`TauCeti.BV`, completeness of `BoundedVariation.DotBV`, and the isometric embedding of
`TauCeti.D1p0` (`p = 1`) into `BoundedVariation.DotBV`:

1. **Critical BV Sobolev exponent** (`BoundedVariation.dotBVSobolevExp`): `1* = d / (d - 1)` for
   `d : ℕ`, satisfying `1 < 1* < ∞` and `ENNReal.HolderConjugate (1*) d` for `2 ≤ d`.
2. **Sharp Lorentz–Sobolev and $L^\infty$ embeddings for `DotBV`**:
   - For `dim E ≥ 2`: `BoundedVariation.eLorentzNorm_oneStar_one_le_totalVariationOn`,
     `BoundedVariation.DotBV.eLorentzNorm_oneStar_le`, and `BoundedVariation.DotBV.toLp`.
   - For `dim E = 1`: `Real.eLpNorm_top_le_half_totalVariationOn`,
     `BoundedVariation.eLpNorm_top_le_half_totalVariationOn`, and `BoundedVariation.DotBV.toLpTop`.
3. **Completeness of `DotBV μ`**: `BoundedVariation.DotBV.instCompleteSpace` on every nontrivial
   finite-dimensional real inner product space `E`.
4. **Sobolev–Lorentz embeddings on bounded Lipschitz and bounded convex domains**:
   `BoundedVariation.exists_eLorentzNorm_oneStar_one_le_bv_of_isLipschitzDomainWith`,
   `BoundedVariation.exists_eLorentzNorm_oneStar_one_le_bv_of_isBoundedLipschitzDomain`,
   `BoundedVariation.exists_eLorentzNorm_oneStar_q_le_bv_of_isBoundedLipschitzDomain`,
   `BoundedVariation.exists_eLorentzNorm_oneStar_one_le_bv_of_convex`, and
   `BoundedVariation.exists_eLorentzNorm_oneStar_q_le_bv_unitOpenCube_translate`.
5. **Isometric embedding `D^{1,1}_0(E, μ) ↪ DotBV(E, μ)`**: `TauCeti.D1p0.toDotBVₗᵢ`, intertwining
   test functions, dilations, and translations
   (`BoundedVariation.exists_nonzero_d1p0_toDotBV_euclideanTwo`).

## Main declarations

* `BoundedVariation.dotBVSobolevExp`, `BoundedVariation.dotBVSobolevSharpConst`,
  `BoundedVariation.eLorentzNorm_oneStar_one_le_totalVariationOn`, `BoundedVariation.DotBV.toLp`,
  `BoundedVariation.DotBV.toLp_injective`.
* `Real.eLpNorm_top_le_half_totalVariationOn`,
  `BoundedVariation.eLpNorm_top_le_half_totalVariationOn`,
  `BoundedVariation.DotBV.toLpTop`, `BoundedVariation.DotBV.toLpTop_injective`.
* `BoundedVariation.DotBV.instCompleteSpace`.
* `BoundedVariation.exists_eLorentzNorm_oneStar_one_le_bv_of_isLipschitzDomainWith`,
  `BoundedVariation.exists_eLorentzNorm_oneStar_one_le_bv_of_isBoundedLipschitzDomain`,
  `BoundedVariation.exists_eLorentzNorm_oneStar_q_le_bv_of_isBoundedLipschitzDomain`,
  `BoundedVariation.exists_eLorentzNorm_oneStar_one_le_bv_of_convex`,
  `BoundedVariation.exists_eLorentzNorm_oneStar_q_le_bv_unitOpenCube_translate`.
* `TauCeti.D1p0.toDotBVₗᵢ`, `TauCeti.coeFn_toDotBVₗᵢ`,
  `TauCeti.toDotBVₗᵢ_ofTestFunctionₗ`, `TauCeti.toDotBVₗᵢ_dilate`,
  `TauCeti.toDotBVₗᵢ_translate`, `BoundedVariation.exists_nonzero_d1p0_toDotBV_euclideanTwo`.

## References

* Lin Zhao, *Cocompact imbedding theorem for functions of bounded variation into Lorentz
  spaces*, arXiv:2112.02327 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

namespace BoundedVariation

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology
/-! ### Critical BV Sobolev Exponent -/
section Exponent

/-- The critical BV Sobolev conjugate exponent `1* = d / (d - 1)` in ambient dimension `d`. -/
def dotBVSobolevExp (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1))

/-- Definitional unfolding of `BoundedVariation.dotBVSobolevExp`. -/
theorem dotBVSobolevExp_def (d : ℕ) :
    dotBVSobolevExp d = ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1)) := (rfl)

/-- In dimension `2`, `dotBVSobolevExp 2 = 2`. -/
@[simp] theorem dotBVSobolevExp_two : dotBVSobolevExp 2 = 2 := by
  rw [dotBVSobolevExp_def]; norm_num

private lemma dotBVSobolevExp_real_nonneg (d : ℕ) : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) := by
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd1
  · simp [show d = 0 by omega]
  · simp
  · have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    exact div_nonneg (Nat.cast_nonneg d) (by linarith)

/-- For `2 ≤ d`, the critical BV Sobolev exponent satisfies `1 < dotBVSobolevExp d`. -/
theorem one_lt_dotBVSobolevExp {d : ℕ} (hd : 2 ≤ d) : 1 < dotBVSobolevExp d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) / ((d : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [dotBVSobolevExp_def, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hpos]
  exact (one_lt_div (by linarith)).2 (by linarith)

/-- For `2 ≤ d`, the critical BV Sobolev exponent satisfies `1 ≤ dotBVSobolevExp d`. -/
theorem one_le_dotBVSobolevExp {d : ℕ} (hd : 2 ≤ d) : 1 ≤ dotBVSobolevExp d :=
  (one_lt_dotBVSobolevExp hd).le

/-- For `2 ≤ d`, the critical BV Sobolev exponent is nonzero. -/
theorem dotBVSobolevExp_ne_zero {d : ℕ} (hd : 2 ≤ d) : dotBVSobolevExp d ≠ 0 :=
  (zero_lt_one.trans (one_lt_dotBVSobolevExp hd)).ne'

/-- For every `d : ℕ`, the critical BV Sobolev exponent is finite. -/
theorem dotBVSobolevExp_ne_top (d : ℕ) : dotBVSobolevExp d ≠ (∞ : ℝ≥0∞) :=
  ENNReal.ofReal_ne_top

/-- Real value of `TauCeti.dotBVSobolevExp d`. -/
theorem toReal_dotBVSobolevExp (d : ℕ) :
    (dotBVSobolevExp d).toReal = (d : ℝ) / ((d : ℝ) - 1) :=
  ENNReal.toReal_ofReal (dotBVSobolevExp_real_nonneg d)

/-- For `2 ≤ d`, `(dotBVSobolevExp d)⁻¹ + d⁻¹ = 1`. -/
theorem inv_dotBVSobolevExp_add_inv_eq_one {d : ℕ} (hd : 2 ≤ d) :
    (dotBVSobolevExp d)⁻¹ + (d : ℝ≥0∞)⁻¹ = 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 : (dotBVSobolevExp d)⁻¹ = ENNReal.ofReal (((d : ℝ) - 1) / d) := by
    rw [dotBVSobolevExp_def, ← ENNReal.ofReal_inv_of_pos (div_pos hd_pos hsub_pos), inv_div]
  have h2 : (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (d : ℝ)) := by
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_inv_of_pos hd_pos, one_div]
  rw [h1, h2, ← ENNReal.ofReal_add (div_nonneg hsub_pos.le hd_pos.le) (by positivity)]
  have hsum : ((d : ℝ) - 1) / d + 1 / (d : ℝ) = 1 := by field_simp [hd_pos.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

/-- For `2 ≤ d`, `dotBVSobolevExp d` and `d` are Hölder conjugate exponents in `ℝ≥0∞`. -/
theorem holderConjugate_dotBVSobolevExp {d : ℕ} (hd : 2 ≤ d) :
    (dotBVSobolevExp d).HolderConjugate (d : ℝ≥0∞) :=
  ⟨by simpa only [inv_one] using inv_dotBVSobolevExp_add_inv_eq_one hd⟩
end Exponent
/-! ### Shared Haar-Scaling, Lorentz-Staircase, and `DotBV → Lp` Helpers -/
section Helpers

private lemma volume_eq_inv_smul_haar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    (volume : Measure E) = (Measure.addHaarScalarFactor μ volume)⁻¹ • μ := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  change (volume : Measure E) = c⁻¹ • μ
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma locallyIntegrable_volume_of_haar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : LocallyIntegrable u μ) :
    LocallyIntegrable u volume := by
  rw [volume_eq_inv_smul_haar μ, ← Measure.coe_nnreal_smul]
  exact locallyIntegrableOn_univ.mp ((hu.locallyIntegrableOn _).smul_measure ENNReal.coe_ne_top)

private lemma vanishesAtInfinity_volume_of_haar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : VanishesAtInfinity u μ) :
    VanishesAtInfinity u volume := by
  rw [MeasureTheory.vanishesAtInfinity_iff] at hu ⊢
  intro M hM; rw [volume_eq_inv_smul_haar μ, Measure.coe_nnreal_smul_apply]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hu M hM)

private lemma eLorentzNorm_oneStar_le_one_of_one_le {α : Type*} [MeasurableSpace α]
    (u : α → ℝ) {d : ℕ} (hd : 2 ≤ d) {q : ℝ≥0∞} (hq : 1 ≤ q) (ν : Measure α) :
    eLorentzNorm u (dotBVSobolevExp d) q ν ≤ eLorentzNorm u (dotBVSobolevExp d) 1 ν := by
  have hp0 := dotBVSobolevExp_ne_zero hd
  have hptop := dotBVSobolevExp_ne_top d
  have hle := eLorentzNorm_le_of_exponent_le u hp0 hptop one_ne_zero hq ν
  have hpow_le : ENNReal.ofReal (((1 : ℝ≥0∞).toReal / (dotBVSobolevExp d).toReal) ^
      (((1 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    have hbase_le : (1 : ℝ≥0∞).toReal / (dotBVSobolevExp d).toReal ≤ 1 := by
      rw [ENNReal.toReal_one, div_le_one (ENNReal.toReal_pos hp0 hptop)]
      simpa using ENNReal.toReal_mono hptop (one_le_dotBVSobolevExp hd)
    have hexp_nonneg : 0 ≤ ((1 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal := by
      rw [inv_one, ENNReal.toReal_one, sub_nonneg]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hq)
    exact Real.rpow_le_one (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hbase_le
      hexp_nonneg
  calc eLorentzNorm u (dotBVSobolevExp d) q ν
      ≤ ENNReal.ofReal (((1 : ℝ≥0∞).toReal / (dotBVSobolevExp d).toReal) ^
          (((1 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal)) *
          eLorentzNorm u (dotBVSobolevExp d) 1 ν := hle
    _ ≤ 1 * eLorentzNorm u (dotBVSobolevExp d) 1 ν := mul_le_mul_left hpow_le _
    _ = eLorentzNorm u (dotBVSobolevExp d) 1 ν := one_mul _

private def mkDotBVToLpCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hmem : ∀ u : DotBV μ, MemLp (u : E → ℝ) p μ) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u : DotBV μ, eLpNorm (u : E → ℝ) p μ ≤ ENNReal.ofReal C * ‖u‖ₑ) :
    DotBV μ →L[ℝ] Lp ℝ p μ :=
  ({ toFun := fun u ↦ (hmem u).toLp u
     map_add' := fun u v ↦ Lp.ext <| by
       filter_upwards [(hmem (u + v)).coeFn_toLp,
         Lp.coeFn_add ((hmem u).toLp u) ((hmem v).toLp v),
         (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, DotBV.coeFn_add u v] with x h1 h2 h3 h4 h5
       rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
     map_smul' := fun c u ↦ Lp.ext <| by
       filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp u),
         (hmem u).coeFn_toLp, DotBV.coeFn_smul c u] with x h1 h2 h3 h4
       simp only [RingHom.id_apply] at h2 ⊢
       rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] } :
    DotBV μ →ₗ[ℝ] Lp ℝ p μ).mkContinuous C fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (norm_nonneg u)) ?_
      rw [ENNReal.ofReal_mul hC, _root_.ofReal_norm]
      exact hbdd u
end Helpers
/-! ### Sharp Lorentz–Sobolev Embedding for `dim E ≥ 2` -/
section SharpDimGeTwo

section SharpConst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
/-- Sharp constant `((d - 1) * μ.real (ball 0 1) ^ (1 / d))⁻¹` for the homogeneous BV embedding
`DotBV(E, μ) ↪ L^{1*, 1}(E, μ)` in dimension `d = finrank ℝ E ≥ 2`. -/
def dotBVSobolevSharpConst (μ : Measure E) : ℝ≥0∞ :=
  ENNReal.ofReal
    (((Module.finrank ℝ E : ℝ) - 1) * μ.real (Metric.ball 0 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))⁻¹

/-- Definitional unfolding of `BoundedVariation.dotBVSobolevSharpConst`. -/
theorem dotBVSobolevSharpConst_def (μ : Measure E) :
    dotBVSobolevSharpConst μ =
      ENNReal.ofReal
        (((Module.finrank ℝ E : ℝ) - 1) *
          μ.real (Metric.ball 0 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))⁻¹ := (rfl)

/-- For `2 ≤ finrank ℝ E` and an additive Haar measure `μ`, `dotBVSobolevSharpConst μ` is
strictly positive. -/
theorem dotBVSobolevSharpConst_pos [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Module.finrank ℝ E) : 0 < dotBVSobolevSharpConst μ := by
  have hd2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hball : 0 < μ.real (Metric.ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  rw [dotBVSobolevSharpConst_def, ENNReal.ofReal_pos]
  exact inv_pos.2 (mul_pos (by linarith) (Real.rpow_pos_of_pos hball _))

/-- For every measure `μ`, `dotBVSobolevSharpConst μ < ∞`. -/
theorem dotBVSobolevSharpConst_lt_top (μ : Measure E) :
    dotBVSobolevSharpConst μ < (∞ : ℝ≥0∞) :=
  ENNReal.ofReal_lt_top
end SharpConst
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
private lemma totalVariationOn_smul_measure (c : ℝ≥0) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    totalVariationOn (c • μ) Ω u = (c : ℝ≥0∞) * totalVariationOn μ Ω u := by
  rw [totalVariationOn_def, totalVariationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]

private lemma eLorentzNorm_smul_measure_one {α F : Type*} [MeasurableSpace α] [ENorm F]
    (f : α → F) {q : ℝ} (hq : 0 < q) (c : ℝ≥0) (μ : Measure α) :
    eLorentzNorm f (ENNReal.ofReal q) 1 (c • μ) =
      (c : ℝ≥0∞) ^ q⁻¹ * eLorentzNorm f (ENNReal.ofReal q) 1 μ := by
  have hl := eLorentzNorm_rpow_eq_lintegral_meas_lt f hq one_pos (c • μ)
  have hr := eLorentzNorm_rpow_eq_lintegral_meas_lt f hq one_pos μ
  rw [ENNReal.rpow_one, ENNReal.ofReal_one] at hl hr
  rw [hl, hr, mul_left_comm, ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le) ENNReal.coe_ne_top)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Measure.coe_nnreal_smul_apply, one_div,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), mul_left_comm]

private lemma eLorentzNorm_oneStar_one_le_totalVariationOn_volume [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {u : E → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hu_van : VanishesAtInfinity u volume) :
    eLorentzNorm u (dotBVSobolevExp (Module.finrank ℝ E)) 1 volume ≤
      dotBVSobolevSharpConst (volume : Measure E) * totalVariationOn volume ⊤ u := by
  set d := Module.finrank ℝ E
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set q : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  have hq : 0 < q := div_pos hd_pos hd_sub_pos
  have h1q : (1 : ℝ) / q = 1 - (d : ℝ)⁻¹ := by
    dsimp only [q]; field_simp [hd_pos.ne', hd_sub_pos.ne']
  have h_layer : eLorentzNorm u (dotBVSobolevExp d) 1 volume =
      ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹) := by
    have h1 := eLorentzNorm_rpow_eq_lintegral_meas_lt u hq one_pos (volume : Measure E)
    rw [ENNReal.rpow_one, ENNReal.ofReal_one] at h1
    rw [dotBVSobolevExp_def, h1]; congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hset : {y | ENNReal.ofReal t < ‖u y‖ₑ} = {y | t < |u y|} := by
      ext y; simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
    rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hset, h1q]
  set C₀ : ℝ := (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1) ^ (d : ℝ)⁻¹
  have hC₀_pos : 0 < C₀ :=
    mul_pos hd_pos (Real.rpow_pos_of_pos (Metric.measureReal_ball_pos volume 0 one_pos) _)
  have h_isop : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal C₀ * volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹) ≤
        perimeter volume ⊤ {y | t < |u y|} := fun t ht ↦ by
    set s : Set E := {y | t < |u y|}
    have hs_meas : NullMeasurableSet s volume := nullMeasurableSet_lt aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable hu_loc.aestronglyMeasurable.aemeasurable)
    have hs_fin : volume s ≠ (∞ : ℝ≥0∞) := (vanishesAtInfinity_iff_real.mp hu_van t ht).ne
    rcases eq_or_ne (volume s) 0 with hs0 | hs0
    · rw [hs0, ENNReal.zero_rpow_of_pos (sub_pos.2 (inv_lt_one_iff₀.2 (Or.inr (by linarith)))),
        mul_zero]
      exact zero_le
    · have h := hs_meas.ofReal_mul_volume_real_rpow_mul_le_perimeter hs_fin hs0
      rwa [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
        (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))), ofReal_measureReal hs_fin] at h
  have hu_abs_loc : LocallyIntegrable (fun x ↦ |u x|) volume :=
    locallyIntegrableOn_univ.mp ((hu_loc.locallyIntegrableOn _).comp_lipschitz
      (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ)))
  have h_coarea :
      ENNReal.ofReal C₀ * ∫⁻ t in Ioi (0 : ℝ), volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹) ≤
        totalVariationOn volume ⊤ u := by
    calc ENNReal.ofReal C₀ * ∫⁻ t in Ioi (0 : ℝ), volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹)
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal C₀ * volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), perimeter volume ⊤ {y | t < |u y|} :=
          setLIntegral_mono' measurableSet_Ioi h_isop
      _ ≤ ∫⁻ t : ℝ, perimeter volume ⊤ {y | t < |u y|} := setLIntegral_le_lintegral _ _
      _ = totalVariationOn volume ⊤ (fun x ↦ |u x|) :=
          (totalVariationOn_eq_lintegral_perimeter (hu_abs_loc.locallyIntegrableOn ⊤)).symm
      _ ≤ totalVariationOn volume ⊤ u := by
          simpa only [Function.comp_def, Real.norm_eq_abs, ENNReal.coe_one, one_mul] using
            totalVariationOn_comp_lipschitz_le (hu_loc.locallyIntegrableOn ⊤)
              (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))
  have hconst_eq : ENNReal.ofReal q * (ENNReal.ofReal C₀)⁻¹ =
      dotBVSobolevSharpConst (volume : Measure E) := by
    rw [dotBVSobolevSharpConst_def, ← ENNReal.ofReal_inv_of_pos hC₀_pos,
      ← ENNReal.ofReal_mul hq.le]
    congr 1; dsimp only [q, C₀, d]
    have hball_ne : ((volume : Measure E).real (Metric.ball 0 1) ^ (Module.finrank ℝ E : ℝ)⁻¹) ≠
        0 := (Real.rpow_pos_of_pos (Metric.measureReal_ball_pos volume 0 one_pos) _).ne'
    have h1 : (Module.finrank ℝ E : ℝ) ≠ 0 := hd_pos.ne'
    have h2 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := hd_sub_pos.ne'
    field_simp [h1, h2, hball_ne]
  rw [h_layer, ← hconst_eq, mul_assoc]
  refine mul_le_mul_right ?_ _
  calc ∫⁻ t in Ioi (0 : ℝ), volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹)
      = (ENNReal.ofReal C₀)⁻¹ *
          (ENNReal.ofReal C₀ * ∫⁻ t in Ioi (0 : ℝ), volume {y | t < |u y|} ^ (1 - (d : ℝ)⁻¹)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hC₀_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal C₀)⁻¹ * totalVariationOn volume ⊤ u := mul_le_mul_right h_coarea _

/-- **Critical Lorentz–Sobolev inequality for homogeneous BV functions (`dim E ≥ 2`).**
For any additive Haar measure `μ` on a finite-dimensional real inner product space `E` of dimension
`d ≥ 2`, every locally integrable function `u` vanishing at infinity satisfies
`eLorentzNorm u (dotBVSobolevExp d) 1 μ ≤ dotBVSobolevSharpConst μ * totalVariationOn μ ⊤ u`. -/
theorem eLorentzNorm_oneStar_one_le_totalVariationOn [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Module.finrank ℝ E) {u : E → ℝ}
    (hu_loc : LocallyIntegrable u μ) (hu_van : VanishesAtInfinity u μ) :
    eLorentzNorm u (dotBVSobolevExp (Module.finrank ℝ E)) 1 μ ≤
      dotBVSobolevSharpConst μ * totalVariationOn μ ⊤ u := by
  set d := Module.finrank ℝ E
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : (0 : ℝ) < (d : ℝ) / ((d : ℝ) - 1) := div_pos (by linarith) (by linarith)
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hμ : μ = c • (volume : Measure E) := Measure.isAddLeftInvariant_eq_smul μ volume
  have hvol := eLorentzNorm_oneStar_one_le_totalVariationOn_volume hd
    (locallyIntegrable_volume_of_haar hu_loc) (vanishesAtInfinity_volume_of_haar hu_van)
  have h_lhs : eLorentzNorm u (dotBVSobolevExp d) 1 μ =
      (c : ℝ≥0∞) ^ (1 - (d : ℝ)⁻¹) * eLorentzNorm u (dotBVSobolevExp d) 1 volume := by
    have h1 : ((d : ℝ) / ((d : ℝ) - 1))⁻¹ = 1 - (d : ℝ)⁻¹ := by
      field_simp [(by linarith : (d : ℝ) ≠ 0), (by linarith : (d : ℝ) - 1 ≠ 0)]
    rw [hμ, dotBVSobolevExp_def, eLorentzNorm_smul_measure_one u hq c volume, h1]
  have h_const : dotBVSobolevSharpConst μ =
      (c : ℝ≥0∞) ^ (-(d : ℝ)⁻¹) * dotBVSobolevSharpConst (volume : Measure E) := by
    have hball : μ.real (Metric.ball 0 1) =
        (c : ℝ) * (volume : Measure E).real (Metric.ball 0 1) := by
      rw [hμ, measureReal_nnreal_smul_apply]
    rw [dotBVSobolevSharpConst_def, dotBVSobolevSharpConst_def, hball,
      Real.mul_rpow NNReal.zero_le_coe measureReal_nonneg,
      show ((d : ℝ) - 1) * ((c : ℝ) ^ (d : ℝ)⁻¹ *
          (volume : Measure E).real (Metric.ball 0 1) ^ (d : ℝ)⁻¹) =
        (c : ℝ) ^ (d : ℝ)⁻¹ * (((d : ℝ) - 1) *
          (volume : Measure E).real (Metric.ball 0 1) ^ (d : ℝ)⁻¹) by ring,
      mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg NNReal.zero_le_coe _)),
      ← Real.rpow_neg NNReal.zero_le_coe,
      ← ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.2 hc_pos), ENNReal.ofReal_coe_nnreal]
  have h_tv : totalVariationOn μ ⊤ u = (c : ℝ≥0∞) * totalVariationOn volume ⊤ u := by
    rw [hμ, totalVariationOn_smul_measure]
  have h_exp : (c : ℝ≥0∞) ^ (-(d : ℝ)⁻¹) * (c : ℝ≥0∞) = (c : ℝ≥0∞) ^ (1 - (d : ℝ)⁻¹) := by
    conv_lhs => rhs; rw [← ENNReal.rpow_one (c : ℝ≥0∞)]
    rw [← ENNReal.rpow_add _ _ (ENNReal.coe_ne_zero.2 hc_pos.ne') ENNReal.coe_ne_top,
      neg_add_eq_sub]
  rw [h_lhs, h_const, h_tv]
  calc (c : ℝ≥0∞) ^ (1 - (d : ℝ)⁻¹) * eLorentzNorm u (dotBVSobolevExp d) 1 volume
      ≤ (c : ℝ≥0∞) ^ (1 - (d : ℝ)⁻¹) *
          (dotBVSobolevSharpConst (volume : Measure E) * totalVariationOn volume ⊤ u) :=
        mul_le_mul_right hvol _
    _ = ((c : ℝ≥0∞) ^ (-(d : ℝ)⁻¹) * (c : ℝ≥0∞)) *
          (dotBVSobolevSharpConst (volume : Measure E) * totalVariationOn volume ⊤ u) := by
        rw [h_exp]
    _ = (c : ℝ≥0∞) ^ (-(d : ℝ)⁻¹) * dotBVSobolevSharpConst (volume : Measure E) *
          ((c : ℝ≥0∞) * totalVariationOn volume ⊤ u) := by ring
namespace DotBV

variable [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]
/-- Every element of `DotBV μ` in dimension `d ≥ 2` satisfies the critical `L^{1*, 1}` Lorentz
bound `eLorentzNorm u (dotBVSobolevExp d) 1 μ ≤ dotBVSobolevSharpConst μ * ‖u‖ₑ`. -/
theorem eLorentzNorm_oneStar_one_le (hd : 2 ≤ Module.finrank ℝ E) (u : DotBV μ) :
    eLorentzNorm (u : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) 1 μ ≤
      dotBVSobolevSharpConst μ * ‖u‖ₑ :=
  (eLorentzNorm_oneStar_one_le_totalVariationOn hd u.locallyIntegrable
    u.vanishesAtInfinity).trans_eq (by rw [← ofReal_norm u, _root_.ofReal_norm])

/-- Every element of `DotBV μ` in dimension `d ≥ 2` belongs to `L^{1*, 1}(E, μ)`. -/
theorem memLorentz_oneStar_one (hd : 2 ≤ Module.finrank ℝ E) (u : DotBV μ) :
    MemLorentz (u : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) 1 μ :=
  memLorentz_iff.2 ⟨u.locallyIntegrable.aestronglyMeasurable,
    (eLorentzNorm_oneStar_one_le hd u).trans_lt
      (ENNReal.mul_lt_top (dotBVSobolevSharpConst_lt_top μ) eNorm_lt_top)⟩

/-- Every element of `DotBV μ` in dimension `d ≥ 2` satisfies the `L^{1*, q}` Lorentz bound
for all `1 ≤ q ≤ ∞`. -/
theorem eLorentzNorm_oneStar_le (hd : 2 ≤ Module.finrank ℝ E) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (u : DotBV μ) :
    eLorentzNorm (u : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) q μ ≤
      dotBVSobolevSharpConst μ * ‖u‖ₑ :=
  (eLorentzNorm_oneStar_le_one_of_one_le (u : E → ℝ) hd hq μ).trans
    (eLorentzNorm_oneStar_one_le hd u)

/-- Every element of `DotBV μ` in dimension `d ≥ 2` belongs to `L^{1*, q}(E, μ)` for all
`1 ≤ q ≤ ∞`. -/
theorem memLorentz_oneStar (hd : 2 ≤ Module.finrank ℝ E) {q : ℝ≥0∞} (hq : 1 ≤ q) (u : DotBV μ) :
    MemLorentz (u : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) q μ :=
  (memLorentz_oneStar_one hd u).mono_exponent (dotBVSobolevExp_ne_zero hd)
    (dotBVSobolevExp_ne_top _) one_ne_zero hq

/-- Every element of `DotBV μ` in dimension `d ≥ 2` satisfies the critical `L^{1*}` bound
`eLpNorm u (dotBVSobolevExp d) μ ≤ dotBVSobolevSharpConst μ * ‖u‖ₑ`. -/
theorem eLpNorm_oneStar_le (hd : 2 ≤ Module.finrank ℝ E) (u : DotBV μ) :
    eLpNorm (u : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) μ ≤
      dotBVSobolevSharpConst μ * ‖u‖ₑ := by
  rw [← eLorentzNorm_same_eq_eLpNorm u.locallyIntegrable.aestronglyMeasurable]
  exact eLorentzNorm_oneStar_le hd (one_le_dotBVSobolevExp hd) u

/-- Every element of `DotBV μ` in dimension `d ≥ 2` belongs to `L^{1*}(E, μ)`. -/
theorem memLp_oneStar (hd : 2 ≤ Module.finrank ℝ E) (u : DotBV μ) :
    MemLp (u : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) μ :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans (one_lt_dotBVSobolevExp hd))).2
    ((eLpNorm_oneStar_le hd u).trans_lt
      (ENNReal.mul_lt_top (dotBVSobolevSharpConst_lt_top μ) eNorm_lt_top))

/-- Continuous linear embedding `DotBV μ →L[ℝ] Lp ℝ (dotBVSobolevExp (finrank ℝ E)) μ`
for `2 ≤ finrank ℝ E`. -/
def toLp (hd : 2 ≤ Module.finrank ℝ E) :
    let _ := Fact.mk (one_le_dotBVSobolevExp hd)
    DotBV μ →L[ℝ] Lp ℝ (dotBVSobolevExp (Module.finrank ℝ E)) μ :=
  let _ := Fact.mk (one_le_dotBVSobolevExp hd)
  mkDotBVToLpCLM (memLp_oneStar hd) ENNReal.toReal_nonneg fun u ↦ by
    rw [ENNReal.ofReal_toReal (dotBVSobolevSharpConst_lt_top μ).ne]
    exact eLpNorm_oneStar_le hd u

/-- `DotBV.toLp` preserves the underlying function almost everywhere. -/
theorem coeFn_toLp (hd : 2 ≤ Module.finrank ℝ E) (u : DotBV μ) :
    (toLp (μ := μ) hd u : E → ℝ) =ᵐ[μ] u :=
  (memLp_oneStar hd u).coeFn_toLp

/-- Quantitative operator bound for `DotBV.toLp`. -/
theorem norm_toLp_le (hd : 2 ≤ Module.finrank ℝ E) (u : DotBV μ) :
    ‖toLp (μ := μ) hd u‖ ≤ (dotBVSobolevSharpConst μ).toReal * ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_toLp hd u)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (dotBVSobolevSharpConst_lt_top μ).ne, _root_.ofReal_norm]
  exact eLpNorm_oneStar_le hd u

/-- `DotBV.toLp` is injective. -/
theorem toLp_injective (hd : 2 ≤ Module.finrank ℝ E) :
    Function.Injective (toLp (μ := μ) hd) := by
  let _ := Fact.mk (one_le_dotBVSobolevExp hd)
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ext ?_
  have h0 : (toLp (μ := μ) hd u : E → ℝ) =ᵐ[μ] 0 := hu ▸ Lp.coeFn_zero _ _ _
  exact (coeFn_toLp hd u).symm.trans (h0.trans coeFn_zero.symm)
end DotBV
end SharpDimGeTwo
end BoundedVariation
namespace Real

open BoundedVariation Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
/-- **Sharp one-dimensional homogeneous BV embedding into `L^∞(ℝ)`.** Every locally integrable
function `u : ℝ → ℝ` vanishing at infinity with respect to Lebesgue measure satisfies
`eLpNorm u ∞ volume ≤ ENNReal.ofReal (1 / 2) * totalVariationOn volume ⊤ u`. -/
theorem eLpNorm_top_le_half_totalVariationOn {u : ℝ → ℝ}
    (hu_loc : LocallyIntegrable u volume) (hu_van : VanishesAtInfinity u volume) :
    eLpNorm u ∞ volume ≤ ENNReal.ofReal (1 / 2) * totalVariationOn volume ⊤ u := by
  by_cases htv : totalVariationOn volume ⊤ u = (∞ : ℝ≥0∞)
  · rw [htv, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne']; exact le_top
  set V : ℝ := (totalVariationOn volume ⊤ u).toReal
  have hV_eq : ENNReal.ofReal V = totalVariationOn volume ⊤ u := ENNReal.ofReal_toReal htv
  let L : Set ℝ := {x | Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖u y - u x‖) (𝓝[>] 0) (𝓝 0)}
  have hL_ae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ L :=
    IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hu_loc
  have hL_null : (volume : Measure ℝ) Lᶜ = 0 := ae_iff.1 hL_ae
  have hpt : ∀ x ∈ L, ∀ ε : ℝ, 0 < ε → |u x| ≤ ε + V / 2 := fun x hxL ε hε ↦ by
    let S : Set ℝ := {y | ε < |u y|} ∪ Lᶜ
    have hS_fin : (volume : Measure ℝ) S ≠ (∞ : ℝ≥0∞) := by
      refine ((measure_union_le _ _).trans_lt ?_).ne
      rw [hL_null, add_zero]
      exact vanishesAtInfinity_iff_real.mp hu_van ε hε
    obtain ⟨y₁, ⟨hy₁_lt, hy₁S⟩, hy₁L⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
      (by rw [measure_sdiff_eq_top Real.volume_Iio hS_fin]; exact ENNReal.top_ne_zero)
      (ae_restrict_of_ae hL_ae) (s := Iio x \ S)
    obtain ⟨y₂, ⟨hy₂_gt, hy₂S⟩, hy₂L⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
      (by rw [measure_sdiff_eq_top Real.volume_Ioi hS_fin]; exact ENNReal.top_ne_zero)
      (ae_restrict_of_ae hL_ae) (s := Ioi x \ S)
    have hy₁_bd : |u y₁| ≤ ε := not_lt.1 fun h ↦ hy₁S (Or.inl h)
    have hy₂_bd : |u y₂| ≤ ε := not_lt.1 fun h ↦ hy₂S (Or.inl h)
    let pts : Fin 3 → ℝ := ![y₁, x, y₂]
    have hmono : Monotone pts := Fin.monotone_iff_le_succ.2 fun i ↦ by
      fin_cases i
      · exact hy₁_lt.out.le
      · exact hy₂_gt.out.le
    have hvar := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn (Ω := ⊤) (x := pts)
      (hu_loc.locallyIntegrableOn _) hmono (by simp) (v := fun i ↦ u (pts i)) (fun i ↦ by
        fin_cases i
        · exact hy₁L
        · exact hxL
        · exact hy₂L)
    rw [← hV_eq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hvar
    simp only [pts, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two] at hvar
    have hy2_eq : ![y₁, x, y₂] 2 = y₂ := rfl
    rw [hy2_eq] at hvar
    have htri1 : |u x| - |u y₁| ≤ |u x - u y₁| := by linarith [abs_sub_abs_le_abs_sub (u x) (u y₁)]
    have htri2 : |u x| - |u y₂| ≤ |u y₂ - u x| := by
      have := abs_sub_abs_le_abs_sub (u x) (u y₂); rw [abs_sub_comm] at this; linarith
    linarith
  have hle_ae : ∀ᵐ x ∂(volume : Measure ℝ), ‖u x‖ₑ ≤ ENNReal.ofReal (1 / 2 * V) := by
    filter_upwards [hL_ae] with x hxL
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hpt x hxL ε hε])
  rw [eLpNorm_exponent_top hu_loc.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  exact (essSup_le_of_ae_le _ hle_ae).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num), hV_eq])
end Real
namespace BoundedVariation

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology
section DimOne

private lemma exists_linearIsometryEquiv_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 1) :
    Nonempty (E ≃ₗᵢ[ℝ] ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  have hv_norm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hspan : Submodule.span ℝ {b i₀} = ⊤ := by
    rw [Submodule.span_singleton_eq_top_iff]
    exact exists_smul_eq_of_finrank_eq_one hdim (fun h0 ↦ by
      rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm)
  exact ⟨((LinearIsometryEquiv.toSpanUnitSingleton (b i₀) hv_norm).trans
    (LinearIsometryEquiv.ofTop E _ hspan)).symm⟩

private lemma locallyIntegrable_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : F ≃ₗᵢ[ℝ] E) {u : E → ℝ} (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (u ∘ e) volume := fun y ↦ by
  obtain ⟨K, hK_nhds, hK_int⟩ := hu (e y)
  exact ⟨e ⁻¹' K, e.continuous.continuousAt.preimage_mem_nhds hK_nhds,
    (e.measurePreserving.integrableOn_comp_preimage
      e.toMeasurableEquiv.measurableEmbedding).2 hK_int⟩

private lemma vanishesAtInfinity_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : F ≃ₗᵢ[ℝ] E) {u : E → ℝ} (hu : VanishesAtInfinity u volume) :
    VanishesAtInfinity (u ∘ e) volume := by
  rw [vanishesAtInfinity_iff] at hu ⊢
  intro M hM
  have hpre : {y | ENNReal.ofReal M < ‖(u ∘ e) y‖ₑ} =
      e.toMeasurableEquiv ⁻¹' {x | ENNReal.ofReal M < ‖u x‖ₑ} := rfl
  rw [hpre, ← e.toMeasurableEquiv.map_apply]
  change (Measure.map e volume) {x | ENNReal.ofReal M < ‖u x‖ₑ} < ∞
  rw [e.measurePreserving.map_eq]
  exact hu M hM

private lemma volume_ball_one_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 1) : (volume : Measure E) (Metric.ball 0 1) = 2 := by
  obtain ⟨e⟩ := exists_linearIsometryEquiv_real hdim
  have hpre : Metric.ball (0 : E) 1 = e.toMeasurableEquiv ⁻¹' Metric.ball (0 : ℝ) 1 := by
    ext x; simp [LinearIsometryEquiv.toMeasurableEquiv, dist_eq_norm]
  rw [hpre, ← e.toMeasurableEquiv.map_apply]
  change (Measure.map e volume) (Metric.ball (0 : ℝ) 1) = 2
  rw [e.measurePreserving.map_eq, Real.volume_ball]; norm_num
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- **Sharp one-dimensional homogeneous BV embedding into `L^∞(E, μ)`.** On any one-dimensional
real inner product space `E` equipped with an additive Haar measure `μ`, every locally integrable
function `u` vanishing at infinity satisfies
`eLpNorm u ∞ μ ≤ ENNReal.ofReal (1 / 2) * (Measure.addHaarScalarFactor μ volume)⁻¹ * |Du|(E)`. -/
theorem eLpNorm_top_le_half_totalVariationOn {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = 1) {u : E → ℝ} (hu_loc : LocallyIntegrable u μ)
    (hu_van : VanishesAtInfinity u μ) :
    eLpNorm u ∞ μ ≤
      ENNReal.ofReal (1 / 2) * (Measure.addHaarScalarFactor μ volume : ℝ≥0∞)⁻¹ *
        totalVariationOn μ ⊤ u := by
  obtain ⟨e⟩ := exists_linearIsometryEquiv_real hdim
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hμ : μ = c • (volume : Measure E) := Measure.isAddLeftInvariant_eq_smul μ volume
  have hu_loc_vol := locallyIntegrable_volume_of_haar hu_loc
  have hv := Real.eLpNorm_top_le_half_totalVariationOn
    (locallyIntegrable_comp_linearIsometryEquiv e.symm hu_loc_vol)
    (vanishesAtInfinity_comp_linearIsometryEquiv e.symm (vanishesAtInfinity_volume_of_haar hu_van))
  have he_norm : eLpNorm u ∞ volume = eLpNorm (u ∘ e.symm) ∞ volume := by
    have hu_eq : u = (u ∘ e.symm) ∘ e := by ext x; simp
    have heq := e.measurePreserving.equimeasurableENorm_comp
      (locallyIntegrable_comp_linearIsometryEquiv e.symm hu_loc_vol).aestronglyMeasurable
    have hae := heq.eLpNorm_eq (hu_eq ▸ hu_loc_vol.aestronglyMeasurable)
      (locallyIntegrable_comp_linearIsometryEquiv e.symm hu_loc_vol).aestronglyMeasurable ∞
    rwa [← hu_eq] at hae
  have htv_eq : totalVariationOn volume ⊤ (u ∘ e.symm) = totalVariationOn volume ⊤ u := by
    have htop : Opens.comap (ContinuousMap.ofClass e.symm) (⊤ : Opens E) = ⊤ := by ext; simp
    have hc := e.symm.totalVariationOn_comap (μ := volume) (ν := volume) (Ω := ⊤) (u := u)
      e.symm.measurePreserving e.continuous.measurable
    rwa [htop] at hc
  have hμ_norm : eLpNorm u ∞ μ = eLpNorm u ∞ volume := by
    rw [hμ, ← Measure.coe_nnreal_smul,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.2 hc_pos.ne')]; simp
  have hμ_tv : totalVariationOn μ ⊤ u = (c : ℝ≥0∞) * totalVariationOn volume ⊤ u := by
    rw [hμ, totalVariationOn_smul_measure]
  change eLpNorm u ∞ μ ≤ ENNReal.ofReal (1 / 2) * (c : ℝ≥0∞)⁻¹ * totalVariationOn μ ⊤ u
  rwa [hμ_norm, hμ_tv, mul_assoc, ← mul_assoc (c : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc_pos.ne') ENNReal.coe_ne_top, one_mul,
    he_norm, ← htv_eq]

/-- Intrinsic ball-volume form of the one-dimensional `L^∞` homogeneous BV embedding:
`eLpNorm u ∞ μ ≤ (μ (ball 0 1))⁻¹ * totalVariationOn μ ⊤ u`. -/
theorem eLpNorm_top_le_inv_ball_totalVariationOn {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = 1) {u : E → ℝ} (hu_loc : LocallyIntegrable u μ)
    (hu_van : VanishesAtInfinity u μ) :
    eLpNorm u ∞ μ ≤ (μ (Metric.ball 0 1))⁻¹ * totalVariationOn μ ⊤ u := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hball : μ (Metric.ball (0 : E) 1) = (c : ℝ≥0∞) * 2 := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
    rw [Measure.coe_nnreal_smul_apply, volume_ball_one_of_finrank_eq_one hdim]
  have hconst : (μ (Metric.ball (0 : E) 1))⁻¹ = ENNReal.ofReal (1 / 2) * (c : ℝ≥0∞)⁻¹ := by
    rw [hball, ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.2 hc_pos.ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    congr 1
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, one_div]
  rw [hconst]
  exact eLpNorm_top_le_half_totalVariationOn hdim hu_loc hu_van
namespace DotBV

variable {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]
/-- Every element of `DotBV μ` in dimension `1` satisfies
`eLpNorm u ∞ μ ≤ (μ (ball 0 1))⁻¹ * ‖u‖ₑ`. -/
theorem eLpNorm_top_le (hdim : Module.finrank ℝ E = 1) (u : DotBV μ) :
    eLpNorm (u : E → ℝ) ∞ μ ≤ (μ (Metric.ball 0 1))⁻¹ * ‖u‖ₑ :=
  (eLpNorm_top_le_inv_ball_totalVariationOn hdim u.locallyIntegrable
    u.vanishesAtInfinity).trans_eq (by rw [← ofReal_norm u, _root_.ofReal_norm])

/-- Every element of `DotBV μ` in dimension `1` belongs to `L^∞(E, μ)`. -/
theorem memLp_top (hdim : Module.finrank ℝ E = 1) (u : DotBV μ) :
    MemLp (u : E → ℝ) ∞ μ :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
    ((eLpNorm_top_le hdim u).trans_lt (ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (Metric.measure_ball_pos μ 0 zero_lt_one)) eNorm_lt_top))

/-- Continuous linear embedding `DotBV μ →L[ℝ] Lp ℝ ∞ μ` when `finrank ℝ E = 1`. -/
def toLpTop (hdim : Module.finrank ℝ E = 1) :
    let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    DotBV μ →L[ℝ] Lp ℝ ∞ μ :=
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  mkDotBVToLpCLM (memLp_top hdim) (inv_nonneg.2 measureReal_nonneg) fun u ↦ by
    rw [ENNReal.ofReal_inv_of_pos (Metric.measureReal_ball_pos μ 0 one_pos),
      ofReal_measureReal measure_ball_lt_top.ne]
    exact eLpNorm_top_le hdim u

/-- `DotBV.toLpTop` preserves the underlying function almost everywhere. -/
theorem coeFn_toLpTop (hdim : Module.finrank ℝ E = 1) (u : DotBV μ) :
    (toLpTop (μ := μ) hdim u : E → ℝ) =ᵐ[μ] u :=
  (memLp_top hdim u).coeFn_toLp

/-- Quantitative operator bound for `DotBV.toLpTop`. -/
theorem norm_toLpTop_le (hdim : Module.finrank ℝ E = 1) (u : DotBV μ) :
    ‖toLpTop (μ := μ) hdim u‖ ≤ (μ.real (Metric.ball 0 1))⁻¹ * ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_toLpTop hdim u)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg),
    ENNReal.ofReal_inv_of_pos (Metric.measureReal_ball_pos μ 0 one_pos),
    ofReal_measureReal measure_ball_lt_top.ne, _root_.ofReal_norm]
  exact eLpNorm_top_le hdim u

/-- `DotBV.toLpTop` is injective. -/
theorem toLpTop_injective (hdim : Module.finrank ℝ E = 1) :
    Function.Injective (toLpTop (μ := μ) hdim) := by
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ext ?_
  have h0 : (toLpTop (μ := μ) hdim u : E → ℝ) =ᵐ[μ] 0 := hu ▸ Lp.coeFn_zero _ _ _
  exact (coeFn_toLpTop hdim u).symm.trans (h0.trans coeFn_zero.symm)
end DotBV
end DimOne
/-! ### Completeness of `DotBV μ` -/
section Completeness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
private lemma tendsto_setLIntegral_enorm_sub_of_tendsto_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ} (hf : Tendsto f atTop (𝓝 v)) {K : Set E}
    (hK : IsCompact K) :
    Tendsto (fun n ↦ ∫⁻ x in K, ‖f n x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hexp_nonneg : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · rw [sub_nonneg, div_le_one (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop)]
      simpa using ENNReal.toReal_mono hptop hp1
  have hpow_top : ((μ.restrict K) univ) ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp_nonneg
      (by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top.ne)
  have h0 : Tendsto (fun n ↦ eLpNorm (f n - v) p μ) atTop (𝓝 0) := by
    simpa only [← Lp.eNorm_def, ← _root_.ofReal_norm, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hpow_top))
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hle1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict K)
    hp1 (Lp.aestronglyMeasurable (f n - v)).restrict
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f n - v)).restrict,
    ENNReal.toReal_one, div_one] at hle1
  have hcongr : ∫⁻ x in K, ‖f n x - v x‖ₑ ∂μ = ∫⁻ x in K, ‖(f n - v : Lp ℝ p μ) x‖ₑ ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae (by
      filter_upwards [Lp.coeFn_sub (f n) v] with x hx; rw [hx, Pi.sub_apply]))
  rw [hcongr]
  exact hle1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

private lemma variation_sub_limit_le_dotBV {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : DotBV μ →L[ℝ] Lp ℝ p μ) (hcoe : ∀ u : DotBV μ, (T u : E → ℝ) =ᵐ[μ] u)
    {u : ℕ → DotBV μ} {v : Lp ℝ p μ} (hv : Tendsto (fun n ↦ T (u n)) atTop (𝓝 v))
    (N M : ℕ) {C : ℝ} (hbound : ∀ n ≥ N, ‖u n - u M‖ ≤ C) :
    totalVariationOn μ ⊤ (v - T (u M) : Lp ℝ p μ) ≤ ENNReal.ofReal C := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine (totalVariationOn_le_liminf (Ω := ⊤) (μ := μ) (l := atTop)
    (u := fun n ↦ (T (u n) - T (u M) : Lp ℝ p μ))
    (.of_forall fun n ↦ ((Lp.memLp (T (u n) - T (u M))).locallyIntegrable hp1).locallyIntegrableOn
      _)
    (((Lp.memLp (v - T (u M))).locallyIntegrable hp1).locallyIntegrableOn _)
    fun K hK _ ↦ ?_).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  · refine (tendsto_setLIntegral_enorm_sub_of_tendsto_Lp hv hK).congr
      fun n ↦ lintegral_congr_ae (ae_restrict_of_ae (by
        filter_upwards [Lp.coeFn_sub (T (u n)) (T (u M)), Lp.coeFn_sub v (T (u M))] with x h1 h2
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply]; congr 1; ring))
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hae : ((T (u n) - T (u M) : Lp ℝ p μ) : E → ℝ) =ᵐ[μ] (u n - u M : DotBV μ) := by
      filter_upwards [Lp.coeFn_sub (T (u n)) (T (u M)), hcoe (u n), hcoe (u M),
        DotBV.coeFn_sub (u n) (u M)] with x h1 h2 h3 h4
      rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
    have htv_eq : totalVariationOn μ ⊤ ((T (u n) - T (u M) : Lp ℝ p μ) : E → ℝ) =
        totalVariationOn μ ⊤ (u n - u M : DotBV μ) :=
      totalVariationOn_congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using hae)
    rw [htv_eq, ← DotBV.ofReal_norm (u n - u M)]
    exact ENNReal.ofReal_le_ofReal (hbound n hn)

private lemma completeSpace_dotBV_of_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : DotBV μ →L[ℝ] Lp ℝ p μ) (hcoe : ∀ u : DotBV μ, (T u : E → ℝ) =ᵐ[μ] u)
    (hvan : ∀ (u : ℕ → DotBV μ) (v : Lp ℝ p μ),
      Tendsto (fun n ↦ T (u n)) atTop (𝓝 v) → VanishesAtInfinity (v : E → ℝ) μ) :
    CompleteSpace (DotBV μ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (T.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hvar : totalVariationOn μ ⊤ (v - T (u N₀) : Lp ℝ p μ) < (∞ : ℝ≥0∞) :=
    (variation_sub_limit_le_dotBV T hcoe hv N₀ N₀ fun n hn ↦ by
      simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le).trans_lt (by simp)
  have hv_mem : MemDotBV μ (v : E → ℝ) := by
    refine memDotBV_iff.mpr ⟨(Lp.memLp v).locallyIntegrable hp1, hvan u v hv, ?_⟩
    have hsum := totalVariationOn_add_le (Ω := ⊤) (μ := μ) (v := T (u N₀))
      (((Lp.memLp (v - T (u N₀))).locallyIntegrable hp1).locallyIntegrableOn univ)
    have hae : ((v - T (u N₀) : Lp ℝ p μ) : E → ℝ) + T (u N₀) =ᵐ[μ] v := by
      filter_upwards [Lp.coeFn_sub v (T (u N₀))] with x hx
      simp only [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
    rw [totalVariationOn_congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hae)] at hsum
    have hT0 : totalVariationOn μ ⊤ (T (u N₀) : E → ℝ) < (∞ : ℝ≥0∞) := by
      rw [totalVariationOn_congr_ae (by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hcoe (u N₀))]
      exact (u N₀).totalVariationOn_lt_top
    exact hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hvar, hT0⟩)
  let f := DotBV.ofFunction (v : E → ℝ) hv_mem
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hvar' := variation_sub_limit_le_dotBV T hcoe hv N n fun m hm ↦ by
    simpa only [dist_eq_norm] using (hN m hm n hn).le
  have hae : (f - u n : DotBV μ) =ᵐ[μ] (v - T (u n) : Lp ℝ p μ) := by
    filter_upwards [DotBV.coeFn_sub f (u n), DotBV.coeFn_ofFunction (v : E → ℝ) hv_mem,
      hcoe (u n), Lp.coeFn_sub v (T (u n))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  have hnorm_le : ‖f - u n‖ ≤ ε / 4 := by
    rw [DotBV.norm_def, totalVariationOn_congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hae)]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar'
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  rw [dist_comm, dist_eq_norm]
  exact hnorm_le.trans_lt (by linarith)

/-- On any nontrivial finite-dimensional real inner product space `E` equipped with an additive Haar
measure `μ`, `DotBV μ` is a complete normed space (Banach space). -/
instance DotBV.instCompleteSpace : CompleteSpace (DotBV μ) := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hdim1 | hdim2
  · have hdim : Module.finrank ℝ E = 1 := hdim1.symm
    let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    refine completeSpace_dotBV_of_toLp (DotBV.toLpTop (μ := μ) hdim)
      (DotBV.coeFn_toLpTop hdim) fun u v hv ↦ ?_
    rw [vanishesAtInfinity_iff]
    intro M hM
    have hM2 : 0 < M / 2 := half_pos hM
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hv (M / 2) hM2
    have heLp : eLpNorm (DotBV.toLpTop (μ := μ) hdim (u n) - v) ∞ μ <
        ENNReal.ofReal (M / 2) := by
      rw [← Lp.eNorm_def, ← _root_.ofReal_norm, ← dist_eq_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 (hn n le_rfl)
    have hae : ∀ᵐ x ∂μ, ‖DotBV.toLpTop (μ := μ) hdim (u n) x - v x‖ₑ ≤
        ENNReal.ofReal (M / 2) := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), eLpNormEssSup_eq_essSup_eNorm] at heLp
      filter_upwards [ae_lt_of_essSup_lt heLp,
        Lp.coeFn_sub (DotBV.toLpTop (μ := μ) hdim (u n)) v] with x hx hsub
      simpa only [hsub, Pi.sub_apply] using hx.le
    have hsub : {x | ENNReal.ofReal M < ‖v x‖ₑ} ⊆
        {x | ENNReal.ofReal (M / 2) < ‖DotBV.toLpTop (μ := μ) hdim (u n) x‖ₑ} ∪
          {x | ¬ ‖DotBV.toLpTop (μ := μ) hdim (u n) x - v x‖ₑ ≤ ENNReal.ofReal (M / 2)} := by
      intro x hx
      by_contra hnot
      rw [mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_not] at hnot
      have hle : ‖v x‖ₑ ≤ ENNReal.ofReal M := by
        calc ‖v x‖ₑ
            = ‖DotBV.toLpTop (μ := μ) hdim (u n) x +
                -(DotBV.toLpTop (μ := μ) hdim (u n) x - v x)‖ₑ := by congr 1; ring
          _ ≤ ‖DotBV.toLpTop (μ := μ) hdim (u n) x‖ₑ +
                ‖-(DotBV.toLpTop (μ := μ) hdim (u n) x - v x)‖ₑ := eNorm_add_le _ _
          _ = ‖DotBV.toLpTop (μ := μ) hdim (u n) x‖ₑ +
                ‖DotBV.toLpTop (μ := μ) hdim (u n) x - v x‖ₑ := by rw [eNorm_neg]
          _ ≤ ENNReal.ofReal (M / 2) + ENNReal.ofReal (M / 2) := add_le_add hnot.1 hnot.2
          _ = ENNReal.ofReal M := by rw [← ENNReal.ofReal_add hM2.le hM2.le, add_halves]
      exact (not_le_of_gt hx) hle
    have hvan_n : VanishesAtInfinity (DotBV.toLpTop (μ := μ) hdim (u n) : E → ℝ) μ :=
      (u n).vanishesAtInfinity.congr_ae (DotBV.coeFn_toLpTop hdim (u n)).symm
    refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
    rw [ae_iff.1 hae, add_zero]
    exact (MeasureTheory.vanishesAtInfinity_iff _ _).mp hvan_n (M / 2) hM2
  · let _ := Fact.mk (one_le_dotBVSobolevExp hdim2)
    refine completeSpace_dotBV_of_toLp (DotBV.toLp (μ := μ) hdim2) (DotBV.coeFn_toLp hdim2)
      fun _ v _ ↦ VanishesAtInfinity.of_memLp (Lp.memLp v)
        (zero_lt_one.trans (one_lt_dotBVSobolevExp hdim2))
        (lt_top_iff_ne_top.2 (dotBVSobolevExp_ne_top _))
end Completeness
/-! ### Bounded Lipschitz and Convex Domain Lorentz Embeddings -/
section BoundedDomains

private lemma eLorentzNorm_one_le_liminf_of_tendsto_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} {q : ℝ} (hq : 0 < q)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    eLorentzNorm g (ENNReal.ofReal q) 1 μ ≤
      liminf (fun n ↦ eLorentzNorm (f n) (ENNReal.ofReal q) 1 μ) atTop := by
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
  have hg_l := eLorentzNorm_rpow_eq_lintegral_meas_lt g hq one_pos μ
  rw [ENNReal.rpow_one] at hg_l
  rw [hg_l, liminf_eq_iSup_iInf_of_nat]
  have hanti_n : ∀ n : ℕ, Antitone fun t : ℝ ↦ μ {y | ENNReal.ofReal t < ‖f n y‖ₑ} :=
    fun _ _ _ ht ↦ measure_mono
      (ofPred_subset_ofPred.2 fun _ hy ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hy)
  have hmeas_n : ∀ n : ℕ, Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ (1 - 1 : ℝ)) * μ {y | ENNReal.ofReal t < ‖f n y‖ₑ} ^ (1 / q) :=
    fun n ↦ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((hanti_n n).measurable.pow_const _)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (1 - 1 : ℝ)) * μ {y | ENNReal.ofReal t < ‖g y‖ₑ} ^ (1 / q) ≤
        liminf (fun n ↦ ENNReal.ofReal (t ^ (1 - 1 : ℝ)) *
          μ {y | ENNReal.ofReal t < ‖f n y‖ₑ} ^ (1 / q)) atTop := fun t _ ↦ by
    set E_seq : ℕ → Set α := fun N ↦ ⋂ n ≥ N, {x | ENNReal.ofReal t < ‖f n x‖ₑ}
    have hmono : Monotone E_seq := fun _ _ hN ↦
      subset_iInter₂ fun n hn ↦ iInter₂_subset n (hN.trans hn)
    have hsub_ae : ∀ᵐ x ∂μ, x ∈ {x | ENNReal.ofReal t < ‖g x‖ₑ} → x ∈ ⋃ N, E_seq N := by
      filter_upwards [hlim] with x hx hgx
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (((continuous_eNorm.tendsto (g x)).comp hx).eventually (isOpen_Ioi.mem_nhds hgx))
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
    have hpow_le : (⨆ N, μ (E_seq N)) ^ (1 / q) ≤ ⨆ N, μ (E_seq N) ^ (1 / q) := by
      refine (ENNReal.rpow_le_rpow_iff hq).1 ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
      refine iSup_le fun N ↦ ?_
      have h2 := ENNReal.rpow_le_rpow (le_iSup (fun N ↦ μ (E_seq N) ^ (1 / q)) N) hq.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
    simp_rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, liminf_eq_iSup_iInf_of_nat]
    exact (ENNReal.rpow_le_rpow (hmono.measure_iUnion ▸ measure_mono_ae hsub_ae)
      (one_div_pos.2 hq).le).trans (hpow_le.trans (iSup_mono fun N ↦ le_iInf₂ fun n hn ↦
        ENNReal.rpow_le_rpow (measure_mono (iInter₂_subset n hn)) (one_div_pos.2 hq).le))
  refine (mul_le_mul_right ((setLIntegral_mono_ae' measurableSet_Ioi
    (ae_of_all _ hpt)).trans (lintegral_liminf_le' fun n ↦ (hmeas_n n).aemeasurable)) _).trans ?_
  rw [liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun N ↦ le_iInf₂ fun n hn ↦ ?_
  have hn' := eLorentzNorm_rpow_eq_lintegral_meas_lt (f n) hq one_pos μ
  rw [ENNReal.rpow_one] at hn'
  exact (mul_le_mul_right (iInf₂_le n hn) _).trans_eq hn'.symm

private lemma w1p_extension_eLorentzNorm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {Ω : Opens E}
    (T : W1p volume Ω 1 →L[ℝ] W1p volume (⊤ : Opens E) 1)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω 1))
    {w : E → ℝ} (hw : ContDiffOn ℝ 1 w (Ω : Set E))
    (hw_mem : MemLp w 1 (volume.restrict (Ω : Set E)))
    (hg_mem : MemLp (∇ w) 1 (volume.restrict (Ω : Set E))) :
    eLorentzNorm w (dotBVSobolevExp (Module.finrank ℝ E)) 1 (volume.restrict (Ω : Set E)) ≤
      dotBVSobolevSharpConst (volume : Measure E) * (‖T‖ₑ + 1) *
        (∫⁻ x in (Ω : Set E), ‖w x‖ₑ ∂volume +
          ∫⁻ x in (Ω : Set E), ‖fderiv ℝ w x‖ₑ ∂volume) := by
  obtain ⟨Wn, hWn_val, hWn_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hw hw_mem hg_mem
  let Eext := T Wn
  have hExt_res : W1p.restrictL (le_top : Ω ≤ ⊤) Eext = Wn := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (· Wn) hT
  have hExt_val_ae : (W1p.value Eext : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] w := by
    have hres := W1p.value_restrictL_ae (mu := volume) (le_top : Ω ≤ ⊤) Eext
    rw [hExt_res] at hres
    exact hres.symm.trans hWn_val
  have hExt_tv : totalVariationOn volume ⊤ (W1p.value Eext : E → ℝ) = ‖W1p.gradient Eext‖ₑ := by
    rw [(W1p.hasWeakFDerivOn Eext).totalVariationOn_eq_setLIntegral_enorm, Lp.eNorm_def]
    change ∫⁻ x, ‖innerSL ℝ (W1p.gradient Eext x)‖ₑ ∂(volume.restrict (⊤ : Opens E)) =
      eLpNorm (W1p.gradient Eext) 1 (volume.restrict (⊤ : Opens E))
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, innerSL_apply_norm]
  have hExt_norm : ‖Eext‖ₑ ≤ (‖T‖ₑ + 1) * (‖W1p.value Wn‖ₑ + ‖W1p.gradient Wn‖ₑ) := by
    have h1 := (T.le_opNorm Wn).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (W1p.norm_le_norm_value_add_norm_gradient Wn) (norm_nonneg _) (by positivity))
    rw [← _root_.ofReal_norm Eext, ← _root_.ofReal_norm T, ← _root_.ofReal_norm (W1p.value Wn),
      ← _root_.ofReal_norm (W1p.gradient Wn)]
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (norm_nonneg _) one_pos.le,
      ENNReal.ofReal_one, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  have hWn_val_norm : ‖W1p.value Wn‖ₑ = ∫⁻ x in (Ω : Set E), ‖w x‖ₑ ∂volume := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hWn_val,
      eLpNorm_one_eq_lintegral_eNorm hw_mem.aestronglyMeasurable]
  have hWn_grad_norm : ‖W1p.gradient Wn‖ₑ = ∫⁻ x in (Ω : Set E), ‖fderiv ℝ w x‖ₑ ∂volume := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hWn_grad,
      eLpNorm_one_eq_lintegral_eNorm hg_mem.aestronglyMeasurable]
    refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, norm_gradient_eq_norm_fderiv]
  calc eLorentzNorm w (dotBVSobolevExp (Module.finrank ℝ E)) 1 (volume.restrict (Ω : Set E))
      = eLorentzNorm (W1p.value Eext : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) 1
          (volume.restrict (Ω : Set E)) := eLorentzNorm_congr_ae hExt_val_ae.symm _ _
    _ ≤ eLorentzNorm (W1p.value Eext : E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) 1 volume :=
        eLorentzNorm_restrict_le _ _ _ _ _
    _ ≤ dotBVSobolevSharpConst (volume : Measure E) *
          totalVariationOn volume ⊤ (W1p.value Eext : E → ℝ) :=
        eLorentzNorm_oneStar_one_le_totalVariationOn hd
          ((W1p.memLp_value Eext).locallyIntegrable le_rfl)
          (VanishesAtInfinity.of_memLp (W1p.memLp_value Eext) zero_lt_one ENNReal.one_lt_top)
    _ = dotBVSobolevSharpConst (volume : Measure E) * ‖W1p.gradient Eext‖ₑ := by rw [hExt_tv]
    _ ≤ dotBVSobolevSharpConst (volume : Measure E) * ‖Eext‖ₑ := by
        gcongr; rw [← _root_.ofReal_norm, ← _root_.ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le Eext)
    _ ≤ dotBVSobolevSharpConst (volume : Measure E) * (‖T‖ₑ + 1) *
          (∫⁻ x in (Ω : Set E), ‖w x‖ₑ ∂volume +
            ∫⁻ x in (Ω : Set E), ‖fderiv ℝ w x‖ₑ ∂volume) := by
        rw [mul_assoc, ← hWn_val_norm, ← hWn_grad_norm]; exact mul_le_mul_right hExt_norm _

/-- **BV Lorentz–Sobolev embedding on bounded Lipschitz domains (`WithLp 2 (ℝ × E')`).**
If `1 ≤ finrank ℝ E'` and `Ω` is a bounded `L`-Lipschitz domain in `WithLp 2 (ℝ × E')`, there
exists a finite constant `C < ∞` such that every `u ∈ L¹(Ω)` satisfies
`eLorentzNorm u (1*) 1 (volume.restrict Ω) ≤ C * (eLpNorm u 1 (volume.restrict Ω) + |Du|(Ω))`. -/
theorem exists_eLorentzNorm_oneStar_one_le_bv_of_isLipschitzDomainWith
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] (hE' : 1 ≤ Module.finrank ℝ E')
    {Ω : Opens (WithLp 2 (ℝ × E'))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E'))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E')))) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ u : WithLp 2 (ℝ × E') → ℝ, IntegrableOn u (Ω : Set (WithLp 2 (ℝ × E'))) volume →
        eLorentzNorm u (dotBVSobolevExp (Module.finrank ℝ (WithLp 2 (ℝ × E')))) 1
            (volume.restrict (Ω : Set (WithLp 2 (ℝ × E')))) ≤
          C * (eLpNorm u 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E')))) +
            totalVariationOn volume Ω u) := by
  let E := WithLp 2 (ℝ × E')
  have hd : 2 ≤ Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E')).finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  have hd2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hq : 0 < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (E := E') (Ω := Ω) (L := L)
    (p := 1) hΩ hb
  set C : ℝ≥0∞ := dotBVSobolevSharpConst (volume : Measure E) * (‖T‖ₑ + 1)
  have hC_pos : 0 < C := ENNReal.mul_pos
    (dotBVSobolevSharpConst_pos (volume : Measure E) hd).ne' (by simp)
  have hC_lt : C < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (dotBVSobolevSharpConst_lt_top volume)
    (ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, ENNReal.one_lt_top⟩)
  refine ⟨C, hC_lt, fun u hu ↦ ?_⟩
  by_cases htv : totalVariationOn volume Ω u = (∞ : ℝ≥0∞)
  · rw [htv, add_top, ENNReal.mul_top hC_pos.ne']; exact le_top
  obtain ⟨w, hw_cd, hw_L1, hw_grad⟩ :=
    hu.locallyIntegrableOn.exists_contDiffOn_tendsto_setLIntegral_enorm_fderiv
  have hw_u_eLp : Tendsto (fun n ↦ eLpNorm (w n - u) 1 (volume.restrict (Ω : Set E)))
      atTop (𝓝 0) :=
    hw_L1.congr fun n ↦ (eLpNorm_one_eq_lintegral_eNorm
      (((hw_cd n).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).sub
        hu.aestronglyMeasurable)).symm
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hw_u_eLp).exists_seq_tendsto_ae
  have h_w_mem : ∀ᶠ n in atTop, MemLp (w n) 1 (volume.restrict (Ω : Set E)) := by
    filter_upwards [hw_L1.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))] with n hn
    have hdiff : IntegrableOn (fun x ↦ w n x - u x) (Ω : Set E) volume :=
      ⟨((hw_cd n).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).sub
        hu.aestronglyMeasurable, hn.trans (ENNReal.one_lt_top : (1 : ℝ≥0∞) < ∞)⟩
    exact memLp_one_iff_integrable.2 ((hdiff.add hu).congr_fun (fun x _ ↦ by simp)
      Ω.isOpen.measurableSet)
  have h_grad_mem : ∀ᶠ n in atTop, MemLp (∇ (w n)) 1 (volume.restrict (Ω : Set E)) := by
    filter_upwards [hw_grad.eventually (gt_mem_nhds (lt_top_iff_ne_top.2 htv))] with n hn
    have hcont : ContinuousOn (∇ (w n)) (Ω : Set E) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (((hw_cd n).of_le (by simp)).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
      eLpNorm_one_eq_lintegral_eNorm (hcont.aestronglyMeasurable Ω.isOpen.measurableSet)]
    refine (lintegral_congr_ae (ae_restrict_of_ae (ae_of_all _ fun x ↦ ?_))).trans_lt hn
    rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, norm_gradient_eq_norm_fderiv]
  have h_bound_w : ∀ᶠ n in atTop,
      eLorentzNorm (w n) (dotBVSobolevExp (Module.finrank ℝ E)) 1
          (volume.restrict (Ω : Set E)) ≤
        C * (∫⁻ x in (Ω : Set E), ‖w n x‖ₑ ∂volume +
          ∫⁻ x in (Ω : Set E), ‖fderiv ℝ (w n) x‖ₑ ∂volume) := by
    filter_upwards [h_w_mem, h_grad_mem] with n hwn hgn
    exact w1p_extension_eLorentzNorm_le hd T hT.1 ((hw_cd n).of_le (by simp)) hwn hgn
  have h_rhs_le : ∀ n, ∫⁻ x in (Ω : Set E), ‖w n x‖ₑ ∂volume ≤
      ∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume + ∫⁻ x in (Ω : Set E), ‖w n x - u x‖ₑ ∂volume :=
    fun n ↦ (lintegral_mono fun x ↦ by
      calc ‖w n x‖ₑ = ‖u x + (w n x - u x)‖ₑ := by congr 1; ring
        _ ≤ ‖u x‖ₑ + ‖w n x - u x‖ₑ := eNorm_add_le _ _).trans
      (lintegral_add_left' hu.aestronglyMeasurable.eNorm _).le
  have h_rhs_lim : Tendsto (fun k ↦ C * ((∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume +
      ∫⁻ x in (Ω : Set E), ‖w (ns k) x - u x‖ₑ ∂volume) +
      ∫⁻ x in (Ω : Set E), ‖fderiv ℝ (w (ns k)) x‖ₑ ∂volume)) atTop
      (𝓝 (C * (eLpNorm u 1 (volume.restrict (Ω : Set E)) + totalVariationOn volume Ω u))) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    have hconst_lim : Tendsto (fun n ↦ ∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume +
        ∫⁻ x in (Ω : Set E), ‖w n x - u x‖ₑ ∂volume) atTop
        (𝓝 (∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume)) := by
      simpa only [add_zero] using hw_L1.const_add _
    exact ENNReal.Tendsto.const_mul ((hconst_lim.add hw_grad).comp hns.tendsto_atTop)
      (Or.inr hC_lt.ne)
  calc eLorentzNorm u (dotBVSobolevExp (Module.finrank ℝ E)) 1 (volume.restrict (Ω : Set E))
      ≤ liminf (fun k ↦ eLorentzNorm (w (ns k)) (dotBVSobolevExp (Module.finrank ℝ E)) 1
          (volume.restrict (Ω : Set E))) atTop := eLorentzNorm_one_le_liminf_of_tendsto_ae hq hae
    _ ≤ liminf (fun k ↦ C * ((∫⁻ x in (Ω : Set E), ‖u x‖ₑ ∂volume +
          ∫⁻ x in (Ω : Set E), ‖w (ns k) x - u x‖ₑ ∂volume) +
          ∫⁻ x in (Ω : Set E), ‖fderiv ℝ (w (ns k)) x‖ₑ ∂volume)) atTop :=
        liminf_le_liminf ((hns.tendsto_atTop.eventually h_bound_w).mono fun k hk ↦
          hk.trans (mul_le_mul_right (add_le_add_left (h_rhs_le (ns k)) _) C))
    _ = C * (eLpNorm u 1 (volume.restrict (Ω : Set E)) + totalVariationOn volume Ω u) :=
        h_rhs_lim.liminf_eq

private lemma exists_eLorentzNorm_oneStar_one_le_bv_of_linearIsometryEquiv
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (hE' : 1 ≤ Module.finrank ℝ E') (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E'))
    {Ω : Opens E} {L : ℝ≥0}
    (hLip : (e '' (Ω : Set E)).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (e '' (Ω : Set E))) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ u : E → ℝ, IntegrableOn u (Ω : Set E) volume →
        eLorentzNorm u (dotBVSobolevExp (Module.finrank ℝ E)) 1 (volume.restrict (Ω : Set E)) ≤
          C * (eLpNorm u 1 (volume.restrict (Ω : Set E)) + totalVariationOn volume Ω u) := by
  let Ω' : Opens (WithLp 2 (ℝ × E')) := ⟨e '' (Ω : Set E), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨C, hC_lt, hC⟩ :=
    exists_eLorentzNorm_oneStar_one_le_bv_of_isLipschitzDomainWith hE' (Ω := Ω') hLip hb
  refine ⟨C, hC_lt, fun u hu ↦ ?_⟩
  let v : WithLp 2 (ℝ × E') → ℝ := u ∘ e.symm
  have hpre : e.symm ⁻¹' (Ω : Set E) = (Ω' : Set (WithLp 2 (ℝ × E'))) := by
    ext y; simp [Ω', e.image_eq_preimage_symm]
  have hmp_res : MeasurePreserving e.symm (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E'))))
      (volume.restrict (Ω : Set E)) := by
    have h := e.symm.measurePreserving.restrict_preimage_emb
      e.symm.toMeasurableEquiv.measurableEmbedding (Ω : Set E)
    rwa [hpre] at h
  have hv_int : IntegrableOn v (Ω' : Set (WithLp 2 (ℝ × E'))) volume :=
    (hmp_res.integrable_comp_emb e.symm.toMeasurableEquiv.measurableEmbedding).2 hu
  have heq := hmp_res.equimeasurableENorm_comp hu.aestronglyMeasurable
  have htv : totalVariationOn volume Ω' v = totalVariationOn volume Ω u := by
    have hcomap : Opens.comap (ContinuousMap.ofClass e.symm) Ω = Ω' := by
      ext y; simp [Ω', e.image_eq_preimage_symm]
    rw [← hcomap]
    exact e.symm.totalVariationOn_comap e.symm.measurePreserving e.continuous.measurable
  rw [e.toLinearEquiv.finrank_eq, (heq.eLorentzNorm_eq _ _).symm,
    (heq.eLpNorm_eq hv_int.aestronglyMeasurable hu.aestronglyMeasurable 1).symm, ← htv]
  exact hC v hv_int

/-- **BV Lorentz–Sobolev embedding on bounded Lipschitz domains in `ℝ^d` (`2 ≤ d`).**
For `Ω : Opens (EuclideanSpace ℝ (Fin d))` satisfying `IsBoundedLipschitzDomain (Ω : Set _)`,
there exists `C < ∞` such that every `u ∈ L¹(Ω)` satisfies
`eLorentzNorm u (1*) 1 (volume.restrict Ω) ≤ C * (eLpNorm u 1 (volume.restrict Ω) + |Du|(Ω))`. -/
theorem exists_eLorentzNorm_oneStar_one_le_bv_of_isBoundedLipschitzDomain {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IntegrableOn u (Ω : Set (EuclideanSpace ℝ (Fin d))) volume →
        eLorentzNorm u (dotBVSobolevExp d) 1
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          C * (eLpNorm u 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
            totalVariationOn volume Ω u) := by
  have hd_pos : 0 < d := by omega
  have hE' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨L, hLip, hb⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd_pos
  simpa only [finrank_euclideanSpace_fin] using
    exists_eLorentzNorm_oneStar_one_le_bv_of_linearIsometryEquiv hE'
      (TauCeti.PDE.euclideanSplitEquiv hd_pos) hLip hb

/-- **Full Lorentz staircase embedding `BV(Ω) ↪ L^{1*, q}(Ω)` (`1 ≤ q ≤ ∞`) on bounded
Lipschitz domains in `ℝ^d` (`2 ≤ d`).** -/
theorem exists_eLorentzNorm_oneStar_q_le_bv_of_isBoundedLipschitzDomain {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IntegrableOn u (Ω : Set (EuclideanSpace ℝ (Fin d))) volume →
        eLorentzNorm u (dotBVSobolevExp d) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          C * (eLpNorm u 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
            totalVariationOn volume Ω u) := by
  obtain ⟨C, hC_lt, hC⟩ := exists_eLorentzNorm_oneStar_one_le_bv_of_isBoundedLipschitzDomain hd hΩ
  exact ⟨C, hC_lt, fun q hq u hu ↦
    (eLorentzNorm_oneStar_le_one_of_one_le u hd hq _).trans (hC u hu)⟩

/-- **BV Lorentz–Sobolev embedding on bounded open convex domains in `ℝ^d` (`2 ≤ d`).** -/
theorem exists_eLorentzNorm_oneStar_one_le_bv_of_convex {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IntegrableOn u (Ω : Set (EuclideanSpace ℝ (Fin d))) volume →
        eLorentzNorm u (dotBVSobolevExp d) 1
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          C * (eLpNorm u 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
            totalVariationOn volume Ω u) := by
  have hd_pos : 0 < d := by omega
  have hE' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨L, hLip⟩ := Convex.exists_isLipschitzDomainWith_image_of_isBounded hconv Ω.isOpen hb
    (TauCeti.PDE.euclideanSplitEquiv hd_pos).toAffineIsometryEquiv
  have hb' := (TauCeti.PDE.euclideanSplitEquiv hd_pos).isometry.lipschitzWith.isBounded_image hb
  simpa only [finrank_euclideanSpace_fin] using
    exists_eLorentzNorm_oneStar_one_le_bv_of_linearIsometryEquiv hE'
      (TauCeti.PDE.euclideanSplitEquiv hd_pos) hLip hb'

/-- **Uniform BV Lorentz–Sobolev bound across all translates `y + (0, 1)^d` (`2 ≤ d`).**
There exists a single finite constant `C < ∞` independent of `y : EuclideanSpace ℝ (Fin d)`,
`q ≥ 1`, and locally integrable `u` such that
`eLorentzNorm u (1*) q (volume.restrict (y + (0, 1)^d))` is bounded by
`C * (eLpNorm u 1 (volume.restrict (y + (0, 1)^d)) + |Du|(y + (0, 1)^d))`. -/
theorem exists_eLorentzNorm_oneStar_q_le_bv_unitOpenCube_translate {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (y : EuclideanSpace ℝ (Fin d))
        (u : EuclideanSpace ℝ (Fin d) → ℝ), LocallyIntegrable u volume →
        eLorentzNorm u (dotBVSobolevExp d) q
            (volume.restrict (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2) :
              Set (EuclideanSpace ℝ (Fin d)))) ≤
          C * (eLpNorm u 1
              (volume.restrict (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2) :
                Set (EuclideanSpace ℝ (Fin d)))) +
            totalVariationOn volume (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2)) u) := by
  let Q₀ : Opens (EuclideanSpace ℝ (Fin d)) := openCube (fun _ : Fin d ↦ (1 / 2 : ℝ)) (1 / 2)
  obtain ⟨C, hC_lt, hC⟩ := exists_eLorentzNorm_oneStar_one_le_bv_of_convex hd
    (convex_openCube (fun _ : Fin d ↦ (1 / 2 : ℝ)) (1 / 2))
    (isBounded_openCube (fun _ : Fin d ↦ (1 / 2 : ℝ)) (1 / 2))
  refine ⟨C, hC_lt, fun q hq y u hu ↦ ?_⟩
  let Qy : Opens (EuclideanSpace ℝ (Fin d)) := openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2)
  let v : EuclideanSpace ℝ (Fin d) → ℝ := u ∘ (· + y)
  have h_comap : Opens.comap (ContinuousMap.addRight y) Qy = Q₀ := by
    ext z; change z + y ∈ (Qy : Set _) ↔ z ∈ (Q₀ : Set _)
    rw [mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2),
      mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)]
    exact forall_congr' fun i ↦ by
      rw [PiLp.add_apply, show z.ofLp i + y.ofLp i - (y.ofLp i + 1 / 2) = z.ofLp i - 1 / 2 by ring]
  have hpre : (· + y) ⁻¹' (Qy : Set (EuclideanSpace ℝ (Fin d))) = (Q₀ : Set _) := by
    simpa only [Opens.coe_comap, ContinuousMap.coe_addRight] using congrArg SetLike.coe h_comap
  have hmp_res : MeasurePreserving (· + y) (volume.restrict (Q₀ : Set _))
      (volume.restrict (Qy : Set _)) := by
    have h := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) y
      ).restrict_preimage_emb (measurableEmbedding_addRight y) (Qy : Set _)
    rwa [hpre] at h
  have hu_loc_v : LocallyIntegrable v volume := locallyIntegrableOn_univ.mp
    ((hu.locallyIntegrableOn _).comp_add_right_of_mapsTo (mapsTo_univ _ _))
  have hv_int : IntegrableOn v (Q₀ : Set _) volume :=
    (hu_loc_v.integrableOn_isCompact (isBounded_openCube _ _).isCompact_closure).mono_set
      subset_closure
  have hu_int : IntegrableOn u (Qy : Set _) volume :=
    (hu.integrableOn_isCompact (isBounded_openCube _ _).isCompact_closure).mono_set subset_closure
  have heq := hmp_res.equimeasurableENorm_comp hu_int.aestronglyMeasurable
  have htv : totalVariationOn volume Q₀ v = totalVariationOn volume Qy u := by
    rw [← h_comap]; exact totalVariationOn_comap_add_right
  calc eLorentzNorm u (dotBVSobolevExp d) q (volume.restrict (Qy : Set _))
      ≤ eLorentzNorm u (dotBVSobolevExp d) 1 (volume.restrict (Qy : Set _)) :=
        eLorentzNorm_oneStar_le_one_of_one_le u hd hq _
    _ = eLorentzNorm v (dotBVSobolevExp d) 1 (volume.restrict (Q₀ : Set _)) :=
        (heq.eLorentzNorm_eq _ _).symm
    _ ≤ C * (eLpNorm v 1 (volume.restrict (Q₀ : Set _)) + totalVariationOn volume Q₀ v) :=
        hC v hv_int
    _ = C * (eLpNorm u 1 (volume.restrict (Qy : Set _)) + totalVariationOn volume Qy u) := by
        rw [heq.eLpNorm_eq hv_int.aestronglyMeasurable hu_int.aestronglyMeasurable 1, htv]
end BoundedDomains
/-! ### Isometric Embedding `D^{1,1}_0(E, μ) → DotBV(E, μ)` -/
section D1p0Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
private lemma totalVariationOn_sobolevEmbeddingL (hd : 2 ≤ Module.finrank ℝ E)
    (u : D1p0 μ ⊤ 1) :
    totalVariationOn μ ⊤
        (D1p0.sobolevEmbeddingL ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm) u :
          E → ℝ) =
      ‖(u : Lp E 1 (μ.restrict (⊤ : Opens E)))‖ₑ := by
  have hpstar : dotBVSobolevExp (Module.finrank ℝ E) ≠ ∞ := dotBVSobolevExp_ne_top _
  rw [(D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar
    ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm)
    u).totalVariationOn_eq_setLIntegral_enorm, Lp.eNorm_def]
  change ∫⁻ x, ‖innerSL ℝ ((u : Lp E 1 (μ.restrict (⊤ : Opens E))) x)‖ₑ
      ∂(μ.restrict (⊤ : Opens E)) =
    eLpNorm (u : Lp E 1 (μ.restrict (⊤ : Opens E))) 1 (μ.restrict (⊤ : Opens E))
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, innerSL_apply_norm]

private lemma memDotBV_sobolevEmbeddingL (hd : 2 ≤ Module.finrank ℝ E) (u : D1p0 μ ⊤ 1) :
    MemDotBV μ (D1p0.sobolevEmbeddingL
      ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm) u : E → ℝ) := by
  have hmemLp : MemLp
      (D1p0.sobolevEmbeddingL ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm) u :
        E → ℝ) (dotBVSobolevExp (Module.finrank ℝ E)) μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (D1p0.sobolevEmbeddingL
        ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm) u)
  refine memDotBV_iff.mpr ⟨hmemLp.locallyIntegrable (one_le_dotBVSobolevExp hd),
    VanishesAtInfinity.of_memLp hmemLp (zero_lt_one.trans (one_lt_dotBVSobolevExp hd))
      (lt_top_iff_ne_top.2 (dotBVSobolevExp_ne_top _)), ?_⟩
  rw [totalVariationOn_sobolevEmbeddingL hd u]; exact eNorm_lt_top

private def toDotBVFun (hd : 2 ≤ Module.finrank ℝ E) (u : D1p0 μ ⊤ 1) : DotBV μ :=
  DotBV.ofFunction _ (memDotBV_sobolevEmbeddingL hd u)

private lemma coeFn_toDotBVFun (hd : 2 ≤ Module.finrank ℝ E) (u : D1p0 μ ⊤ 1) :
    (toDotBVFun (μ := μ) hd u : E → ℝ) =ᵐ[μ]
      D1p0.sobolevEmbeddingL ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm) u :=
  DotBV.coeFn_ofFunction _ _

private lemma toDotBVFun_add (hd : 2 ≤ Module.finrank ℝ E)
    (u v : D1p0 μ ⊤ 1) :
    toDotBVFun (μ := μ) hd (u + v) = toDotBVFun hd u + toDotBVFun hd v := by
  refine DotBV.ext ?_
  have hexp := (inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm
  have hae : (D1p0.sobolevEmbeddingL hexp (u + v) : E → ℝ) =ᵐ[μ]
      (D1p0.sobolevEmbeddingL hexp u : E → ℝ) + (D1p0.sobolevEmbeddingL hexp v : E → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ, map_add] using
      Lp.coeFn_add (D1p0.sobolevEmbeddingL hexp u) (D1p0.sobolevEmbeddingL hexp v)
  exact (coeFn_toDotBVFun hd _).trans (hae.trans
    (((coeFn_toDotBVFun hd u).symm.add (coeFn_toDotBVFun hd v).symm).trans
      (DotBV.coeFn_add _ _).symm))

private lemma toDotBVFun_smul (hd : 2 ≤ Module.finrank ℝ E) (c : ℝ)
    (u : D1p0 μ ⊤ 1) :
    toDotBVFun (μ := μ) hd (c • u) = c • toDotBVFun hd u := by
  refine DotBV.ext ?_
  have hexp := (inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm
  have hae : (D1p0.sobolevEmbeddingL hexp (c • u) : E → ℝ) =ᵐ[μ]
      c • (D1p0.sobolevEmbeddingL hexp u : E → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ, map_smul] using
      Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp u)
  exact (coeFn_toDotBVFun hd _).trans (hae.trans
    (((coeFn_toDotBVFun hd u).symm.const_smul c).trans (DotBV.coeFn_smul c _).symm))

private lemma norm_toDotBVFun (hd : 2 ≤ Module.finrank ℝ E)
    (u : D1p0 μ ⊤ 1) : ‖toDotBVFun (μ := μ) hd u‖ = ‖u‖ := by
  rw [toDotBVFun, DotBV.norm_def, DotBV.totalVariationOn_ofFunction,
    totalVariationOn_sobolevEmbeddingL hd u, toReal_eNorm, Submodule.norm_coe]
end D1p0Embedding
end BoundedVariation
namespace TauCeti.D1p0

open Bornology BoundedVariation Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
/-- **Isometric embedding `D^{1,1}_0(E, μ) →ₗᵢ[ℝ] DotBV(E, μ)` (`2 ≤ finrank ℝ E`).**
Sends `u ∈ D^{1,1}_0(E, μ)` to the `DotBV` class of its Sobolev embedding representative
`D1p0.sobolevEmbeddingL` in `L^{1*}(E, μ)`. Its `DotBV` norm equals `∫_E ‖∇u‖ dμ = ‖u‖`. -/
def toDotBVₗᵢ [Nontrivial E] (hd : 2 ≤ Module.finrank ℝ E) :
    D1p0 μ ⊤ 1 →ₗᵢ[ℝ] DotBV μ where
  toFun := toDotBVFun hd
  map_add' := toDotBVFun_add hd
  map_smul' := toDotBVFun_smul hd
  norm_map' := norm_toDotBVFun hd

/-- `D1p0.toDotBVₗᵢ` is almost everywhere equal to the Sobolev embedding representative. -/
theorem coeFn_toDotBVₗᵢ [Nontrivial E] (hd : 2 ≤ Module.finrank ℝ E) (u : D1p0 μ ⊤ 1) :
    (D1p0.toDotBVₗᵢ (μ := μ) hd u : E → ℝ) =ᵐ[μ]
      D1p0.sobolevEmbeddingL ((inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm) u :=
  coeFn_toDotBVFun hd u

/-- On test functions, `D1p0.toDotBVₗᵢ` returns the `DotBV` class of the test function itself. -/
theorem toDotBVₗᵢ_ofTestFunctionₗ [Nontrivial E] (hd : 2 ≤ Module.finrank ℝ E)
    (phi : 𝓓((⊤ : Opens E), ℝ)) :
    D1p0.toDotBVₗᵢ (μ := μ) hd (D1p0.ofTestFunctionₗ μ ⊤ 1 phi) =
      DotBV.ofFunction (phi : E → ℝ)
        ((phi.contDiff.of_le (by simp)).memDotBV_of_hasCompactSupport phi.hasCompactSupport) := by
  refine DotBV.ext ((coeFn_toDotBVₗᵢ hd _).trans ?_)
  rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ (dotBVSobolevExp_ne_top _)]
  have h1 : (testFunctionLp (mu := μ) (dotBVSobolevExp (Module.finrank ℝ E)) phi : E → ℝ) =ᵐ[μ]
      phi := by
    have hmem : ∀ᵐ x ∂μ.restrict (⊤ : Opens E),
        (testFunctionLp (mu := μ) (dotBVSobolevExp (Module.finrank ℝ E)) phi : E → ℝ) x = phi x :=
      testFunctionLp_apply_ae (mu := μ) (dotBVSobolevExp (Module.finrank ℝ E)) phi
    exact (ae_restrict_iff' MeasurableSet.univ).1 hmem |>.mono fun x hx ↦ hx trivial
  exact h1.trans (DotBV.coeFn_ofFunction _ _).symm

/-- `D1p0.toDotBVₗᵢ` intertwines `D1p0.dilate` with spatial dilation on `DotBV`. -/
theorem toDotBVₗᵢ_dilate [Nontrivial E] (hd : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (u : D1p0 μ ⊤ 1) :
    (D1p0.toDotBVₗᵢ (μ := μ) hd (D1p0.dilate μ (1 : ℝ≥0∞) r hr u) : E → ℝ) =ᵐ[μ]
      fun x ↦ r ^ (1 - (Module.finrank ℝ E : ℝ)) * (D1p0.toDotBVₗᵢ (μ := μ) hd u) (r⁻¹ • x) := by
  have hexp := (inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm
  have h1 : (D1p0.toDotBVₗᵢ (μ := μ) hd (D1p0.dilate μ (1 : ℝ≥0∞) r hr u) : E → ℝ) =ᵐ[μ]
      D1p0.sobolevEmbeddingL hexp (D1p0.dilate μ (1 : ℝ≥0∞) r hr u) := coeFn_toDotBVₗᵢ hd _
  rw [D1p0.sobolevEmbeddingL_dilate (dotBVSobolevExp_ne_top _) hexp hr u] at h1
  let _ := Fact.mk (one_le_dotBVSobolevExp hd)
  have h2 : (Measure.dilateLp (μ.restrict (⊤ : Opens E)) ℝ (dotBVSobolevExp (Module.finrank ℝ E))
        r hr (D1p0.sobolevEmbeddingL hexp u) : E → ℝ) =ᵐ[μ]
      fun x ↦ r ^ (-((Module.finrank ℝ E : ℝ) / (dotBVSobolevExp (Module.finrank ℝ E)).toReal)) •
        (D1p0.sobolevEmbeddingL hexp u) (r⁻¹ • x) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Measure.coeFn_dilateLp
      (μ := μ.restrict (⊤ : Opens E)) (𝕜 := ℝ) (p := dotBVSobolevExp (Module.finrank ℝ E)) hr
      (D1p0.sobolevEmbeddingL hexp u)
  have hexp_eq : -((Module.finrank ℝ E : ℝ) / (dotBVSobolevExp (Module.finrank ℝ E)).toReal) =
      1 - (Module.finrank ℝ E : ℝ) := by
    rw [toReal_dotBVSobolevExp]
    have hd0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by
      have : 2 ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
      linarith
    field_simp [hd0]; ring
  refine h1.trans (h2.trans ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hr.ne')).ae_eq_comp
    (coeFn_toDotBVₗᵢ hd u)] with x hx
  simp only [Function.comp_apply] at hx
  rw [hexp_eq, smul_eq_mul, hx]

/-- `D1p0.toDotBVₗᵢ` intertwines dyadic `D1p0.dilate` with `DotBV.scaleShift j 0`. -/
theorem toDotBVₗᵢ_dilate_zpow [Nontrivial E] (hd : 2 ≤ Module.finrank ℝ E) (j : ℤ)
    (u : D1p0 μ ⊤ 1) :
    D1p0.toDotBVₗᵢ (μ := μ) hd
        (D1p0.dilate μ (1 : ℝ≥0∞) ((2 : ℝ) ^ (-j)) (zpow_pos two_pos _) u) =
      DotBV.scaleShift j 0 (D1p0.toDotBVₗᵢ (μ := μ) hd u) := by
  refine DotBV.ext ((toDotBVₗᵢ_dilate hd (zpow_pos two_pos _) u).trans
    (Filter.EventuallyEq.trans ?_ (DotBV.scaleShift_apply_ae j 0 _).symm))
  filter_upwards with x
  simp only [dotBVScaleShiftFun_apply, sub_zero]
  rw [← zpow_neg, neg_neg]; congr 1
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
  congr 1; push_cast; ring

/-- `D1p0.toDotBVₗᵢ` intertwines `D1p0.translate` with `DotBV.scaleShift 0 (-h)`. -/
theorem toDotBVₗᵢ_translate [Nontrivial E] (hd : 2 ≤ Module.finrank ℝ E) (h : E)
    (u : D1p0 μ ⊤ 1) :
    D1p0.toDotBVₗᵢ (μ := μ) hd (D1p0.translate μ (1 : ℝ≥0∞) h u) =
      DotBV.scaleShift 0 (-h) (D1p0.toDotBVₗᵢ (μ := μ) hd u) := by
  refine DotBV.ext ?_
  have hexp := (inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm
  have h1 : (D1p0.toDotBVₗᵢ (μ := μ) hd (D1p0.translate μ (1 : ℝ≥0∞) h u) : E → ℝ) =ᵐ[μ]
      D1p0.sobolevEmbeddingL hexp (D1p0.translate μ (1 : ℝ≥0∞) h u) := coeFn_toDotBVₗᵢ hd _
  rw [D1p0.sobolevEmbeddingL_translate (dotBVSobolevExp_ne_top _) hexp h u] at h1
  let _ := Fact.mk (one_le_dotBVSobolevExp hd)
  have h2 : (Measure.translateLp (μ.restrict (⊤ : Opens E))
        (dotBVSobolevExp (Module.finrank ℝ E)) h (D1p0.sobolevEmbeddingL hexp u) : E → ℝ) =ᵐ[μ]
      (D1p0.sobolevEmbeddingL hexp u : E → ℝ) ∘ (· + h) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Measure.coeFn_translateLp
      (mu := μ.restrict (⊤ : Opens E)) (p := dotBVSobolevExp (Module.finrank ℝ E)) h
      (D1p0.sobolevEmbeddingL hexp u)
  have h3 : (D1p0.sobolevEmbeddingL hexp u : E → ℝ) ∘ (· + h) =ᵐ[μ]
      dotBVScaleShiftFun (Module.finrank ℝ E) 0 (-h) (D1p0.toDotBVₗᵢ (μ := μ) hd u) := by
    filter_upwards [(measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp
      (coeFn_toDotBVₗᵢ hd u)] with x hx
    simp only [Function.comp_apply, dotBVScaleShiftFun_apply, mul_zero, zpow_zero, one_mul,
      one_smul, sub_neg_eq_add] at hx ⊢
    exact hx.symm
  exact h1.trans (h2.trans (h3.trans (DotBV.scaleShift_apply_ae 0 (-h) _).symm))
end TauCeti.D1p0
namespace BoundedVariation

open MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal InnerProductSpace NNReal Topology
/-- Concrete non-vacuity witness for `D1p0.toDotBVₗᵢ` on `EuclideanSpace ℝ (Fin 2)`:
a smooth radial bump defines a nonzero element `u ∈ D^{1,1}_0(ℝ²)` whose image in `DotBV(ℝ²)`
is nonzero with strictly positive equal norm and belongs to `L^{2, 1}(ℝ²)`. -/
theorem exists_nonzero_d1p0_toDotBV_euclideanTwo :
    ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 1,
      let hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [finrank_euclideanSpace_fin]
      u ≠ 0 ∧ D1p0.toDotBVₗᵢ hd u ≠ 0 ∧ ‖D1p0.toDotBVₗᵢ hd u‖ = ‖u‖ ∧
      0 < ‖D1p0.toDotBVₗᵢ hd u‖ ∧
      MemLorentz (D1p0.toDotBVₗᵢ hd u : EuclideanSpace ℝ (Fin 2) → ℝ) 2 1 volume := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ _ ↦ Opens.mem_top _⟩
  let u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 1 :=
    D1p0.ofTestFunctionₗ volume ⊤ 1 φ
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [finrank_euclideanSpace_fin]
  have himg : D1p0.toDotBVₗᵢ hd u ≠ 0 := fun h0 ↦ by
    have hmem : MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin 2))) (φ : _ → ℝ) :=
      (φ.contDiff.of_le (by simp)).memDotBV_of_hasCompactSupport φ.hasCompactSupport
    have hb : (DotBV.ofFunction (φ : _ → ℝ) hmem : _ → ℝ) =ᵐ[volume]
        (0 : DotBV (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
      rw [← D1p0.toDotBVₗᵢ_ofTestFunctionₗ hd φ, h0]
    have h1 := (DotBV.coeFn_ofFunction (φ : _ → ℝ) hmem).symm.trans (hb.trans DotBV.coeFn_zero)
    have hfalse : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 1),
        False := by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h1] with x hx hx0
      exact one_ne_zero ((χ.one_of_mem_closedBall (ball_subset_closedBall hx)).symm.trans hx0)
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).ne'
      (by simpa [ae_iff] using hfalse)
  have hlor : MemLorentz (D1p0.toDotBVₗᵢ hd u : EuclideanSpace ℝ (Fin 2) → ℝ) 2 1 volume := by
    have hexp : dotBVSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
      rw [finrank_euclideanSpace_fin, dotBVSobolevExp_def]; norm_num
    simpa only [hexp] using DotBV.memLorentz_oneStar_one hd (D1p0.toDotBVₗᵢ hd u)
  exact ⟨u, fun h0 ↦ himg (by rw [h0, map_zero]), himg, (D1p0.toDotBVₗᵢ hd).norm_map u,
    norm_pos_iff.mpr himg, hlor⟩
end BoundedVariation
