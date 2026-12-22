module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Uniform Sphere Cap Tail Bounds and Isodiametric Measure Bounds

Quantitative lower and upper measure estimates for the uniform probability measure
`TauCeti.Probability.uniformSphereMeasure E` on the unit sphere `Metric.sphere (0 : E) 1` of a
finite-dimensional real inner product space `E`:

1. **Atomlessness, equator nullity, and hemisphere measure (`dim E ≥ 2`)**: every singleton and
   every equator orthogonal to a nonzero vector has uniform sphere measure `0`, so
   `uniformSphereMeasure E` is atomless (`MeasureTheory.NullSingletonClass` and
   `MeasureTheory.IsAtomless`), and every open and closed hemisphere has measure `1 / 2`.
2. **Symmetric-Beta density peak and spherical cap / chordal-distance lower bounds (`dim E ≥ 3`)**:
   using `TauCeti.Probability.map_inner_uniformSphereMeasure`,
   `TauCeti.Probability.betaMeasure_map_centered_eq_withDensity`, and Gautschi's inequality
   `Metric.Gamma_add_half_div_Gamma_le_sqrt`, the centered Beta density is bounded above by
   `√((d - 1) / (2π)) ≤ √(d / (2π))`. Subtracting the slab measure on `(0, t]` from the hemisphere
   measure `1 / 2` yields the open-cap lower bound
   `1 / 2 - √(d / (2π)) * t ≤ (uniformSphereMeasure E {x | t < ⟪v, x⟫}).toReal`, the chordal-ball
   lower bound `1 / 2 - √(d / π) * μ ≤ (uniformSphereMeasure E {x | ‖x - y‖ < √2 - μ}).toReal`,
   and its Tonelli product-measure counterpart.
3. **Radial-cone diameter bound and Euclidean isodiametric upper bound**: for any subset `A` of the
   unit sphere with pairwise distances at most `D ≥ 1`, every pair of points in the radial cone
   `[0, 1] • A` has distance at most `D`. Identifying `volume (Ioo 0 1 • A)` with
   `uniformSphereMeasure E A * volume (ball 0 1)` on `closure A` and applying the Euclidean
   isodiametric inequality yields `uniformSphereMeasure E A ≤ ENNReal.ofReal ((D / 2) ^ d)` and
   `(uniformSphereMeasure E A).toReal ≤ (D / 2) ^ d` with no measurability hypothesis on `A`.
4. **Concrete witnesses and sharpness**: positive lower and nontrivial upper bounds on `S² ⊆ ℝ³`,
   together with a singleton witness on `S¹ ⊆ ℝ²` showing that the condition `1 ≤ D` is sharp for
   the radial-cone diameter estimate.

## Main declarations

* `TauCeti.Probability.uniformSphereMeasure_singleton`,
  `TauCeti.Probability.nullSingletonClass_uniformSphereMeasure`,
  `TauCeti.Probability.isAtomless_uniformSphereMeasure`,
  `TauCeti.Probability.uniformSphereMeasure_inner_eq_zero`,
  `TauCeti.Probability.uniformSphereMeasure_inner_gt_zero`,
  `TauCeti.Probability.uniformSphereMeasure_openHemisphere`,
  `TauCeti.Probability.uniformSphereMeasure_closedHemisphere`: singleton and equator nullity,
  atomlessness, and exact hemisphere measures in dimension `d ≥ 2`.
* `TauCeti.Probability.inv_beta_one_half_le_sqrt_div_pi`,
  `TauCeti.Probability.uniformSphereMeasure_inner_Ioc_le`,
  `TauCeti.Probability.uniformSphereMeasure_inner_gt_ge_pred`,
  `TauCeti.Probability.uniformSphereMeasure_inner_gt_ge`,
  `TauCeti.Probability.uniformSphereMeasure_openSphericalCap_ge`,
  `TauCeti.Probability.uniformSphereMeasure_dist_lt_ge`,
  `TauCeti.Probability.uniformSphereMeasure_prod_dist_lt_ge`: symmetric-Beta density peak bound,
  open spherical cap lower bounds, and chordal-distance lower bounds in dimension `d ≥ 3`.
* `TauCeti.Probability.dist_smul_le_of_dist_le`,
  `TauCeti.Probability.diam_Ioo_smul_sphere_le`,
  `TauCeti.Probability.diam_Ioc_smul_sphere_le`,
  `TauCeti.Probability.volume_Ioo_smul_sphere_eq`,
  `TauCeti.Probability.uniformSphereMeasure_le_ofReal_pow_of_diam_le`,
  `TauCeti.Probability.uniformSphereMeasure_toReal_le_pow_of_diam_le`,
  `TauCeti.Probability.uniformSphereMeasure_le_ofReal_diam_div_two_pow`: radial-cone diameter
  estimates and the isodiametric upper bound on `uniformSphereMeasure`.
* `TauCeti.Probability.exists_pos_lower_bound_dist_lt_euclideanFinThree`,
  `TauCeti.Probability.uniformSphereMeasure_closedBall_three_fourths_le_euclideanFinThree`,
  `TauCeti.Probability.diam_Ioc_smul_singleton_euclideanFinTwo`: concrete witnesses on `ℝ³` and
  sharpness witness for `1 ≤ D` on `ℝ²`.

## References

* M. Mateljević, N. Mutavdžić, *The Boundary Schwarz lemma for harmonic and pluriharmonic
  mappings and some generalisations*, arXiv:2111.02384 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Pointwise InnerProductSpace

namespace TauCeti.Probability

/-! ### Atomlessness, Equator Nullity, and Hemisphere Measures -/

section AtomlessAndHemisphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `d ≥ 2`, every singleton on the unit sphere has uniform sphere measure zero. -/
theorem uniformSphereMeasure_singleton (hd : 2 ≤ Module.finrank ℝ E) (x : sphere (0 : E) 1) :
    uniformSphereMeasure E {x} = 0 := by
  have hsub : ({x} : Set (sphere (0 : E) 1)) ⊆
      (fun u : sphere (0 : E) 1 ↦ ⟪(x : E), (u : E)⟫_ℝ) ⁻¹' {1} := by
    intro u hu
    simp only [mem_singleton_iff] at hu
    subst hu
    simp [mem_preimage, norm_eq_of_mem_sphere]
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪(x : E), (u : E)⟫_ℝ) := by fun_prop
  have hle : uniformSphereMeasure E {x} ≤
      ((uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪(x : E), (u : E)⟫_ℝ)) {1} := by
    rw [Measure.map_apply hmeas (measurableSet_singleton 1)]
    exact measure_mono hsub
  rw [map_inner_uniformSphereMeasure hd (x : E), norm_eq_of_mem_sphere x] at hle
  have hpre : (fun y : ℝ ↦ (1 : ℝ) * (-1 + 2 * y)) ⁻¹' {1} = {1} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro hy <;> linarith
  have hzero : (betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
      (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun y : ℝ ↦ (1 : ℝ) * (-1 + 2 * y)) {1} = 0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1), hpre,
      betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton 1),
      Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)

/-- In dimension `d ≥ 2`, `uniformSphereMeasure E` vanishes on singletons. -/
theorem nullSingletonClass_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) :
    NullSingletonClass (uniformSphereMeasure E) :=
  ⟨uniformSphereMeasure_singleton hd⟩

/-- In dimension `d ≥ 2`, `uniformSphereMeasure E` is atomless (`MeasureTheory.IsAtomless`). -/
theorem isAtomless_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) :
    IsAtomless (uniformSphereMeasure E) :=
  isAtomless_iff_nullSingletonClass.mpr (nullSingletonClass_uniformSphereMeasure hd)

/-- In dimension `d ≥ 2`, the equator `{x | ⟪v, x⟫ = 0}` orthogonal to any nonzero vector `v` has
uniform sphere measure zero. -/
theorem uniformSphereMeasure_inner_eq_zero (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫_ℝ = 0} = 0 := by
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫_ℝ = 0} =
      (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) ⁻¹' {0} := rfl
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton 0),
    map_inner_uniformSphereMeasure hd v,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpre : (fun y : ℝ ↦ ‖v‖ * (-1 + 2 * y)) ⁻¹' {0} = {1 / 2} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mul_eq_zero, hv_pos.ne', false_or]
    constructor <;> intro hy <;> linarith
  rw [hpre, betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

/-- In dimension `d ≥ 2`, the open hemisphere `{x | 0 < ⟪v, x⟫}` determined by any nonzero vector
`v` has uniform sphere measure `1 / 2`. -/
theorem uniformSphereMeasure_inner_gt_zero (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | 0 < ⟪v, (x : E)⟫_ℝ} = 1 / 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let σ := uniformSphereMeasure E
  let P : Set (sphere (0 : E) 1) := {x | 0 < ⟪v, (x : E)⟫_ℝ}
  let N : Set (sphere (0 : E) 1) := {x | ⟪v, (x : E)⟫_ℝ < 0}
  let Z : Set (sphere (0 : E) 1) := {x | ⟪v, (x : E)⟫_ℝ = 0}
  have hP_meas : MeasurableSet P :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal) |>.measurableSet
  have hN_meas : MeasurableSet N :=
    isOpen_lt (continuous_const.inner continuous_subtypeVal) continuous_const |>.measurableSet
  have hZ_meas : MeasurableSet Z :=
    isClosed_eq (continuous_const.inner continuous_subtypeVal) continuous_const |>.measurableSet
  have hPN : σ N = σ P := by
    let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hpre : g ⁻¹' P = N := by
      ext x
      have hgx : (g x : E) = -(x : E) := rfl
      simp only [mem_preimage, P, N, mem_ofPred_eq, hgx, inner_neg_right]
      constructor <;> intro hx <;> linarith
    rw [← hpre, ← Measure.map_apply hg hP_meas]
    exact congrArg (· P) f.map_uniformSphereMeasure
  have hdisj_PN : Disjoint P N :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_lt_of_gt (show 0 < ⟪v, (_ : E)⟫_ℝ from hx₁) (show ⟪v, (_ : E)⟫_ℝ < 0 from hx₂)
  have hdisj_PNZ : Disjoint (P ∪ N) Z :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases hx₁ with h | h
      · exact (show 0 < ⟪v, (_ : E)⟫_ℝ from h).ne' hx₂
      · exact (show ⟪v, (_ : E)⟫_ℝ < 0 from h).ne hx₂
  have hunion : P ∪ N ∪ Z = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, P, N, Z, mem_ofPred_eq]
    rcases lt_trichotomy 0 ⟪v, (x : E)⟫_ℝ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hsum : σ P + σ P = 1 := by
    have h1 : σ (P ∪ N ∪ Z) = 1 := by rw [hunion, measure_univ]
    rw [measure_union hdisj_PNZ hZ_meas, measure_union hdisj_PN hN_meas,
      uniformSphereMeasure_inner_eq_zero hd hv, add_zero, hPN] at h1
    exact h1
  have h2 : (2 : ℝ≥0∞) * σ P = 1 := by rw [two_mul, hsum]
  rw [ENNReal.eq_div_iff (by norm_num) ENNReal.ofNat_ne_top]
  exact h2

/-- In dimension `d ≥ 2`, `Metric.openHemisphere v` has uniform sphere measure `1 / 2` for every
nonzero vector `v`. -/
theorem uniformSphereMeasure_openHemisphere (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    uniformSphereMeasure E (Metric.openHemisphere v) = 1 / 2 := by
  have hset : Metric.openHemisphere v = {x : sphere (0 : E) 1 | 0 < ⟪v, (x : E)⟫_ℝ} := by
    ext x
    simp only [Metric.mem_openHemisphere, mem_ofPred_eq, real_inner_comm]
  rw [hset, uniformSphereMeasure_inner_gt_zero hd hv]

/-- In dimension `d ≥ 2`, `Metric.closedHemisphere v` has uniform sphere measure `1 / 2` for every
nonzero vector `v`. -/
theorem uniformSphereMeasure_closedHemisphere (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    uniformSphereMeasure E (Metric.closedHemisphere v) = 1 / 2 := by
  have hunion : Metric.closedHemisphere v =
      Metric.openHemisphere v ∪ {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫_ℝ = 0} := by
    ext x
    simp only [Metric.mem_closedHemisphere, mem_union, Metric.mem_openHemisphere, mem_ofPred_eq]
    rw [real_inner_comm (x : E) v, le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Metric.openHemisphere v)
      {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫_ℝ = 0} :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Metric.mem_openHemisphere, real_inner_comm] at hx₁
      exact hx₁.ne' hx₂
  have hZ_meas : MeasurableSet {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_subtypeVal) continuous_const |>.measurableSet
  rw [hunion, measure_union hdisj hZ_meas, uniformSphereMeasure_openHemisphere hd hv,
    uniformSphereMeasure_inner_eq_zero hd hv, add_zero]

end AtomlessAndHemisphere

/-! ### Symmetric-Beta Density Peak Bound and Spherical Cap / Chordal Lower Bounds -/

section CapAndChordalLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gautschi upper bound for the reciprocal central Beta value `1 / B(1 / 2, a)`: for every
`a > 0`, `1 / ProbabilityTheory.beta (1 / 2) a ≤ √(a / π)`. -/
theorem inv_beta_one_half_le_sqrt_div_pi {a : ℝ} (ha : 0 < a) :
    1 / ProbabilityTheory.beta (1 / 2) a ≤ Real.sqrt (a / Real.pi) := by
  have hG := Metric.Gamma_add_half_div_Gamma_le_sqrt ha
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGap : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hbeta : 1 / ProbabilityTheory.beta (1 / 2) a =
      (Real.Gamma (a + 1 / 2) / Real.Gamma a) / Real.sqrt Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) a]
    field_simp [hpi.ne', hGa.ne', hGap.ne']
  rw [hbeta, Real.sqrt_div ha.le]
  exact div_le_div_of_nonneg_right hG hpi.le

/-- In dimension `d ≥ 3`, for any unit vector `v` and any `t ≥ 0`, the equatorial slab
`{x | 0 < ⟪v, x⟫ ≤ t}` has uniform sphere measure at most `√((d - 1) / (2π)) * t`. -/
theorem uniformSphereMeasure_inner_Ioc_le (hd : 3 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E
        {x : sphere (0 : E) 1 | 0 < ⟪v, (x : E)⟫_ℝ ∧ ⟪v, (x : E)⟫_ℝ ≤ t}).toReal ≤
      Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / (2 * Real.pi)) * t := by
  set d : ℕ := Module.finrank ℝ E
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_ge : (1 : ℝ) ≤ a := by simp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | 0 < ⟪v, (x : E)⟫_ℝ ∧ ⟪v, (x : E)⟫_ℝ ≤ t} =
      (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) ⁻¹' Ioc 0 t := rfl
  have hlaw : (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) =
      (betaMeasure a a).map (fun x ↦ -1 + 2 * x) := by
    rw [map_inner_uniformSphereMeasure (by omega) v, hv]
    simp only [one_mul, a, d]
  have hpeak : ∀ z : ℝ,
      (Ioo (-1 : ℝ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a)) z ≤
      ENNReal.ofReal (Real.sqrt (a / Real.pi)) := by
    intro z
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_nn : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hsub_le : 1 - z ^ 2 ≤ 1 := by nlinarith
      have hrpow_le : (1 - z ^ 2) ^ (a - 1) ≤ 1 :=
        Real.rpow_le_one hsub_nn hsub_le (by linarith)
      have hb_pos : 0 < ProbabilityTheory.beta (1 / 2) a :=
        ProbabilityTheory.beta_pos (by norm_num) ha_pos
      calc (1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a
          ≤ 1 / ProbabilityTheory.beta (1 / 2) a :=
            div_le_div_of_nonneg_right hrpow_le hb_pos.le
        _ ≤ Real.sqrt (a / Real.pi) := inv_beta_one_half_le_sqrt_div_pi ha_pos
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hle_enn : uniformSphereMeasure E
      {x : sphere (0 : E) 1 | 0 < ⟪v, (x : E)⟫_ℝ ∧ ⟪v, (x : E)⟫_ℝ ≤ t} ≤
      ENNReal.ofReal (Real.sqrt (a / Real.pi) * t) := by
    rw [hset, ← Measure.map_apply hmeas measurableSet_Ioc, hlaw,
      betaMeasure_map_centered_eq_withDensity, withDensity_apply _ measurableSet_Ioc]
    calc ∫⁻ z in Ioc (0 : ℝ) t,
            (Ioo (-1 : ℝ) 1).indicator
              (fun z ↦ ENNReal.ofReal
                ((1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a)) z
        ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.sqrt (a / Real.pi)) :=
          lintegral_mono hpeak
      _ = ENNReal.ofReal (Real.sqrt (a / Real.pi)) * volume (Ioc (0 : ℝ) t) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (Real.sqrt (a / Real.pi) * t) := by
          rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) ht)] at hreal
  simpa only [a, div_div] using hreal

/-- Sharp open spherical cap lower bound in dimension `d ≥ 3`: for any unit vector `v` and any
`t ≥ 0`,
`1 / 2 - √((d - 1) / (2π)) * t ≤ (uniformSphereMeasure E {x | t < ⟪v, x⟫}).toReal`. -/
theorem uniformSphereMeasure_inner_gt_ge_pred (hd : 3 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 - Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / (2 * Real.pi)) * t ≤
      (uniformSphereMeasure E {x : sphere (0 : E) 1 | t < ⟪v, (x : E)⟫_ℝ}).toReal := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  let σ := uniformSphereMeasure E
  let H : Set (sphere (0 : E) 1) := {x | 0 < ⟪v, (x : E)⟫_ℝ}
  let S : Set (sphere (0 : E) 1) := {x | 0 < ⟪v, (x : E)⟫_ℝ ∧ ⟪v, (x : E)⟫_ℝ ≤ t}
  let C : Set (sphere (0 : E) 1) := {x | t < ⟪v, (x : E)⟫_ℝ}
  have hC_meas : MeasurableSet C :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal) |>.measurableSet
  have hdisj : Disjoint S C :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂
  have hunion : S ∪ C = H := by
    ext x
    simp only [mem_union, S, C, H, mem_ofPred_eq]
    constructor
    · rintro (⟨h0, _⟩ | ht_lt)
      · exact h0
      · exact lt_of_le_of_lt ht ht_lt
    · intro h0
      rcases le_or_gt ⟪v, (x : E)⟫_ℝ t with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr hgt
  have hadd : (σ S).toReal + (σ C).toReal = 1 / 2 := by
    have h1 : σ S + σ C = 1 / 2 := by
      rw [← measure_union hdisj hC_meas, hunion]
      exact uniformSphereMeasure_inner_gt_zero (by omega) hv_ne
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top σ S) (measure_ne_top σ C),
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h2
    exact h2
  have hslab := uniformSphereMeasure_inner_Ioc_le hd hv ht
  linarith

/-- Open spherical cap lower bound in dimension `d ≥ 3`: for any unit vector `v` and any `t ≥ 0`,
`1 / 2 - √(d / (2π)) * t ≤ (uniformSphereMeasure E {x | t < ⟪v, x⟫}).toReal`. -/
theorem uniformSphereMeasure_inner_gt_ge (hd : 3 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 - Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) * t ≤
      (uniformSphereMeasure E {x : sphere (0 : E) 1 | t < ⟪v, (x : E)⟫_ℝ}).toReal := by
  have hsqrt : Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / (2 * Real.pi)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hsqrt ht
  linarith [uniformSphereMeasure_inner_gt_ge_pred hd hv ht]

/-- Open spherical cap lower bound stated directly on `Metric.openSphericalCap v t` for `dim E ≥ 3`,
`‖v‖ = 1`, and `0 ≤ t`. -/
theorem uniformSphereMeasure_openSphericalCap_ge (hd : 3 ≤ Module.finrank ℝ E) {v : E}
    (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 - Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) * t ≤
      (uniformSphereMeasure E (Metric.openSphericalCap v t)).toReal := by
  have hset : Metric.openSphericalCap v t = {x : sphere (0 : E) 1 | t < ⟪v, (x : E)⟫_ℝ} := by
    ext x
    simp only [Metric.mem_openSphericalCap, mem_ofPred_eq, real_inner_comm]
  rw [hset]
  exact uniformSphereMeasure_inner_gt_ge hd hv ht

/-- Chordal-distance lower bound on the unit sphere in dimension `d ≥ 3`: for any `y ∈ S(E)` and
any `μ ≥ 0`,
`1 / 2 - √(d / π) * μ ≤ (uniformSphereMeasure E {x | ‖x - y‖ < √2 - μ}).toReal`. -/
theorem uniformSphereMeasure_dist_lt_ge (hd : 3 ≤ Module.finrank ℝ E) (y : sphere (0 : E) 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    1 / 2 - Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ ≤
      (uniformSphereMeasure E
        {x : sphere (0 : E) 1 | ‖(x : E) - (y : E)‖ < Real.sqrt 2 - μ}).toReal := by
  by_cases hμ2 : μ ≤ Real.sqrt 2
  · set t : ℝ := Real.sqrt 2 * μ - μ ^ 2 / 2
    have ht_nn : 0 ≤ t := by
      have : t = μ * (Real.sqrt 2 - μ / 2) := by ring
      rw [this]
      exact mul_nonneg hμ (by linarith [Real.sqrt_nonneg 2])
    have hset : {x : sphere (0 : E) 1 | ‖(x : E) - (y : E)‖ < Real.sqrt 2 - μ} =
        {x : sphere (0 : E) 1 | t < ⟪(y : E), (x : E)⟫_ℝ} := by
      ext x
      simp only [mem_ofPred_eq]
      rw [← sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr hμ2)]
      have hdist : ‖(x : E) - (y : E)‖ ^ 2 = 2 * (1 - ⟪(y : E), (x : E)⟫_ℝ) := by
        simpa only [Subtype.dist_eq, dist_eq_norm, real_inner_comm] using
          Metric.dist_sq_unitSphere_eq x y
      have hsq : (Real.sqrt 2 - μ) ^ 2 = 2 - 2 * Real.sqrt 2 * μ + μ ^ 2 := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [hdist, hsq]
      simp only [t]
      constructor <;> intro h <;> linarith
    have hbound : Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) * t ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ := by
      have htle : t ≤ Real.sqrt 2 * μ := by
        simp only [t]
        nlinarith [sq_nonneg μ]
      calc Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) * t
          ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) * (Real.sqrt 2 * μ) :=
            mul_le_mul_of_nonneg_left htle (Real.sqrt_nonneg _)
        _ = Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ := by
            rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
            congr 2
            field_simp [Real.pi_pos.ne']
    rw [hset]
    linarith [uniformSphereMeasure_inner_gt_ge hd (norm_eq_of_mem_sphere y) ht_nn]
  · push Not at hμ2
    have hd_real : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
    have hdpi : (3 / 4 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / Real.pi := by
      have h1 : (3 / 4 : ℝ) ≤ 3 / Real.pi :=
        div_le_div_of_nonneg_left (by norm_num) Real.pi_pos Real.pi_lt_four.le
      exact h1.trans (div_le_div_of_nonneg_right hd_real Real.pi_pos.le)
    have hμsq : (2 : ℝ) ≤ μ ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hprod_sq : (1 / 2 : ℝ) ^ 2 ≤
        (Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ :=
      le_of_sq_le_sq hprod_sq (mul_nonneg (Real.sqrt_nonneg _) hμ)
    exact le_trans (by linarith) ENNReal.toReal_nonneg

/-- Product-measure chordal-distance lower bound on `S(E) × S(E)` in dimension `d ≥ 3`: for any
`μ ≥ 0`,
`1 / 2 - √(d / π) * μ ≤ ((σ.prod σ) {p | ‖p.1 - p.2‖ < √2 - μ}).toReal`. -/
theorem uniformSphereMeasure_prod_dist_lt_ge (hd : 3 ≤ Module.finrank ℝ E) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 / 2 - Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ ≤
      (((uniformSphereMeasure E).prod (uniformSphereMeasure E))
        {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
          ‖(p.1 : E) - (p.2 : E)‖ < Real.sqrt 2 - μ}).toReal := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let σ := uniformSphereMeasure E
  let S : Set (sphere (0 : E) 1 × sphere (0 : E) 1) :=
    {p | ‖(p.1 : E) - (p.2 : E)‖ < Real.sqrt 2 - μ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ‖(p.1 : E) - (p.2 : E)‖) :=
      (continuous_subtypeVal.comp continuous_fst).sub
        (continuous_subtypeVal.comp continuous_snd) |>.norm
    exact (isOpen_lt hcont continuous_const).measurableSet
  set c : ℝ := 1 / 2 - Real.sqrt ((Module.finrank ℝ E : ℝ) / Real.pi) * μ
  have hle_enn : ENNReal.ofReal c ≤ (σ.prod σ) S := by
    rw [Measure.prod_apply_symm hS_meas]
    calc ENNReal.ofReal c
        = ∫⁻ _ : sphere (0 : E) 1, ENNReal.ofReal c ∂σ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y : sphere (0 : E) 1, σ ((Prod.mk · y) ⁻¹' S) ∂σ := by
          refine lintegral_mono fun y ↦ ?_
          rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ _)]
          exact uniformSphereMeasure_dist_lt_ge hd y hμ
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (σ.prod σ) S)).mp hle_enn

end CapAndChordalLowerBounds

/-! ### Radial Cone Diameter and Euclidean Isodiametric Upper Bound -/

section IsodiametricUpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial-cone distance contraction: if two unit vectors `x, y ∈ S(E)` satisfy `dist x y ≤ D`
with `1 ≤ D`, then for all radii `r₁, r₂ ∈ [0, 1]`, `dist (r₁ • x) (r₂ • y) ≤ D`. -/
theorem dist_smul_le_of_dist_le {x y : sphere (0 : E) 1} {r₁ r₂ D : ℝ}
    (hr₁ : r₁ ∈ Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Icc (0 : ℝ) 1) (hD : 1 ≤ D)
    (hxy : dist (x : E) (y : E) ≤ D) :
    dist (r₁ • (x : E)) (r₂ • (y : E)) ≤ D := by
  have hD_nn : 0 ≤ D := by linarith
  have hdist_sq : dist (r₁ • (x : E)) (r₂ • (y : E)) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * ⟪(x : E), (y : E)⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr₁.1,
      Real.norm_of_nonneg hr₂.1, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one,
      mul_one, real_inner_smul_left, real_inner_smul_right]
    ring
  have hxy_sq : 2 - 2 * ⟪(x : E), (y : E)⟫_ℝ ≤ D ^ 2 := by
    have h1 : dist (x : E) (y : E) ^ 2 ≤ D ^ 2 :=
      (sq_le_sq₀ dist_nonneg hD_nn).mpr hxy
    have h2 : dist (x : E) (y : E) ^ 2 = 2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by
      simpa only [Subtype.dist_eq] using Metric.dist_sq_unitSphere_eq x y
    linarith
  have hD_sq : 1 ≤ D ^ 2 := by nlinarith
  have hr₂_sq : r₂ ^ 2 ≤ D ^ 2 := by nlinarith [hr₂.1, hr₂.2]
  have hid : D ^ 2 - (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * ⟪(x : E), (y : E)⟫_ℝ) =
      (1 - r₁) * (D ^ 2 - r₂ ^ 2) + r₁ * (1 - r₂) * (D ^ 2 - 1) +
        r₁ * r₂ * (D ^ 2 - (2 - 2 * ⟪(x : E), (y : E)⟫_ℝ)) +
        r₁ * (1 - r₁) + r₁ * r₂ * (1 - r₂) := by ring
  have hdiff_nn : 0 ≤ D ^ 2 - dist (r₁ • (x : E)) (r₂ • (y : E)) ^ 2 := by
    rw [hdist_sq, hid]
    have t1 : 0 ≤ (1 - r₁) * (D ^ 2 - r₂ ^ 2) := mul_nonneg (by linarith [hr₁.2]) (by linarith)
    have t2 : 0 ≤ r₁ * (1 - r₂) * (D ^ 2 - 1) :=
      mul_nonneg (mul_nonneg hr₁.1 (by linarith [hr₂.2])) (by linarith)
    have t3 : 0 ≤ r₁ * r₂ * (D ^ 2 - (2 - 2 * ⟪(x : E), (y : E)⟫_ℝ)) :=
      mul_nonneg (mul_nonneg hr₁.1 hr₂.1) (by linarith)
    have t4 : 0 ≤ r₁ * (1 - r₁) := mul_nonneg hr₁.1 (by linarith [hr₁.2])
    have t5 : 0 ≤ r₁ * r₂ * (1 - r₂) :=
      mul_nonneg (mul_nonneg hr₁.1 hr₂.1) (by linarith [hr₂.2])
    linarith
  exact (sq_le_sq₀ dist_nonneg hD_nn).mp (by linarith)

/-- If every pair of points in `A ⊆ S(E)` has distance at most `D` with `1 ≤ D`, then the open
radial cone `Ioo (0 : ℝ) 1 • A` has diameter at most `D`. -/
theorem diam_Ioo_smul_sphere_le {A : Set (sphere (0 : E) 1)} {D : ℝ} (hD : 1 ≤ D)
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist (x : E) (y : E) ≤ D) :
    Metric.diam (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' A)) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  rintro z₁ ⟨r₁, hr₁, _, ⟨x₁, hx₁, rfl⟩, rfl⟩ z₂ ⟨r₂, hr₂, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
  exact dist_smul_le_of_dist_le ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hr₂.1.le, hr₂.2.le⟩ hD (hA x₁ hx₁ x₂ hx₂)

/-- If every pair of points in `A ⊆ S(E)` has distance at most `D` with `1 ≤ D`, then the
half-open radial cone `Ioc (0 : ℝ) 1 • A` has diameter at most `D`. -/
theorem diam_Ioc_smul_sphere_le {A : Set (sphere (0 : E) 1)} {D : ℝ} (hD : 1 ≤ D)
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist (x : E) (y : E) ≤ D) :
    Metric.diam (Ioc (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' A)) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  rintro z₁ ⟨r₁, hr₁, _, ⟨x₁, hx₁, rfl⟩, rfl⟩ z₂ ⟨r₂, hr₂, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
  exact dist_smul_le_of_dist_le ⟨hr₁.1.le, hr₁.2⟩ ⟨hr₂.1.le, hr₂.2⟩ hD (hA x₁ hx₁ x₂ hx₂)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For every measurable subset `A` of the unit sphere `S(E)`, the Lebesgue volume of the open
radial cone `Ioo (0 : ℝ) 1 • A` equals `uniformSphereMeasure E A * volume (ball (0 : E) 1)`. -/
theorem volume_Ioo_smul_sphere_eq {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    volume (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' A)) =
      uniformSphereMeasure E A * volume (ball (0 : E) 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : E) 0] using x.property⟩
    have hAe : A = ∅ := Set.eq_empty_of_isEmpty A
    simp [hAe]
  · have hdim_ne : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hdim_top : (Module.finrank ℝ E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hσ₀ : (volume : Measure E).toSphere univ ≠ 0 :=
      Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
    have hσ : uniformSphereMeasure E A * (volume : Measure E).toSphere univ =
        (volume : Measure E).toSphere A := by
      rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, ← ENNReal.div_eq_inv_mul,
        ENNReal.div_mul_cancel hσ₀ (measure_ne_top _ _)]
    rw [Measure.toSphere_apply_univ, Measure.toSphere_apply' volume hA] at hσ
    have hmul : (Module.finrank ℝ E : ℝ≥0∞) *
        volume (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' A)) =
        (Module.finrank ℝ E : ℝ≥0∞) *
          (uniformSphereMeasure E A * volume (ball (0 : E) 1)) := by
      rw [← hσ]
      ring
    exact (ENNReal.mul_right_inj hdim_ne hdim_top).mp hmul

/-- **Isodiametric upper bound on `uniformSphereMeasure` (`ℝ≥0∞` form)**: if every pair of points
in an arbitrary (not necessarily measurable) set `A ⊆ S(E)` has distance at most `D` with `1 ≤ D`,
then `uniformSphereMeasure E A ≤ ENNReal.ofReal ((D / 2) ^ Module.finrank ℝ E)`. -/
theorem uniformSphereMeasure_le_ofReal_pow_of_diam_le (A : Set (sphere (0 : E) 1)) {D : ℝ}
    (hD : 1 ≤ D) (hA : ∀ x ∈ A, ∀ y ∈ A, dist (x : E) (y : E) ≤ D) :
    uniformSphereMeasure E A ≤ ENNReal.ofReal ((D / 2) ^ Module.finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : E) 0] using x.property⟩
    simp [Set.eq_empty_of_isEmpty A]
  · have hcl : ∀ x ∈ closure A, ∀ y ∈ closure A, dist (x : E) (y : E) ≤ D := by
      have h1 : ∀ y ∈ A, ∀ x ∈ closure A, dist (x : E) (y : E) ≤ D := fun y hy ↦
        closure_minimal (fun x hx ↦ hA x hx y hy)
          (isClosed_le (continuous_subtypeVal.dist continuous_const) continuous_const)
      intro x hx
      exact closure_minimal (fun y hy ↦ h1 y hy x hx)
        (isClosed_le (continuous_const.dist continuous_subtypeVal) continuous_const)
    let C : Set E := Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' closure A)
    have hC_sub : C ⊆ ball (0 : E) 1 := by
      rintro z ⟨r, hr, _, ⟨x, _, rfl⟩, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere x,
        mul_one]
      exact hr.2
    have hC_bdd : Bornology.IsBounded C := isBounded_ball.subset hC_sub
    have hdiam : Metric.diam C ≤ D := diam_Ioo_smul_sphere_le hD hcl
    have hiso := Measure.addHaar_le_ofReal_diam_div_two_pow_mul_addHaar_ball (volume : Measure E)
      hC_bdd
    have hpow : ENNReal.ofReal ((Metric.diam C / 2) ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal ((D / 2) ^ Module.finrank ℝ E) :=
      ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (div_nonneg Metric.diam_nonneg zero_le_two)
          (div_le_div_of_nonneg_right hdiam zero_le_two) _)
    have hmul : uniformSphereMeasure E (closure A) * volume (ball (0 : E) 1) ≤
        ENNReal.ofReal ((D / 2) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) := by
      rw [← volume_Ioo_smul_sphere_eq isClosed_closure.measurableSet]
      exact hiso.trans (mul_le_mul_left hpow _)
    have hcl_le : uniformSphereMeasure E (closure A) ≤
        ENNReal.ofReal ((D / 2) ^ Module.finrank ℝ E) :=
      (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : E) one_pos).ne'
        measure_ball_lt_top.ne).mp hmul
    exact (measure_mono subset_closure).trans hcl_le

/-- **Isodiametric upper bound on `uniformSphereMeasure` (real-valued form)**: if every pair of
points in an arbitrary set `A ⊆ S(E)` has distance at most `D` with `1 ≤ D`, then
`(uniformSphereMeasure E A).toReal ≤ (D / 2) ^ Module.finrank ℝ E`. -/
theorem uniformSphereMeasure_toReal_le_pow_of_diam_le (A : Set (sphere (0 : E) 1)) {D : ℝ}
    (hD : 1 ≤ D) (hA : ∀ x ∈ A, ∀ y ∈ A, dist (x : E) (y : E) ≤ D) :
    (uniformSphereMeasure E A).toReal ≤ (D / 2) ^ Module.finrank ℝ E := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (uniformSphereMeasure_le_ofReal_pow_of_diam_le A hD hA)
  rwa [ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)] at h

/-- **Isodiametric upper bound in terms of `Metric.diam A`**: if `A ⊆ S(E)` satisfies
`1 ≤ Metric.diam A`, then
`uniformSphereMeasure E A ≤ ENNReal.ofReal ((Metric.diam A / 2) ^ Module.finrank ℝ E)`. -/
theorem uniformSphereMeasure_le_ofReal_diam_div_two_pow {A : Set (sphere (0 : E) 1)}
    (hA : 1 ≤ Metric.diam A) :
    uniformSphereMeasure E A ≤ ENNReal.ofReal ((Metric.diam A / 2) ^ Module.finrank ℝ E) := by
  have hAbdd : Bornology.IsBounded A := by
    have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    exact isCompact_univ.isBounded.subset (subset_univ A)
  exact uniformSphereMeasure_le_ofReal_pow_of_diam_le A hA fun x hx y hy ↦ by
    simpa only [Subtype.dist_eq] using Metric.dist_le_diam_of_mem hAbdd hx hy

end IsodiametricUpperBound

/-! ### Concrete Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)` exercising `uniformSphereMeasure_dist_lt_ge`:
at `μ = 1 / 4`, the chordal ball `{x | ‖x - e₀‖ < √2 - 1 / 4}` has uniform sphere measure strictly
greater than `1 / 4`. -/
theorem exists_pos_lower_bound_dist_lt_euclideanFinThree :
    let y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    (1 / 4 : ℝ) <
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ <
            Real.sqrt 2 - 1 / 4}).toReal := by
  intro y
  have hlow := uniformSphereMeasure_dist_lt_ge (E := EuclideanSpace ℝ (Fin 3))
    (by simp) y (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [finrank_euclideanSpace_fin] at hlow
  have hlt : Real.sqrt ((3 : ℝ) / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact (div_lt_one Real.pi_pos).mpr Real.pi_gt_three
  linarith

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)` exercising
`uniformSphereMeasure_toReal_le_pow_of_diam_le`: the closed chordal ball of radius `3 / 4` around
`e₀` has uniform sphere measure at most `27 / 64`. -/
theorem uniformSphereMeasure_closedBall_three_fourths_le_euclideanFinThree :
    let y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (closedBall y (3 / 4))).toReal ≤ 27 / 64 := by
  intro y
  have hup := uniformSphereMeasure_toReal_le_pow_of_diam_le (E := EuclideanSpace ℝ (Fin 3))
    (closedBall y (3 / 4)) (D := 3 / 2) (by norm_num) fun x hx z hz ↦ by
      have hxy : dist (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤ 3 / 4 := by
        simpa only [mem_closedBall, Subtype.dist_eq] using hx
      have hzy : dist (z : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤ 3 / 4 := by
        simpa only [mem_closedBall, Subtype.dist_eq] using hz
      have htri := dist_triangle (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))
        (z : EuclideanSpace ℝ (Fin 3))
      rw [dist_comm (y : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 3))] at htri
      linarith
  rw [finrank_euclideanSpace_fin] at hup
  norm_num at hup
  exact hup

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)` showing that `1 ≤ D` cannot be weakened in
`diam_Ioc_smul_sphere_le`: the singleton `{e₀}` on `S¹` has diameter `0`, whereas its radial cone
`Ioc (0 : ℝ) 1 • {e₀}` has diameter `1`. -/
theorem diam_Ioc_smul_singleton_euclideanFinTwo :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    Metric.diam ({e₀} : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 0 ∧
      Metric.diam (Ioc (0 : ℝ) 1 •
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) ''
          ({e₀} : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))) = 1 := by
  intro e₀
  refine ⟨Metric.diam_singleton, le_antisymm ?_ ?_⟩
  · exact diam_Ioc_smul_sphere_le (D := 1) le_rfl fun x hx y hy ↦ by
      rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, dist_self]
      norm_num
  · let C : Set (EuclideanSpace ℝ (Fin 2)) :=
      Ioc (0 : ℝ) 1 •
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) ''
          ({e₀} : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))
    have hC_bdd : Bornology.IsBounded C := by
      refine isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1) |>.subset ?_
      rintro z ⟨r, hr, _, ⟨x, _, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
        norm_eq_of_mem_sphere x, mul_one]
      exact hr.2
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := min ε (1 / 2)
    have hr_pos : 0 < r := lt_min hε (by norm_num)
    have hr_le : r ≤ 1 := (min_le_right ε (1 / 2)).trans (by norm_num)
    have hr_le_eps : r ≤ ε := min_le_left ε (1 / 2)
    have hmem1 : (1 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 2)) ∈ C :=
      ⟨1, ⟨zero_lt_one, le_rfl⟩, (e₀ : EuclideanSpace ℝ (Fin 2)), ⟨e₀, mem_singleton e₀, rfl⟩, rfl⟩
    have hmemr : r • (e₀ : EuclideanSpace ℝ (Fin 2)) ∈ C :=
      ⟨r, ⟨hr_pos, hr_le⟩, (e₀ : EuclideanSpace ℝ (Fin 2)), ⟨e₀, mem_singleton e₀, rfl⟩, rfl⟩
    have hdist : dist ((1 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 2)))
        (r • (e₀ : EuclideanSpace ℝ (Fin 2))) = 1 - r := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_le),
        norm_eq_of_mem_sphere e₀, mul_one]
    have hle := Metric.dist_le_diam_of_mem hC_bdd hmem1 hmemr
    rw [hdist] at hle
    linarith

end Witnesses

end TauCeti.Probability
