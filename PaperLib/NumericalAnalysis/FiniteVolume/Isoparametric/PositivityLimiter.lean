module

public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Zhang–Shu Positivity-Preserving Limiter and Conservative Partition Remapping

Reusable numerical analysis infrastructure for Zhang–Shu cell-average-preserving
positivity-preserving polynomial/functional limiters and intersection-based conservative
partition remapping over finite measurable a.e.-disjoint partitions:

1. **Zhang–Shu positivity-preserving limiter** (`zhangShuTheta`, `zhangShuThetaRaw`,
   `zhangShuLimit`):
   - Safe thresholded parameter `zhangShuTheta uBar ε m` (returning `1` when `ε ≤ m` to avoid the
     `0 / 0` singularity at constant states `uBar = m`) alongside the raw formula
     `zhangShuThetaRaw uBar ε m = min 1 (|uBar - ε| / |uBar - m|)` and agreement
     `zhangShuTheta_eq_raw_of_lt` when `m < ε`.
   - Linear module convex-scaling operator
     `zhangShuLimit c₁ uBar θ u = θ • u + (1 - θ) • (uBar • c₁)` over arbitrary
     `[AddCommGroup E] [Module ℝ E]`, exact preservation of linear functionals
     (`zhangShuLimit_map_linear`, `map_zhangShuLimit_eq_of_map_eq`) and cell averages
     (`setIntegral_zhangShuLimit_eq`, `setAverage_zhangShuLimit`).
   - Positivity/lower-bound preservation for both `zhangShuTheta` and `zhangShuThetaRaw`
     (`le_zhangShuLimit_of_ge_min`, `le_zhangShuLimit_zhangShuThetaRaw_of_ge_min`,
     `le_map_zhangShuLimit_of_ge_min`), weighted-average minimum bounds
     (`min_le_avg_of_pos_weights`, `min_le_avg_of_strictPos_weights`,
     `min_le_sum_of_pos_weights_eq_one`), subcell quadrature lower bounds
     (`zhangShuLimit_subcell_sum_ge`, `zhangShuLimit_subcell_linear_sum_ge`), exact undershoot
     sharpness (`zhangShuLimit_at_min_eq_of_lt_of_le`, `zhangShuLimit_lt_of_gt_zhangShuTheta`),
     and accuracy perturbation bounds (`one_sub_zhangShuTheta_le_div_add`,
     `one_sub_zhangShuTheta_le`, `norm_zhangShuLimit_sub_le`).
2. **Conservative and positivity-preserving partition remapping** (`partitionRemappedAvg`):
   - Exact intersection-based remapped cell average on an arbitrary measurable space `(E, μ)`.
   - Mass conservation across two finite measurable a.e.-disjoint partitions covering the same
     domain a.e. (`partitionRemappedAvg_conservation`, `partitionRemappedAvg_conservation_avg`,
     `partitionRemappedAvg_conservation_integral`), exact field average preservation
     (`partitionRemappedAvg_field`), constant-state reproduction (`partitionRemappedAvg_const`),
     and lower/upper-bound preservation from intersection integral bounds
     (`le_partitionRemappedAvg_of_inter_ge`, `le_partitionRemappedAvg_of_mem_ge`,
     `partitionRemappedAvg_le_of_inter_le`, `partitionRemappedAvg_nonneg_of_inter_nonneg`).
3. **Private non-vacuity and sharpness witnesses**:
   - Undershoot-limiting sharpness, boundary and singularity comparison between `zhangShuTheta`
     and `zhangShuThetaRaw`, two-cell non-matching Lebesgue remapping, and non-conservation under
     overlapping or incomplete target partitions.

## Main declarations

- `PaperLib.NumericalAnalysis.Isoparametric.zhangShuTheta`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuTheta_def`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuThetaRaw`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuThetaRaw_def`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuLimit`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuLimit_def`.
- `PaperLib.NumericalAnalysis.Isoparametric.zhangShuTheta_eq_one_of_le`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuTheta_eq_raw_of_lt`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuTheta_mem_Icc`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuThetaRaw_mem_Icc`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuLimit_map_linear`,
  `PaperLib.NumericalAnalysis.Isoparametric.le_zhangShuLimit_of_ge_min`,
  `PaperLib.NumericalAnalysis.Isoparametric.le_zhangShuLimit_zhangShuThetaRaw_of_ge_min`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuLimit_le_of_le_theta`,
  `PaperLib.NumericalAnalysis.Isoparametric.min_le_avg_of_pos_weights`,
  `PaperLib.NumericalAnalysis.Isoparametric.min_le_avg_of_strictPos_weights`,
  `PaperLib.NumericalAnalysis.Isoparametric.min_le_sum_of_pos_weights_eq_one`,
  `PaperLib.NumericalAnalysis.Isoparametric.zhangShuLimit_subcell_sum_ge`,
  `PaperLib.NumericalAnalysis.Isoparametric.one_sub_zhangShuTheta_le_div_add`,
  `PaperLib.NumericalAnalysis.Isoparametric.one_sub_zhangShuTheta_le`,
  `PaperLib.NumericalAnalysis.Isoparametric.norm_zhangShuLimit_sub_le`.
- `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_def`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_conservation`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_conservation_avg`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_conservation_integral`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_field`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_const`,
  `PaperLib.NumericalAnalysis.Isoparametric.le_partitionRemappedAvg_of_inter_ge`,
  `PaperLib.NumericalAnalysis.Isoparametric.le_partitionRemappedAvg_of_mem_ge`,
  `PaperLib.NumericalAnalysis.Isoparametric.partitionRemappedAvg_le_of_inter_le`.

## References

- X. Zhang and C.-W. Shu, *On maximum-principle-satisfying high order schemes for scalar
  conservation laws*, J. Comput. Phys. (2010), `doi:10.1016/j.jcp.2009.12.030`.
- X. Zhang and C.-W. Shu, *On positivity-preserving high order discontinuous Galerkin schemes for
  compressible Euler equations on rectangular meshes*, J. Comput. Phys. (2010),
  `doi:10.1016/j.jcp.2010.08.016`.
- J. K. Dukowicz and J. W. Kodis, *Accurate Conservative Remapping (Rezoning) for Arbitrary
  Lagrangian-Eulerian Computations*, SIAM J. Sci. Stat. Comput. (1987), `doi:10.1137/0908037`.
- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, PA (2007), `doi:10.1137/1.9780898717839`.
- S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 2nd ed.,
  Springer-Verlag, New York (2002), `doi:10.1007/978-1-4757-3658-8`.
* Nuo Lei, Juan Cheng, Chi-Wang Shu, *A high-order, conservative and positivity-preserving
  intersection-based remapping method between meshes with isoparametric curvilinear cells*,
  arXiv:2506.18389 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace PaperLib.NumericalAnalysis.Isoparametric

/-! ### 1. Zhang–Shu Positivity-Preserving Limiter -/

section ZhangShuLimiter

/-- Zhang–Shu positivity-preserving scaling factor `θ ∈ [0, 1]` for cell average `uBar`,
target lower threshold `ε`, and cell minimum `m`. Returns `1` when `ε ≤ m` (avoiding `0 / 0`
at constant states `uBar = m`), and `min 1 (|uBar - ε| / |uBar - m|)` otherwise. -/
noncomputable def zhangShuTheta (uBar ε m : ℝ) : ℝ :=
  if ε ≤ m then 1 else min 1 (|uBar - ε| / |uBar - m|)

/-- Definitional unfolding of `zhangShuTheta`. -/
theorem zhangShuTheta_def (uBar ε m : ℝ) :
    zhangShuTheta uBar ε m = if ε ≤ m then 1 else min 1 (|uBar - ε| / |uBar - m|) := by rfl

/-- Raw Zhang–Shu scaling formula `min 1 (|uBar - ε| / |uBar - m|)` without the `ε ≤ m`
branch guard. -/
noncomputable def zhangShuThetaRaw (uBar ε m : ℝ) : ℝ :=
  min 1 (|uBar - ε| / |uBar - m|)

/-- Definitional unfolding of `zhangShuThetaRaw`. -/
theorem zhangShuThetaRaw_def (uBar ε m : ℝ) :
    zhangShuThetaRaw uBar ε m = min 1 (|uBar - ε| / |uBar - m|) := by rfl

/-- Zhang–Shu convex-scaling limiter `θ • u + (1 - θ) • (uBar • c₁)` compressing `u` toward the
constant state `uBar • c₁` in any real vector space `E`. -/
def zhangShuLimit {E : Type*} [AddCommGroup E] [Module ℝ E] (c₁ : E) (uBar θ : ℝ) (u : E) : E :=
  θ • u + (1 - θ) • (uBar • c₁)

/-- Definitional unfolding of `zhangShuLimit`. -/
theorem zhangShuLimit_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c₁ : E) (uBar θ : ℝ) (u : E) :
    zhangShuLimit c₁ uBar θ u = θ • u + (1 - θ) • (uBar • c₁) := by rfl

@[simp, grind =]
theorem zhangShuTheta_self (uBar ε : ℝ) : zhangShuTheta uBar ε ε = 1 := by
  simp only [zhangShuTheta_def, le_rfl, ↓reduceIte]

@[simp, grind =]
theorem zhangShuThetaRaw_self_left (uBar ε : ℝ) : zhangShuThetaRaw uBar ε uBar = 0 := by
  rw [zhangShuThetaRaw_def, sub_self, abs_zero, div_zero, min_eq_right zero_le_one]

section LimitAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp, grind =]
theorem zhangShuLimit_zero (c₁ : E) (uBar : ℝ) (u : E) :
    zhangShuLimit c₁ uBar 0 u = uBar • c₁ := by
  rw [zhangShuLimit_def, zero_smul, sub_zero, one_smul, zero_add]

@[simp, grind =]
theorem zhangShuLimit_one (c₁ : E) (uBar : ℝ) (u : E) :
    zhangShuLimit c₁ uBar 1 u = u := by
  rw [zhangShuLimit_def, one_smul, sub_self, zero_smul, add_zero]

@[simp, grind =]
theorem zhangShuLimit_const (c₁ : E) (uBar θ : ℝ) :
    zhangShuLimit c₁ uBar θ (uBar • c₁) = uBar • c₁ := by
  rw [zhangShuLimit_def]
  module

@[simp, grind =]
theorem zhangShuLimit_fun_apply {X F : Type*} [AddCommGroup F] [Module ℝ F]
    (c₁ : X → F) (uBar θ : ℝ) (u : X → F) (x : X) :
    zhangShuLimit c₁ uBar θ u x = zhangShuLimit (c₁ x) uBar θ (u x) := by rfl

/-- Scalar specialization of `zhangShuLimit` on `ℝ` with `c₁ = 1`. -/
theorem zhangShuLimit_real (uBar θ u : ℝ) :
    zhangShuLimit (1 : ℝ) uBar θ u = θ * u + (1 - θ) * uBar := by
  rw [zhangShuLimit_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]

/-- Fluctuation-damping form `uBar • c₁ + θ • (u - uBar • c₁)` of `zhangShuLimit`. -/
theorem zhangShuLimit_eq_add_smul (c₁ : E) (uBar θ : ℝ) (u : E) :
    zhangShuLimit c₁ uBar θ u = uBar • c₁ + θ • (u - uBar • c₁) := by
  rw [zhangShuLimit_def]
  module

/-- Limiter perturbation identity `zhangShuLimit c₁ uBar θ u - u = (1 - θ) • (uBar • c₁ - u)`. -/
theorem zhangShuLimit_sub_self (c₁ : E) (uBar θ : ℝ) (u : E) :
    zhangShuLimit c₁ uBar θ u - u = (1 - θ) • (uBar • c₁ - u) := by
  rw [zhangShuLimit_def]
  module

/-- Deviation from the average state:
`zhangShuLimit c₁ uBar θ u - uBar • c₁ = θ • (u - uBar • c₁)`. -/
theorem zhangShuLimit_sub_avg (c₁ : E) (uBar θ : ℝ) (u : E) :
    zhangShuLimit c₁ uBar θ u - uBar • c₁ = θ • (u - uBar • c₁) := by
  rw [zhangShuLimit_def]
  module

/-- Every `ℝ`-linear map commutes with `zhangShuLimit`. -/
theorem zhangShuLimit_map_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    (φ : E →ₗ[ℝ] F) (c₁ : E) (uBar θ : ℝ) (u : E) :
    φ (zhangShuLimit c₁ uBar θ u) = zhangShuLimit (φ c₁) uBar θ (φ u) := by
  rw [zhangShuLimit_def, zhangShuLimit_def, map_add, map_smul, map_smul, map_smul]

/-- **Linear-functional conservation**: any `ℝ`-linear functional `φ : E →ₗ[ℝ] ℝ` normalized by
`φ c₁ = 1` and matching `φ u = uBar` is preserved identically by `zhangShuLimit` for every `θ`. -/
theorem map_zhangShuLimit_eq_of_map_eq (φ : E →ₗ[ℝ] ℝ) {c₁ u : E} {uBar : ℝ}
    (hc₁ : φ c₁ = 1) (hu : φ u = uBar) (θ : ℝ) :
    φ (zhangShuLimit c₁ uBar θ u) = uBar := by
  rw [zhangShuLimit_map_linear, hc₁, hu, zhangShuLimit_real]
  ring

end LimitAlgebra

section ThetaProperties

/-- When the minimum already satisfies the threshold `ε ≤ m`, `zhangShuTheta` takes value `1`
(no limiting). -/
theorem zhangShuTheta_eq_one_of_le {uBar ε m : ℝ} (hm : ε ≤ m) :
    zhangShuTheta uBar ε m = 1 := by
  simp only [zhangShuTheta_def, hm, ↓reduceIte]

/-- On an undershoot `m < ε`, `zhangShuTheta` coincides with the raw quotient `zhangShuThetaRaw`. -/
theorem zhangShuTheta_eq_raw_of_lt {uBar ε m : ℝ} (hm : m < ε) :
    zhangShuTheta uBar ε m = zhangShuThetaRaw uBar ε m := by
  simp only [zhangShuTheta_def, zhangShuThetaRaw_def, not_le.mpr hm, ↓reduceIte]

/-- When `ε ≤ m < uBar`, the raw limiter parameter `zhangShuThetaRaw` also equals `1`. -/
theorem zhangShuThetaRaw_eq_one_of_le_of_lt {uBar ε m : ℝ} (hm : ε ≤ m) (hmu : m < uBar) :
    zhangShuThetaRaw uBar ε m = 1 := by
  rw [zhangShuThetaRaw_def, min_eq_left]
  have hden : 0 < |uBar - m| := abs_pos.mpr (sub_ne_zero.mpr hmu.ne')
  rw [le_div_iff₀ hden, one_mul, abs_of_pos (sub_pos.mpr hmu),
    abs_of_nonneg (sub_nonneg.mpr (hm.trans hmu.le))]
  linarith

/-- Whenever `m < uBar`, `zhangShuTheta` and `zhangShuThetaRaw` coincide. -/
theorem zhangShuTheta_eq_raw_of_lt_avg {uBar ε m : ℝ} (hmu : m < uBar) :
    zhangShuTheta uBar ε m = zhangShuThetaRaw uBar ε m := by
  by_cases hm : ε ≤ m
  · rw [zhangShuTheta_eq_one_of_le hm, zhangShuThetaRaw_eq_one_of_le_of_lt hm hmu]
  · exact zhangShuTheta_eq_raw_of_lt (not_le.mp hm)

/-- Nonnegativity of `zhangShuThetaRaw` (unconditional). -/
theorem zhangShuThetaRaw_nonneg (uBar ε m : ℝ) : 0 ≤ zhangShuThetaRaw uBar ε m := by
  rw [zhangShuThetaRaw_def]
  exact le_min zero_le_one (div_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Upper bound `zhangShuThetaRaw ≤ 1` (unconditional). -/
theorem zhangShuThetaRaw_le_one (uBar ε m : ℝ) : zhangShuThetaRaw uBar ε m ≤ 1 := by
  rw [zhangShuThetaRaw_def]
  exact min_le_left _ _

/-- `zhangShuThetaRaw` always lies in `[0, 1]`. -/
theorem zhangShuThetaRaw_mem_Icc (uBar ε m : ℝ) :
    zhangShuThetaRaw uBar ε m ∈ Icc (0 : ℝ) 1 :=
  ⟨zhangShuThetaRaw_nonneg uBar ε m, zhangShuThetaRaw_le_one uBar ε m⟩

/-- Nonnegativity of `zhangShuTheta` (unconditional). -/
theorem zhangShuTheta_nonneg (uBar ε m : ℝ) : 0 ≤ zhangShuTheta uBar ε m := by
  rw [zhangShuTheta_def]
  split_ifs
  · exact zero_le_one
  · exact zhangShuThetaRaw_nonneg uBar ε m

/-- Upper bound `zhangShuTheta ≤ 1` (unconditional). -/
theorem zhangShuTheta_le_one (uBar ε m : ℝ) : zhangShuTheta uBar ε m ≤ 1 := by
  rw [zhangShuTheta_def]
  split_ifs
  · exact le_rfl
  · exact zhangShuThetaRaw_le_one uBar ε m

/-- `zhangShuTheta` always lies in `[0, 1]`. -/
theorem zhangShuTheta_mem_Icc (uBar ε m : ℝ) :
    zhangShuTheta uBar ε m ∈ Icc (0 : ℝ) 1 :=
  ⟨zhangShuTheta_nonneg uBar ε m, zhangShuTheta_le_one uBar ε m⟩

/-- When the cell average strictly exceeds the threshold (`ε < uBar`), `zhangShuTheta` is strictly
positive. -/
theorem zhangShuTheta_pos_of_lt {uBar ε m : ℝ} (hBar : ε < uBar) :
    0 < zhangShuTheta uBar ε m := by
  rw [zhangShuTheta_def]
  split_ifs with hm
  · exact zero_lt_one
  · push Not at hm
    have hnum : 0 < |uBar - ε| := abs_pos.mpr (sub_ne_zero.mpr hBar.ne')
    have hden : 0 < |uBar - m| := abs_pos.mpr (sub_ne_zero.mpr (hm.trans hBar).ne')
    exact lt_min zero_lt_one (div_pos hnum hden)

/-- Closed-form ratio `(uBar - ε) / (uBar - m)` for `zhangShuThetaRaw` when `m < ε ≤ uBar`. -/
theorem zhangShuThetaRaw_eq_div_of_lt_of_le {uBar ε m : ℝ} (hm : m < ε) (hBar : ε ≤ uBar) :
    zhangShuThetaRaw uBar ε m = (uBar - ε) / (uBar - m) := by
  rw [zhangShuThetaRaw_def, abs_of_nonneg (sub_nonneg.mpr hBar),
    abs_of_pos (sub_pos.mpr (hm.trans_le hBar)), min_eq_right]
  exact (div_le_one (sub_pos.mpr (hm.trans_le hBar))).mpr (by linarith)

/-- Closed-form ratio `(uBar - ε) / (uBar - m)` for `zhangShuTheta` when `m < ε ≤ uBar`. -/
theorem zhangShuTheta_eq_div_of_lt_of_le {uBar ε m : ℝ} (hm : m < ε) (hBar : ε ≤ uBar) :
    zhangShuTheta uBar ε m = (uBar - ε) / (uBar - m) := by
  rw [zhangShuTheta_eq_raw_of_lt hm, zhangShuThetaRaw_eq_div_of_lt_of_le hm hBar]

/-- On a strict undershoot `m < ε` with feasible average `ε ≤ uBar`, `zhangShuTheta < 1`. -/
theorem zhangShuTheta_lt_one_of_lt_of_le {uBar ε m : ℝ} (hm : m < ε) (hBar : ε ≤ uBar) :
    zhangShuTheta uBar ε m < 1 := by
  rw [zhangShuTheta_eq_div_of_lt_of_le hm hBar, div_lt_one (sub_pos.mpr (hm.trans_le hBar))]
  linarith

/-- Characterization of `zhangShuTheta = 1` under `ε ≤ uBar`: no damping occurs iff `ε ≤ m`. -/
theorem zhangShuTheta_eq_one_iff_of_le {uBar ε m : ℝ} (hBar : ε ≤ uBar) :
    zhangShuTheta uBar ε m = 1 ↔ ε ≤ m := by
  constructor
  · intro h
    by_contra! hm
    exact (zhangShuTheta_lt_one_of_lt_of_le hm hBar).ne h
  · exact zhangShuTheta_eq_one_of_le

end ThetaProperties

section PositivityAndSharpness

/-- Lower-bound preservation for any damping factor `0 ≤ θ ≤ zhangShuTheta uBar ε m`: if
`ε ≤ uBar` and `m ≤ u`, then `ε ≤ zhangShuLimit (1 : ℝ) uBar θ u`. -/
theorem le_zhangShuLimit_of_le_theta {uBar ε m u θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ zhangShuTheta uBar ε m) (hBar : ε ≤ uBar) (hm : m ≤ u) :
    ε ≤ zhangShuLimit (1 : ℝ) uBar θ u := by
  rw [zhangShuLimit_real]
  by_cases hεm : ε ≤ m
  · have hθ1 : θ ≤ 1 := hθ.trans_eq (zhangShuTheta_eq_one_of_le hεm)
    nlinarith [hεm.trans hm]
  · push Not at hεm
    have hθ_div : θ ≤ (uBar - ε) / (uBar - m) :=
      hθ.trans_eq (zhangShuTheta_eq_div_of_lt_of_le hεm hBar)
    have hden : 0 < uBar - m := sub_pos.mpr (hεm.trans_le hBar)
    have hmul : θ * (uBar - m) ≤ uBar - ε := (le_div_iff₀ hden).mp hθ_div
    have hstep : θ * m + (1 - θ) * uBar ≤ θ * u + (1 - θ) * uBar := by
      nlinarith
    linarith

/-- Lower-bound preservation for any damping factor `0 ≤ θ ≤ zhangShuThetaRaw uBar ε m`: if
`ε ≤ uBar` and `m ≤ u`, then `ε ≤ zhangShuLimit (1 : ℝ) uBar θ u`. -/
theorem le_zhangShuLimit_of_le_thetaRaw {uBar ε m u θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ zhangShuThetaRaw uBar ε m) (hBar : ε ≤ uBar) (hm : m ≤ u) :
    ε ≤ zhangShuLimit (1 : ℝ) uBar θ u := by
  rw [zhangShuLimit_real]
  by_cases hεm : ε ≤ m
  · have hθ1 : θ ≤ 1 := hθ.trans (zhangShuThetaRaw_le_one uBar ε m)
    nlinarith [hεm.trans hm]
  · push Not at hεm
    have hθ_div : θ ≤ (uBar - ε) / (uBar - m) :=
      hθ.trans_eq (zhangShuThetaRaw_eq_div_of_lt_of_le hεm hBar)
    have hden : 0 < uBar - m := sub_pos.mpr (hεm.trans_le hBar)
    have hmul : θ * (uBar - m) ≤ uBar - ε := (le_div_iff₀ hden).mp hθ_div
    have hstep : θ * m + (1 - θ) * uBar ≤ θ * u + (1 - θ) * uBar := by
      nlinarith
    linarith

/-- **Pointwise Zhang–Shu positivity / lower-bound preservation (`zhangShuTheta`)**: if `ε ≤ uBar`
and `m ≤ u`, then the limited value `zhangShuLimit (1 : ℝ) uBar (zhangShuTheta uBar ε m) u` is at
least `ε`. -/
theorem le_zhangShuLimit_of_ge_min {uBar ε m u : ℝ} (hBar : ε ≤ uBar) (hm : m ≤ u) :
    ε ≤ zhangShuLimit (1 : ℝ) uBar (zhangShuTheta uBar ε m) u :=
  le_zhangShuLimit_of_le_theta (zhangShuTheta_nonneg uBar ε m) le_rfl hBar hm

/-- **Pointwise Zhang–Shu positivity / lower-bound preservation (`zhangShuThetaRaw`)**: if
`ε ≤ uBar` and `m ≤ u`, then `zhangShuLimit (1 : ℝ) uBar (zhangShuThetaRaw uBar ε m) u ≥ ε`,
even at the constant-state singularity `uBar = m` (where `zhangShuThetaRaw = 0`). -/
theorem le_zhangShuLimit_zhangShuThetaRaw_of_ge_min {uBar ε m u : ℝ} (hBar : ε ≤ uBar)
    (hm : m ≤ u) :
    ε ≤ zhangShuLimit (1 : ℝ) uBar (zhangShuThetaRaw uBar ε m) u :=
  le_zhangShuLimit_of_le_thetaRaw (zhangShuThetaRaw_nonneg uBar ε m) le_rfl hBar hm

/-- Lower-bound preservation after applying any linear evaluation functional `φ : E →ₗ[ℝ] ℝ` with
`φ c₁ = 1` (`zhangShuTheta`). -/
theorem le_map_zhangShuLimit_of_ge_min {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) {c₁ u : E} {uBar ε m : ℝ} (hc₁ : φ c₁ = 1) (hBar : ε ≤ uBar)
    (hm : m ≤ φ u) :
    ε ≤ φ (zhangShuLimit c₁ uBar (zhangShuTheta uBar ε m) u) := by
  rw [zhangShuLimit_map_linear, hc₁]
  exact le_zhangShuLimit_of_ge_min hBar hm

/-- Lower-bound preservation after applying any linear evaluation functional `φ : E →ₗ[ℝ] ℝ` with
`φ c₁ = 1` (`zhangShuThetaRaw`). -/
theorem le_map_zhangShuLimit_zhangShuThetaRaw_of_ge_min {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) {c₁ u : E} {uBar ε m : ℝ} (hc₁ : φ c₁ = 1) (hBar : ε ≤ uBar)
    (hm : m ≤ φ u) :
    ε ≤ φ (zhangShuLimit c₁ uBar (zhangShuThetaRaw uBar ε m) u) := by
  rw [zhangShuLimit_map_linear, hc₁]
  exact le_zhangShuLimit_zhangShuThetaRaw_of_ge_min hBar hm

/-- **Exact sharpness at the minimum**: on any undershoot `m < ε ≤ uBar`, limiting `m` by
`zhangShuTheta uBar ε m` hits the target threshold `ε` with equality. -/
theorem zhangShuLimit_at_min_eq_of_lt_of_le {uBar ε m : ℝ} (hm : m < ε) (hBar : ε ≤ uBar) :
    zhangShuLimit (1 : ℝ) uBar (zhangShuTheta uBar ε m) m = ε := by
  rw [zhangShuLimit_real, zhangShuTheta_eq_div_of_lt_of_le hm hBar]
  have hne : uBar - m ≠ 0 := (sub_pos.mpr (hm.trans_le hBar)).ne'
  field_simp [hne]
  ring

/-- **Maximality of `zhangShuTheta`**: on any undershoot `m < ε ≤ uBar`, every strictly larger
parameter `θ > zhangShuTheta uBar ε m` causes `zhangShuLimit (1 : ℝ) uBar θ m` to drop strictly
below `ε`. -/
theorem zhangShuLimit_lt_of_gt_zhangShuTheta {uBar ε m θ : ℝ} (hm : m < ε) (hBar : ε ≤ uBar)
    (hθ : zhangShuTheta uBar ε m < θ) :
    zhangShuLimit (1 : ℝ) uBar θ m < ε := by
  have hθ_gt : (uBar - ε) / (uBar - m) < θ := by
    rwa [← zhangShuTheta_eq_div_of_lt_of_le hm hBar]
  have hden : 0 < uBar - m := sub_pos.mpr (hm.trans_le hBar)
  have hmul : uBar - ε < θ * (uBar - m) := (div_lt_iff₀ hden).mp hθ_gt
  rw [zhangShuLimit_real]
  linarith

/-- Upper-bound preservation for any damping factor
`0 ≤ θ ≤ zhangShuTheta (-uBar) (-M_bnd) (-M)`: if `uBar ≤ M_bnd` and `u ≤ M`, then
`zhangShuLimit (1 : ℝ) uBar θ u ≤ M_bnd`. -/
theorem zhangShuLimit_le_of_le_theta {uBar M_bnd M u θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ zhangShuTheta (-uBar) (-M_bnd) (-M)) (hBar : uBar ≤ M_bnd) (hM : u ≤ M) :
    zhangShuLimit (1 : ℝ) uBar θ u ≤ M_bnd := by
  have hlow := le_zhangShuLimit_of_le_theta hθ0 hθ (neg_le_neg hBar) (neg_le_neg hM)
  rw [zhangShuLimit_real] at hlow ⊢
  linarith

end PositivityAndSharpness

section WeightedAveragesAndSubcells

/-- **Minimum vs. weighted average**: for nonnegative weights `w` with positive total weight on a
nonempty finite set `s`, the minimum `s.inf' hs u` is bounded above by the weighted average
`(∑ i ∈ s, w i * u i) / (∑ i ∈ s, w i)`. -/
theorem min_le_avg_of_pos_weights {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w u : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : 0 < ∑ i ∈ s, w i) :
    s.inf' hs u ≤ (∑ i ∈ s, w i * u i) / (∑ i ∈ s, w i) := by
  refine (le_div_iff₀ hsum).mpr ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa only [mul_comm (w i)] using mul_le_mul_of_nonneg_left (Finset.inf'_le u hi) (hw i hi)

/-- Minimum vs. weighted average for strictly positive weights `∀ i ∈ s, 0 < w i` on a nonempty
finite set `s`. -/
theorem min_le_avg_of_strictPos_weights {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w u : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) :
    s.inf' hs u ≤ (∑ i ∈ s, w i * u i) / (∑ i ∈ s, w i) :=
  min_le_avg_of_pos_weights hs (fun i hi ↦ (hw i hi).le) (Finset.sum_pos hw hs)

/-- Minimum vs. convex-combination sum when nonnegative weights on `s` sum to `1`. -/
theorem min_le_sum_of_pos_weights_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w u : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    s.inf' hs u ≤ ∑ i ∈ s, w i * u i := by
  have h := min_le_avg_of_pos_weights (u := u) hs hw (by linarith)
  simpa only [hsum, div_one] using h

/-- General subcell quadrature lower bound for any damping factor
`0 ≤ θ ≤ zhangShuTheta uBar ε m`. -/
theorem zhangShuLimit_subcell_sum_ge_of_le_theta {ι : Type*} {s : Finset ι} {w u : ι → ℝ}
    {uBar ε m θ : ℝ} (hw : ∀ q ∈ s, 0 ≤ w q) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ zhangShuTheta uBar ε m) (hBar : ε ≤ uBar) (hm : ∀ q ∈ s, m ≤ u q) :
    ε * (∑ q ∈ s, w q) ≤ ∑ q ∈ s, w q * zhangShuLimit (1 : ℝ) uBar θ (u q) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  rw [mul_comm ε (w q)]
  exact mul_le_mul_of_nonneg_left
    (le_zhangShuLimit_of_le_theta hθ0 hθ hBar (hm q hq)) (hw q hq)

/-- **Subcell quadrature lower bound (`zhangShuTheta`)**: for nonnegative quadrature weights `w` on
a subcell node set `s` where `∀ q ∈ s, m ≤ u q` and `ε ≤ uBar`, the weighted quadrature sum of
the Zhang–Shu limited values is at least `ε * ∑ q ∈ s, w q`. -/
theorem zhangShuLimit_subcell_sum_ge {ι : Type*} {s : Finset ι} {w u : ι → ℝ}
    {uBar ε m : ℝ} (hw : ∀ q ∈ s, 0 ≤ w q) (hBar : ε ≤ uBar) (hm : ∀ q ∈ s, m ≤ u q) :
    ε * (∑ q ∈ s, w q) ≤
      ∑ q ∈ s, w q * zhangShuLimit (1 : ℝ) uBar (zhangShuTheta uBar ε m) (u q) :=
  zhangShuLimit_subcell_sum_ge_of_le_theta hw (zhangShuTheta_nonneg uBar ε m) le_rfl hBar hm

/-- **Subcell quadrature lower bound (`zhangShuThetaRaw`)**. -/
theorem zhangShuLimit_subcell_sum_ge_raw {ι : Type*} {s : Finset ι} {w u : ι → ℝ}
    {uBar ε m : ℝ} (hw : ∀ q ∈ s, 0 ≤ w q) (hBar : ε ≤ uBar) (hm : ∀ q ∈ s, m ≤ u q) :
    ε * (∑ q ∈ s, w q) ≤
      ∑ q ∈ s, w q * zhangShuLimit (1 : ℝ) uBar (zhangShuThetaRaw uBar ε m) (u q) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  rw [mul_comm ε (w q)]
  exact mul_le_mul_of_nonneg_left
    (le_zhangShuLimit_zhangShuThetaRaw_of_ge_min hBar (hm q hq)) (hw q hq)

/-- Subcell quadrature lower bound for an abstract state `u : E` evaluated via linear functionals
`eval : ι → E →ₗ[ℝ] ℝ` normalized by `∀ q ∈ s, eval q c₁ = 1`. -/
theorem zhangShuLimit_subcell_linear_sum_ge {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} {w : ι → ℝ} (eval : ι → E →ₗ[ℝ] ℝ) {c₁ u : E} {uBar ε m : ℝ}
    (hw : ∀ q ∈ s, 0 ≤ w q) (heval : ∀ q ∈ s, eval q c₁ = 1) (hBar : ε ≤ uBar)
    (hm : ∀ q ∈ s, m ≤ eval q u) :
    ε * (∑ q ∈ s, w q) ≤
      ∑ q ∈ s, w q * eval q (zhangShuLimit c₁ uBar (zhangShuTheta uBar ε m) u) := by
  calc
    ε * (∑ q ∈ s, w q)
      ≤ ∑ q ∈ s, w q * zhangShuLimit (1 : ℝ) uBar (zhangShuTheta uBar ε m) (eval q u) :=
        zhangShuLimit_subcell_sum_ge hw hBar hm
    _ = ∑ q ∈ s, w q * eval q (zhangShuLimit c₁ uBar (zhangShuTheta uBar ε m) u) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [zhangShuLimit_map_linear, heval q hq]

/-- Subcell quadrature nonnegativity when `0 ≤ ε`. -/
theorem zhangShuLimit_subcell_sum_nonneg {ι : Type*} {s : Finset ι} {w u : ι → ℝ}
    {uBar ε m : ℝ} (hw : ∀ q ∈ s, 0 ≤ w q) (hε : 0 ≤ ε) (hBar : ε ≤ uBar)
    (hm : ∀ q ∈ s, m ≤ u q) :
    0 ≤ ∑ q ∈ s, w q * zhangShuLimit (1 : ℝ) uBar (zhangShuTheta uBar ε m) (u q) :=
  (mul_nonneg hε (Finset.sum_nonneg hw)).trans (zhangShuLimit_subcell_sum_ge hw hBar hm)

end WeightedAveragesAndSubcells

section PerturbationBounds

/-- Exact formula for `1 - zhangShuTheta uBar ε m` on an undershoot `m < ε ≤ uBar`. -/
theorem one_sub_zhangShuTheta_eq_div_of_lt_of_le {uBar ε m : ℝ} (hm : m < ε) (hBar : ε ≤ uBar) :
    1 - zhangShuTheta uBar ε m = (ε - m) / (uBar - m) := by
  rw [zhangShuTheta_eq_div_of_lt_of_le hm hBar]
  have hne : uBar - m ≠ 0 := (sub_pos.mpr (hm.trans_le hBar)).ne'
  field_simp [hne]
  ring

/-- Sharp Zhang–Shu damping perturbation bound valid even at the boundary `uBar = ε`: if
`ε ≤ uBar`, `0 ≤ δ`, and `ε - δ ≤ m`, then `1 - zhangShuTheta uBar ε m ≤ δ / (uBar - ε + δ)`. -/
theorem one_sub_zhangShuTheta_le_div_add {uBar ε m δ : ℝ} (hBar : ε ≤ uBar) (hδ : 0 ≤ δ)
    (hm : ε - δ ≤ m) :
    1 - zhangShuTheta uBar ε m ≤ δ / (uBar - ε + δ) := by
  by_cases hεm : ε ≤ m
  · rw [zhangShuTheta_eq_one_of_le hεm, sub_self]
    exact div_nonneg hδ (by linarith)
  · push Not at hεm
    rw [one_sub_zhangShuTheta_eq_div_of_lt_of_le hεm hBar]
    have hden₁ : 0 < uBar - m := sub_pos.mpr (hεm.trans_le hBar)
    have hden₂ : 0 < uBar - ε + δ := by linarith
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [sub_nonneg.mpr hBar]

/-- **Zhang–Shu perturbation bound**: if `ε < uBar`, `0 ≤ δ`, and `ε - δ ≤ m`, then
`1 - zhangShuTheta uBar ε m ≤ δ / (uBar - ε)`. -/
theorem one_sub_zhangShuTheta_le {uBar ε m δ : ℝ} (hBar : ε < uBar) (hδ : 0 ≤ δ)
    (hm : ε - δ ≤ m) :
    1 - zhangShuTheta uBar ε m ≤ δ / (uBar - ε) := by
  refine (one_sub_zhangShuTheta_le_div_add hBar.le hδ hm).trans ?_
  exact div_le_div_of_nonneg_left hδ (sub_pos.mpr hBar) (by linarith)

/-- Threshold-excess form of the Zhang–Shu perturbation bound for `ε < uBar`. -/
theorem one_sub_zhangShuTheta_le_max {uBar ε m : ℝ} (hBar : ε < uBar) :
    1 - zhangShuTheta uBar ε m ≤ max 0 (ε - m) / (uBar - ε) :=
  one_sub_zhangShuTheta_le hBar (le_max_left 0 (ε - m)) (by linarith [le_max_right (0 : ℝ) (ε - m)])

/-- Normed-space perturbation bound on the limited state `‖zhangShuLimit c₁ uBar θ u - u‖`. -/
theorem norm_zhangShuLimit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₁ u : E) {uBar ε m δ : ℝ} (hBar : ε < uBar) (hδ : 0 ≤ δ) (hm : ε - δ ≤ m) :
    ‖zhangShuLimit c₁ uBar (zhangShuTheta uBar ε m) u - u‖ ≤
      (δ / (uBar - ε)) * ‖uBar • c₁ - u‖ := by
  rw [zhangShuLimit_sub_self, norm_smul, Real.norm_of_nonneg
    (sub_nonneg.mpr (zhangShuTheta_le_one uBar ε m))]
  exact mul_le_mul_of_nonneg_right (one_sub_zhangShuTheta_le hBar hδ hm) (norm_nonneg _)

end PerturbationBounds

section MeasureIntegration

variable {X : Type*} [MeasurableSpace X]

/-- Integrability on a finite-measure set `K` is preserved by `zhangShuLimit`. -/
theorem integrableOn_zhangShuLimit {μ : Measure X} {K : Set X} (hKtop : μ K ≠ ⊤)
    {u : X → ℝ} (hu : IntegrableOn u K μ) (uBar θ : ℝ) :
    IntegrableOn (zhangShuLimit (fun _ ↦ (1 : ℝ)) uBar θ u) K μ := by
  have hconst : IntegrableOn (fun _ : X ↦ (1 - θ) * uBar) K μ := integrableOn_const hKtop
  have hterm : IntegrableOn (fun x ↦ θ * u x) K μ := hu.const_mul θ
  have heq : zhangShuLimit (fun _ ↦ (1 : ℝ)) uBar θ u =
      fun x ↦ θ * u x + (1 - θ) * uBar := by
    ext x
    simp [zhangShuLimit_real]
  rw [heq]
  exact hterm.add hconst

/-- **Cell-integral conservation for `zhangShuLimit`**: on any finite-measure set `K`, if
`∫ x in K, u x ∂μ = μ.real K * uBar`, then `zhangShuLimit` preserves the exact integral over `K`
for every parameter `θ : ℝ`. -/
theorem setIntegral_zhangShuLimit_eq {μ : Measure X} {K : Set X} (hKtop : μ K ≠ ⊤)
    {u : X → ℝ} (hu : IntegrableOn u K μ) {uBar : ℝ}
    (havg : ∫ x in K, u x ∂μ = μ.real K * uBar) (θ : ℝ) :
    ∫ x in K, zhangShuLimit (fun _ ↦ (1 : ℝ)) uBar θ u x ∂μ = μ.real K * uBar := by
  have hconst : IntegrableOn (fun _ : X ↦ (1 - θ) * uBar) K μ := integrableOn_const hKtop
  have hterm : IntegrableOn (fun x ↦ θ * u x) K μ := hu.const_mul θ
  simp only [zhangShuLimit_fun_apply, zhangShuLimit_real]
  rw [integral_add hterm hconst, integral_const_mul, setIntegral_const, smul_eq_mul, havg]
  ring

/-- **Cell-average conservation for `zhangShuLimit`**: on any positive finite-measure set `K`,
`zhangShuLimit` preserves `⨍ x in K, u x ∂μ` for every `θ : ℝ`. -/
theorem setAverage_zhangShuLimit {μ : Measure X} {K : Set X} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    {u : X → ℝ} (hu : IntegrableOn u K μ) (θ : ℝ) :
    ⨍ x in K, zhangShuLimit (fun _ ↦ (1 : ℝ)) (⨍ y in K, u y ∂μ) θ u x ∂μ =
      ⨍ y in K, u y ∂μ := by
  have hpos : 0 < μ.real K := ENNReal.toReal_pos hK0 hKtop
  have havg : ∫ x in K, u x ∂μ = μ.real K * ⨍ y in K, u y ∂μ := by
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  rw [setAverage_eq, smul_eq_mul, setIntegral_zhangShuLimit_eq hKtop hu havg θ,
    inv_mul_cancel_left₀ hpos.ne']

end MeasureIntegration

end ZhangShuLimiter

/-! ### 2. Conservative and Positivity-Preserving Partition Remapping -/

section PartitionRemapping

/-- Intersection-based remapped cell average on a target cell `J_tilde` obtained by integrating
each source-cell field `uHat i` over the intersection `I i ∩ J_tilde` and dividing by the
target cell measure `μ.real J_tilde`. -/
noncomputable def partitionRemappedAvg {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {N : ℕ} (I : Fin N → Set E) (J_tilde : Set E) (uHat : Fin N → E → ℝ) : ℝ :=
  (μ.real J_tilde)⁻¹ * ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ

/-- Definitional unfolding of `partitionRemappedAvg`. -/
theorem partitionRemappedAvg_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {N : ℕ} (I : Fin N → Set E) (J_tilde : Set E) (uHat : Fin N → E → ℝ) :
    partitionRemappedAvg μ I J_tilde uHat =
      (μ.real J_tilde)⁻¹ * ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ := by rfl

@[simp, grind =]
theorem partitionRemappedAvg_zero {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {N : ℕ} (I : Fin N → Set E) (J_tilde : Set E) :
    partitionRemappedAvg μ I J_tilde (fun _ _ ↦ 0) = 0 := by
  simp [partitionRemappedAvg_def]

section RemappingProperties

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {N : ℕ}

/-- A.e.-congruence on each intersection `I i ∩ J_tilde` preserves `partitionRemappedAvg`. -/
theorem partitionRemappedAvg_congr_ae {I : Fin N → Set E} {J_tilde : Set E}
    {uHat₁ uHat₂ : Fin N → E → ℝ}
    (h : ∀ i : Fin N, uHat₁ i =ᵐ[μ.restrict (I i ∩ J_tilde)] uHat₂ i) :
    partitionRemappedAvg μ I J_tilde uHat₁ = partitionRemappedAvg μ I J_tilde uHat₂ := by
  rw [partitionRemappedAvg_def, partitionRemappedAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (h i)

/-- Additivity of `partitionRemappedAvg` under intersection-integrable source fields. -/
theorem partitionRemappedAvg_add {I : Fin N → Set E} {J_tilde : Set E}
    {uHat₁ uHat₂ : Fin N → E → ℝ}
    (hu₁ : ∀ i : Fin N, IntegrableOn (uHat₁ i) (I i ∩ J_tilde) μ)
    (hu₂ : ∀ i : Fin N, IntegrableOn (uHat₂ i) (I i ∩ J_tilde) μ) :
    partitionRemappedAvg μ I J_tilde (fun i x ↦ uHat₁ i x + uHat₂ i x) =
      partitionRemappedAvg μ I J_tilde uHat₁ + partitionRemappedAvg μ I J_tilde uHat₂ := by
  rw [partitionRemappedAvg_def, partitionRemappedAvg_def, partitionRemappedAvg_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ integral_add (hu₁ i) (hu₂ i)

/-- Homogeneity of `partitionRemappedAvg` under scalar multiplication. -/
theorem partitionRemappedAvg_smul {I : Fin N → Set E} {J_tilde : Set E}
    (c : ℝ) (uHat : Fin N → E → ℝ) :
    partitionRemappedAvg μ I J_tilde (fun i x ↦ c * uHat i x) =
      c * partitionRemappedAvg μ I J_tilde uHat := by
  rw [partitionRemappedAvg_def, partitionRemappedAvg_def]
  have hsum : (∑ i : Fin N, ∫ x in I i ∩ J_tilde, c * uHat i x ∂μ) =
      c * ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul c _
  rw [hsum]
  ring

/-- Multiplying `partitionRemappedAvg` by the target cell measure `μ.real J_tilde` recovers the
sum of intersection integrals whenever `μ J_tilde ≠ ⊤`. -/
theorem measureReal_mul_partitionRemappedAvg {I : Fin N → Set E} {J_tilde : Set E}
    (hJfin : μ J_tilde ≠ ⊤) (uHat : Fin N → E → ℝ) :
    μ.real J_tilde * partitionRemappedAvg μ I J_tilde uHat =
      ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ := by
  rw [partitionRemappedAvg_def]
  by_cases hJ0 : μ J_tilde = 0
  · have hzero : ∀ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ = 0 := fun i ↦ by
      have hinter : μ (I i ∩ J_tilde) = 0 := measure_mono_null inter_subset_right hJ0
      simp [Measure.restrict_eq_zero.mpr hinter]
    simp [hJ0, Measure.real, hzero]
  · have hpos : 0 < μ.real J_tilde := ENNReal.toReal_pos hJ0 hJfin
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma sum_measureReal_inter_eq {I : Fin N → Set E} {J_tilde : Set E}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : MeasurableSet J_tilde) (hJtop : μ J_tilde ≠ ⊤)
    (hJsub : J_tilde ≤ᵐ[μ] ⋃ i : Fin N, I i) :
    ∑ i : Fin N, μ.real (I i ∩ J_tilde) = μ.real J_tilde := by
  have hmeas : ∀ i : Fin N, NullMeasurableSet (I i ∩ J_tilde) μ :=
    fun i ↦ ((hIm i).inter hJm).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun i : Fin N ↦ I i ∩ J_tilde) := by
    intro i₁ i₂ hne
    exact (hIdisj hne).mono inter_subset_left inter_subset_left
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)), μ (I i ∩ J_tilde) ≠ ⊤ :=
    fun i _ ↦ (measure_mono inter_subset_right).trans_lt hJtop.lt_top |>.ne
  have hunion : (⋃ i : Fin N, I i ∩ J_tilde) =ᵐ[μ] J_tilde := by
    rw [← iUnion_inter]
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]
    · refine measure_mono_null ?_ (ae_subset.mp hJsub)
      intro x ⟨hxJ, hxn⟩
      exact ⟨hxJ, fun hxi ↦ hxn ⟨hxi, hxJ⟩⟩
  calc
    ∑ i : Fin N, μ.real (I i ∩ J_tilde)
      = μ.real (⋃ i ∈ (Finset.univ : Finset (Fin N)), I i ∩ J_tilde) :=
        (measureReal_biUnion_finset₀ (s := Finset.univ)
          (fun a _ b _ hab ↦ hdisj hab) (fun i _ ↦ hmeas i) hfin).symm
    _ = μ.real (⋃ i : Fin N, I i ∩ J_tilde) := by simp
    _ = μ.real J_tilde := measureReal_congr hunion

/-- **Mass conservation across finite measurable a.e.-disjoint partitions**: if `{I i}` and
`{J j}` are finite measurable coverings of the same set `Ω` up to `μ`-null sets, with `{J j}`
pairwise `μ`-a.e.-disjoint and finite-measure, then the total remapped mass on `{J j}` equals
the total source-cell mass on `{I i}`. -/
theorem partitionRemappedAvg_conservation {M : ℕ}
    {I : Fin N → Set E} {J : Fin M → Set E} {Ω : Set E} {uHat : Fin N → E → ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hJm : ∀ j : Fin M, MeasurableSet (J j))
    (hJdisj : Pairwise (Function.onFun (AEDisjoint μ) J))
    (hJfin : ∀ j : Fin M, μ (J j) ≠ ⊤)
    (hIcov : (⋃ i : Fin N, I i) =ᵐ[μ] Ω)
    (hJcov : (⋃ j : Fin M, J j) =ᵐ[μ] Ω)
    (hu : ∀ i : Fin N, IntegrableOn (uHat i) (I i) μ) :
    ∑ j : Fin M, μ.real (J j) * partitionRemappedAvg μ I (J j) uHat =
      ∑ i : Fin N, ∫ x in I i, uHat i x ∂μ := by
  have hIJ : (⋃ i : Fin N, I i) =ᵐ[μ] (⋃ j : Fin M, J j) := hIcov.trans hJcov.symm
  simp_rw [fun j : Fin M ↦ measureReal_mul_partitionRemappedAvg (hJfin j) (I := I) uHat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas : ∀ j : Fin M, NullMeasurableSet (I i ∩ J j) μ :=
    fun j ↦ ((hIm i).inter (hJm j)).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun j : Fin M ↦ I i ∩ J j) :=
    fun j₁ j₂ hne ↦ (hJdisj hne).mono inter_subset_right inter_subset_right
  have hunion : (⋃ j : Fin M, I i ∩ J j) =ᵐ[μ] I i := by
    rw [← inter_iUnion]
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
    · refine measure_mono_null ?_ (ae_eq_set.mp hIJ).1
      intro x ⟨hxI, hxn⟩
      exact ⟨mem_iUnion.mpr ⟨i, hxI⟩, fun hxj ↦ hxn ⟨hxI, hxj⟩⟩
  have hint : IntegrableOn (uHat i) (⋃ j : Fin M, I i ∩ J j) μ :=
    (hu i).mono_set (by rw [← inter_iUnion]; exact inter_subset_left)
  have hsum_int : ∑ j : Fin M, ∫ x in I i ∩ J j, uHat i x ∂μ =
      ∫ x in ⋃ j : Fin M, I i ∩ J j, uHat i x ∂μ := by
    rw [integral_iUnion_ae hmeas hdisj hint, tsum_fintype]
  rw [hsum_int, setIntegral_congr_set hunion]

/-- **Cell-average mass conservation**: specialization of `partitionRemappedAvg_conservation` when
each source cell field `uHat i` has prescribed cell integral `μ.real (I i) * uBar i`. -/
theorem partitionRemappedAvg_conservation_avg {M : ℕ}
    {I : Fin N → Set E} {J : Fin M → Set E} {Ω : Set E} {uHat : Fin N → E → ℝ}
    {uBar : Fin N → ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hJm : ∀ j : Fin M, MeasurableSet (J j))
    (hJdisj : Pairwise (Function.onFun (AEDisjoint μ) J))
    (hJfin : ∀ j : Fin M, μ (J j) ≠ ⊤)
    (hIcov : (⋃ i : Fin N, I i) =ᵐ[μ] Ω)
    (hJcov : (⋃ j : Fin M, J j) =ᵐ[μ] Ω)
    (hu : ∀ i : Fin N, IntegrableOn (uHat i) (I i) μ)
    (havg : ∀ i : Fin N, ∫ x in I i, uHat i x ∂μ = μ.real (I i) * uBar i) :
    ∑ j : Fin M, μ.real (J j) * partitionRemappedAvg μ I (J j) uHat =
      ∑ i : Fin N, μ.real (I i) * uBar i := by
  rw [partitionRemappedAvg_conservation hIm hJm hJdisj hJfin hIcov hJcov hu]
  exact Finset.sum_congr rfl fun i _ ↦ havg i

/-- **Global field mass conservation**: when `{I i}` and `{J j}` are both finite measurable
a.e.-disjoint partitions covering `Ω` a.e. and each `uHat i` conserves the cell integral of an
integrable field `u` on `Ω`, the total remapped mass equals `∫ x in Ω, u x ∂μ`. -/
theorem partitionRemappedAvg_conservation_integral {M : ℕ}
    {I : Fin N → Set E} {J : Fin M → Set E} {Ω : Set E} {uHat : Fin N → E → ℝ} {u : E → ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : ∀ j : Fin M, MeasurableSet (J j))
    (hJdisj : Pairwise (Function.onFun (AEDisjoint μ) J))
    (hJfin : ∀ j : Fin M, μ (J j) ≠ ⊤)
    (hIcov : (⋃ i : Fin N, I i) =ᵐ[μ] Ω)
    (hJcov : (⋃ j : Fin M, J j) =ᵐ[μ] Ω)
    (huΩ : IntegrableOn u Ω μ)
    (huHat : ∀ i : Fin N, IntegrableOn (uHat i) (I i) μ)
    (hcons : ∀ i : Fin N, ∫ x in I i, uHat i x ∂μ = ∫ x in I i, u x ∂μ) :
    ∑ j : Fin M, μ.real (J j) * partitionRemappedAvg μ I (J j) uHat = ∫ x in Ω, u x ∂μ := by
  rw [partitionRemappedAvg_conservation hIm hJm hJdisj hJfin hIcov hJcov huHat]
  have hint_union : IntegrableOn u (⋃ i : Fin N, I i) μ :=
    huΩ.congr_set_ae hIcov
  calc
    ∑ i : Fin N, ∫ x in I i, uHat i x ∂μ
      = ∑ i : Fin N, ∫ x in I i, u x ∂μ := Finset.sum_congr rfl fun i _ ↦ hcons i
    _ = ∫ x in ⋃ i : Fin N, I i, u x ∂μ := by
        rw [integral_iUnion_ae (fun i ↦ (hIm i).nullMeasurableSet) hIdisj hint_union,
          tsum_fintype]
    _ = ∫ x in Ω, u x ∂μ := setIntegral_congr_set hIcov

/-- **Global field preservation**: remapping a single integrable function `p` onto a measurable
target cell `J_tilde` covered a.e. by `{I i}` reproduces the cell average `⨍ x in J_tilde, p x ∂μ`
exactly. -/
theorem partitionRemappedAvg_field {I : Fin N → Set E} {J_tilde : Set E} {p : E → ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : MeasurableSet J_tilde)
    (hJsub : J_tilde ≤ᵐ[μ] ⋃ i : Fin N, I i)
    (hp : IntegrableOn p J_tilde μ) :
    partitionRemappedAvg μ I J_tilde (fun _ ↦ p) = ⨍ x in J_tilde, p x ∂μ := by
  have hmeas : ∀ i : Fin N, NullMeasurableSet (I i ∩ J_tilde) μ :=
    fun i ↦ ((hIm i).inter hJm).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun i : Fin N ↦ I i ∩ J_tilde) :=
    fun i₁ i₂ hne ↦ (hIdisj hne).mono inter_subset_left inter_subset_left
  have hunion : (⋃ i : Fin N, I i ∩ J_tilde) =ᵐ[μ] J_tilde := by
    rw [← iUnion_inter]
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]
    · refine measure_mono_null ?_ (ae_subset.mp hJsub)
      intro x ⟨hxJ, hxn⟩
      exact ⟨hxJ, fun hxi ↦ hxn ⟨hxi, hxJ⟩⟩
  have hint : IntegrableOn p (⋃ i : Fin N, I i ∩ J_tilde) μ :=
    hp.congr_set_ae hunion
  rw [partitionRemappedAvg_def, setAverage_eq, smul_eq_mul]
  congr 1
  rw [← setIntegral_congr_set hunion, integral_iUnion_ae hmeas hdisj hint, tsum_fintype]

/-- **Constant state preservation**: remapping a constant state `c` onto any positive
finite-measure target cell `J_tilde` covered a.e. by `{I i}` reproduces `c` exactly. -/
theorem partitionRemappedAvg_const {I : Fin N → Set E} {J_tilde : Set E}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : MeasurableSet J_tilde)
    (hJ0 : μ J_tilde ≠ 0) (hJtop : μ J_tilde ≠ ⊤)
    (hJsub : J_tilde ≤ᵐ[μ] ⋃ i : Fin N, I i) (c : ℝ) :
    partitionRemappedAvg μ I J_tilde (fun _ _ ↦ c) = c := by
  have hpos : 0 < μ.real J_tilde := ENNReal.toReal_pos hJ0 hJtop
  rw [partitionRemappedAvg_def]
  simp only [setIntegral_const, smul_eq_mul]
  rw [← Finset.sum_mul, sum_measureReal_inter_eq hIm hIdisj hJm hJtop hJsub,
    inv_mul_cancel_left₀ hpos.ne']

/-- **Positivity / lower-bound preservation (`partitionRemappedAvg`)**: if on each intersection
`I i ∩ J_tilde` the integral of `uHat i` is at least `ε * μ.real (I i ∩ J_tilde)`, then the
remapped cell average on any positive finite-measure cell `J_tilde` covered a.e. by `{I i}` is
at least `ε`. -/
theorem le_partitionRemappedAvg_of_inter_ge {I : Fin N → Set E} {J_tilde : Set E}
    {uHat : Fin N → E → ℝ} {ε : ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : MeasurableSet J_tilde)
    (hJ0 : μ J_tilde ≠ 0) (hJtop : μ J_tilde ≠ ⊤)
    (hJsub : J_tilde ≤ᵐ[μ] ⋃ i : Fin N, I i)
    (hinter : ∀ i : Fin N, ε * μ.real (I i ∩ J_tilde) ≤ ∫ x in I i ∩ J_tilde, uHat i x ∂μ) :
    ε ≤ partitionRemappedAvg μ I J_tilde uHat := by
  have hpos : 0 < μ.real J_tilde := ENNReal.toReal_pos hJ0 hJtop
  have hsum_le : ε * μ.real J_tilde ≤ ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ := by
    calc
      ε * μ.real J_tilde
        = ε * ∑ i : Fin N, μ.real (I i ∩ J_tilde) := by
          rw [sum_measureReal_inter_eq hIm hIdisj hJm hJtop hJsub]
      _ = ∑ i : Fin N, ε * μ.real (I i ∩ J_tilde) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ :=
          Finset.sum_le_sum fun i _ ↦ hinter i
  rw [partitionRemappedAvg_def]
  calc
    ε = (μ.real J_tilde)⁻¹ * (ε * μ.real J_tilde) := by
        rw [mul_comm ε (μ.real J_tilde), inv_mul_cancel_left₀ hpos.ne']
    _ ≤ (μ.real J_tilde)⁻¹ * ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)

/-- Pointwise lower-bound specialization of `le_partitionRemappedAvg_of_inter_ge` when
`ε ≤ uHat i x` on every intersection `I i ∩ J_tilde`. -/
theorem le_partitionRemappedAvg_of_mem_ge {I : Fin N → Set E} {J_tilde : Set E}
    {uHat : Fin N → E → ℝ} {ε : ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : MeasurableSet J_tilde)
    (hJ0 : μ J_tilde ≠ 0) (hJtop : μ J_tilde ≠ ⊤)
    (hJsub : J_tilde ≤ᵐ[μ] ⋃ i : Fin N, I i)
    (hu : ∀ i : Fin N, IntegrableOn (uHat i) (I i ∩ J_tilde) μ)
    (hge : ∀ i : Fin N, ∀ x ∈ I i ∩ J_tilde, ε ≤ uHat i x) :
    ε ≤ partitionRemappedAvg μ I J_tilde uHat := by
  refine le_partitionRemappedAvg_of_inter_ge hIm hIdisj hJm hJ0 hJtop hJsub fun i ↦ ?_
  have hfin : μ (I i ∩ J_tilde) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt hJtop.lt_top).ne
  have hle := setIntegral_mono_on (integrableOn_const hfin) (hu i)
    ((hIm i).inter hJm) (hge i)
  simpa only [setIntegral_const, smul_eq_mul, mul_comm (μ.real (I i ∩ J_tilde)) ε] using hle

/-- Upper-bound / discrete maximum principle counterpart of
`le_partitionRemappedAvg_of_inter_ge`. -/
theorem partitionRemappedAvg_le_of_inter_le {I : Fin N → Set E} {J_tilde : Set E}
    {uHat : Fin N → E → ℝ} {M : ℝ}
    (hIm : ∀ i : Fin N, MeasurableSet (I i))
    (hIdisj : Pairwise (Function.onFun (AEDisjoint μ) I))
    (hJm : MeasurableSet J_tilde)
    (hJ0 : μ J_tilde ≠ 0) (hJtop : μ J_tilde ≠ ⊤)
    (hJsub : J_tilde ≤ᵐ[μ] ⋃ i : Fin N, I i)
    (hinter : ∀ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ ≤ M * μ.real (I i ∩ J_tilde)) :
    partitionRemappedAvg μ I J_tilde uHat ≤ M := by
  have hpos : 0 < μ.real J_tilde := ENNReal.toReal_pos hJ0 hJtop
  have hsum_le : ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ ≤ M * μ.real J_tilde := by
    calc
      ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ
        ≤ ∑ i : Fin N, M * μ.real (I i ∩ J_tilde) := Finset.sum_le_sum fun i _ ↦ hinter i
      _ = M * ∑ i : Fin N, μ.real (I i ∩ J_tilde) := (Finset.mul_sum _ _ _).symm
      _ = M * μ.real J_tilde := by rw [sum_measureReal_inter_eq hIm hIdisj hJm hJtop hJsub]
  rw [partitionRemappedAvg_def]
  calc
    (μ.real J_tilde)⁻¹ * ∑ i : Fin N, ∫ x in I i ∩ J_tilde, uHat i x ∂μ
      ≤ (μ.real J_tilde)⁻¹ * (M * μ.real J_tilde) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
    _ = M := by rw [mul_comm M (μ.real J_tilde), inv_mul_cancel_left₀ hpos.ne']

/-- Direct nonnegativity of `partitionRemappedAvg` when every intersection integral is
nonnegative (requires no partition coverage or measure finiteness assumptions). -/
theorem partitionRemappedAvg_nonneg_of_inter_nonneg {I : Fin N → Set E} {J_tilde : Set E}
    {uHat : Fin N → E → ℝ}
    (hnn : ∀ i : Fin N, 0 ≤ ∫ x in I i ∩ J_tilde, uHat i x ∂μ) :
    0 ≤ partitionRemappedAvg μ I J_tilde uHat := by
  rw [partitionRemappedAvg_def]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun i _ ↦ hnn i)

end RemappingProperties

end PartitionRemapping

/-! ### 3. Concrete Non-Vacuity and Undershoot-Limiting Sharpness Witnesses -/

section Witnesses

/-- **Undershoot-limiting sharpness witness**: at `uBar = 1 / 2`, `ε = 1 / 4`, and `m = -1 / 2`,
the Zhang–Shu parameter equals `1 / 4 ∈ (0, 1)`, limiting `m` hits `ε = 1 / 4` with equality, any
strictly larger parameter (e.g., `θ = 1 / 2`) violates the threshold (`0 < 1 / 4`), and the
perturbation `1 - θ = 3 / 4` attains the boundary bound `δ / (uBar - ε + δ)` sharply at
`δ = 3 / 4`. -/
private theorem zhangShuTheta_sharpness_witness :
    let uBar : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let m : ℝ := -(1 / 2)
    let θ := zhangShuTheta uBar ε m
    θ = 1 / 4 ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      zhangShuLimit (1 : ℝ) uBar θ m = ε ∧
      zhangShuLimit (1 : ℝ) uBar (1 / 2) m < ε ∧
      1 - θ = 3 / 4 ∧
      1 - θ = (3 / 4 : ℝ) / (uBar - ε + 3 / 4) := by
  intro uBar ε m θ
  have hθ : θ = 1 / 4 := by
    dsimp only [θ]
    rw [zhangShuTheta_eq_div_of_lt_of_le (by norm_num [m, ε]) (by norm_num [ε, uBar])]
    norm_num [uBar, ε, m]
  have hlim_eq : zhangShuLimit (1 : ℝ) uBar θ m = ε :=
    zhangShuLimit_at_min_eq_of_lt_of_le (by norm_num [m, ε]) (by norm_num [ε, uBar])
  have hlim_lt : zhangShuLimit (1 : ℝ) uBar (1 / 2) m < ε :=
    zhangShuLimit_lt_of_gt_zhangShuTheta (by norm_num [m, ε]) (by norm_num [ε, uBar])
      (by linarith [hθ])
  refine ⟨hθ, ⟨by linarith, by linarith⟩, hlim_eq, hlim_lt, by linarith, ?_⟩
  rw [hθ]
  norm_num [uBar, ε]

/-- **Singularity and boundary separation witness**: at the constant-state singularity
`uBar = m = 1` with `ε = 1 / 4`, the guarded limiter `zhangShuTheta` evaluates to `1` while the
unguarded formula `zhangShuThetaRaw` collapses to `0` due to `0 / 0 = 0`; at the feasibility
boundary `uBar = ε = 1 / 4` with undershoot `m = -1 / 2`, `zhangShuTheta = 0` forces full
damping to `uBar`. -/
private theorem zhangShuTheta_vs_raw_singularity_witness :
    zhangShuTheta 1 (1 / 4) 1 = 1 ∧
      zhangShuThetaRaw 1 (1 / 4) 1 = 0 ∧
      zhangShuTheta (1 / 4) (1 / 4) (-(1 / 2)) = 0 ∧
      zhangShuLimit (1 : ℝ) (1 / 4)
        (zhangShuTheta (1 / 4) (1 / 4) (-(1 / 2))) (-(1 / 2)) = 1 / 4 := by
  refine ⟨zhangShuTheta_eq_one_of_le (by norm_num), zhangShuThetaRaw_self_left 1 (1 / 4), ?_, ?_⟩
  · rw [zhangShuTheta_eq_div_of_lt_of_le (by norm_num) le_rfl]
    norm_num
  · rw [zhangShuTheta_eq_div_of_lt_of_le (by norm_num) le_rfl]
    simp

private lemma intervalIntegral_affine_eval (a b c d : ℝ) (hab : a ≤ b) :
    ∫ x in Icc a b, (c * x + d) = (c / 2) * (b ^ 2 - a ^ 2) + d * (b - a) := by
  have h1 : IntervalIntegrable (fun x ↦ c * x) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun x : ℝ ↦ c * x) a b)
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ d) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma aedisjoint_icc_split (a b c : ℝ) :
    AEDisjoint volume (Icc a b) (Icc b c) := by
  rw [AEDisjoint]
  exact measure_mono_null
    (fun x hx ↦ mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)) Real.volume_singleton

/-- **Concrete Lebesgue partition-remapping witness**: on `[0, 1]` with `volume`, source cells
`I = ![[0, 1 / 2], [1 / 2, 1]]` and target cells `J = ![[0, 1 / 3], [1 / 3, 1]]` (genuinely
overlapping at boundary points `{1 / 2}` and `{1 / 3}` of measure zero):
- Unlimited affine state `u 0 x = 3 / 2 - 4 * x` (average `1 / 2 > 0` on `I 0`, minimum
  `-1 / 2 < 0`) and `u 1 x = 1 / 60` produces a strictly negative remapped average `-7 / 240 < 0`
  on `J 1`.
- Applying `zhangShuLimit` on `I 0` with `ε = 0` (`θ = 1 / 2`) preserves the cell integral `1 / 4`
  on `I 0`, yields strictly positive remapped averages `2 / 3 > 0` on `J 0` and `13 / 240 > 0` on
  `J 1`, satisfies exact mass conservation `31 / 120` across both partitions, and reproduces
  constant states (`3`). -/
private theorem partitionRemappedAvg_lebesgue_witness :
    let I : Fin 2 → Set ℝ := ![Icc 0 (1 / 2), Icc (1 / 2) 1]
    let J : Fin 2 → Set ℝ := ![Icc 0 (1 / 3), Icc (1 / 3) 1]
    let u : Fin 2 → ℝ → ℝ := ![fun x ↦ (-4 : ℝ) * x + 3 / 2, fun _ ↦ 1 / 60]
    let θ₀ := zhangShuTheta (1 / 2) 0 (-(1 / 2))
    let uHat : Fin 2 → ℝ → ℝ :=
      ![zhangShuLimit (fun _ ↦ (1 : ℝ)) (1 / 2) θ₀ (u 0), u 1]
    partitionRemappedAvg volume I (J 1) u = -(7 / 240) ∧
      partitionRemappedAvg volume I (J 1) u < 0 ∧
      θ₀ = 1 / 2 ∧
      (∫ x in I 0, uHat 0 x = 1 / 4 ∧ ∫ x in I 0, u 0 x = 1 / 4) ∧
      partitionRemappedAvg volume I (J 0) uHat = 2 / 3 ∧
      partitionRemappedAvg volume I (J 1) uHat = 13 / 240 ∧
      0 < partitionRemappedAvg volume I (J 1) uHat ∧
      ∑ j : Fin 2, volume.real (J j) * partitionRemappedAvg volume I (J j) uHat = 31 / 120 ∧
      ∑ i : Fin 2, ∫ x in I i, uHat i x = 31 / 120 ∧
      partitionRemappedAvg volume I (J 1) (fun _ _ ↦ 3) = 3 := by
  intro I J u θ₀ uHat
  have hθ₀ : θ₀ = 1 / 2 := by
    dsimp only [θ₀]
    rw [zhangShuTheta_eq_div_of_lt_of_le (by norm_num) (by norm_num)]
    norm_num
  have huHat0 : ∀ x : ℝ, uHat 0 x = (-2 : ℝ) * x + 1 := fun x ↦ by
    simp only [uHat, Matrix.cons_val_zero, zhangShuLimit_fun_apply, zhangShuLimit_real, hθ₀, u]
    ring
  have hJ0_vol : volume.real (J 0) = 1 / 3 := by
    simp only [J, Matrix.cons_val_zero, Real.volume_real_Icc]
    norm_num
  have hJ1_vol : volume.real (J 1) = 2 / 3 := by
    simp only [J, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_real_Icc]
    norm_num
  have hI0J0 : I 0 ∩ J 0 = Icc (0 : ℝ) (1 / 3) := by
    simp only [I, J, Matrix.cons_val_zero]
    rw [Icc_inter_Icc]
    norm_num
  have hI1J0 : I 1 ∩ J 0 = ∅ := by
    simp only [I, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Icc_inter_Icc, Icc_eq_empty_iff]
    norm_num
  have hI0J1 : I 0 ∩ J 1 = Icc (1 / 3 : ℝ) (1 / 2) := by
    simp only [I, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Icc_inter_Icc]
    norm_num
  have hI1J1 : I 1 ∩ J 1 = Icc (1 / 2 : ℝ) 1 := by
    simp only [I, J, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Icc_inter_Icc]
    norm_num
  have hu_J1 : partitionRemappedAvg volume I (J 1) u = -(7 / 240) := by
    rw [partitionRemappedAvg_def, Fin.sum_univ_two, hI0J1, hI1J1, hJ1_vol]
    have h0 : ∫ x in Icc (1 / 3 : ℝ) (1 / 2), u 0 x = -(1 / 36) := by
      simp only [u, Matrix.cons_val_zero]
      rw [intervalIntegral_affine_eval _ _ _ _ (by norm_num)]
      norm_num
    have h1 : ∫ x in Icc (1 / 2 : ℝ) 1, u 1 x = 1 / 120 := by
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_fin_one, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc]
      norm_num
    rw [h0, h1]; norm_num
  have hI0_u : ∫ x in I 0, u 0 x = 1 / 4 := by
    simp only [I, u, Matrix.cons_val_zero]
    rw [intervalIntegral_affine_eval _ _ _ _ (by norm_num)]
    norm_num
  have hI0_uHat : ∫ x in I 0, uHat 0 x = 1 / 4 := by
    simp only [I, Matrix.cons_val_zero, show uHat 0 = fun x ↦ (-2 : ℝ) * x + 1 from funext huHat0]
    rw [intervalIntegral_affine_eval _ _ _ _ (by norm_num)]
    norm_num
  have hI1_uHat : ∫ x in I 1, uHat 1 x = 1 / 120 := by
    simp only [I, uHat, u, Matrix.cons_val_one, Matrix.cons_val_fin_one, setIntegral_const,
      smul_eq_mul, Real.volume_real_Icc]
    norm_num
  have huHat_J0 : partitionRemappedAvg volume I (J 0) uHat = 2 / 3 := by
    rw [partitionRemappedAvg_def, Fin.sum_univ_two, hI0J0, hI1J0, hJ0_vol, setIntegral_empty,
      add_zero]
    have h0 : ∫ x in Icc (0 : ℝ) (1 / 3), uHat 0 x = 2 / 9 := by
      simp only [show uHat 0 = fun x ↦ (-2 : ℝ) * x + 1 from funext huHat0]
      rw [intervalIntegral_affine_eval _ _ _ _ (by norm_num)]
      norm_num
    rw [h0]; norm_num
  have huHat_J1 : partitionRemappedAvg volume I (J 1) uHat = 13 / 240 := by
    rw [partitionRemappedAvg_def, Fin.sum_univ_two, hI0J1, hI1J1, hJ1_vol]
    have h0 : ∫ x in Icc (1 / 3 : ℝ) (1 / 2), uHat 0 x = 1 / 36 := by
      simp only [show uHat 0 = fun x ↦ (-2 : ℝ) * x + 1 from funext huHat0]
      rw [intervalIntegral_affine_eval _ _ _ _ (by norm_num)]
      norm_num
    have h1 : ∫ x in Icc (1 / 2 : ℝ) 1, uHat 1 x = 1 / 120 := by
      simp only [uHat, u, Matrix.cons_val_one, Matrix.cons_val_fin_one, setIntegral_const,
        smul_eq_mul, Real.volume_real_Icc]
      norm_num
    rw [h0, h1]; norm_num
  have hIm : ∀ i : Fin 2, MeasurableSet (I i) := by
    intro i; fin_cases i <;> exact measurableSet_Icc
  have hIdisj : Pairwise (Function.onFun (AEDisjoint volume) I) := by
    intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hne
    · exact aedisjoint_icc_split 0 (1 / 2) 1
    · exact (aedisjoint_icc_split 0 (1 / 2) 1).symm
    · exact absurd rfl hne
  have hJ1_sub : J 1 ≤ᵐ[volume] ⋃ i : Fin 2, I i := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    simp only [J, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] at hx
    rcases le_or_gt x (1 / 2) with hx0 | hx1
    · exact mem_iUnion.mpr ⟨0, by simp [I, mem_Icc]; constructor <;> linarith⟩
    · exact mem_iUnion.mpr ⟨1, by simp [I, mem_Icc]; constructor <;> linarith⟩
  have hconst : partitionRemappedAvg volume I (J 1) (fun _ _ ↦ 3) = 3 :=
    partitionRemappedAvg_const hIm hIdisj measurableSet_Icc
      (by simp [Real.volume_Icc]; norm_num)
      (by simp [Real.volume_Icc]) hJ1_sub 3
  have hcons_J :
      ∑ j : Fin 2, volume.real (J j) * partitionRemappedAvg volume I (J j) uHat = 31 / 120 := by
    rw [Fin.sum_univ_two, hJ0_vol, hJ1_vol, huHat_J0, huHat_J1]
    norm_num
  have hcons_I : ∑ i : Fin 2, ∫ x in I i, uHat i x = 31 / 120 := by
    rw [Fin.sum_univ_two, hI0_uHat, hI1_uHat]
    norm_num
  exact ⟨hu_J1, by linarith [hu_J1], hθ₀, ⟨hI0_uHat, hI0_u⟩, huHat_J0, huHat_J1,
    by linarith [huHat_J1], hcons_J, hcons_I, hconst⟩

/-- **Partition-defect sharpness witness**: on `I = ![[0, 1]]` with constant state `uHat ≡ 1`
(source mass `1`), overlapping target cells `J_ov = ![[0, 3 / 4], [1 / 4, 1]]` produce excess
remapped mass `3 / 2 ≠ 1`, while a target family `J_gap = ![[0, 1 / 2]]` leaving a gap produces
deficient mass `1 / 2 ≠ 1`. -/
private theorem partitionRemappedAvg_defect_witness :
    let I : Fin 1 → Set ℝ := ![Icc 0 1]
    let J_ov : Fin 2 → Set ℝ := ![Icc 0 (3 / 4), Icc (1 / 4) 1]
    let J_gap : Fin 1 → Set ℝ := ![Icc 0 (1 / 2)]
    let uHat : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
    ∑ j : Fin 2, volume.real (J_ov j) * partitionRemappedAvg volume I (J_ov j) uHat = 3 / 2 ∧
      ∑ j : Fin 1, volume.real (J_gap j) *
        partitionRemappedAvg volume I (J_gap j) uHat = 1 / 2 := by
  intro I J_ov J_gap uHat
  have hJov0 : I 0 ∩ J_ov 0 = Icc (0 : ℝ) (3 / 4) := by
    dsimp only [I, J_ov]
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_zero, Icc_inter_Icc]
    norm_num
  have hJov1 : I 0 ∩ J_ov 1 = Icc (1 / 4 : ℝ) 1 := by
    simp only [I, J_ov, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Icc_inter_Icc]
    norm_num
  have hJgap0 : I 0 ∩ J_gap 0 = Icc (0 : ℝ) (1 / 2) := by
    simp only [I, J_gap, Matrix.cons_val_fin_one]
    rw [Icc_inter_Icc]
    norm_num
  have hvol0 : volume.real (J_ov 0) = 3 / 4 := by
    simp only [J_ov, Matrix.cons_val_zero, Real.volume_real_Icc]
    norm_num
  have hvol1 : volume.real (J_ov 1) = 3 / 4 := by
    simp only [J_ov, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_real_Icc]
    norm_num
  have hvolg : volume.real (J_gap 0) = 1 / 2 := by
    simp only [J_gap, Matrix.cons_val_fin_one, Real.volume_real_Icc]
    norm_num
  constructor
  · rw [Fin.sum_univ_two, partitionRemappedAvg_def, partitionRemappedAvg_def, Fin.sum_univ_one,
      Fin.sum_univ_one, hJov0, hJov1, hvol0, hvol1]
    simp only [uHat, Matrix.cons_val_fin_one, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]
    norm_num
  · rw [Fin.sum_univ_one, partitionRemappedAvg_def, Fin.sum_univ_one, hJgap0, hvolg]
    simp only [uHat, Matrix.cons_val_fin_one, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]
    norm_num

end Witnesses

end PaperLib.NumericalAnalysis.Isoparametric
