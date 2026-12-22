module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convex.SingularSet
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.MeasureTheory.OptimalTransport.MeasurableSelection

/-!
# The Brenier--McCann Theorem for Measures Vanishing on Lipschitz Graphs

This module extends Brenier's theorem (`TauCeti.MeasureTheory.OptimalTransport.Brenier`, which
assumes full-dimensional Haar absolute continuity `μ ≪ ρ`) to the full **Brenier--McCann theorem**
for measures on finite-dimensional real inner product spaces that vanish on globally Lipschitz
hypersurface graphs (`MeasureTheory.VanishesOnLipschitzGraphs`), and in particular for upper
Ahlfors `Q`-regular measures (`MeasureTheory.IsUpperAhlforsRegularWith Q C₂ μ`) above the critical
codimension-one threshold `(Module.finrank ℝ E : ℝ) - 1 < Q`, in Lean with standard axioms.

By Zajíček's covering theorem for multivalued subdifferentials
(`TauCeti.ae_subdifferential_vertical_eq_of_null_lipschitz_graphs`), any measure vanishing on
Lipschitz graphs sees subsingleton subdifferentials almost everywhere without convexity or
measurability assumptions
(`MeasureTheory.VanishesOnLipschitzGraphs.ae_subsingleton_subdifferential`), hence makes every
globally convex real function Fréchet differentiable almost everywhere
(`MeasureTheory.VanishesOnLipschitzGraphs.ae_differentiableAt_of_convexOn_univ`). Combining
subdifferential uniqueness with standard-Borel disintegration and Dirac measurable selection yields
uniqueness and Monge determinism of quadratic optimal transport plans, together with a planar
positive witness on the unit disk and a sharp counterexample on a vertical line segment in
`EuclideanSpace ℝ (Fin 2)` at the critical exponent `Q = d - 1 = 1`.

## Main declarations

- `MeasureTheory.VanishesOnLipschitzGraphs`,
  `MeasureTheory.vanishesOnLipschitzGraphs_def`,
  `MeasureTheory.vanishesOnLipschitzGraphs_iff`:
  predicate asserting that `μ` assigns measure zero to every Lipschitz graph over `(ℝ ∙ e)ᗮ` for
  every unit vector `e : E`, together with stability under `Measure.AbsolutelyContinuous`,
  `Measure.restrict`, scalar multiplication, sum, and translation `(· + c)`.
- `MeasureTheory.IsUpperAhlforsRegularWith.vanishesOnLipschitzGraphs`,
  `MeasureTheory.IsUpperAhlforsRegular.vanishesOnLipschitzGraphs`,
  `MeasureTheory.VanishesOnLipschitzGraphs.of_isAddHaarMeasure`,
  `MeasureTheory.VanishesOnLipschitzGraphs.of_absolutelyContinuous_isAddHaarMeasure`:
  upper Ahlfors `Q`-regular measures with `(Module.finrank ℝ E : ℝ) - 1 < Q` and additive Haar
  measures (`1 ≤ Module.finrank ℝ E`) vanish on Lipschitz graphs.
- `Convex.hasGradientAt_toReal_of_subsingleton_subdifferential`,
  `ConvexOn.hasGradientAt_of_subsingleton_subdifferential`,
  `MeasureTheory.VanishesOnLipschitzGraphs.ae_subsingleton_subdifferential`,
  `MeasureTheory.VanishesOnLipschitzGraphs.ae_differentiableAt_of_convexOn_univ`:
  pointwise differentiability at singleton subdifferentials, Zajíček almost-everywhere
  subdifferential uniqueness, and almost-everywhere differentiability of convex functions.
- `TauCeti.IsCoupling.eq_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential`,
  `MeasureTheory.exists_eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential`,
  `MeasureTheory.eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential`,
  `MeasureTheory.eq_graphPlan_gradient_of_vanishesOnLipschitzGraphs_of_convexOn_univ`:
  uniqueness and Monge graph-plan representation for couplings concentrated on `graph(∂u)`.
- `TauCeti.IsOptimalCoupling.unique_of_vanishesOnLipschitzGraphs`,
  `TauCeti.IsOptimalCoupling.unique_edist_sq_of_vanishesOnLipschitzGraphs`,
  `MeasureTheory.exists_isKantorovichOptimalTransportMap_of_vanishesOnLipschitzGraphs`,
  `MeasureTheory.exists_unique_isOptimalCoupling_of_vanishesOnLipschitzGraphs`,
  `MeasureTheory.exists_isKantorovichOptimalTransportMap_of_isUpperAhlforsRegularWith`,
  `MeasureTheory.exists_unique_isOptimalCoupling_of_isUpperAhlforsRegularWith`:
  the **Brenier--McCann theorem** and its upper Ahlfors `Q`-regular specialization.
- `MeasureTheory.planarUnitDiskProb`,
  `MeasureTheory.isUpperAhlforsRegularWith_planarUnitDiskProb`,
  `MeasureTheory.planarVerticalSegmentProb`,
  `MeasureTheory.isUpperAhlforsRegularWith_planarVerticalSegmentProb`,
  `MeasureTheory.not_vanishesOnLipschitzGraphs_planarVerticalSegmentProb`,
  `MeasureTheory.exists_ne_isOptimalCoupling_planarVerticalSegmentProb`:
  planar positive witness (`Q = 2 > 1`) and critical sharpness counterexample (`Q = 1 = d - 1`).

## References

* William Ford, *Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans*,
  arXiv:2609.35574 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Measures Vanishing on Lipschitz Hypersurface Graphs -/

namespace MeasureTheory

section DefsAndStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A measure `μ` on a real inner product space `E` *vanishes on Lipschitz graphs* if for every
unit vector `e : E` (`‖e‖ = 1`), every Lipschitz constant `K : ℝ≥0`, and every `K`-Lipschitz map
`g : (ℝ ∙ e)ᗮ → ℝ`, `μ` assigns measure zero to the hyperplane graph
`{x : E | ⟪x, e⟫ = g ⟨Submodule.starProjection (ℝ ∙ e)ᗮ x, ...⟩}`. -/
def VanishesOnLipschitzGraphs (μ : Measure E) : Prop :=
  ∀ (e : E), ‖e‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ e)ᗮ → ℝ), LipschitzWith K g →
    μ {x : E | ⟪x, e⟫ = g ⟨(ℝ ∙ e)ᗮ.starProjection x, (ℝ ∙ e)ᗮ.starProjection_apply_mem x⟩} = 0

/-- Definitional unfolding of `MeasureTheory.VanishesOnLipschitzGraphs`. -/
theorem vanishesOnLipschitzGraphs_def (μ : Measure E) :
    VanishesOnLipschitzGraphs μ =
      (∀ (e : E), ‖e‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ e)ᗮ → ℝ), LipschitzWith K g →
        μ {x : E |
          ⟪x, e⟫ = g ⟨(ℝ ∙ e)ᗮ.starProjection x, (ℝ ∙ e)ᗮ.starProjection_apply_mem x⟩} = 0) :=
  rfl

/-- Logical characterization of `MeasureTheory.VanishesOnLipschitzGraphs`. -/
@[grind =]
theorem vanishesOnLipschitzGraphs_iff {μ : Measure E} :
    VanishesOnLipschitzGraphs μ ↔
      ∀ (e : E), ‖e‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ e)ᗮ → ℝ), LipschitzWith K g →
        μ {x : E |
          ⟪x, e⟫ = g ⟨(ℝ ∙ e)ᗮ.starProjection x, (ℝ ∙ e)ᗮ.starProjection_apply_mem x⟩} = 0 :=
  Iff.rfl

/-- Evaluation of `VanishesOnLipschitzGraphs` via `Submodule.orthogonalProjectionOnto`. -/
theorem VanishesOnLipschitzGraphs.measure_graph_orthogonalProjectionOnto_eq_zero {μ : Measure E}
    (hμ : VanishesOnLipschitzGraphs μ) {e : E} (he : ‖e‖ = 1) {K : ℝ≥0} {g : (ℝ ∙ e)ᗮ → ℝ}
    (hg : LipschitzWith K g) :
    μ {x : E | ⟪x, e⟫ = g ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x)} = 0 :=
  hμ e he K g hg

/-- The zero measure vanishes on Lipschitz graphs. -/
@[simp]
theorem VanishesOnLipschitzGraphs.zero : VanishesOnLipschitzGraphs (0 : Measure E) :=
  fun _ _ _ _ _ ↦ by simp

/-- If `μ ≪ ν` and `ν` vanishes on Lipschitz graphs, then `μ` vanishes on Lipschitz graphs. -/
theorem VanishesOnLipschitzGraphs.of_absolutelyContinuous {μ ν : Measure E} (hμν : μ ≪ ν)
    (hν : VanishesOnLipschitzGraphs ν) : VanishesOnLipschitzGraphs μ :=
  fun e he K g hg ↦ hμν (hν e he K g hg)

/-- Restriction of a measure vanishing on Lipschitz graphs to any subset still vanishes on
Lipschitz graphs. -/
theorem VanishesOnLipschitzGraphs.restrict {μ : Measure E} (hμ : VanishesOnLipschitzGraphs μ)
    (s : Set E) : VanishesOnLipschitzGraphs (μ.restrict s) :=
  hμ.of_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous

/-- Scalar multiplication by `a : ℝ≥0∞` preserves `VanishesOnLipschitzGraphs`. -/
theorem VanishesOnLipschitzGraphs.smul {μ : Measure E} (hμ : VanishesOnLipschitzGraphs μ)
    (a : ℝ≥0∞) : VanishesOnLipschitzGraphs (a • μ) := fun e he K g hg ↦ by
  rw [smul_apply, hμ e he K g hg, smul_zero]

/-- The sum of two measures vanishing on Lipschitz graphs vanishes on Lipschitz graphs. -/
theorem VanishesOnLipschitzGraphs.add {μ ν : Measure E} (hμ : VanishesOnLipschitzGraphs μ)
    (hν : VanishesOnLipschitzGraphs ν) : VanishesOnLipschitzGraphs (μ + ν) := fun e he K g hg ↦ by
  rw [add_apply, hμ e he K g hg, hν e he K g hg, add_zero]

/-- Right-translation pushforward `(· + c)` preserves `VanishesOnLipschitzGraphs` on any Borel
real inner product space. -/
theorem VanishesOnLipschitzGraphs.map_add_right [BorelSpace E] {μ : Measure E}
    (hμ : VanishesOnLipschitzGraphs μ) (c : E) :
    VanishesOnLipschitzGraphs (μ.map (· + c)) := by
  intro e he K g hg
  let P : E → (ℝ ∙ e)ᗮ := fun x ↦ ⟨(ℝ ∙ e)ᗮ.starProjection x, (ℝ ∙ e)ᗮ.starProjection_apply_mem x⟩
  have hP_cont : Continuous P := (ℝ ∙ e)ᗮ.starProjection.continuous.subtype_mk _
  have hclosed : IsClosed {x : E | ⟪x, e⟫ = g (P x)} :=
    isClosed_eq (continuous_id.inner continuous_const) (hg.continuous.comp hP_cont)
  have hm_add : Measurable (· + c : E → E) := (continuous_id.add continuous_const).measurable
  rw [Measure.map_apply hm_add hclosed.measurableSet]
  let g' : (ℝ ∙ e)ᗮ → ℝ := fun y ↦ g (y + P c) - ⟪c, e⟫
  have hg' : LipschitzWith K g' := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hd : dist (g (y₁ + P c)) (g (y₂ + P c)) ≤ K * dist (y₁ + P c) (y₂ + P c) :=
      hg.dist_le_mul _ _
    simpa [g', Real.dist_eq, dist_add_right] using hd
  have hpre : (· + c) ⁻¹' {x : E | ⟪x, e⟫ = g (P x)} = {x : E | ⟪x, e⟫ = g' (P x)} := by
    ext x
    have hPadd : P (x + c) = P x + P c := Subtype.ext (map_add (ℝ ∙ e)ᗮ.starProjection x c)
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left, hPadd, g']
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact hμ e he K g' hg'

/-- Left-translation pushforward `(c + ·)` preserves `VanishesOnLipschitzGraphs` on any Borel
real inner product space. -/
theorem VanishesOnLipschitzGraphs.map_add_left [BorelSpace E] {μ : Measure E}
    (hμ : VanishesOnLipschitzGraphs μ) (c : E) :
    VanishesOnLipschitzGraphs (μ.map (c + ·)) := by
  have heq : (c + · : E → E) = (· + c) := funext fun x ↦ add_comm c x
  rw [heq]
  exact hμ.map_add_right c

end DefsAndStability

section OrthogonalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal decomposition along a unit vector `e : E` (`‖e‖ = 1`):
`x = (ℝ ∙ e)ᗮ.starProjection x + ⟪x, e⟫ • e`. -/
private lemma starProjection_orthogonal_add_inner_smul {e : E} (he : ‖e‖ = 1) (x : E) :
    (ℝ ∙ e)ᗮ.starProjection x + ⟪x, e⟫ • e = x := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ he x,
    real_inner_comm e x, sub_add_cancel]

/-- For a unit vector `e : E` (`‖e‖ = 1`), the graph set `{x | ⟪x, e⟫ = g (P x)}` equals the range
of the `(1 + K)`-Lipschitz parametrization `y ↦ (y : E) + g y • e`. -/
private lemma graph_eq_range_lipschitz {e : E} (he : ‖e‖ = 1) {K : ℝ≥0} {g : (ℝ ∙ e)ᗮ → ℝ}
    (hg : LipschitzWith K g) :
    ∃ Φ : (ℝ ∙ e)ᗮ → E, LipschitzWith (1 + K) Φ ∧
      range Φ =
        {x : E | ⟪x, e⟫ = g ⟨(ℝ ∙ e)ᗮ.starProjection x, (ℝ ∙ e)ᗮ.starProjection_apply_mem x⟩} := by
  let Φ : (ℝ ∙ e)ᗮ → E := fun y ↦ (y : E) + g y • e
  refine ⟨Φ, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hsub : Φ y₁ - Φ y₂ = ((y₁ : E) - y₂) + (g y₁ - g y₂) • e := by simp [Φ, sub_smul]; abel
    have hgy : |g y₁ - g y₂| ≤ K * ‖(y₁ : E) - y₂‖ := by
      simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using hg.dist_le_mul y₁ y₂
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, hsub]
    calc ‖((y₁ : E) - y₂) + (g y₁ - g y₂) • e‖
      _ ≤ ‖(y₁ : E) - y₂‖ + ‖(g y₁ - g y₂) • e‖ := norm_add_le _ _
      _ = ‖(y₁ : E) - y₂‖ + |g y₁ - g y₂| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ ≤ ‖(y₁ : E) - y₂‖ + K * ‖(y₁ : E) - y₂‖ := by linarith
      _ = ↑(1 + K) * ‖(y₁ : E) - y₂‖ := by push_cast; ring
  · ext x
    simp only [mem_range, mem_ofPred_eq, Φ]
    constructor
    · rintro ⟨y, rfl⟩
      have hye : ⟪(y : E), e⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      have he_mem : e ∈ (ℝ ∙ e) := Submodule.mem_span_singleton_self e
      have hPe : (ℝ ∙ e)ᗮ.starProjection e = 0 := by
        rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr he_mem, sub_self]
      have hPy : (ℝ ∙ e)ᗮ.starProjection ((y : E) + g y • e) = (y : E) := by
        rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property, hPe, smul_zero,
          add_zero]
      have hinner : ⟪(y : E) + g y • e, e⟫ = g y := by
        rw [inner_add_left, inner_smul_left, hye, real_inner_self_eq_norm_sq, he]
        simp
      rw [hinner]
      congr 1
      exact Subtype.ext hPy.symm
    · intro hx
      refine ⟨⟨(ℝ ∙ e)ᗮ.starProjection x, (ℝ ∙ e)ᗮ.starProjection_apply_mem x⟩, ?_⟩
      dsimp only
      rw [← hx]
      exact starProjection_orthogonal_add_inner_smul he x

end OrthogonalHelpers

section AhlforsAndHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Finiteness of the `(finrank ℝ F)`-dimensional Hausdorff measure of closed balls in any
finite-dimensional real normed space `F`. -/
private lemma hausdorffMeasure_closedBall_lt_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (x : F) (r : ℝ) : μH[(Module.finrank ℝ F : ℝ)] (closedBall x r) < ⊤ :=
  (isCompact_closedBall x r).measure_lt_top

/-- **Upper Ahlfors `Q`-regular measures above codimension one vanish on Lipschitz graphs.**
If `E` is a finite-dimensional real inner product space of dimension `1 ≤ Module.finrank ℝ E` and
`μ` satisfies `IsUpperAhlforsRegularWith Q C₂ μ` with `(Module.finrank ℝ E : ℝ) - 1 < Q`, then
`VanishesOnLipschitzGraphs μ`. -/
theorem IsUpperAhlforsRegularWith.vanishesOnLipschitzGraphs {Q : ℝ} {C₂ : ℝ≥0} {μ : Measure E}
    (h : IsUpperAhlforsRegularWith Q C₂ μ) (hdim : 1 ≤ Module.finrank ℝ E)
    (hQ : (Module.finrank ℝ E : ℝ) - 1 < Q) :
    VanishesOnLipschitzGraphs μ := by
  intro e he K g hg
  obtain ⟨Φ, hΦ, hrange⟩ := graph_eq_range_lipschitz he hg
  rw [← hrange]
  have he_ne : e ≠ 0 := by intro h0; simp [h0] at he
  have hfin_orth : Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he_ne] at hadd
    omega
  have hd_eq : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [hfin_orth, Nat.cast_sub hdim, Nat.cast_one]
  have hd_lt_Q : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) < Q := hd_eq.trans_lt hQ
  have hcover : range Φ = ⋃ N : ℕ, Φ '' closedBall (0 : (ℝ ∙ e)ᗮ) ((N : ℝ) + 1) := by
    rw [← image_univ, ← image_iUnion]
    congr 1
    ext y
    simp only [mem_univ, mem_iUnion, mem_closedBall, dist_zero_right, true_iff]
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    exact ⟨N, hN.le.trans (by linarith)⟩
  rw [hcover, measure_iUnion_null_iff]
  intro N
  let S : Set E := Φ '' closedBall (0 : (ℝ ∙ e)ᗮ) ((N : ℝ) + 1)
  have hH_lt : μH[(Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ)] S < ⊤ := by
    calc μH[(Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ)] S
      _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) *
            μH[(Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ)] (closedBall (0 : (ℝ ∙ e)ᗮ) ((N : ℝ) + 1)) :=
        hΦ.hausdorffMeasure_image_le (Nat.cast_nonneg _) _
      _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ (hausdorffMeasure_closedBall_lt_top _ _)
        rw [ENNReal.rpow_natCast]
        exact ENNReal.pow_lt_top ENNReal.coe_lt_top
  have hHQ_zero : μH[Q] S = 0 :=
    (Measure.hausdorffMeasure_zero_or_top hd_lt_Q S).resolve_right hH_lt.ne
  exact nonpos_iff_eq_zero.mp ((h.measure_le_mul_hausdorffMeasure S).trans_eq (by simp [hHQ_zero]))

/-- Typeclass form of `IsUpperAhlforsRegularWith.vanishesOnLipschitzGraphs`. -/
theorem IsUpperAhlforsRegular.vanishesOnLipschitzGraphs {Q : ℝ} (μ : Measure E)
    [IsUpperAhlforsRegular Q μ] (hdim : 1 ≤ Module.finrank ℝ E)
    (hQ : (Module.finrank ℝ E : ℝ) - 1 < Q) :
    VanishesOnLipschitzGraphs μ :=
  (isUpperAhlforsRegularWith_upperAhlforsRegularConstant Q μ).vanishesOnLipschitzGraphs hdim hQ

/-- Every additive Haar measure on a finite-dimensional real inner product space of dimension at
least `1` vanishes on Lipschitz graphs. -/
theorem VanishesOnLipschitzGraphs.of_isAddHaarMeasure (ρ : Measure E) [ρ.IsAddHaarMeasure]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    VanishesOnLipschitzGraphs ρ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hdim
  have hball_pos : 0 < ρ (ball (0 : E) 1) := measure_ball_pos ρ 0 zero_lt_one
  have hball_top : ρ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let C₂ : ℝ≥0 := (ρ (ball (0 : E) 1)).toNNReal
  have hC₂_pos : 0 < C₂ := ENNReal.toNNReal_pos hball_pos.ne' hball_top
  have hC₂_coe : (C₂ : ℝ≥0∞) = ρ (ball (0 : E) 1) := ENNReal.coe_toNNReal hball_top
  have hreg : IsUpperAhlforsRegularWith (Module.finrank ℝ E : ℝ) C₂ ρ := by
    refine ⟨hC₂_pos, fun x r hr ↦ ?_⟩
    rw [ρ.addHaar_closedBall x hr.le, hC₂_coe, mul_comm, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow hr.le]
  exact hreg.vanishesOnLipschitzGraphs hdim (by linarith)

/-- Every measure absolutely continuous with respect to an additive Haar measure on a
finite-dimensional real inner product space of dimension at least `1` vanishes on Lipschitz
graphs. -/
theorem VanishesOnLipschitzGraphs.of_absolutelyContinuous_isAddHaarMeasure {μ ρ : Measure E}
    [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) (hdim : 1 ≤ Module.finrank ℝ E) :
    VanishesOnLipschitzGraphs μ :=
  (VanishesOnLipschitzGraphs.of_isAddHaarMeasure ρ hdim).of_absolutelyContinuous hμ

end AhlforsAndHaar

end MeasureTheory

/-! ### 2. Zajíček Subdifferential Uniqueness and Convex Differentiability -/

namespace Convex

open TauCeti

section SingletonSubdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise differentiability at a singleton subdifferential.** Let `u : E → EReal` have convex
real epigraph and never take `⊥` on a finite-dimensional real inner product space `E`. If `u` is
finite on a neighborhood of `x` and `∂u(x)` is a subsingleton, then `∂u(x)` is nonempty, the real
representative `z ↦ (u z).toReal` has gradient equal to the unique element `y ∈ ∂u(x)` at `x`, and
`∂u(x) = {∇ (fun z ↦ (u z).toReal) x}`. -/
theorem hasGradientAt_toReal_of_subsingleton_subdifferential {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hbot : ∀ z, u z ≠ ⊥) {x : E}
    (hdom : ∀ᶠ z in 𝓝 x, u z ≠ ⊤)
    (hsub : (subdifferential (innerₗ E) u x).Subsingleton) :
    ∃ y : E, subdifferential (innerₗ E) u x = {y} ∧
      HasGradientAt (fun z ↦ (u z).toReal) y x := by
  have hx_int : x ∈ interior {z | u z ≠ ⊤} := mem_interior_iff_mem_nhds.mpr hdom
  have hd : DifferentiableAt ℝ (fun z ↦ (u z).toReal) x :=
    (differentiableAt_toReal_iff_subsingleton_subdifferential hu hbot hx_int).mpr hsub
  have hy : ∇ (fun z ↦ (u z).toReal) x ∈ subdifferential (innerₗ E) u x :=
    gradient_toReal_mem_subdifferential hu hbot (interior_subset hx_int) hd
  have hsing : subdifferential (innerₗ E) u x = {∇ (fun z ↦ (u z).toReal) x} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hy, fun y' hy' ↦ hsub hy' hy⟩
  exact ⟨_, hsing, hd.hasGradientAt⟩

end SingletonSubdifferential

end Convex

namespace ConvexOn

/-- If a real-valued convex function `φ : E → ℝ` on a finite-dimensional real inner product space
has a subsingleton subdifferential at `x`, then `φ` is Fréchet differentiable at `x` with gradient
equal to the unique element of `∂φ(x)`. -/
theorem hasGradientAt_of_subsingleton_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {x : E}
    (hsub : (TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x).Subsingleton) :
    DifferentiableAt ℝ φ x ∧
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x = {∇ φ x} := by
  have hepi : Convex ℝ {p : E × ℝ | (φ p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hφ
  obtain ⟨y, hsing, hgrad⟩ := hepi.hasGradientAt_toReal_of_subsingleton_subdifferential
    (fun z ↦ EReal.coe_ne_bot (φ z)) (Eventually.of_forall fun z ↦ EReal.coe_ne_top (φ z)) hsub
  have hgrad' : HasGradientAt φ y x := by simpa only [EReal.toReal_coe] using hgrad
  exact ⟨hgrad'.differentiableAt, hsing.trans (congrArg singleton hgrad'.gradient.symm)⟩

end ConvexOn

namespace MeasureTheory

section Zajicek

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Directional subdifferential uniqueness along a unit vector.**
On any Borel real inner product space `E` (even infinite-dimensional), if
`VanishesOnLipschitzGraphs μ`, then for every `u : E → EReal` and every unit vector `e : E`
(`‖e‖ = 1`), `⟪y₁, e⟫ = ⟪y₂, e⟫` holds for all `y₁, y₂ ∈ ∂u(x)` at `μ`-almost every `x`. -/
theorem VanishesOnLipschitzGraphs.ae_inner_eq_of_mem_subdifferential {μ : Measure E}
    (hμ : VanishesOnLipschitzGraphs μ) (u : E → EReal) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ x ∂μ, ∀ y₁ ∈ TauCeti.subdifferential (innerₗ E) u x,
      ∀ y₂ ∈ TauCeti.subdifferential (innerₗ E) u x, ⟪y₁, e⟫ = ⟪y₂, e⟫ := by
  let H : Submodule ℝ E := (ℝ ∙ e)ᗮ
  let fwd : E → H × ℝ := fun x ↦ (H.orthogonalProjectionOnto x, ⟪x, e⟫)
  let inv : H × ℝ → E := fun p ↦ (p.1 : E) + p.2 • e
  have hcont_fwd : Continuous fwd :=
    H.orthogonalProjectionOnto.continuous.prodMk (continuous_id.inner continuous_const)
  have hcont_inv : Continuous inv :=
    (continuous_subtypeVal.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hleft : Function.LeftInverse inv fwd := fun x ↦ by
    dsimp [fwd, inv]
    exact starProjection_orthogonal_add_inner_smul he x
  have hright : Function.RightInverse inv fwd := fun p ↦ by
    rcases p with ⟨y, t⟩
    have hye : ⟪(y : E), e⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hPe : H.starProjection e = 0 := by
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e), sub_self]
    have hPy : H.starProjection ((y : E) + t • e) = (y : E) := by
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property, hPe, smul_zero,
          add_zero]
    ext1
    · exact Subtype.ext hPy
    · dsimp [fwd, inv]
      rw [inner_add_left, inner_smul_left, hye, real_inner_self_eq_norm_sq, he]
      simp
  let Φ : E ≃ᵐ H × ℝ :=
    { toFun := fwd
      invFun := inv
      left_inv := hleft
      right_inv := hright
      measurable_toFun := hcont_fwd.measurable
      measurable_invFun := hcont_inv.measurable }
  let f : H × ℝ → EReal := fun p ↦ u (inv p)
  have hnull : ∀ (K : ℝ≥0) (g : H → ℝ), LipschitzWith K g →
      (μ.map Φ) {p : H × ℝ | p.2 = g p.1} = 0 := by
    intro K g hg
    have hcl : IsClosed {p : H × ℝ | p.2 = g p.1} :=
      isClosed_eq continuous_snd (hg.continuous.comp continuous_fst)
    rw [Measure.map_apply Φ.measurable hcl.measurableSet]
    exact hμ e he K g hg
  have hae_map := TauCeti.ae_subdifferential_vertical_eq_of_null_lipschitz_graphs f hnull
  have hae : ∀ᵐ x ∂μ,
      ∀ α ∈ TauCeti.subdifferential (topDualPairing ℝ (H × ℝ)).flip f (Φ x),
      ∀ β ∈ TauCeti.subdifferential (topDualPairing ℝ (H × ℝ)).flip f (Φ x),
        α (0, 1) = β (0, 1) :=
    ae_of_ae_map Φ.measurable.aemeasurable hae_map
  -- Transport each subgradient `y ∈ ∂u(x)` to a continuous linear functional `ℓ y` on `H × ℝ`:
  let invCLM : H × ℝ →L[ℝ] E :=
    H.subtypeL.comp (ContinuousLinearMap.fst ℝ H ℝ) +
      (ContinuousLinearMap.snd ℝ H ℝ).smulRight e
  have hinvCLM : ∀ p : H × ℝ, invCLM p = inv p := fun _ ↦ rfl
  let ℓ : E → (H × ℝ) →L[ℝ] ℝ := fun y ↦ (innerSL ℝ y).comp invCLM
  have hℓ_eval : ∀ y : E, ℓ y (0, 1) = ⟪y, e⟫ := fun y ↦ by
    simp [ℓ, invCLM]
  have hℓ_sub : ∀ (x y : E), y ∈ TauCeti.subdifferential (innerₗ E) u x →
      ℓ y ∈ TauCeti.subdifferential (topDualPairing ℝ (H × ℝ)).flip f (Φ x) := by
    intro x y hy
    obtain ⟨hy_bot, hy_top, hy_le⟩ := (TauCeti.mem_subdifferential_iff (innerₗ E)).mp hy
    have hfx : f (Φ x) = u x := congrArg u (hleft x)
    rw [TauCeti.mem_subdifferential_iff, hfx]
    refine ⟨hy_bot, hy_top, fun p ↦ ?_⟩
    have hpair : (topDualPairing ℝ (H × ℝ)).flip (p - Φ x) (ℓ y) =
        innerₗ E (inv p - x) y := by
      simp only [LinearMap.flip_apply, topDualPairing_apply, ℓ, ContinuousLinearMap.comp_apply,
        hinvCLM, innerSL_apply_apply, innerₗ_apply_apply]
      have hsub_inv : inv (p - Φ x) = inv p - x := by
        calc inv (p - Φ x) = invCLM (p - Φ x) := rfl
          _ = invCLM p - invCLM (Φ x) := map_sub invCLM p (Φ x)
          _ = inv p - inv (fwd x) := rfl
          _ = inv p - x := by rw [hleft x]
      rw [hsub_inv, real_inner_comm]
    rw [hpair]
    exact hy_le (inv p)
  filter_upwards [hae] with x hx y₁ hy₁ y₂ hy₂
  rw [← hℓ_eval y₁, ← hℓ_eval y₂]
  exact hx (ℓ y₁) (hℓ_sub x y₁ hy₁) (ℓ y₂) (hℓ_sub x y₂ hy₂)

variable [FiniteDimensional ℝ E]

/-- **Zajíček's subdifferential uniqueness theorem for measures vanishing on Lipschitz graphs.**
On a finite-dimensional real inner product space `E`, if `VanishesOnLipschitzGraphs μ`, then for
every extended-real function `u : E → EReal` (with no convexity or measurability assumptions),
`(TauCeti.subdifferential (innerₗ E) u x).Subsingleton` holds for `μ`-almost every `x`. -/
theorem VanishesOnLipschitzGraphs.ae_subsingleton_subdifferential {μ : Measure E}
    (hμ : VanishesOnLipschitzGraphs μ) (u : E → EReal) :
    ∀ᵐ x ∂μ, (TauCeti.subdifferential (innerₗ E) u x).Subsingleton := by
  let b := stdOrthonormalBasis ℝ E
  have hall : ∀ i : Fin (Module.finrank ℝ E),
      ∀ᵐ x ∂μ, ∀ y₁ ∈ TauCeti.subdifferential (innerₗ E) u x,
        ∀ y₂ ∈ TauCeti.subdifferential (innerₗ E) u x, ⟪y₁, b i⟫ = ⟪y₂, b i⟫ :=
    fun i ↦ hμ.ae_inner_eq_of_mem_subdifferential u (b.orthonormal.1 i)
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with x hx y₁ hy₁ y₂ hy₂
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  calc ⟪b i, y₁⟫ = ⟪y₁, b i⟫ := real_inner_comm _ _
    _ = ⟪y₂, b i⟫ := hx i y₁ hy₁ y₂ hy₂
    _ = ⟪b i, y₂⟫ := real_inner_comm _ _

/-- **Almost-everywhere convex differentiability under `VanishesOnLipschitzGraphs`.**
If `μ` vanishes on Lipschitz graphs on a finite-dimensional real inner product space `E` and
`φ : E → ℝ` is convex on `Set.univ`, then at `μ`-almost every `x`, `φ` is differentiable at `x`
and `∂φ(x) = {∇ φ x}`. -/
theorem VanishesOnLipschitzGraphs.ae_differentiableAt_of_convexOn_univ {μ : Measure E}
    (hμ : VanishesOnLipschitzGraphs μ) {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x ∧
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x = {∇ φ x} := by
  filter_upwards [hμ.ae_subsingleton_subdifferential (fun z ↦ (φ z : EReal))] with x hx
  exact ConvexOn.hasGradientAt_of_subsingleton_subdifferential hφ hx

end Zajicek

end MeasureTheory

/-! ### 3. The Brenier--McCann Theorem -/

namespace TauCeti.IsCoupling

open TauCeti

/-- **Uniqueness of couplings concentrated on a subdifferential graph.**
If `μ` is a finite measure vanishing on Lipschitz graphs and `π₁, π₂` couple `μ` with `ν₁, ν₂`
while concentrating on `{(x, y) | y ∈ ∂u(x)}` for an arbitrary `u : E → EReal`, then `π₁ = π₂`. -/
theorem eq_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν₁ ν₂ : Measure E} [IsFiniteMeasure μ] {π₁ π₂ : Measure (E × E)}
    (hπ₁ : IsCoupling π₁ μ ν₁) (hμ : VanishesOnLipschitzGraphs μ)
    (hπ₂ : IsCoupling π₂ μ ν₂) {u : E → EReal}
    (hsub₁ : ∀ᵐ z ∂π₁, z.2 ∈ subdifferential (innerₗ E) u z.1)
    (hsub₂ : ∀ᵐ z ∂π₂, z.2 ∈ subdifferential (innerₗ E) u z.1) :
    π₁ = π₂ := by
  have : IsFiniteMeasure π₁ := hπ₁.isFiniteMeasure
  exact hπ₁.eq_of_ae_mem_of_subsingleton hπ₂
    (s := {z : E × E | z.2 ∈ subdifferential (innerₗ E) u z.1}) hsub₁ hsub₂
    (hμ.ae_subsingleton_subdifferential u)

end TauCeti.IsCoupling

namespace TauCeti.IsOptimalCoupling

open TauCeti

/-- **Uniqueness of optimal quadratic couplings under `VanishesOnLipschitzGraphs`.**
Between finite measures on a finite-dimensional real inner product space, if `μ` vanishes on
Lipschitz graphs and the optimal quadratic cost for `‖z.1 - z.2‖ ^ 2 / 2` is finite, any two
optimal couplings `π₁` and `π₂` of `(μ, ν)` are equal. -/
theorem unique_of_vanishesOnLipschitzGraphs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] {π₁ π₂ : Measure (E × E)}
    (h₁ : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π₁ μ ν)
    (hμ : VanishesOnLipschitzGraphs μ)
    (h₂ : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π₂ μ ν)
    (hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    π₁ = π₂ := by
  have hsum := h₁.add h₂
  have hfin_sum : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (μ + μ) (ν + ν) ≠ ∞ := by
    rw [← hsum.lintegral_eq, lintegral_add_measure, h₁.lintegral_eq, h₂.lintegral_eq]
    exact ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩
  obtain ⟨u, -, -, -, -, hsupp⟩ := hsum.exists_support_subset_subdifferential hfin_sum
  have hae_sum : ∀ᵐ z ∂(π₁ + π₂), z.2 ∈ subdifferential (innerₗ E) u z.1 := by
    filter_upwards [(π₁ + π₂).support_mem_ae] with z hz using hsupp hz
  exact h₁.toIsCoupling.eq_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential hμ
    h₂.toIsCoupling
    (ae_mono (Measure.le_add_right le_rfl) hae_sum)
    (ae_mono (Measure.le_add_left le_rfl) hae_sum)

/-- **Uniqueness of optimal `edist ^ 2` couplings under `VanishesOnLipschitzGraphs`.**
If `μ` is a finite measure vanishing on Lipschitz graphs and `wassersteinEDist 2 μ ν ≠ ∞`, any two
optimal couplings for `z ↦ edist z.1 z.2 ^ (2 : ℝ)` are equal. -/
theorem unique_edist_sq_of_vanishesOnLipschitzGraphs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] {π₁ π₂ : Measure (E × E)}
    (h₁ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π₁ μ ν)
    (hμ : VanishesOnLipschitzGraphs μ)
    (h₂ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π₂ μ ν)
    (hfin : wassersteinEDist 2 μ ν ≠ ∞) :
    π₁ = π₂ := by
  have hfin' : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
    have h2 := wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top μ ν
    rw [ENNReal.toReal_ofNat, funext edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top] at h2
    refine fun htop ↦ ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin ?_
    rw [h2, htop, ENNReal.mul_top two_ne_zero]
  have h₁' := isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two h₁
  have h₂' := isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two h₂
  exact h₁'.unique_of_vanishesOnLipschitzGraphs hμ h₂' hfin'

end TauCeti.IsOptimalCoupling

namespace MeasureTheory

open TauCeti

section BrenierMcCann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Measurable Monge selection on a subdifferential graph.**
If `μ` is a finite measure vanishing on Lipschitz graphs and `π` couples `μ` and `ν` with
`z.2 ∈ ∂u(z.1)` for `π`-almost every `z`, then `π = graphPlan T μ` for a Borel measurable map
`T : E → E` pushing `μ` to `ν` with `T x ∈ ∂u(x)` for `μ`-almost every `x`. -/
theorem exists_eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential
    {μ ν : Measure E} [IsFiniteMeasure μ] {π : Measure (E × E)}
    (hμ : VanishesOnLipschitzGraphs μ) (hπ : IsCoupling π μ ν) {u : E → EReal}
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdifferential (innerₗ E) u z.1) :
    ∃ T : E → E, Measurable T ∧ HasLaw T ν μ ∧
      (∀ᵐ x ∂μ, T x ∈ subdifferential (innerₗ E) u x) ∧ π = graphPlan T μ := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hdirac := hπ.ae_exists_condKernel_eq_dirac
    (s := {z : E × E | z.2 ∈ subdifferential (innerₗ E) u z.1}) hsub
    (hμ.ae_subsingleton_subdifferential u)
  obtain ⟨T, hT_meas, hT_law, hπ_eq⟩ := hπ.exists_graphPlan_of_ae_exists_condKernel_eq_dirac
    (hdirac.mono fun x ⟨y, _, hy⟩ ↦ ⟨y, hy⟩)
  have hdet_eq : Kernel.deterministic T hT_meas =ᵐ[μ] π.condKernel :=
    (hπ.ae_eq_condKernel_iff_compProd_eq _).mpr
      ((Measure.compProd_deterministic hT_meas).trans (graphPlan_def T μ ▸ hπ_eq.symm))
  have hT_sub : ∀ᵐ x ∂μ, T x ∈ subdifferential (innerₗ E) u x := by
    filter_upwards [hdirac, hdet_eq] with x ⟨y, hy_sub, hy_ker⟩ hx_det
    have hdirac_eq : Measure.dirac (T x) = Measure.dirac y := by
      simpa [Kernel.deterministic_apply] using hx_det.trans hy_ker
    have hTy : T x = y := by
      by_contra hne
      have h1 : Measure.dirac (T x) ({T x} : Set E) = 1 := Measure.dirac_apply_of_mem rfl
      have h0 : Measure.dirac y ({T x} : Set E) = 0 := by
        rw [Measure.dirac_apply' y (measurableSet_singleton (T x)),
          Set.indicator_of_notMem (by simpa [mem_singleton_iff] using Ne.symm hne)]
      rw [hdirac_eq, h0] at h1
      exact zero_ne_one h1
    rwa [hTy]
  exact ⟨T, hT_meas, hT_law, hT_sub, hπ_eq⟩

/-- **Graph-plan identification for any subgradient selection.**
If `μ` is a finite measure vanishing on Lipschitz graphs, `π` couples `μ` and `ν` with
`z.2 ∈ ∂u(z.1)` `π`-almost everywhere, and `T : E → E` satisfies `T x ∈ ∂u(x)` `μ`-almost
everywhere, then `T` is automatically `μ`-almost everywhere measurable with law `ν` and
`π = graphPlan T μ`. -/
theorem eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential
    {μ ν : Measure E} [IsFiniteMeasure μ] {π : Measure (E × E)}
    (hμ : VanishesOnLipschitzGraphs μ) (hπ : IsCoupling π μ ν) {u : E → EReal}
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdifferential (innerₗ E) u z.1)
    {T : E → E} (hT_sub : ∀ᵐ x ∂μ, T x ∈ subdifferential (innerₗ E) u x) :
    HasLaw T ν μ ∧ π = graphPlan T μ := by
  obtain ⟨S, -, hS_law, hS_sub, hπ_eq⟩ :=
    exists_eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential hμ hπ hsub
  have hST : S =ᵐ[μ] T := by
    filter_upwards [hμ.ae_subsingleton_subdifferential u, hS_sub, hT_sub] with x hx hSx hTx
    exact hx hSx hTx
  exact ⟨hS_law.congr hST.symm, hπ_eq.trans (graphPlan_congr hST)⟩

/-- **Graph-plan identification for globally convex real potentials.**
If `μ` is a finite measure vanishing on Lipschitz graphs, `φ : E → ℝ` is convex on `Set.univ`,
and `π` couples `μ` and `ν` with `z.2 ∈ ∂φ(z.1)` `π`-almost everywhere, then
`π = graphPlan (∇ φ) μ`. -/
theorem eq_graphPlan_gradient_of_vanishesOnLipschitzGraphs_of_convexOn_univ
    {μ ν : Measure E} [IsFiniteMeasure μ] {π : Measure (E × E)}
    (hμ : VanishesOnLipschitzGraphs μ) (hπ : IsCoupling π μ ν)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : ∀ᵐ z ∂π, z.2 ∈ subdifferential (innerₗ E) (fun x ↦ (φ x : EReal)) z.1) :
    π = graphPlan (∇ φ) μ := by
  obtain ⟨S, -, -, hS_sub, hπ_eq⟩ :=
    exists_eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential hμ hπ hsub
  have hST : S =ᵐ[μ] ∇ φ := by
    filter_upwards [hμ.ae_differentiableAt_of_convexOn_univ hφ, hS_sub] with x ⟨_, hsing⟩ hSx
    rw [hsing] at hSx
    exact mem_singleton_iff.mp hSx
  exact hπ_eq.trans (graphPlan_congr hST)

/-- **The Brenier--McCann Theorem.**
Let `μ` be a probability measure on a finite-dimensional real inner product space `E` that vanishes
on Lipschitz graphs, let `ν` be a measure on `E`, and assume finite optimal quadratic transport cost
`transportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞`. Then there exist a proper
lower semicontinuous convex potential `u : E → EReal` and a Borel measurable map `T : E → E` such
that:
- `T x ∈ ∂u(x)` for `μ`-almost every `x`;
- `T` is a Kantorovich-optimal transport map from `μ` to `ν`;
- `graphPlan T μ` is the unique optimal coupling of `(μ, ν)` for the quadratic cost;
- `T` is unique up to `μ`-almost everywhere equality among Kantorovich-optimal transport maps. -/
theorem exists_isKantorovichOptimalTransportMap_of_vanishesOnLipschitzGraphs
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hμ : VanishesOnLipschitzGraphs μ)
    (hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃ (u : E → EReal) (T : E → E),
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧ (∃ x, u x ≠ ⊤) ∧ Measurable T ∧
      (∀ᵐ x ∂μ, T x ∈ subdifferential (innerₗ E) u x) ∧
      IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T ∧
      (∀ π, IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ↔
        π = graphPlan T μ) ∧
      ∀ S : E → E,
        IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν S → S =ᵐ[μ] T := by
  have := isProbabilityMeasure_right_of_transportCost_ne_top hfin
  have hc : Continuous fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) :=
    continuous_ofReal_norm_sub_sq_div_two
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν hc.lowerSemicontinuous
  obtain ⟨u, hconv, hlsc, hbot, htop, hsupp⟩ := hπ.exists_support_subset_subdifferential hfin
  have hsub : ∀ᵐ z ∂π, z.2 ∈ subdifferential (innerₗ E) u z.1 := by
    filter_upwards [π.support_mem_ae] with z hz using hsupp hz
  obtain ⟨T, hT_meas, hT_law, hT_sub, hπ_eq⟩ :=
    exists_eq_graphPlan_of_vanishesOnLipschitzGraphs_of_ae_mem_subdifferential hμ hπ.toIsCoupling
      hsub
  have hiff : ∀ S : E → E, HasLaw S ν μ →
      (IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν S ↔
        IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (graphPlan S μ) μ ν) :=
    fun S hS ↦ isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hS
      hc.measurable.aemeasurable
  refine ⟨u, T, hconv, hlsc, hbot, htop, hT_meas, hT_sub, (hiff T hT_law).mpr (hπ_eq ▸ hπ),
    fun σ ↦ ⟨fun hσ ↦ (hσ.unique_of_vanishesOnLipschitzGraphs hμ hπ hfin).trans hπ_eq,
      fun hσ ↦ hσ ▸ hπ_eq ▸ hπ⟩, fun S hS ↦ ?_⟩
  exact (graphPlan_eq_graphPlan_iff hS.toHasLaw.aemeasurable hT_meas.aemeasurable).mp
    ((((hiff S hS.toHasLaw).mp hS).unique_of_vanishesOnLipschitzGraphs hμ hπ hfin).trans hπ_eq)

/-- **Existence and uniqueness of the optimal quadratic coupling under
`VanishesOnLipschitzGraphs`.** -/
theorem exists_unique_isOptimalCoupling_of_vanishesOnLipschitzGraphs
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hμ : VanishesOnLipschitzGraphs μ)
    (hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃! π : Measure (E × E),
      IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν := by
  obtain ⟨_, T, -, -, -, -, -, -, -, hπ_iff, -⟩ :=
    exists_isKantorovichOptimalTransportMap_of_vanishesOnLipschitzGraphs hμ hfin
  exact ⟨graphPlan T μ, (hπ_iff _).mpr rfl, fun σ hσ ↦ (hπ_iff σ).mp hσ⟩

/-- **Brenier--McCann Theorem for upper Ahlfors `Q`-regular measures (`n - 1 < Q`).**
If `1 ≤ Module.finrank ℝ E`, `(Module.finrank ℝ E : ℝ) - 1 < Q`, and `μ` is an upper Ahlfors
`Q`-regular probability measure on `E`, then for any `ν` at finite quadratic transport cost there
exists an almost-everywhere unique Borel measurable Kantorovich-optimal transport map `T : E → E`
inducing the unique optimal coupling `graphPlan T μ`. -/
theorem exists_isKantorovichOptimalTransportMap_of_isUpperAhlforsRegularWith
    {Q : ℝ} {C₂ : ℝ≥0} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hreg : IsUpperAhlforsRegularWith Q C₂ μ) (hdim : 1 ≤ Module.finrank ℝ E)
    (hQ : (Module.finrank ℝ E : ℝ) - 1 < Q)
    (hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃ (u : E → EReal) (T : E → E),
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧ (∃ x, u x ≠ ⊤) ∧ Measurable T ∧
      (∀ᵐ x ∂μ, T x ∈ subdifferential (innerₗ E) u x) ∧
      IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T ∧
      (∀ π, IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ↔
        π = graphPlan T μ) ∧
      ∀ S : E → E,
        IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν S → S =ᵐ[μ] T :=
  exists_isKantorovichOptimalTransportMap_of_vanishesOnLipschitzGraphs
    (hreg.vanishesOnLipschitzGraphs hdim hQ) hfin

/-- **Existence and uniqueness of the optimal quadratic coupling for upper Ahlfors `Q`-regular
measures (`n - 1 < Q`).** -/
theorem exists_unique_isOptimalCoupling_of_isUpperAhlforsRegularWith
    {Q : ℝ} {C₂ : ℝ≥0} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hreg : IsUpperAhlforsRegularWith Q C₂ μ) (hdim : 1 ≤ Module.finrank ℝ E)
    (hQ : (Module.finrank ℝ E : ℝ) - 1 < Q)
    (hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃! π : Measure (E × E),
      IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν :=
  exists_unique_isOptimalCoupling_of_vanishesOnLipschitzGraphs
    (hreg.vanishesOnLipschitzGraphs hdim hQ) hfin

end BrenierMcCann

end MeasureTheory

/-! ### 4. Planar Positive Witness and Critical `Q = d - 1` Sharpness Counterexample -/

namespace MeasureTheory

section PlanarWitnesses

/-- Local abbreviation for the Euclidean plane `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Normalized uniform probability measure on the closed unit disk in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitDiskProb : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal Real.pi)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (closedBall 0 1)

/-- Definitional unfolding of `MeasureTheory.planarUnitDiskProb`. -/
theorem planarUnitDiskProb_def :
    planarUnitDiskProb =
      (ENNReal.ofReal Real.pi)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (closedBall 0 1) :=
  rfl

/-- `planarUnitDiskProb` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasurePlanarUnitDiskProb :
    IsProbabilityMeasure planarUnitDiskProb where
  measure_univ := by
    rw [planarUnitDiskProb_def, smul_apply, Measure.restrict_apply_univ,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]

/-- Positive upper Ahlfors `2`-regular witness on `EuclideanSpace ℝ (Fin 2)`:
`planarUnitDiskProb` satisfies `IsUpperAhlforsRegularWith 2 1` (with `2 > finrank ℝ ℝ² - 1 = 1`). -/
theorem isUpperAhlforsRegularWith_planarUnitDiskProb :
    IsUpperAhlforsRegularWith 2 1 planarUnitDiskProb := by
  refine ⟨one_pos, fun x r hr ↦ ?_⟩
  rw [planarUnitDiskProb_def, smul_apply, smul_eq_mul, ENNReal.coe_one, one_mul]
  have hle : (volume : Measure Plane).restrict (closedBall 0 1) (closedBall x r) ≤
      (volume : Measure Plane) (closedBall x r) := Measure.restrict_apply_le _ _
  calc (ENNReal.ofReal Real.pi)⁻¹ *
        (volume : Measure Plane).restrict (closedBall 0 1) (closedBall x r)
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * (volume : Measure Plane) (closedBall x r) :=
      mul_le_mul_right hle _
    _ = (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
      rw [EuclideanSpace.volume_closedBall_fin_two]
    _ = ENNReal.ofReal r ^ (2 : ℝ) := by
      rw [mul_comm (ENNReal.ofReal r ^ 2), ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- `planarUnitDiskProb` vanishes on all Lipschitz graphs in `EuclideanSpace ℝ (Fin 2)`. -/
theorem vanishesOnLipschitzGraphs_planarUnitDiskProb :
    VanishesOnLipschitzGraphs planarUnitDiskProb :=
  isUpperAhlforsRegularWith_planarUnitDiskProb.vanishesOnLipschitzGraphs (by simp) (by simp)

private lemma continuous_single_one :
    Continuous (EuclideanSpace.single (1 : Fin 2) : ℝ → Plane) := by
  have heq : (EuclideanSpace.single (1 : Fin 2) : ℝ → Plane) =
      fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext t i
    fin_cases i <;> simp
  rw [heq]
  exact continuous_id.smul continuous_const

/-- Normalized `1`-dimensional length probability measure on the vertical segment
`{0} × [-1, 1] ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def planarVerticalSegmentProb : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ •
    ((volume : Measure ℝ).restrict (Icc (-1) 1)).map
      (EuclideanSpace.single (1 : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `MeasureTheory.planarVerticalSegmentProb`. -/
theorem planarVerticalSegmentProb_def :
    planarVerticalSegmentProb =
      (2 : ℝ≥0∞)⁻¹ •
        ((volume : Measure ℝ).restrict (Icc (-1) 1)).map
          (EuclideanSpace.single (1 : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- `planarVerticalSegmentProb` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasurePlanarVerticalSegmentProb :
    IsProbabilityMeasure planarVerticalSegmentProb where
  measure_univ := by
    rw [planarVerticalSegmentProb_def, smul_apply,
      Measure.map_apply continuous_single_one.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    rw [show (1 : ℝ) - (-1) = 2 by ring, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Critical-exponent regularity (`Q = 1 = finrank ℝ ℝ² - 1`): `planarVerticalSegmentProb` is upper
Ahlfors `1`-regular with constant `C₂ = 1`. -/
theorem isUpperAhlforsRegularWith_planarVerticalSegmentProb :
    IsUpperAhlforsRegularWith 1 1 planarVerticalSegmentProb := by
  refine ⟨one_pos, fun x r hr ↦ ?_⟩
  let ι : ℝ → Plane := EuclideanSpace.single (1 : Fin 2)
  rw [planarVerticalSegmentProb_def, smul_apply,
    Measure.map_apply continuous_single_one.measurable measurableSet_closedBall,
    ENNReal.coe_one, one_mul, ENNReal.rpow_one, smul_eq_mul]
  have hsub : ι ⁻¹' closedBall x r ⊆ Icc (x 1 - r) (x 1 + r) := by
    intro t ht
    rw [mem_preimage, mem_closedBall] at ht
    have hcoord : |t - x 1| ≤ dist (ι t) x := by
      have hsq : (t - x 1) ^ 2 ≤ ‖ι t - x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h1 : (ι t - x) 1 = t - x 1 := by simp [ι]
        rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith [sq_nonneg ((ι t - x) 0)]
      rw [dist_eq_norm]
      exact (Real.sqrt_sq_eq_abs (t - x 1)) ▸
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have habs : |t - x 1| ≤ r := hcoord.trans ht
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  calc (2 : ℝ≥0∞)⁻¹ * ((volume : Measure ℝ).restrict (Icc (-1) 1)) (ι ⁻¹' closedBall x r)
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (volume : Measure ℝ) (ι ⁻¹' closedBall x r) :=
      mul_le_mul_right (Measure.restrict_apply_le _ _) _
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (volume : Measure ℝ) (Icc (x 1 - r) (x 1 + r)) :=
      mul_le_mul_right (measure_mono hsub) _
    _ = ENNReal.ofReal r := by
      rw [Real.volume_Icc, show x 1 + r - (x 1 - r) = 2 * r by ring,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- At the critical exponent `Q = d - 1 = 1`, `planarVerticalSegmentProb` fails
`VanishesOnLipschitzGraphs` (it assigns mass `1` to the vertical axis `{x | ⟪x, e₀⟫ = 0}`). -/
theorem not_vanishesOnLipschitzGraphs_planarVerticalSegmentProb :
    ¬ VanishesOnLipschitzGraphs planarVerticalSegmentProb := by
  intro hvan
  let e₀ : Plane := EuclideanSpace.single 0 1
  let ι : ℝ → Plane := EuclideanSpace.single (1 : Fin 2)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hzero := hvan e₀ he₀ 0 (fun _ ↦ 0) (LipschitzWith.const 0)
  have huniv_sub : (univ : Set ℝ) ⊆ ι ⁻¹' {x : Plane | ⟪x, e₀⟫ = (0 : ℝ)} := by
    intro t _
    simp [ι, e₀, PiLp.inner_apply]
  have hm1 : planarVerticalSegmentProb {x : Plane | ⟪x, e₀⟫ = 0} = 1 := by
    have hcl : IsClosed {x : Plane | ⟪x, e₀⟫ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    rw [planarVerticalSegmentProb_def, smul_apply,
      Measure.map_apply continuous_single_one.measurable hcl.measurableSet]
    have hpre_eq : ι ⁻¹' {x : Plane | ⟪x, e₀⟫ = 0} = univ :=
      Subset.antisymm (subset_univ _) huniv_sub
    rw [hpre_eq, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      show (1 : ℝ) - (-1) = 2 by ring, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact one_ne_zero (hm1.symm.trans hzero)

/-- **Sharpness of `(Module.finrank ℝ E : ℝ) - 1 < Q` in the Brenier--McCann theorem.**
On `EuclideanSpace ℝ (Fin 2)` (where `finrank - 1 = 1`), the upper Ahlfors `1`-regular probability
measure `planarVerticalSegmentProb` admits a probability target `ν` at finite quadratic transport
cost together with two distinct optimal quadratic couplings `π₁ ≠ π₂`, one of which (`π₁`) is not
induced by any transport map `S`. -/
theorem exists_ne_isOptimalCoupling_planarVerticalSegmentProb :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2))) (π₁ π₂ : Measure (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ν ∧
      TauCeti.transportCost
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        planarVerticalSegmentProb ν ≠ ∞ ∧
      TauCeti.IsOptimalCoupling
        (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π₁ planarVerticalSegmentProb ν ∧
      TauCeti.IsOptimalCoupling
        (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π₂ planarVerticalSegmentProb ν ∧
      π₁ ≠ π₂ ∧
      ∀ S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        π₁ ≠ TauCeti.graphPlan S planarVerticalSegmentProb := by
  classical
  let ι : ℝ → Plane := EuclideanSpace.single (1 : Fin 2)
  let pPos : Plane := EuclideanSpace.single 0 1
  let pNeg : Plane := EuclideanSpace.single 0 (-1)
  let ν : Measure Plane := (2 : ℝ≥0∞)⁻¹ • Measure.dirac pPos + (2 : ℝ≥0∞)⁻¹ • Measure.dirac pNeg
  have hp_ne : pPos ≠ pNeg := by
    intro h
    have h0 : pPos 0 = pNeg 0 := congrArg (fun v : Plane ↦ v 0) h
    have hp1 : pPos 0 = 1 := by simp [pPos]
    have hp2 : pNeg 0 = -1 := by simp [pNeg]
    linarith
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  let Tsplit : Plane → Plane := fun x ↦ if 0 ≤ x 1 then pPos else pNeg
  have hcoord1_cont : Continuous (fun x : Plane ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hupper_meas : MeasurableSet {x : Plane | 0 ≤ x 1} :=
    (isClosed_le continuous_const hcoord1_cont).measurableSet
  have hT_meas : Measurable Tsplit := Measurable.ite hupper_meas measurable_const measurable_const
  -- Compute `planarVerticalSegmentProb {x | 0 ≤ x 1} = 1/2`:
  have hμ_upper : planarVerticalSegmentProb {x : Plane | 0 ≤ x 1} = (2 : ℝ≥0∞)⁻¹ := by
    rw [planarVerticalSegmentProb_def, smul_apply,
      Measure.map_apply continuous_single_one.measurable hupper_meas]
    have hpre : ι ⁻¹' {x : Plane | 0 ≤ x 1} = Ici 0 := by
      ext t; simp [ι]
    have hinter : Ici (0 : ℝ) ∩ Icc (-1) 1 = Icc 0 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith, h1⟩⟩
    rw [hpre, Measure.restrict_apply measurableSet_Ici, hinter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  have hμ_lower : planarVerticalSegmentProb {x : Plane | x 1 < 0} = (2 : ℝ≥0∞)⁻¹ := by
    have hcompl : {x : Plane | x 1 < 0} = {x : Plane | 0 ≤ x 1}ᶜ := by
      ext x; simp [not_le]
    rw [hcompl, prob_compl_eq_one_sub hupper_meas, hμ_upper]
    refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) ?_
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  -- Show `HasLaw Tsplit ν planarVerticalSegmentProb`:
  have hT_law : HasLaw Tsplit ν planarVerticalSegmentProb := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hT_meas hs]
    by_cases h1 : pPos ∈ s <;> by_cases h2 : pNeg ∈ s
    · have hpre : Tsplit ⁻¹' s = univ := by
        ext x; simp only [mem_preimage, mem_univ, iff_true, Tsplit]
        split_ifs <;> assumption
      rw [hpre, measure_univ]
      simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ hs,
        indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    · have hpre : Tsplit ⁻¹' s = {x : Plane | 0 ≤ x 1} := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, Tsplit]
        split_ifs with hx
        · exact iff_of_true h1 hx
        · exact iff_of_false h2 hx
      rw [hpre, hμ_upper]
      simp [ν, Measure.dirac_apply' _ hs, h1, h2]
    · have hpre : Tsplit ⁻¹' s = {x : Plane | x 1 < 0} := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, Tsplit]
        split_ifs with hx
        · exact iff_of_false h1 (not_lt.mpr hx)
        · exact iff_of_true h2 (lt_of_not_ge hx)
      rw [hpre, hμ_lower]
      simp [ν, Measure.dirac_apply' _ hs, h1, h2]
    · have hpre : Tsplit ⁻¹' s = ∅ := by
        ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false, Tsplit]
        split_ifs <;> assumption
      rw [hpre, measure_empty]
      simp [ν, Measure.dirac_apply' _ hs, h1, h2]
  let π₁ : Measure (Plane × Plane) := planarVerticalSegmentProb.prod ν
  let π₂ : Measure (Plane × Plane) := TauCeti.graphPlan Tsplit planarVerticalSegmentProb
  have hπ₁_coup : TauCeti.IsCoupling π₁ planarVerticalSegmentProb ν :=
    ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hπ₂_coup : TauCeti.IsCoupling π₂ planarVerticalSegmentProb ν :=
    TauCeti.isCoupling_graphPlan hT_law
  -- Every coupling `σ` of `(planarVerticalSegmentProb, ν)` has the exact same quadratic cost:
  let cost : Plane × Plane → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hcost_eq_on_supp : ∀ x : Plane, x 0 = 0 → ∀ y : Plane, (y = pPos ∨ y = pNeg) →
      cost (x, y) = ENNReal.ofReal (((x 1) ^ 2 + 1) / 2) := by
    intro x hx0 y hy
    have hsq : ‖x - y‖ ^ 2 = (x 1) ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rcases hy with rfl | rfl <;> simp [hx0, pPos, pNeg] <;> ring
    simp [cost, hsq]
  have hμ_x0 : ∀ᵐ x ∂planarVerticalSegmentProb, x 0 = 0 := by
    have hcl : IsClosed {x : Plane | x 0 = 0} :=
      isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
    rw [ae_iff, show {x : Plane | ¬ x 0 = 0} = {x : Plane | x 0 = 0}ᶜ from rfl,
      planarVerticalSegmentProb_def, smul_apply,
      Measure.map_apply continuous_single_one.measurable hcl.measurableSet.compl]
    have hpre : ι ⁻¹' {x : Plane | x 0 = 0}ᶜ = ∅ := by
      ext t; simp [ι]
    rw [hpre, measure_empty, smul_zero]
  have hν_two : ∀ᵐ y ∂ν, y = pPos ∨ y = pNeg := by
    rw [ae_iff]
    have hset : {y : Plane | ¬ (y = pPos ∨ y = pNeg)} = ({pPos, pNeg} : Set Plane)ᶜ := by
      ext y; simp [not_or]
    have hmeas_pair : MeasurableSet ({pPos, pNeg} : Set Plane) :=
      (measurableSet_singleton pPos).union (measurableSet_singleton pNeg)
    rw [hset]
    simp [ν, Measure.dirac_apply' _ hmeas_pair.compl]
  have hcost_const : ∀ σ : Measure (Plane × Plane),
      TauCeti.IsCoupling σ planarVerticalSegmentProb ν →
      ∫⁻ z, cost z ∂σ =
        ∫⁻ x, ENNReal.ofReal (((x 1) ^ 2 + 1) / 2) ∂planarVerticalSegmentProb := by
    intro σ hσ
    have hae₁ : ∀ᵐ z ∂σ, z.1 0 = 0 :=
      hσ.measurePreserving_fst.quasiMeasurePreserving.ae hμ_x0
    have hae₂ : ∀ᵐ z ∂σ, z.2 = pPos ∨ z.2 = pNeg :=
      hσ.measurePreserving_snd.quasiMeasurePreserving.ae hν_two
    have hcongr : ∫⁻ z, cost z ∂σ =
        ∫⁻ z, ENNReal.ofReal (((z.1 1) ^ 2 + 1) / 2) ∂σ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae₁, hae₂] with z hz₁ hz₂
      exact hcost_eq_on_supp z.1 hz₁ z.2 hz₂
    have hm_rhs : Measurable (fun x : Plane ↦ ENNReal.ofReal (((x 1) ^ 2 + 1) / 2)) :=
      ENNReal.measurable_ofReal.comp
        (((hcoord1_cont.pow 2).add continuous_const).div_const 2).measurable
    rw [hcongr, ← hσ.fst_eq, Measure.fst]
    exact (lintegral_map hm_rhs measurable_fst).symm
  have hval_lt_top :
      ∫⁻ x, ENNReal.ofReal (((x 1) ^ 2 + 1) / 2) ∂planarVerticalSegmentProb < ∞ := by
    calc ∫⁻ x, ENNReal.ofReal (((x 1) ^ 2 + 1) / 2) ∂planarVerticalSegmentProb
      _ ≤ ∫⁻ _x, ENNReal.ofReal 1 ∂planarVerticalSegmentProb := by
        refine lintegral_mono_ae ?_
        have hbd : ∀ᵐ x ∂planarVerticalSegmentProb, |x 1| ≤ 1 := by
          have hcl : IsClosed {x : Plane | |x 1| ≤ 1} :=
            isClosed_le hcoord1_cont.abs continuous_const
          rw [ae_iff, show {x : Plane | ¬ |x 1| ≤ 1} = {x : Plane | |x 1| ≤ 1}ᶜ from rfl,
            planarVerticalSegmentProb_def, smul_apply,
            Measure.map_apply continuous_single_one.measurable hcl.measurableSet.compl]
          have hpre : ((ι ⁻¹' {x : Plane | |x 1| ≤ 1}ᶜ) ∩ Icc (-1) 1) = ∅ := by
            ext t
            simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_Icc,
              mem_empty_iff_false, iff_false]
            rintro ⟨ht, h1, h2⟩
            have hi1 : (ι t) 1 = t := by simp [ι]
            exact ht (abs_le.mpr ⟨by linarith, by linarith⟩)
          rw [Measure.restrict_apply (hcl.measurableSet.compl.preimage
            continuous_single_one.measurable), hpre, measure_empty, smul_zero]
        filter_upwards [hbd] with x hx
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (x 1) ^ 2 ≤ 1 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
        linarith
      _ = 1 := by simp
      _ < ∞ := ENNReal.one_lt_top
  have hopt_all : ∀ σ : Measure (Plane × Plane),
      TauCeti.IsCoupling σ planarVerticalSegmentProb ν →
      TauCeti.IsOptimalCoupling cost σ planarVerticalSegmentProb ν := by
    intro σ hσ
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨hσ, fun τ hτ ↦ ?_⟩
    rw [hcost_const σ hσ, hcost_const τ hτ]
  have hπ₁_opt := hopt_all π₁ hπ₁_coup
  have hπ₂_opt := hopt_all π₂ hπ₂_coup
  have hfin : TauCeti.transportCost cost planarVerticalSegmentProb ν ≠ ∞ := by
    rw [← hπ₁_opt.lintegral_eq, hcost_const π₁ hπ₁_coup]
    exact hval_lt_top.ne
  -- Distinguish `π₁` and `π₂` on the measurable rectangle `{x | 0 ≤ x 1} ×ˢ {pPos}`:
  have hν_pos : ν {pPos} = (2 : ℝ≥0∞)⁻¹ := by
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton pPos), hp_ne.symm]
  have hrect_π₁ : π₁ ({x : Plane | 0 ≤ x 1} ×ˢ {pPos}) = (4 : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_prod, hμ_upper, hν_pos,
      ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hrect_π₂ : π₂ ({x : Plane | 0 ≤ x 1} ×ˢ {pPos}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [TauCeti.graphPlan_prod hT_meas.aemeasurable hupper_meas (measurableSet_singleton pPos)]
    have hinter : {x : Plane | 0 ≤ x 1} ∩ Tsplit ⁻¹' {pPos} = {x : Plane | 0 ≤ x 1} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Tsplit]
      constructor
      · exact fun h ↦ h.1
      · intro hx
        refine ⟨hx, ?_⟩
        split_ifs
        exact rfl
    rw [hinter, hμ_upper]
  have hne : π₁ ≠ π₂ := by
    intro heq
    have h := hrect_π₁.symm.trans (congrArg (fun m : Measure (Plane × Plane) ↦
      m ({x : Plane | 0 ≤ x 1} ×ˢ {pPos})) heq |>.trans hrect_π₂)
    have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := congrArg (4 * ·) h
    rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top] at h4
    have hrhs : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    rw [hrhs] at h4
    exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) h4
  -- Prove `π₁ ≠ graphPlan S planarVerticalSegmentProb` for ALL `S`:
  have hnot_graph : ∀ S : Plane → Plane, π₁ ≠ TauCeti.graphPlan S planarVerticalSegmentProb := by
    intro S hS_eq
    by_cases hSm : AEMeasurable (fun x ↦ (x, S x)) planarVerticalSegmentProb
    · have hS_aem : AEMeasurable S planarVerticalSegmentProb :=
        measurable_snd.comp_aemeasurable hSm
      obtain ⟨S', hS'_meas, hSS'⟩ := hS_aem
      have hS'_eq : π₁ = TauCeti.graphPlan S' planarVerticalSegmentProb :=
        hS_eq.trans (TauCeti.graphPlan_congr hSS')
      let A : Set Plane := S' ⁻¹' {pPos}
      have hA_meas : MeasurableSet A := hS'_meas (measurableSet_singleton pPos)
      have hfull₁ : π₁ (univ ×ˢ {pPos}) = (2 : ℝ≥0∞)⁻¹ := by
        rw [Measure.prod_prod, measure_univ, one_mul, hν_pos]
      have hfull₂ : π₁ (univ ×ˢ {pPos}) = planarVerticalSegmentProb A := by
        rw [hS'_eq, TauCeti.graphPlan_prod hS'_meas.aemeasurable MeasurableSet.univ
          (measurableSet_singleton pPos), univ_inter]
      have hμA : planarVerticalSegmentProb A = (2 : ℝ≥0∞)⁻¹ := hfull₂.symm.trans hfull₁
      have hsub₁ : π₁ (A ×ˢ {pPos}) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        rw [Measure.prod_prod, hμA, hν_pos]
      have hsub₂ : π₁ (A ×ˢ {pPos}) = (2 : ℝ≥0∞)⁻¹ := by
        rw [hS'_eq, TauCeti.graphPlan_prod hS'_meas.aemeasurable hA_meas
          (measurableSet_singleton pPos), inter_self, hμA]
      have heq_half : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := hsub₁.symm.trans hsub₂
      have hmul2 : (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ :=
        congrArg (2 * ·) heq_half
      rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at hmul2
      have hmul4 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞) * 1 := congrArg (2 * ·) hmul2
      rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul4
      exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) hmul4
    · have hμ_ne : planarVerticalSegmentProb ≠ 0 := IsProbabilityMeasure.ne_zero _
      have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hSm hμ_ne
      rw [← TauCeti.graphPlan_def, ← hS_eq] at hdirac
      have hrect01 : π₁ ({x : Plane | 0 ≤ x 1} ×ˢ {pPos}) = 0 ∨
          π₁ ({x : Plane | 0 ≤ x 1} ×ˢ {pPos}) = 1 := by
        rw [hdirac]
        exact Measure.dirac_apply_eq_zero_or_one
      rw [hrect_π₁] at hrect01
      rcases hrect01 with h0 | h1
      · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
      · have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞) * 1 := congrArg (4 * ·) h1
        rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h4
        exact (by norm_num : (1 : ℝ≥0∞) ≠ 4) h4
  exact ⟨ν, π₁, π₂, hν_prob, hfin, hπ₁_opt, hπ₂_opt, hne, hnot_graph⟩

end PlanarWitnesses

end MeasureTheory

end
