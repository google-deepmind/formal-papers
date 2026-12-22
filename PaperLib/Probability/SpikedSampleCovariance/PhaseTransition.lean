module

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance

import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Baik–Ben Arous–Péché Phase Transition and Optimal Eigenvalue Shrinkage

This module develops the Baik–Ben Arous–Péché (BBP) phase transition at `θ_c(γ) = √γ`, the
Marchenko–Pastur secular master equation characterization, asymptotic cosine-squared eigenvector
alignment, order-isomorphic spike inversion above the bulk edge, and Frobenius-optimal rank-one
eigenvalue shrinkage.

## Main declarations

- `ProbabilityTheory.bbpThreshold`, `ProbabilityTheory.IsBBPSupercritical`,
  `ProbabilityTheory.bbpOutlier`, `ProbabilityTheory.bbpTopEigenvalue`,
  `ProbabilityTheory.bbpAlignmentSq`, `ProbabilityTheory.bbpInverseSpike`,
  `ProbabilityTheory.bbpFrobeniusShrinker`: BBP threshold, supercritical predicate, outlier
  location, top eigenvalue limit, cosine-squared alignment, inverse spike estimator, and
  Frobenius-optimal eigenvalue shrinker.
- `ProbabilityTheory.bbpOutlier_sub_marchenkoPasturUpperEdge`,
  `ProbabilityTheory.marchenkoPasturUpperEdge_le_bbpOutlier`,
  `ProbabilityTheory.marchenkoPasturUpperEdge_lt_bbpOutlier_iff`,
  `ProbabilityTheory.continuous_bbpTopEigenvalue`,
  `ProbabilityTheory.monotone_bbpTopEigenvalue`,
  `ProbabilityTheory.strictMonoOn_bbpOutlier_Ioi`,
  `ProbabilityTheory.strictMonoOn_bbpTopEigenvalue_Ici`: outlier-to-edge gap, continuity,
  monotonicity, and strict supercritical growth.
- `ProbabilityTheory.marchenkoPasturStieltjes_bbpOutlier`,
  `ProbabilityTheory.marchenkoPasturMasterFun_bbpOutlier`,
  `ProbabilityTheory.tfae_bbp_secular_eq`: Stieltjes/master evaluations at `bbpOutlier` and
  equivalences for the Marchenko–Pastur secular equation.
- `ProbabilityTheory.hasDerivAt_marchenkoPasturStieltjes_bbpOutlier`,
  `ProbabilityTheory.deriv_marchenkoPasturStieltjes_bbpOutlier`,
  `ProbabilityTheory.bbpAlignmentSq_eq_of_deriv_marchenkoPasturStieltjes`,
  `ProbabilityTheory.bbpAlignmentSq_nonneg`, `ProbabilityTheory.bbpAlignmentSq_le_one`,
  `ProbabilityTheory.bbpAlignmentSq_pos_iff`, `ProbabilityTheory.bbpAlignmentSq_zero_left`,
  `ProbabilityTheory.bbpAlignmentSq_lt_one`: Stieltjes derivative at `bbpOutlier` and sharp
  alignment bounds.
- `ProbabilityTheory.bbpInverseSpike_bbpOutlier`, `ProbabilityTheory.sqrt_lt_bbpInverseSpike`,
  `ProbabilityTheory.bbpOutlier_bbpInverseSpike`,
  `ProbabilityTheory.strictMonoOn_bbpInverseSpike_Ioi`,
  `ProbabilityTheory.bbpOutlierOrderIso`: spike inversion and order isomorphism `(√γ, ∞) ≃o
  (a_+(γ), ∞)`.
- `Matrix.frobenius_norm_sq_spikedCovariance_sub`,
  `Matrix.isMinOn_frobenius_norm_sq_spikedCovariance_sub`,
  `Matrix.frobenius_norm_sq_spikedCovariance_sub_lt_iff`: exact Frobenius loss between unit-bulk
  rank-one spiked covariances and unique global shrinkage minimizer.
- `ProbabilityTheory.bbpFrobeniusShrinker_bbpOutlier`,
  `ProbabilityTheory.bbpFrobeniusShrinker_bbpOutlier_eq_div`,
  `ProbabilityTheory.one_lt_bbpFrobeniusShrinker_bbpOutlier`,
  `ProbabilityTheory.bbpFrobeniusShrinker_bbpOutlier_lt_one_add`,
  `ProbabilityTheory.one_add_lt_bbpOutlier`: optimal Frobenius shrinker evaluation and strict
  sandwich `1 < η_Frob* < 1 + θ < λ_BBP`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### BBP quantities and supercritical regime -/

section Definitions

/-- The Baik–Ben Arous–Péché critical spike threshold `θ_c(γ) = √γ`. -/
noncomputable def bbpThreshold (γ : ℝ) : ℝ := Real.sqrt γ

/-- Definitional expansion of `ProbabilityTheory.bbpThreshold`. -/
theorem bbpThreshold_def (γ : ℝ) : bbpThreshold γ = Real.sqrt γ := by rfl

/-- At aspect ratio `γ = 0`, the BBP critical threshold vanishes (`bbpThreshold 0 = 0`). -/
@[simp, grind =]
theorem bbpThreshold_zero : bbpThreshold 0 = 0 := by
  simp [bbpThreshold_def]

/-- `bbpThreshold γ` is nonnegative for every `γ : ℝ`. -/
theorem bbpThreshold_nonneg (γ : ℝ) : 0 ≤ bbpThreshold γ := by
  rw [bbpThreshold_def]
  exact Real.sqrt_nonneg γ

/-- Supercriticality predicate `0 ≤ γ ∧ √γ < θ` for the BBP phase transition. -/
def IsBBPSupercritical (γ θ : ℝ) : Prop := 0 ≤ γ ∧ Real.sqrt γ < θ

/-- Unfolding equivalence `IsBBPSupercritical γ θ ↔ 0 ≤ γ ∧ √γ < θ`. -/
@[simp, grind =]
theorem isBBPSupercritical_iff {γ θ : ℝ} :
    IsBBPSupercritical γ θ ↔ 0 ≤ γ ∧ Real.sqrt γ < θ := by rfl

/-- If `(γ, θ)` is BBP-supercritical, then `0 ≤ γ`. -/
theorem IsBBPSupercritical.gamma_nonneg {γ θ : ℝ} (h : IsBBPSupercritical γ θ) : 0 ≤ γ :=
  h.1

/-- If `(γ, θ)` is BBP-supercritical, then `0 < θ`. -/
theorem IsBBPSupercritical.theta_pos {γ θ : ℝ} (h : IsBBPSupercritical γ θ) : 0 < θ :=
  (Real.sqrt_nonneg γ).trans_lt h.2

/-- Concrete positive witness `(γ, θ) = (1, 2)` for `IsBBPSupercritical`. -/
theorem isBBPSupercritical_one_two : IsBBPSupercritical 1 2 := by
  rw [isBBPSupercritical_iff, Real.sqrt_one]
  norm_num

/-- Existential positive witness for `IsBBPSupercritical`. -/
theorem exists_isBBPSupercritical : ∃ p : ℝ × ℝ, IsBBPSupercritical p.1 p.2 :=
  ⟨(1, 2), isBBPSupercritical_one_two⟩

/-- Concrete negative witness `(γ, θ) = (4, 1)` failing `IsBBPSupercritical`. -/
theorem not_isBBPSupercritical_four_one : ¬ IsBBPSupercritical 4 1 := by
  rw [isBBPSupercritical_iff, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Existential negative witness for `IsBBPSupercritical`. -/
theorem exists_not_isBBPSupercritical : ∃ p : ℝ × ℝ, ¬ IsBBPSupercritical p.1 p.2 :=
  ⟨(4, 1), not_isBBPSupercritical_four_one⟩

/-- The supercritical BBP outlier eigenvalue location `(1 + θ) * (1 + γ / θ)`. -/
noncomputable def bbpOutlier (γ θ : ℝ) : ℝ := (1 + θ) * (1 + γ / θ)

/-- Definitional expansion of `ProbabilityTheory.bbpOutlier`. -/
theorem bbpOutlier_def (γ θ : ℝ) : bbpOutlier γ θ = (1 + θ) * (1 + γ / θ) := by rfl

/-- At aspect ratio `γ = 0`, `bbpOutlier 0 θ` reduces to `1 + θ` for every `θ : ℝ`. -/
@[simp, grind =]
theorem bbpOutlier_zero_left (θ : ℝ) : bbpOutlier 0 θ = 1 + θ := by
  simp [bbpOutlier_def]

/-- At zero spike amplitude `θ = 0`, `bbpOutlier γ 0 = 1` for every `γ : ℝ` (via `γ / 0 = 0`). -/
@[simp, grind =]
theorem bbpOutlier_zero_right (γ : ℝ) : bbpOutlier γ 0 = 1 := by
  simp [bbpOutlier_def]

/-- Asymptotic top eigenvalue `bbpOutlier γ θ` for `√γ < θ` and `marchenkoPasturUpperEdge γ`
for `θ ≤ √γ`. -/
noncomputable def bbpTopEigenvalue (γ θ : ℝ) : ℝ :=
  if Real.sqrt γ < θ then bbpOutlier γ θ else marchenkoPasturUpperEdge γ

/-- Definitional expansion of `ProbabilityTheory.bbpTopEigenvalue`. -/
theorem bbpTopEigenvalue_def (γ θ : ℝ) :
    bbpTopEigenvalue γ θ =
      if Real.sqrt γ < θ then bbpOutlier γ θ else marchenkoPasturUpperEdge γ := by rfl

/-- In the supercritical regime `√γ < θ`, `bbpTopEigenvalue γ θ = bbpOutlier γ θ`. -/
theorem bbpTopEigenvalue_of_gt {γ θ : ℝ} (h : Real.sqrt γ < θ) :
    bbpTopEigenvalue γ θ = bbpOutlier γ θ := by
  rw [bbpTopEigenvalue_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- In the subcritical/critical regime `θ ≤ √γ`, `bbpTopEigenvalue γ θ` equals the bulk edge. -/
theorem bbpTopEigenvalue_of_le {γ θ : ℝ} (h : θ ≤ Real.sqrt γ) :
    bbpTopEigenvalue γ θ = marchenkoPasturUpperEdge γ := by
  rw [bbpTopEigenvalue_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- At `θ = √γ`, `bbpTopEigenvalue γ (√γ) = marchenkoPasturUpperEdge γ` for every `γ : ℝ`. -/
@[simp, grind =]
theorem bbpTopEigenvalue_sqrt (γ : ℝ) :
    bbpTopEigenvalue γ (Real.sqrt γ) = marchenkoPasturUpperEdge γ :=
  bbpTopEigenvalue_of_le le_rfl

/-- Asymptotic cosine-squared eigenvector alignment `(θ² - γ) / (θ * (θ + γ))` for `√γ < θ`
and `0` for `θ ≤ √γ`. -/
noncomputable def bbpAlignmentSq (γ θ : ℝ) : ℝ :=
  if Real.sqrt γ < θ then (θ ^ 2 - γ) / (θ * (θ + γ)) else 0

/-- Definitional expansion of `ProbabilityTheory.bbpAlignmentSq`. -/
theorem bbpAlignmentSq_def (γ θ : ℝ) :
    bbpAlignmentSq γ θ = if Real.sqrt γ < θ then (θ ^ 2 - γ) / (θ * (θ + γ)) else 0 := by rfl

/-- In the supercritical regime `√γ < θ`, `bbpAlignmentSq γ θ = (θ ^ 2 - γ) / (θ * (θ + γ))`. -/
theorem bbpAlignmentSq_of_gt {γ θ : ℝ} (h : Real.sqrt γ < θ) :
    bbpAlignmentSq γ θ = (θ ^ 2 - γ) / (θ * (θ + γ)) := by
  rw [bbpAlignmentSq_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- In the subcritical/critical regime `θ ≤ √γ`, `bbpAlignmentSq γ θ = 0`. -/
theorem bbpAlignmentSq_of_le {γ θ : ℝ} (h : θ ≤ Real.sqrt γ) :
    bbpAlignmentSq γ θ = 0 := by
  rw [bbpAlignmentSq_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- At `θ = √γ`, `bbpAlignmentSq γ (√γ) = 0` for every `γ : ℝ`. -/
@[simp, grind =]
theorem bbpAlignmentSq_sqrt (γ : ℝ) : bbpAlignmentSq γ (Real.sqrt γ) = 0 :=
  bbpAlignmentSq_of_le le_rfl

/-- The BBP inverse spike estimator `(lam - 1 - γ + √((lam - a_-)(lam - a_+))) / 2` above the
upper edge `a_+(γ)`, and `0` otherwise. -/
noncomputable def bbpInverseSpike (γ lam : ℝ) : ℝ :=
  if marchenkoPasturUpperEdge γ < lam then
    (lam - 1 - γ +
      Real.sqrt ((lam - marchenkoPasturLowerEdge γ) * (lam - marchenkoPasturUpperEdge γ))) / 2
  else 0

/-- Definitional expansion of `ProbabilityTheory.bbpInverseSpike`. -/
theorem bbpInverseSpike_def (γ lam : ℝ) :
    bbpInverseSpike γ lam =
      if marchenkoPasturUpperEdge γ < lam then
        (lam - 1 - γ +
          Real.sqrt ((lam - marchenkoPasturLowerEdge γ) * (lam - marchenkoPasturUpperEdge γ))) / 2
      else 0 := by rfl

/-- Above `marchenkoPasturUpperEdge γ`, `bbpInverseSpike γ lam` equals the radical root formula. -/
theorem bbpInverseSpike_of_gt {γ lam : ℝ} (h : marchenkoPasturUpperEdge γ < lam) :
    bbpInverseSpike γ lam =
      (lam - 1 - γ +
        Real.sqrt ((lam - marchenkoPasturLowerEdge γ) *
          (lam - marchenkoPasturUpperEdge γ))) / 2 := by
  rw [bbpInverseSpike_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- At or below `marchenkoPasturUpperEdge γ`, `bbpInverseSpike γ lam = 0`. -/
theorem bbpInverseSpike_of_le {γ lam : ℝ} (h : lam ≤ marchenkoPasturUpperEdge γ) :
    bbpInverseSpike γ lam = 0 := by
  rw [bbpInverseSpike_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- At `marchenkoPasturUpperEdge γ`, `bbpInverseSpike` vanishes for every `γ : ℝ`. -/
@[simp, grind =]
theorem bbpInverseSpike_upperEdge (γ : ℝ) :
    bbpInverseSpike γ (marchenkoPasturUpperEdge γ) = 0 :=
  bbpInverseSpike_of_le le_rfl

/-- The Frobenius-optimal eigenvalue shrinker `1 + (θ̂² - γ) / (θ̂ + γ)` above `a_+(γ)` (where
`θ̂ = bbpInverseSpike γ lam`), and `1` at or below `a_+(γ)`. -/
noncomputable def bbpFrobeniusShrinker (γ lam : ℝ) : ℝ :=
  if marchenkoPasturUpperEdge γ < lam then
    1 + (bbpInverseSpike γ lam ^ 2 - γ) / (bbpInverseSpike γ lam + γ)
  else 1

/-- Definitional expansion of `ProbabilityTheory.bbpFrobeniusShrinker`. -/
theorem bbpFrobeniusShrinker_def (γ lam : ℝ) :
    bbpFrobeniusShrinker γ lam =
      if marchenkoPasturUpperEdge γ < lam then
        1 + (bbpInverseSpike γ lam ^ 2 - γ) / (bbpInverseSpike γ lam + γ)
      else 1 := by rfl

/-- Above `marchenkoPasturUpperEdge γ`, `bbpFrobeniusShrinker γ lam` applies optimal shrinkage. -/
theorem bbpFrobeniusShrinker_of_gt {γ lam : ℝ} (h : marchenkoPasturUpperEdge γ < lam) :
    bbpFrobeniusShrinker γ lam =
      1 + (bbpInverseSpike γ lam ^ 2 - γ) / (bbpInverseSpike γ lam + γ) := by
  rw [bbpFrobeniusShrinker_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- At or below `marchenkoPasturUpperEdge γ`, `bbpFrobeniusShrinker γ lam = 1`. -/
theorem bbpFrobeniusShrinker_of_le {γ lam : ℝ} (h : lam ≤ marchenkoPasturUpperEdge γ) :
    bbpFrobeniusShrinker γ lam = 1 := by
  rw [bbpFrobeniusShrinker_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- At `marchenkoPasturUpperEdge γ`, `bbpFrobeniusShrinker` equals `1` for every `γ : ℝ`. -/
@[simp, grind =]
theorem bbpFrobeniusShrinker_upperEdge (γ : ℝ) :
    bbpFrobeniusShrinker γ (marchenkoPasturUpperEdge γ) = 1 :=
  bbpFrobeniusShrinker_of_le le_rfl

end Definitions

/-! ### Phase transition, secular master equation, and alignment -/

section PhaseTransition

private theorem sqrt_discriminant_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    Real.sqrt ((bbpOutlier γ θ - marchenkoPasturLowerEdge γ) *
      (bbpOutlier γ θ - marchenkoPasturUpperEdge γ)) = (θ ^ 2 - γ) / θ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθ_sq : γ < θ ^ 2 := Real.lt_sq_of_sqrt_lt hθ
  have hrad : (bbpOutlier γ θ - marchenkoPasturLowerEdge γ) *
      (bbpOutlier γ θ - marchenkoPasturUpperEdge γ) = ((θ ^ 2 - γ) / θ) ^ 2 := by
    rw [sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ, bbpOutlier_def]
    field_simp [hθ_pos.ne']
    ring
  rw [hrad, Real.sqrt_sq (div_pos (sub_pos.mpr hθ_sq) hθ_pos).le]

/-- For `0 ≤ γ` and `0 < θ`, `bbpOutlier γ θ - a_+(γ) = (θ - √γ)² / θ`. -/
theorem bbpOutlier_sub_marchenkoPasturUpperEdge {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) :
    bbpOutlier γ θ - marchenkoPasturUpperEdge γ = (θ - Real.sqrt γ) ^ 2 / θ := by
  rw [bbpOutlier_def, marchenkoPasturUpperEdge_eq_of_nonneg hγ, eq_div_iff hθ.ne']
  linear_combination -Real.sq_sqrt hγ + (1 + θ) * div_mul_cancel₀ γ hθ.ne'

/-- For `0 ≤ γ` and `0 < θ`, `marchenkoPasturUpperEdge γ ≤ bbpOutlier γ θ`. -/
theorem marchenkoPasturUpperEdge_le_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) :
    marchenkoPasturUpperEdge γ ≤ bbpOutlier γ θ := by
  linarith [bbpOutlier_sub_marchenkoPasturUpperEdge hγ hθ,
    div_nonneg (sq_nonneg (θ - Real.sqrt γ)) hθ.le]

/-- For `0 ≤ γ` and `0 < θ`, `marchenkoPasturUpperEdge γ < bbpOutlier γ θ ↔ θ ≠ √γ`. -/
theorem marchenkoPasturUpperEdge_lt_bbpOutlier_iff {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ) :
    marchenkoPasturUpperEdge γ < bbpOutlier γ θ ↔ θ ≠ Real.sqrt γ := by
  rw [← sub_pos, bbpOutlier_sub_marchenkoPasturUpperEdge hγ hθ, div_pos_iff_of_pos_right hθ,
    sq_pos_iff, sub_ne_zero]

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`, `a_+(γ) < bbpOutlier γ θ`. -/
theorem marchenkoPasturUpperEdge_lt_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    marchenkoPasturUpperEdge γ < bbpOutlier γ θ :=
  (marchenkoPasturUpperEdge_lt_bbpOutlier_iff hγ ((Real.sqrt_nonneg γ).trans_lt hθ)).mpr hθ.ne'

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`, `0 < bbpOutlier γ θ`. -/
theorem bbpOutlier_pos {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    0 < bbpOutlier γ θ :=
  (marchenkoPasturUpperEdge_pos γ).trans (marchenkoPasturUpperEdge_lt_bbpOutlier hγ hθ)

/-- For `0 < γ`, `bbpOutlier γ (√γ) = marchenkoPasturUpperEdge γ`. -/
theorem bbpOutlier_sqrt_of_pos {γ : ℝ} (hγ : 0 < γ) :
    bbpOutlier γ (Real.sqrt γ) = marchenkoPasturUpperEdge γ := by
  have hsub := bbpOutlier_sub_marchenkoPasturUpperEdge hγ.le (Real.sqrt_pos.mpr hγ)
  rw [sub_self, zero_pow two_ne_zero, zero_div] at hsub
  exact sub_eq_zero.mp hsub

/-- For `0 ≤ γ`, `θ ↦ bbpTopEigenvalue γ θ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bbpTopEigenvalue {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (bbpTopEigenvalue γ) := by
  have hrew : bbpTopEigenvalue γ = fun θ ↦
      if θ ≤ Real.sqrt γ then marchenkoPasturUpperEdge γ else bbpOutlier γ θ := by
    ext θ
    by_cases hle : θ ≤ Real.sqrt γ
    · rw [bbpTopEigenvalue_of_le hle, ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
    · have hgt : Real.sqrt γ < θ := lt_of_not_ge hle
      rw [bbpTopEigenvalue_of_gt hgt, ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hle]
  rw [hrew]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · rcases hγ.eq_or_lt with rfl | hγ_pos
    · have h0 : bbpOutlier 0 = fun θ ↦ 1 + θ := funext bbpOutlier_zero_left
      rw [h0]
      exact (continuous_const.add continuous_id).continuousOn
    · have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
      have hc : ContinuousOn (fun θ : ℝ ↦ (1 + θ) * (1 + γ / θ)) {θ | Real.sqrt γ ≤ θ} :=
        (continuousOn_const.add continuousOn_id).mul
          (continuousOn_const.add (continuousOn_const.div continuousOn_id fun θ hθ ↦
            (hs.trans_le hθ).ne'))
      exact hc.congr fun θ _ ↦ bbpOutlier_def γ θ
  · intro θ hθ
    change θ = Real.sqrt γ at hθ
    subst hθ
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · simp
    · exact (bbpOutlier_sqrt_of_pos hγ_pos).symm

/-- For `0 ≤ γ`, `θ ↦ bbpOutlier γ θ` is strictly increasing on `(√γ, ∞)`. -/
theorem strictMonoOn_bbpOutlier_Ioi {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictMonoOn (bbpOutlier γ) (Set.Ioi (Real.sqrt γ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [Set.mem_Ioi] at hθ₁ hθ₂
  have h₁_pos : 0 < θ₁ := (Real.sqrt_nonneg γ).trans_lt hθ₁
  have h₂_pos : 0 < θ₂ := h₁_pos.trans hlt
  have hprod : γ < θ₁ * θ₂ := by
    calc γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ).symm
      _ ≤ θ₁ * Real.sqrt γ := mul_le_mul_of_nonneg_right hθ₁.le (Real.sqrt_nonneg γ)
      _ < θ₁ * θ₂ := mul_lt_mul_of_pos_left hθ₂ h₁_pos
  have hdiff : bbpOutlier γ θ₂ - bbpOutlier γ θ₁ =
      (θ₂ - θ₁) * (θ₁ * θ₂ - γ) / (θ₁ * θ₂) := by
    rw [bbpOutlier_def, bbpOutlier_def]
    field_simp [h₁_pos.ne', h₂_pos.ne']
    ring
  have hpos : 0 < (θ₂ - θ₁) * (θ₁ * θ₂ - γ) / (θ₁ * θ₂) :=
    div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hprod)) (mul_pos h₁_pos h₂_pos)
  linarith

/-- For `0 ≤ γ`, `θ ↦ bbpTopEigenvalue γ θ` is strictly increasing on `[√γ, ∞)`. -/
theorem strictMonoOn_bbpTopEigenvalue_Ici {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictMonoOn (bbpTopEigenvalue γ) (Set.Ici (Real.sqrt γ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [Set.mem_Ici] at hθ₁ hθ₂
  have h₂_gt : Real.sqrt γ < θ₂ := hθ₁.trans_lt hlt
  rw [bbpTopEigenvalue_of_gt h₂_gt]
  rcases hθ₁.eq_or_lt with h_eq | h₁_gt
  · rw [← h_eq, bbpTopEigenvalue_sqrt]
    exact marchenkoPasturUpperEdge_lt_bbpOutlier hγ h₂_gt
  · rw [bbpTopEigenvalue_of_gt h₁_gt]
    exact strictMonoOn_bbpOutlier_Ioi hγ h₁_gt h₂_gt hlt

/-- For `0 ≤ γ`, `θ ↦ bbpTopEigenvalue γ θ` is non-decreasing on `ℝ`. -/
theorem monotone_bbpTopEigenvalue {γ : ℝ} (hγ : 0 ≤ γ) :
    Monotone (bbpTopEigenvalue γ) := by
  intro θ₁ θ₂ hle
  by_cases h₂ : θ₂ ≤ Real.sqrt γ
  · rw [bbpTopEigenvalue_of_le (hle.trans h₂), bbpTopEigenvalue_of_le h₂]
  · have h₂_gt : Real.sqrt γ < θ₂ := lt_of_not_ge h₂
    by_cases h₁ : θ₁ ≤ Real.sqrt γ
    · rw [bbpTopEigenvalue_of_le h₁, ← bbpTopEigenvalue_sqrt γ]
      exact (strictMonoOn_bbpTopEigenvalue_Ici hγ).monotoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h₂_gt.le) h₂_gt.le
    · exact (strictMonoOn_bbpTopEigenvalue_Ici hγ).monotoneOn
        (Set.mem_Ici.mpr (lt_of_not_ge h₁).le) (Set.mem_Ici.mpr h₂_gt.le) hle

/-! ### Secular master equation and Stieltjes evaluations at `bbpOutlier` -/

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`, `m_γ(λ_BBP(γ, θ)) = -(θ + γ)⁻¹`. -/
theorem marchenkoPasturStieltjes_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    marchenkoPasturStieltjes γ (bbpOutlier γ θ) = -(θ + γ)⁻¹ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [marchenkoPasturStieltjes_zero, bbpOutlier_zero_left, add_zero]
    field_simp [hθ_pos.ne']
    ring
  · have hz_pos : 0 < bbpOutlier γ θ := bbpOutlier_pos hγ_pos.le hθ
    have hθγ_pos : 0 < θ + γ := by positivity
    rw [marchenkoPasturStieltjes_of_ne_zero hγ_pos.ne', sqrt_discriminant_bbpOutlier hγ_pos.le hθ]
    rw [bbpOutlier_def] at hz_pos ⊢
    field_simp [hγ_pos.ne', hθ_pos.ne', hz_pos.ne', hθγ_pos.ne']
    ring

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`, `ψ_γ(λ_BBP(γ, θ)) = 1 + θ⁻¹`. -/
theorem marchenkoPasturMasterFun_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    marchenkoPasturMasterFun γ (bbpOutlier γ θ) = 1 + θ⁻¹ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθγ_pos : 0 < θ + γ := by linarith
  rw [marchenkoPasturMasterFun_def, marchenkoPasturStieltjes_bbpOutlier hγ hθ, bbpOutlier_def]
  field_simp [hθ_pos.ne', hθγ_pos.ne']
  ring

/-- Above `a_+(γ)` for `0 ≤ γ`, the integral secular equation is equivalent to the Stieltjes
secular equation `1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0`. -/
theorem secular_integral_eq_zero_iff_stieltjes {γ θ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    1 + θ + θ * lam * (∫ x, (x - lam)⁻¹ ∂marchenkoPasturMeasure γ) = 0 ↔
      1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0 := by
  rw [integral_sub_inv_marchenkoPasturMeasure hγ hlam]

/-- Above `a_+(γ)` for `0 ≤ γ`, the `resolventTransform` secular equation is equivalent to the
Stieltjes secular equation `1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0`. -/
theorem secular_resolventTransform_eq_zero_iff_stieltjes {γ θ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    1 + θ + θ * lam * MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) lam = 0 ↔
      1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0 := by
  rw [resolventTransform_marchenkoPasturMeasure_eq hγ hlam]

/-- For `0 ≤ γ`, `0 < θ`, and `a_+(γ) < lam`, `1 + θ + θ * lam * m_γ(lam) = 0` iff `√γ < θ` and
`lam = bbpOutlier γ θ`. -/
theorem secular_stieltjes_eq_zero_iff {γ θ lam : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0 ↔
      Real.sqrt γ < θ ∧ lam = bbpOutlier γ θ := by
  have hmaster : 1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0 ↔
      marchenkoPasturMasterFun γ lam = 1 + θ⁻¹ := by
    rw [marchenkoPasturMasterFun_def]
    constructor <;> intro h
    · field_simp [hθ.ne']
      linarith
    · have hmul : θ * (-lam * marchenkoPasturStieltjes γ lam) = θ * (1 + θ⁻¹) :=
        congrArg (θ * ·) h
      rw [mul_add, mul_one, mul_inv_cancel₀ hθ.ne'] at hmul
      linarith
  rw [hmaster]
  refine ⟨fun hψ ↦ ?_, fun ⟨hgt, hlam_eq⟩ ↦
    hlam_eq ▸ marchenkoPasturMasterFun_bbpOutlier hγ hgt⟩
  have hgt : Real.sqrt γ < θ := by
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · simpa using hθ
    · have himg : marchenkoPasturMasterFun γ lam ∈
          marchenkoPasturMasterFun γ '' Set.Ioi (marchenkoPasturUpperEdge γ) :=
        ⟨lam, hlam, rfl⟩
      rw [image_marchenkoPasturMasterFun_Ioi hγ_pos, hψ, Set.mem_Ioo] at himg
      exact (inv_lt_inv₀ hθ (Real.sqrt_pos.mpr hγ_pos)).mp (by linarith [himg.2])
  refine ⟨hgt, ?_⟩
  exact (strictAntiOn_marchenkoPasturMasterFun hγ).injOn hlam
    (marchenkoPasturUpperEdge_lt_bbpOutlier hγ hgt)
    (hψ.trans (marchenkoPasturMasterFun_bbpOutlier hγ hgt).symm)

/-- For `0 ≤ γ`, `0 < θ`, and `a_+(γ) < lam`, the integral secular equation holds iff `√γ < θ` and
`lam = bbpOutlier γ θ`. -/
theorem secular_integral_eq_zero_iff {γ θ lam : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    1 + θ + θ * lam * (∫ x, (x - lam)⁻¹ ∂marchenkoPasturMeasure γ) = 0 ↔
      Real.sqrt γ < θ ∧ lam = bbpOutlier γ θ :=
  (secular_integral_eq_zero_iff_stieltjes hγ hlam).trans
    (secular_stieltjes_eq_zero_iff hγ hθ hlam)

/-- For `0 ≤ γ`, `0 < θ`, and `a_+(γ) < lam`, the `resolventTransform` secular equation holds iff
`√γ < θ` and `lam = bbpOutlier γ θ`. -/
theorem secular_resolventTransform_eq_zero_iff {γ θ lam : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    1 + θ + θ * lam * MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) lam = 0 ↔
      Real.sqrt γ < θ ∧ lam = bbpOutlier γ θ :=
  (secular_resolventTransform_eq_zero_iff_stieltjes hγ hlam).trans
    (secular_stieltjes_eq_zero_iff hγ hθ hlam)

/-- **Characterization of the Marchenko–Pastur secular master equation**: for `0 ≤ γ`, `0 < θ`, and
`a_+(γ) < lam`, the integral secular equation, the Stieltjes secular equation, and the
supercritical outlier condition `√γ < θ ∧ lam = bbpOutlier γ θ` are equivalent. -/
theorem tfae_bbp_secular_eq {γ θ lam : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    List.TFAE [1 + θ + θ * lam * (∫ x, (x - lam)⁻¹ ∂marchenkoPasturMeasure γ) = 0,
      1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0,
      Real.sqrt γ < θ ∧ lam = bbpOutlier γ θ] := by
  tfae_have 1 ↔ 2 := secular_integral_eq_zero_iff_stieltjes hγ hlam
  tfae_have 2 ↔ 3 := secular_stieltjes_eq_zero_iff hγ hθ hlam
  tfae_finish

/-- Four-way `List.TFAE` characterization of the Marchenko–Pastur secular master equation including
`MeasureTheory.resolventTransform`. -/
theorem tfae_bbp_secular_eq_resolventTransform {γ θ lam : ℝ} (hγ : 0 ≤ γ) (hθ : 0 < θ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    List.TFAE [1 + θ + θ * lam * (∫ x, (x - lam)⁻¹ ∂marchenkoPasturMeasure γ) = 0,
      1 + θ + θ * lam * MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) lam = 0,
      1 + θ + θ * lam * marchenkoPasturStieltjes γ lam = 0,
      Real.sqrt γ < θ ∧ lam = bbpOutlier γ θ] := by
  tfae_have 1 ↔ 3 := secular_integral_eq_zero_iff_stieltjes hγ hlam
  tfae_have 2 ↔ 3 := secular_resolventTransform_eq_zero_iff_stieltjes hγ hlam
  tfae_have 3 ↔ 4 := secular_stieltjes_eq_zero_iff hγ hθ hlam
  tfae_finish

/-! ### Stieltjes derivative at `bbpOutlier` and eigenvector alignment -/

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`, `marchenkoPasturStieltjes γ` has derivative
`θ * (1 + θ) / (bbpOutlier γ θ * (θ + γ) * (θ ^ 2 - γ))` at `bbpOutlier γ θ`. -/
theorem hasDerivAt_marchenkoPasturStieltjes_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ)
    (hθ : Real.sqrt γ < θ) :
    HasDerivAt (marchenkoPasturStieltjes γ)
      (θ * (1 + θ) / (bbpOutlier γ θ * (θ + γ) * (θ ^ 2 - γ))) (bbpOutlier γ θ) := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθ_sq : 0 < θ ^ 2 - γ := sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)
  have hθγ_pos : 0 < θ + γ := by linarith
  have hout_pos : 0 < bbpOutlier γ θ := bbpOutlier_pos hγ hθ
  have hd := hasDerivAt_marchenkoPasturStieltjes hγ (marchenkoPasturUpperEdge_lt_bbpOutlier hγ hθ)
  refine hd.congr_deriv ?_
  rw [marchenkoPasturStieltjes_bbpOutlier hγ hθ, sqrt_discriminant_bbpOutlier hγ hθ]
  have hout_eq : bbpOutlier γ θ = (1 + θ) * (θ + γ) / θ := by
    rw [bbpOutlier_def]
    field_simp [hθ_pos.ne']
  rw [hout_eq]
  have h1θ : (1 + θ : ℝ) ≠ 0 := by positivity
  field_simp [hθ_pos.ne', hθγ_pos.ne', hθ_sq.ne', h1θ]
  ring

/-- Explicit formula for `deriv (marchenkoPasturStieltjes γ) (bbpOutlier γ θ)` when `0 ≤ γ` and
`√γ < θ`. -/
theorem deriv_marchenkoPasturStieltjes_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ)
    (hθ : Real.sqrt γ < θ) :
    deriv (marchenkoPasturStieltjes γ) (bbpOutlier γ θ) =
      θ * (1 + θ) / (bbpOutlier γ θ * (θ + γ) * (θ ^ 2 - γ)) :=
  (hasDerivAt_marchenkoPasturStieltjes_bbpOutlier hγ hθ).deriv

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`,
`0 < deriv (marchenkoPasturStieltjes γ) (bbpOutlier γ θ)`. -/
theorem deriv_marchenkoPasturStieltjes_bbpOutlier_pos {γ θ : ℝ} (hγ : 0 ≤ γ)
    (hθ : Real.sqrt γ < θ) :
    0 < deriv (marchenkoPasturStieltjes γ) (bbpOutlier γ θ) := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθ_sq : 0 < θ ^ 2 - γ := sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)
  have hθγ_pos : 0 < θ + γ := by linarith
  have hout_pos : 0 < bbpOutlier γ θ := bbpOutlier_pos hγ hθ
  rw [deriv_marchenkoPasturStieltjes_bbpOutlier hγ hθ]
  positivity

/-- Residue-calculus formula expressing `bbpAlignmentSq γ θ` via `m_γ'(λ_BBP(γ, θ))` for `0 ≤ γ`
and `√γ < θ`. -/
theorem bbpAlignmentSq_eq_of_deriv_marchenkoPasturStieltjes {γ θ : ℝ} (hγ : 0 ≤ γ)
    (hθ : Real.sqrt γ < θ) :
    (1 + θ) /
        (θ * (θ * bbpOutlier γ θ ^ 2 *
          deriv (marchenkoPasturStieltjes γ) (bbpOutlier γ θ) - (1 + θ))) =
      bbpAlignmentSq γ θ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθ_sq : 0 < θ ^ 2 - γ := sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)
  have hθγ_pos : 0 < θ + γ := by linarith
  have hout_pos : 0 < bbpOutlier γ θ := bbpOutlier_pos hγ hθ
  have h1θ : 0 < 1 + θ := by positivity
  rw [deriv_marchenkoPasturStieltjes_bbpOutlier hγ hθ, bbpAlignmentSq_of_gt hθ]
  have hprod : θ * bbpOutlier γ θ ^ 2 *
      (θ * (1 + θ) / (bbpOutlier γ θ * (θ + γ) * (θ ^ 2 - γ))) - (1 + θ) =
      (1 + θ) * (θ + γ) / (θ ^ 2 - γ) := by
    have hout_eq : bbpOutlier γ θ = (1 + θ) * (θ + γ) / θ := by
      rw [bbpOutlier_def]
      field_simp [hθ_pos.ne']
    field_simp [hout_pos.ne', hθγ_pos.ne', hθ_sq.ne']
    rw [hout_eq]
    field_simp [hθ_pos.ne']
    ring
  rw [hprod]
  field_simp [hθ_pos.ne', hθγ_pos.ne', hθ_sq.ne', h1θ.ne']

/-- For `0 ≤ γ` and every `θ : ℝ`, `0 ≤ bbpAlignmentSq γ θ`. -/
theorem bbpAlignmentSq_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (θ : ℝ) :
    0 ≤ bbpAlignmentSq γ θ := by
  by_cases hθ : Real.sqrt γ < θ
  · have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
    have hθ_sq : 0 < θ ^ 2 - γ := sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)
    rw [bbpAlignmentSq_of_gt hθ]
    exact div_nonneg hθ_sq.le (by positivity)
  · rw [bbpAlignmentSq_of_le (le_of_not_gt hθ)]

/-- For `0 ≤ γ` and every `θ : ℝ`, `bbpAlignmentSq γ θ ≤ 1`. -/
theorem bbpAlignmentSq_le_one {γ : ℝ} (hγ : 0 ≤ γ) (θ : ℝ) :
    bbpAlignmentSq γ θ ≤ 1 := by
  by_cases hθ : Real.sqrt γ < θ
  · have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
    have hden : 0 < θ * (θ + γ) := by positivity
    rw [bbpAlignmentSq_of_gt hθ, div_le_one hden]
    nlinarith
  · rw [bbpAlignmentSq_of_le (le_of_not_gt hθ)]
    exact zero_le_one

/-- For `0 ≤ γ`, `0 < bbpAlignmentSq γ θ ↔ Real.sqrt γ < θ`. -/
theorem bbpAlignmentSq_pos_iff {γ θ : ℝ} (hγ : 0 ≤ γ) :
    0 < bbpAlignmentSq γ θ ↔ Real.sqrt γ < θ := by
  by_cases hθ : Real.sqrt γ < θ
  · have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
    have hθ_sq : 0 < θ ^ 2 - γ := sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)
    rw [bbpAlignmentSq_of_gt hθ]
    exact ⟨fun _ ↦ hθ, fun _ ↦ div_pos hθ_sq (by positivity)⟩
  · rw [bbpAlignmentSq_of_le (le_of_not_gt hθ)]
    exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ absurd h hθ⟩

/-- At aspect ratio `γ = 0`, `bbpAlignmentSq 0 θ = 1` for every `0 < θ`. -/
theorem bbpAlignmentSq_zero_left {θ : ℝ} (hθ : 0 < θ) :
    bbpAlignmentSq 0 θ = 1 := by
  have hgt : Real.sqrt 0 < θ := by simpa using hθ
  rw [bbpAlignmentSq_of_gt hgt]
  field_simp [hθ.ne']
  ring

/-- For `0 < γ` and `√γ < θ`, the eigenvector alignment suffers strict attenuation
`bbpAlignmentSq γ θ < 1`. -/
theorem bbpAlignmentSq_lt_one {γ θ : ℝ} (hγ : 0 < γ) (hθ : Real.sqrt γ < θ) :
    bbpAlignmentSq γ θ < 1 := by
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr hγ).trans hθ
  have hden : 0 < θ * (θ + γ) := by positivity
  rw [bbpAlignmentSq_of_gt hθ, div_lt_one hden]
  nlinarith

end PhaseTransition

/-! ### Order-isomorphic spike inversion and optimal eigenvalue shrinkage -/

section InversionAndShrinkage

/-- Left-inverse identity: for `0 ≤ γ` and `√γ < θ`, `bbpInverseSpike γ (bbpOutlier γ θ) = θ`. -/
theorem bbpInverseSpike_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    bbpInverseSpike γ (bbpOutlier γ θ) = θ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  rw [bbpInverseSpike_of_gt (marchenkoPasturUpperEdge_lt_bbpOutlier hγ hθ),
    sqrt_discriminant_bbpOutlier hγ hθ, bbpOutlier_def]
  field_simp [hθ_pos.ne']
  ring

/-- For `0 ≤ γ` and `a_+(γ) < lam`, `√γ < bbpInverseSpike γ lam`. -/
theorem sqrt_lt_bbpInverseSpike {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    Real.sqrt γ < bbpInverseSpike γ lam := by
  have hab := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ
  have hrad_pos : 0 < (lam - marchenkoPasturLowerEdge γ) * (lam - marchenkoPasturUpperEdge γ) :=
    mul_pos (sub_pos.mpr (hab.trans_lt hlam)) (sub_pos.mpr hlam)
  have hR_pos : 0 < Real.sqrt
      ((lam - marchenkoPasturLowerEdge γ) * (lam - marchenkoPasturUpperEdge γ)) :=
    Real.sqrt_pos.mpr hrad_pos
  have hlin : 2 * Real.sqrt γ < lam - 1 - γ := by
    linarith [marchenkoPasturUpperEdge_eq_of_nonneg hγ]
  rw [bbpInverseSpike_of_gt hlam]
  linarith

/-- Right-inverse identity: for `0 ≤ γ` and `a_+(γ) < lam`,
`bbpOutlier γ (bbpInverseSpike γ lam) = lam`. -/
theorem bbpOutlier_bbpInverseSpike {γ lam : ℝ} (hγ : 0 ≤ γ)
    (hlam : marchenkoPasturUpperEdge γ < lam) :
    bbpOutlier γ (bbpInverseSpike γ lam) = lam := by
  have hθ : Real.sqrt γ < bbpInverseSpike γ lam := sqrt_lt_bbpInverseSpike hγ hlam
  have hθ_pos : 0 < bbpInverseSpike γ lam := (Real.sqrt_nonneg γ).trans_lt hθ
  have hab := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ
  have hrad_nonneg :
      0 ≤ (lam - marchenkoPasturLowerEdge γ) * (lam - marchenkoPasturUpperEdge γ) :=
    mul_nonneg (sub_nonneg.mpr (hab.trans hlam.le)) (sub_nonneg.mpr hlam.le)
  set R := Real.sqrt ((lam - marchenkoPasturLowerEdge γ) * (lam - marchenkoPasturUpperEdge γ))
  set θ_minus := (lam - 1 - γ - R) / 2
  have hprod : bbpInverseSpike γ lam * θ_minus = γ := by
    rw [bbpInverseSpike_of_gt hlam]
    have hsq : R ^ 2 = (lam + γ - 1) ^ 2 - 4 * γ * lam := by
      dsimp only [R]
      rw [Real.sq_sqrt hrad_nonneg,
        sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ]
    dsimp only [θ_minus]
    linear_combination -hsq / 4
  have hdiv : γ / bbpInverseSpike γ lam = θ_minus :=
    (div_eq_iff hθ_pos.ne').mpr (by linarith)
  rw [bbpOutlier_def, hdiv, bbpInverseSpike_of_gt hlam]
  dsimp only [θ_minus]
  have hsum : (1 + (lam - 1 - γ + R) / 2) * (1 + (lam - 1 - γ - R) / 2) =
      lam + ((lam - 1 - γ) ^ 2 - R ^ 2 - 4 * γ) / 4 := by ring
  have hdisc : (lam - 1 - γ) ^ 2 - R ^ 2 - 4 * γ = 0 := by
    dsimp only [R]
    rw [Real.sq_sqrt hrad_nonneg,
      sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hγ]
    ring
  rw [hsum, hdisc]
  ring

/-- For `0 ≤ γ`, `bbpInverseSpike γ` is strictly increasing on `(a_+(γ), ∞)`. -/
theorem strictMonoOn_bbpInverseSpike_Ioi {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictMonoOn (bbpInverseSpike γ) (Set.Ioi (marchenkoPasturUpperEdge γ)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  by_contra hnot
  have hle : bbpInverseSpike γ lam₂ ≤ bbpInverseSpike γ lam₁ := le_of_not_gt hnot
  have hmono := (strictMonoOn_bbpOutlier_Ioi hγ).monotoneOn
    (sqrt_lt_bbpInverseSpike hγ hlam₂) (sqrt_lt_bbpInverseSpike hγ hlam₁) hle
  rw [bbpOutlier_bbpInverseSpike hγ hlam₂, bbpOutlier_bbpInverseSpike hγ hlam₁] at hmono
  linarith

/-- Order isomorphism between supercritical spikes `(√γ, ∞)` and outlier locations `(a_+(γ), ∞)`
for `0 ≤ γ`, given forward by `bbpOutlier γ` and backward by `bbpInverseSpike γ`. -/
noncomputable def bbpOutlierOrderIso {γ : ℝ} (hγ : 0 ≤ γ) :
    Set.Ioi (Real.sqrt γ) ≃o Set.Ioi (marchenkoPasturUpperEdge γ) where
  toFun θ := ⟨bbpOutlier γ θ.val, marchenkoPasturUpperEdge_lt_bbpOutlier hγ θ.property⟩
  invFun lam := ⟨bbpInverseSpike γ lam.val, sqrt_lt_bbpInverseSpike hγ lam.property⟩
  left_inv θ := Subtype.ext (bbpInverseSpike_bbpOutlier hγ θ.property)
  right_inv lam := Subtype.ext (bbpOutlier_bbpInverseSpike hγ lam.property)
  map_rel_iff' {θ₁ θ₂} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦
      (strictMonoOn_bbpOutlier_Ioi hγ).monotoneOn θ₁.property θ₂.property hle⟩
    have hinv := (strictMonoOn_bbpInverseSpike_Ioi hγ).monotoneOn
      (marchenkoPasturUpperEdge_lt_bbpOutlier hγ θ₁.property)
      (marchenkoPasturUpperEdge_lt_bbpOutlier hγ θ₂.property) hle
    rwa [bbpInverseSpike_bbpOutlier hγ θ₁.property, bbpInverseSpike_bbpOutlier hγ θ₂.property] at
        hinv

/-- Forward coercion of `bbpOutlierOrderIso hγ` (`0 ≤ γ`) evaluates via `bbpOutlier γ`. -/
@[simp, grind =]
theorem bbpOutlierOrderIso_apply {γ : ℝ} (hγ : 0 ≤ γ) (θ : Set.Ioi (Real.sqrt γ)) :
    ((bbpOutlierOrderIso hγ θ : Set.Ioi (marchenkoPasturUpperEdge γ)) : ℝ) =
      bbpOutlier γ θ := by rfl

/-- Coercion of `(bbpOutlierOrderIso hγ).symm` (`0 ≤ γ`) evaluates via `bbpInverseSpike γ`. -/
@[simp, grind =]
theorem bbpOutlierOrderIso_symm_apply {γ : ℝ} (hγ : 0 ≤ γ)
    (lam : Set.Ioi (marchenkoPasturUpperEdge γ)) :
    ((bbpOutlierOrderIso hγ).symm lam : ℝ) = bbpInverseSpike γ lam := by rfl

/-- Evaluating `bbpFrobeniusShrinker γ` at `bbpOutlier γ θ` (`0 ≤ γ`, `√γ < θ`) gives
`1 + θ * bbpAlignmentSq γ θ`. -/
theorem bbpFrobeniusShrinker_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    bbpFrobeniusShrinker γ (bbpOutlier γ θ) = 1 + θ * bbpAlignmentSq γ θ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθγ_pos : 0 < θ + γ := by linarith
  rw [bbpFrobeniusShrinker_of_gt (marchenkoPasturUpperEdge_lt_bbpOutlier hγ hθ),
    bbpInverseSpike_bbpOutlier hγ hθ, bbpAlignmentSq_of_gt hθ]
  field_simp [hθ_pos.ne', hθγ_pos.ne']

/-- Evaluating `bbpFrobeniusShrinker γ` at `bbpOutlier γ θ` (`0 ≤ γ`, `√γ < θ`) gives the rational
form `1 + (θ ^ 2 - γ) / (θ + γ)`. -/
theorem bbpFrobeniusShrinker_bbpOutlier_eq_div {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    bbpFrobeniusShrinker γ (bbpOutlier γ θ) = 1 + (θ ^ 2 - γ) / (θ + γ) := by
  rw [bbpFrobeniusShrinker_of_gt (marchenkoPasturUpperEdge_lt_bbpOutlier hγ hθ),
    bbpInverseSpike_bbpOutlier hγ hθ]

/-- In the supercritical regime `0 ≤ γ` and `√γ < θ`,
`1 < bbpFrobeniusShrinker γ (bbpOutlier γ θ)`. -/
theorem one_lt_bbpFrobeniusShrinker_bbpOutlier {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) :
    1 < bbpFrobeniusShrinker γ (bbpOutlier γ θ) := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have hθ_sq : 0 < θ ^ 2 - γ := sub_pos.mpr (Real.lt_sq_of_sqrt_lt hθ)
  have hθγ_pos : 0 < θ + γ := by linarith
  rw [bbpFrobeniusShrinker_bbpOutlier_eq_div hγ hθ]
  linarith [div_pos hθ_sq hθγ_pos]

/-- When `0 < γ` and `√γ < θ`, the optimal Frobenius shrinker strictly shrinks below the population
spike eigenvalue `1 + θ`. -/
theorem bbpFrobeniusShrinker_bbpOutlier_lt_one_add {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : Real.sqrt γ < θ) :
    bbpFrobeniusShrinker γ (bbpOutlier γ θ) < 1 + θ := by
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr hγ).trans hθ
  have hθγ_pos : 0 < θ + γ := by positivity
  rw [bbpFrobeniusShrinker_bbpOutlier_eq_div hγ.le hθ]
  have hdiff : (1 + θ) - (1 + (θ ^ 2 - γ) / (θ + γ)) = γ * (θ + 1) / (θ + γ) := by
    field_simp [hθγ_pos.ne']
    ring
  linarith [div_pos (by positivity : 0 < γ * (θ + 1)) hθγ_pos]

/-- When `0 < γ` and `0 < θ` (in particular `√γ < θ`), the BBP outlier strictly exceeds the
population spike eigenvalue `1 + θ`. -/
theorem one_add_lt_bbpOutlier {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    1 + θ < bbpOutlier γ θ := by
  rw [bbpOutlier_def]
  have hpos : 0 < (1 + θ) * (γ / θ) := by positivity
  linarith

end InversionAndShrinkage

end ProbabilityTheory

/-! ### Exact Frobenius loss and optimal rank-one eigenvalue shrinkage -/

namespace Matrix

open scoped Matrix.Norms.Frobenius

section FrobeniusShrinkage

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]

private lemma trace_vecMulVec_star_mul {x y : p → 𝕜} :
    (vecMulVec x (star x) * vecMulVec y (star y)).trace =
      ((‖star y ⬝ᵥ x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul]
  have htr : (vecMulVec x (star y)).trace = star y ⬝ᵥ x := by
    simp only [trace, diag_apply, vecMulVec_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hswap : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
    rw [star_dotProduct, dotProduct_comm]
  rw [htr, smul_eq_mul, hswap, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

/-- Exact squared Frobenius distance between two unit-bulk rank-one spiked covariance matrices
`spikedCovariance 1 ξ u` and `spikedCovariance 1 θ v` along unit vectors `u, v : p → 𝕜`:
`‖Σ(1, ξ, u) - Σ(1, θ, v)‖_F² = (ξ - θ ‖star v ⬝ᵥ u‖²)² + θ² (1 - ‖star v ⬝ᵥ u‖⁴)`. -/
theorem frobenius_norm_sq_spikedCovariance_sub {u v : p → 𝕜}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (θ ξ : ℝ) :
    ‖spikedCovariance 1 ξ u - spikedCovariance 1 θ v‖ ^ 2 =
      (ξ - θ * ‖star v ⬝ᵥ u‖ ^ 2) ^ 2 + θ ^ 2 * (1 - ‖star v ⬝ᵥ u‖ ^ 4) := by
  classical
  set D : Matrix p p 𝕜 := spikedCovariance 1 ξ u - spikedCovariance 1 θ v
  have hD_herm : D.IsHermitian :=
    (isHermitian_spikedCovariance 1 ξ u).sub (isHermitian_spikedCovariance 1 θ v)
  have hD_eq : D = (ξ : 𝕜) • vecMulVec u (star u) - (θ : 𝕜) • vecMulVec v (star v) := by
    dsimp only [D]
    rw [spikedCovariance_def, spikedCovariance_def]
    abel
  have hnorm_cast : ((‖D‖ ^ 2 : ℝ) : 𝕜) = (D * D).trace := by
    have hinner := frobenius_inner_eq_trace_conjTranspose_mul D D
    rw [inner_self_eq_norm_sq_to_K, hD_herm.eq] at hinner
    exact_mod_cast hinner
  have hnorm_swap : ‖star u ⬝ᵥ v‖ = ‖star v ⬝ᵥ u‖ := by
    have hst : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
      rw [star_dotProduct, dotProduct_comm]
    rw [hst, norm_star]
  have hnorm_uu : ‖star u ⬝ᵥ u‖ ^ 2 = 1 := by
    rw [star_dotProduct_self_eq_sum_norm_sq, hu, RCLike.ofReal_one, norm_one, one_pow]
  have hnorm_vv : ‖star v ⬝ᵥ v‖ ^ 2 = 1 := by
    rw [star_dotProduct_self_eq_sum_norm_sq, hv, RCLike.ofReal_one, norm_one, one_pow]
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [hnorm_cast, hD_eq]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_sub, trace_smul,
    trace_vecMulVec_star_mul, hnorm_uu, hnorm_vv, hnorm_swap, smul_eq_mul]
  push_cast
  ring

/-- Over all `ξ : ℝ`, `ξ* = θ * ‖star v ⬝ᵥ u‖ ^ 2` globally minimizes the squared Frobenius risk
`ξ ↦ ‖spikedCovariance 1 ξ u - spikedCovariance 1 θ v‖ ^ 2` for unit vectors `u, v : p → 𝕜`. -/
theorem isMinOn_frobenius_norm_sq_spikedCovariance_sub {u v : p → 𝕜}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (θ : ℝ) :
    IsMinOn (fun ξ : ℝ ↦ ‖spikedCovariance 1 ξ u - spikedCovariance 1 θ v‖ ^ 2)
      Set.univ (θ * ‖star v ⬝ᵥ u‖ ^ 2) := by
  rw [isMinOn_univ_iff]
  intro ξ
  rw [frobenius_norm_sq_spikedCovariance_sub hu hv θ (θ * ‖star v ⬝ᵥ u‖ ^ 2),
    frobenius_norm_sq_spikedCovariance_sub hu hv θ ξ, sub_self]
  linarith [sq_nonneg (ξ - θ * ‖star v ⬝ᵥ u‖ ^ 2)]

/-- Strict uniqueness of the Frobenius-optimal rank-one spike amplitude `θ * ‖star v ⬝ᵥ u‖ ^ 2`
over `ξ : ℝ` for unit vectors `u, v : p → 𝕜`. -/
theorem frobenius_norm_sq_spikedCovariance_sub_lt_iff {u v : p → 𝕜}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (θ ξ : ℝ) :
    ‖spikedCovariance 1 (θ * ‖star v ⬝ᵥ u‖ ^ 2) u - spikedCovariance 1 θ v‖ ^ 2 <
        ‖spikedCovariance 1 ξ u - spikedCovariance 1 θ v‖ ^ 2 ↔
      ξ ≠ θ * ‖star v ⬝ᵥ u‖ ^ 2 := by
  rw [frobenius_norm_sq_spikedCovariance_sub hu hv θ (θ * ‖star v ⬝ᵥ u‖ ^ 2),
    frobenius_norm_sq_spikedCovariance_sub hu hv θ ξ, sub_self, zero_pow two_ne_zero, zero_add,
    lt_add_iff_pos_left, sq_pos_iff, sub_ne_zero]

end FrobeniusShrinkage

end Matrix
