module

public import PaperLib.Probability.LargeDeviations.ActionFunctional.Quasipotential
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The Onsager–Machlup Finite-Noise Action Functional and Finite-Time Quasipotential

Finite-noise Onsager–Machlup divergence penalties and action functionals on
`EuclideanSpace ℝ (Fin d)`, small-noise recovery of the Freidlin–Wentzell rate functional,
concatenation additivity on admissible and $C^1$ paths, the Dürr–Bach gradient Laplacian identity,
infinite-horizon unboundedness below in the presence of contracting equilibria, finite-time
Onsager–Machlup quasipotential well-posedness, $C^1$-path density, bounded-divergence and coercive
Hamilton–Jacobi–Bellman dissipation lower bounds, and non-gradient planar damped-swirl benchmarks.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.omDivPenalty`, `PaperLib.ProbabilityTheory.omActionWithDeriv`,
  `PaperLib.ProbabilityTheory.omActionC1`, `PaperLib.ProbabilityTheory.omQuasipotentialSet`,
  `PaperLib.ProbabilityTheory.omQuasipotential`, `PaperLib.ProbabilityTheory.affineChord`
- `PaperLib.ProbabilityTheory.planarDampedSwirlMatrix`,
  `PaperLib.ProbabilityTheory.planarDampedSwirlDrift`

## Main results

- `PaperLib.ProbabilityTheory.omActionWithDeriv_derivWithin`,
  `PaperLib.ProbabilityTheory.omActionWithDeriv_eq_omActionC1`,
  `PaperLib.ProbabilityTheory.tendsto_omActionWithDeriv_nhds_zero`,
  `PaperLib.ProbabilityTheory.tendsto_omActionC1_nhds_zero`,
  `PaperLib.ProbabilityTheory.omDivPenalty_concatPath`,
  `PaperLib.ProbabilityTheory.omActionWithDeriv_concatPath`,
  `PaperLib.ProbabilityTheory.contDiffOn_concatPath`,
  `PaperLib.ProbabilityTheory.omActionC1_concatPath`
- `PaperLib.ProbabilityTheory.vecFieldDiv_gradient_eq_laplacian`,
  `PaperLib.ProbabilityTheory.vecFieldDiv_neg_gradient_eq_neg_laplacian`,
  `PaperLib.ProbabilityTheory.omActionWithDeriv_neg_gradient_eq_sub`,
  `PaperLib.ProbabilityTheory.omActionWithDeriv_neg_gradient`,
  `PaperLib.ProbabilityTheory.omActionC1_neg_gradient_eq_sub`,
  `PaperLib.ProbabilityTheory.omActionC1_neg_gradient`
- `PaperLib.ProbabilityTheory.omActionC1_const_of_eq_zero`,
  `PaperLib.ProbabilityTheory.omActionC1_const_neg`,
  `PaperLib.ProbabilityTheory.tendsto_omActionC1_const_atTop_atBot`,
  `PaperLib.ProbabilityTheory.exists_c1_omActionC1_lt`,
  `PaperLib.ProbabilityTheory.not_bddBelow_omQuasipotentialSet_iUnion`,
  `PaperLib.ProbabilityTheory.iInf_ereal_omActionWithDeriv_eq_bot`
- `PaperLib.ProbabilityTheory.omQuasipotentialSet_nonempty`,
  `PaperLib.ProbabilityTheory.omQuasipotential_eq_sInf_c1`,
  `PaperLib.ProbabilityTheory.bddBelow_omQuasipotentialSet_of_div_ge`,
  `PaperLib.ProbabilityTheory.omQuasipotential_bounds_of_div_ge`,
  `PaperLib.ProbabilityTheory.sub_le_omActionWithDeriv_of_hjb_dissipation`,
  `PaperLib.ProbabilityTheory.le_omQuasipotential_of_hjb_dissipation`,
  `PaperLib.ProbabilityTheory.le_omQuasipotential_of_lyapunov_div_ge`,
  `PaperLib.ProbabilityTheory.ofReal_omQuasipotential_zero_sigma`,
  `PaperLib.ProbabilityTheory.iInf_omQuasipotential_zero_sigma`
- `PaperLib.ProbabilityTheory.not_isGradientField_planarDampedSwirlDrift`,
  `PaperLib.ProbabilityTheory.vecFieldDiv_planarDampedSwirlDrift`,
  `PaperLib.ProbabilityTheory.iInf_ereal_omActionWithDeriv_planarDampedSwirlDrift_eq_bot`,
  `PaperLib.ProbabilityTheory.omQuasipotential_bounds_planarDampedSwirlDrift`,
  `PaperLib.ProbabilityTheory.planarDampedSwirlDrift_om_regime_contrast`

## References

- Lars Onsager and Stefan Machlup, *Fluctuations and Irreversible Processes*,
  Phys. Rev., 1953, doi:10.1103/physrev.91.1505.
- Detlef Dürr and Alexander Bach, *The Onsager-Machlup function as Lagrangian for the most
  probable path of a diffusion process*, Comm. Math. Phys., 1978, doi:10.1007/bf01609446.
- Mark I. Freidlin and Alexander D. Wentzell, *Random Perturbations of Dynamical Systems*,
  Springer, 2012, doi:10.1007/978-3-642-25847-3.
- Amir Dembo and Ofer Zeitouni, *Large Deviations Techniques and Applications*,
  Springer, 2009, doi:10.1007/978-3-642-03311-7.
* Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, et al., *Saddle
  avoidance of noise-induced transitions in multiscale systems*, arXiv:2311.10231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace PaperLib.ProbabilityTheory

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ

/-! ### 1. Definitions of the Onsager–Machlup Action and Finite-Time Quasipotential -/

section OMDefs
variable {d : ℕ}

/-- The finite-noise Onsager–Machlup divergence penalty
`(σ ^ 2 / 2) * ∫ t in 0..T, ∇ · b(φ t)` along a path `φ` on `[0, T]`. -/
noncomputable def omDivPenalty (T σ : ℝ) (b : Euc(d) → Euc(d)) (φ : ℝ → Euc(d)) : ℝ :=
  (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, vecFieldDiv b (φ t)

theorem omDivPenalty_def (T σ : ℝ) (b : Euc(d) → Euc(d)) :
    omDivPenalty T σ b = fun φ ↦ (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, vecFieldDiv b (φ t) := by rfl

@[grind =] theorem omDivPenalty_apply (T σ : ℝ) (b : Euc(d) → Euc(d)) (φ : ℝ → Euc(d)) :
    omDivPenalty T σ b φ = (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, vecFieldDiv b (φ t) := by rfl

@[simp, grind =] theorem omDivPenalty_zero_sigma (T : ℝ) (b : Euc(d) → Euc(d)) (φ : ℝ → Euc(d)) :
    omDivPenalty T 0 b φ = 0 := by simp [omDivPenalty]

@[simp, grind =] theorem omDivPenalty_neg_sigma (T σ : ℝ) (b : Euc(d) → Euc(d)) (φ : ℝ → Euc(d)) :
    omDivPenalty T (-σ) b φ = omDivPenalty T σ b φ := by simp [omDivPenalty]

@[simp, grind =] theorem omDivPenalty_zero_horizon (σ : ℝ) (b : Euc(d) → Euc(d)) (φ : ℝ → Euc(d)) :
    omDivPenalty 0 σ b φ = 0 := by simp [omDivPenalty]

/-- The Onsager–Machlup action functional `S̃_T^σ[φ] = S_T[φ] + (σ ^ 2 / 2) ∫_0^T ∇ · b(φ_t) dt`
evaluated on an explicit weak-derivative witness `u`. -/
noncomputable def omActionWithDeriv (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (φ u : ℝ → Euc(d)) : ℝ :=
  fwActionWithDeriv T b Q φ u + omDivPenalty T σ b φ

theorem omActionWithDeriv_def (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d)) :
    omActionWithDeriv T σ b Q = fun φ u ↦ fwActionWithDeriv T b Q φ u + omDivPenalty T σ b φ := by
  rfl

@[grind =] theorem omActionWithDeriv_apply (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (φ u : ℝ → Euc(d)) :
    omActionWithDeriv T σ b Q φ u = fwActionWithDeriv T b Q φ u + omDivPenalty T σ b φ := by rfl

@[simp, grind =] theorem omActionWithDeriv_zero_sigma (T : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) (φ u : ℝ → Euc(d)) :
    omActionWithDeriv T 0 b Q φ u = fwActionWithDeriv T b Q φ u := by simp [omActionWithDeriv]

@[simp, grind =] theorem omActionWithDeriv_neg_sigma (T σ : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) (φ u : ℝ → Euc(d)) :
    omActionWithDeriv T (-σ) b Q φ u = omActionWithDeriv T σ b Q φ u := by simp [omActionWithDeriv]

/-- The classical Onsager–Machlup action functional on `C¹([0, T]; ℝ^d)` paths, expressed via
`derivWithin φ (Set.Icc 0 T)`. -/
noncomputable def omActionC1 (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (φ : ℝ → Euc(d)) : ℝ :=
  fwActionC1 T b Q φ + omDivPenalty T σ b φ

theorem omActionC1_def (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d)) :
    omActionC1 T σ b Q = fun φ ↦ fwActionC1 T b Q φ + omDivPenalty T σ b φ := by rfl

@[grind =] theorem omActionC1_apply (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (φ : ℝ → Euc(d)) :
    omActionC1 T σ b Q φ = fwActionC1 T b Q φ + omDivPenalty T σ b φ := by rfl

@[simp, grind =] theorem omActionC1_zero_sigma (T : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) (φ : ℝ → Euc(d)) :
    omActionC1 T 0 b Q φ = fwActionC1 T b Q φ := by simp [omActionC1]

@[simp, grind =] theorem omActionC1_neg_sigma (T σ : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) (φ : ℝ → Euc(d)) :
    omActionC1 T (-σ) b Q φ = omActionC1 T σ b Q φ := by simp [omActionC1]

@[simp, grind =] theorem omActionWithDeriv_derivWithin (T σ : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) (φ : ℝ → Euc(d)) :
    omActionWithDeriv T σ b Q φ (derivWithin φ (Icc 0 T)) = omActionC1 T σ b Q φ := by
  rw [omActionWithDeriv_apply, omActionC1_apply, fwActionWithDeriv_apply, fwActionC1_apply]

/-- On `C¹([0, T]; ℝ^d)` (`0 < T`), `omActionWithDeriv` evaluated on any admissible weak-derivative
witness `u` of `φ` coincides with `omActionC1`. -/
theorem omActionWithDeriv_eq_omActionC1 {T : ℝ} (σ : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) {φ u : ℝ → Euc(d)} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T))
    (hu : IsACPathOn T φ u) :
    omActionWithDeriv T σ b Q φ u = omActionC1 T σ b Q φ := by
  have hT : 0 < T := ((isACPathOn_iff T φ u).mp hu).1
  have hae : u =ᵐ[volume.restrict (uIoc 0 T)] derivWithin φ (Icc 0 T) := by
    rw [uIoc_of_le hT.le]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (hu.ae_eq (isACPathOn_derivWithin hφ hT))
  rw [omActionWithDeriv_apply, omActionC1_apply, fwActionWithDeriv_apply, fwActionC1_apply]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp hae] with t ht ht_mem
  rw [ht ht_mem]

/-- The set of Onsager–Machlup action values realized by admissible trajectories connecting `xR` to
`xF` on the fixed finite horizon `[0, T]` with interval-integrable kinetic-drift residual and
divergence penalty. -/
def omQuasipotentialSet (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (xR xF : Euc(d)) : Set ℝ :=
  {s | ∃ φ u, IsACPathOn T φ u ∧
    IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (u t - b (φ t))) volume 0 T ∧
    IntervalIntegrable (fun t ↦ vecFieldDiv b (φ t)) volume 0 T ∧
    φ 0 = xR ∧ φ T = xF ∧ s = omActionWithDeriv T σ b Q φ u}

theorem omQuasipotentialSet_def (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (xR xF : Euc(d)) : omQuasipotentialSet T σ b Q xR xF =
      {s | ∃ φ u, IsACPathOn T φ u ∧
        IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (u t - b (φ t))) volume 0 T ∧
        IntervalIntegrable (fun t ↦ vecFieldDiv b (φ t)) volume 0 T ∧
        φ 0 = xR ∧ φ T = xF ∧ s = omActionWithDeriv T σ b Q φ u} := by
  rfl

@[grind =] theorem mem_omQuasipotentialSet_iff {T σ : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {xR xF : Euc(d)} {s : ℝ} :
    s ∈ omQuasipotentialSet T σ b Q xR xF ↔
      ∃ φ u, IsACPathOn T φ u ∧
        IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (u t - b (φ t))) volume 0 T ∧
        IntervalIntegrable (fun t ↦ vecFieldDiv b (φ t)) volume 0 T ∧
        φ 0 = xR ∧ φ T = xF ∧ s = omActionWithDeriv T σ b Q φ u := by rfl

/-- The finite-time Onsager–Machlup quasipotential `Ṽ_{xR, T}^σ(xF) = sInf (omQuasipotentialSet …)`
connecting `xR` to `xF` over a fixed horizon `T > 0`. -/
noncomputable def omQuasipotential (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (xR xF : Euc(d)) : ℝ :=
  sInf (omQuasipotentialSet T σ b Q xR xF)

theorem omQuasipotential_def (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d)) :
    omQuasipotential T σ b Q = fun xR xF ↦ sInf (omQuasipotentialSet T σ b Q xR xF) := by rfl

@[grind =] theorem omQuasipotential_apply (T σ : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (xR xF : Euc(d)) :
    omQuasipotential T σ b Q xR xF = sInf (omQuasipotentialSet T σ b Q xR xF) := by rfl

/-- The constant-velocity affine chord `t ↦ xR + (t / T) • (xF - xR)` connecting `xR` to `xF` on
`[0, T]`. -/
noncomputable def affineChord (T : ℝ) (xR xF : Euc(d)) (t : ℝ) : Euc(d) :=
  xR + (t / T) • (xF - xR)

theorem affineChord_def (T : ℝ) (xR xF : Euc(d)) :
    affineChord T xR xF = fun t ↦ xR + (t / T) • (xF - xR) := by rfl

@[grind =] theorem affineChord_apply (T : ℝ) (xR xF : Euc(d)) (t : ℝ) :
    affineChord T xR xF t = xR + (t / T) • (xF - xR) := by rfl

@[simp, grind =] theorem affineChord_zero (T : ℝ) (xR xF : Euc(d)) :
    affineChord T xR xF 0 = xR := by simp [affineChord]

@[simp, grind =] theorem affineChord_self {T : ℝ} (hT : T ≠ 0) (xR xF : Euc(d)) :
    affineChord T xR xF T = xF := by simp [affineChord, div_self hT]

/-- `affineChord T xR xF` has constant derivative `T⁻¹ • (xF - xR)` at every `t : ℝ`. -/
theorem hasDerivAt_affineChord (T : ℝ) (xR xF : Euc(d)) (t : ℝ) :
    HasDerivAt (affineChord T xR xF) (T⁻¹ • (xF - xR)) t := by
  have hd : HasDerivAt (fun r : ℝ ↦ r / T) T⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const T⁻¹
  simpa [affineChord_def] using (hd.smul_const (xF - xR)).const_add xR

/-- `affineChord T xR xF` is infinitely smooth on `ℝ`. -/
theorem contDiff_affineChord (T : ℝ) (xR xF : Euc(d)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (affineChord T xR xF) := by
  rw [affineChord_def]
  exact contDiff_const.add ((contDiff_id.div_const T).smul contDiff_const)

/-- `affineChord T xR xF` is `Cⁿ` on every subset `s ⊆ ℝ`. -/
theorem contDiffOn_affineChord (T : ℝ) (xR xF : Euc(d)) {n : WithTop ℕ∞} {s : Set ℝ} :
    ContDiffOn ℝ n (affineChord T xR xF) s :=
  (contDiff_affineChord T xR xF).contDiffOn

/-- Explicit derivative of `affineChord T xR xF` within `Icc 0 T` when `0 < T`. -/
theorem derivWithin_affineChord {T : ℝ} (hT : 0 < T) (xR xF : Euc(d)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    derivWithin (affineChord T xR xF) (Icc 0 T) t = T⁻¹ • (xF - xR) :=
  (hasDerivAt_affineChord T xR xF t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

end OMDefs

/-! ### 2. Small-Noise Recovery, Additivity, and the Dürr–Bach Gradient Laplacian Identity -/

section OMProperties
variable {d : ℕ}

/-- As `σ → 0`, the Onsager–Machlup divergence penalty `omDivPenalty T σ b φ` tends to `0`. -/
theorem tendsto_omDivPenalty_nhds_zero (T : ℝ) (b : Euc(d) → Euc(d)) (φ : ℝ → Euc(d)) :
    Tendsto (fun σ ↦ omDivPenalty T σ b φ) (nhds 0) (nhds 0) := by
  have hcont : Continuous (fun σ : ℝ ↦ omDivPenalty T σ b φ) := by
    simp only [omDivPenalty_apply]
    exact ((continuous_pow 2).div_const 2).mul continuous_const
  simpa using hcont.tendsto 0

/-- **Small-noise limit** of `omActionWithDeriv`: `lim_{σ → 0} S̃_T^σ[φ] = S_T[φ]`. -/
theorem tendsto_omActionWithDeriv_nhds_zero (T : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (φ u : ℝ → Euc(d)) :
    Tendsto (fun σ ↦ omActionWithDeriv T σ b Q φ u) (nhds 0)
      (nhds (fwActionWithDeriv T b Q φ u)) := by
  simpa [omActionWithDeriv_apply] using
    tendsto_const_nhds.add (tendsto_omDivPenalty_nhds_zero T b φ)

/-- **Small-noise limit** of `omActionC1` on `C¹` paths: `lim_{σ → 0} S̃_T^σ[φ] = S_T[φ]`. -/
theorem tendsto_omActionC1_nhds_zero (T : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (φ : ℝ → Euc(d)) :
    Tendsto (fun σ ↦ omActionC1 T σ b Q φ) (nhds 0) (nhds (fwActionC1 T b Q φ)) := by
  simpa [omActionC1_apply] using tendsto_const_nhds.add (tendsto_omDivPenalty_nhds_zero T b φ)

/-- **Concatenation additivity** of `omDivPenalty` along admissible paths with matching junction
`φ₁ T₁ = φ₂ 0`. -/
theorem omDivPenalty_concatPath {T₁ T₂ : ℝ} (σ : ℝ) {b : Euc(d) → Euc(d)}
    {φ₁ u₁ φ₂ u₂ : ℝ → Euc(d)} (hjoin : φ₁ T₁ = φ₂ 0) (hu₁ : IsACPathOn T₁ φ₁ u₁)
    (hu₂ : IsACPathOn T₂ φ₂ u₂) (hb : ContDiff ℝ 1 b) :
    omDivPenalty (T₁ + T₂) σ b (concatPath T₁ φ₁ φ₂) =
      omDivPenalty T₁ σ b φ₁ + omDivPenalty T₂ σ b φ₂ := by
  have hT₁ : 0 < T₁ := ((isACPathOn_iff T₁ φ₁ u₁).mp hu₁).1
  have hT₂ : 0 < T₂ := ((isACPathOn_iff T₂ φ₂ u₂).mp hu₂).1
  have hcat := isACPathOn_concatPath hjoin hu₁ hu₂
  have hcont : ContinuousOn (fun t ↦ vecFieldDiv b (concatPath T₁ φ₁ φ₂ t)) (Icc 0 (T₁ + T₂)) :=
    (continuous_vecFieldDiv hb).comp_continuousOn hcat.continuousOn
  have hi₁ : IntervalIntegrable (fun t ↦ vecFieldDiv b (concatPath T₁ φ₁ φ₂ t)) volume 0 T₁ :=
    (hcont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hT₁.le
  have hi₂ : IntervalIntegrable (fun t ↦ vecFieldDiv b (concatPath T₁ φ₁ φ₂ t)) volume T₁
      (T₁ + T₂) :=
    (hcont.mono (Icc_subset_Icc hT₁.le le_rfl)).intervalIntegrable_of_Icc (by linarith)
  rw [omDivPenalty_apply, omDivPenalty_apply, omDivPenalty_apply, ← mul_add,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  congr 1; congr 1
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT₁.le] at ht; simp [concatPath_of_le _ _ ht.2]
  · have hle : T₁ ≤ T₁ + T₂ := by linarith
    have hshift : (∫ t in T₁..(T₁ + T₂), vecFieldDiv b (concatPath T₁ φ₁ φ₂ t)) =
        ∫ t in T₁..(T₁ + T₂), vecFieldDiv b (φ₂ (t - T₁)) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [concatPath_of_gt _ _ ht.1]
    rw [hshift, intervalIntegral.integral_comp_sub_right (fun r ↦ vecFieldDiv b (φ₂ r)) T₁]; simp

/-- **Concatenation additivity** of `omActionWithDeriv` along admissible paths with matching
junction `φ₁ T₁ = φ₂ 0`. -/
theorem omActionWithDeriv_concatPath {T₁ T₂ : ℝ} (σ : ℝ) {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {φ₁ u₁ φ₂ u₂ : ℝ → Euc(d)} (hjoin : φ₁ T₁ = φ₂ 0)
    (hu₁ : IsACPathOn T₁ φ₁ u₁) (hu₂ : IsACPathOn T₂ φ₂ u₂) (hb : ContDiff ℝ 1 b)
    (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) :
    omActionWithDeriv (T₁ + T₂) σ b Q (concatPath T₁ φ₁ φ₂) (concatPath T₁ u₁ u₂) =
      omActionWithDeriv T₁ σ b Q φ₁ u₁ + omActionWithDeriv T₂ σ b Q φ₂ u₂ := by
  rw [omActionWithDeriv_apply, omActionWithDeriv_apply, omActionWithDeriv_apply,
    fwActionWithDeriv_concatPath hjoin hu₁ hu₂ hb.continuous hQ hQpos,
    omDivPenalty_concatPath σ hjoin hu₁ hu₂ hb]
  ring

/-- Concatenating two `C¹` paths whose positions and velocities match at the junction produces a
`C¹` path on `[0, T₁ + T₂]`. -/
theorem contDiffOn_concatPath {T₁ T₂ : ℝ} {φ₁ φ₂ : ℝ → Euc(d)} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Icc 0 T₁)) (hφ₂ : ContDiffOn ℝ 1 φ₂ (Icc 0 T₂))
    (hjoin : φ₁ T₁ = φ₂ 0)
    (hdjoin : derivWithin φ₁ (Icc 0 T₁) T₁ = derivWithin φ₂ (Icc 0 T₂) 0) :
    ContDiffOn ℝ 1 (concatPath T₁ φ₁ φ₂) (Icc 0 (T₁ + T₂)) := by
  let ψ := concatPath T₁ φ₁ φ₂
  let u := concatPath T₁ (derivWithin φ₁ (Icc 0 T₁)) (derivWithin φ₂ (Icc 0 T₂))
  have hψ_ge (t : ℝ) (ht : T₁ ≤ t) : ψ t = φ₂ (t - T₁) :=
    ht.eq_or_lt.elim (fun h ↦ by simp [ψ, ← h, hjoin]) fun h ↦ concatPath_of_gt φ₁ φ₂ h
  have hu_ge (t : ℝ) (ht : T₁ ≤ t) : u t = derivWithin φ₂ (Icc 0 T₂) (t - T₁) :=
    ht.eq_or_lt.elim (fun h ↦ by simp [u, ← h, hdjoin]) fun h ↦ concatPath_of_gt _ _ h
  have hunion : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) :=
    (Icc_union_Icc_eq_Icc hT₁.le (by linarith)).symm
  have hm : MapsTo (fun t : ℝ ↦ t - T₁) (Icc T₁ (T₁ + T₂)) (Icc 0 T₂) :=
    fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have hd_l (t : ℝ) (ht : t ∈ Icc 0 T₁) :
      HasDerivWithinAt ψ (derivWithin φ₁ (Icc 0 T₁) t) (Icc 0 T₁) t :=
    (((hφ₁ t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt).congr
      (fun r hr ↦ concatPath_of_le φ₁ φ₂ hr.2) (concatPath_of_le φ₁ φ₂ ht.2)
  have hd_r (t : ℝ) (ht : t ∈ Icc T₁ (T₁ + T₂)) :
      HasDerivWithinAt ψ (derivWithin φ₂ (Icc 0 T₂) (t - T₁)) (Icc T₁ (T₁ + T₂)) t := by
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ r - T₁) 1 (Icc T₁ (T₁ + T₂)) t := by
      simpa using ((hasDerivAt_id t).sub_const T₁).hasDerivWithinAt
    have hsub := (((hφ₂ (t - T₁) (hm ht)).differentiableWithinAt
      one_ne_zero).hasDerivWithinAt).scomp t h1 hm
    simp only [one_smul] at hsub
    exact hsub.congr (fun r hr ↦ hψ_ge r hr.1) (hψ_ge t ht.1)
  have hd_all (t : ℝ) (ht : t ∈ Icc 0 (T₁ + T₂)) :
      HasDerivWithinAt ψ (u t) (Icc 0 (T₁ + T₂)) t := by
    rcases lt_trichotomy T₁ t with hgt | rfl | hlt
    · rw [hu_ge t hgt.le]
      exact (hd_r t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi T₁, isOpen_Ioi, hgt, fun _ hr ↦ ⟨hr.1.le, hr.2.2⟩⟩)
    · have h0 : u T₁ = derivWithin φ₁ (Icc 0 T₁) T₁ := concatPath_of_le _ _ le_rfl
      have hr0 : HasDerivWithinAt ψ (u T₁) (Icc T₁ (T₁ + T₂)) T₁ := by
        rw [h0, hdjoin]; simpa using hd_r T₁ ⟨le_rfl, by linarith⟩
      have hl0 : HasDerivWithinAt ψ (u T₁) (Icc 0 T₁) T₁ := by
        rw [h0]; exact hd_l T₁ ⟨hT₁.le, le_rfl⟩
      exact hunion ▸ hl0.union hr0
    · rw [show u t = derivWithin φ₁ (Icc 0 T₁) t from concatPath_of_le _ _ hlt.le]
      exact (hd_l t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T₁, isOpen_Iio, hlt, fun _ hr ↦ ⟨hr.2.1, hr.1.le⟩⟩)
  have hu_cont : ContinuousOn u (Icc 0 (T₁ + T₂)) := by
    have hc_l : ContinuousOn u (Icc 0 T₁) :=
      (hφ₁.continuousOn_derivWithin (uniqueDiffOn_Icc hT₁) le_rfl).congr
        fun t ht ↦ concatPath_of_le _ _ ht.2
    have hc_r : ContinuousOn u (Icc T₁ (T₁ + T₂)) :=
      ((hφ₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT₂) le_rfl).comp
        (continuous_id.sub continuous_const).continuousOn hm).congr fun t ht ↦ hu_ge t ht.1
    exact hunion ▸ hc_l.union_of_isClosed hc_r isClosed_Icc isClosed_Icc
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (add_pos hT₁ hT₂))]
  exact ⟨fun t ht ↦ (hd_all t ht).differentiableWithinAt, hu_cont.congr fun t ht ↦
    (hd_all t ht).derivWithin (uniqueDiffOn_Icc (add_pos hT₁ hT₂) t ht)⟩

/-- **Concatenation additivity on `C¹` paths** with matching junction position and velocity. -/
theorem omActionC1_concatPath {T₁ T₂ : ℝ} (σ : ℝ) {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}
    {φ₁ φ₂ : ℝ → Euc(d)} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hφ₁ : ContDiffOn ℝ 1 φ₁ (Icc 0 T₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Icc 0 T₂)) (hjoin : φ₁ T₁ = φ₂ 0)
    (hdjoin : derivWithin φ₁ (Icc 0 T₁) T₁ = derivWithin φ₂ (Icc 0 T₂) 0)
    (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) :
    omActionC1 (T₁ + T₂) σ b Q (concatPath T₁ φ₁ φ₂) =
      omActionC1 T₁ σ b Q φ₁ + omActionC1 T₂ σ b Q φ₂ := by
  have hu₁ := isACPathOn_derivWithin hφ₁ hT₁
  have hu₂ := isACPathOn_derivWithin hφ₂ hT₂
  rw [← omActionWithDeriv_eq_omActionC1 σ b Q (contDiffOn_concatPath hT₁ hT₂ hφ₁ hφ₂ hjoin hdjoin)
      (isACPathOn_concatPath hjoin hu₁ hu₂),
    omActionWithDeriv_concatPath σ hjoin hu₁ hu₂ hb hQ hQpos, omActionWithDeriv_derivWithin,
    omActionWithDeriv_derivWithin]

/-- **Divergence of a gradient equals the Laplacian**: `∇ · (∇V)(x) = ΔV(x)` on
`EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =] theorem vecFieldDiv_gradient_eq_laplacian (V : Euc(d) → ℝ) (x : Euc(d)) :
    vecFieldDiv (gradient V) x = Δ V x := by
  let e : StrongDual ℝ Euc(d) ≃L[ℝ] Euc(d) :=
    (InnerProductSpace.toDual ℝ Euc(d)).symm.toContinuousLinearEquiv
  have hgrad : gradient V = e ∘ fderiv ℝ V := rfl
  rw [vecFieldDiv_apply, hgrad, e.comp_fderiv,
    laplacian_eq_iteratedFDeriv_orthonormalBasis V (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  simp only [ContinuousLinearMap.comp_apply]
  have hcoord (w : Euc(d)) : w i = ⟪w, EuclideanSpace.single i 1⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [hcoord]
  exact InnerProductSpace.toDual_symm_apply

/-- **Divergence of a negative gradient equals the negative Laplacian**:
`∇ · (-∇V)(x) = -ΔV(x)`. -/
@[grind =] theorem vecFieldDiv_neg_gradient_eq_neg_laplacian (V : Euc(d) → ℝ) (x : Euc(d)) :
    vecFieldDiv (-gradient V) x = -Δ V x := by
  rw [vecFieldDiv_neg, vecFieldDiv_gradient_eq_laplacian]

/-- **Dürr–Bach gradient Laplacian decomposition (direct form)** of `omActionWithDeriv` for
isotropic covariance `Q ≡ 1` and gradient drift `b = -∇V`. -/
theorem omActionWithDeriv_neg_gradient_eq_sub (T σ : ℝ) (V : Euc(d) → ℝ) (φ u : ℝ → Euc(d)) :
    omActionWithDeriv T σ (-gradient V) (fun _ ↦ 1) φ u =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖u t + gradient V (φ t)‖ ^ 2) -
        (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, Δ V (φ t) := by
  rw [omActionWithDeriv_apply, fwActionWithDeriv_const_one, omDivPenalty_apply]
  simp only [Pi.neg_apply, sub_neg_eq_add, vecFieldDiv_neg_gradient_eq_neg_laplacian,
    intervalIntegral.integral_neg]
  ring

/-- **Dürr–Bach gradient Laplacian decomposition (time-reversed potential form)** of
`omActionWithDeriv` for admissible paths (`Q ≡ 1`, `b = -∇V`, `V ∈ C¹`). -/
theorem omActionWithDeriv_neg_gradient {T : ℝ} (σ : ℝ) {V : Euc(d) → ℝ} (hV : ContDiff ℝ 1 V)
    {φ u : ℝ → Euc(d)} (hu : IsACPathOn T φ u) :
    omActionWithDeriv T σ (-gradient V) (fun _ ↦ 1) φ u =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖u t - gradient V (φ t)‖ ^ 2) +
        2 * (V (φ T) - V (φ 0)) -
        (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, Δ V (φ t) := by
  have hb_eq : (-gradient V : Euc(d) → Euc(d)) = fun x ↦ -gradient V x := rfl
  rw [omActionWithDeriv_apply, hb_eq, fwActionWithDeriv_neg_gradient hV hu, ← hb_eq,
    omDivPenalty_apply]
  simp only [vecFieldDiv_neg_gradient_eq_neg_laplacian, intervalIntegral.integral_neg]
  ring

/-- **Dürr–Bach gradient Laplacian decomposition (direct form)** of `omActionC1` on `C¹` paths. -/
theorem omActionC1_neg_gradient_eq_sub (T σ : ℝ) (V : Euc(d) → ℝ) (φ : ℝ → Euc(d)) :
    omActionC1 T σ (-gradient V) (fun _ ↦ 1) φ =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖derivWithin φ (Icc 0 T) t + gradient V (φ t)‖ ^ 2) -
        (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, Δ V (φ t) := by
  rw [← omActionWithDeriv_derivWithin, omActionWithDeriv_neg_gradient_eq_sub]

/-- **Dürr–Bach gradient Laplacian decomposition (time-reversed potential form)** of `omActionC1`
on `C¹([0, T]; ℝ^d)` (`0 < T`, `V ∈ C¹`). -/
theorem omActionC1_neg_gradient {T : ℝ} (σ : ℝ) {V : Euc(d) → ℝ} (hV : ContDiff ℝ 1 V)
    {φ : ℝ → Euc(d)} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hT : 0 < T) :
    omActionC1 T σ (-gradient V) (fun _ ↦ 1) φ =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖derivWithin φ (Icc 0 T) t - gradient V (φ t)‖ ^ 2) +
        2 * (V (φ T) - V (φ 0)) -
        (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, Δ V (φ t) := by
  rw [← omActionWithDeriv_derivWithin,
    omActionWithDeriv_neg_gradient σ hV (isACPathOn_derivWithin hφ hT)]

end OMProperties

/-! ### 3. Infinite-Horizon Unboundedness Below of the Onsager–Machlup Action -/

section UnboundedHorizon
variable {d : ℕ}

/-- Along the constant stationary trajectory `fun _ ↦ xStar` at an equilibrium `b xStar = 0`,
`omActionC1 T σ b Q (fun _ ↦ xStar) = (σ ^ 2 / 2) * T * vecFieldDiv b xStar` for all `T > 0`. -/
theorem omActionC1_const_of_eq_zero {T : ℝ} (σ : ℝ) {b : Euc(d) → Euc(d)} (Q : Euc(d) → Mat(d))
    {xStar : Euc(d)} (hT : 0 < T) (hb0 : b xStar = 0) :
    omActionC1 T σ b Q (fun _ ↦ xStar) = (σ ^ 2 / 2) * T * vecFieldDiv b xStar := by
  have hd0 : ∀ t ∈ Icc 0 T, derivWithin (fun _ : ℝ ↦ xStar) (Icc 0 T) t = 0 := fun t ht ↦
    (hasDerivWithinAt_const t (Icc 0 T) xStar).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hfw0 : fwActionC1 T b Q (fun _ ↦ xStar) = 0 := by
    rw [fwActionC1_apply]
    have hcongr : (∫ t in (0 : ℝ)..T,
          covNormSq Q xStar (derivWithin (fun _ : ℝ ↦ xStar) (Icc 0 T) t - b xStar)) =
        ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht; simp [hd0 t ht, hb0]
    rw [hcongr]; simp
  rw [omActionC1_apply, hfw0, zero_add, omDivPenalty_apply, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

/-- When `σ ≠ 0` and `xStar` is a divergence-contracting equilibrium (`b xStar = 0`,
`vecFieldDiv b xStar < 0`), the stationary Onsager–Machlup action is strictly negative for every
`T > 0`. -/
theorem omActionC1_const_neg {T σ : ℝ} {b : Euc(d) → Euc(d)} (Q : Euc(d) → Mat(d))
    {xStar : Euc(d)} (hT : 0 < T) (hσ : σ ≠ 0) (hb0 : b xStar = 0)
    (hdiv : vecFieldDiv b xStar < 0) :
    omActionC1 T σ b Q (fun _ ↦ xStar) < 0 := by
  rw [omActionC1_const_of_eq_zero σ Q hT hb0]
  have hpos : 0 < (σ ^ 2 / 2) * T := mul_pos (div_pos (sq_pos_of_ne_zero hσ) two_pos) hT
  exact mul_neg_of_pos_of_neg hpos hdiv

/-- When `σ ≠ 0`, `b xStar = 0`, and `vecFieldDiv b xStar < 0`, the stationary Onsager–Machlup
action diverges to `-∞` as `T → +∞`. -/
theorem tendsto_omActionC1_const_atTop_atBot {σ : ℝ} {b : Euc(d) → Euc(d)} (Q : Euc(d) → Mat(d))
    {xStar : Euc(d)} (hσ : σ ≠ 0) (hb0 : b xStar = 0) (hdiv : vecFieldDiv b xStar < 0) :
    Tendsto (fun T ↦ omActionC1 T σ b Q (fun _ ↦ xStar)) atTop atBot := by
  let c : ℝ := (σ ^ 2 / 2) * vecFieldDiv b xStar
  have hc : c < 0 := mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hσ) two_pos) hdiv
  have hlin : Tendsto (fun T : ℝ ↦ c * T) atTop atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg hc
  refine hlin.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [omActionC1_const_of_eq_zero σ Q hT hb0]; dsimp [c]; ring

private def hermiteProfile (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

private lemma hasDerivAt_hermiteProfile (s : ℝ) :
    HasDerivAt hermiteProfile (6 * s - 6 * s ^ 2) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2) (3 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul 3
  have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 3) (2 * (3 * s ^ 2)) s :=
    (hasDerivAt_pow 3 s).const_mul 2
  exact (h1.sub h2).congr_deriv (by ring)

private noncomputable def hermiteBridge (x y : Euc(d)) (s : ℝ) : Euc(d) :=
  x + hermiteProfile s • (y - x)

private lemma hermiteBridge_props (x y : Euc(d)) :
    ContDiffOn ℝ 1 (hermiteBridge x y) (Icc 0 1) ∧
      hermiteBridge x y 0 = x ∧ hermiteBridge x y 1 = y ∧
      derivWithin (hermiteBridge x y) (Icc 0 1) 0 = 0 ∧
      derivWithin (hermiteBridge x y) (Icc 0 1) 1 = 0 := by
  have hd (s : ℝ) : HasDerivAt (hermiteBridge x y) ((6 * s - 6 * s ^ 2) • (y - x)) s :=
    ((hasDerivAt_hermiteProfile s).smul_const (y - x)).const_add x
  have hc1 : ContDiffOn ℝ 1 (hermiteBridge x y) (Icc 0 1) :=
    (contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd s).differentiableAt,
      (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_pow 2))).smul continuous_const).congr
        fun s ↦ ((hd s).deriv).symm⟩).contDiffOn
  have hd0 := (hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩)
  have hd1 := (hd 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨hc1, by simp [hermiteBridge, hermiteProfile],
    by norm_num [hermiteBridge, hermiteProfile], ?_, ?_⟩
  · rw [hd0]; norm_num
  · rw [hd1]; norm_num

/-- **Arbitrarily negative `C¹` connecting actions**: if `σ ≠ 0` and `xStar` satisfies
`b xStar = 0` and `vecFieldDiv b xStar < 0`, then for every pair of endpoints `xR, xF` and every
threshold `M : ℝ`, there exist `T > 0` and a `C¹` path `ψ` connecting `xR` to `xF` on `[0, T]` with
`omActionC1 T σ b Q ψ < M`. -/
theorem exists_c1_omActionC1_lt {σ : ℝ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}
    {xStar : Euc(d)} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef)
    (hσ : σ ≠ 0) (hb0 : b xStar = 0) (hdiv : vecFieldDiv b xStar < 0)
    (xR xF : Euc(d)) (M : ℝ) :
    ∃ T > 0, ∃ ψ : ℝ → Euc(d),
      ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ ψ 0 = xR ∧ ψ T = xF ∧ omActionC1 T σ b Q ψ < M := by
  let ψ₁ := hermiteBridge xR xStar
  let ψ₃ := hermiteBridge xStar xF
  obtain ⟨hψ₁_c1, hψ₁_0, hψ₁_1, _, hψ₁_d1⟩ := hermiteBridge_props xR xStar
  obtain ⟨hψ₃_c1, hψ₃_0, hψ₃_1, hψ₃_d0, _⟩ := hermiteBridge_props xStar xF
  let C₁ := omActionC1 1 σ b Q ψ₁
  let C₃ := omActionC1 1 σ b Q ψ₃
  let α : ℝ := -((σ ^ 2 / 2) * vecFieldDiv b xStar)
  have hα : 0 < α :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hσ) two_pos) hdiv)
  let τ : ℝ := max 1 ((C₁ + C₃ - M + 1) / α)
  have hτ : 0 < τ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ψ₂ : ℝ → Euc(d) := fun _ ↦ xStar
  have hψ₂_c1 : ContDiffOn ℝ 1 ψ₂ (Icc 0 τ) := contDiffOn_const
  have hψ₂_d0 : derivWithin ψ₂ (Icc 0 τ) 0 = 0 :=
    (hasDerivWithinAt_const 0 (Icc 0 τ) xStar).derivWithin (uniqueDiffOn_Icc hτ 0 ⟨le_rfl, hτ.le⟩)
  let ψ₁₂ := concatPath 1 ψ₁ ψ₂
  have hT₁₂ : 0 < 1 + τ := by linarith
  have h1_lt : (1 : ℝ) < 1 + τ := by linarith
  have hψ₁₂_c1 : ContDiffOn ℝ 1 ψ₁₂ (Icc 0 (1 + τ)) :=
    contDiffOn_concatPath one_pos hτ hψ₁_c1 hψ₂_c1 hψ₁_1 (hψ₁_d1.trans hψ₂_d0.symm)
  have hψ₁₂_end : ψ₁₂ (1 + τ) = xStar := concatPath_of_gt ψ₁ ψ₂ h1_lt
  have hψ₁₂_dend : derivWithin ψ₁₂ (Icc 0 (1 + τ)) (1 + τ) = 0 := by
    have heq : EqOn ψ₁₂ ψ₂ (Ioi (1 : ℝ)) := fun t ht ↦ concatPath_of_gt ψ₁ ψ₂ ht
    have hd_at : HasDerivWithinAt ψ₁₂ 0 (Icc 0 (1 + τ)) (1 + τ) :=
      ((hasDerivAt_const (1 + τ) xStar).hasDerivWithinAt).congr_of_eventuallyEq
        (mem_nhdsWithin.mpr ⟨Ioi (1 : ℝ), isOpen_Ioi, h1_lt, fun t ht ↦ heq ht.1⟩) hψ₁₂_end
    exact hd_at.derivWithin (uniqueDiffOn_Icc hT₁₂ (1 + τ) ⟨hT₁₂.le, le_rfl⟩)
  let T : ℝ := (1 + τ) + 1
  have hT : 0 < T := by dsimp [T]; linarith
  let ψ := concatPath (1 + τ) ψ₁₂ ψ₃
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Icc 0 T) :=
    contDiffOn_concatPath hT₁₂ one_pos hψ₁₂_c1 hψ₃_c1 (hψ₁₂_end.trans hψ₃_0.symm)
      (hψ₁₂_dend.trans hψ₃_d0.symm)
  have hψ_0 : ψ 0 = xR := by
    dsimp only [ψ, ψ₁₂, ψ₁]
    rw [concatPath_of_le _ _ hT₁₂.le, concatPath_of_le _ _ zero_le_one, hψ₁_0]
  have hψ_T : ψ T = xF := by
    dsimp only [ψ, ψ₃, T]
    rw [concatPath_of_gt _ _ (by linarith), add_sub_cancel_left, hψ₃_1]
  have hact₁₂ : omActionC1 (1 + τ) σ b Q ψ₁₂ = C₁ - α * τ := by
    rw [omActionC1_concatPath σ one_pos hτ hψ₁_c1 hψ₂_c1 hψ₁_1 (hψ₁_d1.trans hψ₂_d0.symm)
        hb hQ hQpos, omActionC1_const_of_eq_zero σ Q hτ hb0]
    dsimp [C₁, α]; ring
  have hact : omActionC1 T σ b Q ψ = C₁ - α * τ + C₃ := by
    dsimp [ψ, T]
    rw [omActionC1_concatPath σ hT₁₂ one_pos hψ₁₂_c1 hψ₃_c1 (hψ₁₂_end.trans hψ₃_0.symm)
        (hψ₁₂_dend.trans hψ₃_d0.symm) hb hQ hQpos, hact₁₂]
  have hατ : C₁ + C₃ - M + 1 ≤ α * τ := by
    have hle : (C₁ + C₃ - M + 1) / α ≤ τ := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at hmul
  exact ⟨T, hT, ψ, hψ_c1, hψ_0, hψ_T, by linarith⟩

/-- **Unboundedness below over unconstrained horizons** (`Real` set form): when `σ ≠ 0` and
`b xStar = 0` with `vecFieldDiv b xStar < 0`, the union of `omQuasipotentialSet T σ b Q xR xF` over
`T > 0` is not bounded below. -/
theorem not_bddBelow_omQuasipotentialSet_iUnion {σ : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {xStar : Euc(d)} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hσ : σ ≠ 0) (hb0 : b xStar = 0) (hdiv : vecFieldDiv b xStar < 0)
    (xR xF : Euc(d)) :
    ¬ BddBelow {s : ℝ | ∃ T > 0, s ∈ omQuasipotentialSet T σ b Q xR xF} := by
  rintro ⟨B, hB⟩
  obtain ⟨T, hT, ψ, hψ_c1, hψ0, hψT, hlt⟩ :=
    exists_c1_omActionC1_lt hb hQ hQpos hσ hb0 hdiv xR xF B
  have hmem : omActionC1 T σ b Q ψ ∈ {s : ℝ | ∃ T > 0, s ∈ omQuasipotentialSet T σ b Q xR xF} :=
    ⟨T, hT, ψ, derivWithin ψ (Icc 0 T), isACPathOn_derivWithin hψ_c1 hT,
      intervalIntegrable_covNormSq_of_isACPathOn (isACPathOn_derivWithin hψ_c1 hT)
        hb.continuous hQ hQpos,
      ((continuous_vecFieldDiv hb).comp_continuousOn hψ_c1.continuousOn).intervalIntegrable_of_Icc
        hT.le,
      hψ0, hψT, (omActionWithDeriv_derivWithin T σ b Q ψ).symm⟩
  exact hlt.not_ge (hB hmem)

/-- **Infinite-horizon unboundedness below** (`EReal` infimum form): when `σ ≠ 0` and `xStar`
satisfies `b xStar = 0` and `vecFieldDiv b xStar < 0`, minimizing `omActionWithDeriv` over all
horizons `T > 0` and admissible trajectories from `xR` to `xF` yields `⊥` (`-∞`). -/
theorem iInf_ereal_omActionWithDeriv_eq_bot {σ : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {xStar : Euc(d)} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hσ : σ ≠ 0) (hb0 : b xStar = 0) (hdiv : vecFieldDiv b xStar < 0)
    (xR xF : Euc(d)) :
    (⨅ (T : ℝ) (_ : 0 < T) (φ : ℝ → Euc(d)) (u : ℝ → Euc(d))
      (_ : IsACPathOn T φ u ∧ φ 0 = xR ∧ φ T = xF),
      (omActionWithDeriv T σ b Q φ u : EReal)) = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro M
  obtain ⟨T, hT, ψ, hψ_c1, hψ0, hψT, hlt⟩ :=
    exists_c1_omActionC1_lt hb hQ hQpos hσ hb0 hdiv xR xF M
  refine (iInf₂_le_of_le T hT (iInf_le_of_le ψ (iInf₂_le (derivWithin ψ (Icc 0 T))
    ⟨isACPathOn_derivWithin hψ_c1 hT, hψ0, hψT⟩))).trans_lt ?_
  rw [omActionWithDeriv_derivWithin, EReal.coe_lt_coe_iff]
  exact hlt

end UnboundedHorizon

/-! ### 4. Finite-Time Quasipotential Well-Posedness, Smooth Density, and Dissipation Bounds -/

section FiniteTimeQuasipotential
variable {d : ℕ}

/-- Every `C¹` trajectory connecting `xR` to `xF` on `[0, T]` (`0 < T`) realizes an admissible
value in `omQuasipotentialSet T σ b Q xR xF`. -/
theorem omActionC1_mem_omQuasipotentialSet {T : ℝ} (hT : 0 < T) (σ : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) {xR xF : Euc(d)} {ψ : ℝ → Euc(d)} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 T))
    (h0 : ψ 0 = xR) (hTf : ψ T = xF) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) :
    omActionC1 T σ b Q ψ ∈ omQuasipotentialSet T σ b Q xR xF :=
  ⟨ψ, derivWithin ψ (Icc 0 T), isACPathOn_derivWithin hψ hT,
    intervalIntegrable_covNormSq_of_isACPathOn (isACPathOn_derivWithin hψ hT)
      hb.continuous hQ hQpos,
    ((continuous_vecFieldDiv hb).comp_continuousOn hψ.continuousOn).intervalIntegrable_of_Icc hT.le,
    h0, hTf, (omActionWithDeriv_derivWithin T σ b Q ψ).symm⟩

/-- `affineChord T xR xF` realizes a finite admissible action in `omQuasipotentialSet` (`0 < T`). -/
theorem omActionC1_affineChord_mem_omQuasipotentialSet {T : ℝ} (hT : 0 < T) (σ : ℝ)
    (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d)) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) :
    omActionC1 T σ b Q (affineChord T xR xF) ∈ omQuasipotentialSet T σ b Q xR xF :=
  omActionC1_mem_omQuasipotentialSet hT σ b Q (contDiffOn_affineChord T xR xF)
    (affineChord_zero T xR xF) (affineChord_self hT.ne' xR xF) hb hQ hQpos

/-- Nonemptiness of `omQuasipotentialSet T σ b Q xR xF` for every `0 < T`, witnessed by
`affineChord T xR xF`. -/
theorem omQuasipotentialSet_nonempty {T : ℝ} (hT : 0 < T) (σ : ℝ) (b : Euc(d) → Euc(d))
    (Q : Euc(d) → Mat(d)) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef)
    (xR xF : Euc(d)) :
    (omQuasipotentialSet T σ b Q xR xF).Nonempty :=
  ⟨_, omActionC1_affineChord_mem_omQuasipotentialSet hT σ b Q hb hQ hQpos xR xF⟩

/-- Upper bound on `omQuasipotential` by any connecting `C¹` trajectory when `omQuasipotentialSet`
is bounded below. -/
theorem omQuasipotential_le_omActionC1 {T σ : ℝ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}
    {xR xF : Euc(d)} {ψ : ℝ → Euc(d)} (hT : 0 < T) (hψ : ContDiffOn ℝ 1 ψ (Icc 0 T))
    (h0 : ψ 0 = xR) (hTf : ψ T = xF) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hbdd : BddBelow (omQuasipotentialSet T σ b Q xR xF)) :
    omQuasipotential T σ b Q xR xF ≤ omActionC1 T σ b Q ψ :=
  csInf_le hbdd (omActionC1_mem_omQuasipotentialSet hT σ b Q hψ h0 hTf hb hQ hQpos)

private lemma memLp_two_of_continuousOn_Icc {a c : ℝ} {g : ℝ → Euc(d)}
    (hg : ContinuousOn g (Icc a c)) : MemLp g 2 (volume.restrict (Icc a c)) := by
  have : Fact (volume (Icc a c) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (memLp_top_of_bound (hg.aestronglyMeasurable measurableSet_Icc) M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)).mono_exponent le_top

private lemma sq_intervalIntegral_le {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, f s ^ 2 := by
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hf.integrable one_le_two)
  have hfsq : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <|
      (hf.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun s ↦ by simp [sq_abs])
  let I₁ : ℝ := ∫ s in (0 : ℝ)..T, f s
  let m : ℝ := I₁ / T
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ sq_nonneg _
  have hm_const : IntervalIntegrable (fun _ : ℝ ↦ m ^ 2) volume 0 T := intervalIntegrable_const
  rw [intervalIntegral.integral_congr (g := fun s ↦ f s ^ 2 + (-2 * m * f s + m ^ 2))
      (fun s _ ↦ by ring),
    intervalIntegral.integral_add hfsq ((hfi.const_mul (-2 * m)).add hm_const),
    intervalIntegral.integral_add (hfi.const_mul (-2 * m)) hm_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hnn
  nlinarith [mul_nonneg hT.le hnn, div_mul_cancel₀ I₁ hT.ne']

private lemma continuous_covNormSq_uncurry {Q : Euc(d) → Mat(d)} (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) : Continuous (fun p : Euc(d) × Euc(d) ↦ covNormSq Q p.1 p.2) :=
  continuousOn_univ.mp
    (by simpa using continuousOn_covNormSq (s := univ) hQ.continuousOn (fun x _ ↦ hQpos x))

private lemma covNormSq_sub_eq {Q : Euc(d) → Mat(d)} {y : Euc(d)} (hQy : (Q y).PosDef)
    (v w : Euc(d)) :
    covNormSq Q y (v - w) = covNormSq Q y v - 2 * covInner Q y v w + covNormSq Q y w := by
  have hsymm : (Q y).IsSymm := isHermitian_iff_isSymm.mp hQy.1
  rw [sub_eq_add_neg, covNormSq_apply, covInner_add_left, covInner_add_right, covInner_add_right,
    covInner_neg_left, covInner_neg_right, covInner_neg_left, covInner_neg_right, neg_neg,
    covInner_comm hsymm w v, ← covNormSq_apply, ← covNormSq_apply]
  ring

private lemma covNormSq_young {Q : Euc(d) → Mat(d)} {y : Euc(d)} (hQy : (Q y).PosDef) {θ : ℝ}
    (hθ : 0 < θ) (v₁ v₂ : Euc(d)) :
    covNormSq Q y v₁ ≤ (1 + θ) * covNormSq Q y v₂ + (1 + θ⁻¹) * covNormSq Q y (v₁ - v₂) := by
  let s : ℝ := Real.sqrt θ
  have hs : 0 < s := Real.sqrt_pos.mpr hθ
  have hsq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  have hnn : 0 ≤ covNormSq Q y (s • v₂ - s⁻¹ • (v₁ - v₂)) := covNormSq_nonneg hQy _
  rw [covNormSq_sub_eq hQy, covNormSq_smul, covNormSq_smul, covInner_smul_left,
    covInner_smul_right, hsq, inv_pow, hsq] at hnn
  have hmul : s * (s⁻¹ * covInner Q y v₂ (v₁ - v₂)) = covInner Q y v₂ (v₁ - v₂) := by
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hexp₂ : covNormSq Q y v₁ =
      covNormSq Q y v₂ + 2 * covInner Q y v₂ (v₁ - v₂) + covNormSq Q y (v₁ - v₂) := by
    have hv : v₁ = v₂ - -(v₁ - v₂) := by abel
    conv_lhs => rw [hv]
    rw [covNormSq_sub_eq hQy, covInner_neg_right, covNormSq_neg]; ring
  linarith

private lemma exists_radius_covNormSq_sub_le {Q : Euc(d) → Mat(d)} (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) {K : Set Euc(d)} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ₁ > 0, ∀ y₁ ∈ K, ∀ y₂ ∈ K, dist y₁ y₂ < ρ₁ → ∀ v : Euc(d),
      |covNormSq Q y₁ v - covNormSq Q y₂ v| ≤ κ * ‖v‖ ^ 2 := by
  obtain ⟨ρ₁, hρ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      (continuous_covNormSq_uncurry hQ hQpos).continuousOn) κ hκ
  refine ⟨ρ₁, hρ₁, fun y₁ hy₁ y₂ hy₂ hdist v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Euc(d) := ‖v‖⁻¹ • v
    have huS : u ∈ Metric.sphere (0 : Euc(d)) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    have hlt : |covNormSq Q y₁ u - covNormSq Q y₂ u| < κ := by
      simpa [Real.dist_eq] using huc (y₁, u) ⟨hy₁, huS⟩ (y₂, u) ⟨hy₂, huS⟩
        (by simp [Prod.dist_eq, hdist])
    have h1 : covNormSq Q y₁ v = ‖v‖ ^ 2 * covNormSq Q y₁ u := by
      conv_lhs => rw [hv_eq]; exact covNormSq_smul Q y₁ ‖v‖ u
    have h2 : covNormSq Q y₂ v = ‖v‖ ^ 2 * covNormSq Q y₂ u := by
      conv_lhs => rw [hv_eq]; exact covNormSq_smul Q y₂ ‖v‖ u
    rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), mul_comm]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg ‖v‖)

private lemma exists_continuous_mean_corrected_approx {T : ℝ} {φ u : ℝ → Euc(d)}
    (hu : IsACPathOn T φ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ ũ : ℝ → Euc(d), ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ Continuous ũ ∧ ψ 0 = φ 0 ∧ ψ T = φ T ∧
      (∀ t ∈ Icc 0 T, derivWithin ψ (Icc 0 T) t = ũ t) ∧
      (∫ s in (0 : ℝ)..T, ‖ũ s - u s‖ ^ 2) ≤ 4 * δ ∧
      (∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ^ 2 ≤ 4 * T * δ) := by
  obtain ⟨hT, hu_mem, hu_ftc⟩ := (isACPathOn_iff T φ u).mp hu
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hu_intOn : IntegrableOn u (Icc 0 T) volume := hu_mem.integrable one_le_two
  have hu_iint : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hu_intOn
  let u₀ : ℝ → Euc(d) := (Icc 0 T).indicator u
  have hu₀_mem : MemLp u₀ (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hu_mem
  obtain ⟨g, _, _, hg_cont, hg_mem⟩ :=
    hu₀_mem.exists_hasCompactSupport_integral_rpow_sub_le two_pos hδ
  have hg_mem_Icc : MemLp g 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_of_continuousOn_Icc hg_cont.continuousOn
  have hg_err_Icc : (∫ s in (0 : ℝ)..T, ‖u s - g s‖ ^ 2) ≤ δ := by
    have hm := hu₀_mem.sub hg_mem; rw [ENNReal.ofReal_ofNat] at hm
    have htot_int : Integrable (fun s ↦ ‖u₀ s - g s‖ ^ (2 : ℝ)) volume :=
      (hm.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun s ↦ by simp)
    have hset_le := setIntegral_le_integral (s := Icc 0 T) htot_int
      (ae_of_all _ fun s ↦ by positivity)
    have heq_Icc : ∫ s in (0 : ℝ)..T, ‖u s - g s‖ ^ 2 =
        ∫ s in Icc 0 T, ‖u₀ s - g s‖ ^ (2 : ℝ) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp [u₀]; rw [indicator_of_mem (s := Icc 0 T) (Ioc_subset_Icc_self hs) u, Real.rpow_two]
    linarith
  let c : Euc(d) := T⁻¹ • ((φ T - φ 0) - ∫ s in (0 : ℝ)..T, g s)
  let ũ : ℝ → Euc(d) := fun s ↦ g s + c
  have hũ_cont : Continuous ũ := hg_cont.add continuous_const
  have hc_norm_sq : ‖c‖ ^ 2 ≤ δ / T := by
    have hdiff_int : (φ T - φ 0) - ∫ s in (0 : ℝ)..T, g s = ∫ s in (0 : ℝ)..T, (u s - g s) := by
      have hsub_u : φ T - φ 0 = ∫ s in (0 : ℝ)..T, u s := by rw [hu_ftc T ⟨hT.le, le_rfl⟩]; abel
      rw [hsub_u, ← intervalIntegral.integral_sub hu_iint (hg_cont.intervalIntegrable 0 T)]
    have hcs := sq_intervalIntegral_le (f := fun s ↦ ‖u s - g s‖) hT (hu_mem.sub hg_mem_Icc).norm
    have hsq_le : ‖∫ s in (0 : ℝ)..T, (u s - g s)‖ ^ 2 ≤ (∫ s in (0 : ℝ)..T, ‖u s - g s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hT.le) 2
    have h1 : ‖∫ s in (0 : ℝ)..T, (u s - g s)‖ ^ 2 ≤ T * δ :=
      hsq_le.trans (hcs.trans (mul_le_mul_of_nonneg_left hg_err_Icc hT.le))
    rw [show ‖c‖ ^ 2 = T⁻¹ ^ 2 * ‖∫ s in (0 : ℝ)..T, (u s - g s)‖ ^ 2 by
      rw [← hdiff_int, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le), mul_pow]]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by field_simp [hT.ne'])
  have hũ_mem : MemLp ũ 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_of_continuousOn_Icc hũ_cont.continuousOn
  have hũ_err : (∫ s in (0 : ℝ)..T, ‖ũ s - u s‖ ^ 2) ≤ 4 * δ := by
    have hi_lhs : IntervalIntegrable (fun s ↦ ‖ũ s - u s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((hũ_mem.sub hu_mem).integrable_norm_pow two_ne_zero)
    have hi_ug : IntervalIntegrable (fun s ↦ ‖u s - g s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((hu_mem.sub hg_mem_Icc).integrable_norm_pow two_ne_zero)
    have hpt : ∀ s, ‖ũ s - u s‖ ^ 2 ≤ 2 * ‖u s - g s‖ ^ 2 + 2 * ‖c‖ ^ 2 := fun s ↦ by
      have htri : ‖ũ s - u s‖ ≤ ‖u s - g s‖ + ‖c‖ := by
        rw [show ũ s - u s = -(u s - g s) + c by dsimp [ũ]; abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖u s - g s‖ - ‖c‖)]
    have hint_le := intervalIntegral.integral_mono_on hT.le hi_lhs
      ((hi_ug.const_mul 2).add intervalIntegrable_const) fun s _ ↦ hpt s
    rw [intervalIntegral.integral_add (hi_ug.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hint_le
    linarith [mul_le_mul_of_nonneg_left hc_norm_sq hT.le, mul_div_cancel₀ δ hT.ne']
  let ψ : ℝ → Euc(d) := fun t ↦ φ 0 + ∫ s in (0 : ℝ)..t, ũ s
  have hψ_deriv_all : ∀ t, HasDerivAt ψ (ũ t) t := fun t ↦ by
    simpa [ψ] using (hũ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (φ 0)
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Icc 0 T) := (contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hψ_deriv_all t).differentiableAt,
      hũ_cont.congr fun t ↦ ((hψ_deriv_all t).deriv).symm⟩).contDiffOn
  have hψT : ψ T = φ T := by
    dsimp [ψ, ũ, c]
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    abel
  have hψ_unif : ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ^ 2 ≤ 4 * T * δ := fun t ht ↦ by
    have hi_diff_norm : IntervalIntegrable (fun s ↦ ‖ũ s - u s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((hũ_mem.sub hu_mem).norm.integrable one_le_two)
    have hsub_eq : ψ t - φ t = ∫ s in (0 : ℝ)..t, (ũ s - u s) := by
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hu_intOn.mono_set (Icc_subset_Icc_right ht.2))
      dsimp [ψ]; rw [hu_ftc t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hũ_cont.intervalIntegrable 0 t) hi₂]
    have h1 : ‖ψ t - φ t‖ ≤ ∫ s in (0 : ℝ)..T, ‖ũ s - u s‖ :=
      (hsub_eq ▸ intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun s ↦ norm_nonneg _) hi_diff_norm)
    have hcs := sq_intervalIntegral_le (f := fun s ↦ ‖ũ s - u s‖) hT (hũ_mem.sub hu_mem).norm
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (hcs.trans (by linarith [mul_le_mul_of_nonneg_left hũ_err hT.le]))
  exact ⟨ψ, ũ, hψ_c1, hũ_cont, by simp [ψ], hψT, fun t ht ↦
    (hψ_deriv_all t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), hũ_err, hψ_unif⟩

private lemma omDivPenalty_le_add_of_dist_lt {b : Euc(d) → Euc(d)} {K : Set Euc(d)}
    {T σ ε₁ ηdiv ρ₃ : ℝ} {ψ φ : ℝ → Euc(d)} (hT : 0 < T) (hε₁ : 0 < ε₁) (hb : ContDiff ℝ 1 b)
    (hψc : ContinuousOn ψ (Icc 0 T)) (hφc : ContinuousOn φ (Icc 0 T))
    (hψK : ∀ t ∈ Icc 0 T, ψ t ∈ K) (hφK : ∀ t ∈ Icc 0 T, φ t ∈ K)
    (hdist : ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ < ρ₃)
    (hucdiv : ∀ x ∈ K, ∀ y ∈ K, dist x y < ρ₃ → |vecFieldDiv b x - vecFieldDiv b y| < ηdiv)
    (hηdiv : ηdiv = ε₁ / (((σ ^ 2 / 2) * T) + 1)) :
    omDivPenalty T σ b ψ ≤ omDivPenalty T σ b φ + ε₁ := by
  have hi_ψdiv : IntervalIntegrable (fun t ↦ vecFieldDiv b (ψ t)) volume 0 T :=
    ((continuous_vecFieldDiv hb).comp_continuousOn hψc).intervalIntegrable_of_Icc hT.le
  have hi_φdiv : IntervalIntegrable (fun t ↦ vecFieldDiv b (φ t)) volume 0 T :=
    ((continuous_vecFieldDiv hb).comp_continuousOn hφc).intervalIntegrable_of_Icc hT.le
  have hpt_div : ∀ t ∈ Icc 0 T, vecFieldDiv b (ψ t) ≤ vecFieldDiv b (φ t) + ηdiv := fun t ht ↦ by
    have hlt : |vecFieldDiv b (ψ t) - vecFieldDiv b (φ t)| < ηdiv := by
      simpa [Real.dist_eq] using hucdiv (ψ t) (hψK t ht) (φ t) (hφK t ht)
        (by rw [dist_eq_norm]; exact hdist t ht)
    linarith [(abs_lt.mp hlt).2]
  have hint_div := intervalIntegral.integral_mono_on hT.le hi_ψdiv
    (hi_φdiv.add intervalIntegrable_const) hpt_div
  rw [intervalIntegral.integral_add hi_φdiv intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_div
  have hmul := mul_le_mul_of_nonneg_left hint_div (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)
  have hη_bound : (σ ^ 2 / 2) * (T * ηdiv) ≤ ε₁ := by
    have hden : 0 < (σ ^ 2 / 2) * T + 1 := by positivity
    rw [show (σ ^ 2 / 2) * (T * ηdiv) = ε₁ * ((σ ^ 2 / 2) * T) / ((σ ^ 2 / 2) * T + 1) by
      rw [hηdiv]; ring]
    exact (div_le_iff₀ hden).mpr (by nlinarith)
  rw [omDivPenalty_apply, omDivPenalty_apply]; linarith

private theorem exists_c1_omActionC1_le_add_pos {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}
    (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) {T : ℝ} (σ : ℝ)
    {φ u : ℝ → Euc(d)} (hu : IsACPathOn T φ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → Euc(d), ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ ψ 0 = φ 0 ∧ ψ T = φ T ∧
      omActionC1 T σ b Q ψ ≤ omActionWithDeriv T σ b Q φ u + ε := by
  obtain ⟨hT_pos, hu_mem, _⟩ := (isACPathOn_iff T φ u).mp hu
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hK₀ : IsCompact (φ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hu.continuousOn
  obtain ⟨R, hRsub⟩ := hK₀.isBounded.subset_closedBall (0 : Euc(d))
  let K : Set Euc(d) := Metric.closedBall 0 (|R| + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (|R| + 1)
  have hφK : ∀ t ∈ Icc 0 T, φ t ∈ K := fun t ht ↦ by
    have hmem := Metric.mem_closedBall.mp (hRsub ⟨t, ht, rfl⟩)
    rw [Metric.mem_closedBall]; linarith [le_abs_self R]
  obtain ⟨_, _, c₂, hc₂, hray⟩ :=
    exists_rayleigh_bounds_covNormSq hK hQ.continuousOn (fun x _ ↦ hQpos x)
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := half_pos hε
  let v₂ : ℝ → Euc(d) := fun t ↦ u t - b (φ t)
  have hv₂_mem : MemLp v₂ 2 (volume.restrict (Icc 0 T)) :=
    hu_mem.sub (memLp_two_of_continuousOn_Icc (hb.continuous.comp_continuousOn hu.continuousOn))
  have hv₂_sq_int : IntervalIntegrable (fun t ↦ ‖v₂ t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr
      (hv₂_mem.integrable_norm_pow two_ne_zero)
  have hcov_int := intervalIntegrable_covNormSq_of_isACPathOn hu hb.continuous hQ hQpos
  let I₀ : ℝ := ∫ t in (0 : ℝ)..T, covNormSq Q (φ t) (v₂ t)
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg hT_pos.le fun t _ ↦ covNormSq_nonneg (hQpos (φ t)) _
  let N₂ : ℝ := ∫ t in (0 : ℝ)..T, ‖v₂ t‖ ^ 2
  have hN₂_nn : 0 ≤ N₂ := intervalIntegral.integral_nonneg hT_pos.le fun t _ ↦ sq_nonneg _
  let θ : ℝ := ε₁ / (2 * (I₀ + 1)); have hθ : 0 < θ := div_pos hε₁ (by positivity)
  have hterm₁ : (1 / 2 : ℝ) * (θ * I₀) < ε₁ / 3 := by
    have hlt : θ * I₀ < ε₁ / 2 := by
      dsimp [θ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  let κ : ℝ := ε₁ / (2 * (1 + θ) * (N₂ + 1)); have hκ : 0 < κ := div_pos hε₁ (by positivity)
  have hterm₂ : (1 / 2 : ℝ) * ((1 + θ) * (κ * N₂)) < ε₁ / 3 := by
    have hle : (1 + θ) * (κ * N₂) ≤ ε₁ / 2 := by
      have hden : 0 < 2 * (1 + θ) * (N₂ + 1) := by positivity
      rw [show (1 + θ) * (κ * N₂) = ε₁ * ((1 + θ) * N₂) / (2 * (1 + θ) * (N₂ + 1)) by
        dsimp [κ]; ring, div_le_div_iff₀ hden two_pos]
      nlinarith [mul_nonneg hε₁.le hθ.le]
    linarith
  let C₃ : ℝ := (1 + θ⁻¹) * c₂; have hC₃ : 0 < C₃ := by positivity
  let ηb : ℝ := Real.sqrt (ε₁ / (12 * C₃ * T))
  have hηb : 0 < ηb := Real.sqrt_pos.mpr (by positivity)
  let ηdiv : ℝ := ε₁ / (((σ ^ 2 / 2) * T) + 1)
  have hηdiv : 0 < ηdiv := div_pos hε₁ (by positivity)
  obtain ⟨ρ₁, hρ₁, hucQ⟩ := exists_radius_covNormSq_sub_le hQ hQpos hK hκ
  obtain ⟨ρ₂, hρ₂, hucb⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hb.continuous.continuousOn) ηb hηb
  obtain ⟨ρ₃, hρ₃, hucdiv⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (continuous_vecFieldDiv hb).continuousOn) ηdiv hηdiv
  let ρ : ℝ := min 1 (min ρ₁ (min ρ₂ ρ₃))
  have hρ : 0 < ρ := lt_min one_pos (lt_min hρ₁ (lt_min hρ₂ hρ₃))
  let δ : ℝ := min (ρ ^ 2 / (8 * T)) (ε₁ / (48 * C₃))
  obtain ⟨ψ, ũ, hψ_c1, hũ_cont, hψ0, hψT, hψ_dw, hũ_err, hψ_unif⟩ :=
    exists_continuous_mean_corrected_approx hu (lt_min (by positivity) (by positivity) : 0 < δ)
  refine ⟨ψ, hψ_c1, hψ0, hψT, ?_⟩
  have hdist_lt : ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ < ρ := fun t ht ↦ by
    have h2 : 4 * T * δ ≤ ρ ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity : (0 : ℝ) ≤ 4 * T)).trans_eq
        (by field_simp [hT_pos.ne']; ring)
    have hlt_sq : ‖ψ t - φ t‖ ^ 2 < ρ ^ 2 := by nlinarith [hψ_unif t ht, sq_pos_of_pos hρ]
    nlinarith [norm_nonneg (ψ t - φ t)]
  have hψK : ∀ t ∈ Icc 0 T, ψ t ∈ K := fun t ht ↦ by
    have hφ_mem : ‖φ t‖ ≤ R := by simpa [Metric.mem_closedBall] using hRsub ⟨t, ht, rfl⟩
    have hlt1 : ‖ψ t - φ t‖ < 1 := (hdist_lt t ht).trans_le (min_le_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_le_insert' (ψ t) (φ t), le_abs_self R]
  let v₁ : ℝ → Euc(d) := fun t ↦ ũ t - b (ψ t)
  have hv₁_cont : ContinuousOn v₁ (Icc 0 T) :=
    hũ_cont.continuousOn.sub (hb.continuous.comp_continuousOn hψ_c1.continuousOn)
  have hcov₁_int : IntervalIntegrable (fun t ↦ covNormSq Q (ψ t) (v₁ t)) volume 0 T :=
    ((continuous_covNormSq_uncurry hQ hQpos).comp_continuousOn
      (hψ_c1.continuousOn.prodMk hv₁_cont)).intervalIntegrable_of_Icc hT_pos.le
  have hpt_cov : ∀ t ∈ Icc 0 T, covNormSq Q (ψ t) (v₁ t) ≤
      (1 + θ) * covNormSq Q (φ t) (v₂ t) + (1 + θ) * (κ * ‖v₂ t‖ ^ 2) +
        C₃ * (2 * ‖ũ t - u t‖ ^ 2 + 2 * ηb ^ 2) := fun t ht ↦ by
    have hρ_le_ρ₂ : ρ ≤ ρ₂ :=
      (min_le_right 1 _).trans ((min_le_right ρ₁ _).trans (min_le_left ρ₂ ρ₃))
    have hb_lt : ‖b (ψ t) - b (φ t)‖ < ηb := by
      simpa [dist_eq_norm] using hucb (ψ t) (hψK t ht) (φ t) (hφK t ht)
        (by rw [dist_eq_norm]; exact (hdist_lt t ht).trans_le hρ_le_ρ₂)
    have htri : ‖v₁ t - v₂ t‖ ≤ ‖ũ t - u t‖ + ηb := by
      rw [show v₁ t - v₂ t = (ũ t - u t) - (b (ψ t) - b (φ t)) by dsimp [v₁, v₂]; abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hv_diff : ‖v₁ t - v₂ t‖ ^ 2 ≤ 2 * ‖ũ t - u t‖ ^ 2 + 2 * ηb ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖ũ t - u t‖ - ηb)]
    have hρ_le_ρ₁ : ρ ≤ ρ₁ := (min_le_right 1 _).trans (min_le_left ρ₁ _)
    have hshift_cov := (abs_le.mp (hucQ (ψ t) (hψK t ht) (φ t) (hφK t ht)
      (by rw [dist_eq_norm]; exact (hdist_lt t ht).trans_le hρ_le_ρ₁) (v₂ t))).2
    have hray_t := (hray (ψ t) (hψK t ht) (v₁ t - v₂ t)).2
    have hc₃_le : (1 + θ⁻¹) * covNormSq Q (ψ t) (v₁ t - v₂ t) ≤
        C₃ * (2 * ‖ũ t - u t‖ ^ 2 + 2 * ηb ^ 2) := by
      dsimp [C₃]
      linarith [mul_le_mul_of_nonneg_left hray_t (by positivity : (0 : ℝ) ≤ 1 + θ⁻¹),
        mul_le_mul_of_nonneg_left hv_diff hC₃.le]
    have hyoung := covNormSq_young (hQpos (ψ t)) hθ (v₁ t) (v₂ t)
    nlinarith [hθ.le]
  have hi_uerr := (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr
    (((memLp_two_of_continuousOn_Icc hũ_cont.continuousOn).sub hu_mem).integrable_norm_pow
      two_ne_zero)
  have hi_const_η : IntervalIntegrable (fun _ : ℝ ↦ 2 * ηb ^ 2) volume 0 T :=
    intervalIntegrable_const
  have hi_rhs₁ := hcov_int.const_mul (1 + θ)
  have hi_rhs₂ := (hv₂_sq_int.const_mul κ).const_mul (1 + θ)
  have hi_rhs₃ := ((hi_uerr.const_mul 2).add hi_const_η).const_mul C₃
  have hm := intervalIntegral.integral_mono_on hT_pos.le hcov₁_int
    ((hi_rhs₁.add hi_rhs₂).add hi_rhs₃) fun t ht ↦ hpt_cov t ht
  rw [intervalIntegral.integral_add (hi_rhs₁.add hi_rhs₂) hi_rhs₃,
    intervalIntegral.integral_add hi_rhs₁ hi_rhs₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi_uerr.const_mul 2) hi_const_η,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hm
  have hψ_act_eq : fwActionC1 T b Q ψ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (ψ t) (v₁ t) := by
    rw [fwActionC1_apply]; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT_pos.le] at ht; simp [v₁, hψ_dw t ht]
  have hterm₃_a : (1 / 2 : ℝ) * (C₃ * (2 * ∫ t in (0 : ℝ)..T, ‖ũ t - u t‖ ^ 2)) ≤ ε₁ / 6 := by
    have hd2 : δ ≤ ε₁ / (48 * C₃) := min_le_right _ _
    have h3 : C₃ * (8 * (ε₁ / (48 * C₃))) = ε₁ / 6 := by field_simp [hC₃.ne']; ring
    nlinarith [hC₃.le, hũ_err]
  have hterm₃_b : (1 / 2 : ℝ) * (C₃ * (T * (2 * ηb ^ 2))) = ε₁ / 12 := by
    have hsq_η : ηb ^ 2 = ε₁ / (12 * C₃ * T) := Real.sq_sqrt (by positivity)
    rw [hsq_η]; field_simp [hC₃.ne', hT_pos.ne']
  have hfw_le : fwActionC1 T b Q ψ ≤ fwActionWithDeriv T b Q φ u + ε₁ := by
    rw [hψ_act_eq, fwActionWithDeriv_apply]
    change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (ψ t) (v₁ t) ≤ (1 / 2 : ℝ) * I₀ + ε₁
    dsimp [I₀, N₂] at hm; linarith
  have hρ_le_ρ₃ : ρ ≤ ρ₃ :=
    (min_le_right 1 _).trans ((min_le_right ρ₁ _).trans (min_le_right ρ₂ ρ₃))
  have hdiv_le : omDivPenalty T σ b ψ ≤ omDivPenalty T σ b φ + ε₁ :=
    omDivPenalty_le_add_of_dist_lt hT_pos hε₁ hb hψ_c1.continuousOn hu.continuousOn hψK hφK
      (fun t ht ↦ (hdist_lt t ht).trans_le hρ_le_ρ₃)
      (fun x hx y hy hxy ↦ by simpa [Real.dist_eq] using hucdiv x hx y hy hxy) rfl
  rw [omActionC1_apply, omActionWithDeriv_apply]; dsimp [ε₁] at hfw_le hdiv_le; linarith

/-- **`C¹`-density equivalence** for the finite-time Onsager–Machlup quasipotential: when
`omQuasipotentialSet T σ b Q xR xF` is bounded below (`0 < T`), `omQuasipotential` coincides with
the infimum over `C¹` connecting trajectories. -/
theorem omQuasipotential_eq_sInf_c1 {T σ : ℝ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}
    {xR xF : Euc(d)} (hT : 0 < T) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hbdd : BddBelow (omQuasipotentialSet T σ b Q xR xF)) :
    omQuasipotential T σ b Q xR xF =
      sInf {s | ∃ ψ, ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ ψ 0 = xR ∧ ψ T = xF ∧
        s = omActionC1 T σ b Q ψ} := by
  let Sc1 : Set ℝ :=
    {s | ∃ ψ, ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ ψ 0 = xR ∧ ψ T = xF ∧ s = omActionC1 T σ b Q ψ}
  have hsub : Sc1 ⊆ omQuasipotentialSet T σ b Q xR xF := by
    rintro _ ⟨ψ, hψ, h0, hTf, rfl⟩
    exact omActionC1_mem_omQuasipotentialSet hT σ b Q hψ h0 hTf hb hQ hQpos
  have hne : Sc1.Nonempty := ⟨_, affineChord T xR xF, contDiffOn_affineChord T xR xF,
    affineChord_zero T xR xF, affineChord_self hT.ne' xR xF, rfl⟩
  rw [omQuasipotential_apply]
  refine le_antisymm (csInf_le_csInf hbdd hne hsub) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  refine le_csInf (omQuasipotentialSet_nonempty hT σ b Q hb hQ hQpos xR xF) ?_
  rintro _ ⟨φ, u, hu, _, _, h0, hTf, rfl⟩
  obtain ⟨ψ, hψ_c1, hψ0, hψT, hle⟩ := exists_c1_omActionC1_le_add_pos hb hQ hQpos σ hu hε
  have hmem : omActionC1 T σ b Q ψ ∈ Sc1 := ⟨ψ, hψ_c1, hψ0.trans h0, hψT.trans hTf, rfl⟩
  linarith [csInf_le (hbdd.mono hsub) hmem]

/-- Pointwise divergence lower bound `-D₀ ≤ vecFieldDiv b x` implies `-(σ ^ 2 / 2) * D₀ * T ≤
omActionWithDeriv T σ b Q φ u` along every admissible trajectory. -/
theorem neg_mul_le_omActionWithDeriv_of_div_ge {T σ D₀ : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {φ u : ℝ → Euc(d)} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hdiv : ∀ x, -D₀ ≤ vecFieldDiv b x) (hu : IsACPathOn T φ u) :
    -(σ ^ 2 / 2) * D₀ * T ≤ omActionWithDeriv T σ b Q φ u := by
  have hT : 0 < T := ((isACPathOn_iff T φ u).mp hu).1
  have hicov : IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (u t - b (φ t))) volume 0 T :=
    intervalIntegrable_covNormSq_of_isACPathOn hu hb.continuous hQ hQpos
  have hidiv : IntervalIntegrable (fun t ↦ vecFieldDiv b (φ t)) volume 0 T :=
    ((continuous_vecFieldDiv hb).comp_continuousOn hu.continuousOn).intervalIntegrable_of_Icc hT.le
  have hint := intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_const (c := -(σ ^ 2 / 2) * D₀))
    ((hicov.const_mul (1 / 2)).add (hidiv.const_mul (σ ^ 2 / 2))) fun t _ ↦ by
      have h1 : 0 ≤ covNormSq Q (φ t) (u t - b (φ t)) := covNormSq_nonneg (hQpos (φ t)) _
      have h2 := mul_le_mul_of_nonneg_left (hdiv (φ t)) (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)
      linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_add (hicov.const_mul (1 / 2)) (hidiv.const_mul (σ ^ 2 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← fwActionWithDeriv_apply, ← omDivPenalty_apply, ← omActionWithDeriv_apply] at hint
  linarith

/-- **Boundedness below under lower-bounded divergence**: if `∀ x, -D₀ ≤ vecFieldDiv b x`, then
`omQuasipotentialSet T σ b Q xR xF` is bounded below. -/
theorem bddBelow_omQuasipotentialSet_of_div_ge (T σ : ℝ) {D₀ : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef)
    (hdiv : ∀ x, -D₀ ≤ vecFieldDiv b x) (xR xF : Euc(d)) :
    BddBelow (omQuasipotentialSet T σ b Q xR xF) :=
  ⟨-(σ ^ 2 / 2) * D₀ * T, by
    rintro _ ⟨φ, u, hu, _, _, _, _, rfl⟩
    exact neg_mul_le_omActionWithDeriv_of_div_ge hb hQ hQpos hdiv hu⟩

/-- **Finite-time Onsager–Machlup quasipotential two-sided bounds** under lower-bounded divergence
`∀ x, -D₀ ≤ vecFieldDiv b x` (`0 < T`). -/
theorem omQuasipotential_bounds_of_div_ge {T D₀ : ℝ} (σ : ℝ) {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} (hT : 0 < T) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hdiv : ∀ x, -D₀ ≤ vecFieldDiv b x) (xR xF : Euc(d)) :
    -(σ ^ 2 / 2) * D₀ * T ≤ omQuasipotential T σ b Q xR xF ∧
      omQuasipotential T σ b Q xR xF ≤ omActionC1 T σ b Q (affineChord T xR xF) := by
  have hbdd := bddBelow_omQuasipotentialSet_of_div_ge T σ hb hQ hQpos hdiv xR xF
  refine ⟨le_csInf (omQuasipotentialSet_nonempty hT σ b Q hb hQ hQpos xR xF) ?_,
    csInf_le hbdd (omActionC1_affineChord_mem_omQuasipotentialSet hT σ b Q hb hQ hQpos xR xF)⟩
  rintro _ ⟨φ, u, hu, _, _, _, _, rfl⟩
  exact neg_mul_le_omActionWithDeriv_of_div_ge hb hQ hQpos hdiv hu

private lemma covInner_toEuclideanLin {Q : Euc(d) → Mat(d)} {y : Euc(d)} (hQy : (Q y).PosDef)
    (v g : Euc(d)) : covInner Q y v (Matrix.toEuclideanLin (Q y) g) = ⟪v, g⟫_ℝ := by
  have hinv_mul : (Q y)⁻¹ * Q y = 1 :=
    nonsing_inv_mul (Q y) (isUnit_iff_ne_zero.mpr hQy.det_pos.ne')
  rw [covInner_apply]
  change ⟪v, (toLpLin 2 2 (Q y)⁻¹) ((toLpLin 2 2 (Q y)) g)⟫_ℝ = ⟪v, g⟫_ℝ
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hinv_mul, toLpLin_one, LinearMap.id_apply]

private lemma continuous_gradient_of_contDiff {W : Euc(d) → ℝ} (hW : ContDiff ℝ 1 W) :
    Continuous (gradient W) :=
  (InnerProductSpace.toDual ℝ Euc(d)).symm.continuous.comp (hW.continuous_fderiv one_ne_zero)

/-- **Coercive HJB dissipation lower bound on `C¹` paths**: if `W ∈ C¹` satisfies
`⟪∇W(x), b(x)⟫ + (1 / 2) ⟪∇W(x), Q(x) ∇W(x)⟫ - (σ ^ 2 / 2) ∇ · b(x) ≤ C`, then every `C¹` path `ψ`
on `[0, T]` (`0 < T`) satisfies `W(ψ T) - W(ψ 0) - C * T ≤ omActionC1 T σ b Q ψ`. -/
theorem sub_le_omActionC1_of_hjb_dissipation {T σ C : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {W : Euc(d) → ℝ} {ψ : ℝ → Euc(d)} (hT : 0 < T)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 T)) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hW : ContDiff ℝ 1 W)
    (hhjb : ∀ x, ⟪gradient W x, b x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪gradient W x, Matrix.toEuclideanLin (Q x) (gradient W x)⟫_ℝ -
      (σ ^ 2 / 2) * vecFieldDiv b x ≤ C) :
    W (ψ T) - W (ψ 0) - C * T ≤ omActionC1 T σ b Q ψ := by
  have hftc := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
    (hW.contDiffOn.comp hψ (mapsTo_univ _ _)) hT.le
  have hchain : ∫ t in (0 : ℝ)..T, derivWithin (W ∘ ψ) (Icc 0 T) t =
      ∫ t in (0 : ℝ)..T, ⟪gradient W (ψ t), derivWithin ψ (Icc 0 T) t⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hψ_at := (((hψ t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt
      one_ne_zero).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hcomp_at : HasDerivAt (W ∘ ψ) ⟪gradient W (ψ t), derivWithin ψ (Icc 0 T) t⟫_ℝ t := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      exact ((hW.differentiable one_ne_zero (ψ t)).hasFDerivAt.comp_hasDerivAt t
        hψ_at).congr_of_eventuallyEq Filter.EventuallyEq.rfl
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hcomp_at.deriv]
  have hpt : ∀ t ∈ Icc 0 T,
      ⟪gradient W (ψ t), derivWithin ψ (Icc 0 T) t⟫_ℝ - C ≤
        (1 / 2 : ℝ) * covNormSq Q (ψ t) (derivWithin ψ (Icc 0 T) t - b (ψ t)) +
          (σ ^ 2 / 2) * vecFieldDiv b (ψ t) := fun t _ ↦ by
    let y := ψ t
    let u_res := derivWithin ψ (Icc 0 T) t - b y
    let g := gradient W y
    let w := Matrix.toEuclideanLin (Q y) g
    have hQy := hQpos y
    have hnn : 0 ≤ covNormSq Q y (u_res - w) := covNormSq_nonneg hQy _
    have hw_sq : covNormSq Q y w = ⟪g, w⟫_ℝ := by
      rw [covNormSq_apply, covInner_toEuclideanLin hQy w g, real_inner_comm]
    have hur_inner : ⟪u_res, g⟫_ℝ = ⟪g, derivWithin ψ (Icc 0 T) t⟫_ℝ - ⟪g, b y⟫_ℝ := by
      dsimp [u_res]; rw [real_inner_comm, inner_sub_right]
    rw [covNormSq_sub_eq hQy, covInner_toEuclideanLin hQy u_res g, hw_sq, hur_inner] at hnn
    have hy := hhjb y
    dsimp [y, u_res, g, w] at hnn hy ⊢; linarith
  have hi_grad : IntervalIntegrable
      (fun t ↦ ⟪gradient W (ψ t), derivWithin ψ (Icc 0 T) t⟫_ℝ) volume 0 T :=
    (ContinuousOn.inner ((continuous_gradient_of_contDiff hW).comp_continuousOn hψ.continuousOn)
      (hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)).intervalIntegrable_of_Icc hT.le
  have hi_cov : IntervalIntegrable
      (fun t ↦ covNormSq Q (ψ t) (derivWithin ψ (Icc 0 T) t - b (ψ t))) volume 0 T :=
    intervalIntegrable_covNormSq_of_isACPathOn (isACPathOn_derivWithin hψ hT) hb.continuous
      hQ hQpos
  have hi_div : IntervalIntegrable (fun t ↦ vecFieldDiv b (ψ t)) volume 0 T :=
    ((continuous_vecFieldDiv hb).comp_continuousOn hψ.continuousOn).intervalIntegrable_of_Icc hT.le
  have hint := intervalIntegral.integral_mono_on hT.le (hi_grad.sub intervalIntegrable_const)
    ((hi_cov.const_mul (1 / 2)).add (hi_div.const_mul (σ ^ 2 / 2))) hpt
  rw [intervalIntegral.integral_sub hi_grad intervalIntegrable_const, ← hchain, hftc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_add (hi_cov.const_mul (1 / 2)) (hi_div.const_mul (σ ^ 2 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← fwActionC1_apply, ← omDivPenalty_apply, ← omActionC1_apply] at hint
  simpa [Function.comp_apply, mul_comm T C] using hint

/-- **Coercive HJB dissipation lower bound on all admissible `IsACPathOn` trajectories** (applicable
to polynomial and cubic drifts with unbounded divergence such as FitzHugh–Nagumo): completing the
square in `covNormSq` and passing through `L² → C⁰` velocity approximation yields
`W(φ T) - W(φ 0) - C * T ≤ omActionWithDeriv T σ b Q φ u`. -/
theorem sub_le_omActionWithDeriv_of_hjb_dissipation {T σ C : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {W : Euc(d) → ℝ} {φ u : ℝ → Euc(d)} (hb : ContDiff ℝ 1 b)
    (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) (hW : ContDiff ℝ 1 W)
    (hhjb : ∀ x, ⟪gradient W x, b x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪gradient W x, Matrix.toEuclideanLin (Q x) (gradient W x)⟫_ℝ -
      (σ ^ 2 / 2) * vecFieldDiv b x ≤ C)
    (hu : IsACPathOn T φ u) :
    W (φ T) - W (φ 0) - C * T ≤ omActionWithDeriv T σ b Q φ u := by
  have hT : 0 < T := ((isACPathOn_iff T φ u).mp hu).1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ψ, hψ_c1, hψ0, hψT, hle⟩ := exists_c1_omActionC1_le_add_pos hb hQ hQpos σ hu hε
  have hc1 := sub_le_omActionC1_of_hjb_dissipation hT hψ_c1 hb hQ hQpos hW hhjb
  rw [hψ0, hψT] at hc1
  exact hc1.trans hle

/-- **Boundedness below under coercive HJB dissipation**: `W xF - W xR - C * T` bounds
`omQuasipotentialSet T σ b Q xR xF` from below. -/
theorem bddBelow_omQuasipotentialSet_of_hjb_dissipation (T : ℝ) {σ C : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {W : Euc(d) → ℝ} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hW : ContDiff ℝ 1 W)
    (hhjb : ∀ x, ⟪gradient W x, b x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪gradient W x, Matrix.toEuclideanLin (Q x) (gradient W x)⟫_ℝ -
      (σ ^ 2 / 2) * vecFieldDiv b x ≤ C)
    (xR xF : Euc(d)) :
    BddBelow (omQuasipotentialSet T σ b Q xR xF) :=
  ⟨W xF - W xR - C * T, by
    rintro _ ⟨φ, u, hu, _, _, h0, hTf, rfl⟩
    have hle := sub_le_omActionWithDeriv_of_hjb_dissipation hb hQ hQpos hW hhjb hu
    rwa [h0, hTf] at hle⟩

/-- **Finite-time Onsager–Machlup quasipotential coercive HJB lower bound**: under the coercive HJB
dissipation inequality, `omQuasipotentialSet` is bounded below and
`W xF - W xR - C * T ≤ omQuasipotential T σ b Q xR xF`. -/
theorem le_omQuasipotential_of_hjb_dissipation {T σ C : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {W : Euc(d) → ℝ} (hT : 0 < T) (hb : ContDiff ℝ 1 b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hW : ContDiff ℝ 1 W)
    (hhjb : ∀ x, ⟪gradient W x, b x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪gradient W x, Matrix.toEuclideanLin (Q x) (gradient W x)⟫_ℝ -
      (σ ^ 2 / 2) * vecFieldDiv b x ≤ C)
    (xR xF : Euc(d)) :
    BddBelow (omQuasipotentialSet T σ b Q xR xF) ∧
      W xF - W xR - C * T ≤ omQuasipotential T σ b Q xR xF := by
  refine ⟨bddBelow_omQuasipotentialSet_of_hjb_dissipation T hb hQ hQpos hW hhjb xR xF,
    le_csInf (omQuasipotentialSet_nonempty hT σ b Q hb hQ hQpos xR xF) ?_⟩
  rintro _ ⟨φ, u, hu, _, _, h0, hTf, rfl⟩
  have hle := sub_le_omActionWithDeriv_of_hjb_dissipation hb hQ hQpos hW hhjb hu
  rwa [h0, hTf] at hle

/-- **Divergence-bounded Lyapunov lower bound**: if `W ∈ C¹` satisfies the Lyapunov dissipation
inequality `⟪∇W(x), b(x)⟫ + (α / 2) ⟪∇W(x), Q(x) ∇W(x)⟫ ≤ 0` with `0 < α` and
`-D₀ ≤ vecFieldDiv b x` for all `x`, then
`α * (W xF - W xR) - (σ ^ 2 / 2) * D₀ * T ≤ omQuasipotential T σ b Q xR xF`. -/
theorem le_omQuasipotential_of_lyapunov_div_ge {T σ α D₀ : ℝ} {b : Euc(d) → Euc(d)}
    {Q : Euc(d) → Mat(d)} {W : Euc(d) → ℝ} (hT : 0 < T) (hα : 0 < α) (hb : ContDiff ℝ 1 b)
    (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) (hW : ContDiff ℝ 1 W)
    (hlyap : ∀ x, ⟪gradient W x, b x⟫_ℝ +
      (α / 2) * ⟪gradient W x, Matrix.toEuclideanLin (Q x) (gradient W x)⟫_ℝ ≤ 0)
    (hdiv : ∀ x, -D₀ ≤ vecFieldDiv b x) (xR xF : Euc(d)) :
    α * (W xF - W xR) - (σ ^ 2 / 2) * D₀ * T ≤ omQuasipotential T σ b Q xR xF := by
  have hW' : ContDiff ℝ 1 (fun x ↦ α * W x) := contDiff_const.mul hW
  have hgrad (x : Euc(d)) : gradient (fun y ↦ α * W y) x = α • gradient W x := by
    have hf : fderiv ℝ (fun y ↦ α * W y) x = α • fderiv ℝ W x :=
      ((hW.differentiable one_ne_zero x).hasFDerivAt.const_mul α).fderiv
    change (InnerProductSpace.toDual ℝ Euc(d)).symm (fderiv ℝ (fun y ↦ α * W y) x) =
      α • (InnerProductSpace.toDual ℝ Euc(d)).symm (fderiv ℝ W x)
    rw [hf, map_smul]
  have hhjb : ∀ x, ⟪gradient (fun y ↦ α * W y) x, b x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪gradient (fun y ↦ α * W y) x,
        Matrix.toEuclideanLin (Q x) (gradient (fun y ↦ α * W y) x)⟫_ℝ -
      (σ ^ 2 / 2) * vecFieldDiv b x ≤ (σ ^ 2 / 2) * D₀ := fun x ↦ by
    rw [hgrad x, map_smul, inner_smul_left, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have h1 := mul_nonpos_of_nonneg_of_nonpos hα.le (hlyap x)
    have h2 := mul_le_mul_of_nonneg_left (hdiv x) (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)
    linarith
  have hres := (le_omQuasipotential_of_hjb_dissipation hT hb hQ hQpos hW' hhjb xR xF).2
  linarith

/-- At `σ = 0` and `0 < T`, `ENNReal.ofReal (omQuasipotential T 0 b Q xR xF)` equals the
fixed-horizon Freidlin–Wentzell minimal action `⨅ φ : xR → xF, fwAction T b Q φ`. -/
theorem ofReal_omQuasipotential_zero_sigma {T : ℝ} (hT : 0 < T) (b : Euc(d) → Euc(d))
    {Q : Euc(d) → Mat(d)} (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef)
    (xR xF : Euc(d)) :
    ENNReal.ofReal (omQuasipotential T 0 b Q xR xF) =
      ⨅ (φ : ℝ → Euc(d)) (_ : φ 0 = xR ∧ φ T = xF), fwAction T b Q φ := by
  have hbdd : BddBelow (omQuasipotentialSet T 0 b Q xR xF) :=
    ⟨0, by rintro _ ⟨φ, u, _, _, _, _, _, rfl⟩; simp [fwActionWithDeriv_nonneg b φ u hT.le hQpos]⟩
  have hne := omQuasipotentialSet_nonempty hT 0 b Q hb hQ hQpos xR xF
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun φ ⟨h0, hTf⟩ ↦ ?_
    rw [fwAction_apply]
    refine le_iInf₂ fun u ⟨hu, hi_cov⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    have hi_div : IntervalIntegrable (fun t ↦ vecFieldDiv b (φ t)) volume 0 T :=
      ((continuous_vecFieldDiv hb).comp_continuousOn hu.continuousOn).intervalIntegrable_of_Icc
        hT.le
    exact csInf_le hbdd
      ⟨φ, u, hu, hi_cov, hi_div, h0, hTf, (omActionWithDeriv_zero_sigma T b Q φ u).symm⟩
  · set V : ℝ≥0∞ := ⨅ (φ : ℝ → Euc(d)) (_ : φ 0 = xR ∧ φ T = xF), fwAction T b Q φ
    have hV_lt : V < ⊤ := (iInf₂_le (affineChord T xR xF)
      ⟨affineChord_zero T xR xF, affineChord_self hT.ne' xR xF⟩).trans_lt (by
        rw [fwAction_eq_ofReal_fwActionC1 b Q (contDiffOn_affineChord T xR xF) hT
          hb.continuous hQ hQpos]
        exact ENNReal.ofReal_lt_top)
    have htoReal_le : V.toReal ≤ omQuasipotential T 0 b Q xR xF := by
      refine le_csInf hne ?_
      rintro _ ⟨φ, u, hu, hi_cov, _, h0, hTf, rfl⟩
      rw [omActionWithDeriv_zero_sigma]
      have hnn := fwActionWithDeriv_nonneg b φ u hT.le hQpos
      rw [← ENNReal.toReal_ofReal hnn]
      refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
      rw [← fwAction_eq_ofReal_fwActionWithDeriv b Q hu hi_cov]
      exact iInf₂_le φ ⟨h0, hTf⟩
    calc V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hV_lt.ne).symm
      _ ≤ ENNReal.ofReal (omQuasipotential T 0 b Q xR xF) := ENNReal.ofReal_le_ofReal htoReal_le

/-- **Zero-noise Freidlin–Wentzell quasipotential recovery** over positive horizons
`{T : ℝ // 0 < T}`: `⨅ T > 0, omQuasipotential T 0 b Q xR xF = fwQuasipotential b Q xR xF`. -/
theorem iInf_omQuasipotential_zero_sigma (b : Euc(d) → Euc(d)) {Q : Euc(d) → Mat(d)}
    (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) :
    (⨅ T : {T : ℝ // 0 < T}, omQuasipotential T.val 0 b Q xR xF) = fwQuasipotential b Q xR xF := by
  have : Nonempty {T : ℝ // 0 < T} := ⟨⟨1, one_pos⟩⟩
  have hnn_T (T : {T : ℝ // 0 < T}) : 0 ≤ omQuasipotential T.val 0 b Q xR xF :=
    le_csInf (omQuasipotentialSet_nonempty T.property 0 b Q hb hQ hQpos xR xF)
      fun _ ⟨φ, u, _, _, _, _, _, hs⟩ ↦ by
      rw [hs, omActionWithDeriv_zero_sigma]
      exact fwActionWithDeriv_nonneg b φ u T.property.le hQpos
  have hbdd : BddBelow (range fun T : {T : ℝ // 0 < T} ↦ omQuasipotential T.val 0 b Q xR xF) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact hnn_T T⟩
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_le_ofReal_iff (fwQuasipotential_nonneg b Q xR xF),
      ofReal_fwQuasipotential b Q hb.continuous hQ hQpos, fwQuasipotentialENNReal_apply]
    refine le_iInf₂ fun T hT ↦ ?_
    rw [← ofReal_omQuasipotential_zero_sigma hT b hb hQ hQpos xR xF]
    exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd ⟨T, hT⟩)
  · refine le_ciInf fun T ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (hnn_T T),
      ofReal_fwQuasipotential b Q hb.continuous hQ hQpos,
      ofReal_omQuasipotential_zero_sigma T.property b hb hQ hQpos xR xF,
      fwQuasipotentialENNReal_apply]
    exact iInf₂_le T.val T.property

/-- Set-infimum formulation of zero-noise Freidlin–Wentzell quasipotential recovery on `Ioi 0`. -/
theorem sInf_omQuasipotential_zero_sigma (b : Euc(d) → Euc(d)) {Q : Euc(d) → Mat(d)}
    (hb : ContDiff ℝ 1 b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) :
    sInf ((fun T ↦ omQuasipotential T 0 b Q xR xF) '' Ioi 0) = fwQuasipotential b Q xR xF := by
  rw [sInf_image', ← iInf_omQuasipotential_zero_sigma b hb hQ hQpos xR xF]
  rfl

end FiniteTimeQuasipotential

/-! ### 5. Planar Non-Gradient Damped-Swirl Benchmark: Infinite vs Finite Horizons -/

section PlanarDampedSwirlBenchmark

/-- Matrix `[[-γ, -ω], [ω, -γ]]` generating the planar damped-swirl drift on `ℝ²`. -/
def planarDampedSwirlMatrix (γ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -γ else -ω) else (if j = 0 then ω else -γ)

theorem planarDampedSwirlMatrix_def (γ ω : ℝ) : planarDampedSwirlMatrix γ ω =
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -γ else -ω) else (if j = 0 then ω else -γ) := by rfl

@[grind =] theorem planarDampedSwirlMatrix_apply (γ ω : ℝ) (i j : Fin 2) :
    planarDampedSwirlMatrix γ ω i j =
      if i = 0 then (if j = 0 then -γ else -ω) else (if j = 0 then ω else -γ) := by rfl

/-- The planar damped-swirl vector field `b_{γ, ω}(x_0, x_1) = (-γ x_0 - ω x_1, ω x_0 - γ x_1)` on
`EuclideanSpace ℝ (Fin 2)`, combining radial contraction `γ` with rotational swirl `ω`. -/
noncomputable def planarDampedSwirlDrift (γ ω : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (planarDampedSwirlMatrix γ ω)

theorem planarDampedSwirlDrift_def (γ ω : ℝ) :
    planarDampedSwirlDrift γ ω = Matrix.toEuclideanLin (planarDampedSwirlMatrix γ ω) := by rfl

@[grind =] theorem planarDampedSwirlDrift_apply (γ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedSwirlDrift γ ω x = Matrix.toEuclideanLin (planarDampedSwirlMatrix γ ω) x := by rfl

@[simp, grind =] theorem planarDampedSwirlDrift_coord_zero (γ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedSwirlDrift γ ω x 0 = -γ * x 0 - ω * x 1 := by
  simp [planarDampedSwirlDrift, planarDampedSwirlMatrix, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

@[simp, grind =] theorem planarDampedSwirlDrift_coord_one (γ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedSwirlDrift γ ω x 1 = ω * x 0 - γ * x 1 := by
  simp [planarDampedSwirlDrift, planarDampedSwirlMatrix, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

@[simp, grind =] theorem planarDampedSwirlDrift_zero (γ ω : ℝ) :
    planarDampedSwirlDrift γ ω 0 = 0 := by simp [planarDampedSwirlDrift]

/-- `planarDampedSwirlDrift γ ω` is `Cⁿ` for every smoothness order `n`. -/
theorem contDiff_planarDampedSwirlDrift (γ ω : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planarDampedSwirlDrift γ ω) :=
  (Matrix.toEuclideanLin (planarDampedSwirlMatrix γ ω)).toContinuousLinearMap.contDiff

/-- For every nonzero rotational frequency `ω ≠ 0`, `planarDampedSwirlDrift γ ω` is **not** a
gradient vector field. -/
theorem not_isGradientField_planarDampedSwirlDrift {γ ω : ℝ} (hω : ω ≠ 0) :
    ¬ IsGradientField (planarDampedSwirlDrift γ ω) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (planarDampedSwirlMatrix γ ω)).toContinuousLinearMap
  refine not_isGradientField_fin_two_of_ne (contDiff_planarDampedSwirlDrift γ ω (n := 1))
    (x := 0) ?_
  have hfderiv : fderiv ℝ (planarDampedSwirlDrift γ ω) 0 = L := L.fderiv
  rw [jacobianMatrix_apply, jacobianMatrix_apply, hfderiv]
  have h01 : L (EuclideanSpace.single 1 1) 0 = -ω := by
    simp [L, planarDampedSwirlMatrix, Matrix.toLpLin_apply, Function.swap]
  have h10 : L (EuclideanSpace.single 0 1) 1 = ω := by
    simp [L, planarDampedSwirlMatrix, Matrix.toLpLin_apply, Function.swap]
  rw [h01, h10]
  exact fun h ↦ hω (by linarith)

/-- `planarDampedSwirlDrift γ ω` has constant divergence `-2 * γ` everywhere on `ℝ²`. -/
@[simp, grind =] theorem vecFieldDiv_planarDampedSwirlDrift (γ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecFieldDiv (planarDampedSwirlDrift γ ω) x = -2 * γ := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (planarDampedSwirlMatrix γ ω)).toContinuousLinearMap
  have hfderiv : fderiv ℝ (planarDampedSwirlDrift γ ω) x = L := L.fderiv
  rw [vecFieldDiv_fin_two, hfderiv]
  have h00 : L (EuclideanSpace.single 0 1) 0 = -γ := by
    simp [L, planarDampedSwirlMatrix, Matrix.toLpLin_apply, Function.swap]
  have h11 : L (EuclideanSpace.single 1 1) 1 = -γ := by
    simp [L, planarDampedSwirlMatrix, Matrix.toLpLin_apply, Function.swap]
  rw [h00, h11]; ring

/-- For positive damping `0 < γ` and nonzero noise `σ ≠ 0`, the infinite-horizon Onsager–Machlup
action infimum of `planarDampedSwirlDrift γ ω` equals `⊥` (`-∞`) between any endpoints `xR, xF`. -/
theorem iInf_ereal_omActionWithDeriv_planarDampedSwirlDrift_eq_bot {γ ω σ : ℝ}
    {Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hγ : 0 < γ) (hσ : σ ≠ 0)
    (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) (xR xF : EuclideanSpace ℝ (Fin 2)) :
    (⨅ (T : ℝ) (_ : 0 < T) (φ : ℝ → EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 2)) (_ : IsACPathOn T φ u ∧ φ 0 = xR ∧ φ T = xF),
      (omActionWithDeriv T σ (planarDampedSwirlDrift γ ω) Q φ u : EReal)) = ⊥ :=
  iInf_ereal_omActionWithDeriv_eq_bot (xStar := 0) (contDiff_planarDampedSwirlDrift γ ω (n := 1))
    hQ hQpos hσ (planarDampedSwirlDrift_zero γ ω)
    (by rw [vecFieldDiv_planarDampedSwirlDrift]; linarith) xR xF

/-- On every fixed finite horizon `0 < T`, `omQuasipotential` for `planarDampedSwirlDrift γ ω` is
bounded below by `-(σ ^ 2) * γ * T` and above by the affine-chord action. -/
theorem omQuasipotential_bounds_planarDampedSwirlDrift {T γ ω : ℝ} (σ : ℝ)
    {Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hT : 0 < T) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR xF : EuclideanSpace ℝ (Fin 2)) :
    -(σ ^ 2) * γ * T ≤ omQuasipotential T σ (planarDampedSwirlDrift γ ω) Q xR xF ∧
      omQuasipotential T σ (planarDampedSwirlDrift γ ω) Q xR xF ≤
        omActionC1 T σ (planarDampedSwirlDrift γ ω) Q (affineChord T xR xF) := by
  have hbds := omQuasipotential_bounds_of_div_ge (D₀ := 2 * γ) σ hT
    (contDiff_planarDampedSwirlDrift γ ω (n := 1)) hQ hQpos
    (fun x ↦ by rw [vecFieldDiv_planarDampedSwirlDrift]; linarith) xR xF
  exact ⟨by linarith [hbds.1], hbds.2⟩

/-- **Combined regime-contrast benchmark** for `planarDampedSwirlDrift 1 ω` (`ω ≠ 0`, `σ ≠ 0`,
`0 < T`): the drift is non-gradient (`vecFieldDiv = -2 < 0`), its unconstrained-horizon
Onsager–Machlup action infimum collapses to `⊥`, while its fixed-horizon quasipotential satisfies
`-(σ ^ 2) * T ≤ omQuasipotential T σ (planarDampedSwirlDrift 1 ω) Q xR xF ≤
omActionC1 T σ (planarDampedSwirlDrift 1 ω) Q (affineChord T xR xF)`. -/
theorem planarDampedSwirlDrift_om_regime_contrast {T ω σ : ℝ}
    {Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hT : 0 < T) (hω : ω ≠ 0)
    (hσ : σ ≠ 0) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef)
    (xR xF : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsGradientField (planarDampedSwirlDrift 1 ω) ∧
      (⨅ (S : ℝ) (_ : 0 < S) (φ : ℝ → EuclideanSpace ℝ (Fin 2))
        (u : ℝ → EuclideanSpace ℝ (Fin 2)) (_ : IsACPathOn S φ u ∧ φ 0 = xR ∧ φ S = xF),
        (omActionWithDeriv S σ (planarDampedSwirlDrift 1 ω) Q φ u : EReal)) = ⊥ ∧
      -(σ ^ 2) * T ≤ omQuasipotential T σ (planarDampedSwirlDrift 1 ω) Q xR xF ∧
      omQuasipotential T σ (planarDampedSwirlDrift 1 ω) Q xR xF ≤
        omActionC1 T σ (planarDampedSwirlDrift 1 ω) Q (affineChord T xR xF) := by
  have hbds := omQuasipotential_bounds_planarDampedSwirlDrift (γ := 1) (ω := ω) σ hT hQ hQpos xR xF
  exact ⟨not_isGradientField_planarDampedSwirlDrift hω,
    iInf_ereal_omActionWithDeriv_planarDampedSwirlDrift_eq_bot one_pos hσ hQ hQpos xR xF,
    by linarith [hbds.1], hbds.2⟩

end PlanarDampedSwirlBenchmark

end PaperLib.ProbabilityTheory
