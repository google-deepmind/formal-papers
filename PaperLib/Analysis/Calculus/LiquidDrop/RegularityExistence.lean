module

public import PaperLib.Analysis.Calculus.LiquidDrop.Variational
public import PaperLib.Geometry.SmoothBoundary.Basic

import PaperLib.Analysis.Calculus.LiquidDrop.GamowMinimizer.SubfissionCompactness
import PaperLib.Analysis.Calculus.LiquidDrop.SpecificBinding
import PaperLib.Meta.Megatheorem

/-!
# Regularity, Existence, Compactness, and Spherical Optimality Threshold for the Liquid-Drop Model

Regularity, existence, concentration-compactness, local spherical stability, and continuation
threshold theory for Gamow's three-dimensional liquid-drop problem on `EuclideanSpace ℝ (Fin 3)`:

1. **Newtonian and ground-state continuity (under standard Lean axioms)**: global continuity of
   `newtonianPotential s`
   for `volume s ≠ ⊤`, global continuity and monotonicity of the model-ball curves, the upper
   `(V₂ / V₁) ^ (5 / 3)` dilation bound, and global continuity of `liquidDropGroundState` on `ℝ`.
2. **Spherical optimality threshold and virial equipartition (under standard Lean axioms)**: maximal
   endpoint
   `sphericalOptimalityThreshold ∈ [0, ballFissionMass]` with ball optimality on
   `(-∞, sphericalOptimalityThreshold]` and individual perimeter/Coulomb equipartition on
   `Set.Ioo 0 sphericalOptimalityThreshold`.
3. **Smooth-domain rigidity, sharpness witnesses, and specific-binding attainment (under standard
   Lean axioms)**: `IsCompactSmoothDomain.eq_of_ae_eq`, zero-volume base case (`Ω_reg = ∅`),
   sharpness of `0 < V` for nonemptiness, disjoint closed-ball counterexamples strictly beating the
   single ball above `ballFissionMass`, and Frank–Lieb global specific binding energy attainment
   (`frankLieb_exists_specificBindingEnergy_minimizer`).
4. **Canonical missing-pillar `megatheorem`s and `@[megatheorem_corollary]` consequences**:
   Bonacini–Cristoferi smooth regularity, uniform quantitative ball stability under small
   isoperimetric deficit below the quadrupolar Rayleigh–Bohr–Wheeler threshold `V_c = 10`
   (`PaperLib.LiquidDrop.uniform_quantitative_ball_stability_of_small_isoperimetric_deficit`),
   Frank–Nam sub-fission existence, Frank–Lieb strict sub-fission `L¹` precompactness modulo
   translations, Knüpfer–Muratov small-volume spherical uniqueness, Bonacini–Cristoferi local `L¹`
   ball uniqueness, and the critical-threshold continuation alternative.

## Main definitions

- `PaperLib.LiquidDrop.sphericalOptimalityThreshold`

## Main results

- `PaperLib.LiquidDrop.uniform_quantitative_ball_stability_of_small_isoperimetric_deficit`
- `PaperLib.LiquidDrop.continuous_newtonianPotential`,
  `PaperLib.LiquidDrop.continuous_liquidDropGroundState`,
  `PaperLib.LiquidDrop.liquidDropGroundState_le_rpow_five_thirds_mul`
- `PaperLib.LiquidDrop.sphericalOptimalityThreshold_nonneg`,
  `PaperLib.LiquidDrop.sphericalOptimalityThreshold_le_ballFissionMass`,
  `PaperLib.LiquidDrop.liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le`,
  `PaperLib.LiquidDrop.isLiquidDropMinimizer_ball_of_le_sphericalOptimalityThreshold`,
  `PaperLib.LiquidDrop.isLiquidDropMinimizer_closedBall_of_le_sphericalOptimalityThreshold`
- `PaperLib.LiquidDrop.IsLiquidDropMinimizer.perimeter_toReal_eq_ballPerimeterOfVolume`,
  `PaperLib.LiquidDrop.IsLiquidDropMinimizer.coulombEnergyReal_eq_ballCoulombOfVolume`,
  `PaperLib.LiquidDrop.IsLiquidDropMinimizer.image_add_left`,
  `PaperLib.LiquidDrop.IsCompactSmoothDomain.eq_of_ae_eq`
- `PaperLib.LiquidDrop.exists_compactSmoothDomain_of_isLiquidDropMinimizer_zero`,
  `PaperLib.LiquidDrop.not_exists_nonempty_compactSmoothDomain_isLiquidDropMinimizer_zero`,
  `PaperLib.LiquidDrop.exists_disjoint_closedBalls_liquidDropEnergyReal_lt_ball_of_gt`
- `PaperLib.LiquidDrop.bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer`,
  `PaperLib.LiquidDrop.frankNam_exists_isLiquidDropMinimizer`,
  `PaperLib.LiquidDrop.frankLieb_exists_specificBindingEnergy_minimizer`,
  `PaperLib.LiquidDrop.knupferMuratov_exists_smallVolume_ball_uniqueness`,
  `PaperLib.LiquidDrop.frankLieb_subfission_compactness_mod_translation`,
  `PaperLib.LiquidDrop.bonaciniCristoferi_local_ball_uniqueness`
- `PaperLib.LiquidDrop.exists_compactSmoothDomain_isLiquidDropMinimizer`,
  `PaperLib.LiquidDrop.exists_compactSmoothDomain_specificBindingEnergy_minimizer`,
  `PaperLib.LiquidDrop.sphericalOptimalityThreshold_pos`,
  `PaperLib.LiquidDrop.exists_smallVolume_isLiquidDropMinimizer_iff_ae_eq_ball`,
  `PaperLib.LiquidDrop.exists_nonBall_compactSmoothDomain_minimizer_at_sphericalOptimalityThreshold`

## References

- N. Fusco, F. Maggi, and A. Pratelli, *The sharp quantitative isoperimetric inequality*,
  Ann. of Math. (2) 168 (2008), no. 3, 941–980, DOI: 10.4007/annals.2008.168.941.
- A. Figalli, F. Maggi, and A. Pratelli, *A mass transportation approach to quantitative
  isoperimetric inequalities*, Invent. Math. 182 (2010), no. 1, 167–211,
  DOI: 10.1007/s00222-010-0261-z.
- H. Knüpfer and C. B. Muratov, *On an isoperimetric problem with a competing nonlocal term II:
  The general case*, Comm. Pure Appl. Math. 67 (2014), no. 12, 1974–1994,
  DOI: 10.1002/cpa.21479.
- M. Bonacini and R. Cristoferi, *Local and global minimality results for a nonlocal isoperimetric
  problem on ℝᴺ*, SIAM J. Math. Anal. 46 (2014), no. 4, 2310–2349, DOI: 10.1137/130929898.
- V. Julin, *Isoperimetric problem with a Coulomb repulsive term*, Indiana Univ. Math. J. 63
  (2014), no. 1, 77–89, DOI: 10.1512/iumj.2014.63.5179.
- A. Figalli, N. Fusco, F. Maggi, V. Millot, and M. Morini, *Isoperimetry and stability properties
  of balls with respect to nonlocal energies*, Comm. Math. Phys. 336 (2015), no. 1, 441–507,
  DOI: 10.1007/s00220-014-2244-1.
- R. L. Frank and E. H. Lieb, *A compactness lemma and its application to the existence of
  minimizers for the liquid drop model*, SIAM J. Math. Anal. 47 (2015), no. 6, 4436–4450,
  DOI: 10.1137/15M1010658.
- R. L. Frank and P. T. Nam, *Existence and nonexistence in the liquid drop model*, Calc. Var.
  Partial Differential Equations 60 (2021), Paper No. 223, DOI: 10.1007/s00526-021-02096-1.
* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open Filter MeasureTheory Metric Set Topology TauCeti TauCeti.PDE
open scoped ENNReal NNReal Pointwise symmDiff

/-- **Uniform Quantitative Ball Stability Under Small Isoperimetric Deficit Below the
Rayleigh–Bohr–Wheeler Threshold** (M. Bonacini and R. Cristoferi, *Local and global minimality
results for a nonlocal isoperimetric problem on ℝᴺ*, SIAM J. Math. Anal. 46 (2014), no. 4,
2310–2349, Theorem 2.10 & Corollary 2.11, DOI: 10.1137/130929898; A. Figalli, N. Fusco, F. Maggi,
V. Millot, and M. Morini, *Isoperimetry and stability properties of balls with respect to nonlocal
energies*, Comm. Math. Phys. 336 (2015), no. 1, 441–507, Theorems 1.1–1.2,
DOI: 10.1007/s00220-014-2244-1; combined with the sharp quantitative isoperimetric inequality of
N. Fusco, F. Maggi, and A. Pratelli, *The sharp quantitative isoperimetric inequality*, Ann. of
Math. (2) 168 (2008), no. 3, 941–980, Theorem 1.1, DOI: 10.4007/annals.2008.168.941, and
A. Figalli, F. Maggi, and A. Pratelli, *A mass transportation approach to quantitative
isoperimetric inequalities*, Invent. Math. 182 (2010), no. 1, 167–211, Theorem 1.1,
DOI: 10.1007/s00222-010-0261-z):

For every `0 < Vmax < 10` (strictly below the `ℓ = 2` quadrupolar instability threshold `V_c = 10`,
where the Bohr–Wheeler fissility `D(B_V) / (2 P(B_V)) = V / 10` equals `1`), there exist `ε > 0`
and `c > 0` such that for every volume `V ∈ (0, Vmax]` and every Borel set `Ω ⊆ ℝ³` of volume `V`
whose perimeter satisfies `P(Ω) < (1 + ε) P(B_V)`, there exists a center `x ∈ ℝ³` such that
`E(Ω) ≥ E(B_V) + c * V ^ (2 / 3) * (|Ω ∆ B(x, R_V)| / V) ^ 2`. -/
megatheorem uniform_quantitative_ball_stability_of_small_isoperimetric_deficit
    {Vmax : ℝ} (hVmax₀ : 0 < Vmax) (hVmax : Vmax < 10) :
    ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ ⦃V : ℝ⦄, 0 < V → V ≤ Vmax →
        ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄,
          MeasurableSet Ω → volume Ω = ENNReal.ofReal V →
          perimeter volume ⊤ Ω < ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) →
          ∃ x : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballLiquidDropOfVolume V +
              c * V ^ (2 / 3 : ℝ) *
                (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2) ≤
              liquidDropEnergy Ω

-- Unconditional base case (under standard Lean axioms): every open Euclidean ball of volume
-- `V > 0` satisfies both the small-deficit hypothesis and the quantitative stability conclusion
-- for arbitrary `ε > 0` and `c : ℝ`.
example {V ε c : ℝ} (hV : 0 < V) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let B := Metric.ball x₀ (ballRadiusOfVolume V)
    MeasurableSet B ∧ volume B = ENNReal.ofReal V ∧
    perimeter volume ⊤ B < ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) ∧
    ∃ x : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (ballLiquidDropOfVolume V +
        c * V ^ (2 / 3 : ℝ) *
          (volume.real (B ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2) ≤
        liquidDropEnergy B := by
  intro B
  have hPpos : 0 < ballPerimeterOfVolume V := by
    rw [ballPerimeterOfVolume_def, max_eq_left hV.le]
    positivity
  refine ⟨measurableSet_ball, volume_ball_ballRadiusOfVolume x₀ V, ?_, x₀, ?_⟩
  · rw [perimeter_ball_ballRadiusOfVolume x₀ V]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hPpos)).2 (by nlinarith)
  · simp [B, liquidDropEnergy_ball_ballRadiusOfVolume x₀ V]

/-! ### 1. Continuity of the Three-Dimensional Newtonian Potential (under standard Lean axioms) -/

section NewtonianContinuity

private lemma integrableOn_inv_norm_sub_of_volume_ne_top'
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hvol : volume s ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹) s volume := by
  have hs' : NullMeasurableSet (toMeasurable volume s) volume :=
    (measurableSet_toMeasurable volume s).nullMeasurableSet
  have hfin' : volume (toMeasurable volume s) ≠ ⊤ := by rwa [measure_toMeasurable]
  exact (integrableOn_inv_norm_sub_of_volume_ne_top hs' hfin' x).mono_set
    (subset_toMeasurable volume s)

private lemma setIntegral_inv_norm_sub_inter_ball_le
    {s : Set (EuclideanSpace ℝ (Fin 3))} {x₀ x : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hδ : 0 < δ) (hx : dist x x₀ < δ / 2) :
    ∫ y in ball x₀ δ, ‖x - y‖⁻¹ ∂volume.restrict s ≤ 8 * Real.pi * δ ^ 2 := by
  have hsub : ball x₀ δ ∩ s ⊆ ball x (2 * δ) := fun y ⟨hyb, _⟩ ↦ by
    rw [mem_ball] at hyb ⊢
    calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
      _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < δ + δ / 2 := add_lt_add hyb hx
      _ < 2 * δ := by linarith
  have hint_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹)
      (ball x (2 * δ)) volume :=
    integrableOn_inv_norm_sub_of_volume_ne_top measurableSet_ball.nullMeasurableSet
      measure_ball_ne_top x
  rw [Measure.restrict_restrict measurableSet_ball]
  calc ∫ y in ball x₀ δ ∩ s, ‖x - y‖⁻¹
      ≤ ∫ y in ball x (2 * δ), ‖x - y‖⁻¹ := setIntegral_mono_set hint_ball
          (Eventually.of_forall fun _ ↦ by positivity) (ae_of_all _ hsub)
    _ = newtonianPotential (ball x (2 * δ)) x := (newtonianPotential_def _ _).symm
    _ = 2 * Real.pi * (2 * δ) ^ 2 := newtonianPotential_ball_self x (by positivity)
    _ = 8 * Real.pi * δ ^ 2 := by ring

private lemma abs_inv_norm_sub_far_le
    {x₀ x y : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ)
    (hx : dist x x₀ < δ / 2) (hy : y ∈ (ball x₀ δ)ᶜ) :
    |‖x - y‖⁻¹ - ‖x₀ - y‖⁻¹| ≤ 2 / δ ^ 2 * ‖x - x₀‖ := by
  have hy0 : δ ≤ ‖x₀ - y‖ := by
    rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hy; exact hy
  have hx0 : dist x₀ x < δ / 2 := by rwa [dist_comm]
  have hxy : δ / 2 ≤ ‖x - y‖ := by
    have htri : dist x₀ y ≤ dist x₀ x + dist x y := dist_triangle x₀ x y
    rw [dist_eq_norm, dist_eq_norm x y] at htri; linarith
  have hpos1 : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hδ) hxy
  have hpos0 : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hy0
  have hnum : |‖x₀ - y‖ - ‖x - y‖| ≤ ‖x - x₀‖ := by
    calc |‖x₀ - y‖ - ‖x - y‖| ≤ ‖(x₀ - y) - (x - y)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x - x₀‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]
  have hden : δ ^ 2 / 2 ≤ ‖x - y‖ * ‖x₀ - y‖ := by
    calc δ ^ 2 / 2 = (δ / 2) * δ := by ring
      _ ≤ ‖x - y‖ * ‖x₀ - y‖ := mul_le_mul hxy hy0 hδ.le (by positivity)
  calc |‖x - y‖⁻¹ - ‖x₀ - y‖⁻¹|
      = |‖x₀ - y‖ - ‖x - y‖| / (‖x - y‖ * ‖x₀ - y‖) := by
        rw [inv_sub_inv hpos1.ne' hpos0.ne', abs_div, abs_of_pos (mul_pos hpos1 hpos0)]
    _ ≤ ‖x - x₀‖ / (δ ^ 2 / 2) := div_le_div₀ (norm_nonneg _) hnum (by positivity) hden
    _ = 2 / δ ^ 2 * ‖x - x₀‖ := by field_simp [hδ.ne']

/-- **Global Continuity of the Three-Dimensional Newtonian Potential**: for every set
`s ⊆ ℝ³` of finite Lebesgue outer measure (`volume s ≠ ⊤`), the Newtonian potential
`x ↦ newtonianPotential s x = ∫ y in s, ‖x - y‖⁻¹` is globally continuous on `ℝ³`. -/
theorem continuous_newtonianPotential
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hvol : volume s ≠ ⊤) :
    Continuous (newtonianPotential s) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hfin_μ : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol.lt_top⟩
  let δ : ℝ := min 1 (Real.sqrt (ε / (32 * Real.pi)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hδ_near : 8 * Real.pi * δ ^ 2 ≤ ε / 4 := by
    have hsq : δ ^ 2 ≤ ε / (32 * Real.pi) :=
      (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc 8 * Real.pi * δ ^ 2 ≤ 8 * Real.pi * (ε / (32 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ε / 4 := by field_simp [Real.pi_ne_zero]; ring
  let M : ℝ := 2 / δ ^ 2 * (volume.real s + 1)
  have hM_pos : 0 < M := mul_pos (by positivity) (by positivity)
  refine ⟨min (δ / 2) (ε / (4 * M)), lt_min (half_pos hδ_pos) (by positivity), fun {x} hx ↦ ?_⟩
  have hx_δ : dist x x₀ < δ / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_M : dist x x₀ < ε / (4 * M) := lt_of_lt_of_le hx (min_le_right _ _)
  have hint_x : Integrable (fun y ↦ ‖x - y‖⁻¹) (volume.restrict s) :=
    integrableOn_inv_norm_sub_of_volume_ne_top' hvol x
  have hint_x₀ : Integrable (fun y ↦ ‖x₀ - y‖⁻¹) (volume.restrict s) :=
    integrableOn_inv_norm_sub_of_volume_ne_top' hvol x₀
  have hsplit_x := (integral_add_compl (measurableSet_ball (x := x₀) (ε := δ)) hint_x).symm
  have hsplit_x₀ := (integral_add_compl (measurableSet_ball (x := x₀) (ε := δ)) hint_x₀).symm
  set Ix := ∫ y in ball x₀ δ, ‖x - y‖⁻¹ ∂volume.restrict s
  set Ix₀ := ∫ y in ball x₀ δ, ‖x₀ - y‖⁻¹ ∂volume.restrict s
  set Jx := ∫ y in (ball x₀ δ)ᶜ, ‖x - y‖⁻¹ ∂volume.restrict s
  set Jx₀ := ∫ y in (ball x₀ δ)ᶜ, ‖x₀ - y‖⁻¹ ∂volume.restrict s
  have hnear_x : 0 ≤ Ix ∧ Ix ≤ ε / 4 :=
    ⟨integral_nonneg fun _ ↦ by positivity,
      (setIntegral_inv_norm_sub_inter_ball_le hδ_pos hx_δ).trans hδ_near⟩
  have hnear_x₀ : 0 ≤ Ix₀ ∧ Ix₀ ≤ ε / 4 :=
    ⟨integral_nonneg fun _ ↦ by positivity,
      (setIntegral_inv_norm_sub_inter_ball_le hδ_pos
        (by rw [dist_self]; exact half_pos hδ_pos)).trans hδ_near⟩
  have hfar : |Jx - Jx₀| < ε / 4 := by
    rw [← integral_sub hint_x.integrableOn hint_x₀.integrableOn, ← Real.norm_eq_abs]
    calc ‖∫ y in (ball x₀ δ)ᶜ, (‖x - y‖⁻¹ - ‖x₀ - y‖⁻¹) ∂volume.restrict s‖
        ≤ ∫ y in (ball x₀ δ)ᶜ, ‖‖x - y‖⁻¹ - ‖x₀ - y‖⁻¹‖ ∂volume.restrict s :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in (ball x₀ δ)ᶜ, (2 / δ ^ 2 * ‖x - x₀‖) ∂volume.restrict s := by
          refine integral_mono_ae (hint_x.sub hint_x₀).integrableOn.norm (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
          rw [Real.norm_eq_abs]; exact abs_inv_norm_sub_far_le hδ_pos hx_δ hy
      _ = ((volume.restrict s).real (ball x₀ δ)ᶜ) * (2 / δ ^ 2 * ‖x - x₀‖) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (volume.real s + 1) * (2 / δ ^ 2 * ‖x - x₀‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (volume.restrict s).real (ball x₀ δ)ᶜ ≤ volume.real s := by
            calc (volume.restrict s).real (ball x₀ δ)ᶜ
                ≤ (volume.restrict s).real univ := measureReal_mono (subset_univ _)
              _ = volume.real s := by rw [measureReal_def, Measure.restrict_apply_univ]; rfl
          linarith
      _ = M * dist x x₀ := by rw [dist_eq_norm]; dsimp only [M]; ring
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hx_M hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq, newtonianPotential_def, newtonianPotential_def, hsplit_x, hsplit_x₀]
  obtain ⟨hfar1, hfar2⟩ := abs_lt.mp hfar
  rw [abs_lt]
  exact ⟨by linarith [hnear_x.1, hnear_x.2, hnear_x₀.1, hnear_x₀.2],
    by linarith [hnear_x.1, hnear_x.2, hnear_x₀.1, hnear_x₀.2]⟩

end NewtonianContinuity

/-! ### 2. Continuity of Model-Ball Curves and the Ground-State Energy Curve (under standard Lean
  axioms) -/

section GroundStateContinuity

/-- Global continuity of `m ↦ ballRadiusOfVolume m` on `ℝ`. -/
theorem continuous_ballRadiusOfVolume : Continuous ballRadiusOfVolume := by
  rw [funext ballRadiusOfVolume_def]
  exact (((continuous_const.mul (continuous_id.max continuous_const)).div_const _).rpow_const
    fun _ ↦ Or.inr (by norm_num))

/-- Global continuity of `m ↦ ballPerimeterOfVolume m` on `ℝ`. -/
theorem continuous_ballPerimeterOfVolume : Continuous ballPerimeterOfVolume := by
  rw [funext ballPerimeterOfVolume_def]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))

/-- Global continuity of `m ↦ ballCoulombOfVolume m` on `ℝ`. -/
theorem continuous_ballCoulombOfVolume : Continuous ballCoulombOfVolume := by
  rw [funext ballCoulombOfVolume_def]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))

/-- Global continuity of `m ↦ ballLiquidDropOfVolume m` on `ℝ`. -/
theorem continuous_ballLiquidDropOfVolume : Continuous ballLiquidDropOfVolume := by
  rw [funext ballLiquidDropOfVolume_def]
  exact continuous_ballPerimeterOfVolume.add continuous_ballCoulombOfVolume

/-- Global monotonicity of `m ↦ ballRadiusOfVolume m` on `ℝ`. -/
theorem monotone_ballRadiusOfVolume : Monotone ballRadiusOfVolume := fun _ _ hab ↦ by
  rw [ballRadiusOfVolume_def, ballRadiusOfVolume_def]; gcongr

/-- **Upper `(V₂ / V₁) ^ (5 / 3)` Scaling Bound on the Ground-State Curve**: for all
`0 < V₁ ≤ V₂`, `liquidDropGroundState V₂ ≤ (V₂ / V₁) ^ (5 / 3 : ℝ) * liquidDropGroundState V₁`. -/
theorem liquidDropGroundState_le_rpow_five_thirds_mul
    {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hle : V₁ ≤ V₂) :
    liquidDropGroundState V₂ ≤ (V₂ / V₁) ^ (5 / 3 : ℝ) * liquidDropGroundState V₁ := by
  have hV₂ : 0 < V₂ := hV₁.trans_le hle
  let r : ℝ := (V₂ / V₁) ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hV₂ hV₁) _
  have hr_ge : 1 ≤ r := by
    simpa using Real.rpow_le_rpow zero_le_one ((one_le_div hV₁).mpr hle) (by norm_num)
  have hr3 : r ^ 3 = V₂ / V₁ := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr5 : r ^ 5 = (V₂ / V₁) ^ (5 / 3 : ℝ) := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr25 : r ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ hr_ge (by norm_num)
  have hc0 : ENNReal.ofReal (r ^ 5) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h_div : liquidDropGroundStateENNReal V₂ / ENNReal.ofReal (r ^ 5) ≤
      liquidDropGroundStateENNReal V₁ := by
    refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have hv' : volume (r • Ω) = ENNReal.ofReal V₂ := by
      rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr_pos.le,
        finrank_euclideanSpace, Fintype.card_fin, hv, ← ENNReal.ofReal_mul (by positivity),
        hr3, div_mul_cancel₀ _ hV₁.ne']
    refine (iInf_le_of_le (r • Ω)
      (iInf_le_of_le (measurableSet_smul_of_pos hr_pos hΩ) (iInf_le _ hv'))).trans ?_
    rw [liquidDropEnergy_smul hr_pos, finrank_euclideanSpace, Fintype.card_fin,
      liquidDropEnergy_def, mul_add]
    gcongr
  have hENN : liquidDropGroundStateENNReal V₂ ≤
      ENNReal.ofReal (r ^ 5) * liquidDropGroundStateENNReal V₁ := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mp h_div
  have hfin_rhs : ENNReal.ofReal (r ^ 5) * liquidDropGroundStateENNReal V₁ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (liquidDropGroundStateENNReal_ne_top V₁)
  rw [← hr5, liquidDropGroundState_def, liquidDropGroundState_def]
  exact (ENNReal.toReal_mono hfin_rhs hENN).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

/-- **Continuity of the Liquid-Drop Ground-State Energy Curve**: the function
`V ↦ liquidDropGroundState V` is globally continuous on `ℝ`. -/
theorem continuous_liquidDropGroundState : Continuous liquidDropGroundState := by
  rw [continuous_iff_continuousAt]; intro V₀
  rcases lt_trichotomy V₀ 0 with hneg | rfl | hpos
  · have hev : liquidDropGroundState =ᶠ[𝓝 V₀] 0 := by
      filter_upwards [Iio_mem_nhds hneg] with V hV using liquidDropGroundState_of_nonpos hV.le
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  · rw [ContinuousAt, liquidDropGroundState_of_nonpos le_rfl]
    have hball0 : Tendsto ballLiquidDropOfVolume (𝓝 0) (𝓝 0) := by
      have h0 := continuous_ballLiquidDropOfVolume.continuousAt (x := 0)
      rwa [ContinuousAt, ballLiquidDropOfVolume_of_nonpos le_rfl] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hball0
      (fun V ↦ by rw [liquidDropGroundState_def]; exact ENNReal.toReal_nonneg)
      liquidDropGroundState_le_ballLiquidDropOfVolume
  · rw [continuousAt_iff_continuous_left_right]
    have hc : Continuous fun V : ℝ ↦
        max (V / V₀) 0 ^ (5 / 3 : ℝ) * liquidDropGroundState V₀ :=
      (((continuous_id.div_const V₀).max continuous_const).rpow_const
        fun _ ↦ Or.inr (by norm_num)).mul continuous_const
    have hc_lim : Tendsto (fun V : ℝ ↦
        max (V / V₀) 0 ^ (5 / 3 : ℝ) * liquidDropGroundState V₀)
        (𝓝 V₀) (𝓝 (liquidDropGroundState V₀)) := by
      have h0 : ContinuousAt (fun V : ℝ ↦
          max (V / V₀) 0 ^ (5 / 3 : ℝ) * liquidDropGroundState V₀) V₀ := hc.continuousAt
      rwa [ContinuousAt, div_self hpos.ne', max_eq_left zero_le_one, Real.one_rpow, one_mul] at h0
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt]
      have hlow : Tendsto (fun V : ℝ ↦ (V / V₀) ^ (5 / 3 : ℝ) * liquidDropGroundState V₀)
          (𝓝[≤] V₀) (𝓝 (liquidDropGroundState V₀)) := by
        refine (hc_lim.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with V (hV : 0 < V)
        rw [max_eq_left (div_pos hV hpos).le]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos), self_mem_nhdsWithin]
          with V (hV0 : 0 < V) (hVV0 : V ≤ V₀)
        have h53 := liquidDropGroundState_le_rpow_five_thirds_mul hV0 hVV0
        have hinv : (V / V₀) ^ (5 / 3 : ℝ) * (V₀ / V) ^ (5 / 3 : ℝ) = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            div_mul_div_cancel₀ hpos.ne', div_self hV0.ne', Real.one_rpow]
        calc (V / V₀) ^ (5 / 3 : ℝ) * liquidDropGroundState V₀
            ≤ (V / V₀) ^ (5 / 3 : ℝ) * ((V₀ / V) ^ (5 / 3 : ℝ) * liquidDropGroundState V) :=
              mul_le_mul_of_nonneg_left h53 (by positivity)
          _ = liquidDropGroundState V := by rw [← mul_assoc, hinv, one_mul]
      · filter_upwards [self_mem_nhdsWithin] with V hV using monotone_liquidDropGroundState hV
    · rw [ContinuousWithinAt]
      have hhigh : Tendsto (fun V : ℝ ↦ (V / V₀) ^ (5 / 3 : ℝ) * liquidDropGroundState V₀)
          (𝓝[≥] V₀) (𝓝 (liquidDropGroundState V₀)) := by
        refine (hc_lim.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with V (hV : 0 < V)
        rw [max_eq_left (div_pos hV hpos).le]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with V hV using monotone_liquidDropGroundState hV
      · filter_upwards [self_mem_nhdsWithin] with V hV
        exact liquidDropGroundState_le_rpow_five_thirds_mul hpos hV

end GroundStateContinuity

/-! ### 3. Spherical Optimality Threshold and Dilation Virial Equipartition (under standard Lean
  axioms) -/

section SphericalOptimalityThreshold

/-- **Spherical Optimality Threshold** `V_B`: the supremum of all `V₀ ≥ 0` such that Euclidean
balls attain the three-dimensional liquid-drop ground-state energy `liquidDropGroundState V`
throughout `Set.Ioc 0 V₀`. -/
def sphericalOptimalityThreshold : ℝ :=
  sSup {V₀ : ℝ | 0 ≤ V₀ ∧ ∀ V ∈ Set.Ioc 0 V₀, liquidDropGroundState V = ballLiquidDropOfVolume V}

theorem sphericalOptimalityThreshold_def :
    sphericalOptimalityThreshold =
      sSup {V₀ : ℝ | 0 ≤ V₀ ∧
        ∀ V ∈ Set.Ioc 0 V₀, liquidDropGroundState V = ballLiquidDropOfVolume V} := by rfl

private lemma zero_mem_sphericalOptimalitySet :
    (0 : ℝ) ∈ {V₀ : ℝ | 0 ≤ V₀ ∧
      ∀ V ∈ Set.Ioc 0 V₀, liquidDropGroundState V = ballLiquidDropOfVolume V} :=
  ⟨le_rfl, fun _ hV ↦ False.elim (lt_irrefl (0 : ℝ) (hV.1.trans_le hV.2))⟩

private lemma bddAbove_sphericalOptimalitySet :
    BddAbove {V₀ : ℝ | 0 ≤ V₀ ∧
      ∀ V ∈ Set.Ioc 0 V₀, liquidDropGroundState V = ballLiquidDropOfVolume V} := by
  refine ⟨ballFissionMass, fun V₀ hV₀ ↦ ?_⟩
  by_contra! hgt
  exact (liquidDropGroundState_lt_ballLiquidDropOfVolume_of_gt hgt).ne
    (hV₀.2 V₀ ⟨ballFissionMass_pos.trans hgt, le_rfl⟩)

/-- Any `V₀ ≥ 0` on whose interval `(0, V₀]` balls attain the liquid-drop ground-state energy
satisfies `V₀ ≤ sphericalOptimalityThreshold`. -/
theorem le_sphericalOptimalityThreshold {V₀ : ℝ} (hV₀ : 0 ≤ V₀)
    (h : ∀ V ∈ Set.Ioc 0 V₀, liquidDropGroundState V = ballLiquidDropOfVolume V) :
    V₀ ≤ sphericalOptimalityThreshold := by
  rw [sphericalOptimalityThreshold_def]
  exact le_csSup bddAbove_sphericalOptimalitySet ⟨hV₀, h⟩

/-- Nonnegativity `0 ≤ sphericalOptimalityThreshold`. -/
theorem sphericalOptimalityThreshold_nonneg : 0 ≤ sphericalOptimalityThreshold :=
  le_sphericalOptimalityThreshold le_rfl zero_mem_sphericalOptimalitySet.2

/-- Upper bound `sphericalOptimalityThreshold ≤ ballFissionMass`. -/
theorem sphericalOptimalityThreshold_le_ballFissionMass :
    sphericalOptimalityThreshold ≤ ballFissionMass := by
  rw [sphericalOptimalityThreshold_def]
  refine csSup_le ⟨0, zero_mem_sphericalOptimalitySet⟩ fun V₀ hV₀ ↦ ?_
  by_contra! hgt
  exact (liquidDropGroundState_lt_ballLiquidDropOfVolume_of_gt hgt).ne
    (hV₀.2 V₀ ⟨ballFissionMass_pos.trans hgt, le_rfl⟩)

/-- For every `V ≤ sphericalOptimalityThreshold` (including `V = sphericalOptimalityThreshold` by
continuity of `liquidDropGroundState` and `ballLiquidDropOfVolume`), the liquid-drop ground-state
energy equals the single-ball energy `ballLiquidDropOfVolume V`. -/
theorem liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le
    {V : ℝ} (hV : V ≤ sphericalOptimalityThreshold) :
    liquidDropGroundState V = ballLiquidDropOfVolume V := by
  have hlt_case : ∀ x < sphericalOptimalityThreshold,
      liquidDropGroundState x = ballLiquidDropOfVolume x := fun x hx ↦ by
    rcases le_or_gt x 0 with hx0 | hxpos
    · rw [liquidDropGroundState_of_nonpos hx0, ballLiquidDropOfVolume_of_nonpos hx0]
    · rw [sphericalOptimalityThreshold_def] at hx
      obtain ⟨V₀, hV₀, hxV₀⟩ :=
        (lt_csSup_iff bddAbove_sphericalOptimalitySet ⟨0, zero_mem_sphericalOptimalitySet⟩).mp hx
      exact hV₀.2 x ⟨hxpos, hxV₀.le⟩
  rcases lt_or_eq_of_le hV with hlt | rfl
  · exact hlt_case V hlt
  · have h1 : Tendsto liquidDropGroundState (𝓝[<] sphericalOptimalityThreshold)
        (𝓝 (liquidDropGroundState sphericalOptimalityThreshold)) :=
      continuous_liquidDropGroundState.continuousWithinAt
    have h2 : Tendsto ballLiquidDropOfVolume (𝓝[<] sphericalOptimalityThreshold)
        (𝓝 (ballLiquidDropOfVolume sphericalOptimalityThreshold)) :=
      continuous_ballLiquidDropOfVolume.continuousWithinAt
    have hev : liquidDropGroundState =ᶠ[𝓝[<] sphericalOptimalityThreshold]
        ballLiquidDropOfVolume := by
      filter_upwards [self_mem_nhdsWithin] with x hx using hlt_case x hx
    exact tendsto_nhds_unique (h1.congr' hev) h2

/-- Every open ball `Metric.ball c (ballRadiusOfVolume V)` with `V ≤ sphericalOptimalityThreshold`
is a liquid-drop minimizer at volume `V`. -/
theorem isLiquidDropMinimizer_ball_of_le_sphericalOptimalityThreshold
    {V : ℝ} (hV : V ≤ sphericalOptimalityThreshold) (c : EuclideanSpace ℝ (Fin 3)) :
    IsLiquidDropMinimizer V (Metric.ball c (ballRadiusOfVolume V)) := by
  rw [isLiquidDropMinimizer_iff]
  refine ⟨measurableSet_ball, volume_ball_ballRadiusOfVolume c V, ?_⟩
  rw [liquidDropEnergy_ball_ballRadiusOfVolume, ← ofReal_liquidDropGroundState,
    liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le hV]

/-- Every closed ball `Metric.closedBall c (ballRadiusOfVolume V)` with
`V ≤ sphericalOptimalityThreshold` is a liquid-drop minimizer at volume `V`. -/
theorem isLiquidDropMinimizer_closedBall_of_le_sphericalOptimalityThreshold
    {V : ℝ} (hV : V ≤ sphericalOptimalityThreshold) (c : EuclideanSpace ℝ (Fin 3)) :
    IsLiquidDropMinimizer V (Metric.closedBall c (ballRadiusOfVolume V)) := by
  rw [isLiquidDropMinimizer_iff]
  refine ⟨measurableSet_closedBall, volume_closedBall_ballRadiusOfVolume c V, ?_⟩
  rw [liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c _),
    liquidDropEnergy_ball_ballRadiusOfVolume, ← ofReal_liquidDropGroundState,
    liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le hV]

/-- Under `LiquidDropConjecture`, the spherical optimality threshold equals `ballFissionMass`. -/
theorem LiquidDropConjecture.sphericalOptimalityThreshold_eq_ballFissionMass
    (h : LiquidDropConjecture) :
    sphericalOptimalityThreshold = ballFissionMass :=
  le_antisymm sphericalOptimalityThreshold_le_ballFissionMass
    (le_sphericalOptimalityThreshold ballFissionMass_pos.le fun _ hV ↦
      h.liquidDropGroundState_eq_ballLiquidDropOfVolume hV.1.le hV.2)

private lemma coulomb_and_perimeter_eq_ball_of_lt_sphericalOptimalityThreshold
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsLiquidDropMinimizer V Ω) (hV : V ∈ Set.Ioo 0 sphericalOptimalityThreshold) :
    (perimeter volume ⊤ Ω).toReal = ballPerimeterOfVolume V ∧
      coulombEnergyReal Ω = ballCoulombOfVolume V := by
  obtain ⟨hV₀, hV₁⟩ := hV
  obtain ⟨hmeas, hvol, hEfin, hEreal⟩ := (isLiquidDropMinimizer_iff_real).mp hΩ
  have hfin : volume Ω ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
  have hPfin : perimeter volume ⊤ Ω ≠ ⊤ := fun htop ↦
    hEfin (by rw [liquidDropEnergy_def, htop, top_add])
  have hDfin : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hmeas.nullMeasurableSet hfin
  have hv_real : volume.real Ω = V := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hV₀.le]
  set P := (perimeter volume ⊤ Ω).toReal
  set D := coulombEnergyReal Ω
  set P₀ := ballPerimeterOfVolume V
  set D₀ := ballCoulombOfVolume V
  have hsum : P + D = P₀ + D₀ := by
    rw [← liquidDropEnergyReal_eq_add hPfin hDfin, hEreal,
      liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le hV₁.le, ballLiquidDropOfVolume_def]
  have hD_le : D ≤ D₀ := by
    dsimp only [D, D₀]; rw [← hv_real]
    exact coulombEnergyReal_le_ballCoulombOfVolume hmeas.nullMeasurableSet hfin
  let r : ℝ := (sphericalOptimalityThreshold / V) ^ (1 / 3 : ℝ)
  have hVB_pos : 0 < sphericalOptimalityThreshold := hV₀.trans hV₁
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hVB_pos hV₀) _
  have hr3 : r ^ 3 = sphericalOptimalityThreshold / V := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr3_gt : 1 < r ^ 3 := hr3 ▸ (one_lt_div hV₀).mpr hV₁
  have hr3V : r ^ 3 * V = sphericalOptimalityThreshold := by
    rw [hr3, div_mul_cancel₀ _ hV₀.ne']
  have hv_smul : volume (r • Ω) = ENNReal.ofReal sphericalOptimalityThreshold := by
    rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr_pos.le,
      finrank_euclideanSpace, Fintype.card_fin, hvol, ← ENNReal.ofReal_mul (by positivity), hr3V]
  have hsmul_Efin : liquidDropEnergy (r • Ω) ≠ ⊤ := by
    rw [liquidDropEnergy_smul hr_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPfin,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin⟩
  have hcomp_enn : liquidDropGroundStateENNReal sphericalOptimalityThreshold ≤
      liquidDropEnergy (r • Ω) := by
    rw [liquidDropGroundStateENNReal_def]
    exact iInf_le_of_le (r • Ω)
      (iInf_le_of_le (measurableSet_smul_of_pos hr_pos hmeas) (iInf_le _ hv_smul))
  have hcomp : ballLiquidDropOfVolume sphericalOptimalityThreshold ≤ r ^ 2 * P + r ^ 5 * D := by
    rw [← liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le le_rfl, liquidDropGroundState_def]
    have hle := ENNReal.toReal_mono hsmul_Efin hcomp_enn
    rwa [← liquidDropEnergyReal_def, liquidDropEnergyReal_smul hr_pos hPfin hDfin,
      finrank_euclideanSpace, Fintype.card_fin] at hle
  have hP₀_scale : ballPerimeterOfVolume sphericalOptimalityThreshold = r ^ 2 * P₀ := by
    rw [← hr3V, ballPerimeterOfVolume_def, max_eq_left (by positivity),
      Real.mul_rpow (by positivity) hV₀.le]
    have hr2 : (r ^ 3) ^ (2 / 3 : ℝ) = r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast]; norm_num
    rw [hr2]; dsimp only [P₀]; rw [ballPerimeterOfVolume_def, max_eq_left hV₀.le]; ring
  have hD₀_scale : ballCoulombOfVolume sphericalOptimalityThreshold = r ^ 5 * D₀ := by
    rw [← hr3V, ballCoulombOfVolume_def, max_eq_left (by positivity),
      Real.mul_rpow (by positivity) hV₀.le]
    have hr5 : (r ^ 3) ^ (5 / 3 : ℝ) = r ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast]; norm_num
    rw [hr5]; dsimp only [D₀]; rw [ballCoulombOfVolume_def, max_eq_left hV₀.le]; ring
  rw [ballLiquidDropOfVolume_def, hP₀_scale, hD₀_scale] at hcomp
  have hfact : 0 ≤ r ^ 2 * (1 - r ^ 3) * (D₀ - D) := by
    have : r ^ 2 * (1 - r ^ 3) * (D₀ - D) =
        (r ^ 2 * P + r ^ 5 * D) - (r ^ 2 * P₀ + r ^ 5 * D₀) := by
      have hP_sub : P - P₀ = D₀ - D := by linarith
      calc r ^ 2 * (1 - r ^ 3) * (D₀ - D)
          = r ^ 2 * (P - P₀) + r ^ 5 * (D - D₀) := by rw [hP_sub]; ring
        _ = (r ^ 2 * P + r ^ 5 * D) - (r ^ 2 * P₀ + r ^ 5 * D₀) := by ring
    linarith
  have hD₀_le : D₀ ≤ D := by
    by_contra! hlt
    have hneg : r ^ 2 * (1 - r ^ 3) * (D₀ - D) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by linarith)
    linarith
  have hDeq : D = D₀ := le_antisymm hD_le hD₀_le
  exact ⟨by linarith, hDeq⟩

/-- **Dilation Virial Equality for Perimeter (`ℝ`) (under standard Lean axioms)**: every liquid-drop
  minimizer `Ω` at
volume `V ∈ Set.Ioo 0 sphericalOptimalityThreshold` has perimeter `ballPerimeterOfVolume V`. -/
theorem IsLiquidDropMinimizer.perimeter_toReal_eq_ballPerimeterOfVolume
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsLiquidDropMinimizer V Ω) (hV : V ∈ Set.Ioo 0 sphericalOptimalityThreshold) :
    (perimeter volume ⊤ Ω).toReal = ballPerimeterOfVolume V :=
  (coulomb_and_perimeter_eq_ball_of_lt_sphericalOptimalityThreshold hΩ hV).1

/-- **Dilation Virial Equality for Perimeter (`ℝ≥0∞`) (under standard Lean axioms)** on
`Set.Ioo 0 sphericalOptimalityThreshold`. -/
theorem IsLiquidDropMinimizer.perimeter_eq_ballPerimeterOfVolume
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsLiquidDropMinimizer V Ω) (hV : V ∈ Set.Ioo 0 sphericalOptimalityThreshold) :
    perimeter volume ⊤ Ω = ENNReal.ofReal (ballPerimeterOfVolume V) := by
  have hPfin : perimeter volume ⊤ Ω ≠ ⊤ := fun htop ↦
    ((isLiquidDropMinimizer_iff_real).mp hΩ).2.2.1 (by rw [liquidDropEnergy_def, htop, top_add])
  rw [← IsLiquidDropMinimizer.perimeter_toReal_eq_ballPerimeterOfVolume hΩ hV,
    ENNReal.ofReal_toReal hPfin]

/-- **Dilation Virial Equality for Coulomb Energy (`ℝ`) (under standard Lean axioms)** on
`Set.Ioo 0 sphericalOptimalityThreshold`. -/
theorem IsLiquidDropMinimizer.coulombEnergyReal_eq_ballCoulombOfVolume
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsLiquidDropMinimizer V Ω) (hV : V ∈ Set.Ioo 0 sphericalOptimalityThreshold) :
    coulombEnergyReal Ω = ballCoulombOfVolume V :=
  (coulomb_and_perimeter_eq_ball_of_lt_sphericalOptimalityThreshold hΩ hV).2

/-- **Dilation Virial Equality for Coulomb Energy (`ℝ≥0∞`) (under standard Lean axioms)** on
`Set.Ioo 0 sphericalOptimalityThreshold`. -/
theorem IsLiquidDropMinimizer.coulombEnergy_eq_ballCoulombOfVolume
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsLiquidDropMinimizer V Ω) (hV : V ∈ Set.Ioo 0 sphericalOptimalityThreshold) :
    coulombEnergy Ω = ENNReal.ofReal (ballCoulombOfVolume V) := by
  obtain ⟨hmeas, hvol, _⟩ := (isLiquidDropMinimizer_iff).mp hΩ
  have hDfin := coulombEnergy_ne_top hmeas.nullMeasurableSet (hvol ▸ ENNReal.ofReal_ne_top)
  rw [← IsLiquidDropMinimizer.coulombEnergyReal_eq_ballCoulombOfVolume hΩ hV,
    ofReal_coulombEnergyReal hDfin]

end SphericalOptimalityThreshold

/-! ### 4. Smooth-Domain Rigidity, Base Case `V = 0`, and Super-Fission Sharpness (under standard
  Lean axioms) -/

section StandardLeanAxiomsSharpness

/-- **Rigidity of Compact Smooth-Boundary Domains up to Null Sets**: two compact smooth-boundary
domains `Ω₁, Ω₂ ⊆ ℝⁿ` that coincide Lebesgue almost everywhere are literally equal as sets. -/
theorem IsCompactSmoothDomain.eq_of_ae_eq {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂)
    (hae : Ω₁ =ᵐ[volume] Ω₂) : Ω₁ = Ω₂ := by
  have hsub : ∀ {A B : Set (EuclideanSpace ℝ (Fin n))},
      IsCompactSmoothDomain A → IsCompactSmoothDomain B → A =ᵐ[volume] B → A ⊆ B := by
    intro A B hA hB hAB
    have hint_sub : interior A ⊆ B := fun x hx ↦ by
      by_contra hxB
      have hopen : IsOpen (interior A \ B) := isOpen_interior.sdiff hB.isClosed
      have hpos : 0 < volume (interior A \ B) := hopen.measure_pos volume ⟨x, hx, hxB⟩
      have hzero : volume (A \ B) = 0 := MeasureTheory.ae_subset.mp (hAB.mono fun _ hxy ↦ hxy.mp)
      have hmono : interior A \ B ⊆ A \ B := fun y hy ↦ ⟨interior_subset hy.1, hy.2⟩
      exact (hpos.trans_le (measure_mono hmono)).ne' hzero
    calc A = closure (interior A) := hA.closure_interior.symm
      _ ⊆ closure B := closure_mono hint_sub
      _ = B := hB.isClosed.closure_eq
  exact Subset.antisymm (hsub h₁ h₂ hae) (hsub h₂ h₁ hae.symm)

/-- Any Borel-measurable set `Ω ⊆ ℝ³` of finite volume achieving
`liquidDropEnergy Ω = specificBindingEnergyENNReal * volume Ω` is a liquid-drop minimizer at its
own volume `volume.real Ω`. -/
theorem isLiquidDropMinimizer_of_liquidDropEnergy_eq_specificBindingEnergyENNReal_mul
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (heq : liquidDropEnergy Ω = specificBindingEnergyENNReal * volume Ω) :
    IsLiquidDropMinimizer (volume.real Ω) Ω := by
  rw [isLiquidDropMinimizer_iff]
  have hv : volume Ω = ENNReal.ofReal (volume.real Ω) := (ofReal_measureReal hfin).symm
  refine ⟨hΩ, hv, le_antisymm ?_ ?_⟩
  · rw [liquidDropGroundStateENNReal_def, le_iInf_iff]
    intro Ω'; rw [le_iInf_iff]; intro hΩ'; rw [le_iInf_iff]; intro hv'
    rw [heq, hv, ← hv']
    exact specificBindingEnergyENNReal_mul_volume_le hΩ' (hv' ▸ ENNReal.ofReal_ne_top)
  · rw [liquidDropGroundStateENNReal_def]
    exact iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le _ hv))

/-- Exact symmetric-difference volume between concentric balls of volumes `V₁, V₂ ≥ 0`:
`volume (ball c (ballRadiusOfVolume V₁) ∆ ball c (ballRadiusOfVolume V₂)) =
  ENNReal.ofReal |V₁ - V₂|`. -/
theorem volume_symmDiff_ball_ballRadiusOfVolume
    (c : EuclideanSpace ℝ (Fin 3)) {V₁ V₂ : ℝ} (h₁ : 0 ≤ V₁) (h₂ : 0 ≤ V₂) :
    volume (Metric.ball c (ballRadiusOfVolume V₁) ∆ Metric.ball c (ballRadiusOfVolume V₂)) =
      ENNReal.ofReal |V₁ - V₂| := by
  have hle_case : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      volume (Metric.ball c (ballRadiusOfVolume a) ∆ Metric.ball c (ballRadiusOfVolume b)) =
        ENNReal.ofReal (b - a) := fun {a b} ha hab ↦ by
    have hsub : Metric.ball c (ballRadiusOfVolume a) ⊆ Metric.ball c (ballRadiusOfVolume b) :=
      ball_subset_ball (monotone_ballRadiusOfVolume hab)
    rw [symmDiff_of_le hsub,
      measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
      volume_ball_ballRadiusOfVolume, volume_ball_ballRadiusOfVolume, ENNReal.ofReal_sub _ ha]
  rcases le_total V₁ V₂ with h12 | h21
  · rw [hle_case h₁ h12, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
  · rw [symmDiff_comm, hle_case h₂ h21, abs_of_nonneg (sub_nonneg.mpr h21)]

/-- Translation invariance of `PaperLib.LiquidDrop.IsLiquidDropMinimizer`. -/
theorem IsLiquidDropMinimizer.image_add_left {V : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsLiquidDropMinimizer V Ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IsLiquidDropMinimizer V ((x + ·) '' Ω) := by
  obtain ⟨hm, hv, hE⟩ := (isLiquidDropMinimizer_iff).mp hΩ
  rw [isLiquidDropMinimizer_iff, liquidDropEnergy_image_add_left, Set.image_add_left]
  exact ⟨hm.preimage (measurable_const_add (-x)),
    (measure_preimage_add volume (-x) Ω).trans hv, hE⟩

/-- **Base Case (under standard Lean axioms) at `V = 0` for Smooth Regularity**: every liquid-drop
  minimizer `Ω` at
volume `0` admits the compact smooth-boundary representative `Ω_reg = ∅` with `Ω =ᵐ[volume] ∅`,
`IsLiquidDropMinimizer 0 ∅`, and equal perimeter and Coulomb energy. -/
theorem exists_compactSmoothDomain_of_isLiquidDropMinimizer_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsLiquidDropMinimizer 0 Ω) :
    ∃ Ω_reg : Set (EuclideanSpace ℝ (Fin 3)),
      Ω_reg = ∅ ∧ IsCompactSmoothDomain Ω_reg ∧ Ω =ᵐ[volume] Ω_reg ∧
        IsLiquidDropMinimizer 0 Ω_reg ∧
        perimeter volume ⊤ Ω_reg = perimeter volume ⊤ Ω ∧
        coulombEnergy Ω_reg = coulombEnergy Ω := by
  have hae : Ω =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (isLiquidDropMinimizer_zero_iff.mp hΩ).2
  exact ⟨∅, rfl, isCompactSmoothDomain_empty, hae, isLiquidDropMinimizer_zero_empty,
    perimeter_congr_ae (ae_restrict_of_ae hae.symm), coulombEnergy_congr_ae hae.symm⟩

/-- **Sharpness of `0 < V` for Nonemptiness of Smooth Minimizers**: at `V = 0`, no nonempty compact
smooth-boundary domain in `ℝ³` can be a liquid-drop minimizer. -/
theorem not_exists_nonempty_compactSmoothDomain_isLiquidDropMinimizer_zero :
    ¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ IsLiquidDropMinimizer 0 Ω := by
  rintro ⟨Ω, hne, hsm, hmin⟩
  obtain ⟨_, hvol, _⟩ := (isLiquidDropMinimizer_iff).mp hmin
  rw [ENNReal.ofReal_zero] at hvol
  have hpos : 0 < volume (interior Ω) :=
    isOpen_interior.measure_pos volume (hsm.nonempty_interior_iff.mpr hne)
  exact (hpos.trans_le (measure_mono interior_subset)).ne' hvol

/-- **Super-Fission Smooth-Domain Sharpness Counterexample (under standard Lean axioms)**: for every
  volume
`V > ballFissionMass`, there exist two disjoint closed balls of volume `V / 2` whose union `Ω` is a
nonempty `IsCompactSmoothDomain` of volume `V` with
`liquidDropEnergyReal Ω < ballLiquidDropOfVolume V`. -/
theorem exists_disjoint_closedBalls_liquidDropEnergyReal_lt_ball_of_gt
    {V : ℝ} (hV : ballFissionMass < V) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      (∃ c₁ c₂ : EuclideanSpace ℝ (Fin 3),
        Disjoint (Metric.closedBall c₁ (ballRadiusOfVolume (V / 2)))
          (Metric.closedBall c₂ (ballRadiusOfVolume (V / 2))) ∧
        Ω = Metric.closedBall c₁ (ballRadiusOfVolume (V / 2)) ∪
          Metric.closedBall c₂ (ballRadiusOfVolume (V / 2))) ∧
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ volume Ω = ENNReal.ofReal V ∧
      liquidDropEnergyReal Ω < ballLiquidDropOfVolume V := by
  have hV_pos : 0 < V := ballFissionMass_pos.trans hV
  have hlt_half : 2 * ballLiquidDropOfVolume (V / 2) < ballLiquidDropOfVolume V :=
    (two_mul_half_lt_ballLiquidDropOfVolume_iff hV_pos).mpr hV
  set gap := ballLiquidDropOfVolume V - 2 * ballLiquidDropOfVolume (V / 2)
  have hgap : 0 < gap := sub_pos.mpr hlt_half
  set r := ballRadiusOfVolume (V / 2)
  have hr : 0 < r := ballRadiusOfVolume_pos (half_pos hV_pos)
  let L : ℝ := V ^ 2 / (2 * gap) + 1
  have hL : 0 < L := by positivity
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₂ : EuclideanSpace ℝ (Fin 3) := (2 * r + L) • e₀
  have hc₂_norm : ‖c₂‖ = 2 * r + L := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let K₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 r
  let K₂ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall c₂ r
  have hdist : ∀ x ∈ K₁, ∀ y ∈ K₂, L ≤ dist x y := fun x hx y hy ↦ by
    have hx' : ‖x‖ ≤ r := by rwa [mem_closedBall, dist_zero_right] at hx
    have hy' : ‖y - c₂‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
    have htri : ‖c₂‖ ≤ ‖y - c₂‖ + ‖x - y‖ + ‖x‖ := by
      calc ‖c₂‖ = ‖(c₂ - y) + (y - x) + x‖ := by congr 1; abel
        _ ≤ ‖(c₂ - y) + (y - x)‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖c₂ - y‖ + ‖y - x‖ + ‖x‖ := by gcongr; exact norm_add_le _ _
        _ = ‖y - c₂‖ + ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev c₂ y, norm_sub_rev y x]
    rw [dist_eq_norm]; linarith
  have hdisj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := hdist x hx1 x hx2; rw [dist_self] at this; linarith
  have hdisj_cl : Disjoint (closure K₁) (closure K₂) := by
    rwa [isClosed_closedBall.closure_eq, isClosed_closedBall.closure_eq]
  have hsm : IsCompactSmoothDomain (K₁ ∪ K₂) :=
    (isCompactSmoothDomain_closedBall 0 hr).union_of_disjoint
      (isCompactSmoothDomain_closedBall c₂ hr) hdisj
  have hvol_union : volume (K₁ ∪ K₂) = ENNReal.ofReal V := by
    rw [measure_union hdisj measurableSet_closedBall, volume_closedBall_ballRadiusOfVolume,
      volume_closedBall_ballRadiusOfVolume, ← ENNReal.ofReal_add (by positivity) (by positivity),
      add_halves]
  have hEK₁ : liquidDropEnergy K₁ = ENNReal.ofReal (ballLiquidDropOfVolume (V / 2)) := by
    rw [liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three 0 r),
      liquidDropEnergy_ball_ballRadiusOfVolume]
  have hEK₂ : liquidDropEnergy K₂ = ENNReal.ofReal (ballLiquidDropOfVolume (V / 2)) := by
    rw [liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c₂ r),
      liquidDropEnergy_ball_ballRadiusOfVolume]
  have hI_le : coulombInteraction K₁ K₂ ≤ ENNReal.ofReal (L⁻¹ * (V / 2) * (V / 2)) := by
    calc coulombInteraction K₁ K₂
        ≤ ENNReal.ofReal L⁻¹ * volume K₁ * volume K₂ := coulombInteraction_le_of_dist_ge hL hdist
      _ = ENNReal.ofReal (L⁻¹ * (V / 2) * (V / 2)) := by
          rw [volume_closedBall_ballRadiusOfVolume, volume_closedBall_ballRadiusOfVolume,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hb_nn : 0 ≤ ballLiquidDropOfVolume (V / 2) := ballLiquidDropOfVolume_nonneg (V / 2)
  have hE_le : liquidDropEnergy (K₁ ∪ K₂) ≤
      ENNReal.ofReal (2 * ballLiquidDropOfVolume (V / 2) + L⁻¹ * (V / 2) * (V / 2)) := by
    rw [liquidDropEnergy_union_of_disjoint_closure measurableSet_closedBall.nullMeasurableSet
      measurableSet_closedBall.nullMeasurableSet hdisj_cl, hEK₁, hEK₂]
    calc ENNReal.ofReal (ballLiquidDropOfVolume (V / 2)) +
          ENNReal.ofReal (ballLiquidDropOfVolume (V / 2)) + coulombInteraction K₁ K₂
        ≤ ENNReal.ofReal (ballLiquidDropOfVolume (V / 2)) +
            ENNReal.ofReal (ballLiquidDropOfVolume (V / 2)) +
            ENNReal.ofReal (L⁻¹ * (V / 2) * (V / 2)) := by gcongr
      _ = ENNReal.ofReal (2 * ballLiquidDropOfVolume (V / 2) + L⁻¹ * (V / 2) * (V / 2)) := by
          rw [← ENNReal.ofReal_add hb_nn hb_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hinter_lt : L⁻¹ * (V / 2) * (V / 2) < gap := by
    have hL_gt : V ^ 2 / (2 * gap) < L := by dsimp only [L]; linarith
    calc L⁻¹ * (V / 2) * (V / 2) = V ^ 2 / (4 * L) := by field_simp [hL.ne']; ring
      _ < V ^ 2 / (4 * (V ^ 2 / (2 * gap))) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      _ = gap / 2 := by field_simp [hV_pos.ne', hgap.ne']; ring
      _ < gap := half_lt_self hgap
  refine ⟨K₁ ∪ K₂, ⟨0, c₂, hdisj, rfl⟩, ⟨0, Or.inl (mem_closedBall_self hr.le)⟩, hsm,
    hvol_union, ?_⟩
  rw [liquidDropEnergyReal_def]
  calc (liquidDropEnergy (K₁ ∪ K₂)).toReal
      ≤ (ENNReal.ofReal (2 * ballLiquidDropOfVolume (V / 2) + L⁻¹ * (V / 2) * (V / 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le
    _ = 2 * ballLiquidDropOfVolume (V / 2) + L⁻¹ * (V / 2) * (V / 2) :=
        ENNReal.toReal_ofReal (by positivity)
    _ < ballLiquidDropOfVolume V := by dsimp only [gap] at hinter_lt; linarith

-- Positive-volume non-degenerate joint-hypothesis witness (under standard Lean axioms):
-- `V = ballFissionMass > 0` admits a liquid-drop minimizer `Ω ⊆ ℝ³` with `0 < volume Ω`.
example :
    ∃ (V : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      0 < V ∧ 0 < volume Ω ∧ IsLiquidDropMinimizer V Ω := by
  obtain ⟨Ω, hΩ⟩ :=
    exists_isLiquidDropMinimizer_of_le_ballFissionMass ballFissionMass_pos le_rfl
  have hvol : volume Ω = ENNReal.ofReal ballFissionMass := (isLiquidDropMinimizer_iff.mp hΩ).2.1
  exact ⟨ballFissionMass, Ω, ballFissionMass_pos,
    hvol ▸ ENNReal.ofReal_pos.mpr ballFissionMass_pos, hΩ⟩

-- Hypothesis sharpness for `uniform_quantitative_ball_stability_of_small_isoperimetric_deficit`
-- (under standard Lean axioms): dropping the small isoperimetric-deficit hypothesis fails at
-- `V = 5 < 10`, where two well-separated closed balls of volume `5 / 2` strictly beat the ball
-- energy and therefore violate the quadratic stability bound for every `c ≥ 0` and every `x ∈ ℝ³`.
example : ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
    MeasurableSet Ω ∧ volume Ω = ENNReal.ofReal (5 : ℝ) ∧
    ∀ c : ℝ, 0 ≤ c → ∀ x : EuclideanSpace ℝ (Fin 3),
      liquidDropEnergy Ω <
        ENNReal.ofReal (ballLiquidDropOfVolume 5 +
          c * (5 : ℝ) ^ (2 / 3 : ℝ) *
            (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume 5)) / 5) ^ 2) := by
  have hgt : ballFissionMass < (5 : ℝ) := lt_trans ballFissionMass_lt_four (by norm_num)
  obtain ⟨Ω, ⟨c₁, c₂, hdisj, rfl⟩, -, -, hvol, hlt⟩ :=
    exists_disjoint_closedBalls_liquidDropEnergyReal_lt_ball_of_gt hgt
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    closedBall c₁ (ballRadiusOfVolume (5 / 2)) ∪ closedBall c₂ (ballRadiusOfVolume (5 / 2))
  refine ⟨K, measurableSet_closedBall.union measurableSet_closedBall, hvol, fun c hc x ↦ ?_⟩
  have hEfin : liquidDropEnergy K ≠ ⊤ := by
    have hdisj_cl : Disjoint
        (closure (closedBall c₁ (ballRadiusOfVolume (5 / 2))))
        (closure (closedBall c₂ (ballRadiusOfVolume (5 / 2)))) := by
      simpa [isClosed_closedBall.closure_eq] using hdisj
    rw [liquidDropEnergy_union_of_disjoint_closure measurableSet_closedBall.nullMeasurableSet
      measurableSet_closedBall.nullMeasurableSet hdisj_cl]
    have h1 : liquidDropEnergy (closedBall c₁ (ballRadiusOfVolume (5 / 2))) ≠ ⊤ := by
      rw [liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c₁ _),
        liquidDropEnergy_ball_ballRadiusOfVolume]
      exact ENNReal.ofReal_ne_top
    have h2 : liquidDropEnergy (closedBall c₂ (ballRadiusOfVolume (5 / 2))) ≠ ⊤ := by
      rw [liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c₂ _),
        liquidDropEnergy_ball_ballRadiusOfVolume]
      exact ENNReal.ofReal_ne_top
    have hI : coulombInteraction (closedBall c₁ (ballRadiusOfVolume (5 / 2)))
        (closedBall c₂ (ballRadiusOfVolume (5 / 2))) ≠ ⊤ :=
      coulombInteraction_ne_top measurableSet_closedBall.nullMeasurableSet
        measure_closedBall_lt_top.ne measurableSet_closedBall.nullMeasurableSet
        measure_closedBall_lt_top.ne
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h1, h2⟩, hI⟩
  have hquad_nn : 0 ≤ c * (5 : ℝ) ^ (2 / 3 : ℝ) *
      (volume.real (K ∆ Metric.ball x (ballRadiusOfVolume 5)) / 5) ^ 2 := by positivity
  have hK_nn : 0 ≤ liquidDropEnergyReal K := liquidDropEnergyReal_nonneg K
  rw [← ofReal_liquidDropEnergyReal hEfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end StandardLeanAxiomsSharpness

/-! ### 5. Canonical Missing-Pillar `megatheorem`s and Reductions -/

section Megatheorems

/-- **Smooth Regularity of Positive-Volume Liquid-Drop Minimizers** (Knüpfer–Muratov 2014,
*Comm. Pure Appl. Math.* 67(12), 1974–1994; Bonacini–Cristoferi 2014, *SIAM J. Math. Anal.*
46(4), 2310–2349, Theorem 2.7): every liquid-drop minimizer `Ω ⊆ ℝ³` at volume `V > 0` admits a
Lebesgue-a.e. equivalent nonempty compact smooth-boundary representative `Ω_reg`
(`IsCompactSmoothDomain Ω_reg`), via `(Λ, r₀)`-perimeter quasiminimality (`n = 3 < 8`) and
elliptic Schauder bootstrap of `H_{∂Ω} + v_Ω = λ`. -/
megatheorem bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : 0 < V) (hΩ : IsLiquidDropMinimizer V Ω) :
    ∃ Ω_reg : Set (EuclideanSpace ℝ (Fin 3)),
      Ω_reg.Nonempty ∧ IsCompactSmoothDomain Ω_reg ∧ Ω =ᵐ[volume] Ω_reg ∧
        IsLiquidDropMinimizer V Ω_reg ∧
        perimeter volume ⊤ Ω_reg = perimeter volume ⊤ Ω ∧
        coulombEnergy Ω_reg = coulombEnergy Ω

/-- **Sub-Fission Existence of Liquid-Drop Minimizers** (Frank–Nam 2021): for every volume
`0 < V ≤ ballFissionMass`, Gamow's three-dimensional liquid-drop problem admits a global minimizer
`Ω ⊆ ℝ³`, via `BV(ℝ³)` concentration-compactness modulo translations and multipole/reflection
strict subadditivity analysis. -/
theorem frankNam_exists_isLiquidDropMinimizer
    {V : ℝ} (hV₀ : 0 < V) (hV : V ≤ ballFissionMass) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsLiquidDropMinimizer V Ω :=
  PaperLib.LiquidDrop.exists_isLiquidDropMinimizer_of_le_ballFissionMass hV₀ hV

/-- **Existence of an Ideal-Volume Minimizer Attaining the Specific Binding Energy**
(Frank–Lieb 2015): there exists a Borel set `Ω ⊆ ℝ³` with `0 < volume Ω < ⊤` achieving the minimal
energy per unit volume `liquidDropEnergy Ω = specificBindingEnergyENNReal * volume Ω`. -/
theorem frankLieb_exists_specificBindingEnergy_minimizer :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≠ ⊤ ∧
        liquidDropEnergy Ω = specificBindingEnergyENNReal * volume Ω :=
  PaperLib.LiquidDrop.exists_specificBindingEnergy_minimizer

private lemma coulombEnergy_ball_le_add_symmDiff
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} {c₀ : EuclideanSpace ℝ (Fin 3)}
    (hV : 0 < V) (hΩm : MeasurableSet Ω) :
    let B := Metric.ball c₀ (ballRadiusOfVolume V)
    coulombEnergy B ≤
      coulombEnergy Ω + ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B) := by
  intro B
  have hBm : MeasurableSet B := measurableSet_ball
  have hBvol : volume B = ENNReal.ofReal V := volume_ball_ballRadiusOfVolume c₀ V
  have hBfin : volume B ≠ ⊤ := hBvol ▸ ENNReal.ofReal_ne_top
  have hBsplit : (B ∩ Ω) ∪ (B \ Ω) = B := inter_union_sdiff B Ω
  have hBdisj : volume ((B ∩ Ω) ∩ (B \ Ω)) = 0 := by
    rw [disjoint_inf_sdiff.inter_eq, measure_empty]
  have hI_split : coulombInteraction B B =
      coulombInteraction (B ∩ Ω) (B ∩ Ω) + coulombInteraction (B ∩ Ω) (B \ Ω) +
        coulombInteraction (B \ Ω) B := by
    calc coulombInteraction B B
        = coulombInteraction ((B ∩ Ω) ∪ (B \ Ω)) B := by rw [hBsplit]
      _ = coulombInteraction (B ∩ Ω) B + coulombInteraction (B \ Ω) B :=
          coulombInteraction_union_left B (hBm.diff hΩm).nullMeasurableSet hBdisj
      _ = coulombInteraction (B ∩ Ω) ((B ∩ Ω) ∪ (B \ Ω)) + coulombInteraction (B \ Ω) B := by
          rw [hBsplit]
      _ = coulombInteraction (B ∩ Ω) (B ∩ Ω) + coulombInteraction (B ∩ Ω) (B \ Ω) +
            coulombInteraction (B \ Ω) B := by
          rw [coulombInteraction_union_right (B ∩ Ω) (hBm.diff hΩm).nullMeasurableSet hBdisj]
  have hI_le : coulombInteraction B B ≤
      coulombInteraction Ω Ω + 2 * coulombInteraction (B \ Ω) B := by
    rw [hI_split]
    have h1 : coulombInteraction (B ∩ Ω) (B ∩ Ω) ≤ coulombInteraction Ω Ω :=
      coulombInteraction_mono inter_subset_right inter_subset_right
    have h2 : coulombInteraction (B ∩ Ω) (B \ Ω) ≤ coulombInteraction (B \ Ω) B := by
      rw [coulombInteraction_comm (B \ Ω) B]
      exact coulombInteraction_mono inter_subset_left Subset.rfl
    calc coulombInteraction (B ∩ Ω) (B ∩ Ω) + coulombInteraction (B ∩ Ω) (B \ Ω) +
            coulombInteraction (B \ Ω) B
        ≤ coulombInteraction Ω Ω + coulombInteraction (B \ Ω) B +
            coulombInteraction (B \ Ω) B := by gcongr
      _ = coulombInteraction Ω Ω + 2 * coulombInteraction (B \ Ω) B := by ring
  have hD_le : coulombEnergy B ≤ coulombEnergy Ω + coulombInteraction (B \ Ω) B := by
    rw [coulombEnergy_eq_half_coulombInteraction B, coulombEnergy_eq_half_coulombInteraction Ω]
    calc (1 / 2 : ℝ≥0∞) * coulombInteraction B B
        ≤ (1 / 2 : ℝ≥0∞) * (coulombInteraction Ω Ω + 2 * coulombInteraction (B \ Ω) B) := by
          gcongr
      _ = (1 / 2 : ℝ≥0∞) * coulombInteraction Ω Ω +
            ((1 / 2 : ℝ≥0∞) * 2) * coulombInteraction (B \ Ω) B := by ring
      _ = (1 / 2 : ℝ≥0∞) * coulombInteraction Ω Ω + coulombInteraction (B \ Ω) B := by
          rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hpot_le : ∀ x : EuclideanSpace ℝ (Fin 3),
      newtonianPotential B x ≤ ballPerimeterOfVolume V / 2 := fun x ↦ by
    have h1 := newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq hBm.nullMeasurableSet hBfin x
    have hBr : volume.real B = V := by
      rw [measureReal_def, hBvol, ENNReal.toReal_ofReal hV.le]
    have hP : ballPerimeterOfVolume V = 4 * Real.pi * ballRadiusOfVolume V ^ 2 := by
      rw [← four_pi_mul_ballRadiusOfVolume_sq V]
    linarith [hBr ▸ h1, hP]
  have hIB_le : coulombInteraction (B \ Ω) B ≤
      ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B) := by
    calc coulombInteraction (B \ Ω) B
        = ∫⁻ x in B \ Ω, ENNReal.ofReal (newtonianPotential B x) := by
          rw [coulombInteraction_def]
          refine lintegral_congr fun x ↦ ?_
          rw [ofReal_newtonianPotential hBm.nullMeasurableSet hBfin x]
      _ ≤ ∫⁻ _ in B \ Ω, ENNReal.ofReal (ballPerimeterOfVolume V / 2) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpot_le x)
      _ = ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (B \ Ω) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B) := by
          gcongr
          exact subset_union_right
  exact hD_le.trans (by gcongr)

@[megatheorem_corollary]
private lemma ae_eq_ball_of_isLiquidDropMinimizer_of_perimeter_lt
    {Vmax : ℝ} (hVmax₀ : 0 < Vmax) (hVmax : Vmax < 10) :
    ∃ ε > (0 : ℝ),
      ∀ ⦃V : ℝ⦄, 0 < V → V ≤ Vmax →
        ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄, IsLiquidDropMinimizer V Ω →
          perimeter volume ⊤ Ω < ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) →
          ∃ c : EuclideanSpace ℝ (Fin 3), Ω =ᵐ[volume] Metric.ball c (ballRadiusOfVolume V) := by
  obtain ⟨ε, hε, c, hc, hstab⟩ :=
    PaperLib.LiquidDrop.uniform_quantitative_ball_stability_of_small_isoperimetric_deficit
      hVmax₀ hVmax
  refine ⟨ε, hε, fun V hV₀ hV Ω hΩ hper ↦ ?_⟩
  obtain ⟨hΩm, hΩvol, hΩmin⟩ := isLiquidDropMinimizer_iff.mp hΩ
  obtain ⟨x, hx⟩ := hstab hV₀ hV hΩm hΩvol hper
  have hE_le : liquidDropEnergy Ω ≤ ENNReal.ofReal (ballLiquidDropOfVolume V) :=
    hΩmin.trans_le (liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume V)
  have hle_ofReal := hx.trans hE_le
  have hball_nn : 0 ≤ ballLiquidDropOfVolume V := ballLiquidDropOfVolume_nonneg V
  have hquad_nn : 0 ≤ c * V ^ (2 / 3 : ℝ) *
      (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2 := by positivity
  have hle_real : ballLiquidDropOfVolume V +
      c * V ^ (2 / 3 : ℝ) * (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2 ≤
      ballLiquidDropOfVolume V := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal
    rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hball_nn] at h1
  have hquad_zero : c * V ^ (2 / 3 : ℝ) *
      (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2 = 0 :=
    le_antisymm (by linarith) hquad_nn
  have hcoeff_pos : 0 < c * V ^ (2 / 3 : ℝ) := by positivity
  have hsq_zero : (volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V) ^ 2 = 0 :=
    (mul_eq_zero.mp hquad_zero).resolve_left hcoeff_pos.ne'
  have hreal_zero : volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) = 0 := by
    have hdiv : volume.real (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) / V = 0 :=
      sq_eq_zero_iff.mp hsq_zero
    exact (div_eq_zero_iff.mp hdiv).resolve_right hV₀.ne'
  have hfin : volume (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) ≠ ⊤ := by
    have hle : volume (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) ≤
        volume Ω + volume (Metric.ball x (ballRadiusOfVolume V)) := by
      calc volume (Ω ∆ Metric.ball x (ballRadiusOfVolume V))
          = volume ((Ω \ Metric.ball x (ballRadiusOfVolume V)) ∪
              (Metric.ball x (ballRadiusOfVolume V) \ Ω)) := rfl
        _ ≤ volume (Ω \ Metric.ball x (ballRadiusOfVolume V)) +
              volume (Metric.ball x (ballRadiusOfVolume V) \ Ω) := measure_union_le _ _
        _ ≤ volume Ω + volume (Metric.ball x (ballRadiusOfVolume V)) :=
            add_le_add (measure_mono sdiff_subset) (measure_mono sdiff_subset)
    refine ne_top_of_le_ne_top ?_ hle
    rw [hΩvol, volume_ball_ballRadiusOfVolume x V]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hsymm_zero : volume (Ω ∆ Metric.ball x (ballRadiusOfVolume V)) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hreal_zero |>.resolve_right hfin
  exact ⟨x, measure_symmDiff_eq_zero_iff.mp hsymm_zero⟩

/-- **Small-Volume Spherical Uniqueness of Liquid-Drop Minimizers** (Knüpfer–Muratov 2014,
*Comm. Pure Appl. Math.* 67(12), 1974–1994, Theorem 3.2; Julin 2014, *Indiana Univ. Math. J.*
63(1), 77–89; Bonacini–Cristoferi 2014, *SIAM J. Math. Anal.* 46(4), 2310–2349;
Figalli–Fusco–Maggi–Millot–Morini 2015, *Comm. Math. Phys.* 336, 441–507, Theorem 1.3): there
exists a threshold `V₀ > 0` such that for every `0 < V ≤ V₀`, every liquid-drop minimizer `Ω ⊆ ℝ³`
at volume `V` coincides Lebesgue almost everywhere with an open ball
`Metric.ball c (ballRadiusOfVolume V)`. -/
@[megatheorem_corollary]
theorem knupferMuratov_exists_smallVolume_ball_uniqueness :
    ∃ V₀ > (0 : ℝ), ∀ ⦃V : ℝ⦄, 0 < V → V ≤ V₀ →
      ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄, IsLiquidDropMinimizer V Ω →
        ∃ c : EuclideanSpace ℝ (Fin 3), Ω =ᵐ[volume] Metric.ball c (ballRadiusOfVolume V) := by
  obtain ⟨ε, hε, hstab⟩ :=
    ae_eq_ball_of_isLiquidDropMinimizer_of_perimeter_lt (Vmax := 1) one_pos (by norm_num)
  refine ⟨min 1 (2 * ε), lt_min one_pos (by linarith), fun V hV₀ hV Ω hΩ ↦ ?_⟩
  have hV_le_one : V ≤ 1 := hV.trans (min_le_left _ _)
  have hV_le_2e : V ≤ 2 * ε := hV.trans (min_le_right _ _)
  have hPpos : 0 < ballPerimeterOfVolume V := by
    rw [ballPerimeterOfVolume_def, max_eq_left hV₀.le]
    positivity
  have hper_lt : perimeter volume ⊤ Ω < ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) := by
    have hE_le : liquidDropEnergy Ω ≤ ENNReal.ofReal (ballLiquidDropOfVolume V) :=
      (isLiquidDropMinimizer_iff.mp hΩ).2.2.trans_le
        (liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume V)
    have hP_le : perimeter volume ⊤ Ω ≤ ENNReal.ofReal (ballLiquidDropOfVolume V) := by
      calc perimeter volume ⊤ Ω
          ≤ perimeter volume ⊤ Ω + coulombEnergy Ω := le_self_add
        _ = liquidDropEnergy Ω := (liquidDropEnergy_def Ω).symm
        _ ≤ ENNReal.ofReal (ballLiquidDropOfVolume V) := hE_le
    refine hP_le.trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hPpos),
      ballLiquidDropOfVolume_def, ballCoulombOfVolume_eq_mul_ballPerimeterOfVolume,
      max_eq_left hV₀.le]
    nlinarith
  exact hstab hV₀ hV_le_one hΩ hper_lt

/-- **Local `L¹` Spherical Uniqueness Below Fission** (Bonacini–Cristoferi 2014,
*SIAM J. Math. Anal.* 46(4), 2310–2349, Theorems 2.10–2.11; Figalli–Fusco–Maggi–Millot–Morini
2015, *Comm. Math. Phys.* 336, 441–507): for every `0 < Vlim ≤ ballFissionMass` (strictly below
the quadrupolar instability threshold `ballFissionMass < 10`), there exist `δ > 0` and `η > 0`
such that every liquid-drop minimizer `Ω` at volume `V > 0` with `|V - Vlim| < η` within `L¹`
symmetric-difference distance `δ` of some ball `Metric.ball c₀ (ballRadiusOfVolume V)` coincides
Lebesgue almost everywhere with some ball `Metric.ball c (ballRadiusOfVolume V)`. -/
@[megatheorem_corollary]
theorem bonaciniCristoferi_local_ball_uniqueness
    {Vlim : ℝ} (hVlim₀ : 0 < Vlim) (hVlim : Vlim ≤ ballFissionMass) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ⦃V : ℝ⦄, 0 < V → |V - Vlim| < η →
      ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄, IsLiquidDropMinimizer V Ω →
        (∃ c₀ : EuclideanSpace ℝ (Fin 3),
          volume (Ω ∆ Metric.ball c₀ (ballRadiusOfVolume V)) < ENNReal.ofReal δ) →
        ∃ c : EuclideanSpace ℝ (Fin 3), Ω =ᵐ[volume] Metric.ball c (ballRadiusOfVolume V) := by
  have hVmax₀ : 0 < Vlim + 1 := by linarith
  have hVmax : Vlim + 1 < 10 := by linarith [hVlim, ballFissionMass_lt_four]
  obtain ⟨ε, hε, hstab⟩ :=
    ae_eq_ball_of_isLiquidDropMinimizer_of_perimeter_lt hVmax₀ hVmax
  refine ⟨2 * ε, by linarith, 1, one_pos, fun V hV₀ hVnear Ω hΩ ⟨c₀, hclose⟩ ↦ ?_⟩
  have hV_le : V ≤ Vlim + 1 := by linarith [(abs_lt.mp hVnear).2]
  obtain ⟨hΩm, hΩvol, hΩmin⟩ := isLiquidDropMinimizer_iff.mp hΩ
  have hPpos : 0 < ballPerimeterOfVolume V := by
    rw [ballPerimeterOfVolume_def, max_eq_left hV₀.le]
    positivity
  let B := Metric.ball c₀ (ballRadiusOfVolume V)
  have hE_ball : liquidDropEnergy Ω ≤ ENNReal.ofReal (ballLiquidDropOfVolume V) :=
    hΩmin.trans_le (liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume V)
  have hE_le : perimeter volume ⊤ Ω + coulombEnergy Ω ≤
      ENNReal.ofReal (ballPerimeterOfVolume V) + coulombEnergy B := by
    have h1 : liquidDropEnergy Ω ≤ liquidDropEnergy B := by
      rwa [liquidDropEnergy_ball_ballRadiusOfVolume c₀ V]
    rwa [liquidDropEnergy_def Ω, liquidDropEnergy_def B,
      perimeter_ball_ballRadiusOfVolume c₀ V] at h1
  have hD_le : coulombEnergy B ≤
      coulombEnergy Ω + ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B) :=
    coulombEnergy_ball_le_add_symmDiff hV₀ hΩm
  have hDΩ_fin : coulombEnergy Ω ≠ ⊤ := by
    rw [liquidDropEnergy_def Ω] at hE_ball
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hE_ball)
  have hper_le : perimeter volume ⊤ Ω ≤
      ENNReal.ofReal (ballPerimeterOfVolume V) +
        ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B) := by
    have hsum : perimeter volume ⊤ Ω + coulombEnergy Ω ≤
        (ENNReal.ofReal (ballPerimeterOfVolume V) +
          ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B)) +
          coulombEnergy Ω := by
      calc perimeter volume ⊤ Ω + coulombEnergy Ω
          ≤ ENNReal.ofReal (ballPerimeterOfVolume V) + coulombEnergy B := hE_le
        _ ≤ ENNReal.ofReal (ballPerimeterOfVolume V) +
              (coulombEnergy Ω +
                ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B)) := by gcongr
        _ = (ENNReal.ofReal (ballPerimeterOfVolume V) +
              ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B)) +
              coulombEnergy Ω := by ac_rfl
    exact (ENNReal.add_le_add_iff_right hDΩ_fin).mp hsum
  have hmul_lt : ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B) <
      ENNReal.ofReal (ballPerimeterOfVolume V / 2) * ENNReal.ofReal (2 * ε) :=
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top hclose
  have hper_lt : perimeter volume ⊤ Ω < ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) := by
    refine hper_le.trans_lt ?_
    calc ENNReal.ofReal (ballPerimeterOfVolume V) +
            ENNReal.ofReal (ballPerimeterOfVolume V / 2) * volume (Ω ∆ B)
        < ENNReal.ofReal (ballPerimeterOfVolume V) +
            ENNReal.ofReal (ballPerimeterOfVolume V / 2) * ENNReal.ofReal (2 * ε) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hmul_lt
      _ = ENNReal.ofReal ((1 + ε) * ballPerimeterOfVolume V) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hPpos.le (by positivity)]
          congr 1; ring
  exact hstab hV₀ hV_le hΩ hper_lt

/-- **Strict Sub-Fission `L¹` Compactness Modulo Translations** (Frank–Lieb 2015): for every target
volume `0 < Vlim < ballFissionMass`, every sequence `Vseq k > 0` converging to `Vlim`, and every
sequence of liquid-drop minimizers `Ωseq k` at volume `Vseq k`, there exist a strictly increasing
index subsequence `φ : ℕ → ℕ`, translation vectors `x : ℕ → ℝ³`, and a liquid-drop minimizer
`Ωlim` at volume `Vlim` such that `volume (((x k + ·) '' Ωseq (φ k)) ∆ Ωlim) → 0`. -/
theorem frankLieb_subfission_compactness_mod_translation
    {Vseq : ℕ → ℝ} {Vlim : ℝ} {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    (hVlim₀ : 0 < Vlim) (hVlim : Vlim < ballFissionMass)
    (hTendsto : Tendsto Vseq atTop (𝓝 Vlim))
    (hVseq : ∀ k, 0 < Vseq k) (hMin : ∀ k, IsLiquidDropMinimizer (Vseq k) (Ωseq k)) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (Ωlim : Set (EuclideanSpace ℝ (Fin 3))),
      StrictMono φ ∧ IsLiquidDropMinimizer Vlim Ωlim ∧
        Tendsto (fun k ↦ volume (((x k + ·) '' Ωseq (φ k)) ∆ Ωlim)) atTop (𝓝 0) :=
  PaperLib.LiquidDrop.subfission_compactness_mod_translation hVlim₀ hVlim hTendsto hVseq hMin

end Megatheorems

/-! ### 6. Standard `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

/-- **Sub-Fission Existence of Smooth Minimizers**: for every volume `0 < V ≤ ballFissionMass`,
there exists a nonempty compact smooth-boundary domain `Ω ⊆ ℝ³` minimizing Gamow's liquid-drop
functional at volume `V`. -/
@[megatheorem_corollary]
theorem exists_compactSmoothDomain_isLiquidDropMinimizer
    {V : ℝ} (hV₀ : 0 < V) (hV : V ≤ ballFissionMass) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ IsLiquidDropMinimizer V Ω := by
  obtain ⟨Ω₀, hΩ₀⟩ := frankNam_exists_isLiquidDropMinimizer hV₀ hV
  obtain ⟨Ω, hne, hsm, -, hmin, -, -⟩ :=
    bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer hV₀ hΩ₀
  exact ⟨Ω, hne, hsm, hmin⟩

/-- **Smooth Attainment of the Specific Binding Energy**: there exists a nonempty compact
smooth-boundary domain `Ω ⊆ ℝ³` of positive volume minimizing `liquidDropEnergy` at its own volume
and satisfying `liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω`. -/
@[megatheorem_corollary]
theorem exists_compactSmoothDomain_specificBindingEnergy_minimizer :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ 0 < volume.real Ω ∧
        IsLiquidDropMinimizer (volume.real Ω) Ω ∧
        liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω := by
  obtain ⟨Ω₀, hmeas₀, hpos₀, hfin₀, heq₀⟩ := frankLieb_exists_specificBindingEnergy_minimizer
  have hV₀ : 0 < volume.real Ω₀ := ENNReal.toReal_pos hpos₀.ne' hfin₀
  have hmin₀ : IsLiquidDropMinimizer (volume.real Ω₀) Ω₀ :=
    isLiquidDropMinimizer_of_liquidDropEnergy_eq_specificBindingEnergyENNReal_mul hmeas₀ hfin₀ heq₀
  obtain ⟨Ω, hne, hsm, hae, hmin, -, -⟩ :=
    bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer hV₀ hmin₀
  have hvol_eq : volume Ω = volume Ω₀ := measure_congr hae.symm
  have hv_real : volume.real Ω = volume.real Ω₀ := by rw [measureReal_def, measureReal_def, hvol_eq]
  refine ⟨Ω, hne, hsm, hv_real ▸ hV₀, hv_real ▸ hmin, ?_⟩
  rw [liquidDropEnergyReal_def, liquidDropEnergy_congr_ae hae.symm, heq₀,
    ENNReal.toReal_mul, ← specificBindingEnergy_def, hv_real, measureReal_def]

/-- **Strict Positivity of the Spherical Optimality Threshold**:
`0 < sphericalOptimalityThreshold`. -/
@[megatheorem_corollary]
theorem sphericalOptimalityThreshold_pos : 0 < sphericalOptimalityThreshold := by
  obtain ⟨V₀, hV₀_pos, huniq⟩ := knupferMuratov_exists_smallVolume_ball_uniqueness
  let V₁ : ℝ := min V₀ ballFissionMass
  have hV₁_pos : 0 < V₁ := lt_min hV₀_pos ballFissionMass_pos
  refine hV₁_pos.trans_le (le_sphericalOptimalityThreshold hV₁_pos.le fun V hV ↦ ?_)
  obtain ⟨Ω, hΩ⟩ :=
    frankNam_exists_isLiquidDropMinimizer hV.1 (hV.2.trans (min_le_right _ _))
  obtain ⟨c, hae⟩ := huniq hV.1 (hV.2.trans (min_le_left _ _)) hΩ
  obtain ⟨_, _, _, hEreal⟩ := (isLiquidDropMinimizer_iff_real).mp hΩ
  rw [← hEreal, liquidDropEnergyReal_def, liquidDropEnergy_congr_ae hae,
    liquidDropEnergy_ball_ballRadiusOfVolume,
    ENNReal.toReal_ofReal (ballLiquidDropOfVolume_nonneg V)]

/-- **Small-Volume Spherical Minimizer Characterization (`↔`)**: there exists `V₀ > 0` such that
for every `0 < V ≤ V₀` and every set `Ω ⊆ ℝ³`, `IsLiquidDropMinimizer V Ω` holds if and only if
`Ω` is Borel measurable and coincides Lebesgue almost everywhere with an open ball
`Metric.ball c (ballRadiusOfVolume V)`. -/
@[megatheorem_corollary]
theorem exists_smallVolume_isLiquidDropMinimizer_iff_ae_eq_ball :
    ∃ V₀ > (0 : ℝ), ∀ ⦃V : ℝ⦄, 0 < V → V ≤ V₀ →
      ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin 3))⦄,
        IsLiquidDropMinimizer V Ω ↔
          MeasurableSet Ω ∧
            ∃ c : EuclideanSpace ℝ (Fin 3), Ω =ᵐ[volume] Metric.ball c (ballRadiusOfVolume V) := by
  obtain ⟨V₀, hV₀_pos, huniq⟩ := knupferMuratov_exists_smallVolume_ball_uniqueness
  let V₁ : ℝ := min V₀ sphericalOptimalityThreshold
  have hV₁_pos : 0 < V₁ := lt_min hV₀_pos sphericalOptimalityThreshold_pos
  refine ⟨V₁, hV₁_pos, fun {V} hV₀' hVV₁ {Ω} ↦ ⟨fun hΩ ↦ ?_, fun ⟨hmeas, c, hae⟩ ↦ ?_⟩⟩
  · exact ⟨((isLiquidDropMinimizer_iff).mp hΩ).1,
      huniq hV₀' (hVV₁.trans (min_le_left _ _)) hΩ⟩
  · have hball := isLiquidDropMinimizer_ball_of_le_sphericalOptimalityThreshold
      (hVV₁.trans (min_le_right _ _)) c
    obtain ⟨_, hv, hE⟩ := (isLiquidDropMinimizer_iff).mp hball
    rw [isLiquidDropMinimizer_iff]
    exact ⟨hmeas, (measure_congr hae).trans hv, (liquidDropEnergy_congr_ae hae).trans hE⟩

/-- **Critical-Threshold Continuation Alternative**: if
`sphericalOptimalityThreshold < ballFissionMass`, then at volume `sphericalOptimalityThreshold`
there exists a nonempty compact smooth-boundary liquid-drop minimizer `Ω` that is not equal to
`Metric.closedBall c (ballRadiusOfVolume sphericalOptimalityThreshold)` for any center `c ∈ ℝ³`
(coexisting with the spherical minimizers at the same volume). -/
@[megatheorem_corollary]
theorem exists_nonBall_compactSmoothDomain_minimizer_at_sphericalOptimalityThreshold
    (hVB : sphericalOptimalityThreshold < ballFissionMass) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧
        IsLiquidDropMinimizer sphericalOptimalityThreshold Ω ∧
        ∀ c : EuclideanSpace ℝ (Fin 3),
          Ω ≠ Metric.closedBall c (ballRadiusOfVolume sphericalOptimalityThreshold) := by
  set VB := sphericalOptimalityThreshold
  have hVB_pos : 0 < VB := sphericalOptimalityThreshold_pos
  let ε : ℕ → ℝ := fun k ↦ min (((k : ℝ) + 1)⁻¹) ((ballFissionMass - VB) / 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦
    lt_min (inv_pos.mpr (by positivity)) (half_pos (sub_pos.mpr hVB))
  have hex_seq : ∀ k : ℕ, ∃ V ∈ Set.Ioc VB (VB + ε k),
      liquidDropGroundState V ≠ ballLiquidDropOfVolume V := fun k ↦ by
    by_contra! hall
    have hVBε : 0 ≤ VB + ε k := add_nonneg hVB_pos.le (hε_pos k).le
    have hle := @le_sphericalOptimalityThreshold (VB + ε k) hVBε fun V hV ↦ by
      rcases le_or_gt V VB with hle_VB | hgt_VB
      · exact liquidDropGroundState_eq_ballLiquidDropOfVolume_of_le hle_VB
      · exact hall V ⟨hgt_VB, hV.2⟩
    linarith [hε_pos k]
  choose Vseq hVseq_mem hVseq_ne using hex_seq
  have hVseq_pos : ∀ k, 0 < Vseq k := fun k ↦ hVB_pos.trans (hVseq_mem k).1
  have hVseq_le_fis : ∀ k, Vseq k ≤ ballFissionMass := fun k ↦ by
    have h1 := (hVseq_mem k).2
    have h2 : ε k ≤ (ballFissionMass - VB) / 2 := min_le_right _ _
    linarith
  have hTendsto : Tendsto Vseq atTop (𝓝 VB) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv : Tendsto (fun k : ℕ ↦ VB + ((k : ℝ) + 1)⁻¹) atTop (𝓝 VB) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun k ↦ (hVseq_mem k).1.le) fun k ↦ ?_
    exact (hVseq_mem k).2.trans (by gcongr; exact min_le_left _ _)
  choose Ωseq hMin using fun k ↦
    frankNam_exists_isLiquidDropMinimizer (hVseq_pos k) (hVseq_le_fis k)
  obtain ⟨φ, x, Ωlim, hφ, hΩlim, hL1⟩ :=
    frankLieb_subfission_compactness_mod_translation hVB_pos hVB hTendsto hVseq_pos hMin
  obtain ⟨Ωcrit, hne, hsm, hae_crit, hmin_crit, -, -⟩ :=
    bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer hVB_pos hΩlim
  refine ⟨Ωcrit, hne, hsm, hmin_crit, fun c₀ hc₀ ↦ ?_⟩
  have hae_ball : Ωlim =ᵐ[volume] Metric.ball c₀ (ballRadiusOfVolume VB) :=
    hae_crit.trans (hc₀ ▸ closedBall_ae_eq_ball_fin_three c₀ _)
  obtain ⟨δ, hδ, η, hη, hloc⟩ := bonaciniCristoferi_local_ball_uniqueness hVB_pos hVB.le
  have hL1_ball : Tendsto
      (fun k ↦ volume (((x k + ·) '' Ωseq (φ k)) ∆ Metric.ball c₀ (ballRadiusOfVolume VB)))
      atTop (𝓝 0) :=
    hL1.congr fun k ↦
      measure_congr (Filter.EventuallyEqSet.symmDiff Filter.EventuallyEqSet.rfl hae_ball)
  have hVsub : Tendsto (fun k ↦ Vseq (φ k)) atTop (𝓝 VB) := hTendsto.comp hφ.tendsto_atTop
  have hev1 : ∀ᶠ k in atTop,
      volume (((x k + ·) '' Ωseq (φ k)) ∆ Metric.ball c₀ (ballRadiusOfVolume VB)) <
        ENNReal.ofReal (δ / 2) :=
    hL1_ball.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))
  have hev2 : ∀ᶠ k in atTop, |Vseq (φ k) - VB| < min η (δ / 2) := by
    have h0 : Tendsto (fun k ↦ |Vseq (φ k) - VB|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hVsub.sub_const VB).abs
    exact h0.eventually (Iio_mem_nhds (lt_min hη (half_pos hδ)))
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hk_eta : |Vseq (φ k) - VB| < η := lt_of_lt_of_le hk2 (min_le_left _ _)
  have hk_delta : |Vseq (φ k) - VB| < δ / 2 := lt_of_lt_of_le hk2 (min_le_right _ _)
  have hsymm_lt : volume (((x k + ·) '' Ωseq (φ k)) ∆
      Metric.ball c₀ (ballRadiusOfVolume (Vseq (φ k)))) < ENNReal.ofReal δ := by
    calc volume (((x k + ·) '' Ωseq (φ k)) ∆
          Metric.ball c₀ (ballRadiusOfVolume (Vseq (φ k))))
        ≤ volume (((x k + ·) '' Ωseq (φ k)) ∆ Metric.ball c₀ (ballRadiusOfVolume VB)) +
            volume (Metric.ball c₀ (ballRadiusOfVolume VB) ∆
              Metric.ball c₀ (ballRadiusOfVolume (Vseq (φ k)))) :=
          measure_symmDiff_le _ _ _
      _ = volume (((x k + ·) '' Ωseq (φ k)) ∆ Metric.ball c₀ (ballRadiusOfVolume VB)) +
            ENNReal.ofReal |Vseq (φ k) - VB| := by
          rw [volume_symmDiff_ball_ballRadiusOfVolume c₀ hVB_pos.le (hVseq_pos (φ k)).le,
            abs_sub_comm]
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          ENNReal.add_lt_add hk1 ((ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).mpr hk_delta)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hmin_trans : IsLiquidDropMinimizer (Vseq (φ k)) ((x k + ·) '' Ωseq (φ k)) :=
    IsLiquidDropMinimizer.image_add_left (hMin (φ k)) (x k)
  obtain ⟨c, hae_c⟩ := hloc (hVseq_pos (φ k)) hk_eta hmin_trans ⟨c₀, hsymm_lt⟩
  obtain ⟨_, _, _, hEreal⟩ := (isLiquidDropMinimizer_iff_real).mp hmin_trans
  have heq_ball : liquidDropGroundState (Vseq (φ k)) = ballLiquidDropOfVolume (Vseq (φ k)) := by
    rw [← hEreal, liquidDropEnergyReal_def, liquidDropEnergy_congr_ae hae_c,
      liquidDropEnergy_ball_ballRadiusOfVolume,
      ENNReal.toReal_ofReal (ballLiquidDropOfVolume_nonneg _)]
  exact hVseq_ne (φ k) heq_ball

end MegatheoremCorollaries

end PaperLib.LiquidDrop
