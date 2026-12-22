/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MobiusBesov.Space

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Bloch Embedding, Logarithmic Growth, Test Functions, and Montel Extraction in $B_p(\mathbb{D})$

Growth and compactness properties of `PaperLib.Complex.DiskBesovSpace p` ($1 < p < \infty$) on
`Metric.ball (0 : ℂ) 1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`DiskBesovSpace.one_sub_sq_mul_norm_deriv_le`, `satisfiesBlochBound`, `toDiskBlochSpace`,
`toDiskBlochSpace_apply`, `norm_toDiskBlochSpace_le`, `norm_apply_le_log_mul_norm`,
`exists_norm_apply_le_log_mul_norm`, `logTestFun`, `satisfiesBesovBound_logTestFun`,
`DiskBesovSpace.logTestBesov`, `norm_logTestBesov_le`, `tendstoUniformlyOn_logTestFun`,
`tendsto_logTestBesov_locallyUniformly`, `not_satisfiesBesovBound_log_one_sub`, and
`DiskBesovSpace.exists_subseq_tendstoLocallyUniformly_of_isBounded`.

## References

* J. Arazy, S. D. Fisher, J. Peetre, *Möbius invariant function spaces*, J. Reine Angew. Math.
  **363** (1985), 110–145 (DOI 10.1515/crll.1985.363.110).
* K. Zhu, *Analytic Besov spaces*, J. Math. Anal. Appl. **157** (1991), 318–336
  (DOI 10.1016/0022-247x(91)90091-d); *Operator Theory in Function Spaces*, AMS, 2007
  (DOI 10.1090/surv/138).
* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex

open _root_.Complex

local instance instFactOneLe (p : ℝ) [Fact (1 < p)] : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
local instance instFactNegOneLtSubTwo (p : ℝ) [Fact (1 < p)] : Fact (-1 < p - 2) :=
  ⟨by linarith [(Fact.out : 1 < p)]⟩

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]

private lemma norm_ofReal_mul_unit {ρ : ℝ} (hρ : 0 ≤ ρ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(ρ : ℂ) * u‖ = ρ := by rw [norm_mul, _root_.Complex.norm_of_nonneg hρ, hu, mul_one]

private lemma hasDerivAt_neg_log_one_sub {r : ℝ} (hr : r < 1) :
    HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) ((1 - r)⁻¹) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  convert (((hasDerivAt_id' r).const_sub (1 : ℝ)).log h1r.ne').neg using 1; field_simp [h1r.ne']

namespace DiskBesovSpace

/-! ### 1. Continuous Embedding $B_p(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$ -/

section BlochEmbedding

/-- Weighted derivative bound for `f : DiskBesovSpace p` ($1 < p < \infty$):
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ (p - 1) ^ (1 / p) * f.seminorm` on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_sq_mul_norm_deriv_le {p : ℝ} (f : DiskBesovSpace p) [Fact (1 < p)]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ (p - 1) ^ (1 / p) * f.seminorm := by
  have hp0 : 0 < p := zero_lt_one.trans (Fact.out : 1 < p)
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hev := f.derivWeightedBergman.norm_eval_le hz
  rw [derivWeightedBergman_apply_of_mem _ hz, norm_derivWeightedBergman_eq_seminorm,
    show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring,
    div_self hp0.ne', Real.rpow_neg_one] at hev
  have hmul := mul_le_mul_of_nonneg_left hev h1z_pos.le
  rwa [show (1 - ‖z‖ ^ 2) * ((p - 1) ^ (1 / p) * (1 - ‖z‖ ^ 2)⁻¹ * f.seminorm) =
    (p - 1) ^ (1 / p) * f.seminorm by field_simp [h1z_pos.ne']] at hmul

/-- Every element of `DiskBesovSpace p` ($1 < p < \infty$) satisfies
`Complex.SatisfiesBlochBound`. -/
theorem satisfiesBlochBound {p : ℝ} (f : DiskBesovSpace p) [Fact (1 < p)] :
    SatisfiesBlochBound f :=
  ⟨(p - 1) ^ (1 / p) * f.seminorm, fun _ hz ↦ f.one_sub_sq_mul_norm_deriv_le hz⟩

/-- Canonical bounded `ℂ`-linear inclusion `DiskBesovSpace p →L[ℂ] DiskBlochSpace`
($B_p(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$) for $1 < p < \infty$. -/
def toDiskBlochSpace (p : ℝ) [Fact (1 < p)] : DiskBesovSpace p →L[ℂ] DiskBlochSpace :=
  LinearMap.mkContinuous {
      toFun := fun f ↦
        DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn f.satisfiesBlochBound
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by simp [hz] }
    (max 1 ((p - 1) ^ (1 / p))) (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsem : (DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn
          f.satisfiesBlochBound).seminorm ≤ (p - 1) ^ (1 / p) * f.seminorm := by
        rw [DiskBlochSpace.seminorm_le_iff]
        intro z hz; rw [DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
        exact f.one_sub_sq_mul_norm_deriv_le hz
      rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
        DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self zero_lt_one), norm_eq]
      have h1 : (1 : ℝ) ≤ max 1 ((p - 1) ^ (1 / p)) := le_max_left _ _
      have h2 : (p - 1) ^ (1 / p) ≤ max 1 ((p - 1) ^ (1 / p)) := le_max_right _ _
      nlinarith [norm_nonneg (f 0), f.seminorm_nonneg])

/-- Pointwise evaluation of `DiskBesovSpace.toDiskBlochSpace` on all of `ℂ`. -/
@[simp, grind =]
theorem toDiskBlochSpace_apply {p : ℝ} (f : DiskBesovSpace p) [Fact (1 < p)] (z : ℂ) :
    toDiskBlochSpace p f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact DiskBlochSpace.mkOfDifferentiableOn_of_mem f f.differentiableOn f.satisfiesBlochBound hz
  · rw [(toDiskBlochSpace p f).apply_eq_zero_of_notMem hz, f.apply_eq_zero_of_notMem hz]

/-- Operator norm bound `‖toDiskBlochSpace p‖ ≤ max 1 ((p - 1) ^ (1 / p))` ($1 < p < \infty$). -/
theorem norm_toDiskBlochSpace_le (p : ℝ) [Fact (1 < p)] :
    ‖toDiskBlochSpace p‖ ≤ max 1 ((p - 1) ^ (1 / p)) :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (le_max_left _ _)) _

end BlochEmbedding

/-! ### 2. Zhu's Logarithmic Growth Estimate ($1 < p < \infty$, $1/p + 1/q = 1$) -/

section LogarithmicGrowth
private lemma norm_rpow_le_inv_sq_mul_setIntegral_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 ≤ p)
    {w : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 - ‖w‖) :
    ‖g w‖ ^ p ≤ δ ^ (-2 : ℝ) * (Real.pi⁻¹ * ∫ ζ in ball w δ, ‖g ζ‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp; let _ : Fact (1 ≤ p) := ⟨hp⟩
  let h : ℂ → ℂ := fun u ↦ g (w + u)
  have hcl_sub : ∀ u ∈ closedBall (0 : ℂ) δ, w + u ∈ ball (0 : ℂ) 1 := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu; rw [mem_ball_zero_iff]
    exact (norm_add_le w u).trans_lt (by linarith)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) δ) :=
    hg.comp ((differentiableOn_const w).add differentiableOn_id)
      fun u hu ↦ hcl_sub u (ball_subset_closedBall hu)
  have hh_cl : ContinuousOn h (closedBall (0 : ℂ) δ) :=
    hg.continuousOn.comp ((continuous_const.add continuous_id).continuousOn) hcl_sub
  have hvol_real : volume.real (ball (0 : ℂ) δ) = Real.pi * δ ^ 2 := by
    rw [← (by simp [Measure.real] : ∫ _ in ball (0 : ℂ) δ, (1 : ℝ) = volume.real (ball (0 : ℂ) δ)),
      setIntegral_ball_eq_integral_circleAverage
        (integrableOn_const (hs := measure_ball_lt_top.ne))]
    simp_rw [Real.circleAverage_const, smul_eq_mul, mul_one]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ0.le,
      intervalIntegral.integral_const_mul, integral_id]; ring
  let μδ : Measure ℂ := (volume (ball (0 : ℂ) δ))⁻¹ • volume.restrict (ball (0 : ℂ) δ)
  have hinv_ne : (volume (ball (0 : ℂ) δ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hδ0).ne'
  have hμδ_prob : IsProbabilityMeasure μδ := ⟨by
    change ((volume (ball (0 : ℂ) δ))⁻¹ • volume.restrict (ball (0 : ℂ) δ)) univ = 1
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hδ0).ne'
      measure_ball_lt_top.ne⟩
  have hcont_int {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ (closedBall (0 : ℂ) δ)) : Integrable ψ μδ :=
    ((hψ.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set
      ball_subset_closedBall).smul_measure hinv_ne
  have hball_mvp : ∫ u in ball (0 : ℂ) δ, h u = (Real.pi * δ ^ 2) • g w := by
    rw [setIntegral_ball_eq_integral_circleAverage
      ((hh_cl.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall)]
    have havg : ∀ ρ ∈ Ioo (0 : ℝ) δ,
        (2 * Real.pi * ρ) • Real.circleAverage h 0 ρ = (2 * Real.pi * ρ) • g w := fun ρ hρ ↦ by
      have hdρ : DiffContOnCl ℂ h (ball (0 : ℂ) |ρ|) := by
        rw [abs_of_pos hρ.1]; exact ⟨hh_diff.mono (ball_subset_ball hρ.2.le),
          hh_cl.mono (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le))⟩
      rw [hdρ.circleAverage]; simp [h]
    rw [setIntegral_congr_fun measurableSet_Ioo havg, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hδ0.le, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, integral_id]; congr 1; ring
  have hmvp : g w = ∫ u, h u ∂μδ := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, hball_mvp,
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have htrans : ∫ u in ball (0 : ℂ) δ, ‖h u‖ ^ p = ∫ ζ in ball w δ, ‖g ζ‖ ^ p := by
    rw [← (by ext u; simp [mem_ball, dist_eq_norm] : (fun u : ℂ ↦ w + u) ⁻¹' ball w δ = ball 0 δ)]
    exact (measurePreserving_add_left (volume : Measure ℂ) w).setIntegral_preimage_emb
      (Homeomorph.addLeft w).measurableEmbedding (fun ζ ↦ ‖g ζ‖ ^ p) (ball w δ)
  have hδ_eq : δ ^ (-2 : ℝ) = (δ ^ 2)⁻¹ := by rw [Real.rpow_neg hδ0.le]; norm_cast
  calc ‖g w‖ ^ p ≤ (∫ u, ‖h u‖ ∂μδ) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hmvp ▸ norm_integral_le_integral_norm _) hp0.le
    _ ≤ ∫ u, ‖h u‖ ^ p ∂μδ := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow
        (hcont_int hh_cl.norm) (hcont_int (hh_cl.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
    _ = δ ^ (-2 : ℝ) * (Real.pi⁻¹ * ∫ ζ in ball w δ, ‖g ζ‖ ^ p) := by
        rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, htrans,
          smul_eq_mul, hδ_eq]; ring
private lemma radial_weighted_rpow_lintegral_le {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 < p) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖g ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1)) ≤
      ENNReal.ofReal (2 ^ (p + 2 + |p - 3| + |p - 2|)) *
        ∫⁻ ζ, ENNReal.ofReal (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) ∂diskAreaMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let g₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g
  have hg₀_meas : Measurable g₀ := by
    classical simpa [piecewise_eq_indicator] using
      hg.continuousOn.measurable_piecewise (g := 0) continuousOn_const isOpen_ball.measurableSet
  let Bset : Set (ℝ × ℂ) := {q : ℝ × ℂ | ‖q.2 - (q.1 : ℂ) * u‖ < (1 - q.1) / 2}
  have hB_open : IsOpen Bset := isOpen_lt
    ((continuous_snd.sub ((_root_.Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_const)).norm) ((continuous_const.sub continuous_fst).div_const 2)
  let F : ℝ → ℂ → ℝ≥0∞ := fun ρ ζ ↦ Bset.indicator (fun _ : ℝ × ℂ ↦
      ENNReal.ofReal (2 ^ (p + 1) * (1 - ρ) ^ (p - 3) * ‖g₀ ζ‖ ^ p)) (ρ, ζ)
  have hF_meas : Measurable (Function.uncurry F) :=
    (((measurable_const.mul ((measurable_const.sub measurable_fst).pow_const _)).mul
      ((hg₀_meas.comp measurable_snd).norm.pow_const _)).ennreal_ofReal).indicator
      hB_open.measurableSet
  have hpt_ρ : ∀ ρ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (‖g ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1)) ≤
        ∫⁻ ζ, F ρ ζ ∂diskAreaMeasure := fun ρ ⟨hρ0, hρ1⟩ ↦ by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
    let δ : ℝ := (1 - ρ) / 2; have hδ0 : 0 < δ := half_pos h1ρ
    have hmv := norm_rpow_le_inv_sq_mul_setIntegral_ball hg hp.le hδ0
      (by rw [norm_ofReal_mul_unit hρ0.le hu]; dsimp only [δ]; linarith)
    have hcl_sub : closedBall ((ρ : ℂ) * u) δ ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hζ; rw [mem_ball_zero_iff]
      have htri : ‖ζ‖ ≤ ‖ζ - (ρ : ℂ) * u‖ + ‖(ρ : ℂ) * u‖ := by
        simpa using norm_add_le (ζ - (ρ : ℂ) * u) ((ρ : ℂ) * u)
      rw [norm_ofReal_mul_unit hρ0.le hu] at htri; dsimp only [δ] at hζ; linarith
    have hball_sub : ball ((ρ : ℂ) * u) δ ⊆ ball (0 : ℂ) 1 := ball_subset_closedBall.trans hcl_sub
    have hset_int : Real.pi⁻¹ * ∫ ζ in ball ((ρ : ℂ) * u) δ, ‖g ζ‖ ^ p =
        ∫ ζ in ball ((ρ : ℂ) * u) δ, ‖g₀ ζ‖ ^ p ∂diskAreaMeasure := by
      rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_eq_left.mpr hball_sub,
        smul_eq_mul]
      exact congr_arg _ (setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ ↦ by
        simp [g₀, hball_sub hζ])
    have hδ_pow : δ ^ (-2 : ℝ) * (1 - ρ ^ 2) ^ (p - 1) ≤ 2 ^ (p + 1) * (1 - ρ) ^ (p - 3) := by
      have hδ_eq : δ ^ (-2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) * (1 - ρ) ^ (-2 : ℝ) := by
        dsimp only [δ]
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr zero_le_two),
          Real.inv_rpow zero_le_two, show (2 : ℝ) ^ (-2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num,
          inv_inv, mul_comm]
      have h1ρ2_le : (1 - ρ ^ 2) ^ (p - 1) ≤ 2 ^ (p - 1) * (1 - ρ) ^ (p - 1) :=
        (Real.rpow_le_rpow h1ρ2.le (by nlinarith) hp1.le).trans_eq
          (Real.mul_rpow zero_le_two h1ρ.le)
      calc δ ^ (-2 : ℝ) * (1 - ρ ^ 2) ^ (p - 1)
          ≤ ((2 : ℝ) ^ (2 : ℝ) * (1 - ρ) ^ (-2 : ℝ)) * (2 ^ (p - 1) * (1 - ρ) ^ (p - 1)) := by
            rw [hδ_eq]; exact mul_le_mul_of_nonneg_left h1ρ2_le (by positivity)
        _ = 2 ^ (p + 1) * (1 - ρ) ^ (p - 3) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add zero_lt_two, ← Real.rpow_add h1ρ,
              show (2 : ℝ) + (p - 1) = p + 1 by ring, show (-2 : ℝ) + (p - 1) = p - 3 by ring]
    have hint_g₀ : IntegrableOn (fun ζ ↦ ‖g₀ ζ‖ ^ p) (ball ((ρ : ℂ) * u) δ) diskAreaMeasure := by
      rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
        integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
          ENNReal.ofReal_ne_top]
      exact (((hg.continuousOn.mono hcl_sub).norm.rpow_const fun _ _ ↦
        Or.inr hp0.le).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall |>.congr_fun (fun ζ hζ ↦ by simp [g₀, hball_sub hζ])
        isOpen_ball.measurableSet
    have hmain_real : ‖g ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1) ≤
        ∫ ζ in ball ((ρ : ℂ) * u) δ, 2 ^ (p + 1) * (1 - ρ) ^ (p - 3) * ‖g₀ ζ‖ ^ p
          ∂diskAreaMeasure := by
      rw [integral_const_mul]; exact (show ‖g ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1) ≤
          (δ ^ (-2 : ℝ) * (1 - ρ ^ 2) ^ (p - 1)) *
            ∫ ζ in ball ((ρ : ℂ) * u) δ, ‖g₀ ζ‖ ^ p ∂diskAreaMeasure by
        rw [← hset_int]; nlinarith [Real.rpow_nonneg h1ρ2.le (p - 1)]).trans
        (mul_le_mul_of_nonneg_right hδ_pow (setIntegral_nonneg isOpen_ball.measurableSet
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    calc ENNReal.ofReal (‖g ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1))
        ≤ ENNReal.ofReal (∫ ζ in ball ((ρ : ℂ) * u) δ,
            2 ^ (p + 1) * (1 - ρ) ^ (p - 3) * ‖g₀ ζ‖ ^ p ∂diskAreaMeasure) :=
          ENNReal.ofReal_le_ofReal hmain_real
      _ = ∫⁻ ζ in ball ((ρ : ℂ) * u) δ,
            ENNReal.ofReal (2 ^ (p + 1) * (1 - ρ) ^ (p - 3) * ‖g₀ ζ‖ ^ p) ∂diskAreaMeasure :=
          ofReal_integral_eq_lintegral_ofReal (hint_g₀.const_mul _) (Eventually.of_forall fun _ ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = ∫⁻ ζ, F ρ ζ ∂diskAreaMeasure := by
          rw [← lintegral_indicator isOpen_ball.measurableSet]; refine lintegral_congr fun ζ ↦ ?_
          by_cases hζ : ζ ∈ ball ((ρ : ℂ) * u) δ
          · have hB : (ρ, ζ) ∈ Bset := by simpa [Bset, dist_eq_norm, δ] using hζ
            simp [F, hζ, hB]
          · have hB : (ρ, ζ) ∉ Bset := by simpa [Bset, dist_eq_norm, δ] using hζ
            simp [F, hζ, hB]
  have hinner_ζ : ∀ ζ ∈ ball (0 : ℂ) 1, ∫⁻ ρ in Ioo (0 : ℝ) 1, F ρ ζ ≤
        ENNReal.ofReal (2 ^ (p + 2 + |p - 3| + |p - 2|)) *
          ENNReal.ofReal (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) := fun ζ hζ ↦ by
    have h1ζ : 0 < 1 - ‖ζ‖ := sub_pos.mpr (mem_ball_zero_iff.mp hζ)
    have h1ζ2 : 0 < 1 - ‖ζ‖ ^ 2 := one_sub_norm_sq_pos hζ
    let Iζ : Set ℝ := Icc (1 - 2 * (1 - ‖ζ‖)) (1 - 2 / 3 * (1 - ‖ζ‖))
    have hsub_I : ∀ ρ ∈ Ioo (0 : ℝ) 1, (ρ, ζ) ∈ Bset → ρ ∈ Iζ := fun ρ ⟨hρ0, _⟩ hB ↦ by
      have hB' : ‖ζ - (ρ : ℂ) * u‖ < (1 - ρ) / 2 := hB
      have htri1 : ‖ζ‖ ≤ ‖ζ - (ρ : ℂ) * u‖ + ρ := by
        have h := norm_add_le (ζ - (ρ : ℂ) * u) ((ρ : ℂ) * u)
        rwa [sub_add_cancel, norm_ofReal_mul_unit hρ0.le hu] at h
      have htri2 : ρ ≤ ‖ζ - (ρ : ℂ) * u‖ + ‖ζ‖ := by
        have h := norm_add_le ((ρ : ℂ) * u - ζ) ζ
        rwa [sub_add_cancel, norm_ofReal_mul_unit hρ0.le hu, norm_sub_rev] at h
      exact ⟨by linarith, by linarith⟩
    have hρ_bound : ∀ ρ ∈ Ioo (0 : ℝ) 1, (ρ, ζ) ∈ Bset →
        2 ^ (p + 1) * (1 - ρ) ^ (p - 3) * ‖g₀ ζ‖ ^ p ≤ 2 ^ (p + 1 + |p - 3| + |p - 2|) *
            (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2) * (1 - ‖ζ‖)⁻¹) := by
      intro ρ hρ hB; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have hρI := hsub_I ρ hρ hB
      have hpow3 : (1 - ρ) ^ (p - 3) ≤ 2 ^ |p - 3| * (1 - ‖ζ‖) ^ (p - 3) := by
        by_cases hp3 : 0 ≤ p - 3
        · rw [abs_of_nonneg hp3]
          exact (Real.rpow_le_rpow h1ρ.le (by linarith [hρI.1]) hp3).trans_eq
            (Real.mul_rpow zero_le_two h1ζ.le)
        · push Not at hp3; rw [abs_of_neg hp3]
          calc (1 - ρ) ^ (p - 3) ≤ (2 / 3 * (1 - ‖ζ‖)) ^ (p - 3) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hρI.2]) hp3.le
            _ = (2 / 3 : ℝ) ^ (p - 3) * (1 - ‖ζ‖) ^ (p - 3) := Real.mul_rpow (by positivity) h1ζ.le
            _ ≤ 2 ^ (-(p - 3)) * (1 - ‖ζ‖) ^ (p - 3) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1ζ.le _)
                rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by positivity),
                  ← Real.rpow_neg (by positivity)]
                exact Real.rpow_le_rpow (by positivity) (by norm_num) (by linarith)
      have hpow2 : (1 - ‖ζ‖) ^ (p - 2) ≤ 2 ^ |p - 2| * (1 - ‖ζ‖ ^ 2) ^ (p - 2) := by
        by_cases hp2 : 0 ≤ p - 2
        · rw [abs_of_nonneg hp2]
          exact (Real.rpow_le_rpow h1ζ.le (by nlinarith [norm_nonneg ζ]) hp2).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg h1ζ2.le _) (Real.one_le_rpow one_le_two hp2))
        · push Not at hp2; rw [abs_of_neg hp2]
          have hmul_pow := (Real.mul_rpow zero_le_two h1ζ.le).symm.trans_le
            (Real.rpow_le_rpow_of_nonpos h1ζ2 (by nlinarith [norm_nonneg ζ]) hp2.le)
          exact (by rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel,
              Real.rpow_zero, one_mul] :
            (1 - ‖ζ‖) ^ (p - 2) = 2 ^ (-(p - 2)) * (2 ^ (p - 2) * (1 - ‖ζ‖) ^ (p - 2))).trans_le
            (mul_le_mul_of_nonneg_left hmul_pow (Real.rpow_nonneg zero_le_two _))
      have hsplit : (1 - ‖ζ‖) ^ (p - 3) = (1 - ‖ζ‖) ^ (p - 2) * (1 - ‖ζ‖)⁻¹ := by
        rw [show p - 3 = (p - 2) + (-1 : ℝ) by ring, Real.rpow_add h1ζ, Real.rpow_neg_one]
      have h2pow : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ |p - 3| * (2 : ℝ) ^ |p - 2| =
          (2 : ℝ) ^ (p + 1 + |p - 3| + |p - 2|) := by simp only [Real.rpow_add zero_lt_two]
      rw [show ‖g₀ ζ‖ ^ p = ‖g ζ‖ ^ p by simp [g₀, hζ]]
      calc 2 ^ (p + 1) * (1 - ρ) ^ (p - 3) * ‖g ζ‖ ^ p
          ≤ 2 ^ (p + 1) * (2 ^ |p - 3| * (1 - ‖ζ‖) ^ (p - 3)) * ‖g ζ‖ ^ p := by gcongr
        _ ≤ 2 ^ (p + 1) * (2 ^ |p - 3| * ((2 ^ |p - 2| * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) *
              (1 - ‖ζ‖)⁻¹)) * ‖g ζ‖ ^ p := by rw [hsplit]; gcongr
        _ = 2 ^ (p + 1 + |p - 3| + |p - 2|) *
              (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2) * (1 - ‖ζ‖)⁻¹) := by rw [← h2pow]; ring
    let Mζ : ℝ := 2 ^ (p + 1 + |p - 3| + |p - 2|) *
      (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2) * (1 - ‖ζ‖)⁻¹)
    have hF_le : ∀ ρ ∈ Ioo (0 : ℝ) 1, F ρ ζ ≤ Iζ.indicator (fun _ ↦ ENNReal.ofReal Mζ) ρ := by
      intro ρ hρ; by_cases hB : (ρ, ζ) ∈ Bset
      · rw [indicator_of_mem (hsub_I ρ hρ hB)]
        simpa [F, hB, Mζ] using ENNReal.ofReal_le_ofReal (hρ_bound ρ hρ hB)
      · simp [F, hB]
    calc ∫⁻ ρ in Ioo (0 : ℝ) 1, F ρ ζ
        ≤ ∫⁻ ρ in Ioo (0 : ℝ) 1, Iζ.indicator (fun _ ↦ ENNReal.ofReal Mζ) ρ :=
          setLIntegral_mono' measurableSet_Ioo hF_le
      _ ≤ ∫⁻ ρ, Iζ.indicator (fun _ ↦ ENNReal.ofReal Mζ) ρ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal Mζ * volume Iζ := lintegral_indicator_const measurableSet_Icc _
      _ ≤ ENNReal.ofReal Mζ * ENNReal.ofReal (2 * (1 - ‖ζ‖)) := mul_le_mul_of_nonneg_left
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)) bot_le
      _ = ENNReal.ofReal (2 ^ (p + 2 + |p - 3| + |p - 2|)) *
            ENNReal.ofReal (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [Mζ]
          rw [show p + 2 + |p - 3| + |p - 2| = (p + 1 + |p - 3| + |p - 2|) + 1 by ring]
          conv_rhs => rw [Real.rpow_add zero_lt_two, Real.rpow_one]
          field_simp [h1ζ.ne']
  calc ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖g ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1))
      ≤ ∫⁻ ρ in Ioo (0 : ℝ) 1, ∫⁻ ζ, F ρ ζ ∂diskAreaMeasure :=
        setLIntegral_mono' measurableSet_Ioo hpt_ρ
    _ = ∫⁻ ζ, (∫⁻ ρ in Ioo (0 : ℝ) 1, F ρ ζ) ∂diskAreaMeasure :=
        lintegral_lintegral_swap hF_meas.aemeasurable
    _ ≤ ∫⁻ ζ, ENNReal.ofReal (2 ^ (p + 2 + |p - 3| + |p - 2|)) *
          ENNReal.ofReal (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) ∂diskAreaMeasure :=
        lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono hinner_ζ)
    _ = ENNReal.ofReal (2 ^ (p + 2 + |p - 3| + |p - 2|)) *
          ∫⁻ ζ, ENNReal.ofReal (‖g ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) ∂diskAreaMeasure :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
private lemma radial_one_sub_sq_inv_lintegral_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ((1 - ρ ^ 2)⁻¹) ≤
      ENNReal.ofReal (Real.log (2 / (1 - r ^ 2))) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1; have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hcont : ContinuousOn (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (uIcc (0 : ℝ) r) :=
    ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
      fun ρ hρ ↦ by rw [uIcc_of_le hr0.le] at hρ; linarith [hρ.2]
  have hint_eq : ∫ ρ in Ioo (0 : ℝ) r, (1 - ρ)⁻¹ = -Real.log (1 - r) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ hρ ↦ by
        rw [uIcc_of_le hr0.le] at hρ; exact hasDerivAt_neg_log_one_sub (by linarith [hρ.2]))
        hcont.intervalIntegrable]; simp
  calc ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ((1 - ρ ^ 2)⁻¹)
      ≤ ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ((1 - ρ)⁻¹) :=
        setLIntegral_mono' measurableSet_Ioo fun ρ ⟨_, hρr⟩ ↦
          ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) (by nlinarith))
    _ = ENNReal.ofReal (∫ ρ in Ioo (0 : ℝ) r, (1 - ρ)⁻¹) := (ofReal_integral_eq_lintegral_ofReal
          ((hcont.integrableOn_compact isCompact_uIcc).mono_set
            (by rw [uIcc_of_le hr0.le]; exact Ioo_subset_Icc_self))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hρ ↦
            inv_nonneg.mpr (by linarith [hρ.2]))).symm
    _ ≤ ENNReal.ofReal (Real.log (2 / (1 - r ^ 2))) := by
        rw [hint_eq]; refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.log_inv]; refine Real.log_le_log (inv_pos.mpr h1r) ?_
        rw [inv_eq_one_div, div_le_div_iff₀ h1r h1r2]; nlinarith

/-- Zhu's interior logarithmic growth estimate on `DiskBesovSpace p` ($1 < p < \infty$,
$1/p + 1/q = 1$): `‖f z‖ ≤ C_{p,q} * ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q)`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_log_mul_norm {p q : ℝ} (f : DiskBesovSpace p) [Fact (1 < p)]
    (hpq : 1 / p + 1 / q = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((Real.log 2) ^ (-(1 / q)) + (2 ^ (p + 2 + |p - 3| + |p - 2|)) ^ (1 / p)) *
        ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by
  have hp : 1 < p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_conj : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using hpq⟩
  have hq0 : 0 < q := hp_conj.symm.pos; have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hlog_ge : Real.log 2 ≤ Real.log (2 / (1 - ‖z‖ ^ 2)) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ h1z2).mpr (by nlinarith [norm_nonneg z]))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogz_pos : 0 < Real.log (2 / (1 - ‖z‖ ^ 2)) := hlog2_pos.trans_le hlog_ge
  let A : ℝ := 2 ^ (p + 2 + |p - 3| + |p - 2|)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos zero_lt_two _
  have hsem_nn : 0 ≤ f.seminorm := f.seminorm_nonneg
  have h0_le : ‖f 0‖ ≤
      (Real.log 2) ^ (-(1 / q)) * ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by
    have h1_le : 1 ≤ (Real.log 2) ^ (-(1 / q)) * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) :=
      (by rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero] :
        (1 : ℝ) = (Real.log 2) ^ (-(1 / q)) * (Real.log 2) ^ (1 / q)).trans_le
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog2_pos.le hlog_ge (by positivity))
          (Real.rpow_nonneg hlog2_pos.le _))
    exact (f.norm_apply_zero_le.trans (le_mul_of_one_le_right (norm_nonneg f) h1_le)).trans_eq
      (by ring)
  have hsub_le : ‖f z - f 0‖ ≤
      A ^ (1 / p) * f.seminorm * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by
    by_cases hz0 : z = 0
    · subst hz0; simp only [sub_self, norm_zero]; positivity
    have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0; set u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by rw [norm_div, _root_.Complex.norm_of_nonneg hr0.le, div_self hr0.ne']
    have hpath : ∀ ρ ∈ uIcc (0 : ℝ) ‖z‖, (ρ : ℂ) * u ∈ ball (0 : ℂ) 1 := fun ρ hρ ↦ by
      rw [uIcc_of_le hr0.le] at hρ; rw [mem_ball_zero_iff, norm_ofReal_mul_unit hρ.1 hu]
      exact hρ.2.trans_lt hz_lt
    let γ' : ℝ → ℂ := fun ρ ↦ deriv f ((ρ : ℂ) * u) * u
    have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) ‖z‖) := ((f.analyticOnNhd.deriv.continuousOn.comp
        (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn hpath)).mul
        continuousOn_const
    have hftc : ∫ ρ in (0 : ℝ)..‖z‖, γ' ρ = f z - f 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ hρ ↦
        (show HasDerivAt (fun s : ℂ ↦ f (s * u)) (γ' ρ) (ρ : ℂ) by
          simpa [Function.comp_def, γ'] using (f.differentiableOn.differentiableAt
              (isOpen_ball.mem_nhds (hpath ρ hρ))).hasDerivAt.comp
              (ρ : ℂ) ((hasDerivAt_id (ρ : ℂ)).mul_const u)).comp_ofReal)
        hγ'_cont.intervalIntegrable]
      simp [mul_div_cancel₀ z (_root_.Complex.ofReal_ne_zero.mpr hr0.ne'), u]
    have hnorm_int : ‖f z - f 0‖ ≤ ∫ ρ in Ioo (0 : ℝ) ‖z‖, ‖deriv f ((ρ : ℂ) * u)‖ := by
      rw [← hftc]
      exact (intervalIntegral.norm_integral_le_integral_norm hr0.le).trans_eq (by
        rw [intervalIntegral.integral_of_le hr0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by simp [γ', hu])
    let μr : Measure ℝ := volume.restrict (Ioo (0 : ℝ) ‖z‖)
    let φ₁ : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (‖deriv f ((ρ : ℂ) * u)‖ * (1 - ρ ^ 2) ^ (1 / q))
    let φ₂ : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal ((1 - ρ ^ 2) ^ (-(1 / q)))
    have hφ₁_meas : AEMeasurable φ₁ μr :=
      (((f.analyticOnNhd.deriv.continuousOn.comp
        (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun ρ hρ ↦ hpath ρ (by rw [uIcc_of_le hr0.le]; exact Ioo_subset_Icc_self hρ)).norm).mul
        ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (by positivity)) |>.aemeasurable measurableSet_Ioo).ennreal_ofReal
    have hφ₂_meas : AEMeasurable φ₂ μr :=
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _).ennreal_ofReal.aemeasurable
    have hprod_eq : ∀ ρ ∈ Ioo (0 : ℝ) ‖z‖,
        ENNReal.ofReal ‖deriv f ((ρ : ℂ) * u)‖ = (φ₁ * φ₂) ρ := fun ρ ⟨_, hρz⟩ ↦ by
      have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρz.trans hz_lt]
      dsimp only [Pi.mul_apply, φ₁, φ₂]
      rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h1ρ2.le _))]
      exact congr_arg ENNReal.ofReal (by
        rw [mul_assoc, ← Real.rpow_add h1ρ2, add_neg_cancel, Real.rpow_zero, mul_one])
    have hφ₁_pow : ∀ ρ ∈ Ioo (0 : ℝ) ‖z‖,
        φ₁ ρ ^ p = ENNReal.ofReal (‖deriv f ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1)) :=
      fun ρ ⟨_, hρz⟩ ↦ by
        have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρz.trans hz_lt]
        rw [ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h1ρ2.le _)) hp0.le]
        congr 1; rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1ρ2.le _),
          ← Real.rpow_mul h1ρ2.le]; congr 2; have h1q : 1 / q = 1 - 1 / p := by linarith
        rw [h1q]; field_simp [hp0.ne']
    have hφ₂_pow : ∀ ρ ∈ Ioo (0 : ℝ) ‖z‖, φ₂ ρ ^ q = ENNReal.ofReal ((1 - ρ ^ 2)⁻¹) :=
      fun ρ ⟨_, hρz⟩ ↦ by
        have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρz.trans hz_lt]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1ρ2.le _) hq0.le]
        exact congr_arg ENNReal.ofReal (by
          rw [← Real.rpow_mul h1ρ2.le, neg_mul, one_div_mul_cancel hq0.ne', Real.rpow_neg_one])
    have harea_eq : ∫⁻ ζ,
        ENNReal.ofReal (‖deriv f ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) ∂diskAreaMeasure =
        ENNReal.ofReal (f.seminorm ^ p) := by
      rw [← f.norm_derivWeightedBergman_eq_seminorm,
        f.derivWeightedBergman.norm_rpow_eq_integral_diskAreaMeasure,
        ofReal_integral_eq_lintegral_ofReal (by
            have hdb := f.derivWeightedBergman.integrable_norm_rpow
            rw [integrable_weightedDiskAreaMeasure_iff] at hdb
            exact hdb.congr (ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦ by
              simp [hζ, smul_eq_mul, mul_comm]))
          (ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦ mul_nonneg
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (one_sub_norm_sq_pos hζ).le _))]
      exact lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦ by simp [hζ])
    have hlint₁ : (∫⁻ ρ, φ₁ ρ ^ p ∂μr) ≤ ENNReal.ofReal (A * f.seminorm ^ p) := by
      calc ∫⁻ ρ, φ₁ ρ ^ p ∂μr = ∫⁻ ρ in Ioo (0 : ℝ) ‖z‖,
              ENNReal.ofReal (‖deriv f ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1)) :=
            setLIntegral_congr_fun measurableSet_Ioo hφ₁_pow
        _ ≤ ∫⁻ ρ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (‖deriv f ((ρ : ℂ) * u)‖ ^ p * (1 - ρ ^ 2) ^ (p - 1)) :=
            lintegral_mono_set (Ioo_subset_Ioo_right hz_lt.le)
        _ ≤ ENNReal.ofReal A *
              ∫⁻ ζ, ENNReal.ofReal (‖deriv f ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (p - 2)) ∂diskAreaMeasure :=
            radial_weighted_rpow_lintegral_le (f.differentiableOn.deriv isOpen_ball) hp hu
        _ = ENNReal.ofReal (A * f.seminorm ^ p) := by rw [harea_eq, ← ENNReal.ofReal_mul hA_pos.le]
    have hlint₂ : (∫⁻ ρ, φ₂ ρ ^ q ∂μr) ≤ ENNReal.ofReal (Real.log (2 / (1 - ‖z‖ ^ 2))) :=
      (setLIntegral_congr_fun measurableSet_Ioo hφ₂_pow).trans_le
        (radial_one_sub_sq_inv_lintegral_le hr0 hz_lt)
    have hofReal_int : ENNReal.ofReal (∫ ρ in Ioo (0 : ℝ) ‖z‖, ‖deriv f ((ρ : ℂ) * u)‖) ≤
        ENNReal.ofReal (A ^ (1 / p) * f.seminorm * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q)) := by
      have hint_rad : IntegrableOn (fun ρ : ℝ ↦ ‖deriv f ((ρ : ℂ) * u)‖)
          (Ioo (0 : ℝ) ‖z‖) volume :=
        (((f.analyticOnNhd.deriv.continuousOn.comp
          (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn
          hpath).norm).integrableOn_compact
          isCompact_uIcc).mono_set (by rw [uIcc_of_le hr0.le]; exact Ioo_subset_Icc_self)
      rw [ofReal_integral_eq_lintegral_ofReal hint_rad
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _)]
      calc ∫⁻ ρ in Ioo (0 : ℝ) ‖z‖, ENNReal.ofReal ‖deriv f ((ρ : ℂ) * u)‖
          = ∫⁻ ρ, (φ₁ * φ₂) ρ ∂μr := setLIntegral_congr_fun measurableSet_Ioo hprod_eq
        _ ≤ (∫⁻ ρ, φ₁ ρ ^ p ∂μr) ^ (1 / p) * (∫⁻ ρ, φ₂ ρ ^ q ∂μr) ^ (1 / q) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μr hp_conj hφ₁_meas hφ₂_meas
        _ ≤ (ENNReal.ofReal (A * f.seminorm ^ p)) ^ (1 / p) *
              (ENNReal.ofReal (Real.log (2 / (1 - ‖z‖ ^ 2)))) ^ (1 / q) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hlint₁ (by positivity))
              (ENNReal.rpow_le_rpow hlint₂ (by positivity))
        _ = ENNReal.ofReal (A ^ (1 / p) * f.seminorm *
              (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hlogz_pos.le (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            exact congr_arg ENNReal.ofReal (by
              rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul hsem_nn,
                mul_one_div_cancel hp0.ne', Real.rpow_one])
    exact hnorm_int.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_int)
  have hsem_le : f.seminorm ≤ ‖f‖ := by rw [norm_eq]; linarith [norm_nonneg (f 0)]
  calc ‖f z‖ = ‖f 0 + (f z - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f z - f 0‖ := norm_add_le _ _
    _ ≤ (Real.log 2) ^ (-(1 / q)) * ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) +
          A ^ (1 / p) * ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by
        have h1 := add_le_add h0_le hsub_le
        have h2 : A ^ (1 / p) * f.seminorm * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) ≤
            A ^ (1 / p) * ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by gcongr
        linarith
    _ = ((Real.log 2) ^ (-(1 / q)) + A ^ (1 / p)) *
          ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by ring

/-- Existential form of Zhu's logarithmic growth estimate ($1 < p < \infty$, $1/p + 1/q = 1$). -/
theorem exists_norm_apply_le_log_mul_norm {p q : ℝ} (hpq : 1 / p + 1 / q = 1) [Fact (1 < p)] :
    ∃ C > 0, ∀ (f : DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      ‖f z‖ ≤ C * ‖f‖ * (Real.log (2 / (1 - ‖z‖ ^ 2))) ^ (1 / q) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(Real.log 2) ^ (-(1 / q)) + (2 ^ (p + 2 + |p - 3| + |p - 2|)) ^ (1 / p),
    by positivity, fun f _ hz ↦ f.norm_apply_le_log_mul_norm hpq hz⟩

end LogarithmicGrowth

end DiskBesovSpace

/-! ### 3. Normalized Logarithmic Test Family (`logTestFun`, `logTestBesov`) -/

section LogTestFamily

/-- The normalized logarithmic test function
$(\log(e / (1 - t)))^{-1/p} (-\log(1 - t z))$ on `Metric.ball (0 : ℂ) 1` (`0` outside). -/
def logTestFun (p t : ℝ) (z : ℂ) : ℂ := by
  classical exact if z ∈ ball (0 : ℂ) 1 then
    ((Real.log (Real.exp 1 / (1 - t))) ^ (-(1 / p)) : ℝ) *
      (-_root_.Complex.log (1 - (t : ℂ) * z)) else 0

/-- Evaluation of `PaperLib.Complex.logTestFun` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem logTestFun_apply_of_mem (p t : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : logTestFun p t z =
    ((Real.log (Real.exp 1 / (1 - t))) ^ (-(1 / p)) : ℝ) *
      (-_root_.Complex.log (1 - (t : ℂ) * z)) := by
  classical simp [logTestFun, hz]

/-- Evaluation of `PaperLib.Complex.logTestFun` outside `Metric.ball (0 : ℂ) 1`. -/
@[grind =]
theorem logTestFun_apply_of_notMem (p t : ℝ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    logTestFun p t z = 0 := by classical simp [logTestFun, hz]
private lemma one_sub_ofReal_mul_mem_slitPlane {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - (t : ℂ) * z ∈ slitPlane := by
  refine Or.inl ?_
  have hmul : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, _root_.Complex.norm_of_nonneg ht0]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hre := _root_.Complex.re_le_norm ((t : ℂ) * z); simp only [sub_re, one_re]; linarith
private lemma hasDerivAt_logTestFun {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (logTestFun p t) (((Real.log (Real.exp 1 / (1 - t))) ^ (-(1 / p)) : ℝ) *
        ((t : ℂ) / (1 - (t : ℂ) * z))) z := by
  let c : ℂ := ((Real.log (Real.exp 1 / (1 - t))) ^ (-(1 / p)) : ℝ)
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (t : ℂ)).const_sub (1 : ℂ)
  have hlog := (HasDerivAt.clog hlin (one_sub_ofReal_mul_mem_slitPlane ht0 ht1 hz)).neg.const_mul c
  rw [show c * -(-(t : ℂ) / (1 - (t : ℂ) * z)) = c * ((t : ℂ) / (1 - (t : ℂ) * z)) by ring] at hlog
  refine hlog.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      logTestFun_apply_of_mem p t hw)

/-- For `t ∈ Ioo (1 / 2 : ℝ) 1`, `logTestFun p t` is complex-differentiable on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_logTestFun (p : ℝ) {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    DifferentiableOn ℂ (logTestFun p t) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_logTestFun (by linarith [ht.1]) ht.2 hz).differentiableAt.differentiableWithinAt
private lemma norm_one_sub_ofReal_mul_circleMap_ge {a θ : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a < 1)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (1 - a + θ) / Real.pi ≤ ‖1 - (a : ℂ) * circleMap 0 1 θ‖ := by
  have ha_pos : 0 < a := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjord : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have hj :=
      Real.mul_le_sin (div_nonneg hθ0 zero_le_two) ((div_le_iff₀ zero_lt_two).mpr (by linarith))
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  have hnorm_sq :
      ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ 2 = (1 - a) ^ 2 + 4 * a * Real.sin (θ / 2) ^ 2 := by
    rw [← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply]
    simp only [circleMap, zero_add, _root_.Complex.ofReal_one, one_mul,
      _root_.Complex.exp_mul_I, ← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin,
      sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, sub_im, one_im,
      mul_im, add_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h2
    rw [hcos, hsin]
    linear_combination 4 * a ^ 2 * Real.sin (θ / 2) ^ 2 * Real.sin_sq_add_cos_sq (θ / 2)
  have hsin_sq : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjord 2
  have hsq_ge : ((1 - a + θ) / Real.pi) ^ 2 ≤ ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ 2 := by
    rw [hnorm_sq, div_pow]
    have hpi2 : 2 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have h1a_pi : 2 * ((1 - a) / Real.pi) ^ 2 ≤ (1 - a) ^ 2 := by
      calc 2 * ((1 - a) / Real.pi) ^ 2 = (2 / Real.pi ^ 2) * (1 - a) ^ 2 := by ring
        _ ≤ 1 * (1 - a) ^ 2 :=
            mul_le_mul_of_nonneg_right ((div_le_one (sq_pos_of_pos hpi)).mpr hpi2) (sq_nonneg _)
        _ = (1 - a) ^ 2 := one_mul _
    calc (1 - a + θ) ^ 2 / Real.pi ^ 2
        ≤ (2 * (1 - a) ^ 2 + 2 * θ ^ 2) / Real.pi ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1 - a - θ)]) (sq_nonneg _)
      _ = 2 * ((1 - a) / Real.pi) ^ 2 + 2 * (θ / Real.pi) ^ 2 := by ring
      _ ≤ (1 - a) ^ 2 + 4 * a * Real.sin (θ / 2) ^ 2 := by nlinarith [h1a_pi, hsin_sq]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_ge

private lemma circleAverage_norm_one_sub_mul_rpow_neg_le {p a : ℝ} (hp : 1 < p)
    (ha0 : 0 ≤ a) (ha1 : a < 1) : Real.circleAverage (fun z ↦ ‖1 - (a : ℂ) * z‖ ^ (-p)) 0 1 ≤
      max (2 ^ p) (Real.pi ^ (p - 1) / (p - 1)) * (1 - a) ^ (1 - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  by_cases ha_half : a ≤ 1 / 2
  · have hpt : ∀ z ∈ sphere (0 : ℂ) |(1 : ℝ)|, ‖1 - (a : ℂ) * z‖ ^ (-p) ≤ 2 ^ p := fun z hz ↦ by
      have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
      have h1 := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * z)
      rw [norm_one, norm_mul, _root_.Complex.norm_of_nonneg ha0, hzn, mul_one] at h1
      calc ‖1 - (a : ℂ) * z‖ ^ (-p) ≤ (1 / 2 : ℝ) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = 2 ^ p := by rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    have hci : CircleIntegrable (fun z ↦ ‖1 - (a : ℂ) * z‖ ^ (-p)) 0 1 :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.norm.rpow_const
        fun z hz ↦ Or.inl (by
          dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]
          have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
          have h1 := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * z)
          rw [norm_one, norm_mul, _root_.Complex.norm_of_nonneg ha0, hzn, mul_one] at h1
          linarith)).circleIntegrable'
    have havg : Real.circleAverage (fun z ↦ ‖1 - (a : ℂ) * z‖ ^ (-p)) 0 1 ≤ 2 ^ p := by
      have hle := Real.circleAverage_mono hci (continuousOn_const.circleIntegrable') hpt
      rwa [Real.circleAverage_const] at hle
    exact (havg.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1a (by linarith) (by linarith)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1a.le _))
  · push Not at ha_half
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p))
        (2 * Real.pi) := fun θ ↦ by dsimp only; rw [periodic_circleMap 0 1 θ]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    have heven : ∀ θ : ℝ, ‖1 - (a : ℂ) * circleMap 0 1 (-θ)‖ ^ (-p) =
        ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p) := fun θ ↦ by
      congr 1
      have hconj : star (1 - (a : ℂ) * circleMap 0 1 θ) = 1 - (a : ℂ) * circleMap 0 1 (-θ) := by
        simp only [circleMap, zero_add, _root_.Complex.ofReal_one, one_mul,
          _root_.Complex.exp_mul_I, ← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin,
          star_sub, star_one, star_mul, star_add, _root_.Complex.star_def,
          _root_.Complex.conj_ofReal, _root_.Complex.conj_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [← hconj, norm_star]
    have hcont_θ : ContinuousOn (fun θ : ℝ ↦ ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p))
        (Icc (-Real.pi) Real.pi) := ((continuous_const.sub (continuous_const.mul
        (continuous_circleMap 0 1))).continuousOn.norm.rpow_const fun θ _ ↦ Or.inl (by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          have h1 := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * circleMap 0 1 θ)
          rw [norm_one, norm_mul, _root_.Complex.norm_of_nonneg ha0, circleMap_zero,
            _root_.Complex.ofReal_one, one_mul, norm_exp_ofReal_mul_I, mul_one] at h1
          simp only [circleMap, zero_add, _root_.Complex.ofReal_one, one_mul] at h1 ⊢
          linarith))
    have hsplit_int : ∫ θ in (-Real.pi)..Real.pi, ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p) =
        2 * ∫ θ in (0 : ℝ)..Real.pi, ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_θ.mono (Icc_subset_Icc le_rfl Real.pi_pos.le)).intervalIntegrable_of_Icc
          (by linarith [Real.pi_pos])) ((hcont_θ.mono (Icc_subset_Icc (by linarith [Real.pi_pos])
          le_rfl)).intervalIntegrable_of_Icc Real.pi_pos.le)]
      have hneg_int : ∫ θ in (-Real.pi)..(0 : ℝ), ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p) =
          ∫ θ in (0 : ℝ)..Real.pi, ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p) := by
        simpa [heven] using (intervalIntegral.integral_comp_neg
          (fun θ : ℝ ↦ ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p)) (a := (0 : ℝ)) (b := Real.pi)).symm
      rw [hneg_int]; ring
    have hderiv_rhs : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Real.pi ^ p * ((1 - a + x) ^ (1 - p) / (1 - p)))
          (Real.pi ^ p * (1 - a + θ) ^ (-p)) θ := fun θ hθ ↦ by
      rw [uIcc_of_le (a := (0 : ℝ)) Real.pi_pos.le] at hθ
      have hpos : 0 < 1 - a + θ := by linarith [hθ.1]
      refine (((((hasDerivAt_id' θ).const_add (1 - a)).rpow_const (p := 1 - p)
        (Or.inl hpos.ne')).div_const (1 - p)).const_mul (Real.pi ^ p)).congr_deriv ?_
      rw [show 1 - p - 1 = -p by ring]; field_simp [(by linarith : 1 - p ≠ 0)]
    have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦ Real.pi ^ p * (1 - a + θ) ^ (-p))
        volume 0 Real.pi := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (a := (0 : ℝ)) Real.pi_pos.le]
      exact continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun θ hθ ↦ Or.inl (by linarith [hθ.1] : 0 < 1 - a + θ).ne')
    have hint_le : ∫ θ in (0 : ℝ)..Real.pi, ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p) ≤
        Real.pi ^ p * ((1 - a) ^ (1 - p) / (p - 1)) := by
      have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
        ((hcont_θ.mono (Icc_subset_Icc (by linarith [Real.pi_pos])
          le_rfl)).intervalIntegrable_of_Icc Real.pi_pos.le) hint_rhs (fun θ hθ ↦ by
          have hpos : 0 < 1 - a + θ := by linarith [hθ.1]
          exact (Real.rpow_le_rpow_of_nonpos (by positivity)
            (norm_one_sub_ofReal_mul_circleMap_ge ha_half.le ha1 hθ.1 hθ.2) (by linarith)).trans_eq
            (by rw [div_eq_mul_inv, Real.mul_rpow hpos.le (inv_nonneg.mpr Real.pi_pos.le),
              Real.inv_rpow Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, inv_inv, mul_comm]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs hint_rhs] at hmono
      simp only [add_zero] at hmono
      have hsub_eq : Real.pi ^ p * ((1 - a + Real.pi) ^ (1 - p) / (1 - p)) -
          Real.pi ^ p * ((1 - a) ^ (1 - p) / (1 - p)) =
          Real.pi ^ p * ((1 - a) ^ (1 - p) / (p - 1) - (1 - a + Real.pi) ^ (1 - p) / (p - 1)) := by
        field_simp [hp1.ne', (by linarith : 1 - p ≠ 0)]; ring
      rw [hsub_eq] at hmono; exact hmono.trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (div_nonneg (Real.rpow_nonneg (by linarith [Real.pi_pos]) _) hp1.le))
        (by positivity))
    rw [Real.circleAverage_def, smul_eq_mul, ← hshift, hsplit_int]
    have hpi_pow : Real.pi ^ p = Real.pi * Real.pi ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one]
    calc (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..Real.pi, ‖1 - (a : ℂ) * circleMap 0 1 θ‖ ^ (-p))
        ≤ (2 * Real.pi)⁻¹ * (2 * (Real.pi ^ p * ((1 - a) ^ (1 - p) / (p - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le zero_le_two) (by positivity)
      _ = (Real.pi ^ (p - 1) / (p - 1)) * (1 - a) ^ (1 - p) := by
          rw [hpi_pow]; field_simp [Real.pi_pos.ne', hp1.ne']
      _ ≤ max (2 ^ p) (Real.pi ^ (p - 1) / (p - 1)) * (1 - a) ^ (1 - p) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1a.le _)
private lemma one_le_log_exp_one_div_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 ≤ Real.log (Real.exp 1 / (1 - t)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hdiv : Real.exp 1 ≤ Real.exp 1 / (1 - t) :=
    (le_div_iff₀ h1t).mpr (by have := Real.add_one_le_exp (1 : ℝ); nlinarith)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 / (1 - t)) := Real.log_le_log (Real.exp_pos 1) hdiv
private lemma preimage_one_sub_Ioo (a : ℝ) : (fun r : ℝ ↦ 1 - r) ⁻¹' Ioo 0 (1 - a) = Ioo a 1 := by
  ext r; simp only [mem_preimage, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma integrableOn_one_sub_rpow_Ioo {α a : ℝ} (hα : -1 < α) (ha : a < 1) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α) (Ioo a 1) volume := by
  rw [IntegrableOn, ← preimage_one_sub_Ioo a]
  exact ((Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).integrableOn_comp_preimage
    (Homeomorph.subLeft 1).measurableEmbedding).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ha)).mpr hα)
private lemma setIntegral_one_sub_rpow_Ioo {α a : ℝ} (hα : -1 < α) (ha : a < 1) :
    ∫ r in Ioo a 1, (1 - r) ^ α = (1 - a) ^ (α + 1) / (α + 1) := by
  have heq := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (Homeomorph.subLeft 1).measurableEmbedding (fun x : ℝ ↦ x ^ α) (Ioo 0 (1 - a))
  rw [← preimage_one_sub_Ioo a, heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr ha.le),
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]
private lemma integrableOn_one_sub_rpow_mul_one_sub_mul_rpow_Ioo {p t : ℝ} (hp : 1 < p)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p))
      (Ioo (0 : ℝ) 1) volume := by
  have hcont2 : ContinuousOn (fun r : ℝ ↦ (1 - t * r) ^ (1 - p)) (Icc 0 1) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
      fun r hr ↦ Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - t * r).ne')
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  refine ((integrableOn_one_sub_rpow_Ioo (α := p - 2) (by linarith) zero_lt_one).mul_const M).mono'
    (((continuous_const.sub continuous_id).measurable.pow_const (p - 2)).mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).measurable.pow_const
        (1 - p))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2
  have h1tr : 0 ≤ 1 - t * r := by nlinarith
  have h1r : 0 ≤ 1 - r := by linarith
  have hb : (1 - t * r) ^ (1 - p) ≤ M := by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg h1tr (1 - p))] using hM r (Ioo_subset_Icc_self hr)
  rw [Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg h1r (p - 2)) (Real.rpow_nonneg h1tr (1 - p)))]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h1r (p - 2))

private lemma radial_one_sub_rpow_mul_one_sub_mul_rpow_le {p t : ℝ} (hp : 1 < p)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p) ≤
      (p / (p - 1)) * Real.log (Real.exp 1 / (1 - t)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hL_ge : 1 ≤ Real.log (Real.exp 1 / (1 - t)) := one_le_log_exp_one_div_one_sub ht0 ht1
  have hint_full : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p))
      (Icc 0 1) volume :=
    (integrableOn_one_sub_rpow_mul_one_sub_mul_rpow_Ioo hp ht0.le ht1).congr_set_ae
      Ioo_ae_eq_Icc.symm
  have hint_0t : ∫ r in (0 : ℝ)..t, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p) ≤
      Real.log (Real.exp 1 / (1 - t)) := by
    have hcont_0t :
        ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p)) (Icc 0 t) :=
      ((continuous_const.sub continuous_id).continuousOn.rpow_const fun r hr ↦
        Or.inl (by linarith [hr.2] : 0 < 1 - r).ne').mul
        ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
          fun r hr ↦ Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - t * r).ne')
    have hcont_inv : ContinuousOn (fun r : ℝ ↦ (1 - r)⁻¹) (Icc 0 t) :=
      ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        fun r hr ↦ by linarith [hr.2]
    have hmono : ∫ r in (0 : ℝ)..t, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p) ≤
        ∫ r in (0 : ℝ)..t, (1 - r)⁻¹ := intervalIntegral.integral_mono_on ht0.le
      (hcont_0t.intervalIntegrable_of_Icc ht0.le) (hcont_inv.intervalIntegrable_of_Icc ht0.le)
      (fun r hr ↦ by
        have h1r : 0 < 1 - r := by linarith [hr.2]
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hr.2]) (by linarith))
          (Real.rpow_nonneg h1r.le (p - 2))).trans_eq
          (by rw [← Real.rpow_add h1r, show p - 2 + (1 - p) = -1 by ring, Real.rpow_neg_one]))
    have hderiv_inv : ∀ r ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) ((1 - r)⁻¹) r := fun r hr ↦ by
      rw [uIcc_of_le (a := (0 : ℝ)) ht0.le] at hr
      exact hasDerivAt_neg_log_one_sub (by linarith [hr.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv
      (hcont_inv.intervalIntegrable_of_Icc ht0.le)] at hmono
    simp only [sub_zero, Real.log_one, neg_zero] at hmono
    have hlog_le : -Real.log (1 - t) ≤ Real.log (Real.exp 1 / (1 - t)) := by
      rw [← Real.log_inv]; refine Real.log_le_log (inv_pos.mpr h1t) ?_
      rw [inv_eq_one_div, div_le_div_iff₀ h1t h1t]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
    exact hmono.trans hlog_le
  have hint_t1 : ∫ r in t..1, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p) ≤
      (p - 1)⁻¹ * Real.log (Real.exp 1 / (1 - t)) := by
    rw [intervalIntegral.integral_of_le ht1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc ∫ r in Ioo t 1, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p)
        ≤ ∫ r in Ioo t 1, (1 - t) ^ (1 - p) * (1 - r) ^ (p - 2) := setIntegral_mono_on
            (hint_full.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht0.le)))
            ((integrableOn_one_sub_rpow_Ioo (by linarith) ht1).const_mul _) measurableSet_Ioo
            fun r hr ↦ by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos h1t (by nlinarith [hr.1, hr.2]) (by linarith))
                (Real.rpow_nonneg (by linarith [hr.2]) (p - 2))
      _ = (1 - t) ^ (1 - p) * ∫ r in Ioo t 1, (1 - r) ^ (p - 2) := integral_const_mul _ _
      _ = (p - 1)⁻¹ := by
          rw [setIntegral_one_sub_rpow_Ioo (by linarith) ht1, show p - 2 + 1 = p - 1 by ring,
            ← mul_div_assoc, ← Real.rpow_add h1t, show 1 - p + (p - 1) = 0 by ring,
            Real.rpow_zero, one_div]
      _ ≤ (p - 1)⁻¹ * Real.log (Real.exp 1 / (1 - t)) :=
          le_mul_of_one_le_right (inv_nonneg.mpr hp1.le) hL_ge
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).mpr
        (hint_full.mono_set (Icc_subset_Icc_right ht1.le)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht1.le).mpr
        (hint_full.mono_set (Icc_subset_Icc_left ht0.le)))]
  calc (∫ r in (0 : ℝ)..t, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p)) +
        ∫ r in t..1, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p)
      ≤ Real.log (Real.exp 1 / (1 - t)) + (p - 1)⁻¹ * Real.log (Real.exp 1 / (1 - t)) :=
        add_le_add hint_0t hint_t1
    _ = (1 + (p - 1)⁻¹) * Real.log (Real.exp 1 / (1 - t)) := by ring
    _ = (p / (p - 1)) * Real.log (Real.exp 1 / (1 - t)) := by congr 1; field_simp [hp1.ne']; ring
private lemma integrable_one_sub_ofReal_mul_rpow_neg_diskAreaMeasure {p t : ℝ} (hp : 1 < p)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Integrable (fun z ↦ ‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2)) diskAreaMeasure := by
  rw [integrable_diskAreaMeasure_iff]
  have hden_cont : ContinuousOn (fun z : ℂ ↦ ‖1 - (t : ℂ) * z‖ ^ (-p)) (closedBall (0 : ℂ) 1) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.norm.rpow_const
      fun z hz ↦ Or.inl (by
        dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]
        have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
        have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
        rw [norm_one, norm_mul, _root_.Complex.norm_of_nonneg ht0] at h1; nlinarith))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hden_cont
  have _ : Fact (-1 < p - 2) := ⟨by linarith⟩
  have hw_int := integrable_diskAreaMeasure_iff.mp
    (integrable_one_sub_norm_sq_rpow_diskAreaMeasure (p - 2))
  refine (hw_int.const_mul M).mono'
    (((continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable.pow_const
      (-p)).mul ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const
      (p - 2))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := (one_sub_norm_sq_pos hz).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) (-p))
    (Real.rpow_nonneg h1z2 (p - 2)))]
  have hb := hM z (ball_subset_closedBall hz)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (-p))] at hb
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg h1z2 (p - 2))
private lemma norm_deriv_logTestFun_rpow_mul_le {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Ioo (1 / 2 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (logTestFun p t) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ≤ (Real.log (Real.exp 1 / (1 - t)))⁻¹ *
        (‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have ht0 : 0 < t := by linarith [ht.1]
  let L : ℝ := Real.log (Real.exp 1 / (1 - t))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (one_le_log_exp_one_div_one_sub ht0 ht.2)
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [(hasDerivAt_logTestFun ht0.le ht.2 hz).deriv, norm_mul, norm_div,
    _root_.Complex.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _),
    _root_.Complex.norm_of_nonneg ht0.le,
    Real.mul_rpow (Real.rpow_nonneg hL_pos.le _) (div_nonneg ht0.le (norm_nonneg _)),
    ← Real.rpow_mul hL_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one,
    div_eq_mul_inv, Real.mul_rpow ht0.le (inv_nonneg.mpr (norm_nonneg _)),
    Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  calc L⁻¹ * (t ^ p * ‖1 - (t : ℂ) * z‖ ^ (-p)) * (1 - ‖z‖ ^ 2) ^ (p - 2)
      ≤ L⁻¹ * (1 * ‖1 - (t : ℂ) * z‖ ^ (-p)) * (1 - ‖z‖ ^ 2) ^ (p - 2) := by
        gcongr; exact Real.rpow_le_one ht0.le ht.2.le hp0.le
    _ = L⁻¹ * (‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2)) := by ring
private lemma integrable_deriv_logTestFun_rpow {p t : ℝ} (hp : 1 < p) (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    Integrable (fun z ↦ ‖deriv (logTestFun p t) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2))
      diskAreaMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdom_int :=
    integrable_one_sub_ofReal_mul_rpow_neg_diskAreaMeasure hp (by linarith [ht.1]) ht.2
  have hc : ContinuousOn (fun z : ℂ ↦
      ‖deriv (logTestFun p t) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2)) (ball (0 : ℂ) 1) :=
    (((differentiableOn_logTestFun p ht).deriv isOpen_ball).continuousOn.norm.rpow_const
      fun _ _ ↦ Or.inr hp0.le).mul
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
        Or.inl (one_sub_norm_sq_pos hz).ne')
  refine (hdom_int.const_mul (Real.log (Real.exp 1 / (1 - t)))⁻¹).mono'
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hc) ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le (p - 2)))]
  exact norm_deriv_logTestFun_rpow_mul_le hp ht hz
private lemma integral_deriv_logTestFun_rpow_le {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    ∫ z, ‖deriv (logTestFun p t) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure ≤
      2 * max 1 (2 ^ (p - 2)) * max (2 ^ p) (Real.pi ^ (p - 1) / (p - 1)) * (p / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2; let L : ℝ := Real.log (Real.exp 1 / (1 - t))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (one_le_log_exp_one_div_one_sub ht0 ht1)
  let K₁ : ℝ := 2 * max 1 (2 ^ (p - 2)); let K₂ : ℝ := max (2 ^ p) (Real.pi ^ (p - 1) / (p - 1))
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hrad_int :=
    (integrableOn_one_sub_rpow_mul_one_sub_mul_rpow_Ioo hp ht0.le ht1).const_mul (K₁ * K₂)
  have hdom_int := integrable_one_sub_ofReal_mul_rpow_neg_diskAreaMeasure hp ht0.le ht1
  have hdom_polar : ∫ z, ‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure ≤
      K₁ * K₂ * (p / (p - 1)) * L := by
    rw [integral_diskAreaMeasure_eq_integral_circleAverage_real hdom_int]
    calc ∫ r in Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage
              (fun z ↦ ‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2)) 0 r
        ≤ ∫ r in Ioo (0 : ℝ) 1, K₁ * K₂ * ((1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p)) := by
          refine setIntegral_mono_on (integrableOn_radial_circleAverage hdom_int) hrad_int
            measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
          have havg_w : Real.circleAverage
              (fun z ↦ ‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2)) 0 r =
              (1 - r ^ 2) ^ (p - 2) *
                Real.circleAverage (fun z ↦ ‖1 - (t : ℂ) * z‖ ^ (-p)) 0 r := by
            rw [← smul_eq_mul, ← Real.circleAverage_smul]
            refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
            have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
            simp [hwn, smul_eq_mul, mul_comm]
          have havg_dil : Real.circleAverage (fun z ↦ ‖1 - (t : ℂ) * z‖ ^ (-p)) 0 r =
              Real.circleAverage (fun z ↦ ‖1 - ((t * r : ℝ) : ℂ) * z‖ ^ (-p)) 0 1 := by
            rw [Real.circleAverage_def, Real.circleAverage_def]; congr 2; ext θ
            simp only [circleMap, zero_add, _root_.Complex.ofReal_one, one_mul,
              _root_.Complex.ofReal_mul, mul_assoc]
          have hfr := circleAverage_norm_one_sub_mul_rpow_neg_le hp
            (mul_nonneg ht0.le hr0.le) (by nlinarith)
          have hw_le : 2 * r * (1 - r ^ 2) ^ (p - 2) ≤ K₁ * (1 - r) ^ (p - 2) := by
            have h1r : 0 < 1 - r := sub_pos.mpr hr1
            have h1pr : (1 + r) ^ (p - 2) ≤ max 1 (2 ^ (p - 2)) := by
              by_cases hp2 : 0 ≤ p - 2
              · exact (Real.rpow_le_rpow (by linarith) (by linarith) hp2).trans (le_max_right _ _)
              · push Not at hp2
                exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) hp2.le).trans_eq
                  (Real.one_rpow _)).trans (le_max_left _ _)
            dsimp only [K₁]
            rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.mul_rpow (by linarith) h1r.le]
            exact (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h1pr
              (Real.rpow_nonneg h1r.le (p - 2))) (by positivity) zero_le_two).trans_eq (by ring)
          rw [havg_w, havg_dil]
          calc 2 * r * ((1 - r ^ 2) ^ (p - 2) *
                  Real.circleAverage (fun z ↦ ‖1 - ((t * r : ℝ) : ℂ) * z‖ ^ (-p)) 0 1)
              = (2 * r * (1 - r ^ 2) ^ (p - 2)) *
                  Real.circleAverage (fun z ↦ ‖1 - ((t * r : ℝ) : ℂ) * z‖ ^ (-p)) 0 1 := by ring
            _ ≤ (K₁ * (1 - r) ^ (p - 2)) * (K₂ * (1 - t * r) ^ (1 - p)) :=
                mul_le_mul hw_le hfr (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦
                  Real.rpow_nonneg (norm_nonneg _) (-p)) (by positivity)
            _ = K₁ * K₂ * ((1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p)) := by ring
      _ = K₁ * K₂ * ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (p - 2) * (1 - t * r) ^ (1 - p) :=
          integral_const_mul _ _
      _ ≤ K₁ * K₂ * ((p / (p - 1)) * L) := mul_le_mul_of_nonneg_left
            (radial_one_sub_rpow_mul_one_sub_mul_rpow_le hp ht0 ht1) (by positivity)
      _ = K₁ * K₂ * (p / (p - 1)) * L := by ring
  calc ∫ z, ‖deriv (logTestFun p t) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure
      ≤ ∫ z, L⁻¹ * (‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2)) ∂diskAreaMeasure :=
        integral_mono_ae (integrable_deriv_logTestFun_rpow hp ht) (hdom_int.const_mul L⁻¹)
          (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ norm_deriv_logTestFun_rpow_mul_le hp ht hz)
    _ = L⁻¹ * ∫ z, ‖1 - (t : ℂ) * z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure :=
        integral_const_mul _ _
    _ ≤ L⁻¹ * (K₁ * K₂ * (p / (p - 1)) * L) :=
        mul_le_mul_of_nonneg_left hdom_polar (inv_nonneg.mpr hL_pos.le)
    _ = K₁ * K₂ * (p / (p - 1)) := by field_simp [hL_pos.ne']

/-- For `1 < p` and `t ∈ Ioo (1 / 2 : ℝ) 1`, `PaperLib.Complex.logTestFun p t` satisfies
`PaperLib.Complex.SatisfiesBesovBound p`. -/
theorem satisfiesBesovBound_logTestFun {p t : ℝ} (hp : 1 < p) (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    SatisfiesBesovBound p (logTestFun p t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have _ : Fact (1 < p) := ⟨hp⟩
  rw [satisfiesBesovBound_iff]
  have hsm : AEStronglyMeasurable (deriv (logTestFun p t)) (weightedDiskAreaMeasure (p - 2)) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      ((differentiableOn_logTestFun p ht).deriv isOpen_ball).continuousOn
  rw [← integrable_norm_rpow_iff hsm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, integrable_weightedDiskAreaMeasure_iff]
  exact (integrable_deriv_logTestFun_rpow hp ht).congr
    (Eventually.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])

namespace DiskBesovSpace

/-- The normalized logarithmic test element `logTestBesov p ht : DiskBesovSpace p` ($1 < p$,
`t ∈ Ioo (1 / 2 : ℝ) 1`) realized from `PaperLib.Complex.logTestFun p t`. -/
def logTestBesov (p : ℝ) [Fact (1 < p)] {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) : DiskBesovSpace p :=
  mkOfDifferentiableOn p (logTestFun p t) (differentiableOn_logTestFun p ht)
    (satisfiesBesovBound_logTestFun (Fact.out : 1 < p) ht)

/-- Evaluation of `DiskBesovSpace.logTestBesov` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem logTestBesov_apply_of_mem {p : ℝ} {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) [Fact (1 < p)]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : logTestBesov p ht z =
      ((Real.log (Real.exp 1 / (1 - t))) ^ (-(1 / p)) : ℝ) *
        (-_root_.Complex.log (1 - (t : ℂ) * z)) := by
  dsimp only [logTestBesov]
  rw [mkOfDifferentiableOn_of_mem _ _ _ _ hz, logTestFun_apply_of_mem p t hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `DiskBesovSpace.logTestBesov` vanishes. -/
@[grind =]
theorem logTestBesov_apply_of_notMem {p : ℝ} {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) [Fact (1 < p)]
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : logTestBesov p ht z = 0 := by
  dsimp only [logTestBesov]; exact mkOfDifferentiableOn_of_notMem _ _ _ _ hz

/-- Every `logTestBesov p ht` vanishes at the origin `0`. -/
@[grind =]
theorem logTestBesov_apply_zero {p : ℝ} {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) [Fact (1 < p)] :
    logTestBesov p ht 0 = 0 := by simp [logTestBesov_apply_of_mem ht (mem_ball_self zero_lt_one)]

/-- Uniform norm boundedness of `logTestBesov p ht` ($t \in (1/2, 1)$, $1 < p < \infty$). -/
theorem norm_logTestBesov_le (p : ℝ) [Fact (1 < p)] :
    ∃ C > 0, ∀ t ∈ Ioo (1 / 2 : ℝ) 1, ∀ (ht : t ∈ Ioo (1 / 2 : ℝ) 1), ‖logTestBesov p ht‖ ≤ C := by
  have hp : 1 < p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let M : ℝ := 2 * max 1 (2 ^ (p - 2)) * max (2 ^ p) (Real.pi ^ (p - 1) / (p - 1)) * (p / (p - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (by positivity))
  refine ⟨M ^ (1 / p), Real.rpow_pos_of_pos hM_pos _, fun t _ ht ↦ ?_⟩
  rw [norm_eq_add_derivWeightedBergman, logTestBesov_apply_zero, norm_zero, zero_add]
  have hpow : ‖(logTestBesov p ht).derivWeightedBergman‖ ^ p =
      ∫ z, ‖deriv (logTestFun p t) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ∂diskAreaMeasure := by
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure]
    refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hev : (logTestBesov p ht : ℂ → ℂ) =ᶠ[𝓝 z] logTestFun p t :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        rw [logTestBesov_apply_of_mem ht hw, logTestFun_apply_of_mem p t hw]
    dsimp only; rw [derivWeightedBergman_apply_of_mem _ hz, hev.deriv_eq]
  have hnorm : ‖(logTestBesov p ht).derivWeightedBergman‖ =
      (‖(logTestBesov p ht).derivWeightedBergman‖ ^ p) ^ (1 / p) := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hnorm, hpow]
  exact Real.rpow_le_rpow (integral_nonneg_of_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _)))
    (integral_deriv_logTestFun_rpow_le hp ht) (by positivity)

/-- Uniform convergence to `0` of `PaperLib.Complex.logTestFun p t` on every compact subset
`K ⊆ Metric.ball (0 : ℂ) 1` as `t → 1⁻`. -/
theorem tendstoUniformlyOn_logTestFun (p : ℝ) [Fact (1 < p)]
    {K : Set ℂ} (hKsub : K ⊆ ball (0 : ℂ) 1) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t : ℝ ↦ fun z : ℂ ↦ logTestFun p t z) 0 (𝓝[<] (1 : ℝ)) K := by
  have hp : 1 < p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans hp
  rcases K.eq_empty_or_nonempty with rfl | hKne; · simp [TendstoUniformlyOn]
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hR1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀); let S : Set ℂ := closedBall (1 : ℂ) ‖z₀‖
  have hS_sub : S ⊆ slitPlane := fun w hw ↦ Or.inl (by
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre : (1 - w).re ≤ ‖1 - w‖ := _root_.Complex.re_le_norm _
    rw [norm_sub_rev] at hre; simp only [sub_re, one_re] at hre; linarith)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) ‖z₀‖).exists_bound_of_continuousOn fun w hw ↦
    ((_root_.Complex.differentiableAt_log (hS_sub hw)).continuousAt.neg.norm).continuousWithinAt
  let M : ℝ := max B 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; let E : ℝ := Real.exp ((M / ε) ^ p)
  have hE_pos : 0 < E := Real.exp_pos _
  filter_upwards [Ioo_mem_nhdsLT (max_lt (by norm_num : (1 / 2 : ℝ) < 1)
    (by linarith [div_pos (Real.exp_pos 1) hE_pos] : 1 - Real.exp 1 / E < 1))] with t ht z hz
  have ht0 : 0 < t := by linarith [lt_of_le_of_lt (le_max_left _ _) ht.1]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have ht_exp : 1 - Real.exp 1 / E < t := lt_of_le_of_lt (le_max_right _ _) ht.1
  have hL_gt : (M / ε) ^ p < Real.log (Real.exp 1 / (1 - t)) := by
    rw [← Real.log_exp ((M / ε) ^ p)]; refine Real.log_lt_log hE_pos ?_
    rw [lt_div_iff₀ h1t]; exact (lt_div_iff₀' hE_pos).mp (by linarith)
  have hL_pos : 0 < Real.log (Real.exp 1 / (1 - t)) := lt_of_le_of_lt (by positivity) hL_gt
  have hlog_mem : 1 - (t : ℂ) * z ∈ S := by
    simp only [S, mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      _root_.Complex.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans (hmax hz)
  have hlog_bd : ‖-_root_.Complex.log (1 - (t : ℂ) * z)‖ ≤ M := by
    have hb := hB _ hlog_mem; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  have hcoeff_lt : Real.log (Real.exp 1 / (1 - t)) ^ (-(1 / p)) < ε / M := by
    rw [Real.rpow_neg hL_pos.le,
      inv_lt_comm₀ (Real.rpow_pos_of_pos hL_pos _) (by positivity), inv_div]
    calc M / ε = ((M / ε) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ < Real.log (Real.exp 1 / (1 - t)) ^ (1 / p) :=
          Real.rpow_lt_rpow (by positivity) hL_gt (by positivity)
  rw [Pi.zero_apply, dist_zero_left, logTestFun_apply_of_mem p t (hKsub hz), norm_mul,
    _root_.Complex.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)]
  calc Real.log (Real.exp 1 / (1 - t)) ^ (-(1 / p)) * ‖-_root_.Complex.log (1 - (t : ℂ) * z)‖
      ≤ Real.log (Real.exp 1 / (1 - t)) ^ (-(1 / p)) * M :=
        mul_le_mul_of_nonneg_left hlog_bd (Real.rpow_nonneg hL_pos.le _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hcoeff_lt hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Locally uniform convergence to `0` of `PaperLib.Complex.logTestFun p t` on
`Metric.ball (0 : ℂ) 1` as `t → 1⁻` ($1 < p < \infty$). -/
theorem tendsto_logTestBesov_locallyUniformly (p : ℝ) [Fact (1 < p)] :
    ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∀ ε > 0, ∃ δ ∈ Ioo (1 / 2 : ℝ) 1, ∀ t ∈ Ioo δ 1, ∀ z ∈ K,
        ‖logTestFun p t z‖ < ε := by
  intro K hKsub hK ε hε
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_logTestFun (p := p) hKsub hK) ε hε)
  refine ⟨max (3 / 4) (1 - r / 2), ⟨by norm_num, max_lt (by norm_num) (by linarith)⟩,
    fun t ht z hz ↦ ?_⟩
  have ht_lo : 1 - r / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
  simpa [dist_zero_left] using hr ⟨(show t ∈ ball (1 : ℝ) r by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2], by linarith⟩), ht.2⟩ z hz

end DiskBesovSpace

end LogTestFamily

/-! ### 4. Non-Membership of $\log(1 - z)$ in $B_p(\mathbb{D})$ -/

section SharpnessNonMembership

/-- For every `1 < p`, `z ↦ _root_.Complex.log (1 - z)` belongs to `DiskBlochSpace` yet fails
`PaperLib.Complex.SatisfiesBesovBound p`. -/
theorem not_satisfiesBesovBound_log_one_sub {p : ℝ} (hp : 1 < p) :
    ¬ SatisfiesBesovBound p (fun z : ℂ ↦ _root_.Complex.log (1 - z)) := by
  intro hmem; have hp0 : 0 < p := zero_lt_one.trans hp; have _ : Fact (1 < p) := ⟨hp⟩
  rw [satisfiesBesovBound_iff] at hmem
  have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le, integrable_weightedDiskAreaMeasure_iff,
    integrable_diskAreaMeasure_iff] at hint
  have hderiv_ball : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv (fun w : ℂ ↦ _root_.Complex.log (1 - w)) z‖ ^ p = ‖1 - z‖ ^ (-p) := fun z hz ↦ by
    have hslit : 1 - z ∈ slitPlane := Or.inl (by
      simp only [sub_re, one_re]
      linarith [mem_ball_zero_iff.mp hz, _root_.Complex.re_le_norm z])
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    rw [(HasDerivAt.clog hlin hslit).deriv, neg_div, norm_neg, norm_div, norm_one, one_div,
      Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  have hdom_ball : IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-p) * (1 - ‖z‖ ^ 2) ^ (p - 2))
      (ball (0 : ℂ) 1) volume :=
    hint.congr_fun (fun z hz ↦ by simp [smul_eq_mul, hderiv_ball z hz, mul_comm])
      isOpen_ball.measurableSet
  have hball1 : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-p) * (1 - ‖1 - w‖ ^ 2) ^ (p - 2))
      (ball (1 : ℂ) 1) volume := by
    have hpre : (fun w : ℂ ↦ 1 - w) ⁻¹' ball (0 : ℂ) 1 = ball (1 : ℂ) 1 := by
      ext w; simp [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [IntegrableOn, ← hpre]
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) (1 : ℂ)
    have hemb := (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding
    exact ((hmp.integrableOn_comp_preimage hemb).mpr hdom_ball).congr_fun (fun w _ ↦ by simp)
      (isOpen_ball.measurableSet.preimage hemb.measurable)
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (-(Real.pi / 3)) (Real.pi / 3)
  have hS_sub : S ⊆ _root_.Complex.polarCoord.target := fun ⟨r, θ⟩ ⟨⟨hr0, _⟩, ⟨hθ1, hθ2⟩⟩ ↦
    ⟨hr0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hS_cos : ∀ q ∈ S, 1 / 2 < Real.cos q.2 := fun q hq ↦ by
    have habs : |q.2| < Real.pi / 3 := abs_lt.mpr hq.2; rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs.trans (by linarith [Real.pi_pos])).le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
  have hS_normSq : ∀ q ∈ S,
      1 - ‖1 - _root_.Complex.polarCoord.symm q‖ ^ 2 =
        2 * q.1 * Real.cos q.2 - q.1 ^ 2 := fun q _ ↦ by
    rw [← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply,
      _root_.Complex.polarCoord_symm_apply]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_im, add_im,
      sub_im, one_im]; nlinarith [Real.sin_sq_add_cos_sq q.2]
  have hS_maps : ∀ q ∈ S, _root_.Complex.polarCoord.symm q ∈ ball (1 : ℂ) 1 := fun q hq ↦ by
    rw [mem_ball, dist_eq_norm, norm_sub_rev, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    have hns := hS_normSq q hq; have hcos := hS_cos q hq
    have hr0 : 0 < q.1 := hq.1.1; have hr1 : q.1 < 1 / 2 := hq.1.2; nlinarith
  let c : ℝ := min ((2 : ℝ) ^ (p - 2)) 1 * min 1 ((1 / 2 : ℝ) ^ (p - 2))
  have hc_pos : 0 < c := mul_pos (lt_min (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_one)
    (lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _))
  have hfin : ∫⁻ w in ball (1 : ℂ) 1,
      ENNReal.ofReal (‖w‖ ^ (-p) * (1 - ‖1 - w‖ ^ 2) ^ (p - 2)) < ∞ := by
    have hhf := hball1.hasFiniteIntegral; rw [hasFiniteIntegral_def] at hhf
    refine (setLIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ ?_).trans_lt hhf
    have h1w : 0 < 1 - ‖1 - w‖ ^ 2 := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw; nlinarith [norm_nonneg (1 - w)]
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg h1w.le _))]
  have hlow_lt : ∫⁻ q in S, ENNReal.ofReal (c * q.1 ^ (-1 : ℝ)) < ∞ := by
    have hle : ∫⁻ q in S, ENNReal.ofReal (c * q.1 ^ (-1 : ℝ)) ≤
        ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-p) * (1 - ‖1 - w‖ ^ 2) ^ (p - 2)) := by
      calc ∫⁻ q in S, ENNReal.ofReal (c * q.1 ^ (-1 : ℝ))
          = ∫⁻ q in _root_.Complex.polarCoord.target,
              S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (c * q.1 ^ (-1 : ℝ))) q := by
            rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
              inter_eq_left.mpr hS_sub]
        _ ≤ ∫⁻ q in _root_.Complex.polarCoord.target,
              ENNReal.ofReal q.1 • (ball (1 : ℂ) 1).indicator
                (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ (-p) * (1 - ‖1 - w‖ ^ 2) ^ (p - 2)))
                (_root_.Complex.polarCoord.symm q) := by
            refine setLIntegral_mono' _root_.Complex.polarCoord.open_target.measurableSet
              fun q _ ↦ ?_
            by_cases hqS : q ∈ S
            · have hr0 : 0 < q.1 := hqS.1.1; have hr1 : q.1 < 1 / 2 := hqS.1.2
              have hcos := hS_cos q hqS; have hns := hS_normSq q hqS
              have hns_lo : q.1 * (1 - q.1) ≤ 1 - ‖1 - _root_.Complex.polarCoord.symm q‖ ^ 2 := by
                rw [hns]; nlinarith
              have hns_hi : 1 - ‖1 - _root_.Complex.polarCoord.symm q‖ ^ 2 ≤ 2 * q.1 := by
                rw [hns]; nlinarith [Real.cos_le_one q.2, sq_nonneg q.1]
              have hns_pos : 0 < 1 - ‖1 - _root_.Complex.polarCoord.symm q‖ ^ 2 :=
                lt_of_lt_of_le (mul_pos hr0 (by linarith)) hns_lo
              have hw_pow : c * q.1 ^ (p - 2) ≤
                  (1 - ‖1 - _root_.Complex.polarCoord.symm q‖ ^ 2) ^ (p - 2) := by
                by_cases hp2 : 0 ≤ p - 2
                · have h1q1 : 0 ≤ 1 - q.1 := by linarith
                  have h1 : q.1 ^ (p - 2) * (1 - q.1) ^ (p - 2) ≤
                      (1 - ‖1 - _root_.Complex.polarCoord.symm q‖ ^ 2) ^ (p - 2) :=
                    (Real.mul_rpow hr0.le h1q1).symm.trans_le
                      (Real.rpow_le_rpow (mul_nonneg hr0.le h1q1) hns_lo hp2)
                  have hc1 : c ≤ (1 - q.1) ^ (p - 2) :=
                    (mul_le_of_le_one_left (le_min zero_le_one (Real.rpow_nonneg (by norm_num) _))
                      (min_le_right _ _)).trans ((min_le_right _ _).trans
                      (Real.rpow_le_rpow (by norm_num) (by linarith) hp2))
                  exact (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hr0.le _)).trans
                    (by rw [mul_comm]; exact h1)
                · push Not at hp2
                  have h1 := (Real.mul_rpow zero_le_two hr0.le).symm.trans_le
                    (Real.rpow_le_rpow_of_nonpos hns_pos hns_hi hp2.le)
                  have hc2 : c ≤ (2 : ℝ) ^ (p - 2) :=
                    (mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _)
                      (min_le_left _ _)).trans'
                      (mul_le_mul_of_nonneg_right (min_le_left _ _)
                        (le_min zero_le_one (Real.rpow_nonneg (by norm_num) _)))
                  exact (mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hr0.le _)).trans h1
              rw [indicator_of_mem hqS, indicator_of_mem (hS_maps q hqS), smul_eq_mul,
                _root_.Complex.norm_polarCoord_symm, abs_of_pos hr0, ← ENNReal.ofReal_mul hr0.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hr_exp : q.1 * (q.1 ^ (-p) * (c * q.1 ^ (p - 2))) = c * q.1 ^ (-1 : ℝ) := by
                rw [show q.1 * (q.1 ^ (-p) * (c * q.1 ^ (p - 2))) =
                  c * (q.1 ^ (1 : ℝ) * q.1 ^ (-p) * q.1 ^ (p - 2)) by rw [Real.rpow_one]; ring,
                  ← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 2; ring
              exact hr_exp.symm.trans_le (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hw_pow (Real.rpow_nonneg hr0.le _)) hr0.le)
            · rw [indicator_of_notMem hqS]; exact bot_le
        _ = ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-p) * (1 - ‖1 - w‖ ^ 2) ^ (p - 2)) :=
            (_root_.Complex.lintegral_comp_polarCoord_symm (fun w ↦ (ball (1 : ℂ) 1).indicator
              (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-p) * (1 - ‖1 - w‖ ^ 2) ^ (p - 2))) w)).trans
              (lintegral_indicator isOpen_ball.measurableSet _)
    exact hle.trans_lt hfin
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hlow_lt
  have hm_prod : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (c * q.1 ^ (-1 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))
  rw [lintegral_prod _ hm_prod.aemeasurable] at hlow_lt
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add] at hlow_lt
  have hm_rad : Measurable (fun r : ℝ ↦ ENNReal.ofReal (c * r ^ (-1 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  rw [lintegral_mul_const _ hm_rad] at hlow_lt
  have hpi3 : ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hrad_lt : ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (c * r ^ (-1 : ℝ)) < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.top_mul hpi3] at hlow_lt
    exact lt_irrefl ⊤ hlow_lt
  have hrad_int : IntegrableOn (fun r : ℝ ↦ c * r ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume := by
    refine ⟨(measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans_lt hrad_lt
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hr.1.le (-1)))]
  have hinv_int : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    IntegrableOn.congr_fun (hrad_int.const_mul c⁻¹)
      (fun r _ ↦ by simp [hc_pos.ne']) measurableSet_Ioo
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos one_pos)).mp hinv_int]

end SharpnessNonMembership

/-! ### 5. Sequential Compactness / Montel Extraction on $B_p(\mathbb{D})$ -/

namespace DiskBesovSpace
section MontelExtraction

/-- **Sequential compactness / Montel extraction on `DiskBesovSpace p`** ($1 < p < \infty$):
every norm-bounded sequence `u : ℕ → DiskBesovSpace p` admits a strictly monotone subsequence
`u ∘ φ` and an element `u₀ : DiskBesovSpace p` such that `u (φ n)` converges locally uniformly
on `Metric.ball (0 : ℂ) 1` to `u₀`. -/
theorem exists_subseq_tendstoLocallyUniformly_of_isBounded (p : ℝ) [Fact (1 < p)]
    {u : ℕ → DiskBesovSpace p} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (φ : ℕ → ℕ) (u₀ : DiskBesovSpace p), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n z ↦ u (φ n) z) u₀ atTop (ball (0 : ℂ) 1) := by
  have hp : 1 < p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu; let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have huM : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ (hM₀ _ (mem_range_self n)).trans (le_max_left _ _)
  have hb : TauCeti.IsLocallyBoundedOn (fun n (z : ℂ) ↦ u n z) (ball (0 : ℂ) 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKsub hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hz ↦ hz.elim⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have h1R2 : 0 < 1 - ‖z₀‖ ^ 2 := one_sub_norm_sq_pos (hKsub hz₀)
    refine ⟨(1 + (p - 1) ^ (1 / p) * (1 - ‖z₀‖ ^ 2)⁻¹) * M, fun n z hz ↦ ?_⟩
    have hrz : (1 - ‖z‖ ^ 2)⁻¹ ≤ (1 - ‖z₀‖ ^ 2)⁻¹ :=
      inv_anti₀ h1R2 (by nlinarith [norm_nonneg z, norm_nonneg z₀, show ‖z‖ ≤ ‖z₀‖ from hmax hz])
    exact ((u n).norm_eval_le (hKsub hz)).trans (by gcongr; exact huM n)
  obtain ⟨φ, g, hφ_mono, hg_diff, hloc⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (u n).differentiableOn) hb
  have hderiv_tend : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ deriv (u (φ n)) z) atTop (𝓝 (deriv g z)) := fun z hz ↦
    (hloc.deriv (Eventually.of_forall fun n ↦ (u (φ n)).differentiableOn) isOpen_ball).tendsto_at hz
  have hsm_g : AEStronglyMeasurable (deriv g) (weightedDiskAreaMeasure (p - 2)) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (hg_diff.deriv isOpen_ball).continuousOn
  have hg_bound : SatisfiesBesovBound p g := by
    rw [satisfiesBesovBound_iff,
      ← integrable_norm_rpow_iff hsm_g (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ⟨(hsm_g.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_rpow_of_nonneg (norm_nonneg _) hp0.le, eNorm_norm]
    let fn : ℕ → ℂ → ℝ≥0∞ := fun n z ↦ ‖deriv (u (φ n)) z‖ₑ ^ p
    have haemeas_n : ∀ n : ℕ, AEMeasurable (fn n) (weightedDiskAreaMeasure (p - 2)) := fun n ↦
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        ((u (φ n)).differentiableOn.deriv isOpen_ball).continuousOn).eNorm.pow_const p
    have hlim_pt : (fun z ↦ ‖deriv g z‖ₑ ^ p) =ᵐ[weightedDiskAreaMeasure (p - 2)]
        fun z ↦ Filter.liminf (fun n ↦ fn n z) atTop := by
      filter_upwards [ae_mem_ball_weightedDiskAreaMeasure (p - 2)] with z hz
      exact (((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
        (continuous_eNorm.continuousAt.tendsto.comp (hderiv_tend z hz)))).liminf_eq.symm
    have hfn_int_le : ∀ n : ℕ,
        ∫⁻ z, fn n z ∂weightedDiskAreaMeasure (p - 2) ≤ ENNReal.ofReal (M ^ p) := fun n ↦ by
      let hbw := (u (φ n)).derivWeightedBergman
      calc ∫⁻ z, fn n z ∂weightedDiskAreaMeasure (p - 2)
          = ∫⁻ z, ‖hbw z‖ₑ ^ p ∂weightedDiskAreaMeasure (p - 2) :=
            lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure (p - 2)).mono fun z hz ↦ by
              simp [fn, hbw, derivWeightedBergman_apply_of_mem _ hz])
        _ = ENNReal.ofReal (‖hbw‖ ^ p) := by
            rw [hbw.norm_rpow_eq_integral, ofReal_integral_eq_lintegral_ofReal
              hbw.integrable_norm_rpow
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
            exact lintegral_congr fun z ↦ by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        _ ≤ ENNReal.ofReal (M ^ p) := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
              ((u (φ n)).norm_derivWeightedBergman_le.trans (huM (φ n))) hp0.le)
    calc ∫⁻ z, ‖deriv g z‖ₑ ^ p ∂weightedDiskAreaMeasure (p - 2)
        = ∫⁻ z, Filter.liminf (fun n ↦ fn n z) atTop ∂weightedDiskAreaMeasure (p - 2) :=
          lintegral_congr_ae hlim_pt
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ z, fn n z ∂weightedDiskAreaMeasure (p - 2)) atTop :=
          lintegral_liminf_le' haemeas_n
      _ ≤ ENNReal.ofReal (M ^ p) :=
          Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩ fun b hb ↦ by
            obtain ⟨n, hn⟩ := (hb.and (Eventually.of_forall hfn_int_le)).exists
            exact hn.1.trans hn.2
      _ < ⊤ := ENNReal.ofReal_lt_top
  let u₀ := mkOfDifferentiableOn p g hg_diff hg_bound; refine ⟨φ, u₀, hφ_mono, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hloc ⊢
  intro C hCsub hC; have hC_unif := Metric.tendstoUniformlyOn_iff.mp (hloc C hCsub hC)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hC_unif ε hε] with n hn z hz
  rw [mkOfDifferentiableOn_of_mem p g hg_diff hg_bound (hCsub hz)]; exact hn z hz

end MontelExtraction
end DiskBesovSpace

end PaperLib.Complex
