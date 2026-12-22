/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HalfSpaceElliptic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Variable-coefficient half-space and half-ball Schauder `C^{2,α}` estimates

This file proves variable-coefficient boundary Schauder `C^{2,α}` estimates on the half-space
`{x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x 0}` for functions vanishing on `{x 0 = 0}`:

* `TauCeti.PDE.exists_holderOnWith_halfSpace_compactSupport`: compact-support variable-coefficient
  half-space `C^{2,α}` estimate by freezing coefficients and absorbing the Hessian Hölder seminorm.
* `TauCeti.PDE.exists_holderOnWith_halfBall`: localized variable-coefficient half-ball `C^{2,α}`
  estimate on `closedBall x₀ ρ ∩ {x 0 ≥ 0}`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Variable-Coefficient Compact-Support and Localized Half-Ball `C^{2,α}` Estimates -/

section HalfSpaceVariableCoeff

/-- Finite sum of `HolderOnWith` functions on a set `s`. -/
private theorem holderOnWith_finset_sum {ι X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {r : ℝ≥0} {s : Set X} {t : Finset ι}
    {f : ι → X → Y} {C : ι → ℝ≥0} (hf : ∀ i ∈ t, HolderOnWith (C i) r (f i) s) :
    HolderOnWith (∑ i ∈ t, C i) r (fun x ↦ ∑ i ∈ t, f i x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ t, (f i x - f i y)‖
      ≤ ∑ i ∈ t, ‖f i x - f i y‖ := norm_sum_le t _
    _ ≤ ∑ i ∈ t, (C i : ℝ) * dist x y ^ (r : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ by simpa [dist_eq_norm] using (hf i hi).dist_le hx hy
    _ = ((∑ i ∈ t, C i : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by
        rw [← Finset.sum_mul, NNReal.coe_sum]

/-- Pointwise `L^∞` interpolation on the closed half-space `{x 0 ≥ 0}` using a ball of radius `R`
shifted inside `{x 0 > 0}`. -/
private theorem norm_le_add_eLpNorm_halfSpace {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    {α J : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → G}
    (hH_cont : ContinuousOn H {z | 0 ≤ z 0})
    (hJ : HolderOnWith J α H {z | 0 ≤ z 0})
    (hL2 : eLpNorm H 2 (volume.restrict {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0}) ≠
      (∞ : ℝ≥0∞))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x 0) :
    ‖H x‖ ≤ (J : ℝ) * (2 * R) ^ (α : ℝ) +
      (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)).toReal ^ (-((2 : ℝ)⁻¹)) *
        (eLpNorm H 2 (volume.restrict {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0})).toReal := by
  let B : Set (Euc m) := ball (x + R • EuclideanSpace.single 0 1) R
  have hB_sub : B ⊆ {z : Euc m | 0 < z 0} := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have h0 : |z 0 - (x 0 + R)| < R := by
      have h1 := PiLp.norm_apply_le
        (z - (x + R • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))) 0
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans_lt hz
    change 0 < z 0
    linarith [(abs_lt.1 h0).1, hx]
  have hB_dist : ∀ z ∈ B, dist x z ≤ 2 * R := fun z hz ↦ by
    have h1 : dist z (x + R • EuclideanSpace.single 0 1) < R := mem_ball.1 hz
    have h2 : dist x (x + R • EuclideanSpace.single 0 1) = R := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR]
      simp [PiLp.norm_single]
    linarith [dist_triangle_right x z (x + R • EuclideanSpace.single 0 1)]
  have hvol_eq : volume B = volume (ball (0 : Euc m) R) := by
    simpa [B] using Measure.addHaar_ball_center (volume : Measure (Euc m))
      (x + R • EuclideanSpace.single 0 1) R
  have hvol_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  have hvol_ne : volume B ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hvol_ne
  have hH_aesm : AEStronglyMeasurable H (volume.restrict B) :=
    (hH_cont.mono fun z hz ↦ le_of_lt (show 0 < z 0 from hB_sub hz)).aestronglyMeasurable
      isOpen_ball.measurableSet
  have hH_mem : MemLp H 2 (volume.restrict B) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 <|
      lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hB_sub le_rfl))
        (lt_top_iff_ne_top.2 hL2)
  have hH_int : IntegrableOn (fun z ↦ ‖H z‖) B volume :=
    (hH_mem.integrable one_le_two).norm
  have hpt : ∀ z ∈ B, ‖H x‖ ≤ (J : ℝ) * (2 * R) ^ (α : ℝ) + ‖H z‖ := fun z hz ↦ by
    have hd := hJ.dist_le hx (le_of_lt (show 0 < z 0 from hB_sub hz))
    rw [dist_eq_norm] at hd
    calc ‖H x‖ = ‖(H x - H z) + H z‖ := by rw [sub_add_cancel]
      _ ≤ ‖H x - H z‖ + ‖H z‖ := norm_add_le _ _
      _ ≤ (J : ℝ) * dist x z ^ (α : ℝ) + ‖H z‖ := add_le_add hd le_rfl
      _ ≤ (J : ℝ) * (2 * R) ^ (α : ℝ) + ‖H z‖ := by
          gcongr
          exact hB_dist z hz
  have hint_const : IntegrableOn (fun _ : Euc m ↦ ‖H x‖) B volume :=
    integrableOn_const (hs := hvol_ne)
  have hint_rhs : IntegrableOn (fun z : Euc m ↦ (J : ℝ) * (2 * R) ^ (α : ℝ) + ‖H z‖) B volume :=
    (integrableOn_const (hs := hvol_ne)).add hH_int
  have hint_le := setIntegral_mono_on hint_const hint_rhs isOpen_ball.measurableSet hpt
  rw [setIntegral_const, smul_eq_mul, integral_add (integrableOn_const (hs := hvol_ne)) hH_int,
    setIntegral_const, smul_eq_mul, Measure.real_def] at hint_le
  -- Bound `∫_B ‖H‖ ≤ |B|^{1/2} * ‖H‖_{L²(B)}` by Hölder / Cauchy–Schwarz.
  have hcs : ∫ z in B, ‖H z‖ ≤ (volume B).toReal ^ ((2 : ℝ)⁻¹) *
      (eLpNorm H 2 (volume.restrict B)).toReal := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
      (f := H) (p := 1) (q := 2) one_le_two hH_aesm
    rw [Measure.restrict_apply_univ, eLpNorm_one_eq_lintegral_eNorm hH_aesm] at h1
    have hl_eq : ∫ z in B, ‖H z‖ = (∫⁻ z in B, ‖H z‖ₑ).toReal :=
      integral_norm_eq_lintegral_eNorm hH_aesm
    have hfin_rhs : eLpNorm H 2 (volume.restrict B) *
        volume B ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top hH_mem.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol_ne)
    rw [hl_eq]
    refine (ENNReal.toReal_mono hfin_rhs h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm]
    norm_num
  have hL2_mono : (eLpNorm H 2 (volume.restrict B)).toReal ≤
      (eLpNorm H 2 (volume.restrict {z : Euc m | 0 < z 0})).toReal :=
    ENNReal.toReal_mono hL2 (eLpNorm_mono_measure _ (Measure.restrict_mono hB_sub le_rfl))
  have hdiv : ‖H x‖ ≤ (J : ℝ) * (2 * R) ^ (α : ℝ) +
      (volume B).toReal⁻¹ * ((volume B).toReal ^ ((2 : ℝ)⁻¹) *
        (eLpNorm H 2 (volume.restrict {z : Euc m | 0 < z 0})).toReal) := by
    have hstep : (volume B).toReal * ‖H x‖ ≤
        (volume B).toReal * ((J : ℝ) * (2 * R) ^ (α : ℝ)) +
        (volume B).toReal ^ ((2 : ℝ)⁻¹) *
          (eLpNorm H 2 (volume.restrict {z : Euc m | 0 < z 0})).toReal :=
      hint_le.trans (add_le_add le_rfl
        (hcs.trans (mul_le_mul_of_nonneg_left hL2_mono (by positivity))))
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 hvol_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hvol_pos.ne', one_mul] at hmul
    exact hmul
  refine hdiv.trans_eq ?_
  congr 1
  rw [← mul_assoc, hvol_eq]
  congr 1
  have hpos' : 0 < (volume (ball (0 : Euc m) R)).toReal := hvol_eq ▸ hvol_pos
  rw [← Real.rpow_neg_one, ← Real.rpow_add hpos']
  norm_num

/-- **Variable-coefficient compact-support half-space `C^{2,α}` estimate**: for `0 < α < 1`, there
is `C > 0` depending only on `m` and `α` such that under the smallness condition
`2 κ (m+1)² (1 + 4^α) L R^α ≤ λ` with `κ = C (Λ / λ)`, any `C²` function `u` on `{x 0 > 0}` with
continuous extensions `(u, u₁, u₂)` to `{x 0 ≥ 0}`, `u = 0` on `{x 0 = 0}`,
`support u₂ ⊆ closedBall x₀ R` (`x₀ 0 = 0`, `R > 0`), and a priori `α`-Hölder `u₂` satisfies

`[u₂]_{α; {x 0 ≥ 0}} ≤ 2 κ (K / λ + ((m+1)² 2^α L / λ |B_R|^{-1/2} + R^{-(m+1)/2-α}) ‖u₂‖_{L²})`.
-/
theorem exists_holderOnWith_halfSpace_compactSupport {m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {lam Lam : ℝ},
        x₀ 0 = 0 → 0 < lam →
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), (a x₀).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        ∀ {L K V : ℝ≥0} {R : ℝ}, 0 < R →
        2 * (C * (Lam / lam)) * ((m : ℝ) + 1) ^ 2 * ((1 + (4 : ℝ) ^ (α : ℝ)) * L * R ^ (α : ℝ)) ≤
          lam →
        (∀ i j, HolderOnWith L α (fun x ↦ a x i j) (closedBall x₀ R ∩ {z | 0 ≤ z 0})) →
        ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
          {u₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
          {u₂ : EuclideanSpace ℝ (Fin (m + 1)) →
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
          ContDiffOn ℝ 2 u {z | 0 < z 0} →
          ContinuousOn u {z | 0 ≤ z 0} →
          ContinuousOn u₁ {z | 0 ≤ z 0} →
          ContinuousOn u₂ {z | 0 ≤ z 0} →
          (∀ z, 0 < z 0 → fderiv ℝ u z = u₁ z) →
          (∀ z, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z) →
          (∀ z, z 0 = 0 → u z = 0) →
          (∀ z, 0 ≤ z 0 → z ∉ closedBall x₀ R → u₂ z = 0) →
          HolderOnWith V α u₂ {z | 0 ≤ z 0} →
          HolderOnWith K α
            (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              a z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
            {z | 0 ≤ z 0} →
          HolderOnWith
            (2 * (C * (Lam / lam)) * ((K : ℝ) / lam +
              (((m : ℝ) + 1) ^ 2 * (L * (2 : ℝ) ^ (α : ℝ)) / lam *
                (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)).toReal ^ (-((2 : ℝ)⁻¹)) +
                R ^ (-(((m : ℝ) + 1) / 2 + α))) *
                (eLpNorm u₂ 2 (volume.restrict
                  {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0})).toReal)).toNNReal
            α u₂ {z | 0 ≤ z 0} := by
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  obtain ⟨C₀, hC₀, hConst⟩ :=
    PaperLib.PDE.exists_holderOnWith_halfSpace_constCoeff (m := m) hα hα1
  refine ⟨C₀, hC₀, fun {a x₀ lam Lam} hx₀0 hlam hEll hEll' {L K V R} hR hsmall hL
      {u u₁ u₂} hu hu_c hu1_c hu2_c hu1_eq hu2_eq hu_zero hsupp hV hf ↦ ?_⟩
  have hlamLam : lam ≤ Lam := by
    simpa using (hEll (EuclideanSpace.single 0 1)).trans (hEll' _)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  let κ : ℝ := C₀ * (Lam / lam)
  -- Retract coefficients onto `closedBall x₀ R ∩ Hcl`.
  let q : Euc m → Euc m := TauCeti.centeredRadialRetraction x₀ R
  let a' : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun x ↦ a (q x)
  have hq_cl : ∀ x ∈ Hcl, q x ∈ closedBall x₀ R ∩ Hcl := fun x hx ↦ by
    refine ⟨TauCeti.centeredRadialRetraction_mem_closedBall hR.le x, ?_⟩
    simp only [q, TauCeti.centeredRadialRetraction_def, TauCeti.radialRetraction_def,
      Hcl, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx₀0,
      zero_add, sub_zero]
    exact mul_nonneg (le_min zero_le_one (div_nonneg hR.le (norm_nonneg _))) hx
  have hq_eq : ∀ x ∈ closedBall x₀ R, q x = x := fun x hx ↦
    TauCeti.centeredRadialRetraction_of_mem_closedBall hx
  have ha'_hol : ∀ i j, HolderOnWith (L * (2 : ℝ≥0) ^ (α : ℝ)) α (fun x ↦ a' x i j) Hcl := by
    intro i j
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hd := (hL i j).dist_le (hq_cl x hx) (hq_cl y hy)
    have hqlip := (TauCeti.lipschitzWith_centeredRadialRetraction (x₀ := x₀) hR.le).dist_le_mul x y
    calc dist (a (q x) i j) (a (q y) i j)
        ≤ (L : ℝ) * dist (q x) (q y) ^ (α : ℝ) := hd
      _ ≤ (L : ℝ) * ((2 : ℝ) * dist x y) ^ (α : ℝ) := by
          gcongr
          simpa using hqlip
      _ = ((L * (2 : ℝ≥0) ^ (α : ℝ) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [Real.mul_rpow (by norm_num) dist_nonneg]
          push_cast
          ring
  have ha'_close : ∀ x ∈ Hcl, ∀ i j, |a' x i j - a x₀ i j| ≤ (L : ℝ) * R ^ (α : ℝ) :=
    fun x hx i j ↦ by
      have hmem := hq_cl x hx
      have hd := (hL i j).dist_le hmem ⟨mem_closedBall_self hR.le, hx₀0.ge⟩
      rw [Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (mem_closedBall.1 hmem.1) α.coe_nonneg) L.coe_nonneg)
  -- Finite `L²` norm of `u₂` on `Hpos`.
  have hu2_fin : eLpNorm u₂ 2 (volume.restrict Hpos) ≠ (∞ : ℝ≥0∞) := by
    have hmeas_pos : MeasurableSet Hpos :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous).measurableSet
    have hcomp : IsCompact (closedBall x₀ R ∩ Hcl) :=
      (isCompact_closedBall x₀ R).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
    have hsub_R_Hcl : closedBall x₀ R ∩ Hcl ⊆ {z : Euc m | 0 ≤ z 0} := fun _ hz ↦ hz.2
    have hsub_R_pos : closedBall x₀ R ∩ Hpos ⊆ closedBall x₀ R ∩ Hcl :=
      fun z hz ↦ ⟨hz.1, le_of_lt (show 0 < z 0 from hz.2)⟩
    have hmem : MemLp u₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) :=
      (hu2_c.mono hsub_R_Hcl).memLp_restrict_of_subset_isCompact hcomp
        (measurableSet_closedBall.inter hmeas_pos) hsub_R_pos 2
    have heq : eLpNorm u₂ 2 (volume.restrict Hpos) =
        eLpNorm u₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hmeas_pos.nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict
          (measurableSet_closedBall.inter hmeas_pos).nullMeasurableSet]
      congr 1; funext z
      by_cases hz : z ∈ closedBall x₀ R ∩ Hpos
      · simp [indicator_of_mem hz, indicator_of_mem hz.2]
      · rw [indicator_of_notMem hz]
        by_cases hz2 : z ∈ Hpos
        · rw [indicator_of_mem hz2]; exact hsupp z (le_of_lt hz2) (fun h ↦ hz ⟨h, hz2⟩)
        · rw [indicator_of_notMem hz2]
    rw [heq]; exact hmem.eLpNorm_ne_top
  -- Optimal Hölder constant `J` of `u₂` on `Hcl`, via `eHolderNorm` on subtype `Hcl`.
  let u2_sub : Hcl → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun x ↦ u₂ x.val
  have hu2_sub_hol : HolderWith V α u2_sub := fun x y ↦ hV x.val x.property y.val y.property
  have heh_ne_top : eHolderNorm α u2_sub ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hu2_sub_hol.eHolderNorm_le
  let J : ℝ≥0 := (eHolderNorm α u2_sub).toNNReal
  have hJ_coe : (J : ℝ≥0∞) = eHolderNorm α u2_sub := ENNReal.coe_toNNReal heh_ne_top
  have hJ_sub : HolderWith J α u2_sub := fun x y ↦ by
    simpa only [hJ_coe] using edist_le_eHolderNorm_mul α u2_sub x y
  have hJ : HolderOnWith J α u₂ Hcl := fun x hx y hy ↦ hJ_sub ⟨x, hx⟩ ⟨y, hy⟩
  set M_L2 : ℝ := (eLpNorm u₂ 2 (volume.restrict Hpos)).toReal
  set V_R : ℝ := (volume (ball (0 : Euc m) R)).toReal ^ (-((2 : ℝ)⁻¹))
  set B : ℝ := (J : ℝ) * (2 * R) ^ (α : ℝ) + V_R * M_L2
  have hB_nn : 0 ≤ B := by positivity
  have hsup : ∀ x ∈ Hcl, ‖u₂ x‖ ≤ B := fun x hx ↦
    norm_le_add_eLpNorm_halfSpace hR hu2_c hJ hu2_fin hx
  -- Freeze `a'` at `a x₀`: estimate `[L_{a(x₀)} u]_{α; Hcl}`.
  have hfrozen_err : HolderOnWith
      (((m + 1 : ℝ≥0) ^ 2) * (((L * R ^ (α : ℝ)).toNNReal) * J +
        B.toNNReal * (L * (2 : ℝ≥0) ^ (α : ℝ)))) α
      (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (a x₀ i j - a' x i j) *
          u₂ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Hcl := by
    have hterm : ∀ i j : Fin (m + 1),
        HolderOnWith (((L * R ^ (α : ℝ)).toNNReal) * J + B.toNNReal * (L * (2 : ℝ≥0) ^ (α : ℝ))) α
          (fun x ↦ (a x₀ i j - a' x i j) *
            u₂ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Hcl := fun i j ↦ by
      have hc : HolderOnWith (L * (2 : ℝ≥0) ^ (α : ℝ)) α (fun x ↦ a x₀ i j - a' x i j) Hcl :=
        fun x hx y hy ↦ by simpa only [edist_sub_left] using ha'_hol i j x hx y hy
      have hh : HolderOnWith J α
          (fun x ↦ u₂ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Hcl :=
        HolderOnWith.of_dist_le fun x hx y hy ↦ by
          rw [dist_eq_norm]
          calc ‖u₂ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                  u₂ y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
              = ‖(u₂ x - u₂ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ := by
                simp
            _ ≤ ‖u₂ x - u₂ y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
                  ‖EuclideanSpace.single j (1 : ℝ)‖ := (u₂ x - u₂ y).le_opNorm₂ _ _
            _ = dist (u₂ x) (u₂ y) := by simp [dist_eq_norm]
            _ ≤ (J : ℝ) * dist x y ^ (α : ℝ) := hJ.dist_le hx hy
      have hp := (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ hc hh
        (Mf := (L * R ^ (α : ℝ)).toNNReal) (Mg := B.toNNReal)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm, Real.coe_toNNReal _ (by positivity)]
          exact ha'_close x hx i j)
        (fun x hx ↦ by
          rw [Real.coe_toNNReal _ hB_nn]
          calc ‖u₂ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
              ≤ ‖u₂ x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
                  ‖EuclideanSpace.single j (1 : ℝ)‖ := (u₂ x).le_opNorm₂ _ _
            _ = ‖u₂ x‖ := by simp
            _ ≤ B := hsup x hx)
      have hmul_le : ‖ContinuousLinearMap.mul ℝ ℝ‖₊ ≤ 1 := by
        exact_mod_cast ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
      refine hp.mono_const ?_
      exact (mul_le_of_le_one_left zero_le hmul_le).trans_eq (by ring)
    have hsum := holderOnWith_finset_sum fun i (_ : i ∈ Finset.univ) ↦
      holderOnWith_finset_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
    refine hsum.mono_const (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hfa' : HolderOnWith K α
      (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a' z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Hcl := by
    have heq : ∀ z ∈ Hcl,
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a' z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun z hz ↦ by
      by_cases hzm : z ∈ closedBall x₀ R
      · simp only [a', hq_eq z hzm]
      · simp only [hsupp z hz hzm, zero_apply, smul_zero]
    exact fun x hx y hy ↦ by dsimp only; rw [heq x hx, heq y hy]; exact hf x hx y hy
  have hfrozen : HolderOnWith
      (K + ((m + 1 : ℝ≥0) ^ 2) * (((L * R ^ (α : ℝ)).toNNReal) * J +
        B.toNNReal * (L * (2 : ℝ≥0) ^ (α : ℝ)))) α
      (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x₀ i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Hcl := by
    have hsum := hfa'.add hfrozen_err
    have heq : ∀ z,
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x₀ i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a' z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (a x₀ i j - a' z i j) *
            u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun z ↦ by
      simp only [smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact fun x hx y hy ↦ by dsimp only; rw [heq x, heq y]; exact hsum x hx y hy
  -- Apply the constant-coefficient half-space estimate and absorb `J`.
  have hconst_est := hConst hlam hEll hEll' hx₀0 hR hu hu_c hu1_c hu2_c hu1_eq hu2_eq
    hu_zero hsupp hfrozen
  have hglobal_sub : HolderWith
      (κ * (((K + ((m + 1 : ℝ≥0) ^ 2) * (((L * R ^ (α : ℝ)).toNNReal) * J +
          B.toNNReal * (L * (2 : ℝ≥0) ^ (α : ℝ))) : ℝ≥0) : ℝ) / lam +
        R ^ (-(((m : ℝ) + 1) / 2 + α)) * M_L2)).toNNReal α u2_sub :=
    fun x y ↦ hconst_est x.val x.property y.val y.property
  have hbound : (J : ℝ) ≤ κ * (((K + ((m + 1 : ℝ≥0) ^ 2) * (((L * R ^ (α : ℝ)).toNNReal) * J +
      B.toNNReal * (L * (2 : ℝ≥0) ^ (α : ℝ))) : ℝ≥0) : ℝ) / lam +
      R ^ (-(((m : ℝ) + 1) / 2 + α)) * M_L2) := by
    have hnn : J ≤ _ := ENNReal.coe_le_coe.1 (hJ_coe ▸ hglobal_sub.eHolderNorm_le)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)] at hnn
    exact hnn
  have h4 : (2 : ℝ) ^ (α : ℝ) * (2 : ℝ) ^ (α : ℝ) = (4 : ℝ) ^ (α : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hsmall' : κ * ((m : ℝ) + 1) ^ 2 * ((1 + (4 : ℝ) ^ (α : ℝ)) * L * R ^ (α : ℝ)) / lam ≤
      1 / 2 := by
    rw [div_le_iff₀ hlam]
    dsimp only [κ] at *
    linarith
  have hrewrite : κ * (((K + ((m + 1 : ℝ≥0) ^ 2) * (((L * R ^ (α : ℝ)).toNNReal) * J +
        B.toNNReal * (L * (2 : ℝ≥0) ^ (α : ℝ))) : ℝ≥0) : ℝ) / lam +
      R ^ (-(((m : ℝ) + 1) / 2 + α)) * M_L2) =
      κ * ((K : ℝ) / lam +
        (((m : ℝ) + 1) ^ 2 * (L * (2 : ℝ) ^ (α : ℝ)) / lam * V_R +
          R ^ (-(((m : ℝ) + 1) / 2 + α))) * M_L2) +
      (κ * ((m : ℝ) + 1) ^ 2 * ((1 + (4 : ℝ) ^ (α : ℝ)) * L * R ^ (α : ℝ)) / lam) * J := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hB_nn]
    dsimp only [B]
    rw [Real.mul_rpow (by norm_num) hR.le]
    calc κ * (((K : ℝ) + ((m : ℝ) + 1) ^ 2 *
              (((L : ℝ) * R ^ (α : ℝ)) * (J : ℝ) +
                ((J : ℝ) * ((2 : ℝ) ^ (α : ℝ) * R ^ (α : ℝ)) + V_R * M_L2) *
                  ((L : ℝ) * (2 : ℝ) ^ (α : ℝ)))) / lam + R ^ (-(((m : ℝ) + 1) / 2 + α)) * M_L2)
        = κ * ((K : ℝ) / lam + (((m : ℝ) + 1) ^ 2 * ((L : ℝ) * (2 : ℝ) ^ (α : ℝ)) / lam * V_R +
            R ^ (-(((m : ℝ) + 1) / 2 + α))) * M_L2) +
          (κ * ((m : ℝ) + 1) ^ 2 * ((1 + (2 : ℝ) ^ (α : ℝ) * (2 : ℝ) ^ (α : ℝ)) *
            (L : ℝ) * R ^ (α : ℝ)) / lam) * (J : ℝ) := by ring
      _ = _ := by rw [h4]
  have hfinal : (J : ℝ) ≤ 2 * κ * ((K : ℝ) / lam +
      (((m : ℝ) + 1) ^ 2 * (L * (2 : ℝ) ^ (α : ℝ)) / lam * V_R +
        R ^ (-(((m : ℝ) + 1) / 2 + α))) * M_L2) := by
    nlinarith [hbound, hrewrite, hsmall', J.coe_nonneg]
  exact hJ.mono_const (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact hfinal)

/-- Mean-value Lipschitz bound on a half-ball `ball x₀ R ∩ {z | 0 ≤ z 0}` for a continuous
function whose Fréchet derivative on `ball x₀ R ∩ {z | 0 < z 0}` is bounded by `N`. -/
private theorem lipschitzOnWith_halfBall_of_hasFDerivAt {m : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x₀ : Euc m} {R : ℝ} {N : ℝ≥0}
    {f : Euc m → G} {f₁ : Euc m → Euc m →L[ℝ] G}
    (hf_c : ContinuousOn f (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hf_d : ∀ z ∈ ball x₀ R, 0 < z 0 → HasFDerivAt f (f₁ z) z)
    (hf1_b : ∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, ‖f₁ z‖ ≤ N) :
    LipschitzOnWith N f (ball x₀ R ∩ {z | 0 ≤ z 0}) := by
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hle_pos : ∀ ε : ℝ, 0 < ε → ∀ a ∈ ball x₀ R ∩ Hcl, ∀ b ∈ ball x₀ R ∩ Hcl,
      a + ε • EuclideanSpace.single 0 1 ∈ ball x₀ R →
      b + ε • EuclideanSpace.single 0 1 ∈ ball x₀ R →
      dist (f (a + ε • EuclideanSpace.single 0 1)) (f (b + ε • EuclideanSpace.single 0 1)) ≤
        (N : ℝ) * dist a b := fun ε hε a ha b hb ha' hb' ↦ by
    let a' := a + ε • EuclideanSpace.single 0 1
    let b' := b + ε • EuclideanSpace.single 0 1
    have hseg : segment ℝ a' b' ⊆ ball x₀ R ∩ Hpos := by
      intro z hz
      refine ⟨(convex_ball x₀ R).segment_subset ha' hb' hz, ?_⟩
      obtain ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩ := hz
      change 0 < (t₁ • a' + t₂ • b') 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a', b',
        EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one]
      have ha0 : 0 ≤ a 0 := ha.2
      have hb0 : 0 ≤ b 0 := hb.2
      nlinarith
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ a' b') (f := f)
      (fun z hz ↦ (hf_d z (hseg hz).1 (hseg hz).2).differentiableAt)
      (fun z hz ↦ by
        rw [(hf_d z (hseg hz).1 (hseg hz).2).fderiv]
        exact hf1_b z ⟨(hseg hz).1, le_of_lt (show 0 < z 0 from (hseg hz).2)⟩)
      (convex_segment a' b') (left_mem_segment ℝ a' b') (right_mem_segment ℝ a' b')
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (f _), norm_sub_rev a]
    simpa only [a', b', add_sub_add_right_eq_sub] using hmv
  have hda : dist x x₀ < R := mem_ball.1 hx.1
  have hdb : dist y x₀ < R := mem_ball.1 hy.1
  set ε₀ := min (R - dist x x₀) (R - dist y x₀)
  have hε₀ : 0 < ε₀ := lt_min (sub_pos.2 hda) (sub_pos.2 hdb)
  have hshift : ∀ z ∈ ball x₀ R ∩ Hcl, ∀ ε : ℝ, 0 < ε → ε < R - dist z x₀ →
      z + ε • EuclideanSpace.single 0 1 ∈ ball x₀ R ∩ Hcl := fun z hz ε hε hlt ↦ by
    refine ⟨mem_ball.2 ?_, ?_⟩
    · calc dist (z + ε • EuclideanSpace.single 0 1) x₀
          ≤ dist (z + ε • EuclideanSpace.single 0 1) z + dist z x₀ := dist_triangle _ _ _
        _ = ε + dist z x₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
            simp [PiLp.norm_single]
        _ < R := by linarith
    · change 0 ≤ (z + ε • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one]
      linarith [show 0 ≤ z 0 from hz.2, hε]
  have htend : ∀ z ∈ ball x₀ R ∩ Hcl, ε₀ ≤ R - dist z x₀ →
      Tendsto (fun ε : ℝ ↦ f (z + ε • EuclideanSpace.single 0 1)) (𝓝[>] 0) (𝓝 (f z)) :=
    fun z hz hle ↦ by
      refine (hf_c z hz).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc' : Continuous
            (fun ε : ℝ ↦ z + ε • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) := by fun_prop
        simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
        exact hshift z hz ε hε.1 (hε.2.trans_le hle)
  have ht1 := htend x hx (min_le_left _ _)
  have ht2 := htend y hy (min_le_right _ _)
  refine le_of_tendsto (ht1.dist ht2) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact hle_pos ε hε.1 x hx y hy
    (hshift x hx ε hε.1 (hε.2.trans_le (min_le_left _ _))).1
    (hshift y hy ε hε.1 (hε.2.trans_le (min_le_right _ _))).1

/-- Regularity, derivatives, boundary vanishing, and support of the cut-off product `w = ζ * u`. -/
private theorem cutoff_halfBall_regularity {m : ℕ} {x₀ : Euc m} {R : ℝ}
    {ζ u : Euc m → ℝ} {u₁ : Euc m → Euc m →L[ℝ] ℝ}
    {u₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_s : tsupport ζ ⊆ ball x₀ R)
    (hu : ContDiffOn ℝ 2 u (ball x₀ R ∩ {z | 0 < z 0}))
    (hu_c : ContinuousOn u (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hu1_c : ContinuousOn u₁ (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hu2_c : ContinuousOn u₂ (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hu1_eq : ∀ z ∈ ball x₀ R, 0 < z 0 → fderiv ℝ u z = u₁ z)
    (hu2_eq : ∀ z ∈ ball x₀ R, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z)
    (hu_zero : ∀ z ∈ ball x₀ R, z 0 = 0 → u z = 0) :
    let w : Euc m → ℝ := fun x ↦ ζ x * u x
    let w₁ : Euc m → Euc m →L[ℝ] ℝ := fun x ↦ ζ x • u₁ x + u x • fderiv ℝ ζ x
    let w₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun x ↦
      ζ x • u₂ x + ContinuousLinearMap.smulRight (fderiv ℝ ζ x) (u₁ x) +
      ContinuousLinearMap.smulRight (u₁ x) (fderiv ℝ ζ x) + u x • fderiv ℝ (fderiv ℝ ζ) x
    ContDiffOn ℝ 2 w {z | 0 < z 0} ∧
    ContinuousOn w {z | 0 ≤ z 0} ∧
    ContinuousOn w₁ {z | 0 ≤ z 0} ∧
    ContinuousOn w₂ {z | 0 ≤ z 0} ∧
    (∀ z, 0 < z 0 → fderiv ℝ w z = w₁ z) ∧
    (∀ z, 0 < z 0 → fderiv ℝ (fderiv ℝ w) z = w₂ z) ∧
    (∀ z, z 0 = 0 → w z = 0) ∧
    (∀ z, 0 ≤ z 0 → z ∉ closedBall x₀ R → w₂ z = 0) := by
  intro w w₁ w₂
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  have hopen_pos : IsOpen Hpos :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
  have hopen_out : IsOpen ((tsupport ζ)ᶜ) := (isClosed_tsupport ζ).isOpen_compl
  have hζ0_out : ∀ x ∉ ball x₀ R, ζ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hζ_s h)
  have hζ1_out : ∀ x ∉ ball x₀ R, fderiv ℝ ζ x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hζ_s h)
  have hζ2_out : ∀ x ∉ ball x₀ R, fderiv ℝ (fderiv ℝ ζ) x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hζ_s (tsupport_fderiv_subset ℝ h))
  have hζ1_cd : ContDiff ℝ 1 (fderiv ℝ ζ) := hζ_cd.fderiv_right (m := 1) (by simp)
  have hw_cd : ContDiffOn ℝ 2 w Hpos := by
    intro x hx
    by_cases hxm : x ∈ ball x₀ R
    · have hopen_bh : IsOpen (ball x₀ R ∩ Hpos) := isOpen_ball.inter hopen_pos
      exact ((hζ_cd.of_le (by norm_cast)).contDiffOn.mul hu).contDiffAt
        (hopen_bh.mem_nhds ⟨hxm, hx⟩) |>.contDiffWithinAt
    · have hev : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen_out.mem_nhds (fun h ↦ hxm (hζ_s h))] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hw_c : ContinuousOn w Hcl := by
    intro x hx
    by_cases hxm : x ∈ ball x₀ R
    · exact ((hζ_cd.continuous.continuousOn.mul hu_c) x ⟨hxm, hx⟩).mono_of_mem_nhdsWithin
        (by rw [inter_comm]; exact inter_mem_nhdsWithin Hcl (isOpen_ball.mem_nhds hxm))
    · have hev : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen_out.mem_nhds (fun h ↦ hxm (hζ_s h))] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hw1_c : ContinuousOn w₁ Hcl := by
    intro x hx
    by_cases hxm : x ∈ ball x₀ R
    · have h1 : ContinuousOn w₁ (ball x₀ R ∩ Hcl) :=
        (hζ_cd.continuous.continuousOn.smul hu1_c).add
          (hu_c.smul hζ1_cd.continuous.continuousOn)
      exact (h1 x ⟨hxm, hx⟩).mono_of_mem_nhdsWithin
        (by rw [inter_comm]; exact inter_mem_nhdsWithin Hcl (isOpen_ball.mem_nhds hxm))
    · have hev : w₁ =ᶠ[𝓝 x] fun _ ↦ (0 : Euc m →L[ℝ] ℝ) := by
        filter_upwards [hopen_out.mem_nhds (fun h ↦ hxm (hζ_s h))] with y hy
        simp [w₁, image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hw2_c : ContinuousOn w₂ Hcl := by
    let smulR := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Euc m) (Euc m →L[ℝ] ℝ)
    intro x hx
    by_cases hxm : x ∈ ball x₀ R
    · have h1 : ContinuousOn w₂ (ball x₀ R ∩ Hcl) :=
        (((hζ_cd.continuous.continuousOn.smul hu2_c).add
          ((smulR.continuous.comp_continuousOn hζ1_cd.continuous.continuousOn).clm_apply
            hu1_c)).add
          ((smulR.continuous.comp_continuousOn hu1_c).clm_apply
            hζ1_cd.continuous.continuousOn)).add
          (hu_c.smul (hζ1_cd.continuous_fderiv one_ne_zero).continuousOn)
      exact (h1 x ⟨hxm, hx⟩).mono_of_mem_nhdsWithin
        (by rw [inter_comm]; exact inter_mem_nhdsWithin Hcl (isOpen_ball.mem_nhds hxm))
    · have hev : w₂ =ᶠ[𝓝 x] fun _ ↦ (0 : Euc m →L[ℝ] Euc m →L[ℝ] ℝ) := by
        filter_upwards [hopen_out.mem_nhds (fun h ↦ hxm (hζ_s h))] with y hy
        have h0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy
        have h1 : fderiv ℝ ζ y = 0 := fderiv_of_notMem_tsupport ℝ hy
        have h2 : fderiv ℝ (fderiv ℝ ζ) y = 0 :=
          fderiv_of_notMem_tsupport ℝ fun h ↦ hy (tsupport_fderiv_subset ℝ h)
        simp [w₂, h0, h1, h2]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hw1_eq : ∀ z, 0 < z 0 → fderiv ℝ w z = w₁ z := fun z hz ↦ by
    by_cases hzm : z ∈ ball x₀ R
    · have hopen_bh : IsOpen (ball x₀ R ∩ Hpos) := isOpen_ball.inter hopen_pos
      have hu_d : HasFDerivAt u (u₁ z) z := by
        rw [← hu1_eq z hzm hz]
        exact ((hu.differentiableOn (by norm_num)).differentiableAt
          (hopen_bh.mem_nhds ⟨hzm, hz⟩)).hasFDerivAt
      have hζ_d : HasFDerivAt ζ (fderiv ℝ ζ z) z :=
        (hζ_cd.differentiable (by norm_num) z).hasFDerivAt
      exact (hζ_d.mul hu_d).fderiv
    · have hev : w =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen_out.mem_nhds (fun h ↦ hzm (hζ_s h))] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp [w₁, hζ0_out z hzm, hζ1_out z hzm]
  have hw2_eq : ∀ z, 0 < z 0 → fderiv ℝ (fderiv ℝ w) z = w₂ z := fun z hz ↦ by
    by_cases hzm : z ∈ ball x₀ R
    · have hopen_bh : IsOpen (ball x₀ R ∩ Hpos) := isOpen_ball.inter hopen_pos
      have hev : fderiv ℝ w =ᶠ[𝓝 z] w₁ := by
        filter_upwards [hopen_bh.mem_nhds ⟨hzm, hz⟩] with y hy
        exact hw1_eq y hy.2
      have hu_d : HasFDerivAt u (u₁ z) z := by
        rw [← hu1_eq z hzm hz]
        exact ((hu.differentiableOn (by norm_num)).differentiableAt
          (hopen_bh.mem_nhds ⟨hzm, hz⟩)).hasFDerivAt
      have hu1_d : HasFDerivAt u₁ (u₂ z) z := by
        have hfd : HasFDerivAt (fderiv ℝ u) (u₂ z) z := by
          rw [← hu2_eq z hzm hz]
          exact (((hu.fderiv_of_isOpen hopen_bh (by norm_num)).differentiableOn one_ne_zero)
            |>.differentiableAt (hopen_bh.mem_nhds ⟨hzm, hz⟩)).hasFDerivAt
        have hev' : u₁ =ᶠ[𝓝 z] fderiv ℝ u := by
          filter_upwards [hopen_bh.mem_nhds ⟨hzm, hz⟩] with y hy
          exact (hu1_eq y hy.1 hy.2).symm
        exact hfd.congr_of_eventuallyEq hev'
      have hζ_d : HasFDerivAt ζ (fderiv ℝ ζ z) z :=
        (hζ_cd.differentiable (by norm_num) z).hasFDerivAt
      have hζ1_d : HasFDerivAt (fderiv ℝ ζ) (fderiv ℝ (fderiv ℝ ζ) z) z :=
        (hζ1_cd.differentiable one_ne_zero z).hasFDerivAt
      have hd_w1 : HasFDerivAt w₁ (w₂ z) z := by
        refine ((hζ_d.smul hu1_d).add (hu_d.smul hζ1_d)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro a
        apply ContinuousLinearMap.ext; intro b
        simp only [w₂, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
        ring
      rw [hev.fderiv_eq, hd_w1.fderiv]
    · have hev : fderiv ℝ w =ᶠ[𝓝 z] fun _ ↦ (0 : Euc m →L[ℝ] ℝ) := by
        filter_upwards [hopen_out.mem_nhds (fun h ↦ hzm (hζ_s h))] with y hy
        have hev0 : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen_out.mem_nhds hy] with x hx
          simp [w, image_eq_zero_of_notMem_tsupport hx]
        rw [hev0.fderiv_eq, fderiv_const_apply]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp [w₂, hζ0_out z hzm, hζ1_out z hzm, hζ2_out z hzm]
  have hw_zero : ∀ z, z 0 = 0 → w z = 0 := fun z hz0 ↦ by
    by_cases hzm : z ∈ ball x₀ R
    · simp [w, hu_zero z hzm hz0]
    · simp [w, hζ0_out z hzm]
  have hw_supp : ∀ z, 0 ≤ z 0 → z ∉ closedBall x₀ R → w₂ z = 0 := fun z _ hout ↦ by
    have hnb : z ∉ ball x₀ R := fun h ↦ hout (ball_subset_closedBall h)
    simp [w₂, hζ0_out z hnb, hζ1_out z hnb, hζ2_out z hnb]
  exact ⟨hw_cd, hw_c, hw1_c, hw2_c, hw1_eq, hw2_eq, hw_zero, hw_supp⟩

/-- Hölder and `L²` estimates for `w₂` and `L_a w` on the closed half-space `{z | 0 ≤ z 0}`. -/
private theorem cutoff_halfBall_holder_and_L2 {m : ℕ} {α L M Z N K V : ℝ≥0}
    (hα1 : α < 1) {x₀ : Euc m} {R : ℝ}
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {ζ u : Euc m → ℝ} {u₁ : Euc m → Euc m →L[ℝ] ℝ}
    {u₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ}
    (hL : ∀ i j, HolderOnWith L α (fun x ↦ a x i j) (closedBall x₀ R ∩ {z | 0 ≤ z 0}))
    (hM : ∀ x ∈ closedBall x₀ R ∩ {z | 0 ≤ z 0}, ∀ i j, |a x i j| ≤ M)
    (hζ0_hol : HolderWith Z α ζ) (hζ0_b : ∀ x, ‖ζ x‖ ≤ Z)
    (hζ1_hol : HolderWith Z α (fderiv ℝ ζ)) (hζ1_b : ∀ x, ‖fderiv ℝ ζ x‖ ≤ Z)
    (hζ2_hol : HolderWith Z α (fderiv ℝ (fderiv ℝ ζ))) (hζ2_b : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ Z)
    (hζ0_out : ∀ x ∉ ball x₀ R, ζ x = 0)
    (hζ1_out : ∀ x ∉ ball x₀ R, fderiv ℝ ζ x = 0)
    (hζ2_out : ∀ x ∉ ball x₀ R, fderiv ℝ (fderiv ℝ ζ) x = 0)
    (hN0 : ∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, |u z| ≤ N)
    (hN1 : ∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, ‖u₁ z‖ ≤ N)
    (hN2 : ∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, ‖u₂ z‖ ≤ N)
    (hu_lip : LipschitzOnWith N u (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hu1_lip : LipschitzOnWith N u₁ (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hV : HolderOnWith V α u₂ (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hK : HolderOnWith K α
      (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (ball x₀ R ∩ {z | 0 ≤ z 0}))
    (hw2_c : ContinuousOn
      (fun x ↦ ζ x • u₂ x + ContinuousLinearMap.smulRight (fderiv ℝ ζ x) (u₁ x) +
        ContinuousLinearMap.smulRight (u₁ x) (fderiv ℝ ζ x) + u x • fderiv ℝ (fderiv ℝ ζ) x)
      {z | 0 ≤ z 0}) :
    let w₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun x ↦
      ζ x • u₂ x + ContinuousLinearMap.smulRight (fderiv ℝ ζ x) (u₁ x) +
      ContinuousLinearMap.smulRight (u₁ x) (fderiv ℝ ζ x) + u x • fderiv ℝ (fderiv ℝ ζ) x
    let δ : ℝ≥0 := (2 * R).toNNReal ^ ((1 : ℝ) - α)
    let B₂ : ℝ≥0 := ((m + 1 : ℝ≥0) ^ 2) * (M * Z + (3 * Z * L + M * (3 * (Z * δ + Z))))
    (∃ Vw : ℝ≥0, HolderOnWith Vw α w₂ {z | 0 ≤ z 0}) ∧
    (eLpNorm w₂ 2 (volume.restrict {z : Euc m | 0 < z 0})).toReal ≤
      ((volume (closedBall (0 : Euc m) R)).toReal ^ ((2 : ℝ)⁻¹) * (4 * (Z : ℝ))) * (N : ℝ) ∧
    HolderOnWith (Z * K + N * B₂) α
      (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a z i j • w₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      {z | 0 ≤ z 0} := by
  intro w₂ δ B₂
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  have hopen_pos : IsOpen Hpos :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
  have hdiam : ∀ x ∈ ball x₀ R ∩ Hcl, ∀ y ∈ ball x₀ R ∩ Hcl, edist x y ≤ (2 * R).toNNReal := by
    intro x hx y hy
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [dist_triangle_right x y x₀, mem_ball.1 hx.1, mem_ball.1 hy.1]
  have hu_hol : HolderOnWith (N * δ) α u (ball x₀ R ∩ Hcl) := by
    simpa [δ] using (holderOnWith_one.2 hu_lip).of_le hdiam hα1.le
  have hu1_hol : HolderOnWith (N * δ) α u₁ (ball x₀ R ∩ Hcl) := by
    simpa [δ] using (holderOnWith_one.2 hu1_lip).of_le hdiam hα1.le
  let sH : Set Hcl := {x : Hcl | x.val ∈ ball x₀ R}
  have hsub_hol : ∀ {G : Type} [PseudoMetricSpace G] {K' : ℝ≥0} {F : Euc m → G},
      HolderWith K' α (fun x : Hcl ↦ F x.val) → HolderOnWith K' α F Hcl :=
    fun h x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩
  have hsub_on : ∀ {G : Type} [PseudoMetricSpace G] {K' : ℝ≥0} {F : Euc m → G},
      HolderOnWith K' α F (ball x₀ R ∩ Hcl) → HolderOnWith K' α (fun x : Hcl ↦ F x.val) sH :=
    fun h x hx y hy ↦ h x.val ⟨hx, x.property⟩ y.val ⟨hy, y.property⟩
  have hζ0_H : HolderWith Z α (fun x : Hcl ↦ ζ x.val) := fun x y ↦ hζ0_hol x.val y.val
  have hζ1_H : HolderWith Z α (fun x : Hcl ↦ fderiv ℝ ζ x.val) := fun x y ↦ hζ1_hol x.val y.val
  have hζ2_H : HolderWith Z α (fun x : Hcl ↦ fderiv ℝ (fderiv ℝ ζ) x.val) :=
    fun x y ↦ hζ2_hol x.val y.val
  -- 1. Qualitative global Hölder regularity of `w₂` on `Hcl`.
  have hw2_hol : ∃ Vw : ℝ≥0, HolderOnWith Vw α w₂ Hcl := by
    let smulR := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Euc m) (Euc m →L[ℝ] ℝ)
    have h1 : HolderOnWith (Z * V + N * Z) α (fun x ↦ ζ x • u₂ x) Hcl :=
      hsub_hol (hζ0_H.smul_of_eq_zero (hsub_on hV) (fun x ↦ hζ0_b x.val)
        (fun x hx ↦ hN2 x.val ⟨hx, x.property⟩) (fun x hx ↦ hζ0_out x.val hx))
    have h2 : HolderOnWith (‖smulR.flip‖₊ * (N * Z + Z * (N * δ))) α
        (fun x ↦ ContinuousLinearMap.smulRight (fderiv ℝ ζ x) (u₁ x)) Hcl :=
      hsub_hol (smulR.flip.holderWith_comp₂_of_eq_zero (hsub_on hu1_hol) hζ1_H
        (fun x hx ↦ hN1 x.val ⟨hx, x.property⟩) (fun x _ ↦ hζ1_b x.val)
        (fun x hx ↦ hζ1_out x.val hx))
    have h3 : HolderOnWith (‖smulR‖₊ * (N * Z + Z * (N * δ))) α
        (fun x ↦ ContinuousLinearMap.smulRight (u₁ x) (fderiv ℝ ζ x)) Hcl :=
      hsub_hol (smulR.holderWith_comp₂_of_eq_zero (hsub_on hu1_hol) hζ1_H
        (fun x hx ↦ hN1 x.val ⟨hx, x.property⟩) (fun x _ ↦ hζ1_b x.val)
        (fun x hx ↦ hζ1_out x.val hx))
    have h4 : HolderOnWith
        (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ]
          (Euc m →L[ℝ] Euc m →L[ℝ] ℝ))‖₊ * (N * Z + Z * (N * δ))) α
        (fun x ↦ u x • fderiv ℝ (fderiv ℝ ζ) x) Hcl :=
      hsub_hol ((ContinuousLinearMap.lsmul ℝ ℝ).holderWith_comp₂_of_eq_zero (hsub_on hu_hol)
        hζ2_H (fun x hx ↦ by simpa [Real.norm_eq_abs] using hN0 x.val ⟨hx, x.property⟩)
        (fun x _ ↦ hζ2_b x.val) (fun x hx ↦ hζ2_out x.val hx))
    exact ⟨_, ((h1.add h2).add h3).add h4⟩
  -- 2. `L²` bound on `w₂` over `Hpos`.
  have hw_L2 : (eLpNorm w₂ 2 (volume.restrict Hpos)).toReal ≤
      ((volume (closedBall (0 : Euc m) R)).toReal ^ ((2 : ℝ)⁻¹) * (4 * (Z : ℝ))) * (N : ℝ) := by
    have hpt : ∀ z ∈ Hcl, ‖w₂ z‖ ≤ (4 * (Z : ℝ)) * (N : ℝ) := fun z hz ↦ by
      by_cases hzm : z ∈ ball x₀ R
      · have h1 : ‖ζ z • u₂ z‖ ≤ (Z : ℝ) * (N : ℝ) := by
          rw [norm_smul]
          exact mul_le_mul (hζ0_b z) (hN2 z ⟨hzm, hz⟩) (norm_nonneg _) Z.coe_nonneg
        have h2 : ‖ContinuousLinearMap.smulRight (fderiv ℝ ζ z) (u₁ z)‖ ≤ (Z : ℝ) * (N : ℝ) := by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul (hζ1_b z) (hN1 z ⟨hzm, hz⟩) (norm_nonneg _) Z.coe_nonneg
        have h3 : ‖ContinuousLinearMap.smulRight (u₁ z) (fderiv ℝ ζ z)‖ ≤ (Z : ℝ) * (N : ℝ) := by
          rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
          exact mul_le_mul (hζ1_b z) (hN1 z ⟨hzm, hz⟩) (norm_nonneg _) Z.coe_nonneg
        have h4 : ‖u z • fderiv ℝ (fderiv ℝ ζ) z‖ ≤ (Z : ℝ) * (N : ℝ) := by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul (hζ2_b z) (hN0 z ⟨hzm, hz⟩) (abs_nonneg _) Z.coe_nonneg
        dsimp only [w₂]
        calc ‖ζ z • u₂ z + ContinuousLinearMap.smulRight (fderiv ℝ ζ z) (u₁ z) +
                ContinuousLinearMap.smulRight (u₁ z) (fderiv ℝ ζ z) +
                u z • fderiv ℝ (fderiv ℝ ζ) z‖
            ≤ ‖ζ z • u₂ z + ContinuousLinearMap.smulRight (fderiv ℝ ζ z) (u₁ z) +
                ContinuousLinearMap.smulRight (u₁ z) (fderiv ℝ ζ z)‖ +
                ‖u z • fderiv ℝ (fderiv ℝ ζ) z‖ := norm_add_le _ _
          _ ≤ ‖ζ z • u₂ z + ContinuousLinearMap.smulRight (fderiv ℝ ζ z) (u₁ z)‖ +
                ‖ContinuousLinearMap.smulRight (u₁ z) (fderiv ℝ ζ z)‖ +
                ‖u z • fderiv ℝ (fderiv ℝ ζ) z‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖ζ z • u₂ z‖ + ‖ContinuousLinearMap.smulRight (fderiv ℝ ζ z) (u₁ z)‖ +
                ‖ContinuousLinearMap.smulRight (u₁ z) (fderiv ℝ ζ z)‖ +
                ‖u z • fderiv ℝ (fderiv ℝ ζ) z‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 4 * (Z : ℝ) * (N : ℝ) := by linarith
      · simp only [w₂, hζ0_out z hzm, hζ1_out z hzm, hζ2_out z hzm, zero_smul,
          ContinuousLinearMap.smulRight_zero, ContinuousLinearMap.zero_smulRight,
          smul_zero, add_zero, norm_zero]
        positivity
    have hw_supp : ∀ z, 0 ≤ z 0 → z ∉ closedBall x₀ R → w₂ z = 0 := fun z _ hout ↦ by
      have hnb : z ∉ ball x₀ R := fun h ↦ hout (ball_subset_closedBall h)
      simp [w₂, hζ0_out z hnb, hζ1_out z hnb, hζ2_out z hnb]
    have heq : eLpNorm w₂ 2 (volume.restrict Hpos) =
        eLpNorm w₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hopen_pos.measurableSet.nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict
          (measurableSet_closedBall.inter hopen_pos.measurableSet).nullMeasurableSet]
      congr 1; funext z
      by_cases hz : z ∈ closedBall x₀ R ∩ Hpos
      · simp [indicator_of_mem hz, indicator_of_mem hz.2]
      · rw [indicator_of_notMem hz]
        by_cases hz2 : z ∈ Hpos
        · rw [indicator_of_mem hz2]; exact hw_supp z (le_of_lt hz2) (fun h ↦ hz ⟨h, hz2⟩)
        · rw [indicator_of_notMem hz2]
    rw [heq]
    have hsub_pos : closedBall x₀ R ∩ Hpos ⊆ Hcl := fun z hz ↦ le_of_lt (show 0 < z 0 from hz.2)
    have hw2_aesm : AEStronglyMeasurable w₂ (volume.restrict (closedBall x₀ R ∩ Hpos)) :=
      (hw2_c.mono hsub_pos).aestronglyMeasurable
        (measurableSet_closedBall.inter hopen_pos.measurableSet)
    have hle := eLpNorm_le_of_ae_bound (μ := volume.restrict (closedBall x₀ R ∩ Hpos)) (p := 2)
      (C := (4 * (Z : ℝ)) * (N : ℝ)) hw2_aesm
      (ae_restrict_of_forall_mem (measurableSet_closedBall.inter hopen_pos.measurableSet)
        fun z hz ↦ hpt z (hsub_pos hz))
    have hmeas_le : volume (closedBall x₀ R ∩ Hpos) ≤ volume (closedBall x₀ R) :=
      measure_mono inter_subset_left
    have hvol_eq : volume (closedBall x₀ R) = volume (closedBall (0 : Euc m) R) :=
      Measure.addHaar_closedBall_center volume x₀ R
    have hfin : volume (closedBall x₀ R ∩ Hpos) ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne hmeas_le
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [hfin]) ENNReal.ofReal_ne_top)
      hle).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
    have hmono : (volume (closedBall x₀ R ∩ Hpos)).toReal ^ ((2 : ℝ)⁻¹) ≤
        (volume (closedBall (0 : Euc m) R)).toReal ^ ((2 : ℝ)⁻¹) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg
        (hvol_eq ▸ ENNReal.toReal_mono measure_closedBall_lt_top.ne hmeas_le) (by positivity)
    calc (volume (closedBall x₀ R ∩ Hpos)).toReal ^ ((2 : ℝ)⁻¹) * (4 * (Z : ℝ) * (N : ℝ))
        ≤ (volume (closedBall (0 : Euc m) R)).toReal ^ ((2 : ℝ)⁻¹) * (4 * (Z : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hmono (by positivity)
      _ = ((volume (closedBall (0 : Euc m) R)).toReal ^ ((2 : ℝ)⁻¹) * (4 * (Z : ℝ))) * (N : ℝ) :=
          by ring
  -- 3. Global Hölder estimate for `L_a w`.
  have hLw : HolderOnWith (Z * K + N * B₂) α
      (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a z i j • w₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Hcl := by
    let Lu : Euc m → ℝ := fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let Rem : Fin (m + 1) → Fin (m + 1) → Euc m → ℝ := fun i j z ↦
      fderiv ℝ ζ z (EuclideanSpace.single i 1) * u₁ z (EuclideanSpace.single j 1) +
      u₁ z (EuclideanSpace.single i 1) * fderiv ℝ ζ z (EuclideanSpace.single j 1) +
      u z * fderiv ℝ (fderiv ℝ ζ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hsplit : ∀ z, (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a z i j • w₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        ζ z • Lu z + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a z i j * Rem i j z := fun z ↦ by
      simp only [Lu, Rem, w₂, smul_eq_mul, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hLu_b : ∀ x : Hcl, x ∈ sH → ‖Lu x.val‖ ≤ (((m + 1 : ℝ≥0) ^ 2 * (M * N) : ℝ≥0) : ℝ) :=
      fun x hx ↦ by
        have hcb : x.val ∈ closedBall x₀ R ∩ Hcl := ⟨ball_subset_closedBall hx, x.property⟩
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                a x.val i j • u₂ x.val (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
            ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                |a x.val i j * u₂ x.val (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), (M : ℝ) * (N : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul (hM x.val hcb i j) ?_ (abs_nonneg _) M.coe_nonneg
              have h1 := (u₂ x.val).le_opNorm₂ (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)
              simp only [Real.norm_eq_abs, PiLp.norm_single, abs_one, mul_one] at h1
              exact h1.trans (hN2 x.val ⟨hx, x.property⟩)
          _ = (((m + 1 : ℝ≥0) ^ 2 * (M * N) : ℝ≥0) : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
    have hmain : HolderWith (Z * K + ((m + 1 : ℝ≥0) ^ 2 * (M * N)) * Z) α
        (fun x : Hcl ↦ ζ x.val • Lu x.val) :=
      hζ0_H.smul_of_eq_zero (hsub_on hK) (fun x ↦ hζ0_b x.val) hLu_b (fun x hx ↦ hζ0_out x.val hx)
    have hterm : ∀ i j : Fin (m + 1),
        HolderWith (N * (3 * Z * L + M * (3 * (Z * δ + Z)))) α
          (fun x : Hcl ↦ a x.val i j * Rem i j x.val) := fun i j ↦ by
      have hev1 : ∀ k : Fin (m + 1),
          HolderWith Z α (fun x : Hcl ↦ fderiv ℝ ζ x.val (EuclideanSpace.single k 1)) := fun k ↦ by
        refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
        rw [dist_eq_norm, ← sub_apply]
        have h1 := (fderiv ℝ ζ x.val - fderiv ℝ ζ y.val).le_opNorm (EuclideanSpace.single k 1)
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
        exact h1.trans (by simpa [dist_eq_norm] using hζ1_H.dist_le x y)
      have hev1_b : ∀ k : Fin (m + 1), ∀ x : Hcl,
          ‖fderiv ℝ ζ x.val (EuclideanSpace.single k 1)‖ ≤ Z := fun k x ↦ by
        have h1 := (fderiv ℝ ζ x.val).le_opNorm (EuclideanSpace.single k 1)
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
        exact h1.trans (hζ1_b x.val)
      have hev2 : HolderWith Z α
          (fun x : Hcl ↦ fderiv ℝ (fderiv ℝ ζ) x.val
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
        rw [dist_eq_norm, ← sub_apply, ← sub_apply]
        have h1 := (fderiv ℝ (fderiv ℝ ζ) x.val - fderiv ℝ (fderiv ℝ ζ) y.val).le_opNorm₂
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
        exact h1.trans (by simpa [dist_eq_norm] using hζ2_H.dist_le x y)
      have hev2_b : ∀ x : Hcl,
          ‖fderiv ℝ (fderiv ℝ ζ) x.val (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)‖ ≤ Z :=
        fun x ↦ by
          have h1 := (fderiv ℝ (fderiv ℝ ζ) x.val).le_opNorm₂
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
          exact h1.trans (hζ2_b x.val)
      have hu1_ev : ∀ k : Fin (m + 1),
          HolderOnWith (N * δ) α (fun x : Hcl ↦ u₁ x.val (EuclideanSpace.single k 1)) sH :=
              fun k ↦ by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        rw [dist_eq_norm, ← sub_apply]
        have h1 := (u₁ x.val - u₁ y.val).le_opNorm (EuclideanSpace.single k 1)
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
        exact h1.trans (by
          simpa [Subtype.dist_eq, dist_eq_norm] using hu1_hol.dist_le ⟨hx, x.property⟩ ⟨hy,
              y.property⟩)
      have hu1_ev_b : ∀ k : Fin (m + 1), ∀ x : Hcl, x ∈ sH →
          ‖u₁ x.val (EuclideanSpace.single k 1)‖ ≤ N := fun k x hx ↦ by
        have h1 := (u₁ x.val).le_opNorm (EuclideanSpace.single k 1)
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
        exact h1.trans (hN1 x.val ⟨hx, x.property⟩)
      have hr1 : HolderWith (Z * (N * δ) + N * Z) α
          (fun x : Hcl ↦ fderiv ℝ ζ x.val (EuclideanSpace.single i 1) *
            u₁ x.val (EuclideanSpace.single j 1)) := by
        simpa only [smul_eq_mul] using (hev1 i).smul_of_eq_zero (hu1_ev j) (hev1_b i)
          (hu1_ev_b j) (fun x hx ↦ by simp [hζ1_out x.val hx])
      have hr2 : HolderWith (Z * (N * δ) + N * Z) α
          (fun x : Hcl ↦ u₁ x.val (EuclideanSpace.single i 1) *
            fderiv ℝ ζ x.val (EuclideanSpace.single j 1)) := by
        have h := (hev1 j).smul_of_eq_zero (hu1_ev i) (hev1_b j) (hu1_ev_b i)
          (fun x hx ↦ by simp [hζ1_out x.val hx])
        simpa only [smul_eq_mul, mul_comm] using h
      have hr3 : HolderWith (Z * (N * δ) + N * Z) α
          (fun x : Hcl ↦ u x.val * fderiv ℝ (fderiv ℝ ζ) x.val
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        have h := hev2.smul_of_eq_zero (hsub_on hu_hol) hev2_b
          (fun x hx ↦ by simpa [Real.norm_eq_abs] using hN0 x.val ⟨hx, x.property⟩)
          (fun x hx ↦ by simp [hζ2_out x.val hx])
        simpa only [smul_eq_mul, mul_comm] using h
      have hRem_hol : HolderWith (N * (3 * (Z * δ + Z))) α (fun x : Hcl ↦ Rem i j x.val) := by
        refine ((hr1.add hr2).add hr3).mono (le_of_eq (by ring))
      have hRem_b : ∀ x : Hcl, x ∈ sH → ‖Rem i j x.val‖ ≤ ((3 * Z * N : ℝ≥0) : ℝ) := fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hb1 : |fderiv ℝ ζ x.val (EuclideanSpace.single i 1) *
            u₁ x.val (EuclideanSpace.single j 1)| ≤ (Z : ℝ) * (N : ℝ) := by
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using hev1_b i x)
            (by simpa [Real.norm_eq_abs] using hu1_ev_b j x hx) (abs_nonneg _) Z.coe_nonneg
        have hb2 : |u₁ x.val (EuclideanSpace.single i 1) *
            fderiv ℝ ζ x.val (EuclideanSpace.single j 1)| ≤ (Z : ℝ) * (N : ℝ) := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using hev1_b j x)
            (by simpa [Real.norm_eq_abs] using hu1_ev_b i x hx) (abs_nonneg _) Z.coe_nonneg
        have hb3 : |u x.val * fderiv ℝ (fderiv ℝ ζ) x.val
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ (Z : ℝ) * (N : ℝ) := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using hev2_b x)
            (hN0 x.val ⟨hx, x.property⟩) (abs_nonneg _) Z.coe_nonneg
        dsimp only [Rem]
        push_cast
        calc |fderiv ℝ ζ x.val (EuclideanSpace.single i 1) * u₁ x.val (EuclideanSpace.single j 1) +
                u₁ x.val (EuclideanSpace.single i 1) * fderiv ℝ ζ x.val
                    (EuclideanSpace.single j 1) +
                u x.val * fderiv ℝ (fderiv ℝ ζ) x.val (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)|
            ≤ |fderiv ℝ ζ x.val (EuclideanSpace.single i 1) * u₁ x.val (EuclideanSpace.single j 1) +
                u₁ x.val (EuclideanSpace.single i 1) * fderiv ℝ ζ x.val
                    (EuclideanSpace.single j 1)| +
              |u x.val * fderiv ℝ (fderiv ℝ ζ) x.val (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)| := abs_add_le _ _
          _ ≤ |fderiv ℝ ζ x.val (EuclideanSpace.single i 1) * u₁ x.val
              (EuclideanSpace.single j 1)| +
              |u₁ x.val (EuclideanSpace.single i 1) * fderiv ℝ ζ x.val
                  (EuclideanSpace.single j 1)| +
              |u x.val * fderiv ℝ (fderiv ℝ ζ) x.val (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)| := by gcongr; exact abs_add_le _ _
          _ ≤ 3 * (Z : ℝ) * (N : ℝ) := by linarith
      have hRem_0 : ∀ x : Hcl, x ∉ sH → Rem i j x.val = 0 := fun x hx ↦ by
        simp [Rem, hζ1_out x.val hx, hζ2_out x.val hx]
      have ha_on : HolderOnWith L α (fun x : Hcl ↦ a x.val i j) sH :=
        fun x hx y hy ↦ hL i j x.val ⟨ball_subset_closedBall hx, x.property⟩ y.val
          ⟨ball_subset_closedBall hy, y.property⟩
      have ha_b : ∀ x : Hcl, x ∈ sH → ‖a x.val i j‖ ≤ M := fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hM x.val ⟨ball_subset_closedBall hx, x.property⟩ i j
      have hprod := (ContinuousLinearMap.mul ℝ ℝ).holderWith_comp₂_of_eq_zero ha_on hRem_hol
        ha_b hRem_b hRem_0
      refine hprod.mono ?_
      have hmul_le : ‖ContinuousLinearMap.mul ℝ ℝ‖₊ ≤ 1 := by
        exact_mod_cast ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
      calc ‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (M * (N * (3 * (Z * δ + Z))) + 3 * Z * N * L)
          ≤ 1 * (M * (N * (3 * (Z * δ + Z))) + 3 * Z * N * L) :=
            mul_le_mul_of_nonneg_right hmul_le zero_le
        _ = N * (3 * Z * L + M * (3 * (Z * δ + Z))) := by ring
    have hsum : HolderWith
        (((m + 1 : ℝ≥0) ^ 2) * (N * (3 * Z * L + M * (3 * (Z * δ + Z))))) α
        (fun x : Hcl ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a x.val i j * Rem i j x.val) := by
      have hinner : ∀ i : Fin (m + 1),
          HolderWith ((m + 1 : ℝ≥0) * (N * (3 * Z * L + M * (3 * (Z * δ + Z))))) α
            (fun x : Hcl ↦ ∑ j : Fin (m + 1), a x.val i j * Rem i j x.val) := fun i ↦ by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
          HolderWith.sum (s := Finset.univ) fun j _ ↦ hterm i j
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq, mul_assoc] using
        HolderWith.sum (s := Finset.univ) fun i _ ↦ hinner i
    have htot := hmain.add hsum
    have htot' : HolderWith (Z * K + N * B₂) α
        (fun x : Hcl ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x.val i j • w₂ x.val (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      have hfun : (fun x : Hcl ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x.val i j • w₂ x.val (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          (fun x : Hcl ↦ ζ x.val • Lu x.val +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a x.val i j * Rem i j x.val) :=
        funext fun x ↦ hsplit x.val
      rw [hfun]
      refine htot.mono (le_of_eq ?_)
      dsimp only [B₂]
      ring
    exact hsub_hol htot'
  exact ⟨hw2_hol, hw_L2, hLw⟩

/-- **Localized half-ball variable-coefficient `C^{2,α}` Schauder estimate**:
for `0 < α < 1`, there is `C₀ > 0` depending only on `m` and `α` such that whenever
`2 (C₀ Λ / λ) (m+1)² (1 + 4^α) L R^α ≤ λ` and `ρ < R`, there is `C : ℝ≥0` (independent of
`x₀` with `x₀ 0 = 0`, `a`, and `u`) such that every `C²` function `u` on `ball x₀ R ∩ {x 0 > 0}`
with continuous extensions `(u, u₁, u₂)` to `ball x₀ R ∩ {x 0 ≥ 0}` vanishing on
`ball x₀ R ∩ {x 0 = 0}`, bounded by `N`, with a priori `α`-Hölder `u₂` and `K`-Hölder `L_a u` on
`ball x₀ R ∩ {x 0 ≥ 0}`, satisfies

`HolderOnWith (C * (K + N)) α u₂ (closedBall x₀ ρ ∩ {x 0 ≥ 0})`. -/
theorem exists_holderOnWith_halfBall {m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {lam Lam : ℝ} {L M : ℝ≥0} {R : ℝ}, 0 < lam →
        2 * (C₀ * (Lam / lam)) * ((m : ℝ) + 1) ^ 2 *
          ((1 + (4 : ℝ) ^ (α : ℝ)) * L * R ^ (α : ℝ)) ≤ lam →
        ∀ {ρ : ℝ}, ρ < R → ∃ C : ℝ≥0,
          ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
            {x₀ : EuclideanSpace ℝ (Fin (m + 1))},
            x₀ 0 = 0 →
            (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
            (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), (a x₀).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
            (∀ i j, HolderOnWith L α (fun x ↦ a x i j) (closedBall x₀ R ∩ {z | 0 ≤ z 0})) →
            (∀ x ∈ closedBall x₀ R ∩ {z | 0 ≤ z 0}, ∀ i j, |a x i j| ≤ M) →
            ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
              {u₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
              {u₂ : EuclideanSpace ℝ (Fin (m + 1)) →
                EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
              {N K V : ℝ≥0},
              ContDiffOn ℝ 2 u (ball x₀ R ∩ {z | 0 < z 0}) →
              ContinuousOn u (ball x₀ R ∩ {z | 0 ≤ z 0}) →
              ContinuousOn u₁ (ball x₀ R ∩ {z | 0 ≤ z 0}) →
              ContinuousOn u₂ (ball x₀ R ∩ {z | 0 ≤ z 0}) →
              (∀ z ∈ ball x₀ R, 0 < z 0 → fderiv ℝ u z = u₁ z) →
              (∀ z ∈ ball x₀ R, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z) →
              (∀ z ∈ ball x₀ R, z 0 = 0 → u z = 0) →
              (∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, |u z| ≤ N) →
              (∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, ‖u₁ z‖ ≤ N) →
              (∀ z ∈ ball x₀ R ∩ {z | 0 ≤ z 0}, ‖u₂ z‖ ≤ N) →
              HolderOnWith V α u₂ (ball x₀ R ∩ {z | 0 ≤ z 0}) →
              HolderOnWith K α
                (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  a z i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
                (ball x₀ R ∩ {z | 0 ≤ z 0}) →
              HolderOnWith (C * (K + N)) α u₂ (closedBall x₀ ρ ∩ {z | 0 ≤ z 0}) := by
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  obtain ⟨C₀, hC₀, hCS⟩ := exists_holderOnWith_halfSpace_compactSupport (m := m) hα hα1
  refine ⟨C₀, hC₀, fun {lam Lam L M R} hlam hsmall {ρ} hρR ↦ ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun {a x₀} _ _ _ _ _ {u u₁ u₂ N K V} _ _ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [closedBall_eq_empty.2 (hρR.trans_le hR), empty_inter]
    exact holderOnWith_empty _ _ _
  -- Build a fixed cutoff `ζ₀` equal to `1` near `closedBall 0 ρ` and supported in `ball 0 R`.
  obtain ⟨ζ₀, hζ₀, -, hζ₀1, hζ₀c, hζ₀s⟩ :=
    (isCompact_closedBall (0 : Euc m) ρ).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball hρR)
  obtain ⟨Z0, hZ0_h, hZ0_b⟩ :=
    (hζ₀.of_le (by norm_cast)).exists_holderWith_and_norm_le_of_hasCompactSupport hζ₀c hα1.le
  obtain ⟨Z1, hZ1_h, hZ1_b⟩ :=
    (hζ₀.fderiv_right (m := 1) (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport
      (hζ₀c.fderiv (𝕜 := ℝ)) hα1.le
  obtain ⟨Z2, hZ2_h, hZ2_b⟩ :=
    ((hζ₀.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1)
      (by norm_num)).exists_holderWith_and_norm_le_of_hasCompactSupport
      ((hζ₀c.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)) hα1.le
  let Z : ℝ≥0 := Z0 + Z1 + Z2
  have hZ0_le : Z0 ≤ Z := le_add_right le_self_add
  have hZ1_le : Z1 ≤ Z := le_add_right le_add_self
  have hZ2_le : Z2 ≤ Z := le_add_self
  let δ : ℝ≥0 := (2 * R).toNNReal ^ ((1 : ℝ) - α)
  let d : ℝ := (m : ℝ) + 1
  let κ : ℝ := C₀ * (Lam / lam)
  let Q : ℝ := d ^ 2 * (L * (2 : ℝ) ^ (α : ℝ)) / lam *
      (volume (ball (0 : Euc m) R)).toReal ^ (-((2 : ℝ)⁻¹)) + R ^ (-(d / 2 + α))
  let B₂ : ℝ≥0 := ((m + 1 : ℝ≥0) ^ 2) * (M * Z + (3 * Z * L + M * (3 * (Z * δ + Z))))
  let A₃ : ℝ := (volume (closedBall (0 : Euc m) R)).toReal ^ ((2 : ℝ)⁻¹) * (4 * (Z : ℝ))
  let C_final : ℝ≥0 := (2 * κ * ((Z : ℝ) / lam + (B₂ : ℝ) / lam + Q * A₃)).toNNReal
  refine ⟨C_final, fun {a x₀} hx₀0 hEll hEll' hL hM {u u₁ u₂ N K V}
      hu hu_c hu1_c hu2_c hu1_eq hu2_eq hu_zero hN0 hN1 hN2 hV hK ↦ ?_⟩
  have hlamLam : lam ≤ Lam := by
    simpa using (hEll (EuclideanSpace.single 0 1)).trans (hEll' _)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  -- Translate the cutoff to `x₀`.
  let ζ : Euc m → ℝ := fun x ↦ ζ₀ (x - x₀)
  have hζ_cd : ContDiff ℝ ∞ ζ := hζ₀.comp (contDiff_id.sub contDiff_const)
  have hζ_d1 : ∀ x, fderiv ℝ ζ x = fderiv ℝ ζ₀ (x - x₀) := fun x ↦ fderiv_comp_sub x₀
  have hζ_d2 : ∀ x, fderiv ℝ (fderiv ℝ ζ) x = fderiv ℝ (fderiv ℝ ζ₀) (x - x₀) := fun x ↦ by
    rw [show fderiv ℝ ζ = fun y ↦ fderiv ℝ ζ₀ (y - x₀) from funext hζ_d1]
    exact fderiv_comp_sub x₀
  have hζ_s : tsupport ζ ⊆ ball x₀ R := fun x hx ↦ by
    simpa [dist_eq_norm] using hζ₀s (tsupport_comp_subset_preimage ζ₀
      (continuous_id.sub continuous_const) hx)
  have hζ_1 : closedBall x₀ ρ ⊆ interior (ζ ⁻¹' {1}) := fun x hx ↦
    preimage_interior_subset_interior_preimage (continuous_id.sub continuous_const)
      (hζ₀1 (by simpa [dist_eq_norm] using hx))
  have hζ0_hol : HolderWith Z α ζ := fun x y ↦ by
    simpa only [eDist_eq_eNorm_sub, sub_sub_sub_cancel_right] using
      (hZ0_h.mono hZ0_le) (x - x₀) (y - x₀)
  have hζ0_b : ∀ x, ‖ζ x‖ ≤ Z := fun x ↦ (hZ0_b (x - x₀)).trans (by exact_mod_cast hZ0_le)
  have hζ1_hol : HolderWith Z α (fderiv ℝ ζ) := fun x y ↦ by
    rw [hζ_d1 x, hζ_d1 y]
    simpa only [eDist_eq_eNorm_sub, sub_sub_sub_cancel_right] using
      (hZ1_h.mono hZ1_le) (x - x₀) (y - x₀)
  have hζ1_b : ∀ x, ‖fderiv ℝ ζ x‖ ≤ Z := fun x ↦ by
    rw [hζ_d1]; exact (hZ1_b (x - x₀)).trans (by exact_mod_cast hZ1_le)
  have hζ2_hol : HolderWith Z α (fderiv ℝ (fderiv ℝ ζ)) := fun x y ↦ by
    rw [hζ_d2 x, hζ_d2 y]
    simpa only [eDist_eq_eNorm_sub, sub_sub_sub_cancel_right] using
      (hZ2_h.mono hZ2_le) (x - x₀) (y - x₀)
  have hζ2_b : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ Z := fun x ↦ by
    rw [hζ_d2]; exact (hZ2_b (x - x₀)).trans (by exact_mod_cast hZ2_le)
  have hζ0_out : ∀ x ∉ ball x₀ R, ζ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hζ_s h)
  have hζ1_out : ∀ x ∉ ball x₀ R, fderiv ℝ ζ x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hζ_s h)
  have hζ2_out : ∀ x ∉ ball x₀ R, fderiv ℝ (fderiv ℝ ζ) x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hζ_s (tsupport_fderiv_subset ℝ h))
  -- Regularity of `w = ζ * u` and Lipschitz bounds for `u`, `u₁`.
  have hopen_bh : IsOpen (ball x₀ R ∩ Hpos) := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
  obtain ⟨hw_cd, hw_c, hw1_c, hw2_c, hw1_eq, hw2_eq, hw_zero, hw_supp⟩ :=
    cutoff_halfBall_regularity hζ_cd hζ_s hu hu_c hu1_c hu2_c hu1_eq hu2_eq hu_zero
  have hu_lip : LipschitzOnWith N u (ball x₀ R ∩ Hcl) :=
    lipschitzOnWith_halfBall_of_hasFDerivAt hu_c (fun z hzm hz ↦ by
      rw [← hu1_eq z hzm hz]
      exact ((hu.differentiableOn (by norm_num)).differentiableAt
        (hopen_bh.mem_nhds ⟨hzm, hz⟩)).hasFDerivAt) hN1
  have hu1_lip : LipschitzOnWith N u₁ (ball x₀ R ∩ Hcl) :=
    lipschitzOnWith_halfBall_of_hasFDerivAt hu1_c (fun z hzm hz ↦ by
      have hfd : HasFDerivAt (fderiv ℝ u) (u₂ z) z := by
        rw [← hu2_eq z hzm hz]
        exact (((hu.fderiv_of_isOpen hopen_bh (by norm_num)).differentiableOn one_ne_zero)
          |>.differentiableAt (hopen_bh.mem_nhds ⟨hzm, hz⟩)).hasFDerivAt
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [hopen_bh.mem_nhds ⟨hzm, hz⟩] with y hy
      exact (hu1_eq y hy.1 hy.2).symm) hN2
  obtain ⟨⟨Vw, hVw⟩, hw_L2, hLw⟩ := cutoff_halfBall_holder_and_L2 hα1 hL hM
    hζ0_hol hζ0_b hζ1_hol hζ1_b hζ2_hol hζ2_b hζ0_out hζ1_out hζ2_out
    hN0 hN1 hN2 hu_lip hu1_lip hV hK hw2_c
  -- Apply the compact-support variable-coefficient half-space estimate.
  have hkey := hCS hx₀0 hlam hEll hEll' hR hsmall hL hw_cd hw_c hw1_c hw2_c hw1_eq hw2_eq
    hw_zero hw_supp hVw hLw
  -- On `closedBall x₀ ρ ∩ Hcl`, `ζ ≡ 1` locally so `w₂ = u₂`.
  let w₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun x ↦
    ζ x • u₂ x + ContinuousLinearMap.smulRight (fderiv ℝ ζ x) (u₁ x) +
    ContinuousLinearMap.smulRight (u₁ x) (fderiv ℝ ζ x) + u x • fderiv ℝ (fderiv ℝ ζ) x
  have hwu2 : ∀ x ∈ closedBall x₀ ρ ∩ Hcl, w₂ x = u₂ x := fun x hx ↦ by
    have hnhd : ζ ⁻¹' {1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hζ_1 hx.1)
    have hζ1 : ζ x = 1 := mem_of_mem_nhds hnhd
    have hfd1 : fderiv ℝ ζ x = 0 := by
      have hev : ζ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem hnhd fun y hy ↦ hy
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ ζ) x = 0 := by
      have hev : fderiv ℝ ζ =ᶠ[𝓝 x] fun _ ↦ (0 : Euc m →L[ℝ] ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds (hζ_1 hx.1)] with y hy
        have hev' : ζ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hy) fun z hz ↦ hz
        rw [hev'.fderiv_eq, fderiv_const_apply]
      rw [hev.fderiv_eq, fderiv_const_apply]
    simp [w₂, hζ1, hfd1, hfd2]
  -- Compare the constant with `C_final * (K + N)`.
  have hC_le : 2 * κ * (((Z * K + N * B₂ : ℝ≥0) : ℝ) / lam +
        Q * (eLpNorm w₂ 2 (volume.restrict Hpos)).toReal) ≤
      (C_final * (K + N) : ℝ≥0) := by
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hRHS_nn : 0 ≤ 2 * κ * ((Z : ℝ) / lam + (B₂ : ℝ) / lam + Q * A₃) := by positivity
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hRHS_nn]
    set kR : ℝ := (K : ℝ)
    set nR : ℝ := (N : ℝ)
    set zR : ℝ := (Z : ℝ)
    set bR : ℝ := (B₂ : ℝ)
    have hL2' : (eLpNorm w₂ 2 (volume.restrict Hpos)).toReal ≤ A₃ * nR := hw_L2
    have h1 : (zR * kR + nR * bR) / lam + Q * (eLpNorm w₂ 2 (volume.restrict Hpos)).toReal ≤
        (zR * kR + nR * bR) / lam + Q * (A₃ * nR) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hL2' hQ)
    have h2 : (zR * kR + nR * bR) / lam + Q * (A₃ * nR) ≤
        (zR / lam + bR / lam + Q * A₃) * (kR + nR) := by
      have ha : 0 ≤ zR / lam * nR := by positivity
      have hb : 0 ≤ bR / lam * kR := by positivity
      have hc : 0 ≤ Q * A₃ * kR := by positivity
      have hdiff : (zR / lam + bR / lam + Q * A₃) * (kR + nR) -
          ((zR * kR + nR * bR) / lam + Q * (A₃ * nR)) =
          zR / lam * nR + bR / lam * kR + Q * A₃ * kR := by ring
      linarith
    have h3 : 2 * κ * ((zR * kR + nR * bR) / lam +
          Q * (eLpNorm w₂ 2 (volume.restrict Hpos)).toReal) ≤
        2 * κ * ((zR / lam + bR / lam + Q * A₃) * (kR + nR)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    exact h3.trans_eq (by push_cast; ring)
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [← hwu2 x hx, ← hwu2 y hy]
  have hd := hkey.dist_le hx.2 hy.2
  rw [Real.coe_toNNReal _ (by positivity)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    (by simpa [Q, d, κ, B₂, w₂, Hpos, δ] using hC_le) (by positivity))

end HalfSpaceVariableCoeff

end TauCeti.PDE
