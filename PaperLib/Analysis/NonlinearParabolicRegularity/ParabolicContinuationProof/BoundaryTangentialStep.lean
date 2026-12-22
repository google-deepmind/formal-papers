module

public import
PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.TangentialStepHelpers
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.Holder.HadamardComposition
import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HolderNemytskii
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.PDE.NonlinearParabolicRegularity.ParabolicJetDecomposition
import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Higher-Order Boundary Tangential Difference-Quotient Bootstrap Step

Provides the higher-order tangential difference-quotient bootstrap step (`(k, L) ≠ (0, [])`,
`s ≠ lastIdx hn`, `∀ q ∈ L, q ≠ lastIdx hn`) on `{y ∈ ball 0 r_hi | 0 ≤ y (lastIdx hn)} × [0, τ]`
via frozen-coefficient half-space absorption (`halfSpace_frozen_absorption_estimate`) and compact
subsequential extraction (`exists_parabolicC2_subseq_limit_of_uniform_compactSupport`).

## Main declarations

* `TauCeti.PDE.boundary_tangential_diffQuot_step`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.Holder
open PaperLib.Analysis.PDE.Parabolic
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction Interval
open PaperLib.Analysis.PDE (exists_smooth_radial_cutoff matrixPartialDeriv_fderiv_eq
  exists_holderSpace_of_smooth_compactSupport diffQuotSpatial_val_norm_le
  diffQuotSpatial_dx_norm_le halfSpace_frozen_absorption_estimate
  uniform_constTimeSmoothParabolicC2_diffQuot_le base_U_bounds)
open PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof

variable {n : ℕ}

/-! ### Higher-order boundary tangential difference-quotient step -/

section BoundaryTangentialStep

private lemma step_hA_global {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : EuclideanSpace ℝ (Fin n) × BootJet4 n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {τ : ℝ} {hτ : 0 < τ}
    (w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (v : EuclideanSpace ℝ (Fin n) × BootJet4 n) (hv : ‖v‖ = 1) :
    ∃ fv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, fv p = fderiv ℝ F_ext (bootJetOf w₀ p.val.space (slabTime p)) v) ∧
      ‖fv‖ ≤ M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖w₀‖))) := by
  let K_w₀ : ℝ := ((n : ℝ) + 6) * ‖w₀‖
  have hKw₀_nn : 0 ≤ K_w₀ := by positivity
  let g_fn : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ := fun p ↦
    fderiv ℝ F_ext (bootJetOf w₀ p.val.space (slabTime p)) v
  have hg_bd : ∀ p, ‖g_fn p‖ ≤ M₁ := fun p ↦ by
    simpa only [g_fn, Real.norm_eq_abs, hv, mul_one] using
      hF_bd_dir v (bootJetOf w₀ p.val.space (slabTime p))
  let H_a := max (2 * M₁) (M₂ * (2 + 2 * K_w₀))
  have hHa_nn : 0 ≤ H_a := by positivity
  have hg_hold : ∀ p q, dist (g_fn p) (g_fn q) ≤ H_a * dist p q ^ (1 / 2 : ℝ) := fun p q ↦ by
    rw [Real.dist_eq]
    by_cases h1 : 1 ≤ dist p q
    · have hp1 := hg_bd p; have hq1 := hg_bd q; rw [Real.norm_eq_abs] at hp1 hq1
      calc |g_fn p - g_fn q| ≤ (2 * M₁) * 1 := by linarith [abs_sub (g_fn p) (g_fn q)]
        _ ≤ H_a * dist p q ^ (1 / 2 : ℝ) :=
            mul_le_mul (le_max_left _ _) (Real.one_le_rpow h1 (by norm_num)) zero_le_one hHa_nn
    · push Not at h1
      have hle_d : dist p q ≤ dist p q ^ (1 / 2 : ℝ) :=
        (Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num))
      have hdx : ‖p.val.space - q.val.space‖ ≤ dist p q := by
        rw [dist_slab_eq_parabolicDist, parabolicDist_def]
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have hj := holder_jet4Of_le_of_parabolicC2 w₀ p.val.space q.val.space
        (slabTime p) (slabTime q)
      have hpd_eq : parabolicDist (p.val.space, (slabTime p).val) (q.val.space, (slabTime q).val) =
          dist p q := by
        rw [dist_slab_eq_parabolicDist, parabolicDist_def, parabolicDist_def,
          coe_slabTime, coe_slabTime]
      rw [hpd_eq] at hj
      have hb_dist : dist (bootJetOf w₀ p.val.space (slabTime p))
          (bootJetOf w₀ q.val.space (slabTime q)) ≤ (2 + 2 * K_w₀) * dist p q ^ (1 / 2 : ℝ) := by
        rw [dist_eq_norm, bootJetOf_apply, bootJetOf_apply, Prod.norm_def]
        exact max_le (hdx.trans (hle_d.trans (le_mul_of_one_le_left
          (Real.rpow_nonneg dist_nonneg _) (by linarith [hKw₀_nn]))))
          (hj.trans (mul_le_mul_of_nonneg_right
            (by linarith [hKw₀_nn]) (Real.rpow_nonneg dist_nonneg _)))
      calc |g_fn p - g_fn q|
          ≤ M₂ * ‖v‖ * dist (bootJetOf w₀ p.val.space (slabTime p))
              (bootJetOf w₀ q.val.space (slabTime q)) :=
            hF_lip_dir v (bootJetOf w₀ p.val.space (slabTime p))
              (bootJetOf w₀ q.val.space (slabTime q))
        _ ≤ M₂ * 1 * ((2 + 2 * K_w₀) * dist p q ^ (1 / 2 : ℝ)) := by
            rw [hv]
            exact mul_le_mul_of_nonneg_left hb_dist (mul_nonneg hM₂ zero_le_one)
        _ = M₂ * (2 + 2 * K_w₀) * dist p q ^ (1 / 2 : ℝ) := by ring
        _ ≤ H_a * dist p q ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  let fv := mkHolderSpace (by norm_num : (0 : ℝ≥0) < 1 / 2) hHa_nn hg_bd fun p q ↦ by
    simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] using hg_hold p q
  refine ⟨fv, fun p ↦ mkHolderSpace_apply (by norm_num) hHa_nn hg_bd _ p, ?_⟩
  refine (norm_mkHolderSpace_le (by norm_num) hM₁ hHa_nn hg_bd _).trans ?_
  dsimp only [H_a, K_w₀]
  exact le_rfl

private lemma step_hA₀_par {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext)
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    {τ : ℝ} {hτ : 0 < τ}
    (w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (t0 : Icc (0 : ℝ) τ) (hw₀_mem : bootJetOf w₀ 0 t0 ∈ K_tube)
    (A_hs a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hA_eq : ∀ i j p, A_hs i j p = fderiv ℝ F_ext (bootJetOf w₀ p.val.space (slabTime p))
      (0, 0, 0, Matrix.single i j 1))
    (ha_def : ∀ i j, a i j = (1 / 2 : ℝ) • (A_hs i j + A_hs j i)) :
    IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁)
      (Matrix.of fun i j ↦ a i j (slabMk 0 t0)) := by
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a i j (slabMk 0 t0)
  have hsymm : A₀.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, A₀, Matrix.of_apply, ha_def, HolderSpace.smul_apply,
      HolderSpace.add_apply, smul_eq_mul]
    rw [add_comm]
  obtain ⟨_, _, _, hq_quad⟩ := isUniformlyParabolicMatrix_iff.mp (hK_par _ hw₀_mem)
  refine isUniformlyParabolicMatrix_iff.mpr ⟨by positivity, by linarith, hsymm, fun ξ ↦ ?_⟩
  have hsymm_sum : A₀.toQuadraticForm' ξ =
      (Matrix.of fun i j ↦ A_hs i j (slabMk 0 t0)).toQuadraticForm' ξ := by
    rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, A₀ i j * ξ i * ξ j =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk 0 t0) * ξ i * ξ j +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A_hs j i (slabMk 0 t0) * ξ i * ξ j := by
      simp only [A₀, Matrix.of_apply, ha_def, HolderSpace.smul_apply, HolderSpace.add_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, A_hs j i (slabMk 0 t0) * ξ i * ξ j =
        ∑ i : Fin n, ∑ j : Fin n, A_hs i j (slabMk 0 t0) * ξ i * ξ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_assoc, mul_comm (ξ i) (ξ j)]
    rw [h1, h2]
    simp only [Matrix.of_apply]
    ring
  have hA_mat : (Matrix.of fun i j ↦ A_hs i j (slabMk 0 t0)) =
      matrixPartialDeriv (fun R ↦ F_ext ((bootJetOf w₀ 0 t0).1, (bootJetOf w₀ 0 t0).2.1,
        (bootJetOf w₀ 0 t0).2.2.1, R)) (bootJetOf w₀ 0 t0).2.2.2 := by
    ext i j
    rw [Matrix.of_apply, hA_eq, space_slabMk, slabTime_slabMk,
      matrixPartialDeriv_fderiv_eq hF_cd]
  have hq' := hq_quad ξ
  rw [← toQuadraticForm'_eq_doubleSum, ← hA_mat] at hq'
  rw [← toQuadraticForm'_eq_doubleSum, hsymm_sum]
  have h1 : lam₁ / 2 * ‖ξ‖ ^ 2 ≤ lam₁ * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hlam₁]) (sq_nonneg _)
  have h2 : Lam₁ * ‖ξ‖ ^ 2 ≤ 2 * Lam₁ * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hlam₁, hLam₁]) (sq_nonneg _)
  exact ⟨h1.trans hq'.1, hq'.2.trans h2⟩

private lemma step_hdG_loc (hn : 0 < n) {τ : ℝ} {hτ : 0 < τ}
    {r_cut h M_norm_W : ℝ} (hMW_nn : 0 ≤ M_norm_W)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, 0 ≤ χ_s x ∧ χ_s x ≤ 1)
    (hχs_supp : tsupport χ_s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) {s : Fin n} (e_s : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e_s‖ = 1)
    (hW_mem_le_A : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      ‖W (s :: List.ofFn σ) j.val‖ ≤ M_norm_W)
    (hW_mem_le_B : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
      ‖W (s :: List.ofFn σ) k‖ ≤ M_norm_W) :
    let M_dG : ℝ := 1 + ((n : ℝ) + 2) * M_norm_W
    let H_dG_raw : ℝ := ((n : ℝ) + 6) * M_norm_W
    let H_dG : ℝ := 2 * M_dG + ‖χs_hs‖ * M_dG + H_dG_raw
    let dG_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
      (e_s,
        fun l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          ∫ θ in (0 : ℝ)..1,
            jet4Of (W (s :: List.ofFn σ) j.val) (hsEvenAbs hn p.val.space + (θ * h) • e_s)
              (slabTime p) else 0,
        fun l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          ∫ θ in (0 : ℝ)..1,
            jet4Of (W (s :: List.ofFn σ) k) (hsEvenAbs hn p.val.space + (θ * h) • e_s)
              (slabTime p) else 0)
    (∀ p, ‖χ_s p.val.space • dG_raw p‖ ≤ M_dG) ∧
      (∀ p q, ‖χ_s p.val.space • dG_raw p - χ_s q.val.space • dG_raw q‖ ≤
        H_dG * dist p q ^ (1 / 2 : ℝ)) := by
  intro M_dG H_dG_raw H_dG dG_raw
  have hMdG_nn : 0 ≤ M_dG :=
    add_nonneg zero_le_one (mul_nonneg (add_nonneg (Nat.cast_nonneg n) (by norm_num)) hMW_nn)
  have hHdG_raw_nn : 0 ≤ H_dG_raw :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg n) (by norm_num)) hMW_nn
  have hhs_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖hsEvenAbs hn y₁ - hsEvenAbs hn y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using (lipschitzWith_hsEvenAbs hn).dist_le_mul y₁ y₂
  have hbd : ∀ p, p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      ‖dG_raw p‖ ≤ M_dG := fun p _ ↦ by
    dsimp only [dG_raw]
    rw [Prod.norm_def]
    refine max_le (he_norm.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hMW_nn))) ?_
    rw [Prod.norm_def]
    have hint_bd : ∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ‖u‖ ≤ M_norm_W →
        ‖∫ θ in (0 : ℝ)..1, jet4Of u (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p)‖ ≤
          ((n : ℝ) + 2) * M_norm_W := fun u hu ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ((n : ℝ) + 2) * ‖u‖)
        (fun θ _ ↦ norm_jet4Of_le_of_parabolicC2 u
          (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p))
      simp only [sub_zero, abs_one, mul_one] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    refine max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun j ↦ ?_)
      (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦ ?_)
    · dsimp only
      split_ifs
      · exact (hint_bd _ (hW_mem_le_A l σ j)).trans
          (le_add_of_nonneg_left zero_le_one)
      · simpa using hMdG_nn
    · dsimp only
      split_ifs
      · exact (hint_bd _ (hW_mem_le_B l σ)).trans
          (le_add_of_nonneg_left zero_le_one)
      · simpa using hMdG_nn
  have hhold : ∀ p q, dist p q < 1 →
      p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      q.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_cut + 1) →
      ‖dG_raw p - dG_raw q‖ ≤ H_dG_raw * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := fun p q _ _ _ ↦ by
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    dsimp only [dG_raw]
    rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero]
    refine max_le (by positivity) ?_
    rw [Prod.norm_def]
    have hint_diff :
        ∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ‖u‖ ≤ M_norm_W →
        ‖(∫ θ in (0 : ℝ)..1,
            jet4Of u (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p)) -
          (∫ θ in (0 : ℝ)..1,
            jet4Of u (hsEvenAbs hn q.val.space + (θ * h) • e_s) (slabTime q))‖ ≤
          H_dG_raw * dist p q ^ (1 / 2 : ℝ) := fun u hu ↦ by
      have hcont1 : @Continuous ℝ (BootJet4 n) _
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (fun θ ↦ jet4Of u (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p)) :=
        (step_hcont_jet4 u (slabTime p)).comp (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))
      have hcont2 : @Continuous ℝ (BootJet4 n) _
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (fun θ ↦ jet4Of u (hsEvenAbs hn q.val.space + (θ * h) • e_s) (slabTime q)) :=
        (step_hcont_jet4 u (slabTime q)).comp (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))
      have hi1 := @Continuous.intervalIntegrable (BootJet4 n) _ MeasureTheory.volume _ _ hcont1 0 1
      have hi2 := @Continuous.intervalIntegrable (BootJet4 n) _ MeasureTheory.volume _ _ hcont2 0 1
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := H_dG_raw * dist p q ^ (1 / 2 : ℝ)) fun θ _ ↦ by
        have hj := holder_jet4Of_le_of_parabolicC2 u
          (hsEvenAbs hn p.val.space + (θ * h) • e_s)
          (hsEvenAbs hn q.val.space + (θ * h) • e_s) (slabTime p) (slabTime q)
        have hpd : parabolicDist (hsEvenAbs hn p.val.space + (θ * h) • e_s, (slabTime p).val)
              (hsEvenAbs hn q.val.space + (θ * h) • e_s, (slabTime q).val) ≤ dist p q := by
          rw [dist_slab_eq_parabolicDist, parabolicDist_def, parabolicDist_def]
          simp only [coe_slabTime,
            show (hsEvenAbs hn p.val.space + (θ * h) • e_s) -
              (hsEvenAbs hn q.val.space + (θ * h) • e_s) =
              hsEvenAbs hn p.val.space - hsEvenAbs hn q.val.space by abel]
          linarith [hhs_lip p.val.space q.val.space]
        exact hj.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
          (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hpd (by norm_num))
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _) hHdG_raw_nn)
      simpa only [sub_zero, abs_one, mul_one] using hle
    exact max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun j ↦ by
        simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
        split_ifs
        · exact hint_diff _ (hW_mem_le_A l σ j)
        · simp only [sub_self, norm_zero]
          exact mul_nonneg hHdG_raw_nn (Real.rpow_nonneg dist_nonneg _))
      (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun σ ↦ by
          simp only [Prod.snd_sub, Pi.sub_apply]
          split_ifs
          · exact hint_diff _ (hW_mem_le_B l σ)
          · simp only [sub_self, norm_zero]
            exact mul_nonneg hHdG_raw_nn (Real.rpow_nonneg dist_nonneg _))
  simpa only [Real.one_rpow, div_one, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] using
    holder_cutoff_smul_of_bound (hπ := lipschitzWith_slabSpace) 0 r_cut (hδ := zero_lt_one)
      hMdG_nn hHdG_raw_nn χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp dG_raw hbd hhold

private lemma step_hdG_eq (hn : 0 < n) {τ : ℝ} {hτ : 0 < τ}
    {r_cut r_mid r_hi h₀ h : ℝ} (hrc2 : r_cut < r_mid) (hrc3 : r_mid < r_hi)
    (hh₀_1 : h₀ ≤ (r_hi - r_mid) / 2)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχs_supp : tsupport χ_s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) {s : Fin n} (hs : s ≠ lastIdx hn) (hh_le : |h| ≤ h₀)
    (hw_dA : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      (∀ r : Fin l.val, σ r ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W (s :: List.ofFn σ) j.val (slabMk y t) =
          spatialFDerivL (W (List.ofFn σ) j.val) (slabMk y t) (EuclideanSpace.single s 1))
    (hw_dB : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
      (∀ r : Fin l.val, σ r ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W (s :: List.ofFn σ) k (slabMk y t) =
          spatialFDerivL (W (List.ofFn σ) k) (slabMk y t) (EuclideanSpace.single s 1))
    (e_s : EuclideanSpace ℝ (Fin n)) (he_def : e_s = EuclideanSpace.single s 1)
    (G_loc_1 G_loc_2 dG_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k)
    (hG1_def : ∀ p, G_loc_1 p = χ_s p.val.space • evalTangLowerGrid hn W L.length k
      (hsEvenAbs hn p.val.space + h • e_s) (slabTime p))
    (hG2_def : ∀ p, G_loc_2 p = χ_s p.val.space • evalTangLowerGrid hn W L.length k
      (hsEvenAbs hn p.val.space) (slabTime p))
    (hdG_def : ∀ p, dG_raw p =
      (e_s,
        fun l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          ∫ θ in (0 : ℝ)..1,
            jet4Of (W (s :: List.ofFn σ) j.val) (hsEvenAbs hn p.val.space + (θ * h) • e_s)
              (slabTime p) else 0,
        fun l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
          ∫ θ in (0 : ℝ)..1,
            jet4Of (W (s :: List.ofFn σ) k) (hsEvenAbs hn p.val.space + (θ * h) • e_s)
              (slabTime p) else 0)) :
    ∀ p, G_loc_1 p - G_loc_2 p = h • (χ_s p.val.space • dG_raw p) := fun p ↦ by
  subst he_def
  by_cases hp : p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut
  · have hp_hs : hsEvenAbs hn p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut := by
      simpa [mem_closedBall, dist_zero_right, hsEvenAbs_norm_eq] using hp
    have hhs_nn : 0 ≤ (hsEvenAbs hn p.val.space) (lastIdx hn) := by simp [hsEvenAbs_apply]
    rw [hG1_def p, hG2_def p, hdG_def p, ← smul_sub]
    have hsub : evalTangLowerGrid hn W L.length k
          (hsEvenAbs hn p.val.space + h • EuclideanSpace.single s 1) (slabTime p) -
        evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space) (slabTime p) =
        h • (EuclideanSpace.single s 1,
          fun l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
            ∫ θ in (0 : ℝ)..1,
              jet4Of (W (s :: List.ofFn σ) j.val)
                (hsEvenAbs hn p.val.space + (θ * h) • EuclideanSpace.single s 1) (slabTime p)
            else 0,
          fun l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
            ∫ θ in (0 : ℝ)..1,
              jet4Of (W (s :: List.ofFn σ) k)
                (hsEvenAbs hn p.val.space + (θ * h) • EuclideanSpace.single s 1) (slabTime p)
            else 0) := by
      rw [evalTangLowerGrid_apply, evalTangLowerGrid_apply, Prod.mk_sub_mk, Prod.mk_sub_mk,
        Prod.smul_mk, Prod.smul_mk]
      refine Prod.ext (add_sub_cancel_left _ _) (Prod.ext ?_ ?_)
      · funext l σ j
        simp only [Pi.sub_apply, Pi.smul_apply]
        split_ifs with hσ
        · exact step_hftc_jet4 hn hrc2 hrc3 hh₀_1 hs hh_le
            (W (List.ofFn σ) j.val) (W (s :: List.ofFn σ) j.val)
            (hw_dA l σ j hσ) (hsEvenAbs hn p.val.space) hp_hs hhs_nn (slabTime p)
        · simp
      · funext l σ
        simp only [Pi.sub_apply, Pi.smul_apply]
        split_ifs with hσ
        · exact step_hftc_jet4 hn hrc2 hrc3 hh₀_1 hs hh_le
            (W (List.ofFn σ) k) (W (s :: List.ofFn σ) k)
            (hw_dB l σ hσ) (hsEvenAbs hn p.val.space) hp_hs hhs_nn (slabTime p)
        · simp
    rw [hsub, smul_comm]
  · have h0 : χ_s p.val.space = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (hχs_supp hmem)
    simp [hG1_def p, hG2_def p, h0]

private lemma contDiff_closedBall_bounds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG_cd : ContDiff ℝ ∞ G) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ q ∈ closedBall (0 : E) R, ‖fderiv ℝ G q‖ ≤ M₁) ∧
      (∀ q ∈ closedBall (0 : E) R, ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ M₂) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨q₁, -, hq₁⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR⟩
    ((hG_cd.fderiv_right (m := ∞) (by simp)).continuous.continuousOn.norm)
  obtain ⟨q₂, -, hq₂⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR⟩ (((hG_cd.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).continuous.continuousOn.norm)
  exact ⟨max 0 ‖fderiv ℝ G q₁‖, max 0 ‖fderiv ℝ (fderiv ℝ G) q₂‖, le_max_left _ _, le_max_left _ _,
    fun q hq ↦ (hq₁ hq).trans (le_max_right _ _), fun q hq ↦ (hq₂ hq).trans (le_max_right _ _)⟩

private lemma step_hadamard_dG_pkg (hn : 0 < n)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {r_cut r_mid r_hi h₀ R_x : ℝ} (hrc2 : r_cut < r_mid) (hrc3 : r_mid < r_hi)
    (hh₀_pos : 0 < h₀) (hh₀_1 : h₀ ≤ (r_hi - r_mid) / 2)
    {s : Fin n} (hs : s ≠ lastIdx hn)
    (hRx_nn : 0 ≤ R_x) (hRx_ge : r_cut + 1 + h₀ ≤ R_x)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, 0 ≤ χ_s x ∧ χ_s x ≤ 1)
    (hχs_supp : tsupport χ_s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length)
    (hG_cd : ContDiff ℝ ∞ (lowerPDEForcing F_ext k L hk))
    (hw_dA : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      (∀ r : Fin l.val, σ r ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W (s :: List.ofFn σ) j.val (slabMk y t) =
          spatialFDerivL (W (List.ofFn σ) j.val) (slabMk y t) (EuclideanSpace.single s 1))
    (hw_dB : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
      (∀ r : Fin l.val, σ r ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W (s :: List.ofFn σ) k (slabMk y t) =
          spatialFDerivL (W (List.ofFn σ) k) (slabMk y t) (EuclideanSpace.single s 1)) :
    ∃ C_dG : ℝ, 0 ≤ C_dG ∧
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ h₀ →
        ∃ dG : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          (∀ p, dG p = h⁻¹ * (lowerPDEForcing F_ext k L hk
              (χ_s p.val.space • evalTangLowerGrid hn W L.length k
                (hsEvenAbs hn p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) -
            lowerPDEForcing F_ext k L hk
              (χ_s p.val.space • evalTangLowerGrid hn W L.length k
                (hsEvenAbs hn p.val.space) (slabTime p)))) ∧
          ‖dG‖ ≤ C_dG := by
  let M_norm_W : ℝ := ‖W [] 0‖ +
    (∑ l : Fin (L.length + 1), ∑ σ : Fin l.val → Fin n, ∑ j : Fin k, ‖W (List.ofFn σ) j.val‖) +
    (∑ l : Fin L.length, ∑ σ : Fin l.val → Fin n, ‖W (List.ofFn σ) k‖) +
    (∑ l : Fin (L.length + 1), ∑ σ : Fin l.val → Fin n, ∑ j : Fin k,
      ‖W (s :: List.ofFn σ) j.val‖) +
    (∑ l : Fin L.length, ∑ σ : Fin l.val → Fin n, ‖W (s :: List.ofFn σ) k‖) + ‖W [s] 0‖
  have hMW_nn : 0 ≤ M_norm_W := by positivity
  have hS1 : 0 ≤ ∑ l' : Fin L.length, ∑ σ' : Fin l'.val → Fin n, ‖W (List.ofFn σ') k‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS2 : 0 ≤ ∑ l' : Fin L.length, ∑ σ' : Fin l'.val → Fin n, ‖W (s :: List.ofFn σ') k‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS3 : 0 ≤ ∑ l' : Fin (L.length + 1),
      ∑ σ' : Fin l'.val → Fin n, ∑ j' : Fin k, ‖W (List.ofFn σ') j'.val‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS4 : 0 ≤ ∑ l' : Fin (L.length + 1),
      ∑ σ' : Fin l'.val → Fin n, ∑ j' : Fin k, ‖W (s :: List.ofFn σ') j'.val‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hW_mem_le_A : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      ‖W (List.ofFn σ) j.val‖ ≤ M_norm_W ∧ ‖W (s :: List.ofFn σ) j.val‖ ≤ M_norm_W := fun l σ j ↦ by
    have h1a : ‖W (List.ofFn σ) j.val‖ ≤ ∑ j' : Fin k, ‖W (List.ofFn σ) j'.val‖ :=
      Finset.single_le_sum (f := fun j' : Fin k ↦ ‖W (List.ofFn σ) j'.val‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h1b : (∑ j' : Fin k, ‖W (List.ofFn σ) j'.val‖) ≤
        ∑ σ' : Fin l.val → Fin n, ∑ j' : Fin k, ‖W (List.ofFn σ') j'.val‖ :=
      Finset.single_le_sum
        (f := fun σ' : Fin l.val → Fin n ↦ ∑ j' : Fin k, ‖W (List.ofFn σ') j'.val‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
    have h1c : (∑ σ' : Fin l.val → Fin n, ∑ j' : Fin k, ‖W (List.ofFn σ') j'.val‖) ≤
        ∑ l' : Fin (L.length + 1),
          ∑ σ' : Fin l'.val → Fin n, ∑ j' : Fin k, ‖W (List.ofFn σ') j'.val‖ :=
      Finset.single_le_sum (f := fun l' : Fin (L.length + 1) ↦
          ∑ σ' : Fin l'.val → Fin n, ∑ j' : Fin k, ‖W (List.ofFn σ') j'.val‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ l)
    have h1 := h1a.trans (h1b.trans h1c)
    have h2a : ‖W (s :: List.ofFn σ) j.val‖ ≤ ∑ j' : Fin k, ‖W (s :: List.ofFn σ) j'.val‖ :=
      Finset.single_le_sum (f := fun j' : Fin k ↦ ‖W (s :: List.ofFn σ) j'.val‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h2b : (∑ j' : Fin k, ‖W (s :: List.ofFn σ) j'.val‖) ≤
        ∑ σ' : Fin l.val → Fin n, ∑ j' : Fin k, ‖W (s :: List.ofFn σ') j'.val‖ :=
      Finset.single_le_sum
        (f := fun σ' : Fin l.val → Fin n ↦ ∑ j' : Fin k, ‖W (s :: List.ofFn σ') j'.val‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
    have h2c : (∑ σ' : Fin l.val → Fin n, ∑ j' : Fin k, ‖W (s :: List.ofFn σ') j'.val‖) ≤
        ∑ l' : Fin (L.length + 1),
          ∑ σ' : Fin l'.val → Fin n, ∑ j' : Fin k, ‖W (s :: List.ofFn σ') j'.val‖ :=
      Finset.single_le_sum (f := fun l' : Fin (L.length + 1) ↦
          ∑ σ' : Fin l'.val → Fin n, ∑ j' : Fin k, ‖W (s :: List.ofFn σ') j'.val‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ l)
    have h2 := h2a.trans (h2b.trans h2c)
    dsimp only [M_norm_W]
    exact ⟨by linarith [norm_nonneg (W [] 0), norm_nonneg (W [s] 0), hS1, hS2, hS4],
      by linarith [norm_nonneg (W [] 0), norm_nonneg (W [s] 0), hS1, hS2, hS3]⟩
  have hW_mem_le_B : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
      ‖W (List.ofFn σ) k‖ ≤ M_norm_W ∧ ‖W (s :: List.ofFn σ) k‖ ≤ M_norm_W := fun l σ ↦ by
    have h1a : ‖W (List.ofFn σ) k‖ ≤ ∑ σ' : Fin l.val → Fin n, ‖W (List.ofFn σ') k‖ :=
      Finset.single_le_sum (f := fun σ' : Fin l.val → Fin n ↦ ‖W (List.ofFn σ') k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
    have h1b : (∑ σ' : Fin l.val → Fin n, ‖W (List.ofFn σ') k‖) ≤
        ∑ l' : Fin L.length, ∑ σ' : Fin l'.val → Fin n, ‖W (List.ofFn σ') k‖ :=
      Finset.single_le_sum (f := fun l' : Fin L.length ↦
          ∑ σ' : Fin l'.val → Fin n, ‖W (List.ofFn σ') k‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
    have h1 := h1a.trans h1b
    have h2a : ‖W (s :: List.ofFn σ) k‖ ≤ ∑ σ' : Fin l.val → Fin n, ‖W (s :: List.ofFn σ') k‖ :=
      Finset.single_le_sum (f := fun σ' : Fin l.val → Fin n ↦ ‖W (s :: List.ofFn σ') k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
    have h2b : (∑ σ' : Fin l.val → Fin n, ‖W (s :: List.ofFn σ') k‖) ≤
        ∑ l' : Fin L.length, ∑ σ' : Fin l'.val → Fin n, ‖W (s :: List.ofFn σ') k‖ :=
      Finset.single_le_sum (f := fun l' : Fin L.length ↦
          ∑ σ' : Fin l'.val → Fin n, ‖W (s :: List.ofFn σ') k‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
    have h2 := h2a.trans h2b
    dsimp only [M_norm_W]
    exact ⟨by linarith [norm_nonneg (W [] 0), norm_nonneg (W [s] 0), hS2, hS3, hS4],
      by linarith [norm_nonneg (W [] 0), norm_nonneg (W [s] 0), hS1, hS3, hS4]⟩
  let R_G : ℝ := R_x + ((n : ℝ) + 2) * M_norm_W
  have hRG_nn : 0 ≤ R_G := by positivity
  let H_G : ℝ := 2 * R_G + ‖χs_hs‖ * R_G + (1 + ((n : ℝ) + 6) * M_norm_W)
  have hHG_nn : 0 ≤ H_G := by positivity
  let M_dG : ℝ := 1 + ((n : ℝ) + 2) * M_norm_W
  have hMdG_nn : 0 ≤ M_dG := by positivity
  let H_dG : ℝ := 2 * M_dG + ‖χs_hs‖ * M_dG + ((n : ℝ) + 6) * M_norm_W
  have hHdG_nn : 0 ≤ H_dG := by positivity
  obtain ⟨M₁_G, M₂_G, hM₁G, hM₂G, hG_d1, hG_d2⟩ :=
    contDiff_closedBall_bounds (E := LowerGrid n L.length k) (F := ℝ) hG_cd R_G hRG_nn
  refine ⟨M₁_G * M_dG + M₂_G * M_dG * H_G + M₁_G * H_dG, by positivity, ?_⟩
  intro h hh_ne hh_le
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let G_loc_1 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
    χ_s p.val.space • evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space + h • e_s)
      (slabTime p)
  let G_loc_2 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
    χ_s p.val.space • evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space) (slabTime p)
  have hG_loc1 := step_hG_loc_ex hn hτ (r_cut := r_cut) (h₀ := h₀) hRx_nn hMW_nn
    hRx_ge χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp W k L
    (fun l σ j ↦ (hW_mem_le_A l σ j).1) (fun l σ ↦ (hW_mem_le_B l σ).1)
    (v := h • e_s) (by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]; exact hh_le)
  have hG_loc2 := step_hG_loc_ex hn hτ (r_cut := r_cut) (h₀ := h₀) hRx_nn hMW_nn
    hRx_ge χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp W k L
    (fun l σ j ↦ (hW_mem_le_A l σ j).1) (fun l σ ↦ (hW_mem_le_B l σ).1)
    (v := 0) (by simp [hh₀_pos.le])
  simp only [add_zero] at hG_loc2
  let dG_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
    (e_s,
      fun l σ j ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
        ∫ θ in (0 : ℝ)..1,
          jet4Of (W (s :: List.ofFn σ) j.val) (hsEvenAbs hn p.val.space + (θ * h) • e_s)
            (slabTime p) else 0,
      fun l σ ↦ if ∀ r : Fin l.val, σ r ≠ lastIdx hn then
        ∫ θ in (0 : ℝ)..1,
          jet4Of (W (s :: List.ofFn σ) k) (hsEvenAbs hn p.val.space + (θ * h) • e_s)
            (slabTime p) else 0)
  have hdG_eq : ∀ p, G_loc_1 p - G_loc_2 p = h • (χ_s p.val.space • dG_raw p) :=
    step_hdG_eq hn hrc2 hrc3 hh₀_1 χ_s hχs_supp W k L hs hh_le hw_dA hw_dB e_s rfl
      G_loc_1 G_loc_2 dG_raw (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdG_loc : (∀ p, ‖χ_s p.val.space • dG_raw p‖ ≤ M_dG) ∧
      (∀ p q, ‖χ_s p.val.space • dG_raw p - χ_s q.val.space • dG_raw q‖ ≤
        H_dG * dist p q ^ (1 / 2 : ℝ)) :=
    step_hdG_loc hn hMW_nn χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp W k L e_s he_norm
      (fun l σ j ↦ (hW_mem_le_A l σ j).2) (fun l σ ↦ (hW_mem_le_B l σ).2)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  obtain ⟨dG, hdG_eq', hdG_bd⟩ := hadamard_eval_diffQuot_holderSpace
    (by norm_num : (0 : ℝ≥0) < 1 / 2) hM₁G hM₂G hHG_nn hMdG_nn hHdG_nn
    (fun y _ ↦ hG_cd.contDiffAt.of_le (by simp)) hG_d1 hG_d2 G_loc_1 G_loc_2 hh_ne
    hG_loc1.1 hG_loc2.1
    (fun p q ↦ by rw [hhalf]; exact hG_loc1.2 p q)
    (fun p q ↦ by rw [hhalf]; exact hG_loc2.2 p q)
    (fun p ↦ by
      rw [hdG_eq, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hdG_loc.1 p) (abs_nonneg _)).trans_eq (mul_comm _ _))
    (fun p q ↦ by
      rw [hdG_eq p, hdG_eq q, smul_smul, inv_mul_cancel₀ hh_ne, one_smul,
        smul_smul, inv_mul_cancel₀ hh_ne, one_smul, hhalf]
      exact hdG_loc.2 p q)
  exact ⟨dG, fun p ↦ (hdG_eq' p).trans (smul_eq_mul _ _), hdG_bd⟩

private lemma step_w_sh_val_bd {τ : ℝ} (hτ : 0 < τ) (hα1' : (1 / 2 : ℝ≥0) ≤ 1)
    {s : Fin n} {h₀ h : ℝ} (hh_ne : h ≠ 0) (hh_le : |h| ≤ h₀)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ‖valueHolderL hα1' w + h • valueHolderL hα1'
        (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w))‖ ≤
      24 * ‖w‖ + h₀ * (25 * ‖w‖ + 1) := by
  have hvw : ‖valueHolderL hα1' w‖ ≤ 24 * ‖w‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1' w)
  have hdw : ‖valueHolderL hα1'
      (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w))‖ ≤
      25 * ‖w‖ + 1 :=
    (diffQuotSpatial_val_norm_le hα1' hτ s hh_ne w).trans (by linarith)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add hvw (mul_le_mul hh_le hdw (norm_nonneg _) (le_trans (abs_nonneg _) hh_le))

private lemma step_w_sh_dx_bd {τ : ℝ} (hτ : 0 < τ) (hα1' : (1 / 2 : ℝ≥0) ≤ 1)
    {s : Fin n} {h₀ h : ℝ} (hh_ne : h ≠ 0) (hh_le : |h| ≤ h₀)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) (i : Fin n) :
    ‖HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1' w) +
      h • HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1'
          (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w)))‖ ≤
      24 * ‖w‖ + h₀ * (25 * ‖w‖ + 1) := by
  have h_clm : ‖(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1) :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa using (ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i (1 : ℝ))).trans
        (by simp)
  have h1 : ‖HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1' w)‖ ≤ 24 * ‖w‖ := by
    have h2 := (ContinuousLinearMap.le_opNorm _ (spatialFDerivHolderL hα1' w)).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((HolderSpace.norm_compLeftL_le _).trans h_clm))
    have h3 := (le_add_of_nonneg_left (norm_nonneg (valueHolderL hα1' w))).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1' w)
    exact h2.trans h3
  have hdw : ‖HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1'
        (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w)))‖ ≤
      25 * ‖w‖ + 1 :=
    (diffQuotSpatial_dx_norm_le hα1' hτ s hh_ne w i).trans (by linarith [norm_nonneg w])
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add h1 (mul_le_mul hh_le hdw (norm_nonneg _) (le_trans (abs_nonneg _) hh_le))

private lemma step_norm_apply_single_le_one {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin n) :
    ‖(ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ)) :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] F) →L[ℝ] F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa using (ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i (1 : ℝ))).trans (by simp)

private lemma step_w_sh_dxx_ex {τ : ℝ} {hτ : 0 < τ} (s : Fin n) (h : ℝ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) (i j : Fin n) :
    ∃ f_ij : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, f_ij p = spatialSecondFDerivL w
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∧ ‖f_ij‖ ≤ ‖w‖ := by
  let ev1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace.single i 1)
  let ev2 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  let base := HolderSpace.compLeftL ev2 (HolderSpace.compLeftL ev1 (spatialSecondFDerivL w))
  have hbase_bd : ‖base‖ ≤ ‖w‖ := by
    have h1 : ‖HolderSpace.compLeftL ev1 (spatialSecondFDerivL w)‖ ≤
        ‖spatialSecondFDerivL w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((HolderSpace.norm_compLeftL_le _).trans (step_norm_apply_single_le_one i)))
    have h2 : ‖base‖ ≤ ‖HolderSpace.compLeftL ev1 (spatialSecondFDerivL w)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((HolderSpace.norm_compLeftL_le _).trans (step_norm_apply_single_le_one j)))
    exact h2.trans (h1.trans (norm_spatialSecondFDerivL_le w))
  obtain ⟨f_ij, hf_eq, hf_bd⟩ := norm_compLipschitz_shift (h • EuclideanSpace.single s 1) base
  exact ⟨f_ij, fun p ↦ by rw [hf_eq]; simp [base, ev1, ev2], hf_bd.trans hbase_bd⟩

private lemma step_diffQuot_limit {τ : ℝ} {hτ : 0 < τ} (s : Fin n) {h₀ : ℝ}
    (hh₀_pos : 0 < h₀)
    (w w_new : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (ψ : ℕ → ℕ) (hψ_sm : StrictMono ψ)
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (hw_lim : Tendsto (fun m ↦
      ((h₀ / (ψ m + 1))⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ
        ((h₀ / (ψ m + 1)) • EuclideanSpace.single s 1) w - w)) (slabMk y t))
      atTop (𝓝 (w_new (slabMk y t)))) :
    w_new (slabMk y t) = spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1) := by
  let h_seq : ℕ → ℝ := fun m ↦ h₀ / (m + 1)
  have hh_pos : ∀ m, 0 < h_seq m := fun m ↦ by positivity
  have hdiff : Tendsto (fun m ↦ ((h_seq (ψ m))⁻¹ •
        (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h_seq (ψ m) • EuclideanSpace.single s 1) w - w))
          (slabMk y t)) atTop
      (𝓝 (spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1))) := by
    have h1 : Tendsto (fun m ↦ h_seq (ψ m)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hψ_sm.tendsto_atTop)
        (Eventually.of_forall fun m ↦ hh_pos (ψ m))
    have hl : HasDerivAt (fun r : ℝ ↦ y + r • EuclideanSpace.single s (1 : ℝ))
        (EuclideanSpace.single s 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single s (1 : ℝ))).const_add y
    have hf : HasFDerivAt (fun z ↦ w (slabMk z t)) (spatialFDerivL w (slabMk y t))
        (y + (0 : ℝ) • EuclideanSpace.single s (1 : ℝ)) := by
      simpa using w.hasSpatialFDerivAt t y
    have hd : HasDerivAt (fun r : ℝ ↦ w (slabMk (y + r • EuclideanSpace.single s 1) t))
        (spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1)) 0 := by
      simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hl
    exact (hd.tendsto_slope_zero_right.comp h1).congr fun m ↦ by
      simp [translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul]
  dsimp only [h_seq] at hdiff
  exact tendsto_nhds_unique hw_lim hdiff

private lemma step_hboot_loc (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    {r_mid h₀ R_x R_Y₀ H_Y₀ : ℝ} (hRx_nn : 0 ≤ R_x) (hRx_ge : r_mid + 1 + h₀ ≤ R_x)
    (w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hRY₀_def : R_Y₀ = R_x + ((n : ℝ) + 2) * ‖w₀‖)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, 0 ≤ χ_s x ∧ χ_s x ≤ 1)
    (hχs_supp : tsupport χ_s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid)
    (hHY₀_def : H_Y₀ = 2 * R_Y₀ + ‖χs_hs‖ * R_Y₀ + (1 + ((n : ℝ) + 6) * ‖w₀‖))
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ h₀) :
    (∀ p, ‖χ_s p.val.space • bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p)‖ ≤ R_Y₀) ∧
    (∀ p q, ‖χ_s p.val.space • bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p) -
        χ_s q.val.space • bootJetOf w₀ (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
      H_Y₀ * dist p q ^ (1 / 2 : ℝ)) := by
  subst hHY₀_def
  subst hRY₀_def
  let K_w₀ : ℝ := ((n : ℝ) + 6) * ‖w₀‖
  have hKw₀_nn : 0 ≤ K_w₀ := by positivity
  have hRY₀_nn : 0 ≤ R_x + ((n : ℝ) + 2) * ‖w₀‖ := by positivity
  have hHY₀_raw_nn : 0 ≤ 1 + K_w₀ := by positivity
  have hhs_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖hsEvenAbs hn y₁ - hsEvenAbs hn y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using (lipschitzWith_hsEvenAbs hn).dist_le_mul y₁ y₂
  have hbd : ∀ p, p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_mid + 1) →
      ‖bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p)‖ ≤ R_x + ((n : ℝ) + 2) * ‖w₀‖ :=
    fun p hp ↦ by
    rw [bootJetOf_apply, Prod.norm_def]
    have hx1 : ‖hsEvenAbs hn p.val.space + v‖ ≤ R_x := by
      rw [mem_closedBall, dist_zero_right] at hp
      calc ‖hsEvenAbs hn p.val.space + v‖
          ≤ ‖hsEvenAbs hn p.val.space‖ + ‖v‖ := norm_add_le _ _
        _ = ‖p.val.space‖ + ‖v‖ := by rw [hsEvenAbs_norm_eq]
        _ ≤ (r_mid + 1) + h₀ := add_le_add hp hv
        _ ≤ R_x := hRx_ge
    have hRx_le : R_x ≤ R_x + ((n : ℝ) + 2) * ‖w₀‖ :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (norm_nonneg w₀))
    exact max_le (hx1.trans hRx_le)
      ((norm_jet4Of_le_of_parabolicC2 w₀ _ _).trans (le_add_of_nonneg_left hRx_nn))
  have hhold : ∀ p q, dist p q < 1 →
      p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_mid + 1) →
      q.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_mid + 1) →
      ‖bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p) -
        bootJetOf w₀ (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
        (1 + K_w₀) * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := fun p q h1 _ _ ↦ by
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have hle_rpow : dist p q ≤ dist p q ^ (1 / 2 : ℝ) := by
      calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist p q ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num)
    have hdx : ‖(hsEvenAbs hn p.val.space + v) - (hsEvenAbs hn q.val.space + v)‖ ≤ dist p q := by
      rw [show (hsEvenAbs hn p.val.space + v) - (hsEvenAbs hn q.val.space + v) =
          hsEvenAbs hn p.val.space - hsEvenAbs hn q.val.space by abel]
      refine (hhs_lip p.val.space q.val.space).trans ?_
      rw [dist_slab_eq_parabolicDist, parabolicDist_def]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hj := holder_jet4Of_le_of_parabolicC2 w₀ (hsEvenAbs hn p.val.space + v)
      (hsEvenAbs hn q.val.space + v) (slabTime p) (slabTime q)
    have hpd : parabolicDist (hsEvenAbs hn p.val.space + v, (slabTime p).val)
          (hsEvenAbs hn q.val.space + v, (slabTime q).val) ≤ dist p q := by
      rw [dist_slab_eq_parabolicDist, parabolicDist_def, parabolicDist_def]
      simp only [coe_slabTime,
        show (hsEvenAbs hn p.val.space + v) - (hsEvenAbs hn q.val.space + v) =
          hsEvenAbs hn p.val.space - hsEvenAbs hn q.val.space by abel]
      linarith [hhs_lip p.val.space q.val.space]
    have hj' : ‖jet4Of w₀ (hsEvenAbs hn p.val.space + v) (slabTime p) -
          jet4Of w₀ (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
        K_w₀ * dist p q ^ (1 / 2 : ℝ) :=
      hj.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hpd (by norm_num)) hKw₀_nn)
    rw [bootJetOf_apply, bootJetOf_apply, Prod.norm_def]
    exact max_le ((hdx.trans hle_rpow).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg dist_nonneg _) (by linarith only [hKw₀_nn])))
      (hj'.trans (mul_le_mul_of_nonneg_right
        (by linarith only [hKw₀_nn]) (Real.rpow_nonneg dist_nonneg _)))
  simpa only [Real.one_rpow, div_one, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] using
    holder_cutoff_smul_of_bound (hπ := lipschitzWith_slabSpace) 0 r_mid (hδ := zero_lt_one)
      hRY₀_nn hHY₀_raw_nn χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp
      (fun p ↦ bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p)) hbd hhold

private lemma step_fderiv_dir_holder {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext)
    {τ R_Y₀ H_Y₀ : ℝ} (hRY₀_nn : 0 ≤ R_Y₀) (hHY₀_nn : 0 ≤ H_Y₀)
    (Y₀_loc : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n)
    (hY₀_bd : ∀ p, ‖Y₀_loc p‖ ≤ R_Y₀)
    (hY₀_hold : ∀ p q, ‖Y₀_loc p - Y₀_loc q‖ ≤ H_Y₀ * dist p q ^ (1 / 2 : ℝ)) :
    ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      ∃ fv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        ∀ p, fv p = fderiv ℝ F_ext (Y₀_loc p) v := by
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  obtain ⟨_, M₂_ball, _, hM₂_ball, _, hF_d2_ball⟩ :=
    contDiff_closedBall_bounds hF_cd R_Y₀ hRY₀_nn
  intro v
  obtain ⟨fv, hfv, _⟩ := fderiv_apply_holderSpace hα hM₂_ball hRY₀_nn hHY₀_nn
    (fun q _ ↦ hF_cd.contDiffAt.of_le (by simp)) hF_d2_ball Y₀_loc hY₀_bd
    (fun p q ↦ by rw [hhalf]; exact hY₀_hold p q) v
  exact ⟨fv, hfv⟩

private lemma step_hdF_ex {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext)
    {τ R_Y₀ H_Y₀ M_d0 H_d0 : ℝ} (hRY₀_nn : 0 ≤ R_Y₀) :
    ∃ M₂_f M₃_f : ℝ, 0 ≤ M₂_f ∧ 0 ≤ M₃_f ∧
      ∀ (_ : 0 ≤ H_Y₀) (_ : 0 ≤ M_d0) (_ : 0 ≤ H_d0)
        (Y₀_h_loc Y₀_loc dJ₀_raw :
          slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n)
        {h : ℝ}, h ≠ 0 →
        (∀ p, ‖Y₀_h_loc p‖ ≤ R_Y₀) → (∀ p, ‖Y₀_loc p‖ ≤ R_Y₀) →
        (∀ p q, ‖Y₀_h_loc p - Y₀_h_loc q‖ ≤ H_Y₀ * dist p q ^ (1 / 2 : ℝ)) →
        (∀ p q, ‖Y₀_loc p - Y₀_loc q‖ ≤ H_Y₀ * dist p q ^ (1 / 2 : ℝ)) →
        (∀ p, Y₀_h_loc p - Y₀_loc p = h • dJ₀_raw p) →
        (∀ p, ‖dJ₀_raw p‖ ≤ M_d0) →
        (∀ p q, ‖dJ₀_raw p - dJ₀_raw q‖ ≤ H_d0 * dist p q ^ (1 / 2 : ℝ)) →
        ∀ (v : EuclideanSpace ℝ (Fin n) × BootJet4 n),
          ∃ dFv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
            (∀ p, dFv p = h⁻¹ * (fderiv ℝ F_ext (Y₀_h_loc p) v - fderiv ℝ F_ext (Y₀_loc p) v)) ∧
            ‖dFv‖ ≤ (M₂_f * ‖v‖) * M_d0 + (M₃_f * ‖v‖) * M_d0 * H_Y₀ + (M₂_f * ‖v‖) * H_d0 := by
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  obtain ⟨M₂_f, M₃_f, hM₂f, hM₃f, hF_apply_dq⟩ :=
    exists_fderiv_apply_closedBall_bounds (E := EuclideanSpace ℝ (Fin n) × BootJet4 n) hRY₀_nn
      (fun q _ ↦ hF_cd.contDiffAt.of_le (by simp))
  refine ⟨M₂_f, M₃_f, hM₂f, hM₃f, fun hHY₀_nn hMd0_nn hHd0_nn Y₀_h_loc Y₀_loc dJ₀_raw h hh_ne
      hY₀_h_bd hY₀_bd hY₀_h_hold hY₀_hold hdJ₀_eq hdJ₀_bd hdJ₀_hold v ↦ ?_⟩
  obtain ⟨dFv, hdFv_eq, hdFv_norm⟩ :=
    hF_apply_dq hα v hHY₀_nn hMd0_nn hHd0_nn Y₀_h_loc Y₀_loc hh_ne hY₀_h_bd hY₀_bd
      (fun p q ↦ by rw [hhalf]; exact hY₀_h_hold p q)
      (fun p q ↦ by rw [hhalf]; exact hY₀_hold p q)
      (fun p ↦ by
        rw [hdJ₀_eq, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hdJ₀_bd p) (abs_nonneg _)).trans_eq (mul_comm _ _))
      (fun p q ↦ by
        rw [hdJ₀_eq p, hdJ₀_eq q, smul_smul, inv_mul_cancel₀ hh_ne, one_smul,
          smul_smul, inv_mul_cancel₀ hh_ne, one_smul, hhalf]
        exact hdJ₀_hold p q)
  exact ⟨dFv, fun p ↦ (hdFv_eq p).trans (smul_eq_mul _ _), hdFv_norm⟩

private lemma step_hrhs_supp {τ : ℝ} {hτ : 0 < τ} {r_out : ℝ}
    (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ_supp : tsupport χ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out)
    (w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space)
    (χ_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space)
    (dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (B₁ dw_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₁ w_sh_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₂ w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF_R w_sh_dxx : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dG : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, ∀ t : Icc (0 : ℝ) τ,
      (χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
          dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
          ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
        ∑ i : Fin n, ∑ j : Fin n,
          a i j * (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val))
        (slabMk x t) = 0 := fun x hx t ↦ by
  have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out)ᶜ :=
    isClosed_closedBall.isOpen_compl
  have hev_χ : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hχ_supp hmem)
  have hχ0 : χ x = 0 := hev_χ.self_of_nhds
  have hdχ0 : ∀ i, dχ_hs i (slabMk x t) = 0 := fun i ↦ by
    rw [hdχ_hs]
    have hev : (fun y ↦ w_χ (slabMk y t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      hev_χ.mono fun y hy ↦ by dsimp only; rw [hwχ_eq, space_slabMk]; exact hy
    rw [← (w_χ.hasSpatialFDerivAt t x).fderiv, hev.fderiv_eq, fderiv_const_apply]; simp
  have hddχ0 : ∀ i j, ddχ_hs i j (slabMk x t) = 0 := fun i j ↦ by
    rw [hddχ_hs]
    have hev : (fun y ↦ spatialFDerivL w_χ (slabMk y t)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by
        have hevy : (fun z ↦ w_χ (slabMk z t)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ by
            dsimp only; rw [hwχ_eq, space_slabMk]
            exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hχ_supp hmem)
        dsimp only
        rw [← (w_χ.hasSpatialFDerivAt t y).fderiv, hevy.fderiv_eq, fderiv_const_apply]
    rw [← (w_χ.hasSpatialSecondFDerivAt t x).fderiv, hev.fderiv_eq, fderiv_const_apply]; simp
  have hcomm0 : ∀ i j,
      (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val) (slabMk x t) = 0 :=
    fun i j ↦ by
    simp only [HolderSpace.add_apply, HolderSpace.mul_apply, hdχ0, hddχ0, zero_mul, add_zero]
  simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.sum_apply,
    hχhs_eq, space_slabMk, hχ0, hcomm0, zero_mul, mul_zero, Finset.sum_const_zero, sub_self]

private lemma liftConstTimeSmooth {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ p, w p = φ p.val.space) ∧ timeDerivL w = 0 := by
  obtain ⟨η, hη_cd, _, hη_one, hη_cs, _⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hφη_cd : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ z.1 * η z.2) :=
    ((hφ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_snd)).of_le (by simp)
  obtain ⟨_, _, hw_ex⟩ := exists_norm_le_comp_coords (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    hα1 hφη_cd
    (HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.prod hη_cs.isCompact)
      fun z hz ↦ by
        rw [mem_support, ne_eq, mul_eq_zero, not_or] at hz
        exact ⟨subset_tsupport φ hz.1, subset_tsupport η hz.2⟩)
  obtain ⟨w, hw_eq'⟩ :
      ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ∀ p, valueL w p = φ (p.val.space - 0) * η (p.val.time - 0) :=
    let ⟨g, hg, _⟩ := hw_ex (0, 0) 0 τ hτ; ⟨g, hg⟩
  have hw_eq : ∀ p, w p = φ p.val.space := fun p ↦ by
    rw [← valueL_apply, hw_eq' p]
    simp only [sub_zero, ← coe_slabTime,
      show η (slabTime p).val = 1 from interior_subset (hη_one (slabTime p).property), mul_one]
  refine ⟨w, hw_eq, ?_⟩
  ext p
  have hd1 := w.hasTimeDerivWithinAt p.val.space (slabTime p)
  rw [show timeExtension hτ.le (⇑(valueL w)) p.val.space = fun _ ↦ φ p.val.space from
    funext fun t ↦ by simp [timeExtension_def, hw_eq], slabMk_space_slabTime] at hd1
  simpa using UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hτ _ (slabTime p).property) hd1
    (hasDerivWithinAt_const _ _ _)

/-- Higher-order boundary tangential difference-quotient bootstrap step for `(k, L) ≠ (0, [])`
with `∀ q ∈ L, q ≠ lastIdx hn` and `s ≠ lastIdx hn`. Constructs
`w_new ∈ ParabolicC2HolderSpace (1 / 2)` agreeing with
`spatialFDerivL (W L k) · (EuclideanSpace.single s 1)` on
`{y ∈ closedBall 0 r_in | 0 ≤ y (lastIdx hn)} × [0, τ]`. -/
theorem boundary_tangential_diffQuot_step (hn : 0 < n)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : EuclideanSpace ℝ (Fin n) × BootJet4 n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    {C_hs : ℝ} (hChs : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {r_bdy δ_fr r_in r_out r_hi : ℝ} (hδ_fr : 0 ≤ δ_fr)
    (hr1 : 0 < r_in) (hr2 : r_in < r_out) (hr3 : r_out < r_hi) (hr4 : r_hi ≤ r_bdy)
    (ζ₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1)
    (hζ_supp : ∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy,
      ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1)
    (W W_succ : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length)
    {M_a : ℝ} (hMa_bd : M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖W [] 0‖))) ≤ M_a)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ ^ (1 / 4 : ℝ)) +
        M_a * τ ^ (1 / 4 : ℝ)) ≤ 1 / 2)
    (ha_osc : ∀ (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      (∀ i j, ‖a i j‖ ≤ M_a) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩)‖ ≤ δ_fr)
    (hw_dt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, W_succ L k (slabMk y t) = timeDerivL (W L k) (slabMk y t))
    (hw_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ,
        W_succ L k (slabMk y t) =
          fderiv ℝ F_ext (bootJetOf (W [] 0) y t) (0, jet4Of (W L k) y t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W L.length k y t))
    (hw₀_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, bootJetOf (W [] 0) y t ∈ K_tube)
    (hw_bdy : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ, W L k (slabMk y t) = 0)
    {φ_init : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, ContDiffAt ℝ ∞ φ_init y)
    (hw_init : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      W L k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = φ_init y)
    {s : Fin n} (hs : s ≠ lastIdx hn)
    (hw_d0 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ,
        W [s] 0 (slabMk y t) = spatialFDerivL (W [] 0) (slabMk y t) (EuclideanSpace.single s 1))
    (hw_dA : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      (∀ r : Fin l.val, σ r ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W (s :: List.ofFn σ) j.val (slabMk y t) =
          spatialFDerivL (W (List.ofFn σ) j.val) (slabMk y t) (EuclideanSpace.single s 1))
    (hw_dB : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
      (∀ r : Fin l.val, σ r ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        W (s :: List.ofFn σ) k (slabMk y t) =
          spatialFDerivL (W (List.ofFn σ) k) (slabMk y t) (EuclideanSpace.single s 1)) :
    ∃ w_new : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, 0 ≤ y (lastIdx hn) →
        ∀ t : Icc (0 : ℝ) τ,
          w_new (slabMk y t) = spatialFDerivL (W L k) (slabMk y t) (EuclideanSpace.single s 1) := by
  let _ := hF_cs
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hα1' : (1 / 2 : ℝ≥0) ≤ 1 := hα1.le
  let t0 : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  let w := W L k
  let w_succ := W_succ L k
  let w₀ := W [] 0
  let r_cut : ℝ := (2 * r_out + r_hi) / 3
  let r_mid : ℝ := (r_out + 2 * r_hi) / 3
  have hrc1 : r_out < r_cut := by dsimp only [r_cut]; linarith
  have hrc2 : r_cut < r_mid := by dsimp only [r_cut, r_mid]; linarith
  have hrc3 : r_mid < r_hi := by dsimp only [r_mid]; linarith
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, _, hχ_1, _⟩ :=
    exists_smooth_radial_cutoff (0 : EuclideanSpace ℝ (Fin n)) hr1.le hr2
  obtain ⟨χ_out, hχout_cd, hχout_cs, hχout_supp, _, hχout_1, _⟩ :=
    exists_smooth_radial_cutoff (0 : EuclideanSpace ℝ (Fin n)) (hr1.trans hr2).le hrc1
  obtain ⟨χ_s, hχs_cd, hχs_cs, hχs_supp, hχs_01, hχs_1, _⟩ :=
    exists_smooth_radial_cutoff (0 : EuclideanSpace ℝ (Fin n)) (hr1.trans (hr2.trans hrc1)).le hrc2
  obtain ⟨w_χ, hwχ_eq, hwχ_dt⟩ := liftConstTimeSmooth hα1' hτ hχ_cd hχ_cs
  obtain ⟨w_χout, hwχout_eq, _⟩ := liftConstTimeSmooth hα1' hτ hχout_cd hχout_cs
  obtain ⟨χ_hs, hχhs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχ_cd hχ_cs
  obtain ⟨χs_hs, hχshs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχs_cd hχs_cs
  let dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1' w_χ)
  have hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1) :=
    fun i p ↦ by simp [dχ_hs, spatialFDerivHolderL_apply]
  let ddχ_hs : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
      (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
        (spatialSecondFDerivL w_χ))
  have hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun i j p ↦ by simp [ddχ_hs]
  obtain ⟨C_init, hCinit_nn, hCinit⟩ := uniform_constTimeSmoothParabolicC2_diffQuot_le
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hτ
    (hr1.trans hr2) (hrc1.trans hrc2) hrc3 hχ_cd hχ_supp hφ_cd s
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hhs_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ (hsEvenAbs hn y) (lastIdx hn) := fun y ↦ by
    simp [hsEvenAbs_apply]
  have hhs_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖hsEvenAbs hn y₁ - hsEvenAbs hn y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using (lipschitzWith_hsEvenAbs hn).dist_le_mul y₁ y₂
  let h₀ : ℝ := (r_hi - r_mid) / 4
  have hh₀_pos : 0 < h₀ := by dsimp only [h₀]; linarith
  have hh₀_1 : h₀ ≤ (r_hi - (r_mid + r_hi) / 2) / 2 := by dsimp only [h₀]; linarith
  have hh₀_3 : h₀ ≤ (r_mid - r_cut) / 2 := by dsimp only [h₀, r_mid, r_cut]; linarith
  let r_mid_s : ℝ := (r_mid + r_hi) / 2
  have hrm1 : r_mid < r_mid_s := by dsimp only [r_mid_s]; linarith
  have hrm2 : r_mid_s < r_hi := by dsimp only [r_mid_s]; linarith
  have hh₀_4 : h₀ ≤ (r_hi - r_mid) / 2 := by dsimp only [h₀]; linarith
  let R_x : ℝ := r_mid + 2 + h₀
  have hRx_nn : 0 ≤ R_x := by dsimp only [R_x]; linarith [hr1, hr2, hrc1, hrc2, hh₀_pos]
  let K_w₀ : ℝ := ((n : ℝ) + 6) * ‖w₀‖
  have hKw₀_nn : 0 ≤ K_w₀ := by positivity
  let R_Y₀ : ℝ := R_x + ((n : ℝ) + 2) * ‖w₀‖
  have hRY₀_nn : 0 ≤ R_Y₀ := by positivity
  let H_Y₀_raw : ℝ := 1 + K_w₀
  have hHY₀_raw_nn : 0 ≤ H_Y₀_raw := by positivity
  let H_Y₀ : ℝ := 2 * R_Y₀ + ‖χs_hs‖ * R_Y₀ + H_Y₀_raw
  have hHY₀_nn : 0 ≤ H_Y₀ := by positivity
  have hboot_loc : ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ h₀ →
      (∀ p, ‖χ_s p.val.space • bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p)‖ ≤ R_Y₀) ∧
      (∀ p q, ‖χ_s p.val.space • bootJetOf w₀ (hsEvenAbs hn p.val.space + v) (slabTime p) -
          χ_s q.val.space • bootJetOf w₀ (hsEvenAbs hn q.val.space + v) (slabTime q)‖ ≤
        H_Y₀ * dist p q ^ (1 / 2 : ℝ)) := fun v hv ↦
    step_hboot_loc hn hτ hRx_nn (by dsimp only [R_x]; linarith only) w₀ rfl χs_hs χ_s
      (fun p ↦ hχshs_eq p) hχs_01 hχs_supp rfl v hv
  let Y₀_loc :
      slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n := fun p ↦
    χ_s p.val.space • bootJetOf w₀ (hsEvenAbs hn p.val.space) (slabTime p)
  have hY₀_loc := hboot_loc 0 (by simp [hh₀_pos.le])
  simp only [add_zero] at hY₀_loc
  have hF_dir_hs :=
    step_fderiv_dir_holder hF_cd hRY₀_nn hHY₀_nn Y₀_loc hY₀_loc.1 hY₀_loc.2
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hvR_norm : ∀ i j, ‖v_R i j‖ = 1 := fun i j ↦ by
    dsimp only [v_R]
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    have hms : ‖Matrix.single i j (1 : ℝ)‖ = 1 := by
      rw [Matrix.norm_def]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro a
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro b
        by_cases h : i = a ∧ j = b <;> simp [h]
      · calc (1 : ℝ) = ‖Matrix.single i j (1 : ℝ) i j‖ := by simp
          _ ≤ ‖fun a b ↦ Matrix.single i j (1 : ℝ) a b‖ :=
              (norm_le_pi_norm _ j).trans
                (norm_le_pi_norm (fun a b ↦ Matrix.single i j (1 : ℝ) a b) i)
    simp [hms]
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  have hMa_nn : 0 ≤ M_a := by
    have h0 : 0 ≤ M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖W [] 0‖))) := by positivity
    exact h0.trans hMa_bd
  choose A_hs hA_eq hA_norm using fun i j ↦
    step_hA_global hM₁ hM₂ hF_bd_dir hF_lip_dir w₀ (v_R i j) (hvR_norm i j)
  let a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    (1 / 2 : ℝ) • (A_hs i j + A_hs j i)
  have ha_norm : ∀ i j, ‖a i j‖ ≤ M_a := fun i j ↦ by
    dsimp only [a]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hMa_bd' : M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖w₀‖))) ≤ M_a := by
      simpa only [w₀] using hMa_bd
    have hsum := (norm_add_le (A_hs i j) (A_hs j i)).trans
      (add_le_add ((hA_norm i j).trans hMa_bd') ((hA_norm j i).trans hMa_bd'))
    linarith only [hsum]
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a i j (slabMk 0 t0)
  have hA₀_par : IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A₀ :=
    step_hA₀_par hF_cd hlam₁ hLam₁ hK_par w₀ t0
      (hw₀_mem 0 (mem_ball_self (hr1.trans (hr2.trans hr3))) (le_refl 0) t0)
      A_hs a (fun i j p ↦ hA_eq i j p) (fun _ _ ↦ rfl)
  obtain ⟨B₁, hB₁_eq⟩ := hF_dir_hs B₁_v
  choose B₂ hB₂_eq using fun i ↦ hF_dir_hs (B₂_v i)
  let G_map := lowerPDEForcing F_ext k L hk
  have hG_cd : ContDiff ℝ ∞ G_map := contDiff_lowerPDEForcing hF_cd k L hk
  let M_d0 : ℝ := 1 + ((n : ℝ) + 2) * ‖W [s] 0‖
  let H_d0_raw : ℝ := ((n : ℝ) + 6) * ‖W [s] 0‖
  let H_d0 : ℝ := 2 * M_d0 + ‖χs_hs‖ * M_d0 + H_d0_raw
  have hMd0_nn : 0 ≤ M_d0 := by positivity
  have hHd0_nn : 0 ≤ H_d0 := by positivity
  obtain ⟨C_dG, hCdG_nn, hdG_pkg⟩ := step_hadamard_dG_pkg hn hτ hrm1 hrm2 hh₀_pos hh₀_1 hs
    hRx_nn (by dsimp only [R_x]; linarith) χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp
    W k L hk hG_cd hw_dA hw_dB
  obtain ⟨M₂_f, M₃_f, hM₂f, hM₃f, hF_apply_dq⟩ :=
    step_hdF_ex hF_cd (τ := τ) (H_Y₀ := H_Y₀) (M_d0 := M_d0) (H_d0 := H_d0) hRY₀_nn
  let C_dF_of : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ := fun v ↦
    (M₂_f * ‖v‖) * M_d0 + (M₃_f * ‖v‖) * M_d0 * H_Y₀ + (M₂_f * ‖v‖) * H_d0
  let w_sh_bd : ℝ := 24 * ‖w‖ + h₀ * (25 * ‖w‖ + 1)
  have hw_sh_nn : 0 ≤ w_sh_bd := by dsimp only [w_sh_bd]; positivity
  obtain ⟨M_rhs, hMrhs_def⟩ : ∃ x : ℝ,
      x = ‖χ_hs‖ * (‖B₁‖ * (25 * ‖w‖ + 1) + ∑ i : Fin n, ‖B₂ i‖ * (25 * ‖w‖ + 1) +
        C_dF_of B₁_v * w_sh_bd + ∑ i : Fin n, C_dF_of (B₂_v i) * w_sh_bd +
        ∑ i : Fin n, ∑ j : Fin n, C_dF_of (v_R i j) * ‖w‖ + C_dG) +
      ∑ i : Fin n, ∑ j : Fin n,
        M_a * (‖dχ_hs i‖ * (25 * ‖w‖ + 1) + ‖dχ_hs j‖ * (25 * ‖w‖ + 1) +
          ‖ddχ_hs i j‖ * (25 * ‖w‖ + 1)) := ⟨_, rfl⟩
  have hCdF_nn : ∀ v, 0 ≤ C_dF_of v := fun v ↦ by dsimp only [C_dF_of]; positivity
  have hMrhs_nn : 0 ≤ M_rhs := by
    rw [hMrhs_def]
    have h25 : 0 ≤ 25 * ‖w‖ + 1 := add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) zero_le_one
    refine add_nonneg (mul_nonneg (norm_nonneg _) ?_) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg hMa_nn ?_)
    · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (norm_nonneg _) h25)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) h25))
        (mul_nonneg (hCdF_nn _) hw_sh_nn))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hCdF_nn _) hw_sh_nn))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (hCdF_nn _) (norm_nonneg _))) hCdG_nn
    · exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) h25)
        (mul_nonneg (norm_nonneg _) h25)) (mul_nonneg (norm_nonneg _) h25)
  obtain ⟨M_U, hMU_def⟩ : ∃ x : ℝ,
      x = 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖w_χout‖ *
        (2 * C_hs * (M_rhs + (n : ℝ) ^ 2 * M_a * C_init) + C_init) + 1 := ⟨_, rfl⟩
  have hMU_nn : 0 ≤ M_U := by
    rw [hMU_def]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (ContinuousLinearMap.opNorm_nonneg (ContinuousLinearMap.mul ℝ ℝ)))
      (norm_nonneg w_χout)) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hChs.le)
        (add_nonneg hMrhs_nn (mul_nonneg (mul_nonneg (sq_nonneg _) hMa_nn) hCinit_nn)))
        hCinit_nn)) zero_le_one
  have hU_bd : ∀ {h : ℝ}, 0 < |h| → |h| ≤ h₀ →
      ∃ U_h : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ‖U_h‖ ≤ M_U ∧
        (∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut, ∀ t : Icc (0 : ℝ) τ,
          U_h (slabMk x t) = 0) ∧
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, 0 ≤ y (lastIdx hn) →
          ∀ t : Icc (0 : ℝ) τ, U_h (slabMk y t) =
            (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w))
              (slabMk y t)) := by
    intro h hh hh_le
    have hh_ne : h ≠ 0 := abs_pos.mp hh
    have hshift_in_hi : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut, ∀ θ ∈ Icc (0 : ℝ) 1,
        x + (θ * h) • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi := fun x hx θ hθ ↦ by
      rw [mem_closedBall, dist_zero_right] at hx
      rw [mem_ball, dist_zero_right]
      calc ‖x + (θ * h) • e_s‖ ≤ ‖x‖ + ‖(θ * h) • e_s‖ := norm_add_le _ _
        _ = ‖x‖ + |θ| * |h| := by rw [norm_smul, Real.norm_eq_abs, abs_mul, he_norm, mul_one]
        _ ≤ r_cut + 1 * h₀ := by gcongr; rw [abs_of_nonneg hθ.1]; exact hθ.2
        _ < r_hi := by linarith [hh₀_3, hrc2, hrc3]
    have hshift_in_hi' : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut,
        x + h • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi := fun x hx ↦ by
      simpa using hshift_in_hi x hx 1 (right_mem_Icc.mpr zero_le_one)
    -- 1. `dF` bounds via `hadamard_eval_diffQuot_holderSpace`:
    let Y₀_h_loc :
        slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
      fun p ↦ χ_s p.val.space • bootJetOf w₀ (hsEvenAbs hn p.val.space + h • e_s) (slabTime p)
    have hY₀_h := hboot_loc (h • e_s)
      (by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]; exact hh_le)
    let dJ₀_raw :
        slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
      fun p ↦ (e_s, ∫ θ in (0 : ℝ)..1,
        jet4Of (W [s] 0) (hsEvenAbs hn p.val.space + (θ * h) • e_s) (slabTime p))
    have hdJ₀_eq : ∀ p, Y₀_h_loc p - Y₀_loc p = h • (χ_s p.val.space • dJ₀_raw p) := fun p ↦ by
      by_cases hp : p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid
      · have hp_hs :
            hsEvenAbs hn p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid := by
          simpa [mem_closedBall, dist_zero_right, hsEvenAbs_norm_eq] using hp
        have h2 := step_hftc_jet4 hn hrm1 hrm2 hh₀_1 hs hh_le w₀ (W [s] 0) hw_d0
          (hsEvenAbs hn p.val.space) hp_hs (hhs_nn p.val.space) (slabTime p)
        have h1 : (hsEvenAbs hn p.val.space + h • e_s) - hsEvenAbs hn p.val.space = h • e_s :=
          add_sub_cancel_left _ _
        have hsub : bootJetOf w₀ (hsEvenAbs hn p.val.space + h • e_s) (slabTime p) -
            bootJetOf w₀ (hsEvenAbs hn p.val.space) (slabTime p) = h • dJ₀_raw p := by
          apply Prod.ext
          · simp [bootJetOf_apply, dJ₀_raw]
          · simpa [bootJetOf_apply, dJ₀_raw] using h2
        dsimp only [Y₀_h_loc, Y₀_loc]
        rw [← smul_sub, hsub, smul_comm]
      · have h0 : χ_s p.val.space = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (hχs_supp hmem)
        simp [Y₀_h_loc, Y₀_loc, h0]
    have hdJ₀_loc : (∀ p, ‖χ_s p.val.space • dJ₀_raw p‖ ≤ M_d0) ∧
        (∀ p q, ‖χ_s p.val.space • dJ₀_raw p - χ_s q.val.space • dJ₀_raw q‖ ≤
          H_d0 * dist p q ^ (1 / 2 : ℝ)) :=
      step_hdJ0_loc hn χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp (W [s] 0) e_s he_norm
    have hdF_ex : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
        ∃ dFv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          (∀ p, dFv p = h⁻¹ * (fderiv ℝ F_ext (Y₀_h_loc p) v - fderiv ℝ F_ext (Y₀_loc p) v)) ∧
          ‖dFv‖ ≤ C_dF_of v :=
      hF_apply_dq hHY₀_nn hMd0_nn hHd0_nn Y₀_h_loc Y₀_loc
        (fun p ↦ χ_s p.val.space • dJ₀_raw p) hh_ne hY₀_h.1 hY₀_loc.1 hY₀_h.2 hY₀_loc.2
        hdJ₀_eq hdJ₀_loc.1 hdJ₀_loc.2
    obtain ⟨dF₁, hdF₁_eq, hdF₁_norm⟩ := hdF_ex B₁_v
    choose dF₂ hdF₂_eq hdF₂_norm using fun i ↦ hdF_ex (B₂_v i)
    choose dF_R hdFR_eq hdFR_norm using fun i j ↦ hdF_ex (v_R i j)
    -- 2. `dG` bound via `hadamard_eval_diffQuot_holderSpace`:
    let G_loc_1 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
      χ_s p.val.space • evalTangLowerGrid hn W L.length k
        (hsEvenAbs hn p.val.space + h • e_s) (slabTime p)
    let G_loc_2 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
      χ_s p.val.space • evalTangLowerGrid hn W L.length k (hsEvenAbs hn p.val.space) (slabTime p)
    obtain ⟨dG, hdG_eval, hdG_norm⟩ := hdG_pkg hh_ne hh_le
    -- 3. Assemble `rhs_h`, apply `halfSpace_frozen_absorption_estimate`, cut off by `χ_out`:
    let dw := h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w)
    let dw_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
      valueHolderL hα1' dw
    let dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1' dw)
    have hdw_val_bd : ‖dw_val‖ ≤ 25 * ‖w‖ + 1 :=
      (diffQuotSpatial_val_norm_le hα1' hτ s hh_ne w).trans (le_add_of_nonneg_right zero_le_one)
    have hdw_dx_bd : ∀ i, ‖dw_dx i‖ ≤ 25 * ‖w‖ + 1 := fun i ↦
      ((diffQuotSpatial_dx_norm_le hα1' hτ s hh_ne w i).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w))).trans
        (le_add_of_nonneg_right zero_le_one)
    let w_sh_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
      valueHolderL hα1' w + h • dw_val
    have hw_sh_val_eq :
        ∀ p, w_sh_val p = w (slabMk (p.val.space + h • e_s) (slabTime p)) := fun p ↦ by
      dsimp only [w_sh_val, dw_val, dw, e_s]
      simp only [HolderSpace.add_apply, HolderSpace.smul_apply, valueHolderL_apply,
        ParabolicC2HolderSpace.smul_apply, ParabolicC2HolderSpace.sub_apply, translateLIE_apply,
        smul_eq_mul]
      rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk, IsometryEquiv.addRight_apply,
        space_slabMk, slabTime_slabMk, mul_inv_cancel_left₀ hh_ne, add_sub_cancel]
    have hw_sh_val_bd : ‖w_sh_val‖ ≤ w_sh_bd :=
      step_w_sh_val_bd hτ hα1' hh_ne hh_le w
    let w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1' w) + h • dw_dx i
    have hw_sh_dx_eq : ∀ i p, w_sh_dx i p =
        spatialFDerivL w (slabMk (p.val.space + h • e_s) (slabTime p))
          (EuclideanSpace.single i 1) := fun i p ↦ by
      dsimp only [w_sh_dx, dw_dx, dw, e_s]
      simp only [HolderSpace.add_apply, HolderSpace.smul_apply, map_smul, map_sub,
        HolderSpace.sub_apply, HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
        spatialFDerivHolderL_apply, spatialFDerivL_translateLIE, smul_eq_mul]
      rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk, IsometryEquiv.addRight_apply,
        space_slabMk, slabTime_slabMk, mul_inv_cancel_left₀ hh_ne, add_sub_cancel]
    have hw_sh_dx_bd : ∀ i, ‖w_sh_dx i‖ ≤ w_sh_bd :=
      step_w_sh_dx_bd hτ hα1' hh_ne hh_le w
    choose w_sh_dxx hw_sh_dxx_eq hw_sh_dxx_bd using fun i j ↦ step_w_sh_dxx_ex s h w i j
    let commTerm : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
    let rhs_h : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
      χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
        dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
        ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
        ∑ i : Fin n, ∑ j : Fin n, a i j * commTerm i j
    let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1'
      w_χ dw
    obtain ⟨w₀_h, hw0_eq, hw0_supp, hw0_dt, hw0_bd⟩ := hCinit hh_ne (hh_le.trans hh₀_4)
    have hrhs_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
        ∀ t : Icc (0 : ℝ) τ, rhs_h (slabMk x t) = 0 :=
      step_hrhs_supp χ hχ_supp w_χ (fun p ↦ hwχ_eq p) χ_hs (fun p ↦ hχhs_eq p)
        dχ_hs hdχ_hs ddχ_hs hddχ_hs B₁ dw_val B₂ dw_dx dF₁ w_sh_val dF₂ w_sh_dx
        dF_R w_sh_dxx dG a
    have hu_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, u_h (slabMk y t) = 0 := by
      intro y hy t
      dsimp only [u_h]
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
        hwχ_eq, space_slabMk]
      by_cases hy_in : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out
      · have hy_hi : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
          closedBall_subset_ball (hrc1.trans (hrc2.trans hrc3)) hy_in
        have hy_sh_hi : y + h • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
          hshift_in_hi' y (mem_closedBall.mpr ((mem_closedBall.mp hy_in).trans hrc1.le))
        have hy_sh_last : (y + h • e_s) (lastIdx hn) = 0 := by simp [hy, e_s, hs.symm]
        dsimp only [dw, w]
        simp only [ParabolicC2HolderSpace.smul_apply, ParabolicC2HolderSpace.sub_apply,
          translateLIE_apply, slabSpaceMap_slabMk, IsometryEquiv.addRight_apply, smul_eq_mul]
        change χ y * (h⁻¹ * (W L k (slabMk (y + h • e_s) t) - W L k (slabMk y t))) = 0
        rw [hw_bdy y hy_hi hy t, hw_bdy (y + h • e_s) hy_sh_hi hy_sh_last t, sub_self, mul_zero,
          mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_in (hχ_supp hmem), zero_mul]
    have hu_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
        ∀ t : Icc (0 : ℝ) τ, u_h (slabMk x t) = 0 := fun x hx t ↦ by
      dsimp only [u_h]
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
        hwχ_eq, space_slabMk,
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem), zero_mul]
    have hw0_u : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        w₀_h (slabMk y t) = u_h (slabMk y t0) := fun y hy t ↦ by
      rw [hw0_eq y t]
      dsimp only [u_h]
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
        hwχ_eq, space_slabMk]
      by_cases hy_in : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out
      · have hy_hi : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
          closedBall_subset_ball (hrc1.trans (hrc2.trans hrc3)) hy_in
        have hy_sh_hi : y + h • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
          hshift_in_hi' y (mem_closedBall.mpr ((mem_closedBall.mp hy_in).trans hrc1.le))
        have hy_sh_last : 0 ≤ (y + h • e_s) (lastIdx hn) := by simp [hy, e_s, hs.symm]
        dsimp only [dw, t0]
        simp only [ParabolicC2HolderSpace.smul_apply, ParabolicC2HolderSpace.sub_apply,
          translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul]
        change χ y * (h⁻¹ * (φ_init (y + h • e_s) - φ_init y)) =
          χ y * (h⁻¹ * (w (slabMk (y + h • e_s) _) - w (slabMk y _)))
        rw [hw_init y hy_hi hy, hw_init (y + h • e_s) hy_sh_hi hy_sh_last]
      · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_in (hχ_supp hmem)]
    have hpde : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
        0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
          timeDerivL u_h (slabMk y t) -
            ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) *
              spatialSecondFDerivL u_h (slabMk y t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            rhs_h (slabMk y t) :=
      step_hpde_eq hn hτ hrc1 hrc2 hrc3 hh₀_3 W W_succ k L hk hw_dt hw_pde
        hs hh_le χ χ_s (fun x hx ↦ hχs_1 x (closedBall_subset_closedBall hrc1.le hx))
        w_χ (fun p ↦ hwχ_eq p) hwχ_dt χ_hs (fun p ↦ hχhs_eq p)
      dχ_hs hdχ_hs ddχ_hs hddχ_hs Y₀_loc Y₀_h_loc (fun _ ↦ rfl) (fun _ ↦ rfl) G_loc_1 G_loc_2
      (fun _ ↦ rfl) (fun _ ↦ rfl) B₁ B₂ A_hs a hB₁_eq hB₂_eq hA_eq (fun _ _ ↦ rfl) dF₁ dF₂ dF_R
      hdF₁_eq hdF₂_eq hdFR_eq dG hdG_eval dw (by dsimp only [dw, w]) dw_val rfl dw_dx (fun _ ↦ rfl)
      w_sh_val hw_sh_val_eq w_sh_dx hw_sh_dx_eq w_sh_dxx hw_sh_dxx_eq u_h rfl
    have hrhs_bd : ‖rhs_h‖ ≤ M_rhs := by
      dsimp only [rhs_h, commTerm]
      rw [hMrhs_def]
      exact step_hrhs_bd hMa_nn (fun i ↦ C_dF_of (B₂_v i))
        (fun i j ↦ C_dF_of (v_R i j)) χ_hs dχ_hs ddχ_hs B₁ B₂ a ha_norm dF₁ dF₂ dF_R dG
        dw_val dw_dx w_sh_val w_sh_dx w_sh_dxx hdw_val_bd hdw_dx_bd hw_sh_val_bd hw_sh_dx_bd
        hw_sh_dxx_bd hdF₁_norm hdF₂_norm hdFR_norm hdG_norm
    have hζ_one' : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
        ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1 := fun x hx t ↦
      hζ_one x (closedBall_subset_closedBall (hr3.le.trans hr4) hx) t
    have ha_osc' : ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        0 ≤ p.val.space (lastIdx hn) → ‖a i j p - A₀ i j‖ ≤ δ_fr := fun i j p hp _ ↦ by
      have heq : A₀ i j = a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩) := by
        dsimp only [A₀, t0]; rw [Matrix.of_apply]
      rw [heq]
      exact ha_osc a ha_norm i j p hp
    obtain ⟨v_h, hv_eq, hv_bd⟩ := halfSpace_frozen_absorption_estimate hn hτ hτ1
      hA₀_par hChs hsolve ζ₀
      hζ_le hζ_supp hζ_one' a hδ_fr hMa_nn ha_norm ha_osc'
      (by rw [show ((1 / 2 : ℝ≥0) : ℝ) / 2 = 1 / 4 by norm_num]; exact hsmall)
      u_h w₀_h rhs_h hu_bdy hu_supp hw0_u hw0_supp hw0_dt hrhs_supp hpde
    rw [hMU_def]
    have hU_res := base_U_bounds hn (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hτ
      w_χ w_χout v_h w₀_h u_h dw χ χ_out hr2 hχ_1 hχout_1
      hχout_supp (fun p ↦ hwχ_eq p) (fun p ↦ hwχout_eq p) rfl hChs hMa_nn rhs_h
      (fun y hy_last t ↦ by rw [ParabolicC2HolderSpace.add_apply, ← hv_eq y hy_last t])
      hv_bd hrhs_bd hw0_bd
    exact hU_res
  let h_seq : ℕ → ℝ := fun m ↦ h₀ / (m + 1)
  have hh_pos : ∀ m, 0 < h_seq m := fun m ↦ by positivity
  have hh_le : ∀ m, h_seq m ≤ h₀ :=
    fun m ↦ div_le_self hh₀_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg m))
  choose W_seq hW_bd hW_supp hW_eq using
    fun m ↦ hU_bd (by rw [abs_of_pos (hh_pos m)]; exact hh_pos m)
      (by rw [abs_of_pos (hh_pos m)]; exact hh_le m)
  obtain ⟨ψ, w_new, hψ_sm, hw_lim⟩ :=
    exists_parabolicC2_subseq_limit_of_uniform_compactSupport hτ hMU_nn
      W_seq hW_bd hW_supp
  refine ⟨w_new, fun y hy hy_last t ↦ ?_⟩
  exact step_diffQuot_limit s hh₀_pos w w_new ψ hψ_sm y t
    ((hw_lim y t).congr fun m ↦ by simpa only [h_seq] using hW_eq (ψ m) y hy hy_last t)

end BoundaryTangentialStep

end TauCeti.PDE

end
