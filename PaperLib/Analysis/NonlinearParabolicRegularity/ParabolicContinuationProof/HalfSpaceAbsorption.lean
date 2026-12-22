/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.InteriorStep
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SmoothPullback

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HolderNemytskii
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Frozen-Coefficient Half-Space Absorption and Uniqueness

Under standard Lean axioms, provides half-space `{y | 0 ≤ y (lastIdx hn)} × [0, τ]` uniqueness and
frozen-coefficient absorption infrastructure for arbitrary Hölder exponents `α : ℝ≥0` (and
`0 < α ≤ 1` for smooth initial-slice lifts and frozen-coefficient parameter selection):

1. **Even reflection and half-space parabolic uniqueness**:
   `hsEvenAbs_comp_holderSpace` and `halfSpace_parabolicC2_unique` (proved via Phragmén–Lindelöf
   quadratic barriers and `parabolic_dirichlet_max_principle_nonpos`).
2. **Frozen-coefficient half-space absorption**:
   `hs_vanish_outside_closedBall` and `halfSpace_frozen_absorption_estimate`, bounding `v_h` via
   `norm_lsmul_cutoff_sub_const_compHolder₂_le` and `norm_spatialSecondFDerivL_bcf_le_of_zero_init`.
3. **Uniform initial-slice `C³` lift and frozen half-space parameters**:
   `contDiffAt_smooth_diffQuot_prod'`, `uniform_constTimeSmoothParabolicC2_diffQuot_le`, and
   `exists_halfSpace_frozen_params`.

## Main declarations

* `PaperLib.Analysis.PDE.hsEvenAbs_comp_holderSpace`
* `PaperLib.Analysis.PDE.halfSpace_parabolicC2_unique`
* `PaperLib.Analysis.PDE.hs_vanish_outside_closedBall`
* `PaperLib.Analysis.PDE.halfSpace_frozen_absorption_estimate`
* `PaperLib.Analysis.PDE.contDiffAt_smooth_diffQuot_prod'`
* `PaperLib.Analysis.PDE.uniform_constTimeSmoothParabolicC2_diffQuot_le`
* `PaperLib.Analysis.PDE.exists_halfSpace_frozen_params`
-/

noncomputable section
namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Even reflection in `HolderSpace` and half-space uniqueness -/
section EvenReflectionAndUniqueness

variable {n : ℕ}

/-- Lifts any `HolderSpace α` field on `slab 0 τ` by `1`-Lipschitz even reflection
`y ↦ hsEvenAbs hn y` across `{y | y (lastIdx hn) = 0}`, preserving norm bounds. -/
public lemma hsEvenAbs_comp_holderSpace (hn : 0 < n) {α : ℝ≥0} {τ : ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y) :
    ∃ ψ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y,
      (∀ y (t : Icc (0 : ℝ) τ), ψ (slabMk y t) = φ (slabMk (hsEvenAbs hn y) t)) ∧
      (∀ p, ψ p = φ (slabSpaceMap (hsEvenAbs hn) p)) ∧
      ‖ψ‖ ≤ ‖φ‖ ∧
      ‖ψ.toBoundedContinuousFunction‖ ≤ ‖φ.toBoundedContinuousFunction‖ := by
  have hmap_lip : LipschitzWith 1 (slabSpaceMap (a := (0 : ℝ)) (b := τ) (hsEvenAbs hn)) := by
    simpa only [max_self] using
      lipschitzWith_slabSpaceMap (a := (0 : ℝ)) (b := τ) (lipschitzWith_hsEvenAbs hn)
  let T := HolderSpace.compLipschitzL (α := α)
    (slabSpaceMap (a := (0 : ℝ)) (b := τ) (hsEvenAbs hn)) hmap_lip (Y := Y)
  have hT_le : ‖T‖ ≤ 1 :=
    HolderSpace.norm_compLipschitzL_le_one (α := α) (Y := Y) hmap_lip
  let ψ := T φ
  refine ⟨ψ, fun y t ↦ (HolderSpace.compLipschitzL_apply hmap_lip φ (slabMk y t)).trans
      (congrArg φ (slabSpaceMap_slabMk _ _ _)),
    fun p ↦ HolderSpace.compLipschitzL_apply hmap_lip φ p, ?_, ?_⟩
  · calc ‖ψ‖ ≤ ‖T‖ * ‖φ‖ := T.le_opNorm φ
      _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hT_le (norm_nonneg φ)
      _ = ‖φ‖ := one_mul _
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    have hpt : ψ p = φ (slabSpaceMap (hsEvenAbs hn) p) :=
      HolderSpace.compLipschitzL_apply hmap_lip φ p
    have hpt' : ‖(ψ : _ → _) p‖ =
        ‖φ.toBoundedContinuousFunction (slabSpaceMap (hsEvenAbs hn) p)‖ := by
      rw [HolderSpace.coe_toBoundedContinuousFunction]
      exact congrArg norm hpt
    rw [HolderSpace.coe_toBoundedContinuousFunction]
    change ‖(ψ : _ → _) p‖ ≤ ‖φ.toBoundedContinuousFunction‖
    rw [hpt']
    exact φ.toBoundedContinuousFunction.norm_coe_le_norm _

private lemma norm_sq_contDiffAt (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y :=
    funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
  rw [heq]
  exact (contDiff_id.inner ℝ contDiff_id).contDiffAt

private lemma hessianMatrix_norm_sq (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x i j =
      if i = j then 2 else 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y :=
    funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
      fun y ↦ (2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y) := by
    ext y v
    have hd : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ t t)
        (fderivInnerCLM ℝ (y, y) ∘SL
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    rw [heq, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, _root_.smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm]
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)) x =
      (2 : ℝ) •
        (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).toLinearEquiv.toLinearMap.toContinuousLinearMap := by
    rw [hfd]
    let L := (2 : ℝ) •
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).toLinearEquiv.toLinearMap.toContinuousLinearMap
    exact L.hasFDerivAt.fderiv
  rw [hessianMatrix_apply, hfd2]
  have hinner : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro _ _ hki; simp [hki]
    · simp
  change ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.single i (1 : ℝ)))) (EuclideanSpace.single j (1 : ℝ)) = _
  rw [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, hinner]
  split_ifs <;> ring

private lemma halfSpace_parabolicC2_nonpos (hn : 0 < n) {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    {lam₁ Lam₁ : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA : IsUniformlyParabolicMatrix lam₁ Lam₁ A₀)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ y, 0 ≤ y (lastIdx hn) → w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hwb : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0)
    (hpde : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      timeDerivL w (slabMk y t) -
        ∑ i : Fin n, ∑ j : Fin n, A₀ i j *
          spatialSecondFDerivL w (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0) :
    ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) ≤ 0 := by
  intro y₀ hy₀ t₀
  rcases eq_or_lt_of_le t₀.property.1 with ht0 | _
  · have htr : t₀ = ⟨0, left_mem_Icc.mpr hτ.le⟩ := Subtype.ext ht0.symm
    rw [htr, hw0 y₀ hy₀]
  let M : ℝ := ‖valueL w‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hM_bd : ∀ p, w p ≤ M := fun p ↦ by
    have h1 : |w p| ≤ M := by
      simpa [M, Real.norm_eq_abs, valueL_apply] using (valueL w).norm_coe_le_norm p
    exact (abs_le.mp h1).2
  let K_bar : ℝ := 2 * (n : ℝ) * max Lam₁ 1
  have hA_trace : 2 * ∑ i : Fin n, A₀ i i ≤ K_bar := by
    have hdiag : ∀ i : Fin n, A₀ i i ≤ max Lam₁ 1 := fun i ↦ by
      have hq := ((isUniformlyParabolicMatrix_iff.mp hA).2.2.2 (EuclideanSpace.single i 1)).2
      have h1 : ∑ i_1 : Fin n, ∑ j : Fin n,
          A₀ i_1 j * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i_1 *
            (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j = A₀ i i := by
        simp [PiLp.single_apply]
      have h2 : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ^ 2 = 1 := by simp
      rw [h1, h2, mul_one] at hq
      exact hq.trans (le_max_left _ _)
    calc 2 * ∑ i : Fin n, A₀ i i ≤ 2 * ∑ _i : Fin n, max Lam₁ 1 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag i) (by norm_num)
      _ = K_bar := by simp [K_bar]; ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let B_y : ℝ := ‖y₀‖ ^ 2 + K_bar * t₀.val + 1
  have hBy_pos : 0 < B_y := by
    have h1 : 0 ≤ K_bar := by dsimp only [K_bar]; positivity
    dsimp only [B_y]; linarith [sq_nonneg ‖y₀‖, mul_nonneg h1 t₀.property.1]
  let ε : ℝ := δ / B_y; have hε_pos : 0 < ε := div_pos hδ hBy_pos
  let R : ℝ := max (Real.sqrt (M / ε) + 1) (‖y₀‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR_sq : M ≤ ε * R ^ 2 := by
    have h1 : Real.sqrt (M / ε) < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hsq : (Real.sqrt (M / ε)) ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hR_pos.le]; exact h1.le)
    rw [Real.sq_sqrt (div_nonneg hM_nn hε_pos.le)] at hsq
    exact ((div_le_iff₀ hε_pos).mp hsq).trans_eq (mul_comm _ _)
  let Q_R : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 < y (lastIdx hn)}
  have hQ_open : IsOpen Q_R := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
  have hQ_bdd : Bornology.IsBounded Q_R := Metric.isBounded_ball.subset Set.inter_subset_left
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    timeExtension hτ.le w y s - ε * (‖y‖ ^ 2 + K_bar * s)
  let dt_u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    timeExtension hτ.le (timeDerivL w) y s - ε * K_bar
  have hcl_sub : closure Q_R ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
      {y | 0 ≤ y (lastIdx hn)} :=
    closure_minimal (fun y (hy : y ∈ Q_R) ↦
        ⟨ball_subset_closedBall hy.1, by have h : 0 < y (lastIdx hn) := hy.2; exact h.le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const
        (EuclideanSpace.proj (lastIdx hn)).continuous))
  have hy₀_cl : y₀ ∈ closure Q_R := by
    have hseq : Tendsto (fun k : ℕ ↦ y₀ + (1 / ((k : ℝ) + 1 + ‖y₀‖)) •
        EuclideanSpace.single (lastIdx hn) (1 : ℝ)) atTop (𝓝 y₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1 + ‖y₀‖))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      simpa only [zero_smul, add_zero] using
        tendsto_const_nhds.add (h0.smul_const (EuclideanSpace.single (lastIdx hn) (1 : ℝ)))
    have hev : ∀ᶠ k : ℕ in atTop, y₀ + (1 / ((k : ℝ) + 1 + ‖y₀‖)) •
        EuclideanSpace.single (lastIdx hn) (1 : ℝ) ∈ Q_R := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
      have hpos_k : 0 < (1 / ((k : ℝ) + 1 + ‖y₀‖)) := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlt1 : 1 / ((k : ℝ) + 1 + ‖y₀‖) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg y₀, hk1]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        have hsn : ‖(1 / ((k : ℝ) + 1 + ‖y₀‖)) • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ =
            1 / ((k : ℝ) + 1 + ‖y₀‖) := by
          rw [norm_smul, Real.norm_of_nonneg hpos_k.le]; simp
        linarith [norm_add_le y₀
          ((1 / ((k : ℝ) + 1 + ‖y₀‖)) • EuclideanSpace.single (lastIdx hn) (1 : ℝ)),
          le_max_right (Real.sqrt (M / ε) + 1) (‖y₀‖ + 1)]
      · change 0 < (y₀ + (1 / ((k : ℝ) + 1 + ‖y₀‖)) •
            EuclideanSpace.single (lastIdx hn) (1 : ℝ)) (lastIdx hn)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ↓reduceIte, mul_one]
        linarith
    exact mem_closure_of_tendsto hseq hev
  have hmax := parabolic_dirichlet_max_principle_nonpos (a := fun _ _ ↦ A₀)
    (b := fun _ _ ↦ 0) (c := fun _ _ ↦ 0) (w := u) (dt_w := dt_u) (M_c := 0)
    hQ_open hQ_bdd
    (fun _ _ _ _ ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm] using
        ((isUniformlyParabolicMatrix_iff.mp hA).2.2.2 ξ).1.trans'
          (mul_nonneg (isUniformlyParabolicMatrix_iff.mp hA).1.le (sq_nonneg ‖ξ‖)))
    (fun _ _ _ _ ↦ le_rfl)
    ((continuous_timeExtension hτ.le (valueL w).continuous).comp continuous_swap |>.sub
      ((continuous_norm.pow 2).comp continuous_fst |>.add
        (continuous_const.mul continuous_snd) |>.const_mul ε)).continuousOn
    (fun y _ s hs ↦
      ((w.contDiff_spatialSlice ⟨s, Ioc_subset_Icc_self hs⟩).contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦
          timeExtension_of_mem hτ.le w z ⟨s, Ioc_subset_Icc_self hs⟩)).sub
        (((norm_sq_contDiffAt y).of_le (by simp)).add contDiffAt_const |>.const_smul ε))
    (fun y _ s hs ↦ by
      let s' : Icc (0 : ℝ) τ := ⟨s, Ioc_subset_Icc_self hs⟩
      have h1 := w.hasTimeDerivWithinAt y s'
      rw [← timeExtension_of_mem hτ.le (timeDerivL w) y s'] at h1
      have h2 : HasDerivWithinAt (fun r : ℝ ↦ ε * (‖y‖ ^ 2 + K_bar * r))
          (ε * K_bar) (Icc 0 τ) s := by
        simpa using (((hasDerivWithinAt_id s (Icc 0 τ)).const_mul K_bar).const_add
          (‖y‖ ^ 2)).const_mul ε
      exact h1.sub h2)
    (fun y hy ↦ by
      have hy_cl := hcl_sub hy
      dsimp only [u]
      rw [timeExtension_of_mem hτ.le w y ⟨0, left_mem_Icc.mpr hτ.le⟩, hw0 y hy_cl.2,
        mul_zero, add_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hε_pos.le (sq_nonneg _)))
    (fun y hy s hs ↦ by
      have hy_cl := hcl_sub (frontier_subset_closure hy)
      dsimp only [u]
      rw [timeExtension_of_mem hτ.le w y ⟨s, hs⟩]
      have hK_nn : 0 ≤ K_bar * s := mul_nonneg (by dsimp only [K_bar]; positivity) hs.1
      by_cases hy0 : y (lastIdx hn) = 0
      · rw [hwb y hy0 ⟨s, hs⟩, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg hε_pos.le (by positivity))
      · have hy_pos : 0 < y (lastIdx hn) := lt_of_le_of_ne hy_cl.2 (Ne.symm hy0)
        have hnot_ball : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun hb ↦ by
          have hmem : y ∈ interior Q_R := hQ_open.interior_eq.symm ▸ ⟨hb, hy_pos⟩
          exact hy.2 hmem
        have hnorm_ge : R ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hnot_ball
        have hsq : R ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hR_pos.le, abs_of_nonneg (norm_nonneg _)]; exact hnorm_ge)
        have hM_y : w (slabMk y ⟨s, hs⟩) ≤ ε * ‖y‖ ^ 2 :=
          (hM_bd _).trans (hR_sq.trans (mul_le_mul_of_nonneg_left hsq hε_pos.le))
        nlinarith [mul_nonneg hε_pos.le hK_nn])
    (fun y hy s hs ↦ by
      let s' : Icc (0 : ℝ) τ := ⟨s, Ioc_subset_Icc_self hs⟩
      have hgrad0 : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (gradient (fun z ↦ u z s) y) = 0 :=
        inner_zero_left _
      rw [hgrad0, sub_zero, zero_mul, sub_zero]
      have hslice : (fun z ↦ u z s) = fun z ↦
          w (slabMk z s') - (ε * ‖z‖ ^ 2 + ε * (K_bar * s)) := by
        ext z
        dsimp only [u]
        rw [timeExtension_of_mem hτ.le w z s']
        ring
      have hhess : ∀ i j, hessianMatrix (fun z ↦ u z s) y i j =
          spatialSecondFDerivL w (slabMk y s') (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) - (if i = j then 2 * ε else 0) := fun i j ↦ by
        rw [hslice]
        have hc1 : ContDiffAt ℝ 2 (fun z ↦ w (slabMk z s')) y :=
          (w.contDiff_spatialSlice s').contDiffAt
        have hc2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦
            ε * ‖z‖ ^ 2 + ε * (K_bar * s)) y :=
          (((norm_sq_contDiffAt y).of_le (by simp)).const_smul ε).add contDiffAt_const
        have hsub_mat : hessianMatrix (fun z ↦ w (slabMk z s') -
            (ε * ‖z‖ ^ 2 + ε * (K_bar * s))) y =
            hessianMatrix (fun z ↦ w (slabMk z s')) y -
              hessianMatrix (fun z ↦ ε * ‖z‖ ^ 2 + ε * (K_bar * s)) y := by
          have heq' : (fun z ↦ w (slabMk z s') - (ε * ‖z‖ ^ 2 + ε * (K_bar * s))) =
              (fun z ↦ w (slabMk z s')) + fun z ↦ -(ε * ‖z‖ ^ 2 + ε * (K_bar * s)) := rfl
          rw [heq', hessianMatrix_add hc1 hc2.neg]
          change hessianMatrix (fun z ↦ w (slabMk z s')) y +
              hessianMatrix (-(fun z ↦ ε * ‖z‖ ^ 2 + ε * (K_bar * s))) y = _
          rw [hessianMatrix_neg, sub_eq_add_neg]
        have h1 : hessianMatrix (fun z ↦ w (slabMk z s')) y i j =
            spatialSecondFDerivL w (slabMk y s') (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := by
          rw [hessianMatrix_apply, w.fderiv_fderiv_eq s' y]
        have h2 : hessianMatrix (fun z : EuclideanSpace ℝ (Fin n) ↦
            ε * ‖z‖ ^ 2 + ε * (K_bar * s)) y i j = if i = j then 2 * ε else 0 := by
          have hadd := congrFun (congrFun (hessianMatrix_add
            (((norm_sq_contDiffAt y).of_le (by simp)).const_smul ε)
            (contDiffAt_const (c := ε * (K_bar * s)))) i) j
          have hcm : hessianMatrix (fun z : EuclideanSpace ℝ (Fin n) ↦ ε * ‖z‖ ^ 2) y i j =
              ε * hessianMatrix (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) y i j := by
            have h1' := congrFun (congrFun (hessianMatrix_smul ε (fun z ↦ ‖z‖ ^ 2) y) i) j
            have heq_sm : (ε • fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
                fun z ↦ ε * ‖z‖ ^ 2 := funext fun z ↦ smul_eq_mul _ _
            rw [heq_sm] at h1'
            simpa [smul_eq_mul] using h1'
          have hcz : hessianMatrix (fun _ : EuclideanSpace ℝ (Fin n) ↦ ε * (K_bar * s)) y i j = 0 :=
            by simp [hessianMatrix_apply]
          change (hessianMatrix ((fun z ↦ ε • ‖z‖ ^ 2) + fun _ ↦ ε * (K_bar * s)) y) i j = _
          rw [hadd]
          change hessianMatrix (fun z ↦ ε * ‖z‖ ^ 2) y i j +
              hessianMatrix (fun _ ↦ ε * (K_bar * s)) y i j = _
          rw [hcm, hcz, add_zero, hessianMatrix_norm_sq]
          split_ifs <;> ring
        rw [congrFun (congrFun hsub_mat i) j, Matrix.sub_apply, h1, h2]
      simp_rw [hhess]
      have hdt_val : dt_u y s = timeDerivL w (slabMk y s') - ε * K_bar := by
        dsimp only [dt_u]; rw [timeExtension_of_mem hτ.le (timeDerivL w) y s']
      rw [hdt_val]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, A₀ i j *
          (spatialSecondFDerivL w (slabMk y s')
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            if i = j then 2 * ε else 0) =
          (∑ i : Fin n, ∑ j : Fin n, A₀ i j * spatialSecondFDerivL w (slabMk y s')
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          2 * ε * ∑ i : Fin n, A₀ i i := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit]
      have hpde_y := hpde y hy.2.le s'
      have htr_le : ε * (2 * ∑ i : Fin n, A₀ i i) ≤ ε * K_bar :=
        mul_le_mul_of_nonneg_left hA_trace hε_pos.le
      linarith)
  have hu_le := hmax y₀ hy₀_cl t₀.val t₀.property
  dsimp only [u] at hu_le
  rw [timeExtension_of_mem hτ.le w y₀ t₀] at hu_le
  have hε_bd : ε * (‖y₀‖ ^ 2 + K_bar * t₀.val) ≤ δ := by
    have hK_nn : 0 ≤ K_bar := by dsimp only [K_bar]; positivity
    have h1 : ‖y₀‖ ^ 2 + K_bar * t₀.val ≤ B_y := by dsimp only [B_y]; linarith
    calc ε * (‖y₀‖ ^ 2 + K_bar * t₀.val)
        ≤ (δ / B_y) * B_y := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = δ := div_mul_cancel₀ δ hBy_pos.ne'
  linarith

/-- **Half-space parabolic `C^{2,α}` uniqueness**: if `w` solves the constant-coefficient
homogeneous heat-type equation `∂_t w - A₀ : D²w = 0` on `{0 ≤ y_{n-1}} × [0, τ]` with
`w(·, 0) = 0` on `{0 ≤ y_{n-1}}` and `w|_{y_{n-1}=0} = 0`, then `w = 0` on
`{0 ≤ y_{n-1}} × [0, τ]`. -/
public theorem halfSpace_parabolicC2_unique (hn : 0 < n) {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    {lam₁ Lam₁ : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA : IsUniformlyParabolicMatrix lam₁ Lam₁ A₀)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ y, 0 ≤ y (lastIdx hn) → w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hwb : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0)
    (hpde : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      timeDerivL w (slabMk y t) -
        ∑ i : Fin n, ∑ j : Fin n, A₀ i j *
          spatialSecondFDerivL w (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) :
    ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0 := by
  have hpos := halfSpace_parabolicC2_nonpos hn hτ hA w hw0 hwb
    (fun y hy t ↦ (hpde y hy t).le)
  have hneg := halfSpace_parabolicC2_nonpos hn hτ hA (-w)
    (fun y hy ↦ by simp [hw0 y hy])
    (fun y hy t ↦ by simp [hwb y hy t])
    (fun y hy t ↦ by
      have hp := hpde y hy t
      have hdt : timeDerivL (-w) (slabMk y t) = -timeDerivL w (slabMk y t) := by simp [map_neg]
      have hd2 : ∀ i j, spatialSecondFDerivL (-w) (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          -spatialSecondFDerivL w (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j ↦ by simp [map_neg]
      simp_rw [hdt, hd2, mul_neg, Finset.sum_neg_distrib]
      linarith)
  intro y hy t
  have h1 := hpos y hy t
  have h2 := hneg y hy t
  simp only [ParabolicC2HolderSpace.neg_apply] at h2
  linarith

end EvenReflectionAndUniqueness

/-! ### Section 2: Frozen-coefficient half-space absorption -/

section FrozenAbsorption

variable {n : ℕ}

/-- Vanishing of `w` and its first- and second-order space-time derivatives outside
`closedBall x₀ R`. -/
public lemma hs_vanish_outside_closedBall
    {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_supp : ∀ x ∉ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (hp : p.val.space ∉ closedBall x₀ R) :
    w p = 0 ∧ spatialFDerivL w p = 0 ∧
      spatialSecondFDerivL w p = 0 ∧ timeDerivL w p = 0 := by
  have hopen_out : IsOpen (closedBall x₀ R)ᶜ := isClosed_closedBall.isOpen_compl
  have hev_x : (fun y ↦ w (slabMk y (slabTime p))) =ᶠ[𝓝 p.val.space] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hopen_out.mem_nhds hp) fun y hy ↦ hw_supp y hy (slabTime p)
  have hval0 : w p = 0 := by
    simpa [slabMk_space_slabTime] using hw_supp p.val.space hp (slabTime p)
  have hdx0 : spatialFDerivL w p = 0 := by
    have hfd := (w.hasSpatialFDerivAt (slabTime p) p.val.space).fderiv
    have h0 : fderiv ℝ (fun y ↦ w (slabMk y (slabTime p))) p.val.space = 0 := by
      rw [hev_x.fderiv_eq, fderiv_const_apply]
    rw [← slabMk_space_slabTime p, ← hfd, h0]
  have hev_dx : (fun y ↦ spatialFDerivL w (slabMk y (slabTime p))) =ᶠ[𝓝 p.val.space]
      fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    Filter.eventually_of_mem (hopen_out.mem_nhds hp) fun y hy ↦ by
      have hev_y : (fun z ↦ w (slabMk z (slabTime p))) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hopen_out.mem_nhds hy) fun z hz ↦ hw_supp z hz (slabTime p)
      change (spatialFDerivL w) (slabMk y (slabTime p)) = 0
      rw [← (w.hasSpatialFDerivAt (slabTime p) y).fderiv, hev_y.fderiv_eq, fderiv_const_apply]
  have hdxx0 : spatialSecondFDerivL w p = 0 := by
    have h0 : fderiv ℝ (fun y ↦ spatialFDerivL w (slabMk y (slabTime p))) p.val.space = 0 := by
      rw [hev_dx.fderiv_eq, fderiv_const_apply]
    rw [← slabMk_space_slabTime p, ← (w.hasSpatialSecondFDerivAt (slabTime p) p.val.space).fderiv,
      h0]
  have hdt0 : timeDerivL w p = 0 := by
    have hcongr : timeExtension hτ.le w p.val.space = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
      rw [timeExtension_def]; exact hw_supp p.val.space hp _
    have hd' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (timeDerivL w (slabMk p.val.space (slabTime p))) (Icc 0 τ) (slabTime p).val := by
      rw [← hcongr]; exact w.hasTimeDerivWithinAt p.val.space (slabTime p)
    have heq := (hd'.derivWithin (uniqueDiffOn_Icc hτ _ (slabTime p).property)).symm.trans
      ((hasDerivWithinAt_const _ _ _).derivWithin (uniqueDiffOn_Icc hτ _ (slabTime p).property))
    simpa [slabMk_space_slabTime] using heq
  exact ⟨hval0, hdx0, hdxx0, hdt0⟩

private lemma halfSpace_limit_eq (hn : 0 < n) {τ : ℝ}
    {Y : Type*} [NormedAddCommGroup Y]
    {F G : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y}
    (hF : Continuous F) (hG : Continuous G)
    (t : Icc (0 : ℝ) τ)
    (h_op : ∀ z : EuclideanSpace ℝ (Fin n), 0 < z (lastIdx hn) →
      F (slabMk z t) = G (slabMk z t))
    (y : EuclideanSpace ℝ (Fin n)) (hy : 0 ≤ y (lastIdx hn)) :
    F (slabMk y t) = G (slabMk y t) := by
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) (1 : ℝ)
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ y + (1 / ((k : ℝ) + 1)) • e_last
  have hseq : Tendsto seq atTop (𝓝 y) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add (h0.smul_const e_last)
  have hseq_slab : Tendsto (fun k ↦ slabMk (seq k) t) atTop (𝓝 (slabMk y t)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_slab_eq_parabolicDist, parabolicDist_def]
    simp only [space_slabMk, time_slabMk, sub_self, abs_zero, Real.sqrt_zero, add_zero]
    rw [← dist_eq_norm]
    exact hN k hk
  have hev : (fun k ↦ F (slabMk (seq k) t)) = fun k ↦ G (slabMk (seq k) t) :=
    funext fun k ↦ h_op (seq k) (by
      have hk : 0 < (1 / ((k : ℝ) + 1)) := by positivity
      change 0 < (y + (1 / ((k : ℝ) + 1)) • e_last) (lastIdx hn)
      simp only [e_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one]
      linarith [hy])
  have hc1 : Tendsto (fun k ↦ F (slabMk (seq k) t)) atTop (𝓝 (F (slabMk y t))) :=
    hF.continuousAt.tendsto.comp hseq_slab
  have hc2 : Tendsto (fun k ↦ G (slabMk (seq k) t)) atTop (𝓝 (G (slabMk y t))) :=
    hG.continuousAt.tendsto.comp hseq_slab
  rw [hev] at hc1
  exact tendsto_nhds_unique hc1 hc2

private lemma halfSpace_spatialSecondFDerivL_zero_of_init (hn : 0 < n) {α : ℝ≥0} {τ : ℝ}
    (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (t0 : Icc (0 : ℝ) τ) (hu_init : ∀ y, 0 ≤ y (lastIdx hn) → u (slabMk y t0) = 0)
    (y : EuclideanSpace ℝ (Fin n)) (hy : 0 ≤ y (lastIdx hn)) :
    spatialSecondFDerivL u (slabMk y t0) = 0 := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | 0 < z (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous
  have hfd_op : ∀ z : EuclideanSpace ℝ (Fin n), 0 < z (lastIdx hn) →
      spatialFDerivL u (slabMk z t0) = 0 := fun z hz ↦ by
    have hev : (fun w ↦ u (slabMk w t0)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ hu_init w hw.le
    rw [← (u.hasSpatialFDerivAt t0 z).fderiv, hev.fderiv_eq, fderiv_const_apply]
  have hfd_cl : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ z (lastIdx hn) →
      spatialFDerivL u (slabMk z t0) = 0 := fun z hz ↦
    halfSpace_limit_eq hn (spatialFDerivL u).continuous continuous_const t0 hfd_op z hz
  have hd2_op : ∀ z : EuclideanSpace ℝ (Fin n), 0 < z (lastIdx hn) →
      spatialSecondFDerivL u (slabMk z t0) = 0 := fun z hz ↦ by
    have hev : (fun w ↦ spatialFDerivL u (slabMk w t0)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ hfd_cl w hw.le
    rw [← (u.hasSpatialSecondFDerivAt t0 z).fderiv, hev.fderiv_eq, fderiv_const_apply]
  exact halfSpace_limit_eq hn (spatialSecondFDerivL u).continuous continuous_const t0 hd2_op y hy

private lemma halfSpace_spatialSecondFDerivL_eq_of_val_eq (hn : 0 < n) {α : ℝ≥0} {τ : ℝ}
    (hτ : 0 < τ)
    (u v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (t : Icc (0 : ℝ) τ)
    (huv : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ z (lastIdx hn) →
      u (slabMk z t) = v (slabMk z t))
    (y : EuclideanSpace ℝ (Fin n)) (hy : 0 ≤ y (lastIdx hn)) :
    spatialSecondFDerivL u (slabMk y t) = spatialSecondFDerivL v (slabMk y t) := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | 0 < z (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous
  have hfd_eq_op : ∀ z : EuclideanSpace ℝ (Fin n), 0 < z (lastIdx hn) →
      spatialFDerivL u (slabMk z t) = spatialFDerivL v (slabMk z t) := fun z hz ↦ by
    have hev : (fun w ↦ u (slabMk w t)) =ᶠ[𝓝 z] fun w ↦ v (slabMk w t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ huv w hw.le
    rw [← (u.hasSpatialFDerivAt t z).fderiv, ← (v.hasSpatialFDerivAt t z).fderiv, hev.fderiv_eq]
  have hfd_eq_cl : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ z (lastIdx hn) →
      spatialFDerivL u (slabMk z t) = spatialFDerivL v (slabMk z t) := fun z hz ↦
    halfSpace_limit_eq hn (spatialFDerivL u).continuous (spatialFDerivL v).continuous
      t hfd_eq_op z hz
  have hfd2_eq_op : ∀ z : EuclideanSpace ℝ (Fin n), 0 < z (lastIdx hn) →
      spatialSecondFDerivL u (slabMk z t) = spatialSecondFDerivL v (slabMk z t) := fun z hz ↦ by
    have hev : (fun w ↦ spatialFDerivL u (slabMk w t)) =ᶠ[𝓝 z]
        fun w ↦ spatialFDerivL v (slabMk w t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ hfd_eq_cl w hw.le
    rw [← (u.hasSpatialSecondFDerivAt t z).fderiv,
      ← (v.hasSpatialSecondFDerivAt t z).fderiv, hev.fderiv_eq]
  exact halfSpace_limit_eq hn (spatialSecondFDerivL u).continuous
    (spatialSecondFDerivL v).continuous t hfd2_eq_op y hy

private lemma halfSpace_frozen_rhs_id {n : ℕ} {g₀ dt_u dt_ut ζ : ℝ}
    {a₀ A₀ U₀ W₀ W₀' UT : Fin n → Fin n → ℝ}
    (hζ : ζ = 1) (hdt : dt_ut = dt_u)
    (hW : ∀ i j, W₀' i j = W₀ i j)
    (hd2 : ∀ i j, UT i j = U₀ i j - W₀ i j)
    (hpde : dt_u - ∑ i, ∑ j, a₀ i j * U₀ i j = g₀) :
    g₀ + (∑ i, ∑ j, a₀ i j * W₀' i j) + ∑ i, ∑ j, (a₀ i j - A₀ i j) * (ζ * UT i j) =
      dt_ut - ∑ i, ∑ j, A₀ i j * UT i j := by
  subst hζ; subst hdt
  have h1 : (∑ i, ∑ j, a₀ i j * W₀' i j) = ∑ i, ∑ j, a₀ i j * W₀ i j := by simp only [hW]
  have h2 : (∑ i, ∑ j, (a₀ i j - A₀ i j) * (1 * UT i j)) =
      ∑ i, ∑ j, (a₀ i j - A₀ i j) * (U₀ i j - W₀ i j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [one_mul, hd2]
  have h3 : (∑ i, ∑ j, A₀ i j * UT i j) = ∑ i, ∑ j, A₀ i j * (U₀ i j - W₀ i j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hd2]
  rw [h1, h2, h3, ← hpde]
  have halg : (∑ i, ∑ j, a₀ i j * W₀ i j) +
      ∑ i, ∑ j, (a₀ i j - A₀ i j) * (U₀ i j - W₀ i j) =
      (∑ i, ∑ j, a₀ i j * U₀ i j) - ∑ i, ∑ j, A₀ i j * (U₀ i j - W₀ i j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma halfSpace_parabolicC2_eq_of_pde {n : ℕ} (hn : 0 < n)
    {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) {lam₁ Lam₁ : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : IsUniformlyParabolicMatrix lam₁ Lam₁ A₀)
    (u v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hu_init : ∀ y, 0 ≤ y (lastIdx hn) → u (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hv_init : ∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hu_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, u (slabMk y t) = 0)
    (hv_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, v (slabMk y t) = 0)
    (hpde_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      timeDerivL u (slabMk y t) -
        ∑ i, ∑ j, A₀ i j * spatialSecondFDerivL u (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      timeDerivL v (slabMk y t) -
        ∑ i, ∑ j, A₀ i j * spatialSecondFDerivL v (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ, u (slabMk y t) = v (slabMk y t) := by
  have huniq := halfSpace_parabolicC2_unique hn hτ hA₀ (u - v)
    (fun y hy ↦ by rw [ParabolicC2HolderSpace.sub_apply, hu_init y hy, hv_init y, sub_zero])
    (fun y hy t ↦ by rw [ParabolicC2HolderSpace.sub_apply, hu_bdy y hy t, hv_bdy y hy t, sub_zero])
    (fun y hy t ↦ by
      have hdt : timeDerivL (u - v) (slabMk y t) =
          timeDerivL u (slabMk y t) - timeDerivL v (slabMk y t) := by
        rw [map_sub, HolderSpace.sub_apply]
      have hsum : ∑ i, ∑ j, A₀ i j * spatialSecondFDerivL (u - v) (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (∑ i, ∑ j, A₀ i j * spatialSecondFDerivL u (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          ∑ i, ∑ j, A₀ i j * spatialSecondFDerivL v (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sub, HolderSpace.sub_apply, _root_.sub_apply, _root_.sub_apply, mul_sub]
      rw [hdt, hsum]; linarith [hpde_eq y hy t])
  intro y hy t
  exact sub_eq_zero.mp (by rw [← ParabolicC2HolderSpace.sub_apply]; exact huniq y hy t)

private lemma spatialSecondFDerivL_entry_holder {n : ℕ} {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) (i j : Fin n) :
    ∃ d_ij : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, d_ij p = spatialSecondFDerivL w p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ∧
      ‖d_ij‖ ≤ ‖w‖ ∧
      ‖d_ij.toBoundedContinuousFunction‖ ≤
        ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ := by
  let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let e_j : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have he1 : ‖e_i‖ = 1 := by simp [e_i]
  have he2 : ‖e_j‖ = 1 := by simp [e_j]
  let ev₁ := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e_i
  let ev₂ := ContinuousLinearMap.apply ℝ ℝ e_j
  let T₁ := HolderSpace.compLeftL (α := α)
    (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ev₁
  let T₂ := HolderSpace.compLeftL (α := α)
    (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ev₂
  let d_ij : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    T₂ (T₁ (spatialSecondFDerivL w))
  have hev₁ : ‖ev₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul]; exact (L.le_opNorm e_i).trans_eq (by rw [he1, mul_one])
  have hev₂ : ‖ev₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul]; exact (L.le_opNorm e_j).trans_eq (by rw [he2, mul_one])
  have h1 : ‖d_ij‖ ≤ ‖spatialSecondFDerivL w‖ := by
    have ha : ‖d_ij‖ ≤ ‖ev₂‖ * ‖T₁ (spatialSecondFDerivL w)‖ :=
      (T₂.le_opNorm (T₁ (spatialSecondFDerivL w))).trans
        (mul_le_mul_of_nonneg_right
          (HolderSpace.norm_compLeftL_le (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ev₂)
          (norm_nonneg _))
    have hb : ‖T₁ (spatialSecondFDerivL w)‖ ≤ ‖ev₁‖ * ‖spatialSecondFDerivL w‖ :=
      (T₁.le_opNorm (spatialSecondFDerivL w)).trans
        (mul_le_mul_of_nonneg_right
          (HolderSpace.norm_compLeftL_le (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ev₁)
          (norm_nonneg _))
    exact ha.trans ((mul_le_of_le_one_left (norm_nonneg _) hev₂).trans
      (hb.trans (mul_le_of_le_one_left (norm_nonneg _) hev₁)))
  refine ⟨d_ij, fun p ↦ ?_, h1.trans (norm_spatialSecondFDerivL_le w), ?_⟩
  · simp [d_ij, T₁, T₂, ev₁, ev₂, e_i, e_j]
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    rw [HolderSpace.coe_toBoundedContinuousFunction]
    have hpt : d_ij p = spatialSecondFDerivL w p e_i e_j := by simp [d_ij, T₁, T₂, ev₁, ev₂]
    rw [hpt, Real.norm_eq_abs]
    have h3 := (spatialSecondFDerivL w p).le_opNorm₂ e_i e_j
    rw [he1, he2, mul_one, mul_one, Real.norm_eq_abs] at h3
    exact h3.trans (by
      simpa [HolderSpace.coe_toBoundedContinuousFunction] using
        (spatialSecondFDerivL w).toBoundedContinuousFunction.norm_coe_le_norm p)

private lemma halfSpace_frozen_rhs_construct {n : ℕ} (hn : 0 < n)
    {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) {lam₁ Lam₁ : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : IsUniformlyParabolicMatrix lam₁ Lam₁ A₀)
    {r_out : ℝ} {S₀ : Set (EuclideanSpace ℝ (Fin n))}
    (ζ₀ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1) (hζ_supp : ∀ p, p.val.space ∉ S₀ → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1)
    (a : Fin n → Fin n → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {δ_fr M_a : ℝ} (hδ_nn : 0 ≤ δ_fr) (hMa_nn : 0 ≤ M_a) (ha_norm : ∀ i j, ‖a i j‖ ≤ M_a)
    (ha_osc : ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
      p.val.space ∈ S₀ → 0 ≤ p.val.space (lastIdx hn) → ‖a i j p - A₀ i j‖ ≤ δ_fr)
    (u_h w₀_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (g_rhs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hu_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, u_h (slabMk y t) = 0)
    (hu_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, u_h (slabMk x t) = 0)
    (hw0_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      w₀_h (slabMk y t) = u_h (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩))
    (hw0_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, w₀_h (slabMk x t) = 0)
    (hw0_dt : timeDerivL w₀_h = 0)
    (hg_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, g_rhs (slabMk x t) = 0)
    (hpde : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        timeDerivL u_h (slabMk y t) -
          ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) *
            spatialSecondFDerivL u_h (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          g_rhs (slabMk y t)) :
    ∃ f_even : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ y, y (lastIdx hn) = 0 → f_even (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      ∀ v_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        (∀ y, v_h (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, v_h (slabMk y t) = 0) →
        (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
          timeDerivL v_h (slabMk y t) -
            ∑ i, ∑ j, A₀ i j * spatialSecondFDerivL v_h (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f_even (slabMk y t)) →
        (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
          (u_h - w₀_h) (slabMk y t) = v_h (slabMk y t)) ∧
        ‖f_even‖ ≤ ‖g_rhs‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖ + (n : ℝ) ^ 2 *
          (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
            M_a * τ ^ ((α : ℝ) / 2)) * ‖v_h‖ := by
  let t0 : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  let u_tilde := u_h - w₀_h
  have hu_tilde_init : ∀ y, 0 ≤ y (lastIdx hn) → u_tilde (slabMk y t0) = 0 := fun y hy ↦ by
    change (u_h - w₀_h) (slabMk y t0) = 0
    rw [ParabolicC2HolderSpace.sub_apply, hw0_eq y hy t0, sub_self]
  have hu_tilde_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ,
      u_tilde (slabMk y t) = 0 := fun y hy t ↦ by
    change (u_h - w₀_h) (slabMk y t) = 0
    rw [ParabolicC2HolderSpace.sub_apply, hu_bdy y hy t, hw0_eq y hy.symm.le t, hu_bdy y hy t0,
      sub_zero]
  have hw0_out := fun p (hp : p ∉ {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ |
      p.val.space ∈ closedBall 0 r_out}) ↦ hs_vanish_outside_closedBall hτ w₀_h hw0_supp p hp
  have hu_out := fun p (hp : p ∉ {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ |
      p.val.space ∈ closedBall 0 r_out}) ↦ hs_vanish_outside_closedBall hτ u_h hu_supp p hp
  have hutilde_out : ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ,
        timeDerivL u_tilde (slabMk y t) = 0 ∧
        spatialSecondFDerivL u_tilde (slabMk y t) = 0 := fun y hy t ↦ by
    have hmem : slabMk y t ∉ {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ |
        p.val.space ∈ closedBall 0 r_out} := by simpa [space_slabMk] using hy
    have h1 := hu_out (slabMk y t) hmem; have h2 := hw0_out (slabMk y t) hmem
    simp [u_tilde, map_sub, h1.2.2.2, h2.2.2.2, h1.2.2.1, h2.2.2.1]
  choose D2_ut hD2_ut_eq _ _ using spatialSecondFDerivL_entry_holder hτ u_tilde
  choose D2_w0 hD2_w0_eq hD2_w0_norm _ using spatialSecondFDerivL_entry_holder hτ w₀_h
  obtain ⟨g_ev, hg_ev_hs, _, hg_ev_norm, _⟩ := hsEvenAbs_comp_holderSpace hn g_rhs
  obtain ⟨ζ_ev, hζ_ev_hs, hζ_ev_p, _, _⟩ := hsEvenAbs_comp_holderSpace hn ζ₀
  have ha_ev_ex : ∀ i j, ∃ a_ev : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ y (t : Icc (0 : ℝ) τ), a_ev (slabMk y t) = a i j (slabMk (hsEvenAbs hn y) t)) ∧
      (∀ p, a_ev p = a i j (slabSpaceMap (hsEvenAbs hn) p)) ∧ ‖a_ev‖ ≤ M_a := fun i j ↦ by
    obtain ⟨a_ev, ha1, ha2, ha3, _⟩ := hsEvenAbs_comp_holderSpace hn (a i j)
    exact ⟨a_ev, ha1, ha2, ha3.trans (ha_norm i j)⟩
  choose a_ev ha_ev_hs ha_ev_p ha_ev_norm using ha_ev_ex
  have hD2_ut_ev_ex : ∀ i j, ∃ d_ev : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ y (t : Icc (0 : ℝ) τ), d_ev (slabMk y t) = D2_ut i j (slabMk (hsEvenAbs hn y) t)) ∧
      (∀ p, d_ev p = D2_ut i j (slabSpaceMap (hsEvenAbs hn) p)) := fun i j ↦ by
    obtain ⟨d_ev, hd1, hd2, _, _⟩ := hsEvenAbs_comp_holderSpace hn (D2_ut i j)
    exact ⟨d_ev, hd1, hd2⟩
  choose D2_ut_ev hD2_ut_ev_hs hD2_ut_ev_p using hD2_ut_ev_ex
  let term2 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, a_ev i j * D2_w0 i j
  let term3 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ i : Fin n, ∑ j : Fin n,
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (a_ev i j - HolderSpace.const (A₀ i j))
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).compHolder₂ ζ_ev (D2_ut_ev i j))
  let f_even : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    g_ev + term2 + term3
  have hf_even_pt : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      f_even (slabMk y t) = g_rhs (slabMk y t) +
        (∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) * D2_w0 i j (slabMk y t)) +
        ∑ i : Fin n, ∑ j : Fin n, (a i j (slabMk y t) - A₀ i j) * (ζ₀ (slabMk y t) *
          spatialSecondFDerivL u_tilde (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro y hy t
    have hev_y : hsEvenAbs hn y = y := hsEvenAbs_of_nonneg hn hy
    have h2 : term2 (slabMk y t) =
        ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) * D2_w0 i j (slabMk y t) := by
      simp only [term2, HolderSpace.sum_apply, HolderSpace.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [ha_ev_hs i j y t, hev_y]
    have h3 : term3 (slabMk y t) =
        ∑ i : Fin n, ∑ j : Fin n, (a i j (slabMk y t) - A₀ i j) * (ζ₀ (slabMk y t) *
          spatialSecondFDerivL u_tilde (slabMk y t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      simp only [term3, HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply,
        HolderSpace.sub_apply, HolderSpace.const_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [ha_ev_hs i j y t, hζ_ev_hs y t, hD2_ut_ev_hs i j y t, hev_y, hD2_ut_eq]
    rw [show f_even (slabMk y t) = g_ev (slabMk y t) + term2 (slabMk y t) + term3 (slabMk y t)
      from rfl, hg_ev_hs y t, hev_y, h2, h3]
  have hf_even_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      f_even (slabMk y t) =
        timeDerivL u_tilde (slabMk y t) -
          ∑ i : Fin n, ∑ j : Fin n, A₀ i j *
            spatialSecondFDerivL u_tilde (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro y hy t
    rw [hf_even_pt y hy t]
    by_cases hy_in : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out
    · refine halfSpace_frozen_rhs_id (hζ_one y hy_in t) ?_
        (fun i j ↦ hD2_w0_eq i j (slabMk y t)) ?_ (hpde y hy_in hy t)
      · rw [show u_tilde = u_h - w₀_h from rfl, map_sub, hw0_dt,
          HolderSpace.sub_apply, HolderSpace.zero_apply, sub_zero]
      · exact fun i j ↦ by
          rw [show u_tilde = u_h - w₀_h from rfl, map_sub,
            HolderSpace.sub_apply, _root_.sub_apply, _root_.sub_apply]
    · have hg0 : g_rhs (slabMk y t) = 0 := hg_supp y hy_in t
      have hut0 := hutilde_out y hy_in t
      have hw0_out' := hw0_out (slabMk y t) (by simpa [space_slabMk] using hy_in)
      rw [hg0, hut0.1, hut0.2]
      simp [hD2_w0_eq, hw0_out'.2.2.1]
  have hf_even_init : ∀ y, y (lastIdx hn) = 0 → f_even (slabMk y t0) = 0 := fun y hy ↦ by
    rw [hf_even_eq y hy.ge t0]
    have hd2_0 : spatialSecondFDerivL u_tilde (slabMk y t0) = 0 :=
      halfSpace_spatialSecondFDerivL_zero_of_init hn hτ u_tilde t0 hu_tilde_init y hy.ge
    have hdt_0 : timeDerivL u_tilde (slabMk y t0) = 0 := by
      rw [← u_tilde.derivWithin_eq y t0]
      have hev_t : timeExtension hτ.le u_tilde y = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
        rw [timeExtension_def]; exact hu_tilde_bdy y hy _
      rw [hev_t]; simp
    simp [hdt_0, hd2_0]
  refine ⟨f_even, hf_even_init, fun v_h hv_init hv_bdy hv_pde ↦ ?_⟩
  have huv_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      u_tilde (slabMk y t) = v_h (slabMk y t) :=
    halfSpace_parabolicC2_eq_of_pde hn hτ hA₀ u_tilde v_h
      hu_tilde_init hv_init hu_tilde_bdy hv_bdy fun y hy t ↦ by
        rw [← hf_even_eq y hy t, ← hv_pde y hy t]
  have hutilde_d2_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      spatialSecondFDerivL u_tilde (slabMk y t) = spatialSecondFDerivL v_h (slabMk y t) :=
    fun y hy t ↦ halfSpace_spatialSecondFDerivL_eq_of_val_eq hn hτ u_tilde v_h t
      (fun z hz ↦ huv_eq z hz t) y hy
  choose D2_vh hD2_vh_eq hD2_vh_norm hD2_vh_bcf using spatialSecondFDerivL_entry_holder hτ v_h
  have hD2_vh_ev_ex : ∀ i j, ∃ d_ev : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, d_ev p = D2_vh i j (slabSpaceMap (hsEvenAbs hn) p)) ∧
      ‖d_ev‖ ≤ ‖v_h‖ ∧
      ‖d_ev.toBoundedContinuousFunction‖ ≤ τ ^ ((α : ℝ) / 2) * ‖v_h‖ := fun i j ↦ by
    obtain ⟨d_ev, _, hd2, hd3, hd4⟩ := hsEvenAbs_comp_holderSpace hn (D2_vh i j)
    refine ⟨d_ev, hd2, hd3.trans (hD2_vh_norm i j), ?_⟩
    have hbcf := norm_spatialSecondFDerivL_bcf_le_of_zero_init hτ v_h hv_init
    exact hd4.trans ((hD2_vh_bcf i j).trans hbcf)
  choose D2_vh_ev hD2_vh_ev_p hD2_vh_ev_norm hD2_vh_ev_bcf using hD2_vh_ev_ex
  have hD2_ev_eq : ∀ i j, D2_ut_ev i j = D2_vh_ev i j := fun i j ↦ by
    ext p
    rw [hD2_ut_ev_p i j p, hD2_vh_ev_p i j p]
    have hy : 0 ≤ (slabSpaceMap (hsEvenAbs hn) p).val.space (lastIdx hn) := by
      rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk, space_slabMk]
      exact hsEvenAbs_last_nonneg hn p.val.space
    rw [← slabMk_space_slabTime (slabSpaceMap (hsEvenAbs hn) p),
      hD2_ut_eq i j (slabMk _ _), hD2_vh_eq i j (slabMk _ _), hutilde_d2_eq _ hy _]
  have hζ_ev_semi : (nnHolderNorm α (ζ_ev : _ → _) : ℝ) ≤
      (nnHolderNorm α (ζ₀ : _ → _) : ℝ) := by
    have hhold : HolderWith (nnHolderNorm α (ζ₀ : _ → _)) α (ζ_ev : _ → _) := fun p q ↦ by
      rw [hζ_ev_p p, hζ_ev_p q]
      have h1 := ζ₀.holderWith (slabSpaceMap (hsEvenAbs hn) p) (slabSpaceMap (hsEvenAbs hn) q)
      have hmap_lip : LipschitzWith 1 (slabSpaceMap (a := (0 : ℝ)) (b := τ) (hsEvenAbs hn)) := by
        simpa only [max_self] using
          lipschitzWith_slabSpaceMap (a := (0 : ℝ)) (b := τ) (lipschitzWith_hsEvenAbs hn)
      have hed := hmap_lip.edist_le_mul p q
      simp only [ENNReal.coe_one, one_mul] at hed
      exact h1.trans (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hed (NNReal.coe_nonneg α)) bot_le)
    exact_mod_cast hhold.nnholderNorm_le
  have hS_osc : ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
      (slabSpaceMap (hsEvenAbs hn) p).val.space ∈ S₀ →
      ‖a_ev i j p - A₀ i j‖ ≤ δ_fr := fun i j p hp ↦ by
    rw [ha_ev_p i j p]
    refine ha_osc i j (slabSpaceMap (hsEvenAbs hn) p) hp ?_
    rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk, space_slabMk]
    exact hsEvenAbs_last_nonneg hn p.val.space
  have h_abs_term : ∀ i j,
      ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (a_ev i j - HolderSpace.const (A₀ i j))
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).compHolder₂ ζ_ev (D2_ut_ev i j))‖ ≤
      (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
        M_a * τ ^ ((α : ℝ) / 2)) * ‖v_h‖ := fun i j ↦ by
    rw [hD2_ev_eq i j]
    have hKB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y ↦ by
        rw [one_mul]; exact norm_mul_le x y
    have hnorm := norm_lsmul_cutoff_sub_const_compHolder₂_le (ContinuousLinearMap.mul ℝ ℝ)
      hKB (a_ev i j) (A₀ i j) ζ_ev (D2_vh_ev i j)
      (S := {p | (slabSpaceMap (hsEvenAbs hn) p).val.space ∈ S₀}) hδ_nn
      (fun p ↦ by rw [hζ_ev_p p]; exact hζ_le _)
      (fun p hp ↦ by rw [hζ_ev_p p]; exact hζ_supp _ hp) (fun p hp ↦ hS_osc i j p hp)
    refine hnorm.trans ?_
    rw [one_mul]
    calc δ_fr * (‖D2_vh_ev i j‖ + (nnHolderNorm α (ζ_ev : _ → _) : ℝ) *
            ‖(D2_vh_ev i j).toBoundedContinuousFunction‖) +
          ‖a_ev i j‖ * ‖(D2_vh_ev i j).toBoundedContinuousFunction‖
        ≤ δ_fr * (‖v_h‖ + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) *
            (τ ^ ((α : ℝ) / 2) * ‖v_h‖)) + M_a * (τ ^ ((α : ℝ) / 2) * ‖v_h‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (add_le_add (hD2_vh_ev_norm i j)
                (mul_le_mul hζ_ev_semi (hD2_vh_ev_bcf i j) (norm_nonneg _)
                  (NNReal.coe_nonneg _)))
              hδ_nn)
            (mul_le_mul (ha_ev_norm i j) (hD2_vh_ev_bcf i j) (norm_nonneg _) hMa_nn)
      _ = (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
            M_a * τ ^ ((α : ℝ) / 2)) * ‖v_h‖ := by ring
  have h2_norm : ‖term2‖ ≤ (n : ℝ) ^ 2 * M_a * ‖w₀_h‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (norm_mul_le _ _).trans (mul_le_mul (ha_ev_norm i j) (hD2_w0_norm i j)
        (norm_nonneg _) hMa_nn)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]; simp only [sq, mul_assoc]; exact le_rfl
  have h3_norm : ‖term3‖ ≤ (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
        M_a * τ ^ ((α : ℝ) / 2)) * ‖v_h‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_abs_term i j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]; simp only [sq, mul_assoc]; exact le_rfl
  refine ⟨huv_eq, (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hg_ev_norm h2_norm)) h3_norm)⟩

/-- Frozen-coefficient half-space absorption estimate producing a global `ParabolicC2HolderSpace α`
solution on `{y | 0 ≤ y (lastIdx hn)}` with uniform norm bound. -/
public lemma halfSpace_frozen_absorption_estimate (hn : 0 < n)
    {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {lam₁ Lam₁ : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : IsUniformlyParabolicMatrix lam₁ Lam₁ A₀)
    {C_hs : ℝ} (hChs : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix lam₁ Lam₁ A →
        ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {r_out : ℝ} {S₀ : Set (EuclideanSpace ℝ (Fin n))}
    (ζ₀ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1) (hζ_supp : ∀ p, p.val.space ∉ S₀ → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1)
    (a : Fin n → Fin n → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {δ_fr M_a : ℝ} (hδ_nn : 0 ≤ δ_fr) (hMa_nn : 0 ≤ M_a) (ha_norm : ∀ i j, ‖a i j‖ ≤ M_a)
    (ha_osc : ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
      p.val.space ∈ S₀ → 0 ≤ p.val.space (lastIdx hn) → ‖a i j p - A₀ i j‖ ≤ δ_fr)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
        M_a * τ ^ ((α : ℝ) / 2)) ≤ 1 / 2)
    (u_h w₀_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (g_rhs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hu_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, u_h (slabMk y t) = 0)
    (hu_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, u_h (slabMk x t) = 0)
    (hw0_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      w₀_h (slabMk y t) = u_h (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩))
    (hw0_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, w₀_h (slabMk x t) = 0)
    (hw0_dt : timeDerivL w₀_h = 0)
    (hg_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, g_rhs (slabMk x t) = 0)
    (hpde : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        timeDerivL u_h (slabMk y t) -
          ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk y t) *
            spatialSecondFDerivL u_h (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          g_rhs (slabMk y t)) :
    ∃ v_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        u_h (slabMk y t) = v_h (slabMk y t) + w₀_h (slabMk y t)) ∧
      ‖v_h‖ ≤ 2 * C_hs * (‖g_rhs‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖) := by
  obtain ⟨f_even, hf_init, hf_cont⟩ := halfSpace_frozen_rhs_construct hn hτ hA₀
    ζ₀ hζ_le hζ_supp hζ_one a hδ_nn hMa_nn ha_norm ha_osc u_h w₀_h g_rhs
    hu_bdy hu_supp hw0_eq hw0_supp hw0_dt hg_supp hpde
  obtain ⟨v_h, hv_init, hv_bdy, hv_pde, hv_norm⟩ := hsolve hτ hτ1 A₀ hA₀ f_even hf_init
  obtain ⟨huv_eq, hf_norm⟩ := hf_cont v_h hv_init hv_bdy hv_pde
  have hhalf : C_hs * ‖f_even‖ ≤
      C_hs * (‖g_rhs‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖) + (1 / 2 : ℝ) * ‖v_h‖ := by
    calc C_hs * ‖f_even‖
        ≤ C_hs * (‖g_rhs‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖ +
            (n : ℝ) ^ 2 * (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) *
              τ ^ ((α : ℝ) / 2)) + M_a * τ ^ ((α : ℝ) / 2)) * ‖v_h‖) :=
          mul_le_mul_of_nonneg_left hf_norm hChs.le
      _ = C_hs * (‖g_rhs‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖) + (C_hs * (n : ℝ) ^ 2 *
            (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
              M_a * τ ^ ((α : ℝ) / 2))) * ‖v_h‖ := by ring
      _ ≤ C_hs * (‖g_rhs‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖) + (1 / 2 : ℝ) * ‖v_h‖ := by gcongr
  refine ⟨v_h, fun y hy t ↦ ?_, by linarith [hv_norm, hhalf]⟩
  rw [← huv_eq y hy t, ParabolicC2HolderSpace.sub_apply, sub_add_cancel]

end FrozenAbsorption

/-! ### Section 3: Uniform initial-slice `C³` lift and frozen half-space parameters -/

section InitialLiftAndFrozenParams

variable {n : ℕ}

/-- Global `C^∞` regularity of a cutoff tangential difference quotient on `ℝⁿ`. -/
public lemma contDiffAt_smooth_diffQuot_prod' {x₀ : EuclideanSpace ℝ (Fin n)}
    {r_out r_mid r_hi : ℝ} (hr1 : r_out < r_mid) (hr2 : r_mid < r_hi)
    {χ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (hφ_cd : ∀ x ∈ ball x₀ r_hi, ContDiffAt ℝ ∞ φ x)
    (s : Fin n) {h : ℝ} (hh_bd : |h| ≤ r_hi - r_mid) :
    ContDiff ℝ ∞ (fun y ↦ χ y * (h⁻¹ * (φ (y + h • EuclideanSpace.single s 1) - φ y))) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball x₀ r_mid
  · have hy1 : y + h • e_s ∈ ball x₀ r_hi := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖(y + h • e_s) - x₀‖ = ‖(y - x₀) + h • e_s‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖h • e_s‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
        _ < r_hi := by linarith
    exact hχ_cd.contDiffAt.mul (contDiffAt_const.mul
      (((hφ_cd _ hy1).comp y (contDiffAt_id.add contDiffAt_const)).sub
        (hφ_cd y (ball_subset_ball hr2.le hy))))
  · have hopen : IsOpen (closedBall x₀ r_out)ᶜ := isClosed_closedBall.isOpen_compl
    have hev : (fun z ↦ χ z * (h⁻¹ * (φ (z + h • e_s) - φ z))) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds fun hy' ↦
        hy (mem_ball.mpr ((mem_closedBall.mp hy').trans_lt hr1))) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hχ_supp hmem))]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Uniform `ParabolicC2HolderSpace α` (`0 < α ≤ 1`) lift of cutoff spatial difference quotients
for small nonzero shifts `h`. -/
public lemma uniform_constTimeSmoothParabolicC2_diffQuot_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_out r_mid r_hi : ℝ}
    (hr0 : 0 < r_out) (hr1 : r_out < r_mid) (hr2 : r_mid < r_hi)
    {χ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (hφ_cd : ∀ x ∈ ball x₀ r_hi, ContDiffAt ℝ ∞ φ x) (s : Fin n) :
    ∃ C_init ≥ 0, ∀ {h : ℝ}, h ≠ 0 → |h| ≤ (r_hi - r_mid) / 2 →
      ∃ w₀_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        (∀ y (t : Icc (0 : ℝ) τ),
          w₀_h (slabMk y t) = χ y * (h⁻¹ * (φ (y + h • EuclideanSpace.single s 1) - φ y))) ∧
        (∀ x ∉ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ, w₀_h (slabMk x t) = 0) ∧
        timeDerivL w₀_h = 0 ∧ ‖w₀_h‖ ≤ C_init := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let r_mid' : ℝ := (r_mid + r_hi) / 2
  have hr_mid'_lt : r_mid' < r_hi := by dsimp only [r_mid']; linarith
  have hφ_cdOn : ContDiffOn ℝ ∞ φ (ball x₀ r_hi) := fun x hx ↦ (hφ_cd x hx).contDiffWithinAt
  have hK_mid : IsCompact (closedBall x₀ r_mid') := isCompact_closedBall x₀ r_mid'
  have hK_out : IsCompact (closedBall x₀ r_out) := isCompact_closedBall x₀ r_out
  have hφ_bd : ∀ m ≤ 4, ∃ M_m ≥ 0, ∀ z ∈ closedBall x₀ r_mid',
      ‖iteratedFDeriv ℝ m φ z‖ ≤ M_m := fun m _ ↦ by
    have hc_ball : ContinuousOn (iteratedFDeriv ℝ m φ) (ball x₀ r_hi) :=
      (hφ_cdOn.continuousOn_iteratedFDerivWithin (m := m) (by simp)
        isOpen_ball.uniqueDiffOn).congr
        (fun z hz ↦ (iteratedFDerivWithin_of_isOpen m isOpen_ball hz).symm)
    have hc : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ m φ z‖) (closedBall x₀ r_mid') :=
      (hc_ball.mono (closedBall_subset_ball hr_mid'_lt)).norm
    obtain ⟨z₀, -, hz₀⟩ := hK_mid.exists_isMaxOn
      ⟨x₀, mem_closedBall_self (by dsimp only [r_mid']; linarith)⟩ hc
    exact ⟨max 0 ‖iteratedFDeriv ℝ m φ z₀‖, le_max_left _ _, fun z hz ↦
      (hz₀ hz).trans (le_max_right _ _)⟩
  choose M_φ hM_φ_nn hM_φ using hφ_bd
  have hχ_bd : ∀ m ≤ 3, ∃ K_m ≥ 0, ∀ z : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m χ z‖ ≤ K_m := fun m _ ↦ by
    have hc : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ m χ z‖) (closedBall x₀ r_out) :=
      (hχ_cd.continuous_iteratedFDeriv (by simp)).continuousOn.norm
    obtain ⟨z₀, -, hz₀⟩ := hK_out.exists_isMaxOn ⟨x₀, mem_closedBall_self hr0.le⟩ hc
    refine ⟨max 0 ‖iteratedFDeriv ℝ m χ z₀‖, le_max_left _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall x₀ r_out
    · exact (hz₀ hz).trans (le_max_right _ _)
    · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hz)
        fun w hw ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (hχ_supp hmem)
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [iteratedFDeriv_const_of_ne hm0]; simp
  choose K_χ hK_χ_nn hK_χ using hχ_bd
  let M_all : ℝ := max (M_φ 1 (by omega)) (max (M_φ 2 (by omega))
    (max (M_φ 3 (by omega)) (M_φ 4 (by omega))))
  let K_all : ℝ := max (K_χ 0 (by omega)) (max (K_χ 1 (by omega))
    (max (K_χ 2 (by omega)) (K_χ 3 (by omega))))
  have hM_all_nn : 0 ≤ M_all := le_trans (hM_φ_nn 1 (by omega)) (le_max_left _ _)
  have hK_all_nn : 0 ≤ K_all := le_trans (hK_χ_nn 0 (by omega)) (le_max_left _ _)
  let C_m : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m * K_all * M_all
  have hCm_nn : ∀ m, 0 ≤ C_m m := fun m ↦ by dsimp only [C_m]; positivity
  refine ⟨C_m 0 + C_m 1 + C_m 2 + max (2 * C_m 2) (C_m 3), by positivity, fun {h} hh hh_bd ↦ ?_⟩
  let g_fun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ y * (h⁻¹ * (φ (y + h • e_s) - φ y))
  have hg_cd : ContDiff ℝ ∞ g_fun :=
    contDiffAt_smooth_diffQuot_prod' hr1 hr2 hχ_cd hχ_supp hφ_cd s (hh_bd.trans (by linarith))
  have hg_supp : ∀ y ∉ closedBall x₀ r_out, g_fun y = 0 := fun y hy ↦ by
    dsimp only [g_fun]
    rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hy (hχ_supp hmem)), zero_mul]
  have hg_cs : HasCompactSupport g_fun := HasCompactSupport.of_support_subset_isCompact hK_out
    fun y hy ↦ by by_contra hnot; exact hy (hg_supp y hnot)
  have hH_bd : ∀ m ≤ 3, ∀ y ∈ ball x₀ r_mid,
      ‖iteratedFDeriv ℝ m (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) y‖ ≤ M_all := by
    intro m hm y hy
    have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, y + (θ * h) • e_s ∈ closedBall x₀ r_mid' := fun θ hθ ↦ by
      rw [mem_closedBall, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at hy
      calc ‖(y + (θ * h) • e_s) - x₀‖ = ‖(y - x₀) + (θ * h) • e_s‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖(θ * h) • e_s‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + |θ| * |h| := by rw [norm_smul, Real.norm_eq_abs, abs_mul, he_norm, mul_one]
        _ ≤ ‖y - x₀‖ + 1 * ((r_hi - r_mid) / 2) := by
            gcongr; rw [abs_of_nonneg hθ.1]; exact hθ.2
        _ ≤ r_mid + (r_hi - r_mid) / 2 := by linarith
        _ = r_mid' := by dsimp only [r_mid']; ring
    have hmvt : ‖iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y - iteratedFDeriv ℝ m φ y‖ ≤
        M_φ (m + 1) (by omega) * |h| := by
      let ψ : ℝ → (EuclideanSpace ℝ (Fin n) [×m]→L[ℝ] ℝ) :=
        fun θ ↦ iteratedFDeriv ℝ m φ (y + (θ * h) • e_s)
      have hψ_d : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ
          (fderiv ℝ (iteratedFDeriv ℝ m φ) (y + (θ * h) • e_s) (h • e_s)) (Icc 0 1) θ := by
        intro θ hθ
        have hmem_hi : y + (θ * h) • e_s ∈ ball x₀ r_hi :=
          closedBall_subset_ball hr_mid'_lt (hseg θ hθ)
        have hcd_m : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m φ) (y + (θ * h) • e_s) :=
          (hφ_cd _ hmem_hi).iteratedFDeriv_right (m := 1) (by simp)
        have hl : HasDerivAt (fun τ : ℝ ↦ y + (τ * h) • e_s) (h • e_s) θ := by
          simpa using (((hasDerivAt_id θ).mul_const h).smul_const e_s).const_add y
        have hd_m : DifferentiableAt ℝ (iteratedFDeriv ℝ m φ) (y + (θ * h) • e_s) :=
          hcd_m.differentiableAt one_ne_zero
        exact (hd_m.hasFDerivAt.comp_hasDerivAt θ hl).hasDerivWithinAt
      have hψ_bd : ∀ θ ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ (iteratedFDeriv ℝ m φ) (y + (θ * h) • e_s) (h • e_s)‖ ≤
            M_φ (m + 1) (by omega) * |h| := fun θ hθ ↦ by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_fderiv_iteratedFDeriv, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
        exact mul_le_mul_of_nonneg_right (hM_φ (m + 1) (by omega) _ (hseg θ hθ)) (abs_nonneg _)
      have hmvt' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_d hψ_bd
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have heq1 : ψ 1 = iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y := by
        dsimp only [ψ]; rw [one_mul]
        exact (iteratedFDeriv_comp_add_right (f := φ) m (h • e_s) y).symm
      have heq0 : ψ 0 = iteratedFDeriv ℝ m φ y := by simp [ψ]
      simpa [heq1, heq0, Real.norm_eq_abs] using hmvt'
    have hcd_add : ContDiffAt ℝ m (fun z ↦ φ (z + h • e_s)) y := by
      have hmem1 := closedBall_subset_ball hr_mid'_lt (hseg 1 (right_mem_Icc.mpr zero_le_one))
      rw [one_mul] at hmem1
      exact ((hφ_cd _ hmem1).of_le (by simp)).comp y (contDiffAt_id.add contDiffAt_const)
    have hcd_0 : ContDiffAt ℝ m φ y := (hφ_cd y (ball_subset_ball hr2.le hy)).of_le (by simp)
    have heq_ifd : iteratedFDeriv ℝ m (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) y =
        h⁻¹ • (iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y - iteratedFDeriv ℝ m φ y) := by
      have hfn : (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) =
          (fun z ↦ h⁻¹ • (φ (z + h • e_s) - φ z)) := by ext z; simp [smul_eq_mul]
      rw [hfn, iteratedFDeriv_const_smul_apply' (hcd_add.sub hcd_0),
        show (fun z ↦ φ (z + h • e_s) - φ z) = (fun z ↦ φ (z + h • e_s)) - φ from rfl,
        iteratedFDeriv_sub_apply hcd_add hcd_0]
    rw [heq_ifd, norm_smul, Real.norm_eq_abs, abs_inv]
    have hle1 : |h|⁻¹ * ‖iteratedFDeriv ℝ m (fun z ↦ φ (z + h • e_s)) y -
        iteratedFDeriv ℝ m φ y‖ ≤ M_φ (m + 1) (by omega) :=
      (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))).trans_eq
        (by field_simp [abs_ne_zero.mpr hh])
    refine hle1.trans ?_; dsimp only [M_all]
    rcases m with _ | _ | _ | _ | _ <;> first | exact le_max_left _ _ |
      exact le_trans (le_max_left _ _) (le_max_right _ _) |
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) | omega
  have hg_bd : ∀ m ≤ 3, ∀ y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m g_fun y‖ ≤ C_m m := fun m hm y ↦ by
    by_cases hy : y ∈ ball x₀ r_mid
    · have hH_cd : ContDiffOn ℝ m (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z)) (ball x₀ r_mid) := by
        intro z hz
        have hmem1 : z + h • e_s ∈ ball x₀ r_hi := by
          rw [mem_ball, dist_eq_norm] at hz ⊢
          calc ‖(z + h • e_s) - x₀‖ = ‖(z - x₀) + h • e_s‖ := by congr 1; abel
            _ ≤ ‖z - x₀‖ + ‖h • e_s‖ := norm_add_le _ _
            _ ≤ r_mid + (r_hi - r_mid) / 2 := by
                rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]; linarith
            _ < r_hi := by linarith [hr2]
        have hcd1 : ContDiffAt ℝ m (fun w' ↦ φ (w' + h • e_s)) z :=
          ((hφ_cd _ hmem1).of_le (WithTop.coe_le_coe.mpr le_top)).comp z
            (contDiffAt_id.add contDiffAt_const)
        exact (contDiffAt_const.mul (hcd1.sub
          ((hφ_cd z (ball_subset_ball hr2.le hz)).of_le
            (WithTop.coe_le_coe.mpr le_top)))).contDiffWithinAt
      have hmul := norm_iteratedFDerivWithin_mul_le
        (hχ_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hH_cd
        isOpen_ball.uniqueDiffOn hy (le_refl (m : ℕ∞ω))
      rw [(iteratedFDerivWithin_of_isOpen m isOpen_ball hy).symm]
      refine hmul.trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i χ (ball x₀ r_mid) y‖ *
              ‖iteratedFDerivWithin ℝ (m - i) (fun z ↦ h⁻¹ * (φ (z + h • e_s) - φ z))
                (ball x₀ r_mid) y‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * K_all * M_all := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy,
              iteratedFDerivWithin_of_isOpen (m - i) isOpen_ball hy]
            have hKi : ‖iteratedFDeriv ℝ i χ y‖ ≤ K_all := by
              refine (hK_χ i (by omega) y).trans ?_; dsimp only [K_all]
              rcases i with _ | _ | _ | _ | _ <;> first | exact le_max_left _ _ |
                exact le_trans (le_max_left _ _) (le_max_right _ _) |
                exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |
                exact le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_max_right _ _)) | omega
            exact mul_le_mul (mul_le_mul_of_nonneg_left hKi (by positivity))
              (hH_bd (m - i) (by omega) y hy) (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (K_all * M_all) := by
            simp only [mul_assoc, ← Finset.sum_mul]
        _ = (2 : ℝ) ^ m * K_all * M_all := by
            rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    · have hopen : IsOpen (closedBall x₀ r_out)ᶜ := isClosed_closedBall.isOpen_compl
      have hev : g_fun =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        (hopen.mem_nhds fun hy' ↦ hy (mem_ball.mpr ((mem_closedBall.mp hy').trans_lt hr1)))
        fun z hz ↦ hg_supp z hz
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      by_cases hm0 : m = 0
      · subst hm0; simp [hCm_nn]
      · rw [iteratedFDeriv_const_of_ne hm0]; simp [hCm_nn]
  obtain ⟨η, hη_cd, _, hη_one, hη_cs, _⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hgη_cd : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ g_fun z.1 * η z.2) :=
    ((hg_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_snd)).of_le (by simp)
  obtain ⟨_, _, hw₀_ex⟩ := exists_norm_le_comp_coords (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    hα1 hgη_cd
    (HasCompactSupport.of_support_subset_isCompact (hg_cs.isCompact.prod hη_cs.isCompact)
      fun z hz ↦ by
        rw [mem_support, ne_eq, mul_eq_zero, not_or] at hz
        exact ⟨subset_tsupport g_fun hz.1, subset_tsupport η hz.2⟩)
  obtain ⟨w₀_h, hw₀_eq'⟩ :
      ∃ w₀_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ∀ p, valueL w₀_h p = g_fun (p.val.space - 0) * η (p.val.time - 0) :=
    let ⟨g, hg, _⟩ := hw₀_ex (0, 0) 0 τ hτ; ⟨g, hg⟩
  have hw₀_val : ∀ p, w₀_h p = g_fun p.val.space := fun p ↦ by
    rw [← valueL_apply, hw₀_eq' p]
    simp only [sub_zero, ← coe_slabTime,
      show η (slabTime p).val = 1 from interior_subset (hη_one (slabTime p).property), mul_one]
  have hw₀_dx : ∀ p, spatialFDerivL w₀_h p = fderiv ℝ g_fun p.val.space := fun p ↦ by
    have hfd := (w₀_h.hasSpatialFDerivAt (slabTime p) p.val.space).fderiv
    rw [show (fun y ↦ w₀_h (slabMk y (slabTime p))) = g_fun from
      funext fun y ↦ by rw [hw₀_val, space_slabMk], slabMk_space_slabTime] at hfd
    exact hfd.symm
  have hw₀_dxx : ∀ p, spatialSecondFDerivL w₀_h p = fderiv ℝ (fderiv ℝ g_fun) p.val.space :=
    fun p ↦ by
      have hfd := (w₀_h.hasSpatialSecondFDerivAt (slabTime p) p.val.space).fderiv
      rw [show (fun y ↦ spatialFDerivL w₀_h (slabMk y (slabTime p))) = fderiv ℝ g_fun from
        funext fun y ↦ by rw [hw₀_dx, space_slabMk], slabMk_space_slabTime] at hfd
      exact hfd.symm
  have hw₀_dt : timeDerivL w₀_h = 0 := by
    ext p
    have hd1 := w₀_h.hasTimeDerivWithinAt p.val.space (slabTime p)
    rw [show timeExtension hτ.le (⇑(valueL w₀_h)) p.val.space = fun _ ↦ g_fun p.val.space from
      funext fun t ↦ by simp [timeExtension_def, hw₀_val], slabMk_space_slabTime] at hd1
    simpa using UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hτ _ (slabTime p).property) hd1
      (hasDerivWithinAt_const _ _ _)
  have h0_bd : ∀ y, |g_fun y| ≤ C_m 0 := fun y ↦ by
    simpa [iteratedFDeriv_zero_apply] using hg_bd 0 (by omega) y
  have h1_bd : ∀ y, ‖fderiv ℝ g_fun y‖ ≤ C_m 1 := fun y ↦ by
    simpa [norm_iteratedFDeriv_one] using hg_bd 1 (by omega) y
  have h2_bd : ∀ y, ‖fderiv ℝ (fderiv ℝ g_fun) y‖ ≤ C_m 2 := fun y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (hCm_nn 2) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h2 : fderiv ℝ (fderiv ℝ g_fun) y v w = iteratedFDeriv ℝ 2 g_fun y ![v, w] := by
      simpa using (_root_.iteratedFDeriv_two_apply g_fun y ![v, w]).symm
    rw [h2]
    calc ‖iteratedFDeriv ℝ 2 g_fun y ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 g_fun y‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C_m 2 * (‖v‖ * ‖w‖) :=
          mul_le_mul (hg_bd 2 (by omega) y) (by simp [Fin.prod_univ_two]) (by positivity) (hCm_nn 2)
      _ = C_m 2 * ‖v‖ * ‖w‖ := by ring
  have h3_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ g_fun) y₁ - fderiv ℝ (fderiv ℝ g_fun) y₂‖ ≤
        C_m 3 * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have hifd2 : ‖iteratedFDeriv ℝ 2 g_fun y₁ - iteratedFDeriv ℝ 2 g_fun y₂‖ ≤
        C_m 3 * ‖y₁ - y₂‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((hg_cd.differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))) z))
        (fun z _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hg_bd 3 (by omega) z)
        (mem_univ y₂) (mem_univ y₁)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hsub : (fderiv ℝ (fderiv ℝ g_fun) y₁ - fderiv ℝ (fderiv ℝ g_fun) y₂) v w =
        (iteratedFDeriv ℝ 2 g_fun y₁ - iteratedFDeriv ℝ 2 g_fun y₂) ![v, w] := by
      change fderiv ℝ (fderiv ℝ g_fun) y₁ v w - fderiv ℝ (fderiv ℝ g_fun) y₂ v w =
        iteratedFDeriv ℝ 2 g_fun y₁ ![v, w] - iteratedFDeriv ℝ 2 g_fun y₂ ![v, w]
      simp [_root_.iteratedFDeriv_two_apply]
    rw [hsub]
    calc ‖(iteratedFDeriv ℝ 2 g_fun y₁ - iteratedFDeriv ℝ 2 g_fun y₂) ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 g_fun y₁ - iteratedFDeriv ℝ 2 g_fun y₂‖ *
            ∏ i : Fin 2, ‖![v, w] i‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (C_m 3 * ‖y₁ - y₂‖) * (‖v‖ * ‖w‖) :=
          mul_le_mul hifd2 (by simp [Fin.prod_univ_two]) (by positivity) (by positivity)
      _ = C_m 3 * ‖y₁ - y₂‖ * ‖v‖ * ‖w‖ := by ring
  refine ⟨w₀_h, fun y t ↦ by simpa [g_fun, e_s] using hw₀_val (slabMk y t),
    fun x hx t ↦ by rw [hw₀_val (slabMk x t), space_slabMk]; exact hg_supp x hx, hw₀_dt, ?_⟩
  · rw [ParabolicC2HolderSpace.norm_eq, hw₀_dt, norm_zero, add_zero]
    have hv : ‖valueL w₀_h‖ ≤ C_m 0 := (BoundedContinuousFunction.norm_le (hCm_nn 0)).mpr fun p ↦ by
      change |(valueL w₀_h) p| ≤ C_m 0; rw [valueL_apply, hw₀_val p]; exact h0_bd p.val.space
    have hfx : ‖spatialFDerivL w₀_h‖ ≤ C_m 1 :=
      (BoundedContinuousFunction.norm_le (hCm_nn 1)).mpr fun p ↦ by
        change ‖spatialFDerivL w₀_h p‖ ≤ C_m 1; rw [hw₀_dx p]; exact h1_bd p.val.space
    have hxx : ‖spatialSecondFDerivL w₀_h‖ ≤ C_m 2 + max (2 * C_m 2) (C_m 3) := by
      let H₂ : ℝ≥0 := ⟨max (2 * C_m 2) (C_m 3), by positivity⟩
      rw [← show (H₂ : ℝ) = max (2 * C_m 2) (C_m 3) from rfl]
      refine HolderSpace.norm_le_of_norm_le_of_holderWith (hCm_nn 2) (fun p ↦ ?_) fun p₁ p₂ ↦ ?_
      · change ‖spatialSecondFDerivL w₀_h p‖ ≤ C_m 2; rw [hw₀_dxx p]; exact h2_bd p.val.space
      · rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_; rw [dist_eq_norm]
        change ‖spatialSecondFDerivL w₀_h p₁ - spatialSecondFDerivL w₀_h p₂‖ ≤
          (H₂ : ℝ) * (dist p₁ p₂) ^ (α : ℝ)
        rw [hw₀_dxx p₁, hw₀_dxx p₂, dist_slab_eq_parabolicDist, parabolicDist_def]
        have hdist : ‖p₁.val.space - p₂.val.space‖ ≤
            dist p₁.val.space p₂.val.space + Real.sqrt |p₁.val.time - p₂.val.time| := by
          rw [dist_eq_norm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        by_cases hle : ‖p₁.val.space - p₂.val.space‖ ≤ 1
        · have hrpow : ‖p₁.val.space - p₂.val.space‖ ≤ ‖p₁.val.space - p₂.val.space‖ ^ (α : ℝ) := by
            by_cases h0' : ‖p₁.val.space - p₂.val.space‖ = 0
            · rw [h0', Real.zero_rpow (NNReal.coe_pos.mpr hα).ne']
            · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
                (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0')) hle (NNReal.coe_le_coe.mpr hα1))
          calc ‖fderiv ℝ (fderiv ℝ g_fun) p₁.val.space - fderiv ℝ (fderiv ℝ g_fun) p₂.val.space‖
              ≤ C_m 3 * ‖p₁.val.space - p₂.val.space‖ := h3_lip p₁.val.space p₂.val.space
            _ ≤ (H₂ : ℝ) *
                  (dist p₁.val.space p₂.val.space + Real.sqrt |p₁.val.time - p₂.val.time|) ^
                    (α : ℝ) := mul_le_mul (le_max_right (2 * C_m 2) (C_m 3))
                (hrpow.trans (Real.rpow_le_rpow (norm_nonneg _) hdist (NNReal.coe_nonneg α)))
                (norm_nonneg _) H₂.val_nonneg
        · push Not at hle
          have htri : ‖fderiv ℝ (fderiv ℝ g_fun) p₁.val.space -
              fderiv ℝ (fderiv ℝ g_fun) p₂.val.space‖ ≤ 2 * C_m 2 :=
            (norm_sub_le (fderiv ℝ (fderiv ℝ g_fun) p₁.val.space)
              (fderiv ℝ (fderiv ℝ g_fun) p₂.val.space)).trans
              ((add_le_add (h2_bd p₁.val.space) (h2_bd p₂.val.space)).trans_eq (two_mul _).symm)
          have h1le : 1 ≤ (dist p₁.val.space p₂.val.space + Real.sqrt |p₁.val.time - p₂.val.time|) ^
              (α : ℝ) := Real.one_le_rpow (hle.le.trans hdist) (NNReal.coe_nonneg α)
          exact (htri.trans_eq (mul_one _).symm).trans (mul_le_mul
            (le_max_left (2 * C_m 2) (C_m 3)) h1le zero_le_one H₂.val_nonneg)
    exact (add_le_add (add_le_add hv hfx) hxx).trans_eq (by ring)

/-- Chooses uniform half-space frozen-absorption parameters `(r_bdy, τ_bdy, δ_fr, K_ζ, χ_ζ)`
depending only on `(n, α, τ₀, r_max, C_hs, M_a)` (`0 < α ≤ 1`) so that for every `0 < τ ≤ τ_bdy`
and every diffusion family `a` in `HolderSpace α` with `‖a i j‖ ≤ M_a`, both the oscillation bound
on `closedBall 0 (2 * r_bdy)` and the small-time freezing absorption threshold `hsmall ≤ 1 / 2`
hold simultaneously. -/
public theorem exists_halfSpace_frozen_params
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {τ₀ r_max C_hs M_a : ℝ} (hτ₀ : 0 < τ₀) (hr_max : 0 < r_max) (hChs : 0 < C_hs)
    (hMa : 0 ≤ M_a) :
    ∃ (r_bdy τ_bdy δ_fr K_ζ : ℝ) (χ_ζ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < r_bdy ∧ 4 * r_bdy ≤ r_max ∧ 0 < τ_bdy ∧ τ_bdy ≤ min τ₀ 1 ∧
      0 < δ_fr ∧ 0 ≤ K_ζ ∧
      ContDiff ℝ ∞ χ_ζ ∧ HasCompactSupport χ_ζ ∧
      tsupport χ_ζ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) ∧
      (∀ x, χ_ζ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy, χ_ζ x = 1) ∧
      (∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ_bdy →
        ∃ ζ₀ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          (∀ p, ζ₀ p = χ_ζ p.val.space) ∧
          (∀ p, ‖ζ₀ p‖ ≤ 1) ∧
          (∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0) ∧
          (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy, ∀ t : Icc (0 : ℝ) τ,
            ζ₀ (slabMk x t) = 1) ∧
          (nnHolderNorm α (ζ₀ : _ → _) : ℝ) ≤ K_ζ ∧
          C_hs * (n : ℝ) ^ 2 *
            (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
              M_a * τ ^ ((α : ℝ) / 2)) ≤ 1 / 2 ∧
          (∀ (a : Fin n → Fin n → HolderSpace α
              (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
            (∀ i j, ‖a i j‖ ≤ M_a) →
            ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
              p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
              ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩)‖ ≤ δ_fr)) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hα_le1 : (α : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα1
  let δ_fr : ℝ := 1 / (8 * C_hs * ((n : ℝ) ^ 2 + 1))
  have hδ_pos : 0 < δ_fr := by positivity
  let r_bdy : ℝ := min (r_max / 4) ((δ_fr / (M_a + 1)) ^ (1 / (α : ℝ)) / 3)
  have hr_pos : 0 < r_bdy := lt_min (by positivity) (by positivity)
  have hr_max_le : 4 * r_bdy ≤ r_max := by
    linarith [min_le_left (r_max / 4) ((δ_fr / (M_a + 1)) ^ (1 / (α : ℝ)) / 3)]
  have hr_del_le : r_bdy ≤ (δ_fr / (M_a + 1)) ^ (1 / (α : ℝ)) / 3 := min_le_right _ _
  obtain ⟨χ_ζ, hχ_cd, hχ_cs, hχ_supp, hχ_01, hχ_1, -⟩ := exists_smooth_radial_cutoff
    (0 : EuclideanSpace ℝ (Fin n)) hr_pos.le (by linarith : r_bdy < 2 * r_bdy)
  have hK_out : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy)) :=
    isCompact_closedBall 0 (2 * r_bdy)
  obtain ⟨z₀, -, hz₀⟩ := hK_out.exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩
    ((hχ_cd.fderiv_right (m := ∞) (by simp)).continuous.continuousOn.norm)
  let L_ζ : ℝ := max 0 ‖fderiv ℝ χ_ζ z₀‖
  have hL_nn : 0 ≤ L_ζ := le_max_left _ _
  have hχ_fd : ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ χ_ζ x‖ ≤ L_ζ := fun x ↦ by
    by_cases hx : x ∈ closedBall 0 (2 * r_bdy)
    · exact (hz₀ hx).trans (le_max_right _ _)
    · have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy))ᶜ :=
        isClosed_closedBall.isOpen_compl
      have hev : χ_ζ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hopen.mem_nhds hx)
        fun w hw ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (hχ_supp hmem)
      rw [hev.fderiv_eq, fderiv_const_apply]; simpa using hL_nn
  have hχ_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |χ_ζ x - χ_ζ y| ≤ L_ζ * ‖x - y‖ := fun x y ↦ by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hχ_cd.differentiable (by simp) z) (fun z _ ↦ hχ_fd z) (mem_univ y) (mem_univ x)
  let K_ζ : ℝ := max 2 L_ζ
  let c_t : ℝ := 4 * C_hs * ((n : ℝ) ^ 2 + 1) * (M_a + 1); have hct_pos : 0 < c_t := by positivity
  let τ_bdy : ℝ := min (min τ₀ 1)
    (min (r_bdy ^ 2) (min ((1 / (K_ζ + 1)) ^ (2 / (α : ℝ))) ((1 / c_t) ^ (2 / (α : ℝ)))))
  have hτ_bdy_pos : 0 < τ_bdy := lt_min (lt_min hτ₀ zero_lt_one)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨r_bdy, τ_bdy, δ_fr, K_ζ, χ_ζ, hr_pos, hr_max_le, hτ_bdy_pos, min_le_left _ _,
    hδ_pos, by positivity, hχ_cd, hχ_cs, hχ_supp, hχ_01, hχ_1, fun {τ} hτ hτ_le ↦ ?_⟩
  have hτ_r2 : τ ≤ r_bdy ^ 2 := hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_K : τ ≤ (1 / (K_ζ + 1)) ^ (2 / (α : ℝ)) :=
    hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_c : τ ≤ (1 / c_t) ^ (2 / (α : ℝ)) :=
    hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrpow_half : ∀ {a : ℝ}, 0 < a →
      ((1 / a) ^ (2 / (α : ℝ))) ^ ((α : ℝ) / 2) = 1 / a := fun {a} ha ↦ by
    rw [← Real.rpow_mul (by positivity),
      show (2 / (α : ℝ)) * ((α : ℝ) / 2) = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
  have hτ_K_le : K_ζ * τ ^ ((α : ℝ) / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow hτ.le hτ_K (by positivity)).trans_eq (hrpow_half (by positivity)))
      (by positivity)).trans (by
      rw [← mul_div_assoc, mul_one]; exact (div_le_one (by positivity)).mpr (by linarith))
  have hτ_M_le : C_hs * (n : ℝ) ^ 2 * (M_a * τ ^ ((α : ℝ) / 2)) ≤ 1 / 4 := by
    have hM_le : C_hs * (n : ℝ) ^ 2 * M_a ≤ c_t / 4 := by dsimp only [c_t]; nlinarith [hChs]
    calc C_hs * (n : ℝ) ^ 2 * (M_a * τ ^ ((α : ℝ) / 2))
        = (C_hs * (n : ℝ) ^ 2 * M_a) * τ ^ ((α : ℝ) / 2) := by ring
      _ ≤ (c_t / 4) * (1 / c_t) := by
          gcongr
          exact (Real.rpow_le_rpow hτ.le hτ_c (by positivity)).trans_eq (hrpow_half hct_pos)
      _ = 1 / 4 := by field_simp [hct_pos.ne']
  let K_ζ_nn : ℝ≥0 := ⟨K_ζ, by positivity⟩
  have hhold : HolderWith K_ζ_nn α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ χ_ζ p.val.space) := fun p₁ p₂ ↦ by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (K_ζ_nn : ℝ) = K_ζ from rfl, Real.dist_eq]
    by_cases h1 : dist p₁ p₂ ≤ 1
    · have hdx : ‖p₁.val.space - p₂.val.space‖ ≤ dist p₁ p₂ := by
        rw [dist_slab_eq_parabolicDist, parabolicDist_def,
          ← dist_eq_norm p₁.val.space p₂.val.space]
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have hrpow : dist p₁ p₂ ≤ dist p₁ p₂ ^ (α : ℝ) :=
        (Real.rpow_one (dist p₁ p₂)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1 hα_pos.le hα_le1)
      calc |χ_ζ p₁.val.space - χ_ζ p₂.val.space|
          ≤ L_ζ * ‖p₁.val.space - p₂.val.space‖ := hχ_lip p₁.val.space p₂.val.space
        _ ≤ K_ζ * dist p₁ p₂ := mul_le_mul (le_max_right _ _) hdx (norm_nonneg _) (by positivity)
        _ ≤ K_ζ * dist p₁ p₂ ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow (by positivity)
    · push Not at h1
      have htri : |χ_ζ p₁.val.space - χ_ζ p₂.val.space| ≤ 2 := by
        have hp₁ := hχ_01 p₁.val.space; have hp₂ := hχ_01 p₂.val.space
        rw [abs_le]; constructor <;> linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
      exact (htri.trans_eq (mul_one _).symm).trans
        (mul_le_mul (le_max_left _ _) (Real.one_le_rpow h1.le hα_pos.le)
          zero_le_one (by positivity))
  let bcf : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ χ_ζ p.val.space)
      (hχ_cd.continuous.comp lipschitzWith_slabSpace.continuous) 1 fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ_01 _).1]; exact (hχ_01 _).2
  let ζ₀ := HolderSpace.ofBoundedContinuousFunction bcf hhold.memHolder
  have hζ_val : ∀ p, ζ₀ p = χ_ζ p.val.space := fun p ↦
    (HolderSpace.ofBoundedContinuousFunction_apply bcf hhold.memHolder p).trans rfl
  have hζ_nn : (nnHolderNorm α (ζ₀ : _ → _) : ℝ) ≤ K_ζ := by
    rw [show (ζ₀ : _ → _) = fun p ↦ χ_ζ p.val.space from funext hζ_val]
    exact_mod_cast hhold.nnholderNorm_le
  refine ⟨ζ₀, hζ_val, fun p ↦ ?_, fun p hp ↦ ?_, fun x hx t ↦ ?_, hζ_nn, ?_,
    fun a ha_norm i j p hp ↦ ?_⟩
  · rw [hζ_val p, Real.norm_eq_abs, abs_of_nonneg (hχ_01 _).1]; exact (hχ_01 _).2
  · rw [hζ_val p]; exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (hχ_supp hmem)
  · rw [hζ_val (slabMk x t), space_slabMk]; exact hχ_1 x hx
  · have h1 : C_hs * (n : ℝ) ^ 2 *
        (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2))) ≤ 1 / 4 := by
      have hK_tau : (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hζ_nn (Real.rpow_nonneg hτ.le _)).trans hτ_K_le
      have h2d : δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) ≤
          2 * δ_fr := by nlinarith [hδ_pos]
      have hch : C_hs * (n : ℝ) ^ 2 * (2 * δ_fr) ≤ 1 / 4 := by
        rw [show C_hs * (n : ℝ) ^ 2 * (2 * δ_fr) =
            (2 * C_hs * (n : ℝ) ^ 2) / (8 * C_hs * ((n : ℝ) ^ 2 + 1)) by dsimp only [δ_fr]; ring,
          div_le_iff₀ (by positivity)]
        nlinarith [hChs]
      exact (mul_le_mul_of_nonneg_left h2d (by positivity)).trans hch
    linarith [hτ_M_le]
  · let p₀ : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ := slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩
    have hsub := holderSpace_norm_sub_le (a i j) p p₀
    have hdist : dist p p₀ ≤ 3 * r_bdy := by
      rw [dist_slab_eq_parabolicDist, parabolicDist_def]
      simp only [p₀, space_slabMk, time_slabMk, sub_zero]
      have hx_le : ‖p.val.space‖ ≤ 2 * r_bdy := by simpa [mem_closedBall, dist_zero_right] using hp
      have ht_le : Real.sqrt |p.val.time| ≤ r_bdy := by
        rw [← coe_slabTime p, abs_of_nonneg (slabTime p).property.1]
        exact (Real.sqrt_le_sqrt ((slabTime p).property.2.trans hτ_r2)).trans_eq
          (Real.sqrt_sq hr_pos.le)
      linarith
    have hrpow : dist p p₀ ^ (α : ℝ) ≤ δ_fr / (M_a + 1) := by
      have h2 : 3 * r_bdy ≤ (δ_fr / (M_a + 1)) ^ (1 / (α : ℝ)) := by linarith [hr_del_le]
      calc dist p p₀ ^ (α : ℝ)
          ≤ ((δ_fr / (M_a + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_le_rpow dist_nonneg (hdist.trans h2) hα_pos.le
        _ = δ_fr / (M_a + 1) := by
            rw [← Real.rpow_mul (by positivity),
              show (1 / (α : ℝ)) * (α : ℝ) = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
    calc ‖a i j p - a i j p₀‖ ≤ ‖a i j‖ * dist p p₀ ^ (α : ℝ) := hsub
      _ ≤ M_a * (δ_fr / (M_a + 1)) := mul_le_mul (ha_norm i j) hrpow
          (Real.rpow_nonneg dist_nonneg _) hMa
      _ ≤ δ_fr := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hδ_pos]

end InitialLiftAndFrozenParams
end PaperLib.Analysis.PDE
