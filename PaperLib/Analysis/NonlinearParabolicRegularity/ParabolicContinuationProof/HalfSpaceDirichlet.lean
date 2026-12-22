module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HalfSpaceExtension

import PaperLib.Analysis.NonlinearParabolicRegularity.OddReflection
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
import TauCeti.Analysis.PDE.Parabolic.Holder.CompSpatial
import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Basic
import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Sharpness
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Constant-Coefficient Half-Space Dirichlet Parabolic Solver and Small-Time Interpolation

Constructs a uniform-norm global `ParabolicC2HolderSpace` solution to the constant-coefficient
homogeneous initial-Dirichlet parabolic problem on the closed half-space
`{y | 0 ≤ y_{n-1}} × [0, τ]` (`0 < τ ≤ 1`, any `n ≥ 1`), together with small-time lower-order
parabolic Hölder interpolation bounds for zero-initial solutions and concrete witnesses in Lean with
standard axioms.

## Main declarations

* `TauCeti.PDE.exists_halfSpace_dirichlet_const`
* `TauCeti.PDE.norm_valueHolderL_add_spatialFDerivHolderL_le_rpow_of_zero_init`
* `TauCeti.PDE.exists_halfSpace_dirichlet_oneDim_heat_witness`
* `TauCeti.PDE.exists_halfSpace_dirichlet_twoDim_diag_witness`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 3: Constant-coefficient half-space Dirichlet solver -/

section HalfSpaceDirichletSolver

private lemma halfSpace_dirichlet_unit_blockDiag (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam lam_B Lam_B : ℝ} (hlam : 0 < lam) (hlamB : 0 < lam_B) (hLamB_nn : 0 ≤ Lam_B) :
    ∃ C_unit > 0, ∀ (B : Matrix (Fin n) (Fin n) ℝ),
      (∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0) →
      (∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0) →
      lam ≤ B (lastIdx hn) (lastIdx hn) →
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2) →
      (∀ p q, |B p q| ≤ Lam_B) →
      ∀ (f_B : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ),
        (∀ y, y (lastIdx hn) = 0 → f_B (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0) →
        ∃ v₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
          (∀ y, v₁ (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0) ∧
          (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, v₁ (slabMk y t) = 0) ∧
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) 1,
            timeDerivL v₁ (slabMk y t) -
              ∑ p, ∑ q, B p q *
                spatialSecondFDerivL v₁ (slabMk y t)
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
              f_B (slabMk y t)) ∧
          ‖v₁‖ ≤ C_unit * ‖f_B‖ := by
  obtain ⟨C_corr, hCcorr_pos, hcorr⟩ := exists_halfSpace_correction (n := n) hn hα hα1
  obtain ⟨C_par, hCpar_pos, hpar⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le (ι := Fin n) hα hα1 hlamB Lam_B
      hLamB_nn zero_le_one
  have hWext_pos : 0 < seeley2Factor α := seeley2Factor_pos α
  let C₁ : ℝ := seeley2Factor α * C_corr * (2 / lam)
  let C_opB : ℝ := 1 + (n : ℝ) ^ 2 * Lam_B
  let C₂ : ℝ := 3 * C_par * (1 + C_opB * C₁)
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro B hB_off_r hB_off_l hBll_ge hB_ellip hB_entry f_B hf0
  have hBll_pos : 0 < B (lastIdx hn) (lastIdx hn) := hlam.trans_le hBll_ge
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    -(1 / B (lastIdx hn) (lastIdx hn)) * f_B (slabMk y (projIcc 0 1 zero_le_one (t + 1)))
  have hg_init : ∀ y, y (lastIdx hn) = 0 → g y (-1) = 0 := fun y hy ↦ by
    have hp0 : projIcc (0 : ℝ) 1 zero_le_one ((-1 : ℝ) + 1) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
    simp only [g, hp0, hf0 y hy, mul_zero]
  have hg_bd : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, |g y t| ≤ ‖f_B‖ / lam := by
    intro y _ t _; dsimp only [g]
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hBll_pos), one_div_mul_eq_div]
    exact div_le_div₀ (norm_nonneg f_B)
      (by simpa [Real.norm_eq_abs] using f_B.norm_apply_le _) hlam hBll_ge
  have hg_h : ∀ y₁, y₁ (lastIdx hn) = 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, y₂ (lastIdx hn) = 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        |g y₁ t₁ - g y₂ t₂| ≤ (‖f_B‖ / lam) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ _ t₁ ht₁ y₂ _ t₂ ht₂
    have ht1' : t₁ + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have ht2' : t₂ + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have hsub : |g y₁ t₁ - g y₂ t₂| =
        |f_B (slabMk y₁ (projIcc 0 1 zero_le_one (t₁ + 1))) -
          f_B (slabMk y₂ (projIcc 0 1 zero_le_one (t₂ + 1)))| / B (lastIdx hn) (lastIdx hn) := by
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hBll_pos), one_div_mul_eq_div]
    rw [hsub]
    have hfh := holderSpace_norm_sub_le f_B
      (slabMk y₁ (projIcc 0 1 zero_le_one (t₁ + 1))) (slabMk y₂ (projIcc 0 1 zero_le_one (t₂ + 1)))
    rw [Real.norm_eq_abs, dist_slab_eq_parabolicDist, space_slabMk, space_slabMk,
      time_slabMk, time_slabMk] at hfh
    have hd_eq : parabolicDist (y₁, (projIcc (0 : ℝ) 1 zero_le_one (t₁ + 1) : ℝ))
        (y₂, (projIcc (0 : ℝ) 1 zero_le_one (t₂ + 1) : ℝ)) = parabolicDist (y₁, t₁) (y₂, t₂) := by
      rw [projIcc_of_mem zero_le_one ht1', projIcc_of_mem zero_le_one ht2',
        parabolicDist_def, parabolicDist_def, add_sub_add_right_eq_sub]
    rw [hd_eq] at hfh
    exact (div_le_div₀ (mul_nonneg (norm_nonneg f_B)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)) hfh hlam hBll_ge).trans_eq (by ring)
  have hlast_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
    Fin.ext (lastIdx_val hn).symm
  obtain ⟨W, DW, D2W, dtW, hW_init, hW_bdy, hDW_fd, hD2W_fd, hdtW_fd, hW_sup, hW_h⟩ :=
    hcorr (g := g) (M_g := ‖f_B‖ / lam) (H_g := ‖f_B‖ / lam) (by positivity) (by positivity)
      (by simpa only [← hlast_eq] using hg_init) (by simpa only [← hlast_eq] using hg_bd)
      (by simpa only [← hlast_eq] using hg_h)
  simp only [hlast_eq] at hW_init hW_bdy hDW_fd hD2W_fd hdtW_fd hW_sup hW_h
  obtain ⟨W_neg, hWneg_init, hWneg_pos, hWneg_norm⟩ :=
    seeley2_correction_to_slab hn hα (by positivity) hW_init
      (fun y hy t ht ↦ let h := hW_bdy y hy.ge hy t ht; ⟨h.1, h.2.1, h.2.2.1⟩)
      hDW_fd hD2W_fd hdtW_fd hW_sup hW_h
  let W_glob : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one :=
    ParabolicC2HolderSpace.timeShiftLIE (-1 : ℝ) (by norm_num) (by norm_num) zero_lt_one W_neg
  have hWglob_norm : ‖W_glob‖ ≤ C₁ * ‖f_B‖ := by
    rw [show ‖W_glob‖ = ‖W_neg‖ from
      (ParabolicC2HolderSpace.timeShiftLIE (-1 : ℝ) (by norm_num) (by norm_num)
        zero_lt_one).norm_map W_neg]
    exact hWneg_norm.trans_eq (by dsimp only [C₁]; ring)
  have hWglob_init : ∀ y, W_glob (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := fun y ↦ by
    dsimp only [W_glob]; rw [timeShiftLIE_apply, slabTimeShift_slabMk]; simpa using hWneg_init y
  have hWglob_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1,
      W_glob (slabMk y t) = 0 := fun y hy t ↦ by
    dsimp only [W_glob]; rw [timeShiftLIE_apply, slabTimeShift_slabMk, (hWneg_pos y hy.ge _).1]
    exact (hW_bdy y hy.ge hy (t.val +
        -1) ⟨by linarith [t.property.1], by linarith [t.property.2]⟩).1
  let B_h : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    fun i j ↦ HolderSpace.const (B i j)
  let h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    f_B - euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob
  have hh_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, h (slabMk y t) = 0 := by
    intro y hy t; dsimp only [h]; rw [HolderSpace.sub_apply, euclideanParabolicOperatorL_apply]
    simp only [B_h, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    let t' : Icc (-1 : ℝ) 0 :=
        ⟨t.val + -1, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
    have hdt0 : timeDerivL W_glob (slabMk y t) = 0 := by
      dsimp only [W_glob]
      rw [timeDerivL_timeShiftLIE, HolderSpace.slabTimeShiftLIE_apply, slabTimeShift_slabMk]
      change timeDerivL W_neg (slabMk y t') = 0
      rw [(hWneg_pos y hy.ge t').2.2]; exact (hW_bdy y hy.ge hy t'.val t'.property).2.2.1
    have hD2 : ∀ i j : Fin n,
        spatialSecondFDerivL W_glob (slabMk y t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
        if i = lastIdx hn ∧ j = lastIdx hn then g y t'.val else 0 := fun i j ↦ by
      dsimp only [W_glob]
      rw [spatialSecondFDerivL_timeShiftLIE, HolderSpace.slabTimeShiftLIE_apply,
        slabTimeShift_slabMk]
      change spatialSecondFDerivL W_neg (slabMk y t') _ _ = _
      rw [(hWneg_pos y hy.ge t').2.1]; exact (hW_bdy y hy.ge hy t'.val t'.property).2.2.2 i j
    simp_rw [hD2]; rw [hdt0, zero_sub, sub_neg_eq_add]
    have hsum_ll : ∑ i : Fin n, ∑ j : Fin n,
        B i j * (if i = lastIdx hn ∧ j = lastIdx hn then g y t'.val else 0) =
        B (lastIdx hn) (lastIdx hn) * g y t'.val := by
      rw [Finset.sum_eq_single (lastIdx hn)
        (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single (lastIdx hn) (fun j _ hj ↦ by simp [hj])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hpt : projIcc (0 : ℝ) 1 zero_le_one (t'.val + 1) = t := by
      ext; simp [t', projIcc_of_mem zero_le_one t.property]
    rw [hsum_ll]; dsimp only [g]; rw [hpt]; field_simp [hBll_pos.ne']; ring
  have hLB_norm : ‖euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob‖ ≤ C_opB * ‖W_glob‖ := by
    have h1 := (euclideanCauchyDataL (ht := zero_lt_one) hα1.le B_h 0 0).le_of_opNorm_le
      (norm_euclideanCauchyDataL_le hα1.le) W_glob
    have h2 : ‖euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob‖ ≤
        ‖euclideanCauchyDataL hα1.le B_h 0 0 W_glob‖ := by
      rw [euclideanCauchyDataL_apply, Prod.norm_def]; exact le_max_left _ _
    have hBsum : ∑ i : Fin n, ∑ j : Fin n, ‖B_h i j‖ ≤ (n : ℝ) ^ 2 * Lam_B := by
      calc ∑ i : Fin n, ∑ j : Fin n, ‖B_h i j‖
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, Lam_B := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ (HolderSpace.norm_const_le (B i j)).trans (hB_entry i j)
        _ = (n : ℝ) ^ 2 * Lam_B := by simp [sq, mul_assoc]
    have hcoeff : 1 + ∑ i : Fin n, ∑ j : Fin n, ‖B_h i j‖ +
        24 * ∑ i : Fin n,
          ‖(0 : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ) i‖ +
        24 * ‖(0 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)‖ ≤ C_opB := by
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero, add_zero]
      dsimp only [C_opB]; linarith
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg W_glob)))
  have hh_norm : ‖h‖ ≤ (1 + C_opB * C₁) * ‖f_B‖ := by
    calc ‖h‖ ≤ ‖f_B‖ + ‖euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob‖ := norm_sub_le _ _
      _ ≤ ‖f_B‖ + C_opB * (C₁ * ‖f_B‖) := add_le_add_right
          (hLB_norm.trans (mul_le_mul_of_nonneg_left hWglob_norm (by positivity))) _
      _ = (1 + C_opB * C₁) * ‖f_B‖ := by ring
  obtain ⟨h_odd, hodd_pos, hodd_symm, hodd_norm⟩ :=
    exists_oddReflect_holderSpace_unit hn hα h hh_bdy
  have hB_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam_B * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ B_h i j p).toQuadraticForm' ξ := fun p ξ ↦ by
    rw [show (Matrix.of fun i j ↦ B_h i j p) = B by ext i j; simp [B_h]]; exact (hB_ellip ξ).1
  have hB_high : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      (Matrix.of fun i j ↦ B_h i j p).toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2 := fun p ξ ↦ by
    rw [show (Matrix.of fun i j ↦ B_h i j p) = B by ext i j; simp [B_h]]; exact (hB_ellip ξ).2
  have hBh_norm : ∀ i j, ‖B_h i j‖ ≤ Lam_B := fun i j ↦
    (HolderSpace.norm_const_le (B i j)).trans (hB_entry i j)
  obtain ⟨Z, hZ_def⟩ : ∃ Z : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
      Z = (euclideanCauchyDataCLE zero_lt_one hα hα1 B_h 0 0 hlamB hB_low).symm (h_odd, 0) :=
    ⟨_, rfl⟩
  have hZ_eq := (euclideanCauchyDataCLE_symm_eq_iff zero_lt_one hα hα1 B_h 0 0 hlamB hB_low
    h_odd 0 Z).mp hZ_def.symm
  have hZ_init : ∀ y, Z (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := fun y ↦ by
    simpa [spatialTraceL_apply] using congrFun (congrArg DFunLike.coe hZ_eq.2) y
  have hZ_norm : ‖Z‖ ≤ C₂ * ‖f_B‖ := by
    have h1 := (hpar zero_lt_one (by norm_num) B_h 0 0 hB_low hB_high hBh_norm
      (fun _ ↦ by simpa using hLamB_nn) (by simpa using hLamB_nn)).1 h_odd 0
    rw [norm_zero, add_zero, ← hZ_def] at h1
    refine le_trans h1 ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hodd_norm (mul_le_mul_of_nonneg_left hh_norm (by norm_num))) hCpar_pos.le) ?_
    exact le_of_eq (by dsimp only [C₂]; ring)
  obtain ⟨Z_refl, hZrefl_def⟩ :
      ∃ Z_refl : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
        Z_refl = -(compSpatialL α ℝ zero_lt_one (hsReflLastCLM hn) Z) :=
    ⟨_, rfl⟩
  have hZ_refl_eq : Z_refl = Z := by
    refine eq_of_euclideanParabolicOperatorL_eq hα1.le (b := 0) (c := 0)
      (fun p ξ ↦ (by positivity : 0 ≤ lam_B * ‖ξ‖ ^ 2).trans (hB_low p ξ)) ?_ ?_
    · rw [hZ_eq.1]; ext p
      obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
      rw [euclideanParabolicOperatorL_apply]
      simp only [B_h, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, hZrefl_def, map_neg, HolderSpace.neg_apply,
        timeDerivL_compSpatialL, spatialSecondFDerivL_compSpatialL, slabSpaceMap_slabMk,
        _root_.neg_apply, ContinuousLinearMap.bilinearComp_apply, hsReflLastCLM_apply]
      have hsum : ∑ i : Fin n, ∑ j : Fin n,
          B i j * -(spatialSecondFDerivL Z (slabMk (hsReflLast hn y) t)
            (hsReflLast hn (EuclideanSpace.single i 1))
            (hsReflLast hn (EuclideanSpace.single j 1))) =
          -(∑ i : Fin n, ∑ j : Fin n,
            B i j * spatialSecondFDerivL Z (slabMk (hsReflLast hn y) t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsReflLast_single hn i, hsReflLast_single hn j]
        by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn
        · simp [hi, hj]
        · simp [hi, hj, hB_off_l j hj]
        · simp [hi, hj, hB_off_r i hi]
        · simp [hi, hj]
      rw [hsum]
      have hZ_pde := congrArg (fun u ↦ u (slabMk (hsReflLast hn y) t)) hZ_eq.1
      rw [euclideanParabolicOperatorL_apply] at hZ_pde
      simp only [B_h, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at hZ_pde
      have hodd_neg : -h_odd (slabMk (hsReflLast hn y) t) = h_odd (slabMk y t) := by
        rw [hodd_symm y t, neg_neg]
      linarith
    · intro x
      simp only [hZrefl_def, ParabolicC2HolderSpace.neg_apply, compSpatialL_apply,
        slabSpaceMap_slabMk, hsReflLastCLM_apply, hZ_init, neg_zero]
  have hZ_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, Z (slabMk y t) = 0 := fun y hy t ↦ by
    have h1 := congrArg (fun u ↦ u (slabMk y t)) hZ_refl_eq
    simp only [hZrefl_def, ParabolicC2HolderSpace.neg_apply, compSpatialL_apply,
      slabSpaceMap_slabMk, hsReflLastCLM_apply, hsReflLast_of_last_zero hn hy] at h1
    linarith
  obtain ⟨v₁, hv1_def⟩ : ∃ v₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
      v₁ = W_glob + Z :=
    ⟨_, rfl⟩
  refine ⟨v₁, fun y ↦ ?_, fun y hy t ↦ ?_, fun y hy t ↦ ?_, ?_⟩
  · simp only [hv1_def, ParabolicC2HolderSpace.add_apply, hWglob_init y, hZ_init y, add_zero]
  · simp only [hv1_def, ParabolicC2HolderSpace.add_apply, hWglob_bdy y hy t, hZ_bdy y hy t,
      add_zero]
  · have hv1_pde : timeDerivL v₁ (slabMk y t) -
        ∑ p : Fin n, ∑ q : Fin n,
          B p q * spatialSecondFDerivL v₁ (slabMk y t)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        euclideanParabolicOperatorL hα1.le B_h 0 0 v₁ (slabMk y t) := by
      rw [euclideanParabolicOperatorL_apply]; simp [B_h]
    rw [hv1_pde, hv1_def, map_add, HolderSpace.add_apply, hZ_eq.1, hodd_pos y hy t]
    dsimp only [h]; rw [HolderSpace.sub_apply, add_sub_cancel]
  · have htri : ‖v₁‖ ≤ ‖W_glob‖ + ‖Z‖ := by
      rw [hv1_def, ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq W_glob,
        ParabolicC2HolderSpace.norm_eq Z, map_add, map_add, map_add, map_add]
      have h1 := norm_add_le (valueL W_glob) (valueL Z)
      have h2 := norm_add_le (spatialFDerivL W_glob) (spatialFDerivL Z)
      have h3 := norm_add_le (spatialSecondFDerivL W_glob) (spatialSecondFDerivL Z)
      have h4 := norm_add_le (timeDerivL W_glob) (timeDerivL Z)
      linarith
    have hsum_le : ‖W_glob‖ + ‖Z‖ ≤ (C₁ + C₂) * ‖f_B‖ := by linarith
    exact htri.trans hsum_le

private lemma hs_pullback_shear {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {K_S : ℝ} (hKS_ge1 : 1 ≤ K_S) (S : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hSi : ‖S.symm.toContinuousLinearMap‖ ≤ K_S)
    (v₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one) :
    ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ y (t : Icc (0 : ℝ) τ),
        w (slabMk y t) = v₁ (slabMk (S.symm y) (inclusion (Icc_subset_Icc le_rfl hτ1) t))) ∧
      (∀ y (t : Icc (0 : ℝ) τ),
        timeDerivL w (slabMk y t) =
          timeDerivL v₁ (slabMk (S.symm y) (inclusion (Icc_subset_Icc le_rfl hτ1) t))) ∧
      (∀ y (t : Icc (0 : ℝ) τ) p q,
        spatialSecondFDerivL w (slabMk y t) (S (EuclideanSpace.single p 1))
            (S (EuclideanSpace.single q 1)) =
          spatialSecondFDerivL v₁ (slabMk (S.symm y) (inclusion (Icc_subset_Icc le_rfl hτ1) t))
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) ∧
      ‖w‖ ≤ K_S ^ 2 * K_S ^ (α : ℝ) * ‖v₁‖ := by
  refine ⟨compSpatialL α ℝ hτ S.symm.toContinuousLinearMap (restrictL le_rfl hτ1 hτ v₁),
    fun y t ↦ ?_, fun y t ↦ ?_, fun y t p q ↦ ?_, ?_⟩
  · rw [compSpatialL_apply, slabSpaceMap_slabMk, restrictL_apply, inclusion_slabMk]
    rfl
  · rw [timeDerivL_compSpatialL, slabSpaceMap_slabMk, timeDerivL_restrictL, inclusion_slabMk]
    rfl
  · rw [spatialSecondFDerivL_compSpatialL, slabSpaceMap_slabMk,
      ContinuousLinearMap.bilinearComp_apply]
    change spatialSecondFDerivL (restrictL le_rfl hτ1 hτ v₁)
        (slabMk (S.symm y) t) (S.symm (S (EuclideanSpace.single p 1)))
        (S.symm (S (EuclideanSpace.single q 1))) = _
    rw [S.symm_apply_apply, S.symm_apply_apply, spatialSecondFDerivL_restrictL, inclusion_slabMk]
  · obtain ⟨r, hr_def⟩ : ∃ r : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        r = restrictL le_rfl hτ1 hτ v₁ := ⟨_, rfl⟩
    have h1 := ContinuousLinearMap.le_of_opNorm_le _
      (norm_compSpatialL_le_of_norm_le α ℝ hτ hKS_ge1 hSi) r
    rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq r] at h1
    have h2 := norm_restrictL_le (α := α) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      (hab := zero_lt_one) le_rfl hτ1 hτ v₁
    rw [← hr_def, ParabolicC2HolderSpace.norm_eq r, ParabolicC2HolderSpace.norm_eq v₁] at h2
    rw [← hr_def, ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq v₁]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Constant-coefficient half-space parabolic Dirichlet solver** on `{y | 0 ≤ y_{n-1}} × [0, τ]`
(`0 < τ ≤ 1`, any `n ≥ 1`): for every `(lam, Lam)`-uniformly parabolic symmetric matrix `A` and
every `f ∈ C_b^{α,α/2}(ℝⁿ × [0, τ])` vanishing along `{y_{n-1} = 0} × {0}`, constructs a global
`w ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ` with `w(·, 0) = 0`,
`w|_{y_{n-1}=0} = 0`, solving `(∂_t - A : D²) w = f` on `{0 ≤ y_{n-1}} × [0, τ]` with uniform
norm bound `‖w‖ ≤ C_hs * ‖f‖` where `C_hs > 0` depends only on `(n, α, lam, Lam)`. -/
theorem exists_halfSpace_dirichlet_const (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_hs > 0, ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix lam Lam A →
      ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ y, w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0) ∧
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
            timeDerivL w (slabMk y t) -
              ∑ i, ∑ j, A i j *
                spatialSecondFDerivL w (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              f (slabMk y t)) ∧
          ‖w‖ ≤ C_hs * ‖f‖ := by
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  let K_S : ℝ := 1 + (n : ℝ) * (Lam / lam)
  have hKS_ge1 : 1 ≤ K_S := by
    dsimp only [K_S]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (Lam / lam) by positivity]
  have hKS_pos : 0 < K_S := by linarith
  let lam_B : ℝ := lam / K_S ^ 2
  let Lam_B : ℝ := Lam * K_S ^ 2
  obtain ⟨C_unit, hCunit_pos, hunit⟩ := halfSpace_dirichlet_unit_blockDiag hn hα hα1 hlam
    (by positivity : 0 < lam_B) (by positivity : 0 ≤ Lam_B)
  refine ⟨K_S ^ 2 * K_S ^ (α : ℝ) * (C_unit * K_S ^ (α : ℝ)), by positivity, ?_⟩
  intro τ hτ hτ1 A hA f hf0
  obtain ⟨c, hc_last, B, hc_bd, hB_off_r, hB_off_l, hBll_ge, hB_ellip, hB_entry, hB_trace⟩ :=
    exists_hsShear_block_diag hn hlam hLam hA
  let S := hsShearEquiv hn c hc_last
  have hS_opnorm : ‖S.toContinuousLinearMap‖ ≤ K_S :=
    ContinuousLinearMap.opNorm_le_bound _ hKS_pos.le fun y ↦
      (hsShearEquiv_norm_le hn hc_last hc_bd y).1
  have hSi_opnorm : ‖S.symm.toContinuousLinearMap‖ ≤ K_S :=
    ContinuousLinearMap.opNorm_le_bound _ hKS_pos.le fun x ↦
      (hsShearEquiv_norm_le hn hc_last hc_bd x).2
  let f_clamped : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    HolderSpace.compLipschitzL (slabProjIcc hτ.le) (lipschitzWith_slabProjIcc hτ.le) f
  have hf_clamped_norm : ‖f_clamped‖ ≤ ‖f‖ :=
    ((HolderSpace.compLipschitzL (slabProjIcc hτ.le)
      (lipschitzWith_slabProjIcc hτ.le)).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le_one (lipschitzWith_slabProjIcc hτ.le)) f).trans_eq
      (one_mul _)
  let f_B : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    HolderSpace.compLipschitzL (slabSpaceMap S.toContinuousLinearMap)
      (lipschitzWith_slabSpaceMap S.toContinuousLinearMap.lipschitzWith) f_clamped
  have hfB_apply : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) 1),
      f_B (slabMk y t) = f (slabMk (S y) (projIcc 0 τ hτ.le t.val)) := fun y t ↦ by
    dsimp only [f_B, f_clamped]
    rw [HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk, HolderSpace.compLipschitzL_apply,
      slabProjIcc_slabMk]; rfl
  have hfB_norm : ‖f_B‖ ≤ K_S ^ (α : ℝ) * ‖f‖ := by
    have hL := HolderSpace.norm_compLipschitzL_le (α := α) (Y := ℝ)
      (lipschitzWith_slabSpaceMap (a := (0 : ℝ)) (b := 1) S.toContinuousLinearMap.lipschitzWith)
    have hMα : max (1 : ℝ) (((max ‖S.toContinuousLinearMap‖₊ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) ≤
        K_S ^ (α : ℝ) :=
      max_le (Real.one_le_rpow hKS_ge1 (NNReal.coe_nonneg α)) (Real.rpow_le_rpow (by positivity)
        (by simpa using max_le hS_opnorm hKS_ge1) (NNReal.coe_nonneg α))
    calc ‖f_B‖ ≤ max (1 : ℝ) (((max ‖S.toContinuousLinearMap‖₊ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) *
            ‖f_clamped‖ :=
          (HolderSpace.compLipschitzL _ _).le_of_opNorm_le hL f_clamped
      _ ≤ K_S ^ (α : ℝ) * ‖f‖ :=
          mul_le_mul hMα hf_clamped_norm (norm_nonneg _) (Real.rpow_nonneg hKS_pos.le _)
  have hfB_init : ∀ y, y (lastIdx hn) = 0 →
      f_B (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := fun y hy ↦ by
    rw [hfB_apply, show projIcc (0 : ℝ) τ hτ.le (0 : ℝ) = ⟨0, left_mem_Icc.mpr hτ.le⟩ by
      ext; simp]
    exact hf0 (S y) (by rw [hsShearEquiv_last, hy])
  obtain ⟨v₁, hv1_init, hv1_bdy, hv1_pde, hv1_norm⟩ :=
    hunit B hB_off_r hB_off_l hBll_ge hB_ellip hB_entry f_B hfB_init
  obtain ⟨w, hw_val, hw_dt, hw_d2, hw_norm⟩ := hs_pullback_shear hτ hτ1 hKS_ge1 S hSi_opnorm v₁
  refine ⟨w, fun y ↦ ?_, fun y hy t ↦ ?_, fun y hy t ↦ ?_, ?_⟩
  · rw [hw_val y ⟨0, left_mem_Icc.mpr hτ.le⟩]
    exact hv1_init (S.symm y)
  · exact (hw_val y t).trans (hv1_bdy (S.symm y) (by rw [hsShearEquiv_symm_last, hy]) _)
  · let x : EuclideanSpace ℝ (Fin n) := S.symm y
    have hx_nn : 0 ≤ x (lastIdx hn) := by dsimp only [x]; rwa [hsShearEquiv_symm_last]
    let t' : Icc (0 : ℝ) 1 := inclusion (Icc_subset_Icc le_rfl hτ1) t
    have hD2w_symm : ∀ u₁ u₂,
        spatialSecondFDerivL w (slabMk y t) u₁ u₂ = spatialSecondFDerivL w (slabMk y t) u₂ u₁ :=
      fun u₁ u₂ ↦ by
        simpa [w.fderiv_fderiv_eq t y] using
          ((w.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp) u₁ u₂
    have htrace : ∑ i : Fin n, ∑ j : Fin n,
        A i j * spatialSecondFDerivL w (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ p : Fin n, ∑ q : Fin n,
          B p q * spatialSecondFDerivL v₁ (slabMk x t')
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      rw [← hB_trace (spatialSecondFDerivL w (slabMk y t)) hD2w_symm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hw_d2 y t p q]
    rw [hw_dt y t, htrace, hv1_pde x hx_nn t', hfB_apply x t', S.apply_symm_apply y,
      show projIcc (0 : ℝ) τ hτ.le t'.val = t by
        exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem hτ.le t.property))]
  · refine le_trans hw_norm ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hv1_norm (mul_le_mul_of_nonneg_left hfB_norm hCunit_pos.le)) (by positivity)) ?_
    exact le_of_eq (by ring)

end HalfSpaceDirichletSolver

/-! ### Section 4: Small-time lower-order parabolic Hölder interpolation -/

section SmallTimeInterpolation

/-- **Small-time zero-initial lower-order interpolation**: for any `w` in
`ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ` (`α ≤ 1`, `0 < τ ≤ 1`) vanishing at
`t = 0`, proves both `‖valueL w‖ ≤ τ * ‖w‖` and the small-time Hölder absorption bound
`‖valueHolderL hα w‖ + ‖spatialFDerivHolderL hα w‖ ≤ 24 * τ ^ ((1 - α) / 2) * ‖w‖`. -/
theorem norm_valueHolderL_add_spatialFDerivHolderL_le_rpow_of_zero_init {α : ℝ≥0} (hα : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖valueL w‖ ≤ τ * ‖w‖ ∧
    ‖valueHolderL hα w‖ + ‖spatialFDerivHolderL hα w‖ ≤
      24 * τ ^ ((1 - (α : ℝ)) / 2) * ‖w‖ := by
  have hval : ‖valueL w‖ ≤ τ * ‖w‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := timeExtension hτ.le (valueL w) x)
      (f' := fun s ↦ timeExtension hτ.le (timeDerivL w) x s)
      (s := Icc (0 : ℝ) τ) (C := ‖w‖)
      (fun s hs ↦ by
        have hd := w.hasTimeDerivWithinAt x ⟨s, hs⟩
        simpa only [timeExtension_def, projIcc_of_mem hτ.le hs, valueL_apply] using hd)
      (fun s hs ↦ by
        rw [timeExtension_def]; change ‖timeDerivL w (slabMk x (projIcc 0 τ hτ.le s))‖ ≤ ‖w‖
        exact ((timeDerivL w).norm_apply_le _).trans (norm_timeDerivL_le w))
      (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.le) t.property
    rw [timeExtension_of_mem hτ.le (valueL w) x t,
      timeExtension_of_mem hτ.le (valueL w) x ⟨0, left_mem_Icc.mpr hτ.le⟩,
      valueL_apply, valueL_apply, hw0 x, sub_zero, sub_zero,
      Real.norm_of_nonneg t.property.1] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg w)).trans_eq
        (mul_comm _ _))
  refine ⟨hval, ?_⟩
  let ε : ℝ := Real.sqrt τ
  have hε : 0 < ε := Real.sqrt_pos.mpr hτ
  have hε1 : ε ≤ 1 := Real.sqrt_le_one.mpr hτ1
  have habs := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα w hε hε1
  have hpow1 : ε ^ (1 - (α : ℝ)) = τ ^ ((1 - (α : ℝ)) / 2) := by
    dsimp only [ε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; congr 1; ring
  have hpow2 : ε ^ (-(1 + (α : ℝ))) * τ = τ ^ ((1 - (α : ℝ)) / 2) := by
    dsimp only [ε]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]
    conv_lhs => rhs; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; ring
  calc ‖valueHolderL hα w‖ + ‖spatialFDerivHolderL hα w‖
      ≤ 7 * ε ^ (1 - (α : ℝ)) * ‖w‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖valueL w‖ := habs
    _ ≤ 7 * ε ^ (1 - (α : ℝ)) * ‖w‖ + 17 * ε ^ (-(1 + (α : ℝ))) * (τ * ‖w‖) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ 17 * ε ^ (-(1 + (α : ℝ))))) _
    _ = 7 * ε ^ (1 - (α : ℝ)) * ‖w‖ + 17 * (ε ^ (-(1 + (α : ℝ))) * τ) * ‖w‖ := by ring
    _ = 24 * τ ^ ((1 - (α : ℝ)) / 2) * ‖w‖ := by rw [hpow1, hpow2]; ring

end SmallTimeInterpolation

/-! ### Section 5: Under standard Lean axioms, concrete witnesses -/

section Witnesses

private def linearTimeSlabHolder {n : ℕ} {τ : ℝ} (hτ1 : τ ≤ 1) :
    HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  mkSlabHolderOn (g := fun _ t ↦ t) (M := τ) (H := 1) (by norm_num) zero_le_one
    (fun _ t ht ↦ by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
    (fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦ by
      rw [Real.norm_eq_abs, one_mul, parabolicDist_def]
      have hdt_le1 : |t₁ - t₂| ≤ 1 :=
        abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
      have hsq : |t₁ - t₂| ≤ Real.sqrt |t₁ - t₂| :=
        calc |t₁ - t₂| = Real.sqrt |t₁ - t₂| * Real.sqrt |t₁ - t₂| :=
              (Real.mul_self_sqrt (abs_nonneg _)).symm
          _ ≤ 1 * Real.sqrt |t₁ - t₂| :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hdt_le1) (Real.sqrt_nonneg _)
          _ = Real.sqrt |t₁ - t₂| := one_mul _
      have hsq2 : Real.sqrt |t₁ - t₂| ≤ Real.sqrt (Real.sqrt |t₁ - t₂|) :=
        calc Real.sqrt |t₁ - t₂| =
              Real.sqrt (Real.sqrt |t₁ - t₂|) * Real.sqrt (Real.sqrt |t₁ - t₂|) :=
                (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
          _ ≤ 1 * Real.sqrt (Real.sqrt |t₁ - t₂|) := mul_le_mul_of_nonneg_right
              (Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hdt_le1)) (Real.sqrt_nonneg _)
          _ = Real.sqrt (Real.sqrt |t₁ - t₂|) := one_mul _
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf, ← Real.sqrt_eq_rpow]
      exact (hsq.trans hsq2).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (norm_nonneg _))))

/-- **standard Lean axioms `n = 1` half-line heat Dirichlet witness**: on `ℝ¹ × [0, 1]` with `A
= 1` and
forcing `f(x, t) = t`, `exists_halfSpace_dirichlet_const` produces a nontrivial (`0 < ‖w‖`)
solution with `w(·, 0) = 0`, `w(0, ·) = 0`, and `∂_t w - ∂_{00} w = t` for `y 0 ≥ 0`. -/
theorem exists_halfSpace_dirichlet_oneDim_heat_witness :
    ∃ (C_hs : ℝ)
      (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 1)) ℝ zero_lt_one),
      0 < C_hs ∧ 0 < ‖w‖ ∧
      (∀ y, w (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0) ∧
      (∀ y, y 0 = 0 → ∀ t : Icc (0 : ℝ) 1, w (slabMk y t) = 0) ∧
      (∀ y, 0 ≤ y 0 → ∀ t : Icc (0 : ℝ) 1,
        timeDerivL w (slabMk y t) -
          spatialSecondFDerivL w (slabMk y t)
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = t.val) := by
  have hn : 0 < 1 := zero_lt_one
  obtain ⟨C_hs, hChs_pos, hsolve⟩ := exists_halfSpace_dirichlet_const (n := 1) hn
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1) zero_lt_one le_rfl
  let f := linearTimeSlabHolder (n := 1) le_rfl
  have hf_apply : ∀ y (t : Icc (0 : ℝ) 1), f (slabMk y t) = t.val := fun y t ↦ by
    dsimp only [f, linearTimeSlabHolder]; rw [mkSlabHolderOn_apply, time_slabMk]
  obtain ⟨w, hw_init, hw_bdy, hw_pde, -⟩ :=
    hsolve zero_lt_one le_rfl (1 : Matrix (Fin 1) (Fin 1) ℝ) isUniformlyParabolicMatrix_one f
      (fun y _ ↦ hf_apply y _)
  have hl0 : lastIdx hn = (0 : Fin 1) := Fin.ext (by simp)
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hp := hw_pde 0 (by simp) ⟨1, right_mem_Icc.mpr zero_le_one⟩
    rw [h0, map_zero, map_zero, hf_apply] at hp; simp at hp
  refine ⟨C_hs, w, hChs_pos, norm_pos_iff.mpr hw_ne, hw_init,
    fun y hy t ↦ hw_bdy y (by rwa [hl0]) t, fun y hy t ↦ ?_⟩
  have hp := hw_pde y (by rwa [hl0]) t; rw [hf_apply] at hp; simpa using hp

/-- **standard Lean axioms `n = 2` diagonal half-space Dirichlet and small-time interpolation
witness**: on
`ℝ² × [0, 1/2]` with `A = diag(1, 2)` and forcing `f(x, t) = t`, produces a nontrivial (`0 < ‖w‖`)
solution satisfying both the Dirichlet PDE on `{0 ≤ y 1} × [0, 1/2]` and the small-time
interpolation bounds from `norm_valueHolderL_add_spatialFDerivHolderL_le_rpow_of_zero_init`. -/
theorem exists_halfSpace_dirichlet_twoDim_diag_witness :
    let hτ : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    ∃ (C_hs : ℝ) (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ hτ),
      0 < C_hs ∧ 0 < ‖w‖ ∧
      (∀ y, w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      (∀ y, y 1 = 0 → ∀ t : Icc (0 : ℝ) (1 / 2), w (slabMk y t) = 0) ∧
      (∀ y, 0 ≤ y 1 → ∀ t : Icc (0 : ℝ) (1 / 2),
        timeDerivL w (slabMk y t) -
          (spatialSecondFDerivL w (slabMk y t)
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
           2 * spatialSecondFDerivL w (slabMk y t)
            (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) = t.val) ∧
      ‖valueL w‖ ≤ (1 / 2 : ℝ) * ‖w‖ ∧
      ‖valueHolderL hα1 w‖ + ‖spatialFDerivHolderL hα1 w‖ ≤
        24 * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * ‖w‖ := by
  intro hτ hα1
  have hn : 0 < 2 := by norm_num
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA : IsUniformlyParabolicMatrix 1 2 A := by
    refine isUniformlyParabolicMatrix_iff.mpr
      ⟨zero_lt_one, by norm_num, Matrix.isSymm_diagonal _, fun ξ ↦ ?_⟩
    have hq : ∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j = ξ 0 ^ 2 + 2 * ξ 1 ^ 2 := by
      simp [A, Fin.sum_univ_two]; ring
    have hnrm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
    rw [hq, hnrm]; constructor <;> nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  obtain ⟨C_hs, hChs_pos, hsolve⟩ := exists_halfSpace_dirichlet_const (n := 2) hn
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1) zero_lt_one
    (by norm_num : (1 : ℝ) ≤ 2)
  let f := linearTimeSlabHolder (n := 2) (τ := 1 / 2) (by norm_num)
  have hf_apply : ∀ y (t : Icc (0 : ℝ) (1 / 2)), f (slabMk y t) = t.val := fun y t ↦ by
    dsimp only [f, linearTimeSlabHolder]; rw [mkSlabHolderOn_apply, time_slabMk]
  obtain ⟨w, hw_init, hw_bdy, hw_pde, -⟩ :=
    hsolve hτ (by norm_num) A hA f (fun y _ ↦ hf_apply y _)
  have hl1 : lastIdx hn = (1 : Fin 2) := Fin.ext (by simp [lastIdx_val])
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hp := hw_pde 0 (by simp) ⟨1 / 2, right_mem_Icc.mpr hτ.le⟩
    rw [h0, map_zero, map_zero, hf_apply] at hp; simp at hp
  obtain ⟨hval, hinterp⟩ :=
    norm_valueHolderL_add_spatialFDerivHolderL_le_rpow_of_zero_init hα1 hτ (by norm_num) w hw_init
  rw [show ((1 - ((1 / 2 : ℝ≥0) : ℝ)) / 2) = (1 / 4 : ℝ) by norm_num] at hinterp
  refine ⟨C_hs, w, hChs_pos, norm_pos_iff.mpr hw_ne, hw_init,
    fun y hy t ↦ hw_bdy y (by rwa [hl1]) t, fun y hy t ↦ ?_, hval, hinterp⟩
  have hp := hw_pde y (by rwa [hl1]) t; rw [hf_apply] at hp; simpa [A, Fin.sum_univ_two] using hp

end Witnesses

end TauCeti.PDE

end
