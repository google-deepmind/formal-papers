module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.InteriorBaseStep

import PaperLib.Analysis.Holder.HadamardComposition
import PaperLib.Analysis.PDE.NonlinearParabolicRegularity.ParabolicJetDecomposition
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Higher-Order Interior Difference-Quotient Step for `C^{2, 1/2}` Solutions

Provides the higher-order interior spatial difference-quotient bootstrap step for solutions
`v : ℕ → ParabolicC2HolderSpace (1 / 2)` to autonomous smooth uniformly parabolic PDEs.

## Main declarations

* `TauCeti.PDE.interior_diffQuot_step`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE (exists_smooth_radial_cutoff norm_spatialTrace_cutoff_diffQuot_le
  matrixPartialDeriv_fderiv_eq exists_holderSpace_of_smooth_compactSupport
  diffQuotSpatial_val_norm_le diffQuotSpatial_dx_norm_le)
open PaperLib.Analysis.Holder PaperLib.Analysis.PDE.Parabolic

/-! ### Higher-order interior difference-quotient bootstrap step -/

section InteriorStep

variable {n : ℕ}

private lemma coe_half_nnreal : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num

private lemma holder_cutoff_smul_slab_half {n : ℕ} {τ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : EuclideanSpace ℝ (Fin n)) (r_cut : ℝ)
    {R_f H_f : ℝ} (hRf : 0 ≤ R_f) (hHf : 0 ≤ H_f)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ) (hχ_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχ_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1) (hχ_supp : tsupport χ_s ⊆ closedBall x₀ r_cut)
    (f : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → E)
    (hf_bd : ∀ p, p.val.space ∈ closedBall x₀ (r_cut + 1) → ‖f p‖ ≤ R_f)
    (hf_hold : ∀ p q, dist p q < 1 → p.val.space ∈ closedBall x₀ (r_cut + 1) →
      q.val.space ∈ closedBall x₀ (r_cut + 1) → ‖f p - f q‖ ≤ H_f * dist p q ^ (1 / 2 : ℝ)) :
    (∀ p, ‖χ_s p.val.space • f p‖ ≤ R_f) ∧
    (∀ p q, ‖χ_s p.val.space • f p - χ_s q.val.space • f q‖ ≤
      (2 * R_f + ‖χs_hs‖ * R_f + H_f) * dist p q ^ (1 / 2 : ℝ)) := by
  simpa only [Real.one_rpow, div_one, coe_half_nnreal] using holder_cutoff_smul_of_bound
    lipschitzWith_slabSpace x₀ r_cut zero_lt_one hRf hHf χs_hs χ_s hχ_eq hχ_01 hχ_supp f hf_bd
    (fun p q h1 hp hq ↦ by rw [coe_half_nnreal]; exact hf_hold p q h1 hp hq)

private lemma continuous_jet4Of {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (t : Icc (0 : ℝ) τ) : Continuous (fun y ↦ jet4Of u y t) := by
  have hsl : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ slabMk y t) :=
    continuous_slabMk.comp (continuous_id.prodMk continuous_const)
  have hc1 : Continuous (fun y ↦ u (slabMk y t)) := (valueL u).continuous.comp hsl
  have hc2 : Continuous (fun y ↦ gradient (fun z ↦ u (slabMk z t)) y) := by
    have heq : (fun y ↦ gradient (fun z ↦ u (slabMk z t)) y) =
        fun y ↦ gradOfCLM (spatialFDerivL u (slabMk y t)) := by
      ext y k; rw [← gradOfCLM_fderiv, (u.hasSpatialFDerivAt t y).fderiv]
    rw [heq]
    exact (gradOfCLM (n := n)).continuous.comp ((spatialFDerivL u).continuous.comp hsl)
  have hc3 : Continuous (fun y ↦ hessianMatrix (fun z ↦ u (slabMk z t)) y) := by
    have heq : (fun y ↦ hessianMatrix (fun z ↦ u (slabMk z t)) y) =
        fun y ↦ hessOfCLM (spatialSecondFDerivL u (slabMk y t)) := by
      ext y i j; rw [hessOfCLM_apply, hessianMatrix_apply, u.fderiv_fderiv_eq]
    rw [heq]
    exact (hessOfCLM (n := n)).continuous.comp ((spatialSecondFDerivL u).continuous.comp hsl)
  exact hc1.prodMk (hc2.prodMk hc3)

private lemma ftc_jet4Of {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_mid r_hi h : ℝ} (s : Fin n)
    (hshift : ∀ x ∈ closedBall x₀ r_mid, ∀ θ ∈ Icc (0 : ℝ) 1,
      x + (θ * h) • EuclideanSpace.single s 1 ∈ ball x₀ r_hi)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (D_u : Fin n → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hDu : ∀ p : Fin n, ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      D_u p (slabMk x t) = spatialFDerivL u (slabMk x t) (EuclideanSpace.single p 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall x₀ r_mid) (t : Icc (0 : ℝ) τ) :
    jet4Of u (x + h • EuclideanSpace.single s 1) t - jet4Of u x t =
      h • ∫ θ in (0 : ℝ)..1, jet4Of (D_u s) (x + (θ * h) • EuclideanSpace.single s 1) t := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hγ_d : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun τ : ℝ ↦ jet4Of u (x + (τ * h) • e_s) t)
      (h • jet4Of (D_u s) (x + (θ * h) • e_s) t) θ := fun θ hθ ↦ by
    have hd_j := hasDerivAt_jet4Of_of_coordDerivs (i := s) isOpen_ball hDu (hshift x hx θ hθ) t
    have hτ' : HasDerivAt (fun τ : ℝ ↦ (τ - θ) * h) h θ := by
      simpa using ((hasDerivAt_id θ).sub_const θ).mul_const h
    refine (hd_j.scomp_of_eq θ hτ' (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [add_assoc, ← add_smul, show θ * h + (τ - θ) * h = τ * h by ring]
  have hline : Continuous (fun θ : ℝ ↦ x + (θ * h) • e_s) :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hcont_c : Continuous (fun θ : ℝ ↦ h • jet4Of (D_u s) (x + (θ * h) • e_s) t) :=
    ((continuous_jet4Of (D_u s) t).comp hline).const_smul h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((continuous_jet4Of u t).comp hline).continuousOn (fun θ hθ ↦ hγ_d θ ⟨hθ.1.le, hθ.2.le⟩)
    (hcont_c.intervalIntegrable 0 1)
  dsimp only [Function.comp_def] at hftc
  rw [intervalIntegral.integral_smul, show x + ((1 : ℝ) * h) • e_s = x + h • e_s by rw [one_mul],
    show x + ((0 : ℝ) * h) • e_s = x by rw [zero_mul, zero_smul, add_zero]] at hftc
  exact hftc.symm

private lemma parabolicDist_shift_eq {n : ℕ} {τ : ℝ}
    (v : EuclideanSpace ℝ (Fin n)) (p q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    parabolicDist (p.val.space + v, (slabTime p).val)
      (q.val.space + v, (slabTime q).val) = dist p q := by
  rw [dist_slab_eq_parabolicDist, parabolicDist_def, parabolicDist_def]
  simp only [coe_slabTime]; congr 1
  rw [show (p.val.space + v) - (q.val.space + v) = p.val.space - q.val.space by abel]

private lemma interior_bootJet_loc_bound {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r_mid h₀ R_x R_Y₀ H_Y₀_raw H_Y₀ : ℝ}
    (hRx_nn : 0 ≤ R_x) (hRx_ge : ‖x₀‖ + r_mid + 1 + h₀ ≤ R_x)
    (hRY₀_nn : 0 ≤ R_Y₀) (hHY₀_raw_nn : 0 ≤ H_Y₀_raw)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ) (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1) (hχs_supp : tsupport χ_s ⊆ closedBall x₀ r_mid)
    (w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hRY₀_eq : R_Y₀ = R_x + ((n : ℝ) + 2) * ‖w₀‖)
    (hHY₀_raw_eq : H_Y₀_raw = 1 + ((n : ℝ) + 6) * ‖w₀‖)
    (hHY₀_eq : H_Y₀ = 2 * R_Y₀ + ‖χs_hs‖ * R_Y₀ + H_Y₀_raw)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ h₀) :
    (∀ p, ‖χ_s p.val.space • bootJetOf w₀ (p.val.space + v) (slabTime p)‖ ≤ R_Y₀) ∧
    (∀ p q, ‖χ_s p.val.space • bootJetOf w₀ (p.val.space + v) (slabTime p) -
        χ_s q.val.space • bootJetOf w₀ (q.val.space + v) (slabTime q)‖ ≤
      H_Y₀ * dist p q ^ (1 / 2 : ℝ)) := by
  rw [hHY₀_eq]
  refine holder_cutoff_smul_slab_half x₀ r_mid hRY₀_nn hHY₀_raw_nn χs_hs χ_s
    (fun p ↦ hχshs_eq p) hχs_01 hχs_supp
    (fun p ↦ bootJetOf w₀ (p.val.space + v) (slabTime p)) (fun p hp ↦ ?_) (fun p q h1 _ _ ↦ ?_)
  · rw [bootJetOf_apply, Prod.norm_def]
    have hx1 : ‖p.val.space + v‖ ≤ R_x := by
      rw [mem_closedBall, dist_eq_norm] at hp
      have hpx : ‖p.val.space‖ ≤ ‖p.val.space - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (p.val.space - x₀) x₀
      calc ‖p.val.space + v‖ ≤ ‖p.val.space‖ + ‖v‖ := norm_add_le _ _
        _ ≤ (‖p.val.space - x₀‖ + ‖x₀‖) + ‖v‖ := by linarith
        _ ≤ (r_mid + 1) + ‖x₀‖ + h₀ := by linarith
        _ ≤ R_x := by linarith
    exact max_le (hx1.trans (by rw [hRY₀_eq]; nlinarith [norm_nonneg w₀]))
      ((norm_jet4Of_le_of_parabolicC2 w₀ _ _).trans (by rw [hRY₀_eq]; linarith [hRx_nn]))
  · have hle_rpow : dist p q ≤ dist p q ^ (1 / 2 : ℝ) := by
      calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist p q ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num)
    have hdx : ‖(p.val.space + v) - (q.val.space + v)‖ ≤ dist p q := by
      rw [show (p.val.space + v) - (q.val.space + v) = p.val.space - q.val.space by abel,
        dist_slab_eq_parabolicDist, parabolicDist_def]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hj := holder_jet4Of_le_of_parabolicC2 w₀ (p.val.space + v) (q.val.space + v)
      (slabTime p) (slabTime q)
    rw [parabolicDist_shift_eq v p q] at hj
    rw [bootJetOf_apply, bootJetOf_apply, Prod.norm_def]
    have hnr : 0 ≤ dist p q ^ (1 / 2 : ℝ) := Real.rpow_nonneg dist_nonneg _
    exact max_le ((hdx.trans hle_rpow).trans (by
      calc dist p q ^ (1 / 2 : ℝ) = 1 * dist p q ^ (1 / 2 : ℝ) := (one_mul _).symm
        _ ≤ H_Y₀_raw * dist p q ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by rw [hHY₀_raw_eq]; nlinarith [norm_nonneg w₀]) hnr))
      (hj.trans (mul_le_mul_of_nonneg_right (by rw [hHY₀_raw_eq]; nlinarith [norm_nonneg w₀]) hnr))

private lemma interior_dJ0_loc_bound {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r_mid M_d0 H_d0_raw H_d0 h : ℝ} (hMd0_nn : 0 ≤ M_d0)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (W_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hMd0_eq : M_d0 = 1 + ((n : ℝ) + 2) * ‖W_s‖)
    (hHd0_raw_eq : H_d0_raw = ((n : ℝ) + 6) * ‖W_s‖)
    (hHd0_eq : H_d0 = 2 * M_d0 + ‖χs_hs‖ * M_d0 + H_d0_raw)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ) (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1) (hχs_supp : tsupport χ_s ⊆ closedBall x₀ r_mid)
    (s : Fin n)
    (dJ₀_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n)
    (hdJ₀_raw : ∀ p, dJ₀_raw p = (EuclideanSpace.single s 1,
      ∫ θ in (0 : ℝ)..1,
        jet4Of W_s (p.val.space + (θ * h) • EuclideanSpace.single s 1) (slabTime p))) :
    (∀ p, ‖χ_s p.val.space • dJ₀_raw p‖ ≤ M_d0) ∧
    (∀ p q, ‖χ_s p.val.space • dJ₀_raw p - χ_s q.val.space • dJ₀_raw q‖ ≤
      H_d0 * dist p q ^ (1 / 2 : ℝ)) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hHd0_raw_nn : 0 ≤ H_d0_raw := by rw [hHd0_raw_eq]; positivity
  rw [hHd0_eq]
  refine holder_cutoff_smul_slab_half x₀ r_mid hMd0_nn hHd0_raw_nn
    χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp dJ₀_raw (fun p _ ↦ ?_) (fun p q _ _ _ ↦ ?_)
  · rw [hdJ₀_raw p, Prod.norm_def]
    refine max_le
      (he_norm.le.trans (by rw [hMd0_eq]; exact le_add_of_nonneg_right (by positivity))) ?_
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ((n : ℝ) + 2) * ‖W_s‖) (fun θ _ ↦
        norm_jet4Of_le_of_parabolicC2 W_s (p.val.space + (θ * h) • e_s) (slabTime p))
    simp only [sub_zero, abs_one, mul_one] at hle
    exact hle.trans (by rw [hMd0_eq]; exact le_add_of_nonneg_left zero_le_one)
  · rw [hdJ₀_raw p, hdJ₀_raw q, Prod.norm_def, Prod.fst_sub, sub_self, norm_zero, Prod.snd_sub]
    dsimp only
    have hi : ∀ r : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ, Continuous
        (fun θ : ℝ ↦ jet4Of W_s (r.val.space + (θ * h) • e_s) (slabTime r)) := fun r ↦
      (continuous_jet4Of W_s (slabTime r)).comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
    rw [← intervalIntegral.integral_sub
      ((hi p).intervalIntegrable 0 1) ((hi q).intervalIntegrable 0 1)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := H_d0_raw * dist p q ^ (1 / 2 : ℝ)) fun θ _ ↦ by
      have hj := holder_jet4Of_le_of_parabolicC2 W_s
        (p.val.space + (θ * h) • e_s) (q.val.space + (θ * h) • e_s) (slabTime p) (slabTime q)
      rwa [parabolicDist_shift_eq ((θ * h) • e_s) p q, ← hHd0_raw_eq] at hj
    simp only [sub_zero, abs_one, mul_one] at hle; exact max_le (by positivity) hle

private lemma interior_lowerGrid_loc_bound {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r_mid h₀ R_x M_norm_W R_G H_G_raw H_G : ℝ}
    (hRx_nn : 0 ≤ R_x) (hRx_ge : ‖x₀‖ + r_mid + 1 + h₀ ≤ R_x) (hMW_nn : 0 ≤ M_norm_W)
    (hRG_nn : 0 ≤ R_G) (hHG_raw_nn : 0 ≤ H_G_raw)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hRG_eq : R_G = R_x + ((n : ℝ) + 2) * M_norm_W)
    (hHG_raw_eq : H_G_raw = 1 + ((n : ℝ) + 6) * M_norm_W)
    (hHG_eq : H_G = 2 * R_G + ‖χs_hs‖ * R_G + H_G_raw)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ) (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1) (hχs_supp : tsupport χ_s ⊆ closedBall x₀ r_mid)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n))
    (hW_A : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      ‖W (List.ofFn σ) j.val‖ ≤ M_norm_W)
    (hW_B : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n), ‖W (List.ofFn σ) k‖ ≤ M_norm_W)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ h₀) :
    (∀ p, ‖χ_s p.val.space • evalLowerGrid W L.length k (p.val.space + v) (slabTime p)‖ ≤ R_G) ∧
    (∀ p q, ‖χ_s p.val.space • evalLowerGrid W L.length k (p.val.space + v) (slabTime p) -
        χ_s q.val.space • evalLowerGrid W L.length k (q.val.space + v) (slabTime q)‖ ≤
      H_G * dist p q ^ (1 / 2 : ℝ)) := by
  rw [hHG_eq]
  refine holder_cutoff_smul_slab_half x₀ r_mid hRG_nn hHG_raw_nn χs_hs χ_s
    (fun p ↦ hχshs_eq p) hχs_01 hχs_supp
    (fun p ↦ evalLowerGrid W L.length k (p.val.space + v) (slabTime p))
    (fun p hp ↦ ?_) (fun p q h1 _ _ ↦ ?_)
  · rw [evalLowerGrid_apply, Prod.norm_def]
    have hx1 : ‖p.val.space + v‖ ≤ R_x := by
      rw [mem_closedBall, dist_eq_norm] at hp
      have hpx : ‖p.val.space‖ ≤ ‖p.val.space - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (p.val.space - x₀) x₀
      calc ‖p.val.space + v‖ ≤ ‖p.val.space‖ + ‖v‖ := norm_add_le _ _
        _ ≤ (‖p.val.space - x₀‖ + ‖x₀‖) + ‖v‖ := by linarith
        _ ≤ (r_mid + 1) + ‖x₀‖ + h₀ := by linarith
        _ ≤ R_x := by linarith
    have hMW_RG : ((n : ℝ) + 2) * M_norm_W ≤ R_G := by
      rw [hRG_eq]; exact le_add_of_nonneg_left hRx_nn
    refine max_le (hx1.trans (by rw [hRG_eq]; exact le_add_of_nonneg_right (by positivity))) ?_
    rw [Prod.norm_def]
    refine max_le (pi_norm_le_iff_of_nonneg hRG_nn |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg hRG_nn |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg hRG_nn |>.mpr fun j ↦
      (norm_jet4Of_le_of_parabolicC2 _ _ _).trans
        ((mul_le_mul_of_nonneg_left (hW_A l σ j) (by positivity)).trans hMW_RG))
      (pi_norm_le_iff_of_nonneg hRG_nn |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg hRG_nn |>.mpr fun σ ↦
        (norm_jet4Of_le_of_parabolicC2 _ _ _).trans
          ((mul_le_mul_of_nonneg_left (hW_B l σ) (by positivity)).trans hMW_RG))
  · have hle_rpow : dist p q ≤ dist p q ^ (1 / 2 : ℝ) := by
      calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist p q ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num)
    have hdx : ‖(p.val.space + v) - (q.val.space + v)‖ ≤ dist p q := by
      rw [show (p.val.space + v) - (q.val.space + v) = p.val.space - q.val.space by abel,
        dist_slab_eq_parabolicDist, parabolicDist_def]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hdpq_nn : 0 ≤ dist p q ^ (1 / 2 : ℝ) := Real.rpow_nonneg dist_nonneg _
    have h1_HG : 1 ≤ H_G_raw := by rw [hHG_raw_eq]; exact le_add_of_nonneg_right (by positivity)
    have hMW_HG : ((n : ℝ) + 6) * M_norm_W ≤ H_G_raw := by
      rw [hHG_raw_eq]; exact le_add_of_nonneg_left zero_le_one
    rw [evalLowerGrid_apply, evalLowerGrid_apply, Prod.norm_def]
    refine max_le ((hdx.trans hle_rpow).trans (le_mul_of_one_le_left hdpq_nn h1_HG)) ?_
    rw [Prod.norm_def]
    have hpd : ∀ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ‖jet4Of u (p.val.space + v) (slabTime p) - jet4Of u (q.val.space + v) (slabTime q)‖ ≤
          ((n : ℝ) + 6) * ‖u‖ * dist p q ^ (1 / 2 : ℝ) := fun u ↦ by
      have hj := holder_jet4Of_le_of_parabolicC2 u (p.val.space + v) (q.val.space + v)
        (slabTime p) (slabTime q)
      rwa [parabolicDist_shift_eq v p q] at hj
    have hH_nn : 0 ≤ H_G_raw * dist p q ^ (1 / 2 : ℝ) := mul_nonneg hHG_raw_nn hdpq_nn
    refine max_le (pi_norm_le_iff_of_nonneg hH_nn |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg hH_nn |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg hH_nn |>.mpr fun j ↦
      (hpd _).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hW_A l σ j) (by positivity)).trans hMW_HG) hdpq_nn))
      (pi_norm_le_iff_of_nonneg hH_nn |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg hH_nn |>.mpr fun σ ↦
        (hpd _).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hW_B l σ) (by positivity)).trans hMW_HG) hdpq_nn))

private lemma interior_dG_raw_loc_bound {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r_mid M_norm_W M_dG H_dG_raw H_dG h : ℝ}
    (hMW_nn : 0 ≤ M_norm_W) (hMdG_nn : 0 ≤ M_dG)
    (χs_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hMdG_eq : M_dG = 1 + ((n : ℝ) + 2) * M_norm_W)
    (hHdG_raw_eq : H_dG_raw = ((n : ℝ) + 6) * M_norm_W)
    (hHdG_eq : H_dG = 2 * M_dG + ‖χs_hs‖ * M_dG + H_dG_raw)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ) (hχshs_eq : ∀ p, χs_hs p = χ_s p.val.space)
    (hχs_01 : ∀ x, χ_s x ∈ Icc (0 : ℝ) 1) (hχs_supp : tsupport χ_s ⊆ closedBall x₀ r_mid)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (s : Fin n)
    (hW_A : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
      ‖W (s :: List.ofFn σ) j.val‖ ≤ M_norm_W)
    (hW_B : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n), ‖W (s :: List.ofFn σ) k‖ ≤ M_norm_W)
    (dG_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k)
    (hdG_raw : ∀ p, dG_raw p = (EuclideanSpace.single s 1,
      fun _ σ j ↦ ∫ θ in (0 : ℝ)..1, jet4Of (W (s :: List.ofFn σ) j.val)
        (p.val.space + (θ * h) • EuclideanSpace.single s 1) (slabTime p),
      fun _ σ ↦ ∫ θ in (0 : ℝ)..1, jet4Of (W (s :: List.ofFn σ) k)
        (p.val.space + (θ * h) • EuclideanSpace.single s 1) (slabTime p))) :
    (∀ p, ‖χ_s p.val.space • dG_raw p‖ ≤ M_dG) ∧
    (∀ p q, ‖χ_s p.val.space • dG_raw p - χ_s q.val.space • dG_raw q‖ ≤
      H_dG * dist p q ^ (1 / 2 : ℝ)) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hHdG_raw_nn : 0 ≤ H_dG_raw := by rw [hHdG_raw_eq]; positivity
  rw [hHdG_eq]
  refine holder_cutoff_smul_slab_half x₀ r_mid hMdG_nn hHdG_raw_nn
    χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp dG_raw (fun p _ ↦ ?_) (fun p q _ _ _ ↦ ?_)
  · rw [hdG_raw p, Prod.norm_def]
    refine max_le
      (he_norm.le.trans (by rw [hMdG_eq]; exact le_add_of_nonneg_right (by positivity))) ?_
    rw [Prod.norm_def]
    have hMG_bd : ((n : ℝ) + 2) * M_norm_W ≤ M_dG := by
      rw [hMdG_eq]; exact le_add_of_nonneg_left zero_le_one
    have hint_bd : ∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ‖u‖ ≤ M_norm_W →
        ‖∫ θ in (0 : ℝ)..1, jet4Of u (p.val.space + (θ * h) • e_s) (slabTime p)‖ ≤ M_dG :=
      fun u hu ↦ by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := ((n : ℝ) + 2) * ‖u‖)
          (fun θ _ ↦ norm_jet4Of_le_of_parabolicC2 u (p.val.space + (θ * h) • e_s) (slabTime p))
        simp only [sub_zero, abs_one, mul_one] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hMG_bd)
    refine max_le (pi_norm_le_iff_of_nonneg hMdG_nn |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg hMdG_nn |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg hMdG_nn |>.mpr fun j ↦ hint_bd _ (hW_A l σ j))
      (pi_norm_le_iff_of_nonneg hMdG_nn |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg hMdG_nn |>.mpr fun σ ↦ hint_bd _ (hW_B l σ))
  · rw [hdG_raw p, hdG_raw q, Prod.norm_def, Prod.fst_sub, sub_self, norm_zero]
    refine max_le (by positivity) ?_; rw [Prod.norm_def]
    have hdpq_nn : 0 ≤ dist p q ^ (1 / 2 : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hC_nn : 0 ≤ H_dG_raw * dist p q ^ (1 / 2 : ℝ) := mul_nonneg hHdG_raw_nn hdpq_nn
    have hint_diff : ∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ‖u‖ ≤ M_norm_W →
        ‖(∫ θ in (0 : ℝ)..1, jet4Of u (p.val.space + (θ * h) • e_s) (slabTime p)) -
          (∫ θ in (0 : ℝ)..1, jet4Of u (q.val.space + (θ * h) • e_s) (slabTime q))‖ ≤
          H_dG_raw * dist p q ^ (1 / 2 : ℝ) := fun u hu ↦ by
      have hc : ∀ r : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ, Continuous
          (fun θ : ℝ ↦ jet4Of u (r.val.space + (θ * h) • e_s) (slabTime r)) := fun r ↦
        (continuous_jet4Of u (slabTime r)).comp
          (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
      rw [← intervalIntegral.integral_sub
        ((hc p).intervalIntegrable 0 1) ((hc q).intervalIntegrable 0 1)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := H_dG_raw * dist p q ^ (1 / 2 : ℝ)) fun θ _ ↦ by
        have hj := holder_jet4Of_le_of_parabolicC2 u
          (p.val.space + (θ * h) • e_s) (q.val.space + (θ * h) • e_s) (slabTime p) (slabTime q)
        rw [parabolicDist_shift_eq ((θ * h) • e_s) p q] at hj
        exact hj.trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by rw [hHdG_raw_eq])) hdpq_nn)
      simp only [sub_zero, abs_one, mul_one] at hle; exact hle
    exact max_le (pi_norm_le_iff_of_nonneg hC_nn |>.mpr fun l ↦
      pi_norm_le_iff_of_nonneg hC_nn |>.mpr fun σ ↦
      pi_norm_le_iff_of_nonneg hC_nn |>.mpr fun j ↦ hint_diff _ (hW_A l σ j))
      (pi_norm_le_iff_of_nonneg hC_nn |>.mpr fun l ↦
        pi_norm_le_iff_of_nonneg hC_nn |>.mpr fun σ ↦ hint_diff _ (hW_B l σ))

private lemma interior_blended_coeff_par {n : ℕ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {lam₁ Lam₁ : ℝ} (hLam₁ : lam₁ ≤ Lam₁) {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    {τ : ℝ} {hτ : 0 < τ} {x₀ : EuclideanSpace ℝ (Fin n)} {r_cut r_hi : ℝ} (hrc_hi : r_cut < r_hi)
    (w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw₀_mem : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ, bootJetOf w₀ x t ∈ K_tube)
    (χ_m : EuclideanSpace ℝ (Fin n) → ℝ)
    (χm_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχmhs_eq : ∀ p, χm_hs p = χ_m p.val.space)
    (hχm_01 : ∀ x, χ_m x ∈ Icc (0 : ℝ) 1) (hχm_supp : tsupport χ_m ⊆ closedBall x₀ r_cut)
    (χ_s : EuclideanSpace ℝ (Fin n) → ℝ) (hχs_1 : ∀ x ∈ closedBall x₀ r_cut, χ_s x = 1)
    (Y₀_loc : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n)
    (hY₀_eq : ∀ p, Y₀_loc p = χ_s p.val.space • bootJetOf w₀ p.val.space (slabTime p))
    (A_hs : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hA_eq : ∀ i j p, A_hs i j p = fderiv ℝ F_ext (Y₀_loc p) (0, 0, 0, Matrix.single i j 1))
    (a : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ha_def : ∀ i j, a i j = χm_hs * A_hs i j + (if i = j then lam₁ else 0) • (1 - χm_hs)) :
    ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam₁ * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ∧
      (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam₁ * ‖ξ‖ ^ 2 := by
  intro p ξ
  have hI_quad : (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
    rw [toQuadraticForm'_eq_doubleSum, PiLp.norm_sq_eq_of_L2]; simp [Matrix.one_apply, sq]
  have hsplit : (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ =
      χ_m p.val.space * (Matrix.of fun i j ↦ A_hs i j p).toQuadraticForm' ξ +
      (1 - χ_m p.val.space) * (lam₁ * ‖ξ‖ ^ 2) := by
    rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum, ← hI_quad,
      toQuadraticForm'_eq_doubleSum]
    simp_rw [ha_def, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
      HolderSpace.sub_apply, HolderSpace.one_apply, hχmhs_eq, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [hsplit]
  have hχm_mem := hχm_01 p.val.space
  by_cases hp_in : p.val.space ∈ closedBall x₀ r_cut
  · have hp_hi : p.val.space ∈ ball x₀ r_hi := closedBall_subset_ball hrc_hi hp_in
    have hY₀_p : Y₀_loc p = bootJetOf w₀ p.val.space (slabTime p) := by
      rw [hY₀_eq, hχs_1 p.val.space hp_in, one_smul]
    have hA_mat : (Matrix.of fun i j ↦ A_hs i j p) =
        matrixPartialDeriv (fun R ↦ F_ext ((bootJetOf w₀ p.val.space (slabTime p)).1,
          (bootJetOf w₀ p.val.space (slabTime p)).2.1,
          (bootJetOf w₀ p.val.space (slabTime p)).2.2.1, R))
          (bootJetOf w₀ p.val.space (slabTime p)).2.2.2 := by
      ext i j; rw [Matrix.of_apply, hA_eq, hY₀_p, matrixPartialDeriv_fderiv_eq hF_cd]
    obtain ⟨_, _, _, hq_quad⟩ := isUniformlyParabolicMatrix_iff.mp
      (hK_par _ (hw₀_mem p.val.space hp_hi (slabTime p)))
    have hq' := hq_quad ξ; rw [← toQuadraticForm'_eq_doubleSum, ← hA_mat] at hq'
    exact ⟨(by ring : lam₁ * ‖ξ‖ ^ 2 =
        χ_m p.val.space * (lam₁ * ‖ξ‖ ^ 2) + (1 - χ_m p.val.space) * (lam₁ * ‖ξ‖ ^ 2)).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hq'.1 hχm_mem.1) le_rfl),
      (add_le_add (mul_le_mul_of_nonneg_left hq'.2 hχm_mem.1)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLam₁ (sq_nonneg _))
          (by linarith [hχm_mem.2]))).trans_eq (by ring)⟩
  · have hχm0 : χ_m p.val.space = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hp_in (hχm_supp hmem)
    rw [hχm0]
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hLam₁ (sq_nonneg _)⟩

private lemma norm_apply_single_le_one {n : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin n) :
    ‖(ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ)) :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] F) →L[ℝ] F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa using (ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i (1 : ℝ))).trans (by simp)

private lemma interior_grid_norm_bounds {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (s : Fin n) :
    ∃ M_norm_W : ℝ, 0 ≤ M_norm_W ∧
      (∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k),
        ‖W (List.ofFn σ) j.val‖ ≤ M_norm_W ∧ ‖W (s :: List.ofFn σ) j.val‖ ≤ M_norm_W) ∧
      (∀ (l : Fin L.length) (σ : Fin l.val → Fin n),
        ‖W (List.ofFn σ) k‖ ≤ M_norm_W ∧ ‖W (s :: List.ofFn σ) k‖ ≤ M_norm_W) := by
  have hnn : ∀ {α} [Fintype α] (f : α → ℝ), (∀ x, 0 ≤ f x) → 0 ≤ ∑ x, f x :=
    fun _ h ↦ Finset.sum_nonneg fun x _ ↦ h x
  let S₁ := ∑ l : Fin (L.length + 1), ∑ σ : Fin l.val → Fin n, ∑ j : Fin k,
    (‖W (List.ofFn σ) j.val‖ + ‖W (s :: List.ofFn σ) j.val‖)
  let S₂ := ∑ l : Fin L.length, ∑ σ : Fin l.val → Fin n,
    (‖W (List.ofFn σ) k‖ + ‖W (s :: List.ofFn σ) k‖)
  have hS₁ : 0 ≤ S₁ := hnn _ fun _ ↦ hnn _ fun _ ↦ hnn _ fun _ ↦ by positivity
  have hS₂ : 0 ≤ S₂ := hnn _ fun _ ↦ hnn _ fun _ ↦ by positivity
  refine ⟨S₁ + S₂, add_nonneg hS₁ hS₂, fun l σ j ↦ ?_, fun l σ ↦ ?_⟩
  · have h : ‖W (List.ofFn σ) j.val‖ + ‖W (s :: List.ofFn σ) j.val‖ ≤ S₁ :=
      (Finset.single_le_sum (f := fun j' : Fin k ↦
          ‖W (List.ofFn σ) j'.val‖ + ‖W (s :: List.ofFn σ) j'.val‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans
        ((Finset.single_le_sum (f := fun σ' : Fin l.val → Fin n ↦ ∑ j' : Fin k,
            (‖W (List.ofFn σ') j'.val‖ + ‖W (s :: List.ofFn σ') j'.val‖))
          (fun _ _ ↦ hnn _ fun _ ↦ by positivity) (Finset.mem_univ σ)).trans
          (Finset.single_le_sum (f := fun l' : Fin (L.length + 1) ↦ ∑ σ' : Fin l'.val → Fin n,
              ∑ j' : Fin k, (‖W (List.ofFn σ') j'.val‖ + ‖W (s :: List.ofFn σ') j'.val‖))
            (fun _ _ ↦ hnn _ fun _ ↦ hnn _ fun _ ↦ by positivity) (Finset.mem_univ l)))
    exact ⟨by linarith [norm_nonneg (W (s :: List.ofFn σ) j.val)],
      by linarith [norm_nonneg (W (List.ofFn σ) j.val)]⟩
  · have h : ‖W (List.ofFn σ) k‖ + ‖W (s :: List.ofFn σ) k‖ ≤ S₂ :=
      (Finset.single_le_sum (f := fun σ' : Fin l.val → Fin n ↦
          ‖W (List.ofFn σ') k‖ + ‖W (s :: List.ofFn σ') k‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ σ)).trans
        (Finset.single_le_sum (f := fun l' : Fin L.length ↦ ∑ σ' : Fin l'.val → Fin n,
            (‖W (List.ofFn σ') k‖ + ‖W (s :: List.ofFn σ') k‖))
          (fun _ _ ↦ hnn _ fun _ ↦ by positivity) (Finset.mem_univ l))
    exact ⟨by linarith [norm_nonneg (W (s :: List.ofFn σ) k)],
      by linarith [norm_nonneg (W (List.ofFn σ) k)]⟩

private lemma interior_shifted_dx_data {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (s : Fin n) {h h₀ : ℝ} (hh_ne : h ≠ 0) (hh_le : |h| ≤ h₀)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hα1' : (1 / 2 : ℝ≥0) ≤ 1) :
    ∃ w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ i p, w_sh_dx i p =
        spatialFDerivL w (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
          (EuclideanSpace.single i 1)) ∧
      (∀ i, ‖w_sh_dx i‖ ≤ 24 * ‖w‖ + h₀ * (25 * ‖w‖ + 1)) := by
  let ev_fn : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  let dw := h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w)
  let dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i ↦ HolderSpace.compLeftL (ev_fn i) (spatialFDerivHolderL hα1' dw)
  have hdw_dx_bd : ∀ i, ‖dw_dx i‖ ≤ 25 * ‖w‖ + 1 := fun i ↦
    (diffQuotSpatial_dx_norm_le hα1' hτ s hh_ne w i).trans (by linarith [norm_nonneg w])
  refine ⟨fun i ↦ HolderSpace.compLeftL (ev_fn i) (spatialFDerivHolderL hα1' w) + h • dw_dx i,
    fun i p ↦ ?_, fun i ↦ ?_⟩
  · have h1 : HolderSpace.compLeftL (ev_fn i) (spatialFDerivHolderL hα1' w) p =
        spatialFDerivL w p (EuclideanSpace.single i 1) := by
      rw [HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply]; rfl
    have h2 : dw_dx i p = h⁻¹ *
        (spatialFDerivL w (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
          (EuclideanSpace.single i 1) -
         spatialFDerivL w p (EuclideanSpace.single i 1)) := by
      have hs : slabSpaceMap (IsometryEquiv.addRight (h • EuclideanSpace.single s 1)) p =
          slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p) := by
        nth_rw 1 [← slabMk_space_slabTime p]
        rw [slabSpaceMap_slabMk, IsometryEquiv.addRight_apply]
      dsimp only [dw_dx, dw]
      rw [HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply]
      change (spatialFDerivL (h⁻¹ •
        (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w)) p)
        (EuclideanSpace.single i 1) = _
      simp [spatialFDerivL_translateLIE, hs, smul_eq_mul]
    rw [HolderSpace.add_apply, HolderSpace.smul_apply, h1, h2, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hh_ne, one_mul]
    exact add_sub_cancel _ _
  · have h1 : ‖HolderSpace.compLeftL (ev_fn i) (spatialFDerivHolderL hα1' w)‖ ≤ 24 * ‖w‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((HolderSpace.norm_compLeftL_le _).trans (norm_apply_single_le_one i)))).trans
        ((le_add_of_nonneg_left (norm_nonneg (valueHolderL hα1' w))).trans
          (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1' w))
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add h1 (mul_le_mul hh_le (hdw_dx_bd i) (norm_nonneg _)
      ((abs_nonneg h).trans hh_le))

private lemma interior_shifted_dxx_data {n : ℕ} {τ : ℝ} {hτ : 0 < τ} (s : Fin n) (h : ℝ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ∃ w_sh_dxx : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ i j p, w_sh_dxx i j p = spatialSecondFDerivL w
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∧
      (∀ i j, ‖w_sh_dxx i j‖ ≤ ‖w‖) := by
  let ev1 : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace.single i 1)
  let ev2 : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := fun j ↦
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  let base : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    HolderSpace.compLeftL (ev2 j) (HolderSpace.compLeftL (ev1 i) (spatialSecondFDerivL w))
  let ex := fun i j ↦ norm_compLipschitz_shift (h • EuclideanSpace.single s 1) (base i j)
  refine ⟨fun i j ↦ (ex i j).choose, fun i j p ↦ ?_,
    fun i j ↦ (ex i j).choose_spec.2.trans ?_⟩
  · rw [(ex i j).choose_spec.1 p]
    simp only [base, HolderSpace.compLeftL_apply, ev1, ev2, ContinuousLinearMap.apply_apply]
  exact (ContinuousLinearMap.le_opNorm _ _ |>.trans (mul_le_of_le_one_left (norm_nonneg _)
    ((HolderSpace.norm_compLeftL_le _).trans (norm_apply_single_le_one j)))).trans
    (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((HolderSpace.norm_compLeftL_le _).trans (norm_apply_single_le_one i)))).trans
      (norm_spatialSecondFDerivL_le w))

private lemma interior_diffQuot_hterm1 {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (hα1' : (1 / 2 : ℝ≥0) ≤ 1) {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_out : ℝ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (s : Fin n)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {h : ℝ}
    (ha_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i j,
      a i j (slabMk x t) = fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, 0, Matrix.single i j 1))
    (hB₁_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      B₁ (slabMk x t) = fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 1, 0, 0))
    (hB₂_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i,
      B₂ i (slabMk x t) =
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, EuclideanSpace.single i 1, 0))
    {x : EuclideanSpace ℝ (Fin n)} (hp_in : x ∈ closedBall x₀ r_out) (t : Icc (0 : ℝ) τ) :
    let dw :=
      h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) - W L k)
    let dw_val := valueHolderL hα1' dw
    let dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
      fun i ↦ HolderSpace.compLeftL
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (spatialFDerivHolderL hα1' dw)
    let L₀ := fderiv ℝ F_ext (bootJetOf (W [] 0) x t)
    h⁻¹ * L₀ ((0, jet4Of (W L k) (x + h • EuclideanSpace.single s 1) t) -
        (0, jet4Of (W L k) x t)) =
      B₁ (slabMk x t) * dw_val (slabMk x t) +
      ∑ i : Fin n, B₂ i (slabMk x t) * dw_dx i (slabMk x t) +
      ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) *
        spatialSecondFDerivL dw (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro dw dw_val dw_dx L₀
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hdw_jet4 : ((0 : EuclideanSpace ℝ (Fin n)), jet4Of dw x t) =
      dw_val (slabMk x t) • B₁_v + ∑ i : Fin n, dw_dx i (slabMk x t) • B₂_v i +
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL dw (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • v_R i j := by
    have hdw_eq := interior_decomp_jet4 dw x t
    have h1 : dw_val (slabMk x t) = dw (slabMk x t) := valueHolderL_apply _ _ _
    have h2 : ∀ i, dw_dx i (slabMk x t) =
        spatialFDerivL dw (slabMk x t) (EuclideanSpace.single i 1) := fun i ↦ by
      dsimp only [dw_dx]
      rw [HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply, spatialFDerivHolderL_apply]
    simpa only [h1, h2] using hdw_eq
  rw [← smul_eq_mul, ← map_smul, interior_diffQuot_hdiff_jet (W L k) s x t, hdw_jet4, map_add,
    map_add, map_smul, smul_eq_mul, hB₁_in x hp_in t, mul_comm (dw_val _), map_sum, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul, hB₂_in x hp_in t, ha_in x hp_in t]
  exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma interior_diffQuot_hterm2 {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_out : ℝ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (s : Fin n) {h : ℝ}
    (dF₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF_R : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdF₁_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      dF₁ (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t) (0, 1, 0, 0) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 1, 0, 0)))
    (hdF₂_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i,
      dF₂ i (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t)
           (0, 0, EuclideanSpace.single i 1, 0) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, EuclideanSpace.single i 1, 0)))
    (hdFR_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i j,
      dF_R i j (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t)
           (0, 0, 0, Matrix.single i j 1) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, 0, Matrix.single i j 1)))
    (w_sh_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_val_eq : ∀ p, w_sh_val p =
      (W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)))
    (w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_dx_eq : ∀ i p, w_sh_dx i p =
      spatialFDerivL (W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1))
    (w_sh_dxx : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_dxx_eq : ∀ i j p, w_sh_dxx i j p =
      spatialSecondFDerivL (W L k)
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ (Fin n)} (hp_in : x ∈ closedBall x₀ r_out) (t : Icc (0 : ℝ) τ) :
    let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
    let L₁ := fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • e_s) t)
    let L₀ := fderiv ℝ F_ext (bootJetOf (W [] 0) x t)
    h⁻¹ * (L₁ - L₀) (0, jet4Of (W L k) (x + h • e_s) t) =
      dF₁ (slabMk x t) * w_sh_val (slabMk x t) +
      ∑ i : Fin n, dF₂ i (slabMk x t) * w_sh_dx i (slabMk x t) +
      ∑ i : Fin n, ∑ j : Fin n, dF_R i j (slabMk x t) * w_sh_dxx i j (slabMk x t) := by
  intro e_s L₁ L₀
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hsh_jet4 : ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (W L k) (x + h • e_s) t) =
      w_sh_val (slabMk x t) • B₁_v + ∑ i : Fin n, w_sh_dx i (slabMk x t) • B₂_v i +
      ∑ i : Fin n, ∑ j : Fin n, w_sh_dxx i j (slabMk x t) • v_R i j := by
    refine (interior_decomp_jet4 (W L k) (x + h • e_s) t).trans ?_
    congr 1
    · congr 1
      · exact congrArg (· • B₁_v) (by rw [hw_sh_val_eq, space_slabMk, slabTime_slabMk])
      · exact Finset.sum_congr rfl fun i _ ↦
          congrArg (· • B₂_v i) (by rw [hw_sh_dx_eq, space_slabMk, slabTime_slabMk])
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (· • v_R i j) (by rw [hw_sh_dxx_eq, space_slabMk, slabTime_slabMk])
  have hL_split : (L₁ - L₀) (0, jet4Of (W L k) (x + h • e_s) t) =
      (L₁ - L₀) (w_sh_val (slabMk x t) • B₁_v) +
      (L₁ - L₀) (∑ i : Fin n, w_sh_dx i (slabMk x t) • B₂_v i) +
      (L₁ - L₀) (∑ i : Fin n, ∑ j : Fin n, w_sh_dxx i j (slabMk x t) • v_R i j) := by
    rw [hsh_jet4, map_add, map_add]
  rw [hL_split, map_sum, map_sum, map_smul, smul_eq_mul, mul_add, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  rw [show h⁻¹ * (w_sh_val (slabMk x t) * (L₁ - L₀) B₁_v) =
      (h⁻¹ * (L₁ B₁_v - L₀ B₁_v)) * w_sh_val (slabMk x t) by
    rw [_root_.sub_apply]; ring, ← hdF₁_in x hp_in t]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, _root_.sub_apply, ← mul_assoc,
        mul_comm h⁻¹ _, mul_assoc, mul_comm (w_sh_dx i _), ← hdF₂_in x hp_in t i]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, _root_.sub_apply, ← mul_assoc,
        mul_comm h⁻¹ _, mul_assoc, mul_comm (w_sh_dxx i j _), ← hdFR_in x hp_in t i j]

private lemma interior_diffQuot_pde_eq {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (hα1' : (1 / 2 : ℝ≥0) ≤ 1) {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_out r_mid r_hi : ℝ}
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (w_succ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length) (s : Fin n)
    (hw_dt : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) = timeDerivL (W L k) (slabMk x t))
    (hw_pde : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) =
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t) +
        lowerPDEForcing F_ext k L hk (evalLowerGrid W L.length k x t))
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space) (hwχ_dt : ∀ p, timeDerivL w_χ p = 0)
    (dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {h : ℝ}
    (hshift_in_hi : ∀ x ∈ closedBall x₀ r_mid, x + h • EuclideanSpace.single s 1 ∈ ball x₀ r_hi)
    (dF₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF_R : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dG : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ha_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i j,
      a i j (slabMk x t) = fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, 0, Matrix.single i j 1))
    (hB₁_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      B₁ (slabMk x t) = fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 1, 0, 0))
    (hB₂_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i,
      B₂ i (slabMk x t) =
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, EuclideanSpace.single i 1, 0))
    (hdF₁_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      dF₁ (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t) (0, 1, 0, 0) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 1, 0, 0)))
    (hdF₂_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i,
      dF₂ i (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t)
           (0, 0, EuclideanSpace.single i 1, 0) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, EuclideanSpace.single i 1, 0)))
    (hdFR_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i j,
      dF_R i j (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t)
           (0, 0, 0, Matrix.single i j 1) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, 0, Matrix.single i j 1)))
    (hdG_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      dG (slabMk x t) = h⁻¹ *
        (lowerPDEForcing F_ext k L hk
           (evalLowerGrid W L.length k (x + h • EuclideanSpace.single s 1) t) -
         lowerPDEForcing F_ext k L hk (evalLowerGrid W L.length k x t)))
    (w_sh_val : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_val_eq : ∀ p, w_sh_val p =
      (W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)))
    (w_sh_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_dx_eq : ∀ i p, w_sh_dx i p =
      spatialFDerivL (W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1))
    (w_sh_dxx : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hw_sh_dxx_eq : ∀ i j p, w_sh_dxx i j p =
      spatialSecondFDerivL (W L k)
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ (Fin n)} (hp_in : x ∈ closedBall x₀ r_out)
    (hp_mid : x ∈ closedBall x₀ r_mid) (hp_hi : x ∈ ball x₀ r_hi)
    (t : Icc (0 : ℝ) τ) :
    let dw :=
      h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) - W L k)
    let dw_val := valueHolderL hα1' dw
    let dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
      fun i ↦ HolderSpace.compLeftL
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (spatialFDerivHolderL hα1' dw)
    let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ dw
    let commTerm : Fin n → Fin n →
        HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
      dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
    timeDerivL u_h (slabMk x t) -
        ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) *
          spatialSecondFDerivL u_h (slabMk x t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      χ x * (B₁ (slabMk x t) * dw_val (slabMk x t) +
        ∑ i : Fin n, B₂ i (slabMk x t) * dw_dx i (slabMk x t) +
        dF₁ (slabMk x t) * w_sh_val (slabMk x t) +
        ∑ i : Fin n, dF₂ i (slabMk x t) * w_sh_dx i (slabMk x t) +
        ∑ i : Fin n, ∑ j : Fin n, dF_R i j (slabMk x t) * w_sh_dxx i j (slabMk x t) +
        dG (slabMk x t)) -
      ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) * commTerm i j (slabMk x t) := by
  intro dw dw_val dw_dx u_h commTerm
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hp_shift : x + h • e_s ∈ ball x₀ r_hi := hshift_in_hi x hp_mid
  have hut : timeDerivL u_h (slabMk x t) = χ x * timeDerivL dw (slabMk x t) := by
    rw [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', hwχ_eq, hwχ_dt,
      zero_mul, add_zero]; simp
  have huxx : ∀ i j, spatialSecondFDerivL u_h (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      χ x * spatialSecondFDerivL dw (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        commTerm i j (slabMk x t) := fun i j ↦ by
    rw [ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂]
    simp only [commTerm, ContinuousLinearMap.mul_apply', HolderSpace.add_apply,
      HolderSpace.mul_apply, hwχ_eq, hdχ_hs, hddχ_hs, dw_dx, dw_val,
      HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply, valueHolderL_apply, space_slabMk,
      ContinuousLinearMap.apply_apply]
    ring
  have hdt_dw : timeDerivL dw (slabMk x t) =
      h⁻¹ * (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • e_s) t)
          (0, jet4Of (W L k) (x + h • e_s) t) -
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t)) +
      dG (slabMk x t) := by
    have hdt : timeDerivL dw (slabMk x t) =
        h⁻¹ * (timeDerivL (W L k) (slabMk (x + h • e_s) t) -
          timeDerivL (W L k) (slabMk x t)) := by
      simp [dw, e_s, HolderSpace.smul_apply, HolderSpace.sub_apply, timeDerivL_translateLIE,
        slabSpaceMap_slabMk, smul_eq_mul]
    rw [hdt, ← hw_dt _ hp_shift t, ← hw_dt _ hp_hi t, hw_pde _ hp_shift t, hw_pde _ hp_hi t,
      hdG_in x hp_in t]
    ring
  let L₁ := fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • e_s) t)
  let L₀ := fderiv ℝ F_ext (bootJetOf (W [] 0) x t)
  have h1 : L₁ (0, jet4Of (W L k) (x + h • e_s) t) - L₀ (0, jet4Of (W L k) x t) =
      L₀ ((0, jet4Of (W L k) (x + h • e_s) t) - (0, jet4Of (W L k) x t)) +
      (L₁ - L₀) (0, jet4Of (W L k) (x + h • e_s) t) := by
    rw [map_sub, _root_.sub_apply]; ring
  have hterm1 := interior_diffQuot_hterm1 hα1' W k L s a B₁ B₂ (h := h) ha_in hB₁_in hB₂_in hp_in t
  have hterm2 := interior_diffQuot_hterm2 W k L s dF₁ dF₂ dF_R hdF₁_in hdF₂_in hdFR_in
    w_sh_val hw_sh_val_eq w_sh_dx hw_sh_dx_eq w_sh_dxx hw_sh_dxx_eq hp_in t
  have hlin_split : h⁻¹ * (L₁ (0, jet4Of (W L k) (x + h • e_s) t) -
        L₀ (0, jet4Of (W L k) x t)) =
      B₁ (slabMk x t) * dw_val (slabMk x t) +
      ∑ i : Fin n, B₂ i (slabMk x t) * dw_dx i (slabMk x t) +
      ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) *
        spatialSecondFDerivL dw (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      dF₁ (slabMk x t) * w_sh_val (slabMk x t) +
      ∑ i : Fin n, dF₂ i (slabMk x t) * w_sh_dx i (slabMk x t) +
      ∑ i : Fin n, ∑ j : Fin n, dF_R i j (slabMk x t) * w_sh_dxx i j (slabMk x t) := by
    rw [h1, mul_add, hterm1, hterm2]; ring
  rw [hut, hdt_dw, hlin_split]
  have hsum_uxx : ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) *
      spatialSecondFDerivL u_h (slabMk x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      χ x * ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) *
        spatialSecondFDerivL dw (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i : Fin n, ∑ j : Fin n, a i j (slabMk x t) * commTerm i j (slabMk x t) := by
    simp_rw [huxx, mul_add, Finset.sum_add_distrib, mul_left_comm _ (χ x), ← Finset.mul_sum]
  rw [hsum_uxx]; ring

private lemma interior_diffQuot_hu_est {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (hα1' : (1 / 2 : ℝ≥0) ≤ 1) {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_out r_cut r_mid r_hi : ℝ}
    (hrc1 : r_out < r_cut) (hrc2 : r_cut < r_mid) (hrc3 : r_mid < r_hi)
    (W : List (Fin n) → ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (w_succ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length) (s : Fin n)
    (hw_dt : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) = timeDerivL (W L k) (slabMk x t))
    (hw_pde : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      w_succ (slabMk x t) =
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t) +
        lowerPDEForcing F_ext k L hk (evalLowerGrid W L.length k x t))
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space) (hwχ_dt : ∀ p, timeDerivL w_χ p = 0)
    (χ_hs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space)
    (dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {h h₀ : ℝ} (hh_ne : h ≠ 0) (hh_le : |h| ≤ h₀)
    (hshift_in_hi : ∀ x ∈ closedBall x₀ r_mid, x + h • EuclideanSpace.single s 1 ∈ ball x₀ r_hi)
    (dF₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF₂ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dF_R : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dG : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ha_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i j,
      a i j (slabMk x t) = fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, 0, Matrix.single i j 1))
    (hB₁_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      B₁ (slabMk x t) = fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 1, 0, 0))
    (hB₂_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i,
      B₂ i (slabMk x t) =
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, EuclideanSpace.single i 1, 0))
    (hdF₁_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      dF₁ (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t) (0, 1, 0, 0) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 1, 0, 0)))
    (hdF₂_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i,
      dF₂ i (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t)
           (0, 0, EuclideanSpace.single i 1, 0) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, EuclideanSpace.single i 1, 0)))
    (hdFR_in : ∀ x ∈ closedBall x₀ r_out, ∀ t i j,
      dF_R i j (slabMk x t) = h⁻¹ *
        (fderiv ℝ F_ext (bootJetOf (W [] 0) (x + h • EuclideanSpace.single s 1) t)
           (0, 0, 0, Matrix.single i j 1) -
         fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, 0, 0, Matrix.single i j 1)))
    (hdG_in : ∀ x ∈ closedBall x₀ r_out, ∀ t,
      dG (slabMk x t) = h⁻¹ *
        (lowerPDEForcing F_ext k L hk
           (evalLowerGrid W L.length k (x + h • EuclideanSpace.single s 1) t) -
         lowerPDEForcing F_ext k L hk (evalLowerGrid W L.length k x t)))
    {C_par C_init C_dG C_dF₁ w_sh_bd M_u : ℝ} (hCpar_pos : 0 < C_par)
    {C_dF₂ : Fin n → ℝ} {C_dF_R : Fin n → Fin n → ℝ}
    (hdF₁_norm : ‖dF₁‖ ≤ C_dF₁) (hdF₂_norm : ∀ i, ‖dF₂ i‖ ≤ C_dF₂ i)
    (hdFR_norm : ∀ i j, ‖dF_R i j‖ ≤ C_dF_R i j) (hdG_norm : ‖dG‖ ≤ C_dG)
    (hCinit_le : ‖ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩
      (ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
        (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) -
          W L k)))‖ ≤ C_init)
    (hw_sh_bd_eq : w_sh_bd = 24 * ‖W L k‖ + h₀ * (25 * ‖W L k‖ + 1))
    (hMu_eq : M_u = C_par * (‖χ_hs‖ * (‖B₁‖ * (25 * ‖W L k‖ + 1) +
        ∑ i : Fin n, ‖B₂ i‖ * (25 * ‖W L k‖ + 1) +
        C_dF₁ * w_sh_bd + ∑ i : Fin n, C_dF₂ i * w_sh_bd +
        ∑ i : Fin n, ∑ j : Fin n, C_dF_R i j * ‖W L k‖ + C_dG) +
      (∑ i : Fin n, ∑ j : Fin n,
        ‖a i j‖ * (‖dχ_hs i‖ * (25 * ‖W L k‖ + 1) + ‖dχ_hs j‖ * (25 * ‖W L k‖ + 1) +
          ‖ddχ_hs i j‖ * (25 * ‖W L k‖ + 1))) + C_init) + 1)
    (hpar_bound : ∀ (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
        (rhs : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      euclideanParabolicOperatorL hα1' a 0 0 u = rhs →
      ‖u‖ ≤ C_par * (‖rhs‖ +
        ‖ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u‖)) :
    ‖ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
      (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) -
        W L k))‖ ≤ M_u := by
  let ev_fn : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  let dw := h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) - W L k)
  let dw_val := valueHolderL hα1' dw
  let dw_dx : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i ↦ HolderSpace.compLeftL (ev_fn i) (spatialFDerivHolderL hα1' dw)
  have hdw_val_bd : ‖dw_val‖ ≤ 25 * ‖W L k‖ + 1 :=
    (diffQuotSpatial_val_norm_le hα1' hτ s hh_ne (W L k)).trans (by linarith)
  have hdw_dx_bd : ∀ i, ‖dw_dx i‖ ≤ 25 * ‖W L k‖ + 1 := fun i ↦
    (diffQuotSpatial_dx_norm_le hα1' hτ s hh_ne (W L k) i).trans
      (by linarith [norm_nonneg (W L k)])
  let w_sh_val := valueHolderL hα1' (W L k) + h • dw_val
  have hw_sh_val_eq : ∀ p,
      w_sh_val p = (W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) :=
    fun p ↦ by
      have hs : slabSpaceMap (IsometryEquiv.addRight (h • EuclideanSpace.single s 1)) p =
          slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p) := by
        nth_rw 1 [← slabMk_space_slabTime p]
        rw [slabSpaceMap_slabMk, IsometryEquiv.addRight_apply]
      have hdw_p : dw p = h⁻¹ *
          ((W L k) (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) -
            (W L k) p) := by
        simp [dw, translateLIE_apply, hs, smul_eq_mul]
      rw [HolderSpace.add_apply, HolderSpace.smul_apply, valueHolderL_apply, valueHolderL_apply,
        hdw_p, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul, add_sub_cancel]
  have hw_sh_val_bd : ‖w_sh_val‖ ≤ w_sh_bd := by
    have hvw : ‖valueHolderL hα1' (W L k)‖ ≤ 24 * ‖W L k‖ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans
        (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1' (W L k))
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, hw_sh_bd_eq]
    exact add_le_add hvw (mul_le_mul hh_le hdw_val_bd (norm_nonneg _) ((abs_nonneg h).trans hh_le))
  obtain ⟨w_sh_dx, hw_sh_dx_eq, hw_sh_dx_bd⟩ := interior_shifted_dx_data s hh_ne hh_le (W L k) hα1'
  obtain ⟨w_sh_dxx, hw_sh_dxx_eq, hw_sh_dxx_bd⟩ := interior_shifted_dxx_data s h (W L k)
  let commTerm : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
  let rhs_h : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
      dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
      ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG) -
      ∑ i : Fin n, ∑ j : Fin n, a i j * commTerm i j
  let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ dw
  have hPu_eq : euclideanParabolicOperatorL hα1' a 0 0 u_h = rhs_h := by
    ext p; obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [euclideanParabolicOperatorL_apply]
    simp only [rhs_h, HolderSpace.zero_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.sum_apply,
      HolderSpace.add_apply, hχhs_eq, space_slabMk]
    by_cases hp_in : x ∈ closedBall x₀ r_out
    · have hp_cut : x ∈ closedBall x₀ r_cut := closedBall_subset_closedBall hrc1.le hp_in
      exact interior_diffQuot_pde_eq hα1' W w_succ k L hk s hw_dt hw_pde w_χ hwχ_eq hwχ_dt dχ_hs
        hdχ_hs ddχ_hs hddχ_hs a B₁ B₂ hshift_in_hi dF₁ dF₂ dF_R dG ha_in hB₁_in hB₂_in
        hdF₁_in hdF₂_in hdFR_in hdG_in w_sh_val hw_sh_val_eq w_sh_dx hw_sh_dx_eq w_sh_dxx
        hw_sh_dxx_eq hp_in (closedBall_subset_closedBall hrc2.le hp_cut)
        (closedBall_subset_ball (hrc2.trans hrc3) hp_cut) t
    · have hopen : IsOpen (closedBall x₀ r_out)ᶜ := isClosed_closedBall.isOpen_compl
      have hdx_on : ∀ y ∉ closedBall x₀ r_out, spatialFDerivL w_χ (slabMk y t) = 0 := fun y hy ↦ by
        have hevy : (fun z ↦ w_χ (slabMk z t)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ (hwχ_eq (slabMk z t)).trans (by
            simpa [space_slabMk] using image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hχ_supp hm))
        rw [← (w_χ.hasSpatialFDerivAt t y).fderiv, hevy.fderiv_eq, fderiv_const_apply]
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp_in (hχ_supp hm)
      have hdx_wx : spatialFDerivL w_χ (slabMk x t) = 0 := hdx_on x hp_in
      have hdxx_wx : spatialSecondFDerivL w_χ (slabMk x t) = 0 := by
        have hev : (fun y ↦ spatialFDerivL w_χ (slabMk y t)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds hp_in) hdx_on
        rw [← (w_χ.hasSpatialSecondFDerivAt t x).fderiv, hev.fderiv_eq, fderiv_const_apply]
      have hdχ0 : ∀ i, dχ_hs i (slabMk x t) = 0 := fun i ↦ by rw [hdχ_hs, hdx_wx]; rfl
      have hddχ0 : ∀ i j, ddχ_hs i j (slabMk x t) = 0 := fun i j ↦ by rw [hddχ_hs, hdxx_wx]; rfl
      have hut0 : timeDerivL u_h (slabMk x t) = 0 := by
        rw [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂, ContinuousLinearMap.mul_apply',
          ContinuousLinearMap.mul_apply', hwχ_eq, space_slabMk, hχ0, hwχ_dt]; ring
      have huxx0 : ∀ i j, spatialSecondFDerivL u_h (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := fun i j ↦ by
        rw [ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂]
        simp [hwχ_eq, hχ0, hdx_wx, hdxx_wx]
      have hcomm0 : ∀ i j, commTerm i j (slabMk x t) = 0 :=
        fun i j ↦ by simp [commTerm, hdχ0, hddχ0]
      simp [hut0, huxx0, hχ0, hcomm0]
  have hrhs_bd : ‖rhs_h‖ ≤ M_u / C_par - C_init - 1 / C_par := by
    have h1 : ‖χ_hs * (B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i +
        dF₁ * w_sh_val + ∑ i : Fin n, dF₂ i * w_sh_dx i +
        ∑ i : Fin n, ∑ j : Fin n, dF_R i j * w_sh_dxx i j + dG)‖ ≤
        ‖χ_hs‖ * (‖B₁‖ * (25 * ‖W L k‖ + 1) + ∑ i : Fin n, ‖B₂ i‖ * (25 * ‖W L k‖ + 1) +
          C_dF₁ * w_sh_bd + ∑ i : Fin n, C_dF₂ i * w_sh_bd +
          ∑ i : Fin n, ∑ j : Fin n, C_dF_R i j * ‖W L k‖ + C_dG) := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdw_val_bd (norm_nonneg _)))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hdw_dx_bd i) (norm_nonneg _))))))
          ((norm_mul_le _ _).trans (mul_le_mul hdF₁_norm hw_sh_val_bd (norm_nonneg _)
            ((norm_nonneg _).trans hdF₁_norm)))))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul_le _ _).trans
            (mul_le_mul (hdF₂_norm i) ((hw_sh_dx_bd i).trans_eq hw_sh_bd_eq.symm)
              (norm_nonneg _) ((norm_nonneg _).trans (hdF₂_norm i)))))))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
            (mul_le_mul (hdFR_norm i j) (hw_sh_dxx_bd i j) (norm_nonneg _)
              ((norm_nonneg _).trans (hdFR_norm i j))))))))
        hdG_norm)
    have h2 : ‖∑ i : Fin n, ∑ j : Fin n, a i j * commTerm i j‖ ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖a i j‖ * (‖dχ_hs i‖ * (25 * ‖W L k‖ + 1) +
          ‖dχ_hs j‖ * (25 * ‖W L k‖ + 1) + ‖ddχ_hs i j‖ * (25 * ‖W L k‖ + 1)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_
          (norm_nonneg _))))
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd j) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd i) (norm_nonneg _)))))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdw_val_bd (norm_nonneg _))))
    calc ‖rhs_h‖ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = M_u / C_par - C_init - 1 / C_par := by rw [hMu_eq]; field_simp; ring
  have hu_le : ‖u_h‖ ≤ C_par * (‖rhs_h‖ + C_init) :=
    (hpar_bound u_h rhs_h hPu_eq).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right hCinit_le _) hCpar_pos.le)
  have hrhs_add : C_par * (‖rhs_h‖ + C_init) ≤ M_u := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith [hrhs_bd] :
      ‖rhs_h‖ + C_init ≤ M_u / C_par - 1 / C_par) hCpar_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hCpar_pos.ne', mul_div_cancel₀ _ hCpar_pos.ne'] at h2; linarith
  have hu_eq : ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
      (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) -
        W L k)) = u_h := rfl
  rw [hu_eq]
  exact hu_le.trans hrhs_add

private lemma interior_diffQuot_limit {n : ℕ} {τ : ℝ} {hτ : 0 < τ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_in r_out h₀ M_u : ℝ}
    (hr2 : r_in < r_out) (hh₀_pos : 0 < h₀) (hMu_nn : 0 ≤ M_u)
    (hα1' : (1 / 2 : ℝ≥0) ≤ 1)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ_supp : tsupport χ ⊆ closedBall x₀ r_out)
    (hχ_1 : ∀ x ∈ closedBall x₀ r_in, χ x = 1)
    (w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n)
    (hu_bd : ∀ {h : ℝ}, 0 < |h| → |h| ≤ h₀ →
      ‖ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
        (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) w - w))‖ ≤ M_u) :
    ∃ w_new : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∀ x ∈ closedBall x₀ r_in, ∀ t : Icc (0 : ℝ) τ,
        w_new (slabMk x t) = spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1) := by
  let h_seq : ℕ → ℝ := fun m ↦ h₀ / (m + 1)
  have hh_pos : ∀ m, 0 < h_seq m := fun m ↦ by positivity
  have hh_le : ∀ m, h_seq m ≤ h₀ :=
    fun m ↦ div_le_self hh₀_pos.le (by exact_mod_cast Nat.succ_pos m)
  let W_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
    fun m ↦ ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
      ((h_seq m)⁻¹ •
        (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h_seq m • EuclideanSpace.single s 1) w - w))
  have hW_bd : ∀ m, ‖W_seq m‖ ≤ M_u := fun m ↦ by
    dsimp only [W_seq]
    exact hu_bd (by rw [abs_of_pos (hh_pos m)]; exact hh_pos m)
      (by rw [abs_of_pos (hh_pos m)]; exact hh_le m)
  have hW_supp : ∀ m, ∀ x ∉ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ,
      W_seq m (slabMk x t) = 0 := fun m x hx t ↦ by
    dsimp only [W_seq]; rw [ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', hwχ_eq, space_slabMk,
      image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hχ_supp hmem)), zero_mul]
  let g_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x tr ↦
    if ht : tr ∈ Icc (0 : ℝ) τ then
      χ x * spatialFDerivL w (slabMk x ⟨tr, ht⟩) (EuclideanSpace.single s 1)
    else 0
  have hW_lim : ∀ x ∈ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ,
      Tendsto (fun m ↦ W_seq m (slabMk x t)) atTop (𝓝 (g_lim x t)) := fun x _ t ↦ by
    dsimp only [g_lim]; simp only [t.property, ↓reduceDIte]
    have hdiff : Tendsto (fun m ↦ (h_seq m)⁻¹ *
          (w (slabMk (x + h_seq m • EuclideanSpace.single s 1) t) - w (slabMk x t))) atTop
        (𝓝 (spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1))) := by
      have h1 : Tendsto h_seq atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall hh_pos)
      have hl : HasDerivAt (fun r : ℝ ↦ x + r • EuclideanSpace.single s (1 : ℝ))
          (EuclideanSpace.single s 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single s (1 : ℝ))).const_add x
      have hf : HasFDerivAt (fun y ↦ w (slabMk y t)) (spatialFDerivL w (slabMk x t))
          (x + (0 : ℝ) • EuclideanSpace.single s (1 : ℝ)) := by
        simpa using w.hasSpatialFDerivAt t x
      have hd : HasDerivAt (fun r : ℝ ↦ w (slabMk (x + r • EuclideanSpace.single s 1) t))
          (spatialFDerivL w (slabMk x t) (EuclideanSpace.single s 1)) 0 := by
        simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hl
      exact (hd.tendsto_slope_zero_right.comp h1).congr fun m ↦ by simp [smul_eq_mul]
    refine (tendsto_const_nhds.mul hdiff).congr fun m ↦ ?_
    simp [W_seq, ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχ_eq, translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul]; ring
  obtain ⟨w_new, hw_new⟩ := exists_parabolicC2_limit_of_uniform_compactSupport hτ hMu_nn
    W_seq hW_bd hW_supp hW_lim
  refine ⟨w_new, fun x hx t ↦ ?_⟩
  have h1 := hw_new x (closedBall_subset_closedBall hr2.le hx) t
  dsimp only [g_lim] at h1; simp only [t.property, ↓reduceDIte] at h1; rw [h1, hχ_1 x hx, one_mul]

private lemma exists_fderiv2_global_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} (hH_cd : ContDiff ℝ ∞ H) (hH_cs : HasCompactSupport H) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂ := by
  have hbd : ∀ {G : Type} [NormedAddCommGroup G] (g : E → G),
      Continuous g → HasCompactSupport g → ∃ M ≥ 0, ∀ q, ‖g q‖ ≤ M := fun g hcg hcs ↦ by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨q₀, -, hq₀⟩ := hcs.isCompact.exists_isMaxOn hne hcg.continuousOn.norm
      exact ⟨max 0 ‖g q₀‖, le_max_left _ _, fun q ↦ by
        by_cases hq : q ∈ tsupport g
        · exact (hq₀ hq).trans (le_max_right _ _)
        · simp [image_eq_zero_of_notMem_tsupport hq]⟩
    · exact ⟨0, le_rfl, fun q ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hne ⟨q, h⟩]⟩
  exact hbd _
    ((hH_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    ((hH_cs.fderiv ℝ).fderiv ℝ)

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

/-- Higher-order interior difference-quotient bootstrap step for `(k, L) ≠ (0, [])`. -/
theorem interior_diffQuot_step
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    {τ : ℝ} (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_in r_out r_hi : ℝ}
    (hr1 : 0 < r_in) (hr2 : r_in < r_out) (hr3 : r_out < r_hi)
    (W W_succ : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (k : ℕ) (L : List (Fin n)) (hk : k = 0 → 0 < L.length)
    (hw_dt : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      W_succ L k (slabMk x t) = timeDerivL (W L k) (slabMk x t))
    (hw_pde : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      W_succ L k (slabMk x t) =
        fderiv ℝ F_ext (bootJetOf (W [] 0) x t) (0, jet4Of (W L k) x t) +
        lowerPDEForcing F_ext k L hk (evalLowerGrid W L.length k x t))
    (hw₀_mem : ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ, bootJetOf (W [] 0) x t ∈ K_tube)
    (hw_init : ∀ x ∈ ball x₀ r_hi,
      ContDiffAt ℝ ∞ (fun y ↦ (W L k) (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) x)
    (hw_d0 : ∀ p : Fin n, ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
      W [p] 0 (slabMk x t) = spatialFDerivL (W [] 0) (slabMk x t) (EuclideanSpace.single p 1))
    (hw_dA : ∀ (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n) (j : Fin k) (p : Fin n),
      ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
        W (p :: List.ofFn σ) j.val (slabMk x t) =
          spatialFDerivL (W (List.ofFn σ) j.val) (slabMk x t) (EuclideanSpace.single p 1))
    (hw_dB : ∀ (l : Fin L.length) (σ : Fin l.val → Fin n) (p : Fin n),
      ∀ x ∈ ball x₀ r_hi, ∀ t : Icc (0 : ℝ) τ,
        W (p :: List.ofFn σ) k (slabMk x t) =
          spatialFDerivL (W (List.ofFn σ) k) (slabMk x t) (EuclideanSpace.single p 1))
    (s : Fin n) :
    ∃ w_new : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∀ x ∈ closedBall x₀ r_in, ∀ t : Icc (0 : ℝ) τ,
        w_new (slabMk x t) = spatialFDerivL (W L k) (slabMk x t) (EuclideanSpace.single s 1) := by
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hα1' : (1 / 2 : ℝ≥0) ≤ 1 := hα1.le
  let w_succ := W_succ L k
  let w₀ := W [] 0
  let r_cut : ℝ := (2 * r_out + r_hi) / 3
  let r_mid : ℝ := (r_out + 2 * r_hi) / 3
  have hrc1 : r_out < r_cut := by dsimp only [r_cut]; linarith
  have hrc2 : r_cut < r_mid := by dsimp only [r_cut, r_mid]; linarith
  have hrc3 : r_mid < r_hi := by dsimp only [r_mid]; linarith
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, _, hχ_1, _⟩ := exists_smooth_radial_cutoff x₀ hr1.le hr2
  obtain ⟨χ_m, hχm_cd, hχm_cs, hχm_supp, hχm_01, hχm_1, _⟩ :=
    exists_smooth_radial_cutoff x₀ (hr1.trans hr2).le hrc1
  obtain ⟨χ_s, hχs_cd, hχs_cs, hχs_supp, hχs_01, hχs_1, _⟩ :=
    exists_smooth_radial_cutoff x₀ (hr1.trans (hr2.trans hrc1)).le hrc2
  obtain ⟨η, hη_cd, _, hη_one, hη_cs, _⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hχη_cd : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ χ z.1 * η z.2) :=
    ((hχ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_snd)).of_le (by simp)
  obtain ⟨_, _, hwχ_ex⟩ := exists_norm_le_comp_coords (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (α := (1 / 2 : ℝ≥0)) hα1' hχη_cd
    (HasCompactSupport.of_support_subset_isCompact (hχ_cs.isCompact.prod hη_cs.isCompact)
      fun z hz ↦ by
        rw [mem_support, ne_eq, mul_eq_zero, not_or] at hz
        exact ⟨subset_tsupport χ hz.1, subset_tsupport η hz.2⟩)
  obtain ⟨w_χ, hwχ_eq'⟩ :
      ∃ w_χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ∀ p, valueL w_χ p = χ (p.val.space - 0) * η (p.val.time - 0) :=
    let ⟨g, hg, _⟩ := hwχ_ex (0, 0) 0 τ hτ; ⟨g, hg⟩
  have hwχ_eq : ∀ p, w_χ p = χ p.val.space := fun p ↦ by
    rw [hwχ_eq' p]
    simp only [sub_zero, ← coe_slabTime,
      show η (slabTime p).val = 1 from interior_subset (hη_one (slabTime p).property), mul_one]
  have hwχ_dt : ∀ p, timeDerivL w_χ p = 0 := fun p ↦ by
    have hd1 := w_χ.hasTimeDerivWithinAt p.val.space (slabTime p)
    rw [show timeExtension hτ.le (⇑(valueL w_χ)) p.val.space = fun _ ↦ χ p.val.space from
      funext fun t ↦ by simp [timeExtension_def, hwχ_eq], slabMk_space_slabTime] at hd1
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hτ _ (slabTime p).property) hd1
      (hasDerivWithinAt_const _ _ _)
  obtain ⟨χ_hs, hχhs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχ_cd hχ_cs
  obtain ⟨χm_hs, hχmhs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχm_cd hχm_cs
  obtain ⟨χs_hs, hχshs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1' hτ hχs_cd hχs_cs
  let dχ_hs : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i ↦ HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1' w_χ)
  let ddχ_hs : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
      (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
        (spatialSecondFDerivL w_χ))
  obtain ⟨C_init, hCinit_nn, hCinit⟩ := norm_spatialTrace_cutoff_diffQuot_le hα1' hτ
    (hr1.trans hr2) (hrc1.trans hrc2) hrc3 hχ_cd hχ_supp w_χ (fun p ↦ hwχ_eq p) (W L k) hw_init s
  obtain ⟨M₂, hM₂, hF_bd2⟩ := exists_fderiv2_global_bound hF_cd hF_cs
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let h₀ : ℝ := min ((r_hi - r_mid) / 2) ((r_mid - r_cut) / 2)
  have hh₀_pos : 0 < h₀ := lt_min (by linarith) (by linarith)
  have hh₀_1 : h₀ ≤ (r_hi - r_mid) / 2 := min_le_left _ _
  let R_x : ℝ := ‖x₀‖ + r_mid + 2 + h₀
  have hRx_nn : 0 ≤ R_x := by linarith [norm_nonneg x₀, hr1, hr2, hrc1, hrc2, hh₀_pos]
  let R_Y₀ : ℝ := R_x + ((n : ℝ) + 2) * ‖w₀‖
  have hRY₀_nn : 0 ≤ R_Y₀ := by positivity
  let H_Y₀_raw : ℝ := 1 + ((n : ℝ) + 6) * ‖w₀‖
  let H_Y₀ : ℝ := 2 * R_Y₀ + ‖χs_hs‖ * R_Y₀ + H_Y₀_raw
  have hHY₀_nn : 0 ≤ H_Y₀ := by positivity
  have hboot_loc : ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ h₀ →
      (∀ p, ‖χ_s p.val.space • bootJetOf w₀ (p.val.space + v) (slabTime p)‖ ≤ R_Y₀) ∧
      (∀ p q, ‖χ_s p.val.space • bootJetOf w₀ (p.val.space + v) (slabTime p) -
          χ_s q.val.space • bootJetOf w₀ (q.val.space + v) (slabTime q)‖ ≤
        H_Y₀ * dist p q ^ (1 / 2 : ℝ)) := fun _ hv ↦
    interior_bootJet_loc_bound x₀ hRx_nn (by dsimp only [R_x]; linarith) hRY₀_nn (by positivity)
      χs_hs χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp w₀ rfl rfl rfl hv
  let Y₀_loc : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun p ↦ χ_s p.val.space • bootJetOf w₀ p.val.space (slabTime p)
  have hY₀_loc := hboot_loc 0 (by simp [hh₀_pos.le])
  simp only [add_zero] at hY₀_loc
  have hF_dir_hs : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      ∃ fv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ p, fv p = fderiv ℝ F_ext (Y₀_loc p) v) := fun v ↦
    let ⟨fv, hfv, _⟩ := fderiv_apply_holderSpace hα hM₂ hRY₀_nn hHY₀_nn
      (fun _ _ ↦ hF_cd.contDiffAt.of_le (by simp)) (fun q _ ↦ hF_bd2 q) Y₀_loc hY₀_loc.1
      (fun p q ↦ by rw [coe_half_nnreal]; exact hY₀_loc.2 p q) v
    ⟨fv, hfv⟩
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  choose A_hs hA_eq using fun i j ↦ hF_dir_hs (v_R i j)
  obtain ⟨B₁, hB₁_eq⟩ := hF_dir_hs B₁_v
  choose B₂ hB₂_eq using fun i ↦ hF_dir_hs (B₂_v i)
  let a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    χm_hs * A_hs i j + (if i = j then lam₁ else 0) • (1 - χm_hs)
  let M_a_coeff : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖a i j‖ + 1
  have ha_norm : ∀ i j, ‖a i j‖ ≤ M_a_coeff := fun i j ↦ by
    have := (Finset.single_le_sum (f := fun j' : Fin n ↦ ‖a i j'‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j', ‖a i' j'‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    dsimp only [M_a_coeff]; linarith
  have ha_par : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam₁ * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ∧
      (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam₁ * ‖ξ‖ ^ 2 :=
    interior_blended_coeff_par hF_cd hLam₁ hK_par (hrc2.trans hrc3) w₀ hw₀_mem χ_m χm_hs
      (fun p ↦ hχmhs_eq p) hχm_01 hχm_supp χ_s hχs_1 Y₀_loc (fun _ ↦ rfl) A_hs hA_eq a
      (fun _ _ ↦ rfl)
  obtain ⟨C_par, hCpar_pos, hCpar⟩ := exists_norm_euclideanCauchyDataCLE_symm_le
    (ι := Fin n) hα hα1 hlam₁ Lam₁ (by positivity : 0 ≤ M_a_coeff) (sub_nonneg.2 hτ.le)
  let G_map := lowerPDEForcing F_ext k L hk
  have hG_cd : ContDiff ℝ ∞ G_map := contDiff_lowerPDEForcing hF_cd k L hk
  let M_d0 : ℝ := 1 + ((n : ℝ) + 2) * ‖W [s] 0‖
  let H_d0_raw : ℝ := ((n : ℝ) + 6) * ‖W [s] 0‖
  let H_d0 : ℝ := 2 * M_d0 + ‖χs_hs‖ * M_d0 + H_d0_raw
  have hMd0_nn : 0 ≤ M_d0 := by positivity
  have hHd0_nn : 0 ≤ H_d0 := by dsimp only [H_d0, H_d0_raw]; positivity
  obtain ⟨M_norm_W, hMW_nn, hW_mem_le_A, hW_mem_le_B⟩ := interior_grid_norm_bounds W k L s
  let R_G : ℝ := R_x + ((n : ℝ) + 2) * M_norm_W
  have hRG_nn : 0 ≤ R_G := add_nonneg hRx_nn (mul_nonneg (by positivity) hMW_nn)
  let H_G_raw : ℝ := 1 + ((n : ℝ) + 6) * M_norm_W
  have hHG_raw_nn : 0 ≤ H_G_raw := by dsimp only [H_G_raw]; positivity
  let H_G : ℝ := 2 * R_G + ‖χs_hs‖ * R_G + H_G_raw
  have hHG_nn : 0 ≤ H_G := by dsimp only [H_G]; positivity
  let M_dG : ℝ := 1 + ((n : ℝ) + 2) * M_norm_W
  let H_dG_raw : ℝ := ((n : ℝ) + 6) * M_norm_W
  let H_dG : ℝ := 2 * M_dG + ‖χs_hs‖ * M_dG + H_dG_raw
  have hMdG_nn : 0 ≤ M_dG := add_nonneg zero_le_one (mul_nonneg (by positivity) hMW_nn)
  have hHdG_nn : 0 ≤ H_dG := by dsimp only [H_dG, H_dG_raw]; positivity
  obtain ⟨M₁_G, M₂_G, hM₁G, hM₂G, hG_d1, hG_d2⟩ := contDiff_closedBall_bounds hG_cd R_G hRG_nn
  obtain ⟨M₂_f, M₃_f, hM₂f, hM₃f, hF_dF_bound⟩ :=
    exists_fderiv_apply_closedBall_bounds (R := R_Y₀) hRY₀_nn
      fun _ _ ↦ hF_cd.contDiffAt.of_le (by simp)
  let C_dF_of : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ := fun v ↦
    (M₂_f * ‖v‖) * M_d0 + (M₃_f * ‖v‖) * M_d0 * H_Y₀ + (M₂_f * ‖v‖) * H_d0
  let C_dG : ℝ := M₁_G * M_dG + M₂_G * M_dG * H_G + M₁_G * H_dG
  let w_sh_bd : ℝ := 24 * ‖W L k‖ + h₀ * (25 * ‖W L k‖ + 1)
  let M_u : ℝ := C_par * (‖χ_hs‖ * (‖B₁‖ * (25 * ‖W L k‖ + 1) +
      ∑ i : Fin n, ‖B₂ i‖ * (25 * ‖W L k‖ + 1) +
      C_dF_of B₁_v * w_sh_bd + ∑ i : Fin n, C_dF_of (B₂_v i) * w_sh_bd +
      ∑ i : Fin n, ∑ j : Fin n, C_dF_of (v_R i j) * ‖W L k‖ + C_dG) +
    (∑ i : Fin n, ∑ j : Fin n,
      ‖a i j‖ * (‖dχ_hs i‖ * (25 * ‖W L k‖ + 1) + ‖dχ_hs j‖ * (25 * ‖W L k‖ + 1) +
        ‖ddχ_hs i j‖ * (25 * ‖W L k‖ + 1))) + C_init) + 1
  have hMu_nn : 0 ≤ M_u := by
    have hCdF : ∀ v, 0 ≤ C_dF_of v := fun v ↦ by dsimp only [C_dF_of, H_d0, H_d0_raw]; positivity
    have hCdG : 0 ≤ C_dG := by dsimp only [C_dG, H_G, H_G_raw, H_dG, H_dG_raw]; positivity
    have hwsh : 0 ≤ w_sh_bd := by dsimp only [w_sh_bd]; positivity
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hCdF (B₂_v i)) hwsh
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_nonneg
      fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg (hCdF (v_R i j)) (norm_nonneg (W L k))
    have := hCdF B₁_v; dsimp only [M_u]; positivity
  have hu_bd : ∀ {h : ℝ}, 0 < |h| → |h| ≤ h₀ →
      ‖ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1' w_χ
        (h⁻¹ • (translateLIE (1 / 2 : ℝ≥0) ℝ hτ (h • EuclideanSpace.single s 1) (W L k) -
          W L k))‖ ≤ M_u := by
    intro h hh hh_le
    have hh_ne : h ≠ 0 := abs_pos.mp hh
    have hshift_in_hi : ∀ x ∈ closedBall x₀ r_mid, ∀ θ ∈ Icc (0 : ℝ) 1,
        x + (θ * h) • e_s ∈ ball x₀ r_hi := fun x hx θ hθ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_ball, dist_eq_norm]
      calc ‖(x + (θ * h) • e_s) - x₀‖ = ‖(x - x₀) + (θ * h) • e_s‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + |θ| * |h| := (norm_add_le _ _).trans_eq (by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, he_norm, mul_one])
        _ ≤ r_mid + 1 * h₀ := by gcongr; rw [abs_of_nonneg hθ.1]; exact hθ.2
        _ < r_hi := by linarith [hh₀_1, hrc3]
    have hshift_in_hi' : ∀ x ∈ closedBall x₀ r_mid, x + h • e_s ∈ ball x₀ r_hi :=
      fun x hx ↦ by simpa using hshift_in_hi x hx 1 (right_mem_Icc.mpr zero_le_one)
    let Y₀_h_loc : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →
        EuclideanSpace ℝ (Fin n) × BootJet4 n := fun p ↦
      χ_s p.val.space • bootJetOf w₀ (p.val.space + h • e_s) (slabTime p)
    have hY₀_h := hboot_loc (h • e_s) (by simpa [norm_smul, he_norm] using hh_le)
    let dJ₀_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →
        EuclideanSpace ℝ (Fin n) × BootJet4 n := fun p ↦
      (e_s, ∫ θ in (0 : ℝ)..1, jet4Of (W [s] 0) (p.val.space + (θ * h) • e_s) (slabTime p))
    have hdJ₀_eq : ∀ p, Y₀_h_loc p - Y₀_loc p = h • (χ_s p.val.space • dJ₀_raw p) := fun p ↦ by
      by_cases hp : p.val.space ∈ closedBall x₀ r_mid
      · dsimp only [Y₀_h_loc, Y₀_loc]; rw [show w₀ = W [] 0 from rfl, ← smul_sub, smul_comm]
        refine congrArg (χ_s p.val.space • ·) ?_
        rw [bootJetOf_apply, bootJetOf_apply, Prod.mk_sub_mk, Prod.smul_mk]
        exact congrArg₂ Prod.mk (add_sub_cancel_left _ _)
          (ftc_jet4Of s hshift_in_hi (W [] 0) (fun q ↦ W [q] 0) hw_d0 hp (slabTime p))
      · simp [Y₀_h_loc, Y₀_loc, image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hχs_supp hm)]
    have hdJ₀_loc := interior_dJ0_loc_bound hτ x₀ hMd0_nn χs_hs (W [s] 0) rfl rfl rfl
      χ_s (fun p ↦ hχshs_eq p) hχs_01 hχs_supp s dJ₀_raw (fun _ ↦ rfl)
    have hdF_ex : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
        ∃ dFv : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          (∀ p, dFv p = h⁻¹ * (fderiv ℝ F_ext (Y₀_h_loc p) v - fderiv ℝ F_ext (Y₀_loc p) v)) ∧
          ‖dFv‖ ≤ C_dF_of v := fun v ↦ by
      obtain ⟨dFv, hdFv_eq, hdFv_norm⟩ :=
        hF_dF_bound hα v hHY₀_nn hMd0_nn hHd0_nn
          Y₀_h_loc Y₀_loc hh_ne hY₀_h.1 hY₀_loc.1
          (fun p q ↦ by rw [coe_half_nnreal]; exact hY₀_h.2 p q)
          (fun p q ↦ by rw [coe_half_nnreal]; exact hY₀_loc.2 p q)
          (fun p ↦ by
            rw [hdJ₀_eq, norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left (hdJ₀_loc.1 p) (abs_nonneg h)).trans_eq (mul_comm _ _))
          (fun p q ↦ by
            rw [hdJ₀_eq p, hdJ₀_eq q, smul_smul, inv_mul_cancel₀ hh_ne, one_smul,
              smul_smul, inv_mul_cancel₀ hh_ne, one_smul, coe_half_nnreal]
            exact hdJ₀_loc.2 p q)
      exact ⟨dFv, fun p ↦ (hdFv_eq p).trans (smul_eq_mul _ _), hdFv_norm⟩
    obtain ⟨dF₁, hdF₁_eq, hdF₁_norm⟩ := hdF_ex B₁_v
    choose dF₂ hdF₂_eq hdF₂_norm using fun i ↦ hdF_ex (B₂_v i)
    choose dF_R hdFR_eq hdFR_norm using fun i j ↦ hdF_ex (v_R i j)
    let G_loc_1 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
      χ_s p.val.space • evalLowerGrid W L.length k (p.val.space + h • e_s) (slabTime p)
    let G_loc_2 : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
      χ_s p.val.space • evalLowerGrid W L.length k p.val.space (slabTime p)
    have hG_loc_ex : ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ h₀ →
        (∀ p, ‖χ_s p.val.space • evalLowerGrid W L.length k (p.val.space + v) (slabTime p)‖ ≤ R_G) ∧
        (∀ p q, ‖χ_s p.val.space • evalLowerGrid W L.length k (p.val.space + v) (slabTime p) -
            χ_s q.val.space • evalLowerGrid W L.length k (q.val.space + v) (slabTime q)‖ ≤
          H_G * dist p q ^ (1 / 2 : ℝ)) := fun _ hv ↦
      interior_lowerGrid_loc_bound x₀ hRx_nn (by dsimp only [R_x]; linarith) hMW_nn hRG_nn
        hHG_raw_nn χs_hs rfl rfl rfl χ_s (fun p ↦ hχshs_eq p) hχs_01
        hχs_supp W k L (fun l σ j ↦ (hW_mem_le_A l σ j).1) (fun l σ ↦ (hW_mem_le_B l σ).1) hv
    have hG_loc1 := hG_loc_ex (h • e_s) (by simpa [norm_smul, he_norm] using hh_le)
    have hG_loc2 := hG_loc_ex 0 (by simp [hh₀_pos.le])
    simp only [add_zero] at hG_loc2
    let dG_raw : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → LowerGrid n L.length k := fun p ↦
      (e_s,
        fun _ σ j ↦ ∫ θ in (0 : ℝ)..1,
          jet4Of (W (s :: List.ofFn σ) j.val) (p.val.space + (θ * h) • e_s) (slabTime p),
        fun _ σ ↦ ∫ θ in (0 : ℝ)..1,
          jet4Of (W (s :: List.ofFn σ) k) (p.val.space + (θ * h) • e_s) (slabTime p))
    have hdG_eq : ∀ p, G_loc_1 p - G_loc_2 p = h • (χ_s p.val.space • dG_raw p) := fun p ↦ by
      by_cases hp : p.val.space ∈ closedBall x₀ r_mid
      · dsimp only [G_loc_1, G_loc_2]; rw [← smul_sub, smul_comm h (χ_s p.val.space)]
        refine congrArg (χ_s p.val.space • ·) ?_; dsimp only [dG_raw]
        rw [evalLowerGrid_apply, evalLowerGrid_apply, Prod.mk_sub_mk, Prod.mk_sub_mk,
          Prod.smul_mk, Prod.smul_mk]
        exact Prod.ext (add_sub_cancel_left _ _) (Prod.ext
          (funext fun l ↦ funext fun σ ↦ funext fun j ↦
            ftc_jet4Of s hshift_in_hi (W (List.ofFn σ) j.val)
              (fun q ↦ W (q :: List.ofFn σ) j.val) (hw_dA l σ j) hp (slabTime p))
          (funext fun l ↦ funext fun σ ↦ ftc_jet4Of s hshift_in_hi (W (List.ofFn σ) k)
            (fun q ↦ W (q :: List.ofFn σ) k) (hw_dB l σ) hp (slabTime p)))
      · simp [G_loc_1, G_loc_2, image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hχs_supp hm)]
    have hdG_loc := interior_dG_raw_loc_bound hτ x₀ hMW_nn hMdG_nn χs_hs rfl rfl rfl χ_s
      (fun p ↦ hχshs_eq p) hχs_01 hχs_supp W k L s (fun l σ j ↦ (hW_mem_le_A l σ j).2)
      (fun l σ ↦ (hW_mem_le_B l σ).2) dG_raw (fun _ ↦ rfl)
    obtain ⟨dG, hdG_eval, hdG_norm⟩ := hadamard_eval_diffQuot_holderSpace hα hM₁G hM₂G
      hHG_nn hMdG_nn hHdG_nn (fun _ _ ↦ hG_cd.contDiffAt.of_le (by simp))
      hG_d1 hG_d2 G_loc_1 G_loc_2 hh_ne hG_loc1.1 hG_loc2.1
      (fun p q ↦ by rw [coe_half_nnreal]; exact hG_loc1.2 p q)
      (fun p q ↦ by rw [coe_half_nnreal]; exact hG_loc2.2 p q)
      (fun p ↦ by
        rw [hdG_eq, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hdG_loc.1 p) (abs_nonneg h)).trans_eq (mul_comm _ _))
      (fun p q ↦ by
        rw [hdG_eq p, hdG_eq q, smul_smul, inv_mul_cancel₀ hh_ne, one_smul,
          smul_smul, inv_mul_cancel₀ hh_ne, one_smul, coe_half_nnreal]
        exact hdG_loc.2 p q)
    have hx_cut {x} (hx : x ∈ closedBall x₀ r_out) := closedBall_subset_closedBall hrc1.le hx
    have hY0_cut : ∀ x ∈ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ,
        Y₀_loc (slabMk x t) = bootJetOf (W [] 0) x t := fun x hx t ↦ by
      dsimp only [Y₀_loc, w₀]; rw [space_slabMk, slabTime_slabMk, hχs_1 x (hx_cut hx), one_smul]
    have hY1_cut : ∀ x ∈ closedBall x₀ r_out, ∀ t : Icc (0 : ℝ) τ,
        Y₀_h_loc (slabMk x t) = bootJetOf (W [] 0) (x + h • e_s) t := fun x hx t ↦ by
      dsimp only [Y₀_h_loc, w₀]; rw [space_slabMk, slabTime_slabMk, hχs_1 x (hx_cut hx), one_smul]
    exact interior_diffQuot_hu_est hα1' hrc1 hrc2 hrc3 W w_succ k L hk s hw_dt hw_pde
      hχ_supp w_χ hwχ_eq hwχ_dt χ_hs hχhs_eq dχ_hs
      (fun i p ↦ by simp [dχ_hs, spatialFDerivHolderL_apply]) ddχ_hs (fun i j p ↦ by simp [ddχ_hs])
      a B₁ B₂ hh_ne hh_le hshift_in_hi' dF₁ dF₂ dF_R dG
      (fun x hx t i j ↦ by
        simp only [a, HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
          HolderSpace.sub_apply, HolderSpace.one_apply, hχmhs_eq, hχm_1 x hx, sub_self, smul_zero,
          add_zero, one_mul, hA_eq, hY0_cut x hx t, space_slabMk, v_R])
      (fun x hx t ↦ by rw [hB₁_eq, hY0_cut x hx t]) (fun x hx t i ↦ by rw [hB₂_eq, hY0_cut x hx t])
      (fun x hx t ↦ by rw [hdF₁_eq, hY1_cut x hx t, hY0_cut x hx t])
      (fun x hx t i ↦ by rw [hdF₂_eq, hY1_cut x hx t, hY0_cut x hx t])
      (fun x hx t i j ↦ by rw [hdFR_eq, hY1_cut x hx t, hY0_cut x hx t])
      (fun x hx t ↦ by
        rw [hdG_eval, smul_eq_mul, show G_loc_1 (slabMk x t) =
            evalLowerGrid W L.length k (x + h • e_s) t by
            dsimp only [G_loc_1]; rw [space_slabMk, slabTime_slabMk, hχs_1 x (hx_cut hx), one_smul],
          show G_loc_2 (slabMk x t) = evalLowerGrid W L.length k x t by
            dsimp only [G_loc_2]
            rw [space_slabMk, slabTime_slabMk, hχs_1 x (hx_cut hx), one_smul]])
      hCpar_pos hdF₁_norm hdF₂_norm hdFR_norm hdG_norm (hCinit hh_ne (hh_le.trans hh₀_1)) rfl rfl
      fun u rhs hPu ↦ by
        have hpar_est := (hCpar hτ le_rfl a 0 0 (fun p ξ ↦ (ha_par p ξ).1)
          (fun p ξ ↦ (ha_par p ξ).2) ha_norm
          (fun _ ↦ by rw [Pi.zero_apply, norm_zero]; positivity)
          (by rw [norm_zero]; positivity)).1 rhs (spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u)
        rwa [(euclideanCauchyDataCLE_symm_eq_iff hτ hα hα1 a 0 0 hlam₁ (fun p ξ ↦ (ha_par p ξ).1)
          rhs (spatialTraceL ⟨0, left_mem_Icc.mpr hτ.le⟩ u) u).mpr ⟨hPu, rfl⟩] at hpar_est
  exact interior_diffQuot_limit hr2 hh₀_pos hMu_nn hα1' χ hχ_supp hχ_1 w_χ hwχ_eq (W L k) s hu_bd
end InteriorStep
end TauCeti.PDE
