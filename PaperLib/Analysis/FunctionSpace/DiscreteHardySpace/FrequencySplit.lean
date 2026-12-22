/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.BandlimitedPoisson

import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.GrandMaximal
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.VandermondeKernel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Frequency-Split Discrete Grand Maximal Bound

Transfers the continuous Fefferman–Stein grand maximal inequality
(`GrandMaximal.exists_lintegral_grandMaximalENorm_rpow_le`) together with the continuous
Poisson maximal bound (`exists_lintegral_contPoissonMaximalENorm_bandlimitedExt_rpow_le`)
to the discrete grand maximal function of the bandlimited low-frequency component `bLow b`
for any `b ∈ H^p(ℤ^n)` (`0 < p ≤ 1`).
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Filter

namespace PaperLib

/-! ### 4. Step B: Test-Function Error Kernel, Shift-Rescaling, and Main Bound -/

section StepB

/-- Shannon representation `bandlimitedExt b y = ∑' k, bLow b k * η̌(y - k)`. -/
private lemma bandlimitedExt_eq_bLow_etaCheck {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : Summable fun j : Fin n → ℤ ↦ ‖b j‖) (y : EuclideanSpace ℝ (Fin n)) :
    bandlimitedExt b y =
      ∑' k : Fin n → ℤ, bLow b k * etaCheck n (y - MeasureTheory.latticeToEuclid k) := by
  rw [bandlimitedExt_def]
  have hsh : ∀ j : Fin n → ℤ,
      b j * thetaCheck n (y - MeasureTheory.latticeToEuclid j) =
        ∑' k : Fin n → ℤ, b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j)) *
          etaCheck n (y - MeasureTheory.latticeToEuclid k) := fun j ↦ by
    rw [thetaCheck_shannon n (y - MeasureTheory.latticeToEuclid j), ← tsum_mul_left]
    have hshift := ((Equiv.subRight j).tsum_eq (fun m ↦
      b j * (thetaCheck n (MeasureTheory.latticeToEuclid m) *
        etaCheck n (y - MeasureTheory.latticeToEuclid j -
          MeasureTheory.latticeToEuclid m)))).symm
    rw [hshift]
    refine tsum_congr fun k ↦ ?_
    have hsub : y - MeasureTheory.latticeToEuclid j - MeasureTheory.latticeToEuclid (k - j) =
        y - MeasureTheory.latticeToEuclid k := by
      simp only [MeasureTheory.latticeToEuclid_sub]; abel
    simp only [Equiv.subRight_apply]; rw [hsub]; ring
  simp_rw [hsh]
  obtain ⟨Cθ0, hCθ0_pos, hθ0⟩ := exists_norm_thetaCheck_le n 0
  have hη_summ : Summable (fun k : Fin n → ℤ ↦
      ‖etaCheck n (y - MeasureTheory.latticeToEuclid k)‖) :=
    summable_norm_etaCheck_lattice n y
  have hprod : Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      b p.1 * thetaCheck n (MeasureTheory.latticeToEuclid (p.2 - p.1)) *
        etaCheck n (y - MeasureTheory.latticeToEuclid p.2)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((hb.mul_right Cθ0).mul_of_nonneg hη_summ (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _))
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using hθ0 _) (norm_nonneg _)) (norm_nonneg _)
  have hswap := Summable.tsum_comm' hprod
    (fun j ↦ hprod.comp_injective (i := fun k ↦ (j, k)) (fun _ _ h ↦ (Prod.mk.inj h).2))
    (fun k ↦ hprod.comp_injective (i := fun j ↦ (j, k)) (fun _ _ h ↦ (Prod.mk.inj h).1))
  have hswap' : (∑' j : Fin n → ℤ, ∑' k : Fin n → ℤ,
      b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j)) *
        etaCheck n (y - MeasureTheory.latticeToEuclid k)) =
    ∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ,
      b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j)) *
        etaCheck n (y - MeasureTheory.latticeToEuclid k) := by
    simpa only [Function.comp_def] using hswap.symm
  rw [hswap']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_mul_right, bLow_def]

/-- Uniform rapid decay of the test-function discretization error `(φ_t * η̌)(m) - φ_t(m)` for
all `φ ∈ 𝓕_N`, `t ≥ 1`, and `m : Fin n → ℤ`. -/
private lemma exists_norm_testConv_etaCheck_sub_test_le (n N : ℕ) (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsGrandMaxTestFunc n N φ →
      ∀ t : ℝ, 1 ≤ t → ∀ m : Fin n → ℤ,
        ‖(∫ u : EuclideanSpace ℝ (Fin n),
            ((t ^ (-(n : ℝ)) *
              φ (t⁻¹ • (MeasureTheory.latticeToEuclid m - u)) : ℝ) : ℂ) * etaCheck n u) -
          ((t ^ (-(n : ℝ)) * φ (t⁻¹ • MeasureTheory.latticeToEuclid m) : ℝ) : ℂ)‖ ≤
          C * (1 + MeasureTheory.latticeNorm m) ^ (-((n + N : ℕ) : ℝ)) := by
  obtain ⟨Cη, hCη_pos, hη_dec⟩ := exists_norm_etaCheck_le n (2 * n + N + 1)
  let I_mom : ℝ := ∫ u : EuclideanSpace ℝ (Fin n), ‖u‖ ^ N * ‖etaCheck n u‖
  have hImom_nn : 0 ≤ I_mom := integral_nonneg fun _ ↦ by positivity
  let I_dec : ℝ := ∫ u : EuclideanSpace ℝ (Fin n), (1 + ‖u‖) ^ (-((n : ℝ) + 1))
  have hIdec_nn : 0 ≤ I_dec :=
    integral_nonneg fun u ↦ Real.rpow_nonneg (by linarith [norm_nonneg u]) _
  have hint_dec : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖u‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (by rw [finrank_euclideanSpace_fin]; linarith)
  let C₁ : ℝ := Cη * (4 : ℝ) ^ (n + N) * I_dec
  let C₂ : ℝ := (3 : ℝ) ^ (n + N) * I_mom
  let C : ℝ := max C₁ C₂ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max C₁ C₂ := le_max_of_le_left (by positivity)
    linarith
  refine ⟨C, hC_pos, fun φ hφ t ht m ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hφ' := isGrandMaxTestFunc_iff.mp hφ
  have hφ_bdd : ∀ v : EuclideanSpace ℝ (Fin n), |φ v| ≤ 1 := fun v ↦ by
    have h0 := hφ'.2.2 0 (Nat.zero_le N) v
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  let x : EuclideanSpace ℝ (Fin n) := MeasureTheory.latticeToEuclid m
  let φ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ t ^ (-(n : ℝ)) * φ (t⁻¹ • z)
  have hφt_bdd : ∀ z : EuclideanSpace ℝ (Fin n), |φ_t z| ≤ 1 := fun z ↦ by
    dsimp only [φ_t]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    have htn : t ^ (-(n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr (Nat.cast_nonneg n))
    nlinarith [hφ_bdd (t⁻¹ • z), abs_nonneg (φ (t⁻¹ • z))]
  by_cases hfar : 2 * t ≤ ‖x‖
  · -- Case 1: ‖x‖ ≥ 2t ⇒ φ_t(x) = 0 and φ_t(x - u) = 0 for ‖u‖ < ‖x‖ / 2
    have hφx0 : φ_t x = 0 := by
      dsimp only [φ_t]
      have hge1 : 1 ≤ ‖t⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_eq_div,
          le_div_iff₀ ht_pos]; linarith
      rw [hφ'.2.1 _ hge1, mul_zero]
    change ‖(∫ u : EuclideanSpace ℝ (Fin n), (φ_t (x - u) : ℂ) * etaCheck n u) - (φ_t x : ℂ)‖ ≤ _
    rw [hφx0, Complex.ofReal_zero, sub_zero]
    let fac : ℝ := (1 + ‖x‖) ^ (-((n + N : ℕ) : ℝ))
    have hpt : ∀ u : EuclideanSpace ℝ (Fin n),
        ‖(φ_t (x - u) : ℂ) * etaCheck n u‖ ≤
          (Cη * (4 : ℝ) ^ (n + N) * fac) * (1 + ‖u‖) ^ (-((n : ℝ) + 1)) := fun u ↦ by
      by_cases hu : ‖u‖ < ‖x‖ / 2
      · have hxu : t ≤ ‖x - u‖ := by
          have := norm_sub_norm_le x u
          linarith
        have hge1 : 1 ≤ ‖t⁻¹ • (x - u)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_eq_div,
            le_div_iff₀ ht_pos]; linarith
        have h0 : φ_t (x - u) = 0 := by dsimp only [φ_t]; rw [hφ'.2.1 _ hge1, mul_zero]
        rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [norm_nonneg u]) _)
      · push Not at hu
        have h1x_le : 1 + ‖x‖ ≤ 4 * (1 + ‖u‖) := by linarith
        have hinv_u : (1 + ‖u‖) ^ (-((n + N : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (n + N) * fac := by
          have h1 : (4 * (1 + ‖u‖)) ^ (-((n + N : ℕ) : ℝ)) ≤ fac :=
            Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg x]) h1x_le
              (neg_nonpos.mpr (Nat.cast_nonneg _))
          rw [Real.mul_rpow (by norm_num) (by linarith [norm_nonneg u]),
            Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + N) := by positivity
          calc
            (1 + ‖u‖) ^ (-((n + N : ℕ) : ℝ))
              = (4 : ℝ) ^ (n + N) * (((4 : ℝ) ^ (n + N))⁻¹ *
                  (1 + ‖u‖) ^ (-((n + N : ℕ) : ℝ))) := by field_simp [h4pos.ne']
            _ ≤ (4 : ℝ) ^ (n + N) * fac := mul_le_mul_of_nonneg_left h1 h4pos.le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc
          |φ_t (x - u)| * ‖etaCheck n u‖
            ≤ 1 * (Cη * (1 + ‖u‖) ^ (-((2 * n + N + 1 : ℕ) : ℝ))) :=
              mul_le_mul (hφt_bdd _) (hη_dec u) (norm_nonneg _) zero_le_one
          _ = Cη * ((1 + ‖u‖) ^ (-((n + N : ℕ) : ℝ)) * (1 + ‖u‖) ^ (-((n : ℝ) + 1))) := by
              rw [one_mul, ← Real.rpow_add (by linarith [norm_nonneg u])]
              congr 2; push_cast; ring
          _ ≤ Cη * (((4 : ℝ) ^ (n + N) * fac) * (1 + ‖u‖) ^ (-((n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hinv_u
                  (Real.rpow_nonneg (by linarith [norm_nonneg u]) _)) hCη_pos.le
          _ = (Cη * (4 : ℝ) ^ (n + N) * fac) * (1 + ‖u‖) ^ (-((n : ℝ) + 1)) := by ring
    calc
      ‖∫ u : EuclideanSpace ℝ (Fin n), (φ_t (x - u) : ℂ) * etaCheck n u‖
        ≤ ∫ u : EuclideanSpace ℝ (Fin n), ‖(φ_t (x - u) : ℂ) * etaCheck n u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : EuclideanSpace ℝ (Fin n),
            (Cη * (4 : ℝ) ^ (n + N) * fac) * (1 + ‖u‖) ^ (-((n : ℝ) + 1)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_dec.const_mul _) (Filter.Eventually.of_forall hpt)
      _ = C₁ * fac := by dsimp only [C₁, I_dec]; rw [integral_const_mul]; ring
      _ ≤ C * (1 + MeasureTheory.latticeNorm m) ^ (-((n + N : ℕ) : ℝ)) := by
          have hfac_eq : fac = (1 + MeasureTheory.latticeNorm m) ^ (-((n + N : ℕ) : ℝ)) := by
            dsimp only [fac, x]; rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
          rw [hfac_eq]
          refine mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)
          dsimp only [C]; linarith [le_max_left C₁ C₂]
  · -- Case 2: ‖x‖ < 2t ⇒ 1 + ‖x‖ ≤ 3t, global Taylor expansion of φ_t of order N
    push Not at hfar
    have h3t : 1 + ‖x‖ ≤ 3 * t := by linarith
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    -- Derivative bound on φ_t: ‖D^r φ_t(z)‖ ≤ t^{-(n + r)} for r ≤ N' + 1
    let S_t : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    have hφt_cd : ContDiff ℝ (N' + 1 : ℕ) φ_t := by
      have h1 : ContDiff ℝ (N' + 1 : ℕ) (fun z : EuclideanSpace ℝ (Fin n) ↦ φ (S_t z)) :=
        hφ'.1.comp S_t.contDiff
      exact contDiff_const.mul h1
    have hφt_deriv : ∀ r : ℕ, r ≤ N' + 1 → ∀ z : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ r φ_t z‖ ≤ t ^ (-((n + r : ℕ) : ℝ)) := fun r hr z ↦ by
      have h1 : iteratedFDeriv ℝ r φ_t z =
          t ^ (-(n : ℝ)) •
            (iteratedFDeriv ℝ r φ (S_t z)).compContinuousLinearMap (fun _ : Fin r ↦ S_t) := by
        have hcomp : φ_t = t ^ (-(n : ℝ)) • (φ ∘ S_t) := by
          funext w; simp [φ_t, S_t, smul_eq_mul]
        rw [hcomp, iteratedFDeriv_const_smul_apply
          ((hφ'.1.comp S_t.contDiff).contDiffAt.of_le (by exact_mod_cast hr))]
        congr 1
        exact S_t.iteratedFDeriv_comp_right hφ'.1 z (by exact_mod_cast hr)
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      have hop := (iteratedFDeriv ℝ r φ (S_t z)).norm_compContinuousLinearMap_le
        (fun _ : Fin r ↦ S_t)
      have hSt_norm : ‖S_t‖ ≤ t⁻¹ := by
        dsimp only [S_t]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      have hprod : ∏ _i : Fin r, ‖S_t‖ ≤ t ^ (-(r : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc
          ‖S_t‖ ^ r ≤ (t⁻¹) ^ r := pow_le_pow_left₀ (norm_nonneg _) hSt_norm r
          _ = t ^ (-(r : ℝ)) := by rw [inv_pow, ← Real.rpow_natCast t r, Real.rpow_neg ht_pos.le]
      calc
        t ^ (-(n : ℝ)) *
            ‖(iteratedFDeriv ℝ r φ (S_t z)).compContinuousLinearMap (fun _ : Fin r ↦ S_t)‖
          ≤ t ^ (-(n : ℝ)) * (‖iteratedFDeriv ℝ r φ (S_t z)‖ * ∏ _i : Fin r, ‖S_t‖) :=
            mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg ht_pos.le _)
        _ ≤ t ^ (-(n : ℝ)) * (1 * t ^ (-(r : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hφ'.2.2 r hr _) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                zero_le_one) (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ (-((n + r : ℕ) : ℝ)) := by
            rw [one_mul, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
    -- Taylor polynomial P_poly of degree ≤ N' around x
    let P_poly : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
      ∑ r ∈ Finset.range (N' + 1),
        ((r.factorial : ℝ)⁻¹ : ℝ) * iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u)
    have hP_term_int : ∀ r : ℕ, Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((((r.factorial : ℝ)⁻¹ : ℝ) *
          iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u) : ℝ) : ℂ) * etaCheck n u) := fun r ↦ by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
          ((((r.factorial : ℝ)⁻¹ : ℝ) *
            iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u) : ℝ) : ℂ) * etaCheck n u) := by
        have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
            iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u)) :=
          (iteratedFDeriv ℝ r φ_t x).cont.comp (continuous_pi fun _ ↦ continuous_neg)
        exact (Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul (continuous_etaCheck n)
      let B_r : ℝ := (r.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ r φ_t x‖
      refine ((integrable_norm_pow_mul_etaCheck n r).const_mul B_r).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ)⁻¹)]
      have hop := (iteratedFDeriv ℝ r φ_t x).le_opNorm (fun _ : Fin r ↦ -u)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg,
        Real.norm_eq_abs] at hop
      dsimp only [B_r]
      have hle := mul_le_mul_of_nonneg_left hop (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ)⁻¹)
      have hle2 := mul_le_mul_of_nonneg_right hle (norm_nonneg (etaCheck n u))
      simpa [mul_assoc] using hle2
    have hP_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        (P_poly u : ℂ) * etaCheck n u) := by
      have hrew : (fun u : EuclideanSpace ℝ (Fin n) ↦ (P_poly u : ℂ) * etaCheck n u) =
          fun u ↦ ∑ r ∈ Finset.range (N' + 1),
            ((((r.factorial : ℝ)⁻¹ : ℝ) *
              iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u) : ℝ) : ℂ) * etaCheck n u := by
        funext u; simp [P_poly, Complex.ofReal_sum, Finset.sum_mul]
      rw [hrew]; exact integrable_finsetSum _ fun r _ ↦ hP_term_int r
    have hP_int_eq : ∫ u : EuclideanSpace ℝ (Fin n),
        (P_poly u : ℂ) * etaCheck n u = (φ_t x : ℂ) := by
      have hrew : (fun u : EuclideanSpace ℝ (Fin n) ↦ (P_poly u : ℂ) * etaCheck n u) =
          fun u ↦ ∑ r ∈ Finset.range (N' + 1),
            ((((r.factorial : ℝ)⁻¹ : ℝ) *
              iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u) : ℝ) : ℂ) * etaCheck n u := by
        funext u; simp [P_poly, Complex.ofReal_sum, Finset.sum_mul]
      rw [hrew, integral_finsetSum _ fun r _ ↦ hP_term_int r, Finset.sum_eq_single 0]
      · simp [integral_const_mul, integral_etaCheck n]
      · intro r _ hr0
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        let A : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
          (iteratedFDeriv ℝ r φ_t x).compContinuousLinearMap
            (fun _ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        have hA : ∀ u : EuclideanSpace ℝ (Fin n),
            ((((r.factorial : ℝ)⁻¹ : ℝ) *
              iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u) : ℝ) : ℂ) * etaCheck n u =
            (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((A (fun _ ↦ u) : ℂ) * etaCheck n u) := fun u ↦ by
          simp [A, mul_assoc]
        simp_rw [hA]
        rw [integral_const_mul, integral_multilinear_mul_etaCheck_eq_zero n hr1 A, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N')) h0
    have hφt_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        (φ_t (x - u) : ℂ) * etaCheck n u) := by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
          (φ_t (x - u) : ℂ) * etaCheck n u) :=
        (Complex.continuous_ofReal.comp
          (hφt_cd.continuous.comp (continuous_const.sub continuous_id))).mul
          (continuous_etaCheck n)
      refine (integrable_etaCheck n).norm.mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφt_bdd _)
    change ‖(∫ u : EuclideanSpace ℝ (Fin n), (φ_t (x - u) : ℂ) * etaCheck n u) - (φ_t x : ℂ)‖ ≤ _
    have hsub : (∫ u : EuclideanSpace ℝ (Fin n), (φ_t (x - u) : ℂ) * etaCheck n u) - (φ_t x : ℂ) =
        ∫ u : EuclideanSpace ℝ (Fin n), ((φ_t (x - u) - P_poly u : ℝ) : ℂ) * etaCheck n u := by
      rw [← hP_int_eq, ← integral_sub hφt_int hP_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [sub_mul]
    rw [hsub]
    have hrem : ∀ u : EuclideanSpace ℝ (Fin n),
        ‖((φ_t (x - u) - P_poly u : ℝ) : ℂ) * etaCheck n u‖ ≤
          t ^ (-((n + (N' + 1) : ℕ) : ℝ)) * (‖u‖ ^ (N' + 1) * ‖etaCheck n u‖) := fun u ↦ by
      have hT := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le
        (f := φ_t) (x := x) (y := -u) (n := N') (M := t ^ (-((n + (N' + 1) : ℕ) : ℝ)))
        (fun _ _ ↦ hφt_cd.contDiffAt)
        (fun _ _ ↦ hφt_deriv (N' + 1) le_rfl _)
      rw [show x + -u = x - u by abel, Real.norm_eq_abs, norm_neg] at hT
      have hP_eq_T : (∑ r ∈ Finset.range (N' + 1),
          ((r.factorial : ℝ)⁻¹ : ℝ) •
            iteratedFDeriv ℝ r φ_t x (fun _ : Fin r ↦ -u)) = P_poly u := by
        simp [P_poly, smul_eq_mul]
      rw [hP_eq_T] at hT
      have hfact : (1 : ℝ) ≤ ((N' + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (N' + 1))
      have hle := hT.trans (div_le_self (by positivity) hfact)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have ht_inv : t ^ (-((n + (N' + 1) : ℕ) : ℝ)) ≤
        (3 : ℝ) ^ (n + (N' + 1)) * (1 + ‖x‖) ^ (-((n + (N' + 1) : ℕ) : ℝ)) := by
      have h1 : (3 * t) ^ (-((n + (N' + 1) : ℕ) : ℝ)) ≤
          (1 + ‖x‖) ^ (-((n + (N' + 1) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg x]) h3t
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      rw [Real.mul_rpow (by norm_num) ht_pos.le, Real.rpow_neg (by norm_num),
        Real.rpow_natCast] at h1
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n + (N' + 1)) := by positivity
      calc
        t ^ (-((n + (N' + 1) : ℕ) : ℝ))
          = (3 : ℝ) ^ (n + (N' + 1)) * (((3 : ℝ) ^ (n + (N' + 1)))⁻¹ *
              t ^ (-((n + (N' + 1) : ℕ) : ℝ))) := by field_simp [h3pos.ne']
        _ ≤ (3 : ℝ) ^ (n + (N' + 1)) * (1 + ‖x‖) ^ (-((n + (N' + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h3pos.le
    calc
      ‖∫ u : EuclideanSpace ℝ (Fin n), ((φ_t (x - u) - P_poly u : ℝ) : ℂ) * etaCheck n u‖
        ≤ ∫ u : EuclideanSpace ℝ (Fin n),
            ‖((φ_t (x - u) - P_poly u : ℝ) : ℂ) * etaCheck n u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : EuclideanSpace ℝ (Fin n),
            t ^ (-((n + (N' + 1) : ℕ) : ℝ)) * (‖u‖ ^ (N' + 1) * ‖etaCheck n u‖) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_norm_pow_mul_etaCheck n (N' + 1)).const_mul _)
            (Filter.Eventually.of_forall hrem)
      _ = t ^ (-((n + (N' + 1) : ℕ) : ℝ)) * I_mom := integral_const_mul _ _
      _ ≤ ((3 : ℝ) ^ (n + (N' + 1)) * (1 + ‖x‖) ^ (-((n + (N' + 1) : ℕ) : ℝ))) * I_mom :=
          mul_le_mul_of_nonneg_right ht_inv hImom_nn
      _ = C₂ * (1 + MeasureTheory.latticeNorm m) ^ (-((n + (N' + 1) : ℕ) : ℝ)) := by
          dsimp only [C₂, x]
          rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid, Nat.succ_eq_add_one]; ring
      _ ≤ C * (1 + MeasureTheory.latticeNorm m) ^ (-((n + (N' + 1) : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)
          dsimp only [C]; linarith [le_max_right C₁ C₂]

/-- Shift-rescaling a test function `φ ∈ 𝓕_N` from lattice point `j₀` to a nearby point
`x` (`‖x - j₀‖ ≤ √n`) produces a test function `ψ ∈ 𝓕_N` with scale `s = (1 + √n) * t`. -/
private lemma isGrandMaxTestFunc_shift_rescale {n N : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsGrandMaxTestFunc n N φ) {t : ℝ} (ht : 1 ≤ t)
    {j₀ : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - MeasureTheory.latticeToEuclid j₀‖ ≤ √(n : ℝ)) :
    let A : ℝ := 1 + √(n : ℝ)
    IsGrandMaxTestFunc n N (fun v : EuclideanSpace ℝ (Fin n) ↦
      A ^ (-(N : ℝ)) * φ (A • v + t⁻¹ • (MeasureTheory.latticeToEuclid j₀ - x))) := by
  intro A
  have hA_ge1 : (1 : ℝ) ≤ A := by dsimp only [A]; linarith [Real.sqrt_nonneg (n : ℝ)]
  have hA_pos : 0 < A := by linarith
  have ht_pos : 0 < t := by linarith
  have hφ' := isGrandMaxTestFunc_iff.mp hφ
  let shift : EuclideanSpace ℝ (Fin n) := t⁻¹ • (MeasureTheory.latticeToEuclid j₀ - x)
  let L_A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  rw [isGrandMaxTestFunc_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ N (fun v : EuclideanSpace ℝ (Fin n) ↦ φ (L_A v + shift)) :=
      hφ'.1.comp (L_A.contDiff.add contDiff_const)
    exact contDiff_const.mul h1
  · intro v hv
    have hsh_le : ‖shift‖ ≤ √(n : ℝ) := by
      dsimp only [shift]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), norm_sub_rev]
      have hinv1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
      exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans hx
    have hge1 : 1 ≤ ‖A • v + shift‖ := by
      have htri : ‖A • v‖ ≤ ‖A • v + shift‖ + ‖shift‖ := by
        have := norm_sub_le (A • v + shift) shift
        simpa [add_sub_cancel_right] using this
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos] at htri
      have hAv : A ≤ A * ‖v‖ := le_mul_of_one_le_right hA_pos.le hv
      dsimp only [A] at hAv
      linarith
    rw [hφ'.2.1 _ hge1, mul_zero]
  · intro k hk v
    have hcomp : (fun w : EuclideanSpace ℝ (Fin n) ↦ A ^ (-(N : ℝ)) * φ (A • w + shift)) =
        A ^ (-(N : ℝ)) • ((fun z ↦ φ (z + shift)) ∘ L_A) := by
      funext w; simp [L_A, smul_eq_mul]
    have hcd_sh : ContDiff ℝ N (fun z : EuclideanSpace ℝ (Fin n) ↦ φ (z + shift)) :=
      hφ'.1.comp (contDiff_id.add contDiff_const)
    rw [hcomp, iteratedFDeriv_const_smul_apply
      ((hcd_sh.comp L_A.contDiff).contDiffAt.of_le (by exact_mod_cast hk)),
      L_A.iteratedFDeriv_comp_right hcd_sh v (by exact_mod_cast hk),
      iteratedFDeriv_comp_add_right k shift (L_A v)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
    have hop := (iteratedFDeriv ℝ k φ (L_A v + shift)).norm_compContinuousLinearMap_le
      (fun _ : Fin k ↦ L_A)
    have hLA_norm : ‖L_A‖ ≤ A := by
      dsimp only [L_A]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos]
      exact mul_le_of_le_one_right hA_pos.le ContinuousLinearMap.norm_id_le
    have hprod : ∏ _i : Fin k, ‖L_A‖ ≤ A ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hLA_norm k
    calc
      A ^ (-(N : ℝ)) *
          ‖(iteratedFDeriv ℝ k φ (L_A v + shift)).compContinuousLinearMap (fun _ : Fin k ↦ L_A)‖
        ≤ A ^ (-(N : ℝ)) * (‖iteratedFDeriv ℝ k φ (L_A v + shift)‖ * ∏ _i : Fin k, ‖L_A‖) :=
          mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg hA_pos.le _)
      _ ≤ A ^ (-(N : ℝ)) * (1 * A ^ k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hφ'.2.2 k hk _) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              zero_le_one) (Real.rpow_nonneg hA_pos.le _)
      _ = A ^ ((k : ℝ) - (N : ℝ)) := by
          rw [one_mul, ← Real.rpow_natCast A k, ← Real.rpow_add hA_pos]; congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA_ge1
          (sub_nonpos.mpr (by exact_mod_cast hk))

/-- Half-open unit cube `j₀ + [-1/2, 1/2)^n` in `EuclideanSpace ℝ (Fin n)`. -/
private def latticeUnitCube {n : ℕ} (j₀ : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ l : Fin n, x.ofLp l ∈ Set.Ico ((j₀ l : ℝ) - 1 / 2) ((j₀ l : ℝ) + 1 / 2)}

private lemma measurableSet_latticeUnitCube {n : ℕ} (j₀ : Fin n → ℤ) :
    MeasurableSet (latticeUnitCube j₀) := by
  have heq : latticeUnitCube j₀ =
      ⋂ l : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp l) ⁻¹'
        Set.Ico ((j₀ l : ℝ) - 1 / 2) ((j₀ l : ℝ) + 1 / 2) := by
    ext x; simp [latticeUnitCube]
  rw [heq]
  exact MeasurableSet.iInter fun l ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).measurable

private lemma pairwise_disjoint_latticeUnitCube (n : ℕ) :
    Pairwise (Function.onFun Disjoint (latticeUnitCube (n := n))) := by
  intro j₁ j₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext l
  have h1 := hx₁ l
  have h2 := hx₂ l
  rw [Set.mem_Ico] at h1 h2
  have hlt1 : (j₁ l : ℝ) < (j₂ l : ℝ) + 1 := by linarith
  have hlt2 : (j₂ l : ℝ) < (j₁ l : ℝ) + 1 := by linarith
  have hi1 : j₁ l < j₂ l + 1 := by exact_mod_cast hlt1
  have hi2 : j₂ l < j₁ l + 1 := by exact_mod_cast hlt2
  omega

private lemma volume_latticeUnitCube {n : ℕ} (j₀ : Fin n → ℤ) :
    volume (latticeUnitCube j₀) = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' latticeUnitCube j₀ =
      Set.univ.pi (fun l : Fin n ↦ Set.Ico ((j₀ l : ℝ) - 1 / 2) ((j₀ l : ℝ) + 1 / 2)) := by
    ext v; simp [latticeUnitCube]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (measurableSet_latticeUnitCube j₀).nullMeasurableSet, hpre, volume_pi,
    Measure.pi_pi]
  simp [Real.volume_Ico]; norm_num

private lemma norm_sub_le_sqrt_of_mem_latticeUnitCube {n : ℕ} {j₀ : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ latticeUnitCube j₀) :
    ‖x - MeasureTheory.latticeToEuclid j₀‖ ≤ √(n : ℝ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    ∑ l : Fin n, ‖(x - MeasureTheory.latticeToEuclid j₀).ofLp l‖ ^ 2
      ≤ ∑ _l : Fin n, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
        have h1 := hx l
        rw [Set.mem_Ico] at h1
        have habs : |(x - MeasureTheory.latticeToEuclid j₀).ofLp l| ≤ 1 := by
          simp only [PiLp.sub_apply, MeasureTheory.latticeToEuclid_apply]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg ((x - MeasureTheory.latticeToEuclid j₀).ofLp l)]
    _ = (n : ℝ) := by simp

end StepB

/-! ### 5. Main Public Theorem -/

public section

/-- **Discrete grand maximal bound for the low-frequency component `bLow b`**: for `0 < p ≤ 1`
and smoothness order `N ≥ 2 * (⌈(n / p + 1) / 2⌉ + 1) + 2`, there exists `C > 0` depending only
on `n, p, N` such that for every `b ∈ H^p(ℤ^n)`,
```
  ∑' j, discreteGrandMaximalENorm N (bLow b) j ^ p ≤ C * discreteHardyEQuasinorm p b ^ p.
``` -/
theorem exists_tsum_discreteGrandMaximalENorm_rpow_le (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (N : ℕ) (hN : 2 * (Nat.ceil (((n : ℝ) / p + 1) / 2) + 1) + 2 ≤ N) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MeasureTheory.MemDiscreteHardy p b →
      (∑' j : Fin n → ℤ, discreteGrandMaximalENorm N (bLow b) j ^ p) ≤
        ENNReal.ofReal C * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
  have hN1 : 1 ≤ N := by omega
  -- 1. Continuous Fefferman-Stein grand maximal inequality
  obtain ⟨C_GM, hC_GM_fin, hGM⟩ := exists_lintegral_grandMaximalENorm_rpow_le n hp₀ hp₁ N hN
  -- 2. Continuous Poisson L^p bound for bandlimitedExt b
  obtain ⟨C_P, hC_P_pos, hP⟩ :=
    exists_lintegral_contPoissonMaximalENorm_bandlimitedExt_rpow_le n hp₀ hp₁
  -- 3. ℓ^p bound for bLow b
  obtain ⟨C_low, hC_low_pos, hlow⟩ := exists_tsum_bLow_rpow_le n hp₀ hp₁
  -- 4. Test-function discretization error kernel bound
  obtain ⟨C_err, hC_err_pos, herr⟩ := exists_norm_testConv_etaCheck_sub_test_le n N hN1
  have hNp : (n : ℝ) < ((n + N : ℕ) : ℝ) * p := by
    have hceil : (((n : ℝ) / p + 1) / 2) ≤ (Nat.ceil (((n : ℝ) / p + 1) / 2) : ℝ) := Nat.le_ceil _
    have hN_real : (n : ℝ) / p + 1 < (N : ℝ) := by
      have h1 : (2 * (Nat.ceil (((n : ℝ) / p + 1) / 2) + 1) + 2 : ℕ) ≤ N := hN
      have h2 : ((2 * (Nat.ceil (((n : ℝ) / p + 1) / 2) + 1) + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast h1
      push_cast at h2; linarith
    have h3 : (n : ℝ) < (N : ℝ) * p := by
      have := (div_lt_iff₀ hp₀).mp (by linarith : (n : ℝ) / p < (N : ℝ))
      exact this
    push_cast; nlinarith
  have hS_err : Summable (fun m : Fin n → ℤ ↦
      (1 + MeasureTheory.latticeNorm m) ^ (-(((n + N : ℕ) : ℝ) * p))) :=
    summable_one_add_latticeNorm_rpow_neg n hNp
  let S_err : ℝ := ∑' m : Fin n → ℤ,
      (1 + MeasureTheory.latticeNorm m) ^ (-(((n + N : ℕ) : ℝ) * p))
  have hS_err_nn : 0 ≤ S_err :=
    tsum_nonneg fun m ↦ Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _
  let A : ℝ := 1 + √(n : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let C_total : ℝ :=
    C_low + A ^ (((n + N : ℕ) : ℝ) * p) * C_GM.toReal * C_P + C_err ^ p * S_err * C_low + 1
  have hC_total_pos : 0 < C_total := by
    have : 0 ≤ A ^ (((n + N : ℕ) : ℝ) * p) * C_GM.toReal * C_P := by positivity
    have : 0 ≤ C_err ^ p * S_err * C_low := by positivity
    dsimp only [C_total]; linarith
  refine ⟨C_total, hC_total_pos, fun b hb ↦ ?_⟩
  have hb_lp_lt : (∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p) < ⊤ :=
    (tsum_enorm_rpow_le_hardy hp₀ b).trans_lt (ENNReal.rpow_lt_top_of_nonneg hp₀.le hb.2.ne)
  have hb_l1 : Summable (fun j : Fin n → ℤ ↦ ‖b j‖) :=
    summable_norm_of_tsum_rpow_lt_top hp₀ hp₁ hb_lp_lt
  have hlow_lp_lt : (∑' k : Fin n → ℤ, ‖bLow b k‖ₑ ^ p) < ⊤ :=
    (hlow b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb_lp_lt)
  have hlow_l1 : Summable (fun k : Fin n → ℤ ↦ ‖bLow b k‖) :=
    summable_norm_of_tsum_rpow_lt_top hp₀ hp₁ hlow_lp_lt
  obtain ⟨hF_cont, B_F, hF_bdd⟩ := continuous_and_bounded_bandlimitedExt hb_l1
  let F : EuclideanSpace ℝ (Fin n) → ℂ := bandlimitedExt b
  -- Bound the test-function supremum M_test(j₀) at each lattice point j₀
  let M_test : (Fin n → ℤ) → ℝ≥0∞ := fun j₀ ↦
    ⨆ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // IsGrandMaxTestFunc n N φ},
      ⨆ t : {t : ℝ // 1 ≤ t},
        ‖∑' j : Fin n → ℤ,
          ((t.val ^ (-(n : ℝ)) *
            φ.val (t.val⁻¹ • MeasureTheory.latticeToEuclid (j₀ - j)) : ℝ) : ℂ) * bLow b j‖ₑ
  let ErrTerm : (Fin n → ℤ) → ℝ≥0∞ := fun j₀ ↦
    ENNReal.ofReal (C_err ^ p) * ∑' k : Fin n → ℤ,
      ‖bLow b k‖ₑ ^ p * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
        (-(((n + N : ℕ) : ℝ) * p)))
  -- Step 1: For every j₀ and every x ∈ latticeUnitCube j₀,
  -- M_test(j₀)^p ≤ A^{(n+N)p} * grandMaximalENorm N F x ^ p + ErrTerm(j₀)
  have hM_pt : ∀ j₀ : Fin n → ℤ, ∀ x ∈ latticeUnitCube j₀,
      M_test j₀ ^ p ≤
        ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) * grandMaximalENorm N F x ^ p +
          ErrTerm j₀ := by
    intro j₀ x hx
    have hsup : M_test j₀ ≤
        ENNReal.ofReal (A ^ ((n + N : ℕ) : ℝ)) * grandMaximalENorm N F x +
          ENNReal.ofReal C_err * ∑' k : Fin n → ℤ,
            ‖bLow b k‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
              (-((n + N : ℕ) : ℝ))) := by
      refine iSup_le fun φ ↦ iSup_le fun t ↦ ?_
      have ht_pos : 0 < t.val := by linarith [t.property]
      have hφ' := isGrandMaxTestFunc_iff.mp φ.property
      have hφ_bdd : ∀ v, |φ.val v| ≤ 1 := fun v ↦ by
        have h0 := hφ'.2.2 0 (Nat.zero_le N) v
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
      let φ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • z)
      have hφt_bdd : ∀ z, |φ_t z| ≤ 1 := fun z ↦ by
        dsimp only [φ_t]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        have htn : t.val ^ (-(n : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos t.property (neg_nonpos.mpr (Nat.cast_nonneg n))
        nlinarith [hφ_bdd (t.val⁻¹ • z), abs_nonneg (φ.val (t.val⁻¹ • z))]
      -- Rewrite ∫ y, φ_t(j₀ - y) * F(y) as ∑'_k (φ_t * η̌)(j₀ - k) * bLow b k
      have hcont_conv : (∫ y : EuclideanSpace ℝ (Fin n),
            (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) * F y) =
          ∑' k : Fin n → ℤ,
            (∫ u : EuclideanSpace ℝ (Fin n),
              (φ_t (MeasureTheory.latticeToEuclid (j₀ - k) - u) : ℂ) * etaCheck n u) *
              bLow b k := by
        have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
              (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) * F y) =
            fun y ↦ ∑' k : Fin n → ℤ,
              (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) *
                (bLow b k * etaCheck n (y - MeasureTheory.latticeToEuclid k)) := by
          funext y
          dsimp only [F]
          rw [bandlimitedExt_eq_bLow_etaCheck hb_l1 y, tsum_mul_left]
        rw [hrew, integral_tsum]
        · refine tsum_congr fun k ↦ ?_
          have hpull : (fun y : EuclideanSpace ℝ (Fin n) ↦
                (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) *
                  (bLow b k * etaCheck n (y - MeasureTheory.latticeToEuclid k))) =
              fun y ↦ ((φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) *
                etaCheck n (y - MeasureTheory.latticeToEuclid k)) * bLow b k := by
            funext y; ring
          rw [hpull, integral_mul_const]
          congr 1
          have htr := integral_add_right_eq_self (μ := volume)
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) *
                etaCheck n (y - MeasureTheory.latticeToEuclid k))
            (MeasureTheory.latticeToEuclid k)
          rw [← htr]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          simp only [add_sub_cancel_right]
          congr 2; simp only [MeasureTheory.latticeToEuclid_sub]; abel_nf
        · intro k
          have hcont_φt : Continuous φ_t :=
            continuous_const.mul (hφ'.1.continuous.comp (continuous_const_smul t.val⁻¹))
          exact (Complex.continuous_ofReal.comp
            (hcont_φt.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            (aestronglyMeasurable_const.mul
              ((continuous_etaCheck n).comp
                (continuous_id.sub continuous_const)).aestronglyMeasurable)
        · have hIη1 : (∫⁻ u : EuclideanSpace ℝ (Fin n), ‖etaCheck n u‖ₑ) < ⊤ :=
            (integrable_etaCheck n).hasFiniteIntegral
          have hbd : ∀ k : Fin n → ℤ,
              ∫⁻ y : EuclideanSpace ℝ (Fin n),
                ‖(φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) *
                  (bLow b k * etaCheck n (y - MeasureTheory.latticeToEuclid k))‖ₑ ≤
                ‖bLow b k‖ₑ * ∫⁻ u : EuclideanSpace ℝ (Fin n), ‖etaCheck n u‖ₑ := fun k ↦ by
            calc
              ∫⁻ y : EuclideanSpace ℝ (Fin n),
                  ‖(φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) *
                    (bLow b k * etaCheck n (y - MeasureTheory.latticeToEuclid k))‖ₑ
                ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n),
                    ‖bLow b k‖ₑ * ‖etaCheck n (y - MeasureTheory.latticeToEuclid k)‖ₑ := by
                  refine lintegral_mono fun y ↦ ?_
                  rw [eNorm_mul, eNorm_mul, ← mul_assoc]
                  have h1 : ‖(φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ)‖ₑ ≤ 1 := by
                    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
                    exact ENNReal.ofReal_le_one.mpr (hφt_bdd _)
                  exact (mul_le_mul_of_nonneg_right
                    (mul_le_of_le_one_left bot_le h1) bot_le)
              _ = ‖bLow b k‖ₑ * ∫⁻ y : EuclideanSpace ℝ (Fin n),
                    ‖etaCheck n (y - MeasureTheory.latticeToEuclid k)‖ₑ :=
                  lintegral_const_mul _
                    (((continuous_etaCheck n).comp
                      (continuous_id.sub continuous_const)).eNorm).measurable
              _ = ‖bLow b k‖ₑ * ∫⁻ u : EuclideanSpace ℝ (Fin n), ‖etaCheck n u‖ₑ := by
                  rw [lintegral_sub_right_eq_self (fun u ↦ ‖etaCheck n u‖ₑ) _]
          refine ne_of_lt ((tsum_le_tsum hbd).trans_lt ?_)
          rw [ENNReal.tsum_mul_right]
          have hsum_lt : (∑' k : Fin n → ℤ, ‖bLow b k‖ₑ) < ⊤ := by
            have h1 : (∑' k : Fin n → ℤ, ‖bLow b k‖ₑ) =
                ENNReal.ofReal (∑' k : Fin n → ℤ, ‖bLow b k‖) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hlow_l1]
              exact tsum_congr fun k ↦ (ofReal_norm _).symm
            rw [h1]; exact ENNReal.ofReal_lt_top
          exact ENNReal.mul_lt_top hsum_lt hIη1
      -- Split discrete convolution = continuous convolution - error sum
      let E_ker : (Fin n → ℤ) → ℂ := fun m ↦
        (∫ u : EuclideanSpace ℝ (Fin n),
          (φ_t (MeasureTheory.latticeToEuclid m - u) : ℂ) * etaCheck n u) -
        (φ_t (MeasureTheory.latticeToEuclid m) : ℂ)
      have hs1 : Summable (fun k : Fin n → ℤ ↦
          (φ_t (MeasureTheory.latticeToEuclid (j₀ - k)) : ℂ) * bLow b k) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlow_l1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφt_bdd _)
      have hsE : Summable (fun k : Fin n → ℤ ↦ E_ker (j₀ - k) * bLow b k) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (hlow_l1.mul_left C_err)
        rw [norm_mul]
        have h1 := herr φ.val φ.property t.val t.property (j₀ - k)
        have h2 : (1 + MeasureTheory.latticeNorm (j₀ - k)) ^ (-((n + N : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [MeasureTheory.latticeNorm_nonneg (j₀ - k)])
            (neg_nonpos.mpr (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_right (h1.trans (by nlinarith)) (norm_nonneg _)
      have hsplit : (∑' k : Fin n → ℤ,
            (φ_t (MeasureTheory.latticeToEuclid (j₀ - k)) : ℂ) * bLow b k) =
          (∫ y : EuclideanSpace ℝ (Fin n),
            (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) * F y) -
          ∑' k : Fin n → ℤ, E_ker (j₀ - k) * bLow b k := by
        have hcomb : (fun k : Fin n → ℤ ↦
              (∫ u : EuclideanSpace ℝ (Fin n),
                (φ_t (MeasureTheory.latticeToEuclid (j₀ - k) - u) : ℂ) * etaCheck n u) *
                bLow b k) =
            fun k ↦ (φ_t (MeasureTheory.latticeToEuclid (j₀ - k)) : ℂ) * bLow b k +
              E_ker (j₀ - k) * bLow b k := funext fun k ↦ by simp only [E_ker]; ring
        rw [hcont_conv, hcomb, hs1.tsum_add hsE, add_sub_cancel_right]
      change ‖∑' k : Fin n → ℤ, (φ_t (MeasureTheory.latticeToEuclid (j₀ - k)) : ℂ) * bLow b k‖ₑ ≤ _
      rw [hsplit]
      refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
      · -- Bound ‖∫ φ_t(j₀ - y) F(y)‖ₑ via shift-rescaled test function ψ ∈ 𝓕_N at x
        let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦
          A ^ (-(N : ℝ)) * φ.val (A • v + t.val⁻¹ • (MeasureTheory.latticeToEuclid j₀ - x))
        have hψ : IsGrandMaxTestFunc n N ψ :=
          isGrandMaxTestFunc_shift_rescale φ.property t.property
            (norm_sub_le_sqrt_of_mem_latticeUnitCube hx)
        let s : ℝ := A * t.val
        have hs_pos : 0 < s := mul_pos hA_pos ht_pos
        have hscale : ∀ y : EuclideanSpace ℝ (Fin n),
            φ_t (MeasureTheory.latticeToEuclid j₀ - y) =
              A ^ ((n + N : ℕ) : ℝ) * (s ^ (-(n : ℝ)) * ψ (s⁻¹ • (x - y))) := fun y ↦ by
          dsimp only [φ_t, ψ, s]
          have harg : A • ((A * t.val)⁻¹ • (x - y)) +
              t.val⁻¹ • (MeasureTheory.latticeToEuclid j₀ - x) =
              t.val⁻¹ • (MeasureTheory.latticeToEuclid j₀ - y) := by
            rw [mul_inv, smul_smul, ← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul, ← smul_add]
            congr 1; abel
          rw [harg, Real.mul_rpow hA_pos.le ht_pos.le]
          have hApow : A ^ ((n + N : ℕ) : ℝ) * (A ^ (-(n : ℝ)) * A ^ (-(N : ℝ))) = 1 := by
            rw [← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]
            have : ((n + N : ℕ) : ℝ) + (-(n : ℝ) + -(N : ℝ)) = 0 := by push_cast; ring
            rw [this, Real.rpow_zero]
          calc
            t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • (MeasureTheory.latticeToEuclid j₀ - y))
              = (A ^ ((n + N : ℕ) : ℝ) * (A ^ (-(n : ℝ)) * A ^ (-(N : ℝ)))) *
                  (t.val ^ (-(n : ℝ)) *
                    φ.val (t.val⁻¹ • (MeasureTheory.latticeToEuclid j₀ - y))) := by
                rw [hApow, one_mul]
            _ = A ^ ((n + N : ℕ) : ℝ) * (A ^ (-(n : ℝ)) * t.val ^ (-(n : ℝ)) *
                  (A ^ (-(N : ℝ)) *
                    φ.val (t.val⁻¹ • (MeasureTheory.latticeToEuclid j₀ - y)))) := by
                ring
        have hint_eq : (∫ y : EuclideanSpace ℝ (Fin n),
              (φ_t (MeasureTheory.latticeToEuclid j₀ - y) : ℂ) * F y) =
            ((A ^ ((n + N : ℕ) : ℝ) : ℝ) : ℂ) *
              ∫ y : EuclideanSpace ℝ (Fin n),
                ((s ^ (-(n : ℝ)) * ψ (s⁻¹ • (x - y)) : ℝ) : ℂ) * F y := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [hscale y, Complex.ofReal_mul]; ring
        rw [hint_eq, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [grandMaximalENorm_def]
        exact le_iSup_of_le ⟨ψ, hψ⟩ (le_iSup_of_le ⟨s, hs_pos⟩ le_rfl)
      · -- Bound error sum
        calc
          ‖∑' k : Fin n → ℤ, E_ker (j₀ - k) * bLow b k‖ₑ
            ≤ ∑' k : Fin n → ℤ, ‖E_ker (j₀ - k) * bLow b k‖ₑ := eNorm_tsum_le_tsum_eNorm
          _ ≤ ∑' k : Fin n → ℤ,
                ENNReal.ofReal C_err * (‖bLow b k‖ₑ *
                  ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
                    (-((n + N : ℕ) : ℝ)))) := by
              refine tsum_le_tsum fun k ↦ ?_
              rw [eNorm_mul, mul_comm, ← ofReal_norm (E_ker (j₀ - k))]
              calc
                ‖bLow b k‖ₑ * ENNReal.ofReal ‖E_ker (j₀ - k)‖
                  ≤ ‖bLow b k‖ₑ * ENNReal.ofReal (C_err *
                      (1 + MeasureTheory.latticeNorm (j₀ - k)) ^ (-((n + N : ℕ) : ℝ))) := by
                    gcongr; exact herr φ.val φ.property t.val t.property (j₀ - k)
                _ = ENNReal.ofReal C_err * (‖bLow b k‖ₑ *
                      ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
                        (-((n + N : ℕ) : ℝ)))) := by
                    rw [ENNReal.ofReal_mul hC_err_pos.le]; ring
          _ = ENNReal.ofReal C_err * ∑' k : Fin n → ℤ,
                ‖bLow b k‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
                  (-((n + N : ℕ) : ℝ))) := ENNReal.tsum_mul_left
    calc
      M_test j₀ ^ p
        ≤ (ENNReal.ofReal (A ^ ((n + N : ℕ) : ℝ)) * grandMaximalENorm N F x +
            ENNReal.ofReal C_err * ∑' k : Fin n → ℤ,
              ‖bLow b k‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
                (-((n + N : ℕ) : ℝ)))) ^ p := ENNReal.rpow_le_rpow hsup hp₀.le
      _ ≤ (ENNReal.ofReal (A ^ ((n + N : ℕ) : ℝ)) * grandMaximalENorm N F x) ^ p +
            (ENNReal.ofReal C_err * ∑' k : Fin n → ℤ,
              ‖bLow b k‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
                (-((n + N : ℕ) : ℝ)))) ^ p := ENNReal.rpow_add_le_add_rpow _ _ hp₀.le hp₁
      _ ≤ ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) * grandMaximalENorm N F x ^ p +
            ErrTerm j₀ := by
          refine add_le_add ?_ ?_
          · rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA_pos.le _) hp₀.le,
              ← Real.rpow_mul hA_pos.le]
          · dsimp only [ErrTerm]
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
              ENNReal.ofReal_rpow_of_nonneg hC_err_pos.le hp₀.le]
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            refine (ennreal_tsum_rpow_le _ hp₀ hp₁).trans (tsum_le_tsum fun k ↦ ?_)
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
              ENNReal.ofReal_rpow_of_nonneg
                (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg (j₀ - k)]) _)
                hp₀.le,
              ← Real.rpow_mul (by linarith [MeasureTheory.latticeNorm_nonneg (j₀ - k)]), neg_mul]
  -- Step 2: Average over the unit cube latticeUnitCube j₀ of volume 1
  have hM_cube : ∀ j₀ : Fin n → ℤ,
      M_test j₀ ^ p ≤
        ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
          (∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p) + ErrTerm j₀ := by
    intro j₀
    have hvol := volume_latticeUnitCube j₀
    have h1 : M_test j₀ ^ p =
        ∫⁻ _x in latticeUnitCube j₀, M_test j₀ ^ p := by
      rw [setLIntegral_const, hvol, mul_one]
    rw [h1]
    calc
      ∫⁻ _x in latticeUnitCube j₀, M_test j₀ ^ p
        ≤ ∫⁻ x in latticeUnitCube j₀,
            (ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) * grandMaximalENorm N F x ^ p +
              ErrTerm j₀) := setLIntegral_mono_ae' (measurableSet_latticeUnitCube j₀)
            (Filter.Eventually.of_forall fun x hx ↦ hM_pt j₀ x hx)
      _ = (∫⁻ x in latticeUnitCube j₀,
            ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) * grandMaximalENorm N F x ^ p) +
          (∫⁻ _x in latticeUnitCube j₀, ErrTerm j₀) :=
          lintegral_add_right _ measurable_const
      _ = ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
            (∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p) + ErrTerm j₀ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, hvol, mul_one]
  -- Step 3: Sum over all j₀ : Fin n → ℤ
  have hsum_cubes : (∑' j₀ : Fin n → ℤ,
        ∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin n), grandMaximalENorm N F x ^ p := by
    rw [← lintegral_iUnion measurableSet_latticeUnitCube (pairwise_disjoint_latticeUnitCube n)]
    exact setLIntegral_le_lintegral _ _
  have hsum_err : (∑' j₀ : Fin n → ℤ, ErrTerm j₀) =
      ENNReal.ofReal (C_err ^ p * S_err) * ∑' k : Fin n → ℤ, ‖bLow b k‖ₑ ^ p := by
    dsimp only [ErrTerm]
    rw [ENNReal.tsum_mul_left, tsum_comm]
    have hinner : ∀ k : Fin n → ℤ,
        (∑' j₀ : Fin n → ℤ, ‖bLow b k‖ₑ ^ p *
          ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (j₀ - k)) ^
            (-(((n + N : ℕ) : ℝ) * p)))) =
        ‖bLow b k‖ₑ ^ p * ENNReal.ofReal S_err := fun k ↦ by
      rw [ENNReal.tsum_mul_left]
      congr 1
      have hsh := (Equiv.subRight k).tsum_eq (fun m ↦
        ENNReal.ofReal ((1 + MeasureTheory.latticeNorm m) ^ (-(((n + N : ℕ) : ℝ) * p))))
      simp only [Equiv.subRight_apply] at hsh
      rw [hsh, ← ENNReal.ofReal_tsum_of_nonneg
          (fun m ↦ Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _) hS_err]
    simp_rw [hinner, ENNReal.tsum_mul_right]
    rw [mul_comm (∑' k, ‖bLow b k‖ₑ ^ p), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hsum_GM : (∫⁻ x : EuclideanSpace ℝ (Fin n), grandMaximalENorm N F x ^ p) ≤
      ENNReal.ofReal (C_GM.toReal * C_P) * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
    calc
      ∫⁻ x : EuclideanSpace ℝ (Fin n), grandMaximalENorm N F x ^ p
        ≤ C_GM * ∫⁻ x : EuclideanSpace ℝ (Fin n), contPoissonMaximalENorm F x ^ p :=
          hGM F B_F hF_cont hF_bdd
      _ ≤ C_GM * (ENNReal.ofReal C_P * MeasureTheory.discreteHardyEQuasinorm p b ^ p) :=
          mul_le_mul_of_nonneg_left (hP b hb) bot_le
      _ = ENNReal.ofReal (C_GM.toReal * C_P) * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
          conv_lhs => rw [← mul_assoc, ← ENNReal.ofReal_toReal hC_GM_fin,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hsum_low : (∑' j : Fin n → ℤ, ‖bLow b j‖ₑ ^ p) ≤
      ENNReal.ofReal C_low * MeasureTheory.discreteHardyEQuasinorm p b ^ p :=
    (hlow b).trans (mul_le_mul_of_nonneg_left (tsum_enorm_rpow_le_hardy hp₀ b) bot_le)
  -- Combine ‖bLow b j‖ₑ ⊔ M_test j ≤ ‖bLow b j‖ₑ + M_test j
  have hpt_comb : ∀ j : Fin n → ℤ,
      discreteGrandMaximalENorm N (bLow b) j ^ p ≤ ‖bLow b j‖ₑ ^ p + M_test j ^ p := fun j ↦ by
    rw [discreteGrandMaximalENorm_def]
    have hsup_le : (‖bLow b j‖ₑ ⊔ M_test j) ^ p ≤ ‖bLow b j‖ₑ ^ p ⊔ M_test j ^ p := by
      rcases le_total ‖bLow b j‖ₑ (M_test j) with h | h
      · rw [sup_eq_right.mpr h]; exact le_sup_right
      · rw [sup_eq_left.mpr h]; exact le_sup_left
    exact hsup_le.trans (sup_le le_self_add le_add_self)
  calc
    ∑' j : Fin n → ℤ, discreteGrandMaximalENorm N (bLow b) j ^ p
      ≤ ∑' j : Fin n → ℤ, (‖bLow b j‖ₑ ^ p + M_test j ^ p) := tsum_le_tsum hpt_comb
    _ = (∑' j : Fin n → ℤ, ‖bLow b j‖ₑ ^ p) + ∑' j : Fin n → ℤ, M_test j ^ p := tsum_add
    _ ≤ (∑' j : Fin n → ℤ, ‖bLow b j‖ₑ ^ p) +
          (ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
            (∑' j₀ : Fin n → ℤ, ∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p) +
          ∑' j₀ : Fin n → ℤ, ErrTerm j₀) := by
        refine add_le_add le_rfl ?_
        calc
          ∑' j₀ : Fin n → ℤ, M_test j₀ ^ p
            ≤ ∑' j₀ : Fin n → ℤ, (ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
                (∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p) + ErrTerm j₀) :=
              tsum_le_tsum hM_cube
          _ = ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
                (∑' j₀ : Fin n → ℤ, ∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p) +
              ∑' j₀ : Fin n → ℤ, ErrTerm j₀ := by
              rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal C_low * MeasureTheory.discreteHardyEQuasinorm p b ^ p +
          (ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p) * C_GM.toReal * C_P) *
            MeasureTheory.discreteHardyEQuasinorm p b ^ p +
          ENNReal.ofReal (C_err ^ p * S_err * C_low) *
            MeasureTheory.discreteHardyEQuasinorm p b ^ p) := by
        refine add_le_add hsum_low (add_le_add ?_ ?_)
        · calc
            ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
                (∑' j₀ : Fin n → ℤ, ∫⁻ x in latticeUnitCube j₀, grandMaximalENorm N F x ^ p)
              ≤ ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p)) *
                  (ENNReal.ofReal (C_GM.toReal * C_P) *
                    MeasureTheory.discreteHardyEQuasinorm p b ^ p) :=
                mul_le_mul_of_nonneg_left (hsum_cubes.trans hsum_GM) bot_le
            _ = ENNReal.ofReal (A ^ (((n + N : ℕ) : ℝ) * p) * C_GM.toReal * C_P) *
                  MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        · rw [hsum_err]
          calc
            ENNReal.ofReal (C_err ^ p * S_err) * ∑' k : Fin n → ℤ, ‖bLow b k‖ₑ ^ p
              ≤ ENNReal.ofReal (C_err ^ p * S_err) *
                  (ENNReal.ofReal C_low * MeasureTheory.discreteHardyEQuasinorm p b ^ p) :=
                mul_le_mul_of_nonneg_left hsum_low bot_le
            _ = ENNReal.ofReal (C_err ^ p * S_err * C_low) *
                  MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (C_low + A ^ (((n + N : ℕ) : ℝ) * p) * C_GM.toReal * C_P +
          C_err ^ p * S_err * C_low) * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hC_low_pos.le (by positivity)]
        ring
    _ ≤ ENNReal.ofReal C_total * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
        gcongr; dsimp only [C_total]; linarith

end

end PaperLib
