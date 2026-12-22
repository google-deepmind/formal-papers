/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.HighFreqAtoms
public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.PeetreMaximal

import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.VandermondeKernel
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Bandlimited Extension and Continuous Poisson Maximal Bound

Defines the continuous bandlimited extension `bandlimitedExt b` and discrete grand maximal
operator `discreteGrandMaximalENorm N f`, and proves the continuous `L^p(ℝ^n)` Poisson maximal
bound `∫⁻ x, contPoissonMaximalENorm (bandlimitedExt b) x ^ p ≤ C * ‖b‖_{H^p(ℤ^n)}^p`
for `b ∈ H^p(ℤ^n)` (`0 < p ≤ 1`).
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Filter

namespace PaperLib

/-! ### 1. Public Definitions -/

public section

/-- Continuous bandlimited extension `F(x) = ∑' j, b j * θ̌(x - j)` on `ℝ^n`. -/
noncomputable def bandlimitedExt {n : ℕ} (b : (Fin n → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' j : Fin n → ℤ, b j * thetaCheck n (x - MeasureTheory.latticeToEuclid j)

/-- Discrete grand maximal operator `M_N^d f(j₀)` over smooth test functions `φ ∈ 𝓕_N` and
scales `t ≥ 1`, dominating `‖f j₀‖ₑ`. -/
noncomputable def discreteGrandMaximalENorm {n : ℕ} (N : ℕ) (f : (Fin n → ℤ) → ℂ)
    (j₀ : Fin n → ℤ) : ℝ≥0∞ :=
  ‖f j₀‖ₑ ⊔
    ⨆ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // IsGrandMaxTestFunc n N φ},
      ⨆ t : {t : ℝ // 1 ≤ t},
        ‖∑' j : Fin n → ℤ,
          ((t.val ^ (-(n : ℝ)) *
            φ.val (t.val⁻¹ • MeasureTheory.latticeToEuclid (j₀ - j)) : ℝ) : ℂ) * f j‖ₑ

theorem bandlimitedExt_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    bandlimitedExt b x =
      ∑' j : Fin n → ℤ, b j * thetaCheck n (x - MeasureTheory.latticeToEuclid j) := by
  unfold bandlimitedExt; rfl

theorem discreteGrandMaximalENorm_def {n : ℕ} (N : ℕ) (f : (Fin n → ℤ) → ℂ) (j₀ : Fin n → ℤ) :
    discreteGrandMaximalENorm N f j₀ =
      ‖f j₀‖ₑ ⊔
        ⨆ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // IsGrandMaxTestFunc n N φ},
          ⨆ t : {t : ℝ // 1 ≤ t},
            ‖∑' j : Fin n → ℤ,
              ((t.val ^ (-(n : ℝ)) *
                φ.val (t.val⁻¹ • MeasureTheory.latticeToEuclid (j₀ - j)) : ℝ) : ℂ) * f j‖ₑ := by
  unfold discreteGrandMaximalENorm; rfl

theorem enorm_le_discreteGrandMaximalENorm {n : ℕ} (N : ℕ) (f : (Fin n → ℤ) → ℂ)
    (j₀ : Fin n → ℤ) : ‖f j₀‖ₑ ≤ discreteGrandMaximalENorm N f j₀ := by
  rw [discreteGrandMaximalENorm_def]; exact le_sup_left

theorem testConv_le_discreteGrandMaximalENorm {n : ℕ} (N : ℕ) (f : (Fin n → ℤ) → ℂ)
    (j₀ : Fin n → ℤ) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsGrandMaxTestFunc n N φ)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖∑' j : Fin n → ℤ,
      ((t ^ (-(n : ℝ)) * φ (t⁻¹ • MeasureTheory.latticeToEuclid (j₀ - j)) : ℝ) : ℂ) * f j‖ₑ ≤
      discreteGrandMaximalENorm N f j₀ := by
  rw [discreteGrandMaximalENorm_def]
  refine le_sup_of_le_right ?_
  exact le_iSup_of_le ⟨φ, hφ⟩ (le_iSup_of_le ⟨t, ht⟩ le_rfl)

end

/-! ### 2. Auxiliary Multilinear, Summability, and Lattice-Sum Lemmas -/

section Helpers

private lemma euclid_eq_sum_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ l : Fin n, u.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
  ext l
  simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]

private lemma norm_prod_coord_le {n k : ℕ} (ι : Fin k → Fin n)
    (u : EuclideanSpace ℝ (Fin n)) :
    |∏ i : Fin k, u.ofLp (ι i)| ≤ ‖u‖ ^ k := by
  have hprod_le : ∀ s : Finset (Fin k),
      ∏ i ∈ s, |u.ofLp (ι i)| ≤ ∏ _i ∈ s, ‖u‖ := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (by simpa using PiLp.norm_apply_le u (ι a)) ih
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg u)
  calc
    |∏ i : Fin k, u.ofLp (ι i)| = ∏ i : Fin k, |u.ofLp (ι i)| := Finset.abs_prod _ _
    _ ≤ ∏ _i : Fin k, ‖u‖ := hprod_le Finset.univ
    _ = ‖u‖ ^ k := by simp

/-- Every continuous real multilinear form of degree `k ≥ 1` integrates to `0` against `θ̌`. -/
private lemma integral_multilinear_mul_thetaCheck_eq_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n), (A (fun _ ↦ u) : ℂ) * thetaCheck n u = 0 := by
  have hexp : ∀ u : EuclideanSpace ℝ (Fin n),
      (A (fun _ ↦ u) : ℂ) * thetaCheck n u =
        ∑ ι : Fin k → Fin n,
          (A (fun i ↦ EuclideanSpace.single (ι i) (1 : ℝ)) : ℂ) *
            (((∏ i : Fin k, u.ofLp (ι i) : ℝ) : ℂ) * thetaCheck n u) := fun u ↦ by
    have hA : A (fun _ ↦ u) =
        ∑ ι : Fin k → Fin n,
          (∏ i : Fin k, u.ofLp (ι i)) * A (fun i ↦ EuclideanSpace.single (ι i) (1 : ℝ)) := by
      change A.toMultilinearMap (fun _ : Fin k ↦ u) = _
      conv_lhs => rw [show (fun _ : Fin k ↦ u) =
        (fun _ : Fin k ↦ ∑ j : Fin n, u.ofLp j • EuclideanSpace.single j (1 : ℝ)) from
          funext fun _ ↦ euclid_eq_sum_single u]
      rw [A.toMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [A.toMultilinearMap.map_smul_univ]; rfl
    rw [hA, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [Complex.ofReal_mul]; ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun ι _ ↦ ?_
    simp only [Complex.ofReal_prod]
    rw [integral_const_mul, integral_monomial_mul_thetaCheck_eq_zero n hk ι, mul_zero]
  · intro ι _
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((∏ i : Fin k, u.ofLp (ι i) : ℝ) : ℂ) * thetaCheck n u) := by
      have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin k, u.ofLp (ι i)) :=
        by fun_prop
      exact (Complex.continuous_ofReal.comp h1).mul (continuous_thetaCheck n)
    refine ((integrable_norm_pow_mul_thetaCheck n k).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)).const_mul _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_prod_coord_le ι u) (norm_nonneg _)

/-- Every continuous real multilinear form of degree `k ≥ 1` integrates to `0` against `η̌`. -/
public theorem integral_multilinear_mul_etaCheck_eq_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n), (A (fun _ ↦ u) : ℂ) * etaCheck n u = 0 := by
  have hexp : ∀ u : EuclideanSpace ℝ (Fin n),
      (A (fun _ ↦ u) : ℂ) * etaCheck n u =
        ∑ ι : Fin k → Fin n,
          (A (fun i ↦ EuclideanSpace.single (ι i) (1 : ℝ)) : ℂ) *
            (((∏ i : Fin k, u.ofLp (ι i) : ℝ) : ℂ) * etaCheck n u) := fun u ↦ by
    have hA : A (fun _ ↦ u) =
        ∑ ι : Fin k → Fin n,
          (∏ i : Fin k, u.ofLp (ι i)) * A (fun i ↦ EuclideanSpace.single (ι i) (1 : ℝ)) := by
      change A.toMultilinearMap (fun _ : Fin k ↦ u) = _
      conv_lhs => rw [show (fun _ : Fin k ↦ u) =
        (fun _ : Fin k ↦ ∑ j : Fin n, u.ofLp j • EuclideanSpace.single j (1 : ℝ)) from
          funext fun _ ↦ euclid_eq_sum_single u]
      rw [A.toMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [A.toMultilinearMap.map_smul_univ]; rfl
    rw [hA, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [Complex.ofReal_mul]; ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun ι _ ↦ ?_
    simp only [Complex.ofReal_prod]
    rw [integral_const_mul, integral_monomial_mul_etaCheck_eq_zero n hk ι, mul_zero]
  · intro ι _
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((∏ i : Fin k, u.ofLp (ι i) : ℝ) : ℂ) * etaCheck n u) := by
      have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin k, u.ofLp (ι i)) :=
        by fun_prop
      exact (Complex.continuous_ofReal.comp h1).mul (continuous_etaCheck n)
    refine ((integrable_norm_pow_mul_etaCheck n k).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)).const_mul _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_prod_coord_le ι u) (norm_nonneg _)

/-- Lattice decay summability: for `α > n`, `∑' m, (1 + |m|)^{-α}` is summable. -/
public theorem summable_one_add_latticeNorm_rpow_neg (n : ℕ) {α : ℝ} (hα : (n : ℝ) < α) :
    Summable (fun m : Fin n → ℤ ↦ (1 + MeasureTheory.latticeNorm m) ^ (-α)) := by
  have hε : 0 < α - (n : ℝ) := by linarith
  have h0 : Summable (fun m : Fin n → ℤ ↦ if m = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {(0 : Fin n → ℤ)}) fun m hm ↦ by
      simp [Finset.mem_singleton.not.mp hm]
  have hdom : Summable (fun m : Fin n → ℤ ↦
      if m = 0 then (1 : ℝ) else MeasureTheory.latticeNorm m ^ (-((n : ℝ) + (α - (n : ℝ))))) :=
    ((MeasureTheory.summable_inv_latticeNorm_rpow n hε).add h0).congr fun m ↦ by
      by_cases hm : m = 0 <;> simp [hm]
  refine Summable.of_nonneg_of_le
    (fun m ↦ Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)
    (fun m ↦ ?_) hdom
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hpos : 0 < MeasureTheory.latticeNorm m := MeasureTheory.latticeNorm_pos_iff.mpr hm
    rw [show -((n : ℝ) + (α - (n : ℝ))) = -α by ring]
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

/-- Uniform lattice sum bound `∑' k, ‖η̌(x - k)‖ ≤ C` independent of `x : ℝ^n`. -/
private lemma exists_tsum_norm_etaCheck_le (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      ∑' k : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ ≤ C := by
  obtain ⟨Cη, hCη_pos, hη_dec⟩ := exists_norm_etaCheck_le n (n + 1)
  have hS_inv : Summable (fun m : Fin n → ℤ ↦
      (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      summable_one_add_latticeNorm_rpow_neg n (α := (n : ℝ) + 1) (by linarith)
  let A : ℝ := 1 + √(n : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let Sval : ℝ := ∑' m : Fin n → ℤ, (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ))
  have hSval_nn : 0 ≤ Sval :=
    tsum_nonneg fun m ↦ Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _
  refine ⟨Cη * A ^ (n + 1) * Sval + 1, by positivity, fun x ↦ ?_⟩
  let k₀ : Fin n → ℤ := fun l ↦ ⌊x.ofLp l⌋
  have hx_dist : ‖x - MeasureTheory.latticeToEuclid k₀‖ ≤ √(n : ℝ) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      ∑ l : Fin n, ‖(x - MeasureTheory.latticeToEuclid k₀).ofLp l‖ ^ 2
        ≤ ∑ _l : Fin n, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
          have h1 : 0 ≤ x.ofLp l - (⌊x.ofLp l⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
          have h2 : x.ofLp l - (⌊x.ofLp l⌋ : ℝ) < 1 := by
            linarith [Int.lt_floor_add_one (x.ofLp l)]
          have habs : |(x - MeasureTheory.latticeToEuclid k₀).ofLp l| ≤ 1 := by
            simp only [PiLp.sub_apply, MeasureTheory.latticeToEuclid_apply, k₀]
            rw [abs_of_nonneg h1]; linarith
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg ((x - MeasureTheory.latticeToEuclid k₀).ofLp l)]
      _ = (n : ℝ) := by simp
  have hshift : (∑' k : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖) =
      ∑' m : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid (k₀ + m))‖ :=
    ((Equiv.addLeft k₀).tsum_eq
      (fun k ↦ ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖)).symm
  rw [hshift]
  have hterm : ∀ m : Fin n → ℤ,
      ‖etaCheck n (x - MeasureTheory.latticeToEuclid (k₀ + m))‖ ≤
        (Cη * A ^ (n + 1)) * (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) := fun m ↦ by
    have htri : 1 + MeasureTheory.latticeNorm m ≤
        A * (1 + ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖) := by
      have hm_le : MeasureTheory.latticeNorm m ≤
          ‖x - MeasureTheory.latticeToEuclid k₀‖ +
            ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖ := by
        rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
        have heq : MeasureTheory.latticeToEuclid m =
            (x - MeasureTheory.latticeToEuclid k₀) -
              (x - MeasureTheory.latticeToEuclid (k₀ + m)) := by
          simp only [MeasureTheory.latticeToEuclid_add]; abel
        rw [heq]; exact norm_sub_le _ _
      dsimp only [A]
      nlinarith [norm_nonneg (x - MeasureTheory.latticeToEuclid (k₀ + m)),
        Real.sqrt_nonneg (n : ℝ)]
    have hinv : (1 + ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤
        A ^ (n + 1) * (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) := by
      have h1 : (A * (1 + ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖)) ^ (-((n + 1 : ℕ) : ℝ)) ≤
          (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [MeasureTheory.latticeNorm_nonneg m]) htri
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      rw [Real.mul_rpow hA_pos.le
        (by linarith [norm_nonneg (x - MeasureTheory.latticeToEuclid (k₀ + m))]),
        Real.rpow_neg hA_pos.le, Real.rpow_natCast] at h1
      have hApow : 0 < A ^ (n + 1) := pow_pos hA_pos _
      calc
        (1 + ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖) ^ (-((n + 1 : ℕ) : ℝ))
          = A ^ (n + 1) * ((A ^ (n + 1))⁻¹ *
              (1 + ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
            field_simp [hApow.ne']
        _ ≤ A ^ (n + 1) * (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hApow.le
    calc
      ‖etaCheck n (x - MeasureTheory.latticeToEuclid (k₀ + m))‖
        ≤ Cη * (1 + ‖x - MeasureTheory.latticeToEuclid (k₀ + m)‖) ^ (-((n + 1 : ℕ) : ℝ)) :=
          hη_dec _
      _ ≤ Cη * (A ^ (n + 1) * (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv hCη_pos.le
      _ = (Cη * A ^ (n + 1)) * (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) := by
          ring
  have hs_lhs : Summable (fun m : Fin n → ℤ ↦
      ‖etaCheck n (x - MeasureTheory.latticeToEuclid (k₀ + m))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hS_inv.mul_left _)
  calc
    ∑' m : Fin n → ℤ, ‖etaCheck n (x - MeasureTheory.latticeToEuclid (k₀ + m))‖
      ≤ ∑' m : Fin n → ℤ,
          (Cη * A ^ (n + 1)) * (1 + MeasureTheory.latticeNorm m) ^ (-((n + 1 : ℕ) : ℝ)) :=
        hs_lhs.tsum_le_tsum hterm (hS_inv.mul_left _)
    _ = Cη * A ^ (n + 1) * Sval := tsum_mul_left
    _ ≤ Cη * A ^ (n + 1) * Sval + 1 := by linarith

/-- Any sequence in `ℓ^p(ℤ^n)` (`0 < p ≤ 1`) is in `ℓ¹(ℤ^n)`. -/
public theorem summable_norm_of_tsum_rpow_lt_top {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {b : (Fin n → ℤ) → ℂ} (hb : (∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p) < ⊤) :
    Summable (fun j : Fin n → ℤ ↦ ‖b j‖) := by
  have h1 : (∑' j : Fin n → ℤ, ‖b j‖ₑ) ^ p ≤ ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p :=
    ennreal_tsum_rpow_le (fun j ↦ ‖b j‖ₑ) hp₀ hp₁
  have hlt1 : (∑' j : Fin n → ℤ, ‖b j‖ₑ) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp₀, top_le_iff] at h1
    exact hb.ne h1
  refine summable_of_sum_le (c := (∑' j : Fin n → ℤ, ‖b j‖ₑ).toReal)
    (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hlt1.ne,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  calc
    ∑ j ∈ s, ENNReal.ofReal ‖b j‖ = ∑ j ∈ s, ‖b j‖ₑ :=
      Finset.sum_congr rfl fun _ _ ↦ ofReal_norm _
    _ ≤ ∑' j : Fin n → ℤ, ‖b j‖ₑ := sum_le_tsum s

/-- Extract `∑' j, ‖b j‖ₑ ^ p ≤ discreteHardyEQuasinorm p b ^ p` from the definition of `H^p`. -/
public theorem tsum_enorm_rpow_le_hardy {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (b : (Fin n → ℤ) → ℂ) :
    (∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p) ≤ MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
  have h1 : MeasureTheory.eLpNorm b (ENNReal.ofReal p) Measure.count ≤
      MeasureTheory.discreteHardyEQuasinorm p b := by
    rw [MeasureTheory.discreteHardyEQuasinorm_def]; exact le_self_add
  have h2 := ENNReal.rpow_le_rpow h1 hp₀.le
  rw [MeasureTheory.eLpNorm_ofReal_count_eq_tsum hp₀, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
  exact h2

/-- Extract `∑' j, discretePoissonMaximalENorm b j ^ p ≤ discreteHardyEQuasinorm p b ^ p`. -/
private lemma tsum_poissonMax_rpow_le_hardy {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    (b : (Fin n → ℤ) → ℂ) :
    (∑' j : Fin n → ℤ, MeasureTheory.discretePoissonMaximalENorm b j ^ p) ≤
      MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
  have h1 : MeasureTheory.eLpNorm (MeasureTheory.discretePoissonMaximalENorm b)
      (ENNReal.ofReal p) Measure.count ≤ MeasureTheory.discreteHardyEQuasinorm p b := by
    rw [MeasureTheory.discreteHardyEQuasinorm_def]; exact le_add_self
  have h2 := ENNReal.rpow_le_rpow h1 hp₀.le
  rw [MeasureTheory.eLpNorm_ofReal_count_eq_tsum hp₀] at h2
  simp_rw [eNorm_eq_self] at h2
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
  exact h2

/-- `ℓ^p` boundedness of `bLow b` (`0 < p ≤ 1`). -/
public theorem exists_tsum_bLow_rpow_le (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      (∑' k : Fin n → ℤ, ‖bLow b k‖ₑ ^ p) ≤
        ENNReal.ofReal C * ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p := by
  let M : ℕ := Nat.ceil (((n : ℝ) + 1) / p) + 1
  obtain ⟨Cθ, hCθ_pos, hθ_dec⟩ := exists_norm_thetaCheck_le n M
  have hMp : (n : ℝ) < (M : ℝ) * p := by
    have h1 : ((n : ℝ) + 1) / p ≤ (Nat.ceil (((n : ℝ) + 1) / p) : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) + 1 ≤ (Nat.ceil (((n : ℝ) + 1) / p) : ℝ) * p :=
      (div_le_iff₀ hp₀).mp h1
    dsimp only [M]; push_cast; nlinarith
  have hS : Summable (fun m : Fin n → ℤ ↦
      Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p))) :=
    (summable_one_add_latticeNorm_rpow_neg n hMp).mul_left _
  let C : ℝ := (∑' m : Fin n → ℤ,
      Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p))) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑' m : Fin n → ℤ,
        Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p)) :=
      tsum_nonneg fun m ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)
    linarith
  refine ⟨C, hC_pos, fun b ↦ ?_⟩
  have hpt : ∀ k : Fin n → ℤ, ‖bLow b k‖ₑ ^ p ≤
      ∑' j : Fin n → ℤ,
        ‖b j‖ₑ ^ p * ‖thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ ^ p :=
    fun k ↦ by
      rw [bLow_def]
      calc
        ‖∑' j : Fin n → ℤ, b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ ^ p
          ≤ (∑' j : Fin n → ℤ,
              ‖b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ) ^ p :=
            ENNReal.rpow_le_rpow (eNorm_tsum_le_tsum_eNorm) hp₀.le
        _ ≤ ∑' j : Fin n → ℤ,
              ‖b j * thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ ^ p :=
            ennreal_tsum_rpow_le _ hp₀ hp₁
        _ = ∑' j : Fin n → ℤ,
              ‖b j‖ₑ ^ p * ‖thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ ^ p :=
            tsum_congr fun j ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
  calc
    ∑' k : Fin n → ℤ, ‖bLow b k‖ₑ ^ p
      ≤ ∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ,
          ‖b j‖ₑ ^ p * ‖thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ ^ p :=
        tsum_le_tsum hpt
    _ = ∑' j : Fin n → ℤ, ∑' k : Fin n → ℤ,
          ‖b j‖ₑ ^ p * ‖thetaCheck n (MeasureTheory.latticeToEuclid (k - j))‖ₑ ^ p :=
        tsum_comm
    _ = ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p *
          ∑' m : Fin n → ℤ, ‖thetaCheck n (MeasureTheory.latticeToEuclid m)‖ₑ ^ p :=
        tsum_congr fun j ↦ by
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact (Equiv.subRight j).tsum_eq
            (fun m ↦ ‖thetaCheck n (MeasureTheory.latticeToEuclid m)‖ₑ ^ p)
    _ = (∑' m : Fin n → ℤ, ‖thetaCheck n (MeasureTheory.latticeToEuclid m)‖ₑ ^ p) *
          ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p := by
        rw [ENNReal.tsum_mul_right, mul_comm]
    _ ≤ ENNReal.ofReal C * ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p := by
        gcongr
        have hbd : ∀ m : Fin n → ℤ,
            ‖thetaCheck n (MeasureTheory.latticeToEuclid m)‖ₑ ^ p ≤
              ENNReal.ofReal (Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p))) :=
          fun m ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hθ_dec (MeasureTheory.latticeToEuclid m)
            rw [← MeasureTheory.latticeNorm_eq_norm_latticeToEuclid] at h1
            calc
              ‖thetaCheck n (MeasureTheory.latticeToEuclid m)‖ ^ p
                ≤ (Cθ * (1 + MeasureTheory.latticeNorm m) ^ (-(M : ℝ))) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) h1 hp₀.le
              _ = Cθ ^ p * ((1 + MeasureTheory.latticeNorm m) ^ (-(M : ℝ))) ^ p :=
                  Real.mul_rpow hCθ_pos.le
                    (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)
              _ = Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p)) := by
                  rw [← Real.rpow_mul (by linarith [MeasureTheory.latticeNorm_nonneg m])]
                  congr 2; ring
        calc
          ∑' m : Fin n → ℤ, ‖thetaCheck n (MeasureTheory.latticeToEuclid m)‖ₑ ^ p
            ≤ ∑' m : Fin n → ℤ,
                ENNReal.ofReal (Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p))) :=
              tsum_le_tsum hbd
          _ = ENNReal.ofReal (∑' m : Fin n → ℤ,
                Cθ ^ p * (1 + MeasureTheory.latticeNorm m) ^ (-((M : ℝ) * p))) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (by positivity)
                (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)) hS).symm
          _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)

/-- `L^p(ℝ^n)` integrability of `η̌` (`0 < p ≤ 1`). -/
private lemma lintegral_enorm_etaCheck_rpow_lt_top (n : ℕ) {p : ℝ} (hp₀ : 0 < p) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖etaCheck n x‖ₑ ^ p) < ⊤ := by
  let M : ℕ := Nat.ceil (((n : ℝ) + 1) / p) + 1
  obtain ⟨Cη, hCη_pos, hη_dec⟩ := exists_norm_etaCheck_le n M
  have hMp : (n : ℝ) < (M : ℝ) * p := by
    have h1 : ((n : ℝ) + 1) / p ≤ (Nat.ceil (((n : ℝ) + 1) / p) : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) + 1 ≤ (Nat.ceil (((n : ℝ) + 1) / p) : ℝ) * p :=
      (div_le_iff₀ hp₀).mp h1
    dsimp only [M]; push_cast; nlinarith
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Cη ^ p * (1 + ‖x‖) ^ (-((M : ℝ) * p))) :=
    (integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (by rw [finrank_euclideanSpace_fin]; exact hMp)).const_mul _
  have hle : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖etaCheck n x‖ₑ ^ p) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (Cη ^ p * (1 + ‖x‖) ^ (-((M : ℝ) * p))) := by
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖etaCheck n x‖ ^ p
        ≤ (Cη * (1 + ‖x‖) ^ (-(M : ℝ))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hη_dec x) hp₀.le
      _ = Cη ^ p * ((1 + ‖x‖) ^ (-(M : ℝ))) ^ p :=
          Real.mul_rpow hCη_pos.le (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
      _ = Cη ^ p * (1 + ‖x‖) ^ (-((M : ℝ) * p)) := by
          rw [← Real.rpow_mul (by linarith [norm_nonneg x])]; congr 2; ring
  refine hle.trans_lt ?_
  have hnn : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ Cη ^ p * (1 + ‖x‖) ^ (-((M : ℝ) * p)) := fun x ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
  have hlt := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)] at hlt
  exact hlt

/-- For `b ∈ ℓ¹(ℤ^n)`, `bandlimitedExt b` is continuous and globally bounded. -/
public theorem continuous_and_bounded_bandlimitedExt {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : Summable fun j : Fin n → ℤ ↦ ‖b j‖) :
    Continuous (bandlimitedExt b) ∧
      ∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖bandlimitedExt b x‖ ≤ B := by
  obtain ⟨Cθ, hCθ_pos, hθ0⟩ := exists_norm_thetaCheck_le n 0
  have hθ_bdd : ∀ y : EuclideanSpace ℝ (Fin n), ‖thetaCheck n y‖ ≤ Cθ := fun y ↦ by
    simpa using hθ0 y
  have hdom : ∀ j : Fin n → ℤ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖b j * thetaCheck n (x - MeasureTheory.latticeToEuclid j)‖ ≤ ‖b j‖ * Cθ := fun j x ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hθ_bdd _) (norm_nonneg _)
  have hcont : Continuous (bandlimitedExt b) := by
    have heq : bandlimitedExt b =
        fun x ↦ ∑' j : Fin n → ℤ, b j * thetaCheck n (x - MeasureTheory.latticeToEuclid j) :=
      funext (bandlimitedExt_def b)
    rw [heq]
    refine continuous_tsum (fun j ↦ continuous_const.mul
      ((continuous_thetaCheck n).comp (continuous_id.sub continuous_const)))
      (hb.mul_right Cθ) hdom
  refine ⟨hcont, (∑' j : Fin n → ℤ, ‖b j‖ * Cθ), fun x ↦ ?_⟩
  rw [bandlimitedExt_def]
  have hs : Summable (fun j : Fin n → ℤ ↦
      ‖b j * thetaCheck n (x - MeasureTheory.latticeToEuclid j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hdom j x) (hb.mul_right Cθ)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun j ↦ hdom j x) (hb.mul_right Cθ))

end Helpers

/-! ### 3. Step A: Poisson Error Kernel and Continuous `L^p` Bound for `bandlimitedExt b` -/

section StepA

/-- Uniform rapid decay of the Poisson discretization error `(P_t * θ̌)(m) - P_t^d(m)` for
all `t > 0` and `m : Fin n → ℤ`. -/
private lemma exists_norm_poissonConv_thetaCheck_sub_discrete_le (n L : ℕ) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 < t → ∀ m : Fin n → ℤ,
      ‖(∫ y : EuclideanSpace ℝ (Fin n),
          (contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) : ℂ) * thetaCheck n y) -
        (MeasureTheory.discretePoissonKernel n t m : ℂ)‖ ≤
        C * (1 + MeasureTheory.latticeNorm m) ^ (-((n + L + 1 : ℕ) : ℝ)) := by
  have hderiv : ∀ r : ℕ, ∃ C > (0 : ℝ), ∀ (t : ℝ), 0 < t →
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ContDiffAt ℝ r (contPoissonKernel n t) x ∧
        ‖iteratedFDeriv ℝ r (contPoissonKernel n t) x‖ ≤
          C * ‖x‖ ^ (-(n : ℝ) - (r : ℝ)) := fun r ↦
    exists_norm_iteratedFDeriv_contPoissonKernel_le n r
  choose Cd hCd_pos hCd_bd using hderiv
  let Dmax : ℝ := (∑ r ∈ Finset.range (L + 2), Cd r) + 1
  have hDmax_pos : 0 < Dmax := by
    have : 0 ≤ ∑ r ∈ Finset.range (L + 2), Cd r :=
      Finset.sum_nonneg fun r _ ↦ (hCd_pos r).le
    linarith
  have hCd_le : ∀ r, r ≤ L + 1 → Cd r ≤ Dmax := fun r hr ↦ by
    have h1 : Cd r ≤ ∑ i ∈ Finset.range (L + 2), Cd i :=
      Finset.single_le_sum (fun i _ ↦ (hCd_pos i).le) (Finset.mem_range.mpr (by omega))
    dsimp only [Dmax]; linarith
  obtain ⟨Cθ0, hCθ0_pos, hθ0⟩ := exists_norm_thetaCheck_le n 0
  obtain ⟨CθFar, hCθFar_pos, hθFar⟩ := exists_norm_thetaCheck_le n (n + L + 1)
  obtain ⟨CθTail, hCθTail_pos, hθTail⟩ := exists_norm_thetaCheck_le n (2 * n + 2 * L + 2)
  let I_mom : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ (L + 1) * ‖thetaCheck n y‖
  have hImom_nn : 0 ≤ I_mom := integral_nonneg fun _ ↦ by positivity
  let I_dec : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-((n : ℝ) + 1))
  have hIdec_nn : 0 ≤ I_dec :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (by linarith [norm_nonneg y]) _
  have hint_dec : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (s := (n : ℝ) + 1) (by rw [finrank_euclideanSpace_fin]; linarith)
  let C₁ : ℝ := Dmax * (4 : ℝ) ^ (n + L + 1) * I_mom
  let C₂ : ℝ := CθFar * (4 : ℝ) ^ (n + L + 1)
  let C₃ : ℝ := ((L + 1 : ℕ) : ℝ) * Dmax * CθTail * (4 : ℝ) ^ (n + L + 1) * I_dec
  let C : ℝ := max Cθ0 (C₁ + C₂ + C₃) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max Cθ0 (C₁ + C₂ + C₃) := le_max_of_le_left hCθ0_pos.le
    linarith
  refine ⟨C, hC_pos, fun t ht m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    simp only [MeasureTheory.latticeToEuclid_zero, zero_sub,
      MeasureTheory.discretePoissonKernel_zero,
      Complex.ofReal_zero, sub_zero, MeasureTheory.latticeNorm_zero, add_zero, Real.one_rpow,
      mul_one]
    have hbd : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖(contPoissonKernel n t (-y) : ℂ) * thetaCheck n y‖ ≤
          contPoissonKernel n t (-y) * Cθ0 := fun y ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
      exact mul_le_mul_of_nonneg_left (by simpa using hθ0 y) (contPoissonKernel_nonneg n ht.le _)
    have hint_neg : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        contPoissonKernel n t (-y) * Cθ0) :=
      ((integrable_contPoissonKernel n ht).comp_neg).mul_const Cθ0
    calc
      ‖∫ y : EuclideanSpace ℝ (Fin n), (contPoissonKernel n t (-y) : ℂ) * thetaCheck n y‖
        ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            ‖(contPoissonKernel n t (-y) : ℂ) * thetaCheck n y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), contPoissonKernel n t (-y) * Cθ0 :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_neg
            (Filter.Eventually.of_forall hbd)
      _ = (∫ y : EuclideanSpace ℝ (Fin n), contPoissonKernel n t (-y)) * Cθ0 :=
          integral_mul_const _ _
      _ = 1 * Cθ0 := by
          rw [integral_neg_eq_self (contPoissonKernel n t) volume, integral_contPoissonKernel n ht]
      _ ≤ C := by dsimp only [C]; linarith [le_max_left Cθ0 (C₁ + C₂ + C₃)]
  · let x : EuclideanSpace ℝ (Fin n) := MeasureTheory.latticeToEuclid m
    have hx_ne : x ≠ 0 := by
      intro h0; apply hm
      rw [← MeasureTheory.latticeNorm_eq_zero_iff,
        MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
      simp [x, h0]
    have hx_ge1 : (1 : ℝ) ≤ ‖x‖ := by
      rw [← MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
      exact MeasureTheory.one_le_latticeNorm_of_ne_zero hm
    have hx_pos : 0 < ‖x‖ := by linarith
    have h1x_le : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hP_eq : MeasureTheory.discretePoissonKernel n t m = contPoissonKernel n t x :=
      (contPoissonKernel_latticeToEuclid t hm).symm
    rw [hP_eq]
    have hint_Pθ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (contPoissonKernel n t (x - y) : ℂ) * thetaCheck n y) := by
      have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          contPoissonKernel n t (x - y) * Cθ0) :=
        ((integrable_contPoissonKernel n ht).comp_sub_left x).mul_const Cθ0
      have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (contPoissonKernel n t (x - y) : ℂ) * thetaCheck n y) volume :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((integrable_contPoissonKernel n ht).comp_sub_left x).aestronglyMeasurable).mul
          (continuous_thetaCheck n).aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
      exact mul_le_mul_of_nonneg_left (by simpa using hθ0 y) (contPoissonKernel_nonneg n ht.le _)
    -- Taylor polynomial P_poly of degree ≤ L around x
    let P_poly : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      ∑ r ∈ Finset.range (L + 1),
        ((r.factorial : ℝ)⁻¹ : ℝ) *
          iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y)
    have hP_term_int : ∀ r : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((((r.factorial : ℝ)⁻¹ : ℝ) *
          iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y) : ℝ) : ℂ) *
          thetaCheck n y) := fun r ↦ by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((((r.factorial : ℝ)⁻¹ : ℝ) *
            iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y) : ℝ) : ℂ) *
            thetaCheck n y) := by
        have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y)) :=
          (iteratedFDeriv ℝ r (contPoissonKernel n t) x).cont.comp
            (continuous_pi fun _ ↦ continuous_neg)
        exact (Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul
          (continuous_thetaCheck n)
      let B_r : ℝ := (r.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ r (contPoissonKernel n t) x‖
      refine ((integrable_norm_pow_mul_thetaCheck n r).const_mul B_r).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ)⁻¹)]
      have hop := (iteratedFDeriv ℝ r (contPoissonKernel n t) x).le_opNorm (fun _ : Fin r ↦ -y)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg,
        Real.norm_eq_abs] at hop
      dsimp only [B_r]
      have hle := mul_le_mul_of_nonneg_left hop (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ)⁻¹)
      have hle2 := mul_le_mul_of_nonneg_right hle (norm_nonneg (thetaCheck n y))
      simpa [mul_assoc] using hle2
    have hP_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (P_poly y : ℂ) * thetaCheck n y) := by
      have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦ (P_poly y : ℂ) * thetaCheck n y) =
          fun y ↦ ∑ r ∈ Finset.range (L + 1),
            ((((r.factorial : ℝ)⁻¹ : ℝ) *
              iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y) : ℝ) : ℂ) *
              thetaCheck n y := by
        funext y; simp [P_poly, Complex.ofReal_sum, Finset.sum_mul]
      rw [hrew]; exact integrable_finsetSum _ fun r _ ↦ hP_term_int r
    have hP_int_eq : ∫ y : EuclideanSpace ℝ (Fin n),
        (P_poly y : ℂ) * thetaCheck n y = (contPoissonKernel n t x : ℂ) := by
      have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦ (P_poly y : ℂ) * thetaCheck n y) =
          fun y ↦ ∑ r ∈ Finset.range (L + 1),
            ((((r.factorial : ℝ)⁻¹ : ℝ) *
              iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y) : ℝ) : ℂ) *
              thetaCheck n y := by
        funext y; simp [P_poly, Complex.ofReal_sum, Finset.sum_mul]
      rw [hrew, integral_finsetSum _ fun r _ ↦ hP_term_int r,
        Finset.sum_eq_single 0]
      · simp [integral_const_mul, integral_thetaCheck n]
      · intro r hr hr0
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        let A : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
          (iteratedFDeriv ℝ r (contPoissonKernel n t) x).compContinuousLinearMap
            (fun _ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        have hA : ∀ y : EuclideanSpace ℝ (Fin n),
            ((((r.factorial : ℝ)⁻¹ : ℝ) *
              iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y) : ℝ) : ℂ) *
              thetaCheck n y =
            (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((A (fun _ ↦ y) : ℂ) * thetaCheck n y) := fun y ↦ by
          simp [A, mul_assoc]
        simp_rw [hA]
        rw [integral_const_mul, integral_multilinear_mul_thetaCheck_eq_zero n hr1 A, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ L)) h0
    -- Rewrite the difference as ∫ (P_t(x - y) - P_poly y) * θ̌(y) dy
    have hdiff_eq : (∫ y : EuclideanSpace ℝ (Fin n),
          (contPoissonKernel n t (x - y) : ℂ) * thetaCheck n y) -
        (contPoissonKernel n t x : ℂ) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ((contPoissonKernel n t (x - y) - P_poly y : ℝ) : ℂ) * thetaCheck n y := by
      rw [← hP_int_eq, ← integral_sub hint_Pθ hP_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [sub_mul]
    rw [hdiff_eq]
    -- Pointwise dominating bound g(y) = gNear(y) + gFar1(y) + gFar2(y)
    let fac : ℝ := (1 + ‖x‖) ^ (-((n + L + 1 : ℕ) : ℝ))
    have hfac_pos : 0 < fac := Real.rpow_pos_of_pos (by linarith) _
    have hpow4 : (‖x‖ / 2) ^ (-((n + L + 1 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (n + L + 1) * fac := by
      have hle : 1 + ‖x‖ ≤ 4 * (‖x‖ / 2) := by linarith
      have h1 : (4 * (‖x‖ / 2)) ^ (-((n + L + 1 : ℕ) : ℝ)) ≤ fac :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hle (neg_nonpos.mpr (Nat.cast_nonneg _))
      rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_neg (by norm_num),
        Real.rpow_natCast] at h1
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + L + 1) := by positivity
      calc
        (‖x‖ / 2) ^ (-((n + L + 1 : ℕ) : ℝ))
          = (4 : ℝ) ^ (n + L + 1) * (((4 : ℝ) ^ (n + L + 1))⁻¹ *
              (‖x‖ / 2) ^ (-((n + L + 1 : ℕ) : ℝ))) := by field_simp [h4pos.ne']
        _ ≤ (4 : ℝ) ^ (n + L + 1) * fac := mul_le_mul_of_nonneg_left h1 h4pos.le
    let g1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (Dmax * (4 : ℝ) ^ (n + L + 1) * fac) * (‖y‖ ^ (L + 1) * ‖thetaCheck n y‖)
    let g2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (CθFar * (4 : ℝ) ^ (n + L + 1) * fac) * contPoissonKernel n t (x - y)
    let g3 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (((L + 1 : ℕ) : ℝ) * Dmax * CθTail * (4 : ℝ) ^ (n + L + 1) * fac) *
        (1 + ‖y‖) ^ (-((n : ℝ) + 1))
    have hpt_bd : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖((contPoissonKernel n t (x - y) - P_poly y : ℝ) : ℂ) * thetaCheck n y‖ ≤
          g1 y + g2 y + g3 y := fun y ↦ by
      have hg1_nn : 0 ≤ g1 y := by dsimp only [g1]; positivity
      have hg2_nn : 0 ≤ g2 y := mul_nonneg (by positivity) (contPoissonKernel_nonneg n ht.le _)
      have hg3_nn : 0 ≤ g3 y := mul_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [norm_nonneg y]) _)
      by_cases hy : ‖y‖ < ‖x‖ / 2
      · -- Near region: Taylor remainder bound ≤ g1 y
        have hseg_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x‖ / 2 ≤ ‖x + s • (-y)‖ := fun s hs ↦ by
          have htri : ‖x‖ ≤ ‖x + s • (-y)‖ + ‖s • y‖ := by
            have := norm_add_le (x + s • (-y)) (s • y)
            simpa [smul_neg, add_assoc] using this
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at htri
          have : s * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg y) hs.2
          linarith
        have hT := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le
          (f := contPoissonKernel n t) (x := x) (y := -y) (n := L)
          (M := Dmax * (‖x‖ / 2) ^ (-((n + L + 1 : ℕ) : ℝ)))
          (fun s hs ↦ (hCd_bd (L + 1) t ht _ (norm_pos_iff.mp
            (by linarith [hseg_norm s hs]))).1)
          (fun s hs ↦ by
            have hz_ge := hseg_norm s (Set.Ioo_subset_Icc_self hs)
            have hz_pos : 0 < ‖x + s • (-y)‖ := by linarith
            have hbd_s := (hCd_bd (L + 1) t ht _ (norm_pos_iff.mp hz_pos)).2
            have hexp : -(n : ℝ) - ((L + 1 : ℕ) : ℝ) = -((n + L + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hexp] at hbd_s
            exact hbd_s.trans (mul_le_mul (hCd_le (L + 1) le_rfl)
              (Real.rpow_le_rpow_of_nonpos (by linarith) hz_ge
                (neg_nonpos.mpr (Nat.cast_nonneg _)))
              (Real.rpow_nonneg hz_pos.le _) hDmax_pos.le))
        rw [show x + -y = x - y by abel, Real.norm_eq_abs] at hT
        have hP_eq_T : (∑ r ∈ Finset.range (L + 1),
            ((r.factorial : ℝ)⁻¹ : ℝ) •
              iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y)) = P_poly y := by
          simp [P_poly, smul_eq_mul]
        rw [hP_eq_T, norm_neg] at hT
        have hrem : |contPoissonKernel n t (x - y) - P_poly y| ≤
            Dmax * (4 : ℝ) ^ (n + L + 1) * fac * ‖y‖ ^ (L + 1) := by
          have hfact : (1 : ℝ) ≤ ((L + 1).factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (L + 1))
          refine hT.trans ((div_le_self (by positivity) hfact).trans ?_)
          exact mul_le_mul_of_nonneg_right
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow4 hDmax_pos.le) (by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |contPoissonKernel n t (x - y) - P_poly y| * ‖thetaCheck n y‖ ≤ g1 y := by
          dsimp only [g1]
          calc
            |contPoissonKernel n t (x - y) - P_poly y| * ‖thetaCheck n y‖
              ≤ (Dmax * (4 : ℝ) ^ (n + L + 1) * fac * ‖y‖ ^ (L + 1)) * ‖thetaCheck n y‖ :=
                mul_le_mul_of_nonneg_right hrem (norm_nonneg _)
            _ = (Dmax * (4 : ℝ) ^ (n + L + 1) * fac) * (‖y‖ ^ (L + 1) * ‖thetaCheck n y‖) := by
                ring
        linarith
      · -- Far region ‖y‖ ≥ ‖x‖ / 2: bound P_t(x - y) * θ̌(y) by g2 y and P_poly(y) * θ̌(y) by g3 y
        push Not at hy
        have h1y_ge : 1 + ‖x‖ ≤ 4 * (1 + ‖y‖) := by linarith
        have hinv_y : (1 + ‖y‖) ^ (-((n + L + 1 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (n + L + 1) * fac := by
          have h1 : (4 * (1 + ‖y‖)) ^ (-((n + L + 1 : ℕ) : ℝ)) ≤ fac :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h1y_ge (neg_nonpos.mpr (Nat.cast_nonneg _))
          rw [Real.mul_rpow (by norm_num) (by linarith [norm_nonneg y]),
            Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + L + 1) := by positivity
          calc
            (1 + ‖y‖) ^ (-((n + L + 1 : ℕ) : ℝ))
              = (4 : ℝ) ^ (n + L + 1) * (((4 : ℝ) ^ (n + L + 1))⁻¹ *
                  (1 + ‖y‖) ^ (-((n + L + 1 : ℕ) : ℝ))) := by field_simp [h4pos.ne']
            _ ≤ (4 : ℝ) ^ (n + L + 1) * fac := mul_le_mul_of_nonneg_left h1 h4pos.le
        have hterm1 : |contPoissonKernel n t (x - y)| * ‖thetaCheck n y‖ ≤ g2 y := by
          rw [abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
          dsimp only [g2]
          calc
            contPoissonKernel n t (x - y) * ‖thetaCheck n y‖
              ≤ contPoissonKernel n t (x - y) *
                  (CθFar * (1 + ‖y‖) ^ (-((n + L + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (hθFar y) (contPoissonKernel_nonneg n ht.le _)
            _ ≤ contPoissonKernel n t (x - y) * (CθFar * ((4 : ℝ) ^ (n + L + 1) * fac)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_y hCθFar_pos.le)
                  (contPoissonKernel_nonneg n ht.le _)
            _ = (CθFar * (4 : ℝ) ^ (n + L + 1) * fac) * contPoissonKernel n t (x - y) := by ring
        have hterm2 : |P_poly y| * ‖thetaCheck n y‖ ≤ g3 y := by
          have hP_le : |P_poly y| ≤ ((L + 1 : ℕ) : ℝ) * Dmax * (1 + ‖y‖) ^ L := by
            dsimp only [P_poly]
            calc
              |∑ r ∈ Finset.range (L + 1), ((r.factorial : ℝ)⁻¹ : ℝ) *
                  iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y)|
                ≤ ∑ r ∈ Finset.range (L + 1), |((r.factorial : ℝ)⁻¹ : ℝ) *
                    iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r ∈ Finset.range (L + 1), Dmax * (1 + ‖y‖) ^ L := by
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  have hr_le : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ)⁻¹)]
                  have hinv1 : ((r.factorial : ℝ)⁻¹ : ℝ) ≤ 1 :=
                    inv_le_one_of_one_le₀
                      (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r))
                  have hop := (iteratedFDeriv ℝ r (contPoissonKernel n t) x).le_opNorm
                    (fun _ : Fin r ↦ -y)
                  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg,
                    Real.norm_eq_abs] at hop
                  have hDr : ‖iteratedFDeriv ℝ r (contPoissonKernel n t) x‖ ≤ Dmax := by
                    have h1 := (hCd_bd r t ht x hx_ne).2
                    have hxr : ‖x‖ ^ (-(n : ℝ) - (r : ℝ)) ≤ 1 :=
                      Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by linarith)
                    calc
                      ‖iteratedFDeriv ℝ r (contPoissonKernel n t) x‖
                        ≤ Cd r * ‖x‖ ^ (-(n : ℝ) - (r : ℝ)) := h1
                      _ ≤ Cd r * 1 := mul_le_mul_of_nonneg_left hxr (hCd_pos r).le
                      _ = Cd r := mul_one _
                      _ ≤ Dmax := hCd_le r (by omega)
                  have hy_pow : ‖y‖ ^ r ≤ (1 + ‖y‖) ^ L :=
                    (pow_le_pow_left₀ (norm_nonneg y) (by linarith) r).trans
                      (pow_le_pow_right₀ (by linarith [norm_nonneg y]) hr_le)
                  calc
                    (r.factorial : ℝ)⁻¹ *
                        |iteratedFDeriv ℝ r (contPoissonKernel n t) x (fun _ : Fin r ↦ -y)|
                      ≤ 1 * (‖iteratedFDeriv ℝ r (contPoissonKernel n t) x‖ * ‖y‖ ^ r) :=
                        mul_le_mul hinv1 hop (abs_nonneg _) zero_le_one
                    _ ≤ Dmax * (1 + ‖y‖) ^ L := by
                        rw [one_mul]
                        exact mul_le_mul hDr hy_pow (by positivity) hDmax_pos.le
              _ = ((L + 1 : ℕ) : ℝ) * Dmax * (1 + ‖y‖) ^ L := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          calc
            |P_poly y| * ‖thetaCheck n y‖
              ≤ (((L + 1 : ℕ) : ℝ) * Dmax * (1 + ‖y‖) ^ L) *
                  (CθTail * (1 + ‖y‖) ^ (-((2 * n + 2 * L + 2 : ℕ) : ℝ))) :=
                mul_le_mul hP_le (hθTail y) (norm_nonneg _) (by positivity)
            _ = (((L + 1 : ℕ) : ℝ) * Dmax * CθTail) *
                  ((1 + ‖y‖) ^ (L : ℝ) *
                    (1 + ‖y‖) ^ (-((2 * n + 2 * L + 2 : ℕ) : ℝ))) := by
                rw [Real.rpow_natCast]; ring
            _ = (((L + 1 : ℕ) : ℝ) * Dmax * CθTail) *
                  ((1 + ‖y‖) ^ (-((n + L + 1 : ℕ) : ℝ)) * (1 + ‖y‖) ^ (-((n : ℝ) + 1))) := by
                rw [← Real.rpow_add (by linarith [norm_nonneg y]),
                  ← Real.rpow_add (by linarith [norm_nonneg y])]
                congr 2; push_cast; ring
            _ ≤ (((L + 1 : ℕ) : ℝ) * Dmax * CθTail) *
                  (((4 : ℝ) ^ (n + L + 1) * fac) * (1 + ‖y‖) ^ (-((n : ℝ) + 1))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hinv_y
                    (Real.rpow_nonneg (by linarith [norm_nonneg y]) _)) (by positivity)
            _ = g3 y := by dsimp only [g3]; ring
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htri : |contPoissonKernel n t (x - y) - P_poly y| ≤
            |contPoissonKernel n t (x - y)| + |P_poly y| := abs_sub _ _
        have hprod := mul_le_mul_of_nonneg_right htri (norm_nonneg (thetaCheck n y))
        rw [add_mul] at hprod
        linarith
    have hg1_int : Integrable g1 := (integrable_norm_pow_mul_thetaCheck n (L + 1)).const_mul _
    have hg2_int : Integrable g2 :=
      ((integrable_contPoissonKernel n ht).comp_sub_left x).const_mul _
    have hg3_int : Integrable g3 := hint_dec.const_mul _
    calc
      ‖∫ y : EuclideanSpace ℝ (Fin n),
          ((contPoissonKernel n t (x - y) - P_poly y : ℝ) : ℂ) * thetaCheck n y‖
        ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            ‖((contPoissonKernel n t (x - y) - P_poly y : ℝ) : ℂ) * thetaCheck n y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), (g1 y + g2 y + g3 y) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hg1_int.add hg2_int).add hg3_int) (Filter.Eventually.of_forall hpt_bd)
      _ = (∫ y, g1 y) + (∫ y, g2 y) + (∫ y, g3 y) := by
          exact (integral_add (f := fun y ↦ g1 y + g2 y) (hg1_int.add hg2_int) hg3_int).trans
            (by rw [integral_add hg1_int hg2_int])
      _ = (C₁ + C₂ + C₃) * fac := by
          have hi1 : ∫ y, g1 y = C₁ * fac := by
            dsimp only [g1, C₁, I_mom]; rw [integral_const_mul]; ring
          have hi2 : ∫ y, g2 y = C₂ * fac := by
            dsimp only [g2, C₂]
            rw [integral_const_mul, integral_sub_left_eq_self (contPoissonKernel n t) volume x,
              integral_contPoissonKernel n ht, mul_one]
          have hi3 : ∫ y, g3 y = C₃ * fac := by
            dsimp only [g3, C₃, I_dec]; rw [integral_const_mul]; ring
          rw [hi1, hi2, hi3]; ring
      _ ≤ C * (1 + MeasureTheory.latticeNorm m) ^ (-((n + L + 1 : ℕ) : ℝ)) := by
          have hfac_eq : fac = (1 + MeasureTheory.latticeNorm m) ^ (-((n + L + 1 : ℕ) : ℝ)) := by
            dsimp only [fac, x]
            rw [MeasureTheory.latticeNorm_eq_norm_latticeToEuclid]
          rw [hfac_eq]
          refine mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _)
          dsimp only [C]; linarith [le_max_right Cθ0 (C₁ + C₂ + C₃)]

/-- Shannon-sampled formula for `contPoissonExt (bandlimitedExt b) t x`. -/
private lemma contPoissonExt_bandlimitedExt_eq {n : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : Summable fun j : Fin n → ℤ ↦ ‖b j‖) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    contPoissonExt (bandlimitedExt b) t x =
      ∑' k : Fin n → ℤ,
        (∑' j : Fin n → ℤ, b j *
          ∫ y : EuclideanSpace ℝ (Fin n),
            (contPoissonKernel n t (MeasureTheory.latticeToEuclid (k - j) - y) : ℂ) *
              thetaCheck n y) *
          etaCheck n (x - MeasureTheory.latticeToEuclid k) := by
  obtain ⟨Cθ0, hCθ0_pos, hθ0⟩ := exists_norm_thetaCheck_le n 0
  have hθ_bdd : ∀ y, ‖thetaCheck n y‖ ≤ Cθ0 := fun y ↦ by simpa using hθ0 y
  -- Step 1: swap ∫_y and ∑'_j in contPoissonExt (bandlimitedExt b) t x
  rw [contPoissonExt_def]
  have hstep1 : (∫ y : EuclideanSpace ℝ (Fin n),
        (contPoissonKernel n t (x - y) : ℂ) * bandlimitedExt b y) =
      ∑' j : Fin n → ℤ, b j *
        ∫ y : EuclideanSpace ℝ (Fin n),
          (contPoissonKernel n t ((x - MeasureTheory.latticeToEuclid j) - y) : ℂ) *
            thetaCheck n y := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (contPoissonKernel n t (x - y) : ℂ) * bandlimitedExt b y) =
        fun y ↦ ∑' j : Fin n → ℤ,
          (contPoissonKernel n t (x - y) : ℂ) *
            (b j * thetaCheck n (y - MeasureTheory.latticeToEuclid j)) := by
      funext y; rw [bandlimitedExt_def, tsum_mul_left]
    rw [hrew, integral_tsum]
    · refine tsum_congr fun j ↦ ?_
      have hpull : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (contPoissonKernel n t (x - y) : ℂ) *
              (b j * thetaCheck n (y - MeasureTheory.latticeToEuclid j))) =
          fun y ↦ b j * ((contPoissonKernel n t (x - y) : ℂ) *
            thetaCheck n (y - MeasureTheory.latticeToEuclid j)) := by
        funext y; ring
      rw [hpull, integral_const_mul]
      congr 1
      have htr := integral_add_right_eq_self (μ := volume)
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (contPoissonKernel n t (x - y) : ℂ) *
            thetaCheck n (y - MeasureTheory.latticeToEuclid j))
        (MeasureTheory.latticeToEuclid j)
      rw [← htr]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [add_sub_cancel_right]
      congr 2; abel_nf
    · intro j
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((integrable_contPoissonKernel n ht).comp_sub_left x).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul
          ((continuous_thetaCheck n).comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable)
    · have hbd : ∀ j : Fin n → ℤ,
          ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ‖(contPoissonKernel n t (x - y) : ℂ) *
              (b j * thetaCheck n (y - MeasureTheory.latticeToEuclid j))‖ₑ ≤
            ENNReal.ofReal (‖b j‖ * Cθ0) := fun j ↦ by
        calc
          ∫⁻ y : EuclideanSpace ℝ (Fin n),
              ‖(contPoissonKernel n t (x - y) : ℂ) *
                (b j * thetaCheck n (y - MeasureTheory.latticeToEuclid j))‖ₑ
            ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n),
                ENNReal.ofReal (contPoissonKernel n t (x - y) * (‖b j‖ * Cθ0)) := by
              refine lintegral_mono fun y ↦ ?_
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hθ_bdd _) (norm_nonneg _))
                (contPoissonKernel_nonneg n ht.le _)
          _ = ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin n),
                contPoissonKernel n t (x - y) * (‖b j‖ * Cθ0)) := by
              rw [ofReal_integral_eq_lintegral_ofReal
                (((integrable_contPoissonKernel n ht).comp_sub_left x).mul_const _)
                (Filter.Eventually.of_forall fun y ↦
                  mul_nonneg (contPoissonKernel_nonneg n ht.le _) (by positivity))]
          _ = ENNReal.ofReal (‖b j‖ * Cθ0) := by
              rw [integral_mul_const, integral_sub_left_eq_self (contPoissonKernel n t) volume x,
                integral_contPoissonKernel n ht, one_mul]
      refine ne_of_lt ((tsum_le_tsum hbd).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hb.mul_right Cθ0)]
      exact ENNReal.ofReal_lt_top
  rw [hstep1]
  -- Step 2: apply poissonConv_thetaCheck_shannon and shift m = k - j, then swap j and k
  let g : (Fin n → ℤ) → ℂ := fun m ↦
    ∫ y : EuclideanSpace ℝ (Fin n),
      (contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) : ℂ) * thetaCheck n y
  have hg_bdd : ∀ m : Fin n → ℤ, ‖g m‖ ≤ Cθ0 := fun m ↦ by
    have hbd : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖(contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) : ℂ) * thetaCheck n y‖ ≤
          contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) * Cθ0 := fun y ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
      exact mul_le_mul_of_nonneg_left (hθ_bdd y) (contPoissonKernel_nonneg n ht.le _)
    calc
      ‖g m‖ ≤ ∫ y, ‖(contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) : ℂ) *
          thetaCheck n y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, contPoissonKernel n t (MeasureTheory.latticeToEuclid m - y) * Cθ0 :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((integrable_contPoissonKernel n ht).comp_sub_left _).mul_const _)
            (Filter.Eventually.of_forall hbd)
      _ = Cθ0 := by
          rw [integral_mul_const, integral_sub_left_eq_self (contPoissonKernel n t) _,
            integral_contPoissonKernel n ht, one_mul]
  have hsh : ∀ j : Fin n → ℤ,
      b j * ∫ y : EuclideanSpace ℝ (Fin n),
        (contPoissonKernel n t ((x - MeasureTheory.latticeToEuclid j) - y) : ℂ) * thetaCheck n y =
      ∑' k : Fin n → ℤ, b j * g (k - j) * etaCheck n (x - MeasureTheory.latticeToEuclid k) :=
    fun j ↦ by
      rw [poissonConv_thetaCheck_shannon n ht (x - MeasureTheory.latticeToEuclid j),
        ← tsum_mul_left]
      have hshift := ((Equiv.subRight j).tsum_eq (fun m ↦
        b j * (g m * etaCheck n (x - MeasureTheory.latticeToEuclid j -
          MeasureTheory.latticeToEuclid m)))).symm
      rw [hshift]
      refine tsum_congr fun k ↦ ?_
      have hsub : x - MeasureTheory.latticeToEuclid j - MeasureTheory.latticeToEuclid (k - j) =
          x - MeasureTheory.latticeToEuclid k := by
        simp only [MeasureTheory.latticeToEuclid_sub]; abel
      simp only [Equiv.subRight_apply]; rw [hsub]; ring
  simp_rw [hsh]
  -- Swap ∑'_j and ∑'_k using summability of ‖b j‖ * Cθ0 * ‖η̌(x - k)‖
  have hη_summ : Summable (fun k : Fin n → ℤ ↦
      ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖) :=
    summable_norm_etaCheck_lattice n x
  have hprod : Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      b p.1 * g (p.2 - p.1) * etaCheck n (x - MeasureTheory.latticeToEuclid p.2)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((hb.mul_right Cθ0).mul_of_nonneg hη_summ (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _))
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg_bdd _) (norm_nonneg _)) (norm_nonneg _)
  have hswap := Summable.tsum_comm' hprod
    (fun j ↦ hprod.comp_injective (i := fun k ↦ (j, k)) (fun _ _ h ↦ (Prod.mk.inj h).2))
    (fun k ↦ hprod.comp_injective (i := fun j ↦ (j, k)) (fun _ _ h ↦ (Prod.mk.inj h).1))
  have hswap' : (∑' j : Fin n → ℤ, ∑' k : Fin n → ℤ,
      b j * g (k - j) * etaCheck n (x - MeasureTheory.latticeToEuclid k)) =
    ∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ,
      b j * g (k - j) * etaCheck n (x - MeasureTheory.latticeToEuclid k) := by
    simpa only [Function.comp_def] using hswap.symm
  rw [hswap']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_mul_right]

/-- Continuous `L^p(ℝ^n)` Poisson maximal bound for `bandlimitedExt b` (`b ∈ H^p(ℤ^n)`). -/
public theorem exists_lintegral_contPoissonMaximalENorm_bandlimitedExt_rpow_le (n : ℕ) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MeasureTheory.MemDiscreteHardy p b →
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        contPoissonMaximalENorm (bandlimitedExt b) x ^ p ≤
        ENNReal.ofReal C * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
  let L : ℕ := Nat.ceil (((n : ℝ) + 1) / p) + 1
  obtain ⟨Cerr, hCerr_pos, herr⟩ := exists_norm_poissonConv_thetaCheck_sub_discrete_le n L
  have hLp : (n : ℝ) < ((n + L + 1 : ℕ) : ℝ) * p := by
    have h1 : ((n : ℝ) + 1) / p ≤ (Nat.ceil (((n : ℝ) + 1) / p) : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) + 1 ≤ (Nat.ceil (((n : ℝ) + 1) / p) : ℝ) * p :=
      (div_le_iff₀ hp₀).mp h1
    dsimp only [L]; push_cast; nlinarith
  have hS_err : Summable (fun m : Fin n → ℤ ↦
      (1 + MeasureTheory.latticeNorm m) ^ (-(((n + L + 1 : ℕ) : ℝ) * p))) :=
    summable_one_add_latticeNorm_rpow_neg n hLp
  let Serr : ℝ := ∑' m : Fin n → ℤ,
      (1 + MeasureTheory.latticeNorm m) ^ (-(((n + L + 1 : ℕ) : ℝ) * p))
  have hSerr_nn : 0 ≤ Serr :=
    tsum_nonneg fun m ↦ Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg m]) _
  have hη_lt : (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖etaCheck n x‖ₑ ^ p) < ⊤ :=
    lintegral_enorm_etaCheck_rpow_lt_top n hp₀
  let Iη : ℝ := (∫⁻ x : EuclideanSpace ℝ (Fin n), ‖etaCheck n x‖ₑ ^ p).toReal
  have hIη_nn : 0 ≤ Iη := ENNReal.toReal_nonneg
  let C : ℝ := Iη * (1 + Cerr ^ p * Serr) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Iη * (1 + Cerr ^ p * Serr) := by positivity
    linarith
  refine ⟨C, hC_pos, fun b hb ↦ ?_⟩
  have hb_lp_lt : (∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p) < ⊤ :=
    (tsum_enorm_rpow_le_hardy hp₀ b).trans_lt (ENNReal.rpow_lt_top_of_nonneg hp₀.le hb.2.ne)
  have hb_l1 : Summable (fun j : Fin n → ℤ ↦ ‖b j‖) :=
    summable_norm_of_tsum_rpow_lt_top hp₀ hp₁ hb_lp_lt
  -- Pointwise bound on contPoissonMaximalENorm (bandlimitedExt b) x ^ p
  let A_k : (Fin n → ℤ) → ℝ≥0∞ := fun k ↦
    MeasureTheory.discretePoissonMaximalENorm b k ^ p +
      ENNReal.ofReal (Cerr ^ p) *
        ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p *
          ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
            (-(((n + L + 1 : ℕ) : ℝ) * p)))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      contPoissonMaximalENorm (bandlimitedExt b) x ^ p ≤
        ∑' k : Fin n → ℤ, A_k k * ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p := by
    intro x
    have hsup : contPoissonMaximalENorm (bandlimitedExt b) x ≤
        ∑' k : Fin n → ℤ,
          (MeasureTheory.discretePoissonMaximalENorm b k +
            ENNReal.ofReal Cerr * ∑' j : Fin n → ℤ,
              ‖b j‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                (-((n + L + 1 : ℕ) : ℝ)))) *
            ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ := by
      rw [contPoissonMaximalENorm_def]
      refine iSup_le fun t ↦ ?_
      rw [contPoissonExt_bandlimitedExt_eq hb_l1 t.property x]
      refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k ↦ ?_)
      rw [eNorm_mul]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      -- Compare ∑'_j b j * (P_t * θ̌)(k - j) with discretePoissonConv b t k
      let E_ker : (Fin n → ℤ) → ℂ := fun m ↦
        (∫ y : EuclideanSpace ℝ (Fin n),
          (contPoissonKernel n t.val (MeasureTheory.latticeToEuclid m - y) : ℂ) *
            thetaCheck n y) -
        (MeasureTheory.discretePoissonKernel n t.val m : ℂ)
      have hsP : Summable (fun j : Fin n → ℤ ↦
          (MeasureTheory.discretePoissonKernel n t.val (k - j) : ℂ) * b j) :=
        MeasureTheory.summable_discretePoissonConvWith_of_summable_norm _ hb_l1 t.property.le k
      have hsE : Summable (fun j : Fin n → ℤ ↦ b j * E_ker (k - j)) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (hb_l1.mul_right Cerr)
        rw [norm_mul]
        have h1 := herr t.val t.property (k - j)
        have h2 : (1 + MeasureTheory.latticeNorm (k - j)) ^ (-((n + L + 1 : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [MeasureTheory.latticeNorm_nonneg (k - j)])
            (neg_nonpos.mpr (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_left (h1.trans (by nlinarith)) (norm_nonneg _)
      have hdecomp : (∑' j : Fin n → ℤ, b j *
            ∫ y : EuclideanSpace ℝ (Fin n),
              (contPoissonKernel n t.val (MeasureTheory.latticeToEuclid (k - j) - y) : ℂ) *
                thetaCheck n y) =
          MeasureTheory.discretePoissonConv b t.val k +
            ∑' j : Fin n → ℤ, b j * E_ker (k - j) := by
        rw [MeasureTheory.discretePoissonConv_def, ← hsP.tsum_add hsE]
        refine tsum_congr fun j ↦ ?_
        simp only [E_ker]; ring
      rw [hdecomp]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact le_iSup (fun s : {t : ℝ // 0 < t} ↦
          ‖MeasureTheory.discretePoissonConv b s.val k‖ₑ) t
      · calc
          ‖∑' j : Fin n → ℤ, b j * E_ker (k - j)‖ₑ
            ≤ ∑' j : Fin n → ℤ, ‖b j * E_ker (k - j)‖ₑ := eNorm_tsum_le_tsum_eNorm
          _ ≤ ∑' j : Fin n → ℤ,
                ENNReal.ofReal Cerr * (‖b j‖ₑ *
                  ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                    (-((n + L + 1 : ℕ) : ℝ)))) := by
              refine tsum_le_tsum fun j ↦ ?_
              rw [eNorm_mul, ← ofReal_norm (E_ker (k - j))]
              calc
                ‖b j‖ₑ * ENNReal.ofReal ‖E_ker (k - j)‖
                  ≤ ‖b j‖ₑ * ENNReal.ofReal (Cerr *
                      (1 + MeasureTheory.latticeNorm (k - j)) ^ (-((n + L + 1 : ℕ) : ℝ))) := by
                    gcongr; exact herr t.val t.property (k - j)
                _ = ENNReal.ofReal Cerr * (‖b j‖ₑ *
                      ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                        (-((n + L + 1 : ℕ) : ℝ)))) := by
                    rw [ENNReal.ofReal_mul hCerr_pos.le]; ring
          _ = ENNReal.ofReal Cerr * ∑' j : Fin n → ℤ,
                ‖b j‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                  (-((n + L + 1 : ℕ) : ℝ))) := ENNReal.tsum_mul_left
    calc
      contPoissonMaximalENorm (bandlimitedExt b) x ^ p
        ≤ (∑' k : Fin n → ℤ,
            (MeasureTheory.discretePoissonMaximalENorm b k +
              ENNReal.ofReal Cerr * ∑' j : Fin n → ℤ,
                ‖b j‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                  (-((n + L + 1 : ℕ) : ℝ)))) *
              ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow hsup hp₀.le
      _ ≤ ∑' k : Fin n → ℤ,
            ((MeasureTheory.discretePoissonMaximalENorm b k +
              ENNReal.ofReal Cerr * ∑' j : Fin n → ℤ,
                ‖b j‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                  (-((n + L + 1 : ℕ) : ℝ)))) *
              ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ) ^ p :=
          ennreal_tsum_rpow_le _ hp₀ hp₁
      _ ≤ ∑' k : Fin n → ℤ, A_k k * ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          calc
            (MeasureTheory.discretePoissonMaximalENorm b k +
                ENNReal.ofReal Cerr * ∑' j : Fin n → ℤ,
                  ‖b j‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                    (-((n + L + 1 : ℕ) : ℝ)))) ^ p
              ≤ MeasureTheory.discretePoissonMaximalENorm b k ^ p +
                  (ENNReal.ofReal Cerr * ∑' j : Fin n → ℤ,
                    ‖b j‖ₑ * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                      (-((n + L + 1 : ℕ) : ℝ)))) ^ p :=
                ENNReal.rpow_add_le_add_rpow _ _ hp₀.le hp₁
            _ ≤ A_k k := by
                dsimp only [A_k]
                refine add_le_add le_rfl ?_
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
                  ENNReal.ofReal_rpow_of_nonneg hCerr_pos.le hp₀.le]
                refine mul_le_mul_of_nonneg_left ?_ bot_le
                refine (ennreal_tsum_rpow_le _ hp₀ hp₁).trans (tsum_le_tsum fun j ↦ ?_)
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
                  ENNReal.ofReal_rpow_of_nonneg
                    (Real.rpow_nonneg (by linarith [MeasureTheory.latticeNorm_nonneg (k - j)]) _)
                    hp₀.le,
                  ← Real.rpow_mul (by linarith [MeasureTheory.latticeNorm_nonneg (k - j)]),
                  neg_mul]
  -- Integrate over x ∈ ℝ^n using Tonelli
  have hmeas_η : ∀ k : Fin n → ℤ,
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        A_k k * ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p) volume := fun k ↦ by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p) :=
      ENNReal.continuous_rpow_const.comp
        ((continuous_etaCheck n).comp (continuous_id.sub continuous_const)).eNorm
    exact (aemeasurable_const.mul hc.aemeasurable)
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin n), contPoissonMaximalENorm (bandlimitedExt b) x ^ p
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ∑' k : Fin n → ℤ, A_k k * ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p :=
        lintegral_mono hpt
    _ = ∑' k : Fin n → ℤ, ∫⁻ x : EuclideanSpace ℝ (Fin n),
          A_k k * ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p :=
        lintegral_tsum hmeas_η
    _ = ∑' k : Fin n → ℤ, A_k k * ENNReal.ofReal Iη := by
        refine tsum_congr fun k ↦ ?_
        have hmeas_k : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
            ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p) :=
          (ENNReal.continuous_rpow_const.comp
            ((continuous_etaCheck n).comp (continuous_id.sub continuous_const)).eNorm).measurable
        rw [lintegral_const_mul _ hmeas_k]
        have htr : (∫⁻ x : EuclideanSpace ℝ (Fin n),
              ‖etaCheck n (x - MeasureTheory.latticeToEuclid k)‖ₑ ^ p) =
            ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖etaCheck n x‖ₑ ^ p :=
          lintegral_sub_right_eq_self (fun x ↦ ‖etaCheck n x‖ₑ ^ p) _
        rw [htr, ENNReal.ofReal_toReal hη_lt.ne]
    _ = ENNReal.ofReal Iη * ∑' k : Fin n → ℤ, A_k k := by
        rw [ENNReal.tsum_mul_right, mul_comm]
    _ ≤ ENNReal.ofReal C * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
        have hsum_Ak : (∑' k : Fin n → ℤ, A_k k) ≤
            ENNReal.ofReal (1 + Cerr ^ p * Serr) *
              MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
          have h1 : (∑' k : Fin n → ℤ, A_k k) =
              (∑' k : Fin n → ℤ, MeasureTheory.discretePoissonMaximalENorm b k ^ p) +
                ENNReal.ofReal (Cerr ^ p) * ∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ,
                  ‖b j‖ₑ ^ p * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                    (-(((n + L + 1 : ℕ) : ℝ) * p))) := by
            dsimp only [A_k]; rw [tsum_add, ENNReal.tsum_mul_left]
          have h2 : (∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ,
                ‖b j‖ₑ ^ p * ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                  (-(((n + L + 1 : ℕ) : ℝ) * p)))) =
              ENNReal.ofReal Serr * ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p := by
            rw [tsum_comm]
            have hinner : ∀ j : Fin n → ℤ,
                (∑' k : Fin n → ℤ, ‖b j‖ₑ ^ p *
                  ENNReal.ofReal ((1 + MeasureTheory.latticeNorm (k - j)) ^
                    (-(((n + L + 1 : ℕ) : ℝ) * p)))) =
                ‖b j‖ₑ ^ p * ENNReal.ofReal Serr := fun j ↦ by
              rw [ENNReal.tsum_mul_left]
              congr 1
              have hsh := (Equiv.subRight j).tsum_eq (fun m ↦
                ENNReal.ofReal ((1 + MeasureTheory.latticeNorm m) ^
                  (-(((n + L + 1 : ℕ) : ℝ) * p))))
              simp only [Equiv.subRight_apply] at hsh
              rw [hsh, ← ENNReal.ofReal_tsum_of_nonneg
                  (fun m ↦ Real.rpow_nonneg
                    (by linarith [MeasureTheory.latticeNorm_nonneg m]) _) hS_err]
            simp_rw [hinner, ENNReal.tsum_mul_right, mul_comm]
          rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          calc
            (∑' k : Fin n → ℤ, MeasureTheory.discretePoissonMaximalENorm b k ^ p) +
                ENNReal.ofReal (Cerr ^ p * Serr) * ∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p
              ≤ MeasureTheory.discreteHardyEQuasinorm p b ^ p +
                  ENNReal.ofReal (Cerr ^ p * Serr) *
                    MeasureTheory.discreteHardyEQuasinorm p b ^ p :=
                add_le_add (tsum_poissonMax_rpow_le_hardy hp₀ b)
                  (mul_le_mul_of_nonneg_left (tsum_enorm_rpow_le_hardy hp₀ b) bot_le)
            _ = (1 + ENNReal.ofReal (Cerr ^ p * Serr)) *
                  MeasureTheory.discreteHardyEQuasinorm p b ^ p := by ring
            _ = ENNReal.ofReal (1 + Cerr ^ p * Serr) *
                  MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
                rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        calc
          ENNReal.ofReal Iη * ∑' k : Fin n → ℤ, A_k k
            ≤ ENNReal.ofReal Iη * (ENNReal.ofReal (1 + Cerr ^ p * Serr) *
                MeasureTheory.discreteHardyEQuasinorm p b ^ p) :=
              mul_le_mul_of_nonneg_left hsum_Ak bot_le
          _ = ENNReal.ofReal (Iη * (1 + Cerr ^ p * Serr)) *
                MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hIη_nn]
          _ ≤ ENNReal.ofReal C * MeasureTheory.discreteHardyEQuasinorm p b ^ p := by
              gcongr; dsimp only [C]; linarith

end StepA


end PaperLib
