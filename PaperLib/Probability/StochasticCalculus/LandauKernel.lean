module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multivariate Landau Kernels and Convolution Polynomials

Tensor-product multivariate Landau kernel convolutions on `Fin d → ℝ`, explicit polynomial
representation in `MvPolynomial (Fin d) ℝ` for compactly supported continuous functions,
differentiation under the integral sign for partial derivatives, and uniform box convergence.

## Main declarations

* `ProbabilityTheory.multidimLandauConv`, `ProbabilityTheory.multidimLandauPoly`,
  `ProbabilityTheory.eval_multidimLandauPoly`,
  `ProbabilityTheory.eval_pderiv_eq_multidimLandauConv`,
  `ProbabilityTheory.tendsto_iSup_multidimLandauConv`.

## References

* Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei Lin, *FESSNC: Fast Exponentially Stable and Safe
  Neural Controller*, arXiv:2405.11406 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. One-dimensional Landau kernel estimates and binomial expansion -/

section LandauHelpers

private lemma continuous_finsetProd {ι E : Type*} [TopologicalSpace E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def landau1DPiece (n : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (1 - t ^ 2) ^ n else 0

private lemma landau1DPiece_eq_indicator (n : ℕ) :
    landau1DPiece n = (Icc (-1 : ℝ) 1).indicator (fun t ↦ (1 - t ^ 2) ^ n) := by
  ext t; simp only [landau1DPiece, indicator_apply, Set.mem_Icc, abs_le]

private lemma integral_landau1DPiece_eq (n : ℕ) :
    ∫ u : ℝ, landau1DPiece n u = ∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n := by
  rw [landau1DPiece_eq_indicator, integral_indicator measurableSet_Icc]

private lemma landau1DPiece_nonneg (n : ℕ) (t : ℝ) : 0 ≤ landau1DPiece n t := by
  dsimp [landau1DPiece]
  split_ifs with ht <;> [exact pow_nonneg (by nlinarith [abs_le.mp ht]) n; rfl]

private lemma integrable_landau1DPiece (n : ℕ) : Integrable (landau1DPiece n) volume := by
  rw [landau1DPiece_eq_indicator, integrable_indicator_iff measurableSet_Icc]
  exact ((continuous_const.sub (continuous_id.pow 2)).pow n).continuousOn.integrableOn_compact
    isCompact_Icc

private lemma one_div_add_one_le_integral_landau1DPiece (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ ∫ t : ℝ, landau1DPiece n t := by
  have hcont2 : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ n) :=
    (continuous_const.sub (continuous_id.pow 2)).pow n
  have hcont1 : Continuous (fun t : ℝ ↦ (1 - t) ^ n) := (continuous_const.sub continuous_id).pow n
  rw [integral_landau1DPiece_eq, integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ)),
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont2.intervalIntegrable (μ := volume) (-1) 0)
    (hcont2.intervalIntegrable (μ := volume) 0 1)).symm
  have hnonneg : 0 ≤ ∫ t in (-1 : ℝ)..0, (1 - t ^ 2) ^ n :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      pow_nonneg (by nlinarith [ht.1, ht.2]) n
  have hle : ∫ t in (0 : ℝ)..1, (1 - t) ^ n ≤ ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n :=
    intervalIntegral.integral_mono_on (by norm_num)
      (hcont1.intervalIntegrable (μ := volume) 0 1)
      (hcont2.intervalIntegrable (μ := volume) 0 1) fun t ht ↦
        pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by nlinarith [ht.1, ht.2]) n
  have hsub : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ∫ t in (0 : ℝ)..1, t ^ n := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t : ℝ ↦ t ^ n) 1
  rw [hsub, integral_pow] at hle
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, one_pow] at hle; linarith

private lemma integral_landau1DPiece_pos (n : ℕ) : 0 < ∫ t : ℝ, landau1DPiece n t :=
  lt_of_lt_of_le (by positivity) (one_div_add_one_le_integral_landau1DPiece n)

private noncomputable def landauKernel (n : ℕ) (t : ℝ) : ℝ :=
  (∫ u : ℝ, landau1DPiece n u)⁻¹ * landau1DPiece n t

private lemma landauKernel_nonneg (n : ℕ) (t : ℝ) : 0 ≤ landauKernel n t :=
  mul_nonneg (inv_nonneg.mpr (integral_landau1DPiece_pos n).le) (landau1DPiece_nonneg n t)

private lemma integrable_landauKernel (n : ℕ) : Integrable (landauKernel n) volume :=
  (integrable_landau1DPiece n).const_mul _

private lemma integral_landauKernel (n : ℕ) : ∫ t : ℝ, landauKernel n t = 1 := by
  simp only [landauKernel, integral_const_mul]
  exact inv_mul_cancel₀ (integral_landau1DPiece_pos n).ne'

private lemma landauKernel_le_of_delta {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : δ ≤ |t|) :
    landauKernel n t ≤ ((n : ℝ) + 1) * (1 - δ ^ 2) ^ n := by
  have hc_le : (∫ u : ℝ, landau1DPiece n u)⁻¹ ≤ (n : ℝ) + 1 := by
    simpa only [one_div, inv_inv] using
      inv_anti₀ (by positivity) (one_div_add_one_le_integral_landau1DPiece n)
  have hp_le : landau1DPiece n t ≤ (1 - δ ^ 2) ^ n := by
    dsimp [landau1DPiece]; split_ifs with ht1
    · exact pow_le_pow_left₀ (by nlinarith [abs_le.mp ht1])
        (by nlinarith [sq_abs t, sq_nonneg δ]) n
    · exact pow_nonneg (by nlinarith [hδ0, hδ1]) n
  exact mul_le_mul hc_le hp_le (landau1DPiece_nonneg n t) (by positivity)

private lemma integral_prod_landauKernel (d n : ℕ) :
    ∫ t : Fin d → ℝ, ∏ k : Fin d, landauKernel n (t k) = 1 := by
  have hpi : ∫ t : Fin d → ℝ, ∏ k : Fin d, landauKernel n (t k) =
      ∏ k : Fin d, ∫ u : ℝ, landauKernel n u := by
    simpa only [volume_pi] using integral_fintype_prod_volume_eq_prod
      (fun (_ : Fin d) (u : ℝ) ↦ landauKernel n u)
  rw [hpi]; simp [integral_landauKernel]

private noncomputable def landauCoeffFn (n : ℕ) (R : ℝ) (j : Fin (2 * n + 1)) (y : ℝ) : ℝ :=
  (∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ *
    ∑ m ∈ Finset.range (n + 1),
      if j.val ≤ 2 * m then
        ((Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) *
          (Nat.choose (2 * m) j.val : ℝ)) * (-y) ^ (2 * m - j.val)
      else 0

private lemma continuous_landauCoeffFn (n : ℕ) (R : ℝ) (j : Fin (2 * n + 1)) :
    Continuous (landauCoeffFn n R j) :=
  continuous_const.mul <| continuous_finsetSum _ fun _ _ ↦ by
    split_ifs <;> [exact continuous_const.mul (continuous_neg.pow _); exact continuous_const]

private lemma sum_landauCoeffFn_eq (n : ℕ) (R u y : ℝ) :
    (∑ j : Fin (2 * n + 1), landauCoeffFn n R j y * u ^ j.val) =
      (∫ v in Icc (-1 : ℝ) 1, (1 - v ^ 2) ^ n)⁻¹ * R⁻¹ * (1 - ((u - y) / R) ^ 2) ^ n := by
  let c : ℝ := (∫ v in Icc (-1 : ℝ) 1, (1 - v ^ 2) ^ n)⁻¹ * R⁻¹
  have hfac : (∑ j : Fin (2 * n + 1), landauCoeffFn n R j y * u ^ j.val) =
      c * ∑ j : Fin (2 * n + 1), (∑ m ∈ Finset.range (n + 1),
        if j.val ≤ 2 * m then
          ((Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) *
            (Nat.choose (2 * m) j.val : ℝ)) * (-y) ^ (2 * m - j.val)
        else 0) * u ^ j.val := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [landauCoeffFn, c]; ring
  rw [hfac]; change c * _ = c * _; congr 1
  have hswap : (∑ j : Fin (2 * n + 1), (∑ m ∈ Finset.range (n + 1),
        if j.val ≤ 2 * m then
          ((Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) *
            (Nat.choose (2 * m) j.val : ℝ)) * (-y) ^ (2 * m - j.val)
        else 0) * u ^ j.val) =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) *
          ∑ j : Fin (2 * n + 1),
            if j.val ≤ 2 * m then (Nat.choose (2 * m) j.val : ℝ) * u ^ j.val * (-y) ^ (2 * m -
              j.val)
            else 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  have hbin (m : ℕ) (hm : m ∈ Finset.range (n + 1)) :
      (∑ j : Fin (2 * n + 1),
        if j.val ≤ 2 * m then (Nat.choose (2 * m) j.val : ℝ) * u ^ j.val * (-y) ^ (2 * m - j.val)
        else 0) = (u - y) ^ (2 * m) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_fin_eq_sum_range]
    have hfilt : (Finset.range (2 * n + 1)).filter (· ≤ 2 * m) = Finset.range (2 * m + 1) := by
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ↓reduceDIte]; split_ifs <;> ring
  have hpow : (1 - ((u - y) / R) ^ 2) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) * (u - y) ^ (2 * m) := by
    rw [sub_eq_neg_add, add_pow]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [one_pow, mul_one]
    rw [show -((u - y) / R) ^ 2 = (-1 : ℝ) * (R⁻¹ ^ 2 * (u - y) ^ 2) by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]; ring
  rw [hpow]; exact Finset.sum_congr rfl fun m hm ↦ by rw [hbin m hm]

/-! ### 2. Multivariate Landau convolution and polynomial operators -/

/-- **Multivariate Landau kernel convolution** `(L_{n, R} G)(x)` of degree parameter `n` and scale
`R` on `Fin d → ℝ`, set to `0` when `R ≤ 0`. -/
def multidimLandauConv {d : ℕ} (n : ℕ) (R : ℝ)
    (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  if 0 < R then
    ∫ y : Fin d → ℝ, G y * ∏ k : Fin d,
      ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ * (1 - ((x k - y k) / R) ^ 2) ^ n)
  else 0

/-- Definitional unfolding of `multidimLandauConv`. -/
theorem multidimLandauConv_def {d : ℕ} (n : ℕ) (R : ℝ) (G : (Fin d → ℝ) → ℝ) :
    multidimLandauConv n R G = fun x ↦ if 0 < R then
      ∫ y : Fin d → ℝ, G y * ∏ k : Fin d,
        ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ * (1 - ((x k - y k) / R) ^ 2) ^ n)
      else 0 := by ext x; rw [multidimLandauConv]

@[simp, grind =]
theorem multidimLandauConv_apply {d : ℕ} (n : ℕ) (R : ℝ) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multidimLandauConv n R G x = if 0 < R then
      ∫ y : Fin d → ℝ, G y * ∏ k : Fin d,
        ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ * (1 - ((x k - y k) / R) ^ 2) ^ n)
      else 0 := by rw [multidimLandauConv]

/-- **Multivariate Landau convolution polynomial** `P_{n, R}(G) ∈ MvPolynomial (Fin d) ℝ`, set to
`0` when `R ≤ 0`. -/
def multidimLandauPoly {d : ℕ} (n : ℕ) (R : ℝ) (G : (Fin d → ℝ) → ℝ) : MvPolynomial (Fin d) ℝ :=
  if 0 < R then ∑ α : Fin d → Fin (2 * n + 1),
    MvPolynomial.C (∫ y : Fin d → ℝ, G y * ∏ k : Fin d,
      ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ * ∑ m ∈ Finset.range (n + 1),
        if (α k).val ≤ 2 * m then ((Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) *
          (Nat.choose (2 * m) (α k).val : ℝ)) * (-y k) ^ (2 * m - (α k).val) else 0)) *
      ∏ k : Fin d, MvPolynomial.X k ^ (α k).val
  else 0

/-- Definitional unfolding of `multidimLandauPoly`. -/
theorem multidimLandauPoly_def {d : ℕ} (n : ℕ) (R : ℝ) (G : (Fin d → ℝ) → ℝ) :
    multidimLandauPoly n R G = if 0 < R then ∑ α : Fin d → Fin (2 * n + 1),
      MvPolynomial.C (∫ y : Fin d → ℝ, G y * ∏ k : Fin d,
        ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ * ∑ m ∈ Finset.range (n + 1),
          if (α k).val ≤ 2 * m then ((Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * R⁻¹ ^ (2 * m) *
            (Nat.choose (2 * m) (α k).val : ℝ)) * (-y k) ^ (2 * m - (α k).val) else 0)) *
        ∏ k : Fin d, MvPolynomial.X k ^ (α k).val
    else 0 := by rw [multidimLandauPoly]

private lemma continuous_box_bound {d : ℕ} {M : ℝ} (_hM : 0 ≤ M)
    {G : (Fin d → ℝ) → ℝ} (hG_cont : Continuous G)
    (hG_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G y = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Fin d → ℝ, |G y| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc
    (a := -(M + 1)) (b := M + 1)).exists_bound_of_continuousOn hG_cont.continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun y ↦ ?_⟩
  by_cases hy : ∃ k, M + 1 < |y k|
  · rw [hG_supp y hy, abs_zero]; exact le_max_left _ _
  · push Not at hy
    simpa only [Real.norm_eq_abs] using (hK y fun k _ ↦ abs_le.mp (hy k)).trans (le_max_right 0 K)

private lemma integrable_mul_of_box_supp {d : ℕ} {M : ℝ} (_hM : 0 ≤ M)
    {G : (Fin d → ℝ) → ℝ} (hG_cont : Continuous G)
    (hG_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G y = 0)
    {Ψ : (Fin d → ℝ) → ℝ} (hΨ_cont : Continuous Ψ) :
    Integrable (fun y : Fin d → ℝ ↦ G y * Ψ y) volume := by
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (-(M + 1)) (M + 1)
  have hind : (fun y : Fin d → ℝ ↦ G y * Ψ y) =
      box.indicator (fun y : Fin d → ℝ ↦ G y * Ψ y) := by
    ext y; by_cases hy : y ∈ box
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; simp only [box, mem_univ_pi, Set.mem_Icc, not_forall] at hy
      obtain ⟨k, hk⟩ := hy
      have hk_abs : M + 1 < |y k| := by
        rcases le_or_gt (-(M + 1)) (y k) with h0 | h0
        · exact lt_of_lt_of_le (lt_of_not_ge fun hle ↦ hk ⟨h0, hle⟩) (le_abs_self _)
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      rw [hG_supp y ⟨k, hk_abs⟩, zero_mul]
  rw [hind, integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  exact (hG_cont.mul hΨ_cont).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Evaluating `multidimLandauPoly n R G` at `x` equals `multidimLandauConv n R G x` for any `R > 0`
and any continuous `G` supported in `[-M - 1, M + 1]^d`. -/
theorem eval_multidimLandauPoly {d : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ)
    {G : (Fin d → ℝ) → ℝ} (hG_cont : Continuous G)
    (hG_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G y = 0) (x : Fin d → ℝ) :
    MvPolynomial.eval x (multidimLandauPoly n R G) = multidimLandauConv n R G x := by
  classical
  rw [multidimLandauPoly_def, multidimLandauConv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hR h,
    ite_eq_left_iff.mpr fun h ↦ absurd hR h]
  have hint (α : Fin d → Fin (2 * n + 1)) :
      Integrable (fun y : Fin d → ℝ ↦
        (G y * ∏ k : Fin d, landauCoeffFn n R (α k) (y k)) * ∏ k : Fin d, x k ^ (α k).val) volume :=
    (integrable_mul_of_box_supp hM hG_cont hG_supp
      (continuous_finsetProd (E := Fin d → ℝ) Finset.univ _ fun k _ ↦
        (continuous_landauCoeffFn n R (α k)).comp (continuous_apply k))).mul_const _
  change MvPolynomial.eval x (∑ α : Fin d → Fin (2 * n + 1),
      MvPolynomial.C (∫ y : Fin d → ℝ, G y * ∏ k : Fin d, landauCoeffFn n R (α k) (y k)) *
        ∏ k : Fin d, MvPolynomial.X k ^ (α k).val) = _
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, map_pow]
  simp_rw [← integral_mul_const]; rw [← integral_finsetSum Finset.univ fun α _ ↦ hint α]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : (∑ α : Fin d → Fin (2 * n + 1),
      (G y * ∏ k : Fin d, landauCoeffFn n R (α k) (y k)) * ∏ k : Fin d, x k ^ (α k).val) =
      G y * ∑ α : Fin d → Fin (2 * n + 1),
        ∏ k : Fin d, (landauCoeffFn n R (α k) (y k) * x k ^ (α k).val) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_assoc, Finset.prod_mul_distrib]
  rw [h1, ← Fintype.prod_sum fun (k : Fin d) (j : Fin (2 * n + 1)) ↦
    landauCoeffFn n R j (y k) * x k ^ j.val]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ sum_landauCoeffFn_eq n R (x k) (y k)

/-! ### 3. Translation invariance, partial differentiation, and uniform box convergence -/

private lemma continuous_landauWeight {d : ℕ} (n : ℕ) (R : ℝ) (x : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ ↦ ∏ k : Fin d,
      ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ *
        (1 - ((x k - y k : ℝ) / R) ^ 2) ^ n)) :=
  continuous_finsetProd (E := Fin d → ℝ) Finset.univ _ fun k _ ↦
    (continuous_const (y := (∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹)).mul
      (((continuous_const (y := (1 : ℝ))).sub
        ((((continuous_const (y := x k)).sub (continuous_apply k)).div_const R).pow 2)).pow n)

private lemma integral_pi_add_const_mul : ∀ {d : ℕ} (x : Fin d → ℝ) {R : ℝ} (_ : 0 < R)
    (Φ : (Fin d → ℝ) → ℝ), Integrable Φ volume →
    Integrable (fun t : Fin d → ℝ ↦ Φ (fun k ↦ x k + R * t k)) volume →
    (∫ y : Fin d → ℝ, Φ y) = R ^ d * ∫ t : Fin d → ℝ, Φ (fun k ↦ x k + R * t k)
  | 0, x, R, _hR, Φ, _hΦ, _hΦR => by
    rw [show (fun t : Fin 0 → ℝ ↦ Φ (fun k ↦ x k + R * t k)) = Φ by
      ext t; congr 1; ext k; exact k.elim0, pow_zero, one_mul]
  | d + 1, x, R, hR, Φ, hΦ, hΦR => by
    let eP : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let mp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let χL : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ Φ (Fin.insertNth 0 p.1 p.2)
    have hχL_eq : ∀ y : Fin (d + 1) → ℝ, χL (eP y) = Φ y := fun y ↦ by simp [χL, eP]
    have hIntχL : Integrable χL (volume.prod volume) :=
      (mp.integrable_comp_emb eP.measurableEmbedding).mp
        (hΦ.congr (Filter.Eventually.of_forall fun y ↦ (hχL_eq y).symm))
    have hL : (∫ y : Fin (d + 1) → ℝ, Φ y) =
        ∫ yTail : Fin d → ℝ, ∫ yHead : ℝ, Φ (Fin.insertNth 0 yHead yTail) := by
      rw [← integral_congr_ae (Filter.Eventually.of_forall hχL_eq), mp.integral_comp' (g := χL)]
      exact integral_prod_symm χL hIntχL
    let χR : ℝ × (Fin d → ℝ) → ℝ :=
      fun p ↦ Φ (Fin.insertNth 0 (x 0 + R * p.1) (fun k ↦ x k.succ + R * p.2 k))
    have hχR_eq : ∀ y : Fin (d + 1) → ℝ, χR (eP y) = Φ (fun k ↦ x k + R * y k) := fun y ↦ by
      dsimp only [χR]; congr 1 with k; refine Fin.cases (by simp [eP]) (fun _ ↦ rfl) k
    have hIntχR : Integrable χR (volume.prod volume) :=
      (mp.integrable_comp_emb eP.measurableEmbedding).mp
        (hΦR.congr (Filter.Eventually.of_forall fun y ↦ (hχR_eq y).symm))
    have hR_int : (∫ t : Fin (d + 1) → ℝ, Φ (fun k ↦ x k + R * t k)) =
        ∫ tTail : Fin d → ℝ, ∫ tHead : ℝ,
          Φ (Fin.insertNth 0 (x 0 + R * tHead) (fun k ↦ x k.succ + R * tTail k)) := by
      rw [← integral_congr_ae (Filter.Eventually.of_forall hχR_eq), mp.integral_comp' (g := χR)]
      exact integral_prod_symm χR hIntχR
    have h1D (yTail : Fin d → ℝ) :
        (∫ yHead : ℝ, Φ (Fin.insertNth 0 yHead yTail)) =
          R * ∫ tHead : ℝ, Φ (Fin.insertNth 0 (x 0 + R * tHead) yTail) := by
      have hmul := Measure.integral_comp_mul_left
        (fun u ↦ Φ (Fin.insertNth 0 (u + x 0) yTail)) R
      rw [show (fun a : ℝ ↦ Φ (Fin.insertNth 0 (R * a + x 0) yTail)) =
          fun a : ℝ ↦ Φ (Fin.insertNth 0 (x 0 + R * a) yTail) by ext a; simp [add_comm]] at hmul
      rw [← integral_add_right_eq_self (fun u ↦ Φ (Fin.insertNth 0 u yTail)) (x 0),
        hmul, abs_of_pos (inv_pos.mpr hR), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne',
        one_mul]
    have hΦ1R_int : Integrable (fun tTail : Fin d → ℝ ↦
        ∫ yHead : ℝ, Φ (Fin.insertNth 0 yHead (fun k ↦ x k.succ + R * tTail k))) volume := by
      rw [show (fun tTail : Fin d → ℝ ↦
          ∫ yHead : ℝ, Φ (Fin.insertNth 0 yHead (fun k ↦ x k.succ + R * tTail k))) =
          fun tTail : Fin d → ℝ ↦ R * ∫ tHead : ℝ, χR (tHead, tTail) from
        funext fun tTail ↦ h1D (fun k ↦ x k.succ + R * tTail k)]
      exact hIntχR.integral_prod_right.const_mul R
    have hrec := integral_pi_add_const_mul (fun k : Fin d ↦ x k.succ) hR
      (fun yTail : Fin d → ℝ ↦ ∫ yHead : ℝ, Φ (Fin.insertNth 0 yHead yTail))
      hIntχL.integral_prod_right hΦ1R_int
    rw [hL, hrec]; simp_rw [h1D, integral_const_mul]; rw [← hR_int]; ring

private lemma multidimLandauConv_eq_shift_integral {d : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    {H : (Fin d → ℝ) → ℝ} (hH_cont : Continuous H)
    (hH_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → H y = 0)
    (n : ℕ) (u : Fin d → ℝ) (hu : ∀ k, |u k| ≤ M + 1) :
    multidimLandauConv n R H u =
      ∫ z : Fin d → ℝ, H (fun k ↦ u k + z k) *
        (Set.univ.pi fun _ : Fin d ↦ Icc (-(2 * (M + 1) + 1)) (2 * (M + 1) + 1)).indicator
          (fun z ↦ ∏ k : Fin d,
            ((∫ v in Icc (-1 : ℝ) 1, (1 - v ^ 2) ^ n)⁻¹ * R⁻¹ *
              (1 - ((z k : ℝ) / R) ^ 2) ^ n)) z := by
  rw [multidimLandauConv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hR h]
  have hshift_cont : Continuous (fun (t : Fin d → ℝ) (k : Fin d) ↦ u k + 1 * t k) :=
    continuous_pi fun k ↦ continuous_const.add (continuous_const.mul (continuous_apply k))
  have hch := integral_pi_add_const_mul u zero_lt_one _
    (integrable_mul_of_box_supp hM hH_cont hH_supp (continuous_landauWeight n R u))
    (integrable_mul_of_box_supp (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      (hH_cont.comp hshift_cont) (fun t ⟨k, hk⟩ ↦ hH_supp _ ⟨k, by
        have h1 : |t k| = |(u k + 1 * t k) - u k| := by ring_nf
        linarith [abs_sub (u k + 1 * t k) (u k), hu k]⟩)
      ((continuous_landauWeight n R u).comp hshift_cont))
  rw [one_pow, one_mul] at hch; rw [hch]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [show (fun k ↦ u k + 1 * z k) = fun k ↦ u k + z k by ext k; ring]
  by_cases hy : ∃ k, M + 1 < |u k + z k|
  · simp [hH_supp _ hy]
  · push Not at hy
    have hz_in : z ∈ Set.univ.pi fun _ : Fin d ↦ Icc (-(2 * (M + 1) + 1)) (2 * (M + 1) + 1) :=
      fun k _ ↦ abs_le.mp <| by
        have h1 : |z k| = |(u k + z k) - u k| := by ring_nf
        linarith [h1 ▸ abs_sub (u k + z k) (u k), hy k, hu k]
    rw [indicator_of_mem hz_in]; congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show (u k - (u k + 1 * z k)) / R = -z k / R by ring, neg_div, neg_sq]

private lemma hasDerivAt_multidimLandauConv_coord {d : ℕ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {G : (Fin d → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G y = 0)
    (n : ℕ) (j : Fin d) (x : Fin d → ℝ) (hx : ∀ k, |x k| ≤ M + 1 / 2) :
    HasDerivAt (fun s : ℝ ↦ multidimLandauConv n R G (Function.update x j (x j + s)))
      (multidimLandauConv n R (fun y ↦ fderiv ℝ G y (Pi.single j 1)) x) 0 := by
  let zbox : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (-(2 * (M + 1) + 1))
    (2 * (M + 1) + 1)
  let W : (Fin d → ℝ) → ℝ := zbox.indicator fun z ↦ ∏ k : Fin d,
    ((∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹ * (1 - ((z k : ℝ) / R) ^ 2) ^ n)
  have hW_int : Integrable W volume := by
    rw [integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    exact (continuous_finsetProd (E := Fin d → ℝ) Finset.univ _ fun k _ ↦
      (continuous_const (y := (∫ u in Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ n)⁻¹ * R⁻¹)).mul
        (((continuous_const (y := (1 : ℝ))).sub
          (((continuous_apply k : Continuous fun z : Fin d → ℝ ↦ z k).div_const R).pow 2)).pow
            n)).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let G' : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ G y (Pi.single j 1)
  have hG'_cont : Continuous G' :=
    (hG.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const
  have hG'_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G' y = 0 := fun y ⟨k, hk⟩ ↦ by
    have hev : G =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_abs.comp (continuous_apply k))).mem_nhds hk)
      fun z hz ↦ hG_supp z ⟨k, hz⟩
    simp [G', hev.fderiv_eq]
  obtain ⟨K', _, hK'⟩ := continuous_box_bound hM.le hG'_cont hG'_supp
  let Fint : ℝ → (Fin d → ℝ) → ℝ := fun s z ↦
    G (fun k ↦ Function.update x j (x j + s) k + z k) * W z
  have hmain : HasDerivAt (fun s : ℝ ↦ ∫ z : Fin d → ℝ, Fint s z)
      (∫ z : Fin d → ℝ, G' (fun k ↦ x k + z k) * W z) 0 := by
    rw [show (∫ z : Fin d → ℝ, G' (fun k ↦ x k + z k) * W z) =
        ∫ z : Fin d → ℝ, G' (fun k ↦ Function.update x j (x j + 0) k + z k) * W z from
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [show (fun k ↦ x k + z k) =
          fun k ↦ Function.update x j (x j + 0) k + z k by ext k; simp])]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Fint)
      (F' := fun s z ↦ G' (fun k ↦ Function.update x j (x j + s) k + z k) * W z)
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
      ?hF_meas ?hF_int ?hF'_meas ?h_bound (hW_int.norm.const_mul K') ?h_diff).2
    case hF_meas =>
      exact Filter.Eventually.of_forall fun s ↦
        (hG.continuous.comp (continuous_pi fun k ↦
          continuous_const.add (continuous_apply k))).aestronglyMeasurable.mul
          hW_int.aestronglyMeasurable
    case hF_int =>
      obtain ⟨K, _, hK⟩ := continuous_box_bound hM.le hG.continuous hG_supp
      refine (hW_int.norm.const_mul K).mono'
        ((hG.continuous.comp (continuous_pi fun k ↦
          continuous_const.add (continuous_apply k))).aestronglyMeasurable.mul
          hW_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _))
    case hF'_meas =>
      exact (hG'_cont.comp (continuous_pi fun k ↦
        Continuous.add continuous_const (continuous_apply k))).aestronglyMeasurable.mul
        hW_int.aestronglyMeasurable
    case h_bound =>
      exact Filter.Eventually.of_forall fun z s _ ↦ by
        simpa only [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_right (hK' _) (abs_nonneg (W z))
    case h_diff =>
      refine Filter.Eventually.of_forall fun z s _ ↦ ?_
      have hd_arg : HasDerivAt (fun s' : ℝ ↦ fun k ↦ Function.update x j (x j + s') k + z k)
          (Pi.single j (1 : ℝ)) s := by
        rw [show (fun s' : ℝ ↦ (fun k ↦ Function.update x j (x j + s') k + z k)) =
            fun s' : ℝ ↦ (fun k ↦ Function.update x j (x j + 0) k + z k) +
              s' • Pi.single j (1 : ℝ) by
          ext s' k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with hk <;> [subst hk; skip] <;> simp [*]; ring]
        simpa using ((hasDerivAt_id s).smul_const (Pi.single j (1 : ℝ))).const_add
          (fun k ↦ Function.update x j (x j + 0) k + z k)
      exact ((hG.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hd_arg).mul_const
        (W z)
  have hev_eq : (fun s : ℝ ↦ multidimLandauConv n R G (Function.update x j (x j + s))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ ∫ z : Fin d → ℝ, Fint s z :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) fun s hs ↦
      multidimLandauConv_eq_shift_integral hM.le hR hG.continuous hG_supp n _ fun k ↦ by
        have hs' : |s| ≤ 1 / 2 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self]
          exact (abs_add_le _ _).trans (by linarith [hx k])
        · simp only [Function.update_of_ne hk]; linarith [hx k]
  rw [show multidimLandauConv n R (fun y ↦ fderiv ℝ G y (Pi.single j 1)) x =
      ∫ z : Fin d → ℝ, G' (fun k ↦ x k + z k) * W z from
    multidimLandauConv_eq_shift_integral hM.le hR hG'_cont hG'_supp n x fun k ↦ by linarith [hx k]]
  exact hmain.congr_of_eventuallyEq hev_eq

private lemma eval_pderiv_X {d : ℕ} (v : Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.X j)) =
      if j = i then (1 : ℝ) else 0 := by
  rw [MvPolynomial.pderiv_X]; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

private lemma hasDerivAt_mvPolynomial_update {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (Function.update x j (x j + s)) P)
      (MvPolynomial.eval x (MvPolynomial.pderiv j P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using
      hasDerivAt_const (0 : ℝ) r
  | add P Q ihP ihQ =>
    have hadd := ihP.add ihQ; rw [Pi.add_def] at hadd; simpa only [map_add] using hadd
  | mul_X P l ihP =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, eval_pderiv_X, map_add]
    have hX : HasDerivAt (fun s : ℝ ↦ Function.update x j (x j + s) l)
        (if l = j then (1 : ℝ) else 0) 0 := by
      by_cases hlj : l = j
      · subst hlj; simp only [Function.update_self, ↓reduceIte]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x l)
      · simp only [Function.update_of_ne hlj, hlj, ↓reduceIte]; exact hasDerivAt_const 0 (x l)
    have hprod := ihP.mul hX; rw [Pi.mul_def] at hprod; convert hprod using 2 <;> simp

/-- If a polynomial `Q : MvPolynomial (Fin d) ℝ` agrees with `multidimLandauConv n R G` on the box
`{z | ∀ k, |z k| ≤ M + r + 1 / 4}` (`r ≤ 1 / 4`), then `MvPolynomial.pderiv j Q` agrees on
`{x | ∀ k, |x k| ≤ M + r}` with `multidimLandauConv n R` of the `j`-th directional derivative of
`G`. -/
theorem eval_pderiv_eq_multidimLandauConv {d : ℕ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {G : (Fin d → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G y = 0)
    (n : ℕ) {Q : MvPolynomial (Fin d) ℝ} {r : ℝ} (hr : r ≤ 1 / 4)
    (hQ : ∀ z : Fin d → ℝ, (∀ k, |z k| ≤ M + r + 1 / 4) →
      MvPolynomial.eval z Q = multidimLandauConv n R G z)
    (j : Fin d) {x : Fin d → ℝ} (hx : ∀ k, |x k| ≤ M + r) :
    MvPolynomial.eval x (MvPolynomial.pderiv j Q) =
      multidimLandauConv n R (fun y ↦ fderiv ℝ G y (Pi.single j 1)) x := by
  have hd1 := hasDerivAt_multidimLandauConv_coord hM hR hG hG_supp n j x fun k ↦ by
    linarith [hx k, hr]
  have hd2 := hasDerivAt_mvPolynomial_update Q x j
  have hev : (fun s : ℝ ↦ MvPolynomial.eval (Function.update x j (x j + s)) Q) =ᶠ[𝓝 0]
      fun s : ℝ ↦ multidimLandauConv n R G (Function.update x j (x j + s)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
      fun s hs ↦ hQ _ fun k ↦ ?_
    have hs' : |s| ≤ 1 / 4 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self]; exact (abs_add_le _ _).trans (by linarith [hx k])
    · simp only [Function.update_of_ne hk]; linarith [hx k]
  exact hd2.unique (hd1.congr_of_eventuallyEq hev)

/-- **Uniform box convergence of multivariate Landau convolutions**: for any continuous function
`G : (Fin d → ℝ) → ℝ` supported in `[-M - 1, M + 1]^d` (`M > 0`) and `R = 2 * (M + 1) + 1`,
`multidimLandauConv n R G` converges uniformly to `G` on `{x | ∀ k, |x k| ≤ M}` as `n → ∞`. -/
theorem tendsto_iSup_multidimLandauConv {d : ℕ} {M : ℝ} (hM : 0 < M)
    {G : (Fin d → ℝ) → ℝ} (hG_cont : Continuous G)
    (hG_supp : ∀ y : Fin d → ℝ, (∃ k, M + 1 < |y k|) → G y = 0) :
    Tendsto (fun n : ℕ ↦ ⨆ x : {x : Fin d → ℝ // ∀ k, |x k| ≤ M},
      |G x.val - multidimLandauConv n (2 * (M + 1) + 1) G x.val|) atTop (𝓝 0) := by
  let R : ℝ := 2 * (M + 1) + 1
  have hR : 0 < R := by positivity
  have : Nonempty {x : Fin d → ℝ // ∀ k, |x k| ≤ M} := ⟨⟨0, fun _ ↦ by simpa using hM.le⟩⟩
  obtain ⟨K, hK0, hK⟩ := continuous_box_bound hM.le hG_cont hG_supp
  rw [Metric.tendsto_nhds]; intro ε hε
  let box2 : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (-(M + 2)) (M + 2)
  have huc := (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := -(M + 2)) (b := M + 2))
    |>.uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  let δ : ℝ := min 1 (min (1 / (2 * R)) (δ₁ / (2 * R)))
  have hδ0 : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_half : R * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hR.le).trans_eq
      (by field_simp)
  have hδ_uc : R * δ < δ₁ :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hR.le).trans_lt
      (by rw [show R * (δ₁ / (2 * R)) = δ₁ / 2 by field_simp]; exact half_lt_self hδ₁)
  let r : ℝ := 1 - δ ^ 2
  have hr0 : 0 ≤ r := by nlinarith
  have hr1 : r < 1 := by nlinarith
  have hlim : Tendsto (fun n : ℕ ↦
      (4 : ℝ) * (d : ℝ) * K * (((n : ℝ) + 1) * r ^ n)) atTop (𝓝 0) := by
    have hcomb : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
      simpa only [add_mul, one_mul, add_zero] using
        (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simpa only [mul_zero] using hcomb.const_mul ((4 : ℝ) * (d : ℝ) * K)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  let tailFn : Fin d → (Fin d → ℝ) → ℝ := fun k₀ t ↦
    ∏ k : Fin d, if k = k₀ then (if |t k| ≤ 1 then (1 : ℝ) else 0) else landauKernel n (t k)
  have htail_val (k₀ : Fin d) : ∫ t : Fin d → ℝ, tailFn k₀ t = 2 := by
    have hpi : ∫ t : Fin d → ℝ, tailFn k₀ t = ∏ k : Fin d, ∫ u : ℝ,
        if k = k₀ then (if |u| ≤ 1 then (1 : ℝ) else 0) else landauKernel n u := by
      simpa only [volume_pi, tailFn] using integral_fintype_prod_volume_eq_prod
        (fun (k : Fin d) (u : ℝ) ↦
          if k = k₀ then (if |u| ≤ 1 then (1 : ℝ) else 0) else landauKernel n u)
    have h1D : ∫ u : ℝ, (if |u| ≤ 1 then (1 : ℝ) else 0) = 2 := by
      rw [show (fun u : ℝ ↦ if |u| ≤ 1 then (1 : ℝ) else 0) = (Icc (-1 : ℝ) 1).indicator 1 by
        ext u; simp [indicator_apply, Set.mem_Icc, abs_le], integral_indicator measurableSet_Icc]
      simp [Measure.real, Real.volume_Icc]; norm_num
    rw [hpi, show (∏ k : Fin d, ∫ u : ℝ,
        if k = k₀ then (if |u| ≤ 1 then (1 : ℝ) else 0) else landauKernel n u) =
        ∏ k : Fin d, if k = k₀ then (2 : ℝ) else 1 from
      Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> [exact h1D; exact integral_landauKernel n]]
    simp
  have hint_prod : Integrable (fun t : Fin d → ℝ ↦ ∏ k : Fin d, landauKernel n (t k)) volume := by
    simpa only [volume_pi] using (Integrable.fintype_prod fun _ : Fin d ↦ integrable_landauKernel n)
  have hint_tail (k₀ : Fin d) : Integrable (tailFn k₀) volume := by
    have hi1D : Integrable (fun u : ℝ ↦ if |u| ≤ 1 then (1 : ℝ) else 0) volume := by
      rw [show (fun u : ℝ ↦ if |u| ≤ 1 then (1 : ℝ) else 0) = (Icc (-1 : ℝ) 1).indicator 1 by
        ext u; simp [indicator_apply, Set.mem_Icc, abs_le],
        integrable_indicator_iff measurableSet_Icc]
      exact continuousOn_const.integrableOn_compact isCompact_Icc
    simpa only [volume_pi, tailFn] using Integrable.fintype_prod
      (f := fun (k : Fin d) (u : ℝ) ↦
        if k = k₀ then (if |u| ≤ 1 then (1 : ℝ) else 0) else landauKernel n u)
      fun k ↦ by split_ifs <;> [exact hi1D; exact integrable_landauKernel n]
  have hpt_x : ∀ x : {x : Fin d → ℝ // ∀ k, |x k| ≤ M},
      |G x.val - multidimLandauConv n R G x.val| ≤
        ε / 2 + (4 : ℝ) * (d : ℝ) * K * (((n : ℝ) + 1) * r ^ n) := by
    intro ⟨x, hx⟩
    have hshift_cont : Continuous (fun (t : Fin d → ℝ) (k : Fin d) ↦ x k + R * t k) :=
      continuous_pi fun k ↦ continuous_const.add (continuous_const.mul (continuous_apply k))
    have hG_shift_supp : ∀ t : Fin d → ℝ, (∃ k, (2 * M + 2) + 1 < |t k|) →
        G (fun k ↦ x k + R * t k) = 0 := fun t ⟨k, hk⟩ ↦ hG_supp _ ⟨k, by
      have h1 : R * |t k| = |(x k + R * t k) - x k| := by
        rw [show (x k + R * t k) - x k = R * t k by ring, abs_mul, abs_of_pos hR]
      have hR1 : 1 ≤ R := by dsimp [R]; linarith
      have h3 : (2 * M + 2) + 1 < R * |t k| := by nlinarith
      linarith [abs_sub (x k + R * t k) (x k), hx k]⟩
    have hch := integral_pi_add_const_mul x hR _
      (integrable_mul_of_box_supp hM.le hG_cont hG_supp (continuous_landauWeight n R x))
      (integrable_mul_of_box_supp (by positivity : (0 : ℝ) ≤ 2 * M + 2)
        (hG_cont.comp hshift_cont) hG_shift_supp ((continuous_landauWeight n R x).comp hshift_cont))
    have happrox_eq : multidimLandauConv n R G x =
        ∫ t : Fin d → ℝ, G (fun k ↦ x k + R * t k) * ∏ k : Fin d, landauKernel n (t k) := by
      rw [multidimLandauConv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hR h, hch]
      simp_rw [← integral_landau1DPiece_eq n]
      have hfactor : (fun t : Fin d → ℝ ↦ G (fun k ↦ x k + R * t k) * ∏ k : Fin d,
          ((∫ u : ℝ, landau1DPiece n u)⁻¹ * R⁻¹ * (1 - ((x k - (x k + R * t k)) / R) ^ 2) ^ n)) =
          fun t : Fin d → ℝ ↦ R⁻¹ ^ d * (G (fun k ↦ x k + R * t k) * ∏ k : Fin d,
            ((∫ u : ℝ, landau1DPiece n u)⁻¹ * (1 - t k ^ 2) ^ n)) := by
        ext t
        have h1 (k : Fin d) : ((∫ u : ℝ, landau1DPiece n u)⁻¹ * R⁻¹ *
            (1 - ((x k - (x k + R * t k)) / R) ^ 2) ^ n) =
            R⁻¹ * ((∫ u : ℝ, landau1DPiece n u)⁻¹ * (1 - t k ^ 2) ^ n) := by
          have hR0 : R ≠ 0 := hR.ne'
          rw [show (x k - (x k + R * t k)) / R = -t k by field_simp; ring, neg_sq]; ring
        simp_rw [h1]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring
      rw [hfactor, integral_const_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne',
        one_pow, one_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; by_cases hsupp : ∃ k, M + 1 < |x k + R * t k|
      · simp [hG_supp _ hsupp]
      · push Not at hsupp; congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hlt1 : |t k| ≤ 1 := by
          have h1 : R * |t k| = |(x k + R * t k) - x k| := by
            rw [show (x k + R * t k) - x k = R * t k by ring, abs_mul, abs_of_pos hR]
          have h2 : R * |t k| ≤ 2 * (M + 1) :=
            h1 ▸ (abs_sub _ _).trans (by linarith [hsupp k, hx k])
          nlinarith
        dsimp [landauKernel, landau1DPiece]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
    have hGx_eq : G x = ∫ t : Fin d → ℝ, G x * ∏ k : Fin d, landauKernel n (t k) := by
      rw [integral_const_mul, integral_prod_landauKernel, mul_one]
    have hint2 : Integrable (fun t : Fin d → ℝ ↦
        G (fun k ↦ x k + R * t k) * ∏ k : Fin d, landauKernel n (t k)) volume :=
      (hint_prod.norm.const_mul K).mono'
        ((hG_cont.comp hshift_cont).aestronglyMeasurable.mul hint_prod.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _))
    rw [happrox_eq, hGx_eq, ← integral_sub (hint_prod.const_mul (G x)) hint2]
    have hrhs_int : Integrable (fun t : Fin d → ℝ ↦
        (ε / 2) * ∏ k : Fin d, landauKernel n (t k) +
        (2 * K) * (((n : ℝ) + 1) * r ^ n) * ∑ k₀ : Fin d, tailFn k₀ t) volume :=
      (hint_prod.const_mul (ε / 2)).add
        ((integrable_finsetSum Finset.univ fun k₀ _ ↦ hint_tail k₀).const_mul _)
    have hmono := integral_mono_of_nonneg
      (f := fun t : Fin d → ℝ ↦
        |G x * ∏ k : Fin d, landauKernel n (t k) -
          G (fun k ↦ x k + R * t k) * ∏ k : Fin d, landauKernel n (t k)|)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hrhs_int
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hrhs_eq : (∫ t : Fin d → ℝ,
          (ε / 2) * ∏ k : Fin d, landauKernel n (t k) +
          (2 * K) * (((n : ℝ) + 1) * r ^ n) * ∑ k₀ : Fin d, tailFn k₀ t) =
          ε / 2 + (4 : ℝ) * (d : ℝ) * K * (((n : ℝ) + 1) * r ^ n) := by
        rw [integral_add (hint_prod.const_mul _)
          ((integrable_finsetSum Finset.univ fun k₀ _ ↦ hint_tail k₀).const_mul _),
          integral_const_mul, integral_prod_landauKernel, mul_one,
          integral_const_mul, integral_finsetSum Finset.univ fun k₀ _ ↦ hint_tail k₀]
        simp_rw [htail_val]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have habs_le : |∫ t : Fin d → ℝ, G x * ∏ k : Fin d, landauKernel n (t k) -
            G (fun k ↦ x k + R * t k) * ∏ k : Fin d, landauKernel n (t k)| ≤
          ∫ t : Fin d → ℝ, |G x * ∏ k : Fin d, landauKernel n (t k) -
            G (fun k ↦ x k + R * t k) * ∏ k : Fin d, landauKernel n (t k)| := by
        simpa only [← Real.norm_eq_abs] using norm_integral_le_integral_norm _
      exact habs_le.trans (hmono.trans_eq hrhs_eq)
    · have hprod_nn : 0 ≤ ∏ k : Fin d, landauKernel n (t k) :=
        Finset.prod_nonneg fun k _ ↦ landauKernel_nonneg n (t k)
      have htailFn_nn (k₁ : Fin d) : 0 ≤ tailFn k₁ t := Finset.prod_nonneg fun k _ ↦ by
        change 0 ≤ if k = k₁ then (if |t k| ≤ 1 then (1 : ℝ) else 0) else landauKernel n (t k)
        split_ifs <;> [positivity; positivity; exact landauKernel_nonneg n (t k)]
      change |G x * (∏ k : Fin d, landauKernel n (t k)) -
          G (fun k ↦ x k + R * t k) * (∏ k : Fin d, landauKernel n (t k))| ≤ _
      rw [← sub_mul, abs_mul, abs_of_nonneg hprod_nn]
      by_cases hsmall : ∀ k : Fin d, |t k| < δ
      · have hx_box2 : x ∈ box2 := fun k _ ↦ abs_le.mp (by linarith [hx k])
        have hxt_box2 : (fun k ↦ x k + R * t k) ∈ box2 := fun k _ ↦ abs_le.mp <| by
          have h1 : |R * t k| = R * |t k| := by rw [abs_mul, abs_of_pos hR]
          have h2 : R * |t k| ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left (hsmall k).le hR.le).trans hδ_half
          exact (abs_add_le _ _).trans (by linarith [hx k, h1, h2])
        have hdist : dist x (fun k ↦ x k + R * t k) < δ₁ := by
          rw [dist_pi_lt_iff hδ₁]; intro k
          rw [Real.dist_eq, show x k - (x k + R * t k) = -(R * t k) by ring, abs_neg,
            abs_mul, abs_of_pos hR]
          exact (mul_lt_mul_of_pos_left (hsmall k) hR).trans hδ_uc
        have hdiff_le : |G x - G (fun k ↦ x k + R * t k)| ≤ ε / 2 := by
          simpa only [Real.dist_eq] using (hδ₁_spec x hx_box2 _ hxt_box2 hdist).le
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hdiff_le hprod_nn)
          (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (Finset.sum_nonneg fun k₀ _ ↦ htailFn_nn k₀))
      · push Not at hsmall; obtain ⟨k₀, hk₀⟩ := hsmall
        have hdiff_le : |G x - G (fun k ↦ x k + R * t k)| ≤ 2 * K :=
          (abs_sub _ _).trans (by linarith [hK x, hK (fun k ↦ x k + R * t k)])
        have hprod_le : (∏ k : Fin d, landauKernel n (t k)) ≤
            (((n : ℝ) + 1) * r ^ n) * ∑ k₁ : Fin d, tailFn k₁ t := by
          by_cases hk₀_1 : |t k₀| ≤ 1
          · have hsplit_prod : (∏ k : Fin d, landauKernel n (t k)) =
                landauKernel n (t k₀) * tailFn k₀ t := by
              rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ landauKernel n (t k))
                (Finset.mem_univ k₀)]; congr 1; dsimp only [tailFn]
              rw [← Finset.mul_prod_erase Finset.univ
                (fun k ↦ if k = k₀ then (if |t k| ≤ 1 then (1 : ℝ) else 0)
                  else landauKernel n (t k)) (Finset.mem_univ k₀),
                show (if k₀ = k₀ then (if |t k₀| ≤ 1 then (1 : ℝ) else 0)
                  else landauKernel n (t k₀)) = 1 by simp [hk₀_1], one_mul]
              exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
            rw [hsplit_prod]
            exact (mul_le_mul_of_nonneg_right (landauKernel_le_of_delta hδ0 hδ1 hk₀)
              (htailFn_nn k₀)).trans (mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun k₁ _ ↦ htailFn_nn k₁) (Finset.mem_univ k₀))
                (by positivity))
          · rw [Finset.prod_eq_zero (Finset.mem_univ k₀)
              (by simp [landauKernel, landau1DPiece, hk₀_1] : landauKernel n (t k₀) = 0)]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k₁ _ ↦ htailFn_nn k₁)
        have hterm1 : (|G x - G (fun k ↦ x k + R * t k)| * ∏ k : Fin d, landauKernel n (t k)) ≤
            (2 * K) * (((n : ℝ) + 1) * r ^ n) * ∑ k₁ : Fin d, tailFn k₁ t := by
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_right hdiff_le hprod_nn).trans
            (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) hprod_nn) hterm1
  have hsup_le := ciSup_le fun x ↦ hpt_x x
  have hlt : (4 : ℝ) * (d : ℝ) * K * (((n : ℝ) + 1) * r ^ n) < ε / 2 := by
    have := hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  linarith

end LandauHelpers

end ProbabilityTheory

end
end
