module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Seeley Smooth Extension for Time-Dependent Vector Fields

This module constructs explicit Seeley extension weights and proves smooth extension of jointly
`C^∞` time-dependent vector fields from a closed time slab `Icc 0 T × M` to `ℝ × M`:

1. **Seeley weights** (`seeleyWeight`): explicit Lagrange-limit weights
   `a_k = ∏_{j ≠ k} (1 + 2^j) / (2^j - 2^k)` with super-exponential decay
   (`summable_seeleyWeight_mul_pow`) and all moments equal to `1`
   (`tsum_seeleyWeight_mul_neg_pow`).
2. **Half-line and closed-slab Seeley extension**: `exists_contMDiff_extend_vectorField_Icc`
   extends any jointly `C^∞` time-dependent vector field on `Icc 0 T ×ˢ univ` (`0 < T`) on a
   boundaryless finite-dimensional manifold to a globally `C^∞` time-dependent vector field on
   `ℝ × M`.
-/

public noncomputable section

open Bundle FiberBundle Manifold Module Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

section SeeleyWeights

/-- Single Lagrange factor `(1 + 2^j) / (2^j - 2^k)` for the Seeley weights at nodes `-2^k`. -/
private def seeleyFactor (k j : ℕ) : ℝ :=
  (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

/-- Partial upper product `∏_{j ∈ Ioc k N} (1 + 2^j) / (2^j - 2^k)`. -/
private def seeleyUpperProd (k N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ioc k N, seeleyFactor k j

/-- Lower finite product `∏_{j ∈ range k} (1 + 2^j) / (2^j - 2^k)`. -/
private def seeleyLowerProd (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, seeleyFactor k j

private theorem seeleyFactor_ge_one {k j : ℕ} (hkj : k < j) : 1 ≤ seeleyFactor k j := by
  have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ j := by gcongr; norm_num
  have hden : 0 < (2 : ℝ) ^ j - (2 : ℝ) ^ k := sub_pos.mpr hpow
  rw [seeleyFactor, one_le_div hden]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  linarith

private theorem seeleyFactor_le_exp {k j : ℕ} (hkj : k < j) :
    seeleyFactor k j ≤ Real.exp (4 * ((2 : ℝ)⁻¹) ^ (j - k)) := by
  have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ j := by gcongr; norm_num
  have hden : 0 < (2 : ℝ) ^ j - (2 : ℝ) ^ k := sub_pos.mpr hpow
  have hjk : (2 : ℝ) ^ j = (2 : ℝ) ^ k * (2 : ℝ) ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkj.le]
  have hm1 : (1 : ℕ) ≤ j - k := Nat.sub_pos_of_lt hkj
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (j - k) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (j - k) := by gcongr; norm_num
  have h1 : seeleyFactor k j ≤ 1 + 4 * ((2 : ℝ)⁻¹) ^ (j - k) := by
    rw [seeleyFactor, div_le_iff₀ hden]
    have hinv : ((2 : ℝ)⁻¹) ^ (j - k) * (2 : ℝ) ^ (j - k) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (j - k) := by positivity
    have hsub : (2 : ℝ) ^ j - (2 : ℝ) ^ k = (2 : ℝ) ^ k * ((2 : ℝ) ^ (j - k) - 1) := by
      rw [hjk]; ring
    have hsub_ge : (2 : ℝ) ^ (j - k) / 2 ≤ (2 : ℝ) ^ (j - k) - 1 := by linarith
    have hmul : 4 * ((2 : ℝ)⁻¹) ^ (j - k) * ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≥ 2 * (2 : ℝ) ^ k := by
      rw [hsub]
      calc 4 * ((2 : ℝ)⁻¹) ^ (j - k) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (j - k) - 1))
          ≥ 4 * ((2 : ℝ)⁻¹) ^ (j - k) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (j - k) / 2)) := by gcongr
        _ = 2 * (2 : ℝ) ^ k * (((2 : ℝ)⁻¹) ^ (j - k) * (2 : ℝ) ^ (j - k)) := by ring
        _ = 2 * (2 : ℝ) ^ k := by rw [hinv, mul_one]
    linarith
  exact h1.trans (by linarith [Real.add_one_le_exp (4 * ((2 : ℝ)⁻¹) ^ (j - k))])

private theorem seeleyUpperProd_mono (k : ℕ) : Monotone (seeleyUpperProd k) := by
  intro m n hmn
  have hsub : Finset.Ioc k m ⊆ Finset.Ioc k n := Finset.Ioc_subset_Ioc_right hmn
  rw [seeleyUpperProd, seeleyUpperProd, ← Finset.prod_sdiff hsub]
  have hge1 : 1 ≤ ∏ j ∈ Finset.Ioc k n \ Finset.Ioc k m, seeleyFactor k j :=
    Finset.one_le_prod₀ fun j hj ↦
      seeleyFactor_ge_one (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hj).1).1
  have hpos : 0 ≤ ∏ j ∈ Finset.Ioc k m, seeleyFactor k j :=
    Finset.prod_nonneg fun j hj ↦ zero_le_one.trans (seeleyFactor_ge_one (Finset.mem_Ioc.mp hj).1)
  nlinarith

private theorem seeleyUpperProd_ge_one (k N : ℕ) : 1 ≤ seeleyUpperProd k N :=
  Finset.one_le_prod₀ fun _ hj ↦ seeleyFactor_ge_one (Finset.mem_Ioc.mp hj).1

private theorem seeleyUpperProd_le_exp_four (k N : ℕ) : seeleyUpperProd k N ≤ Real.exp 4 := by
  calc seeleyUpperProd k N
      ≤ ∏ j ∈ Finset.Ioc k N, Real.exp (4 * ((2 : ℝ)⁻¹) ^ (j - k)) :=
        Finset.prod_le_prod₀ (fun _ hj ↦ zero_le_one.trans
          (seeleyFactor_ge_one (Finset.mem_Ioc.mp hj).1))
          (fun _ hj ↦ seeleyFactor_le_exp (Finset.mem_Ioc.mp hj).1)
    _ = Real.exp (∑ j ∈ Finset.Ioc k N, 4 * ((2 : ℝ)⁻¹) ^ (j - k)) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp 4 := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hsum : ∑ j ∈ Finset.Ioc k N, ((2 : ℝ)⁻¹) ^ (j - k) ≤ 1 := by
          have hle : ∑ j ∈ Finset.Ioc k N, ((2 : ℝ)⁻¹) ^ (j - k) ≤
              ∑ m ∈ Finset.range (N - k + 1), ((2 : ℝ)⁻¹) ^ (m + 1) := by
            have hsub : (Finset.Ioc k N).image (· - k) ⊆
                (Finset.range (N - k + 1)).image (· + 1) := by
              intro m hm
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
              have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
              refine Finset.mem_image.mpr ⟨j - k - 1, ?_, by omega⟩
              exact Finset.mem_range.mpr (by omega)
            have h1 : ∑ j ∈ Finset.Ioc k N, ((2 : ℝ)⁻¹) ^ (j - k) =
                ∑ m ∈ (Finset.Ioc k N).image (· - k), ((2 : ℝ)⁻¹) ^ m := by
              rw [Finset.sum_image]
              intro a ha b hb (hab : a - k = b - k)
              have ha' := (Finset.mem_Ioc.mp ha).1
              have hb' := (Finset.mem_Ioc.mp hb).1
              omega
            rw [h1]
            calc ∑ m ∈ (Finset.Ioc k N).image (· - k), ((2 : ℝ)⁻¹) ^ m
                ≤ ∑ m ∈ (Finset.range (N - k + 1)).image (· + 1), ((2 : ℝ)⁻¹) ^ m :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
              _ = ∑ m ∈ Finset.range (N - k + 1), ((2 : ℝ)⁻¹) ^ (m + 1) := by
                  rw [Finset.sum_image]; intro a _ b _ (hab : a + 1 = b + 1); omega
          have hgeom : ∑ m ∈ Finset.range (N - k + 1), ((2 : ℝ)⁻¹) ^ (m + 1) ≤ 1 := by
            simp_rw [pow_succ']
            rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
            have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (N - k + 1) := by positivity
            have hval : (2 : ℝ)⁻¹ * ((((2 : ℝ)⁻¹) ^ (N - k + 1) - 1) / ((2 : ℝ)⁻¹ - 1)) =
                1 - ((2 : ℝ)⁻¹) ^ (N - k + 1) := by ring
            linarith
          exact hle.trans hgeom
        linarith

/-- Convergent limit `∏_{j > k} (1 + 2^j) / (2^j - 2^k)` of the upper Lagrange factors. -/
private def seeleyUpperLim (k : ℕ) : ℝ :=
  ⨆ N : ℕ, seeleyUpperProd k N

private theorem tendsto_seeleyUpperProd (k : ℕ) :
    Tendsto (seeleyUpperProd k) atTop (𝓝 (seeleyUpperLim k)) :=
  tendsto_atTop_ciSup (seeleyUpperProd_mono k) ⟨Real.exp 4, by
    rintro _ ⟨N, rfl⟩; exact seeleyUpperProd_le_exp_four k N⟩

private theorem seeleyUpperLim_le_exp_four (k : ℕ) : seeleyUpperLim k ≤ Real.exp 4 :=
  ciSup_le fun N ↦ seeleyUpperProd_le_exp_four k N

private theorem seeleyUpperLim_nonneg (k : ℕ) : 0 ≤ seeleyUpperLim k :=
  le_trans zero_le_one ((seeleyUpperProd_ge_one k 0).trans
    (le_ciSup ⟨Real.exp 4, by rintro _ ⟨N, rfl⟩; exact seeleyUpperProd_le_exp_four k N⟩ 0))

/-- Explicit Seeley extension weights `a_k = ∏_{j ≠ k} (1 + 2^j) / (2^j - 2^k)`. -/
def seeleyWeight (k : ℕ) : ℝ :=
  seeleyLowerProd k * seeleyUpperLim k

private theorem abs_seeleyLowerProd_le (k : ℕ) :
    |seeleyLowerProd k| ≤ (4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  have h1 : |seeleyLowerProd k| = ∏ j ∈ Finset.range k, |seeleyFactor k j| := by
    rw [seeleyLowerProd, Finset.abs_prod]
  rw [h1]
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      |seeleyFactor k j| ≤ 4 * ((2 : ℝ)⁻¹) ^ (k - j) := by
    have hjk : j < k := Finset.mem_range.mp hj
    have hpow : (2 : ℝ) ^ j < (2 : ℝ) ^ k := by gcongr; norm_num
    have hden_neg : (2 : ℝ) ^ j - (2 : ℝ) ^ k < 0 := sub_neg.mpr hpow
    have hden_pos : 0 < (2 : ℝ) ^ k - (2 : ℝ) ^ j := sub_pos.mpr hpow
    rw [seeleyFactor, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (2 : ℝ) ^ j),
      abs_of_neg hden_neg, neg_sub, div_le_iff₀ hden_pos]
    have hkj1 : j + 1 ≤ k := hjk
    have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have hk1 : 1 ≤ k := by omega
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hsub_ge : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k - (2 : ℝ) ^ j := by linarith
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hinv : ((2 : ℝ)⁻¹) ^ (k - j) * (2 : ℝ) ^ k = (2 : ℝ) ^ j := by
      rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjk.le]]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    have hinv1 : ((2 : ℝ)⁻¹) ^ (k - j) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ j / 2 := by
      have : 2 * (((2 : ℝ)⁻¹) ^ (k - j) * (2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ j := by
        calc 2 * (((2 : ℝ)⁻¹) ^ (k - j) * (2 : ℝ) ^ (k - 1))
            = ((2 : ℝ)⁻¹) ^ (k - j) * (2 * (2 : ℝ) ^ (k - 1)) := by ring
          _ = ((2 : ℝ)⁻¹) ^ (k - j) * (2 : ℝ) ^ k := by rw [← h2k_eq]
          _ = (2 : ℝ) ^ j := hinv
      linarith
    calc 1 + (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ j := by linarith
      _ = 4 * ((2 : ℝ)⁻¹) ^ (k - j) * (2 : ℝ) ^ (k - 1) := by linarith [hinv1]
      _ ≤ 4 * ((2 : ℝ)⁻¹) ^ (k - j) * ((2 : ℝ) ^ k - (2 : ℝ) ^ j) := by gcongr
  calc ∏ j ∈ Finset.range k, |seeleyFactor k j|
      ≤ ∏ j ∈ Finset.range k, (4 * ((2 : ℝ)⁻¹) ^ (k - j)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
    _ = (4 : ℝ) ^ k * ∏ j ∈ Finset.range k, ((2 : ℝ)⁻¹) ^ (k - j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (∑ j ∈ Finset.range k, (k - j)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
        congr 2
        have hsum : ∑ j ∈ Finset.range k, (k - j) = ∑ i ∈ Finset.range k, (i + 1) := by
          rw [← Finset.sum_range_reflect (fun i ↦ i + 1) k]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have := Finset.mem_range.mp hj
          omega
        rw [hsum, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
        cases k with
        | zero => simp
        | succ m =>
          have hev := Nat.even_mul_succ_self m
          obtain ⟨r, hr⟩ := hev
          have hA : (m + 1) * m = 2 * r := by linarith
          have hB : (m + 1) * (m + 1 + 1) = 2 * (r + m + 1) := by linarith
          rw [Nat.add_sub_cancel, hA, hB]
          omega

private theorem summable_seeleyBound (m : ℕ) :
    Summable fun k : ℕ ↦
      Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) * ((2 : ℝ) ^ k) ^ m := by
  rw [← summable_nat_add_iff (2 * m + 6)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_two.comp_injective (add_left_injective (2 * m + 6))).mul_left
      (Real.exp 4))
  set k := n + (2 * m + 6)
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hkm : ((2 : ℝ) ^ k) ^ m = (2 : ℝ) ^ (k * m) := by rw [← pow_mul]
  have hexp_le : 2 * k + k * m + k ≤ k * (k + 1) / 2 := by
    have hmul : 2 * (2 * k + k * m + k) ≤ k * (k + 1) := by
      have : 6 + 2 * m ≤ k + 1 := by omega
      nlinarith
    omega
  have hpow_le : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (k * m) * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) ≤
      (1 / 2 : ℝ) ^ k := by
    rw [← pow_add, inv_pow, one_div, inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k * (k + 1) / 2)),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp_le
  calc Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) * ((2 : ℝ) ^ k) ^ m
      = Real.exp 4 * ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (k * m) *
          ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) := by rw [h4, hkm]; ring
    _ ≤ Real.exp 4 * (1 / 2 : ℝ) ^ k := by gcongr

/-- Super-exponential decay of `seeleyWeight`:
`∑' k, |seeleyWeight k| * (2^k)^m < ∞` for all `m`. -/
theorem summable_seeleyWeight_mul_pow (m : ℕ) :
    Summable fun k : ℕ ↦ |seeleyWeight k| * ((2 : ℝ) ^ k) ^ m := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (summable_seeleyBound m)
  rw [seeleyWeight, abs_mul, abs_of_nonneg (seeleyUpperLim_nonneg k)]
  have hle : |seeleyLowerProd k| * seeleyUpperLim k ≤
      Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) := by
    calc |seeleyLowerProd k| * seeleyUpperLim k
        ≤ ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) * Real.exp 4 :=
          mul_le_mul (abs_seeleyLowerProd_le k) (seeleyUpperLim_le_exp_four k)
            (seeleyUpperLim_nonneg k) (by positivity)
      _ = Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) := mul_comm _ _
  gcongr

/-- **Moment identity for the Seeley weights**: `∑' k, seeleyWeight k * (-2^k)^n = 1` for every
`n : ℕ`. Proved by Lagrange interpolation of `X^n` at `{-2^0, ..., -2^N}` and dominated
convergence as `N → ∞`. -/
theorem tsum_seeleyWeight_mul_neg_pow (n : ℕ) :
    ∑' k : ℕ, seeleyWeight k * (-(2 : ℝ) ^ k) ^ n = 1 := by
  let v : ℕ → ℝ := fun k ↦ -(2 : ℝ) ^ k
  have hv_inj : Function.Injective v := by
    intro a b hab
    have hpow : (2 : ℝ) ^ a = (2 : ℝ) ^ b := by linarith
    exact StrictMono.injective (fun x y hxy ↦ pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hxy)
      hpow
  let F : ℕ → ℕ → ℝ := fun N k ↦
    if k ≤ N then seeleyLowerProd k * seeleyUpperProd k N * (v k) ^ n else 0
  have hF_lagrange (N : ℕ) (hN : n ≤ N) : ∑' k : ℕ, F N k = 1 := by
    have hfin : ∑' k : ℕ, F N k = ∑ k ∈ Finset.range (N + 1), F N k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      simp [F, show ¬ k ≤ N by omega]
    rw [hfin]
    have hpoly : Lagrange.interpolate (Finset.range (N + 1)) v
        (fun k ↦ (Polynomial.X ^ n : Polynomial ℝ).eval (v k)) = Polynomial.X ^ n := by
      refine (Lagrange.eq_interpolate (s := Finset.range (N + 1)) (v := v)
        (f := Polynomial.X ^ n) (hv_inj.injOn) ?_).symm
      rw [Polynomial.degree_X_pow, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hN
    have heval := congrArg (Polynomial.eval (1 : ℝ)) hpoly
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at heval
    refine Eq.trans ?_ heval
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [F, hkN, ↓reduceIte]
    rw [mul_comm (v k ^ n)]
    congr 1
    simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    have hsplit : (Finset.range (N + 1)).erase k = Finset.range k ∪ Finset.Ioc k N := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ioc k N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_range] at hj1
      rw [Finset.mem_Ioc] at hj2
      omega
    rw [hsplit, Finset.prod_union hdisj, seeleyLowerProd, seeleyUpperProd]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;>
      · simp only [v, seeleyFactor]; ring
  have hF_tendsto (k : ℕ) :
      Tendsto (fun N ↦ F N k) atTop (𝓝 (seeleyWeight k * (v k) ^ n)) := by
    have hev : (fun N ↦ F N k) =ᶠ[atTop]
        fun N ↦ seeleyLowerProd k * seeleyUpperProd k N * (v k) ^ n := by
      filter_upwards [Filter.eventually_ge_atTop k] with N hN
      simp [F, hN]
    refine Filter.Tendsto.congr' hev.symm ?_
    rw [seeleyWeight]
    exact ((tendsto_const_nhds.mul (tendsto_seeleyUpperProd k)).mul tendsto_const_nhds)
  have hF_bound (N k : ℕ) :
      ‖F N k‖ ≤ Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) *
        ((2 : ℝ) ^ k) ^ n := by
    by_cases hkN : k ≤ N
    · simp only [F, hkN, ↓reduceIte, Real.norm_eq_abs, abs_mul, v, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      rw [abs_of_nonneg (zero_le_one.trans (seeleyUpperProd_ge_one k N))]
      have h1 : |seeleyLowerProd k| * seeleyUpperProd k N ≤
          Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) := by
        calc |seeleyLowerProd k| * seeleyUpperProd k N
            ≤ ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) * Real.exp 4 :=
              mul_le_mul (abs_seeleyLowerProd_le k) (seeleyUpperProd_le_exp_four k N)
                (zero_le_one.trans (seeleyUpperProd_ge_one k N)) (by positivity)
          _ = Real.exp 4 * ((4 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) := mul_comm _ _
      gcongr
    · simp only [F, hkN, ↓reduceIte, norm_zero]; positivity
  have hlim : Tendsto (fun N ↦ ∑' k : ℕ, F N k) atTop
      (𝓝 (∑' k : ℕ, seeleyWeight k * (v k) ^ n)) :=
    tendsto_tsum_of_dominated_convergence (summable_seeleyBound n) hF_tendsto
      (Filter.Eventually.of_forall fun N k ↦ hF_bound N k)
  have hlim1 : Tendsto (fun N ↦ ∑' k : ℕ, F N k) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    exact (hF_lagrange N hN).symm
  exact tendsto_nhds_unique hlim hlim1

/-- Smooth cutoff `η(u) = 1` for `u ≤ 1` and `η(u) = 0` for `u ≥ 2`. -/
private def seeleyCutoff (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (u - 1)

private theorem contDiff_seeleyCutoff : ContDiff ℝ ∞ seeleyCutoff :=
  contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))

private theorem seeleyCutoff_eq_one {u : ℝ} (hu : u ≤ 1) : seeleyCutoff u = 1 := by
  simp [seeleyCutoff, Real.smoothTransition.zero_of_nonpos (show u - 1 ≤ 0 by linarith)]

private theorem seeleyCutoff_eq_zero {u : ℝ} (hu : 2 ≤ u) : seeleyCutoff u = 0 := by
  simp [seeleyCutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ u - 1 by linarith)]

/-- Super-exponential decay predicate for Seeley-type weight sequences. -/
private def SuperDecay (w : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Summable fun k : ℕ ↦ |w k| * ((2 : ℝ) ^ k) ^ m

/-- Moment condition `∑' k, w k * (-2^k)^n = 1` for all `n : ℕ`. -/
private def MomentsOne (w : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑' k : ℕ, w k * (-(2 : ℝ) ^ k) ^ n = 1

/-- Shifted weights `k ↦ w k * (-2^k)` arising from differentiating `t ↦ f(-2^k t)`. -/
private def shiftWeight (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  w k * (-(2 : ℝ) ^ k)

private theorem superDecay_shiftWeight {w : ℕ → ℝ} (hw : SuperDecay w) :
    SuperDecay (shiftWeight w) := fun m ↦
  (hw (m + 1)).congr fun k ↦ by
    simp only [shiftWeight, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      pow_succ]
    ring

private theorem momentsOne_shiftWeight {w : ℕ → ℝ} (hm : MomentsOne w) :
    MomentsOne (shiftWeight w) := fun n ↦ by
  simpa only [shiftWeight, pow_succ', mul_assoc] using hm (n + 1)

private theorem two_le_pow_mul_neg {t : ℝ} (ht : t < 0) {k : ℕ} (hk : ⌈2 / (-t)⌉₊ ≤ k) :
    2 ≤ -(2 : ℝ) ^ k * t := by
  have hneg : 0 < -t := neg_pos.mpr ht
  have hk1 : 2 / (-t) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hmul : 2 ≤ (2 : ℝ) ^ k * (-t) := by
    calc (2 : ℝ) = (2 / (-t)) * (-t) := (div_mul_cancel₀ 2 hneg.ne').symm
      _ ≤ (k : ℝ) * (-t) := by gcongr
      _ ≤ (2 : ℝ) ^ k * (-t) := by gcongr
  linarith

/-- Coordinate-free finite-sum Seeley extension of a curve `f : ℝ → V` in any real vector space. -/
private def seeleyExtendVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w : ℕ → ℝ) (φ : ℝ → ℝ) (f : ℝ → V) (t : ℝ) : V :=
  if 0 ≤ t then f t
  else ∑ k ∈ Finset.range ⌈2 / (-t)⌉₊, (w k * φ (-(2 : ℝ) ^ k * t)) • f (-(2 : ℝ) ^ k * t)

private theorem map_seeleyExtendVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (w : ℕ → ℝ) (φ : ℝ → ℝ) (f : ℝ → V) (t : ℝ) :
    L (seeleyExtendVec w φ f t) = seeleyExtendVec w φ (fun τ ↦ L (f τ)) t := by
  by_cases ht : 0 ≤ t
  · simp [seeleyExtendVec, ht]
  · simp only [seeleyExtendVec, ht, ↓reduceIte, map_sum, map_smul]

/-- Unified generalized Seeley extension: equals `c • f` on `t ≥ 0` and the weighted dyadic
reflection with cutoff `φ` on `t < 0`. Setting `c = 1, φ = seeleyCutoff` gives the main extension;
setting `c = 0, φ = deriv^k seeleyCutoff` gives the flat tail terms produced by differentiation. -/
private def genSeeleyExt {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : ℝ) (w : ℕ → ℝ) (φ : ℝ → ℝ) (f : ℝ × E → F) (p : ℝ × E) : F :=
  if 0 ≤ p.1 then c • f p
  else ∑ k ∈ Finset.range ⌈2 / (-p.1)⌉₊,
    (w k * φ (-(2 : ℝ) ^ k * p.1)) • f (-(2 : ℝ) ^ k * p.1, p.2)

private theorem genSeeleyExt_eq_finset_sum {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : ℝ) (w : ℕ → ℝ) {φ : ℝ → ℝ} (hφ2 : ∀ u, 2 ≤ u → φ u = 0) (f : ℝ × E → F)
    {p : ℝ × E} (ht : p.1 < 0) {N : ℕ} (hN : ⌈2 / (-p.1)⌉₊ ≤ N) :
    genSeeleyExt c w φ f p =
      ∑ k ∈ Finset.range N, (w k * φ (-(2 : ℝ) ^ k * p.1)) • f (-(2 : ℝ) ^ k * p.1, p.2) := by
  simp only [genSeeleyExt, not_le.mpr ht, ↓reduceIte]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [hφ2 _ (two_le_pow_mul_neg ht hk), mul_zero, zero_smul]

private theorem exists_bound_Ici_of_vanish {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {f : ℝ × E → F} {U K : Set E} {R : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContinuousOn f (Ici 0 ×ˢ U))
    (hsupp : ∀ t ≥ R, ∀ z ∈ U, f (t, z) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, ∀ z ∈ K, ‖f (t, z)‖ ≤ M := by
  let R' := max R 1
  have hcomp : IsCompact (Icc (0 : ℝ) R' ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hf.mono (Set.prod_mono (fun _ h ↦ h.1) hKU))
  refine ⟨max C 0, le_max_right _ _, fun t ht z hz ↦ ?_⟩
  by_cases htR : t ≤ R'
  · exact (hC (t, z) ⟨⟨ht, htR⟩, hz⟩).trans (le_max_left _ _)
  · rw [hsupp t (le_trans (le_max_left R 1) (le_of_not_ge htR)) z (hKU hz), norm_zero]
    exact le_max_right _ _

private theorem exists_bound_cutoff_const {c : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ1 : ∀ u ≤ 1, φ u = c) (hφ2 : ∀ u, 2 ≤ u → φ u = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |φ u| ≤ B := by
  have hcomp : IsCompact (Icc (1 : ℝ) 2) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max (max B |c|) 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases h1 : u ≤ 1
  · rw [hφ1 u h1]; exact (le_max_right _ _).trans (le_max_left _ _)
  · by_cases h2 : 2 ≤ u
    · rw [hφ2 u h2, abs_zero]; exact le_max_right _ _
    · exact ((hB u ⟨le_of_not_ge h1, le_of_not_ge h2⟩).trans (le_max_left _ _)).trans
        (le_max_left _ _)

private theorem fderivWithin_vanish_Ici {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} {U : Set E} {R : ℝ}
    (hU : IsOpen U) (hsupp : ∀ t ≥ R, ∀ z ∈ U, f (t, z) = 0) :
    ∀ t ≥ max R 0 + 1, ∀ z ∈ U, fderivWithin ℝ f (Ici 0 ×ˢ U) (t, z) = 0 := by
  intro t ht z hz
  have hnhds : Ioi (max R 0) ×ˢ U ∈ 𝓝 (t, z) :=
    (isOpen_Ioi.prod hU).mem_nhds ⟨show max R 0 < t by linarith, hz⟩
  have h0 : HasFDerivAt f 0 (t, z) :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : F) (t, z)).congr_of_eventuallyEq <| by
      filter_upwards [hnhds] with p hp
      exact hsupp p.1 (le_trans (le_max_left R 0) hp.1.le) p.2 hp.2
  exact h0.hasFDerivWithinAt.fderivWithin
    (((uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn) (t, z)
      ⟨show (0 : ℝ) ≤ t by linarith [le_max_right R 0], hz⟩)

private theorem deriv_eq_zero_of_const_Iic {c : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ1 : ∀ u ≤ 1, φ u = c) : ∀ u ≤ 1, deriv φ u = 0 := fun u hu ↦
  (((hφ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Iic 1 u hu)).symm.trans
    (((hasDerivWithinAt_const u (Iic 1) c).congr (fun y hy ↦ hφ1 y hy) (hφ1 u hu)).derivWithin
      (uniqueDiffOn_Iic 1 u hu))

private theorem deriv_eq_zero_of_const_Ici {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ2 : ∀ u, 2 ≤ u → φ u = 0) : ∀ u, 2 ≤ u → deriv φ u = 0 := fun u hu ↦
  (((hφ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 2 u hu)).symm.trans
    (((hasDerivWithinAt_const u (Ici 2) (0 : ℝ)).congr (fun y hy ↦ hφ2 y hy)
      (hφ2 u hu)).derivWithin (uniqueDiffOn_Ici 2 u hu))

/-- Left half-space differentiability of `genSeeleyExt c w φ f` at boundary points `(0, z)`
via uniform MVT bounds on the termwise series `∑' k, (w k * φ (-2^k t)) • f (-2^k t, z)`. -/
private theorem hasFDerivWithinAt_genSeeleyExt_Iic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {c : ℝ} {w : ℕ → ℝ} (hw : SuperDecay w) (hm : MomentsOne w)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ u ≤ 1, φ u = c) (hφ2 : ∀ u, 2 ≤ u → φ u = 0)
    {f : ℝ × E → F} {U : Set E} {R : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) (hsupp : ∀ t ≥ R, ∀ z ∈ U, f (t, z) = 0)
    {p : ℝ × E} (ht : p.1 = 0) (hpU : p.2 ∈ U) :
    HasFDerivWithinAt (genSeeleyExt c w φ f) (c • fderivWithin ℝ f (Ici 0 ×ˢ U) p)
      (Iic 0 ×ˢ univ) p := by
  let L := fderivWithin ℝ f (Ici 0 ×ˢ U) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p.2 hpU
  let K := Metric.closedBall p.2 (r / 2)
  have hKU : K ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact K := isCompact_closedBall p.2 (r / 2)
  let S : Set (ℝ × E) := Iic 0 ×ˢ K
  have hS_conv : Convex ℝ S := (convex_Iic 0).prod (convex_closedBall p.2 (r / 2))
  have hpS : p ∈ S := ⟨ht.le, Metric.mem_closedBall_self (by positivity)⟩
  have hS_nhds : S ∈ 𝓝[Iic 0 ×ˢ univ] p := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Iic 0 ×ˢ univ)
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        ⟨mem_univ _, Metric.mem_ball_self (by positivity : (0 : ℝ) < r / 2)⟩)) ?_
    rintro q ⟨⟨hq1, _⟩, _, hq2⟩; exact ⟨hq1, Metric.ball_subset_closedBall hq2⟩
  refine HasFDerivWithinAt.mono_of_mem_nhdsWithin (t := S) ?_ hS_nhds
  let g (k : ℕ) (q : ℝ × E) : F :=
    (w k * φ (-(2 : ℝ) ^ k * q.1)) • f (-(2 : ℝ) ^ k * q.1, q.2)
  let Dg (k : ℕ) (q : ℝ × E) : ℝ × E →L[ℝ] F :=
    let a : ℝ := -(2 : ℝ) ^ k
    let arg : ℝ × E := (a * q.1, q.2)
    ((w k * a * deriv φ (a * q.1)) • ContinuousLinearMap.fst ℝ ℝ E).smulRight (f arg) +
      (w k * φ (a * q.1)) • ((fderivWithin ℝ f (Ici 0 ×ˢ U) arg).comp
        ((a • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)))
  have hS_map (k : ℕ) : MapsTo (fun q : ℝ × E ↦ (-(2 : ℝ) ^ k * q.1, q.2)) S (Ici 0 ×ˢ U) :=
    fun q hq ↦ ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hq.1, hKU hq.2⟩
  have hDg (k : ℕ) (q : ℝ × E) (hq : q ∈ S) : HasFDerivWithinAt (g k) (Dg k q) S q := by
    let a : ℝ := -(2 : ℝ) ^ k
    have hlin : HasFDerivAt (fun x : ℝ × E ↦ a * x.1) (a • ContinuousLinearMap.fst ℝ ℝ E) q :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.const_mul a
    have harg := hlin.prodMk (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
    have hφd : HasFDerivAt (fun x : ℝ × E ↦ w k * φ (a * x.1))
        ((w k * a * deriv φ (a * q.1)) • ContinuousLinearMap.fst ℝ ℝ E) q := by
      have h1 := ((hφ.differentiable (by simp) (a * q.1)).hasDerivAt.hasFDerivAt.comp q
        hlin).const_mul (w k)
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
    have hfd := (hf.differentiableOn (by simp) (a * q.1, q.2) (hS_map k hq)).hasFDerivWithinAt
    refine (hφd.hasFDerivWithinAt.smul (hfd.comp q harg.hasFDerivWithinAt (hS_map k))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Dg, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', a, add_comm]
  obtain ⟨M₀, hM₀, hfM₀⟩ := exists_bound_Ici_of_vanish hK hKU hf.continuousOn hsupp
  have hfd_cd : ContDiffOn ℝ ∞ (fderivWithin ℝ f (Ici 0 ×ˢ U)) (Ici 0 ×ˢ U) :=
    hf.fderivWithin ((uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn) (by simp)
  obtain ⟨M₁, hM₁, hfM₁⟩ := exists_bound_Ici_of_vanish hK hKU hfd_cd.continuousOn
    (fderivWithin_vanish_Ici hU hsupp)
  obtain ⟨B₀, hB₀, hφB₀⟩ := exists_bound_cutoff_const hφ.continuous hφ1 hφ2
  have hφ'_cd : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  obtain ⟨B₁, hB₁, hφB₁⟩ := exists_bound_cutoff_const hφ'_cd.continuous
    (deriv_eq_zero_of_const_Iic hφ hφ1) (deriv_eq_zero_of_const_Ici hφ hφ2)
  let C : ℝ := B₁ * M₀ + B₀ * M₁
  have hC_nn : 0 ≤ C := by positivity
  let u (k : ℕ) : ℝ := |w k| * (2 : ℝ) ^ k * C
  have hu_sum : Summable u :=
    (by simpa using hw 1 : Summable fun k ↦ |w k| * (2 : ℝ) ^ k).mul_right C
  have hu_nn (k : ℕ) : 0 ≤ u k := by positivity
  have hDg_le (k : ℕ) (q : ℝ × E) (hq : q ∈ S) : ‖Dg k q‖ ≤ u k := by
    refine ContinuousLinearMap.opNorm_le_bound _ (hu_nn k) fun v ↦ ?_
    let a : ℝ := -(2 : ℝ) ^ k
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hτ : 0 ≤ a * q.1 :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hq.1
    have hnorm_arg : ‖(a * v.1, v.2)‖ ≤ (2 : ℝ) ^ k * ‖v‖ := by
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) h1le)⟩
      calc ‖a * v.1‖ = (2 : ℝ) ^ k * ‖v.1‖ := by simp [a, norm_mul]
        _ ≤ (2 : ℝ) ^ k * ‖v‖ := by gcongr; exact norm_fst_le v
    have hT1 : ‖((w k * a * deriv φ (a * q.1)) • v.1) • f (a * q.1, q.2)‖ ≤
        |w k| * (2 : ℝ) ^ k * B₁ * M₀ * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        show |a| = (2 : ℝ) ^ k by simp [a, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]]
      have hfst : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      calc |w k| * (2 : ℝ) ^ k * |deriv φ (a * q.1)| * ‖v.1‖ * ‖f (a * q.1, q.2)‖
          ≤ |w k| * (2 : ℝ) ^ k * B₁ * ‖v‖ * M₀ := by
            gcongr
            · exact hφB₁ _
            · exact hfM₀ _ hτ _ hq.2
        _ = |w k| * (2 : ℝ) ^ k * B₁ * M₀ * ‖v‖ := by ring
    have hT2 : ‖(w k * φ (a * q.1)) •
          fderivWithin ℝ f (Ici 0 ×ˢ U) (a * q.1, q.2) (a * v.1, v.2)‖ ≤
        |w k| * (2 : ℝ) ^ k * B₀ * M₁ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |w k| * |φ (a * q.1)| * ‖fderivWithin ℝ f (Ici 0 ×ˢ U) (a * q.1, q.2) (a * v.1, v.2)‖
          ≤ |w k| * B₀ * (‖fderivWithin ℝ f (Ici 0 ×ˢ U) (a * q.1, q.2)‖ * ‖(a * v.1, v.2)‖) := by
            gcongr
            · exact hφB₀ _
            · exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ |w k| * B₀ * (M₁ * ((2 : ℝ) ^ k * ‖v‖)) := by gcongr; exact hfM₁ _ hτ _ hq.2
        _ = |w k| * (2 : ℝ) ^ k * B₀ * M₁ * ‖v‖ := by ring
    have hsum := norm_add_le
      (((w k * a * deriv φ (a * q.1)) • v.1) • f (a * q.1, q.2))
      ((w k * φ (a * q.1)) • fderivWithin ℝ f (Ici 0 ×ˢ U) (a * q.1, q.2) (a * v.1, v.2))
    simpa only [Dg, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, a, u, C] using
      hsum.trans (by linarith)
  have hw0 : Summable w := Summable.of_norm (by simpa [Real.norm_eq_abs] using hw 0)
  have hgen_eq (q : ℝ × E) (hq : q ∈ S) : genSeeleyExt c w φ f q = ∑' k : ℕ, g k q := by
    rcases eq_or_lt_of_le hq.1 with hq0 | hq_neg
    · simp only [genSeeleyExt, hq0, le_refl, ↓reduceIte, g, mul_zero, hφ1 0 (by norm_num)]
      have hqp : (0, q.2) = q := Prod.ext hq0.symm rfl
      simp_rw [hqp, mul_smul]
      rw [hw0.tsum_smul_const, show ∑' k : ℕ, w k = 1 by simpa using hm 0, one_smul]
    · simp only [genSeeleyExt, not_le.mpr hq_neg, ↓reduceIte]
      refine (tsum_eq_sum fun k hk ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hk
      rw [hφ2 _ (two_le_pow_mul_neg hq_neg hk), mul_zero, zero_smul]
  have hDg_tsum (v : ℝ × E) : (c • L) v = ∑' k : ℕ, Dg k p v := by
    have hφ'0 : deriv φ 0 = 0 := deriv_eq_zero_of_const_Iic hφ hφ1 0 (by norm_num)
    have hDgp (k : ℕ) : Dg k p v =
        (w k * (-(2 : ℝ) ^ k)) • (v.1 • (c • L (1, 0))) + w k • (c • L (0, v.2)) := by
      have hsp : (-(2 : ℝ) ^ k * v.1, v.2) =
          (-(2 : ℝ) ^ k * v.1) • ((1, (0 : E)) : ℝ × E) + ((0, v.2) : ℝ × E) := by ext <;> simp
      have hp0 : (0, p.2) = p := Prod.ext ht.symm rfl
      simp only [Dg, ht, mul_zero, hφ'0, hφ1 0 (by norm_num), hp0, zero_smul, add_apply,
        ContinuousLinearMap.smulRight_apply, zero_apply, zero_add, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, L]
      rw [hsp, map_add, map_smul]; simp only [smul_add, smul_smul]; module
    have hw1 : Summable fun k : ℕ ↦ w k * (-(2 : ℝ) ^ k) :=
      Summable.of_norm ((hw 1).congr fun k ↦ by simp [Real.norm_eq_abs])
    have hs1 : Summable fun k : ℕ ↦ (w k * (-(2 : ℝ) ^ k)) • (v.1 • (c • L (1, 0))) :=
      hw1.smul_const _
    have hs2 : Summable fun k : ℕ ↦ w k • (c • L (0, v.2)) := hw0.smul_const _
    simp_rw [hDgp]
    rw [hs1.tsum_add hs2, hw1.tsum_smul_const, hw0.tsum_smul_const,
      show ∑' k : ℕ, w k * (-(2 : ℝ) ^ k) = 1 by simpa using hm 1,
      show ∑' k : ℕ, w k = 1 by simpa using hm 0, one_smul, one_smul]
    have hsp : v = v.1 • ((1, (0 : E)) : ℝ × E) + ((0, v.2) : ℝ × E) := by ext <;> simp
    conv_lhs => rw [smul_apply, hsp, map_add, map_smul, smul_add, smul_comm]
  have hmvt (k : ℕ) (q : ℝ × E) (hq : q ∈ S) : ‖g k q - g k p - Dg k p (q - p)‖ ≤
      (2 * u k) * ‖q - p‖ := by
    have hder : ∀ x ∈ S, HasFDerivWithinAt (fun y ↦ g k y - Dg k p y) (Dg k x - Dg k p) S x :=
      fun x hx ↦ (hDg k x hx).sub (Dg k p).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ x ∈ S, ‖Dg k x - Dg k p‖ ≤ 2 * u k := fun x hx ↦
      (norm_sub_le _ _).trans (by linarith [hDg_le k x hx, hDg_le k p hpS])
    have h1 := hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hpS hq
    simpa only [map_sub, sub_sub_sub_comm] using h1
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k) Filter.atTop
      (𝓝 (∑' k : ℕ, u k)) := hu_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
  have htail_le : ∑' k : ℕ, 2 * u (k + N) ≤ ε / 2 := by
    have hsplit := hu_sum.sum_add_tsum_nat_add N
    have hdiff : ∑' k : ℕ, u (k + N) < ε / 4 := by
      have h1 : |∑ k ∈ Finset.range N, u k - ∑' k : ℕ, u k| < ε / 4 := by
        simpa [Real.dist_eq] using hN N le_rfl
      have hnn : 0 ≤ ∑' k : ℕ, u (k + N) := tsum_nonneg fun k ↦ hu_nn (k + N)
      rw [← hsplit, sub_add_cancel_left, abs_neg, abs_of_nonneg hnn] at h1
      exact h1
    rw [tsum_mul_left]; linarith
  have hfin : HasFDerivWithinAt (fun q ↦ ∑ k ∈ Finset.range N, g k q)
      (∑ k ∈ Finset.range N, Dg k p) S p :=
    HasFDerivWithinAt.fun_sum fun k _ ↦ hDg k p hpS
  have hfin_ev := Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp hfin)
    (show (0 : ℝ) < ε / 2 by positivity)
  filter_upwards [hfin_ev, self_mem_nhdsWithin] with q hq_fin hqS
  have hsub_eq : genSeeleyExt c w φ f q - genSeeleyExt c w φ f p - (c • L) (q - p) =
      (∑ k ∈ Finset.range N, g k q - ∑ k ∈ Finset.range N, g k p -
        (∑ k ∈ Finset.range N, Dg k p) (q - p)) +
      ∑' k : ℕ, (g (k + N) q - g (k + N) p - Dg (k + N) p (q - p)) := by
    have hs_rem : Summable fun k : ℕ ↦ g k q - g k p - Dg k p (q - p) :=
      Summable.of_norm_bounded ((hu_sum.mul_left 2).mul_right ‖q - p‖) fun k ↦ hmvt k q hqS
    have hsgp : Summable fun k : ℕ ↦ g k p := by
      refine Summable.of_norm_bounded ((by simpa using hw 0 : Summable fun k ↦ |w k|).mul_right
        (|c| * ‖f p‖)) fun k ↦ ?_
      have hp0 : (0, p.2) = p := Prod.ext ht.symm rfl
      simp [g, ht, hφ1 0 (by norm_num), hp0, norm_smul, mul_assoc]
    have hsgq : Summable fun k : ℕ ↦ g k q := by
      rcases eq_or_lt_of_le hqS.1 with hq0 | hq_neg
      · refine Summable.of_norm_bounded ((by simpa using hw 0 : Summable fun k ↦ |w k|).mul_right
          (|c| * ‖f q‖)) fun k ↦ ?_
        have hqp : (0, q.2) = q := Prod.ext hq0.symm rfl
        simp [g, hq0, hφ1 0 (by norm_num), hqp, norm_smul, mul_assoc]
      · exact summable_of_ne_finset_zero (s := Finset.range ⌈2 / (-q.1)⌉₊) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          dsimp only [g]
          rw [hφ2 _ (two_le_pow_mul_neg hq_neg hk), mul_zero, zero_smul]
    have hsDg : Summable fun k : ℕ ↦ Dg k p (q - p) :=
      Summable.of_norm_bounded (hu_sum.mul_right ‖q - p‖) fun k ↦
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hDg_le k p hpS)
          (norm_nonneg _))
    rw [hgen_eq q hqS, hgen_eq p hpS, hDg_tsum, ← hsgq.tsum_sub hsgp,
      ← (hsgq.sub hsgp).tsum_sub hsDg, ← hs_rem.sum_add_tsum_nat_add N]
    simp [Finset.sum_sub_distrib]
  rw [hsub_eq]
  have htail_norm : ‖∑' k : ℕ, (g (k + N) q - g (k + N) p - Dg (k + N) p (q - p))‖ ≤
      (ε / 2) * ‖q - p‖ := by
    have hst : Summable fun k : ℕ ↦ 2 * u (k + N) * ‖q - p‖ :=
      (((hu_sum.comp_injective (add_left_injective N)).mul_left 2).mul_right _)
    have hsr_norm : Summable fun k : ℕ ↦
        ‖g (k + N) q - g (k + N) p - Dg (k + N) p (q - p)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hmvt (k + N) q hqS) hst
    calc ‖∑' k : ℕ, (g (k + N) q - g (k + N) p - Dg (k + N) p (q - p))‖
        ≤ ∑' k : ℕ, ‖g (k + N) q - g (k + N) p - Dg (k + N) p (q - p)‖ :=
          norm_tsum_le_tsum_norm hsr_norm
      _ ≤ ∑' k : ℕ, (2 * u (k + N)) * ‖q - p‖ :=
          hsr_norm.tsum_le_tsum (fun k ↦ hmvt (k + N) q hqS) hst
      _ = (∑' k : ℕ, 2 * u (k + N)) * ‖q - p‖ := tsum_mul_right
      _ ≤ (ε / 2) * ‖q - p‖ := by gcongr
  calc ‖_ + _‖ ≤ ‖∑ k ∈ Finset.range N, g k q - ∑ k ∈ Finset.range N, g k p -
          (∑ k ∈ Finset.range N, Dg k p) (q - p)‖ +
        ‖∑' k : ℕ, (g (k + N) q - g (k + N) p - Dg (k + N) p (q - p))‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖q - p‖ + (ε / 2) * ‖q - p‖ := add_le_add hq_fin htail_norm
    _ = ε * ‖q - p‖ := by ring

/-- Unified `HasFDerivAt` for `genSeeleyExt c w φ f` on `univ ×ˢ U`. -/
private theorem hasFDerivAt_genSeeleyExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {c : ℝ} {w : ℕ → ℝ} (hw : SuperDecay w) (hm : MomentsOne w)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ u ≤ 1, φ u = c) (hφ2 : ∀ u, 2 ≤ u → φ u = 0)
    {f : ℝ × E → F} {U : Set E} {R : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) (hsupp : ∀ t ≥ R, ∀ z ∈ U, f (t, z) = 0)
    {p : ℝ × E} (hp : p ∈ (univ : Set ℝ) ×ˢ U) :
    let f₁ : ℝ × E → F := fun q ↦ fderivWithin ℝ f (Ici 0 ×ˢ U) q (1, 0)
    let f₂ : ℝ × E → E →L[ℝ] F :=
      fun q ↦ (fderivWithin ℝ f (Ici 0 ×ˢ U) q).comp (ContinuousLinearMap.inr ℝ ℝ E)
    HasFDerivAt (genSeeleyExt c w φ f)
      (((ContinuousLinearMap.fst ℝ ℝ E).smulRight
          (genSeeleyExt 0 (shiftWeight w) (deriv φ) f p +
            genSeeleyExt c (shiftWeight w) φ f₁ p)) +
        (genSeeleyExt c w φ f₂ p).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := by
  intro f₁ f₂
  have hpU : p.2 ∈ U := hp.2
  have hφ'2 := deriv_eq_zero_of_const_Ici hφ hφ2
  rcases lt_trichotomy p.1 0 with ht | ht | ht
  · let N := ⌈2 / (-p.1 / 2)⌉₊
    have hN_ge : ∀ τ, τ < p.1 / 2 → ⌈2 / (-τ)⌉₊ ≤ N := fun τ hτ ↦
      Nat.ceil_mono (by
        have : 0 < -p.1 / 2 := by linarith
        have : -p.1 / 2 ≤ -τ := by linarith
        gcongr)
    have hnhds : Iio (p.1 / 2) ×ˢ U ∈ 𝓝 p :=
      (isOpen_Iio.prod hU).mem_nhds ⟨show p.1 < p.1 / 2 by linarith, hpU⟩
    have hev : genSeeleyExt c w φ f =ᶠ[𝓝 p] fun q : ℝ × E ↦
        ∑ k ∈ Finset.range N, (w k * φ (-(2 : ℝ) ^ k * q.1)) • f (-(2 : ℝ) ^ k * q.1, q.2) := by
      filter_upwards [hnhds] with q hq
      exact genSeeleyExt_eq_finset_sum c w hφ2 f (lt_trans hq.1 (by linarith)) (hN_ge q.1 hq.1)
    have hterm (k : ℕ) : HasFDerivAt
        (fun q : ℝ × E ↦ (w k * φ (-(2 : ℝ) ^ k * q.1)) • f (-(2 : ℝ) ^ k * q.1, q.2))
        (((ContinuousLinearMap.fst ℝ ℝ E).smulRight
            ((shiftWeight w k * deriv φ (-(2 : ℝ) ^ k * p.1)) • f (-(2 : ℝ) ^ k * p.1, p.2) +
              (shiftWeight w k * φ (-(2 : ℝ) ^ k * p.1)) • f₁ (-(2 : ℝ) ^ k * p.1, p.2))) +
          ((w k * φ (-(2 : ℝ) ^ k * p.1)) • f₂ (-(2 : ℝ) ^ k * p.1, p.2)).comp
            (ContinuousLinearMap.snd ℝ ℝ E)) p := by
      let a : ℝ := -(2 : ℝ) ^ k
      have hlin : HasFDerivAt (fun q : ℝ × E ↦ a * q.1) (a • ContinuousLinearMap.fst ℝ ℝ E) p :=
        (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.const_mul a
      have harg := hlin.prodMk (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
      have hφd : HasFDerivAt (fun q : ℝ × E ↦ w k * φ (a * q.1))
          ((w k * a * deriv φ (a * p.1)) • ContinuousLinearMap.fst ℝ ℝ E) p := by
        have h1 := ((hφ.differentiable (by simp) (a * p.1)).hasDerivAt.hasFDerivAt.comp p
          hlin).const_mul (w k)
        exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
      have hqpos : 0 < a * p.1 := mul_pos_of_neg_of_neg (by simp [a]) ht
      have hfd_at : HasFDerivAt f (fderivWithin ℝ f (Ici 0 ×ˢ U) (a * p.1, p.2)) (a * p.1, p.2) :=
        ((hf.differentiableOn (by simp) (a * p.1, p.2) ⟨hqpos.le, hpU⟩).hasFDerivWithinAt.mono
          (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)).hasFDerivAt
            ((isOpen_Ioi.prod hU).mem_nhds ⟨hqpos, hpU⟩)
      refine (hφd.smul (hfd_at.comp p harg)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dt, dz⟩ ↦ ?_)
      have hsp1 : (a * dt, dz) = (a * dt) • ((1, (0 : E)) : ℝ × E) + ((0, dz) : ℝ × E) := by
        ext <;> simp
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.inr_apply,
        add_apply, smul_apply, Function.comp_apply, smul_eq_mul, shiftWeight, f₁, f₂]
      rw [hsp1, map_add, map_smul]; simp only [smul_add, smul_smul, a]; module
    have hsum :=
      (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) ↦ hterm k).congr_of_eventuallyEq hev
    refine hsum.congr_fderiv ?_
    have hN0 : ⌈2 / (-p.1)⌉₊ ≤ N := hN_ge p.1 (by linarith)
    rw [genSeeleyExt_eq_finset_sum 0 (shiftWeight w) hφ'2 f ht hN0,
      genSeeleyExt_eq_finset_sum c (shiftWeight w) hφ2 f₁ ht hN0,
      genSeeleyExt_eq_finset_sum c w hφ2 f₂ ht hN0]
    refine ContinuousLinearMap.ext fun ⟨dt, dz⟩ ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
  · let L := fderivWithin ℝ f (Ici 0 ×ˢ U) p
    have hL_eq : ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
        (genSeeleyExt 0 (shiftWeight w) (deriv φ) f p + genSeeleyExt c (shiftWeight w) φ f₁ p)) +
        (genSeeleyExt c w φ f₂ p).comp (ContinuousLinearMap.snd ℝ ℝ E) = c • L := by
      refine ContinuousLinearMap.ext fun ⟨dt, dz⟩ ↦ ?_
      simp only [genSeeleyExt, ht.ge, ↓reduceIte, zero_smul, zero_add, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, f₁, f₂, L]
      have hsp : (dt, dz) = dt • ((1, (0 : E)) : ℝ × E) + ((0, dz) : ℝ × E) := by ext <;> simp
      conv_rhs => rw [hsp, map_add, map_smul, smul_add]
      rw [smul_comm]
    rw [hL_eq]
    have hfd_Ici : HasFDerivWithinAt f L (Ici 0 ×ˢ U) p :=
      (hf.differentiableOn (by simp) p ⟨ht.ge, hpU⟩).hasFDerivWithinAt
    have hright : HasFDerivWithinAt (genSeeleyExt c w φ f) (c • L) (Ici 0 ×ˢ univ) p := by
      have hnhds : univ ×ˢ U ∈ 𝓝 p := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hpU⟩
      have h1 : HasFDerivWithinAt (fun q ↦ c • f q) (c • L)
          ((Ici 0 ×ˢ univ) ∩ (univ ×ˢ U)) p := by
        rw [prod_inter_prod, inter_univ, univ_inter]; exact hfd_Ici.const_smul c
      refine ((hasFDerivWithinAt_inter hnhds).mp h1).congr_of_eventuallyEq ?_
        (by simp [genSeeleyExt, ht])
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [genSeeleyExt, show 0 ≤ q.1 from hq.1, ↓reduceIte]
    have hleft := hasFDerivWithinAt_genSeeleyExt_Iic hw hm hφ hφ1 hφ2 hU hf hsupp ht hpU
    have hunion := hright.union hleft
    have hEq : (Ici (0 : ℝ) ×ˢ (univ : Set E)) ∪ (Iic (0 : ℝ) ×ˢ (univ : Set E)) = univ := by
      ext ⟨t, z⟩; simp only [mem_union, mem_prod, mem_Ici, mem_Iic, mem_univ, and_true, iff_true]
      exact le_total 0 t
    rwa [hEq, hasFDerivWithinAt_univ] at hunion
  · have hnhds : Ioi 0 ×ˢ U ∈ 𝓝 p := (isOpen_Ioi.prod hU).mem_nhds ⟨ht, hpU⟩
    have hev : genSeeleyExt c w φ f =ᶠ[𝓝 p] fun q ↦ c • f q := by
      filter_upwards [hnhds] with q hq
      simp only [genSeeleyExt, show 0 ≤ q.1 from hq.1.le, ↓reduceIte]
    have hfd_at : HasFDerivAt (fun q ↦ c • f q) (c • fderivWithin ℝ f (Ici 0 ×ˢ U) p) p :=
      (((hf.differentiableOn (by simp) p ⟨ht.le, hpU⟩).hasFDerivWithinAt.mono
        (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)).hasFDerivAt hnhds).const_smul c
    have hL_eq : ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
        (genSeeleyExt 0 (shiftWeight w) (deriv φ) f p + genSeeleyExt c (shiftWeight w) φ f₁ p)) +
        (genSeeleyExt c w φ f₂ p).comp (ContinuousLinearMap.snd ℝ ℝ E) =
        c • fderivWithin ℝ f (Ici 0 ×ˢ U) p := by
      refine ContinuousLinearMap.ext fun ⟨dt, dz⟩ ↦ ?_
      simp only [genSeeleyExt, ht.le, ↓reduceIte, zero_smul, zero_add, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, f₁, f₂]
      have hsp : (dt, dz) = dt • ((1, (0 : E)) : ℝ × E) + ((0, dz) : ℝ × E) := by ext <;> simp
      conv_rhs => rw [hsp, map_add, map_smul, smul_add]
      rw [smul_comm]
    rw [hL_eq]
    exact hfd_at.congr_of_eventuallyEq hev

/-- Unified induction proving `ContDiffOn ℝ n (genSeeleyExt c w φ f) (univ ×ˢ U)` for all `n`. -/
private theorem contDiffOn_genSeeleyExt_nat.{u} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {c : ℝ} {w : ℕ → ℝ} (_ : SuperDecay w) (_ : MomentsOne w)
      {φ : ℝ → ℝ} (_ : ContDiff ℝ ∞ φ) (_ : ∀ u ≤ 1, φ u = c) (_ : ∀ u, 2 ≤ u → φ u = 0)
      {f : ℝ × E → F} {U : Set E} {R : ℝ} (_ : IsOpen U)
      (_ : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) (_ : ∀ t ≥ R, ∀ z ∈ U, f (t, z) = 0),
      ContDiffOn ℝ (n : ℕ∞ω) (genSeeleyExt c w φ f) ((univ : Set ℝ) ×ˢ U)
  | 0, F, _, _, _, c, w, hw, hm, φ, hφ, hφ1, hφ2, f, U, R, hU, hf, hsupp => by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun p hp ↦
        (hasFDerivAt_genSeeleyExt hw hm hφ hφ1 hφ2 hU hf hsupp hp).continuousAt.continuousWithinAt
  | n + 1, F, _, _, _, c, w, hw, hm, φ, hφ, hφ1, hφ2, f, U, R, hU, hf, hsupp => by
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun p hp ↦ (hasFDerivAt_genSeeleyExt hw hm hφ hφ1 hφ2 hU hf hsupp
        hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      let f₁ : ℝ × E → F := fun q ↦ fderivWithin ℝ f (Ici 0 ×ˢ U) q (1, 0)
      let f₂ : ℝ × E → E →L[ℝ] F :=
        fun q ↦ (fderivWithin ℝ f (Ici 0 ×ˢ U) q).comp (ContinuousLinearMap.inr ℝ ℝ E)
      have hfd_cd : ContDiffOn ℝ ∞ (fderivWithin ℝ f (Ici 0 ×ˢ U)) (Ici 0 ×ˢ U) :=
        hf.fderivWithin ((uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn) (by simp)
      have hf₁_cd : ContDiffOn ℝ ∞ f₁ (Ici 0 ×ˢ U) := hfd_cd.clm_apply contDiffOn_const
      have hf₂_cd : ContDiffOn ℝ ∞ f₂ (Ici 0 ×ˢ U) :=
        ((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
          (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn hfd_cd
      have hvan := fderivWithin_vanish_Ici hU hsupp
      have hφ'_cd : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
      have h1 := contDiffOn_genSeeleyExt_nat n (superDecay_shiftWeight hw)
        (momentsOne_shiftWeight hm) hφ'_cd (deriv_eq_zero_of_const_Iic hφ hφ1)
        (deriv_eq_zero_of_const_Ici hφ hφ2) hU hf hsupp
      have h2 := contDiffOn_genSeeleyExt_nat n (R := max R 0 + 1) (superDecay_shiftWeight hw)
        (momentsOne_shiftWeight hm) hφ hφ1 hφ2 hU hf₁_cd
        fun t ht z hz ↦ by simp [f₁, hvan t ht z hz]
      have h3 := contDiffOn_genSeeleyExt_nat n (R := max R 0 + 1) hw hm hφ hφ1 hφ2 hU hf₂_cd
        fun t ht z hz ↦ by simp [f₂, hvan t ht z hz]
      have ha := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × E) F
        (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.of_le le_top).comp_contDiffOn (h1.add h2)
      have hb := (((ContinuousLinearMap.compL ℝ (ℝ × E) E F).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.of_le le_top).comp_contDiffOn h3
      exact (ha.add hb).congr fun p hp ↦
        (hasFDerivAt_genSeeleyExt hw hm hφ hφ1 hφ2 hU hf hsupp hp).fderiv

private theorem contDiffOn_seeleyExt_infty.{u} {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {f : ℝ × E → F} {U : Set E} {R : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) (hsupp : ∀ t ≥ R, ∀ z ∈ U, f (t, z) = 0) :
    ContDiffOn ℝ ∞ (genSeeleyExt 1 seeleyWeight seeleyCutoff f) ((univ : Set ℝ) ×ˢ U) :=
  contDiffOn_infty.mpr fun n ↦
    contDiffOn_genSeeleyExt_nat n summable_seeleyWeight_mul_pow tsum_seeleyWeight_mul_neg_pow
      contDiff_seeleyCutoff (fun _ ↦ seeleyCutoff_eq_one) (fun _ ↦ seeleyCutoff_eq_zero)
      hU hf hsupp

private theorem contDiffOn_cutoff_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {U : Set E} (hU : IsOpen U) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ t, 2 * T / 3 ≤ t → ρ t = 0) {g : ℝ × E → E} (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ if p.1 ≤ T then ρ p.1 • g p else 0) (Ici 0 ×ˢ U) := by
  intro p hp
  by_cases hlt : p.1 < T
  · have hnhds : Iio T ×ˢ U ∈ 𝓝 p := (isOpen_Iio.prod hU).mem_nhds ⟨hlt, hp.2⟩
    have hcd : ContDiffWithinAt ℝ ∞ (fun q : ℝ × E ↦ ρ q.1 • g q)
        ((Ici 0 ×ˢ U) ∩ (Iio T ×ˢ U)) p :=
      (((hρ.comp contDiff_fst).contDiffWithinAt).smul (hg p ⟨⟨hp.1, hlt.le⟩, hp.2⟩)).mono
        fun q hq ↦ ⟨⟨hq.1.1, hq.2.1.le⟩, hq.1.2⟩
    refine ((contDiffWithinAt_inter hnhds).mp hcd).congr_of_eventuallyEq ?_ (by simp [hlt.le])
    filter_upwards [nhdsWithin_le_nhds hnhds] with q hq; simp [hq.1.le]
  · push Not at hlt
    have hnhds : Ioi (2 * T / 3) ×ˢ U ∈ 𝓝 p :=
      (isOpen_Ioi.prod hU).mem_nhds ⟨show 2 * T / 3 < p.1 by linarith, hp.2⟩
    refine contDiffWithinAt_const (c := (0 : E)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hnhds] with q hq
      by_cases hqT : q.1 ≤ T <;> simp [hqT, hρ0 q.1 hq.1.le]
    · by_cases hpT : p.1 ≤ T <;> simp [hpT, hρ0 p.1 (by linarith)]

/-- **Seeley extension for time-dependent vector fields on `Icc 0 T × M`**: any jointly `C^∞`
time-dependent vector field on `Icc 0 T ×ˢ univ` (`0 < T`) extends to a globally `C^∞`
time-dependent vector field on `ℝ × M`. -/
theorem exists_contMDiff_extend_vectorField_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : ℝ} (hT : 0 < T) {W : ℝ → Π x : M, TangentSpace I x}
    (hW : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E (E := TangentSpace I) q.2 (W q.1 q.2))
      (Icc 0 T ×ˢ Set.univ)) :
    ∃ X : ℝ → Π x : M, TangentSpace I x,
      ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) ∧
      ∀ t ∈ Icc 0 T, ∀ x : M, X t x = W t x := by
  let ρ₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((3 * t - T) / T)
  let ρ₀ : ℝ → ℝ := fun t ↦ 1 - ρ₁ t
  have hρ₁_cd : ContDiff ℝ ∞ ρ₁ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const T)
  have hρ₀_cd : ContDiff ℝ ∞ ρ₀ := contDiff_const.sub hρ₁_cd
  have hρ₀_zero : ∀ t, 2 * T / 3 ≤ t → ρ₀ t = 0 := fun t ht ↦ by
    have : 1 ≤ (3 * t - T) / T := by rw [le_div_iff₀ hT]; linarith
    simp [ρ₀, ρ₁, Real.smoothTransition.one_of_one_le this]
  have hρ₁_zero : ∀ t, t ≤ T / 3 → ρ₁ t = 0 := fun t ht ↦ by
    have : (3 * t - T) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le
    exact Real.smoothTransition.zero_of_nonpos this
  let W₀ : ℝ → Π x : M, TangentSpace I x := fun t x ↦ if t ≤ T then ρ₀ t • W t x else 0
  let W₁rev : ℝ → Π x : M, TangentSpace I x :=
    fun s x ↦ if s ≤ T then ρ₁ (T - s) • W (T - s) x else 0
  let X₀ : ℝ → Π x : M, TangentSpace I x := fun t x ↦
    seeleyExtendVec seeleyWeight seeleyCutoff (fun τ ↦ W₀ τ x) t
  let X₁ : ℝ → Π x : M, TangentSpace I x := fun t x ↦
    seeleyExtendVec seeleyWeight seeleyCutoff (fun τ ↦ W₁rev τ x) (T - t)
  refine ⟨fun t x ↦ X₀ t x + X₁ t x, ?_, fun t ht x ↦ ?_⟩
  · intro ⟨t₀, x₀⟩
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_snd, ?_⟩
    let e := trivializationAt E (TangentSpace I) x₀
    let U := (extChartAt I x₀).target
    have hU : IsOpen U := isOpen_extChartAt_target x₀
    let fW : ℝ × E → E :=
      fun p ↦ (e ⟨(extChartAt I x₀).symm p.2, W p.1 ((extChartAt I x₀).symm p.2)⟩).2
    have hfW_cd : ContDiffOn ℝ ∞ fW (Icc 0 T ×ˢ U) := by
      have hsymm : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) ∞
          (fun p : ℝ × E ↦ (p.1, (extChartAt I x₀).symm p.2)) (Icc 0 T ×ˢ U) :=
        contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd
          fun _ hp ↦ hp.2)
      have hcomp := hW.comp hsymm fun _ hp ↦ ⟨hp.1, mem_univ _⟩
      have he : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fW (Icc 0 T ×ˢ U) := fun p hp ↦
        ((e.contMDiffWithinAt_iff (IB := I) (n := ∞) (e.mem_source.mpr
          (by simpa [e] using (extChartAt I x₀).map_target hp.2))).mp (hcomp p hp)).2
      exact contMDiffOn_iff_contDiffOn.mp <|
        he.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn fun _ hp ↦ hp
    let f₀ : ℝ × E → E := fun p ↦ if p.1 ≤ T then ρ₀ p.1 • fW p else 0
    have hf₀_cd : ContDiffOn ℝ ∞ f₀ (Ici 0 ×ˢ U) :=
      contDiffOn_cutoff_Ici hT hU hρ₀_cd hρ₀_zero hfW_cd
    let f₁ : ℝ × E → E := fun p ↦ if p.1 ≤ T then ρ₁ (T - p.1) • fW (T - p.1, p.2) else 0
    have hf₁_cd : ContDiffOn ℝ ∞ f₁ (Ici 0 ×ˢ U) :=
      contDiffOn_cutoff_Ici hT hU (hρ₁_cd.comp (contDiff_const.sub contDiff_id))
        (fun t ht ↦ hρ₁_zero (T - t) (by linarith))
        (hfW_cd.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
    have hE₀ := contDiffOn_seeleyExt_infty (R := 2 * T / 3) hU hf₀_cd fun t ht z _ ↦ by
      by_cases htT : t ≤ T <;> simp [f₀, htT, hρ₀_zero t ht]
    have hE₁ : ContDiffOn ℝ ∞
        (fun p : ℝ × E ↦ genSeeleyExt 1 seeleyWeight seeleyCutoff f₁ (T - p.1, p.2))
        ((univ : Set ℝ) ×ˢ U) :=
      (contDiffOn_seeleyExt_infty (R := 2 * T / 3) hU hf₁_cd fun t ht z _ ↦ by
        by_cases htT : t ≤ T <;> simp [f₁, htT, hρ₁_zero (T - t) (by linarith)]).comp
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩
    have hsum_cd : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
        (fun p : ℝ × E ↦ genSeeleyExt 1 seeleyWeight seeleyCutoff f₀ p +
          genSeeleyExt 1 seeleyWeight seeleyCutoff f₁ (T - p.1, p.2))
        (t₀, extChartAt I x₀ x₀) :=
      ((hE₀.add hE₁).contDiffAt ((isOpen_univ.prod hU).mem_nhds
        ⟨mem_univ _, (extChartAt I x₀).map_source (mem_extChartAt_source x₀)⟩)).contMDiffAt
    have hchart : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
        (fun q : ℝ × M ↦ (q.1, extChartAt I x₀ q.2)) (t₀, x₀) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt (I := I) (x := x₀)).comp (t₀, x₀)
        contMDiffAt_snd)
    refine (hsum_cd.comp (t₀, x₀) hchart).congr_of_eventuallyEq ?_
    have hnhds : univ ×ˢ (extChartAt I x₀).source ∈ 𝓝 (t₀, x₀) :=
      (isOpen_univ.prod (isOpen_extChartAt_source x₀)).mem_nhds
        ⟨mem_univ _, mem_extChartAt_source x₀⟩
    filter_upwards [hnhds] with q hq
    have hq_base : q.2 ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hq.2
    have hlin_eq (v : TangentSpace I q.2) :
        (e ⟨q.2, v⟩).2 = e.linearMapAt ℝ q.2 v := by
      simp [e.coe_linearMapAt_of_mem hq_base]
    have hleft_inv : (extChartAt I x₀).symm (extChartAt I x₀ q.2) = q.2 :=
      (extChartAt I x₀).left_inv hq.2
    have hfW_eq (τ : ℝ) : fW (τ, extChartAt I x₀ q.2) = e.linearMapAt ℝ q.2 (W τ q.2) := by
      have h : ∀ y, y = q.2 → (e ⟨y, W τ y⟩).2 = e.linearMapAt ℝ q.2 (W τ q.2) := by
        rintro _ rfl; exact hlin_eq _
      exact h _ hleft_inv
    have hW₀_eq (τ : ℝ) : e.linearMapAt ℝ q.2 (W₀ τ q.2) = f₀ (τ, extChartAt I x₀ q.2) := by
      by_cases hτ : τ ≤ T
      · simp only [W₀, f₀, hτ, ↓reduceIte, map_smul, hfW_eq]
      · simp only [W₀, f₀, hτ, ↓reduceIte, map_zero]
    have hW₁_eq (τ : ℝ) : e.linearMapAt ℝ q.2 (W₁rev τ q.2) = f₁ (τ, extChartAt I x₀ q.2) := by
      by_cases hτ : τ ≤ T
      · simp only [W₁rev, f₁, hτ, ↓reduceIte, map_smul, hfW_eq]
      · simp only [W₁rev, f₁, hτ, ↓reduceIte, map_zero]
    change (e ⟨q.2, X₀ q.1 q.2 + X₁ q.1 q.2⟩).2 =
      genSeeleyExt 1 seeleyWeight seeleyCutoff f₀ (q.1, extChartAt I x₀ q.2) +
        genSeeleyExt 1 seeleyWeight seeleyCutoff f₁ (T - q.1, extChartAt I x₀ q.2)
    rw [hlin_eq, map_add,
      map_seeleyExtendVec (e.linearMapAt ℝ q.2), map_seeleyExtendVec (e.linearMapAt ℝ q.2)]
    congr 1
    · by_cases hqt : 0 ≤ q.1
      · simp only [genSeeleyExt, seeleyExtendVec, hqt, ↓reduceIte, one_smul, hW₀_eq]
      · simp only [genSeeleyExt, seeleyExtendVec, hqt, ↓reduceIte, hW₀_eq]
    · by_cases hqt : 0 ≤ T - q.1
      · simp only [genSeeleyExt, seeleyExtendVec, hqt, ↓reduceIte, one_smul, hW₁_eq]
      · simp only [genSeeleyExt, seeleyExtendVec, hqt, ↓reduceIte, hW₁_eq]
  · simp only [X₀, X₁, seeleyExtendVec, sub_nonneg.mpr ht.2, ↓reduceIte,
      W₀, W₁rev, ht.2, sub_le_self_iff, ht.1, sub_sub_cancel, ρ₀, sub_smul, one_smul]
    abel

end SeeleyWeights

end TauCeti.Manifold

end
