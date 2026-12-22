module

public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Dyadic Multiscale Telescoping and Simultaneous Pointwise Representation

This module establishes dyadic $\ell_r$ tail condensation for antitone nonnegative sequences and
worst-case $L_2(\mu)$ linear widths, together with the truncated dyadic orthogonal multiscale
decomposition and integrable pointwise residual envelope on any separable Banach function space `F`
satisfying `MeasureTheory.FunctionSpaceL2 𝕜 F D μ` for $0 < r < 2$. All results are proved under
standard Lean axioms without assuming $\sigma$-finiteness of the underlying measure $\mu$.

## Main declarations

* `Antitone.two_pow_mul_le_rpow_tsum`: dyadic $\ell_r$ tail condensation bounding
  `a (2 ^ (k + 1) * m)` by `(2 : ℝ) ^ (-(k : ℝ) / r) * ((m : ℝ)⁻¹ * ∑' j, a (m + j) ^ r) ^ (1 / r)`
  for any antitone nonnegative sequence `a : ℕ → ℝ`, `r > 0`, and `m ≥ 1`.
* `MeasureTheory.linearWidth_two_pow_mul_le`: specialization of dyadic $\ell_r$ tail condensation
  to `MeasureTheory.linearWidth 𝕜 F D μ`.
* `MeasureTheory.exists_dyadic_truncated_decomposition`: master truncated dyadic orthogonal
  multiscale decomposition (`0 < r < 2`) on any separable Banach space `F` in
  `FunctionSpaceL2 𝕜 F D μ`, producing orthonormal systems `φ` (`r₁ ≤ 2 * m`) and `ψ` (`d₂`), Borel
  measurable representatives, singular-value weights `γ` (`∑ γ_j ^ 2 ≤ 2 * m`), an integrable
  nonnegative envelope `η`, and a single measurable $\mu$-null exceptional set `E_bad` outside which
  the pointwise squared residual on the unit ball of `F` is uniformly controlled.
-/

public section

open Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Dyadic $\ell_r$ Tail Condensation -/

namespace Antitone

/-- **Dyadic $\ell_r$ tail condensation**: for any antitone nonnegative sequence `a : ℕ → ℝ`,
exponent `r > 0`, and shift `m ≥ 1` such that `j ↦ a (m + j) ^ r` is summable, every dyadic index
`2 ^ (k + 1) * m` satisfies
`a (2 ^ (k + 1) * m) ≤ (2 : ℝ) ^ (-(k : ℝ) / r) * ((m : ℝ)⁻¹ * ∑' j, a (m + j) ^ r) ^ (1 / r)`. -/
theorem two_pow_mul_le_rpow_tsum {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) {r : ℝ} (hr0 : 0 < r) {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable (fun j : ℕ ↦ a (m + j) ^ r)) (k : ℕ) :
    a (2 ^ (k + 1) * m) ≤
      (2 : ℝ) ^ (-(k : ℝ) / r) * ((m : ℝ)⁻¹ * ∑' j : ℕ, a (m + j) ^ r) ^ (1 / r) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hterm_le : ∀ j ∈ Finset.range (2 ^ k * m), a (2 ^ (k + 1) * m) ^ r ≤ a (m + j) ^ r := by
    intro j hj
    have hj_lt : j < 2 ^ k * m := Finset.mem_range.mp hj
    have hm_le : m ≤ 2 ^ k * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos k)
    have hidx : m + j ≤ 2 ^ (k + 1) * m := by
      calc m + j ≤ 2 ^ k * m + 2 ^ k * m := add_le_add hm_le hj_lt.le
        _ = 2 ^ (k + 1) * m := by ring
    exact Real.rpow_le_rpow (ha_nn _) (ha_anti hidx) hr0.le
  have hsum_le : ((2 : ℝ) ^ k * (m : ℝ)) * a (2 ^ (k + 1) * m) ^ r ≤
      ∑' j : ℕ, a (m + j) ^ r := by
    have hfin := (Finset.sum_le_sum hterm_le).trans
      (hsum.sum_le_tsum (Finset.range (2 ^ k * m)) fun j _ ↦ Real.rpow_nonneg (ha_nn _) r)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hfin
  have hpow_le : a (2 ^ (k + 1) * m) ^ r ≤
      (2 : ℝ) ^ (-(k : ℝ)) * ((m : ℝ)⁻¹ * ∑' j : ℕ, a (m + j) ^ r) := by
    have hinv_eq : (2 : ℝ) ^ (-(k : ℝ)) * (m : ℝ)⁻¹ = ((2 : ℝ) ^ k * (m : ℝ))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_inv]
    calc a (2 ^ (k + 1) * m) ^ r
        = ((2 : ℝ) ^ k * (m : ℝ))⁻¹ * (((2 : ℝ) ^ k * (m : ℝ)) * a (2 ^ (k + 1) * m) ^ r) := by
          rw [inv_mul_cancel_left₀ (mul_pos hk_pos hm_pos).ne']
      _ ≤ ((2 : ℝ) ^ k * (m : ℝ))⁻¹ * ∑' j : ℕ, a (m + j) ^ r :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (mul_pos hk_pos hm_pos).le)
      _ = (2 : ℝ) ^ (-(k : ℝ)) * ((m : ℝ)⁻¹ * ∑' j : ℕ, a (m + j) ^ r) := by
          rw [← mul_assoc, hinv_eq]
  have htsum_nn : 0 ≤ (m : ℝ)⁻¹ * ∑' j : ℕ, a (m + j) ^ r :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (tsum_nonneg fun j ↦ Real.rpow_nonneg (ha_nn _) r)
  calc a (2 ^ (k + 1) * m)
      = (a (2 ^ (k + 1) * m) ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul (ha_nn _), mul_one_div_cancel hr0.ne', Real.rpow_one]
    _ ≤ ((2 : ℝ) ^ (-(k : ℝ)) * ((m : ℝ)⁻¹ * ∑' j : ℕ, a (m + j) ^ r)) ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (ha_nn _) r) hpow_le (one_div_nonneg.mpr hr0.le)
    _ = (2 : ℝ) ^ (-(k : ℝ) / r) * ((m : ℝ)⁻¹ * ∑' j : ℕ, a (m + j) ^ r) ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) htsum_nn,
          ← Real.rpow_mul zero_le_two, mul_one_div]

end Antitone

namespace MeasureTheory

/-- **Dyadic $\ell_r$ tail condensation for linear widths**: when
`j ↦ linearWidth 𝕜 F D μ (m + j) ^ r` is summable (`r > 0`, `m ≥ 1`), every dyadic rank
`2 ^ (k + 1) * m` satisfies
`linearWidth 𝕜 F D μ (2 ^ (k + 1) * m) ≤ 2 ^ (-k / r) * ((m : ℝ)⁻¹ * ∑' j, ...) ^ (1 / r)`. -/
theorem linearWidth_two_pow_mul_le {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
    [FunctionSpaceL2 𝕜 F D μ] {r : ℝ} (hr0 : 0 < r) {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable (fun j : ℕ ↦ linearWidth 𝕜 F D μ (m + j) ^ r)) (k : ℕ) :
    linearWidth 𝕜 F D μ (2 ^ (k + 1) * m) ≤
      (2 : ℝ) ^ (-(k : ℝ) / r) *
        ((m : ℝ)⁻¹ * ∑' j : ℕ, linearWidth 𝕜 F D μ (m + j) ^ r) ^ (1 / r) :=
  antitone_linearWidth.two_pow_mul_le_rpow_tsum linearWidth_nonneg hr0 hm hsum k

/-! ### 2. Geometric Balancing Weights and Series Estimates ($0 < r < 2$) -/

section GeometricEstimates

private noncomputable def dyadicRatio (r : ℝ) : ℝ := (2 : ℝ) ^ (1 / 2 - 1 / r)

private noncomputable def dyadicDecompConst (r : ℝ) : ℝ := 8 / (1 - dyadicRatio r) ^ 2

private noncomputable def dyadicGamma (r : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((1 - dyadicRatio r) / 8) * (2 : ℝ) ^ (-(k : ℝ) * (1 / 4 + 1 / (2 * r)))

private noncomputable def dyadicRankWeight (m k : ℕ) : ℝ :=
  Real.sqrt ((2 ^ (k + 3) * m : ℕ) : ℝ)

private lemma dyadicRatio_pos (r : ℝ) : 0 < dyadicRatio r :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma dyadicRatio_lt_one {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) : dyadicRatio r < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (sub_neg.mpr (one_div_lt_one_div_of_lt hr0 hr2))

private lemma dyadicDecompConst_pos {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    0 < dyadicDecompConst r := by
  have hsub : 0 < 1 - dyadicRatio r := sub_pos.mpr (dyadicRatio_lt_one hr0 hr2)
  exact div_pos (by positivity) (sq_pos_of_pos hsub)

private lemma dyadicGamma_pos {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (k : ℕ) :
    0 < dyadicGamma r k := by
  have hsub : 0 < 1 - dyadicRatio r := sub_pos.mpr (dyadicRatio_lt_one hr0 hr2)
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hsub (by positivity)))
    (Real.rpow_pos_of_pos zero_lt_two _)

private lemma dyadicGamma_le_one {r : ℝ} (hr0 : 0 < r) (k : ℕ) :
    dyadicGamma r k ≤ 1 := by
  have hsub_le : (1 - dyadicRatio r) / 8 ≤ 1 := by linarith [dyadicRatio_pos r]
  have h1 : Real.sqrt ((1 - dyadicRatio r) / 8) ≤ 1 := Real.sqrt_le_one.mpr hsub_le
  have hexp_np : -(k : ℝ) * (1 / 4 + 1 / (2 * r)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by positivity)
  have h2 : (2 : ℝ) ^ (-(k : ℝ) * (1 / 4 + 1 / (2 * r))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two hexp_np
  calc dyadicGamma r k
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg zero_le_two _) zero_le_one
    _ = 1 := mul_one 1

private lemma dyadicGamma_sq {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (k : ℕ) :
    dyadicGamma r k ^ 2 =
      ((1 - dyadicRatio r) / 8) * (2 : ℝ) ^ (-(k : ℝ) * (1 / 2 + 1 / r)) := by
  have hsub : 0 ≤ (1 - dyadicRatio r) / 8 :=
    div_nonneg (sub_pos.mpr (dyadicRatio_lt_one hr0 hr2)).le (by positivity)
  rw [dyadicGamma, mul_pow, Real.sq_sqrt hsub, ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul zero_le_two]
  congr 2
  push_cast
  ring

private lemma dyadicRatio_pow_eq (r : ℝ) (k : ℕ) :
    dyadicRatio r ^ k = (2 : ℝ) ^ ((1 / 2 - 1 / r) * (k : ℝ)) := by
  rw [dyadicRatio, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]

private lemma sum_dyadicGamma_sq_mul_le {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (m L : ℕ) :
    (∑ k ∈ Finset.range L, dyadicGamma r k ^ 2 * ((2 ^ (k + 3) * m : ℕ) : ℝ)) ≤ (2 * m : ℝ) := by
  have hterm : ∀ k : ℕ, dyadicGamma r k ^ 2 * ((2 ^ (k + 3) * m : ℕ) : ℝ) =
      (m : ℝ) * (1 - dyadicRatio r) * dyadicRatio r ^ k := by
    intro k
    have hcast : ((2 ^ (k + 3) * m : ℕ) : ℝ) = 8 * (m : ℝ) * (2 : ℝ) ^ (k : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, Real.rpow_natCast]
      ring
    rw [dyadicGamma_sq hr0 hr2 k, hcast, dyadicRatio_pow_eq]
    calc ((1 - dyadicRatio r) / 8) * (2 : ℝ) ^ (-(k : ℝ) * (1 / 2 + 1 / r)) *
          (8 * (m : ℝ) * (2 : ℝ) ^ (k : ℝ))
        = (m : ℝ) * (1 - dyadicRatio r) *
            ((2 : ℝ) ^ (-(k : ℝ) * (1 / 2 + 1 / r)) * (2 : ℝ) ^ (k : ℝ)) := by ring
      _ = (m : ℝ) * (1 - dyadicRatio r) * (2 : ℝ) ^ ((1 / 2 - 1 / r) * (k : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : (1 - dyadicRatio r) * ∑ k ∈ Finset.range L, dyadicRatio r ^ k =
      1 - dyadicRatio r ^ L := by
    linarith [geom_sum_mul_neg (dyadicRatio r) L]
  have hpow_nn : 0 ≤ dyadicRatio r ^ L := pow_nonneg (dyadicRatio_pos r).le L
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  calc (m : ℝ) * (1 - dyadicRatio r) * ∑ k ∈ Finset.range L, dyadicRatio r ^ k
      = (m : ℝ) * (1 - dyadicRatio r ^ L) := by rw [mul_assoc, hgeom]
    _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hm_nn
    _ ≤ (2 * m : ℝ) := by linarith

private lemma sum_two_rpow_div_dyadicGamma_sq_le {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (L : ℕ) :
    (∑ k ∈ Finset.range L, ((2 : ℝ) ^ (-(k : ℝ) / r)) ^ 2 / dyadicGamma r k ^ 2) ≤
      dyadicDecompConst r := by
  have hq1 : dyadicRatio r < 1 := dyadicRatio_lt_one hr0 hr2
  have hsub_pos : 0 < 1 - dyadicRatio r := sub_pos.mpr hq1
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (-(k : ℝ) / r)) ^ 2 / dyadicGamma r k ^ 2 =
      (8 / (1 - dyadicRatio r)) * dyadicRatio r ^ k := by
    intro k
    have hnum : ((2 : ℝ) ^ (-(k : ℝ) / r)) ^ 2 = (2 : ℝ) ^ (-(2 * (k : ℝ)) / r) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have hpow_sub : (2 : ℝ) ^ (-(2 * (k : ℝ)) / r) =
        (2 : ℝ) ^ (-(k : ℝ) * (1 / 2 + 1 / r)) * dyadicRatio r ^ k := by
      rw [dyadicRatio_pow_eq, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ) * (1 / 2 + 1 / r)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    rw [hnum, hpow_sub, dyadicGamma_sq hr0 hr2 k]
    field_simp [hsub_pos.ne', h2pos.ne']
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_le : (∑ k ∈ Finset.range L, dyadicRatio r ^ k) ≤ (1 - dyadicRatio r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (dyadicRatio_pos r).le hq1]
    exact (summable_geometric_of_lt_one (dyadicRatio_pos r).le hq1).sum_le_tsum
      (Finset.range L) fun k _ ↦ pow_nonneg (dyadicRatio_pos r).le k
  calc (8 / (1 - dyadicRatio r)) * ∑ k ∈ Finset.range L, dyadicRatio r ^ k
      ≤ (8 / (1 - dyadicRatio r)) * (1 - dyadicRatio r)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by positivity) hsub_pos.le)
    _ = dyadicDecompConst r := by
        rw [dyadicDecompConst]
        field_simp [hsub_pos.ne']

private lemma dyadicRankWeight_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < dyadicRankWeight m k := by
  rw [dyadicRankWeight]
  exact Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (Nat.two_pow_pos (k + 3)) hm)

private lemma dyadicRankWeight_sq (m k : ℕ) :
    dyadicRankWeight m k ^ 2 = ((2 ^ (k + 3) * m : ℕ) : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

private lemma two_rpow_mul_dyadicRankWeight (r : ℝ) (m k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) / r) * dyadicRankWeight m k =
      Real.sqrt 8 * Real.sqrt (m : ℝ) * dyadicRatio r ^ k := by
  have hcast : ((2 ^ (k + 3) * m : ℕ) : ℝ) = (8 * (m : ℝ)) * (2 : ℝ) ^ (k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, Real.rpow_natCast]; ring
  have hsqrt2 : Real.sqrt ((2 : ℝ) ^ (k : ℝ)) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, mul_one_div]
  rw [dyadicRankWeight, hcast, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    hsqrt2, dyadicRatio_pow_eq]
  calc (2 : ℝ) ^ (-(k : ℝ) / r) * (Real.sqrt 8 * Real.sqrt (m : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))
      = Real.sqrt 8 * Real.sqrt (m : ℝ) *
          ((2 : ℝ) ^ (-(k : ℝ) / r) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by ring
    _ = Real.sqrt 8 * Real.sqrt (m : ℝ) * (2 : ℝ) ^ ((1 / 2 - 1 / r) * (k : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two]; congr 2; ring

private lemma exists_truncation_level {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℕ, Real.sqrt (m : ℝ) * dyadicRatio r ^ L ≤ 1 := by
  have hm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hm_pos) (dyadicRatio_lt_one hr0 hr2)
  refine ⟨L, ?_⟩
  calc Real.sqrt (m : ℝ) * dyadicRatio r ^ L
      ≤ Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hL.le hm_pos.le
    _ = 1 := mul_inv_cancel₀ hm_pos.ne'

private lemma tsum_sqrt_mul_sqrt_sq_le {u v : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hsum_u : Summable u) (hsum_v : Summable v) :
    Summable (fun j ↦ Real.sqrt (u j) * Real.sqrt (v j)) ∧
      (∑' j : ℕ, Real.sqrt (u j) * Real.sqrt (v j)) ^ 2 ≤ (∑' j : ℕ, u j) * (∑' j : ℕ, v j) := by
  have h_amgm : ∀ j, Real.sqrt (u j) * Real.sqrt (v j) ≤ (u j + v j) / 2 := fun j ↦ by
    have hsq : 0 ≤ (Real.sqrt (u j) - Real.sqrt (v j)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hu j), Real.sq_sqrt (hv j)]
  have hsum_prod : Summable (fun j ↦ Real.sqrt (u j) * Real.sqrt (v j)) :=
    Summable.of_nonneg_of_le (fun j ↦ by positivity) h_amgm ((hsum_u.add hsum_v).div_const 2)
  refine ⟨hsum_prod, ?_⟩
  have hpartial : ∀ N : ℕ, (∑ j ∈ Finset.range N, Real.sqrt (u j) * Real.sqrt (v j)) ^ 2 ≤
      (∑' j : ℕ, u j) * (∑' j : ℕ, v j) := by
    intro N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j ↦ Real.sqrt (u j)) (fun j ↦ Real.sqrt (v j))
    have hsu : (∑ j ∈ Finset.range N, Real.sqrt (u j) ^ 2) ≤ ∑' j : ℕ, u j := by
      simpa [Real.sq_sqrt (hu _)] using hsum_u.sum_le_tsum (Finset.range N) fun j _ ↦ hu j
    have hsv : (∑ j ∈ Finset.range N, Real.sqrt (v j) ^ 2) ≤ ∑' j : ℕ, v j := by
      simpa [Real.sq_sqrt (hv _)] using hsum_v.sum_le_tsum (Finset.range N) fun j _ ↦ hv j
    exact hcs.trans (mul_le_mul hsu hsv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg hu))
  exact le_of_tendsto (hsum_prod.hasSum.tendsto_sum_nat.pow 2) (Eventually.of_forall hpartial)

end GeometricEstimates

/-! ### 3. Cumulative Orthogonal Filtration and Measurable Basis Representatives -/

section OrthogonalFiltration

variable {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}

private noncomputable def dyadicSubspace (R : ℕ → F →L[𝕜] Lp 𝕜 2 μ) :
    ℕ → Submodule 𝕜 (Lp 𝕜 2 μ)
  | 0 => LinearMap.range (R 0 : F →ₗ[𝕜] Lp 𝕜 2 μ)
  | k + 1 => dyadicSubspace R k ⊔ LinearMap.range (R (k + 1) : F →ₗ[𝕜] Lp 𝕜 2 μ)

private lemma range_le_dyadicSubspace (R : ℕ → F →L[𝕜] Lp 𝕜 2 μ) (k : ℕ) :
    LinearMap.range (R k : F →ₗ[𝕜] Lp 𝕜 2 μ) ≤ dyadicSubspace R k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_sup_right

private lemma monotone_dyadicSubspace (R : ℕ → F →L[𝕜] Lp 𝕜 2 μ) :
    Monotone (dyadicSubspace R) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

private lemma finiteDimensional_range_of_rank_le (T : F →L[𝕜] Lp 𝕜 2 μ) {n : ℕ}
    (hT : T.rank ≤ n) :
    FiniteDimensional 𝕜 (LinearMap.range (T : F →ₗ[𝕜] Lp 𝕜 2 μ)) ∧
      Module.finrank 𝕜 (LinearMap.range (T : F →ₗ[𝕜] Lp 𝕜 2 μ)) ≤ n := by
  have hfd : FiniteDimensional 𝕜 (LinearMap.range (T : F →ₗ[𝕜] Lp 𝕜 2 μ)) :=
    Module.rank_lt_aleph0_iff.mp (hT.trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨hfd, ?_⟩
  have heq : (Module.finrank 𝕜 (LinearMap.range (T : F →ₗ[𝕜] Lp 𝕜 2 μ)) : Cardinal) = T.rank :=
    Module.finrank_eq_rank 𝕜 _
  exact Nat.cast_le.mp (heq.trans_le hT)

private lemma finiteDimensional_dyadicSubspace (R : ℕ → F →L[𝕜] Lp 𝕜 2 μ) {m : ℕ}
    (hR : ∀ k, (R k).rank ≤ (2 ^ (k + 1) * m : ℕ)) :
    ∀ k : ℕ, FiniteDimensional 𝕜 (dyadicSubspace R k) ∧
      Module.finrank 𝕜 (dyadicSubspace R k) + 2 * m ≤ 2 ^ (k + 2) * m
  | 0 => by
      rw [dyadicSubspace]
      obtain ⟨hfd, hfr⟩ := finiteDimensional_range_of_rank_le (R 0) (hR 0)
      exact ⟨hfd, by omega⟩
  | k + 1 => by
      rw [dyadicSubspace]
      obtain ⟨hfd_k, hfr_k⟩ := finiteDimensional_dyadicSubspace R hR k
      obtain ⟨hfd_s, hfr_s⟩ := finiteDimensional_range_of_rank_le (R (k + 1)) (hR (k + 1))
      let _ : FiniteDimensional 𝕜 (dyadicSubspace R k) := hfd_k
      let _ : FiniteDimensional 𝕜 (LinearMap.range (R (k + 1) : F →ₗ[𝕜] Lp 𝕜 2 μ)) := hfd_s
      refine ⟨Submodule.finiteDimensional_sup (dyadicSubspace R k) _, ?_⟩
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (dyadicSubspace R k)
        (LinearMap.range (R (k + 1) : F →ₗ[𝕜] Lp 𝕜 2 μ))
      have hpow : 2 ^ (k + 1 + 2) * m = 2 ^ (k + 2) * m + 2 ^ (k + 1 + 1) * m := by ring
      omega

private lemma starProjection_sub_mem_and_norm_le {V₁ V₂ : Submodule 𝕜 (Lp 𝕜 2 μ)}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (hV : V₁ ≤ V₂) (g : Lp 𝕜 2 μ) :
    V₂.starProjection g - V₁.starProjection g ∈ V₂ ⊓ V₁ᗮ ∧
      ‖V₂.starProjection g - V₁.starProjection g‖ ≤ ‖g - V₁.starProjection g‖ := by
  have hmem₂ : V₂.starProjection g - V₁.starProjection g ∈ V₂ :=
    V₂.sub_mem (V₂.starProjection_apply_mem g) (hV (V₁.starProjection_apply_mem g))
  have horth : V₂.starProjection g - V₁.starProjection g ∈ V₁ᗮ := by
    have heq : V₂.starProjection g - V₁.starProjection g =
        (g - V₁.starProjection g) - (g - V₂.starProjection g) := by abel
    rw [heq]
    exact V₁ᗮ.sub_mem (V₁.sub_starProjection_mem_orthogonal g)
      (Submodule.orthogonal_le hV (V₂.sub_starProjection_mem_orthogonal g))
  have hproj_eq : V₂.starProjection (V₁.starProjection g) = V₁.starProjection g :=
    V₂.starProjection_eq_self_iff.mpr (hV (V₁.starProjection_apply_mem g))
  refine ⟨⟨hmem₂, horth⟩, ?_⟩
  calc ‖V₂.starProjection g - V₁.starProjection g‖
      = ‖V₂.starProjection (g - V₁.starProjection g)‖ := by rw [map_sub, hproj_eq]
    _ ≤ ‖g - V₁.starProjection g‖ := V₂.norm_starProjection_apply_le _

private lemma lintegral_ofReal_norm_sq_eq_one {g : Lp 𝕜 2 μ} (hg : ‖g‖ = 1) {g_fn : D → 𝕜}
    (hg_meas : Measurable g_fn) (hg_ae : (g : D → 𝕜) =ᵐ[μ] g_fn) :
    ∫⁻ x : D, ENNReal.ofReal (‖g_fn x‖ ^ 2) ∂μ = 1 := by
  have h_elp : eLpNorm g_fn 2 μ = 1 := by
    rw [← eLpNorm_congr_ae hg_ae, ← Lp.eNorm_def, ← ofReal_norm, hg, ENNReal.ofReal_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg_meas.aestronglyMeasurable, ENNReal.toReal_ofNat] at h_elp
  have h_lint : ∫⁻ x : D, ‖g_fn x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    calc ∫⁻ x : D, ‖g_fn x‖ₑ ^ (2 : ℝ) ∂μ
        = ((∫⁻ x : D, ‖g_fn x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      _ = 1 := by rw [h_elp, ENNReal.one_rpow]
  refine (lintegral_congr fun x ↦ ?_).trans h_lint
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

private lemma norm_sum_inner_mul_le {n : ℕ} {Δ : Submodule 𝕜 (Lp 𝕜 2 μ)}
    (b : OrthonormalBasis (Fin n) 𝕜 Δ) (b_fn : Fin n → D → 𝕜) {u : Lp 𝕜 2 μ} (hu : u ∈ Δ)
    (x : D) :
    ‖∑ q : Fin n, ⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜 * b_fn q x‖ ≤
      ‖u‖ * Real.sqrt (∑ q : Fin n, ‖b_fn q x‖ ^ 2) := by
  have hnorm_u : ∑ q : Fin n, ‖⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜‖ ^ 2 = ‖u‖ ^ 2 :=
    b.sum_sq_norm_inner_right ⟨u, hu⟩
  calc ‖∑ q : Fin n, ⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜 * b_fn q x‖
      ≤ ∑ q : Fin n, ‖⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜‖ * ‖b_fn q x‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ
          fun q ↦ ⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜 * b_fn q x
    _ ≤ Real.sqrt (∑ q : Fin n, ‖⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜‖ ^ 2) *
          Real.sqrt (∑ q : Fin n, ‖b_fn q x‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = ‖u‖ * Real.sqrt (∑ q : Fin n, ‖b_fn q x‖ ^ 2) := by
        rw [hnorm_u, Real.sqrt_sq (norm_nonneg u)]

private lemma sum_inner_smul_eq_of_mem {n : ℕ} {Δ : Submodule 𝕜 (Lp 𝕜 2 μ)}
    (b : OrthonormalBasis (Fin n) 𝕜 Δ) {u : Lp 𝕜 2 μ} (hu : u ∈ Δ) :
    (∑ q : Fin n, ⟪(b q : Lp 𝕜 2 μ), u⟫_𝕜 • (b q : Lp 𝕜 2 μ)) = u := by
  have hrepr := congr_arg Subtype.val (b.sum_repr ⟨u, hu⟩)
  push_cast at hrepr
  simpa only [b.repr_apply_apply, Submodule.coe_inner] using hrepr

private lemma lp_sum_smul_ae_eq {ι : Type*} [Fintype ι] (c : ι → 𝕜) (g : ι → Lp 𝕜 2 μ)
    (g_fn : ι → D → 𝕜) (hg : ∀ i : ι, (g i : D → 𝕜) =ᵐ[μ] g_fn i) :
    ((∑ i : ι, c i • g i : Lp 𝕜 2 μ) : D → 𝕜) =ᵐ[μ] fun x : D ↦ ∑ i : ι, c i * g_fn i x := by
  classical
  suffices ∀ s : Finset ι,
      ((∑ i ∈ s, c i • g i : Lp 𝕜 2 μ) : D → 𝕜) =ᵐ[μ] fun x : D ↦ ∑ i ∈ s, c i * g_fn i x from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero 𝕜 2 μ] with x hx
      simpa using hx
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_ae : ((c a • g a : Lp 𝕜 2 μ) : D → 𝕜) =ᵐ[μ] fun x : D ↦ c a * g_fn a x :=
        (Lp.coeFn_smul (c a) (g a)).trans ((hg a).mono fun x hx ↦ by simp [hx])
      filter_upwards [Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i), ha_ae, ih] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3]

private lemma measurable_tsum_ennreal {f : ℕ → D → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x : D ↦ ∑' n : ℕ, f n x := by
  simp_rw [tsum_eq_iSup_sum]
  exact .iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ hf i

private lemma exists_dyadic_filtration [FunctionSpaceL2 𝕜 F D μ] {m : ℕ} {σ : ℕ → ℝ}
    (hσ_pos : ∀ k : ℕ, 0 < σ k)
    (hσ_gt : ∀ k : ℕ, linearWidth 𝕜 F D μ (2 ^ (k + 1) * m) < σ k) :
    let ι : F →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)
    ∃ (r₁ : ℕ) (dim : ℕ → ℕ) (P : ℕ → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
      (D_op : ℕ → F →L[𝕜] Lp 𝕜 2 μ) (φ : Fin r₁ → Lp 𝕜 2 μ) (φ_fn : Fin r₁ → D → 𝕜)
      (b : ∀ k : ℕ, Fin (dim k) → Lp 𝕜 2 μ) (b_fn : ∀ k : ℕ, Fin (dim k) → D → 𝕜),
      r₁ ≤ 2 * m ∧
      (∀ k : ℕ, dim k ≤ 2 ^ (k + 3) * m) ∧
      Orthonormal 𝕜 φ ∧
      (∀ a : Fin r₁, Measurable (φ_fn a)) ∧
      (∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a) ∧
      (∀ g : F, P 0 (ι g) = ∑ a : Fin r₁, ⟪φ a, ι g⟫_𝕜 • φ a) ∧
      (∀ k : ℕ, Orthonormal 𝕜 (b k)) ∧
      (∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → ∀ (q₁ : Fin (dim k₁)) (q₂ : Fin (dim k₂)),
        ⟪b k₁ q₁, b k₂ q₂⟫_𝕜 = 0) ∧
      (∀ (k : ℕ) (q : Fin (dim k)), Measurable (b_fn k q)) ∧
      (∀ (k : ℕ) (q : Fin (dim k)), (b k q : D → 𝕜) =ᵐ[μ] b_fn k q) ∧
      (∀ (k : ℕ) (g : F), D_op k g = ∑ q : Fin (dim k), ⟪b k q, D_op k g⟫_𝕜 • b k q) ∧
      (∀ (k : ℕ) (g : F), ∑ q : Fin (dim k), ‖⟪b k q, D_op k g⟫_𝕜‖ ^ 2 = ‖D_op k g‖ ^ 2) ∧
      (∀ (k : ℕ) (g : F) (x : D),
        ‖∑ q : Fin (dim k), ⟪b k q, D_op k g⟫_𝕜 * b_fn k q x‖ ≤
          (σ k * Real.sqrt (∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2)) * ‖g‖) ∧
      (∀ (k : ℕ) (g : F), ‖ι g - P k (ι g)‖ ≤ σ k * ‖g‖) ∧
      (∀ (k : ℕ) (g : F), ‖D_op k g‖ ≤ σ k * ‖g‖) ∧
      (∀ (N : ℕ) (g : F), P 0 (ι g) + ∑ k ∈ Finset.range N, D_op k g = P N (ι g)) := by
  intro ι
  have hR_ex : ∀ k : ℕ, ∃ R_k : F →L[𝕜] Lp 𝕜 2 μ,
      R_k.rank ≤ (2 ^ (k + 1) * m : ℕ) ∧ ‖ι - R_k‖ ≤ σ k := by
    intro k
    have hlt_real : (ι.singularValue (2 ^ (k + 1) * m) : ℝ) < σ k := by
      rw [← linearWidth_eq_singularValue]; exact hσ_gt k
    let c_nn : ℝ≥0 := ⟨σ k, (hσ_pos k).le⟩
    obtain ⟨R_k, hrank, hnorm⟩ :=
      ι.exists_rank_le_nnnorm_sub_lt (c := c_nn) (by exact_mod_cast hlt_real)
    exact ⟨R_k, hrank, (NNReal.coe_lt_coe.mpr hnorm).le⟩
  choose R hR_rank hR_norm using hR_ex
  set V : ℕ → Submodule 𝕜 (Lp 𝕜 2 μ) := dyadicSubspace R
  have hV_fd_fr := finiteDimensional_dyadicSubspace R hR_rank
  have hV_fd : ∀ k : ℕ, FiniteDimensional 𝕜 (V k) := fun k ↦ (hV_fd_fr k).1
  have hV_complete : ∀ k : ℕ, CompleteSpace (V k) := fun k ↦
    let _ : FiniteDimensional 𝕜 (V k) := hV_fd k
    FiniteDimensional.completeSpace 𝕜 (V k)
  have hV_hop : ∀ k : ℕ, (V k).HasOrthogonalProjection := fun k ↦
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 (Lp 𝕜 2 μ) _ _ _ (V k) (hV_complete k)
  let P : ℕ → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ := fun k ↦
    @Submodule.starProjection 𝕜 (Lp 𝕜 2 μ) _ _ _ (V k) (hV_hop k)
  have hP_err : ∀ (k : ℕ) (f : F), ‖ι f - P k (ι f)‖ ≤ σ k * ‖f‖ := by
    intro k f
    let _ : (V k).HasOrthogonalProjection := hV_hop k
    have hRf_mem : R k f ∈ V k := range_le_dyadicSubspace R k ⟨f, rfl⟩
    calc ‖ι f - P k (ι f)‖
        = dist (ι f) ((V k).starProjection (ι f)) := (dist_eq_norm _ _).symm
      _ = Metric.infDist (ι f) (V k) := (V k).dist_starProjection_eq_infDist (ι f)
      _ ≤ dist (ι f) (R k f) := Metric.infDist_le_dist_of_mem hRf_mem
      _ = ‖(ι - R k) f‖ := dist_eq_norm _ _
      _ ≤ ‖ι - R k‖ * ‖f‖ := (ι - R k).le_opNorm f
      _ ≤ σ k * ‖f‖ := mul_le_mul_of_nonneg_right (hR_norm k) (norm_nonneg f)
  set Δ : ℕ → Submodule 𝕜 (Lp 𝕜 2 μ) := fun k ↦ V (k + 1) ⊓ (V k)ᗮ
  have hΔ_fd : ∀ k : ℕ, FiniteDimensional 𝕜 (Δ k) := fun k ↦
    @Submodule.finiteDimensional_inf_left 𝕜 (Lp 𝕜 2 μ) _ _ _ (V (k + 1)) (V k)ᗮ (hV_fd (k + 1))
  let dim : ℕ → ℕ := fun k ↦ Module.finrank 𝕜 (Δ k)
  have hdim_le : ∀ k : ℕ, dim k ≤ 2 ^ (k + 3) * m := by
    intro k
    let _ : FiniteDimensional 𝕜 (V (k + 1)) := hV_fd (k + 1)
    have hle1 : dim k ≤ Module.finrank 𝕜 (V (k + 1)) := Submodule.finrank_mono inf_le_left
    have hle2 : Module.finrank 𝕜 (V (k + 1)) + 2 * m ≤ 2 ^ (k + 1 + 2) * m := (hV_fd_fr (k + 1)).2
    have hpow : 2 ^ (k + 1 + 2) * m = 2 ^ (k + 3) * m := by ring
    omega
  let D_op : ℕ → F →L[𝕜] Lp 𝕜 2 μ := fun k ↦ (P (k + 1) - P k) ∘L ι
  have hD_mem_norm : ∀ (k : ℕ) (f : F), D_op k f ∈ Δ k ∧ ‖D_op k f‖ ≤ σ k * ‖f‖ := by
    intro k f
    let _ : (V k).HasOrthogonalProjection := hV_hop k
    let _ : (V (k + 1)).HasOrthogonalProjection := hV_hop (k + 1)
    obtain ⟨hmem, hnle⟩ := starProjection_sub_mem_and_norm_le
      (monotone_dyadicSubspace R (Nat.le_succ k)) (ι f)
    exact ⟨hmem, hnle.trans (hP_err k f)⟩
  have hΔ_orth : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → ∀ {u v : Lp 𝕜 2 μ}, u ∈ Δ k₁ → v ∈ Δ k₂ →
      ⟪u, v⟫_𝕜 = 0 := by
    intro k₁ k₂ hne u v hu hv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Submodule.inner_right_of_mem_orthogonal
        (monotone_dyadicSubspace R (Nat.succ_le_of_lt hlt) hu.1) hv.2
    · rw [inner_eq_zero_symm]
      exact Submodule.inner_right_of_mem_orthogonal
        (monotone_dyadicSubspace R (Nat.succ_le_of_lt hgt) hv.1) hu.2
  let _ : FiniteDimensional 𝕜 (V 0) := hV_fd 0
  let r₁ : ℕ := Module.finrank 𝕜 (V 0)
  have hr₁_le : r₁ ≤ 2 * m := by
    have h0 : r₁ + 2 * m ≤ 4 * m := (hV_fd_fr 0).2
    omega
  let φ_basis : OrthonormalBasis (Fin r₁) 𝕜 (V 0) := stdOrthonormalBasis 𝕜 (V 0)
  let φ : Fin r₁ → Lp 𝕜 2 μ := fun a ↦ (φ_basis a : Lp 𝕜 2 μ)
  have hφ_orth : Orthonormal 𝕜 φ :=
    ⟨fun a ↦ by simpa only [φ, Submodule.norm_coe] using φ_basis.orthonormal.1 a,
     fun {a₁ a₂} hne ↦ by
       simpa only [φ, Submodule.coe_inner] using φ_basis.orthonormal.2 hne⟩
  let φ_fn : Fin r₁ → D → 𝕜 := fun a ↦ (Lp.aestronglyMeasurable (φ a)).mk (φ a)
  let b_basis : ∀ k : ℕ, OrthonormalBasis (Fin (dim k)) 𝕜 (Δ k) := fun k ↦
    let _ : FiniteDimensional 𝕜 (Δ k) := hΔ_fd k
    stdOrthonormalBasis 𝕜 (Δ k)
  let b : ∀ k : ℕ, Fin (dim k) → Lp 𝕜 2 μ := fun k q ↦ (b_basis k q : Lp 𝕜 2 μ)
  have hb_orth : ∀ k : ℕ, Orthonormal 𝕜 (b k) := fun k ↦
    ⟨fun q ↦ by simpa only [b, Submodule.norm_coe] using (b_basis k).orthonormal.1 q,
     fun {q₁ q₂} hne ↦ by
       simpa only [b, Submodule.coe_inner] using (b_basis k).orthonormal.2 hne⟩
  let b_fn : ∀ k : ℕ, Fin (dim k) → D → 𝕜 := fun k q ↦
    (Lp.aestronglyMeasurable (b k q)).mk (b k q)
  refine ⟨r₁, dim, P, D_op, φ, φ_fn, b, b_fn, hr₁_le, hdim_le, hφ_orth,
    fun a ↦ (Lp.aestronglyMeasurable (φ a)).measurable_mk,
    fun a ↦ (Lp.aestronglyMeasurable (φ a)).ae_eq_mk, ?_, hb_orth,
    fun hne q₁ q₂ ↦ hΔ_orth hne (b_basis _ q₁).property (b_basis _ q₂).property,
    fun k q ↦ (Lp.aestronglyMeasurable (b k q)).measurable_mk,
    fun k q ↦ (Lp.aestronglyMeasurable (b k q)).ae_eq_mk,
    fun k g ↦ (sum_inner_smul_eq_of_mem (b_basis k) (hD_mem_norm k g).1).symm,
    fun k g ↦ (b_basis k).sum_sq_norm_inner_right ⟨D_op k g, (hD_mem_norm k g).1⟩,
    ?_, hP_err, fun k g ↦ (hD_mem_norm k g).2, ?_⟩
  · intro g
    let _ : (V 0).HasOrthogonalProjection := hV_hop 0
    have hsub := congr_arg Subtype.val (φ_basis.orthogonalProjectionOnto_apply_eq_sum (ι g))
    push_cast at hsub
    exact hsub
  · intro k g x
    obtain ⟨hmem, hnle⟩ := hD_mem_norm k g
    calc ‖∑ q : Fin (dim k), ⟪b k q, D_op k g⟫_𝕜 * b_fn k q x‖
        ≤ ‖D_op k g‖ * Real.sqrt (∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2) :=
          norm_sum_inner_mul_le (b_basis k) (b_fn k) hmem x
      _ ≤ (σ k * ‖g‖) * Real.sqrt (∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hnle (Real.sqrt_nonneg _)
      _ = (σ k * Real.sqrt (∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2)) * ‖g‖ := by ring
  · intro N g
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        simp [D_op]

private lemma exists_simultaneous_pointwise_null_set [SeparableSpace F]
    [FunctionSpaceL2 𝕜 F D μ] {r B_err : ℝ} (hr0 : 0 < r) {σ w : ℕ → ℝ}
    (hσ_pos : ∀ k : ℕ, 0 < σ k) (hw_pos : ∀ k : ℕ, 0 < w k)
    (hσ_le : ∀ k : ℕ, σ k ≤ B_err * (2 : ℝ) ^ (-(k : ℝ) / r))
    (hsum_σw : Summable (fun k : ℕ ↦ σ k * w k))
    {r₁ : ℕ} {dim : ℕ → ℕ} {P : ℕ → Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} {D_op : ℕ → F →L[𝕜] Lp 𝕜 2 μ}
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜}
    (hφ_ae : ∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a)
    (hP0_eq : ∀ g : F, P 0 (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) g) =
      ∑ a : Fin r₁, ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) g⟫_𝕜 • φ a)
    {b : ∀ k : ℕ, Fin (dim k) → Lp 𝕜 2 μ} {b_fn : ∀ k : ℕ, Fin (dim k) → D → 𝕜}
    (hb_orth : ∀ k : ℕ, Orthonormal 𝕜 (b k))
    (hb_meas : ∀ (k : ℕ) (q : Fin (dim k)), Measurable (b_fn k q))
    (hb_ae : ∀ (k : ℕ) (q : Fin (dim k)), (b k q : D → 𝕜) =ᵐ[μ] b_fn k q)
    (hdim_w : ∀ k : ℕ, (dim k : ℝ) ≤ w k ^ 2)
    (hD_eq : ∀ (k : ℕ) (g : F), D_op k g = ∑ q : Fin (dim k), ⟪b k q, D_op k g⟫_𝕜 • b k q)
    (hD_fn_le : ∀ (k : ℕ) (h : F) (x : D),
      ‖∑ q : Fin (dim k), ⟪b k q, D_op k h⟫_𝕜 * b_fn k q x‖ ≤
        (σ k * Real.sqrt (∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2)) * ‖h‖)
    (hP_err : ∀ (k : ℕ) (g : F),
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) g -
          P k (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) g)‖ ≤ σ k * ‖g‖)
    (htele : ∀ (N : ℕ) (g : F),
      P 0 (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) g) +
        ∑ k ∈ Finset.range N, D_op k g =
        P N (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) g)) :
    let S_sq : ℕ → D → ℝ := fun k x ↦ ∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2
    let D_fn : ℕ → F → D → 𝕜 := fun k h x ↦ ∑ q : Fin (dim k), ⟪b k q, D_op k h⟫_𝕜 * b_fn k q x
    (∀ k : ℕ, ∫⁻ x : D, ENNReal.ofReal ((σ k / w k) * S_sq k x) ∂μ ≤
      ENNReal.ofReal (σ k * w k)) ∧
    ∃ E_bad : Set D, MeasurableSet E_bad ∧ μ E_bad = 0 ∧
      ∀ {x : D}, x ∉ E_bad →
        Summable (fun k : ℕ ↦ (σ k / w k) * S_sq k x) ∧
        Summable (fun k : ℕ ↦ σ k * Real.sqrt (S_sq k x)) ∧
        (∀ f : F, Summable (fun k : ℕ ↦ D_fn k f x)) ∧
        (∀ f : F, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x -
            (∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 * φ_fn a x) =
          ∑' k : ℕ, D_fn k f x) := by
  intro S_sq D_fn
  set ι : F →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)
  let P0_fn : F → D → 𝕜 := fun h x ↦ ∑ a : Fin r₁, ⟪φ a, ι h⟫_𝕜 * φ_fn a x
  have hS_meas : ∀ k : ℕ, Measurable (S_sq k) := fun k ↦
    Finset.measurable_sum Finset.univ fun q _ ↦ ((hb_meas k q).norm.pow_const 2)
  have hS_nn : ∀ (k : ℕ) (x : D), 0 ≤ S_sq k x := fun k x ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_lint : ∀ k : ℕ, ∫⁻ x : D, ENNReal.ofReal (S_sq k x) ∂μ ≤ ENNReal.ofReal (w k ^ 2) := by
    intro k
    have hsum_eq : (fun x : D ↦ ENNReal.ofReal (S_sq k x)) =
        fun x : D ↦ ∑ q : Fin (dim k), ENNReal.ofReal (‖b_fn k q x‖ ^ 2) := by
      ext x; exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _
    rw [hsum_eq, lintegral_finsetSum _ fun q _ ↦ ((hb_meas k q).norm.pow_const 2).ennreal_ofReal]
    have hq_one : ∀ q : Fin (dim k), ∫⁻ x : D, ENNReal.ofReal (‖b_fn k q x‖ ^ 2) ∂μ = 1 :=
      fun q ↦ lintegral_ofReal_norm_sq_eq_one ((hb_orth k).1 q) (hb_meas k q) (hb_ae k q)
    simp_rw [hq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hdim_w k)
  let Ψ_term : ℕ → D → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal ((σ k / w k) * S_sq k x)
  have hΨ_term_meas : ∀ k : ℕ, Measurable (Ψ_term k) := fun k ↦
    ((hS_meas k).const_mul (σ k / w k)).ennreal_ofReal
  have hΨ_term_lint : ∀ k : ℕ, ∫⁻ x : D, Ψ_term k x ∂μ ≤ ENNReal.ofReal (σ k * w k) := by
    intro k
    have hc_nn : 0 ≤ σ k / w k := div_nonneg (hσ_pos k).le (hw_pos k).le
    have hmul : (fun x : D ↦ Ψ_term k x) =
        fun x : D ↦ ENNReal.ofReal (σ k / w k) * ENNReal.ofReal (S_sq k x) := by
      ext x; exact ENNReal.ofReal_mul hc_nn
    rw [hmul, lintegral_const_mul _ (hS_meas k).ennreal_ofReal]
    calc ENNReal.ofReal (σ k / w k) * ∫⁻ x : D, ENNReal.ofReal (S_sq k x) ∂μ
        ≤ ENNReal.ofReal (σ k / w k) * ENNReal.ofReal (w k ^ 2) := by
          gcongr; exact hS_lint k
      _ = ENNReal.ofReal ((σ k / w k) * w k ^ 2) := (ENNReal.ofReal_mul hc_nn).symm
      _ = ENNReal.ofReal (σ k * w k) := by congr 1; field_simp [(hw_pos k).ne']
  let Ψ_all : D → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, Ψ_term k x
  have hΨ_lint_lt_top : ∫⁻ x : D, Ψ_all x ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hΨ_term_meas k).aemeasurable]
    calc (∑' k : ℕ, ∫⁻ x : D, Ψ_term k x ∂μ)
        ≤ ∑' k : ℕ, ENNReal.ofReal (σ k * w k) := tsum_le_tsum hΨ_term_lint
      _ = ENNReal.ofReal (∑' k : ℕ, σ k * w k) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (hσ_pos k).le (hw_pos k).le) hsum_σw).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  let E_inf : Set D := {x : D | Ψ_all x = ⊤}
  have hμ_E_inf : μ E_inf = 0 := by
    have hae := ae_lt_top (measurable_tsum_ennreal hΨ_term_meas) hΨ_lint_lt_top.ne
    rw [ae_iff] at hae
    convert hae using 2
    ext x
    simp [E_inf, Ψ_all]
  let Λ : D → F → 𝕜 := fun x h ↦ P0_fn h x + ∑' k : ℕ, D_fn k h x
  have hΨ_fin_props : ∀ {x : D}, x ∉ E_inf →
      Summable (fun k : ℕ ↦ (σ k / w k) * S_sq k x) ∧
      Summable (fun k : ℕ ↦ σ k * Real.sqrt (S_sq k x)) ∧
      Continuous (Λ x) ∧
      ∀ h : F, Summable (fun k : ℕ ↦ D_fn k h x) := by
    intro x hx
    let u_nn : ℕ → ℝ≥0 := fun k ↦
      ⟨(σ k / w k) * S_sq k x, mul_nonneg (div_nonneg (hσ_pos k).le (hw_pos k).le) (hS_nn k x)⟩
    have hcoe_eq : (fun k : ℕ ↦ (u_nn k : ℝ≥0∞)) = fun k : ℕ ↦ Ψ_term k x := by
      ext k; exact (ENNReal.ofReal_eq_coe_nnreal _).symm
    have hpsi_ne : (∑' k : ℕ, Ψ_term k x) ≠ ⊤ := hx
    have hne_top : (∑' k : ℕ, (u_nn k : ℝ≥0∞)) ≠ ⊤ := by rwa [hcoe_eq]
    have hsum_v : Summable (fun k : ℕ ↦ (σ k / w k) * S_sq k x) :=
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)
    have hsqrt_eq : ∀ k : ℕ, σ k * Real.sqrt (S_sq k x) =
        Real.sqrt (σ k * w k) * Real.sqrt ((σ k / w k) * S_sq k x) := by
      intro k
      rw [← Real.sqrt_mul (mul_nonneg (hσ_pos k).le (hw_pos k).le)]
      have hprod : (σ k * w k) * ((σ k / w k) * S_sq k x) = σ k ^ 2 * S_sq k x := by
        field_simp [(hw_pos k).ne']
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hσ_pos k).le]
    obtain ⟨hsum_prod, _⟩ := tsum_sqrt_mul_sqrt_sq_le
      (fun k ↦ mul_nonneg (hσ_pos k).le (hw_pos k).le)
      (fun k ↦ mul_nonneg (div_nonneg (hσ_pos k).le (hw_pos k).le) (hS_nn k x)) hsum_σw hsum_v
    have hsum_σS : Summable (fun k : ℕ ↦ σ k * Real.sqrt (S_sq k x)) := by
      simpa only [← hsqrt_eq] using hsum_prod
    have hsum_Dh : ∀ h : F, Summable (fun k : ℕ ↦ D_fn k h x) := fun h ↦
      Summable.of_norm_bounded (hsum_σS.mul_right ‖h‖) fun k ↦ hD_fn_le k h x
    let L_clm : ℕ → F →L[𝕜] 𝕜 := fun k ↦
      ∑ q : Fin (dim k), b_fn k q x • (innerSL 𝕜 (b k q) ∘L D_op k)
    have hL_apply : ∀ (k : ℕ) (h : F), L_clm k h = D_fn k h x := by
      intro k h
      simp [L_clm, D_fn, smul_eq_mul, mul_comm]
    have hL_norm : ∀ k : ℕ, ‖L_clm k‖ ≤ σ k * Real.sqrt (S_sq k x) := fun k ↦
      (L_clm k).opNorm_le_bound (mul_nonneg (hσ_pos k).le (Real.sqrt_nonneg _)) fun h ↦ by
        rw [hL_apply]; exact hD_fn_le k h x
    have hsum_clm : Summable L_clm := Summable.of_norm_bounded hsum_σS hL_norm
    let L0_clm : F →L[𝕜] 𝕜 := ∑ a : Fin r₁, φ_fn a x • (innerSL 𝕜 (φ a) ∘L ι)
    have htsum_clm : ∀ h : F, (∑' k : ℕ, L_clm k) h = ∑' k : ℕ, D_fn k h x := by
      intro h
      have hlim1 : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, L_clm k) h) atTop
          (𝓝 ((∑' k : ℕ, L_clm k) h)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ by simpa using
            (∑ k ∈ Finset.range N, L_clm k - ∑' k : ℕ, L_clm k).le_opNorm h) ?_
        have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hsum_clm.hasSum.tendsto_sum_nat
        simpa using h0.mul_const ‖h‖
      have hlim2 : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, L_clm k) h) atTop
          (𝓝 (∑' k : ℕ, D_fn k h x)) := by
        have heq : (fun N : ℕ ↦ (∑ k ∈ Finset.range N, L_clm k) h) =
            fun N : ℕ ↦ ∑ k ∈ Finset.range N, D_fn k h x := by
          ext N; simp [hL_apply]
        rw [heq]; exact (hsum_Dh h).hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique hlim1 hlim2
    have hΛ_eq : Λ x = fun h : F ↦ (L0_clm + ∑' k : ℕ, L_clm k) h := by
      ext h
      have h0 : L0_clm h = P0_fn h x := by simp [L0_clm, P0_fn, smul_eq_mul, mul_comm]
      simp [Λ, h0, htsum_clm h]
    exact ⟨hsum_v, hsum_σS, hΛ_eq ▸ (L0_clm + ∑' k : ℕ, L_clm k).continuous, hsum_Dh⟩
  have hae_Λ : ∀ g : F,
      FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) g =ᵐ[μ] fun x : D ↦ Λ x g := by
    intro g
    let S_fn : ℕ → D → 𝕜 := fun N x ↦ P0_fn g x + ∑ k ∈ Finset.range N, D_fn k g x
    have hPN_ae : ∀ N : ℕ, (P N (ι g) : D → 𝕜) =ᵐ[μ] S_fn N := by
      intro N
      have h0_ae : (P 0 (ι g) : D → 𝕜) =ᵐ[μ] P0_fn g := by
        rw [hP0_eq g]
        exact lp_sum_smul_ae_eq (fun a ↦ ⟪φ a, ι g⟫_𝕜) φ φ_fn hφ_ae
      have hsum_ae : ((∑ k ∈ Finset.range N, D_op k g : Lp 𝕜 2 μ) : D → 𝕜) =ᵐ[μ]
          fun x : D ↦ ∑ k ∈ Finset.range N, D_fn k g x := by
        induction N with
        | zero =>
            filter_upwards [Lp.coeFn_zero 𝕜 2 μ] with x hx
            simpa using hx
        | succ N ih =>
            have hDk_ae : (D_op N g : D → 𝕜) =ᵐ[μ] D_fn N g := by
              rw [hD_eq N g]
              exact lp_sum_smul_ae_eq (fun q ↦ ⟪b N q, D_op N g⟫_𝕜) (b N) (b_fn N) (hb_ae N)
            rw [Finset.sum_range_succ]
            filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, D_op k g) (D_op N g), ih,
              hDk_ae] with x hx1 hx2 hx3
            rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_range_succ]
      rw [← htele N g]
      filter_upwards [Lp.coeFn_add (P 0 (ι g)) (∑ k ∈ Finset.range N, D_op k g), h0_ae,
        hsum_ae] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3]
    have hLP_tendsto : Tendsto (fun N : ℕ ↦ P N (ι g)) atTop (𝓝 (ι g)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let q0 : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / r)
      have hq0_pos : 0 ≤ q0 := Real.rpow_nonneg zero_le_two _
      have hq0_lt : q0 < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp [neg_div, hr0])
      have hub : ∀ N : ℕ, ‖P N (ι g) - ι g‖ ≤ (B_err * ‖g‖) * q0 ^ N := by
        intro N
        have hqpow : (2 : ℝ) ^ (-(N : ℝ) / r) = q0 ^ N := by
          rw [← Real.rpow_natCast q0 N, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        rw [norm_sub_rev]
        calc ‖ι g - P N (ι g)‖ ≤ σ N * ‖g‖ := hP_err N g
          _ ≤ (B_err * (2 : ℝ) ^ (-(N : ℝ) / r)) * ‖g‖ :=
              mul_le_mul_of_nonneg_right (hσ_le N) (norm_nonneg g)
          _ = (B_err * ‖g‖) * q0 ^ N := by rw [hqpow]; ring
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hub ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0_pos hq0_lt).const_mul (B_err * ‖g‖)
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hLP_tendsto).exists_seq_tendsto_ae
    have hsub_ae : ∀ᵐ x ∂μ, ∀ i : ℕ, (P (ns i) (ι g) : D → 𝕜) x = S_fn (ns i) x :=
      ae_all_iff.mpr fun i ↦ hPN_ae (ns i)
    have h_not_inf : ∀ᵐ x ∂μ, x ∉ E_inf := compl_mem_ae_iff.mpr hμ_E_inf
    filter_upwards [FunctionSpaceL2.coeFn_toLpCLM_ae (𝕜 := 𝕜) μ g, hns_ae, hsub_ae,
      h_not_inf] with x hx_coe hx_lim hx_seq hx_fin
    have hlim1 : Tendsto (fun i : ℕ ↦ S_fn (ns i) x) atTop
        (𝓝 (FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) g x)) := by
      simpa only [ι, hx_seq, hx_coe] using hx_lim
    have hsum_Dg : Summable (fun k : ℕ ↦ D_fn k g x) := (hΨ_fin_props hx_fin).2.2.2 g
    have hlim_full : Tendsto (fun N : ℕ ↦ S_fn N x) atTop (𝓝 (Λ x g)) :=
      tendsto_const_nhds.add hsum_Dg.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hlim1 (hlim_full.comp hns_mono.tendsto_atTop)
  obtain ⟨f_seq, hf_dense⟩ := TopologicalSpace.exists_dense_seq F
  let E_raw : Set D := E_inf ∪
    ⋃ n : ℕ, {x : D | FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) (f_seq n) x ≠
      Λ x (f_seq n)}
  have hμ_E_raw : μ E_raw = 0 :=
    measure_union_null hμ_E_inf (measure_iUnion_null fun n ↦ ae_iff.mp (hae_Λ (f_seq n)))
  let E_bad : Set D := toMeasurable μ E_raw
  refine ⟨hΨ_term_lint, E_bad, measurableSet_toMeasurable μ E_raw,
    (measure_toMeasurable E_raw).trans hμ_E_raw, ?_⟩
  intro x hx_bad
  have hx_raw : x ∉ E_raw := fun h ↦ hx_bad (subset_toMeasurable μ E_raw h)
  have hx_fin : x ∉ E_inf := fun h ↦ hx_raw (Or.inl h)
  obtain ⟨hsum_v, hsum_σS, hcont_Λ, hsum_D⟩ := hΨ_fin_props hx_fin
  refine ⟨hsum_v, hsum_σS, hsum_D, fun f ↦ ?_⟩
  have hseq_eq : (FunctionSpaceL2.pointEvalCLM 𝕜 F μ x) ∘ f_seq = (Λ x) ∘ f_seq := by
    ext n
    simp only [Function.comp_apply, FunctionSpaceL2.pointEvalCLM_apply]
    by_contra hne
    exact hx_raw (Or.inr (Set.mem_iUnion.mpr ⟨n, hne⟩))
  have heq_f := congr_fun
    (hf_dense.equalizer (FunctionSpaceL2.pointEvalCLM 𝕜 F μ x).continuous hcont_Λ hseq_eq) f
  have hpt : FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x = Λ x f := by
    simpa only [FunctionSpaceL2.pointEvalCLM_apply] using heq_f
  rw [hpt, add_sub_cancel_left]

end OrthogonalFiltration

/-! ### 4. Simultaneous Pointwise Identification and Envelope Assembly -/

/-- **Truncated dyadic orthogonal multiscale decomposition** (proved under standard Lean axioms):
for every `0 < r < 2`, there exists `C_decomp > 0` depending only on `r` such that for any
separable `𝕜`-Banach function space `F` (`RCLike 𝕜`) on an arbitrary measure space `(D, μ)`
satisfying `FunctionSpaceL2 𝕜 F D μ`, integer `m ≥ 1` with summable `r`-th power linear widths, and
`ε > 0`, the unit ball of `F` admits an orthogonal coarse projection of rank `r₁ ≤ 2 * m`, a
packed orthonormal multiscale system of size `d₂` with weights `γ ∈ [0, 1]` satisfying
`∑ γ_j ^ 2 ≤ 2 * m`, an integrable nonnegative envelope `η` with `∫ η ∂μ ≤ C_decomp * B_err ^ 2`,
and a single measurable `μ`-null set `E_bad` outside which the pointwise squared residual is
simultaneously bounded by `2 * ‖∑ coeff_j * (γ_j • ψ_fn_j x)‖ ^ 2 + 2 * η x`. -/
theorem exists_dyadic_truncated_decomposition.{u, v, w}
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ C_decomp : ℝ, 0 < C_decomp ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
        [MeasurableSpace D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        {m : ℕ}, 1 ≤ m →
        Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ (m + k) ^ r) →
        ∀ {ε : ℝ}, 0 < ε →
          let B_err : ℝ :=
            ((m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (m + k) ^ r) ^ (1 / r) + ε
          ∃ (r₁ d₂ : ℕ) (φ : Fin r₁ → Lp 𝕜 2 μ) (φ_fn : Fin r₁ → D → 𝕜)
            (ψ : Fin d₂ → Lp 𝕜 2 μ) (ψ_fn : Fin d₂ → D → 𝕜)
            (γ : Fin d₂ → ℝ) (η : D → ℝ) (E_bad : Set D) (coeff : F → Fin d₂ → 𝕜),
            r₁ ≤ 2 * m ∧
            Orthonormal 𝕜 φ ∧ (∀ a : Fin r₁, Measurable (φ_fn a)) ∧
            (∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a) ∧
            Orthonormal 𝕜 ψ ∧ (∀ j : Fin d₂, Measurable (ψ_fn j)) ∧
            (∀ j : Fin d₂, (ψ j : D → 𝕜) =ᵐ[μ] ψ_fn j) ∧
            (∀ j : Fin d₂, 0 ≤ γ j) ∧ (∀ j : Fin d₂, γ j ≤ 1) ∧
            (∑ j : Fin d₂, γ j ^ 2 ≤ (2 * m : ℝ)) ∧
            Measurable η ∧ (∀ x : D, 0 ≤ η x) ∧ Integrable η μ ∧
            (∫ x : D, η x ∂μ ≤ C_decomp * B_err ^ 2) ∧
            MeasurableSet E_bad ∧ μ E_bad = 0 ∧
            (∀ f : F, ‖f‖ ≤ 1 →
              ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
                  ∑ a : Fin r₁,
                    ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ≤
                B_err ∧
              (∑ j : Fin d₂, ‖coeff f j‖ ^ 2 ≤ C_decomp * B_err ^ 2) ∧
              (∀ x : D, x ∉ E_bad →
                ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x -
                    ∑ a : Fin r₁,
                      ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
                        φ_fn a x‖ ^ 2 ≤
                  2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)‖ ^ 2 + 2 * η x)) := by
  refine ⟨dyadicDecompConst r, dyadicDecompConst_pos hr0 hr2, ?_⟩
  intro 𝕜 F D _ _ _ _ _ _ μ _ m hm hsum ε hε B_err
  set ι : F →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)
  have hB_pos : 0 < B_err := by
    have hnn : 0 ≤ ((m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (m + k) ^ r) ^ (1 / r) :=
      Real.rpow_nonneg (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ Real.rpow_nonneg (linearWidth_nonneg _) r)) _
    linarith
  let σ : ℕ → ℝ := fun k ↦ linearWidth 𝕜 F D μ (2 ^ (k + 1) * m) + ε * (2 : ℝ) ^ (-(k : ℝ) / r)
  have hσ_pos : ∀ k : ℕ, 0 < σ k := fun k ↦
    add_pos_of_nonneg_of_pos (linearWidth_nonneg _)
      (mul_pos hε (Real.rpow_pos_of_pos zero_lt_two _))
  have hσ_gt : ∀ k : ℕ, linearWidth 𝕜 F D μ (2 ^ (k + 1) * m) < σ k := fun k ↦
    lt_add_of_pos_right _ (mul_pos hε (Real.rpow_pos_of_pos zero_lt_two _))
  have hσ_le : ∀ k : ℕ, σ k ≤ B_err * (2 : ℝ) ^ (-(k : ℝ) / r) := by
    intro k
    have hcond := linearWidth_two_pow_mul_le hr0 hm hsum k
    dsimp only [σ, B_err]
    linarith
  obtain ⟨r₁, dim, P, D_op, φ, φ_fn, b, b_fn, hr₁_le, hdim_le, hφ_orth, hφ_meas, hφ_ae,
    hP0_eq, hb_orth, hb_cross, hb_meas, hb_ae, hD_eq, hb_parseval, hD_fn_le, hP_err, hD_norm,
    htele⟩ := exists_dyadic_filtration (F := F) (μ := μ) hσ_pos hσ_gt
  let w : ℕ → ℝ := dyadicRankWeight m
  have hw_pos : ∀ k : ℕ, 0 < w k := dyadicRankWeight_pos hm
  have hσw_le : ∀ k : ℕ, σ k * w k ≤
      (Real.sqrt 8 * B_err * Real.sqrt (m : ℝ)) * dyadicRatio r ^ k := fun k ↦
    (mul_le_mul_of_nonneg_right (hσ_le k) (hw_pos k).le).trans_eq <| by
      rw [mul_assoc, two_rpow_mul_dyadicRankWeight]; ring
  have hsum_σw : Summable (fun k : ℕ ↦ σ k * w k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hσ_pos k).le (hw_pos k).le) hσw_le
      ((summable_geometric_of_lt_one (dyadicRatio_pos r).le
        (dyadicRatio_lt_one hr0 hr2)).mul_left _)
  have hdim_w : ∀ k : ℕ, (dim k : ℝ) ≤ w k ^ 2 := fun k ↦ by
    rw [dyadicRankWeight_sq]; exact_mod_cast hdim_le k
  obtain ⟨hΨ_term_lint, E_bad, hE_bad_meas, hμ_E_bad, hpt_bad⟩ :=
    exists_simultaneous_pointwise_null_set hr0 hσ_pos hw_pos hσ_le hsum_σw hφ_ae hP0_eq hb_orth
      hb_meas hb_ae hdim_w hD_eq hD_fn_le hP_err htele
  let S_sq : ℕ → D → ℝ := fun k x ↦ ∑ q : Fin (dim k), ‖b_fn k q x‖ ^ 2
  let D_fn : ℕ → F → D → 𝕜 := fun k h x ↦ ∑ q : Fin (dim k), ⟪b k q, D_op k h⟫_𝕜 * b_fn k q x
  have hS_meas : ∀ k : ℕ, Measurable (S_sq k) := fun k ↦
    Finset.measurable_sum Finset.univ fun q _ ↦ ((hb_meas k q).norm.pow_const 2)
  have hS_nn : ∀ (k : ℕ) (x : D), 0 ≤ S_sq k x := fun k x ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨L, hL_bound⟩ := exists_truncation_level hr0 hr2 hm
  let Idx : Type := Σ k : Fin L, Fin (dim k.val)
  let d₂ : ℕ := Fintype.card Idx
  let e : Idx ≃ Fin d₂ := Fintype.equivFin Idx
  let ψ_idx : Idx → Lp 𝕜 2 μ := fun p ↦ b p.1.val p.2
  have hψ_idx_orth : Orthonormal 𝕜 ψ_idx := by
    refine ⟨fun p ↦ (hb_orth p.1.val).1 p.2, ?_⟩
    rintro ⟨k₁, q₁⟩ ⟨k₂, q₂⟩ hne
    rcases eq_or_ne k₁ k₂ with rfl | hk
    · exact (hb_orth k₁.val).2 fun hq ↦ hne (congr_arg _ hq)
    · exact hb_cross (Fin.val_ne_of_ne hk) q₁ q₂
  let ψ : Fin d₂ → Lp 𝕜 2 μ := fun j ↦ ψ_idx (e.symm j)
  have hψ_orth : Orthonormal 𝕜 ψ := hψ_idx_orth.comp _ e.symm.injective
  let ψ_fn : Fin d₂ → D → 𝕜 := fun j ↦ b_fn (e.symm j).1.val (e.symm j).2
  let γ : Fin d₂ → ℝ := fun j ↦ dyadicGamma r (e.symm j).1.val
  let coeff : F → Fin d₂ → 𝕜 := fun f j ↦
    (((dyadicGamma r (e.symm j).1.val)⁻¹ : ℝ) : 𝕜) *
      ⟪b (e.symm j).1.val (e.symm j).2, D_op (e.symm j).1.val f⟫_𝕜
  have hγ_sum : ∑ j : Fin d₂, γ j ^ 2 ≤ (2 * m : ℝ) := by
    have hreidx : ∑ j : Fin d₂, γ j ^ 2 =
        ∑ k : Fin L, dyadicGamma r k.val ^ 2 * (dim k.val : ℝ) := by
      rw [← e.sum_comp, Fintype.sum_sigma]
      simp only [γ, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hreidx, Fin.sum_univ_eq_sum_range (fun k ↦ dyadicGamma r k ^ 2 * (dim k : ℝ)) L]
    exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (by exact_mod_cast hdim_le k) (sq_nonneg _)).trans (sum_dyadicGamma_sq_mul_le hr0 hr2 m L)
  let A_tail : ℝ := ∑' j : ℕ, σ (L + j) * w (L + j)
  have hsum_tail_σw : Summable (fun j : ℕ ↦ σ (L + j) * w (L + j)) :=
    hsum_σw.comp_injective (add_right_injective L)
  have hA_tail_nn : 0 ≤ A_tail :=
    tsum_nonneg fun j ↦ mul_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le
  have hA_tail_sq_le : A_tail ^ 2 ≤ dyadicDecompConst r * B_err ^ 2 := by
    have hq_pos : 0 < dyadicRatio r := dyadicRatio_pos r
    have hq_lt : dyadicRatio r < 1 := dyadicRatio_lt_one hr0 hr2
    have hterm_tail : ∀ j : ℕ, σ (L + j) * w (L + j) ≤
        (Real.sqrt 8 * B_err) * dyadicRatio r ^ j := fun j ↦
      calc σ (L + j) * w (L + j)
          ≤ (Real.sqrt 8 * B_err * Real.sqrt (m : ℝ)) * dyadicRatio r ^ (L + j) := hσw_le (L + j)
        _ = (Real.sqrt 8 * B_err * dyadicRatio r ^ j) *
              (Real.sqrt (m : ℝ) * dyadicRatio r ^ L) := by rw [pow_add]; ring
        _ ≤ (Real.sqrt 8 * B_err * dyadicRatio r ^ j) * 1 :=
            mul_le_mul_of_nonneg_left hL_bound (by positivity)
        _ = (Real.sqrt 8 * B_err) * dyadicRatio r ^ j := mul_one _
    have hA_le : A_tail ≤ (Real.sqrt 8 * B_err) * (1 - dyadicRatio r)⁻¹ :=
      (hsum_tail_σw.tsum_le_tsum hterm_tail
        ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _)).trans_eq <| by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
    calc A_tail ^ 2 ≤ ((Real.sqrt 8 * B_err) * (1 - dyadicRatio r)⁻¹) ^ 2 :=
          pow_le_pow_left₀ hA_tail_nn hA_le 2
      _ = dyadicDecompConst r * B_err ^ 2 := by
          rw [dyadicDecompConst, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow]; ring
  let Ψ_term : ℕ → D → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal ((σ k / w k) * S_sq k x)
  have hΨ_term_meas : ∀ k : ℕ, Measurable (Ψ_term k) := fun k ↦
    ((hS_meas k).const_mul (σ k / w k)).ennreal_ofReal
  let T_enn : D → ℝ≥0∞ := fun x ↦ ∑' j : ℕ, Ψ_term (L + j) x
  have hT_enn_meas : Measurable T_enn := measurable_tsum_ennreal fun j ↦ hΨ_term_meas (L + j)
  let η : D → ℝ := fun x ↦ A_tail * (T_enn x).toReal
  have hη_meas : Measurable η := hT_enn_meas.ennreal_toReal.const_mul A_tail
  have hη_nn : ∀ x : D, 0 ≤ η x := fun x ↦ mul_nonneg hA_tail_nn ENNReal.toReal_nonneg
  have hη_lint_le : ∫⁻ x : D, ENNReal.ofReal (η x) ∂μ ≤ ENNReal.ofReal (A_tail ^ 2) := by
    have hpt : ∀ x : D, ENNReal.ofReal (η x) ≤ ENNReal.ofReal A_tail * T_enn x := fun x ↦ by
      rw [ENNReal.ofReal_mul hA_tail_nn]; gcongr; exact ENNReal.ofReal_toReal_le
    calc ∫⁻ x : D, ENNReal.ofReal (η x) ∂μ
        ≤ ∫⁻ x : D, ENNReal.ofReal A_tail * T_enn x ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal A_tail * ∑' j : ℕ, ∫⁻ x : D, Ψ_term (L + j) x ∂μ := by
          rw [lintegral_const_mul _ hT_enn_meas,
            lintegral_tsum fun j ↦ (hΨ_term_meas (L + j)).aemeasurable]
      _ ≤ ENNReal.ofReal A_tail * ∑' j : ℕ, ENNReal.ofReal (σ (L + j) * w (L + j)) := by
          gcongr with j; exact hΨ_term_lint (L + j)
      _ = ENNReal.ofReal (A_tail ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le) hsum_tail_σw,
            ← ENNReal.ofReal_mul hA_tail_nn, sq]
  have hη_int : Integrable η μ := by
    refine ⟨hη_meas.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    have heq : (fun x : D ↦ ‖η x‖ₑ) = fun x : D ↦ ENNReal.ofReal (η x) := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (hη_nn x)]
    rw [HasFiniteIntegral, heq]; exact hη_lint_le.trans_lt ENNReal.ofReal_lt_top
  have hη_integral_le : ∫ x : D, η x ∂μ ≤ dyadicDecompConst r * B_err ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hη_nn)
      hη_meas.stronglyMeasurable.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hη_lint_le).trans
      ((ENNReal.toReal_ofReal (sq_nonneg A_tail)).trans_le hA_tail_sq_le)
  refine ⟨r₁, d₂, φ, φ_fn, ψ, ψ_fn, γ, η, E_bad, coeff, hr₁_le, hφ_orth, hφ_meas, hφ_ae,
    hψ_orth, fun j ↦ hb_meas _ _, fun j ↦ hb_ae _ _,
    fun j ↦ (dyadicGamma_pos hr0 hr2 _).le, fun j ↦ dyadicGamma_le_one hr0 _,
    hγ_sum, hη_meas, hη_nn, hη_int, hη_integral_le, hE_bad_meas, hμ_E_bad, ?_⟩
  intro f hf_norm
  have hf_coarse : ‖ι f - ∑ a : Fin r₁, ⟪φ a, ι f⟫_𝕜 • φ a‖ ≤ B_err := by
    rw [← hP0_eq f]
    calc ‖ι f - P 0 (ι f)‖ ≤ σ 0 * ‖f‖ := hP_err 0 f
      _ ≤ σ 0 * 1 := mul_le_mul_of_nonneg_left hf_norm (hσ_pos 0).le
      _ ≤ B_err * (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / r) := by rw [mul_one]; exact hσ_le 0
      _ = B_err := by simp
  have hf_coeff : ∑ j : Fin d₂, ‖coeff f j‖ ^ 2 ≤ dyadicDecompConst r * B_err ^ 2 := by
    have hreidx : ∑ j : Fin d₂, ‖coeff f j‖ ^ 2 =
        ∑ k ∈ Finset.range L, ‖D_op k f‖ ^ 2 / dyadicGamma r k ^ 2 := by
      rw [← e.sum_comp, Fintype.sum_sigma]
      have hinner_sq : ∀ k : Fin L,
          (∑ q : Fin (dim k.val), ‖coeff f (e ⟨k, q⟩)‖ ^ 2) =
            ‖D_op k.val f‖ ^ 2 / dyadicGamma r k.val ^ 2 := by
        intro k
        have hgk_pos : 0 < dyadicGamma r k.val := dyadicGamma_pos hr0 hr2 k.val
        have hq_term : ∀ q : Fin (dim k.val), ‖coeff f (e ⟨k, q⟩)‖ ^ 2 =
            (dyadicGamma r k.val ^ 2)⁻¹ * ‖⟪b k.val q, D_op k.val f⟫_𝕜‖ ^ 2 := fun q ↦ by
          dsimp only [coeff]
          rw [e.symm_apply_apply ⟨k, q⟩, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hgk_pos), mul_pow, inv_pow]
        simp_rw [hq_term, ← Finset.mul_sum, hb_parseval k.val f, div_eq_inv_mul]
      simp_rw [hinner_sq]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ ‖D_op k f‖ ^ 2 / dyadicGamma r k ^ 2) L
    rw [hreidx]
    have hDk_sq : ∀ k : ℕ, ‖D_op k f‖ ^ 2 ≤ B_err ^ 2 * ((2 : ℝ) ^ (-(k : ℝ) / r)) ^ 2 := fun k ↦
      (pow_le_pow_left₀ (norm_nonneg _) (((hD_norm k f).trans
        (mul_le_mul_of_nonneg_left hf_norm (hσ_pos k).le)).trans
          (by rw [mul_one]; exact hσ_le k)) 2).trans_eq (mul_pow _ _ 2)
    calc ∑ k ∈ Finset.range L, ‖D_op k f‖ ^ 2 / dyadicGamma r k ^ 2
        ≤ ∑ k ∈ Finset.range L,
            (B_err ^ 2 * ((2 : ℝ) ^ (-(k : ℝ) / r)) ^ 2) / dyadicGamma r k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hDk_sq k) (sq_nonneg _)
      _ = B_err ^ 2 *
            ∑ k ∈ Finset.range L, ((2 : ℝ) ^ (-(k : ℝ) / r)) ^ 2 / dyadicGamma r k ^ 2 := by
          simp_rw [mul_div_assoc, ← Finset.mul_sum]
      _ ≤ dyadicDecompConst r * B_err ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (sum_two_rpow_div_dyadicGamma_sq_le hr0 hr2 L)
            (sq_nonneg B_err)
  refine ⟨hf_coarse, hf_coeff, fun x hx_bad ↦ ?_⟩
  obtain ⟨hsum_v, hsum_σS, hsum_D, hpt_f⟩ := hpt_bad hx_bad
  have hhead_eq : ∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x) =
      ∑ k ∈ Finset.range L, D_fn k f x := by
    rw [← e.sum_comp, Fintype.sum_sigma]
    have hinner : ∀ (k : Fin L) (q : Fin (dim k.val)),
        coeff f (e ⟨k, q⟩) * (γ (e ⟨k, q⟩) • ψ_fn (e ⟨k, q⟩) x) =
          ⟪b k.val q, D_op k.val f⟫_𝕜 * b_fn k.val q x := by
      intro k q
      have hgk_ne : dyadicGamma r k.val ≠ 0 := (dyadicGamma_pos hr0 hr2 k.val).ne'
      dsimp only [coeff, γ, ψ_fn]
      rw [e.symm_apply_apply ⟨k, q⟩, RCLike.real_smul_eq_coe_mul]
      calc (((dyadicGamma r k.val)⁻¹ : ℝ) : 𝕜) * ⟪b k.val q, D_op k.val f⟫_𝕜 *
            ((dyadicGamma r k.val : 𝕜) * b_fn k.val q x)
          = ((((dyadicGamma r k.val)⁻¹ * dyadicGamma r k.val : ℝ) : 𝕜)) *
              (⟪b k.val q, D_op k.val f⟫_𝕜 * b_fn k.val q x) := by push_cast; ring
        _ = ⟪b k.val q, D_op k.val f⟫_𝕜 * b_fn k.val q x := by rw [inv_mul_cancel₀ hgk_ne]; simp
    simp_rw [hinner]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ D_fn k f x) L
  have hres_eq : FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x -
        (∑ a : Fin r₁, ⟪φ a, ι f⟫_𝕜 * φ_fn a x) =
      (∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)) + ∑' j : ℕ, D_fn (L + j) f x := by
    rw [hpt_f f, hhead_eq]
    have hsplit := (hsum_D f).sum_add_tsum_nat_add L
    have hshift : (∑' j : ℕ, D_fn (j + L) f x) = ∑' j : ℕ, D_fn (L + j) f x :=
      tsum_congr fun j ↦ by rw [add_comm]
    exact (hshift ▸ hsplit).symm
  have htail_sq : ‖∑' j : ℕ, D_fn (L + j) f x‖ ^ 2 ≤ η x := by
    have hsum_v_tail : Summable (fun j : ℕ ↦ (σ (L + j) / w (L + j)) * S_sq (L + j) x) :=
      hsum_v.comp_injective (add_right_injective L)
    have hsum_σS_tail : Summable (fun j : ℕ ↦ σ (L + j) * Real.sqrt (S_sq (L + j) x)) :=
      hsum_σS.comp_injective (add_right_injective L)
    have hsum_D_norm : Summable (fun j : ℕ ↦ ‖D_fn (L + j) f x‖) :=
      (hsum_D f).norm.comp_injective (add_right_injective L)
    have hnorm_tail : ‖∑' j : ℕ, D_fn (L + j) f x‖ ≤
        ∑' j : ℕ, σ (L + j) * Real.sqrt (S_sq (L + j) x) := by
      refine (norm_tsum_le_tsum_norm hsum_D_norm).trans
        (hsum_D_norm.tsum_le_tsum (fun j ↦ ?_) hsum_σS_tail)
      exact (hD_fn_le (L + j) f x).trans
        ((mul_le_mul_of_nonneg_left hf_norm
          (mul_nonneg (hσ_pos (L + j)).le (Real.sqrt_nonneg _))).trans_eq (mul_one _))
    have hT_toReal : (T_enn x).toReal =
        ∑' j : ℕ, (σ (L + j) / w (L + j)) * S_sq (L + j) x := by
      have h_ofReal : T_enn x =
          ENNReal.ofReal (∑' j : ℕ, (σ (L + j) / w (L + j)) * S_sq (L + j) x) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun j ↦ mul_nonneg (div_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le)
            (hS_nn (L + j) x)) hsum_v_tail).symm
      rw [h_ofReal, ENNReal.toReal_ofReal (tsum_nonneg fun j ↦
        mul_nonneg (div_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le) (hS_nn (L + j) x))]
    have hsqrt_tail : ∀ j : ℕ, σ (L + j) * Real.sqrt (S_sq (L + j) x) =
        Real.sqrt (σ (L + j) * w (L + j)) *
          Real.sqrt ((σ (L + j) / w (L + j)) * S_sq (L + j) x) := by
      intro j
      rw [← Real.sqrt_mul (mul_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le)]
      have hprod : (σ (L + j) * w (L + j)) * ((σ (L + j) / w (L + j)) * S_sq (L + j) x) =
          σ (L + j) ^ 2 * S_sq (L + j) x := by field_simp [(hw_pos (L + j)).ne']
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hσ_pos (L + j)).le]
    obtain ⟨_, hcs_tail⟩ := tsum_sqrt_mul_sqrt_sq_le
      (fun j ↦ mul_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le)
      (fun j ↦ mul_nonneg (div_nonneg (hσ_pos (L + j)).le (hw_pos (L + j)).le) (hS_nn (L + j) x))
      hsum_tail_σw hsum_v_tail
    calc ‖∑' j : ℕ, D_fn (L + j) f x‖ ^ 2
        ≤ (∑' j : ℕ, σ (L + j) * Real.sqrt (S_sq (L + j) x)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_tail 2
      _ ≤ A_tail * ∑' j : ℕ, (σ (L + j) / w (L + j)) * S_sq (L + j) x := by
          simpa only [← hsqrt_tail] using hcs_tail
      _ = η x := by rw [← hT_toReal]
  rw [hres_eq]
  set u_val : 𝕜 := ∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)
  set v_val : 𝕜 := ∑' j : ℕ, D_fn (L + j) f x
  have htri : ‖u_val + v_val‖ ≤ ‖u_val‖ + ‖v_val‖ := norm_add_le u_val v_val
  have hsq_add : ‖u_val + v_val‖ ^ 2 ≤ 2 * ‖u_val‖ ^ 2 + 2 * ‖v_val‖ ^ 2 := by
    have h1 : ‖u_val + v_val‖ ^ 2 ≤ (‖u_val‖ + ‖v_val‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u_val‖ - ‖v_val‖)]
  linarith

end MeasureTheory
