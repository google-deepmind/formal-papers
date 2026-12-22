module

public import PaperLib.Analysis.Sobolev.PeriodicProduct

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Subcritical Periodic Box Sobolev Product Estimates (`0 < s < d / 2`)

This module extends `PeriodicBox` (`PaperLib.Analysis.Sobolev.PeriodicProduct`) with the
subcritical bilinear Sobolev multiplication estimate on a `d`-dimensional rectangular box
`∏ j, [0, L j]`:

* For `0 < s < d / 2`, splitting Fourier convolutions
  `(u * v)_k = ∑' m, u.coeff (k - m) * v.coeff m` into the three frequency regimes where
  `⟨k⟩`, `⟨m⟩`, or `⟨k - m⟩` is smallest yields the continuous bilinear product
  `mulSubcritical hs0 hsd u v : PeriodicBoxSobolev L (2 * s - d / 2)` together with the explicit
  quadratic estimate `‖mulSubcritical hs0 hsd u v‖ ≤ subcriticalMulConst L s * ‖u‖ * ‖v‖`.

## Main declarations

* `PeriodicBox.subcriticalMulConst`: explicit positive product constant for `0 < s < d / 2`.
* `PeriodicBox.subcriticalMulConst_pos`: positivity of `subcriticalMulConst L s`.
* `PeriodicBox.mulSubcritical`: continuous bilinear product
  `PeriodicBoxSobolev L s → PeriodicBoxSobolev L s → PeriodicBoxSobolev L (2 * s - d / 2)`.
* `PeriodicBox.norm_mulSubcritical_le`: explicit bound
  `‖mulSubcritical hs0 hsd u v‖ ≤ subcriticalMulConst L s * ‖u‖ * ‖v‖`.
* `PeriodicBox.exists_norm_mulSubcritical_le`: existential bound
  `∃ C > 0, ∀ u v, ‖mulSubcritical hs0 hsd u v‖ ≤ C * ‖u‖ * ‖v‖`.

## References

* Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes
  and Navier-Stokes Systems*, arXiv:2111.04170 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

variable {d : ℕ}

/-- Explicit quadratic product constant for `mulSubcritical : Hˢ × Hˢ → H^{2s - d/2}`
(`0 < s < d / 2`). -/
def subcriticalMulConst (L : Fin d → ℝ) (s : ℝ) : ℝ :=
  let r := 2 * s - (d : ℝ) / 2
  let α := ((d : ℝ) / 2 - s) / 2
  let cw := max (minFreqScale L ^ r) (maxFreqScale L ^ r) *
    (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s))) ^ 2
  let cc := max ((1 / 2 : ℝ) ^ r) ((2 : ℝ) ^ r)
  (Real.sqrt (boxVol L))⁻¹ * cw *
    Real.sqrt (3 * (peetreBallConst d ((d : ℝ) - 2 * s) +
      2 * cc ^ 2 * peetreBallConst d (2 * s + 2 * α)))

theorem subcriticalMulConst_def (L : Fin d → ℝ) (s : ℝ) :
    subcriticalMulConst L s =
      let r := 2 * s - (d : ℝ) / 2
      let α := ((d : ℝ) / 2 - s) / 2
      let cw := max (minFreqScale L ^ r) (maxFreqScale L ^ r) *
        (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s))) ^ 2
      let cc := max ((1 / 2 : ℝ) ^ r) ((2 : ℝ) ^ r)
      (Real.sqrt (boxVol L))⁻¹ * cw *
        Real.sqrt (3 * (peetreBallConst d ((d : ℝ) - 2 * s) +
          2 * cc ^ 2 * peetreBallConst d (2 * s + 2 * α))) := by rfl

/-- `subcriticalMulConst L s` is strictly positive whenever `0 < s < d / 2`. -/
theorem subcriticalMulConst_pos (L : Fin d → ℝ) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ) / 2) :
    0 < subcriticalMulConst L s := by
  rw [subcriticalMulConst_def]
  have ha := minFreqScale_pos L
  have hcw : 0 < max (minFreqScale L ^ (2 * s - (d : ℝ) / 2))
      (maxFreqScale L ^ (2 * s - (d : ℝ) / 2)) *
      (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s))) ^ 2 :=
    mul_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos ha _))
      (sq_pos_of_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)))
  have hb1 := peetreBallConst_pos d (p := (d : ℝ) - 2 * s) (by linarith)
  have hb2 := peetreBallConst_pos d (p := 2 * s + 2 * (((d : ℝ) / 2 - s) / 2)) (by linarith)
  have hcc : 0 ≤ max ((1 / 2 : ℝ) ^ (2 * s - (d : ℝ) / 2)) ((2 : ℝ) ^ (2 * s - (d : ℝ) / 2)) :=
    le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  exact mul_pos (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (boxVol_pos L))) hcw)
    (Real.sqrt_pos.2 (by positivity))

private theorem peetreWeight_rpow_nonneg (k : Fin d → ℤ) (r : ℝ) : 0 ≤ peetreWeight k ^ r :=
  Real.rpow_nonneg (peetreWeight_nonneg k) r

private def subcritK1Lo (s : ℝ) (k m : Fin d → ℤ) : ℝ :=
  if peetreWeight k ≤ peetreWeight (k - m) then
    peetreWeight k ^ (s - (d : ℝ) / 2) * peetreWeight (k - m) ^ (-s)
  else 0

private def subcritK2Lo (s : ℝ) (k m : Fin d → ℤ) : ℝ :=
  if peetreWeight k ≤ peetreWeight m then peetreWeight k ^ s * peetreWeight m ^ (-s) else 0

private def subcritK1Hi (s : ℝ) (k m : Fin d → ℤ) : ℝ :=
  let α := ((d : ℝ) / 2 - s) / 2
  if peetreWeight m ≤ peetreWeight (k - m) then
    peetreWeight (k - m) ^ (s - (d : ℝ) / 2 + α) * peetreWeight m ^ (-s - α)
  else 0

private def subcritK2Hi (s : ℝ) (k m : Fin d → ℤ) : ℝ :=
  let α := ((d : ℝ) / 2 - s) / 2
  if peetreWeight m ≤ peetreWeight (k - m) then
    peetreWeight (k - m) ^ (-α) * peetreWeight m ^ α
  else 0

private theorem subcrit_col_lo {s : ℝ} (hs0 : 0 < s) (n : Fin d → ℤ) :
    (Summable fun k ↦ subcritK1Lo s k (k - n) ^ 2) ∧
      ∑' k, subcritK1Lo s k (k - n) ^ 2 ≤ peetreBallConst d ((d : ℝ) - 2 * s) := by
  have hsupp : ∀ k ∉ peetreBall d (peetreWeight n), subcritK1Lo s k (k - n) ^ 2 = 0 := by
    intro k hk
    rw [mem_peetreBall (peetreWeight_nonneg n)] at hk
    simp [subcritK1Lo, sub_sub_cancel, hk]
  refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans_le ?_⟩
  have hterm : ∑ k ∈ peetreBall d (peetreWeight n), subcritK1Lo s k (k - n) ^ 2 ≤
      (∑ k ∈ peetreBall d (peetreWeight n), peetreWeight k ^ (-((d : ℝ) - 2 * s))) *
        peetreWeight n ^ (-2 * s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mem_peetreBall (peetreWeight_nonneg n)] at hk
    simp only [subcritK1Lo, sub_sub_cancel, hk, ↓reduceIte, mul_pow]
    have h1 : (peetreWeight k ^ (s - (d : ℝ) / 2)) ^ 2 =
        peetreWeight k ^ (-((d : ℝ) - 2 * s)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (peetreWeight_nonneg k)]
      congr 1; ring
    have h2 : (peetreWeight n ^ (-s)) ^ 2 = peetreWeight n ^ (-2 * s) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (peetreWeight_nonneg n)]
      congr 1; ring
    rw [h1, h2]
  refine hterm.trans ?_
  calc
    (∑ k ∈ peetreBall d (peetreWeight n), peetreWeight k ^ (-((d : ℝ) - 2 * s))) *
        peetreWeight n ^ (-2 * s) ≤
        (peetreBallConst d ((d : ℝ) - 2 * s) *
          peetreWeight n ^ ((d : ℝ) - ((d : ℝ) - 2 * s))) * peetreWeight n ^ (-2 * s) :=
      mul_le_mul_of_nonneg_right
        (sum_peetreBall_rpow_neg_le (by linarith) (one_le_peetreWeight n))
        (peetreWeight_rpow_nonneg n _)
    _ = peetreBallConst d ((d : ℝ) - 2 * s) *
          (peetreWeight n ^ (2 * s) * peetreWeight n ^ (-2 * s)) := by
      rw [show (d : ℝ) - ((d : ℝ) - 2 * s) = 2 * s by ring]; ring
    _ = peetreBallConst d ((d : ℝ) - 2 * s) := by
      rw [← Real.rpow_add (peetreWeight_pos n), show 2 * s + -2 * s = 0 by ring,
        Real.rpow_zero, mul_one]

private theorem subcrit_col_hi {s : ℝ} (hsd : s < (d : ℝ) / 2) (n : Fin d → ℤ) :
    (Summable fun k ↦ subcritK1Hi s k (k - n) ^ 2) ∧
      ∑' k, subcritK1Hi s k (k - n) ^ 2 ≤
        peetreBallConst d (2 * s + 2 * (((d : ℝ) / 2 - s) / 2)) := by
  let α := ((d : ℝ) / 2 - s) / 2
  let p := 2 * s + 2 * α
  let B : Finset (Fin d → ℤ) :=
    (peetreBall d (peetreWeight n)).map ⟨fun m ↦ m + n, add_left_injective n⟩
  have hsupp : ∀ k ∉ B, subcritK1Hi s k (k - n) ^ 2 = 0 := by
    intro k hk
    have hnot : ¬(peetreWeight (k - n) ≤ peetreWeight n) := by
      intro hle
      refine hk (Finset.mem_map.2 ⟨k - n, ?_, sub_add_cancel k n⟩)
      exact (mem_peetreBall (peetreWeight_nonneg n)).2 hle
    simp [subcritK1Hi, sub_sub_cancel, hnot]
  refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans_le ?_⟩
  rw [Finset.sum_map]
  have hterm :
      ∑ m ∈ peetreBall d (peetreWeight n), subcritK1Hi s (m + n) (m + n - n) ^ 2 ≤
        peetreWeight n ^ (2 * s - (d : ℝ) + 2 * α) *
          ∑ m ∈ peetreBall d (peetreWeight n), peetreWeight m ^ (-p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [mem_peetreBall (peetreWeight_nonneg n)] at hm
    simp only [subcritK1Hi, add_sub_cancel_right, add_sub_cancel_left, hm, ↓reduceIte, mul_pow]
    have h1 : (peetreWeight n ^ (s - (d : ℝ) / 2 + α)) ^ 2 =
        peetreWeight n ^ (2 * s - (d : ℝ) + 2 * α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (peetreWeight_nonneg n)]
      congr 1; ring
    have h2 : (peetreWeight m ^ (-s - α)) ^ 2 = peetreWeight m ^ (-p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (peetreWeight_nonneg m)]
      congr 1; dsimp only [p]; ring
    rw [h1, h2]
  refine hterm.trans ?_
  calc
    peetreWeight n ^ (2 * s - (d : ℝ) + 2 * α) *
        ∑ m ∈ peetreBall d (peetreWeight n), peetreWeight m ^ (-p) ≤
        peetreWeight n ^ (2 * s - (d : ℝ) + 2 * α) *
          (peetreBallConst d p * peetreWeight n ^ ((d : ℝ) - p)) :=
      mul_le_mul_of_nonneg_left
        (sum_peetreBall_rpow_neg_le (by dsimp only [p, α]; linarith) (one_le_peetreWeight n))
        (peetreWeight_rpow_nonneg n _)
    _ = peetreBallConst d p *
          (peetreWeight n ^ (2 * s - (d : ℝ) + 2 * α) * peetreWeight n ^ ((d : ℝ) - p)) := by ring
    _ = peetreBallConst d p := by
      rw [← Real.rpow_add (peetreWeight_pos n)]
      have hexp : 2 * s - (d : ℝ) + 2 * α + ((d : ℝ) - p) = 0 := by dsimp only [p]; ring
      rw [hexp, Real.rpow_zero, mul_one]

private theorem peetreWeight_subcritical_bound (s : ℝ) (k m : Fin d → ℤ) :
    peetreWeight k ^ (2 * s - (d : ℝ) / 2) * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) ≤
      subcritK1Lo s k m * subcritK2Lo s k m +
        max ((1 / 2 : ℝ) ^ (2 * s - (d : ℝ) / 2)) ((2 : ℝ) ^ (2 * s - (d : ℝ) / 2)) *
          (subcritK1Hi s k m * subcritK2Hi s k m) +
        max ((1 / 2 : ℝ) ^ (2 * s - (d : ℝ) / 2)) ((2 : ℝ) ^ (2 * s - (d : ℝ) / 2)) *
          (subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m)) := by
  let r := 2 * s - (d : ℝ) / 2
  let α := ((d : ℝ) / 2 - s) / 2
  let cc := max ((1 / 2 : ℝ) ^ r) ((2 : ℝ) ^ r)
  have hnonneg : ∀ k' m' : Fin d → ℤ,
      0 ≤ subcritK1Lo s k' m' * subcritK2Lo s k' m' ∧
        0 ≤ cc * (subcritK1Hi s k' m' * subcritK2Hi s k' m') := by
    intro k' m'
    refine ⟨mul_nonneg ?_ ?_, mul_nonneg (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg ?_ ?_)⟩
    · simp only [subcritK1Lo]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl
    · simp only [subcritK2Lo]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl
    · simp only [subcritK1Hi]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl
    · simp only [subcritK2Hi]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl
  rcases le_total (peetreWeight k) (peetreWeight (k - m)) with hky | hyk
  · rcases le_total (peetreWeight k) (peetreWeight m) with hkz | hzk
    · have h1 : peetreWeight k ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
          subcritK1Lo s k m * subcritK2Lo s k m := by
        simp only [subcritK1Lo, subcritK2Lo, hky, hkz, ↓reduceIte]
        have hr : peetreWeight k ^ r =
            peetreWeight k ^ (s - (d : ℝ) / 2) * peetreWeight k ^ s := by
          rw [← Real.rpow_add (peetreWeight_pos k)]; congr 1; ring
        rw [hr]; ring
      linarith [(hnonneg k m).2, (hnonneg k (k - m)).2]
    · have hyz : peetreWeight m ≤ peetreWeight (k - m) := hzk.trans hky
      have hlo : (1 / 2 : ℝ) * peetreWeight (k - m) ≤ peetreWeight k := by
        have hsub := peetreWeight_sub_le_add k m
        linarith
      have hhi : peetreWeight k ≤ 2 * peetreWeight (k - m) := by
        have hadd := peetreWeight_add_le_add (k - m) m
        have hkm : (k - m) + m = k := by abel
        rw [hkm] at hadd
        linarith
      have hcmp := (rpow_comparable (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 2) (peetreWeight_pos (k - m)) hlo hhi r).2
      have h2 : peetreWeight (k - m) ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
          subcritK1Hi s k m * subcritK2Hi s k m := by
        simp only [subcritK1Hi, subcritK2Hi, hyz, ↓reduceIte]
        have ha : peetreWeight (k - m) ^ r * peetreWeight (k - m) ^ (-s) =
            peetreWeight (k - m) ^ (s - (d : ℝ) / 2 + α) * peetreWeight (k - m) ^ (-α) := by
          rw [← Real.rpow_add (peetreWeight_pos (k - m)),
            ← Real.rpow_add (peetreWeight_pos (k - m))]
          congr 1; dsimp only [r, α]; ring
        have hb : peetreWeight m ^ (-s) = peetreWeight m ^ (-s - α) * peetreWeight m ^ α := by
          rw [← Real.rpow_add (peetreWeight_pos m)]; congr 1; ring
        rw [ha, hb]; ring
      calc
        peetreWeight k ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
            peetreWeight k ^ r * (peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) := by ring
        _ ≤ (cc * peetreWeight (k - m) ^ r) *
              (peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) :=
            mul_le_mul_of_nonneg_right hcmp
              (mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _))
        _ = cc * (subcritK1Hi s k m * subcritK2Hi s k m) := by rw [← h2]; ring
        _ ≤ _ := by linarith [(hnonneg k m).1, (hnonneg k (k - m)).2]
  · rcases le_total (peetreWeight (k - m)) (peetreWeight m) with hyz | hzy
    · have hlo : (1 / 2 : ℝ) * peetreWeight m ≤ peetreWeight k := by
        have hsub := peetreWeight_sub_le_add k (k - m)
        have hkm : k - (k - m) = m := by abel
        rw [hkm] at hsub
        linarith
      have hhi : peetreWeight k ≤ 2 * peetreWeight m := by
        have hadd := peetreWeight_add_le_add (k - m) m
        have hkm : (k - m) + m = k := by abel
        rw [hkm] at hadd
        linarith
      have hcmp := (rpow_comparable (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 2) (peetreWeight_pos m) hlo hhi r).2
      have h3 : peetreWeight m ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
          subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) := by
        simp only [subcritK1Hi, subcritK2Hi, sub_sub_cancel, hyz, ↓reduceIte]
        have ha : peetreWeight m ^ r * peetreWeight m ^ (-s) =
            peetreWeight m ^ (s - (d : ℝ) / 2 + α) * peetreWeight m ^ (-α) := by
          rw [← Real.rpow_add (peetreWeight_pos m), ← Real.rpow_add (peetreWeight_pos m)]
          congr 1; dsimp only [r, α]; ring
        have hb : peetreWeight (k - m) ^ (-s) =
            peetreWeight (k - m) ^ (-s - α) * peetreWeight (k - m) ^ α := by
          rw [← Real.rpow_add (peetreWeight_pos (k - m))]; congr 1; ring
        calc
          peetreWeight m ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
              (peetreWeight m ^ r * peetreWeight m ^ (-s)) * peetreWeight (k - m) ^ (-s) := by ring
          _ = _ := by rw [ha, hb]; ring
      calc
        peetreWeight k ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
            peetreWeight k ^ r * (peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) := by ring
        _ ≤ (cc * peetreWeight m ^ r) *
              (peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) :=
            mul_le_mul_of_nonneg_right hcmp
              (mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _))
        _ = cc * (subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m)) := by rw [← h3]; ring
        _ ≤ _ := by linarith [(hnonneg k m).1, (hnonneg k m).2]
    · have hlo : (1 / 2 : ℝ) * peetreWeight (k - m) ≤ peetreWeight k := by
        linarith [peetreWeight_nonneg (k - m)]
      have hhi : peetreWeight k ≤ 2 * peetreWeight (k - m) := by
        have hadd := peetreWeight_add_le_add (k - m) m
        have hkm : (k - m) + m = k := by abel
        rw [hkm] at hadd
        linarith
      have hcmp := (rpow_comparable (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 2) (peetreWeight_pos (k - m)) hlo hhi r).2
      have h2 : peetreWeight (k - m) ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
          subcritK1Hi s k m * subcritK2Hi s k m := by
        simp only [subcritK1Hi, subcritK2Hi, hzy, ↓reduceIte]
        have ha : peetreWeight (k - m) ^ r * peetreWeight (k - m) ^ (-s) =
            peetreWeight (k - m) ^ (s - (d : ℝ) / 2 + α) * peetreWeight (k - m) ^ (-α) := by
          rw [← Real.rpow_add (peetreWeight_pos (k - m)),
            ← Real.rpow_add (peetreWeight_pos (k - m))]
          congr 1; dsimp only [r, α]; ring
        have hb : peetreWeight m ^ (-s) = peetreWeight m ^ (-s - α) * peetreWeight m ^ α := by
          rw [← Real.rpow_add (peetreWeight_pos m)]; congr 1; ring
        rw [ha, hb]; ring
      calc
        peetreWeight k ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s) =
            peetreWeight k ^ r * (peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) := by ring
        _ ≤ (cc * peetreWeight (k - m) ^ r) *
              (peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) :=
            mul_le_mul_of_nonneg_right hcmp
              (mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _))
        _ = cc * (subcritK1Hi s k m * subcritK2Hi s k m) := by rw [← h2]; ring
        _ ≤ _ := by linarith [(hnonneg k m).1, (hnonneg k (k - m)).2]

private theorem summable_conv_of_nonneg {L : Fin d → ℝ} {s : ℝ} (hs0 : 0 ≤ s)
    (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff (k - m) * v.coeff m := by
  have hsq (w : PeriodicBoxSobolev L s) : Summable fun n ↦ ‖w.coeff n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ by
        have h1 : ‖w.coeff n‖ ≤ weightedCoeff L s w n := by
          rw [weightedCoeff_apply]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_sobolevWeight L hs0 n)
        nlinarith [norm_nonneg (w.coeff n)])
      (summable_weightedCoeff_sq w)
  refine Summable.of_norm_bounded
    ((((Equiv.subLeft k).summable_iff.2 (hsq u)).add (hsq v)).mul_right ((2 : ℝ)⁻¹)) fun m ↦ ?_
  rw [norm_mul]
  simp only [Function.comp_def, Equiv.subLeft_apply]
  linarith [two_mul_le_add_sq ‖u.coeff (k - m)‖ ‖v.coeff m‖]

private theorem tsum_sq_conv_subcritical_le {L : Fin d → ℝ} {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ) / 2) (u v : PeriodicBoxSobolev L s) :
    Summable (fun k ↦ (normWeight L (2 * s - (d : ℝ) / 2) k *
        ‖∑' m, u.coeff (k - m) * v.coeff m‖) ^ 2) ∧
      ∑' k, (normWeight L (2 * s - (d : ℝ) / 2) k *
          ‖∑' m, u.coeff (k - m) * v.coeff m‖) ^ 2 ≤
        (subcriticalMulConst L s * ‖u‖ * ‖v‖) ^ 2 := by
  let r := 2 * s - (d : ℝ) / 2
  let α := ((d : ℝ) / 2 - s) / 2
  let cw := max (minFreqScale L ^ r) (maxFreqScale L ^ r) *
    (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s))) ^ 2
  let cc := max ((1 / 2 : ℝ) ^ r) ((2 : ℝ) ^ r)
  have hcc_nn : 0 ≤ cc := le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  have hcw_nn : 0 ≤ cw :=
    mul_nonneg (le_max_of_le_left (Real.rpow_nonneg (minFreqScale_pos L).le _)) (sq_nonneg _)
  have hk2_lo : ∀ k m : Fin d → ℤ, 0 ≤ subcritK2Lo s k m ∧ subcritK2Lo s k m ≤ 1 := by
    intro k m; simp only [subcritK2Lo]; split_ifs with h
    · refine ⟨mul_nonneg (peetreWeight_rpow_nonneg k s) (peetreWeight_rpow_nonneg m (-s)), ?_⟩
      calc
        peetreWeight k ^ s * peetreWeight m ^ (-s) ≤
            peetreWeight m ^ s * peetreWeight m ^ (-s) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (peetreWeight_nonneg k) h hs0.le)
            (peetreWeight_rpow_nonneg m (-s))
        _ = 1 := by rw [← Real.rpow_add (peetreWeight_pos m), add_neg_cancel, Real.rpow_zero]
    · exact ⟨le_rfl, zero_le_one⟩
  have hk2_hi : ∀ k m : Fin d → ℤ, 0 ≤ subcritK2Hi s k m ∧ subcritK2Hi s k m ≤ 1 := by
    intro k m; simp only [subcritK2Hi]; split_ifs with h
    · refine ⟨mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _), ?_⟩
      calc
        peetreWeight (k - m) ^ (-(((d : ℝ) / 2 - s) / 2)) *
            peetreWeight m ^ (((d : ℝ) / 2 - s) / 2) ≤
            peetreWeight (k - m) ^ (-(((d : ℝ) / 2 - s) / 2)) *
              peetreWeight (k - m) ^ (((d : ℝ) / 2 - s) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (peetreWeight_nonneg m) h (by linarith))
            (peetreWeight_rpow_nonneg (k - m) _)
        _ = 1 := by
          rw [← Real.rpow_add (peetreWeight_pos (k - m)), neg_add_cancel, Real.rpow_zero]
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨hin1, hout1, hb1⟩ := tsum_sq_kernel_split_le
    (fun k m ↦ by
      simp only [subcritK1Lo]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl)
    (fun k m ↦ (hk2_lo k m).1) (fun k m ↦ (hk2_lo k m).2)
    (peetreBallConst_pos d (p := (d : ℝ) - 2 * s) (by linarith)).le
    (fun n ↦ (subcrit_col_lo hs0 n).1) (fun n ↦ (subcrit_col_lo hs0 n).2)
    (weightedCoeff_nonneg L s u) (weightedCoeff_nonneg L s v)
    (summable_weightedCoeff_sq u) (summable_weightedCoeff_sq v)
  obtain ⟨hin2, hout2, hb2⟩ := tsum_sq_kernel_split_le
    (fun k m ↦ by
      simp only [subcritK1Hi]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl)
    (fun k m ↦ (hk2_hi k m).1) (fun k m ↦ (hk2_hi k m).2)
    (peetreBallConst_pos d (p := 2 * s + 2 * α) (by dsimp only [α]; linarith)).le
    (fun n ↦ (subcrit_col_hi hsd n).1) (fun n ↦ (subcrit_col_hi hsd n).2)
    (weightedCoeff_nonneg L s u) (weightedCoeff_nonneg L s v)
    (summable_weightedCoeff_sq u) (summable_weightedCoeff_sq v)
  obtain ⟨hin3, hout3, hb3⟩ := tsum_sq_kernel_split_le
    (fun k m ↦ by
      simp only [subcritK1Hi]; split_ifs
      · exact mul_nonneg (peetreWeight_rpow_nonneg _ _) (peetreWeight_rpow_nonneg _ _)
      · exact le_rfl)
    (fun k m ↦ (hk2_hi k m).1) (fun k m ↦ (hk2_hi k m).2)
    (peetreBallConst_pos d (p := 2 * s + 2 * α) (by dsimp only [α]; linarith)).le
    (fun n ↦ (subcrit_col_hi hsd n).1) (fun n ↦ (subcrit_col_hi hsd n).2)
    (weightedCoeff_nonneg L s v) (weightedCoeff_nonneg L s u)
    (summable_weightedCoeff_sq v) (summable_weightedCoeff_sq u)
  have hswap_eq (k : Fin d → ℤ) :
      (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
          weightedCoeff L s u (k - m) * weightedCoeff L s v m) =
        ∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
          weightedCoeff L s v (k - m) * weightedCoeff L s u m := by
    have h1 := (Equiv.tsum_eq (Equiv.subLeft k) (fun m ↦
      subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
        weightedCoeff L s u (k - m) * weightedCoeff L s v m)).symm
    simp only [Equiv.subLeft_apply, sub_sub_cancel] at h1
    refine h1.trans (tsum_congr fun m ↦ ?_)
    ring
  have hout3' : Summable fun k ↦
      (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
        weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 :=
    hout3.congr fun k ↦ by rw [hswap_eq k]
  have hpt (k : Fin d → ℤ) :
      (normWeight L r k * ‖∑' m, u.coeff (k - m) * v.coeff m‖) ^ 2 ≤
        boxVol L * cw ^ 2 * 3 *
          ((∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
            cc ^ 2 * (∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
            cc ^ 2 * (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2) := by
    have hin3_k : Summable fun m ↦ subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
        weightedCoeff L s u (k - m) * weightedCoeff L s v m := by
      refine ((Equiv.subLeft k).summable_iff (f := fun m ↦
        subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
          weightedCoeff L s u (k - m) * weightedCoeff L s v m)).1 ?_
      simp only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel]
      exact (hin3 k).congr fun m ↦ by ring
    have htri : normWeight L r k * ‖∑' m, u.coeff (k - m) * v.coeff m‖ ≤
        Real.sqrt (boxVol L) * cw *
          ((∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) +
            cc * (∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) +
            cc * (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m)) := by
      have h1 : ‖∑' m, u.coeff (k - m) * v.coeff m‖ ≤ ∑' m, ‖u.coeff (k - m)‖ * ‖v.coeff m‖ := by
        simpa only [norm_mul] using
          norm_tsum_le_tsum_norm (summable_conv_of_nonneg hs0.le u v k).norm
      have hsum_lhs : Summable fun m ↦ normWeight L r k * (‖u.coeff (k - m)‖ * ‖v.coeff m‖) := by
        simpa only [norm_mul] using
          (summable_conv_of_nonneg hs0.le u v k).norm.mul_left (normWeight L r k)
      have h2 : ∑' m, normWeight L r k * (‖u.coeff (k - m)‖ * ‖v.coeff m‖) ≤
          ∑' m, Real.sqrt (boxVol L) * cw *
            (subcritK1Lo s k m * subcritK2Lo s k m *
                weightedCoeff L s u (k - m) * weightedCoeff L s v m +
              cc * (subcritK1Hi s k m * subcritK2Hi s k m *
                weightedCoeff L s u (k - m) * weightedCoeff L s v m) +
              cc * (subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
                weightedCoeff L s u (k - m) * weightedCoeff L s v m)) := by
        refine hsum_lhs.tsum_le_tsum (fun m ↦ ?_)
          (((hin1 k).add ((hin2 k).mul_left cc)).add (hin3_k.mul_left cc) |>.mul_left _)
        have hinv (n : Fin d → ℤ) : sobolevWeight L (-s) n * sobolevWeight L s n = 1 := by
          rw [← sobolevWeight_add, neg_add_cancel, sobolevWeight_zero_left]
        have hw_prod : sobolevWeight L r k * sobolevWeight L (-s) (k - m) * sobolevWeight L (-s) m ≤
            cw * (peetreWeight k ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) := by
          have h1 := (sobolevWeight_rpow_peetreWeight_bounds L r k).2
          have h2 := (sobolevWeight_rpow_peetreWeight_bounds L (-s) (k - m)).2
          have h3 := (sobolevWeight_rpow_peetreWeight_bounds L (-s) m).2
          have hnn1 : 0 ≤ (max (minFreqScale L ^ r) (maxFreqScale L ^ r) * peetreWeight k ^ r) *
              (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s)) *
                peetreWeight (k - m) ^ (-s)) :=
            mul_nonneg
              (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg (minFreqScale_pos L).le _))
                (peetreWeight_rpow_nonneg k r))
              (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg (minFreqScale_pos L).le _))
                (peetreWeight_rpow_nonneg (k - m) (-s)))
          calc
            sobolevWeight L r k * sobolevWeight L (-s) (k - m) * sobolevWeight L (-s) m ≤
                (max (minFreqScale L ^ r) (maxFreqScale L ^ r) * peetreWeight k ^ r) *
                  (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s)) *
                    peetreWeight (k - m) ^ (-s)) *
                  (max (minFreqScale L ^ (-s)) (maxFreqScale L ^ (-s)) *
                    peetreWeight m ^ (-s)) :=
              mul_le_mul
                (mul_le_mul h1 h2 (sobolevWeight_nonneg L (-s) _)
                  (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg (minFreqScale_pos L).le _))
                    (peetreWeight_rpow_nonneg k r)))
                h3 (sobolevWeight_nonneg L (-s) _) hnn1
            _ = cw * (peetreWeight k ^ r * peetreWeight (k - m) ^ (-s) * peetreWeight m ^ (-s)) :=
              by dsimp only [cw]; ring
        have hp_le := peetreWeight_subcritical_bound s k m
        simp only [normWeight_def, weightedCoeff_apply]
        calc
          Real.sqrt (boxVol L) * sobolevWeight L r k * (‖u.coeff (k - m)‖ * ‖v.coeff m‖) =
              Real.sqrt (boxVol L) *
                (sobolevWeight L r k * sobolevWeight L (-s) (k - m) * sobolevWeight L (-s) m) *
                ((sobolevWeight L s (k - m) * ‖u.coeff (k - m)‖) *
                  (sobolevWeight L s m * ‖v.coeff m‖)) := by
            calc
              _ = Real.sqrt (boxVol L) * sobolevWeight L r k *
                    ((sobolevWeight L (-s) (k - m) * sobolevWeight L s (k - m)) *
                      (sobolevWeight L (-s) m * sobolevWeight L s m)) *
                    (‖u.coeff (k - m)‖ * ‖v.coeff m‖) := by rw [hinv (k - m), hinv m]; ring
              _ = _ := by ring
          _ ≤ Real.sqrt (boxVol L) *
                (cw * (subcritK1Lo s k m * subcritK2Lo s k m +
                  cc * (subcritK1Hi s k m * subcritK2Hi s k m) +
                  cc * (subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m)))) *
                ((sobolevWeight L s (k - m) * ‖u.coeff (k - m)‖) *
                  (sobolevWeight L s m * ‖v.coeff m‖)) := by
            have hbound_k :
                sobolevWeight L r k * sobolevWeight L (-s) (k - m) * sobolevWeight L (-s) m ≤
                  cw * (subcritK1Lo s k m * subcritK2Lo s k m +
                    cc * (subcritK1Hi s k m * subcritK2Hi s k m) +
                    cc * (subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m))) :=
              hw_prod.trans (mul_le_mul_of_nonneg_left hp_le hcw_nn)
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbound_k (Real.sqrt_nonneg _))
              (mul_nonneg (mul_nonneg (sobolevWeight_nonneg L s _) (norm_nonneg _))
                (mul_nonneg (sobolevWeight_nonneg L s _) (norm_nonneg _)))
          _ = _ := by ring
      calc
        normWeight L r k * ‖∑' m, u.coeff (k - m) * v.coeff m‖ ≤
            normWeight L r k * ∑' m, ‖u.coeff (k - m)‖ * ‖v.coeff m‖ :=
          mul_le_mul_of_nonneg_left h1 (normWeight_nonneg L r k)
        _ = ∑' m, normWeight L r k * (‖u.coeff (k - m)‖ * ‖v.coeff m‖) := tsum_mul_left.symm
        _ ≤ _ := h2
        _ = _ := by
          rw [tsum_mul_left, ((hin1 k).add ((hin2 k).mul_left cc)).tsum_add (hin3_k.mul_left cc),
            (hin1 k).tsum_add ((hin2 k).mul_left cc), tsum_mul_left, tsum_mul_left]
    have hsq := pow_le_pow_left₀
      (mul_nonneg (normWeight_nonneg L r k) (norm_nonneg _)) htri 2
    refine hsq.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (boxVol_pos L).le, _root_.mul_assoc (boxVol L * cw ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (boxVol_pos L).le (sq_nonneg cw))
    have h3 :
        (∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
            weightedCoeff L s u (k - m) * weightedCoeff L s v m +
          cc * ∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
            weightedCoeff L s u (k - m) * weightedCoeff L s v m +
          cc * ∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
            weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 ≤
          3 * ((∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
            cc ^ 2 * (∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
            cc ^ 2 * (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2) := by
      set A := ∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
        weightedCoeff L s u (k - m) * weightedCoeff L s v m
      set B := ∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
        weightedCoeff L s u (k - m) * weightedCoeff L s v m
      set C := ∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
        weightedCoeff L s u (k - m) * weightedCoeff L s v m
      nlinarith [sq_nonneg (A - cc * B), sq_nonneg (cc * B - cc * C), sq_nonneg (cc * C - A)]
    exact h3
  have hrhs_sum : Summable fun k ↦ boxVol L * cw ^ 2 * 3 *
      ((∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
          weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
        cc ^ 2 * (∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
          weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
        cc ^ 2 * (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
          weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2) :=
    ((hout1.add (hout2.mul_left _)).add (hout3'.mul_left _)).mul_left _
  have hmain_sum : Summable fun k ↦
      (normWeight L r k * ‖∑' m, u.coeff (k - m) * v.coeff m‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hrhs_sum
  refine ⟨hmain_sum, ?_⟩
  have hb3' :
      ∑' k, (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
          weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 ≤
        peetreBallConst d (2 * s + 2 * α) *
          (∑' n, weightedCoeff L s v n ^ 2) * (∑' m, weightedCoeff L s u m ^ 2) := by
    simpa only [hswap_eq] using hb3
  calc
    ∑' k, (normWeight L r k * ‖∑' m, u.coeff (k - m) * v.coeff m‖) ^ 2 ≤
        ∑' k, boxVol L * cw ^ 2 * 3 *
          ((∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
            cc ^ 2 * (∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2 +
            cc ^ 2 * (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2) :=
      hmain_sum.tsum_le_tsum hpt hrhs_sum
    _ = boxVol L * cw ^ 2 * 3 *
          ((∑' k, (∑' m, subcritK1Lo s k m * subcritK2Lo s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2) +
            cc ^ 2 * (∑' k, (∑' m, subcritK1Hi s k m * subcritK2Hi s k m *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2) +
            cc ^ 2 * (∑' k, (∑' m, subcritK1Hi s k (k - m) * subcritK2Hi s k (k - m) *
              weightedCoeff L s u (k - m) * weightedCoeff L s v m) ^ 2)) := by
      rw [tsum_mul_left, ((hout1.add (hout2.mul_left _)).tsum_add (hout3'.mul_left _)),
        (hout1.tsum_add (hout2.mul_left _)), tsum_mul_left, tsum_mul_left]
    _ ≤ boxVol L * cw ^ 2 * 3 *
          (peetreBallConst d ((d : ℝ) - 2 * s) *
              (∑' n, weightedCoeff L s u n ^ 2) * (∑' m, weightedCoeff L s v m ^ 2) +
            cc ^ 2 * (peetreBallConst d (2 * s + 2 * α) *
              (∑' n, weightedCoeff L s u n ^ 2) * (∑' m, weightedCoeff L s v m ^ 2)) +
            cc ^ 2 * (peetreBallConst d (2 * s + 2 * α) *
              (∑' n, weightedCoeff L s v n ^ 2) * (∑' m, weightedCoeff L s u m ^ 2))) := by
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg cw)) (by norm_num))
      gcongr
    _ = (subcriticalMulConst L s * ‖u‖ * ‖v‖) ^ 2 := by
      rw [tsum_weightedCoeff_sq u, tsum_weightedCoeff_sq v, subcriticalMulConst_def]
      dsimp only [r, α, cw, cc]
      simp only [mul_pow, inv_pow]
      rw [Real.sq_sqrt (boxVol_pos L).le,
        Real.sq_sqrt (by
          have hb1 := peetreBallConst_pos d (p := (d : ℝ) - 2 * s) (by linarith)
          have hb2 := peetreBallConst_pos d (p := 2 * s + 2 * α) (by dsimp only [α]; linarith)
          positivity)]
      field_simp [(boxVol_pos L).ne']
      ring

/-- Subcritical bilinear Sobolev product `Hˢ × Hˢ → H^{2s - d/2}` for `0 < s < d / 2`. -/
def mulSubcritical {L : Fin d → ℝ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ) / 2)
    (u v : PeriodicBoxSobolev L s) : PeriodicBoxSobolev L (2 * s - (d : ℝ) / 2) where
  coeff k := ∑' m : Fin d → ℤ, u.coeff (k - m) * v.coeff m
  memℓp := tsum_sq_normWeight_of_summable (tsum_sq_conv_subcritical_le hs0 hsd u v).1

theorem mulSubcritical_def {L : Fin d → ℝ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ) / 2)
    (u v : PeriodicBoxSobolev L s) :
    (mulSubcritical hs0 hsd u v).coeff =
      fun k ↦ ∑' m : Fin d → ℤ, u.coeff (k - m) * v.coeff m := by rfl

@[simp] theorem mulSubcritical_coeff {L : Fin d → ℝ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ) / 2)
    (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (mulSubcritical hs0 hsd u v).coeff k = ∑' m : Fin d → ℤ, u.coeff (k - m) * v.coeff m := by rfl

/-- Explicit quadratic bound `‖mulSubcritical hs0 hsd u v‖ ≤ subcriticalMulConst L s * ‖u‖ * ‖v‖`
for `0 < s < d / 2`. -/
theorem norm_mulSubcritical_le {L : Fin d → ℝ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ) / 2)
    (u v : PeriodicBoxSobolev L s) :
    ‖mulSubcritical hs0 hsd u v‖ ≤ subcriticalMulConst L s * ‖u‖ * ‖v‖ :=
  norm_of_coeff_sq_le _
    (mul_nonneg (mul_nonneg (subcriticalMulConst_pos L hs0 hsd).le (norm_nonneg u)) (norm_nonneg v))
    (tsum_sq_conv_subcritical_le hs0 hsd u v).2

/-- Existential quadratic bound for `mulSubcritical` (`0 < s < d / 2`). -/
theorem exists_norm_mulSubcritical_le (L : Fin d → ℝ) {s : ℝ} (hs0 : 0 < s)
    (hsd : s < (d : ℝ) / 2) :
    ∃ C > 0, ∀ u v : PeriodicBoxSobolev L s, ‖mulSubcritical hs0 hsd u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨subcriticalMulConst L s, subcriticalMulConst_pos L hs0 hsd,
    fun u v ↦ norm_mulSubcritical_le hs0 hsd u v⟩

end PeriodicBox
