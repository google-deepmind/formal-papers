module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The `7 / 3` Exponent Step of the Arbitrary-Field Isosceles Bound

Real-number bookkeeping for the last step of the arbitrary-field part of
Murphy–Petridis–Pham–Rudnev–Stevens, *On the pinned distances problem in positive
characteristic*, J. Lond. Math. Soc. **105** (2022), 469–499. Write `n` for the number of points,
`T` for the number of non-isotropic isosceles triples and `M ≤ n ^ (2 / 3)` for the largest number
of points on a line or circle. Combining the Cauchy–Schwarz reduction `T ^ 2 ≤ 3 n ^ 2 B` with
the bisector energy bound `B ≤ c (M n ^ 2 + n ^ (3 / 2) (T + 3 n ^ 2) ^ (1 / 2))` gives
`T ^ 3 ≤ 100 c ^ 2 n ^ 7`, that is `T ≪ n ^ (7 / 3)`.

The statements are kept free of real powers until the last lemma.

## Main declarations

- `PlanarDistance.isosceles_cube_le_of_energy_bound`: `T ^ 3 ≤ 100 c ^ 2 n ^ 7`.
- `PlanarDistance.le_mul_rpow_seven_thirds_of_cube_le`: `T ^ 3 ≤ K n ^ 7` gives
  `T ≤ K ^ (1 / 3) n ^ (7 / 3)`.
-/

@[expose] public section

namespace PlanarDistance

/-- **The `7 / 3` exponent step.** Let `n ≥ 1`, `T ≥ 0`, `M ^ 3 ≤ n ^ 2` and `c ≥ 1`.
If `T ^ 2 ≤ 3 c n ^ 2 (M n ^ 2 + n √n √(T + 3 n ^ 2))`, then `T ^ 3 ≤ 100 c ^ 2 n ^ 7`. -/
theorem isosceles_cube_le_of_energy_bound {T n M c : ℝ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (hM : M ^ 3 ≤ n ^ 2) (hc : 1 ≤ c)
    (hB : T ^ 2 ≤
      3 * c * n ^ 2 * (M * n ^ 2 + n * Real.sqrt n * Real.sqrt (T + 3 * n ^ 2))) :
    T ^ 3 ≤ 100 * c ^ 2 * n ^ 7 := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hn7 : 1 ≤ n ^ 7 := one_le_pow₀ hn
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  rcases le_or_gt T (3 * n ^ 2) with hsmall | hbig
  · -- `T ≤ 3 n ^ 2`, so `T ^ 3 ≤ 27 n ^ 6 ≤ 27 n ^ 7`.
    have h1 : T ^ 3 ≤ (3 * n ^ 2) ^ 3 := pow_le_pow_left₀ hT hsmall 3
    have h2 : n ^ 6 ≤ n ^ 7 := pow_le_pow_right₀ hn (by norm_num)
    nlinarith
  -- From now on `T > 3 n ^ 2 ≥ 3`, so `√(T + 3 n ^ 2) ≤ √(2 T)`.
  have hTpos : 0 < T := lt_of_le_of_lt (by positivity) hbig
  have hsq : Real.sqrt (T + 3 * n ^ 2) ≤ Real.sqrt (2 * T) :=
    Real.sqrt_le_sqrt (by linarith)
  set s := n * Real.sqrt n * Real.sqrt (2 * T) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ^ 2 = 2 * n ^ 3 * T := by
    rw [hs, mul_pow, mul_pow, Real.sq_sqrt hn0, Real.sq_sqrt (by positivity)]; ring
  have hB' : T ^ 2 ≤ 3 * c * n ^ 2 * (M * n ^ 2 + s) := by
    refine hB.trans ?_
    have hle : n * Real.sqrt n * Real.sqrt (T + 3 * n ^ 2) ≤ s := by
      rw [hs]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hpos : 0 ≤ 3 * c * n ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hpos
  rcases le_or_gt s (M * n ^ 2) with hcase | hcase
  · -- `T ^ 2 ≤ 6 c M n ^ 4`, cube and use `M ^ 3 ≤ n ^ 2`.
    have hT2 : T ^ 2 ≤ 6 * c * M * n ^ 4 :=
      calc T ^ 2 ≤ 3 * c * n ^ 2 * (M * n ^ 2 + s) := hB'
        _ ≤ 3 * c * n ^ 2 * (M * n ^ 2 + M * n ^ 2) := by gcongr
        _ = 6 * c * M * n ^ 4 := by ring
    have hT6 : (T ^ 3) ^ 2 ≤ (15 * c ^ 2 * n ^ 7) ^ 2 := by
      have h6 : (T ^ 2) ^ 3 ≤ (6 * c * M * n ^ 4) ^ 3 := pow_le_pow_left₀ (by positivity) hT2 3
      have hM' : (6 * c * M * n ^ 4) ^ 3 ≤ 216 * c ^ 3 * n ^ 14 := by
        have : (6 * c * M * n ^ 4) ^ 3 = 216 * c ^ 3 * n ^ 12 * M ^ 3 := by ring
        rw [this]
        calc 216 * c ^ 3 * n ^ 12 * M ^ 3 ≤ 216 * c ^ 3 * n ^ 12 * n ^ 2 := by gcongr
          _ = 216 * c ^ 3 * n ^ 14 := by ring
      have hc34 : c ^ 3 ≤ c ^ 4 := pow_le_pow_right₀ hc (by norm_num)
      calc (T ^ 3) ^ 2 = (T ^ 2) ^ 3 := by ring
        _ ≤ 216 * c ^ 3 * n ^ 14 := h6.trans hM'
        _ ≤ 225 * c ^ 4 * n ^ 14 := by
            have h14 : 0 ≤ n ^ 14 := by positivity
            have hc4 : 0 ≤ c ^ 4 := by positivity
            have := mul_le_mul_of_nonneg_right hc34 h14
            nlinarith
        _ = (15 * c ^ 2 * n ^ 7) ^ 2 := by ring
    have hT3 : T ^ 3 ≤ 15 * c ^ 2 * n ^ 7 :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hT6
    nlinarith
  · -- `T ^ 2 ≤ 6 c n ^ 2 s`; square: `T ^ 4 ≤ 72 c ^ 2 n ^ 7 T`.
    have hT2 : T ^ 2 ≤ 6 * c * n ^ 2 * s :=
      calc T ^ 2 ≤ 3 * c * n ^ 2 * (M * n ^ 2 + s) := hB'
        _ ≤ 3 * c * n ^ 2 * (s + s) := by gcongr
        _ = 6 * c * n ^ 2 * s := by ring
    have hT4 : (T ^ 2) ^ 2 ≤ (6 * c * n ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hT2 2
    have hT4' : T * T ^ 3 ≤ T * (72 * c ^ 2 * n ^ 7) := by
      have : (6 * c * n ^ 2 * s) ^ 2 = T * (72 * c ^ 2 * n ^ 7) := by
        rw [mul_pow, hs2]; ring
      calc T * T ^ 3 = (T ^ 2) ^ 2 := by ring
        _ ≤ _ := hT4
        _ = _ := this
    have hT3 : T ^ 3 ≤ 72 * c ^ 2 * n ^ 7 := le_of_mul_le_mul_left hT4' hTpos
    nlinarith

/-- Taking cube roots: `T ^ 3 ≤ K n ^ 7` with `T, n ≥ 0` gives `T ≤ K ^ (1 / 3) n ^ (7 / 3)`. -/
theorem le_mul_rpow_seven_thirds_of_cube_le {T n K : ℝ} (hT : 0 ≤ T) (hn : 0 ≤ n)
    (hK : 0 ≤ K) (h : T ^ 3 ≤ K * n ^ 7) :
    T ≤ K ^ (1 / 3 : ℝ) * n ^ (7 / 3 : ℝ) := by
  have hR : 0 ≤ K ^ (1 / 3 : ℝ) * n ^ (7 / 3 : ℝ) := by positivity
  have hcube : (K ^ (1 / 3 : ℝ) * n ^ (7 / 3 : ℝ)) ^ 3 = K * n ^ 7 := by
    rw [mul_pow, ← Real.rpow_natCast (K ^ (1 / 3 : ℝ)), ← Real.rpow_natCast (n ^ (7 / 3 : ℝ)),
      ← Real.rpow_mul hK, ← Real.rpow_mul hn]
    norm_num
  rw [← hcube] at h
  exact (pow_le_pow_iff_left₀ hT hR (by norm_num)).mp h

end PlanarDistance
