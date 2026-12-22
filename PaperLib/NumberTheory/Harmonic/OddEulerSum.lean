module

public import PaperLib.NumberTheory.Harmonic.HurwitzDoubleSum
public import PaperLib.NumberTheory.Harmonic.LinearEulerSum

import PaperLib.NumberTheory.Harmonic.SquareDifference

/-!
# Level-Two Odd-Harmonic Linear Euler Sums and Zeta–Logarithm Evaluations

This module develops closed-form evaluations for level-$2$ odd-harmonic linear Euler sums of
first-order numerator weight, following:
* parity bridges between `Harmonic.hurwitzDoubleSum` on $(2j + 1, 2r + 1)$, $(2j + 1, 2(r + 1))$,
  and $(2(j + 1), 2r + 1)$ and `Harmonic.oddHarmonicEulerSum` ($T^1_{a,b}$), `Harmonic.oddEulerSum`
  ($O_{a,b}$), and $\sum_{k=0}^\infty \frac{H_{k,a}}{(2k + 1)^b}$, together with inner telescoping
  difference series;
* general closed-form formulas for $T^1_{1,2m}$, $\sum_{k=0}^\infty \frac{H_{k,1}}{(2k + 1)^{2m}}$,
  `Harmonic.genHarmonicOddEulerSum` ($M_{1,2m}$), $O_{1,2m}$, and
  $\sum_{k=0}^\infty \frac{h_{k,1}}{(2k + 1)^{2m}}$ for all $m \ge 1$ in terms of $\log 2$, odd
  zeta values $\lambda(s)$ (`Harmonic.oddZeta`), and $\mathrm{Re}\,\zeta(s)$;
* all $20$ explicit closed-form specializations across weights $3, 5, 7, 9$ ($2m = 2, 4, 6, 8$).

## Main declarations

- `Harmonic.hurwitzDoubleSum_two_mul_add_one`,
  `Harmonic.hurwitzDoubleSum_two_mul_add_one_two_mul_add_two`,
  `Harmonic.hurwitzDoubleSum_two_mul_add_two_two_mul_add_one`: parity bridges from
  `Harmonic.hurwitzDoubleSum` to level-$2$ odd-harmonic linear Euler sums
- `Harmonic.oddHarmonicEulerSum_one_two_mul`,
  `Harmonic.oddHarmonicEulerSum_one_two_mul_riemannZeta`: closed-form evaluations of $T^1_{1,2m}$
- `Harmonic.tsum_genHarmonic_one_div_odd_pow_two_mul`,
  `Harmonic.genHarmonicOddEulerSum_one_two_mul`: closed-form evaluations of
  $\sum_{k=0}^\infty \frac{H_{k,1}}{(2k + 1)^{2m}}$ and $M_{1,2m}$
- `Harmonic.oddEulerSum_one_two_mul`, `Harmonic.tsum_oddHarmonic_one_div_odd_pow_two_mul`:
  closed-form evaluations of $O_{1,2m}$ and $\sum_{k=0}^\infty \frac{h_{k,1}}{(2k + 1)^{2m}}$
- `Harmonic.oddHarmonicEulerSum_one_two`, `Harmonic.oddEulerSum_one_two`,
  `Harmonic.tsum_oddHarmonic_one_div_odd_pow_two`, `Harmonic.tsum_genHarmonic_one_div_odd_pow_two`,
  `Harmonic.genHarmonicOddEulerSum_one_two`: explicit evaluations at $2m = 2, 4, 6, 8$

## References

* Mümün Can, Levent Kargın, Mehmet Cenkci, Ayhan Dil, *On certain harmonic zeta functions*,
  arXiv:2403.07123 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Harmonic

open Finset

/-! ### Parity Hurwitz–Euler Bridges and Inner Telescoping Sums -/

section ParityHurwitzBridges

private lemma nat_add_one_le_two_mul_add_one (j : ℕ) : (j : ℝ) + 1 ≤ 2 * (j : ℝ) + 1 := by
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma nat_add_one_le_two_mul_add_two (j : ℕ) : (j : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- For $a \ge 1$ and $b \ge 2$, $W_{2j+1,2r+1}(a, b) = 2^{-b}\,T^1_{a,b}$. -/
theorem hurwitzDoubleSum_two_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1) (fun r : ℕ ↦ 2 * (r : ℝ) + 1) a b =
      1 / (2 : ℝ) ^ b * oddHarmonicEulerSum a b := by
  let u : ℕ → ℝ := fun j ↦ 1 / (2 * (j : ℝ) + 1) ^ a
  let v : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1)) ^ b
  have hcast_jr : ∀ j r : ℕ, u j * v (j + r) =
      1 / ((2 * (j : ℝ) + 1) ^ a * ((2 * (j : ℝ) + 1) + (2 * (r : ℝ) + 1)) ^ b) := fun j r ↦ by
    dsimp [u, v]
    have hc : 2 * (((j + r : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + (2 * (r : ℝ) + 1) := by
      push_cast; ring
    rw [hc, one_div_mul_one_div]
  have hsum_u : ∀ k : ℕ, (∑ j ∈ range (k + 1), u j) * v k =
      1 / (2 : ℝ) ^ b * (oddHarmonic (k + 1) (a : ℝ) / ((k : ℝ) + 1) ^ b) := fun k ↦ by
    dsimp [u, v]; rw [oddHarmonic_natCast_eq_sum_range (k + 1) a, mul_pow]; ring
  have hshift : ∀ j : ℕ, Summable (fun r : ℕ ↦ u j * v (j + r)) := fun j ↦
    (summable_hurwitzDoubleSum_right nat_add_one_le_two_mul_add_one
      nat_add_one_le_two_mul_add_one ha hb j).congr fun r ↦ (hcast_jr j r).symm
  have hk_sum : Summable (fun k : ℕ ↦ (∑ j ∈ range (k + 1), u j) * v k) := by
    simp_rw [hsum_u]; exact (summable_oddHarmonicEulerSum ha hb).mul_left _
  rw [hurwitzDoubleSum_def]; simp_rw [← hcast_jr]
  rw [tsum_mul_shift_eq_tsum_sum_range
    (fun j ↦ by dsimp [u]; positivity) (fun k ↦ by dsimp [v]; positivity) hshift hk_sum]
  simp_rw [hsum_u]; rw [tsum_mul_left, ← oddHarmonicEulerSum_def]

/-- For $a \ge 1$ and $b \ge 2$, $W_{2j+1,2(r+1)}(a, b) = O_{a,b} - \lambda(a + b)$. -/
theorem hurwitzDoubleSum_two_mul_add_one_two_mul_add_two {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1) (fun r : ℕ ↦ 2 * ((r : ℝ) + 1)) a b =
      oddEulerSum a b - oddZeta (a + b) := by
  let u : ℕ → ℝ := fun j ↦ 1 / (2 * (j : ℝ) + 1) ^ a
  let v : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) + 1) ^ b
  have hcast_jr : ∀ j r : ℕ, u j * v (j + r + 1) =
      1 / ((2 * (j : ℝ) + 1) ^ a * ((2 * (j : ℝ) + 1) + 2 * ((r : ℝ) + 1)) ^ b) := fun j r ↦ by
    dsimp [u, v]
    have hc : 2 * (((j + r + 1 : ℕ) : ℝ)) + 1 = (2 * (j : ℝ) + 1) + 2 * ((r : ℝ) + 1) := by
      push_cast; ring
    rw [hc, one_div_mul_one_div]
  have hsum_u : ∀ k : ℕ, (∑ j ∈ range k, u j) * v k =
      oddHarmonic k (a : ℝ) / (2 * (k : ℝ) + 1) ^ b := fun k ↦ by
    dsimp [u, v]; rw [oddHarmonic_natCast_eq_sum_range k a]; ring
  have hshift : ∀ j : ℕ, Summable (fun r : ℕ ↦ u j * v (j + r + 1)) := fun j ↦
    (summable_hurwitzDoubleSum_right nat_add_one_le_two_mul_add_one
      nat_add_one_le_two_mul_add_two ha hb j).congr fun r ↦ (hcast_jr j r).symm
  have hk_sum : Summable (fun k : ℕ ↦ (∑ j ∈ range k, u j) * v k) := by
    simp_rw [hsum_u]; exact summable_oddHarmonic_sub_one_div_odd_pow ha hb
  rw [hurwitzDoubleSum_def]; simp_rw [← hcast_jr]
  rw [tsum_mul_shift_succ_eq_tsum_sum_range
    (fun j ↦ by dsimp [u]; positivity) (fun k ↦ by dsimp [v]; positivity) hshift hk_sum]
  simp_rw [hsum_u]; exact tsum_oddHarmonic_sub_one_div_odd_pow ha hb

/-- For $a \ge 1$ and $b \ge 2$,
$W_{2(j+1),2r+1}(a, b) = 2^{-a} \sum_{k=0}^\infty \frac{H_{k,a}}{(2k + 1)^b}$. -/
theorem hurwitzDoubleSum_two_mul_add_two_two_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    hurwitzDoubleSum (fun j : ℕ ↦ 2 * ((j : ℝ) + 1)) (fun r : ℕ ↦ 2 * (r : ℝ) + 1) a b =
      1 / (2 : ℝ) ^ a * ∑' k : ℕ, genHarmonic k (a : ℝ) / (2 * (k : ℝ) + 1) ^ b := by
  let u : ℕ → ℝ := fun j ↦ 1 / (2 * ((j : ℝ) + 1)) ^ a
  let v : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) + 1) ^ b
  have hcast_jr : ∀ j r : ℕ, u j * v (j + r + 1) =
      1 / ((2 * ((j : ℝ) + 1)) ^ a * (2 * ((j : ℝ) + 1) + (2 * (r : ℝ) + 1)) ^ b) := fun j r ↦ by
    dsimp [u, v]
    have hc : 2 * (((j + r + 1 : ℕ) : ℝ)) + 1 = 2 * ((j : ℝ) + 1) + (2 * (r : ℝ) + 1) := by
      push_cast; ring
    rw [hc, one_div_mul_one_div]
  have hsum_u : ∀ k : ℕ, (∑ j ∈ range k, u j) * v k =
      1 / (2 : ℝ) ^ a * (genHarmonic k (a : ℝ) / (2 * (k : ℝ) + 1) ^ b) := fun k ↦ by
    dsimp [u, v]
    have hlhs : (∑ j ∈ range k, 1 / (2 * ((j : ℝ) + 1)) ^ a) =
        1 / (2 : ℝ) ^ a * ∑ j ∈ range k, 1 / ((j : ℝ) + 1) ^ a := by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [genHarmonic_natCast_eq_sum_range k a, hlhs]; ring
  have hshift : ∀ j : ℕ, Summable (fun r : ℕ ↦ u j * v (j + r + 1)) := fun j ↦
    (summable_hurwitzDoubleSum_right nat_add_one_le_two_mul_add_two
      nat_add_one_le_two_mul_add_one ha hb j).congr fun r ↦ (hcast_jr j r).symm
  have hk_sum : Summable (fun k : ℕ ↦ (∑ j ∈ range k, u j) * v k) := by
    simp_rw [hsum_u]; exact (summable_genHarmonic_sub_one_div_odd_pow ha hb).mul_left _
  rw [hurwitzDoubleSum_def]; simp_rw [← hcast_jr]
  rw [tsum_mul_shift_succ_eq_tsum_sum_range
    (fun j ↦ by dsimp [u]; positivity) (fun k ↦ by dsimp [v]; positivity) hshift hk_sum]
  simp_rw [hsum_u]; rw [tsum_mul_left]

/-- For $u, v \ge 2$,
$W_{2j+1,2r+1}(v, u) + W_{2(j+1),2r+1}(u, v) = 2^{-u}\,\lambda(v)\,\mathrm{Re}\,\zeta(u)$. -/
theorem hurwitzDoubleSum_odd_odd_add_even_odd {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1) (fun r : ℕ ↦ 2 * (r : ℝ) + 1) v u +
        hurwitzDoubleSum (fun j : ℕ ↦ 2 * ((j : ℝ) + 1)) (fun r : ℕ ↦ 2 * (r : ℝ) + 1) u v =
      1 / (2 : ℝ) ^ u * oddZeta v * (riemannZeta (u : ℂ)).re := by
  rw [hurwitzDoubleSum_two_mul_add_one (by omega) hu,
    hurwitzDoubleSum_two_mul_add_two_two_mul_add_one (by omega) hv]
  linear_combination 1 / (2 : ℝ) ^ u * oddHarmonicEulerSum_add_tsum_genHarmonic_sub_one_div_odd_pow
    hv hu

/-- For $u, v \ge 2$,
$W_{2j+1,2(r+1)}(u, v) + W_{2j+1,2(r+1)}(v, u) = \lambda(u)\lambda(v) - \lambda(u + v)$. -/
theorem hurwitzDoubleSum_odd_even_add_symm {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1) (fun r : ℕ ↦ 2 * ((r : ℝ) + 1)) u v +
        hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1) (fun r : ℕ ↦ 2 * ((r : ℝ) + 1)) v u =
      oddZeta u * oddZeta v - oddZeta (u + v) := by
  rw [hurwitzDoubleSum_two_mul_add_one_two_mul_add_two (by omega) hv,
    hurwitzDoubleSum_two_mul_add_one_two_mul_add_two (by omega) hu, add_comm v u]
  linarith [oddEulerSum_add_symm hu hv]

/-- For every $r \in \mathbb{N}$,
$\sum_{j=0}^\infty \bigl(\frac{1}{2j + 1} - \frac{1}{(2j + 1) + (2r + 1)}\bigr)$ converges to
$\frac{1}{2} H_{r,1} + \log 2$. -/
theorem hasSum_one_div_two_mul_add_one_sub_two_mul_add_two (r : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / (2 * (j : ℝ) + 1) - 1 / ((2 * (j : ℝ) + 1) + (2 * (r : ℝ) + 1)))
      (1 / 2 * genHarmonic r 1 + Real.log 2) := by
  have hr : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
  have h := (hasSum_one_div_nat_add_mul_two_mul_add_one r).mul_left ((2 * (r : ℝ) + 1) / 2)
  have hval : (2 * (r : ℝ) + 1) / 2 * ((genHarmonic r 1 + 2 * Real.log 2) / (2 * (r : ℝ) + 1)) =
      1 / 2 * genHarmonic r 1 + Real.log 2 := by field_simp
  rw [hval] at h
  refine h.congr_fun fun j ↦ ?_
  have hj1 : (j : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hsum : (2 * (j : ℝ) + 1) + (2 * (r : ℝ) + 1) = 2 * ((j : ℝ) + (r : ℝ) + 1) := by ring
  rw [hsum]; field_simp; ring

/-- `tsum` form of `Harmonic.hasSum_one_div_two_mul_add_one_sub_two_mul_add_two`. -/
theorem tsum_one_div_two_mul_add_one_sub_two_mul_add_two (r : ℕ) :
    (∑' j : ℕ, (1 / (2 * (j : ℝ) + 1) - 1 / ((2 * (j : ℝ) + 1) + (2 * (r : ℝ) + 1)))) =
      1 / 2 * genHarmonic r 1 + Real.log 2 :=
  (hasSum_one_div_two_mul_add_one_sub_two_mul_add_two r).tsum_eq

/-- For every $r \in \mathbb{N}$,
$\sum_{j=0}^\infty \bigl(\frac{1}{2j + 1} - \frac{1}{(2j + 1) + 2(r + 1)}\bigr)$ converges to
$h_{r+1,1}$. -/
theorem hasSum_one_div_two_mul_add_one_sub_two_mul_add_three (r : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / (2 * (j : ℝ) + 1) - 1 / ((2 * (j : ℝ) + 1) + 2 * ((r : ℝ) + 1)))
      (oddHarmonic (r + 1) 1) := by
  have hr : 2 * ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h := (hasSum_one_div_two_mul_add_one_mul_add (m := r + 1) (by omega)).mul_left
    (2 * ((r + 1 : ℕ) : ℝ))
  rw [mul_div_cancel₀ _ hr] at h
  refine h.congr_fun fun j ↦ ?_
  have hj1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 2 * (j : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  have hsum : (2 * (j : ℝ) + 1) + 2 * ((r : ℝ) + 1) =
      2 * (j : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 := by rw [hcast]; ring
  rw [hsum]; field_simp; rw [hcast]; ring

/-- `tsum` form of `Harmonic.hasSum_one_div_two_mul_add_one_sub_two_mul_add_three`. -/
theorem tsum_one_div_two_mul_add_one_sub_two_mul_add_three (r : ℕ) :
    (∑' j : ℕ, (1 / (2 * (j : ℝ) + 1) - 1 / ((2 * (j : ℝ) + 1) + 2 * ((r : ℝ) + 1)))) =
      oddHarmonic (r + 1) 1 :=
  (hasSum_one_div_two_mul_add_one_sub_two_mul_add_three r).tsum_eq

/-- For every $r \in \mathbb{N}$,
$\sum_{j=0}^\infty \bigl(\frac{1}{2(j + 1)} - \frac{1}{2(j + 1) + (2r + 1)}\bigr)$ converges to
$h_{r+1,1} - \log 2$. -/
theorem hasSum_one_div_two_mul_add_two_sub_two_mul_add_three (r : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / (2 * ((j : ℝ) + 1)) - 1 / (2 * ((j : ℝ) + 1) + (2 * (r : ℝ) + 1)))
      (oddHarmonic (r + 1) 1 - Real.log 2) := by
  have hr : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
  have h := (hasSum_one_div_nat_add_one_mul_two_mul_add (r + 1)).mul_left ((2 * (r : ℝ) + 1) / 2)
  have hcast : 2 * ((r + 1 : ℕ) : ℝ) - 1 = 2 * (r : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h
  have hval : (2 * (r : ℝ) + 1) / 2 * (2 / (2 * (r : ℝ) + 1) *
      (oddHarmonic (r + 1) 1 - Real.log 2)) = oddHarmonic (r + 1) 1 - Real.log 2 := by
    field_simp
  rw [hval] at h
  refine h.congr_fun fun j ↦ ?_
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 2 * (j : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hrc : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  have hsum : 2 * ((j : ℝ) + 1) + (2 * (r : ℝ) + 1) =
      2 * (j : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 := by rw [hrc]; ring
  rw [hsum]; field_simp; rw [hrc]; ring

/-- `tsum` form of `Harmonic.hasSum_one_div_two_mul_add_two_sub_two_mul_add_three`. -/
theorem tsum_one_div_two_mul_add_two_sub_two_mul_add_three (r : ℕ) :
    (∑' j : ℕ, (1 / (2 * ((j : ℝ) + 1)) - 1 / (2 * ((j : ℝ) + 1) + (2 * (r : ℝ) + 1)))) =
      oddHarmonic (r + 1) 1 - Real.log 2 :=
  (hasSum_one_div_two_mul_add_two_sub_two_mul_add_three r).tsum_eq

end ParityHurwitzBridges

/-! ### General Closed-Form Evaluations of Level-Two Odd-Harmonic Euler Sums -/

section GeneralEvaluations

private lemma sum_Icc_even_add_odd (K : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ Icc 2 (2 * K - 1), g d) =
      (∑ k ∈ Icc 1 (K - 1), g (2 * k)) + ∑ k ∈ Icc 1 (K - 1), g (2 * k + 1) := by
  rcases K with _ | K
  · simp
  · induction K with
    | zero => simp
    | succ K ih =>
      have hlhs : Icc 2 (2 * (K + 2) - 1) =
          insert (2 * (K + 1) + 1) (insert (2 * (K + 1)) (Icc 2 (2 * (K + 1) - 1))) := by
        ext d; simp only [mem_Icc, mem_insert]; omega
      have hrhs : Icc 1 (K + 2 - 1) = insert (K + 1) (Icc 1 (K + 1 - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hlhs, sum_insert (by simp), sum_insert (by simp), ih,
        hrhs, sum_insert (by simp), sum_insert (by simp)]
      ring

private lemma sum_Icc_two_sub_rev (m : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 2 (2 * m - 1), f (2 * m + 1 - d)) = ∑ d ∈ Icc 2 (2 * m - 1), f d :=
  sum_bij (fun d _ ↦ 2 * m + 1 - d)
    (fun d hd ↦ by rw [mem_Icc] at hd ⊢; omega)
    (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
    (fun c hc ↦ ⟨2 * m + 1 - c, mem_Icc.mpr (by rw [mem_Icc] at hc; omega),
      by rw [mem_Icc] at hc; omega⟩)
    fun _ _ ↦ rfl

private lemma sum_Icc_one_sub_rev (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Icc 1 (m - 1), f (m - j)) = ∑ j ∈ Icc 1 (m - 1), f j :=
  sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
    (fun k hk ↦ ⟨m - k, mem_Icc.mpr (by rw [mem_Icc] at hk; omega),
      by rw [mem_Icc] at hk; omega⟩)
    fun _ _ ↦ rfl

private lemma hurwitzDoubleSum_one_two_mul_eq {x y g : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {m : ℕ} (hm : 1 ≤ m)
    (hg_j : ∀ r : ℕ, HasSum (fun j : ℕ ↦ 1 / x j - 1 / (x j + y r)) (g r))
    {S : ℝ} (hg_r : HasSum (fun r : ℕ ↦ g r / y r ^ (2 * m)) S) :
    hurwitzDoubleSum x y 1 (2 * m) =
      S - hurwitzDoubleSum y x 1 (2 * m) -
        ∑ d ∈ Icc 2 (2 * m - 1), hurwitzDoubleSum y x (2 * m + 1 - d) d := by
  have h12m : 1 + 2 * m - 1 = 2 * m := by omega
  have hP := hurwitzDoubleSum_eq_head_add_sum (g := g) hx hy (a := 1) (b := 2 * m)
    le_rfl (by omega) hg_j (by simpa [h12m] using hg_r.summable)
  have h1 : 1 + 2 * m - 2 = 2 * m - 1 := by omega
  have hIcc1 : Icc 2 1 = (∅ : Finset ℕ) := by decide
  rw [h1, h12m, Nat.choose_self, hIcc1, hg_r.tsum_eq] at hP
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul, sum_empty, add_zero, pow_one,
    neg_one_mul, Nat.choose_zero_right] at hP
  have hsplit : Icc 2 (2 * m) = insert (2 * m) (Icc 2 (2 * m - 1)) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  have htop : 1 + 2 * m - 2 * m = 1 := by omega
  have hadd_eq : 1 + 2 * m = 2 * m + 1 := by omega
  rw [hsplit, sum_insert (by rw [mem_Icc]; omega), htop] at hP
  simp_rw [hadd_eq] at hP
  linarith

private lemma tsum_even_odd_sq_diff_fst {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, ∑' i : ℕ,
      1 / ((2 * (i : ℝ) + 1) ^ (2 * m - 1) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))) =
      1 / 2 * oddZeta (2 * m + 1) := by
  let f : ℕ → ℕ → ℝ := fun k i ↦
    1 / ((2 * (i : ℝ) + 1) ^ (2 * m - 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))
  have hcol : ∀ i : ℕ, HasSum (fun k : ℕ ↦ f k i)
      (1 / (2 * (2 * (i : ℝ) + 1) ^ (2 * m + 1))) := fun i ↦ by
    have h := (hasSum_one_div_even_sq_sub_odd_sq i).mul_left
      (1 / (2 * (i : ℝ) + 1) ^ (2 * m - 1))
    have hexp : (2 * m - 1) + 2 = 2 * m + 1 := by omega
    have hval : 1 / (2 * (i : ℝ) + 1) ^ (2 * m - 1) * (1 / (2 * (2 * (i : ℝ) + 1) ^ 2)) =
        1 / (2 * (2 * (i : ℝ) + 1) ^ (2 * m + 1)) := by
      rw [one_div_mul_one_div, ← hexp, pow_add]; ring
    rw [hval] at h
    exact h.congr_fun fun _ ↦ (one_div_mul_one_div _ _).symm
  have habs : Summable (fun z : Σ _ : ℕ, ℕ ↦ |f z.1 z.2|) :=
    summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq (s := 2 * m - 1) (by omega)
  change (∑' k : ℕ, ∑' i : ℕ, f k i) = _
  rw [tsum_comm_of_summable_abs (f := f) habs]
  simp_rw [fun i ↦ (hcol i).tsum_eq]
  have hcongr : (fun i : ℕ ↦ 1 / (2 * (2 * (i : ℝ) + 1) ^ (2 * m + 1))) =
      fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / (2 * (i : ℝ) + 1) ^ (2 * m + 1)) :=
    funext fun _ ↦ (one_div_mul_one_div _ _).symm
  rw [hcongr, tsum_mul_left, tsum_one_div_two_mul_add_one_pow_eq_oddZeta (by omega)]

private lemma hasSum_even_odd_sq_diff_snd_row {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    HasSum (fun i : ℕ ↦
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * m - 2) * (2 * (i : ℝ) + 1) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2)))
      (oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ (2 * m)) := by
  have h := (hasSum_one_div_two_mul_add_one_mul_even_sq_sub_odd_sq k).mul_left
    (1 / (2 * ((k : ℝ) + 1)) ^ (2 * m - 2))
  have hexp : (2 * m - 2) + 2 = 2 * m := by omega
  have hval : 1 / (2 * ((k : ℝ) + 1)) ^ (2 * m - 2) *
      (oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ 2) =
      oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ (2 * m) := by
    rw [div_mul_div_comm, one_mul, ← pow_add, hexp]
  rw [hval] at h
  exact h.congr_fun fun _ ↦ by rw [one_div_mul_one_div, mul_assoc]

/-- For every natural number $m \ge 1$,
$T^1_{1,2m} = 2^{2m-1}\lambda(2m + 1) -
\sum_{j=1}^{m-1} 2^{2m-2j}\,\mathrm{Re}\,\zeta(2j)\,\lambda(2m + 1 - 2j)$. -/
theorem oddHarmonicEulerSum_one_two_mul {m : ℕ} (hm : 1 ≤ m) :
    oddHarmonicEulerSum 1 (2 * m) =
      (2 : ℝ) ^ (2 * m - 1) * oddZeta (2 * m + 1) -
        ∑ j ∈ Icc 1 (m - 1),
          (2 : ℝ) ^ (2 * m - 2 * j) * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
            oddZeta (2 * m + 1 - 2 * j) := by
  let f : ℕ → ℕ → ℝ := fun k i ↦
    1 / ((2 * (i : ℝ) + 1) ^ (2 * m - 1) * ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))
  have habs : Summable (fun z : Σ _ : ℕ, ℕ ↦ |f z.1 z.2|) :=
    summable_abs_one_div_odd_pow_mul_even_sq_sub_odd_sq (s := 2 * m - 1) (by omega)
  have hA_row : ∀ k : ℕ, Summable (f k) := summable_right_of_summable_abs (f := f) habs
  have hB_row := hasSum_even_odd_sq_diff_snd_row hm
  have hdiff_row : ∀ k : ℕ,
      (∑' i : ℕ, f k i) -
        (∑' i : ℕ, 1 / ((2 * ((k : ℝ) + 1)) ^ (2 * m - 2) * (2 * (i : ℝ) + 1) *
          ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))) =
      ∑ j ∈ Icc 1 (m - 1),
        (1 / (2 * ((k : ℝ) + 1)) ^ (2 * j)) * oddZeta (2 * m + 1 - 2 * j) := fun k ↦ by
    rw [← (hA_row k).tsum_sub (hB_row k).summable]
    have hf := hasSum_sum (s := Icc 1 (m - 1)) fun j hj ↦
      (hasSum_one_div_two_mul_add_one_pow_oddZeta
        (n := 2 * m + 1 - 2 * j) (by rw [mem_Icc] at hj; omega)).mul_left
        (1 / (2 * ((k : ℝ) + 1)) ^ (2 * j))
    refine (hf.congr_fun fun i ↦ ?_).tsum_eq
    dsimp only [f]
    rw [one_div_pow_sub_sq_sub_one_div_pow_mul_sub_sq (by positivity) (by positivity)
      (even_sq_sub_odd_sq_ne_zero k i) hm]
    exact sum_congr rfl fun _ _ ↦ (one_div_mul_one_div _ _).symm
  have hB_congr : (fun k : ℕ ↦ oddHarmonic (k + 1) 1 / (2 * ((k : ℝ) + 1)) ^ (2 * m)) =
      fun k : ℕ ↦ 1 / (2 : ℝ) ^ (2 * m) *
        (oddHarmonic (k + 1) ((1 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ (2 * m)) := by
    ext k; rw [Nat.cast_one, mul_pow, div_mul_div_comm, one_mul]
  have hB_outer_sum : Summable (fun k : ℕ ↦
      ∑' i : ℕ, 1 / ((2 * ((k : ℝ) + 1)) ^ (2 * m - 2) * (2 * (i : ℝ) + 1) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))) := by
    simp_rw [fun k ↦ (hB_row k).tsum_eq, hB_congr]
    exact (summable_oddHarmonicEulerSum le_rfl (by omega)).mul_left _
  have hB_tsum : (∑' k : ℕ, ∑' i : ℕ,
      1 / ((2 * ((k : ℝ) + 1)) ^ (2 * m - 2) * (2 * (i : ℝ) + 1) *
        ((2 * ((k : ℝ) + 1)) ^ 2 - (2 * (i : ℝ) + 1) ^ 2))) =
      1 / (2 : ℝ) ^ (2 * m) * oddHarmonicEulerSum 1 (2 * m) := by
    simp_rw [fun k ↦ (hB_row k).tsum_eq, hB_congr]
    rw [tsum_mul_left, ← oddHarmonicEulerSum_def]
  have hterm_hasSum : HasSum (fun k : ℕ ↦
      ∑ j ∈ Icc 1 (m - 1),
        (1 / (2 * ((k : ℝ) + 1)) ^ (2 * j)) * oddZeta (2 * m + 1 - 2 * j))
      (∑ j ∈ Icc 1 (m - 1),
        1 / (2 : ℝ) ^ (2 * j) * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
          oddZeta (2 * m + 1 - 2 * j)) :=
    hasSum_sum (s := Icc 1 (m - 1)) fun j hj ↦ by
      rw [mem_Icc] at hj
      have hz := (hasSum_one_div_nat_add_one_pow (n := 2 * j) (by omega)).mul_left
        (1 / (2 : ℝ) ^ (2 * j) * oddZeta (2 * m + 1 - 2 * j))
      rw [show (1 / (2 : ℝ) ^ (2 * j) * oddZeta (2 * m + 1 - 2 * j)) *
          (riemannZeta ((2 * j : ℕ) : ℂ)).re =
        1 / (2 : ℝ) ^ (2 * j) * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
          oddZeta (2 * m + 1 - 2 * j) by ring] at hz
      exact hz.congr_fun fun k ↦ by rw [mul_pow, ← one_div_mul_one_div]; ring
  have hA_outer_sum := summable_tsum_snd_of_summable_abs (f := f) habs
  have houter_eq := (hA_outer_sum.tsum_sub hB_outer_sum).symm
  simp_rw [hdiff_row] at houter_eq
  rw [hterm_hasSum.tsum_eq, tsum_even_odd_sq_diff_fst hm, hB_tsum] at houter_eq
  have hscale := congrArg ((2 : ℝ) ^ (2 * m) * ·) houter_eq
  have hpow1 : (2 : ℝ) ^ (2 * m) * (1 / 2 * oddZeta (2 * m + 1)) =
      (2 : ℝ) ^ (2 * m - 1) * oddZeta (2 * m + 1) := by
    have hpow_eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * (2 : ℝ) ^ 1 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq, pow_one]; ring
  have hpow2 : (2 : ℝ) ^ (2 * m) * (1 / (2 : ℝ) ^ (2 * m) * oddHarmonicEulerSum 1 (2 * m)) =
      oddHarmonicEulerSum 1 (2 * m) := by field_simp
  have hpow_sum : (2 : ℝ) ^ (2 * m) *
      (∑ j ∈ Icc 1 (m - 1),
        1 / (2 : ℝ) ^ (2 * j) * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
          oddZeta (2 * m + 1 - 2 * j)) =
      ∑ j ∈ Icc 1 (m - 1),
        (2 : ℝ) ^ (2 * m - 2 * j) * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
          oddZeta (2 * m + 1 - 2 * j) := by
    rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hpow_eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 2 * j) * (2 : ℝ) ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq]; field_simp
  rw [mul_sub, hpow1, hpow2, hpow_sum] at hscale
  linarith

/-- For every natural number $m \ge 1$,
$T^1_{1,2m} = \frac{2^{2m+1} - 1}{4}\,\mathrm{Re}\,\zeta(2m + 1) -
\sum_{j=1}^{m-1} \frac{2^{2m+1-2j} - 1}{2}\,\mathrm{Re}\,\zeta(2j)\,
\mathrm{Re}\,\zeta(2m + 1 - 2j)$. -/
theorem oddHarmonicEulerSum_one_two_mul_riemannZeta {m : ℕ} (hm : 1 ≤ m) :
    oddHarmonicEulerSum 1 (2 * m) =
      (2 ^ (2 * m + 1) - 1) / 4 * (riemannZeta ((2 * m + 1 : ℕ) : ℂ)).re -
        ∑ j ∈ Icc 1 (m - 1),
          (2 ^ (2 * m + 1 - 2 * j) - 1) / 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
            (riemannZeta ((2 * m + 1 - 2 * j : ℕ) : ℂ)).re := by
  rw [oddHarmonicEulerSum_one_two_mul hm, oddZeta_def]
  have hlead : (2 : ℝ) ^ (2 * m - 1) *
      ((1 - 1 / (2 : ℝ) ^ (2 * m + 1)) * (riemannZeta ((2 * m + 1 : ℕ) : ℂ)).re) =
      (2 ^ (2 * m + 1) - 1) / 4 * (riemannZeta ((2 * m + 1 : ℕ) : ℂ)).re := by
    have hexp : 2 * m + 1 = (2 * m - 1) + 2 := by omega
    rw [hexp, pow_add]; field_simp; ring
  rw [hlead]; congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_Icc] at hj
  rw [oddZeta_def]
  have hexp : 2 * m + 1 - 2 * j = (2 * m - 2 * j) + 1 := by omega
  rw [hexp, pow_add]; field_simp

/-- For every natural number $m \ge 1$,
$\sum_{k=0}^\infty \frac{H_{k,1}}{(2k + 1)^{2m}} = 2m\,\lambda(2m + 1) - 2\lambda(2m)\log 2 -
2 \sum_{j=1}^{m-1} \lambda(2j)\,\lambda(2m + 1 - 2j)$. -/
theorem tsum_genHarmonic_one_div_odd_pow_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ (2 * m)) =
      2 * (m : ℝ) * oddZeta (2 * m + 1) - 2 * oddZeta (2 * m) * Real.log 2 -
        2 * ∑ j ∈ Icc 1 (m - 1), oddZeta (2 * j) * oddZeta (2 * m + 1 - 2 * j) := by
  have hhead : HasSum (fun r : ℕ ↦ (oddHarmonic (r + 1) 1 - Real.log 2) /
      (2 * (r : ℝ) + 1) ^ (2 * m)) (oddEulerSum 1 (2 * m) - oddZeta (2 * m) * Real.log 2) := by
    have h1 : HasSum (fun r : ℕ ↦ oddHarmonic (r + 1) 1 / (2 * (r : ℝ) + 1) ^ (2 * m))
        (oddEulerSum 1 (2 * m)) := by
      have hs := (summable_oddEulerSum (n := 1) (m := 2 * m) le_rfl (by omega)).hasSum
      rw [← oddEulerSum_def, Nat.cast_one] at hs
      exact hs
    have h2 : HasSum (fun r : ℕ ↦ Real.log 2 / (2 * (r : ℝ) + 1) ^ (2 * m))
        (oddZeta (2 * m) * Real.log 2) :=
      ((hasSum_one_div_two_mul_add_one_pow_oddZeta (n := 2 * m) (by omega)).mul_right
        (Real.log 2)).congr_fun fun _ ↦ by ring
    exact (h1.sub h2).congr_fun fun _ ↦ by ring
  have hhurw := hurwitzDoubleSum_one_two_mul_eq
    nat_add_one_le_two_mul_add_two nat_add_one_le_two_mul_add_one hm
    hasSum_one_div_two_mul_add_two_sub_two_mul_add_three hhead
  rw [hurwitzDoubleSum_two_mul_add_two_two_mul_add_one le_rfl (by omega),
    hurwitzDoubleSum_two_mul_add_one_two_mul_add_two le_rfl (by omega)] at hhurw
  simp only [pow_one, Nat.cast_one] at hhurw
  let W : ℕ → ℕ → ℝ := hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1)
    (fun r : ℕ ↦ 2 * ((r : ℝ) + 1))
  have hrev : (∑ d ∈ Icc 2 (2 * m - 1), W (2 * m + 1 - d) d) =
      ∑ d ∈ Icc 2 (2 * m - 1), W d (2 * m + 1 - d) := by
    rw [← sum_Icc_two_sub_rev m (fun d ↦ W d (2 * m + 1 - d))]
    exact sum_congr rfl fun d hd ↦ by rw [mem_Icc] at hd; congr 2; omega
  have hdouble_sum : 2 * ∑ d ∈ Icc 2 (2 * m - 1), W (2 * m + 1 - d) d =
      (∑ d ∈ Icc 2 (2 * m - 1), oddZeta (2 * m + 1 - d) * oddZeta d) -
        2 * ((m : ℝ) - 1) * oddZeta (2 * m + 1) := by
    have hadd : 2 * ∑ d ∈ Icc 2 (2 * m - 1), W (2 * m + 1 - d) d =
        ∑ d ∈ Icc 2 (2 * m - 1), (W (2 * m + 1 - d) d + W d (2 * m + 1 - d)) := by
      rw [sum_add_distrib, ← hrev, two_mul]
    have hpair : ∀ d ∈ Icc 2 (2 * m - 1), W (2 * m + 1 - d) d + W d (2 * m + 1 - d) =
        oddZeta (2 * m + 1 - d) * oddZeta d - oddZeta (2 * m + 1) := fun d hd ↦ by
      rw [mem_Icc] at hd
      have h := hurwitzDoubleSum_odd_even_add_symm (u := 2 * m + 1 - d) (v := d)
        (by omega) (by omega)
      have htot : 2 * m + 1 - d + d = 2 * m + 1 := by omega
      rw [htot] at h; exact h
    rw [hadd, sum_congr rfl hpair, sum_sub_distrib, sum_const, Nat.card_Icc]
    have hcard : ((2 * m - 1 + 1 - 2 : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
      have hc : 2 * m - 1 + 1 - 2 = 2 * (m - 1) := by omega
      rw [hc, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one]
    rw [nsmul_eq_mul, hcard]
  have hparity_prod : ∑ d ∈ Icc 2 (2 * m - 1), oddZeta (2 * m + 1 - d) * oddZeta d =
      2 * ∑ j ∈ Icc 1 (m - 1), oddZeta (2 * j) * oddZeta (2 * m + 1 - 2 * j) := by
    rw [sum_Icc_even_add_odd m]
    have heven : (∑ j ∈ Icc 1 (m - 1), oddZeta (2 * m + 1 - 2 * j) * oddZeta (2 * j)) =
        ∑ j ∈ Icc 1 (m - 1), oddZeta (2 * j) * oddZeta (2 * m + 1 - 2 * j) :=
      sum_congr rfl fun j _ ↦ mul_comm _ _
    have hodd : (∑ j ∈ Icc 1 (m - 1), oddZeta (2 * m + 1 - (2 * j + 1)) * oddZeta (2 * j + 1)) =
        ∑ j ∈ Icc 1 (m - 1), oddZeta (2 * j) * oddZeta (2 * m + 1 - 2 * j) := by
      rw [← sum_Icc_one_sub_rev m (fun j ↦ oddZeta (2 * j) * oddZeta (2 * m + 1 - 2 * j))]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_Icc] at hj
      have h1 : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
      have h3 : 2 * m + 1 - 2 * (m - j) = 2 * j + 1 := by omega
      rw [h1, h3]
    rw [heven, hodd, ← two_mul]
  change 1 / 2 * ∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ (2 * m) =
    oddEulerSum 1 (2 * m) - oddZeta (2 * m) * Real.log 2 -
      (oddEulerSum 1 (2 * m) - oddZeta (1 + 2 * m)) -
      ∑ d ∈ Icc 2 (2 * m - 1), W (2 * m + 1 - d) d at hhurw
  rw [add_comm 1 (2 * m)] at hhurw
  linarith

/-- For every natural number $m \ge 1$,
$M_{1,2m} = 2m\,\lambda(2m + 1) - 2\bigl(1 + \lambda(2m)\bigr)\log 2 +
2 \sum_{i=2}^{2m} (-1)^i \lambda(i) - 2 \sum_{j=1}^{m-1} \lambda(2j)\,\lambda(2m + 1 - 2j)$. -/
theorem genHarmonicOddEulerSum_one_two_mul {m : ℕ} (hm : 1 ≤ m) :
    genHarmonicOddEulerSum 1 (2 * m) =
      2 * (m : ℝ) * oddZeta (2 * m + 1) - 2 * (1 + oddZeta (2 * m)) * Real.log 2 +
        2 * (∑ i ∈ Icc 2 (2 * m), (-1 : ℝ) ^ i * oddZeta i) -
        2 * ∑ j ∈ Icc 1 (m - 1), oddZeta (2 * j) * oddZeta (2 * m + 1 - 2 * j) := by
  have hstep := tsum_genHarmonic_sub_one_div_odd_pow (n := 1) (m := 2 * m) le_rfl (by omega)
  rw [Nat.cast_one] at hstep
  have hdiag := tsum_one_div_nat_add_one_mul_two_mul_add_one_pow (s := 2 * m) (by omega)
  have hcongr : (∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 1 * (2 * (k : ℝ) + 1) ^ (2 * m))) =
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ (2 * m)) :=
    tsum_congr fun k ↦ by rw [pow_one]
  rw [hcongr, hdiag, tsum_genHarmonic_one_div_odd_pow_two_mul hm] at hstep
  have hodd_pow : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
    have hexp : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [hexp, pow_add, pow_mul]; norm_num
  have hsum_eq : (∑ i ∈ Icc 2 (2 * m), (-1 : ℝ) ^ (2 * m - i) * 2 *
      (1 - 1 / (2 : ℝ) ^ i) * (riemannZeta (i : ℂ)).re) =
      2 * ∑ i ∈ Icc 2 (2 * m), (-1 : ℝ) ^ i * oddZeta i := by
    rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_Icc] at hi
    have hsign : (-1 : ℝ) ^ (2 * m - i) = (-1 : ℝ) ^ i := by
      have hmul : (-1 : ℝ) ^ (2 * m - i) * (-1 : ℝ) ^ i = 1 := by
        calc (-1 : ℝ) ^ (2 * m - i) * (-1 : ℝ) ^ i =
            (-1 : ℝ) ^ (2 * m) := by rw [← pow_add]; congr 1; omega
          _ = 1 := by rw [pow_mul]; norm_num
      have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (2 * m - i) =
          (-1 : ℝ) ^ (2 * m - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by rw [hsq, mul_one]
        _ = ((-1 : ℝ) ^ (2 * m - i) * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i := by ring
        _ = (-1 : ℝ) ^ i := by rw [hmul, one_mul]
    rw [hsign, oddZeta_def]; ring
  rw [hodd_pow, hsum_eq] at hstep
  linarith

/-- For every natural number $m \ge 1$,
$O_{1,2m} = \frac{1}{2}\lambda(2m + 1) + \lambda(2m)\log 2 -
\sum_{j=1}^{m-1} \frac{1}{2^{2m+1-2j}}\,\lambda(2j)\,\mathrm{Re}\,\zeta(2m + 1 - 2j)$. -/
theorem oddEulerSum_one_two_mul {m : ℕ} (hm : 1 ≤ m) :
    oddEulerSum 1 (2 * m) =
      1 / 2 * oddZeta (2 * m + 1) + oddZeta (2 * m) * Real.log 2 -
        ∑ j ∈ Icc 1 (m - 1),
          1 / (2 : ℝ) ^ (2 * m + 1 - 2 * j) * oddZeta (2 * j) *
            (riemannZeta ((2 * m + 1 - 2 * j : ℕ) : ℂ)).re := by
  have hhead_oo : HasSum (fun r : ℕ ↦ (1 / 2 * genHarmonic r 1 + Real.log 2) /
      (2 * (r : ℝ) + 1) ^ (2 * m))
      (1 / 2 * (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ (2 * m)) +
        oddZeta (2 * m) * Real.log 2) := by
    have h1 : HasSum (fun r : ℕ ↦ 1 / 2 * (genHarmonic r 1 / (2 * (r : ℝ) + 1) ^ (2 * m)))
        (1 / 2 * ∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ (2 * m)) := by
      have hs := ((summable_genHarmonic_sub_one_div_odd_pow (n := 1) (m := 2 * m)
        le_rfl (by omega)).hasSum).mul_left (1 / 2)
      rw [Nat.cast_one] at hs
      exact hs
    have h2 : HasSum (fun r : ℕ ↦ Real.log 2 / (2 * (r : ℝ) + 1) ^ (2 * m))
        (oddZeta (2 * m) * Real.log 2) :=
      ((hasSum_one_div_two_mul_add_one_pow_oddZeta (n := 2 * m) (by omega)).mul_right
        (Real.log 2)).congr_fun fun _ ↦ by ring
    exact (h1.add h2).congr_fun fun _ ↦ by ring
  have hoo := hurwitzDoubleSum_one_two_mul_eq
    nat_add_one_le_two_mul_add_one nat_add_one_le_two_mul_add_one hm
    hasSum_one_div_two_mul_add_one_sub_two_mul_add_two hhead_oo
  rw [hurwitzDoubleSum_two_mul_add_one le_rfl (by omega)] at hoo
  have hhead_oe : HasSum (fun r : ℕ ↦ oddHarmonic (r + 1) 1 /
      (2 * ((r : ℝ) + 1)) ^ (2 * m))
      (1 / (2 : ℝ) ^ (2 * m) * oddHarmonicEulerSum 1 (2 * m)) := by
    have hs := (summable_oddHarmonicEulerSum (n := 1) (m := 2 * m) le_rfl (by omega)).hasSum
    have h := hs.mul_left (1 / (2 : ℝ) ^ (2 * m))
    rw [← oddHarmonicEulerSum_def, Nat.cast_one] at h
    exact h.congr_fun fun r ↦ by rw [mul_pow]; ring
  have hoe := hurwitzDoubleSum_one_two_mul_eq
    nat_add_one_le_two_mul_add_one nat_add_one_le_two_mul_add_two hm
    hasSum_one_div_two_mul_add_one_sub_two_mul_add_three hhead_oe
  rw [hurwitzDoubleSum_two_mul_add_one_two_mul_add_two le_rfl (by omega),
    hurwitzDoubleSum_two_mul_add_two_two_mul_add_one le_rfl (by omega)] at hoe
  simp only [pow_one, Nat.cast_one] at hoe
  let Woo : ℕ → ℕ → ℝ := hurwitzDoubleSum (fun j : ℕ ↦ 2 * (j : ℝ) + 1)
    (fun r : ℕ ↦ 2 * (r : ℝ) + 1)
  let Weo : ℕ → ℕ → ℝ := hurwitzDoubleSum (fun j : ℕ ↦ 2 * ((j : ℝ) + 1))
    (fun r : ℕ ↦ 2 * (r : ℝ) + 1)
  have hrev_oo : ∑ d ∈ Icc 2 (2 * m - 1), Woo (2 * m + 1 - d) d =
      ∑ d ∈ Icc 2 (2 * m - 1), Woo d (2 * m + 1 - d) := by
    rw [← sum_Icc_two_sub_rev m (fun d ↦ Woo d (2 * m + 1 - d))]
    exact sum_congr rfl fun d hd ↦ by rw [mem_Icc] at hd; congr 2; omega
  have hcomb_sum : (∑ d ∈ Icc 2 (2 * m - 1), Woo (2 * m + 1 - d) d) +
      (∑ d ∈ Icc 2 (2 * m - 1), Weo (2 * m + 1 - d) d) =
      (∑ j ∈ Icc 1 (m - 1),
        1 / (2 : ℝ) ^ (2 * m + 1 - 2 * j) * oddZeta (2 * j) *
          (riemannZeta ((2 * m + 1 - 2 * j : ℕ) : ℂ)).re) +
      ∑ j ∈ Icc 1 (m - 1),
        1 / (2 : ℝ) ^ (2 * j) * oddZeta (2 * m + 1 - 2 * j) *
          (riemannZeta ((2 * j : ℕ) : ℂ)).re := by
    rw [hrev_oo, ← sum_add_distrib]
    have hpair : ∀ d ∈ Icc 2 (2 * m - 1),
        Woo d (2 * m + 1 - d) + Weo (2 * m + 1 - d) d =
          1 / (2 : ℝ) ^ (2 * m + 1 - d) * oddZeta d *
            (riemannZeta ((2 * m + 1 - d : ℕ) : ℂ)).re := fun d hd ↦ by
      rw [mem_Icc] at hd
      exact hurwitzDoubleSum_odd_odd_add_even_odd (u := 2 * m + 1 - d) (v := d)
        (by omega) (by omega)
    rw [sum_congr rfl hpair, sum_Icc_even_add_odd m]
    congr 1
    rw [← sum_Icc_one_sub_rev m (fun j ↦
      1 / (2 : ℝ) ^ (2 * j) * oddZeta (2 * m + 1 - 2 * j) *
        (riemannZeta ((2 * j : ℕ) : ℂ)).re)]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have h1 : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
    have h2 : 2 * m + 1 - 2 * (m - j) = 2 * j + 1 := by omega
    rw [h1, h2]
  have hX : 1 / (2 : ℝ) ^ (2 * m) * oddHarmonicEulerSum 1 (2 * m) =
      1 / 2 * oddZeta (2 * m + 1) -
        ∑ j ∈ Icc 1 (m - 1),
          1 / (2 : ℝ) ^ (2 * j) * oddZeta (2 * m + 1 - 2 * j) *
            (riemannZeta ((2 * j : ℕ) : ℂ)).re := by
    rw [oddHarmonicEulerSum_one_two_mul hm, mul_sub]
    have hlead : 1 / (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (2 * m - 1) * oddZeta (2 * m + 1)) =
        1 / 2 * oddZeta (2 * m + 1) := by
      have hpow_eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * (2 : ℝ) ^ 1 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_eq, pow_one]; field_simp
    rw [hlead]; congr 1
    rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hpow_eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 2 * j) * (2 : ℝ) ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq]; field_simp
  change 1 / (2 : ℝ) ^ (2 * m) * oddHarmonicEulerSum 1 (2 * m) = _ - _ -
    ∑ d ∈ Icc 2 (2 * m - 1), Woo (2 * m + 1 - d) d at hoo
  change oddEulerSum 1 (2 * m) - oddZeta (1 + 2 * m) = _ - _ -
    ∑ d ∈ Icc 2 (2 * m - 1), Weo (2 * m + 1 - d) d at hoe
  rw [add_comm 1 (2 * m)] at hoe
  linarith

/-- For every natural number $m \ge 1$,
$\sum_{k=0}^\infty \frac{h_{k,1}}{(2k + 1)^{2m}} = -\frac{1}{2}\lambda(2m + 1) +
\lambda(2m)\log 2 - \sum_{j=1}^{m-1} \frac{1}{2^{2m+1-2j}}\,\lambda(2j)\,
\mathrm{Re}\,\zeta(2m + 1 - 2j)$. -/
theorem tsum_oddHarmonic_one_div_odd_pow_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, oddHarmonic k 1 / (2 * (k : ℝ) + 1) ^ (2 * m)) =
      -1 / 2 * oddZeta (2 * m + 1) + oddZeta (2 * m) * Real.log 2 -
        ∑ j ∈ Icc 1 (m - 1),
          1 / (2 : ℝ) ^ (2 * m + 1 - 2 * j) * oddZeta (2 * j) *
            (riemannZeta ((2 * m + 1 - 2 * j : ℕ) : ℂ)).re := by
  have h := tsum_oddHarmonic_sub_one_div_odd_pow (n := 1) (m := 2 * m) le_rfl (by omega)
  rw [Nat.cast_one, add_comm 1 (2 * m), oddEulerSum_one_two_mul hm] at h
  linarith

end GeneralEvaluations

/-! ### Explicit Closed-Form Evaluations in Weights 3, 5, 7, and 9 -/

section ExplicitLowWeightEvaluations

private lemma sum_Icc_one_zero (f : ℕ → ℝ) : ∑ j ∈ Icc 1 (1 - 1), f j = 0 := by simp

private lemma sum_Icc_one_one (f : ℕ → ℝ) : ∑ j ∈ Icc 1 (2 - 1), f j = f 1 := by simp

private lemma sum_Icc_one_two (f : ℕ → ℝ) : ∑ j ∈ Icc 1 (3 - 1), f j = f 1 + f 2 := by
  rw [show Icc 1 (3 - 1) = {1, 2} by decide]; simp

private lemma sum_Icc_one_three (f : ℕ → ℝ) : ∑ j ∈ Icc 1 (4 - 1), f j = f 1 + f 2 + f 3 := by
  rw [show Icc 1 (4 - 1) = {1, 2, 3} by decide]; simp [add_assoc]

private lemma sum_Icc_two_two (f : ℕ → ℝ) : ∑ i ∈ Icc 2 (2 * 1), f i = f 2 := by simp

private lemma sum_Icc_two_four (f : ℕ → ℝ) : ∑ i ∈ Icc 2 (2 * 2), f i = f 2 + f 3 + f 4 := by
  rw [show Icc 2 (2 * 2) = {2, 3, 4} by decide]; simp [add_assoc]

private lemma sum_Icc_two_six (f : ℕ → ℝ) :
    ∑ i ∈ Icc 2 (2 * 3), f i = f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Icc 2 (2 * 3) = {2, 3, 4, 5, 6} by decide]; simp [add_assoc]

private lemma sum_Icc_two_eight (f : ℕ → ℝ) :
    ∑ i ∈ Icc 2 (2 * 4), f i = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [show Icc 2 (2 * 4) = {2, 3, 4, 5, 6, 7, 8} by decide]; simp [add_assoc]

/-- Weight-$3$ evaluation of `Harmonic.oddHarmonicEulerSum` at $(1, 2)$. -/
theorem oddHarmonicEulerSum_one_two :
    oddHarmonicEulerSum 1 2 = 7 / 4 * (riemannZeta 3).re := by
  have h := oddHarmonicEulerSum_one_two_mul_riemannZeta (m := 1) le_rfl
  rw [sum_Icc_one_zero] at h; norm_num at h; exact h

/-- Weight-$5$ evaluation of `Harmonic.oddHarmonicEulerSum` at $(1, 4)$. -/
theorem oddHarmonicEulerSum_one_four :
    oddHarmonicEulerSum 1 4 =
      31 / 4 * (riemannZeta 5).re - 7 / 2 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := oddHarmonicEulerSum_one_two_mul_riemannZeta (m := 2) (by omega)
  rw [sum_Icc_one_one] at h; norm_num at h; linarith

/-- Weight-$7$ evaluation of `Harmonic.oddHarmonicEulerSum` at $(1, 6)$. -/
theorem oddHarmonicEulerSum_one_six :
    oddHarmonicEulerSum 1 6 =
      127 / 4 * (riemannZeta 7).re - 31 / 2 * (riemannZeta 2).re * (riemannZeta 5).re -
        7 / 2 * (riemannZeta 4).re * (riemannZeta 3).re := by
  have h := oddHarmonicEulerSum_one_two_mul_riemannZeta (m := 3) (by omega)
  rw [sum_Icc_one_two] at h; norm_num at h; linarith

/-- Weight-$9$ evaluation of `Harmonic.oddHarmonicEulerSum` at $(1, 8)$. -/
theorem oddHarmonicEulerSum_one_eight :
    oddHarmonicEulerSum 1 8 =
      511 / 4 * (riemannZeta 9).re - 127 / 2 * (riemannZeta 2).re * (riemannZeta 7).re -
        31 / 2 * (riemannZeta 4).re * (riemannZeta 5).re -
        7 / 2 * (riemannZeta 6).re * (riemannZeta 3).re := by
  have h := oddHarmonicEulerSum_one_two_mul_riemannZeta (m := 4) (by omega)
  rw [sum_Icc_one_three] at h; norm_num at h; linarith

/-- Weight-$3$ evaluation of `Harmonic.oddEulerSum` at $(1, 2)$. -/
theorem oddEulerSum_one_two :
    oddEulerSum 1 2 =
      7 / 16 * (riemannZeta 3).re + 3 / 4 * (riemannZeta 2).re * Real.log 2 := by
  have h := oddEulerSum_one_two_mul (m := 1) le_rfl
  rw [sum_Icc_one_zero] at h; simp_rw [oddZeta_def] at h; norm_num at h; linarith

/-- Weight-$5$ evaluation of `Harmonic.oddEulerSum` at $(1, 4)$. -/
theorem oddEulerSum_one_four :
    oddEulerSum 1 4 =
      31 / 64 * (riemannZeta 5).re + 15 / 16 * (riemannZeta 4).re * Real.log 2 -
        3 / 32 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := oddEulerSum_one_two_mul (m := 2) (by omega)
  rw [sum_Icc_one_one] at h; simp_rw [oddZeta_def] at h; norm_num at h; linarith

/-- Weight-$7$ evaluation of `Harmonic.oddEulerSum` at $(1, 6)$. -/
theorem oddEulerSum_one_six :
    oddEulerSum 1 6 =
      127 / 256 * (riemannZeta 7).re + 63 / 64 * (riemannZeta 6).re * Real.log 2 -
        3 / 128 * (riemannZeta 2).re * (riemannZeta 5).re -
        15 / 128 * (riemannZeta 4).re * (riemannZeta 3).re := by
  have h := oddEulerSum_one_two_mul (m := 3) (by omega)
  rw [sum_Icc_one_two] at h; simp_rw [oddZeta_def] at h; norm_num at h; linarith

/-- Weight-$9$ evaluation of `Harmonic.oddEulerSum` at $(1, 8)$. -/
theorem oddEulerSum_one_eight :
    oddEulerSum 1 8 =
      511 / 1024 * (riemannZeta 9).re + 255 / 256 * (riemannZeta 8).re * Real.log 2 -
        3 / 512 * (riemannZeta 2).re * (riemannZeta 7).re -
        15 / 512 * (riemannZeta 4).re * (riemannZeta 5).re -
        63 / 512 * (riemannZeta 6).re * (riemannZeta 3).re := by
  have h := oddEulerSum_one_two_mul (m := 4) (by omega)
  rw [sum_Icc_one_three] at h; simp_rw [oddZeta_def] at h; norm_num at h; linarith

/-- Strict-tail pure odd series evaluation at $2m = 2$. -/
theorem tsum_oddHarmonic_one_div_odd_pow_two :
    (∑' k : ℕ, oddHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 2) =
      -7 / 16 * (riemannZeta 3).re + 3 / 4 * (riemannZeta 2).re * Real.log 2 := by
  have h := tsum_oddHarmonic_sub_one_div_odd_pow (n := 1) (m := 2) le_rfl (by omega)
  rw [Nat.cast_one, oddEulerSum_one_two, oddZeta_def] at h; norm_num at h; linarith

/-- Strict-tail pure odd series evaluation at $2m = 4$. -/
theorem tsum_oddHarmonic_one_div_odd_pow_four :
    (∑' k : ℕ, oddHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 4) =
      -31 / 64 * (riemannZeta 5).re + 15 / 16 * (riemannZeta 4).re * Real.log 2 -
        3 / 32 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := tsum_oddHarmonic_sub_one_div_odd_pow (n := 1) (m := 4) le_rfl (by omega)
  rw [Nat.cast_one, oddEulerSum_one_four, oddZeta_def] at h; norm_num at h; linarith

/-- Strict-tail pure odd series evaluation at $2m = 6$. -/
theorem tsum_oddHarmonic_one_div_odd_pow_six :
    (∑' k : ℕ, oddHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 6) =
      -127 / 256 * (riemannZeta 7).re + 63 / 64 * (riemannZeta 6).re * Real.log 2 -
        3 / 128 * (riemannZeta 2).re * (riemannZeta 5).re -
        15 / 128 * (riemannZeta 4).re * (riemannZeta 3).re := by
  have h := tsum_oddHarmonic_sub_one_div_odd_pow (n := 1) (m := 6) le_rfl (by omega)
  rw [Nat.cast_one, oddEulerSum_one_six, oddZeta_def] at h; norm_num at h; linarith

/-- Strict-tail pure odd series evaluation at $2m = 8$. -/
theorem tsum_oddHarmonic_one_div_odd_pow_eight :
    (∑' k : ℕ, oddHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 8) =
      -511 / 1024 * (riemannZeta 9).re + 255 / 256 * (riemannZeta 8).re * Real.log 2 -
        3 / 512 * (riemannZeta 2).re * (riemannZeta 7).re -
        15 / 512 * (riemannZeta 4).re * (riemannZeta 5).re -
        63 / 512 * (riemannZeta 6).re * (riemannZeta 3).re := by
  have h := tsum_oddHarmonic_sub_one_div_odd_pow (n := 1) (m := 8) le_rfl (by omega)
  rw [Nat.cast_one, oddEulerSum_one_eight, oddZeta_def] at h; norm_num at h; linarith

/-- Strict-tail mixed odd-denominator series evaluation at $2m = 2$. -/
theorem tsum_genHarmonic_one_div_odd_pow_two :
    (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 2) =
      7 / 4 * (riemannZeta 3).re - 3 / 2 * (riemannZeta 2).re * Real.log 2 := by
  have h := tsum_genHarmonic_one_div_odd_pow_two_mul (m := 1) le_rfl
  rw [sum_Icc_one_zero] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Strict-tail mixed odd-denominator series evaluation at $2m = 4$. -/
theorem tsum_genHarmonic_one_div_odd_pow_four :
    (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 4) =
      31 / 8 * (riemannZeta 5).re - 15 / 8 * (riemannZeta 4).re * Real.log 2 -
        21 / 16 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := tsum_genHarmonic_one_div_odd_pow_two_mul (m := 2) (by omega)
  rw [sum_Icc_one_one] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Strict-tail mixed odd-denominator series evaluation at $2m = 6$. -/
theorem tsum_genHarmonic_one_div_odd_pow_six :
    (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 6) =
      381 / 64 * (riemannZeta 7).re - 63 / 32 * (riemannZeta 6).re * Real.log 2 -
        93 / 64 * (riemannZeta 2).re * (riemannZeta 5).re -
        105 / 64 * (riemannZeta 4).re * (riemannZeta 3).re := by
  have h := tsum_genHarmonic_one_div_odd_pow_two_mul (m := 3) (by omega)
  rw [sum_Icc_one_two] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Strict-tail mixed odd-denominator series evaluation at $2m = 8$. -/
theorem tsum_genHarmonic_one_div_odd_pow_eight :
    (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 8) =
      511 / 64 * (riemannZeta 9).re - 255 / 128 * (riemannZeta 8).re * Real.log 2 -
        381 / 256 * (riemannZeta 2).re * (riemannZeta 7).re -
        465 / 256 * (riemannZeta 4).re * (riemannZeta 5).re -
        441 / 256 * (riemannZeta 6).re * (riemannZeta 3).re := by
  have h := tsum_genHarmonic_one_div_odd_pow_two_mul (m := 4) (by omega)
  rw [sum_Icc_one_three] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Weight-$3$ evaluation of `Harmonic.genHarmonicOddEulerSum` at $(1, 2)$. -/
theorem genHarmonicOddEulerSum_one_two :
    genHarmonicOddEulerSum 1 2 =
      7 / 4 * (riemannZeta 3).re - 3 / 2 * (riemannZeta 2).re * Real.log 2 +
        3 / 2 * (riemannZeta 2).re - 2 * Real.log 2 := by
  have h := genHarmonicOddEulerSum_one_two_mul (m := 1) le_rfl
  rw [sum_Icc_two_two, sum_Icc_one_zero] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Weight-$5$ evaluation of `Harmonic.genHarmonicOddEulerSum` at $(1, 4)$. -/
theorem genHarmonicOddEulerSum_one_four :
    genHarmonicOddEulerSum 1 4 =
      31 / 8 * (riemannZeta 5).re - 15 / 8 * (riemannZeta 4).re * Real.log 2 -
        21 / 16 * (riemannZeta 2).re * (riemannZeta 3).re +
        15 / 8 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re +
        3 / 2 * (riemannZeta 2).re - 2 * Real.log 2 := by
  have h := genHarmonicOddEulerSum_one_two_mul (m := 2) (by omega)
  rw [sum_Icc_two_four, sum_Icc_one_one] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Weight-$7$ evaluation of `Harmonic.genHarmonicOddEulerSum` at $(1, 6)$. -/
theorem genHarmonicOddEulerSum_one_six :
    genHarmonicOddEulerSum 1 6 =
      381 / 64 * (riemannZeta 7).re - 63 / 32 * (riemannZeta 6).re * Real.log 2 -
        93 / 64 * (riemannZeta 2).re * (riemannZeta 5).re -
        105 / 64 * (riemannZeta 4).re * (riemannZeta 3).re +
        63 / 32 * (riemannZeta 6).re - 31 / 16 * (riemannZeta 5).re +
        15 / 8 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re +
        3 / 2 * (riemannZeta 2).re - 2 * Real.log 2 := by
  have h := genHarmonicOddEulerSum_one_two_mul (m := 3) (by omega)
  rw [sum_Icc_two_six, sum_Icc_one_two] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

/-- Weight-$9$ evaluation of `Harmonic.genHarmonicOddEulerSum` at $(1, 8)$. -/
theorem genHarmonicOddEulerSum_one_eight :
    genHarmonicOddEulerSum 1 8 =
      511 / 64 * (riemannZeta 9).re - 255 / 128 * (riemannZeta 8).re * Real.log 2 -
        381 / 256 * (riemannZeta 2).re * (riemannZeta 7).re -
        465 / 256 * (riemannZeta 4).re * (riemannZeta 5).re -
        441 / 256 * (riemannZeta 6).re * (riemannZeta 3).re +
        255 / 128 * (riemannZeta 8).re - 127 / 64 * (riemannZeta 7).re +
        63 / 32 * (riemannZeta 6).re - 31 / 16 * (riemannZeta 5).re +
        15 / 8 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re +
        3 / 2 * (riemannZeta 2).re - 2 * Real.log 2 := by
  have h := genHarmonicOddEulerSum_one_two_mul (m := 4) (by omega)
  rw [sum_Icc_two_eight, sum_Icc_one_three] at h; rw [h]; simp_rw [oddZeta_def]; norm_num; ring

end ExplicitLowWeightEvaluations

end Harmonic
