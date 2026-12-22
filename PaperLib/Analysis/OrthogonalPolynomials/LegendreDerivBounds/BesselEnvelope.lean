module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp Global Envelope for $\sqrt{z}\, J_1(z)$

Establishes quantitative positivity, derivative sign changes, and the sharp global envelope
$\left|\sqrt{z}\, J_1(z)\right| < \frac{825031}{1000000}$ for all $z \ge 0$, together with a
6-digit sharpness witness near the global maximum $z \approx 2.16587$.

## Main declarations

* `Real.besselJ_one_pos_of_pos_of_le`: strict positivity $0 < J_1(z)$ on $(0, 23 / 10]$.
* `Real.deriv_sqrt_mul_besselJ_one_pos`: strict positivity of
  $\frac{d}{dz}\bigl(\sqrt{z}\, J_1(z)\bigr)$ on $(0, 431 / 200]$.
* `Real.deriv_sqrt_mul_besselJ_one_nine_div_four_neg`: negativity of
  $\frac{d}{dz}\bigl(\sqrt{z}\, J_1(z)\bigr)$ at $z = 9 / 4$.
* `Real.abs_sqrt_mul_besselJ_one_lt`: strict global bound
  $\left|\sqrt{z}\, J_1(z)\right| < 825031 / 1000000$ for all $z \ge 0$.
* `Real.abs_sqrt_mul_besselJ_one_le`: nonstrict global bound
  $\left|\sqrt{z}\, J_1(z)\right| \le 825031 / 1000000$ for all $z \ge 0$.
* `Real.hasDerivAt_sqrt_mul_besselJ_one`,
  `Real.hasDerivAt_sqrt_mul_besselJ_one_deriv`: first- and second-order Liouville derivatives
  for $\sqrt{z}\, J_1(z)$ on $(0, \infty)$.
* `Real.lower_sharpness_sqrt_mul_besselJ_one`: 6-digit sharpness witness
  $82503 / 100000 < \sqrt{1083 / 500}\, J_1(1083 / 500)$.

## References

* Mehdi Hamzehnejad, Mohammad Mehdi Hosseini, Abbas Salemi, *An improved bound on Legendre
  approximation*, arXiv:2207.13477 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

namespace Real

section AlternatingHelpers

private lemma sum_range_le_hasSum_of_pair_nonneg {t : ℕ → ℝ} {S : ℝ} (hs : HasSum t S) (N : ℕ)
    (hpair : ∀ k : ℕ, 0 ≤ t (2 * k + N) + t (2 * k + 1 + N)) :
    ∑ i ∈ Finset.range N, t i ≤ S := by
  have htail : HasSum (fun k : ℕ ↦ t (k + N)) (S - ∑ i ∈ Finset.range N, t i) :=
    (hasSum_nat_add_iff' N).mpr hs
  have hse : Summable (fun k : ℕ ↦ t (2 * k + N)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1 + N)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have htail_eq : S - ∑ i ∈ Finset.range N, t i =
      ∑' k : ℕ, (t (2 * k + N) + t (2 * k + 1 + N)) := by
    rw [← htail.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  have htail_nn : 0 ≤ S - ∑ i ∈ Finset.range N, t i := by
    rw [htail_eq]
    simpa using summable_zero.tsum_le_tsum hpair (hse.add hso)
  linarith

private lemma hasSum_le_sum_range_of_pair_nonpos {t : ℕ → ℝ} {S : ℝ} (hs : HasSum t S) (N : ℕ)
    (hpair : ∀ k : ℕ, t (2 * k + N) + t (2 * k + 1 + N) ≤ 0) :
    S ≤ ∑ i ∈ Finset.range N, t i := by
  have htail : HasSum (fun k : ℕ ↦ t (k + N)) (S - ∑ i ∈ Finset.range N, t i) :=
    (hasSum_nat_add_iff' N).mpr hs
  have hse : Summable (fun k : ℕ ↦ t (2 * k + N)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1 + N)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have htail_eq : S - ∑ i ∈ Finset.range N, t i =
      ∑' k : ℕ, (t (2 * k + N) + t (2 * k + 1 + N)) := by
    rw [← htail.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  have htail_np : S - ∑ i ∈ Finset.range N, t i ≤ 0 := by
    rw [htail_eq]
    simpa using (hse.add hso).tsum_le_tsum hpair summable_zero
  linarith

end AlternatingHelpers

section BesselSeriesBounds

private def besselJ1Term (z : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (z / 2) ^ (2 * j + 1) / (j ! * (j + 1)!)

private lemma hasSum_besselJ_one (z : ℝ) : HasSum (besselJ1Term z) (besselJ 1 z) := by
  have h := hasSum_besselJ_natCast 1 z
  rw [Nat.cast_one] at h
  exact h

private lemma besselJ1Term_succ (z : ℝ) (k : ℕ) :
    besselJ1Term z (k + 1) =
      -((z / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * besselJ1Term z k := by
  dsimp only [besselJ1Term]
  have hpow : (z / 2) ^ (2 * (k + 1) + 1) = (z / 2) ^ (2 * k + 1) * (z / 2) ^ 2 := by
    rw [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
  have hf1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hf2 : ((k + 1 + 1)! : ℝ) = ((k : ℝ) + 2) * ((k + 1)! : ℝ) := by
    rw [show ((k : ℝ) + 2) = (((k + 1 + 1 : ℕ) : ℝ)) by push_cast; ring]
    exact_mod_cast Nat.factorial_succ (k + 1)
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hk1f : ((k + 1)! : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [pow_succ (-1 : ℝ) k, hpow, hf2, hf1]
  field_simp [hkf, hk1f, hk1, hk2]

private lemma besselJ1Term_even_nonneg {z : ℝ} (hz0 : 0 ≤ z) (m : ℕ) :
    0 ≤ besselJ1Term z (2 * m) := by
  dsimp only [besselJ1Term]
  rw [show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul], one_mul]
  positivity

private lemma besselJ1Term_odd_nonpos {z : ℝ} (hz0 : 0 ≤ z) (m : ℕ) :
    besselJ1Term z (2 * m + 1) ≤ 0 := by
  dsimp only [besselJ1Term]
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul], neg_one_mul]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private lemma besselJ1Term_pair_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 23 / 10)
    (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ besselJ1Term z (2 * j) + besselJ1Term z (2 * j + 1) := by
  rw [besselJ1Term_succ]
  have hfac :
      besselJ1Term z (2 * j) +
        -((z / 2) ^ 2 / ((((2 * j : ℕ) : ℝ) + 1) * (((2 * j : ℕ) : ℝ) + 2))) *
          besselJ1Term z (2 * j) =
      besselJ1Term z (2 * j) *
        (1 - (z / 2) ^ 2 / ((((2 * j : ℕ) : ℝ) + 1) * (((2 * j : ℕ) : ℝ) + 2))) := by
    ring
  rw [hfac]
  refine mul_nonneg (besselJ1Term_even_nonneg hz0 j) (sub_nonneg.mpr ?_)
  rw [div_le_one (by positivity)]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  push_cast
  nlinarith [sq_nonneg (z / 2)]

private lemma besselJ1Term_pair_nonpos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 23 / 10) (j : ℕ) :
    besselJ1Term z (2 * j + 1) + besselJ1Term z (2 * j + 2) ≤ 0 := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega]
  nth_rw 2 [besselJ1Term_succ]
  have hfac :
      besselJ1Term z (2 * j + 1) +
        -((z / 2) ^ 2 / ((((2 * j + 1 : ℕ) : ℝ) + 1) * (((2 * j + 1 : ℕ) : ℝ) + 2))) *
          besselJ1Term z (2 * j + 1) =
      besselJ1Term z (2 * j + 1) *
        (1 - (z / 2) ^ 2 / ((((2 * j + 1 : ℕ) : ℝ) + 1) * (((2 * j + 1 : ℕ) : ℝ) + 2))) := by
    ring
  rw [hfac]
  refine mul_nonpos_of_nonpos_of_nonneg (besselJ1Term_odd_nonpos hz0 j) (sub_nonneg.mpr ?_)
  rw [div_le_one (by positivity)]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  push_cast
  nlinarith [sq_nonneg (z / 2)]

/-- Strict positivity $0 < J_1(z)$ on $(0, 23 / 10]$. -/
theorem besselJ_one_pos_of_pos_of_le {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 23 / 10) :
    0 < besselJ 1 z := by
  have hsum := hasSum_besselJ_one z
  have hle := sum_range_le_hasSum_of_pair_nonneg hsum 2 fun k ↦ by
    simpa [Nat.mul_add, add_assoc] using besselJ1Term_pair_nonneg hz0.le hz1 (k + 1) (by omega)
  have hsum2 : ∑ i ∈ Finset.range 2, besselJ1Term z i = z / 2 * (1 - z ^ 2 / 8) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [besselJ1Term]
    norm_num [Nat.factorial]
    ring
  rw [hsum2] at hle
  have hpos : 0 < z / 2 * (1 - z ^ 2 / 8) := mul_pos (half_pos hz0) (by nlinarith)
  linarith

private def besselJ0SubTerm (z : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (4 * (j : ℝ) + 3) * (z / 2) ^ (2 * j) / (4 * (j ! : ℝ) * ((j + 1)! : ℝ))

private lemma hasSum_besselJ0_sub_div {z : ℝ} (hz : z ≠ 0) :
    HasSum (besselJ0SubTerm z) (besselJ 0 z - besselJ 1 z / (2 * z)) := by
  have h0 : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (z / 2) ^ (2 * j) / (j ! * j !)) (besselJ 0 z) := by
    simpa using hasSum_besselJ_natCast 0 z
  have h1 : HasSum (fun j : ℕ ↦ besselJ1Term z j / (2 * z)) (besselJ 1 z / (2 * z)) :=
    (hasSum_besselJ_one z).div_const (2 * z)
  refine (h0.sub h1).congr_fun fun j ↦ ?_
  dsimp only [besselJ0SubTerm, besselJ1Term]
  have hfac : ((j + 1)! : ℝ) = ((j : ℝ) + 1) * (j ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hpow : (z / 2) ^ (2 * j + 1) = (z / 2) ^ (2 * j) * (z / 2) := pow_succ (z / 2) (2 * j)
  have hf : (j ! : ℝ) ≠ 0 := by positivity
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [hpow, hfac]
  field_simp [hz, hf, hj1]
  ring

private lemma besselJ0SubTerm_succ (z : ℝ) (k : ℕ) :
    besselJ0SubTerm z (k + 1) =
      -((4 * (k : ℝ) + 7) * (z / 2) ^ 2 /
          ((4 * (k : ℝ) + 3) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) *
        besselJ0SubTerm z k := by
  dsimp only [besselJ0SubTerm]
  have hpow : (z / 2) ^ (2 * (k + 1)) = (z / 2) ^ (2 * k) * (z / 2) ^ 2 := by
    rw [← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
  have hf1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hf2 : ((k + 1 + 1)! : ℝ) = ((k : ℝ) + 2) * ((k + 1)! : ℝ) := by
    rw [show ((k : ℝ) + 2) = (((k + 1 + 1 : ℕ) : ℝ)) by push_cast; ring]
    exact_mod_cast Nat.factorial_succ (k + 1)
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hk1f : ((k + 1)! : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h4k3 : 4 * (k : ℝ) + 3 ≠ 0 := by positivity
  rw [pow_succ (-1 : ℝ) k, hpow, hf2, hf1]
  push_cast
  field_simp [hkf, hk1f, hk1, hk2, h4k3]
  ring

private lemma besselJ0SubTerm_even_nonneg {z : ℝ} (hz0 : 0 ≤ z) (m : ℕ) :
    0 ≤ besselJ0SubTerm z (2 * m) := by
  dsimp only [besselJ0SubTerm]
  rw [show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul], one_mul]
  positivity

private lemma besselJ0SubTerm_odd_nonpos {z : ℝ} (hz0 : 0 ≤ z) (m : ℕ) :
    besselJ0SubTerm z (2 * m + 1) ≤ 0 := by
  dsimp only [besselJ0SubTerm]
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul], neg_one_mul]
  have hnum : 0 ≤ (4 * ((2 * m + 1 : ℕ) : ℝ) + 3) * (z / 2) ^ (2 * (2 * m + 1)) := by
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma besselJ0SubTerm_pair_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 23 / 10)
    (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ besselJ0SubTerm z (2 * j) + besselJ0SubTerm z (2 * j + 1) := by
  rw [besselJ0SubTerm_succ]
  have hfac :
      besselJ0SubTerm z (2 * j) +
        -((4 * ((2 * j : ℕ) : ℝ) + 7) * (z / 2) ^ 2 /
            ((4 * ((2 * j : ℕ) : ℝ) + 3) * (((2 * j : ℕ) : ℝ) + 1) *
              (((2 * j : ℕ) : ℝ) + 2))) *
          besselJ0SubTerm z (2 * j) =
      besselJ0SubTerm z (2 * j) *
        (1 - (4 * ((2 * j : ℕ) : ℝ) + 7) * (z / 2) ^ 2 /
          ((4 * ((2 * j : ℕ) : ℝ) + 3) * (((2 * j : ℕ) : ℝ) + 1) *
            (((2 * j : ℕ) : ℝ) + 2))) := by
    ring
  rw [hfac]
  refine mul_nonneg (besselJ0SubTerm_even_nonneg hz0 j) (sub_nonneg.mpr ?_)
  rw [div_le_one (by positivity)]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hzn : (z / 2) ^ 2 ≤ (23 / 20 : ℝ) ^ 2 := by nlinarith
  push_cast
  have hnum : (4 * (2 * (j : ℝ)) + 7) * (z / 2) ^ 2 ≤ (8 * (j : ℝ) + 7) * (23 / 20 : ℝ) ^ 2 := by
    nlinarith
  have hden : (8 * (j : ℝ) + 7) * (23 / 20 : ℝ) ^ 2 ≤
      (4 * (2 * (j : ℝ)) + 3) * (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) := by
    have hdiff : (4 * (2 * (j : ℝ)) + 3) * (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) -
        (8 * (j : ℝ) + 7) * (23 / 20 : ℝ) ^ 2 =
        32 * ((j : ℝ) - 1) ^ 3 + 156 * ((j : ℝ) - 1) ^ 2 +
          (11971 / 50 : ℝ) * ((j : ℝ) - 1) + (8973 / 80 : ℝ) := by ring
    nlinarith [sub_nonneg.mpr hj1]
  exact hnum.trans hden

private lemma besselJ0SubTerm_pair_nonpos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 23 / 10) (j : ℕ) :
    besselJ0SubTerm z (2 * j + 1) + besselJ0SubTerm z (2 * j + 2) ≤ 0 := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega]
  nth_rw 2 [besselJ0SubTerm_succ]
  have hfac :
      besselJ0SubTerm z (2 * j + 1) +
        -((4 * ((2 * j + 1 : ℕ) : ℝ) + 7) * (z / 2) ^ 2 /
            ((4 * ((2 * j + 1 : ℕ) : ℝ) + 3) * (((2 * j + 1 : ℕ) : ℝ) + 1) *
              (((2 * j + 1 : ℕ) : ℝ) + 2))) *
          besselJ0SubTerm z (2 * j + 1) =
      besselJ0SubTerm z (2 * j + 1) *
        (1 - (4 * ((2 * j + 1 : ℕ) : ℝ) + 7) * (z / 2) ^ 2 /
          ((4 * ((2 * j + 1 : ℕ) : ℝ) + 3) * (((2 * j + 1 : ℕ) : ℝ) + 1) *
            (((2 * j + 1 : ℕ) : ℝ) + 2))) := by
    ring
  rw [hfac]
  refine mul_nonpos_of_nonpos_of_nonneg (besselJ0SubTerm_odd_nonpos hz0 j) (sub_nonneg.mpr ?_)
  rw [div_le_one (by positivity)]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hzn : (z / 2) ^ 2 ≤ (23 / 20 : ℝ) ^ 2 := by nlinarith
  push_cast
  have hnum : (4 * (2 * (j : ℝ) + 1) + 7) * (z / 2) ^ 2 ≤
      (8 * (j : ℝ) + 11) * (23 / 20 : ℝ) ^ 2 := by
    nlinarith
  have hden : (8 * (j : ℝ) + 11) * (23 / 20 : ℝ) ^ 2 ≤
      (4 * (2 * (j : ℝ) + 1) + 3) * (2 * (j : ℝ) + 1 + 1) * (2 * (j : ℝ) + 1 + 2) := by
    have hdiff : (4 * (2 * (j : ℝ) + 1) + 3) * (2 * (j : ℝ) + 1 + 1) * (2 * (j : ℝ) + 1 + 2) -
        (8 * (j : ℝ) + 11) * (23 / 20 : ℝ) ^ 2 =
        32 * (j : ℝ) ^ 3 + 108 * (j : ℝ) ^ 2 + (5371 / 50 : ℝ) * (j : ℝ) +
          (10981 / 400 : ℝ) := by ring
    nlinarith
  exact hnum.trans hden

/-- First derivative of $t \mapsto \sqrt{t}\, J_1(t)$ on $(0, \infty)$:
$\frac{d}{dt}\bigl(\sqrt{t}\, J_1(t)\bigr) = \sqrt{t}\bigl(J_0(t) - \frac{J_1(t)}{2t}\bigr)$. -/
theorem hasDerivAt_sqrt_mul_besselJ_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ √t * besselJ 1 t)
      (√z * (besselJ 0 z - besselJ 1 z / (2 * z))) z := by
  have hs : √z ≠ 0 := (sqrt_pos.mpr hz).ne'
  have hJ : HasDerivAt (besselJ 1) (1 / z * besselJ 1 z - besselJ 2 z) z := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hasDerivAt_besselJ 1 hz
  refine ((hasDerivAt_sqrt hz.ne').mul hJ).congr_deriv ?_
  have hrec := two_mul_self_mul_besselJ 1 z
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
  field_simp [hz.ne', hs]
  rw [sq_sqrt hz.le]
  linear_combination 2 * z * hrec

private lemma besselJ0_sub_div_pos_of_pos_of_le {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 431 / 200) :
    0 < besselJ 0 z - besselJ 1 z / (2 * z) := by
  have hle := sum_range_le_hasSum_of_pair_nonneg (hasSum_besselJ0_sub_div hz0.ne') 4 fun k ↦ by
    simpa [Nat.mul_add, add_assoc] using
      besselJ0SubTerm_pair_nonneg hz0.le (hz1.trans (by norm_num)) (k + 2) (by omega)
  let u : ℝ := (z / 2) ^ 2
  let u0 : ℝ := ((431 / 200 : ℝ) / 2) ^ 2
  have hu0_val : u0 = (431 / 400 : ℝ) ^ 2 := by dsimp [u0]; norm_num
  have hu0 : u ≤ u0 := by dsimp [u, u0]; nlinarith
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hsum4 : ∑ i ∈ Finset.range 4, besselJ0SubTerm z i =
      3 / 4 - 7 / 8 * u + 11 / 48 * u ^ 2 - 5 / 192 * u ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [besselJ0SubTerm, u]
    norm_num [Nat.factorial]
    ring
  have hpoly : 3 / 4 - 7 / 8 * u0 + 11 / 48 * u0 ^ 2 - 5 / 192 * u0 ^ 3 ≤
      3 / 4 - 7 / 8 * u + 11 / 48 * u ^ 2 - 5 / 192 * u ^ 3 := by
    have hdiff : (3 / 4 - 7 / 8 * u + 11 / 48 * u ^ 2 - 5 / 192 * u ^ 3) -
        (3 / 4 - 7 / 8 * u0 + 11 / 48 * u0 ^ 2 - 5 / 192 * u0 ^ 3) =
        (u0 - u) * (7 / 8 - 11 / 48 * (u + u0) + 5 / 192 * (u ^ 2 + u * u0 + u0 ^ 2)) := by
      ring
    have hfac1 : 0 ≤ u0 - u := sub_nonneg.mpr hu0
    have hfac2 : 0 ≤ 7 / 8 - 11 / 48 * (u + u0) + 5 / 192 * (u ^ 2 + u * u0 + u0 ^ 2) := by
      have hu_add : u + u0 ≤ 2 * (431 / 400 : ℝ) ^ 2 := by rw [← hu0_val]; linarith
      have hu_sq : 0 ≤ u ^ 2 + u * u0 + u0 ^ 2 := by nlinarith
      nlinarith
    linarith [mul_nonneg hfac1 hfac2]
  have hval : 0 < 3 / 4 - 7 / 8 * u0 + 11 / 48 * u0 ^ 2 - 5 / 192 * u0 ^ 3 := by
    rw [hu0_val]; norm_num
  linarith

/-- Strict positivity of $\frac{d}{dz}\bigl(\sqrt{z}\, J_1(z)\bigr)$ on $(0, 431 / 200]$. -/
theorem deriv_sqrt_mul_besselJ_one_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 431 / 200) :
    0 < deriv (fun t ↦ √t * besselJ 1 t) z := by
  rw [(hasDerivAt_sqrt_mul_besselJ_one hz0).deriv]
  exact mul_pos (sqrt_pos.mpr hz0) (besselJ0_sub_div_pos_of_pos_of_le hz0 hz1)

/-- Strict negativity of $\frac{d}{dz}\bigl(\sqrt{z}\, J_1(z)\bigr)$ at $z = 9 / 4$. -/
theorem deriv_sqrt_mul_besselJ_one_nine_div_four_neg :
    deriv (fun t ↦ √t * besselJ 1 t) (9 / 4 : ℝ) < 0 := by
  have h94 : (0 : ℝ) < 9 / 4 := by norm_num
  rw [(hasDerivAt_sqrt_mul_besselJ_one h94).deriv]
  have hle := hasSum_le_sum_range_of_pair_nonpos (hasSum_besselJ0_sub_div h94.ne') 5 fun k ↦ by
    simpa [Nat.mul_add, add_assoc] using
      besselJ0SubTerm_pair_nonpos (by norm_num) (by norm_num) (k + 2)
  have hsum5 : ∑ i ∈ Finset.range 5, besselJ0SubTerm (9 / 4) i < 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    dsimp only [besselJ0SubTerm]
    norm_num [Nat.factorial]
  exact mul_neg_of_pos_of_neg (sqrt_pos.mpr h94) (hle.trans_lt hsum5)

end BesselSeriesBounds

section SoninEnvelope

private lemma besselJ1_431_div_200_le :
    besselJ 1 (431 / 200 : ℝ) ≤ ∑ i ∈ Finset.range 7, besselJ1Term (431 / 200) i := by
  refine hasSum_le_sum_range_of_pair_nonpos (hasSum_besselJ_one (431 / 200)) 7 fun k ↦ ?_
  simpa [Nat.mul_add, add_assoc] using
    besselJ1Term_pair_nonpos (by norm_num) (by norm_num) (k + 3)

private lemma besselJ0_sub_div_431_div_200_le :
    besselJ 0 (431 / 200 : ℝ) - besselJ 1 (431 / 200 : ℝ) / (2 * (431 / 200 : ℝ)) ≤
      ∑ i ∈ Finset.range 7, besselJ0SubTerm (431 / 200) i := by
  refine hasSum_le_sum_range_of_pair_nonpos
    (hasSum_besselJ0_sub_div (by norm_num : (431 / 200 : ℝ) ≠ 0)) 7 fun k ↦ ?_
  simpa [Nat.mul_add, add_assoc] using
    besselJ0SubTerm_pair_nonpos (by norm_num) (by norm_num) (k + 3)

private lemma sonin_energy_at_431_div_200_lt :
    let z0 : ℝ := 431 / 200
    let w : ℝ → ℝ := fun t ↦ √t * besselJ 1 t
    let wp : ℝ → ℝ := fun t ↦ √t * (besselJ 0 t - besselJ 1 t / (2 * t))
    let q : ℝ → ℝ := fun t ↦ 1 - 3 / (4 * t ^ 2)
    (w z0) ^ 2 + (wp z0) ^ 2 / q z0 < (825031 / 1000000 : ℝ) ^ 2 := by
  intro z0 w wp q
  have hz0 : 0 < z0 := by norm_num [z0]
  have hq0 : 0 < q z0 := by norm_num [q, z0]
  have hw0_nn : 0 ≤ besselJ 1 z0 :=
    (besselJ_one_pos_of_pos_of_le hz0 (by norm_num [z0])).le
  have hwp0_nn : 0 ≤ besselJ 0 z0 - besselJ 1 z0 / (2 * z0) :=
    (besselJ0_sub_div_pos_of_pos_of_le hz0 (by norm_num [z0])).le
  have hJ1_hi := besselJ1_431_div_200_le
  have hwp_hi := besselJ0_sub_div_431_div_200_le
  set sJ : ℝ := ∑ i ∈ Finset.range 7, besselJ1Term (431 / 200) i
  set sW : ℝ := ∑ i ∈ Finset.range 7, besselJ0SubTerm (431 / 200) i
  have hsJ_nn : 0 ≤ sJ := hw0_nn.trans hJ1_hi
  have hsW_nn : 0 ≤ sW := hwp0_nn.trans hwp_hi
  have hJ_sq : (besselJ 1 z0) ^ 2 ≤ sJ ^ 2 := by nlinarith
  have hW_sq : (besselJ 0 z0 - besselJ 1 z0 / (2 * z0)) ^ 2 ≤ sW ^ 2 := by nlinarith
  have heq : (w z0) ^ 2 + (wp z0) ^ 2 / q z0 =
      z0 * ((besselJ 1 z0) ^ 2 + (besselJ 0 z0 - besselJ 1 z0 / (2 * z0)) ^ 2 / q z0) := by
    dsimp [w, wp]
    rw [mul_pow, mul_pow, sq_sqrt hz0.le]
    ring
  have hle : (w z0) ^ 2 + (wp z0) ^ 2 / q z0 ≤ z0 * (sJ ^ 2 + sW ^ 2 / q z0) := by
    rw [heq]
    refine mul_le_mul_of_nonneg_left (add_le_add hJ_sq (div_le_div_of_nonneg_right hW_sq hq0.le))
      hz0.le
  have hnum : z0 * (sJ ^ 2 + sW ^ 2 / q z0) < (825031 / 1000000 : ℝ) ^ 2 := by
    dsimp only [z0, q, sJ, sW]
    simp only [Finset.sum_range_succ, besselJ1Term, besselJ0SubTerm]
    norm_num [Nat.factorial]
  exact hle.trans_lt hnum

private lemma hasDerivAt_besselJ_one_second {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ besselJ 0 t - besselJ 1 t / (2 * t))
      ((deriv (besselJ 0) z - (deriv (besselJ 1) z * (2 * z) - besselJ 1 z * 2) / (2 * z) ^ 2))
      z := by
  have h0 : HasDerivAt (besselJ 0) (deriv (besselJ 0) z) z :=
    (hasDerivAt_besselJ 0 hz).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (besselJ 1) (deriv (besselJ 1) z) z :=
    (hasDerivAt_besselJ 1 hz).differentiableAt.hasDerivAt
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 z := by
    simpa using (hasDerivAt_id' z).const_mul (2 : ℝ)
  exact h0.sub (h1.div h2t (mul_ne_zero two_ne_zero hz.ne'))

/-- Liouville second-order ODE for $t \mapsto \sqrt{t}\, J_1(t)$ on $(0, \infty)$:
$\frac{d}{dt}\bigl(\sqrt{t}\,(J_0(t) - \frac{J_1(t)}{2t})\bigr)
  = -\bigl(1 - \frac{3}{4 t^2}\bigr)\sqrt{t}\, J_1(t)$. -/
theorem hasDerivAt_sqrt_mul_besselJ_one_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ √t * (besselJ 0 t - besselJ 1 t / (2 * t)))
      (-(1 - 3 / (4 * z ^ 2)) * (√z * besselJ 1 z)) z := by
  have hs : √z ≠ 0 := (sqrt_pos.mpr hz).ne'
  refine ((hasDerivAt_sqrt hz.ne').mul (hasDerivAt_besselJ_one_second hz)).congr_deriv ?_
  have hd0 : deriv (besselJ 0) z = -besselJ 1 z := by
    simpa using deriv_besselJ 0 hz
  have hd1 : deriv (besselJ 1) z = 1 / z * besselJ 1 z - besselJ 2 z := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using deriv_besselJ 1 hz
  have hrec := two_mul_self_mul_besselJ 1 z
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
  rw [hd0, hd1]
  field_simp [hz.ne', hs]
  rw [sq_sqrt hz.le]
  linear_combination -8 * z * hrec

private lemma hasDerivAt_sqrt_mul_besselJ_one_pair {z : ℝ} (hz : 0 < z) :
    let w : ℝ → ℝ := fun t ↦ √t * besselJ 1 t
    let wp : ℝ → ℝ := fun t ↦ √t * (besselJ 0 t - besselJ 1 t / (2 * t))
    let q : ℝ → ℝ := fun t ↦ 1 - 3 / (4 * t ^ 2)
    HasDerivAt w (wp z) z ∧ HasDerivAt wp (-(q z) * w z) z :=
  ⟨hasDerivAt_sqrt_mul_besselJ_one hz, hasDerivAt_sqrt_mul_besselJ_one_deriv hz⟩

private lemma abs_sqrt_mul_besselJ_one_lt_on_Ici {z : ℝ} (hz : 431 / 200 ≤ z) :
    |√z * besselJ 1 z| < 825031 / 1000000 := by
  let z0 : ℝ := 431 / 200
  let w : ℝ → ℝ := fun t ↦ √t * besselJ 1 t
  let wp : ℝ → ℝ := fun t ↦ √t * (besselJ 0 t - besselJ 1 t / (2 * t))
  let q : ℝ → ℝ := fun t ↦ 1 - 3 / (4 * t ^ 2)
  let Phi : ℝ → ℝ := fun t ↦ (w t) ^ 2 + (wp t) ^ 2 / q t
  have hz0_pos : 0 < z0 := by norm_num [z0]
  have hq_ge : ∀ {t : ℝ}, z0 ≤ t → 1 / 2 ≤ q t := fun {t} ht ↦ by
    have ht0 : 0 < t := hz0_pos.trans_le ht
    dsimp only [z0] at ht
    have hsq : (431 / 200 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
    have hdiv : 3 / (4 * t ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    dsimp [q]; linarith
  have hq_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt q (3 / (2 * t ^ 3)) t := fun {t} ht ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (8 * t) t := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul 4).congr_deriv (by ring)
    have hdiv : HasDerivAt (fun y : ℝ ↦ 3 / (4 * y ^ 2)) (-(3 / (2 * t ^ 3))) t := by
      refine ((hp.inv (by positivity)).const_mul (3 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
      field_simp [ht.ne']
      ring
    simpa [q] using hdiv.const_sub (1 : ℝ)
  have hPhi_deriv : ∀ t ∈ Ici z0,
      HasDerivAt Phi (-((wp t) ^ 2 * (3 / (2 * t ^ 3)) / (q t) ^ 2)) t := fun t ht ↦ by
    have ht0 : 0 < t := hz0_pos.trans_le ht
    have hqt : 0 < q t := lt_of_lt_of_le (by norm_num) (hq_ge ht)
    have hode := hasDerivAt_sqrt_mul_besselJ_one_pair ht0
    have hdw : HasDerivAt (fun y ↦ (w y) ^ 2) (2 * w t * wp t) t :=
      (hode.1.pow 2).congr_deriv (by ring)
    have hdwp : HasDerivAt (fun y ↦ (wp y) ^ 2) (2 * wp t * (-(q t) * w t)) t :=
      (hode.2.pow 2).congr_deriv (by ring)
    have hd_div : HasDerivAt (fun y ↦ (wp y) ^ 2 / q y)
        ((2 * wp t * (-(q t) * w t) * q t - (wp t) ^ 2 * (3 / (2 * t ^ 3))) / (q t) ^ 2) t :=
      hdwp.div (hq_deriv ht0) hqt.ne'
    refine (hdw.add hd_div).congr_deriv ?_
    field_simp [hqt.ne']; ring
  have hPhi_anti : AntitoneOn Phi (Ici z0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici z0) ?_
      (fun t ht ↦ (hPhi_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    · have hw_cont : ContinuousOn w (Ici z0) := fun t ht ↦
        (hasDerivAt_sqrt_mul_besselJ_one (hz0_pos.trans_le ht)).continuousAt.continuousWithinAt
      have hwp_cont : ContinuousOn wp (Ici z0) := fun t ht ↦
        (hasDerivAt_sqrt_mul_besselJ_one_pair
          (hz0_pos.trans_le ht)).2.continuousAt.continuousWithinAt
      have hq_cont : ContinuousOn q (Ici z0) :=
        continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun t ht ↦
          mul_ne_zero four_ne_zero (pow_ne_zero 2 (hz0_pos.trans_le ht).ne'))
      exact (hw_cont.pow 2).add ((hwp_cont.pow 2).div hq_cont fun t ht ↦
        (lt_of_lt_of_le (by norm_num) (hq_ge ht)).ne')
    · have ht0 : 0 < t := hz0_pos.trans_le (interior_subset ht)
      have hqt : 0 < q t := lt_of_lt_of_le (by norm_num) (hq_ge (interior_subset ht))
      have hpos : 0 ≤ (wp t) ^ 2 * (3 / (2 * t ^ 3)) / (q t) ^ 2 := by positivity
      linarith
  have hqz : 0 < q z := lt_of_lt_of_le (by norm_num) (hq_ge hz)
  have hw_sq_lt : (w z) ^ 2 < (825031 / 1000000 : ℝ) ^ 2 := by
    calc (w z) ^ 2
        ≤ Phi z := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hqz.le)
      _ ≤ Phi z0 := hPhi_anti (mem_Ici.mpr le_rfl) hz hz
      _ < (825031 / 1000000 : ℝ) ^ 2 := sonin_energy_at_431_div_200_lt
  rw [← sq_abs (w z)] at hw_sq_lt
  nlinarith [abs_nonneg (w z)]

/-- Global strict envelope $\left|\sqrt{z}\, J_1(z)\right| < \frac{825031}{1000000}$ for all
$z \ge 0$. -/
theorem abs_sqrt_mul_besselJ_one_lt {z : ℝ} (hz : 0 ≤ z) :
    |√z * besselJ 1 z| < 825031 / 1000000 := by
  by_cases hz_big : 431 / 200 ≤ z
  · exact abs_sqrt_mul_besselJ_one_lt_on_Ici hz_big
  · push Not at hz_big
    let w : ℝ → ℝ := fun t ↦ √t * besselJ 1 t
    have hw_cont : ContinuousOn w (Icc 0 (431 / 200)) :=
      continuous_sqrt.continuousOn.mul (by simpa using (continuous_besselJ_natCast 1).continuousOn)
    have hw_mono : MonotoneOn w (Icc 0 (431 / 200)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (431 / 200)) hw_cont ?_ fun t ht ↦ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_sqrt_mul_besselJ_one ht.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        exact (deriv_sqrt_mul_besselJ_one_pos ht.1 ht.2.le).le
    have hw_nn : 0 ≤ w z := by
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp [w]
      · exact mul_nonneg (sqrt_nonneg z)
          (besselJ_one_pos_of_pos_of_le hz_pos (hz_big.le.trans (by norm_num))).le
    have hw_le : w z ≤ w (431 / 200) :=
      hw_mono ⟨hz, hz_big.le⟩ ⟨by norm_num, le_rfl⟩ hz_big.le
    have h431_lt : |w (431 / 200)| < 825031 / 1000000 :=
      abs_sqrt_mul_besselJ_one_lt_on_Ici le_rfl
    rw [abs_of_nonneg hw_nn]
    exact hw_le.trans_lt ((le_abs_self (w (431 / 200))).trans_lt h431_lt)

/-- Global envelope $\left|\sqrt{z}\, J_1(z)\right| \le \frac{825031}{1000000}$ for all
$z \ge 0$. -/
theorem abs_sqrt_mul_besselJ_one_le {z : ℝ} (hz : 0 ≤ z) :
    |√z * besselJ 1 z| ≤ 825031 / 1000000 :=
  (abs_sqrt_mul_besselJ_one_lt hz).le

/-- Sharpness witness for the 6-decimal constant $825031 / 1000000$: at $z = 1083 / 500 = 2.166$,
$82503 / 100000 < \sqrt{z}\, J_1(z)$. -/
theorem lower_sharpness_sqrt_mul_besselJ_one :
    (82503 / 100000 : ℝ) < √(1083 / 500 : ℝ) * besselJ 1 (1083 / 500 : ℝ) := by
  have hsum := hasSum_besselJ_one (1083 / 500 : ℝ)
  have hle := sum_range_le_hasSum_of_pair_nonneg hsum 8 fun k ↦ by
    simpa [Nat.mul_add, add_assoc] using
      besselJ1Term_pair_nonneg (by norm_num) (by norm_num) (k + 4) (by omega)
  have hsq : (82503 / 100000 : ℝ) ^ 2 <
      (1083 / 500 : ℝ) * (∑ i ∈ Finset.range 8, besselJ1Term (1083 / 500) i) ^ 2 := by
    simp only [Finset.sum_range_succ, besselJ1Term]
    norm_num [Nat.factorial]
  have hs8_nn : 0 ≤ ∑ i ∈ Finset.range 8, besselJ1Term (1083 / 500) i := by
    simp only [Finset.sum_range_succ, besselJ1Term]
    norm_num [Nat.factorial]
  have hJ_pos : 0 < besselJ 1 (1083 / 500 : ℝ) :=
    besselJ_one_pos_of_pos_of_le (by norm_num) (by norm_num)
  have hsq_le :
      (82503 / 100000 : ℝ) ^ 2 < (√(1083 / 500 : ℝ) * besselJ 1 (1083 / 500 : ℝ)) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num)]
    exact hsq.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num))
  nlinarith [mul_nonneg (sqrt_nonneg (1083 / 500 : ℝ)) hJ_pos.le]

end SoninEnvelope

end Real

end
