/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries

/-!
# Dyadic Sinc-Power Multipliers and Logarithmic Square Envelopes

This module develops the logarithmic square envelope associated with a nonnegative summable
sequence $t : \mathbb{N} \to \mathbb{R}_{\ge 0}$,
$$\psi_t(y) := \sum_{k=0}^{\infty} \log(1 + t_k^2 y^2),$$
and constructs the Korevaar--Luxemburg dyadic sinc-power entire multiplier
$$M(w) := \prod_{j=0}^{\infty}
  \mathrm{sinc}\!\left(2 e \cdot 2^{-(j + J_0)} i w\right)^{\lceil \psi_t(2^{j+J_0}) \rceil}$$
together with a general infinite sinc-power product `Complex.sincPowerProduct`:
1. **Logarithmic square envelope and dyadic summability** (`Real.logSqEnvelope`):
   square-summability from $\ell^1$ nonnegativity, monotonicity in $|y|$, the pointwise
   dyadic bound $\sum_{j=0}^{\infty} 2^{-j} \log(1 + s^2 4^j) \le 18 s$, and convergence of
   $\sum_{j=0}^{\infty} 2^{-j} \psi_t(2^j)$.
2. **General infinite sinc-power products** (`Complex.sincPowerProduct`):
   compact uniform convergence, locally uniform convergence, entireness on $\mathbb{C}$,
   real-axis positivity $\ge 1$, horizontal exponential-type upper bound, and single-factor
   vertical damping.
3. **Korevaar--Luxemburg dyadic sinc multiplier** (`Complex.dyadicSincMultiplier`):
   arbitrary small exponential type $\alpha > 0$ along $\mathrm{Re} w$ for large $J_0$,
   lower bound $M(x) \ge 1$ on $\mathbb{R}$, and global upper bound
   $\|M(w)\| \le e^{\psi_t(2^{J_0})} \exp(\alpha |\mathrm{Re} w| - \psi_t(|\mathrm{Im} w|))$.
4. **Positive and sharpness witnesses**: geometric witness for $\sum 2^{-j} \psi_t(2^j) < \infty$
   and failure of dyadic convergence for $t_k = (k + 1)^{-1} \in \ell^2 \setminus \ell^1$.

## Main declarations

* `Real.logSqEnvelope`, `Real.logSqEnvelope_def`, `Real.logSqEnvelope_zero`,
  `Real.logSqEnvelope_neg`, `Real.logSqEnvelope_nonneg`, `Real.logSqEnvelope_mono`,
  `Real.summable_dyadic_logSqEnvelope`, `Real.tsum_dyadic_logSqEnvelope_le`,
  `Real.not_summable_dyadic_logSqEnvelope_harmonic`
* `Complex.sincPowerProduct`, `Complex.sincPowerProduct_def`, `Complex.sincPowerProduct_zero`,
  `Complex.sincPowerProduct_neg`, `Complex.hasProdUniformlyOn_sincPowerProduct_compact`,
  `Complex.differentiable_sincPowerProduct`, `Complex.one_le_sincPowerProduct_ofReal`,
  `Complex.norm_sincPowerProduct_le`, `Complex.norm_sincPowerProduct_le_of_factor`
* `Complex.dyadicScale`, `Complex.dyadicExp`, `Complex.dyadicSincMultiplier`,
  `Complex.exists_dyadicSincMultiplier_type_le`, `Complex.differentiable_dyadicSincMultiplier`,
  `Complex.one_le_dyadicSincMultiplier_ofReal`, `Complex.norm_dyadicSincMultiplier_le`

## References

* Elias Zikkos, Gajath Gunatillake, *Hereditary completeness of Exponential systems
  $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral
  Synthesis*, arXiv:2401.01132 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology

/-! ### 1. Logarithmic Square Envelope and Dyadic Convergence -/

namespace Real

section LogSqEnvelope

/-- Square-summability of a nonnegative summable sequence `t : ℕ → ℝ`. -/
lemma summable_sq_of_nonneg_of_summable {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) : Summable (fun k : ℕ ↦ t k ^ 2) := by
  refine (ht.mul_left (∑' m : ℕ, t m)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hle : t k ≤ ∑' m : ℕ, t m := ht.le_tsum k fun m _ ↦ ht0 m
  calc t k ^ 2 = t k * t k := sq _
    _ ≤ (∑' m : ℕ, t m) * t k := mul_le_mul_of_nonneg_right hle (ht0 k)

/-- Logarithmic square envelope `ψ_t(y) = ∑' k, log (1 + t k ^ 2 * y ^ 2)` associated with
`t : ℕ → ℝ` at `y : ℝ`. -/
def logSqEnvelope (t : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (1 + t k ^ 2 * y ^ 2)

/-- Definitional unfolding of `Real.logSqEnvelope`. -/
theorem logSqEnvelope_def (t : ℕ → ℝ) (y : ℝ) :
    logSqEnvelope t y = ∑' k : ℕ, Real.log (1 + t k ^ 2 * y ^ 2) := rfl

/-- At `y = 0`, `Real.logSqEnvelope t 0 = 0`. -/
@[simp, grind =]
theorem logSqEnvelope_zero (t : ℕ → ℝ) : logSqEnvelope t 0 = 0 := by
  simp [logSqEnvelope_def]

/-- Symmetry of `Real.logSqEnvelope`: `logSqEnvelope t (-y) = logSqEnvelope t y`. -/
@[simp, grind =]
theorem logSqEnvelope_neg (t : ℕ → ℝ) (y : ℝ) :
    logSqEnvelope t (-y) = logSqEnvelope t y := by
  simp [logSqEnvelope_def]

/-- Nonnegativity of `Real.logSqEnvelope`. -/
theorem logSqEnvelope_nonneg (t : ℕ → ℝ) (y : ℝ) : 0 ≤ logSqEnvelope t y := by
  rw [logSqEnvelope_def]
  exact tsum_nonneg fun k ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))

/-- Summability of the defining series of `logSqEnvelope t y` whenever `∑ t_k^2 < ∞`. -/
lemma summable_log_one_add_mul_sq {t : ℕ → ℝ} (hsq : Summable (fun k : ℕ ↦ t k ^ 2)) (y : ℝ) :
    Summable (fun k : ℕ ↦ Real.log (1 + t k ^ 2 * y ^ 2)) := by
  refine (hsq.mul_right (y ^ 2)).of_nonneg_of_le
    (fun k ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))) fun k ↦ ?_
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t k ^ 2 * y ^ 2)
  linarith

/-- Monotonicity of `Real.logSqEnvelope` in `|y|`. -/
theorem logSqEnvelope_mono {t : ℕ → ℝ} (hsq : Summable (fun k : ℕ ↦ t k ^ 2)) {y₁ y₂ : ℝ}
    (hy : |y₁| ≤ |y₂|) : logSqEnvelope t y₁ ≤ logSqEnvelope t y₂ := by
  rw [logSqEnvelope_def, logSqEnvelope_def]
  refine (summable_log_one_add_mul_sq hsq y₁).tsum_le_tsum (fun k ↦ ?_)
    (summable_log_one_add_mul_sq hsq y₂)
  refine Real.log_le_log (by positivity) ?_
  have hsq_le : y₁ ^ 2 ≤ y₂ ^ 2 := by
    rw [← sq_abs y₁, ← sq_abs y₂]
    exact pow_le_pow_left₀ (abs_nonneg y₁) hy 2
  nlinarith [sq_nonneg (t k)]

private lemma log_one_add_sq_le_four_sqrt {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u ^ 2) ≤ 4 * Real.sqrt u := by
  let r : ℝ := Real.sqrt u
  have hr : 0 ≤ r := Real.sqrt_nonneg u
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu
  have hr4 : r ^ 4 = u ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = u ^ 2 := by rw [hr2]
  have hpoly : 1 + u ^ 2 ≤ (1 + r) ^ 4 := by
    rw [← hr4]
    have hpow : (1 + r) ^ 4 = 1 + 4 * r + 6 * r ^ 2 + 4 * r ^ 3 + r ^ 4 := by ring
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
    linarith [sq_nonneg r]
  have hlog : Real.log (1 + u ^ 2) ≤ 4 * Real.log (1 + r) := by
    calc Real.log (1 + u ^ 2)
        ≤ Real.log ((1 + r) ^ 4) := Real.log_le_log (by positivity) hpoly
      _ = 4 * Real.log (1 + r) := by rw [Real.log_pow]; norm_num
  have hlin : Real.log (1 + r) ≤ r := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r)
    linarith
  linarith

private lemma inv_sqrt_two_le_three_fourths : (Real.sqrt 2)⁻¹ ≤ (3 / 4 : ℝ) := by
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [inv_le_iff_one_le_mul₀ hsq_pos]
  have hsq : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma sum_dyadic_log_one_add_sq_le {s : ℝ} (hs : 0 ≤ s) (M : ℕ) :
    ∑ j ∈ Finset.range M,
      (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2) ≤ 18 * s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hex : ∃ j : ℕ, 1 < s * (2 : ℝ) ^ j := by
    have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    obtain ⟨j, hj⟩ := (htend.eventually_gt_atTop (1 / s)).exists
    exact ⟨j, (div_lt_iff₀' hs_pos).mp hj⟩
  classical
  let j₀ : ℕ := Nat.find hex
  have hj₀_gt : 1 < s * (2 : ℝ) ^ j₀ := Nat.find_spec hex
  have hj_le : ∀ j : ℕ, j < j₀ → s * (2 : ℝ) ^ j ≤ 1 := fun j hj ↦ by
    have hnot : ¬ (1 < s * (2 : ℝ) ^ j) := Nat.find_min hex hj
    exact not_lt.mp hnot
  let N₀ : ℕ := min M j₀
  have hsplit :
      (∑ j ∈ Finset.range M,
        (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)) =
      (∑ j ∈ Finset.range N₀,
        (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)) +
      (∑ j ∈ Finset.Ico N₀ M,
        (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (min_le_left M j₀)]
  have hhead :
      (∑ j ∈ Finset.range N₀,
        (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)) ≤ 2 * s := by
    rcases Nat.eq_zero_or_pos N₀ with hN0 | hNpos
    · rw [hN0, Finset.range_zero, Finset.sum_empty]
      positivity
    · have hterm : ∀ j ∈ Finset.range N₀,
          (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2) ≤
            s ^ 2 * (2 : ℝ) ^ j := fun j _ ↦ by
        have hlog : Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2) ≤ s ^ 2 * ((2 : ℝ) ^ j) ^ 2 := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)
          linarith
        have h2j : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        calc (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)
            ≤ (2 : ℝ) ^ (-(j : ℤ)) * (s ^ 2 * ((2 : ℝ) ^ j) ^ 2) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = s ^ 2 * (2 : ℝ) ^ j := by
              rw [h2j, sq ((2 : ℝ) ^ j)]
              field_simp [(by positivity : (2 : ℝ) ^ j ≠ 0)]
      have hsum_pow : ∑ j ∈ Finset.range N₀, (2 : ℝ) ^ j < (2 : ℝ) ^ N₀ := by
        have hgeom := geom_sum_mul (2 : ℝ) N₀
        norm_num at hgeom
        linarith
      have hprev : N₀ - 1 < j₀ := lt_of_lt_of_le (Nat.sub_lt hNpos zero_lt_one) (min_le_right M j₀)
      have hs_prev : s * (2 : ℝ) ^ (N₀ - 1) ≤ 1 := hj_le (N₀ - 1) hprev
      have hpowN : (2 : ℝ) ^ N₀ = 2 * (2 : ℝ) ^ (N₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hNpos, pow_succ']
      calc (∑ j ∈ Finset.range N₀,
              (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2))
          ≤ ∑ j ∈ Finset.range N₀, s ^ 2 * (2 : ℝ) ^ j := Finset.sum_le_sum hterm
        _ = s ^ 2 * ∑ j ∈ Finset.range N₀, (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ s ^ 2 * (2 : ℝ) ^ N₀ := mul_le_mul_of_nonneg_left hsum_pow.le (sq_nonneg s)
        _ = 2 * s * (s * (2 : ℝ) ^ (N₀ - 1)) := by rw [hpowN]; ring
        _ ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left hs_prev (by positivity)
        _ = 2 * s := mul_one _
  have htail :
      (∑ j ∈ Finset.Ico N₀ M,
        (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2)) ≤ 16 * s := by
    by_cases hMj : M ≤ j₀
    · have hN0 : N₀ = M := min_eq_left hMj
      rw [hN0, Finset.Ico_self, Finset.sum_empty]
      positivity
    · have hjM : j₀ < M := lt_of_not_ge hMj
      have hN0 : N₀ = j₀ := min_eq_right hjM.le
      rw [hN0]
      have hterm : ∀ j : ℕ,
          (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2) ≤
            4 * Real.sqrt s * (Real.sqrt 2)⁻¹ ^ j := fun j ↦ by
        have harg : s ^ 2 * ((2 : ℝ) ^ j) ^ 2 = (s * (2 : ℝ) ^ j) ^ 2 := by ring
        rw [harg]
        have h4 := log_one_add_sq_le_four_sqrt (by positivity : 0 ≤ s * (2 : ℝ) ^ j)
        have hsqrt : Real.sqrt (s * (2 : ℝ) ^ j) = Real.sqrt s * (Real.sqrt 2) ^ j := by
          rw [Real.sqrt_mul hs_pos.le, sqrt_two_pow]
        have h2j : (2 : ℝ) ^ (-(j : ℤ)) = ((Real.sqrt 2)⁻¹ ^ j) ^ 2 := by
          rw [zpow_neg, zpow_natCast]
          conv_lhs => rw [← Real.sq_sqrt zero_le_two]
          rw [← pow_mul, ← pow_mul, ← inv_pow, mul_comm 2 j]
        calc (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + (s * (2 : ℝ) ^ j) ^ 2)
            ≤ (2 : ℝ) ^ (-(j : ℤ)) * (4 * Real.sqrt (s * (2 : ℝ) ^ j)) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 4 * Real.sqrt s * ((2 : ℝ) ^ (-(j : ℤ)) * (Real.sqrt 2) ^ j) := by
              rw [hsqrt]; ring
          _ = 4 * Real.sqrt s * (Real.sqrt 2)⁻¹ ^ j := by
              congr 1
              rw [h2j, sq, mul_assoc, ← mul_pow,
                inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_pow, mul_one]
      have hinv_j₀ : (Real.sqrt 2)⁻¹ ^ j₀ ≤ Real.sqrt s := by
        have hpow_lt : ((2 : ℝ) ^ j₀)⁻¹ < s := (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr hj₀_gt
        have hsqrt_le : Real.sqrt ((2 : ℝ) ^ j₀)⁻¹ ≤ Real.sqrt s := Real.sqrt_le_sqrt hpow_lt.le
        have heq : Real.sqrt ((2 : ℝ) ^ j₀)⁻¹ = (Real.sqrt 2)⁻¹ ^ j₀ := by
          rw [Real.sqrt_inv, sqrt_two_pow, inv_pow]
        exact heq ▸ hsqrt_le
      have hshift :
          (∑ j ∈ Finset.Ico j₀ M, 4 * Real.sqrt s * (Real.sqrt 2)⁻¹ ^ j) =
            ∑ m ∈ Finset.range (M - j₀),
              4 * Real.sqrt s * ((Real.sqrt 2)⁻¹ ^ j₀ * (Real.sqrt 2)⁻¹ ^ m) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [add_comm j₀ m, pow_add]
        ring
      have hgeo :
          (∑ m ∈ Finset.range (M - j₀), (3 / 4 : ℝ) ^ m) ≤ 4 := by
        have hlt : (3 / 4 : ℝ) < 1 := by norm_num
        have hsum_le := (summable_geometric_of_lt_one (by positivity) hlt).sum_le_tsum
          (Finset.range (M - j₀)) fun _ _ ↦ by positivity
        have hval : (∑' m : ℕ, (3 / 4 : ℝ) ^ m) = 4 := by
          rw [tsum_geometric_of_lt_one (by positivity) hlt]
          norm_num
        linarith
      calc (∑ j ∈ Finset.Ico j₀ M,
              (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + s ^ 2 * ((2 : ℝ) ^ j) ^ 2))
          ≤ ∑ j ∈ Finset.Ico j₀ M, 4 * Real.sqrt s * (Real.sqrt 2)⁻¹ ^ j :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ m ∈ Finset.range (M - j₀),
              4 * Real.sqrt s * ((Real.sqrt 2)⁻¹ ^ j₀ * (Real.sqrt 2)⁻¹ ^ m) := hshift
        _ ≤ ∑ m ∈ Finset.range (M - j₀), 4 * Real.sqrt s * (Real.sqrt s * (3 / 4 : ℝ) ^ m) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hp : (Real.sqrt 2)⁻¹ ^ m ≤ (3 / 4 : ℝ) ^ m :=
              pow_le_pow_left₀ (by positivity) inv_sqrt_two_le_three_fourths m
            gcongr
        _ = 4 * (Real.sqrt s * Real.sqrt s) * ∑ m ∈ Finset.range (M - j₀), (3 / 4 : ℝ) ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
        _ = 4 * s * ∑ m ∈ Finset.range (M - j₀), (3 / 4 : ℝ) ^ m := by
            rw [Real.mul_self_sqrt hs_pos.le]
        _ ≤ 4 * s * 4 := mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 16 * s := by ring
  linarith

private lemma sum_range_tsum_comm {f : ℕ → ℕ → ℝ} (hf : ∀ j : ℕ, Summable (f j)) (M : ℕ) :
    (∑ j ∈ Finset.range M, ∑' k : ℕ, f j k) = ∑' k : ℕ, ∑ j ∈ Finset.range M, f j k := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hsum_M : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range M, f j k) :=
        summable_sum fun j _ ↦ hf j
      rw [← hsum_M.tsum_add (hf M)]
      refine tsum_congr fun k ↦ ?_
      rw [Finset.sum_range_succ]

private lemma sum_dyadic_logSqEnvelope_le {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) (M : ℕ) :
    ∑ j ∈ Finset.range M, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) ≤
      18 * ∑' k : ℕ, t k := by
  have hsq : Summable (fun k : ℕ ↦ t k ^ 2) := summable_sq_of_nonneg_of_summable ht0 ht
  have hswap :
      (∑ j ∈ Finset.range M, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j)) =
        ∑' k : ℕ, ∑ j ∈ Finset.range M,
          (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + t k ^ 2 * ((2 : ℝ) ^ j) ^ 2) := by
    have hmul : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) =
        ∑' k : ℕ, (2 : ℝ) ^ (-(j : ℤ)) * Real.log (1 + t k ^ 2 * ((2 : ℝ) ^ j) ^ 2) := fun j ↦ by
      rw [logSqEnvelope_def, tsum_mul_left]
    simp_rw [hmul]
    exact sum_range_tsum_comm (fun j ↦ (summable_log_one_add_mul_sq hsq ((2 : ℝ) ^ j)).mul_left _) M
  rw [hswap, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ sum_dyadic_log_one_add_sq_le (ht0 k) M) ?_
    (ht.mul_left 18)
  refine (ht.mul_left 18).of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) ?_
  intro k
  exact sum_dyadic_log_one_add_sq_le (ht0 k) M

/-- Summability of the dyadic weighted envelope `j ↦ 2^(-j) * logSqEnvelope t (2^j)` for any
nonnegative summable sequence `t : ℕ → ℝ`. -/
theorem summable_dyadic_logSqEnvelope {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k) (ht : Summable t) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j)) := by
  refine summable_of_sum_le (c := 18 * ∑' k : ℕ, t k)
    (fun j ↦ mul_nonneg (by positivity) (logSqEnvelope_nonneg t _)) fun s ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  calc ∑ j ∈ s, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j)
      ≤ ∑ j ∈ Finset.range M, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun j _ _ ↦
          mul_nonneg (by positivity) (logSqEnvelope_nonneg t _)
    _ ≤ 18 * ∑' k : ℕ, t k := sum_dyadic_logSqEnvelope_le ht0 ht M

/-- Explicit dyadic envelope sum bound `∑' j, 2^(-j) * logSqEnvelope t (2^j) ≤ 18 * ∑' k, t k`. -/
theorem tsum_dyadic_logSqEnvelope_le {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k) (ht : Summable t) :
    ∑' j : ℕ, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) ≤ 18 * ∑' k : ℕ, t k := by
  refine (summable_dyadic_logSqEnvelope ht0 ht).tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  calc ∑ j ∈ s, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j)
      ≤ ∑ j ∈ Finset.range M, (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun j _ _ ↦
          mul_nonneg (by positivity) (logSqEnvelope_nonneg t _)
    _ ≤ 18 * ∑' k : ℕ, t k := sum_dyadic_logSqEnvelope_le ht0 ht M

/-- Geometric positive witness: for `t k = (1 / 2) ^ (k + 1)`, the dyadic weighted logarithmic
square envelope is summable. -/
theorem summable_dyadic_logSqEnvelope_geometric :
    Summable (fun j : ℕ ↦
      (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ j)) :=
  summable_dyadic_logSqEnvelope (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective)

/-- Sharpness witness: for the harmonic sequence `t k = (k + 1)⁻¹` (which belongs to `ℓ² \ ℓ¹`),
`logSqEnvelope t` is finite everywhere, yet `j ↦ 2^(-j) * logSqEnvelope t (2^j)` is not
summable. -/
theorem not_summable_dyadic_logSqEnvelope_harmonic :
    ¬ Summable (fun j : ℕ ↦
      (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) ((2 : ℝ) ^ j)) := by
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hsq : Summable (fun k : ℕ ↦ t k ^ 2) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun k ↦ ?_) |>.summable
    have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp only [t, Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos, inv_pow]
    norm_cast
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hge : ∀ j : ℕ, Real.log 2 ≤ (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) := by
    intro j
    have hsum_k : Summable (fun k : ℕ ↦ Real.log (1 + t k ^ 2 * ((2 : ℝ) ^ j) ^ 2)) :=
      summable_log_one_add_mul_sq hsq ((2 : ℝ) ^ j)
    have hlow : (2 ^ j : ℝ) * Real.log 2 ≤ logSqEnvelope t ((2 : ℝ) ^ j) := by
      have hpart : ∑ k ∈ Finset.range (2 ^ j), Real.log 2 ≤
          ∑ k ∈ Finset.range (2 ^ j), Real.log (1 + t k ^ 2 * ((2 : ℝ) ^ j) ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ Real.log_le_log (by norm_num) ?_
        have hk_lt : k < 2 ^ j := Finset.mem_range.mp hk
        have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast hk_lt
        have hpos : 0 < (k : ℝ) + 1 := by positivity
        have hge1 : 1 ≤ t k * (2 : ℝ) ^ j := by
          dsimp only [t]
          rw [inv_mul_eq_div, one_le_div hpos]
          exact hk1
        nlinarith [sq_nonneg (t k * (2 : ℝ) ^ j - 1)]
      have hcard : ∑ _k ∈ Finset.range (2 ^ j), Real.log 2 = (2 ^ j : ℝ) * Real.log 2 := by
        simp
      have hle_tsum := hsum_k.sum_le_tsum (Finset.range (2 ^ j))
        fun k _ ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      rw [logSqEnvelope_def]
      linarith
    have h2j : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ j = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    calc Real.log 2 = ((2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ j) * Real.log 2 := by rw [h2j, one_mul]
      _ = (2 : ℝ) ^ (-(j : ℤ)) * ((2 ^ j : ℝ) * Real.log 2) := by norm_cast; ring
      _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * logSqEnvelope t ((2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hlim : Real.log 2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall hge)
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end LogSqEnvelope

end Real

/-! ### 2. General Infinite Sinc-Power Products -/

namespace Complex

section SincPowerProduct

/-- Infinite product of integer powers of vertically dilated sinc factors:
`sincPowerProduct r m w =`
`∏' j : ℕ, (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)`. -/
def sincPowerProduct (r : ℕ → ℝ) (m : ℕ → ℕ) (w : ℂ) : ℂ :=
  ∏' j : ℕ, (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)

/-- Definitional unfolding of `Complex.sincPowerProduct`. -/
theorem sincPowerProduct_def (r : ℕ → ℝ) (m : ℕ → ℕ) (w : ℂ) :
    sincPowerProduct r m w =
      ∏' j : ℕ, (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j) :=
  rfl

/-- At `w = 0`, `sincPowerProduct r m 0 = 1`. -/
@[simp, grind =]
theorem sincPowerProduct_zero (r : ℕ → ℝ) (m : ℕ → ℕ) : sincPowerProduct r m 0 = 1 := by
  simp [sincPowerProduct_def]

/-- Evenness of `sincPowerProduct`: `sincPowerProduct r m (-w) = sincPowerProduct r m w`. -/
@[simp]
theorem sincPowerProduct_neg (r : ℕ → ℝ) (m : ℕ → ℕ) (w : ℂ) :
    sincPowerProduct r m (-w) = sincPowerProduct r m w := by
  simp only [sincPowerProduct_def, mul_neg, PaperLib.Complex.sinc_neg]

private lemma norm_pow_sub_one_le {z : ℂ} (m : ℕ) :
    ‖z ^ m - 1‖ ≤ (m : ℝ) * ‖z - 1‖ * (max 1 ‖z‖) ^ m := by
  have htele : z ^ m - 1 = (z - 1) * ∑ p ∈ Finset.range m, z ^ p := by
    have hgeom := geom_sum_mul_neg z m
    linear_combination hgeom
  rw [htele, norm_mul]
  have hsum : ‖∑ p ∈ Finset.range m, z ^ p‖ ≤ (m : ℝ) * (max 1 ‖z‖) ^ m := by
    calc ‖∑ p ∈ Finset.range m, z ^ p‖
        ≤ ∑ p ∈ Finset.range m, ‖z‖ ^ p := by
          simpa only [norm_pow] using norm_sum_le (Finset.range m) (fun p ↦ z ^ p)
      _ ≤ ∑ _p ∈ Finset.range m, (max 1 ‖z‖) ^ m := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_le : p ≤ m := (Finset.mem_range.mp hp).le
          calc ‖z‖ ^ p ≤ (max 1 ‖z‖) ^ p := pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) p
            _ ≤ (max 1 ‖z‖) ^ m := pow_le_pow_right₀ (le_max_left 1 ‖z‖) hp_le
      _ = (m : ℝ) * (max 1 ‖z‖) ^ m := by simp
  calc ‖z - 1‖ * ‖∑ p ∈ Finset.range m, z ^ p‖
      ≤ ‖z - 1‖ * ((m : ℝ) * (max 1 ‖z‖) ^ m) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (m : ℝ) * ‖z - 1‖ * (max 1 ‖z‖) ^ m := by ring

private lemma summable_mul_sq_of_nonneg_of_summable {r : ℕ → ℝ} {m : ℕ → ℕ}
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) :
    Summable (fun j : ℕ ↦ (m j : ℝ) * r j ^ 2) := by
  let S : ℝ := ∑' j : ℕ, (m j : ℝ) * r j
  refine (hsum.mul_right S).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
  by_cases hm : m j = 0
  · simp [hm]
  · have hm1 : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hr_le : r j ≤ S := by
      have h1 : r j ≤ (m j : ℝ) * r j := le_mul_of_one_le_left (hr0 j) hm1
      have h2 : (m j : ℝ) * r j ≤ S :=
        hsum.le_tsum j fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr0 i)
      exact h1.trans h2
    calc (m j : ℝ) * r j ^ 2 = ((m j : ℝ) * r j) * r j := by ring
      _ ≤ ((m j : ℝ) * r j) * S :=
          mul_le_mul_of_nonneg_left hr_le (mul_nonneg (Nat.cast_nonneg _) (hr0 j))

/-- Compact uniform convergence of `Complex.sincPowerProduct r m` on any compact `K ⊆ ℂ` whenever
`∀ j, 0 ≤ r j` and `∑' j, (m j : ℝ) * r j < ∞`. -/
theorem hasProdUniformlyOn_sincPowerProduct_compact {r : ℕ → ℝ} {m : ℕ → ℕ}
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j))
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun j w ↦ (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j))
      (sincPowerProduct r m) K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hKR : ∀ w ∈ K, ‖w‖ ≤ R := fun w hw ↦ by
    have hw0 : dist w 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hw)
    rw [dist_zero_right] at hw0
    exact hw0.trans (le_max_left R₀ 0)
  let S : ℝ := ∑' j : ℕ, (m j : ℝ) * r j
  have hS : 0 ≤ S := tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hr0 j)
  let u : ℕ → ℝ := fun j ↦ (R ^ 2 * Real.exp (S * R)) * ((m j : ℝ) * r j ^ 2)
  have hu : Summable u := (summable_mul_sq_of_nonneg_of_summable hr0 hsum).mul_left _
  have htend : Tendsto (fun j : ℕ ↦ (m j : ℝ) * r j * R) atTop (𝓝 0) := by
    have h0 := hsum.tendsto_atTop_zero
    simpa using h0.mul_const R
  let f : ℕ → ℂ → ℂ :=
    fun j w ↦ (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j) - 1
  have hbound : ∀ᶠ j in atTop, ∀ w ∈ K, ‖f j w‖ ≤ u j := by
    filter_upwards [htend.eventually_le_const zero_lt_one] with j hj w hw
    by_cases hm : m j = 0
    · simp only [f, hm, pow_zero, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · have hm1 : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      let z : ℂ := Complex.I * (r j : ℂ) * w
      have hzn : ‖z‖ ≤ r j * R := by
        calc ‖z‖ = ‖Complex.I‖ * ‖(r j : ℂ)‖ * ‖w‖ := by simp only [z, norm_mul]
          _ = r j * ‖w‖ := by
              rw [Complex.norm_I, one_mul, Complex.norm_of_nonneg (hr0 j)]
          _ ≤ r j * R := mul_le_mul_of_nonneg_left (hKR w hw) (hr0 j)
      have hzn1 : ‖z‖ ≤ 1 := by
        calc ‖z‖ ≤ r j * R := hzn
          _ = 1 * (r j * R) := (one_mul _).symm
          _ ≤ (m j : ℝ) * (r j * R) := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (hr0 j) hR)
          _ = (m j : ℝ) * r j * R := by ring
          _ ≤ 1 := hj
      have hsinc1 : ‖PaperLib.Complex.sinc z - 1‖ ≤ r j ^ 2 * R ^ 2 :=
        (Complex.norm_sinc_sub_one_le hzn1).trans
          (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg z) hzn 2)
      have hzim : |z.im| ≤ r j * R := (Complex.abs_im_le_norm z).trans hzn
      have hmax : max 1 ‖PaperLib.Complex.sinc z‖ ≤ Real.exp (r j * R) := by
        refine max_le (Real.one_le_exp (mul_nonneg (hr0 j) hR)) ?_
        exact (Complex.norm_sinc_le_exp_im z).trans (Real.exp_le_exp.mpr hzim)
      have hpow_max : (max 1 ‖PaperLib.Complex.sinc z‖) ^ (m j) ≤ Real.exp (S * R) := by
        calc (max 1 ‖PaperLib.Complex.sinc z‖) ^ (m j)
            ≤ (Real.exp (r j * R)) ^ (m j) := pow_le_pow_left₀ (by positivity) hmax (m j)
          _ = Real.exp ((m j : ℝ) * r j * R) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp (S * R) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (hsum.le_tsum j fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr0 i)) hR)
      calc ‖f j w‖ = ‖PaperLib.Complex.sinc z ^ (m j) - 1‖ := rfl
        _ ≤ (m j : ℝ) * ‖PaperLib.Complex.sinc z - 1‖ *
            (max 1 ‖PaperLib.Complex.sinc z‖) ^ (m j) :=
            norm_pow_sub_one_le (m j)
        _ ≤ (m j : ℝ) * (r j ^ 2 * R ^ 2) * Real.exp (S * R) := by gcongr
        _ = u j := by dsimp only [u]; ring
  have hcts : ∀ j : ℕ, ContinuousOn (f j) K := fun j ↦ by
    have hcont : Continuous (fun w : ℂ ↦
        (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j) - 1) := by
      refine Continuous.sub (Continuous.pow ?_ (m j)) continuous_const
      exact PaperLib.Complex.continuous_sinc.comp ((continuous_const.mul continuous_id))
    exact hcont.continuousOn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun j w ↦ 1 + f j w) =
      fun j w ↦ (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j) := by
    ext j w; simp [f]
  have h2 : (fun w ↦ ∏' j : ℕ, (1 + f j w)) = sincPowerProduct r m := by
    ext w; simp [f, sincPowerProduct_def]
  rwa [h1, h2] at hprod

/-- Locally uniform convergence of `Complex.sincPowerProduct r m` on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_sincPowerProduct {r : ℕ → ℝ} {m : ℕ → ℕ}
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) :
    HasProdLocallyUniformlyOn
      (fun j w ↦ (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j))
      (sincPowerProduct r m) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK ↦
    hasProdUniformlyOn_sincPowerProduct_compact hr0 hsum hK

/-- Pointwise multipliability of `Complex.sincPowerProduct r m` at every `w : ℂ`. -/
theorem multipliable_sincPowerProduct {r : ℕ → ℝ} {m : ℕ → ℕ}
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) (w : ℂ) :
    Multipliable (fun j : ℕ ↦ (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)) :=
  ⟨sincPowerProduct r m w,
    (hasProdUniformlyOn_sincPowerProduct_compact hr0 hsum isCompact_singleton).hasProd
      (Set.mem_singleton w)⟩

/-- Pointwise `HasProd` witness for `Complex.sincPowerProduct r m w`. -/
theorem hasProd_sincPowerProduct {r : ℕ → ℝ} {m : ℕ → ℕ}
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) (w : ℂ) :
    HasProd (fun j : ℕ ↦ (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j))
      (sincPowerProduct r m w) :=
  (multipliable_sincPowerProduct hr0 hsum w).hasProd

/-- Entireness of `Complex.sincPowerProduct r m` on `ℂ`. -/
theorem differentiable_sincPowerProduct {r : ℕ → ℝ} {m : ℕ → ℕ}
    (hr0 : ∀ j : ℕ, 0 ≤ r j) (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) :
    Differentiable ℂ (sincPowerProduct r m) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_sincPowerProduct hr0 hsum).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Eventually.of_forall fun N ↦ ?_) isOpen_univ
  refine (Differentiable.fun_finsetProd fun j _ ↦ ?_).differentiableOn
  exact (PaperLib.Complex.differentiable_sinc.comp (differentiable_id.const_mul _)).pow (m j)

private lemma sinc_I_mul_real_ge_one (x : ℝ) :
    (PaperLib.Complex.sinc (Complex.I * (x : ℂ))).im = 0 ∧
      1 ≤ (PaperLib.Complex.sinc (Complex.I * (x : ℂ))).re := by
  rw [Complex.sinc_eq_half_integral_exp]
  have hint_eq : (∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * (Complex.I * (x : ℂ)))) =
      ((∫ u in (-1 : ℝ)..1, Real.exp (-(u * x)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : Complex.I * (u : ℂ) * (Complex.I * (x : ℂ)) = ((-(u * x) : ℝ) : ℂ) := by
      push_cast
      calc Complex.I * (u : ℂ) * (Complex.I * (x : ℂ))
          = (Complex.I * Complex.I) * ((u : ℂ) * (x : ℂ)) := by ring
        _ = -(↑u * ↑x) := by rw [Complex.I_mul_I]; ring
    rw [harg, ← Complex.ofReal_exp]
  rw [hint_eq]
  have hprod_eq : (2 : ℂ)⁻¹ * ((∫ u in (-1 : ℝ)..1, Real.exp (-(u * x)) : ℝ) : ℂ) =
      ((2⁻¹ * ∫ u in (-1 : ℝ)..1, Real.exp (-(u * x)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hcont1 : Continuous (fun u : ℝ ↦ Real.exp (-(u * x))) := by fun_prop
  have hcont2 : Continuous (fun u : ℝ ↦ Real.exp (u * x)) := by fun_prop
  have hsplit : (∫ u in (-1 : ℝ)..1, Real.exp (-(u * x))) =
      (∫ u in (-1 : ℝ)..0, Real.exp (-(u * x))) + (∫ u in (0 : ℝ)..1, Real.exp (-(u * x))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable (-1) 0) (hcont1.intervalIntegrable 0 1)).symm
  have hneg : (∫ u in (-1 : ℝ)..0, Real.exp (-(u * x))) =
      ∫ u in (0 : ℝ)..1, Real.exp (u * x) := by
    have hc : (fun u : ℝ ↦ Real.exp (-(u * x))) = fun u : ℝ ↦ Real.exp ((-u) * x) := by
      ext u; rw [neg_mul]
    rw [hc, intervalIntegral.integral_comp_neg (fun u : ℝ ↦ Real.exp (u * x)),
      neg_zero, neg_neg]
  rw [hsplit, hneg, ← intervalIntegral.integral_add
    (hcont2.intervalIntegrable 0 1) (hcont1.intervalIntegrable 0 1)]
  have hge2 : ∫ _u in (0 : ℝ)..1, (2 : ℝ) ≤
      ∫ u in (0 : ℝ)..1, (Real.exp (u * x) + Real.exp (-(u * x))) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((hcont2.add hcont1).intervalIntegrable 0 1) fun u _ ↦ ?_
    have hsq : 0 ≤ (Real.exp (u * x / 2) - Real.exp (-(u * x / 2))) ^ 2 := sq_nonneg _
    have hmul : Real.exp (u * x / 2) * Real.exp (-(u * x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpow1 : Real.exp (u * x / 2) ^ 2 = Real.exp (u * x) := by
      rw [sq, ← Real.exp_add, add_halves]
    have hpow2 : Real.exp (-(u * x / 2)) ^ 2 = Real.exp (-(u * x)) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    linarith
  norm_num at hge2
  linarith

/-- On the real axis `x : ℝ`, `Complex.sincPowerProduct r m (x : ℂ)` is real-valued and `≥ 1`. -/
theorem one_le_sincPowerProduct_ofReal {r : ℕ → ℝ} {m : ℕ → ℕ} (hr0 : ∀ j : ℕ, 0 ≤ r j)
    (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) (x : ℝ) :
    (sincPowerProduct r m (x : ℂ)).im = 0 ∧ 1 ≤ (sincPowerProduct r m (x : ℂ)).re := by
  let a : ℕ → ℝ :=
    fun j ↦ (PaperLib.Complex.sinc (Complex.I * ((r j * x : ℝ) : ℂ))).re ^ (m j)
  have ha_ge : ∀ j : ℕ, 1 ≤ a j := fun j ↦
    one_le_pow₀ (sinc_I_mul_real_ge_one (r j * x)).2
  have hfactor : ∀ j : ℕ,
      (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * (x : ℂ))) ^ (m j) = (a j : ℂ) := fun j ↦ by
    have heq : Complex.I * (r j : ℂ) * (x : ℂ) = Complex.I * ((r j * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    have him : (PaperLib.Complex.sinc (Complex.I * ((r j * x : ℝ) : ℂ))).im = 0 :=
      (sinc_I_mul_real_ge_one (r j * x)).1
    have hre : PaperLib.Complex.sinc (Complex.I * ((r j * x : ℝ) : ℂ)) =
        ((PaperLib.Complex.sinc (Complex.I * ((r j * x : ℝ) : ℂ))).re : ℂ) :=
      Complex.ext rfl him
    conv_lhs => rw [hre]
    rw [← Complex.ofReal_pow]
  have hprod := hasProd_sincPowerProduct hr0 hsum (x : ℂ)
  have hpart : ∀ N : ℕ, (∏ j ∈ Finset.range N,
      (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * (x : ℂ))) ^ (m j)) =
      ((∏ j ∈ Finset.range N, a j : ℝ) : ℂ) := fun N ↦ by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hfactor j
  have htend_im : Tendsto (fun N : ℕ ↦ (∏ j ∈ Finset.range N,
      (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * (x : ℂ))) ^ (m j)).im) atTop
      (𝓝 (sincPowerProduct r m (x : ℂ)).im) :=
    (Complex.continuous_im.tendsto _).comp hprod.tendsto_prod_nat
  have hzero : (fun N : ℕ ↦ (∏ j ∈ Finset.range N,
      (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * (x : ℂ))) ^ (m j)).im) = fun _ ↦ 0 := by
    ext N; rw [hpart N, Complex.ofReal_im]
  rw [hzero] at htend_im
  refine ⟨tendsto_nhds_unique htend_im tendsto_const_nhds, ?_⟩
  have htend_re : Tendsto (fun N : ℕ ↦ (∏ j ∈ Finset.range N,
      (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * (x : ℂ))) ^ (m j)).re) atTop
      (𝓝 (sincPowerProduct r m (x : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hprod.tendsto_prod_nat
  have hge1 : ∀ N : ℕ, 1 ≤ (∏ j ∈ Finset.range N,
      (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * (x : ℂ))) ^ (m j)).re := fun N ↦ by
    rw [hpart N, Complex.ofReal_re]
    calc (1 : ℝ) = ∏ _j ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range N, a j :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ ha_ge j
  exact ge_of_tendsto htend_re (Eventually.of_forall hge1)

private lemma norm_sinc_I_mul_le {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    ‖PaperLib.Complex.sinc (Complex.I * (r : ℂ) * w)‖ ≤ Real.exp (r * |w.re|) := by
  have him : |(Complex.I * (r : ℂ) * w).im| = r * |w.re| := by
    have him' : (Complex.I * (r : ℂ) * w).im = r * w.re := by simp
    rw [him', abs_mul, abs_of_nonneg hr]
  simpa only [him] using Complex.norm_sinc_le_exp_im (Complex.I * (r : ℂ) * w)

/-- Global horizontal strip bound on `Complex.sincPowerProduct r m w`. -/
theorem norm_sincPowerProduct_le {r : ℕ → ℝ} {m : ℕ → ℕ} (hr0 : ∀ j : ℕ, 0 ≤ r j)
    (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) (w : ℂ) :
    ‖sincPowerProduct r m w‖ ≤ Real.exp ((∑' j : ℕ, (m j : ℝ) * r j) * |w.re|) := by
  have hprod := hasProd_sincPowerProduct hr0 hsum w
  have htend : Tendsto
      (fun N : ℕ ↦
        ‖∏ j ∈ Finset.range N, (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)‖)
      atTop (𝓝 ‖sincPowerProduct r m w‖) :=
    (continuous_norm.tendsto _).comp hprod.tendsto_prod_nat
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  rw [norm_prod]
  calc ∏ j ∈ Finset.range N, ‖(PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)‖
      = ∏ j ∈ Finset.range N, ‖PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)‖ ^ (m j) := by
        refine Finset.prod_congr rfl fun j _ ↦ norm_pow _ _
    _ ≤ ∏ j ∈ Finset.range N, (Real.exp (r j * |w.re|)) ^ (m j) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_sinc_I_mul_le (hr0 j) w) (m j)
    _ = ∏ j ∈ Finset.range N, Real.exp ((m j : ℝ) * r j * |w.re|) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.exp_natCast_mul]; ring_nf
    _ = Real.exp ((∑ j ∈ Finset.range N, (m j : ℝ) * r j) * |w.re|) := by
        rw [← Real.exp_sum, Finset.sum_mul]
    _ ≤ Real.exp ((∑' j : ℕ, (m j : ℝ) * r j) * |w.re|) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg w.re))
        exact hsum.sum_le_tsum (Finset.range N) fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr0 j)

/-- Single-factor vertical damping for `Complex.sincPowerProduct`: if some index `j₀` satisfies
`Real.exp 1 ≤ r j₀ * |w.im|`, then `‖sincPowerProduct r m w‖` picks up the factor
`Real.exp (-(m j₀ : ℝ))`. -/
theorem norm_sincPowerProduct_le_of_factor {r : ℕ → ℝ} {m : ℕ → ℕ} (hr0 : ∀ j : ℕ, 0 ≤ r j)
    (hsum : Summable (fun j : ℕ ↦ (m j : ℝ) * r j)) {w : ℂ} {j₀ : ℕ}
    (hj₀ : Real.exp 1 ≤ r j₀ * |w.im|) :
    ‖sincPowerProduct r m w‖ ≤
      Real.exp ((∑' j : ℕ, (m j : ℝ) * r j) * |w.re| - (m j₀ : ℝ)) := by
  have hz_pos : Real.exp 1 ≤ ‖Complex.I * (r j₀ : ℂ) * w‖ := by
    have hnorm : ‖Complex.I * (r j₀ : ℂ) * w‖ = r j₀ * ‖w‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg (hr0 j₀)]
    calc Real.exp 1 ≤ r j₀ * |w.im| := hj₀
      _ ≤ r j₀ * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) (hr0 j₀)
      _ = ‖Complex.I * (r j₀ : ℂ) * w‖ := hnorm.symm
  have hz_ne : Complex.I * (r j₀ : ℂ) * w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos 1) hz_pos)
  have hj₀_fac :
      ‖(PaperLib.Complex.sinc (Complex.I * (r j₀ : ℂ) * w)) ^ (m j₀)‖ ≤
        Real.exp (-(m j₀ : ℝ)) * Real.exp ((m j₀ : ℝ) * r j₀ * |w.re|) := by
    have hs1 : ‖PaperLib.Complex.sinc (Complex.I * (r j₀ : ℂ) * w)‖ ≤
        Real.exp (-1) * Real.exp (r j₀ * |w.re|) := by
      have hinv : ‖Complex.I * (r j₀ : ℂ) * w‖⁻¹ ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_le_inv₀ (norm_pos_iff.mpr hz_ne) (Real.exp_pos 1)]
        exact hz_pos
      have him : |(Complex.I * (r j₀ : ℂ) * w).im| = r j₀ * |w.re| := by
        have him' : (Complex.I * (r j₀ : ℂ) * w).im = r j₀ * w.re := by simp
        rw [him', abs_mul, abs_of_nonneg (hr0 j₀)]
      exact (Complex.norm_sinc_le_inv_mul_exp_im hz_ne).trans
        (by rw [him]; exact mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _))
    calc ‖(PaperLib.Complex.sinc (Complex.I * (r j₀ : ℂ) * w)) ^ (m j₀)‖
        = ‖PaperLib.Complex.sinc (Complex.I * (r j₀ : ℂ) * w)‖ ^ (m j₀) := norm_pow _ _
      _ ≤ (Real.exp (-1) * Real.exp (r j₀ * |w.re|)) ^ (m j₀) :=
          pow_le_pow_left₀ (norm_nonneg _) hs1 (m j₀)
      _ = Real.exp (-(m j₀ : ℝ)) * Real.exp ((m j₀ : ℝ) * r j₀ * |w.re|) := by
          rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 2 <;> ring
  have hprod := hasProd_sincPowerProduct hr0 hsum w
  have htend : Tendsto
      (fun N : ℕ ↦
        ‖∏ j ∈ Finset.range N, (PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)‖)
      atTop (𝓝 ‖sincPowerProduct r m w‖) :=
    (continuous_norm.tendsto _).comp hprod.tendsto_prod_nat
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨j₀ + 1, fun N hN ↦ ?_⟩)
  rw [norm_prod]
  let g : ℕ → ℝ := fun j ↦ if j = j₀ then Real.exp (-(m j₀ : ℝ)) else 1
  have hterm : ∀ j ∈ Finset.range N,
      ‖(PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)‖ ≤
        g j * Real.exp ((m j : ℝ) * r j * |w.re|) := fun j _ ↦ by
    dsimp only [g]
    split_ifs with hj
    · subst hj; exact hj₀_fac
    · rw [one_mul, norm_pow]
      calc ‖PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)‖ ^ (m j)
          ≤ (Real.exp (r j * |w.re|)) ^ (m j) :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sinc_I_mul_le (hr0 j) w) (m j)
        _ = Real.exp ((m j : ℝ) * r j * |w.re|) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hprod_le : ∏ j ∈ Finset.range N,
      ‖(PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)‖ ≤
        (∏ j ∈ Finset.range N, g j) *
          ∏ j ∈ Finset.range N, Real.exp ((m j : ℝ) * r j * |w.re|) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
  have hg_prod : ∏ j ∈ Finset.range N, g j = Real.exp (-(m j₀ : ℝ)) := by
    have hj_mem : j₀ ∈ Finset.range N := Finset.mem_range.mpr hN
    rw [← Finset.mul_prod_erase (Finset.range N) g hj_mem]
    have h1 : g j₀ = Real.exp (-(m j₀ : ℝ)) := by simp [g]
    have h2 : ∏ j ∈ (Finset.range N).erase j₀, g j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
    rw [h1, h2, mul_one]
  have hexp_prod : ∏ j ∈ Finset.range N, Real.exp ((m j : ℝ) * r j * |w.re|) ≤
      Real.exp ((∑' j : ℕ, (m j : ℝ) * r j) * |w.re|) := by
    rw [← Real.exp_sum, ← Finset.sum_mul]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg w.re))
    exact hsum.sum_le_tsum (Finset.range N) fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr0 j)
  calc ∏ j ∈ Finset.range N, ‖(PaperLib.Complex.sinc (Complex.I * (r j : ℂ) * w)) ^ (m j)‖
      ≤ (∏ j ∈ Finset.range N, g j) *
          ∏ j ∈ Finset.range N, Real.exp ((m j : ℝ) * r j * |w.re|) := hprod_le
    _ ≤ Real.exp (-(m j₀ : ℝ)) * Real.exp ((∑' j : ℕ, (m j : ℝ) * r j) * |w.re|) := by
        rw [hg_prod]; exact mul_le_mul_of_nonneg_left hexp_prod (Real.exp_pos _).le
    _ = Real.exp ((∑' j : ℕ, (m j : ℝ) * r j) * |w.re| - (m j₀ : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

end SincPowerProduct

/-! ### 3. Korevaar--Luxemburg Dyadic Sinc Multiplier -/

section DyadicSincMultiplier

/-- Dyadic dilation scales `2 * e * 2^(-(j + J₀))` for the Korevaar--Luxemburg multiplier. -/
def dyadicScale (J₀ j : ℕ) : ℝ :=
  2 * Real.exp 1 * (2 : ℝ) ^ (-((j + J₀ : ℕ) : ℤ))

/-- Dyadic integer exponents `⌈logSqEnvelope t (2^(j + J₀))⌉` for the Korevaar--Luxemburg
multiplier. -/
def dyadicExp (t : ℕ → ℝ) (J₀ j : ℕ) : ℕ :=
  Nat.ceil (Real.logSqEnvelope t ((2 : ℝ) ^ (j + J₀)))

/-- Korevaar--Luxemburg dyadic sinc-power entire multiplier `dyadicSincMultiplier t J₀`. -/
def dyadicSincMultiplier (t : ℕ → ℝ) (J₀ : ℕ) (w : ℂ) : ℂ :=
  sincPowerProduct (dyadicScale J₀) (dyadicExp t J₀) w

/-- Definitional unfolding of `Complex.dyadicSincMultiplier`. -/
theorem dyadicSincMultiplier_def (t : ℕ → ℝ) (J₀ : ℕ) (w : ℂ) :
    dyadicSincMultiplier t J₀ w = sincPowerProduct (dyadicScale J₀) (dyadicExp t J₀) w := rfl

lemma dyadicScale_nonneg (J₀ j : ℕ) : 0 ≤ dyadicScale J₀ j := by
  dsimp only [dyadicScale]
  positivity

private lemma summable_dyadicExp_mul_dyadicScale_zero {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) :
    Summable (fun n : ℕ ↦ (dyadicExp t 0 n : ℝ) * dyadicScale 0 n) := by
  have h1 : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)) * Real.logSqEnvelope t ((2 : ℝ) ^ n)) :=
    Real.summable_dyadic_logSqEnvelope ht0 ht
  have h2 : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) := by
    have hg := summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    refine hg.hasSum.congr_fun (fun n ↦ ?_) |>.summable
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  refine ((h1.add h2).mul_left (2 * Real.exp 1)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (dyadicScale_nonneg 0 n)) fun n ↦ ?_
  have hceil : (dyadicExp t 0 n : ℝ) ≤ Real.logSqEnvelope t ((2 : ℝ) ^ n) + 1 := by
    have hlt := Nat.ceil_lt_add_one (Real.logSqEnvelope_nonneg t ((2 : ℝ) ^ (n + 0)))
    simpa [dyadicExp] using hlt.le
  dsimp only [dyadicScale]
  rw [Nat.add_zero]
  calc (dyadicExp t 0 n : ℝ) * (2 * Real.exp 1 * (2 : ℝ) ^ (-(n : ℤ)))
      ≤ (Real.logSqEnvelope t ((2 : ℝ) ^ n) + 1) * (2 * Real.exp 1 * (2 : ℝ) ^ (-(n : ℤ))) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = 2 * Real.exp 1 *
          ((2 : ℝ) ^ (-(n : ℤ)) * Real.logSqEnvelope t ((2 : ℝ) ^ n) + (2 : ℝ) ^ (-(n : ℤ))) := by
        ring

/-- Summability of the dyadic exponent-scale series `j ↦ dyadicExp t J₀ j * dyadicScale J₀ j`. -/
lemma summable_dyadicExp_mul_dyadicScale {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) (J₀ : ℕ) :
    Summable (fun j : ℕ ↦ (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) := by
  have heq : (fun j : ℕ ↦ (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) =
      fun j : ℕ ↦ (dyadicExp t 0 (j + J₀) : ℝ) * dyadicScale 0 (j + J₀) := by
    ext j
    simp only [dyadicExp, dyadicScale, Nat.add_zero]
  rw [heq]
  exact (summable_nat_add_iff J₀).mpr (summable_dyadicExp_mul_dyadicScale_zero ht0 ht)

/-- For any prescribed `α > 0`, choosing `J₀` sufficiently large makes the exponential type of
`Complex.dyadicSincMultiplier t J₀` at most `α`. -/
theorem exists_dyadicSincMultiplier_type_le {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) {α : ℝ} (hα : 0 < α) :
    ∃ J₀ : ℕ, ∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j ≤ α := by
  let g : ℕ → ℝ := fun n ↦ (dyadicExp t 0 n : ℝ) * dyadicScale 0 n
  have hg : Summable g := summable_dyadicExp_mul_dyadicScale_zero ht0 ht
  have htend : Tendsto (fun J₀ : ℕ ↦ ∑' j : ℕ, g (j + J₀)) atTop (𝓝 0) :=
    tendsto_sum_nat_add g
  obtain ⟨J₀, hJ₀⟩ := (htend.eventually_le_const hα).exists
  refine ⟨J₀, ?_⟩
  have heq : (fun j : ℕ ↦ (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) = fun j : ℕ ↦ g (j + J₀) := by
    ext j
    simp only [g, dyadicExp, dyadicScale, Nat.add_zero]
  rwa [heq]

/-- Entireness of `Complex.dyadicSincMultiplier t J₀` on `ℂ`. -/
theorem differentiable_dyadicSincMultiplier {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) (J₀ : ℕ) :
    Differentiable ℂ (dyadicSincMultiplier t J₀) :=
  differentiable_sincPowerProduct (dyadicScale_nonneg J₀)
    (summable_dyadicExp_mul_dyadicScale ht0 ht J₀)

/-- On the real axis, `Complex.dyadicSincMultiplier t J₀` is real-valued and `≥ 1`. -/
theorem one_le_dyadicSincMultiplier_ofReal {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k)
    (ht : Summable t) (J₀ : ℕ) (x : ℝ) :
    (dyadicSincMultiplier t J₀ (x : ℂ)).im = 0 ∧ 1 ≤ (dyadicSincMultiplier t J₀ (x : ℂ)).re :=
  one_le_sincPowerProduct_ofReal (dyadicScale_nonneg J₀)
    (summable_dyadicExp_mul_dyadicScale ht0 ht J₀) x

/-- Korevaar--Luxemburg vertical damping estimate for `dyadicSincMultiplier`: for every `w : ℂ`,
`‖dyadicSincMultiplier t J₀ w‖ ≤
  exp (logSqEnvelope t (2 ^ J₀)) * exp (B * |w.re| - logSqEnvelope t |w.im|)`,
where `B = ∑' j, dyadicExp t J₀ j * dyadicScale J₀ j`. -/
theorem norm_dyadicSincMultiplier_le {t : ℕ → ℝ} (ht0 : ∀ k : ℕ, 0 ≤ t k) (ht : Summable t)
    (J₀ : ℕ) (w : ℂ) :
    ‖dyadicSincMultiplier t J₀ w‖ ≤
      Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) *
        Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| -
          Real.logSqEnvelope t |w.im|) := by
  have hsq : Summable (fun k : ℕ ↦ t k ^ 2) := Real.summable_sq_of_nonneg_of_summable ht0 ht
  have hsum := summable_dyadicExp_mul_dyadicScale ht0 ht J₀
  by_cases hy : |w.im| < (2 : ℝ) ^ J₀
  · have hmono : Real.logSqEnvelope t |w.im| ≤ Real.logSqEnvelope t ((2 : ℝ) ^ J₀) := by
      refine Real.logSqEnvelope_mono hsq ?_
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ J₀ := by positivity
      rw [abs_abs, abs_of_pos h2pos]
      exact hy.le
    have hnorm := norm_sincPowerProduct_le (dyadicScale_nonneg J₀) hsum w
    calc ‖dyadicSincMultiplier t J₀ w‖
        ≤ Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re|) := hnorm
      _ ≤ Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| +
            (Real.logSqEnvelope t ((2 : ℝ) ^ J₀) - Real.logSqEnvelope t |w.im|)) :=
          Real.exp_le_exp.mpr (le_add_of_nonneg_right (sub_nonneg.mpr hmono))
      _ = Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) *
            Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| -
              Real.logSqEnvelope t |w.im|) := by
          rw [← Real.exp_add]; congr 1; ring
  · have hge : (2 : ℝ) ^ J₀ ≤ |w.im| := le_of_not_gt hy
    have hex : ∃ n : ℕ, |w.im| < (2 : ℝ) ^ (n + J₀) := by
      have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + J₀)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat J₀)
      exact (htend.eventually_gt_atTop |w.im|).exists
    classical
    let n : ℕ := Nat.find hex
    have hn_gt : |w.im| < (2 : ℝ) ^ (n + J₀) := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hn_gt
      linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hkn_gt : |w.im| < (2 : ℝ) ^ (k + 1 + J₀) := by
      simpa [hk_eq, Nat.succ_eq_add_one] using hn_gt
    have hk_le : (2 : ℝ) ^ (k + J₀) ≤ |w.im| := by
      have hk_lt_n : k < n := by omega
      have hnot := Nat.find_min hex hk_lt_n
      exact le_of_not_gt hnot
    have hscale : Real.exp 1 ≤ dyadicScale J₀ (k + 1) * |w.im| := by
      dsimp only [dyadicScale]
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (-((k + 1 + J₀ : ℕ) : ℤ)) = ((2 : ℝ) ^ (k + J₀))⁻¹ := by
        rw [zpow_neg, zpow_natCast, show k + 1 + J₀ = (k + J₀) + 1 by omega, pow_succ]
        field_simp [(by positivity : (2 : ℝ) ^ (k + J₀) ≠ 0)]
      calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
        _ ≤ Real.exp 1 * (((2 : ℝ) ^ (k + J₀))⁻¹ * |w.im|) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
            rw [inv_mul_eq_div, one_le_div (by positivity)]
            exact hk_le
        _ = (2 * Real.exp 1 * (2 : ℝ) ^ (-((k + 1 + J₀ : ℕ) : ℤ))) * |w.im| := by
            calc Real.exp 1 * (((2 : ℝ) ^ (k + J₀))⁻¹ * |w.im|)
                = Real.exp 1 * ((2 : ℝ) * (2 : ℝ) ^ (-((k + 1 + J₀ : ℕ) : ℤ))) * |w.im| := by
                  rw [hpow, mul_assoc]
              _ = (2 * Real.exp 1 * (2 : ℝ) ^ (-((k + 1 + J₀ : ℕ) : ℤ))) * |w.im| := by ring
    have hexp_ge : Real.logSqEnvelope t |w.im| ≤ (dyadicExp t J₀ (k + 1) : ℝ) := by
      have hmono : Real.logSqEnvelope t |w.im| ≤ Real.logSqEnvelope t ((2 : ℝ) ^ (k + 1 + J₀)) := by
        refine Real.logSqEnvelope_mono hsq ?_
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 + J₀) := by positivity
        rw [abs_abs, abs_of_pos h2pos]
        exact hkn_gt.le
      exact hmono.trans (Nat.le_ceil _)
    have hnorm := norm_sincPowerProduct_le_of_factor (dyadicScale_nonneg J₀) hsum hscale
    have hone_le : 1 ≤ Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) :=
      Real.one_le_exp (Real.logSqEnvelope_nonneg t _)
    calc ‖dyadicSincMultiplier t J₀ w‖
        ≤ Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| -
            (dyadicExp t J₀ (k + 1) : ℝ)) := hnorm
      _ ≤ Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| -
            Real.logSqEnvelope t |w.im|) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 * Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| -
            Real.logSqEnvelope t |w.im|) := (one_mul _).symm
      _ ≤ Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) *
            Real.exp ((∑' j : ℕ, (dyadicExp t J₀ j : ℝ) * dyadicScale J₀ j) * |w.re| -
              Real.logSqEnvelope t |w.im|) :=
          mul_le_mul_of_nonneg_right hone_le (Real.exp_pos _).le

end DyadicSincMultiplier

end Complex
