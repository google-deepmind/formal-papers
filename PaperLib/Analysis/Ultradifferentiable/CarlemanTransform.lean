/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Quadratic Endpoint Reduction and Fourier–Laplace Transform on `[0, 1]`

This module provides the one-dimensional harmonic-analysis ingredients for Carleman's
quasianalyticity theorem:

1. **Associated proper factorial weight (`facWeight`)**: For any Denjoy–Carleman weight sequence
   `M`, the sequence `N_k = k! M_k` is always a proper weight sequence (`N_k^{1/k} → ∞`) whose
   step quotients satisfy `weightQuot N (k + 1) = (k + 1) * weightQuot M (k + 1)`.
2. **Quadratic endpoint reduction (`quadMap`)**: Precomposing `g ∈ C^∞([0, 1])` with
   `q(t) = t (1 - t)` produces a smooth function vanishing to infinite order at **both** endpoints
   `0` and `1` whenever `g` vanishes to infinite order at `0`, while preserving `C^M` bounds using
   only monotonicity of `M`.
3. **Entire Fourier–Laplace transform (`flTransform`)**: For `h ∈ C^∞([0, 1])` vanishing to all
   orders at `0` and `1`, `H(z) = ∫_0^1 h(t) e^{-i z t} dt` is entire on `ℂ`, nontrivial whenever
   `h` is nontrivial on `[0, 1]`, and bounded by `A exp(-ω_N(‖z‖ / B))` in `{Im z ≤ 0}`.

## Main declarations

* `Ultradifferentiable.facWeight`, `Ultradifferentiable.isWeightSeq_facWeight`,
  `Ultradifferentiable.isProperWeight_facWeight`: properness and quotient divergence of `k ↦ k! * M
  k`.
* `Ultradifferentiable.quadMap`, `Ultradifferentiable.quad_comp_properties`: closed-form quadratic
  endpoint reduction on `[0, 1]`.
* `Ultradifferentiable.flTransform`, `Ultradifferentiable.differentiable_flTransform`,
  `Ultradifferentiable.exists_flTransform_ne_zero`,
  `Ultradifferentiable.norm_flTransform_le_exp_neg_assocWeight`: entire Fourier–Laplace transform
  and
  its lower-half-plane Carleman decay estimate.

## Source correspondence

* `def:QDC`, `eq:standing-qa`, `rem:QDCbasic-properties`: Fourier–Laplace Carleman transform step.
-/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Nat Real

namespace Ultradifferentiable

@[expose] public section

/-! ### Associated proper weight `N_k = k! * M_k` -/

section FactorialWeight

/-- Factorial-scaled weight sequence `N_k = k! * M_k`. -/
def facWeight (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * M k

theorem facWeight_def (M : ℕ → ℝ) (k : ℕ) :
    facWeight M k = (k.factorial : ℝ) * M k := rfl

@[simp, grind =]
theorem facWeight_apply (M : ℕ → ℝ) (k : ℕ) :
    facWeight M k = (k.factorial : ℝ) * M k := rfl

/-- If `M` is a weight sequence, then `facWeight M` (`k ↦ k! * M k`) is also a weight sequence. -/
theorem isWeightSeq_facWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsWeightSeq (facWeight M) := by
  refine ⟨by simp [facWeight, hM.zero_eq],
    fun j k hjk ↦ mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hjk)) (hM.2.1 hjk)
      (hM.pos j).le (Nat.cast_nonneg _),
    fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfac : (((m + 1).factorial : ℝ)) ^ 2 ≤
      (m.factorial : ℝ) * ((m + 2).factorial : ℝ) := by
    have hnat : (m + 1).factorial * (m + 1).factorial ≤ m.factorial * (m + 2).factorial := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      calc (m + 1) * m.factorial * (m + 1).factorial
          ≤ (m + 2) * m.factorial * (m + 1).factorial := by gcongr; omega
        _ = m.factorial * ((m + 2) * (m + 1).factorial) := by ring
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hMlc := hM.2.2 (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hMlc
  calc (facWeight M (m + 1)) ^ 2
      = ((m + 1).factorial : ℝ) ^ 2 * (M (m + 1)) ^ 2 := by simp [facWeight, mul_pow]
    _ ≤ ((m.factorial : ℝ) * ((m + 2).factorial : ℝ)) * (M m * M (m + 2)) :=
        mul_le_mul hfac hMlc (sq_nonneg _) (by positivity)
    _ = facWeight M m * facWeight M (m + 2) := by simp [facWeight]; ring

/-- Step quotients of `facWeight M` satisfy
`weightQuot (facWeight M) (k + 1) = (k + 1) * weightQuot M (k + 1)`. -/
theorem weightQuot_facWeight (M : ℕ → ℝ) (k : ℕ) :
    weightQuot (facWeight M) (k + 1) = (k + 1 : ℝ) * weightQuot M (k + 1) := by
  simp only [weightQuot_succ, facWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- `facWeight M` is always a proper weight sequence (`(k! * M k)^{1/k} → ∞`), even when `M` is
bounded (such as the analytic weight `M k = 1`). -/
theorem isProperWeight_facWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsProperWeight (facWeight M) := by
  rw [(isWeightSeq_facWeight hM).isProperWeight_iff_tendsto_weightQuot]
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change ((k + 1 : ℕ) : ℝ) ≤ facWeight M (k + 2) / facWeight M (k + 1)
  rw [← weightQuot_succ (facWeight M) (k + 1), weightQuot_facWeight]
  have hge1 : 1 ≤ weightQuot M (k + 2) := by
    rw [weightQuot_succ, one_le_div (hM.pos (k + 1))]
    exact hM.2.1 (Nat.le_succ _)
  calc ((k + 1 : ℕ) : ℝ) ≤ (k + 1 : ℝ) + 1 := by push_cast; linarith
    _ ≤ ((k + 1 : ℕ) + 1 : ℝ) * weightQuot M (k + 2) := by
        push_cast; exact le_mul_of_one_le_right (by positivity) hge1

/-- Quasianalyticity of `M` implies divergence of `∑_k (weightQuot (facWeight M) (k + 1))⁻¹`. -/
theorem not_summable_inv_weightQuot_facWeight {M : ℕ → ℝ} (hM : IsWeightSeq M)
    (hqa : IsQuasianalyticWeight M) :
    ¬ Summable (fun k : ℕ ↦ (weightQuot (facWeight M) (k + 1))⁻¹) := by
  have heq : (fun k : ℕ ↦ (weightQuot (facWeight M) (k + 1))⁻¹) =
      fun k : ℕ ↦ ((k + 1 : ℝ) * weightQuot M (k + 1))⁻¹ :=
    funext fun k ↦ by rw [weightQuot_facWeight]
  rw [heq]
  exact (hM.isQuasianalyticWeight_iff_weightQuot).mp hqa

/-- Truncated quotient-counting lower bound for `assocWeight`: for any `K : ℕ` and `T > 0`,
`∑_{k=1}^K max 0 (log (T / weightQuot N k)) ≤ assocWeight N T`. -/
theorem sum_max_log_le_assocWeight {N : ℕ → ℝ} (hN : IsWeightSeq N) (hp : IsProperWeight N)
    (K : ℕ) {T : ℝ} (hT : 0 < T) :
    ∑ k ∈ Finset.Icc 1 K, max (0 : ℝ) (Real.log (T / weightQuot N k)) ≤ assocWeight N T := by
  rw [hN.assocWeight_eq_sum_quotCount hp hT]
  have hsub : (Finset.Icc 1 K).filter (fun k ↦ weightQuot N k ≤ T) ⊆
      Finset.Icc 1 (quotCount N T) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1.1, (hN.le_quotCount_iff hp T hk.1.1).mpr hk.2⟩
  calc ∑ k ∈ Finset.Icc 1 K, max (0 : ℝ) (Real.log (T / weightQuot N k))
      = ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ weightQuot N k ≤ T),
          Real.log (T / weightQuot N k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpos : 0 < weightQuot N k := hN.weightQuot_pos k
        by_cases hle : weightQuot N k ≤ T
        · simp [hle, max_eq_right (Real.log_nonneg ((one_le_div hpos).mpr hle))]
        · push Not at hle
          simp [hle.not_ge, max_eq_left
            (Real.log_nonpos (div_nonneg hT.le hpos.le) ((div_le_one hpos).mpr hle.le))]
    _ ≤ ∑ k ∈ Finset.Icc 1 (quotCount N T), Real.log (T / weightQuot N k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
        simp only [Finset.mem_Icc] at hk
        exact Real.log_nonneg
          ((one_le_div (hN.weightQuot_pos k)).mpr ((hN.le_quotCount_iff hp T hk.1).mp hk.2))

end FactorialWeight

/-! ### Quadratic composition `q(t) = t * (1 - t)` on `[0, 1]` -/

section QuadraticComp

/-- Symmetric quadratic map `q(t) = t * (1 - t)` mapping `[0, 1]` onto `[0, 1/4]` and sending both
endpoints `0` and `1` to `0`. -/
def quadMap (t : ℝ) : ℝ := t * (1 - t)

theorem quadMap_def (t : ℝ) : quadMap t = t * (1 - t) := rfl

@[simp, grind =]
theorem quadMap_apply (t : ℝ) : quadMap t = t * (1 - t) := rfl

/-- `quadMap` maps `[0, 1]` into `[0, 1]`. -/
theorem quadMap_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadMap t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2), ?_⟩
  rw [quadMap_def]
  nlinarith [sq_nonneg (t - 1 / 2)]

private noncomputable def quadDerivSum (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    ((-1 : ℝ) ^ j * (n.factorial : ℝ) / ((j.factorial : ℝ) * ((n - 2 * j).factorial : ℝ))) *
      (1 - 2 * t) ^ (n - 2 * j) * iteratedDerivWithin (n - j) g (Set.Icc 0 1) (quadMap t)

private lemma quad_coeff_rec {n j : ℕ} (hj1 : 1 ≤ j) (h2j : 2 * j ≤ n + 1) :
    -2 * ((n - 2 * (j - 1) : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (j - 1) * (n.factorial : ℝ) /
          (((j - 1).factorial : ℝ) * ((n - 2 * (j - 1)).factorial : ℝ))) +
      (if 2 * j ≤ n then
        (-1 : ℝ) ^ j * (n.factorial : ℝ) / ((j.factorial : ℝ) * ((n - 2 * j).factorial : ℝ))
      else 0) =
    (-1 : ℝ) ^ j * ((n + 1).factorial : ℝ) /
      ((j.factorial : ℝ) * ((n + 1 - 2 * j).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsub1 : n - 2 * m = (n + 1 - 2 * (m + 1)) + 1 := by omega
  have hterm1 : -2 * ((n - 2 * m : ℕ) : ℝ) *
      ((-1 : ℝ) ^ m * (n.factorial : ℝ) /
        ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ))) =
      (-1 : ℝ) ^ (m + 1) * (n.factorial : ℝ) * (2 * (m + 1 : ℝ)) /
        (((m + 1).factorial : ℝ) * ((n + 1 - 2 * (m + 1)).factorial : ℝ)) := by
    rw [hsub1, Nat.factorial_succ (n + 1 - 2 * (m + 1)), Nat.factorial_succ m, pow_succ]
    push_cast
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : ((n + 1 - 2 * (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
    have hk1_ne : ((n + 1 - 2 * (m + 1) : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne, hk_ne, hm1_ne, hk1_ne]
  rw [hterm1]
  by_cases hle : 2 * (m + 1) ≤ n
  · simp only [hle, ↓reduceIte]
    have hsub2 : n + 1 - 2 * (m + 1) = (n - 2 * (m + 1)) + 1 := by omega
    rw [hsub2, Nat.factorial_succ (n - 2 * (m + 1)), Nat.factorial_succ n]
    push_cast
    have hm1_ne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : ((n - 2 * (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1_ne : ((n - 2 * (m + 1) : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    have hn_cast : ((n - 2 * (m + 1) : ℕ) : ℝ) = (n : ℝ) - 2 * ((m : ℝ) + 1) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    field_simp [hm1_ne, hk_ne, hk1_ne]
    rw [hn_cast]
    ring
  · simp only [hle, ↓reduceIte, add_zero]
    have hn_eq : n + 1 = 2 * (m + 1) := by omega
    rw [Nat.factorial_succ n]
    have hcast : ((n : ℝ) + 1) = 2 * ((m : ℝ) + 1) := by exact_mod_cast hn_eq
    push_cast
    rw [hcast]
    ring

private lemma hasDerivWithinAt_quadDerivSum {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (quadDerivSum g n) (quadDerivSum g (n + 1) t) (Set.Icc 0 1) t := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let c : ℕ → ℕ → ℝ := fun m j ↦
    (-1 : ℝ) ^ j * (m.factorial : ℝ) / ((j.factorial : ℝ) * ((m - 2 * j).factorial : ℝ))
  have hterm : ∀ j ∈ Finset.range (n / 2 + 1),
      HasDerivWithinAt
        (fun s ↦ c n j * (1 - 2 * s) ^ (n - 2 * j) *
          iteratedDerivWithin (n - j) g (Set.Icc 0 1) (quadMap s))
        (c n j * ((if 1 ≤ n - 2 * j then
            -2 * ((n - 2 * j : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * j - 1) else 0) *
            iteratedDerivWithin (n - j) g (Set.Icc 0 1) (quadMap t) +
          (1 - 2 * t) ^ (n - 2 * j) *
            (iteratedDerivWithin (n - j + 1) g (Set.Icc 0 1) (quadMap t) * (1 - 2 * t))))
        (Set.Icc 0 1) t := by
    intro j _
    have hpow : HasDerivWithinAt (fun s : ℝ ↦ (1 - 2 * s) ^ (n - 2 * j))
        (if 1 ≤ n - 2 * j then
          -2 * ((n - 2 * j : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * j - 1) else 0)
        (Set.Icc 0 1) t := by
      rcases Nat.eq_zero_or_pos (n - 2 * j) with h0 | hpos
      · rw [h0]; simpa using hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)
      · have h1 : 1 ≤ n - 2 * j := hpos
        simp only [h1, ↓reduceIte]
        have hdlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
          have hd0 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 : ℝ))
          have hfeq : ((fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ 2 * id y) = fun s : ℝ ↦ 1 - 2 * s :=
            funext fun _ ↦ rfl
          have hveq : (0 : ℝ) - 2 * 1 = -2 := by norm_num
          exact hfeq ▸ hveq ▸ hd0
        have hdp := hdlin.pow (n - 2 * j)
        have hval : ((n - 2 * j : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * j - 1) * (-2) =
            -2 * ((n - 2 * j : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * j - 1) := by ring
        exact (hval ▸ hdp).hasDerivWithinAt
    have hquad : HasDerivWithinAt quadMap (1 - 2 * t) (Set.Icc 0 1) t := by
      have hd : HasDerivAt quadMap (1 - 2 * t) t := by
        have h1 := hasDerivAt_id t
        have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          have hd0 := (hasDerivAt_const t (1 : ℝ)).sub h1
          have hfeq : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun s : ℝ ↦ 1 - s := funext fun _ ↦ rfl
          have hveq : (0 : ℝ) - 1 = -1 := by norm_num
          exact hfeq ▸ hveq ▸ hd0
        have hm := h1.mul h2
        have hfun : (fun x ↦ id x * (1 - x)) = quadMap := rfl
        have hval : 1 * (1 - t) + id t * (-1) = 1 - 2 * t := by simp; ring
        exact hfun ▸ hval ▸ hm
      exact hd.hasDerivWithinAt
    have hg_diff : HasDerivWithinAt (iteratedDerivWithin (n - j) g (Set.Icc 0 1))
        (iteratedDerivWithin (n - j + 1) g (Set.Icc 0 1) (quadMap t))
        (Set.Icc 0 1) (quadMap t) := by
      rw [iteratedDerivWithin_succ]
      have hlt : ((n - j : ℕ) : WithTop ℕ∞) < ∞ :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)
      exact (hg.differentiableOn_iteratedDerivWithin hlt hud
        (quadMap t) (quadMap_mem_Icc ht)).hasDerivWithinAt
    have hcomp := hg_diff.comp t hquad (fun s hs ↦ quadMap_mem_Icc hs)
    have hmul := (hpow.mul hcomp).const_mul (c n j)
    refine hmul.congr (fun s _ ↦ by dsimp; ring) (by dsimp; ring)
  have hsum := HasDerivWithinAt.sum hterm
  have hfun_eq : (∑ i ∈ Finset.range (n / 2 + 1), fun s : ℝ ↦
      c n i * (1 - 2 * s) ^ (n - 2 * i) *
        iteratedDerivWithin (n - i) g (Set.Icc 0 1) (quadMap s)) = quadDerivSum g n := by
    ext s; simp [quadDerivSum, c]
  rw [hfun_eq] at hsum
  convert hsum using 1
  symm
  let F : ℕ → ℝ := fun k ↦
    (1 - 2 * t) ^ (n + 1 - 2 * k) *
      iteratedDerivWithin (n + 1 - k) g (Set.Icc 0 1) (quadMap t)
  have hsplit :
      ∑ x ∈ Finset.range (n / 2 + 1),
        c n x * ((if 1 ≤ n - 2 * x then
            -2 * ((n - 2 * x : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * x - 1) else 0) *
            iteratedDerivWithin (n - x) g (Set.Icc 0 1) (quadMap t) +
          (1 - 2 * t) ^ (n - 2 * x) *
            (iteratedDerivWithin (n - x + 1) g (Set.Icc 0 1) (quadMap t) * (1 - 2 * t))) =
      (∑ x ∈ (Finset.range (n / 2 + 1)).filter (fun x ↦ 1 ≤ n - 2 * x),
        (-2 * ((n - 2 * x : ℕ) : ℝ) * c n x) * F (x + 1)) +
      (∑ x ∈ Finset.range (n / 2 + 1), c n x * F x) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : 1 ≤ n - 2 * x
      · have he1 : n - 2 * x - 1 = n + 1 - 2 * (x + 1) := by omega
        have he2 : n - x = n + 1 - (x + 1) := by omega
        simp only [h1, ↓reduceIte, F, he1, he2]; ring
      · simp [h1]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : 2 * x ≤ n := by have := Finset.mem_range.mp hx; omega
      have he1 : (n - 2 * x) + 1 = n + 1 - 2 * x := by omega
      have he2 : n - x + 1 = n + 1 - x := by omega
      simp only [F, ← he1, ← he2, pow_succ]; ring
  rw [hsplit]
  have hs1 : ∑ x ∈ (Finset.range (n / 2 + 1)).filter (fun x ↦ 1 ≤ n - 2 * x),
        (-2 * ((n - 2 * x : ℕ) : ℝ) * c n x) * F (x + 1) =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        (if 1 ≤ k then -2 * ((n - 2 * (k - 1) : ℕ) : ℝ) * c n (k - 1) else 0) * F k := by
    symm
    have hite : ∀ k ∈ Finset.range ((n + 1) / 2 + 1),
        (if 1 ≤ k then -2 * ((n - 2 * (k - 1) : ℕ) : ℝ) * c n (k - 1) else 0) * F k =
          if 1 ≤ k then (-2 * ((n - 2 * (k - 1) : ℕ) : ℝ) * c n (k - 1)) * F k else 0 :=
      fun _ _ ↦ by rw [ite_mul, zero_mul]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_filter] at hk₁ hk₂; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      exact ⟨x + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_filter] at hk; rw [Nat.sub_add_cancel hk.2]
  have hs2 : ∑ x ∈ Finset.range (n / 2 + 1), c n x * F x =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1), (if 2 * k ≤ n then c n k else 0) * F k := by
    symm
    have hite : ∀ k ∈ Finset.range ((n + 1) / 2 + 1),
        (if 2 * k ≤ n then c n k else 0) * F k = if 2 * k ≤ n then c n k * F k else 0 :=
      fun _ _ ↦ by rw [ite_mul, zero_mul]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    have hfilt : (Finset.range ((n + 1) / 2 + 1)).filter (fun k ↦ 2 * k ≤ n) =
        Finset.range (n / 2 + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  dsimp only [quadDerivSum, c]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← add_mul]
  have hk_le : 2 * k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
  by_cases hk1 : 1 ≤ k
  · simp only [hk1, ↓reduceIte]
    rw [quad_coeff_rec hk1 hk_le]
    dsimp [F]; ring
  · have hk0 : k = 0 := by omega
    subst hk0
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1_ne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [F, div_self hn_ne, div_self hn1_ne]

private lemma iteratedDerivWithin_quad_comp {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1)) :
    ∀ (n : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin n (g ∘ quadMap) (Set.Icc 0 1) t = quadDerivSum g n t
  | 0, _, _ => by simp [quadDerivSum]
  | n + 1, t, ht => by
    rw [iteratedDerivWithin_succ]
    have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    have hcongr : derivWithin (iteratedDerivWithin n (g ∘ quadMap) (Set.Icc 0 1)) (Set.Icc 0 1) t =
        derivWithin (quadDerivSum g n) (Set.Icc 0 1) t :=
      derivWithin_congr (fun s hs ↦ iteratedDerivWithin_quad_comp hg n s hs)
        (iteratedDerivWithin_quad_comp hg n t ht)
    rw [hcongr]
    exact (hasDerivWithinAt_quadDerivSum hg n ht).derivWithin hud

/-- Quadratic endpoint reduction: if `g ∈ C^∞([0, 1])` has `C^M` bounds and vanishes to infinite
order at `0`, then `g ∘ quadMap` is `C^∞([0, 1])`, vanishes to infinite order at **both** `0` and
`1`, and satisfies `C^M` bounds with geometric constant `4 * max B 1`. -/
theorem quad_comp_properties {M : ℕ → ℝ} (hM : IsWeightSeq M) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbd : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k g (Set.Icc 0 1) s| ≤ A * B ^ k * (k.factorial : ℝ) * M k)
    (hzero : ∀ k : ℕ, iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0) :
    ContDiffOn ℝ ∞ (g ∘ quadMap) (Set.Icc 0 1) ∧
      (∀ k : ℕ, iteratedDerivWithin k (g ∘ quadMap) (Set.Icc 0 1) 0 = 0) ∧
      (∀ k : ℕ, iteratedDerivWithin k (g ∘ quadMap) (Set.Icc 0 1) 1 = 0) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k (g ∘ quadMap) (Set.Icc 0 1) t| ≤
          A * (4 * max B 1) ^ k * (k.factorial : ℝ) * M k) := by
  have hquad_cd : ContDiffOn ℝ ∞ quadMap (Set.Icc 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn.of_le le_top
  refine ⟨hg.comp hquad_cd (fun t ht ↦ quadMap_mem_Icc ht), ?_, ?_, ?_⟩
  · intro k
    rw [iteratedDerivWithin_quad_comp hg k 0 ⟨le_rfl, zero_le_one⟩]
    simp [quadDerivSum, hzero]
  · intro k
    rw [iteratedDerivWithin_quad_comp hg k 1 ⟨zero_le_one, le_rfl⟩]
    simp [quadDerivSum, hzero]
  · intro k t ht
    rw [iteratedDerivWithin_quad_comp hg k t ht]
    let B₁ : ℝ := max B 1
    have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB₁_ge1 : 1 ≤ B₁ := le_max_right _ _
    have h12t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hterm : ∀ j ∈ Finset.range (k / 2 + 1),
        |((-1 : ℝ) ^ j * (k.factorial : ℝ) /
            ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) *
          (1 - 2 * t) ^ (k - 2 * j) *
          iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)| ≤
        A * (2 * B₁) ^ k * (k.factorial : ℝ) * M k := by
      intro j hj
      have h2j : 2 * j ≤ k := by have := Finset.mem_range.mp hj; omega
      have hfac_choose :
          (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) *
            ((k - j).factorial : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (n := k - j) (k := j) (by omega)
        have hsub : k - j - j = k - 2 * j := by omega
        rw [hsub] at hch
        have hle_two : (k - j).choose j ≤ 2 ^ k :=
          (Nat.choose_le_two_pow (k - j) j).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hcast : ((k - j).factorial : ℝ) =
            (((k - j).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ) := by
          exact_mod_cast hch.symm
        have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk2_ne : ((k - 2 * j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        calc (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) *
                ((k - j).factorial : ℝ)
            = (k.factorial : ℝ) * (((k - j).choose j : ℕ) : ℝ) := by
              rw [hcast]; field_simp [hj_ne, hk2_ne]
          _ ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hle_two) (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := mul_comm _ _
      have hpow_t : |(1 - 2 * t) ^ (k - 2 * j)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h12t
      have hg_kj : |iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)| ≤
          A * B₁ ^ k * ((k - j).factorial : ℝ) * M k := by
        calc |iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)|
            ≤ A * B ^ (k - j) * ((k - j).factorial : ℝ) * M (k - j) :=
              hbd (k - j) (quadMap t) (quadMap_mem_Icc ht)
          _ ≤ A * B₁ ^ k * ((k - j).factorial : ℝ) * M k := by
              have hBpow : B ^ (k - j) ≤ B₁ ^ k :=
                (pow_le_pow_left₀ hB.le (le_max_left _ _) _).trans
                  (pow_le_pow_right₀ hB₁_ge1 (by omega))
              have hMle : M (k - j) ≤ M k := hM.2.1 (by omega)
              have hMpos := (hM.pos (k - j)).le
              gcongr
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      let C₀ := (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))
      have hC₀ : 0 ≤ C₀ := by positivity
      calc C₀ * |(1 - 2 * t) ^ (k - 2 * j)| *
              |iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)|
          ≤ (C₀ * 1) * (A * B₁ ^ k * ((k - j).factorial : ℝ) * M k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_t hC₀) hg_kj
              (abs_nonneg _) (by positivity)
        _ = A * B₁ ^ k * (C₀ * ((k - j).factorial : ℝ)) * M k := by ring
        _ ≤ A * B₁ ^ k * ((2 : ℝ) ^ k * (k.factorial : ℝ)) * M k := by
            have := (hM.pos k).le; gcongr
        _ = A * (2 * B₁) ^ k * (k.factorial : ℝ) * M k := by rw [mul_pow]; ring
    have hcard : ((k / 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have hnat : k / 2 + 1 ≤ 2 ^ k :=
        Nat.succ_le_of_lt ((Nat.div_le_self k 2).trans_lt Nat.lt_two_pow_self)
      exact_mod_cast hnat
    calc |quadDerivSum g k t|
        ≤ ∑ j ∈ Finset.range (k / 2 + 1),
            |((-1 : ℝ) ^ j * (k.factorial : ℝ) /
                ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) *
              (1 - 2 * t) ^ (k - 2 * j) *
              iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (k / 2 + 1), (A * (2 * B₁) ^ k * (k.factorial : ℝ) * M k) :=
          Finset.sum_le_sum hterm
      _ = ((k / 2 + 1 : ℕ) : ℝ) * (A * (2 * B₁) ^ k * (k.factorial : ℝ) * M k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * (A * (2 * B₁) ^ k * (k.factorial : ℝ) * M k) := by
          have := (hM.pos k).le
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * (4 * B₁) ^ k * (k.factorial : ℝ) * M k := by
          rw [mul_pow, mul_pow, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← mul_pow]; norm_num]
          ring

end QuadraticComp

/-! ### Entire Fourier–Laplace transform and integration by parts -/

section FourierLaplace

/-- Entire Fourier–Laplace transform `H(z) = ∫_0^1 h(t) e^{-i z t} dt` of `h : ℝ → ℝ` on
`[0, 1]`. -/
noncomputable def flTransform (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (h t : ℂ) * Complex.exp (-Complex.I * z * t)

theorem flTransform_def (h : ℝ → ℝ) (z : ℂ) :
    flTransform h z = ∫ t in (0 : ℝ)..1, (h t : ℂ) * Complex.exp (-Complex.I * z * t) := rfl

/-- If `h` is continuous on `[0, 1]`, then `flTransform h` is entire (`Differentiable ℂ`). -/
theorem differentiable_flTransform {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    Differentiable ℂ (flTransform h) := by
  intro z₀
  obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let F : ℂ → ℝ → ℂ := fun z t ↦ (h t : ℂ) * Complex.exp (-Complex.I * z * t)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (h t : ℂ) * (-Complex.I * (t : ℂ) * Complex.exp (-Complex.I * z * t))
  let bound : ℝ → ℝ := fun _ ↦ max Ch 0 * Real.exp (‖z₀‖ + 1)
  have hF_cont : ∀ z : ℂ, ContinuousOn (F z) (Set.Icc 0 1) := fun z ↦
    (Complex.continuous_ofReal.comp_continuousOn hh).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hF'_cont : ContinuousOn (F' z₀) (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hh).mul
      ((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (E := ℂ) (a := (0 : ℝ)) (b := 1)
    (F := F) (F' := F') (x₀ := z₀) (s := ball z₀ 1) (bound := bound)
    (ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      (hF_cont z).aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono (huIoc ▸ Set.Ioc_subset_Icc_self) le_rfl))
    ((hF_cont z₀).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (huIoc ▸ Set.Ioc_subset_Icc_self) le_rfl))
    (ae_of_all _ fun t ht z hz ↦ by
      rw [huIoc] at ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hhz : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have : dist z z₀ < 1 := mem_ball.mp hz
        linarith [norm_sub_norm_le z z₀, dist_eq_norm z z₀]
      have hexp : ‖Complex.exp (-Complex.I * z * t)‖ ≤ Real.exp (‖z₀‖ + 1) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (-Complex.I * z * (t : ℂ)).re
            ≤ ‖-Complex.I * z * (t : ℂ)‖ := Complex.re_le_norm _
          _ = ‖z‖ * |t| := by simp
          _ ≤ (‖z₀‖ + 1) * 1 := mul_le_mul hhz (by rw [abs_of_nonneg htIcc.1]; exact htIcc.2)
              (abs_nonneg _) (by positivity)
          _ = ‖z₀‖ + 1 := mul_one _
      have ht1 : ‖-Complex.I * (t : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg htIcc.1, htIcc.2]
      have hht : ‖(h t : ℂ)‖ ≤ max Ch 0 := by
        rw [Complex.norm_real]; exact (hCh t htIcc).trans (le_max_left _ _)
      calc ‖F' z t‖
          = ‖(h t : ℂ)‖ * (‖-Complex.I * (t : ℂ)‖ * ‖Complex.exp (-Complex.I * z * t)‖) := by
            simp [F', mul_assoc]
        _ ≤ max Ch 0 * (1 * Real.exp (‖z₀‖ + 1)) :=
            mul_le_mul hht (mul_le_mul ht1 hexp (norm_nonneg _) zero_le_one)
              (by positivity) (le_max_right _ _)
        _ = bound t := by simp [bound])
    intervalIntegrable_const
    (ae_of_all _ fun t _ z _ ↦ by
      have hd_lin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w * (t : ℂ)) (-Complex.I * (t : ℂ)) z := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (t : ℂ)
      simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using
        (hd_lin.cexp).const_mul (h t : ℂ))
  exact hderiv.2.differentiableAt

private lemma flTransform_two_pi_int {h : ℝ → ℝ} (n : ℤ) :
    flTransform h (2 * π * (n : ℂ)) =
      AddCircle.fourierCoeff (T := 1) (AddCircle.liftIoc 1 0 (fun t ↦ (h t : ℂ))) n := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [AddCircle.fourierCoeff_eq_intervalIntegral (T := 1) _ n 0]
  simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul, flTransform]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [AddCircle.liftIoc_zero_coe_apply ht, AddCircle.fourier_coe_apply, mul_comm (Complex.exp _)]
  congr 2
  push_cast
  ring

/-- Fourier uniqueness on `AddCircle 1`: if `h` is continuous on `[0, 1]`, vanishes at `0` and `1`,
and is nonzero at some `t₀ ∈ [0, 1]`, then `flTransform h (2 π n) ≠ 0` for some `n : ℤ`. -/
theorem exists_flTransform_ne_zero {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    (h0 : h 0 = 0) (h1 : h 1 = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hne : h t₀ ≠ 0) :
    ∃ n : ℤ, flTransform h (2 * π * (n : ℂ)) ≠ 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g : ℝ → ℂ := fun t ↦ (h t : ℂ)
  have hg_end : g 0 = g 1 := by simp [g, h0, h1]
  have hg_cont : Continuous (AddCircle.liftIoc 1 0 g) :=
    AddCircle.liftIoc_zero_continuous hg_end (Complex.continuous_ofReal.comp_continuousOn hh)
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIoc 1 0 g, hg_cont⟩
  have hF_ne : F ≠ 0 := by
    intro hF0
    have ht₀_ne0 : t₀ ≠ 0 := fun heq ↦ hne (heq ▸ h0)
    have hmem_Ioc : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₀.1 ht₀_ne0.symm, ht₀.2⟩
    have hval : F (t₀ : AddCircle (1 : ℝ)) = 0 := by rw [hF0]; rfl
    have heval : F (t₀ : AddCircle (1 : ℝ)) = (h t₀ : ℂ) :=
      AddCircle.liftIoc_zero_coe_apply (f := g) hmem_Ioc
    exact hne (Complex.ofReal_eq_zero.mp (heval.symm.trans hval))
  by_contra! hall
  apply hF_ne
  refine (ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero F).mpr fun n ↦ ?_
  change AddCircle.fourierCoeff (T := 1) (AddCircle.liftIoc 1 0 g) n = 0
  rw [← flTransform_two_pi_int n]
  exact hall n

private lemma pow_mul_flTransform_eq {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Set.Icc 0 1))
    (h0 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 0 = 0)
    (h1 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 1 = 0) (z : ℂ) :
    ∀ k : ℕ, (Complex.I * z) ^ k * flTransform h z =
      ∫ t in (0 : ℝ)..1,
        ((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ) *
          Complex.exp (-Complex.I * z * t)
  | 0 => by simp [flTransform]
  | k + 1 => by
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hlt_k : ((k : ℕ) : WithTop ℕ∞) < ∞ :=
      WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have hu_diff_real : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (iteratedDerivWithin k h (Set.Icc 0 1))
          (iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t) (Set.Icc 0 1) t := by
      intro t ht
      rw [iteratedDerivWithin_succ]
      exact (hh.differentiableOn_iteratedDerivWithin hlt_k hud t ht).hasDerivWithinAt
    by_cases hz : z = 0
    · subst hz
      simp only [mul_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.exp_zero, mul_one]
      have hu_cont : ContinuousOn (iteratedDerivWithin k h (Set.Icc 0 1)) (Set.Icc 0 1) :=
        hh.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hud
      have hu'_cont : ContinuousOn (iteratedDerivWithin (k + 1) h (Set.Icc 0 1))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hh.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hud
      have hreal : ∫ t in (0 : ℝ)..1, iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hu_cont
          (fun t ht ↦ (hu_diff_real t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
          hu'_cont.intervalIntegrable]
        simp [h0 k, h1 k]
      symm
      calc ∫ t in (0 : ℝ)..1, ((iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t : ℝ) : ℂ)
          = ((∫ t in (0 : ℝ)..1, iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t : ℝ) : ℂ) :=
            Complex.ofRealCLM.intervalIntegral_comp_comm hu'_cont.intervalIntegrable
        _ = 0 := by rw [hreal, Complex.ofReal_zero]
    · have hIz_ne : -Complex.I * z ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
      let u : ℝ → ℂ := fun t ↦ ((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ)
      let u' : ℝ → ℂ := fun t ↦ ((iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t : ℝ) : ℂ)
      let v : ℝ → ℂ := fun t ↦ (-Complex.I * z)⁻¹ * Complex.exp (-Complex.I * z * t)
      let v' : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * z * t)
      have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Set.uIcc 0 1) t := by
        rw [Set.uIcc_of_le zero_le_one]
        intro t ht
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hu_diff_real t ht)
        exact hc.congr (fun s _ ↦ rfl) rfl
      have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Set.uIcc 0 1) t := by
        intro t _
        have hd_lin : HasDerivAt (fun s : ℝ ↦ -Complex.I * z * (s : ℂ)) (-Complex.I * z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * z)
        have hd_exp := (hd_lin.cexp).const_mul (-Complex.I * z)⁻¹
        have hval : (-Complex.I * z)⁻¹ * (Complex.exp (-Complex.I * z * t) * (-Complex.I * z)) =
            v' t := by dsimp [v']; field_simp [hIz_ne]
        rw [hval] at hd_exp
        exact hd_exp.hasDerivWithinAt
      have hu'_int : IntervalIntegrable u' volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact Complex.continuous_ofReal.comp_continuousOn
          (hh.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hud)
      have hv'_int : IntervalIntegrable v' volume 0 1 :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn.intervalIntegrable
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        hu hv hu'_int hv'_int
      have hibp_zero : u 1 * v 1 - u 0 * v 0 = 0 := by simp [u, h0 k, h1 k]
      rw [hibp_zero, zero_sub] at hibp
      have hpull : ∫ t in (0 : ℝ)..1, u' t * v t =
          (-Complex.I * z)⁻¹ * ∫ t in (0 : ℝ)..1, u' t * v' t := by
        have heq : (fun t ↦ u' t * v t) = fun t ↦ (-Complex.I * z)⁻¹ * (u' t * v' t) := by
          funext t; dsimp [v, v']; ring
        rw [heq, intervalIntegral.integral_const_mul]
      rw [hpull] at hibp
      have hih := pow_mul_flTransform_eq hh h0 h1 z k
      change (Complex.I * z) ^ (k + 1) * flTransform h z = ∫ t in (0 : ℝ)..1, u' t * v' t
      rw [pow_succ', mul_assoc, hih]
      change (Complex.I * z) * ∫ t in (0 : ℝ)..1, u t * v' t = _
      rw [hibp]
      have h1' : (Complex.I * z) * -(-Complex.I * z)⁻¹ = 1 := by
        have : -(Complex.I * z) = -Complex.I * z := by ring
        rw [← this, neg_inv, neg_neg, mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero hz)]
      calc (Complex.I * z) * -((-Complex.I * z)⁻¹ * ∫ t in (0 : ℝ)..1, u' t * v' t)
          = ((Complex.I * z) * -(-Complex.I * z)⁻¹) * ∫ t in (0 : ℝ)..1, u' t * v' t := by ring
        _ = ∫ t in (0 : ℝ)..1, u' t * v' t := by rw [h1', one_mul]

/-- Lower-half-plane Carleman estimate: if `h ∈ C^∞([0, 1])` vanishes to all orders at `0` and `1`
and satisfies `|h^{(k)}| ≤ A B^k k! M_k`, then for every nonzero `z` with `Im z ≤ 0`,
`‖flTransform h z‖ ≤ A * exp (-assocWeight (facWeight M) (‖z‖ / B))`. -/
theorem norm_flTransform_le_exp_neg_assocWeight {M : ℕ → ℝ} (hM : IsWeightSeq M)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Set.Icc 0 1))
    (h0 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 0 = 0)
    (h1 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 1 = 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbd : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k h (Set.Icc 0 1) t| ≤ A * B ^ k * (k.factorial : ℝ) * M k)
    {z : ℂ} (hz_im : z.im ≤ 0) (hz_ne : z ≠ 0) :
    ‖flTransform h z‖ ≤ A * Real.exp (-assocWeight (facWeight M) (‖z‖ / B)) := by
  have hN : IsWeightSeq (facWeight M) := isWeightSeq_facWeight hM
  have hp : IsProperWeight (facWeight M) := isProperWeight_facWeight hM
  have hTz : 0 < ‖z‖ / B := div_pos (norm_pos_iff.mpr hz_ne) hB
  rw [← hN.assocInf_inv_eq_exp_neg_assocWeight hp hTz, inv_div]
  have hle_k : ∀ k : ℕ, ‖flTransform h z‖ ≤ A * ((B / ‖z‖) ^ k * facWeight M k) := by
    intro k
    have hid := pow_mul_flTransform_eq hh h0 h1 z k
    have hnorm_lhs : ‖(Complex.I * z) ^ k * flTransform h z‖ = ‖z‖ ^ k * ‖flTransform h z‖ := by
      simp [norm_pow]
    have hnorm_rhs :
        ‖∫ t in (0 : ℝ)..1,
          ((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * z * t)‖ ≤ A * B ^ k * facWeight M k := by
      have hbound_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * z * t)‖ ≤ A * B ^ k * facWeight M k := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hexp_le : Real.exp ((-Complex.I * z * (t : ℂ)).re) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hre : (-Complex.I * z * (t : ℂ)).re = z.im * t := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]
          exact mul_nonpos_of_nonpos_of_nonneg hz_im htIcc.1
        calc |iteratedDerivWithin k h (Set.Icc 0 1) t| * Real.exp ((-Complex.I * z * (t : ℂ)).re)
            ≤ |iteratedDerivWithin k h (Set.Icc 0 1) t| * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
          _ ≤ A * B ^ k * (k.factorial : ℝ) * M k := by
              rw [mul_one]; exact hbd k t htIcc
          _ = A * B ^ k * facWeight M k := by simp [facWeight, mul_assoc]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound_t
    have hprod_le : ‖z‖ ^ k * ‖flTransform h z‖ ≤ A * B ^ k * facWeight M k := by
      rw [← hnorm_lhs, hid]; exact hnorm_rhs
    have hzk_pos : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.mpr hz_ne) k
    rw [div_pow, show A * (B ^ k / ‖z‖ ^ k * facWeight M k) =
      (A * B ^ k * facWeight M k) / ‖z‖ ^ k by ring, le_div_iff₀ hzk_pos]
    linarith
  have hdiv : ∀ k : ℕ, ‖flTransform h z‖ / A ≤ (B / ‖z‖) ^ k * facWeight M k := fun k ↦ by
    rw [div_le_iff₀ hA]; linarith [hle_k k]
  have hinf : ‖flTransform h z‖ / A ≤ assocInf (facWeight M) (B / ‖z‖) := le_ciInf hdiv
  rwa [div_le_iff₀ hA, mul_comm] at hinf

end FourierLaplace

end

end Ultradifferentiable
