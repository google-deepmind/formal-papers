/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.PathSpectrum

import PaperLib.Dynamics.Torus.KroneckerContinuous
import PaperLib.NumberTheory.Cyclotomic.CosineAlgebraic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Pretty Good State Transfer on Path Graphs

This module derives continuous-time Kronecker simultaneous exponential approximation from
`UnitAddTorus` continuous-multiplier approximation and establishes the complete characterization of
pretty good state transfer (PGST) on finite path graphs `SimpleGraph.pathGraph n` under standard
Lean axioms.

## Main declarations

- **Continuous-time Kronecker simultaneous approximation**:
  `Real.exists_simultaneous_exp_approx_of_linearIndependent`,
  `Real.exists_seq_tendsto_exp_of_linearIndependent`.
- **Pretty good state transfer on path graphs**:
  `SimpleGraph.exists_universal_pgst_seq_pathGraph`,
  `SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_iff`.
- **Concrete witnesses**:
  `SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_four_zero_three`,
  `SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_four_one_two`,
  `SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_five_zero_four`,
  `SimpleGraph.not_hasPrettyGoodStateTransfer_pathGraph_eight`.

## References

* Hiranmoy Pal, Sarojini Mohapatra, *Quantum pair state transfer on isomorphic branches*,
  arXiv:2402.07078 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Topology

/-! ### 1. Continuous-Time Kronecker Simultaneous Approximation -/

namespace Real

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin, mul_pow, sq_abs]
    linear_combination 4 * Real.sin (θ / 2) ^ 2 * hsc
  have hnorm_eq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| :=
    (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  rw [hnorm_eq]
  have hle := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
  linarith

/-- **Continuous-time Kronecker simultaneous approximation theorem**: for any finite family
`θ : ι → ℝ` of `ℚ`-linearly independent real frequencies, target phases `α : ι → ℝ`, tolerance
`ε > 0`, and lower bound `T : ℝ`, there exists `t ≥ T` at which every `exp(i t θ_j)` lies within
distance `ε` of `exp(i α_j)`. -/
theorem exists_simultaneous_exp_approx_of_linearIndependent {ι : Type*} [Finite ι]
    {θ : ι → ℝ} (hli : LinearIndependent ℚ θ) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧
      ∀ j : ι,
        ‖Complex.exp (Complex.I * (t : ℂ) * (θ j : ℂ)) -
          Complex.exp (Complex.I * (α j : ℂ))‖ < ε := by
  cases nonempty_fintype ι
  let s : ι → ℝ := fun j ↦ θ j / (2 * Real.pi)
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  have hs_li : LinearIndependent ℚ s := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    have hmul : (2 * Real.pi) * ∑ i : ι, c i • s i = 0 := by rw [hc, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hsum_eq : ∑ i : ι, (2 * Real.pi) * (c i • s i) = ∑ i : ι, c i • θ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [s, Rat.smul_def]; field_simp [h2pi]
    exact hsum_eq.symm.trans hmul
  obtain ⟨u, hu_pos, hu_li⟩ := UnitAddTorus.exists_pos_linearIndependent_option_smul hs_li
  have hε' : 0 < ε / (2 * Real.pi) := by positivity
  let N : ℕ := Nat.ceil (max T 0 / u)
  obtain ⟨q, p, hq_ge, hqp⟩ :=
    UnitAddTorus.exists_nat_ge_abs_mul_sub_sub_lt_of_isNonResonantModZ
      (UnitAddTorus.isNonResonantModZ_of_linearIndependent_option hu_li) N
      (fun j ↦ α j / (2 * Real.pi)) hε'
  let t : ℝ := (q : ℝ) * u
  have ht_ge : T ≤ t := by
    have hN_le : max T 0 / u ≤ (N : ℝ) := Nat.le_ceil _
    have hNq : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hqu : max T 0 ≤ t := by
      simpa [t, div_mul_cancel₀ _ hu_pos.ne'] using
        mul_le_mul_of_nonneg_right (hN_le.trans hNq) hu_pos.le
    exact (le_max_left T 0).trans hqu
  refine ⟨t, ht_ge, fun j ↦ ?_⟩
  let δ : ℝ := t * θ j - (p j : ℝ) * (2 * Real.pi) - α j
  have hδ_lt : |δ| < ε := by
    have hq_lt := hqp j
    have heq : (q : ℝ) * (u * s j) - (p j : ℝ) - α j / (2 * Real.pi) =
        δ / (2 * Real.pi) := by
      dsimp [s, t, δ]; field_simp [h2pi]
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hq_lt
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * Real.pi)).mp hq_lt
  have hexp_eq : Complex.exp (Complex.I * (t : ℂ) * (θ j : ℂ)) -
      Complex.exp (Complex.I * (α j : ℂ)) =
      Complex.exp (Complex.I * (α j : ℂ)) *
        (Complex.exp ((δ : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have hp1 : Complex.exp ((p j : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I (p j)
    have harg : Complex.I * (α j : ℂ) + (δ : ℂ) * Complex.I =
        Complex.I * (t : ℂ) * (θ j : ℂ) - (p j : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [δ]; push_cast; ring
    rw [harg, Complex.exp_sub, hp1, div_one]
  rw [hexp_eq, norm_mul,
    show Complex.I * (α j : ℂ) = (α j : ℂ) * Complex.I from mul_comm _ _,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (norm_exp_ofReal_mul_I_sub_one_le δ).trans_lt hδ_lt

/-- Sequential corollary of Kronecker's simultaneous approximation theorem: for any finite
`ℚ`-linearly independent family `θ : ι → ℝ` and target angles `α : ι → ℝ`, there exists a sequence
`t : ℕ → ℝ` tending to `+∞` along which `exp(i t_m θ_j) → exp(i α_j)` for every `j : ι`. -/
theorem exists_seq_tendsto_exp_of_linearIndependent {ι : Type*} [Finite ι]
    {θ : ι → ℝ} (hli : LinearIndependent ℚ θ) (α : ι → ℝ) :
    ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ j : ι,
        Filter.Tendsto
          (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * (θ j : ℂ)))
          Filter.atTop (𝓝 (Complex.exp (Complex.I * (α j : ℂ)))) := by
  choose t ht_ge ht_lt using fun m : ℕ ↦
    exists_simultaneous_exp_approx_of_linearIndependent hli α
      (by positivity : 0 < 1 / ((m : ℝ) + 1)) (m : ℝ)
  refine ⟨t, Filter.tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop, fun j ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Complex.dist_eq]
  exact ((ht_lt m j).trans_le (by gcongr)).trans hM

end Real

/-! ### 2. Pretty Good State Transfer on Path Graphs -/

namespace SimpleGraph

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hmul : (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have hsq : (-1 : ℂ) ^ b * (-1 : ℂ) ^ b = 1 := by simp [← pow_add, ← two_mul]
  exact mul_right_cancel₀ (pow_ne_zero b (by norm_num)) (hmul.trans hsq.symm)

private lemma pow_eq_one_of_tendsto_cos_shift {t : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q) {θ₀ : ℝ}
    {ξ : ℂ} (ht : ∀ s ∈ Finset.range q, Filter.Tendsto (fun m ↦ Complex.exp (Complex.I *
      (t m : ℂ) * (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ)))
      Filter.atTop (𝓝 ξ)) : ξ ^ q = 1 := by
  have hprod : Filter.Tendsto (fun m ↦ ∏ s ∈ Finset.range q, Complex.exp (Complex.I * (t m : ℂ) *
      (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ))) Filter.atTop (𝓝 (ξ ^ q)) := by
    simpa using tendsto_finsetProd (Finset.range q) ht
  have h1 (m : ℕ) : (∏ s ∈ Finset.range q, Complex.exp (Complex.I * (t m : ℂ) *
      (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ))) = 1 := by
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    have hsum0 : ∑ s ∈ Finset.range q,
        (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ) = 0 := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_zero] using
        congrArg Complex.ofReal (Real.sum_two_mul_cos_add_two_pi_mul_div hq θ₀)
    rw [hsum0, mul_zero, Complex.exp_zero]
  exact tendsto_nhds_unique hprod (by simp_rw [h1]; exact tendsto_const_nhds)

private lemma sum_spectralProj_pathEigenvalue_diag (n : ℕ) (u : Fin n) :
    ∑ j : Fin n, (pathGraph n).spectralProj (pathEigenvalue n j) u u = 1 := by
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M u u)
    (pathGraph n).sum_spectralProj_eq_one
  rw [← spectrumMultiset_def, spectrumMultiset_toFinset_pathGraph,
    Finset.sum_image fun i _ j _ hij ↦ pathEigenvalue_injective n hij,
    Matrix.sum_apply, Matrix.one_apply_eq] at h1
  exact h1

private lemma hasPGSTWith_pathGraph_of_mode_tendsto {n : ℕ} {u : Fin n} (hu : u ≠ u.rev)
    {γ : ℂ} (hγ : ‖γ‖ = 1) {t : ℕ → ℝ}
    (hmode : ∀ j : Fin n, ¬ (n + 1) ∣ (j.val + 1) * (u.val + 1) → Filter.Tendsto
      (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * (pathEigenvalue n j : ℂ)))
      Filter.atTop (𝓝 ((-1 : ℂ) ^ j.val * γ))) : (pathGraph n).HasPGSTWith u u.rev γ t := by
  rw [hasPGSTWith_def]; refine ⟨hu, hγ, ?_⟩
  have hsum_γ : γ = ∑ j : Fin n, γ * ((pathGraph n).spectralProj (pathEigenvalue n j) u u : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_spectralProj_pathEigenvalue_diag,
      Complex.ofReal_one, mul_one]
  rw [funext fun m ↦ quantumWalk_pathGraph_apply n (t m) u u.rev, hsum_γ]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases hdvd : (n + 1) ∣ (j.val + 1) * (u.val + 1)
  · have hnot : pathEigenvalue n j ∉ (pathGraph n).eigenvalueSupport u := by
      rw [pathEigenvalue_mem_eigenvalueSupport_iff]; exact not_not.mpr hdvd
    have hdiag0 := (pathGraph n).spectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left hnot u
    rw [spectralProj_pathEigenvalue_self_rev, hdiag0, mul_zero, Complex.ofReal_zero]
    simp only [mul_zero]; exact tendsto_const_nhds
  · have ht := (hmode j hdvd).mul_const
      ((pathGraph n).spectralProj (pathEigenvalue n j) u u.rev : ℂ)
    have hrhs : ((-1 : ℂ) ^ j.val * γ) *
        ((pathGraph n).spectralProj (pathEigenvalue n j) u u.rev : ℂ) =
        γ * ((pathGraph n).spectralProj (pathEigenvalue n j) u u : ℂ) := by
      rw [spectralProj_pathEigenvalue_self_rev, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one]
      have hsq : ((-1 : ℂ) ^ j.val) ^ 2 = 1 := by simp [← pow_mul]
      linear_combination (γ * ((pathGraph n).spectralProj (pathEigenvalue n j) u u : ℂ)) * hsq
    rwa [hrhs] at ht

private lemma exp_I_mul_nat_pi (r : ℕ) :
    Complex.exp (Complex.I * (((r : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ r := by
  rw [show Complex.I * (((r : ℝ) * Real.pi : ℝ) : ℂ) = (r : ℂ) * ((Real.pi : ℂ) * Complex.I) by
    push_cast; ring, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

private lemma tendsto_exp_neg_of_tendsto {t : ℕ → ℝ} {θ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (ht : Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * (θ : ℂ)))
      Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * ((-θ : ℝ) : ℂ)))
      Filter.atTop (𝓝 z⁻¹) := by
  have heq (m : ℕ) : Complex.exp (Complex.I * (t m : ℂ) * ((-θ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (t m : ℂ) * (θ : ℂ)))⁻¹ := by
    push_cast; rw [mul_neg, Complex.exp_neg]
  simp_rw [heq]; exact ht.inv₀ hz

private lemma exists_pgst_seq_pathGraph_two_pow {n k : ℕ} (hk : 1 ≤ k) (hn : n + 1 = 2 ^ k) :
    ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ u : Fin n, u ≠ u.rev → (pathGraph n).HasPGSTWith u u.rev (-1) t := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨fun m : ℕ ↦ (m : ℝ), tendsto_natCast_atTop_atTop, fun u hu ↦ False.elim (hu ?_)⟩
    have hn1 : n = 1 := by omega
    subst hn1; exact Fin.ext (by simp)
  · let E := {j : ℕ // 1 ≤ j ∧ j < 2 ^ (k - 1)}
    have : Finite E := Finite.of_injective
      (fun j : E ↦ (⟨j.val, j.property.2⟩ : Fin (2 ^ (k - 1))))
      fun a b h ↦ Subtype.ext (congrArg Fin.val h)
    cases nonempty_fintype E
    obtain ⟨t, ht_top, ht⟩ := Real.exists_seq_tendsto_exp_of_linearIndependent
      (Real.linearIndependent_two_mul_cos_pi_div_two_pow (k := k) (by omega))
      (fun r : E ↦ (r.val : ℝ) * Real.pi)
    refine ⟨t, ht_top,
      fun u hu ↦ hasPGSTWith_pathGraph_of_mode_tendsto hu (by simp) fun j _ ↦ ?_⟩
    set r : ℕ := j.val + 1
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hr_lt : r < 2 ^ k := hn ▸ Nat.succ_lt_succ j.isLt
    have hn_cast : ((n : ℝ) + 1) = (2 ^ k : ℝ) := by exact_mod_cast hn
    have heig_eq : pathEigenvalue n j = 2 * Real.cos ((r : ℝ) * Real.pi / (2 ^ k : ℝ)) := by
      rw [pathEigenvalue_apply, hn_cast]; push_cast [r]; rfl
    rcases lt_trichotomy r (2 ^ (k - 1)) with hlt | heq | hgt
    · have hj_tend := ht ⟨r, hr1, hlt⟩
      dsimp only at hj_tend
      rw [exp_I_mul_nat_pi, show (-1 : ℂ) ^ r = (-1 : ℂ) ^ j.val * (-1) by
        dsimp [r]; rw [pow_succ]] at hj_tend
      rwa [heig_eq]
    · have heig0 : pathEigenvalue n j = 0 := by
        rw [heig_eq, heq]
        have harg : ((2 ^ (k - 1) : ℕ) : ℝ) * Real.pi / (2 ^ k : ℝ) = Real.pi / 2 := by
          have hpow : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
            cases k with | zero => omega | succ k' => simp [pow_succ']
          push_cast; rw [hpow]; field_simp [pow_ne_zero (k - 1) (two_ne_zero' ℝ)]
        rw [harg, Real.cos_pi_div_two, mul_zero]
      have hsign : (-1 : ℂ) ^ j.val * (-1) = 1 := by
        rw [← pow_succ, show j.val + 1 = 2 ^ (k - 1) from heq]
        have hev : Even (2 ^ (k - 1)) := ⟨2 ^ (k - 2), by
          have hk1 : k - 1 = (k - 2) + 1 := by omega
          rw [hk1, pow_succ']; ring⟩
        exact hev.neg_one_pow
      rw [heig0, hsign]; simp
    · let r' : ℕ := j.rev.val + 1
      have hr'_eq : r' = 2 ^ k - r := by simp only [r', r, Fin.val_rev]; omega
      have hr'_lt : r' < 2 ^ (k - 1) := by
        have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
          cases k with | zero => omega | succ k' => simp [pow_succ']
        omega
      have heig_neg : pathEigenvalue n j =
          -(2 * Real.cos ((r' : ℝ) * Real.pi / (2 ^ k : ℝ))) := by
        rw [← neg_neg (pathEigenvalue n j), ← pathEigenvalue_rev, pathEigenvalue_apply, hn_cast]
        push_cast [r']; rfl
      have ht' : Filter.Tendsto
          (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
            ((2 * Real.cos ((r' : ℝ) * Real.pi / (2 ^ k : ℝ)) : ℝ) : ℂ)))
          Filter.atTop (𝓝 ((-1 : ℂ) ^ r')) := by
        have hj := ht ⟨r', Nat.succ_le_succ (Nat.zero_le _), hr'_lt⟩
        dsimp only at hj
        rwa [exp_I_mul_nat_pi r'] at hj
      have ht_neg := tendsto_exp_neg_of_tendsto (pow_ne_zero r' (by norm_num)) ht'
      have hinv : ((-1 : ℂ) ^ r')⁻¹ = (-1 : ℂ) ^ j.val * (-1) := by
        have hsq : ((-1 : ℂ) ^ r') * ((-1 : ℂ) ^ r') = 1 := by simp [← pow_add, ← two_mul]
        rw [inv_eq_of_mul_eq_one_right hsq, ← pow_succ]
        refine neg_one_pow_eq_of_even_add ⟨2 ^ (k - 1), ?_⟩
        have h2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
          cases k with | zero => omega | succ k' => simp [pow_succ']; ring
        change r' + r = _; omega
      rwa [heig_neg, ← hinv]

private lemma exp_I_mul_sign_pi_div_two (m : ℕ) :
    Complex.exp (Complex.I * (((-1 : ℝ) ^ m * (Real.pi / 2) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ m * Complex.I := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, hm.neg_one_pow, one_mul, one_mul, mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · rw [hm.neg_one_pow, hm.neg_one_pow, neg_one_mul, neg_one_mul, mul_comm Complex.I,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

private lemma exists_pgst_seq_pathGraph_odd_prime {n p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : n + 1 = p) :
    ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ u : Fin n, u ≠ u.rev → (pathGraph n).HasPGSTWith u u.rev Complex.I t := by
  let E := {j : ℕ // 1 ≤ j ∧ j ≤ (p - 1) / 2}
  have : Finite E := Finite.of_injective
    (fun j : E ↦ (⟨j.val, by have := j.property.2; have := hp.two_le; omega⟩ : Fin p))
    fun a b h ↦ Subtype.ext (congrArg Fin.val h)
  cases nonempty_fintype E
  obtain ⟨t, ht_top, ht⟩ := Real.exists_seq_tendsto_exp_of_linearIndependent
    (Real.linearIndependent_two_mul_cos_pi_div_odd_prime hp hp_odd)
    (fun r : E ↦ (-1 : ℝ) ^ (r.val - 1) * (Real.pi / 2))
  refine ⟨t, ht_top,
    fun u hu ↦ hasPGSTWith_pathGraph_of_mode_tendsto hu Complex.norm_I fun j _ ↦ ?_⟩
  set r : ℕ := j.val + 1
  have hr_lt : r < p := hn ▸ Nat.succ_lt_succ j.isLt
  have hn_cast : ((n : ℝ) + 1) = (p : ℝ) := by exact_mod_cast hn
  have heig_eq : pathEigenvalue n j = 2 * Real.cos ((r : ℝ) * Real.pi / (p : ℝ)) := by
    rw [pathEigenvalue_apply, hn_cast]; push_cast [r]; rfl
  by_cases hle : r ≤ (p - 1) / 2
  · have hj_tend := ht ⟨r, Nat.succ_le_succ (Nat.zero_le _), hle⟩
    dsimp only at hj_tend
    have hrhs : Complex.exp (Complex.I * (((-1 : ℝ) ^ (r - 1) * (Real.pi / 2) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ j.val * Complex.I := by simpa [r] using exp_I_mul_sign_pi_div_two j.val
    rwa [heig_eq, ← hrhs]
  · let r' : ℕ := j.rev.val + 1
    have hr'_eq : r' = p - r := by simp only [r', r, Fin.val_rev]; omega
    have hr'_le : r' ≤ (p - 1) / 2 := by obtain ⟨a, ha⟩ := hp_odd; omega
    have heig_neg : pathEigenvalue n j = -(2 * Real.cos ((r' : ℝ) * Real.pi / (p : ℝ))) := by
      rw [← neg_neg (pathEigenvalue n j), ← pathEigenvalue_rev, pathEigenvalue_apply, hn_cast]
      push_cast [r']; rfl
    have ht_pos : Filter.Tendsto
        (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
          ((2 * Real.cos ((r' : ℝ) * Real.pi / (p : ℝ)) : ℝ) : ℂ)))
        Filter.atTop (𝓝 ((-1 : ℂ) ^ (r' - 1) * Complex.I)) := by
      have hj_tend := ht ⟨r', Nat.succ_le_succ (Nat.zero_le _), hr'_le⟩
      dsimp only at hj_tend
      rwa [exp_I_mul_sign_pi_div_two (r' - 1)] at hj_tend
    have ht_neg := tendsto_exp_neg_of_tendsto
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero) ht_pos
    have hinv : ((-1 : ℂ) ^ (r' - 1) * Complex.I)⁻¹ = (-1 : ℂ) ^ j.val * Complex.I := by
      have hr'1 : 1 ≤ r' := Nat.succ_le_succ (Nat.zero_le _)
      have hmul : ((-1 : ℂ) ^ (r' - 1) * Complex.I) * ((-1 : ℂ) ^ r' * Complex.I) = 1 := by
        have hpow : (-1 : ℂ) ^ (r' - 1) * (-1 : ℂ) ^ r' = -1 := by
          rw [← pow_add, show r' - 1 + r' = 2 * (r' - 1) + 1 by omega, pow_succ, pow_mul]
          norm_num
        calc ((-1 : ℂ) ^ (r' - 1) * Complex.I) * ((-1 : ℂ) ^ r' * Complex.I)
            = ((-1 : ℂ) ^ (r' - 1) * (-1 : ℂ) ^ r') * (Complex.I ^ 2) := by ring
          _ = 1 := by rw [hpow, Complex.I_sq]; norm_num
      rw [inv_eq_of_mul_eq_one_right hmul]; congr 1
      exact neg_one_pow_eq_of_even_add (by obtain ⟨a, ha⟩ := hp_odd; exact ⟨a, by omega⟩)
    rwa [heig_neg, ← hinv]

private lemma exists_rat_sum_of_mem_span {S : Finset ℕ} {f : ℕ → ℝ} {x : ℝ}
    (hx : x ∈ Submodule.span ℚ (f '' (S : Set ℕ))) :
    ∃ d : ℕ → ℚ, x = ∑ r ∈ S, (d r : ℝ) * f r := by
  classical
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨fun s ↦ if s = r then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [hs]
    · exact fun h ↦ absurd (Finset.mem_coe.mp hr) h
  · rintro _ _ _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
    exact ⟨fun r ↦ d₁ r + d₂ r, by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring⟩
  · rintro q _ _ ⟨d, rfl⟩
    exact ⟨fun r ↦ q * d r, by
      rw [Rat.smul_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring⟩

private lemma exists_pgst_seq_pathGraph_two_pow_mul_prime {n k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hp_odd : Odd p) (hn : n + 1 = 2 ^ k * p) :
    ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ u : Fin n, u ≠ u.rev → 2 ^ (k - 1) ∣ (u.val + 1) →
        (pathGraph n).HasPGSTWith u u.rev 1 t := by
  classical
  let N : ℕ := 2 ^ k * p
  have hN_pos : 0 < N := Nat.mul_pos (by positivity) hp.pos
  have hN_even : Even N := by
    cases k with | zero => omega | succ k' => exact ⟨2 ^ k' * p, by dsimp [N]; ring⟩
  let fCos : ℕ → ℝ := fun r ↦ 2 * Real.cos ((r : ℝ) * Real.pi / (N : ℝ))
  let S_odd : Finset ℕ := (Finset.Ico 1 N).filter Odd
  let V_odd : Submodule ℚ ℝ := Submodule.span ℚ (fCos '' (S_odd : Set ℕ))
  have : Module.Finite ℚ V_odd := Module.Finite.span_of_finite ℚ (S_odd.finite_toSet.image fCos)
  let d_odd := Module.finrank ℚ V_odd
  let b_odd : Module.Basis (Fin d_odd) ℚ V_odd := Module.finBasis ℚ V_odd
  let qCoord : ℕ → Fin d_odd → ℚ := fun r i ↦
    if hr : r ∈ S_odd then b_odd.repr ⟨fCos r, Submodule.subset_span ⟨r, hr, rfl⟩⟩ i else 0
  let D : ℕ := ∏ r ∈ S_odd, ∏ i : Fin d_odd, (qCoord r i).den
  have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  have hD_ne_Q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD_ne_R : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let zCoord : ℕ → Fin d_odd → ℤ := fun r i ↦
    ((D / (qCoord r i).den : ℕ) : ℤ) * (qCoord r i).num
  have hfCos_odd : ∀ r ∈ S_odd,
      fCos r = ∑ i : Fin d_odd, (zCoord r i : ℝ) * ((1 / (D : ℝ)) * (b_odd i : ℝ)) := by
    intro r hr
    have hrepr :=
      congrArg V_odd.subtype (b_odd.sum_repr ⟨fCos r, Submodule.subset_span ⟨r, hr, rfl⟩⟩)
    rw [map_sum] at hrepr
    change ∑ i : Fin d_odd,
      ((b_odd.repr ⟨fCos r, Submodule.subset_span ⟨r, hr, rfl⟩⟩ i : ℚ) : ℝ) * (b_odd i : ℝ) =
      fCos r at hrepr
    rw [← hrepr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show b_odd.repr ⟨fCos r, Submodule.subset_span ⟨r, hr, rfl⟩⟩ i = qCoord r i by
      simp [qCoord, hr]]
    set q := qCoord r i
    have hdvd : q.den ∣ D := dvd_trans
      (Finset.dvd_prod_of_mem (fun j ↦ (qCoord r j).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun s ↦ ∏ j : Fin d_odd, (qCoord s j).den) hr)
    have hmulD : (q.den : ℝ) * ((D / q.den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hq_num : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      exact_mod_cast (by
        conv_lhs => lhs; rw [← Rat.num_div_den q]
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz) : q * (q.den : ℚ) = q.num)
    have hzR : (zCoord r i : ℝ) = ((D / q.den : ℕ) : ℝ) * (q.num : ℝ) := by
      dsimp [zCoord]; push_cast; rfl
    rw [hzR, ← hq_num, ← mul_assoc,
      show ((D / q.den : ℕ) : ℝ) * ((q : ℝ) * (q.den : ℝ)) * (1 / (D : ℝ)) =
        (q : ℝ) * ((q.den : ℝ) * ((D / q.den : ℕ) : ℝ)) / (D : ℝ) by ring,
      hmulD, mul_div_cancel_right₀ _ hD_ne_R]
  let E_even := {j : ℕ // 1 ≤ j ∧ j ≤ N / 2 ∧ Even j ∧ ¬ (2 * p) ∣ j}
  have : Finite E_even := Finite.of_injective
    (fun j : E_even ↦ (⟨j.val, by have := j.property.2.1; omega⟩ : Fin N))
    fun a b h ↦ Subtype.ext (congrArg Fin.val h)
  cases nonempty_fintype E_even
  let θ : Fin d_odd ⊕ E_even → ℝ :=
    Sum.elim (fun i ↦ (1 / (D : ℝ)) * (b_odd i : ℝ)) (fun j ↦ fCos j.val)
  have hli_θ : LinearIndependent ℚ θ := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fintype.sum_sum_type] at hc
    let x_odd : V_odd := ∑ i : Fin d_odd, (c (Sum.inl i) / (D : ℚ)) • b_odd i
    have hx_val : (x_odd : ℝ) = ∑ i : Fin d_odd, c (Sum.inl i) • θ (Sum.inl i) := by
      dsimp [x_odd]; rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (((c (Sum.inl i) / (D : ℚ) : ℚ) : ℝ) * (b_odd i : ℝ)) =
        (c (Sum.inl i) : ℝ) * ((1 / (D : ℝ)) * (b_odd i : ℝ))
      push_cast; ring
    obtain ⟨c_odd, hc_odd⟩ := exists_rat_sum_of_mem_span x_odd.property
    let S_even : Finset ℕ := (Finset.Icc 1 (N / 2)).filter fun r ↦ Even r ∧ ¬ (2 * p) ∣ r
    let c_even : ℕ → ℚ := fun r ↦
      if hr : 1 ≤ r ∧ r ≤ N / 2 ∧ Even r ∧ ¬ (2 * p) ∣ r then c (Sum.inr ⟨r, hr⟩) else 0
    have heven_sum : ∑ j : E_even, c (Sum.inr j) • θ (Sum.inr j) =
        ∑ r ∈ S_even, (c_even r : ℝ) * fCos r := by
      symm
      refine Finset.sum_bij (fun r hr ↦ ⟨r, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨j.property.1,
            j.property.2.1⟩, j.property.2.2⟩,
          Subtype.ext rfl⟩) ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
        exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2, h2⟩
      · intro r hr
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
        have hcond : 1 ≤ r ∧ r ≤ N / 2 ∧ Even r ∧ ¬ (2 * p) ∣ r :=
          ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2, h2⟩
        simp [c_even, hcond, θ, Rat.smul_def]
    have hsplit_zero :
        (∑ r ∈ S_even, (c_even r : ℝ) * fCos r) + (∑ r ∈ S_odd, (c_odd r : ℝ) * fCos r) = 0 := by
      rw [← heven_sum, ← hc_odd, hx_val, add_comm]; exact hc
    obtain ⟨heven0, hodd0⟩ := Real.sum_even_and_odd_two_mul_cos_pi_div_eq_zero_of_even hN_pos
      hN_even (fun r hr ↦ (Finset.mem_filter.mp hr).2.1) (fun r hr ↦ (Finset.mem_filter.mp hr).2)
      c_even c_odd hsplit_zero
    have hc_inr : ∀ j : E_even, c (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp
        (Real.linearIndependent_two_mul_cos_even_subtype_two_pow_mul_prime hk hp hp_odd)
        (fun j ↦ c (Sum.inr j)) (heven_sum.trans heven0)
    have hx0 : x_odd = 0 := Subtype.ext (hc_odd.trans hodd0)
    rintro (i | j)
    · exact (div_eq_zero_iff.mp
        (Fintype.linearIndependent_iff.mp b_odd.linearIndependent _ hx0 i)).resolve_right hD_ne_Q
    · exact hc_inr j
  obtain ⟨t, ht_top, ht⟩ := Real.exists_seq_tendsto_exp_of_linearIndependent hli_θ
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ Real.pi))
  refine ⟨t, ht_top,
    fun u hu hu_dvd ↦ hasPGSTWith_pathGraph_of_mode_tendsto hu (by simp) fun j hndvd ↦ ?_⟩
  set r : ℕ := j.val + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hr_lt : r < N := by dsimp [N]; exact hn ▸ Nat.succ_lt_succ j.isLt
  have hn_cast : ((n : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hn
  have heig_eq : pathEigenvalue n j = fCos r := by
    rw [pathEigenvalue_apply, hn_cast]; dsimp [fCos]; push_cast [r]; rfl
  rcases Nat.even_or_odd r with hr_ev | hr_odd
  · have hnot_2p : ¬ (2 * p) ∣ r := fun ⟨s, hs⟩ ↦ hndvd <| by
      obtain ⟨b, hb⟩ := hu_dvd; rw [hn]
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases k with | zero => omega | succ k' => simp [pow_succ']
      exact ⟨s * b, by rw [hs, hb, hpow]; ring⟩
    have hj_odd : Odd j.val := by obtain ⟨s, hs⟩ := hr_ev; exact ⟨s - 1, by omega⟩
    rw [hj_odd.neg_one_pow, mul_one, heig_eq]
    by_cases hle : r ≤ N / 2
    · simpa [θ, Complex.exp_pi_mul_I, mul_comm Complex.I] using
        ht (Sum.inr ⟨r, hr1, hle, hr_ev, hnot_2p⟩)
    · let r' : ℕ := N - r
      have hr'_ev : Even r' := by
        obtain ⟨a, ha⟩ := hr_ev; obtain ⟨b, hb⟩ := hN_even; exact ⟨b - a, by omega⟩
      have hr'_not_2p : ¬ (2 * p) ∣ r' := fun hdvd' ↦ hnot_2p <| by
        have h2pN : (2 * p) ∣ N := ⟨2 ^ (k - 1), by
          dsimp [N]; cases k with | zero => omega | succ k' => simp [pow_succ']; ring⟩
        rw [show r = N - r' by omega]; exact Nat.dvd_sub h2pN hdvd'
      have hfCos_neg : fCos r = -fCos r' := by
        dsimp [fCos]
        have hrR : (r : ℝ) = (N : ℝ) - (r' : ℝ) := by
          rw [show r = N - r' by omega, Nat.cast_sub (by omega)]
        rw [hrR, show ((N : ℝ) - (r' : ℝ)) * Real.pi / (N : ℝ) =
            Real.pi - (r' : ℝ) * Real.pi / (N : ℝ) by
          field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne' : (N : ℝ) ≠ 0)], Real.cos_pi_sub]; ring
      have ht_r' : Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * (fCos r' : ℂ)))
          Filter.atTop (𝓝 (-1 : ℂ)) := by
        simpa [θ, Complex.exp_pi_mul_I, mul_comm Complex.I] using
          ht (Sum.inr ⟨r', by omega, by omega, hr'_ev, hr'_not_2p⟩)
      simpa [hfCos_neg] using tendsto_exp_neg_of_tendsto (by norm_num) ht_r'
  · have hj_ev : Even j.val := by obtain ⟨s, hs⟩ := hr_odd; exact ⟨s, by omega⟩
    rw [hj_ev.neg_one_pow, one_mul, heig_eq]
    have hr_mem : r ∈ S_odd := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, hr_odd⟩
    have hexp_prod (m : ℕ) : Complex.exp (Complex.I * (t m : ℂ) * (fCos r : ℂ)) =
        ∏ i : Fin d_odd,
          (Complex.exp (Complex.I * (t m : ℂ) * (θ (Sum.inl i) : ℂ))) ^ (zCoord r i) := by
      rw [hfCos_odd r hr_mem, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_intCast_mul]; congr 1; dsimp [θ]; push_cast; ring
    simp_rw [hexp_prod]; rw [show (1 : ℂ) = ∏ _i : Fin d_odd, (1 : ℂ) by simp]
    refine tendsto_finsetProd _ fun i _ ↦ ?_
    have hi : Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * (θ (Sum.inl i) : ℂ)))
        Filter.atTop (𝓝 1) := by simpa using ht (Sum.inl i)
    simpa using hi.zpow₀ (zCoord r i) (Or.inl one_ne_zero)

/-- **Universal pretty good state transfer sequence on path graphs**: whenever `n + 1 = 2 ^ k`
(`k ≥ 1`) or `n + 1 = 2 ^ k * p` (`p` an odd prime), there exist a single phase `γ : ℂ` (`‖γ‖ = 1`)
and a single time sequence `t : ℕ → ℝ` tending to `+∞` simultaneously realizing
`HasPGSTWith u u.rev γ t` for every reflected pair `(u, u.rev)` (`u ≠ u.rev`) satisfying the
dyadic divisibility condition. -/
theorem exists_universal_pgst_seq_pathGraph {n : ℕ}
    (hn : (∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p)) :
    ∃ γ : ℂ, ∃ t : ℕ → ℝ, ‖γ‖ = 1 ∧ Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ u : Fin n, u ≠ u.rev →
        ((∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k) ∨
          (∃ k p : ℕ, p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 1) ∣ (u.val + 1))) →
        (pathGraph n).HasPGSTWith u u.rev γ t := by
  rcases hn with ⟨k, hk, h2k⟩ | ⟨k, p, hp, hp_odd, h2kp⟩
  · obtain ⟨t, ht_top, ht⟩ := exists_pgst_seq_pathGraph_two_pow hk h2k
    exact ⟨-1, t, by simp, ht_top, fun u hu _ ↦ ht u hu⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, one_mul] at h2kp
      obtain ⟨t, ht_top, ht⟩ := exists_pgst_seq_pathGraph_odd_prime hp hp_odd h2kp
      exact ⟨Complex.I, t, Complex.norm_I, ht_top, fun u hu _ ↦ ht u hu⟩
    · obtain ⟨t, ht_top, ht⟩ :=
        exists_pgst_seq_pathGraph_two_pow_mul_prime hk_pos hp hp_odd h2kp
      refine ⟨1, t, by simp, ht_top, fun u hu hcond ↦ ht u hu ?_⟩
      rcases hcond with ⟨k', _, hk'⟩ | ⟨k', p', hp', _, heq, hdvd'⟩
      · exfalso
        have hp_dvd : p ∣ 2 ^ k' := by rw [← hk', h2kp]; exact dvd_mul_left p (2 ^ k)
        have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hp_dvd)
        have := hp.two_le; obtain ⟨a, ha⟩ := hp_odd; omega
      · have hp_eq : p = p' := by
          have hdvd_prod : p ∣ 2 ^ k' * p' := by rw [← heq, h2kp]; exact dvd_mul_left p (2 ^ k)
          have hcop : Nat.Coprime p (2 ^ k') := (Nat.coprime_two_right.mpr hp_odd).pow_right k'
          exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hcop.dvd_of_dvd_mul_left hdvd_prod)
        subst hp_eq
        have hk_eq : k = k' := Nat.pow_right_injective le_rfl
          (Nat.eq_of_mul_eq_mul_right hp.pos (h2kp.symm.trans heq))
        rwa [hk_eq]

private lemma add_eq_of_hasPrettyGoodStateTransfer_pathGraph {n : ℕ} {u v : Fin n}
    (h : (pathGraph n).HasPrettyGoodStateTransfer u v) : (u.val + 1) + (v.val + 1) = n + 1 := by
  have hsc := h.areStronglyCospectral
  rw [hasPrettyGoodStateTransfer_def] at h
  obtain ⟨γ, t, hpgst⟩ := h
  have huv : u ≠ v := ((hasPGSTWith_def _ _ _ _ _).mp hpgst).1
  have hdiag := hsc.spectralProj_diag_eq (pathEigenvalue n ⟨0, u.pos⟩)
  rw [spectralProj_pathEigenvalue_apply, spectralProj_pathEigenvalue_apply] at hdiag
  simp only [Nat.cast_zero, zero_add, one_mul] at hdiag
  set αu : ℝ := ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  set αv : ℝ := ((v.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hαu_lt : αu < Real.pi := by
    dsimp [αu]; rw [div_lt_iff₀ (by positivity)]
    have : (u.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ u.isLt
    nlinarith [Real.pi_pos]
  have hαv_lt : αv < Real.pi := by
    dsimp [αv]; rw [div_lt_iff₀ (by positivity)]
    have : (v.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ v.isLt
    nlinarith [Real.pi_pos]
  have hαu_pos : 0 < αu := by dsimp [αu]; positivity
  have hαv_pos : 0 < αv := by dsimp [αv]; positivity
  have hsu_pos := Real.sin_pos_of_pos_of_lt_pi hαu_pos hαu_lt
  have hsv_pos := Real.sin_pos_of_pos_of_lt_pi hαv_pos hαv_lt
  have hsq : Real.sin αu ^ 2 = Real.sin αv ^ 2 :=
    mul_left_cancel₀ (by positivity : (2 / ((n : ℝ) + 1)) ≠ 0) (by linear_combination hdiag)
  have hsin_eq : Real.sin αu = Real.sin αv := by nlinarith
  have hprod : 2 * Real.sin ((αu - αv) / 2) * Real.cos ((αu + αv) / 2) = 0 := by
    linarith [Real.sin_sub_sin αu αv]
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hprod with hsin0 | hcos0
  · exfalso
    obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hsin0).resolve_left two_ne_zero)
    have hq0 : q = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h1 : |(αu - αv) / 2| = |(q : ℝ)| * Real.pi := by
        rw [← hq, abs_mul, abs_of_pos Real.pi_pos]
      have h2 : |(αu - αv) / 2| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [Real.pi_pos]
    have hmul := congrArg (· * ((n : ℝ) + 1)) (by rw [hq0] at hq; linarith : αu = αv)
    dsimp [αu, αv] at hmul; rw [div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne] at hmul
    have hu_eq := mul_right_cancel₀ Real.pi_ne_zero hmul
    exact huv (Fin.ext (by exact_mod_cast (by linarith : (u.val : ℝ) = (v.val : ℝ))))
  · have hsum_pi : (αu + αv) / 2 = Real.pi / 2 :=
      Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [hcos0, Real.cos_pi_div_two])
    have hmul := congrArg (· * ((n : ℝ) + 1)) (by linarith : αu + αv = Real.pi)
    dsimp [αu, αv] at hmul
    rw [add_mul, div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne, ← add_mul] at hmul
    exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero (by linarith) :
      ((u.val : ℝ) + 1) + ((v.val : ℝ) + 1) = (n : ℝ) + 1)

private lemma tendsto_exp_nat_cos_of_hasPGSTWith_pathGraph {n : ℕ} {u : Fin n} {γ : ℂ}
    {t : ℕ → ℝ} (h : (pathGraph n).HasPGSTWith u u.rev γ t) {x : ℕ}
    (hndvd : ¬ (n + 1) ∣ x * (u.val + 1)) :
    Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
      ((2 * Real.cos ((x : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)))
      Filter.atTop (𝓝 (if Even x then -γ else γ)) := by
  let N : ℕ := n + 1
  have hN_pos : 0 < N := Nat.succ_pos n
  have hsuff : ∀ r : ℕ, 1 ≤ r → r < N → ¬ N ∣ r * (u.val + 1) →
      Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
        ((2 * Real.cos ((r : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ)))
        Filter.atTop (𝓝 (if Even r then -γ else γ)) := by
    intro r hr1 hr_lt hndvd_r
    let j : Fin n := ⟨r - 1, by omega⟩
    have hj1 : j.val + 1 = r := by dsimp [j]; omega
    have hmem : pathEigenvalue n j ∈ (pathGraph n).eigenvalueSupport u := by
      rw [pathEigenvalue_mem_eigenvalueSupport_iff, hj1]; exact hndvd_r
    have heig : pathEigenvalue n j = 2 * Real.cos ((r : ℝ) * Real.pi / (N : ℝ)) := by
      rw [pathEigenvalue_apply, show ((j.val : ℝ) + 1) = (r : ℝ) from by exact_mod_cast hj1]
      push_cast [N]; rfl
    rw [← heig]
    by_cases hev : Even r
    · simp only [hev, ↓reduceIte]; refine h.tendsto_exp_of_spectralProj_apply_eq_neg hmem ?_
      have hj_odd : Odd j.val := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by dsimp [j]; omega⟩
      rw [spectralProj_pathEigenvalue_self_rev, hj_odd.neg_one_pow, neg_one_mul]
    · simp only [hev, ↓reduceIte]; refine h.tendsto_exp_of_spectralProj_apply_eq hmem ?_
      have hj_ev : Even j.val := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨k, by dsimp [j]; omega⟩
      rw [spectralProj_pathEigenvalue_self_rev, hj_ev.neg_one_pow, one_mul]
  let q₀ : ℕ := x / (2 * N); let r₀ : ℕ := x % (2 * N)
  have hr₀_lt : r₀ < 2 * N := Nat.mod_lt x (by omega)
  have hdiv : x = r₀ + 2 * N * q₀ := (Nat.mod_add_div x (2 * N)).symm
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hcos_r₀ : Real.cos ((x : ℝ) * Real.pi / (N : ℝ)) =
      Real.cos ((r₀ : ℝ) * Real.pi / (N : ℝ)) := by
    have hxR : (x : ℝ) = (r₀ : ℝ) + 2 * (N : ℝ) * (q₀ : ℝ) := by
      (conv_lhs => rw [hdiv]); push_cast; ring
    rw [show (x : ℝ) * Real.pi / (N : ℝ) =
        (r₀ : ℝ) * Real.pi / (N : ℝ) + (q₀ : ℤ) * (2 * Real.pi) by
      rw [hxR]; push_cast; field_simp [hN_ne], Real.cos_add_int_mul_two_pi]
  have hev_r₀ : Even x ↔ Even r₀ := by
    (conv_lhs => rw [hdiv]); rw [Nat.even_add]; simp [show Even (2 * N * q₀) from ⟨N * q₀, by ring⟩]
  have hndvd_r₀ : ¬ N ∣ r₀ * (u.val + 1) := fun ⟨k, hk⟩ ↦ hndvd <| by
    refine ⟨k + 2 * q₀ * (u.val + 1), ?_⟩
    change x * (u.val + 1) = N * _; rw [hdiv, add_mul, hk]; ring
  have hr₀_ne0 : r₀ ≠ 0 := fun h0 ↦ hndvd_r₀ (by simp [h0])
  have hr₀_neN : r₀ ≠ N := fun hN ↦ hndvd_r₀ ⟨u.val + 1, by rw [hN]⟩
  change Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
    ((2 * Real.cos ((x : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ))) _ _
  rw [hcos_r₀, show (if Even x then -γ else γ) = (if Even r₀ then -γ else γ) by simp [hev_r₀]]
  rcases lt_or_gt_of_ne hr₀_neN with hltN | hgtN
  · exact hsuff r₀ (by omega) hltN hndvd_r₀
  · let r₁ : ℕ := 2 * N - r₀
    have hcos_r₁ : Real.cos ((r₀ : ℝ) * Real.pi / (N : ℝ)) =
        Real.cos ((r₁ : ℝ) * Real.pi / (N : ℝ)) := by
      have hrR : (r₀ : ℝ) = 2 * (N : ℝ) - (r₁ : ℝ) := by
        rw [show r₀ = 2 * N - r₁ by omega, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [show (r₀ : ℝ) * Real.pi / (N : ℝ) =
          -((r₁ : ℝ) * Real.pi / (N : ℝ)) + (1 : ℤ) * (2 * Real.pi) by
        rw [hrR]; push_cast; field_simp [hN_ne]; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hev_r₁ : Even r₀ ↔ Even r₁ :=
      ⟨fun ⟨a, ha⟩ ↦ ⟨N - a, by omega⟩, fun ⟨a, ha⟩ ↦ ⟨N - a, by omega⟩⟩
    have hndvd_r₁ : ¬ N ∣ r₁ * (u.val + 1) := fun hdvd₁ ↦ hndvd_r₀ <| by
      rw [show r₀ * (u.val + 1) = 2 * N * (u.val + 1) - r₁ * (u.val + 1) by
        rw [← Nat.sub_mul]; congr 1; omega]
      exact Nat.dvd_sub ⟨2 * (u.val + 1), by ring⟩ hdvd₁
    rw [hcos_r₁, show (if Even r₀ then -γ else γ) = (if Even r₁ then -γ else γ) by simp [hev_r₁]]
    exact hsuff r₁ (by omega) (by omega) hndvd_r₁

private lemma not_three_le_gcd_of_hasPGSTWith_pathGraph {n : ℕ} {u : Fin n} {γ : ℂ}
    {t : ℕ → ℝ} (h : (pathGraph n).HasPGSTWith u u.rev γ t) {q : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) (hq_dvd : q ∣ n + 1) :
    ¬ (3 ≤ Nat.gcd ((n + 1) / Nat.gcd (n + 1) (u.val + 1)) (2 * ((n + 1) / q))) := by
  intro hd3
  let N : ℕ := n + 1; let a : ℕ := u.val + 1; let g : ℕ := Nat.gcd N a
  let N' : ℕ := N / g; let M : ℕ := N / q; let d : ℕ := Nat.gcd N' (2 * M)
  change 3 ≤ d at hd3
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.succ_pos n)
  have hpow_eq : ∀ r : ℕ, 1 ≤ r → r ≤ 2 → (if Even r then -γ else γ) ^ q = 1 := by
    intro r hr1 hr2
    have hndvd_d : ¬ d ∣ r := fun hd ↦ by have := Nat.le_of_dvd hr1 hd; omega
    have hx_ndvd : ∀ s : ℕ, ¬ N ∣ (r + 2 * M * s) * a := fun s hdvd ↦ hndvd_d <| by
      have hN_eq : g * N' = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)
      have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right N a)
      have hdvd' : g * N' ∣ g * ((r + 2 * M * s) * (a / g)) := by
        rw [hN_eq, show g * ((r + 2 * M * s) * (a / g)) = (r + 2 * M * s) * (g * (a / g)) by ring,
          ha_eq]
        exact hdvd
      have hN'_x : N' ∣ r + 2 * M * s := (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right
        ((Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd')
      simpa using Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left N' (2 * M)) hN'_x)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right N' (2 * M)) s)
    refine pow_eq_one_of_tendsto_cos_shift hq.two_le (t := t) (θ₀ := (r : ℝ) * Real.pi / (N : ℝ))
      fun s _ ↦ ?_
    have hqM : (N : ℝ) = (q : ℝ) * (M : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
    have hM_ne : (M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hq_dvd) hq.pos).ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
    have harg : (r : ℝ) * Real.pi / (N : ℝ) + 2 * Real.pi * (s : ℝ) / (q : ℝ) =
        ((r + 2 * M * s : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
      push_cast; rw [hqM]; field_simp [hq_ne, hM_ne]
    have hev : Even (r + 2 * M * s) ↔ Even r := by
      rw [Nat.even_add]; simp [show Even (2 * M * s) from ⟨M * s, by ring⟩]
    have ht_s := tendsto_exp_nat_cos_of_hasPGSTWith_pathGraph h (hx_ndvd s)
    simp only [hev] at ht_s
    simpa only [harg, Complex.ofReal_mul, Complex.ofReal_ofNat] using ht_s
  have h1 := hpow_eq 1 le_rfl (by omega); have h2 := hpow_eq 2 (by omega) le_rfl
  have hnot_ev1 : ¬ Even (1 : ℕ) := by decide
  have hev2 : Even (2 : ℕ) := by decide
  simp only [hnot_ev1, ↓reduceIte] at h1
  simp only [hev2, ↓reduceIte, hq_odd.neg_pow, h1] at h2; norm_num at h2

/-- **Van Bommel's characterization of pretty good state transfer on path graphs**:
`SimpleGraph.pathGraph n` exhibits pretty good state transfer between vertices `u` and `v` if and
only if `u ≠ v`, `(u + 1) + (v + 1) = n + 1` (`v = u.rev`), and either `n + 1 = 2 ^ k` (`k ≥ 1`) or
`n + 1 = 2 ^ k * p` (`p` an odd prime) with `2 ^ (k - 1) ∣ (u + 1)`. -/
theorem hasPrettyGoodStateTransfer_pathGraph_iff {n : ℕ} (u v : Fin n) :
    (pathGraph n).HasPrettyGoodStateTransfer u v ↔
      u ≠ v ∧ (u.val + 1) + (v.val + 1) = n + 1 ∧
        ((∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k) ∨
          (∃ k p : ℕ, p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 1) ∣ (u.val + 1))) := by
  constructor
  · intro h
    have hsum := add_eq_of_hasPrettyGoodStateTransfer_pathGraph h
    rw [hasPrettyGoodStateTransfer_def] at h; obtain ⟨γ, t, hpgst⟩ := h
    have huv : u ≠ v := (hasPGSTWith_def _ _ _ _ _).mp hpgst |>.1
    have hv_rev : v = u.rev := Fin.ext (by simp only [Fin.val_rev]; omega)
    subst hv_rev; refine ⟨huv, hsum, ?_⟩
    let N : ℕ := n + 1; let a : ℕ := u.val + 1; let g : ℕ := Nat.gcd N a; let N' : ℕ := N / g
    have h2a_ne : 2 * a ≠ N := fun h2a ↦
      huv (Fin.ext (by simp only [Fin.val_rev]; dsimp [a, N] at h2a; omega))
    have hgN' : g * N' = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)
    have hN'_ge3 : 3 ≤ N' := by
      have ha_lt : a < N := Nat.succ_lt_succ u.isLt
      have hg_le : g ≤ a := Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_right N a)
      have hN'_ge2 : 2 ≤ N' := by
        by_contra hlt2; have : g * N' ≤ g * 1 := Nat.mul_le_mul_left g (by omega); omega
      rcases eq_or_lt_of_le hN'_ge2 with h2 | hgt2
      · exfalso
        have hN_2g : N = 2 * g := by rw [← hgN', ← h2]; ring
        obtain ⟨c, hc⟩ := Nat.gcd_dvd_right N a
        have hc1 : c = 1 := by have : 0 < a := Nat.succ_pos _; nlinarith
        rw [hc, hc1, mul_one] at h2a_ne; exact h2a_ne hN_2g.symm
      · exact hgt2
    obtain ⟨k, m, hm_odd, hNm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
    change N = 2 ^ k * m at hNm
    by_cases hm1 : m = 1
    · left; rw [hm1, mul_one] at hNm
      have hk1 : 1 ≤ k := by
        by_contra hk0; have : k = 0 := by omega
        rw [this, pow_zero] at hNm
        have : 3 ≤ N := by
          have : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.succ_pos n); nlinarith
        omega
      exact ⟨k, hk1, hNm⟩
    · right
      have h4_imp_contra : 4 ∣ N' → False := fun h4 ↦ by
        let q : ℕ := m.minFac; have hq : q.Prime := Nat.minFac_prime hm1
        have hq_dvd_m : q ∣ m := m.minFac_dvd; have hq_odd : Odd q := hm_odd.of_dvd_nat hq_dvd_m
        have hq_dvd_N : q ∣ N := hNm ▸ dvd_mul_of_dvd_right hq_dvd_m (2 ^ k)
        have hk2 : 2 ≤ k := by
          by_contra hlt2
          have h4N : 4 ∣ N := dvd_trans h4 ⟨g, by rw [← hgN', mul_comm]⟩
          rw [hNm] at h4N
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · simp only [pow_zero, one_mul] at h4N
            exact (Nat.not_even_iff_odd.mpr hm_odd)
              (even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 4) h4N))
          · simp only [pow_one] at h4N
            exact (Nat.not_even_iff_odd.mpr hm_odd)
              (even_iff_two_dvd.mpr ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp h4N))
        have h4_2M : 4 ∣ 2 * (N / q) := by
          obtain ⟨m', hm'⟩ := hq_dvd_m
          have hNq : N / q = 2 ^ k * m' := Nat.eq_of_mul_eq_mul_left hq.pos
            (by rw [Nat.mul_div_cancel' hq_dvd_N, hNm, hm']; ring)
          obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 2 := ⟨k - 2, by omega⟩
          rw [hNq]; exact ⟨2 ^ (k₀ + 1) * m', by ring⟩
        have hd_ge4 : 4 ≤ Nat.gcd N' (2 * (N / q)) :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by have := hN'_ge3; omega))
            (Nat.dvd_gcd h4 h4_2M)
        exact not_three_le_gcd_of_hasPGSTWith_pathGraph hpgst hq hq_odd hq_dvd_N
          (le_trans (by decide) hd_ge4)
      have hm_prime : m.Prime := by
        by_contra hnot_p
        by_cases h4 : 4 ∣ N'
        · exact h4_imp_contra h4
        · let L : ℕ := if Even N' then N' / 2 else N'
          have hL : Odd L ∧ 3 ≤ L ∧ L ∣ N' := by
            by_cases hev : Even N'
            · simp only [L, hev, ↓reduceIte]; obtain ⟨x, hx⟩ := hev
              rw [show N' / 2 = x by omega]
              have hx_odd : Odd x := by
                rw [← Nat.not_even_iff_odd]; rintro ⟨y, rfl⟩; exact h4 ⟨y, by omega⟩
              exact ⟨hx_odd, by obtain ⟨z, hz⟩ := hx_odd; omega, ⟨2, by omega⟩⟩
            · simp only [L, hev, ↓reduceIte]
              exact ⟨Nat.not_even_iff_odd.mp hev, hN'_ge3, dvd_rfl⟩
          let p₁ : ℕ := L.minFac
          have hp₁ : p₁.Prime := Nat.minFac_prime (by have := hL.2.1; omega)
          have hp₁_odd : Odd p₁ := hL.1.of_dvd_nat L.minFac_dvd
          have hp₁_N' : p₁ ∣ N' := dvd_trans L.minFac_dvd hL.2.2
          have hp₁_m : p₁ ∣ m := ((Nat.coprime_two_right.mpr hp₁_odd).pow_right k
            ).dvd_of_dvd_mul_left (hNm ▸ dvd_trans hp₁_N' ⟨g, by rw [← hgN', mul_comm]⟩)
          let m₁ : ℕ := m / p₁
          have hm_eq : p₁ * m₁ = m := Nat.mul_div_cancel' hp₁_m
          have hm₁_ne1 : m₁ ≠ 1 := fun h1 ↦ by
            rw [h1, mul_one] at hm_eq; exact hnot_p (hm_eq ▸ hp₁)
          let q : ℕ := m₁.minFac; have hq : q.Prime := Nat.minFac_prime hm₁_ne1
          have hq_m : q ∣ m := dvd_trans m₁.minFac_dvd ⟨p₁, by rw [← hm_eq, mul_comm]⟩
          have hq_dvd_N : q ∣ N := hNm ▸ dvd_mul_of_dvd_right hq_m (2 ^ k)
          have hp₁_Nq : p₁ ∣ N / q := by
            obtain ⟨c, hc⟩ := m₁.minFac_dvd
            exact ⟨2 ^ k * c, Nat.eq_of_mul_eq_mul_left hq.pos
              (by rw [Nat.mul_div_cancel' hq_dvd_N, hNm, ← hm_eq, hc]; ring)⟩
          have hp₁_ge3 : 3 ≤ p₁ := by obtain ⟨r, hr⟩ := hp₁_odd; have := hp₁.two_le; omega
          have hd_ge3 : 3 ≤ Nat.gcd N' (2 * (N / q)) :=
            hp₁_ge3.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by have := hN'_ge3; omega))
              (Nat.dvd_gcd hp₁_N' (dvd_mul_of_dvd_right hp₁_Nq 2)))
          exact not_three_le_gcd_of_hasPGSTWith_pathGraph hpgst hq (hm_odd.of_dvd_nat hq_m)
            hq_dvd_N hd_ge3
      refine ⟨k, m, hm_prime, hm_odd, hNm, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · by_contra hnot_dvd; apply h4_imp_contra; by_contra hnot4
        by_cases hev : Even N'
        · obtain ⟨L, hL⟩ := hev
          have hL_odd : Odd L := by
            rw [← Nat.not_even_iff_odd]; rintro ⟨y, rfl⟩; exact hnot4 ⟨y, by omega⟩
          have h2k_dvd : 2 * 2 ^ (k - 1) ∣ 2 * (g * L) := by
            have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
              cases k with | zero => omega | succ k' => simp [pow_succ']
            rw [hpow, show 2 * (g * L) = N by rw [← hgN', hL]; ring, hNm]
            exact dvd_mul_right (2 ^ k) m
          have hcop : Nat.Coprime (2 ^ (k - 1)) L :=
            (Nat.coprime_two_left.mpr hL_odd).pow_left (k - 1)
          exact hnot_dvd (dvd_trans
            (hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp h2k_dvd))
            (Nat.gcd_dvd_right N a))
        · have hcop : Nat.Coprime (2 ^ k) N' :=
            (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp hev)).pow_left k
          have h2k_g : 2 ^ k ∣ g :=
            hcop.dvd_of_dvd_mul_right (by rw [hgN', hNm]; exact dvd_mul_right (2 ^ k) m)
          exact hnot_dvd (dvd_trans (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2k_g)
            (Nat.gcd_dvd_right N a))
  · rintro ⟨huv, hsum, hcond⟩
    have hv_rev : v = u.rev := Fin.ext (by simp only [Fin.val_rev]; omega)
    subst hv_rev
    obtain ⟨γ, t, _, _, hall⟩ := exists_universal_pgst_seq_pathGraph
      (hcond.imp id fun ⟨k, p, hp, hp_odd, heq, _⟩ ↦ ⟨k, p, hp, hp_odd, heq⟩)
    rw [hasPrettyGoodStateTransfer_def]; exact ⟨γ, t, hall u huv hcond⟩

/-! ### 3. Concrete Path Pretty Good State Transfer Witnesses -/

/-- Endpoints `0` and `3` of `SimpleGraph.pathGraph 4` exhibit pretty good state transfer
(even though `pathGraph 4` admits no perfect state transfer). -/
theorem hasPrettyGoodStateTransfer_pathGraph_four_zero_three :
    (pathGraph 4).HasPrettyGoodStateTransfer 0 3 := by
  rw [hasPrettyGoodStateTransfer_pathGraph_iff]
  exact ⟨by decide, by decide, Or.inr ⟨0, 5, by decide, ⟨2, rfl⟩, by norm_num, by norm_num⟩⟩

/-- Internal vertices `1` and `2` of `SimpleGraph.pathGraph 4` exhibit pretty good state
transfer. -/
theorem hasPrettyGoodStateTransfer_pathGraph_four_one_two :
    (pathGraph 4).HasPrettyGoodStateTransfer 1 2 := by
  rw [hasPrettyGoodStateTransfer_pathGraph_iff]
  exact ⟨by decide, by decide, Or.inr ⟨0, 5, by decide, ⟨2, rfl⟩, by norm_num, by norm_num⟩⟩

/-- Endpoints `0` and `4` of `SimpleGraph.pathGraph 5` (`n + 1 = 6 = 2 * 3`) exhibit pretty good
state transfer (even though `pathGraph 5` admits no perfect state transfer). -/
theorem hasPrettyGoodStateTransfer_pathGraph_five_zero_four :
    (pathGraph 5).HasPrettyGoodStateTransfer 0 4 := by
  rw [hasPrettyGoodStateTransfer_pathGraph_iff]
  exact ⟨by decide, by decide, Or.inr ⟨1, 3, by decide, ⟨1, rfl⟩, by norm_num, by norm_num⟩⟩

/-- `SimpleGraph.pathGraph 8` (`n + 1 = 9 = 3 ^ 2`) admits no pretty good state transfer between
any pair of vertices. -/
theorem not_hasPrettyGoodStateTransfer_pathGraph_eight (u v : Fin 8) :
    ¬ (pathGraph 8).HasPrettyGoodStateTransfer u v := by
  rw [hasPrettyGoodStateTransfer_pathGraph_iff]
  rintro ⟨_, _, ⟨k, hk1, h2k⟩ | ⟨k, p, hp, _, h9, _⟩⟩
  · have h9 : 9 = 2 ^ k := h2k
    have hev : Even (2 ^ k) := ⟨2 ^ (k - 1), by
      cases k with | zero => omega | succ k' => simp [pow_succ']; ring⟩
    exact (by decide : ¬ Even 9) (h9 ▸ hev)
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h9' : 9 = p := by rw [pow_zero, one_mul] at h9; exact h9
      exact (by decide : ¬ Nat.Prime 9) (h9' ▸ hp)
    · have h9' : 9 = 2 ^ k * p := h9
      have hev : Even (2 ^ k * p) := ⟨2 ^ (k - 1) * p, by
        cases k with | zero => omega | succ k' => simp [pow_succ']; ring⟩
      exact (by decide : ¬ Even 9) (h9' ▸ hev)

end SimpleGraph
