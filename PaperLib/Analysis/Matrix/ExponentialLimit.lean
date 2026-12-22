/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Matrix.Normed

/-!
# Exponential Product Formula in Banach Algebras and Matrix Rings

This module establishes the compound-interest exponential limit formula
$$\lim (1 + z_i a)^{m_i} = \exp(t a)$$
whenever $m_i \to \infty$ and $m_i z_i \to t$ in an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) and `a`
lies in a Banach algebra `A` over `𝕜` (without requiring `[Algebra ℚ A]` or `[NormOneClass A]`),
together with its specializations to `(1 + n⁻¹ • a) ^ n → exp a`,
`(1 + (t / n) • a) ^ n → exp (t • a)`, and `(1 + K⁻¹ • a) ^ ⌊t * K⌋₊ → exp ((t : 𝕜) • a)` for
`0 ≤ t`, as well as the corresponding matrix limits in the entrywise product topology
`instTopologicalSpaceMatrix` (and matrix-vector action `mulVec`).

## Main declarations

- `NormedSpace.tendsto_one_add_smul_pow_exp_of_tendsto`: general filter limit
  `(1 + z i • a) ^ m i → exp (t • a)` for `m i → ∞` and `m i * z i → t` in a Banach algebra.
- `NormedSpace.tendsto_one_add_inv_smul_pow_exp`: `(1 + (n : 𝕜)⁻¹ • a) ^ n → exp a`.
- `NormedSpace.tendsto_one_add_div_smul_pow_exp`: `(1 + (t / (n : 𝕜)) • a) ^ n → exp (t • a)`.
- `NormedSpace.tendsto_one_add_inv_smul_pow_floor_exp`:
  `(1 + (K : 𝕜)⁻¹ • a) ^ ⌊t * K⌋₊ → exp ((t : 𝕜) • a)` for `0 ≤ t`.
- `Matrix.tendsto_one_add_smul_pow_exp_of_tendsto`, `Matrix.tendsto_one_add_inv_smul_pow_exp`,
  `Matrix.tendsto_one_add_div_smul_pow_exp`, `Matrix.tendsto_one_add_inv_smul_pow_floor_exp`, and
  `Matrix.tendsto_one_add_inv_smul_pow_mulVec_exp`: corresponding matrix limits in the canonical
  entrywise matrix topology (no norm typeclass hypothesis required).

## References

- N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Section 10.1.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Section 6.2.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222, 2015,
  Chapter 2.
* José Manuel Rodríguez Caballero, *Renormalized Wolfram model exhibiting non-relativistic
  quantum behavior*, arXiv:2108.08300 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter
open scoped Nat Topology

namespace NormedSpace

private lemma continuous_exp_of_rclike {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] :
    Continuous (NormedSpace.exp : A → A) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : A),
    ← NormedSpace.expSeries_radius_eq_top 𝕜 A]
  exact NormedSpace.continuousOn_exp (𝕂 := 𝕜) (𝔸 := A)

private lemma norm_exp_sub_one_add_smul_pow_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {m : ℕ} (hm : 0 < m) (w : 𝕜) (a : A)
    {R : ℝ} (hR : ‖(m : 𝕜) * w‖ * ‖a‖ ≤ R) :
    ‖NormedSpace.exp (((m : 𝕜) * w) • a) - (1 + w • a) ^ m‖ ≤
      Real.exp R - (1 + R / (m : ℝ)) ^ m := by
  let y : 𝕜 := (m : 𝕜) * w
  have hm_ne : m ≠ 0 := hm.ne'
  have hm_k : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hm_r_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_eq : w = (m : 𝕜)⁻¹ * y := by
    dsimp [y]
    rw [← mul_assoc, inv_mul_cancel₀ hm_k, one_mul]
  let f : ℕ → A := fun k ↦ (k !⁻¹ : 𝕜) • (y • a) ^ k
  let g : ℕ → A := fun k ↦ (m.choose k : 𝕜) • (w • a) ^ k
  have hf : HasSum f (NormedSpace.exp (y • a)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (y • a)
  have hg_sum : ∑ k ∈ Finset.range (m + 1), g k = (1 + w • a) ^ m := by
    rw [add_comm (1 : A) (w • a), (Commute.one_right (w • a)).add_pow m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g, one_pow, mul_one]
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  have hg : HasSum g ((1 + w • a) ^ m) := by
    rw [← hg_sum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
    simp [g, Nat.choose_eq_zero_of_lt hk]
  have hfg : HasSum (fun k ↦ f k - g k) (NormedSpace.exp (y • a) - (1 + w • a) ^ m) :=
    hf.sub hg
  let c : ℕ → ℝ := fun k ↦ (k ! : ℝ)⁻¹ - (m.choose k : ℝ) / (m : ℝ) ^ k
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by
    dsimp [c]
    rw [sub_nonneg, div_le_iff₀ (pow_pos hm_r_pos k)]
    have hle := Nat.choose_le_pow_div (α := ℝ) k m
    rwa [div_eq_mul_inv, mul_comm] at hle
  have h_term : ∀ k : ℕ, ‖f k - g k‖ ≤ c k * R ^ k := by
    intro k
    cases k with
    | zero =>
      simp [f, g, c]
    | succ k =>
      have hk_pos : 0 < k + 1 := Nat.succ_pos k
      have hc_cast : ((c (k + 1) : ℝ) : 𝕜) =
          ((k + 1)! : 𝕜)⁻¹ - (m.choose (k + 1) : 𝕜) / (m : 𝕜) ^ (k + 1) := by
        dsimp [c]
        push_cast
        rfl
      have hw_pow : w ^ (k + 1) = ((m : 𝕜) ^ (k + 1))⁻¹ * y ^ (k + 1) := by
        rw [hw_eq, mul_pow, inv_pow]
      have h_diff : f (k + 1) - g (k + 1) =
          (((c (k + 1) : ℝ) : 𝕜) * y ^ (k + 1)) • a ^ (k + 1) := by
        dsimp [f, g]
        rw [smul_pow, smul_pow, smul_smul, smul_smul, hw_pow,
          ← mul_assoc (m.choose (k + 1) : 𝕜), ← div_eq_mul_inv,
          ← sub_smul, ← sub_mul, hc_cast]
      rw [h_diff]
      calc
        ‖(((c (k + 1) : ℝ) : 𝕜) * y ^ (k + 1)) • a ^ (k + 1)‖
            ≤ ‖((c (k + 1) : ℝ) : 𝕜) * y ^ (k + 1)‖ * ‖a ^ (k + 1)‖ := norm_smul_le _ _
        _ = c (k + 1) * ‖y‖ ^ (k + 1) * ‖a ^ (k + 1)‖ := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hc_nonneg (k + 1)), norm_pow]
        _ ≤ c (k + 1) * ‖y‖ ^ (k + 1) * ‖a‖ ^ (k + 1) := by
          gcongr
          · exact mul_nonneg (hc_nonneg (k + 1)) (pow_nonneg (norm_nonneg y) _)
          · exact norm_pow_le' a hk_pos
        _ = c (k + 1) * (‖y‖ * ‖a‖) ^ (k + 1) := by rw [mul_assoc, ← mul_pow]
        _ ≤ c (k + 1) * R ^ (k + 1) := by
          gcongr
          exact hc_nonneg (k + 1)
  have h_exp_R : HasSum (fun k ↦ (k ! : ℝ)⁻¹ * R ^ k) (Real.exp R) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
  have h_bin_R_sum :
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) / (m : ℝ) ^ k) * R ^ k =
        (1 + R / (m : ℝ)) ^ m := by
    rw [add_comm (1 : ℝ) (R / (m : ℝ)), add_pow (R / (m : ℝ)) 1 m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, div_pow, div_mul_eq_mul_div, mul_comm ((m.choose k : ℝ)),
      div_mul_eq_mul_div, mul_comm (R ^ k)]
  have h_bin_R :
      HasSum (fun k ↦ ((m.choose k : ℝ) / (m : ℝ) ^ k) * R ^ k) ((1 + R / (m : ℝ)) ^ m) := by
    rw [← h_bin_R_sum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
    simp [Nat.choose_eq_zero_of_lt hk]
  have hcR : HasSum (fun k ↦ c k * R ^ k) (Real.exp R - (1 + R / (m : ℝ)) ^ m) := by
    have hsub := h_exp_R.sub h_bin_R
    refine hsub.congr_fun fun k ↦ ?_
    dsimp [c]
    ring
  have hle : ∀ s : Finset ℕ,
      ‖∑ k ∈ s, (f k - g k)‖ ≤ ∑ k ∈ s, c k * R ^ k := fun s ↦
    (norm_sum_le s _).trans (Finset.sum_le_sum fun k _ ↦ h_term k)
  exact le_of_tendsto_of_tendsto' hfg.norm hcR hle

/-- In a Banach algebra `A` over an `RCLike` scalar field `𝕜`, if `m i → ∞` and
`(m i : 𝕜) * z i → t` along a filter `l`, then `(1 + z i • a) ^ m i → NormedSpace.exp (t • a)`.
Neither `[Algebra ℚ A]` nor `[NormOneClass A]` is required. -/
theorem tendsto_one_add_smul_pow_exp_of_tendsto
    {α 𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {l : Filter α} {m : α → ℕ} {z : α → 𝕜} {t : 𝕜} {a : A}
    (hm : Tendsto m l atTop) (hz : Tendsto (fun i ↦ (m i : 𝕜) * z i) l (𝓝 t)) :
    Tendsto (fun i ↦ (1 + z i • a) ^ m i) l (𝓝 (NormedSpace.exp (t • a))) := by
  let R : ℝ := (‖t‖ + 1) * ‖a‖
  have h_bound : ∀ᶠ i in l, ‖(m i : 𝕜) * z i‖ * ‖a‖ ≤ R := by
    have hlt : ∀ᶠ i in l, ‖(m i : 𝕜) * z i‖ < ‖t‖ + 1 :=
      hz.norm.eventually (gt_mem_nhds (lt_add_one ‖t‖))
    refine hlt.mono fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg a)
  have h_pos : ∀ᶠ i in l, 0 < m i := hm.eventually (eventually_gt_atTop 0)
  have h_err_le : ∀ᶠ i in l,
      ‖NormedSpace.exp (((m i : 𝕜) * z i) • a) - (1 + z i • a) ^ m i‖ ≤
        Real.exp R - (1 + R / (m i : ℝ)) ^ m i :=
    (h_pos.and h_bound).mono fun i ⟨hmi, hRi⟩ ↦
      norm_exp_sub_one_add_smul_pow_le hmi (z i) a hRi
  have h_rhs_tendsto :
      Tendsto (fun i ↦ Real.exp R - (1 + R / (m i : ℝ)) ^ m i) l (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ Real.exp R - (1 + R / (n : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := Real.exp R)).sub (Real.tendsto_one_add_div_pow_exp R)
    exact hnat.comp hm
  have h_err_norm :
      Tendsto (fun i ↦ ‖NormedSpace.exp (((m i : 𝕜) * z i) • a) - (1 + z i • a) ^ m i‖)
        l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) h_err_le
  have h_err :
      Tendsto (fun i ↦ NormedSpace.exp (((m i : 𝕜) * z i) • a) - (1 + z i • a) ^ m i)
        l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h_err_norm
  have h_exp :
      Tendsto (fun i ↦ NormedSpace.exp (((m i : 𝕜) * z i) • a)) l
        (𝓝 (NormedSpace.exp (t • a))) :=
    ((continuous_exp_of_rclike (𝕜 := 𝕜) (A := A)).tendsto _).comp (hz.smul_const a)
  simpa only [sub_sub_cancel, sub_zero] using h_exp.sub h_err

/-- In a Banach algebra `A` over an `RCLike` field `𝕜`, `(1 + (n : 𝕜)⁻¹ • a) ^ n` converges to
`NormedSpace.exp a` as `n → ∞`. -/
theorem tendsto_one_add_inv_smul_pow_exp
    {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] (a : A) :
    Tendsto (fun n : ℕ ↦ (1 + (n : 𝕜)⁻¹ • a) ^ n) atTop (𝓝 (NormedSpace.exp a)) := by
  have hz : Tendsto (fun n : ℕ ↦ (n : 𝕜) * (n : 𝕜)⁻¹) atTop (𝓝 (1 : 𝕜)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)).symm
  simpa only [one_smul] using
    tendsto_one_add_smul_pow_exp_of_tendsto (m := fun n : ℕ ↦ n) (a := a) tendsto_id hz

/-- In a Banach algebra `A` over an `RCLike` field `𝕜`, `(1 + (t / (n : 𝕜)) • a) ^ n` converges to
`NormedSpace.exp (t • a)` as `n → ∞`. -/
theorem tendsto_one_add_div_smul_pow_exp
    {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    (t : 𝕜) (a : A) :
    Tendsto (fun n : ℕ ↦ (1 + (t / (n : 𝕜)) • a) ^ n) atTop (𝓝 (NormedSpace.exp (t • a))) := by
  have hz : Tendsto (fun n : ℕ ↦ (n : 𝕜) * (t / (n : 𝕜))) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn)).symm
  exact tendsto_one_add_smul_pow_exp_of_tendsto (m := fun n : ℕ ↦ n) (a := a) tendsto_id hz

/-- In a Banach algebra `A` over an `RCLike` field `𝕜`, for `0 ≤ t`,
`(1 + (K : 𝕜)⁻¹ • a) ^ ⌊t * K⌋₊` converges to `NormedSpace.exp ((t : 𝕜) • a)` as `K → ∞`. -/
theorem tendsto_one_add_inv_smul_pow_floor_exp
    {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {t : ℝ} (ht : 0 ≤ t) (a : A) :
    Tendsto (fun K : ℕ ↦ (1 + (K : 𝕜)⁻¹ • a) ^ Nat.floor (t * K)) atTop
      (𝓝 (NormedSpace.exp ((t : 𝕜) • a))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hm : Tendsto (fun K : ℕ ↦ Nat.floor (t * K)) atTop atTop :=
      tendsto_nat_floor_mul_atTop t ht_pos
    have hz_real : Tendsto (fun K : ℕ ↦ (Nat.floor (t * (K : ℝ)) : ℝ) / (K : ℝ)) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
    have hz :
        Tendsto (fun K : ℕ ↦ (Nat.floor (t * K) : 𝕜) * (K : 𝕜)⁻¹) atTop (𝓝 (t : 𝕜)) := by
      have hmap := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto t).comp hz_real
      refine hmap.congr fun K ↦ ?_
      simp [div_eq_mul_inv]
    exact tendsto_one_add_smul_pow_exp_of_tendsto (a := a) hm hz

end NormedSpace

namespace Matrix

/-- For square matrices over an `RCLike` field `𝕜`, if `m i → ∞` and `(m i : 𝕜) * z i → t`
along a filter `l`, then `(1 + z i • M) ^ m i → NormedSpace.exp (t • M)` in the canonical
entrywise matrix topology. -/
theorem tendsto_one_add_smul_pow_exp_of_tendsto
    {α n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {l : Filter α} {m : α → ℕ} {z : α → 𝕜} {t : 𝕜} {M : Matrix n n 𝕜}
    (hm : Tendsto m l atTop) (hz : Tendsto (fun i ↦ (m i : 𝕜) * z i) l (𝓝 t)) :
    Tendsto (fun i ↦ (1 + z i • M) ^ m i) l (𝓝 (NormedSpace.exp (t • M))) := by
  have hbridge :
      ∃ L : Matrix n n 𝕜,
        (∀ i j : n, Tendsto (fun idx ↦ ((1 + z idx • M) ^ m idx) i j) l (𝓝 (L i j))) ∧
        (∀ i j : n, HasSum (fun k : ℕ ↦ ((k !⁻¹ : 𝕜) • (t • M) ^ k) i j) (L i j)) := by
    open scoped Matrix.Norms.Operator in
    refine ⟨NormedSpace.exp (t • M), ?_, ?_⟩
    · intro i j
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim :=
        NormedSpace.tendsto_one_add_smul_pow_exp_of_tendsto (A := Matrix n n 𝕜) (a := M) hm hz
      have hnorm : Tendsto (fun idx ↦ ‖(1 + z idx • M) ^ m idx - NormedSpace.exp (t • M)‖)
          l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun idx ↦ ?_)
      exact Matrix.norm_apply_le_linfty_opNorm ((1 + z idx • M) ^ m idx - NormedSpace.exp (t • M))
        i j
    · intro i j
      have hsum : HasSum (fun k : ℕ ↦ (k !⁻¹ : 𝕜) • (t • M) ^ k) (NormedSpace.exp (t • M)) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (t • M)
      rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : Tendsto (fun s : Finset ℕ ↦
          ‖(∑ k ∈ s, (k !⁻¹ : 𝕜) • (t • M) ^ k) - NormedSpace.exp (t • M)‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun s ↦ ?_)
      simpa only [Matrix.sub_apply, Matrix.sum_apply] using Matrix.norm_apply_le_linfty_opNorm
        ((∑ k ∈ s, (k !⁻¹ : 𝕜) • (t • M) ^ k) - NormedSpace.exp (t • M)) i j
  rcases hbridge with ⟨L, hlim_entry, hsum_entry⟩
  have hsum : HasSum (fun k : ℕ ↦ (k !⁻¹ : 𝕜) • (t • M) ^ k) L := by
    rw [HasSum]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have h := hsum_entry i j
    rw [HasSum] at h
    simpa only [Matrix.sum_apply] using h
  have hL : L = NormedSpace.exp (t • M) := by
    rw [NormedSpace.exp_eq_tsum 𝕜]
    exact hsum.tsum_eq.symm
  rw [← hL]
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hlim_entry i j

/-- For a square matrix `M` over an `RCLike` field `𝕜`, `(1 + (k : 𝕜)⁻¹ • M) ^ k` converges to
`NormedSpace.exp M` in the canonical entrywise matrix topology as `k → ∞`. -/
theorem tendsto_one_add_inv_smul_pow_exp
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (M : Matrix n n 𝕜) :
    Tendsto (fun k : ℕ ↦ (1 + (k : 𝕜)⁻¹ • M) ^ k) atTop (𝓝 (NormedSpace.exp M)) := by
  have hz : Tendsto (fun k : ℕ ↦ (k : 𝕜) * (k : 𝕜)⁻¹) atTop (𝓝 (1 : 𝕜)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk)).symm
  simpa only [one_smul] using
    tendsto_one_add_smul_pow_exp_of_tendsto (m := fun k : ℕ ↦ k) (M := M) tendsto_id hz

/-- For a square matrix `M` over an `RCLike` field `𝕜` and `t : 𝕜`,
`(1 + (t / (k : 𝕜)) • M) ^ k` converges to `NormedSpace.exp (t • M)` in the canonical entrywise
matrix topology as `k → ∞`. -/
theorem tendsto_one_add_div_smul_pow_exp
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (t : 𝕜) (M : Matrix n n 𝕜) :
    Tendsto (fun k : ℕ ↦ (1 + (t / (k : 𝕜)) • M) ^ k) atTop
      (𝓝 (NormedSpace.exp (t • M))) := by
  have hz : Tendsto (fun k : ℕ ↦ (k : 𝕜) * (t / (k : 𝕜))) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    exact (mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hk)).symm
  exact tendsto_one_add_smul_pow_exp_of_tendsto (m := fun k : ℕ ↦ k) (M := M) tendsto_id hz

/-- For a square matrix `M` over an `RCLike` field `𝕜` and `0 ≤ t`,
`(1 + (K : 𝕜)⁻¹ • M) ^ ⌊t * K⌋₊` converges to `NormedSpace.exp ((t : 𝕜) • M)` in the canonical
entrywise matrix topology as `K → ∞`. -/
theorem tendsto_one_add_inv_smul_pow_floor_exp
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {t : ℝ} (ht : 0 ≤ t) (M : Matrix n n 𝕜) :
    Tendsto (fun K : ℕ ↦ (1 + (K : 𝕜)⁻¹ • M) ^ Nat.floor (t * K)) atTop
      (𝓝 (NormedSpace.exp ((t : 𝕜) • M))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hm : Tendsto (fun K : ℕ ↦ Nat.floor (t * K)) atTop atTop :=
      tendsto_nat_floor_mul_atTop t ht_pos
    have hz_real : Tendsto (fun K : ℕ ↦ (Nat.floor (t * (K : ℝ)) : ℝ) / (K : ℝ)) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
    have hz :
        Tendsto (fun K : ℕ ↦ (Nat.floor (t * K) : 𝕜) * (K : 𝕜)⁻¹) atTop (𝓝 (t : 𝕜)) := by
      have hmap := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto t).comp hz_real
      refine hmap.congr fun K ↦ ?_
      simp [div_eq_mul_inv]
    exact tendsto_one_add_smul_pow_exp_of_tendsto (M := M) hm hz

/-- For a square matrix `M` over an `RCLike` field `𝕜`, `0 ≤ t`, and `v : n → 𝕜`,
`((1 + (K : 𝕜)⁻¹ • M) ^ ⌊t * K⌋₊) *ᵥ v` converges to `NormedSpace.exp ((t : 𝕜) • M) *ᵥ v`
as `K → ∞`. -/
theorem tendsto_one_add_inv_smul_pow_mulVec_exp
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {t : ℝ} (ht : 0 ≤ t) (M : Matrix n n 𝕜) (v : n → 𝕜) :
    Tendsto (fun K : ℕ ↦ ((1 + (K : 𝕜)⁻¹ • M) ^ Nat.floor (t * K)) *ᵥ v) atTop
      (𝓝 (NormedSpace.exp ((t : 𝕜) • M) *ᵥ v)) :=
  ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp
    (tendsto_one_add_inv_smul_pow_floor_exp ht M)

end Matrix
