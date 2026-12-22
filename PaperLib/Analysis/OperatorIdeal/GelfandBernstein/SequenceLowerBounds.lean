/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lower Bounds for Finite-Dimensional Banach Sequence-Space Gelfand Numbers

This module proves all lower bounds in the Vybíral (2008) / Gluskin (1983) / Kashin (1977)
characterization of Gelfand numbers `c_m(id: ℓ_p^N(𝕜) → ℓ_q^N(𝕜))` over an arbitrary
`RCLike 𝕜` field (`ℝ` or `ℂ`), completely under standard Lean axioms:

1. **Universal Hölder lower bound** (`1 ≤ p ≤ q ≤ ∞`, `m < N`):
   `c_m ≥ N^(1/q - 1/p)`.
2. **Hahn–Banach trace–Frobenius lower bound** (`1 ≤ p ≤ 2 ≤ q ≤ ∞`, `1 ≤ m < N`):
   `c_m ≥ (1 / 2) * min 1 (N^(1 - 1/p) * m^(-1/2)) * √(1 - m/N)`.
3. **$s$-sparse sign-vector averaging lower bound** (`1 < p < q ≤ 2`, `1 ≤ m < N`):
   `c_m ≥ c_{p,q} * (min 1 (N^(1 - 1/p) * m^(-1/2))) ^ ((1/p - 1/q) / (1/p - 1/2))`.

## Main results

* `PaperLib.NormedSpace.lpFin_holder_lower_bound`: universal Hölder lower bound.
* `PaperLib.NormedSpace.lpFin_trace_frobenius_lower_bound`: Hahn–Banach trace–Frobenius lower
  bound covering `1 ≤ p ≤ 2 ≤ q ≤ ∞`.
* `PaperLib.NormedSpace.lpFin_sparse_sign_lower_bound`: sharp lower bound for `1 < p < q ≤ 2`.

*:
  * `lpFin_holder_lower_bound`.
  * `lpFin_trace_frobenius_lower_bound`.
  * `lpFin_sparse_sign_lower_bound`.

## References

* B. S. Kashin, *Diameters of some finite-dimensional sets and classes of smooth functions*
  (1977), Izv. Akad. Nauk SSSR Ser. Mat. 41, 334–351 / Math. USSR-Izv. 11 (1977), 317–333.
* E. D. Gluskin, *Norms of random matrices and widths of finite-dimensional sets* (1983),
  Mat. Sb. (N.S.) 120(162), no. 2, 180–189 / Math. USSR-Sb. 48 (1984), no. 1, 173–182,
  Theorem 1, doi:10.1070/SM1984v048n01ABEH002667.
* J. Vybíral, *Widths of embeddings in function spaces* (2008), J. Complexity 24(4), 545–570,
  Lemma 4.7, doi:10.1016/j.jco.2008.01.002.
-/

public section

noncomputable section

open scoped ENNReal NNReal BigOperators InnerProductSpace

universe u

namespace PaperLib.NormedSpace

section Helpers

/-- Linear equivalence identifying `lp (fun _ : Fin N ↦ 𝕜) p` with `Fin N → 𝕜`. -/
private def lpFinLinearEquiv (𝕜 : Type u) [NontriviallyNormedField 𝕜] (N : ℕ) (p : ℝ≥0∞) :
    lp (fun _ : Fin N ↦ 𝕜) p ≃ₗ[𝕜] (Fin N → 𝕜) where
  toFun x := ⇑x
  invFun v := ⟨v, Memℓp.all v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma finiteDimensional_lpFin (𝕜 : Type u) [NontriviallyNormedField 𝕜] (N : ℕ)
    (p : ℝ≥0∞) : FiniteDimensional 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p) :=
  (lpFinLinearEquiv 𝕜 N p).symm.finiteDimensional

private lemma finrank_lpFin (𝕜 : Type u) [NontriviallyNormedField 𝕜] (N : ℕ) (p : ℝ≥0∞) :
    Module.finrank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p) = N := by
  rw [(lpFinLinearEquiv 𝕜 N p).finrank_eq, Module.finrank_fin_fun]

private lemma lpFin_norm_eq_sum_rpow {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p : ℝ≥0∞}
    (hp0 : 0 < p.toReal) (x : lp (fun _ : Fin N ↦ 𝕜) p) :
    ‖x‖ = (∑ i : Fin N, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lp.norm_eq_tsum_rpow hp0 x, tsum_fintype]

private lemma lpFin_norm_top_le_norm {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {q : ℝ≥0∞}
    (hq : q ≠ 0) (x : lp (fun _ : Fin N ↦ 𝕜) q) (i : Fin N) :
    ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm hq x i

/-- Hölder inequality for finite sums of nonnegative real numbers:
`∑ i ∈ s, a i ^ r ≤ (s.card : ℝ) ^ (1 - r / s') * (∑ i ∈ s, a i ^ s') ^ (r / s')`
for `0 < r ≤ s'`. -/
private lemma finset_sum_rpow_le_card_mul_rpow {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    (∑ i ∈ s, a i ^ r) ^ (1 / r) ≤
      (s.card : ℝ) ^ (1 / r - 1 / t) * (∑ i ∈ s, a i ^ t) ^ (1 / t) := by
  have ht : 0 < t := hr.trans_le hrt
  rcases eq_or_lt_of_le hrt with rfl | hlt
  · simp [sub_self, Real.rpow_zero]
  · set u := t / r
    have hu : 1 < u := (one_lt_div hr).mpr hlt
    set v := u / (u - 1)
    have hconj : u.HolderConjugate v := Real.holderConjugate_iff.mpr ⟨hu, by
      dsimp [v]; field_simp [(sub_pos.mpr hu).ne']; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq s (fun i ↦ a i ^ r) (fun _ ↦ (1 : ℝ)) hconj
    have hsum_le : ∑ i ∈ s, a i ^ r ≤
        (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
      calc ∑ i ∈ s, a i ^ r
          = ∑ i ∈ s, a i ^ r * 1 := by simp
        _ ≤ (∑ i ∈ s, |a i ^ r| ^ u) ^ (1 / u) * (∑ _ ∈ s, |(1 : ℝ)| ^ v) ^ (1 / v) := hholder
        _ = (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_of_nonneg (Real.rpow_nonneg (ha i hi) _),
                ← Real.rpow_mul (ha i hi)]
              congr 1
              dsimp [u]; field_simp [hr.ne']
            · simp
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) hsum_le
      (one_div_nonneg.mpr hr.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦
        Real.rpow_nonneg (ha i hi) _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have he1 : (1 / u) * (1 / r) = 1 / t := by
      dsimp [u]; field_simp [hr.ne', ht.ne']
    have he2 : (1 / v) * (1 / r) = 1 / r - 1 / t := by
      dsimp [v, u]; field_simp [hr.ne', ht.ne', (sub_pos.mpr hlt).ne']
    rw [he1, he2, mul_comm] at hpow
    exact hpow

/-- Monotonicity of finite `ℓ_p` norms: for `1 ≤ p ≤ q` (with `q ≠ ⊤` or `q = ⊤`),
`‖x‖_q ≤ ‖x‖_p`. -/
private lemma lpFin_norm_le_of_le {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (x : Fin N → 𝕜) :
    ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤
      ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) p)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq)).ne'
  by_cases hq_top : q = ⊤
  · subst hq_top
    have : Fact (1 ≤ p) := ⟨hp1⟩
    rw [lp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ lp.norm_apply_le_norm hp0
      (⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) p) i) (norm_nonneg _)
  · have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_r : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    rw [lpFin_norm_eq_sum_rpow hq_pos, lpFin_norm_eq_sum_rpow hp_pos]
    simp only [lp.coe_mk]
    set S := (∑ i : Fin N, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
    by_cases hS : S = 0
    · have hx0 : ∀ i : Fin N, x i = 0 := fun i ↦ by
        have hsum0 : ∑ j : Fin N, ‖x j‖ ^ p.toReal = 0 := by
          by_contra hne
          have hpos : 0 < ∑ j : Fin N, ‖x j‖ ^ p.toReal :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos _).ne' hS
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
          Real.rpow_nonneg (norm_nonneg (x j)) p.toReal).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hi0)
      rw [hS]
      simp [hx0, Real.zero_rpow hq_pos.ne', Real.zero_rpow (inv_ne_zero hq_pos.ne')]
    · have hsum_pos : 0 < ∑ i : Fin N, ‖x i‖ ^ p.toReal := by
        by_contra hle
        push Not at hle
        have h0 : ∑ i : Fin N, ‖x i‖ ^ p.toReal = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        exact hS (by dsimp [S]; rw [h0, Real.zero_rpow (one_div_ne_zero hp_pos.ne')])
      have hS_pos : 0 < S := Real.rpow_pos_of_pos hsum_pos _
      have hSp : S ^ p.toReal = ∑ i : Fin N, ‖x i‖ ^ p.toReal := by
        dsimp [S]; rw [← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hterm : ∀ i : Fin N,
          ‖x i‖ ^ q.toReal ≤ S ^ (q.toReal - p.toReal) * ‖x i‖ ^ p.toReal := by
        intro i
        have hleS : ‖x i‖ ≤ S := by
          have h1 : ‖x i‖ ^ p.toReal ≤ S ^ p.toReal := by
            rw [hSp]
            exact Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ p.toReal)
              (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
          exact (Real.rpow_le_rpow_iff (norm_nonneg _) hS_pos.le hp_pos).mp h1
        by_cases hxi : ‖x i‖ = 0
        · rw [hxi, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne', mul_zero]
        · have hxi_pos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
          have h1 : ‖x i‖ ^ (q.toReal - p.toReal) ≤ S ^ (q.toReal - p.toReal) :=
            Real.rpow_le_rpow hxi_pos.le hleS (sub_nonneg.mpr hpq_r)
          calc ‖x i‖ ^ q.toReal
              = ‖x i‖ ^ (q.toReal - p.toReal) * ‖x i‖ ^ p.toReal := by
                rw [← Real.rpow_add hxi_pos]; ring_nf
            _ ≤ S ^ (q.toReal - p.toReal) * ‖x i‖ ^ p.toReal :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hxi_pos.le _)
      have hsum_q : ∑ i : Fin N, ‖x i‖ ^ q.toReal ≤ S ^ q.toReal := by
        calc ∑ i : Fin N, ‖x i‖ ^ q.toReal
            ≤ ∑ i : Fin N, S ^ (q.toReal - p.toReal) * ‖x i‖ ^ p.toReal :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = S ^ (q.toReal - p.toReal) * ∑ i : Fin N, ‖x i‖ ^ p.toReal :=
              (Finset.mul_sum ..).symm
          _ = S ^ (q.toReal - p.toReal) * S ^ p.toReal := by rw [hSp]
          _ = S ^ q.toReal := by rw [← Real.rpow_add hS_pos]; ring_nf
      calc (∑ i : Fin N, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (S ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum_q (one_div_nonneg.mpr hq_pos.le)
        _ = S := by
            rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Reverse Hölder bound on `Fin N → 𝕜`: for `1 ≤ p ≤ q ≤ ∞`,
`‖x‖_p ≤ N^(1/p - 1/q) * ‖x‖_q` (with `1/∞ = 0`). -/
private lemma lpFin_norm_p_le_rpow_mul_q {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (hpq : p ≤ q) (x : Fin N → 𝕜) :
    ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) p)‖ ≤
      (N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) *
        ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [lpFin_norm_eq_sum_rpow hp_pos]
  by_cases hq_top : q = ⊤
  · subst hq_top
    simp only [↓reduceIte, sub_zero]
    set M := ‖(⟨x, Memℓp.all (p := ⊤) x⟩ : lp (fun _ : Fin N ↦ 𝕜) ⊤)‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hxi : ∀ i : Fin N, ‖x i‖ ≤ M := fun i ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero
        (⟨x, Memℓp.all (p := ⊤) x⟩ : lp (fun _ : Fin N ↦ 𝕜) ⊤) i
    calc (∑ i : Fin N, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ _i : Fin N, M ^ p.toReal) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
            (one_div_nonneg.mpr hp_pos.le)
          exact Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hxi i) hp_pos.le
      _ = ((N : ℝ) * M ^ p.toReal) ^ (1 / p.toReal) := by simp
      _ = (N : ℝ) ^ (1 / p.toReal) * M := by
          rw [Real.mul_rpow (Nat.cast_nonneg N) (Real.rpow_nonneg hM_nn _),
            ← Real.rpow_mul hM_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · simp only [hq_top, ↓reduceIte]
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq)).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [lpFin_norm_eq_sum_rpow hq_pos]
    simpa [Fintype.card_fin] using finset_sum_rpow_le_card_mul_rpow (Finset.univ : Finset (Fin N))
      (a := fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) hp_pos (ENNReal.toReal_mono hq_top hpq)

end Helpers

section HolderLower

/-- **Universal Hölder lower bound**: for `1 ≤ p ≤ q ≤ ∞` (with `p ≠ ⊤`), `m < N`, and every
submodule `M` of `ℓ_p^N(𝕜)` of codimension at most `m`, if `‖x‖_q ≤ ε * ‖x‖_p` for all `x ∈ M`,
then `N^(1/q - 1/p) ≤ ε`. -/
theorem lpFin_holder_lower_bound {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ} (hmn : m < N)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (hpq : p ≤ q)
    (M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p))
    (hM : Module.rank 𝕜 ((lp (fun _ : Fin N ↦ 𝕜) p) ⧸ M) ≤ m)
    {ε : ℝ} (hε : ∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ ε * ‖x‖) :
    (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p.toReal) ≤ ε := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have := finiteDimensional_lpFin 𝕜 N p
  have hcodim : Module.finrank 𝕜 ((lp (fun _ : Fin N ↦ 𝕜) p) ⧸ M) ≤ m := by
    have hr := hM
    rw [← Module.finrank_eq_rank] at hr
    exact_mod_cast hr
  have hsum := Submodule.finrank_quotient_add_finrank M
  rw [finrank_lpFin] at hsum
  have hM_pos : 0 < Module.finrank 𝕜 M := by omega
  have hM_nontriv : ∃ x ∈ M, x ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : M = ⊥ := eq_bot_iff.mpr fun x hx ↦ h x hx
    rw [hbot, finrank_bot] at hM_pos
    exact lt_irrefl 0 hM_pos
  obtain ⟨x, hxM, hx0⟩ := hM_nontriv
  have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hmn)
  have hholder := lpFin_norm_p_le_rpow_mul_q hp1 hp_top hpq ⇑x
  have hle := hε x hxM
  have h1 : ‖x‖ ≤ (N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) * (ε * ‖x‖) := by
    calc ‖x‖
        = ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) p)‖ := rfl
      _ ≤ (N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) *
            ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ := hholder
      _ ≤ (N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) * (ε * ‖x‖) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hN_pos.le _)
  have h2 : 1 ≤ (N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) * ε := by
    have : 1 * ‖x‖ ≤ ((N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) * ε) * ‖x‖ := by
      simpa [mul_assoc] using h1
    exact le_of_mul_le_mul_right this hxnorm_pos
  have hinv : (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p.toReal) *
      (N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) = 1 := by
    rw [← Real.rpow_add hN_pos]
    simp [Real.rpow_zero]
  calc (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p.toReal)
      = (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p.toReal) * 1 := (mul_one _).symm
    _ ≤ (N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p.toReal) *
          ((N : ℝ) ^ (1 / p.toReal - if q = ⊤ then 0 else 1 / q.toReal) * ε) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN_pos.le _)
    _ = ε := by rw [← mul_assoc, hinv, one_mul]

end HolderLower

section TraceFrobeniusLower

/-- Rank-`m` Cauchy–Schwarz trace bound for an `N × N` matrix `A` over `RCLike 𝕜`:
if `LinearMap.range A` has dimension at most `m`, then
`‖∑ i, A i i‖ ^ 2 ≤ m * ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
private lemma trace_sq_le_rank_mul_frobenius {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    (A : Fin N → Fin N → 𝕜)
    (T : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hT : ∀ x i, T x i = ∑ j : Fin N, A i j * x j)
    (hrank : Module.finrank 𝕜 (LinearMap.range T) ≤ m) :
    ‖∑ i : Fin N, A i i‖ ^ 2 ≤ (m : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
  let R := LinearMap.range T
  let b := stdOrthonormalBasis 𝕜 R
  let e : Fin N → EuclideanSpace 𝕜 (Fin N) := fun j ↦
    (WithLp.equiv 2 (Fin N → 𝕜)).symm (Pi.single j 1)
  have hTe : ∀ j i : Fin N, T (e j) i = A i j := by
    intro j i
    rw [hT]
    simp [e]
  have hinner_e : ∀ (v : EuclideanSpace 𝕜 (Fin N)) (i : Fin N),
      inner 𝕜 (e i) v = v i := by
    intro v i
    rw [PiLp.inner_apply]
    simp [e]
  -- Expand T(e_i) in the orthonormal basis b of R
  have htrace_expand : ∑ i : Fin N, A i i =
      ∑ k : Fin (Module.finrank 𝕜 R), ∑ i : Fin N,
        inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
          ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : T (e i) ∈ R := ⟨e i, rfl⟩
    have hrepr := b.sum_repr ⟨T (e i), hmem⟩
    have heval := congrArg (fun u : R ↦ (u : EuclideanSpace 𝕜 (Fin N)) i) hrepr.symm
    rw [hTe i i] at heval
    simpa [b.repr_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using heval
  -- Inner product ∑_i ‖u_i‖^2 = 1 for each basis vector u = b k
  have hb_norm : ∀ k : Fin (Module.finrank 𝕜 R),
      ∑ i : Fin N, ‖((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ ^ 2 = 1 := by
    intro k
    have h1 : ‖((b k : R) : EuclideanSpace 𝕜 (Fin N))‖ = 1 := b.orthonormal.1 k
    rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
  -- Frobenius Parseval identity: ∑_k ∑_i ‖⟨b_k, T(e_i)⟩‖^2 = ∑_i ∑_j ‖A i j‖^2
  have hparseval : ∑ k : Fin (Module.finrank 𝕜 R), ∑ i : Fin N,
      ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hper_j : ∀ j : Fin N,
        ∑ k : Fin (Module.finrank 𝕜 R),
          ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e j))‖ ^ 2 =
        ∑ i : Fin N, ‖A i j‖ ^ 2 := by
      intro j
      have hmem : T (e j) ∈ R := ⟨e j, rfl⟩
      have hsq := b.sum_sq_norm_inner_right ⟨T (e j), hmem⟩
      calc ∑ k : Fin (Module.finrank 𝕜 R),
            ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e j))‖ ^ 2
          = ‖(⟨T (e j), hmem⟩ : R)‖ ^ 2 := hsq
        _ = ‖T (e j)‖ ^ 2 := rfl
        _ = ∑ i : Fin N, ‖T (e j) i‖ ^ 2 := EuclideanSpace.norm_sq_eq (T (e j))
        _ = ∑ i : Fin N, ‖A i j‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hTe j i]
    simp_rw [hper_j]
    exact Finset.sum_comm
  -- Cauchy-Schwarz per k and then over k
  have hper_k : ∀ k : Fin (Module.finrank 𝕜 R),
      ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
        ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ ^ 2 ≤
      ∑ i : Fin N, ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ ^ 2 := by
    intro k
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin N ↦ ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖)
      (fun i : Fin N ↦ ‖((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖)
    have htri : ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
        ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ ≤
        ∑ i : Fin N, ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ *
          ‖((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul]
    calc ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
            ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ ^ 2
        ≤ (∑ i : Fin N, ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ *
            ‖((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i : Fin N, ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ ^ 2) *
            (∑ i : Fin N, ‖((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ ^ 2) := hcs
      _ = ∑ i : Fin N, ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ ^ 2 := by
          rw [hb_norm k, mul_one]
  -- Outer Cauchy-Schwarz over k ∈ Fin (finrank R)
  have houter := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin (Module.finrank 𝕜 R) ↦
      ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
        ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖)
    (fun _ ↦ (1 : ℝ))
  have htri_out : ‖∑ i : Fin N, A i i‖ ≤
      ∑ k : Fin (Module.finrank 𝕜 R),
        ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
          ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ := by
    rw [htrace_expand]
    exact norm_sum_le _ _
  calc ‖∑ i : Fin N, A i i‖ ^ 2
      ≤ (∑ k : Fin (Module.finrank 𝕜 R),
          ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
            ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ * 1) ^ 2 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) htri_out 2
    _ ≤ (∑ k : Fin (Module.finrank 𝕜 R),
          ‖∑ i : Fin N, inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i)) *
            ((b k : R) : EuclideanSpace 𝕜 (Fin N)) i‖ ^ 2) *
          (∑ _k : Fin (Module.finrank 𝕜 R), (1 : ℝ) ^ 2) := houter
    _ ≤ (∑ k : Fin (Module.finrank 𝕜 R),
          ∑ i : Fin N, ‖inner 𝕜 ((b k : R) : EuclideanSpace 𝕜 (Fin N)) (T (e i))‖ ^ 2) *
          (Module.finrank 𝕜 R : ℝ) := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hper_k k) (Nat.cast_nonneg _)
    _ = (Module.finrank 𝕜 R : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
        rw [hparseval, mul_comm]
    _ ≤ (m : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hrank) ?_
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Hahn–Banach trace–Frobenius lower bound**: for `1 ≤ p ≤ 2`, `2 ≤ q ≤ ∞`, `1 ≤ m < N`,
and every submodule `M ≤ ℓ_p^N(𝕜)` of codimension at most `m` on which `‖x‖_q ≤ ε * ‖x‖_p`,
we have `(1 / 2) * min 1 (N^(1 - 1/p) * m^(-1/2)) * √(1 - m/N) ≤ ε`. -/
theorem lpFin_trace_frobenius_lower_bound {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    (hm : 1 ≤ m) (hmn : m < N) {p : ℝ} {q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)))
    (hM : Module.rank 𝕜 ((lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) ⧸ M) ≤ m)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ ε * ‖x‖) :
    (1 / 2 : ℝ) * min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (1 - (m : ℝ) / N) ≤ ε := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hmn)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmN_lt : (m : ℝ) < N := by exact_mod_cast hmn
  -- If ε ≥ 1/2, the bound is immediate since min 1 (...) ≤ 1 and √(1 - m/N) ≤ 1
  by_cases hhalf : (1 / 2 : ℝ) ≤ ε
  · have hmin_le : min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
      min_le_left _ _
    have hsqrt_le : Real.sqrt (1 - (m : ℝ) / N) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [div_nonneg hm_pos.le hN_pos.le]
    have hmin_nn : 0 ≤ min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
      le_min zero_le_one (by positivity)
    calc (1 / 2 : ℝ) * min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (1 - (m : ℝ) / N)
        ≤ (1 / 2 : ℝ) * 1 * 1 := by
          have h1 : (1 / 2 : ℝ) * min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) ≤
              (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hmin_le (by positivity)
          exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ ≤ ε := by linarith
  -- Otherwise ε < 1/2: apply Hahn-Banach to each coordinate functional on M
  push Not at hhalf
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1⟩
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hq2).ne'
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  -- Extend each coordinate functional x ↦ x i on M to g_i : ℓ_p^N(𝕜) →L[𝕜] 𝕜 with ‖g_i‖ ≤ ε
  have hexist : ∀ i : Fin N, ∃ g : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) →L[𝕜] 𝕜,
      (∀ x : M, g x = x.val i) ∧ ‖g‖ ≤ ε := by
    intro i
    let f_lin : M →ₗ[𝕜] 𝕜 :=
      { toFun := fun x ↦ x.val i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf_bound : ∀ x : M, ‖f_lin x‖ ≤ ε * ‖x‖ := fun x ↦ by
      calc ‖x.val i‖
          ≤ ‖(⟨⇑x.val, Memℓp.all ⇑x.val⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ :=
            lp.norm_apply_le_norm hq0 (⟨⇑x.val,
              Memℓp.all ⇑x.val⟩ : lp (fun _ : Fin N ↦ 𝕜) q) i
        _ ≤ ε * ‖x.val‖ := hε x.val x.property
        _ = ε * ‖x‖ := rfl
    let f : M →L[𝕜] 𝕜 := f_lin.mkContinuous ε hf_bound
    obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq M f
    refine ⟨g, hg_ext, ?_⟩
    rw [hg_norm]
    exact f_lin.mkContinuous_norm_le hε0 hf_bound
  choose g hg_ext hg_norm using hexist
  -- Basis vectors in ℓ_p^N(𝕜)
  let e_p : Fin N → lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) := fun j ↦
    ⟨Pi.single j 1, Memℓp.all _⟩
  have he_p_norm : ∀ j : Fin N, ‖e_p j‖ = 1 := by
    intro j
    rw [lpFin_norm_eq_sum_rpow (by rw [hp_toReal]; exact hp_pos), hp_toReal]
    have hsum : ∑ i : Fin N, ‖(Pi.single j (1 : 𝕜) : Fin N → 𝕜) i‖ ^ p = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [Real.one_rpow]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij, Real.zero_rpow hp_pos.ne']
      · intro h; exact absurd (Finset.mem_univ j) h
    simp [e_p, hsum, Real.one_rpow]
  -- Define matrices B_{ij} = g_i(e_j) and A_{ij} = δ_{ij} - B_{ij}
  let B : Fin N → Fin N → 𝕜 := fun i j ↦ g i (e_p j)
  let A : Fin N → Fin N → 𝕜 := fun i j ↦ (if i = j then 1 else 0) - B i j
  have hg_expand : ∀ (i : Fin N) (x : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
      g i x = ∑ j : Fin N, B i j * x j := by
    intro i x
    have hx_eq : x = ∑ j : Fin N, x j • e_p j := by
      ext r
      rw [FunLike.coe_sum]
      simp [e_p, Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [hx_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  -- Diagonal bound |B_{ii}| ≤ ε
  have hB_diag : ∀ i : Fin N, ‖B i i‖ ≤ ε := fun i ↦ by
    calc ‖g i (e_p i)‖ ≤ ‖g i‖ * ‖e_p i‖ := (g i).le_opNorm (e_p i)
      _ ≤ ε * 1 := mul_le_mul (hg_norm i) (he_p_norm i).le (norm_nonneg _) hε0
      _ = ε := mul_one ε
  -- Row ℓ_2 bound: ∑_j ‖B i j‖^2 ≤ ε^2 * N^(2/p - 1)
  have hB_row : ∀ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 ≤ ε ^ 2 * (N : ℝ) ^ (2 / p - 1) := by
    intro i
    let x : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) :=
      ⟨fun j ↦ star (B i j), Memℓp.all _⟩
    have hgx : g i x = ∑ j : Fin N, ((‖B i j‖ ^ 2 : ℝ) : 𝕜) := by
      rw [hg_expand]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change B i j * starRingEnd 𝕜 (B i j) = _
      rw [RCLike.mul_conj]; norm_cast
    have hnorm_gx : ‖g i x‖ = ∑ j : Fin N, ‖B i j‖ ^ 2 := by
      rw [hgx, ← map_sum (algebraMap ℝ 𝕜), RCLike.norm_ofReal,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hx_lp : ‖x‖ ≤ (N : ℝ) ^ (1 / p - 1 / 2) * (∑ j : Fin N, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
      have h1 := lpFin_norm_p_le_rpow_mul_q (𝕜 := 𝕜) (N := N)
        (p := ENNReal.ofReal p) (q := 2)
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
        ENNReal.ofReal_ne_top
        (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2)
        ⇑x
      have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      simp only [h2, ↓reduceIte, hp_toReal, ENNReal.toReal_ofNat] at h1
      rw [lpFin_norm_eq_sum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h1
      simp only [ENNReal.toReal_ofNat] at h1
      convert h1 using 2
      refine congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [x]
    have hmain : ∑ j : Fin N, ‖B i j‖ ^ 2 ≤
        ε * (N : ℝ) ^ (1 / p - 1 / 2) * (∑ j : Fin N, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
      calc ∑ j : Fin N, ‖B i j‖ ^ 2
          = ‖g i x‖ := hnorm_gx.symm
        _ ≤ ‖g i‖ * ‖x‖ := (g i).le_opNorm x
        _ ≤ ε * ((N : ℝ) ^ (1 / p - 1 / 2) * (∑ j : Fin N, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (hg_norm i) hx_lp (norm_nonneg _) hε0
        _ = ε * (N : ℝ) ^ (1 / p - 1 / 2) * (∑ j : Fin N, ‖B i j‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
    set S := ∑ j : Fin N, ‖B i j‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hS0 : S = 0
    · rw [hS0]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hS_sq : S = S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hS_pos]; norm_num
      have hsqrt_le : S ^ (1 / 2 : ℝ) ≤ ε * (N : ℝ) ^ (1 / p - 1 / 2) := by
        have h' : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) ≤
            (ε * (N : ℝ) ^ (1 / p - 1 / 2)) * S ^ (1 / 2 : ℝ) := by rwa [← hS_sq]
        exact le_of_mul_le_mul_right h' (Real.rpow_pos_of_pos hS_pos _)
      calc S = (S ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn]; norm_num
        _ ≤ (ε * (N : ℝ) ^ (1 / p - 1 / 2)) ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_nonneg hS_nn _) hsqrt_le 2
        _ = ε ^ 2 * ((N : ℝ) ^ (1 / p - 1 / 2)) ^ 2 := mul_pow _ _ 2
        _ = ε ^ 2 * (N : ℝ) ^ (2 / p - 1) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
            congr 1; ring
  -- Total Frobenius norm bound: ∑_i ∑_j ‖B i j‖^2 ≤ ε^2 * N^(2/p)
  have hB_frob : ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 ≤ ε ^ 2 * (N : ℝ) ^ (2 / p) := by
    calc ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2
        ≤ ∑ _i : Fin N, ε ^ 2 * (N : ℝ) ^ (2 / p - 1) := Finset.sum_le_sum fun i _ ↦ hB_row i
      _ = (N : ℝ) * (ε ^ 2 * (N : ℝ) ^ (2 / p - 1)) := by simp
      _ = ε ^ 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 / p - 1)) := by rw [Real.rpow_one]; ring
      _ = ε ^ 2 * (N : ℝ) ^ (2 / p) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  -- Build linear map T_A on EuclideanSpace 𝕜 (Fin N) and show rank(T_A) ≤ m
  let T_A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin N → 𝕜)).symm fun i ↦ ∑ j : Fin N, A i j * x j
      map_add' := fun x y ↦ by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp [Finset.mul_sum, mul_left_comm] }
  have hT_A_apply : ∀ x i, T_A x i = ∑ j : Fin N, A i j * x j := fun _ _ ↦ rfl
  -- Show M maps into ker(T_A)
  let e_iso : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    (lpFinLinearEquiv 𝕜 N (ENNReal.ofReal p)).trans (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm
  let f_iso : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) := e_iso
  have hM_ker : M.map f_iso ≤ LinearMap.ker T_A := by
    rintro _ ⟨x, hxM, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    rw [hT_A_apply]
    have hsum : ∑ j : Fin N, A i j * (f_iso x).ofLp j = x i - g i x := by
      dsimp [A]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp [f_iso, e_iso, lpFinLinearEquiv]
      · exact (hg_expand i x).symm
    change ∑ j : Fin N, A i j * (f_iso x).ofLp j = 0
    rw [hsum, hg_ext i ⟨x, hxM⟩, sub_self]
  have hrank_T : Module.finrank 𝕜 (LinearMap.range T_A) ≤ m := by
    have := finiteDimensional_lpFin 𝕜 N (ENNReal.ofReal p)
    have hcodim_M : Module.finrank 𝕜 ((lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) ⧸ M) ≤ m := by
      have hr := hM
      rw [← Module.finrank_eq_rank] at hr
      exact_mod_cast hr
    have hdim_M : Module.finrank 𝕜 M = Module.finrank 𝕜 (M.map f_iso) :=
      (Submodule.equivMapOfInjective f_iso e_iso.injective M).finrank_eq
    have hdim_le_ker : Module.finrank 𝕜 M ≤ Module.finrank 𝕜 (LinearMap.ker T_A) := by
      rw [hdim_M]; exact Submodule.finrank_mono hM_ker
    have h1 := Submodule.finrank_quotient_add_finrank M
    rw [finrank_lpFin] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker T_A
    rw [finrank_euclideanSpace_fin] at h2
    omega
  -- Apply trace_sq_le_rank_mul_frobenius to A
  have htf := trace_sq_le_rank_mul_frobenius A T_A hT_A_apply hrank_T
  -- Real part of average diagonal b̄ = (1/N) ∑_i Re(B_{ii})
  let b_bar : ℝ := (∑ i : Fin N, RCLike.re (B i i)) / N
  have hb_bar_le : b_bar ≤ ε := by
    rw [div_le_iff₀ hN_pos]
    calc ∑ i : Fin N, RCLike.re (B i i)
        ≤ ∑ i : Fin N, ‖B i i‖ := Finset.sum_le_sum fun i _ ↦ RCLike.re_le_norm (B i i)
      _ ≤ ∑ _i : Fin N, ε := Finset.sum_le_sum fun i _ ↦ hB_diag i
      _ = ε * N := by simp [mul_comm]
  have h1_sub_b : (1 / 2 : ℝ) ≤ 1 - b_bar := by linarith
  -- Lower bound ‖tr A‖^2 ≥ N^2 (1 - b̄)^2
  have htr_re : RCLike.re (∑ i : Fin N, A i i) = (N : ℝ) * (1 - b_bar) := by
    rw [map_sum]
    have hsum : ∑ i : Fin N, RCLike.re (A i i) = (N : ℝ) - ∑ i : Fin N, RCLike.re (B i i) := by
      simp [A, map_sub, Finset.sum_sub_distrib]
    rw [hsum]
    dsimp [b_bar]
    field_simp [hN_pos.ne']
  have htr_lb : ((N : ℝ) * (1 - b_bar)) ^ 2 ≤ ‖∑ i : Fin N, A i i‖ ^ 2 := by
    rw [← htr_re]
    exact pow_le_pow_left₀ (by rw [htr_re]; positivity) (RCLike.re_le_norm _) 2
  -- Upper bound ‖A‖_F^2 ≤ N (1 - b̄)^2 + ‖B‖_F^2
  have hA_frob : ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 ≤
      (N : ℝ) * (1 - b_bar) ^ 2 + ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
    have hper : ∀ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 =
        1 - 2 * RCLike.re (B i i) + ∑ j : Fin N, ‖B i j‖ ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖ ^ 2) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖B i j‖ ^ 2) (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2 =
          ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [A, (Finset.ne_of_mem_erase hj).symm]
      have hdiag : ‖A i i‖ ^ 2 = 1 - 2 * RCLike.re (B i i) + ‖B i i‖ ^ 2 := by
        have hAii : A i i = 1 - B i i := by simp [A]
        rw [hAii, ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
          RCLike.normSq_apply, RCLike.normSq_apply]
        simp [map_sub]
        ring
      rw [hoff, hdiag]; ring
    simp_rw [hper, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_b : ∑ i : Fin N, RCLike.re (B i i) = (N : ℝ) * b_bar := by
      dsimp [b_bar]; field_simp [hN_pos.ne']
    rw [hsum_b]
    nlinarith [sq_nonneg b_bar, hN_pos]
  -- Combine: N(N - m)(1 - b̄)^2 ≤ m * ‖B‖_F^2 ≤ m * ε^2 * N^(2/p)
  have hcomb : (N : ℝ) * ((N : ℝ) - m) * (1 - b_bar) ^ 2 ≤
      (m : ℝ) * (ε ^ 2 * (N : ℝ) ^ (2 / p)) := by
    have h1 : ((N : ℝ) * (1 - b_bar)) ^ 2 ≤
        (m : ℝ) * ((N : ℝ) * (1 - b_bar) ^ 2 + ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) :=
      htr_lb.trans (htf.trans (mul_le_mul_of_nonneg_left hA_frob hm_pos.le))
    have h2 : (m : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 ≤
        (m : ℝ) * (ε ^ 2 * (N : ℝ) ^ (2 / p)) :=
      mul_le_mul_of_nonneg_left hB_frob hm_pos.le
    have h3 : (N : ℝ) * ((N : ℝ) - m) * (1 - b_bar) ^ 2 =
        ((N : ℝ) * (1 - b_bar)) ^ 2 - (m : ℝ) * ((N : ℝ) * (1 - b_bar) ^ 2) := by ring
    linarith [h1, h2, h3]
  -- Since 1 - b̄ ≥ 1/2, we obtain ε^2 ≥ (1/4) * N^(2 - 2/p) * m^(-1) * (1 - m/N)
  have hquarter : (1 / 4 : ℝ) * ((N : ℝ) * ((N : ℝ) - m)) ≤
      (m : ℝ) * (ε ^ 2 * (N : ℝ) ^ (2 / p)) := by
    have hsq : (1 / 4 : ℝ) ≤ (1 - b_bar) ^ 2 := by
      have : ((1 / 2 : ℝ) : ℝ) ^ 2 ≤ (1 - b_bar) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h1_sub_b 2
      linarith
    have hNNm : 0 ≤ (N : ℝ) * ((N : ℝ) - m) := mul_nonneg hN_pos.le (sub_nonneg.mpr hmN_lt.le)
    have hmul : (1 / 4 : ℝ) * ((N : ℝ) * ((N : ℝ) - m)) ≤
        (N : ℝ) * ((N : ℝ) - m) * (1 - b_bar) ^ 2 := by
      rw [mul_comm (1 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsq hNNm
    exact hmul.trans hcomb
  have htarget_sq : ((1 / 2 : ℝ) * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (1 - (m : ℝ) / N)) ^ 2 ≤ ε ^ 2 := by
    have h1mN_nn : 0 ≤ 1 - (m : ℝ) / N := by
      rw [sub_nonneg, div_le_one hN_pos]; exact hmN_lt.le
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1mN_nn]
    have hNpow : ((N : ℝ) ^ (1 - 1 / p)) ^ 2 = (N : ℝ) ^ (2 - 2 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hmpow : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (m : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hNpow, hmpow]
    have hpos_denom : 0 < (m : ℝ) * (N : ℝ) ^ (2 / p) := by positivity
    have hN2 : (N : ℝ) ^ (2 - 2 / p) * (N : ℝ) ^ (2 / p) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hN_pos, show (2 - 2 / p) + (2 / p) = (2 : ℝ) by ring, Real.rpow_two]
    have hrew : (1 / 2 : ℝ) ^ 2 * ((N : ℝ) ^ (2 - 2 / p) * (m : ℝ)⁻¹) * (1 - (m : ℝ) / N) =
        ((1 / 4 : ℝ) * ((N : ℝ) * ((N : ℝ) - m))) / ((m : ℝ) * (N : ℝ) ^ (2 / p)) := by
      rw [eq_div_iff hpos_denom.ne']
      calc (1 / 2 : ℝ) ^ 2 * ((N : ℝ) ^ (2 - 2 / p) * (m : ℝ)⁻¹) * (1 - (m : ℝ) / N) *
            ((m : ℝ) * (N : ℝ) ^ (2 / p))
          = (1 / 4 : ℝ) * ((m : ℝ)⁻¹ * (m : ℝ)) *
              ((N : ℝ) ^ (2 - 2 / p) * (N : ℝ) ^ (2 / p)) * (1 - (m : ℝ) / N) := by ring
        _ = (1 / 4 : ℝ) * 1 * (N : ℝ) ^ 2 * (1 - (m : ℝ) / N) := by
              rw [inv_mul_cancel₀ hm_pos.ne', hN2]
        _ = (1 / 4 : ℝ) * ((N : ℝ) * ((N : ℝ) - m)) := by
              field_simp [hN_pos.ne']
    rw [hrew, div_le_iff₀ hpos_denom]
    linarith
  have hle_full : (1 / 2 : ℝ) * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (1 - (m : ℝ) / N) ≤ ε := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (1 - (m : ℝ) / N) := by positivity
    nlinarith [sq_nonneg (ε - (1 / 2 : ℝ) * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (1 - (m : ℝ) / N))]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    (Real.sqrt_nonneg _)).trans hle_full

end TraceFrobeniusLower

section SparseSignLower

/-- Sign function `Bool → 𝕜` sending `true ↦ 1` and `false ↦ -1`. -/
private def boolSign (𝕜 : Type u) [Ring 𝕜] (b : Bool) : 𝕜 :=
  if b then 1 else -1

/-- Orthogonality of Rademacher signs: for `S : Finset (Fin N)` and `v : Fin N → 𝕜`,
`∑ σ : Fin N → Bool, ‖∑ i ∈ S, boolSign 𝕜 (σ i) * v i‖^2 = 2^N * ∑ i ∈ S, ‖v i‖^2`. -/
private lemma sum_bool_sq_norm_eq {𝕜 : Type u} [RCLike 𝕜] {N : ℕ}
    (S : Finset (Fin N)) (v : Fin N → 𝕜) :
    ∑ σ : Fin N → Bool, ‖∑ i ∈ S, boolSign 𝕜 (σ i) * v i‖ ^ 2 =
      (2 ^ N : ℝ) * ∑ i ∈ S, ‖v i‖ ^ 2 := by
  -- Expand ‖∑_i c_i‖^2 = Re(∑_i ∑_j c_i * conj(c_j))
  have hexp : ∀ σ : Fin N → Bool,
      ‖∑ i ∈ S, boolSign 𝕜 (σ i) * v i‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S,
          RCLike.re (boolSign 𝕜 (σ i) * boolSign 𝕜 (σ j) * (v i * star (v j))) := by
    intro σ
    set z := ∑ i ∈ S, boolSign 𝕜 (σ i) * v i
    have h1 : (‖z‖ ^ 2 : ℝ) = RCLike.re (z * starRingEnd 𝕜 z) := by
      rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [h1]
    have h2 : z * starRingEnd 𝕜 z =
        ∑ i ∈ S, ∑ j ∈ S, boolSign 𝕜 (σ i) * boolSign 𝕜 (σ j) * (v i * star (v j)) := by
      dsimp only [z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstar : starRingEnd 𝕜 (boolSign 𝕜 (σ j)) = boolSign 𝕜 (σ j) := by
        cases σ j <;> simp [boolSign]
      rw [map_mul, hstar]
      change boolSign 𝕜 (σ i) * v i * (boolSign 𝕜 (σ j) * star (v j)) = _
      ring
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_sum RCLike.re _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ S,
      ∑ σ : Fin N → Bool, ∑ j ∈ S,
        RCLike.re (boolSign 𝕜 (σ i) * boolSign 𝕜 (σ j) * (v i * star (v j))) =
      (2 ^ N : ℝ) * ‖v i‖ ^ 2 := by
    intro i hi
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hdiag : ∀ σ : Fin N → Bool,
          RCLike.re (boolSign 𝕜 (σ i) * boolSign 𝕜 (σ i) * (v i * star (v i))) = ‖v i‖ ^ 2 := by
        intro σ
        have hsq : boolSign 𝕜 (σ i) * boolSign 𝕜 (σ i) = 1 := by
          cases σ i <;> simp [boolSign]
        rw [hsq, one_mul]
        change RCLike.re (v i * starRingEnd 𝕜 (v i)) = ‖v i‖ ^ 2
        rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      simp_rw [hdiag]
      simp
    · intro j _ hji
      -- Pair σ with Function.update σ i (!(σ i)), which flips sign i while keeping sign j fixed
      let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
        { toFun := fun σ ↦ Function.update σ i (!(σ i))
          invFun := fun σ ↦ Function.update σ i (!(σ i))
          left_inv := fun σ ↦ by ext r; by_cases h : r = i <;> simp [h]
          right_inv := fun σ ↦ by ext r; by_cases h : r = i <;> simp [h] }
      have hneg : ∀ σ : Fin N → Bool,
          RCLike.re (boolSign 𝕜 (flip σ i) * boolSign 𝕜 (flip σ j) * (v i * star (v j))) =
            -RCLike.re (boolSign 𝕜 (σ i) * boolSign 𝕜 (σ j) * (v i * star (v j))) := by
        intro σ
        have h1 : boolSign 𝕜 (flip σ i) = -boolSign 𝕜 (σ i) := by
          dsimp [flip]; rw [Function.update_self]; cases σ i <;> simp [boolSign]
        have h2 : flip σ j = σ j := by dsimp [flip]; exact Function.update_of_ne hji _ _
        rw [h1, h2, neg_mul, neg_mul, map_neg]
      have hsum_eq : ∑ σ : Fin N → Bool,
            RCLike.re (boolSign 𝕜 (σ i) * boolSign 𝕜 (σ j) * (v i * star (v j))) =
          ∑ σ : Fin N → Bool,
            RCLike.re (boolSign 𝕜 (flip σ i) * boolSign 𝕜 (flip σ j) * (v i * star (v j))) :=
        (Equiv.sum_comp flip _).symm
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
      linarith
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Counting subsets of `Fin N` of cardinality `s` containing a fixed element `i`:
for `1 ≤ s ≤ N`, `((Finset.univ.powersetCard s).filter (i ∈ ·)).card * N = s * N.choose s`. -/
private lemma card_powersetCard_filter_mem {N s : ℕ} (i : Fin N) :
    ((Finset.univ : Finset (Fin N)).powersetCard s |>.filter (i ∈ ·)).card * N =
      s * N.choose s := by
  have hdouble : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
      (S.card : ℕ) = ∑ j : Fin N,
        ((Finset.univ : Finset (Fin N)).powersetCard s |>.filter (j ∈ ·)).card := by
    calc ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s, S.card
        = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ j : Fin N, if j ∈ S then 1 else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by simp
      _ = ∑ j : Fin N, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            if j ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin N,
            ((Finset.univ : Finset (Fin N)).powersetCard s |>.filter (j ∈ ·)).card :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_filter]
  have hconst : ∀ j : Fin N,
      ((Finset.univ : Finset (Fin N)).powersetCard s |>.filter (j ∈ ·)).card =
      ((Finset.univ : Finset (Fin N)).powersetCard s |>.filter (i ∈ ·)).card := by
    intro j
    let swap : Fin N ≃ Fin N := Equiv.swap i j
    refine Finset.card_bij (fun S _ ↦ S.map swap.toEmbedding) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩,
        Finset.mem_map.mpr ⟨j, hS.2, by simp [swap]⟩⟩
    · intro S₁ _ S₂ _ h
      ext r
      simpa [Finset.mem_map] using Finset.ext_iff.mp h (swap r)
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.map swap.toEmbedding, ?_, by ext r; simp [swap]⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by simp [hT.1.2]⟩,
        Finset.mem_map.mpr ⟨i, hT.2, by simp [swap]⟩⟩
  have hlhs : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s, S.card = s * N.choose s := by
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s, S.card =
        ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard s, s :=
      Finset.sum_congr rfl fun S hS ↦ (Finset.mem_powersetCard.mp hS).2
    rw [h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  rw [hlhs] at hdouble
  simp_rw [hconst] at hdouble
  simpa [Finset.sum_const, Fintype.card_fin, smul_eq_mul, mul_comm] using hdouble.symm

/-- **Sharp lower bound for `1 < p < q ≤ 2`** via `s`-sparse sign-vector averaging:
there exists `c₁ > 0` depending only on `p, q` such that for every `RCLike 𝕜`, every `1 ≤ m < N`,
and every submodule `M ≤ ℓ_p^N(𝕜)` of codimension at most `m` on which `‖x‖_q ≤ ε * ‖x‖_p`,
`c₁ * (min 1 (N^(1 - 1/p) * m^(-1/2))) ^ ((1/p - 1/q) / (1/p - 1/2)) ≤ ε`. -/
theorem lpFin_sparse_sign_lower_bound {p q : ℝ} (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        ∀ (M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p))),
          Module.rank 𝕜 ((lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) ⧸ M) ≤ m →
          ∀ {ε : ℝ}, 0 ≤ ε →
            (∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
              ε * ‖x‖) →
            c₁ * (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
              ((1 / p - 1 / q) / (1 / p - 1 / 2)) ≤ ε := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hp0.trans hpq
  have hp2 : p < 2 := hpq.trans_le hq2
  let θ : ℝ := (1 / p - 1 / q) / (1 / p - 1 / 2)
  have hden_pos : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hp2)
  have hθ_nn : 0 ≤ θ :=
    (div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)) hden_pos).le
  let c₁ : ℝ := min (1 / 64 * (2 : ℝ) ^ (1 / q - 1 / p))
    (min (1 / (2 * √2)) ((2 : ℝ) ^ (-(θ / 2))))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c₁, hc₁_pos, fun 𝕜 _ N m hm hmn M hM ε hε0 hε ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hmn)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set lam := (N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))
  have hlam_pos : 0 < lam := by positivity
  -- Case 1: N ≤ 2 * m (Hölder lower bound suffices)
  by_cases hN_small : N ≤ 2 * m
  · have hhold := lpFin_holder_lower_bound (𝕜 := 𝕜) hmn
      (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
      ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hpq.le) M hM hε
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal hq0.le] at hhold
    have hm_ge : (N : ℝ) / 2 ≤ m := by
      have : (N : ℝ) ≤ 2 * m := by exact_mod_cast hN_small
      linarith
    have hlam_le : lam ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 - 1 / p) := by
      have hm_inv : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hm_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hm_ge (by positivity))
      calc lam = (N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := rfl
        _ ≤ (N : ℝ) ^ (1 - 1 / p) * ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_inv (by positivity)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 - 1 / p) := by
            rw [Real.div_rpow hN_pos.le zero_le_two,
              Real.rpow_neg (zero_le_two : (0 : ℝ) ≤ 2), div_inv_eq_mul,
              ← mul_assoc, ← Real.rpow_add hN_pos, mul_comm,
              show 1 - 1 / p + -(1 / 2 : ℝ) = 1 / 2 - 1 / p by ring]
    have hmin_pow : (min 1 lam) ^ θ ≤ (2 : ℝ) ^ (θ / 2) * (N : ℝ) ^ (1 / q - 1 / p) := by
      have hexpN : (1 / 2 - 1 / p) * θ = 1 / q - 1 / p := by
        dsimp [θ]; field_simp [hden_pos.ne']; ring
      calc (min 1 lam) ^ θ ≤ lam ^ θ :=
            Real.rpow_le_rpow (le_min zero_le_one hlam_pos.le) (min_le_right _ _) hθ_nn
        _ ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 - 1 / p)) ^ θ :=
            Real.rpow_le_rpow hlam_pos.le hlam_le hθ_nn
        _ = (2 : ℝ) ^ (θ / 2) * (N : ℝ) ^ (1 / q - 1 / p) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hN_pos.le,
              show (1 / 2 : ℝ) * θ = θ / 2 by ring, hexpN]
    have hc1_le : c₁ ≤ (2 : ℝ) ^ (-(θ / 2)) := (min_le_right _ _).trans (min_le_right _ _)
    calc c₁ * (min 1 lam) ^ θ
        ≤ (2 : ℝ) ^ (-(θ / 2)) * ((2 : ℝ) ^ (θ / 2) * (N : ℝ) ^ (1 / q - 1 / p)) :=
          mul_le_mul hc1_le hmin_pow (by positivity) (by positivity)
      _ = (N : ℝ) ^ (1 / q - 1 / p) := by
          rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ ε := hhold
  -- Case 2: 2 * m < N and 1 ≤ lam (Trace-Frobenius at q = 2 suffices!)
  push Not at hN_small
  by_cases hlam1 : 1 ≤ lam
  · rw [min_eq_left hlam1, Real.one_rpow, mul_one]
    have hq2_le : ∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) 2)‖ ≤ ε * ‖x‖ :=
      fun x hxM ↦ (lpFin_norm_le_of_le
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hp1.le.trans hpq.le))
        (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2) ⇑x).trans (hε x hxM)
    have htf := lpFin_trace_frobenius_lower_bound (𝕜 := 𝕜) hm hmn hp1.le hp2.le le_rfl
      M hM hε0 hq2_le
    rw [min_eq_left hlam1, mul_one] at htf
    have hsqrt_ge : 1 / √2 ≤ Real.sqrt (1 - (m : ℝ) / N) := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) / N := by
        have hlt : (2 * m : ℝ) < N := by exact_mod_cast hN_small
        rw [le_sub_comm, div_le_iff₀ hN_pos]; linarith
      calc 1 / √2 = Real.sqrt (1 / 2) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        _ ≤ Real.sqrt (1 - (m : ℝ) / N) := Real.sqrt_le_sqrt h12
    have hc1_le : c₁ ≤ 1 / (2 * √2) := (min_le_right _ _).trans (min_le_left _ _)
    calc c₁ ≤ 1 / (2 * √2) := hc1_le
      _ = (1 / 2 : ℝ) * (1 / √2) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (1 - (m : ℝ) / N) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      _ ≤ ε := htf
  -- Case 3: 2 * m < N and lam < 1 (s-sparse sign-vector averaging!)
  push Not at hlam1
  rw [min_eq_right hlam1.le]
  set e : ℝ := -(1 / (1 / p - 1 / 2))
  set s0 : ℝ := lam ^ e
  have hs0_gt1 : 1 < s0 := by
    dsimp [s0, e]
    rw [Real.rpow_neg hlam_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hlam_pos _)]
    exact Real.rpow_lt_one hlam_pos.le hlam1 (one_div_pos.mpr hden_pos)
  have hs0_eq : s0 = (N : ℝ) ^ ((1 - 1 / p) * e) * (m : ℝ) ^ (-(1 / 2 : ℝ) * e) := by
    dsimp [s0, lam]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hm_pos.le]
  have hs0_lt_Nhalf : s0 < (N : ℝ) / 2 := by
    have h2p1_pos : 0 < 2 / p - 1 := by
      have : 1 < 2 / p := (one_lt_div hp0).mpr hp2
      linarith
    have h2p1_lt1 : 2 / p - 1 < 1 := by
      have : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
      linarith
    have hexp_eq : s0 / N = ((m : ℝ) / N) ^ (1 / (2 / p - 1)) := by
      have he1 : (1 - 1 / p) * e - 1 = -(1 / (2 / p - 1)) := by
        dsimp [e]; field_simp [hp0.ne', hden_pos.ne', h2p1_pos.ne']; ring
      have he2 : -(1 / 2 : ℝ) * e = 1 / (2 / p - 1) := by
        dsimp [e]; field_simp [hp0.ne', hden_pos.ne', h2p1_pos.ne']
      calc s0 / N
          = (N : ℝ) ^ ((1 - 1 / p) * e) / (N : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) * e) := by
            rw [hs0_eq, Real.rpow_one, mul_div_right_comm]
        _ = (N : ℝ) ^ ((1 - 1 / p) * e - 1) * (m : ℝ) ^ (-(1 / 2 : ℝ) * e) := by
            rw [Real.rpow_sub hN_pos]
        _ = (N : ℝ) ^ (-(1 / (2 / p - 1))) * (m : ℝ) ^ (1 / (2 / p - 1)) := by rw [he1, he2]
        _ = ((m : ℝ) / N) ^ (1 / (2 / p - 1)) := by
            rw [Real.div_rpow hm_pos.le hN_pos.le, Real.rpow_neg hN_pos.le]; ring
    have hmN_lt_half : (m : ℝ) / N < 1 / 2 := by
      have : (2 * m : ℝ) < N := by exact_mod_cast hN_small
      rw [div_lt_iff₀ hN_pos]; linarith
    have hpow_lt : s0 / N < 1 / 2 := by
      rw [hexp_eq]
      calc ((m : ℝ) / N) ^ (1 / (2 / p - 1))
          < ((m : ℝ) / N) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by linarith)
              ((one_lt_div h2p1_pos).mpr h2p1_lt1)
        _ = (m : ℝ) / N := Real.rpow_one _
        _ < 1 / 2 := hmN_lt_half
    linarith [(div_lt_iff₀ hN_pos).mp hpow_lt]
  set s : ℕ := Nat.ceil s0
  have hs_ge_s0 : s0 ≤ (s : ℝ) := Nat.le_ceil s0
  have hs_le_2s0 : (s : ℝ) ≤ 2 * s0 := by
    have h1 : (s : ℝ) < s0 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hs_pos : 1 ≤ s := by
    have : (1 : ℝ) < s := hs0_gt1.trans_le hs_ge_s0
    exact_mod_cast (show (0 : ℝ) < s by linarith)
  have hs_le_N : s ≤ N := by
    have hN3 : 3 ≤ N := by omega
    have hlt : (s : ℝ) < (N : ℝ) / 2 + 1 := (Nat.ceil_lt_add_one (by linarith)).trans (by linarith)
    have hle : (s : ℝ) ≤ N := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    exact_mod_cast hle
  -- Check key scaling inequality: ((m : ℝ) * s)^(p/2) * N^(1 - p) ≤ s
  have hkey : ((m : ℝ) * s) ^ (p / 2) * (N : ℝ) ^ (1 - p) ≤ s := by
    have hs_posR : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have hs0_pow : ((m : ℝ) * s0) ^ (p / 2) * (N : ℝ) ^ (1 - p) = s0 := by
      rw [hs0_eq, Real.mul_rpow hm_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hm_pos.le]
      calc (m : ℝ) ^ (p / 2) *
            ((N : ℝ) ^ ((1 - 1 / p) * e * (p / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ) * e * (p / 2))) *
            (N : ℝ) ^ (1 - p)
          = (N : ℝ) ^ ((1 - 1 / p) * e * (p / 2) + (1 - p)) *
            (m : ℝ) ^ (p / 2 + -(1 / 2 : ℝ) * e * (p / 2)) := by
              rw [Real.rpow_add hN_pos, Real.rpow_add hm_pos]; ring
        _ = (N : ℝ) ^ ((1 - 1 / p) * e) * (m : ℝ) ^ (-(1 / 2 : ℝ) * e) := by
              congr 1
              · congr 1; dsimp [e]; field_simp [hp0.ne', hden_pos.ne']; ring
              · congr 1; dsimp [e]; field_simp [hp0.ne', hden_pos.ne']; ring
    have hfrac : (s0 / s) ^ (1 - p / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hs_posR).mpr hs_ge_s0) (by linarith [hp2])
    have heq : ((m : ℝ) * s) ^ (p / 2) * (N : ℝ) ^ (1 - p) = (s : ℝ) * (s0 / s) ^ (1 - p / 2) := by
      have h1 : ((m : ℝ) * s) ^ (p / 2) * (N : ℝ) ^ (1 - p) =
          (((m : ℝ) * s0) ^ (p / 2) * (N : ℝ) ^ (1 - p)) * (s / s0) ^ (p / 2) := by
        rw [Real.mul_rpow hm_pos.le hs_posR.le, Real.mul_rpow hm_pos.le (by linarith),
          Real.div_rpow hs_posR.le (by linarith)]
        field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < s0) (p / 2)).ne']
      rw [h1, hs0_pow, Real.div_rpow hs_posR.le (by linarith),
        Real.div_rpow (by linarith) hs_posR.le]
      have hsr : (s : ℝ) ^ (p / 2) * (s : ℝ) ^ (1 - p / 2) = s := by
        rw [← Real.rpow_add hs_posR]; simp
      have hs0r : s0 ^ (p / 2) * s0 ^ (1 - p / 2) = s0 := by
        rw [← Real.rpow_add (by linarith)]; simp
      calc s0 * ((s : ℝ) ^ (p / 2) / s0 ^ (p / 2))
          = (s0 ^ (p / 2) * s0 ^ (1 - p / 2)) * ((s : ℝ) ^ (p / 2) / s0 ^ (p / 2)) := by rw [hs0r]
        _ = s0 ^ (1 - p / 2) * (s : ℝ) ^ (p / 2) := by
            field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < s0) (p / 2)).ne']
        _ = ((s : ℝ) ^ (p / 2) * (s : ℝ) ^ (1 - p / 2)) *
              (s0 ^ (1 - p / 2) / (s : ℝ) ^ (1 - p / 2)) := by
            field_simp [(Real.rpow_pos_of_pos hs_posR (1 - p / 2)).ne']
        _ = (s : ℝ) * (s0 ^ (1 - p / 2) / (s : ℝ) ^ (1 - p / 2)) := by rw [hsr]
    rw [heq]
    exact mul_le_of_le_one_right hs_posR.le hfrac
  -- Transfer M to EuclideanSpace 𝕜 (Fin N) and set up orthogonal projections P and Q
  let e_iso : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    (lpFinLinearEquiv 𝕜 N (ENNReal.ofReal p)).trans (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm
  let M₂ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) := M.map (e_iso : _ →ₗ[𝕜] _)
  have : M₂.HasOrthogonalProjection := inferInstance
  have : M₂ᗮ.HasOrthogonalProjection := inferInstance
  let P : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) := M₂.starProjection
  let Q : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) := M₂ᗮ.starProjection
  have hPQ_add : ∀ u, P u + Q u = u := fun u ↦ by simp [P, Q]
  have hP_mem : ∀ u, P u ∈ M₂ := fun u ↦ Submodule.starProjection_apply_mem M₂ u
  have hQ_mem : ∀ u, Q u ∈ M₂ᗮ := fun u ↦ Submodule.starProjection_apply_mem M₂ᗮ u
  -- Dimension bounds: finrank M₂ ≥ N - m and finrank M₂ᗮ ≤ m
  have := finiteDimensional_lpFin 𝕜 N (ENNReal.ofReal p)
  have hcodim_M : Module.finrank 𝕜 ((lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) ⧸ M) ≤ m := by
    have hr := hM
    rw [← Module.finrank_eq_rank] at hr
    exact_mod_cast hr
  have hdim_M₂ : N - m ≤ Module.finrank 𝕜 M₂ := by
    have h1 := Submodule.finrank_quotient_add_finrank M
    rw [finrank_lpFin] at h1
    have h2 : Module.finrank 𝕜 M = Module.finrank 𝕜 M₂ :=
      (Submodule.equivMapOfInjective _ e_iso.injective M).finrank_eq
    omega
  have hdim_orth : Module.finrank 𝕜 M₂ᗮ ≤ m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal M₂
    rw [finrank_euclideanSpace_fin] at h1
    omega
  -- Index set Ω = powersetCard s univ × (Fin N → Bool)
  let ΩS := (Finset.univ : Finset (Fin N)).powersetCard s
  let Ω := ΩS ×ˢ (Finset.univ : Finset (Fin N → Bool))
  have hΩ_card : (Ω.card : ℝ) = (N.choose s : ℝ) * (2 ^ N : ℝ) := by
    simp [Ω, ΩS, Finset.card_product, Finset.card_powersetCard, Fintype.card_bool, Fintype.card_fin]
  have hchoose_pos : 0 < N.choose s := Nat.choose_pos hs_le_N
  have hΩ_pos : (0 : ℝ) < Ω.card := by rw [hΩ_card]; positivity
  -- Sparse sign vector u(S, σ) in EuclideanSpace 𝕜 (Fin N)
  let uVec : Finset (Fin N) × (Fin N → Bool) → EuclideanSpace 𝕜 (Fin N) := fun ω ↦
    (WithLp.equiv 2 (Fin N → 𝕜)).symm fun i ↦ if i ∈ ω.1 then boolSign 𝕜 (ω.2 i) else 0
  -- Second-moment identity: ∑_{ω ∈ Ω} ‖⟨v, uVec ω⟩‖^2 = (Ω.card * s / N) * ‖v‖^2
  have hsecond_moment : ∀ v : EuclideanSpace 𝕜 (Fin N),
      ∑ ω ∈ Ω, ‖inner 𝕜 v (uVec ω)‖ ^ 2 = (Ω.card : ℝ) * ((s : ℝ) / N) * ‖v‖ ^ 2 := by
    intro v
    have hinner_eq : ∀ ω : Finset (Fin N) × (Fin N → Bool),
        ‖inner 𝕜 v (uVec ω)‖ ^ 2 = ‖∑ i ∈ ω.1, boolSign 𝕜 (ω.2 i) * star (v i)‖ ^ 2 := by
      intro ω
      congr 2
      rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ ω.1)]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [uVec, hi, RCLike.inner_apply]
      · intro i _ hi; simp [uVec, hi]
    simp_rw [hinner_eq]
    rw [Finset.sum_product]
    have hperS : ∀ S ∈ ΩS,
        ∑ σ : Fin N → Bool, ‖∑ i ∈ S, boolSign 𝕜 (σ i) * star (v i)‖ ^ 2 =
          (2 ^ N : ℝ) * ∑ i ∈ S, ‖v i‖ ^ 2 := fun S _ ↦ by
      simpa [norm_star] using sum_bool_sq_norm_eq S (fun i ↦ star (v i))
    rw [Finset.sum_congr rfl hperS, ← Finset.mul_sum]
    have hsumS : ∑ S ∈ ΩS, ∑ i ∈ S, ‖v i‖ ^ 2 =
        ((s : ℝ) * (N.choose s : ℝ) / N) * ∑ i : Fin N, ‖v i‖ ^ 2 := by
      have hswap : ∑ S ∈ ΩS, ∑ i ∈ S, ‖v i‖ ^ 2 =
          ∑ i : Fin N, ((ΩS.filter (i ∈ ·)).card : ℝ) * ‖v i‖ ^ 2 := by
        calc ∑ S ∈ ΩS, ∑ i ∈ S, ‖v i‖ ^ 2
            = ∑ S ∈ ΩS, ∑ i : Fin N, if i ∈ S then ‖v i‖ ^ 2 else 0 :=
              Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ i : Fin N, ∑ S ∈ ΩS, if i ∈ S then ‖v i‖ ^ 2 else 0 := Finset.sum_comm
          _ = ∑ i : Fin N, ((ΩS.filter (i ∈ ·)).card : ℝ) * ‖v i‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcard_i : ∀ i : Fin N,
          ((ΩS.filter (i ∈ ·)).card : ℝ) = (s : ℝ) * (N.choose s : ℝ) / N := fun i ↦
        eq_div_of_mul_eq hN_pos.ne' (by exact_mod_cast card_powersetCard_filter_mem i)
      simp_rw [hcard_i, ← Finset.mul_sum]
    rw [hsumS, ← EuclideanSpace.norm_sq_eq v, hΩ_card]
    ring
  -- Expectation of ‖P u‖_2^2 ≥ (s / 2) * Ω.card
  have hEP2 : (Ω.card : ℝ) * ((s : ℝ) / 2) ≤ ∑ ω ∈ Ω, ‖P (uVec ω)‖ ^ 2 := by
    let bM := stdOrthonormalBasis 𝕜 M₂
    have hPu_sq : ∀ ω, ‖P (uVec ω)‖ ^ 2 =
        ∑ k : Fin (Module.finrank 𝕜 M₂),
          ‖inner 𝕜 ((bM k : M₂) : EuclideanSpace 𝕜 (Fin N)) (uVec ω)‖ ^ 2 := by
      intro ω
      have hsq := bM.sum_sq_norm_inner_right ⟨P (uVec ω), hP_mem (uVec ω)⟩
      change ‖(⟨P (uVec ω), hP_mem (uVec ω)⟩ : M₂)‖ ^ 2 = _
      rw [← hsq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      change inner 𝕜 ((bM k : M₂) : EuclideanSpace 𝕜 (Fin N)) (P (uVec ω)) =
        inner 𝕜 ((bM k : M₂) : EuclideanSpace 𝕜 (Fin N)) (uVec ω)
      have hproj := Submodule.inner_starProjection_left_eq_right M₂
        ((bM k : M₂) : EuclideanSpace 𝕜 (Fin N)) (uVec ω)
      rw [Submodule.starProjection_eq_self_iff.mpr (bM k).property] at hproj
      exact hproj.symm
    simp_rw [hPu_sq]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin (Module.finrank 𝕜 M₂),
        ∑ ω ∈ Ω, ‖inner 𝕜 ((bM k : M₂) : EuclideanSpace 𝕜 (Fin N)) (uVec ω)‖ ^ 2 =
          (Ω.card : ℝ) * ((s : ℝ) / N) := fun k ↦ by
      rw [hsecond_moment, show ‖((bM k : M₂) : EuclideanSpace 𝕜 (Fin N))‖ = 1 from
        bM.orthonormal.1 k, one_pow, mul_one]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdim_ge : (N : ℝ) / 2 ≤ (Module.finrank 𝕜 M₂ : ℝ) := by
      have h1 : (N : ℝ) ≤ Module.finrank 𝕜 M₂ + m := by
        exact_mod_cast (show N ≤ Module.finrank 𝕜 M₂ + m by omega)
      have h2 : (2 * m : ℝ) < N := by exact_mod_cast hN_small
      linarith
    calc (Ω.card : ℝ) * ((s : ℝ) / 2)
        = (N : ℝ) / 2 * ((Ω.card : ℝ) * ((s : ℝ) / N)) := by field_simp [hN_pos.ne']
      _ ≤ (Module.finrank 𝕜 M₂ : ℝ) * ((Ω.card : ℝ) * ((s : ℝ) / N)) :=
          mul_le_mul_of_nonneg_right hdim_ge (by positivity)
  -- Expectation of ‖Q u‖_p^p ≤ Ω.card * s
  have hEQp : ∑ ω ∈ Ω, ∑ r : Fin N, ‖Q (uVec ω) r‖ ^ p ≤ (Ω.card : ℝ) * s := by
    let e_std : Fin N → EuclideanSpace 𝕜 (Fin N) := fun r ↦
      (WithLp.equiv 2 (Fin N → 𝕜)).symm (Pi.single r 1)
    have hQ_coord : ∀ ω r, Q (uVec ω) r = inner 𝕜 (Q (e_std r)) (uVec ω) := by
      intro ω r
      have h1 : Q (uVec ω) r = inner 𝕜 (e_std r) (Q (uVec ω)) := by
        rw [PiLp.inner_apply]; simp [e_std]
      rw [h1]
      exact (Submodule.inner_starProjection_left_eq_right M₂ᗮ (e_std r) (uVec ω)).symm
    have htrace_Q : ∑ r : Fin N, ‖Q (e_std r)‖ ^ 2 ≤ m := by
      let bO := stdOrthonormalBasis 𝕜 M₂ᗮ
      have hper_r : ∀ r : Fin N, ‖Q (e_std r)‖ ^ 2 =
          ∑ k : Fin (Module.finrank 𝕜 M₂ᗮ),
            ‖((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N)) r‖ ^ 2 := by
        intro r
        have hsq := bO.sum_sq_norm_inner_right ⟨Q (e_std r), hQ_mem (e_std r)⟩
        change ‖(⟨Q (e_std r), hQ_mem (e_std r)⟩ : M₂ᗮ)‖ ^ 2 = _
        rw [← hsq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : inner 𝕜 ((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N)) (Q (e_std r)) =
            inner 𝕜 ((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N)) (e_std r) := by
          have hp := Submodule.inner_starProjection_left_eq_right M₂ᗮ
            ((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N)) (e_std r)
          rw [Submodule.starProjection_eq_self_iff.mpr (bO k).property] at hp
          exact hp.symm
        change ‖inner 𝕜 ((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N)) (Q (e_std r))‖ ^ 2 = _
        rw [h1, PiLp.inner_apply]
        simp [e_std, RCLike.inner_apply]
      simp_rw [hper_r]
      rw [Finset.sum_comm]
      have hnorm_k : ∀ k : Fin (Module.finrank 𝕜 M₂ᗮ),
          ∑ r : Fin N, ‖((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N)) r‖ ^ 2 = 1 := fun k ↦ by
        rw [← EuclideanSpace.norm_sq_eq,
          show ‖((bO k : M₂ᗮ) : EuclideanSpace 𝕜 (Fin N))‖ = 1 from bO.orthonormal.1 k, one_pow]
      simp_rw [hnorm_k]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hdim_orth
    rw [Finset.sum_comm]
    have hper_r_lp : ∀ r : Fin N,
        ∑ ω ∈ Ω, ‖Q (uVec ω) r‖ ^ p ≤
          (Ω.card : ℝ) * (((s : ℝ) / N) * ‖Q (e_std r)‖ ^ 2) ^ (p / 2) := by
      intro r
      have hhold := finset_sum_rpow_le_card_mul_rpow Ω (a := fun ω ↦ ‖Q (uVec ω) r‖)
        (fun _ _ ↦ norm_nonneg _) hp0 hp2.le
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        hhold hp0.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hpow
      have hsum2 : ∑ ω ∈ Ω, ‖Q (uVec ω) r‖ ^ (2 : ℝ) =
          (Ω.card : ℝ) * ((s : ℝ) / N) * ‖Q (e_std r)‖ ^ 2 := by
        simp_rw [Real.rpow_two, hQ_coord]
        exact hsecond_moment (Q (e_std r))
      rw [hsum2, show (1 / p - 1 / 2) * p = 1 - p / 2 by field_simp [hp0.ne'],
        show (1 / 2 : ℝ) * p = p / 2 by ring] at hpow
      calc ∑ ω ∈ Ω, ‖Q (uVec ω) r‖ ^ p
          ≤ (Ω.card : ℝ) ^ (1 - p / 2) *
              ((Ω.card : ℝ) * ((s : ℝ) / N) * ‖Q (e_std r)‖ ^ 2) ^ (p / 2) := hpow
        _ = (Ω.card : ℝ) ^ (1 - p / 2) * ((Ω.card : ℝ) ^ (p / 2) *
              (((s : ℝ) / N) * ‖Q (e_std r)‖ ^ 2) ^ (p / 2)) := by
            congr 1; rw [mul_assoc, Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
        _ = (Ω.card : ℝ) * (((s : ℝ) / N) * ‖Q (e_std r)‖ ^ 2) ^ (p / 2) := by
            rw [← mul_assoc, ← Real.rpow_add hΩ_pos]; simp
    have hsum_Qpow : ∑ r : Fin N, (‖Q (e_std r)‖ ^ 2) ^ (p / 2) ≤
        (N : ℝ) ^ (1 - p / 2) * (m : ℝ) ^ (p / 2) := by
      have hhold := finset_sum_rpow_le_card_mul_rpow (Finset.univ : Finset (Fin N))
        (a := fun r ↦ ‖Q (e_std r)‖) (fun _ _ ↦ norm_nonneg _) hp0 hp2.le
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        hhold hp0.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hpow
      simp only [Finset.card_univ, Fintype.card_fin] at hpow
      rw [show (1 / p - 1 / 2) * p = 1 - p / 2 by field_simp [hp0.ne'],
        show (1 / 2 : ℝ) * p = p / 2 by ring] at hpow
      have hlhs : ∑ r : Fin N, (‖Q (e_std r)‖ ^ 2) ^ (p / 2) = ∑ r : Fin N, ‖Q (e_std r)‖ ^ p :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
      rw [hlhs]
      calc ∑ r : Fin N, ‖Q (e_std r)‖ ^ p
          ≤ (N : ℝ) ^ (1 - p / 2) * (∑ r : Fin N, ‖Q (e_std r)‖ ^ (2 : ℝ)) ^ (p / 2) := hpow
        _ ≤ (N : ℝ) ^ (1 - p / 2) * (m : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (by simpa [Real.rpow_two] using htrace_Q) (by positivity))
              (Real.rpow_nonneg hN_pos.le _)
    calc ∑ r : Fin N, ∑ ω ∈ Ω, ‖Q (uVec ω) r‖ ^ p
        ≤ ∑ r : Fin N, (Ω.card : ℝ) * (((s : ℝ) / N) * ‖Q (e_std r)‖ ^ 2) ^ (p / 2) :=
          Finset.sum_le_sum fun r _ ↦ hper_r_lp r
      _ = ∑ r : Fin N, (Ω.card : ℝ) * ((s : ℝ) / N) ^ (p / 2) *
            (‖Q (e_std r)‖ ^ 2) ^ (p / 2) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← mul_assoc]
      _ = (Ω.card : ℝ) * ((s : ℝ) / N) ^ (p / 2) *
            ∑ r : Fin N, (‖Q (e_std r)‖ ^ 2) ^ (p / 2) := by rw [← Finset.mul_sum]
      _ ≤ (Ω.card : ℝ) * ((s : ℝ) / N) ^ (p / 2) *
            ((N : ℝ) ^ (1 - p / 2) * (m : ℝ) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hsum_Qpow (by positivity)
      _ = (Ω.card : ℝ) * (((m : ℝ) * s) ^ (p / 2) * (N : ℝ) ^ (1 - p)) := by
          rw [Real.div_rpow (Nat.cast_nonneg s) hN_pos.le,
            Real.mul_rpow hm_pos.le (Nat.cast_nonneg s)]
          have hNcomb : (N : ℝ) ^ (1 - p / 2) / (N : ℝ) ^ (p / 2) = (N : ℝ) ^ (1 - p) := by
            rw [← Real.rpow_sub hN_pos]; congr 1; ring
          calc (Ω.card : ℝ) * ((s : ℝ) ^ (p / 2) / (N : ℝ) ^ (p / 2)) *
                ((N : ℝ) ^ (1 - p / 2) * (m : ℝ) ^ (p / 2))
              = (Ω.card : ℝ) * ((m : ℝ) ^ (p / 2) * (s : ℝ) ^ (p / 2) *
                  ((N : ℝ) ^ (1 - p / 2) / (N : ℝ) ^ (p / 2))) := by ring
            _ = (Ω.card : ℝ) * ((m : ℝ) ^ (p / 2) * (s : ℝ) ^ (p / 2) * (N : ℝ) ^ (1 - p)) := by
                rw [hNcomb]
      _ ≤ (Ω.card : ℝ) * s := mul_le_mul_of_nonneg_left hkey hΩ_pos.le
  -- Bound ‖P u‖_p^p ≤ 2 * (‖u‖_p^p + ‖Q u‖_p^p) since P u = u - Q u and 1 < p ≤ 2
  have hEPp : ∑ ω ∈ Ω, ∑ r : Fin N, ‖P (uVec ω) r‖ ^ p ≤ (Ω.card : ℝ) * (4 * s) := by
    have hpt : ∀ ω ∈ Ω, ∑ r : Fin N, ‖P (uVec ω) r‖ ^ p ≤
        2 * (s + ∑ r : Fin N, ‖Q (uVec ω) r‖ ^ p) := by
      intro ω hω
      have hS_card : ω.1.card = s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hω).1).2
      have hu_lp : ∑ r : Fin N, ‖uVec ω r‖ ^ p = s := by
        have h1 : ∀ r : Fin N, ‖uVec ω r‖ ^ p = if r ∈ ω.1 then 1 else 0 := fun r ↦ by
          by_cases hr : r ∈ ω.1
          · have hnb : ‖boolSign 𝕜 (ω.2 r)‖ = 1 := by cases ω.2 r <;> simp [boolSign]
            simp [uVec, hr, hnb]
          · simp [uVec, hr, Real.zero_rpow hp0.ne']
        simp [h1, hS_card]
      calc ∑ r : Fin N, ‖P (uVec ω) r‖ ^ p
          ≤ ∑ r : Fin N, 2 * (‖uVec ω r‖ ^ p + ‖Q (uVec ω) r‖ ^ p) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hsub : P (uVec ω) r = uVec ω r - Q (uVec ω) r :=
              eq_sub_of_add_eq
                (congrArg (fun v : EuclideanSpace 𝕜 (Fin N) ↦ v r) (hPQ_add (uVec ω)))
            rw [hsub]
            have htri : ‖uVec ω r - Q (uVec ω) r‖ ≤ ‖uVec ω r‖ + ‖Q (uVec ω) r‖ :=
              norm_sub_le _ _
            have hadd_p : (‖uVec ω r‖ + ‖Q (uVec ω) r‖) ^ p ≤
                2 ^ (p - 1) * (‖uVec ω r‖ ^ p + ‖Q (uVec ω) r‖ ^ p) := by
              have hmid := (convexOn_rpow hp1.le).2 (Set.mem_Ici.mpr (norm_nonneg (uVec ω r)))
                (Set.mem_Ici.mpr (norm_nonneg (Q (uVec ω) r)))
                (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              simp only [smul_eq_mul] at hmid
              have hscale : (1 / 2 * ‖uVec ω r‖ + 1 / 2 * ‖Q (uVec ω) r‖) ^ p =
                  (2 : ℝ) ^ (-p) * (‖uVec ω r‖ + ‖Q (uVec ω) r‖) ^ p := by
                rw [← mul_add, Real.mul_rpow (by positivity) (by positivity),
                  one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
              rw [hscale] at hmid
              have hmul := mul_le_mul_of_nonneg_left hmid
                (Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) p)
              rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel,
                Real.rpow_zero, one_mul] at hmul
              calc (‖uVec ω r‖ + ‖Q (uVec ω) r‖) ^ p
                  ≤ 2 ^ p * (1 / 2 * ‖uVec ω r‖ ^ p + 1 / 2 * ‖Q (uVec ω) r‖ ^ p) := hmul
                _ = 2 ^ (p - 1) * (‖uVec ω r‖ ^ p + ‖Q (uVec ω) r‖ ^ p) := by
                    rw [← mul_add, ← mul_assoc, Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
            have h2p : (2 : ℝ) ^ (p - 1) ≤ 2 := by
              calc (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := Real.rpow_one 2
            exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
              (hadd_p.trans (mul_le_mul_of_nonneg_right h2p (by positivity)))
        _ = 2 * (s + ∑ r : Fin N, ‖Q (uVec ω) r‖ ^ p) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, hu_lp]
    calc ∑ ω ∈ Ω, ∑ r : Fin N, ‖P (uVec ω) r‖ ^ p
        ≤ ∑ ω ∈ Ω, 2 * ((s : ℝ) + ∑ r : Fin N, ‖Q (uVec ω) r‖ ^ p) := Finset.sum_le_sum hpt
      _ = 2 * ((Ω.card : ℝ) * s + ∑ ω ∈ Ω, ∑ r : Fin N, ‖Q (uVec ω) r‖ ^ p) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((Ω.card : ℝ) * s + (Ω.card : ℝ) * s) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hEQp _) (by positivity)
      _ = (Ω.card : ℝ) * (4 * s) := by ring
  -- Pigeonhole: ∃ ω ∈ Ω with ‖P u‖_2^2 - (1/16) ‖P u‖_p^p ≥ s / 4
  have hexists_ω : ∃ ω ∈ Ω,
      (s : ℝ) / 4 ≤ ‖P (uVec ω)‖ ^ 2 - (1 / 16 : ℝ) * ∑ r : Fin N, ‖P (uVec ω) r‖ ^ p := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ ω ∈ Ω,
        (‖P (uVec ω)‖ ^ 2 - (1 / 16 : ℝ) * ∑ r : Fin N, ‖P (uVec ω) r‖ ^ p) <
        ∑ _ω ∈ Ω, ((s : ℝ) / 4) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hΩ_pos)) hall
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_lt
    linarith [hEP2, hEPp]
  obtain ⟨ω, hω, hgood⟩ := hexists_ω
  have hS_card : ω.1.card = s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hω).1).2
  set y : EuclideanSpace 𝕜 (Fin N) := P (uVec ω)
  obtain ⟨x, hxM, hxy⟩ := hP_mem (uVec ω)
  have hx_coord : ∀ r : Fin N, x r = y r := fun r ↦
    congrArg (fun v : EuclideanSpace 𝕜 (Fin N) ↦ v r) hxy
  have hy2_ge : (s : ℝ) / 4 ≤ ‖y‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 16 : ℝ) * ∑ r : Fin N, ‖y r‖ ^ p :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  have hu2_eq : ‖uVec ω‖ ^ 2 = s := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ r : Fin N, ‖uVec ω r‖ ^ 2 = if r ∈ ω.1 then 1 else 0 := fun r ↦ by
      by_cases hr : r ∈ ω.1
      · have hnb : ‖boolSign 𝕜 (ω.2 r)‖ = 1 := by cases ω.2 r <;> simp [boolSign]
        simp [uVec, hr, hnb]
      · simp [uVec, hr]
    simp [h1, hS_card]
  have hy2_le : ‖y‖ ^ 2 ≤ s := by
    rw [← hu2_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le M₂ (uVec ω)) 2
  have hyp_le : ∑ r : Fin N, ‖y r‖ ^ p ≤ 16 * s := by linarith
  have hs_posR : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hx_lp_le : ‖x‖ ≤ 16 * (s : ℝ) ^ (1 / p) := by
    rw [lpFin_norm_eq_sum_rpow (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
      ENNReal.toReal_ofReal hp0.le]
    simp_rw [hx_coord]
    calc (∑ r : Fin N, ‖y r‖ ^ p) ^ (1 / p)
        ≤ (16 * (s : ℝ)) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hyp_le (one_div_nonneg.mpr hp0.le)
      _ = (16 : ℝ) ^ (1 / p) * (s : ℝ) ^ (1 / p) :=
          Real.mul_rpow (by positivity) hs_posR.le
      _ ≤ 16 * (s : ℝ) ^ (1 / p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (16 : ℝ) ^ (1 / p) ≤ (16 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp0).mpr hp1.le)
            _ = 16 := Real.rpow_one 16
  have hy_inner : ‖y‖ ^ 2 ≤ ∑ r ∈ ω.1, ‖y r‖ := by
    have h1 : (‖y‖ ^ 2 : ℝ) = RCLike.re (inner 𝕜 y (uVec ω)) := by
      have hself : inner 𝕜 y y = inner 𝕜 y (uVec ω) := by
        dsimp [y]
        have hp := Submodule.inner_starProjection_left_eq_right M₂ (P (uVec ω)) (uVec ω)
        rw [Submodule.starProjection_eq_self_iff.mpr (hP_mem (uVec ω))] at hp
        exact hp.symm
      rw [← hself, inner_self_eq_norm_sq]
    rw [h1]
    calc RCLike.re (inner 𝕜 y (uVec ω))
        ≤ ‖inner 𝕜 y (uVec ω)‖ := RCLike.re_le_norm _
      _ = ‖∑ r ∈ ω.1, inner 𝕜 (y r) (boolSign 𝕜 (ω.2 r))‖ := by
          congr 1
          rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ ω.1)]
          · exact Finset.sum_congr rfl fun r hr ↦ by simp [uVec, hr]
          · intro r _ hr; simp [uVec, hr]
      _ ≤ ∑ r ∈ ω.1, ‖inner 𝕜 (y r) (boolSign 𝕜 (ω.2 r))‖ := norm_sum_le _ _
      _ = ∑ r ∈ ω.1, ‖y r‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hnb : ‖boolSign 𝕜 (ω.2 r)‖ = 1 := by cases ω.2 r <;> simp [boolSign]
          rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, hnb, one_mul]
  have hx_lq_ge : (1 / 4 : ℝ) * (s : ℝ) ^ (1 / q) ≤
      ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ := by
    have hhold := finset_sum_rpow_le_card_mul_rpow ω.1 (a := fun r ↦ ‖y r‖)
      (fun _ _ ↦ norm_nonneg _) zero_lt_one (hp1.le.trans hpq.le)
    simp only [Real.rpow_one, div_one, hS_card] at hhold
    have hsub_le : (∑ r ∈ ω.1, ‖y r‖ ^ q) ^ (1 / q) ≤
        ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ := by
      rw [lpFin_norm_eq_sum_rpow (by rw [ENNReal.toReal_ofReal hq0.le]; exact hq0),
        ENNReal.toReal_ofReal hq0.le]
      simp_rw [lp.coe_mk, hx_coord]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_univ_sum_of_nonneg fun r ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (one_div_nonneg.mpr hq0.le)
    have hprod : (s : ℝ) / 4 ≤ (s : ℝ) ^ (1 - 1 / q) *
        ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ :=
      hy2_ge.trans (hy_inner.trans (hhold.trans
        (mul_le_mul_of_nonneg_left hsub_le (by positivity))))
    have hs_split : (s : ℝ) / 4 = (s : ℝ) ^ (1 - 1 / q) * ((1 / 4 : ℝ) * (s : ℝ) ^ (1 / q)) := by
      rw [mul_left_comm, ← Real.rpow_add hs_posR]; simp; ring
    rw [hs_split] at hprod
    exact le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos hs_posR _)
  have hε_ge : (1 / 64 : ℝ) * (s : ℝ) ^ (1 / q - 1 / p) ≤ ε := by
    have h1 : (1 / 4 : ℝ) * (s : ℝ) ^ (1 / q) ≤ ε * (16 * (s : ℝ) ^ (1 / p)) :=
      hx_lq_ge.trans ((hε x hxM).trans (mul_le_mul_of_nonneg_left hx_lp_le hε0))
    have h2 : ((1 / 64 : ℝ) * (s : ℝ) ^ (1 / q - 1 / p)) * (16 * (s : ℝ) ^ (1 / p)) =
        (1 / 4 : ℝ) * (s : ℝ) ^ (1 / q) := by
      rw [show ((1 / 64 : ℝ) * (s : ℝ) ^ (1 / q - 1 / p)) * (16 * (s : ℝ) ^ (1 / p)) =
          (1 / 4 : ℝ) * ((s : ℝ) ^ (1 / q - 1 / p) * (s : ℝ) ^ (1 / p)) by ring,
        ← Real.rpow_add hs_posR]
      simp
    rw [← h2] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hqp_neg : 1 / q - 1 / p < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  have hs_pow : (2 : ℝ) ^ (1 / q - 1 / p) * lam ^ θ ≤ (s : ℝ) ^ (1 / q - 1 / p) := by
    have h1 : (2 * s0) ^ (1 / q - 1 / p) ≤ (s : ℝ) ^ (1 / q - 1 / p) :=
      Real.rpow_le_rpow_of_nonpos hs_posR hs_le_2s0 hqp_neg.le
    rw [Real.mul_rpow zero_le_two (by linarith)] at h1
    have hs0_pow_eq : s0 ^ (1 / q - 1 / p) = lam ^ θ := by
      dsimp [s0, e, θ]
      rw [← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    rwa [hs0_pow_eq] at h1
  have hc1_le : c₁ ≤ 1 / 64 * (2 : ℝ) ^ (1 / q - 1 / p) := min_le_left _ _
  calc c₁ * lam ^ θ
      ≤ (1 / 64 * (2 : ℝ) ^ (1 / q - 1 / p)) * lam ^ θ :=
        mul_le_mul_of_nonneg_right hc1_le (by positivity)
    _ = (1 / 64 : ℝ) * ((2 : ℝ) ^ (1 / q - 1 / p) * lam ^ θ) := by ring
    _ ≤ (1 / 64 : ℝ) * (s : ℝ) ^ (1 / q - 1 / p) :=
        mul_le_mul_of_nonneg_left hs_pow (by positivity)
    _ ≤ ε := hε_ge

end SparseSignLower

end PaperLib.NormedSpace
