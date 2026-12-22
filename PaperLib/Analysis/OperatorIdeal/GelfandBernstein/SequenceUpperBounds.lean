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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.GaussianSection
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.GordonEscape
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.RademacherSection

/-!
# Upper Bounds for Finite-Dimensional Banach Sequence-Space Gelfand Numbers

This module proves all upper bounds in the Vybíral (2008) / Gluskin (1983) / Kashin (1977)
characterization of Gelfand numbers `c_m(id: ℓ_p^N(𝕜) → ℓ_q^N(𝕜))` in the Banach range
`1 < p ≤ 2` over an arbitrary `RCLike 𝕜` field (`ℝ` or `ℂ`), completely under standard Lean
axioms:

1. **Range `1 < p < q ≤ 2`**: combines Gordon's Low $M^*$-estimate
   (`gelfandNumber_lpFin_two_real_le` in `GordonEscape.lean`) with Hölder interpolation between
   `ℓ_p^N` and `ℓ_2^N` and real-to-`RCLike` lifting.
2. **Range `1 < p ≤ 2 ≤ q ≤ ∞`**:
   * In the low-codimension regime `N < K (N - m)`, reduces directly to `q = 2`.
   * In the high-codimension regime `N ≥ K (N - m)` with `q = ∞`, uses the Rademacher
     `ℓ_1 / ℓ_∞` section theorem (`exists_rademacher_section_l1_linfty` in
     `RademacherSection.lean`).
   * In the high-codimension regime `N ≥ K (N - m)` with finite `2 ≤ q < ∞`, uses the Gaussian
     section theorem (`exists_gaussian_section_lp_lq` in `GaussianSection.lean`).

## Main results

* `PaperLib.NormedSpace.lpFin_upper_lt_two`: sharp upper bound for `1 < p < q ≤ 2`.
* `PaperLib.NormedSpace.lpFin_upper_ge_two`: sharp upper bound for `1 < p ≤ 2 ≤ q ≤ ∞`.

*:
  * `lpFin_upper_lt_two`.
  * `lpFin_upper_ge_two`.

## References

* B. S. Kashin, *Diameters of some finite-dimensional sets and classes of smooth functions*
  (1977), Izv. Akad. Nauk SSSR Ser. Mat. 41, 334–351 / Math. USSR-Izv. 11 (1977), 317–333.
* E. D. Gluskin, *Norms of random matrices and widths of finite-dimensional sets* (1983),
  Mat. Sb. (N.S.) 120(162), no. 2, 180–189 / Math. USSR-Sb. 48 (1984), no. 1, 173–182,
  Theorem 1, doi:10.1070/SM1984v048n01ABEH002667.
* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in
  $\mathbb{R}^n$* (1988), Lecture Notes in Math. 1317, Springer, 84–106, doi:10.1007/BFb0081737.
* J. Vybíral, *Widths of embeddings in function spaces* (2008), J. Complexity 24(4), 545–570,
  Lemma 4.7, doi:10.1016/j.jco.2008.01.002.
-/

public section

noncomputable section

open Real
open scoped ENNReal NNReal BigOperators InnerProductSpace

universe u

namespace PaperLib.NormedSpace

/-! ### 1. Finite `ℓ_p` Norm Helpers and Real-to-`RCLike` Lifting -/

section RealToRCLike

private lemma lpFin_norm_eq_sum_rpow {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p : ℝ≥0∞}
    (hp0 : 0 < p.toReal) (x : lp (fun _ : Fin N ↦ 𝕜) p) :
    ‖x‖ = (∑ i : Fin N, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lp.norm_eq_tsum_rpow hp0 x, tsum_fintype]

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
        _ ≤ (∑ i ∈ s, |a i ^ r| ^ u) ^ (1 / u) *
              (∑ _ ∈ s, |(1 : ℝ)| ^ v) ^ (1 / v) := hholder
        _ = (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_of_nonneg (Real.rpow_nonneg (ha i hi) _), ← Real.rpow_mul (ha i hi)]
              congr 1; dsimp [u]; field_simp [hr.ne']
            · simp
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) hsum_le
      (one_div_nonneg.mpr hr.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦
        Real.rpow_nonneg (ha i hi) _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have he1 : (1 / u) * (1 / r) = 1 / t := by dsimp [u]; field_simp [hr.ne', ht.ne']
    have he2 : (1 / v) * (1 / r) = 1 / r - 1 / t := by
      dsimp [v, u]; field_simp [hr.ne', ht.ne', (sub_pos.mpr hlt).ne']
    rw [he1, he2, mul_comm] at hpow
    exact hpow

private lemma lpFin_norm_le_of_le {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (x : Fin N → 𝕜) :
    ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤
      ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ 𝕜) p)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq)).ne'
  have : Fact (1 ≤ p) := ⟨hp1⟩
  by_cases hq_top : q = ⊤
  · subst hq_top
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
    · have hsum0 : ∑ i : Fin N, ‖x i‖ ^ p.toReal = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : Fin N, ‖x i‖ ^ p.toReal :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos _).ne' hS
      have hx0 : ∀ i : Fin N, x i = 0 := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
          Real.rpow_nonneg (norm_nonneg (x j)) _).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hi)
      simp only [hx0, norm_zero, Real.zero_rpow hq_pos.ne', Finset.sum_const_zero,
        Real.zero_rpow (one_div_ne_zero hq_pos.ne'), hS, le_refl]
    · have hS_pos : 0 < S :=
        lt_of_le_of_ne (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _) (Ne.symm hS)
      have hSp : S ^ p.toReal = ∑ i : Fin N, ‖x i‖ ^ p.toReal := by
        dsimp [S]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hterm : ∀ i : Fin N, (‖x i‖ / S) ^ q.toReal ≤ (‖x i‖ / S) ^ p.toReal := fun i ↦ by
        have hle1 : ‖x i‖ / S ≤ 1 := by
          rw [div_le_one hS_pos]
          have hle : ‖x i‖ ^ p.toReal ≤ S ^ p.toReal := by
            rw [hSp]
            exact Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.mem_univ i)
          exact (Real.rpow_le_rpow_iff (norm_nonneg _) hS_pos.le hp_pos).mp hle
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hS_pos.le) hle1
          hp_pos.le hpq_r
      have hdiv : (∑ i : Fin N, ‖x i‖ ^ q.toReal) / S ^ q.toReal ≤ 1 := by
        calc (∑ i : Fin N, ‖x i‖ ^ q.toReal) / S ^ q.toReal
            = ∑ i : Fin N, (‖x i‖ / S) ^ q.toReal := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun i _ ↦
                (Real.div_rpow (norm_nonneg _) hS_pos.le _).symm
          _ ≤ ∑ i : Fin N, (‖x i‖ / S) ^ p.toReal := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (∑ i : Fin N, ‖x i‖ ^ p.toReal) / S ^ p.toReal := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun i _ ↦ Real.div_rpow (norm_nonneg _) hS_pos.le _
          _ = 1 := by rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos _).ne']
      have hsum_le : ∑ i : Fin N, ‖x i‖ ^ q.toReal ≤ S ^ q.toReal :=
        (div_le_one (Real.rpow_pos_of_pos hS_pos _)).mp hdiv
      have hpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_le
        (one_div_nonneg.mpr hq_pos.le)
      rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
      exact hpow

private lemma lpFin_norm_ofReal_eq (𝕜 : Type u) [RCLike 𝕜] {N : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (y : Fin N → ℝ) :
    ‖(⟨fun i ↦ (y i : 𝕜), Memℓp.all _⟩ : lp (fun _ : Fin N ↦ 𝕜) p)‖ =
      ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [lp.norm_eq_ciSup, lp.coe_mk, RCLike.norm_ofReal, Real.norm_eq_abs]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [lpFin_norm_eq_sum_rpow hp_pos, lpFin_norm_eq_sum_rpow hp_pos]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma lpFin_norm_map_le (𝕜 : Type u) [RCLike 𝕜] {N : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (f : 𝕜 → ℝ) (hf : ∀ z : 𝕜, |f z| ≤ ‖z‖)
    (x : lp (fun _ : Fin N ↦ 𝕜) p) :
    ‖(⟨fun i ↦ f (x i), Memℓp.all _⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖ ≤ ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have : Fact (1 ≤ p) := ⟨hp1⟩
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [lp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ by
      rw [Real.norm_eq_abs]
      exact (hf (x i)).trans (lp.norm_apply_le_norm hp0 x i)) (norm_nonneg x)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [lpFin_norm_eq_sum_rpow hp_pos, lpFin_norm_eq_sum_rpow hp_pos]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.mpr hp_pos.le)
    refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
    simpa [Real.norm_eq_abs] using hf (x i)

/-- **Universal real-to-`RCLike` lifting**: any real `m × N` matrix `G` whose kernel satisfies
`‖y‖_q ≤ C * ‖y‖_p` over `ℝ` induces a `𝕜`-subspace `M ≤ lp (Fin N → 𝕜) p` of codimension `≤ m`
on which `‖x‖_q ≤ 2 * C * ‖x‖_p`, uniformly for every `[RCLike 𝕜]` and all `1 ≤ p, q ≤ ∞`. -/
private lemma exists_submodule_of_real_matrix_ker (𝕜 : Type u) [RCLike 𝕜] {N m : ℕ}
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C)
    (G : Fin m × Fin N → ℝ)
    (hG : ∀ y : Fin N → ℝ, (∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r = 0) →
      ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖ ≤
        C * ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖) :
    ∃ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p),
      Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p ⧸ M) ≤ m ∧
      ∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ (2 * C) * ‖x‖ := by
  have : Fact (1 ≤ q) := ⟨hq1⟩
  let L : lp (fun _ : Fin N ↦ 𝕜) p →ₗ[𝕜] (Fin m → 𝕜) :=
    { toFun := fun x s ↦ ∑ r : Fin N, (G (s, r) : 𝕜) * x r
      map_add' := fun x y ↦ by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext s
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring }
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · calc Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) p ⧸ LinearMap.ker L)
        = Module.rank 𝕜 (LinearMap.range L) := L.quotKerEquivRange.rank_eq
      _ ≤ Module.rank 𝕜 (Fin m → 𝕜) := Submodule.rank_le _
      _ = m := by simp
  · intro x hx
    have hLx : ∀ s : Fin m, ∑ r : Fin N, (G (s, r) : 𝕜) * x r = 0 := fun s ↦ by
      have := congrFun (LinearMap.mem_ker.mp hx) s
      simpa [L] using this
    let xRe : Fin N → ℝ := fun r ↦ RCLike.re (x r)
    let xIm : Fin N → ℝ := fun r ↦ RCLike.im (x r)
    have hRe_ker : ∀ s : Fin m, ∑ r : Fin N, G (s, r) * xRe r = 0 := fun s ↦ by
      have h := congrArg RCLike.re (hLx s)
      rw [map_sum, map_zero] at h
      simpa [xRe, RCLike.re_ofReal_mul] using h
    have hIm_ker : ∀ s : Fin m, ∑ r : Fin N, G (s, r) * xIm r = 0 := fun s ↦ by
      have h := congrArg RCLike.im (hLx s)
      rw [map_sum, map_zero] at h
      simpa [xIm, RCLike.im_ofReal_mul] using h
    let xq : lp (fun _ : Fin N ↦ 𝕜) q := ⟨⇑x, Memℓp.all ⇑x⟩
    let xReq : lp (fun _ : Fin N ↦ 𝕜) q := ⟨fun r ↦ (xRe r : 𝕜), Memℓp.all _⟩
    let xImq : lp (fun _ : Fin N ↦ 𝕜) q := ⟨fun r ↦ (xIm r : 𝕜), Memℓp.all _⟩
    have hdecomp : xq = xReq + (RCLike.I : 𝕜) • xImq := by
      ext r
      change x r = (RCLike.re (x r) : 𝕜) + (RCLike.I : 𝕜) * (RCLike.im (x r) : 𝕜)
      rw [mul_comm, RCLike.re_add_im]
    have hnorm_re : ‖xReq‖ ≤ C * ‖x‖ := by
      calc ‖xReq‖
          = ‖(⟨xRe, Memℓp.all xRe⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖ :=
            lpFin_norm_ofReal_eq 𝕜 hq1 xRe
        _ ≤ C * ‖(⟨xRe, Memℓp.all xRe⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖ := hG xRe hRe_ker
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left
            (lpFin_norm_map_le 𝕜 hp1 (fun z ↦ RCLike.re z) RCLike.abs_re_le_norm x) hC
    have hnorm_im : ‖xImq‖ ≤ C * ‖x‖ := by
      calc ‖xImq‖
          = ‖(⟨xIm, Memℓp.all xIm⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖ :=
            lpFin_norm_ofReal_eq 𝕜 hq1 xIm
        _ ≤ C * ‖(⟨xIm, Memℓp.all xIm⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖ := hG xIm hIm_ker
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left
            (lpFin_norm_map_le 𝕜 hp1 (fun z ↦ RCLike.im z) RCLike.abs_im_le_norm x) hC
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    calc ‖xq‖ = ‖xReq + (RCLike.I : 𝕜) • xImq‖ := by rw [hdecomp]
      _ ≤ ‖xReq‖ + ‖(RCLike.I : 𝕜) • xImq‖ := norm_add_le _ _
      _ = ‖xReq‖ + ‖(RCLike.I : 𝕜)‖ * ‖xImq‖ := by rw [norm_smul]
      _ ≤ ‖xReq‖ + 1 * ‖xImq‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hI_le (norm_nonneg _))
      _ ≤ C * ‖x‖ + 1 * (C * ‖x‖) := add_le_add hnorm_re (by simpa using hnorm_im)
      _ = (2 * C) * ‖x‖ := by ring

/-- Dualizing an injective linear section `S : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ)` (`k = N - m`,
`m < N`) into a real `m × N` constraint matrix `G` whose kernel is contained in `range S`. -/
private lemma exists_real_matrix_ker_of_injective_section {N m : ℕ} (hmn : m < N)
    (S : (Fin (N - m) → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (hS_inj : Function.Injective S) :
    ∃ G : Fin m × Fin N → ℝ,
      ∀ y : Fin N → ℝ, (∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r = 0) →
        ∃ a : Fin (N - m) → ℝ, S a = y := by
  let e : (Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
  let T : (Fin (N - m) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := e.toLinearMap.comp S
  have hT_inj : Function.Injective T := e.injective.comp hS_inj
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range T
  have hfinV : Module.finrank ℝ V = N - m := by
    have heq := (LinearEquiv.ofInjective T hT_inj).finrank_eq
    rw [Module.finrank_fin_fun] at heq
    exact heq.symm
  have hfin_orth : Module.finrank ℝ Vᗮ = m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin, hfinV] at hsum
    omega
  let b : Module.Basis (Fin m) ℝ Vᗮ := Module.finBasisOfFinrankEq ℝ Vᗮ hfin_orth
  let G : Fin m × Fin N → ℝ := fun sr ↦ (b sr.1 : EuclideanSpace ℝ (Fin N)) sr.2
  refine ⟨G, fun y hy ↦ ?_⟩
  have hy_orth : e y ∈ Vᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw_exp : w = ∑ s : Fin m, b.repr ⟨w, hw⟩ s • (b s : EuclideanSpace ℝ (Fin N)) := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h1.symm
    rw [hw_exp, sum_inner]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : (e y).ofLp ⬝ᵥ star (b s : EuclideanSpace ℝ (Fin N)).ofLp =
        ∑ r : Fin N, G (s, r) * y r := by
      simp only [dotProduct, Pi.star_apply, star_trivial, G]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change y r * (b s : EuclideanSpace ℝ (Fin N)) r =
        (b s : EuclideanSpace ℝ (Fin N)) r * y r
      ring
    rw [hdot, hy s, mul_zero]
  rw [Submodule.orthogonal_orthogonal] at hy_orth
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy_orth
  exact ⟨a, e.injective ha⟩

end RealToRCLike

/-! ### 2. Range `1 < p < q ≤ 2`: Gordon's Low $M^*$-Estimate + Hölder Interpolation -/

section RangeLtTwo

private lemma lpFin_real_holder_interp {N : ℕ} {p q : ℝ} (hp1 : 1 < p) (hpq : p < q)
    (hq2 : q < 2) (y : Fin N → ℝ) :
    let θ := (1 / p - 1 / q) / (1 / p - 1 / 2)
    (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤
      ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
        (√(∑ i : Fin N, (y i) ^ 2)) ^ θ := by
  intro θ
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hp0.trans hpq
  have hp2 : p < 2 := hpq.trans hq2
  have hden_pos : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hp2)
  have hnum_pos : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  have hnum_lt : 1 / p - 1 / q < 1 / p - 1 / 2 := by
    have : 1 / 2 < 1 / q := one_div_lt_one_div_of_lt hq0 hq2
    linarith
  have hθ_pos : 0 < θ := div_pos hnum_pos hden_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hden_pos).mpr hnum_lt
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have h1q_eq : (1 - θ) / p + θ / 2 = 1 / q := by
    dsimp [θ]
    field_simp [hp0.ne', hq0.ne', hden_pos.ne']
    ring
  set r₁ : ℝ := p / (q * (1 - θ))
  set r₂ : ℝ := 2 / (q * θ)
  have hr₁_gt : 1 < r₁ := by
    dsimp [r₁]
    rw [one_lt_div (mul_pos hq0 h1θ_pos)]
    have hmul : q * (1 - θ) / p + q * θ / 2 = 1 := by
      have := congrArg (q * ·) h1q_eq
      field_simp [hp0.ne', hq0.ne'] at this ⊢
      linarith
    have hpos2 : 0 < q * θ / 2 := by positivity
    have hlt1 : q * (1 - θ) / p < 1 := by linarith
    exact (div_lt_one hp0).mp hlt1
  have hconj : r₁.HolderConjugate r₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hr₁_gt, ?_⟩
    have hinv : r₁⁻¹ + r₂⁻¹ = q * ((1 - θ) / p + θ / 2) := by
      dsimp [r₁, r₂]
      field_simp [hp0.ne', hq0.ne', h1θ_pos.ne', hθ_pos.ne']
    rw [hinv, h1q_eq, mul_one_div_cancel hq0.ne']
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun i : Fin N ↦ |y i| ^ (q * (1 - θ))) (fun i : Fin N ↦ |y i| ^ (q * θ)) hconj
  have hsum_le : ∑ i : Fin N, |y i| ^ q ≤
      (∑ i : Fin N, |y i| ^ p) ^ (1 / r₁) * (∑ i : Fin N, (y i) ^ 2) ^ (1 / r₂) := by
    calc ∑ i : Fin N, |y i| ^ q
        = ∑ i : Fin N, |y i| ^ (q * (1 - θ)) * |y i| ^ (q * θ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hy : y i = 0
          · simp [hy, Real.zero_rpow hq0.ne', Real.zero_rpow (mul_pos hq0 h1θ_pos).ne']
          · rw [← Real.rpow_add (abs_pos.mpr hy)]
            congr 1; ring
      _ ≤ (∑ i : Fin N, |(|y i| ^ (q * (1 - θ)))| ^ r₁) ^ (1 / r₁) *
            (∑ i : Fin N, |(|y i| ^ (q * θ))| ^ r₂) ^ (1 / r₂) := hholder
      _ = (∑ i : Fin N, |y i| ^ p) ^ (1 / r₁) * (∑ i : Fin N, (y i) ^ 2) ^ (1 / r₂) := by
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [r₁]; field_simp [(mul_pos hq0 h1θ_pos).ne']
          · congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _)]
            have hexp : q * θ * r₂ = 2 := by
              dsimp [r₂]; field_simp [(mul_pos hq0 hθ_pos).ne']
            rw [hexp, Real.rpow_two, sq_abs]
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
    (one_div_nonneg.mpr hq0.le)
  have hS1_nn : 0 ≤ ∑ i : Fin N, |y i| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hS2_nn : 0 ≤ ∑ i : Fin N, (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.mul_rpow (Real.rpow_nonneg hS1_nn _) (Real.rpow_nonneg hS2_nn _),
    ← Real.rpow_mul hS1_nn, ← Real.rpow_mul hS2_nn] at hpow
  have he1 : (1 / r₁) * (1 / q) = (1 / p) * (1 - θ) := by
    dsimp [r₁]; field_simp [hp0.ne', hq0.ne', h1θ_pos.ne']
  have he2 : (1 / r₂) * (1 / q) = (1 / 2) * θ := by
    dsimp [r₂]; field_simp [hq0.ne', hθ_pos.ne']
  rw [he1, he2, Real.rpow_mul hS1_nn, Real.rpow_mul hS2_nn, ← Real.sqrt_eq_rpow] at hpow
  exact hpow

/-- **Sharp upper bound for `1 < p < q ≤ 2`**: for every `1 < p < q ≤ 2`, there exists `c₂ > 0`
such that for every `[RCLike 𝕜]` and all `1 ≤ m < N`, there exists a submodule `M` of
`lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)` of codimension `≤ m` on which
`‖x‖_q ≤ c₂ * min 1 (N^(1 - 1/p) * m^(-1/2)) ^ ((1/p - 1/q) / (1/p - 1/2)) * ‖x‖_p`. -/
theorem lpFin_upper_lt_two {p q : ℝ} (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        ∃ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
          Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m ∧
          ∀ x ∈ M,
            ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
              c₂ * (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
                ((1 / p - 1 / q) / (1 / p - 1 / 2)) * ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hp0.trans hpq
  have hp2 : p ≤ 2 := hpq.le.trans hq2
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hp1.le.trans hpq.le)
  have hptoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqtoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  obtain ⟨C, hC_pos, hGordon⟩ := gelfandNumber_lpFin_two_real_le hp1 hp2
  set θ := (1 / p - 1 / q) / (1 / p - 1 / 2)
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    have hnum : 0 ≤ 1 / p - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpq.le)
    have hden : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 (hpq.trans_le hq2))
    exact div_nonneg hnum hden.le
  refine ⟨2 * C ^ θ, by positivity, fun 𝕜 _ N m hm hmn ↦ ?_⟩
  obtain ⟨G, hG⟩ := hGordon N m hm hmn
  set R := min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))
  have hR_nn : 0 ≤ R := le_min zero_le_one (by positivity)
  have hreal : ∀ y : Fin N → ℝ, (∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r = 0) →
      ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal q))‖ ≤
        (C ^ θ * R ^ θ) *
          ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
    intro y hy
    rw [lpFin_norm_eq_sum_rpow (by rw [hqtoReal]; exact hq0),
      lpFin_norm_eq_sum_rpow (by rw [hptoReal]; exact hp0), hqtoReal, hptoReal]
    simp only [lp.coe_mk, Real.norm_eq_abs]
    have h2 := hG y hy
    have hSp_nn : 0 ≤ (∑ i : Fin N, |y i| ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    rcases eq_or_lt_of_le hq2 with rfl | hq_lt
    · have hθ1 : θ = 1 := by
        dsimp [θ]
        exact div_self (sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)).ne'
      rw [hθ1, Real.rpow_one, Real.rpow_one]
      have hsq : (∑ i : Fin N, |y i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          √(∑ i : Fin N, (y i) ^ 2) := by
        rw [← Real.sqrt_eq_rpow]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, sq_abs]
      rw [hsq]
      exact h2
    · have hinterp := lpFin_real_holder_interp hp1 hpq hq_lt y
      calc (∑ i : Fin N, |y i| ^ q) ^ (1 / q)
          ≤ ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
              (√(∑ i : Fin N, (y i) ^ 2)) ^ θ := hinterp
        _ ≤ ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
              (C * R * (∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hSp_nn _)
            exact Real.rpow_le_rpow (Real.sqrt_nonneg _) h2 hθ_nn
        _ = (C ^ θ * R ^ θ) * (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by
            rw [Real.mul_rpow (mul_nonneg hC_pos.le hR_nn) hSp_nn,
              Real.mul_rpow hC_pos.le hR_nn]
            by_cases hSp0 : (∑ i : Fin N, |y i| ^ p) ^ (1 / p) = 0
            · have hθ_pos : 0 < θ := by
                dsimp [θ]
                exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq))
                  (sub_pos.mpr (one_div_lt_one_div_of_lt hp0 (hpq.trans hq_lt)))
              rw [hSp0, Real.zero_rpow hθ_pos.ne', mul_zero, mul_zero]
            · have hSp_pos : 0 < (∑ i : Fin N, |y i| ^ p) ^ (1 / p) :=
                lt_of_le_of_ne hSp_nn (Ne.symm hSp0)
              have hcomb : ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
                  ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ =
                  (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by
                rw [← Real.rpow_add hSp_pos, sub_add_cancel, Real.rpow_one]
              calc ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
                    (C ^ θ * R ^ θ * ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ)
                  = (C ^ θ * R ^ θ) * (((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
                      ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ) := by ring
                _ = (C ^ θ * R ^ θ) * (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by rw [hcomb]
  obtain ⟨M, hM_rank, hM_bound⟩ :=
    exists_submodule_of_real_matrix_ker 𝕜 hp_enn hq_enn (by positivity) G hreal
  refine ⟨M, hM_rank, fun x hx ↦ ?_⟩
  have h := hM_bound x hx
  have hrew : 2 * (C ^ θ * R ^ θ) = 2 * C ^ θ * R ^ θ := by ring
  rwa [hrew] at h

end RangeLtTwo

/-! ### 3. Range `1 < p ≤ 2 ≤ q ≤ ∞`: Rademacher (`q = ∞`) and Gaussian (`2 ≤ q < ∞`) -/

section RangeGeTwo

/-- Key algebraic comparison: for `1 < p ≤ 2` and `1 ≤ m < N`, setting `k = N - m`,
`√k * N^(-1/p) ≤ min 1 (N^(1 - 1/p) * m^(-1/2)) * √(1 - m/N)`. -/
private lemma sqrt_k_mul_N_neg_inv_p_le_rhs {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {N m : ℕ} (hm : 1 ≤ m) (hmn : m < N) :
    Real.sqrt (N - m : ℕ) * (N : ℝ) ^ (-(1 / p)) ≤
      min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (1 - (m : ℝ) / N) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
  have hNm_cast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
  have hsqrt_rel : Real.sqrt (N - m : ℕ) = Real.sqrt N * Real.sqrt (1 - (m : ℝ) / N) := by
    rw [hNm_cast, ← Real.sqrt_mul hN_pos.le]
    congr 1; field_simp [hN_pos.ne']
  rw [hsqrt_rel]
  have h1 : Real.sqrt N * Real.sqrt (1 - (m : ℝ) / N) * (N : ℝ) ^ (-(1 / p)) =
      (Real.sqrt N * (N : ℝ) ^ (-(1 / p))) * Real.sqrt (1 - (m : ℝ) / N) := by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine le_min ?_ ?_
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]
    have hexp : (1 / 2 : ℝ) + -(1 / p) ≤ 0 := by
      have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2
      linarith
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_of_lt hmn)
    exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 hexp
  · have hrew : Real.sqrt N * (N : ℝ) ^ (-(1 / p)) =
        (N : ℝ) ^ (1 - 1 / p) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN_pos.le _)
    have hm_lt_N : (m : ℝ) < N := Nat.cast_lt.mpr hmn
    exact Real.rpow_le_rpow_of_nonpos hm_pos hm_lt_N.le (by norm_num)

/-- Easy (low-codimension) regime for `1 < p ≤ 2 ≤ q ≤ ∞`: whenever `N < K * (N - m)` for a fixed
constant `K ≥ 1`, reducing to `q = 2` (or `M = ⊤` when `p = 2`) yields the sharp bound up to
`√K`. -/
private lemma lpFin_upper_ge_two_easy_regime {p : ℝ} {q : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hq2 : 2 ≤ q) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C_easy : ℝ, 0 < C_easy ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N → N < K * (N - m) →
        ∃ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
          Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m ∧
          ∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤
            C_easy * max ((N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p))
              (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (1 - (m : ℝ) / N)) * ‖x‖ := by
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hpenn⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hsqrt_ratio : ∀ (N m : ℕ), m < N → N < K * (N - m) →
      1 ≤ Real.sqrt K * Real.sqrt (1 - (m : ℝ) / N) := by
    intro N m hmn hNK
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
    have hNK_r : (N : ℝ) ≤ (K : ℝ) * ((N : ℝ) - (m : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hNK.le
      rw [Nat.cast_mul, Nat.cast_sub hmn.le] at h
      exact h
    have h1 : 1 ≤ (K : ℝ) * (1 - (m : ℝ) / N) := by
      have hdiv := div_le_div_of_nonneg_right hNK_r hN_pos.le
      have heq : (K : ℝ) * ((N : ℝ) - (m : ℝ)) / (N : ℝ) =
          (K : ℝ) * (1 - (m : ℝ) / N) := by field_simp [hN_pos.ne']
      rw [div_self hN_pos.ne', heq] at hdiv
      exact hdiv
    have hsqrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_one, Real.sqrt_mul hK_pos.le] at hsqrt
    exact hsqrt
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · refine ⟨Real.sqrt K, hsqrtK_pos, fun 𝕜 _ N m hm hmn hNK ↦ ?_⟩
    refine ⟨⊤, by simp, fun x _ ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
    have hmin1 :
        min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / (2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) = 1 := by
      refine min_eq_left ?_
      have heq : (N : ℝ) ^ (1 - 1 / (2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) =
          Real.sqrt ((N : ℝ) / m) := by
        have hhalf : (1 : ℝ) - 1 / (2 : ℝ) = 1 / (2 : ℝ) := by norm_num
        rw [hhalf, ← Real.sqrt_eq_rpow, Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow,
          ← div_eq_mul_inv, ← Real.sqrt_div hN_pos.le]
      rw [heq]
      have hgt : (1 : ℝ) ≤ (N : ℝ) / m := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hmn.le)
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hgt)
    have hnorm : ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤ ‖x‖ := by
      have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have h2_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by rw [h2_eq]; norm_num
      have h2q : ENNReal.ofReal 2 ≤ q := by rw [h2_eq]; exact hq2
      exact lpFin_norm_le_of_le h2_le h2q ⇑x
    have hrhs_ge : 1 ≤ Real.sqrt K *
        max ((N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / 2))
          (min 1 ((N : ℝ) ^ (1 - 1 / (2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (1 - (m : ℝ) / N)) := by
      calc (1 : ℝ) ≤ Real.sqrt K * Real.sqrt (1 - (m : ℝ) / N) := hsqrt_ratio N m hmn hNK
        _ = Real.sqrt K *
              (min 1 ((N : ℝ) ^ (1 - 1 / (2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (1 - (m : ℝ) / N)) := by rw [hmin1, one_mul]
        _ ≤ Real.sqrt K * max _ _ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hsqrtK_pos.le
    exact hnorm.trans (le_mul_of_one_le_left (norm_nonneg x) hrhs_ge)
  · obtain ⟨C₂, hC₂_pos, hlt2⟩ := lpFin_upper_lt_two hp1 hp2_lt le_rfl
    refine ⟨C₂ * Real.sqrt K, by positivity, fun 𝕜 _ N m hm hmn hNK ↦ ?_⟩
    obtain ⟨M, hM_rank, hM_bound⟩ := hlt2 𝕜 N m hm hmn
    refine ⟨M, hM_rank, fun x hx ↦ ?_⟩
    have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hq_le_2 : ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤
        ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal 2))‖ :=
      lpFin_norm_le_of_le (by rw [h2_eq]; norm_num) (by rw [h2_eq]; exact hq2) ⇑x
    have h2_bound := hM_bound x hx
    have hexp1 : (1 / p - 1 / 2) / (1 / p - 1 / 2) = 1 :=
      div_self (sub_pos.mpr (one_div_lt_one_div_of_lt (zero_lt_one.trans hp1) hp2_lt)).ne'
    rw [hexp1, Real.rpow_one] at h2_bound
    set R := min (1 : ℝ) ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)))
    have hR_nn : 0 ≤ R := le_min zero_le_one (by positivity)
    have hcoef : C₂ * R ≤ C₂ * Real.sqrt K *
        max ((N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p))
          (R * Real.sqrt (1 - (m : ℝ) / N)) := by
      calc C₂ * R
          ≤ C₂ * (R * (Real.sqrt K * Real.sqrt (1 - (m : ℝ) / N))) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
            exact le_mul_of_one_le_right hR_nn (hsqrt_ratio N m hmn hNK)
        _ = C₂ * Real.sqrt K * (R * Real.sqrt (1 - (m : ℝ) / N)) := by ring
        _ ≤ C₂ * Real.sqrt K * max _ _ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    exact hq_le_2.trans (h2_bound.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)))

/-- **Sharp upper bound for `1 < p ≤ 2 ≤ q ≤ ∞`**: for every `1 < p ≤ 2` and `2 ≤ q ≤ ∞`, there
exists `c₂ > 0` such that for every `[RCLike 𝕜]` and all `1 ≤ m < N`, there exists a submodule `M`
of `lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)` of codimension `≤ m` on which
`‖x‖_q ≤ c₂ * max (N^(1/q - 1/p)) (min 1 (N^(1 - 1/p) * m^(-1/2)) * √(1 - m/N)) * ‖x‖_p`. -/
theorem lpFin_upper_ge_two {p : ℝ} {q : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        ∃ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
          Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m ∧
          ∀ x ∈ M, ‖(⟨⇑x, Memℓp.all ⇑x⟩ : lp (fun _ : Fin N ↦ 𝕜) q)‖ ≤
            c₂ * max ((N : ℝ) ^ ((if q = ⊤ then 0 else 1 / q.toReal) - 1 / p))
              (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (1 - (m : ℝ) / N)) * ‖x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hptoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hqenn : (1 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hq2
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hpenn⟩
  by_cases hq_top : q = ⊤
  · subst hq_top
    obtain ⟨C_easy, hC_easy_pos, heasy⟩ :=
      lpFin_upper_ge_two_easy_regime (q := ⊤) hp1 hp2 (le_top) 1000 (by norm_num)
    refine ⟨max C_easy 160, lt_of_lt_of_le hC_easy_pos (le_max_left _ _),
      fun 𝕜 _ N m hm hmn ↦ ?_⟩
    by_cases hNK : N < 1000 * (N - m)
    · obtain ⟨M, hM_rank, hM_bound⟩ := heasy 𝕜 N m hm hmn hNK
      refine ⟨M, hM_rank, fun x hx ↦ (hM_bound x hx).trans ?_⟩
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_) (norm_nonneg x)
      exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) (le_max_left _ _)
    · push Not at hNK
      set k := N - m
      have hk1 : 1 ≤ k := by omega
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
      obtain ⟨A, hA⟩ := exists_rademacher_section_l1_linfty hk1 hNK
      let S : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
        { toFun := fun a i ↦ ∑ j : Fin k, A i j * a j
          map_add' := fun a b ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c a ↦ by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }
      have hS_l1 : ∀ a : Fin k → ℝ,
          (1 / 80 : ℝ) * (N : ℝ) * ‖WithLp.toLp 2 a‖ ≤ ∑ i : Fin N, |S a i| := fun a ↦
        (hA (WithLp.toLp 2 a)).2
      have hS_linf : ∀ a : Fin k → ℝ, ∀ i : Fin N,
          |S a i| ≤ Real.sqrt k * ‖WithLp.toLp 2 a‖ := fun a i ↦
        (hA (WithLp.toLp 2 a)).1 i
      have hS_lp : ∀ a : Fin k → ℝ,
          (1 / 80 : ℝ) * (N : ℝ) ^ (1 / p) * ‖WithLp.toLp 2 a‖ ≤
            ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := fun a ↦ by
        rw [lpFin_norm_eq_sum_rpow (by rw [hptoReal]; exact hp0), hptoReal]
        have hh := finset_sum_rpow_le_card_mul_rpow (Finset.univ : Finset (Fin N))
          (fun i _ ↦ abs_nonneg (S a i)) zero_lt_one hp1.le
        simp only [Real.rpow_one, div_one, Finset.card_univ, Fintype.card_fin] at hh
        have h1 := (hS_l1 a).trans hh
        have hNpow_pos : 0 < (N : ℝ) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hN_pos _
        have hsplit : (N : ℝ) = (N : ℝ) ^ (1 - 1 / p) * (N : ℝ) ^ (1 / p) := by
          rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
        have hrew : (1 / 80 : ℝ) * (N : ℝ) * ‖WithLp.toLp 2 a‖ =
            (N : ℝ) ^ (1 - 1 / p) *
              ((1 / 80 : ℝ) * (N : ℝ) ^ (1 / p) * ‖WithLp.toLp 2 a‖) := by
          conv_lhs => rw [hsplit]
          ring
        rw [hrew] at h1
        simpa [Real.norm_eq_abs] using le_of_mul_le_mul_left h1 hNpow_pos
      have hS_inj : Function.Injective S := by
        intro a b hab
        have hdiff : S (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hlow := hS_lp (a - b)
        have h0 : ‖(⟨S (a - b), Memℓp.all (S (a - b))⟩ :
            lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ = 0 := by
          have heq : (⟨S (a - b), Memℓp.all (S (a - b))⟩ :
              lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p)) = 0 := by
            ext i; simp [hdiff]
          rw [heq, norm_zero]
        rw [h0] at hlow
        have hcoef_pos : 0 < (1 / 80 : ℝ) * (N : ℝ) ^ (1 / p) := by positivity
        have hnorm0 : ‖WithLp.toLp 2 (a - b)‖ = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hlow hcoef_pos) (norm_nonneg _)
        have hab0 : a - b = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0)
        exact sub_eq_zero.mp hab0
      obtain ⟨G, hG_ker⟩ := exists_real_matrix_ker_of_injective_section hmn S hS_inj
      set rhs : ℝ := max
        ((N : ℝ) ^ ((if (⊤ : ℝ≥0∞) = ⊤ then (0 : ℝ) else 1 / (⊤ : ℝ≥0∞).toReal) - 1 / p))
        (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (1 - (m : ℝ) / N))
      have hreal : ∀ y : Fin N → ℝ, (∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r = 0) →
          ‖(⟨y, Memℓp.all (p := ⊤) y⟩ : lp (fun _ : Fin N ↦ ℝ) ⊤)‖ ≤
            (80 * rhs) *
              ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
        intro y hy
        obtain ⟨a, rfl⟩ := hG_ker y hy
        have htop_le : ‖(⟨S a, Memℓp.all (p := ⊤) (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) ⊤)‖ ≤
            Real.sqrt k * ‖WithLp.toLp 2 a‖ := by
          rw [lp.norm_eq_ciSup]
          exact Real.iSup_le (fun i ↦ by simpa [Real.norm_eq_abs] using hS_linf a i) (by positivity)
        have ha_le : ‖WithLp.toLp 2 a‖ ≤
            80 * (N : ℝ) ^ (-(1 / p)) *
              ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
          have hNp_pos : 0 < (N : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hN_pos _
          have h1 := (le_div_iff₀'
            (by positivity : (0 : ℝ) < (1 / 80 : ℝ) * (N : ℝ) ^ (1 / p))).mpr (hS_lp a)
          have hinv : (N : ℝ) ^ (-(1 / p)) = ((N : ℝ) ^ (1 / p))⁻¹ := Real.rpow_neg hN_pos.le _
          rw [hinv]
          have h2 :
              ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ /
                ((1 / 80 : ℝ) * (N : ℝ) ^ (1 / p)) =
              80 * ((N : ℝ) ^ (1 / p))⁻¹ *
                ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
            field_simp [hNp_pos.ne']
          linarith
        have hsqrt_le : Real.sqrt k * (N : ℝ) ^ (-(1 / p)) ≤ rhs :=
          (sqrt_k_mul_N_neg_inv_p_le_rhs hp1 hp2 hm hmn).trans (le_max_right _ _)
        calc ‖(⟨S a, Memℓp.all (p := ⊤) (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) ⊤)‖
            ≤ Real.sqrt k * ‖WithLp.toLp 2 a‖ := htop_le
          _ ≤ Real.sqrt k * (80 * (N : ℝ) ^ (-(1 / p)) *
                ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖) :=
              mul_le_mul_of_nonneg_left ha_le (Real.sqrt_nonneg _)
          _ = 80 * (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) *
                ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
              ring
          _ ≤ (80 * rhs) *
                ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (norm_nonneg _)
      have hrhs_nn : 0 ≤ rhs :=
        le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) (le_max_left _ _)
      obtain ⟨M, hM_rank, hM_bound⟩ :=
        exists_submodule_of_real_matrix_ker 𝕜 hpenn le_top (by positivity) G hreal
      refine ⟨M, hM_rank, fun x hx ↦ (hM_bound x hx).trans ?_⟩
      have h160 : 2 * (80 * rhs) = 160 * rhs := by ring
      rw [h160]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_easy 160) hrhs_nn) (norm_nonneg x)
  · -- Finite `2 ≤ q < ∞`
    obtain ⟨K₀, C_hi, hK₀_ge1, hC_hi_pos, hgauss⟩ :=
      exists_gaussian_section_lp_lq hp1 hp2 hq2 hq_top
    obtain ⟨C_easy, hC_easy_pos, heasy⟩ :=
      lpFin_upper_ge_two_easy_regime hp1 hp2 hq2 K₀ hK₀_ge1
    refine ⟨max C_easy (2 * C_hi), lt_of_lt_of_le hC_easy_pos (le_max_left _ _),
      fun 𝕜 _ N m hm hmn ↦ ?_⟩
    by_cases hNK : N < K₀ * (N - m)
    · obtain ⟨M, hM_rank, hM_bound⟩ := heasy 𝕜 N m hm hmn hNK
      refine ⟨M, hM_rank, fun x hx ↦ (hM_bound x hx).trans ?_⟩
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_) (norm_nonneg x)
      exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) (le_max_left _ _)
    · push Not at hNK
      set k := N - m
      have hk1 : 1 ≤ k := by omega
      obtain ⟨S, hS_inj, hS_bound⟩ := hgauss N k hk1 hNK
      obtain ⟨G, hG_ker⟩ := exists_real_matrix_ker_of_injective_section hmn S hS_inj
      set rhs : ℝ := max ((N : ℝ) ^ ((if q = ⊤ then (0 : ℝ) else 1 / q.toReal) - 1 / p))
        (min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (1 - (m : ℝ) / N))
      have hrhs_nn : 0 ≤ rhs :=
        le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) (le_max_left _ _)
      have hmax_le : max ((N : ℝ) ^ (1 / q.toReal - 1 / p))
          (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) ≤ rhs := by
        simp only [rhs, hq_top, ↓reduceIte]
        exact max_le_max le_rfl (sqrt_k_mul_N_neg_inv_p_le_rhs hp1 hp2 hm hmn)
      have hreal : ∀ y : Fin N → ℝ, (∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r = 0) →
          ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖ ≤
            (C_hi * rhs) *
              ‖(⟨y, Memℓp.all y⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
        intro y hy
        obtain ⟨a, rfl⟩ := hG_ker y hy
        exact (hS_bound a).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax_le hC_hi_pos.le) (norm_nonneg _))
      obtain ⟨M, hM_rank, hM_bound⟩ :=
        exists_submodule_of_real_matrix_ker 𝕜 hpenn hqenn (by positivity) G hreal
      refine ⟨M, hM_rank, fun x hx ↦ (hM_bound x hx).trans ?_⟩
      have hrew : 2 * (C_hi * rhs) = (2 * C_hi) * rhs := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_easy (2 * C_hi)) hrhs_nn) (norm_nonneg x)

end RangeGeTwo

end PaperLib.NormedSpace
