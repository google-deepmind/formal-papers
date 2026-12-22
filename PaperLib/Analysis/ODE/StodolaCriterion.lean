/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Matrix
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Stodola's Criterion, Root-Sign Positivity, and Gershgorin Hurwitz Stability

This module develops Stodola's necessary coefficient-positivity and principal-minor sign conditions
for Hurwitz stability of real polynomials and matrices, closed-left-half-plane nonnegativity
variants, elementary positive-real root exclusion, the elementary-symmetric positivity equivalence,
Gershgorin's circle-based Hurwitz stability criteria for complex and real square matrices, and
concrete positive and sharpness witnesses:

1. **Polynomial Stodola criterion and positive-real root exclusion (`Polynomial`)**:
   `Polynomial.IsHurwitzStable.coeff_pos_of_le_natDegree`,
   `Polynomial.IsHurwitzStable.coeff_pos_of_monic`,
   `Polynomial.coeff_nonneg_of_forall_re_nonpos`, `Polynomial.eval_pos_of_nonneg_coeff_of_pos`,
   `Polynomial.eval_pos_of_nonneg_coeff_of_coeff_zero_pos`,
   `Polynomial.eval_pos_of_forall_isRoot_lt`, `Polynomial.eval_pos_of_no_isRoot`, and
   `Polynomial.forall_pos_iff_esymm_pos`.
2. **Matrix Stodola criterion (`Matrix`)**:
   `Matrix.IsHurwitzStable.charpoly_coeff_pos_of_le`,
   `Matrix.IsHurwitzStable.neg_one_pow_mul_principalMinorSum_pos`,
   `Matrix.charpoly_coeff_nonneg_of_spectralAbscissa_nonpos`, and
   `Matrix.neg_one_pow_mul_principalMinorSum_nonneg_of_spectralAbscissa_nonpos`.
3. **Gershgorin Hurwitz stability criteria (`Matrix`)**:
   `Matrix.isComplexHurwitzStable_of_re_diag_add_offDiagRowSum_neg`,
   `Matrix.isComplexHurwitzStable_of_re_diag_add_offDiagColSum_neg`,
   `Matrix.isHurwitzStable_of_diag_add_offDiagRowSum_neg`, and
   `Matrix.isHurwitzStable_of_diag_add_offDiagColSum_neg`.
4. **Positive and sharpness witnesses**:
   `Matrix.stodola_gershgorin_fin_three_witness` and `Polynomial.stodola_not_sufficient_witness`.

## Main declarations

* `Polynomial.IsHurwitzStable.coeff_pos_of_le_natDegree`,
  `Polynomial.IsHurwitzStable.coeff_pos_of_monic`,
  `Polynomial.coeff_nonneg_of_forall_re_nonpos`,
  `Polynomial.eval_pos_of_nonneg_coeff_of_pos`,
  `Polynomial.eval_pos_of_nonneg_coeff_of_coeff_zero_pos`,
  `Polynomial.eval_pos_of_forall_isRoot_lt`,
  `Polynomial.eval_pos_of_no_isRoot`,
  `Polynomial.forall_pos_iff_esymm_pos`.
* `Matrix.IsHurwitzStable.charpoly_coeff_pos_of_le`,
  `Matrix.IsHurwitzStable.neg_one_pow_mul_principalMinorSum_pos`,
  `Matrix.charpoly_coeff_nonneg_of_spectralAbscissa_nonpos`,
  `Matrix.neg_one_pow_mul_principalMinorSum_nonneg_of_spectralAbscissa_nonpos`.
* `Matrix.isComplexHurwitzStable_of_re_diag_add_offDiagRowSum_neg`,
  `Matrix.isComplexHurwitzStable_of_re_diag_add_offDiagColSum_neg`,
  `Matrix.isHurwitzStable_of_diag_add_offDiagRowSum_neg`,
  `Matrix.isHurwitzStable_of_diag_add_offDiagColSum_neg`.
* `Matrix.stodola_gershgorin_fin_three_witness`,
  `Polynomial.stodola_not_sufficient_witness`.

## References

* Michael Thorne, *$\sigma$-Stable Matrices*, arXiv:2012.04601 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open Filter

/-! ### 1. Polynomial Stodola Criterion, Root-Exclusion Positivity, and Symmetric Equivalence -/

namespace Polynomial

section StodolaPolynomial

private lemma exists_linear_or_quad_factor {p : ℝ[X]} (hp0 : p ≠ 0) (hdeg : 1 ≤ p.natDegree) :
    ∃ z : ℂ, aeval z p = 0 ∧
      ((z.im = 0 ∧ ∃ q : ℝ[X], p = (X + C (-z.re)) * q) ∨
        (z.im ≠ 0 ∧ ∃ q : ℝ[X],
          p = (X ^ 2 + C (-2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)) * q)) := by
  let P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hp0
  have hPnat : P.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective Complex.ofReal_injective p
  have hPdeg : 0 < P.degree := by
    rw [degree_eq_natDegree hP0, hPnat]
    exact_mod_cast hdeg
  obtain ⟨z, hz⟩ := Complex.exists_root hPdeg
  have hzp : aeval z p = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map]
  refine ⟨z, hzp, ?_⟩
  by_cases hzim : z.im = 0
  · left
    refine ⟨hzim, ?_⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
    have hre : p.IsRoot z.re := by
      rw [IsRoot.def, ← Complex.ofReal_eq_zero]
      have h1 : aeval (z.re : ℂ) p = ((p.eval z.re : ℝ) : ℂ) := by
        rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
          aeval_def, Algebra.algebraMap_self, eval₂_id]
      have hz' : aeval (z.re : ℂ) p = 0 := by rwa [← hz_eq]
      rw [← h1, hz']
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hre
    exact ⟨q, by simpa [sub_eq_add_neg] using hq⟩
  · right
    refine ⟨hzim, ?_⟩
    let Q : ℝ[X] := X ^ 2 + C (-2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
    have hQ_monic : Q.Monic := by
      dsimp only [Q]
      monicity!
    let q : ℝ[X] := p /ₘ Q
    let r : ℝ[X] := p %ₘ Q
    have hdiv : r + Q * q = p := modByMonic_add_div p Q
    have hr_deg : r.degree < Q.degree := degree_modByMonic_lt p hQ_monic
    have hQ_deg : Q.degree = (2 : WithBot ℕ) := by
      rw [degree_eq_natDegree hQ_monic.ne_zero]
      have hnat : Q.natDegree = 2 := by
        dsimp only [Q]
        compute_degree!
      rw [hnat]
      rfl
    have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · have hlt : r.degree < ((k + 2 : ℕ) : WithBot ℕ) := by
          rw [hQ_deg] at hr_deg
          exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr (Nat.le_add_left 2 k))
        rw [coeff_eq_zero_of_degree_lt hlt]
        simp
    have hQz : aeval z Q = 0 := by
      simp only [Q, map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      push_cast
      apply Complex.ext <;> simp [sq] <;> ring
    have hrz : aeval z r = 0 := by
      have hap := congrArg (aeval z) hdiv
      rw [map_add, map_mul, hQz, zero_mul, add_zero] at hap
      exact hap.trans hzp
    rw [hr_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X, Complex.coe_algebraMap] at hrz
    have hc1 : r.coeff 1 = 0 := by
      have him := congrArg Complex.im hrz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right hzim
    have hc0 : r.coeff 0 = 0 := by
      rw [hc1, Complex.ofReal_zero, zero_mul, zero_add] at hrz
      exact Complex.ofReal_eq_zero.mp hrz
    have hr0 : r = 0 := by
      rw [hr_eq, hc1, hc0, map_zero, zero_mul, add_zero]
    rw [hr0, zero_add] at hdiv
    exact ⟨q, hdiv.symm⟩

private lemma coeff_pos_of_le_natDegree_mul {f g : ℝ[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : ∀ k ≤ f.natDegree, 0 < f.coeff k) (hg : ∀ k ≤ g.natDegree, 0 < g.coeff k)
    {k : ℕ} (hk : k ≤ (f * g).natDegree) : 0 < (f * g).coeff k := by
  have hf_nn : ∀ i : ℕ, 0 ≤ f.coeff i := fun i ↦ by
    by_cases hi : i ≤ f.natDegree
    · exact (hf i hi).le
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
  have hg_nn : ∀ j : ℕ, 0 ≤ g.coeff j := fun j ↦ by
    by_cases hj : j ≤ g.natDegree
    · exact (hg j hj).le
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
  rw [natDegree_mul hf0 hg0] at hk
  let i : ℕ := min k f.natDegree
  let j : ℕ := k - i
  have hi : i ≤ f.natDegree := min_le_right k f.natDegree
  have hj : j ≤ g.natDegree := by dsimp [i, j]; omega
  have hij : (i, j) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    dsimp [i, j]
    omega
  rw [coeff_mul]
  refine lt_of_lt_of_le (mul_pos (hf i hi) (hg j hj)) ?_
  exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hf_nn x.1) (hg_nn x.2)) hij

/-- **Stodola's necessary criterion for real Hurwitz-stable polynomials**: if `p : ℝ[X]` is
Hurwitz stable with strictly positive leading coefficient, then every coefficient `p.coeff k` for
`k ≤ p.natDegree` is strictly positive. -/
theorem IsHurwitzStable.coeff_pos_of_le_natDegree {p : ℝ[X]}
    (hp : PaperLib.Polynomial.IsHurwitzStable p)
    (hlead : 0 < p.leadingCoeff) {k : ℕ} (hk : k ≤ p.natDegree) : 0 < p.coeff k := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p k with
  | ind n ih =>
    by_cases hdeg0 : p.natDegree = 0
    · have hk0 : k = 0 := by omega
      subst hk0
      rwa [← coeff_natDegree, hdeg0] at hlead
    · obtain ⟨z, hzp, hfac⟩ := exists_linear_or_quad_factor hp.ne_zero (Nat.pos_of_ne_zero hdeg0)
      have hzre : z.re < 0 := hp.re_neg_of_aeval_eq_zero hzp
      rcases hfac with ⟨_, q, hq⟩ | ⟨hzim, q, hq⟩
      · let F : ℝ[X] := X + C (-z.re)
        have hF_monic : F.Monic := monic_X_add_C (-z.re)
        have hF_deg : F.natDegree = 1 := by
          dsimp [F]
          compute_degree!
        have hq0 : q ≠ 0 := fun hq0 ↦ hp.ne_zero (by rw [hq, hq0, mul_zero])
        have hq_lead : 0 < q.leadingCoeff := by
          have hmul := congrArg Polynomial.leadingCoeff hq
          rw [leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hmul
          exact hmul ▸ hlead
        have hq_deg : q.natDegree < n := by
          have hmul := congrArg Polynomial.natDegree hq
          rw [natDegree_mul hF_monic.ne_zero hq0, hF_deg, hn] at hmul
          omega
        have hq_stab : PaperLib.Polynomial.IsHurwitzStable q := ⟨hq0, fun w hw ↦
          hp.re_neg_of_aeval_eq_zero (by rw [hq, map_mul, hw, mul_zero])⟩
        have hF_pos : ∀ j ≤ F.natDegree, 0 < F.coeff j := fun j hj ↦ by
          rw [hF_deg] at hj
          interval_cases j
          · simp [F, neg_pos.mpr hzre]
          · simp [F]
        have hq_pos : ∀ j ≤ q.natDegree, 0 < q.coeff j := fun j hj ↦
          ih q.natDegree hq_deg hq_stab hq_lead hj rfl
        rw [hq] at hk ⊢
        exact coeff_pos_of_le_natDegree_mul hF_monic.ne_zero hq0 hF_pos hq_pos hk
      · let F : ℝ[X] := X ^ 2 + C (-2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
        have hF_monic : F.Monic := by
          dsimp only [F]
          monicity!
        have hF_deg : F.natDegree = 2 := by
          dsimp only [F]
          compute_degree!
        have hq0 : q ≠ 0 := fun hq0 ↦ hp.ne_zero (by rw [hq, hq0, mul_zero])
        have hq_lead : 0 < q.leadingCoeff := by
          have hmul := congrArg Polynomial.leadingCoeff hq
          rw [leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hmul
          exact hmul ▸ hlead
        have hq_deg : q.natDegree < n := by
          have hmul := congrArg Polynomial.natDegree hq
          rw [natDegree_mul hF_monic.ne_zero hq0, hF_deg, hn] at hmul
          omega
        have hq_stab : PaperLib.Polynomial.IsHurwitzStable q := ⟨hq0, fun w hw ↦
          hp.re_neg_of_aeval_eq_zero (by rw [hq, map_mul, hw, mul_zero])⟩
        have hF_pos : ∀ j ≤ F.natDegree, 0 < F.coeff j := fun j hj ↦ by
          rw [hF_deg] at hj
          interval_cases j
          · simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
            exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero hzim)
          · simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
            linarith
          · simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
        have hq_pos : ∀ j ≤ q.natDegree, 0 < q.coeff j := fun j hj ↦
          ih q.natDegree hq_deg hq_stab hq_lead hj rfl
        rw [hq] at hk ⊢
        exact coeff_pos_of_le_natDegree_mul hF_monic.ne_zero hq0 hF_pos hq_pos hk

/-- **Monic polynomial Stodola criterion**: every monic Hurwitz-stable polynomial `p : ℝ[X]` has
strictly positive coefficients `0 < p.coeff k` for all `k ≤ p.natDegree`. -/
theorem IsHurwitzStable.coeff_pos_of_monic {p : ℝ[X]}
    (hp : PaperLib.Polynomial.IsHurwitzStable p) (hmon : p.Monic)
    {k : ℕ} (hk : k ≤ p.natDegree) : 0 < p.coeff k :=
  IsHurwitzStable.coeff_pos_of_le_natDegree hp
    (by rw [hmon.leadingCoeff]; exact zero_lt_one) hk

/-- **Closed-left-half-plane Stodola nonnegativity criterion**: if `p : ℝ[X]` is nonzero with
strictly positive leading coefficient and every complex root `z` satisfies `z.re ≤ 0`, then
`0 ≤ p.coeff k` for every `k : ℕ`. -/
theorem coeff_nonneg_of_forall_re_nonpos {p : ℝ[X]} (hp0 : p ≠ 0) (hlead : 0 < p.leadingCoeff)
    (hre : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0) (k : ℕ) : 0 ≤ p.coeff k := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p k with
  | ind n ih =>
    by_cases hdeg0 : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hdeg0, coeff_C]
      split_ifs with hk0
      · subst hk0
        rw [← coeff_natDegree, hdeg0] at hlead
        exact hlead.le
      · exact le_rfl
    · obtain ⟨z, hzp, hfac⟩ := exists_linear_or_quad_factor hp0 (Nat.pos_of_ne_zero hdeg0)
      have hzre : z.re ≤ 0 := hre z hzp
      rcases hfac with ⟨_, q, hq⟩ | ⟨_, q, hq⟩
      · let F : ℝ[X] := X + C (-z.re)
        have hF_monic : F.Monic := monic_X_add_C (-z.re)
        have hF_deg : F.natDegree = 1 := by
          dsimp [F]
          compute_degree!
        have hq0 : q ≠ 0 := fun hq0 ↦ hp0 (by rw [hq, hq0, mul_zero])
        have hq_lead : 0 < q.leadingCoeff := by
          have hmul := congrArg Polynomial.leadingCoeff hq
          rw [leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hmul
          exact hmul ▸ hlead
        have hq_deg : q.natDegree < n := by
          have hmul := congrArg Polynomial.natDegree hq
          rw [natDegree_mul hF_monic.ne_zero hq0, hF_deg, hn] at hmul
          omega
        have hq_re : ∀ w : ℂ, aeval w q = 0 → w.re ≤ 0 := fun w hw ↦
          hre w (by rw [hq, map_mul, hw, mul_zero])
        have hF_nn : ∀ j : ℕ, 0 ≤ F.coeff j := fun j ↦ by
          rcases j with _ | _ | j
          · simp [F, neg_nonneg.mpr hzre]
          · simp [F]
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [hF_deg]; omega)]
        rw [hq]
        exact coeff_mul_nonneg hF_nn (fun j ↦ ih q.natDegree hq_deg hq0 hq_lead hq_re j rfl) k
      · let F : ℝ[X] := X ^ 2 + C (-2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
        have hF_monic : F.Monic := by
          dsimp only [F]
          monicity!
        have hF_deg : F.natDegree = 2 := by
          dsimp only [F]
          compute_degree!
        have hq0 : q ≠ 0 := fun hq0 ↦ hp0 (by rw [hq, hq0, mul_zero])
        have hq_lead : 0 < q.leadingCoeff := by
          have hmul := congrArg Polynomial.leadingCoeff hq
          rw [leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hmul
          exact hmul ▸ hlead
        have hq_deg : q.natDegree < n := by
          have hmul := congrArg Polynomial.natDegree hq
          rw [natDegree_mul hF_monic.ne_zero hq0, hF_deg, hn] at hmul
          omega
        have hq_re : ∀ w : ℂ, aeval w q = 0 → w.re ≤ 0 := fun w hw ↦
          hre w (by rw [hq, map_mul, hw, mul_zero])
        have hF_nn : ∀ j : ℕ, 0 ≤ F.coeff j := fun j ↦ by
          rcases j with _ | _ | _ | j
          · simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
            positivity
          · simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
            linarith
          · simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [hF_deg]; omega)]
        rw [hq]
        exact coeff_mul_nonneg hF_nn (fun j ↦ ih q.natDegree hq_deg hq0 hq_lead hq_re j rfl) k

/-- A nonzero real polynomial with nonnegative coefficients evaluates strictly positively at every
`x > 0`. -/
theorem eval_pos_of_nonneg_coeff_of_pos {p : ℝ[X]} (hp0 : p ≠ 0) (hnn : ∀ k, 0 ≤ p.coeff k)
    {x : ℝ} (hx : 0 < x) : 0 < p.eval x :=
  eval_pos_of_coeff_nonneg hp0 hnn hx

/-- A real polynomial with nonnegative coefficients and strictly positive constant term
`0 < p.coeff 0` evaluates strictly positively at every `x ≥ 0`. -/
theorem eval_pos_of_nonneg_coeff_of_coeff_zero_pos {p : ℝ[X]} (hnn : ∀ k, 0 ≤ p.coeff k)
    (h0 : 0 < p.coeff 0) {x : ℝ} (hx : 0 ≤ x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  have hmem : 0 ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hnn i) (pow_nonneg hx i)) hmem
  simp only [pow_zero, mul_one] at hle
  exact lt_of_lt_of_le h0 hle

/-- If `p : ℝ[X]` is nonzero with `0 < p.leadingCoeff` and every real root of `p` is strictly
below `x₀`, then `0 < p.eval x` for every `x ≥ x₀`. -/
theorem eval_pos_of_forall_isRoot_lt {p : ℝ[X]} (hp0 : p ≠ 0) (hlead : 0 < p.leadingCoeff)
    {x₀ : ℝ} (hroots : ∀ r : ℝ, p.IsRoot r → r < x₀) {x : ℝ} (hx : x₀ ≤ x) : 0 < p.eval x := by
  by_cases hdeg : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
    rwa [← coeff_natDegree, hdeg] at hlead
  · have hdeg_pos : 0 < p.degree := by
      rw [degree_eq_natDegree hp0]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    by_contra hle
    push Not at hle
    obtain ⟨z, hz⟩ := Filter.Eventually.exists_forall_of_atTop <|
      (p.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlead.le).eventually_gt_atTop 0
    let w : ℝ := max x z
    have hxw : x ≤ w := le_max_left x z
    have hw : 0 < p.eval w := hz w (le_max_right x z)
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hxw p.continuous.continuousOn
      ⟨hle, hw.le⟩
    exact absurd (lt_of_lt_of_le (hroots r hr_eq) hx) (not_lt.mpr hr_mem.1)

/-- If `p : ℝ[X]` is nonzero with `0 < p.leadingCoeff` and has no real roots, then `0 < p.eval x`
for every `x : ℝ`. -/
theorem eval_pos_of_no_isRoot {p : ℝ[X]} (hp0 : p ≠ 0) (hlead : 0 < p.leadingCoeff)
    (hroots : ∀ r : ℝ, ¬ p.IsRoot r) (x : ℝ) : 0 < p.eval x :=
  eval_pos_of_forall_isRoot_lt hp0 hlead (x₀ := x) (fun r hr ↦ absurd hr (hroots r)) le_rfl

/-- **Elementary symmetric positivity equivalence**: a real family `f : ι → ℝ` on a finite type
`ι` is everywhere strictly positive if and only if all of its elementary symmetric sums of orders
`1 ≤ k ≤ Fintype.card ι` are strictly positive. -/
theorem forall_pos_iff_esymm_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∀ i : ι, 0 < f i) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
        0 < ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, f i := by
  constructor
  · intro hf k _ hk
    have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
      exact Nat.choose_pos hk
    exact Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun i _ ↦ hf i) hne
  · intro hesymm i
    let p : ℝ[X] := ∏ j : ι, (X + C (f j))
    have hp_deg : p.natDegree = Fintype.card ι := by
      have hmon : ∀ j ∈ (Finset.univ : Finset ι), (X + C (f j) : ℝ[X]).Monic :=
        fun j _ ↦ monic_X_add_C (f j)
      rw [natDegree_prod_of_monic _ _ hmon]
      simp
    have hp_nn : ∀ j : ℕ, 0 ≤ p.coeff j := fun j ↦ by
      by_cases hj : j ≤ Fintype.card ι
      · have hcoeff := Finset.prod_X_add_C_coeff Finset.univ f (k := j) (by simpa using hj)
        simp only [Finset.card_univ] at hcoeff
        change p.coeff j = _ at hcoeff
        rw [hcoeff]
        rcases eq_or_lt_of_le hj with rfl | hj_lt
        · simp
        · exact (hesymm (Fintype.card ι - j) (by omega) (Nat.sub_le _ _)).le
      · rw [coeff_eq_zero_of_natDegree_lt (hp_deg ▸ not_le.mp hj)]
    have hp0_pos : 0 < p.coeff 0 := by
      have hcoeff := Finset.prod_X_add_C_coeff Finset.univ f (k := 0) (Nat.zero_le _)
      simp only [Finset.card_univ, Nat.sub_zero] at hcoeff
      change p.coeff 0 = _ at hcoeff
      rw [hcoeff]
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard_pos
      · simp [hcard0]
      · exact hesymm (Fintype.card ι) hcard_pos le_rfl
    have hev_zero : p.eval (-f i) = 0 := by
      dsimp only [p]
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    by_contra hle
    push Not at hle
    have hev_pos := eval_pos_of_nonneg_coeff_of_coeff_zero_pos hp_nn hp0_pos (neg_nonneg.mpr hle)
    linarith

end StodolaPolynomial

end Polynomial

/-! ### 2. Matrix Stodola Criterion and Gershgorin Hurwitz Stability -/

namespace Matrix

section StodolaMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matrix Stodola coefficient positivity**: every Hurwitz-stable real matrix `M : Matrix ι ι ℝ`
has strictly positive characteristic-polynomial coefficients `0 < M.charpoly.coeff k` for all
`k ≤ Fintype.card ι`. -/
theorem IsHurwitzStable.charpoly_coeff_pos_of_le {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    {k : ℕ} (hk : k ≤ Fintype.card ι) : 0 < M.charpoly.coeff k := by
  have hp_stab : PaperLib.Polynomial.IsHurwitzStable M.charpoly :=
    ⟨M.charpoly_monic.ne_zero, fun z hz ↦ (isHurwitzStable_iff.mp hM) z hz⟩
  exact Polynomial.IsHurwitzStable.coeff_pos_of_monic hp_stab M.charpoly_monic
    (by rwa [Matrix.charpoly_natDegree_eq_dim])

/-- **Matrix Stodola principal-minor sign rule**: every Hurwitz-stable real matrix
`M : Matrix ι ι ℝ` satisfies `0 < (-1 : ℝ) ^ k * M.principalMinorSum k` for all
`k ≤ Fintype.card ι`. -/
theorem IsHurwitzStable.neg_one_pow_mul_principalMinorSum_pos {M : Matrix ι ι ℝ}
    (hM : M.IsHurwitzStable) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    0 < (-1 : ℝ) ^ k * M.principalMinorSum k := by
  rw [← M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum hk]
  exact hM.charpoly_coeff_pos_of_le (Nat.sub_le (Fintype.card ι) k)

/-- **Closed-left-half-plane matrix Stodola nonnegativity (characteristic coefficients)**: if
`[Nonempty ι]` and `M.spectralAbscissa ≤ 0`, then `0 ≤ M.charpoly.coeff k` for all `k : ℕ`. -/
theorem charpoly_coeff_nonneg_of_spectralAbscissa_nonpos [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.spectralAbscissa ≤ 0) (k : ℕ) : 0 ≤ M.charpoly.coeff k := by
  refine Polynomial.coeff_nonneg_of_forall_re_nonpos M.charpoly_monic.ne_zero
    (by rw [M.charpoly_monic.leadingCoeff]; exact zero_lt_one) (fun z hz ↦ ?_) k
  have hmem : z ∈ spectrum ℂ M.toComplex := (mem_spectrum_toComplex_iff_aeval_eq_zero M z).mpr hz
  exact ((spectralAbscissa_le_iff_forall_re_le M 0).mp hM) z hmem

/-- **Closed-left-half-plane matrix Stodola nonnegativity (principal minor sums)**: if
`[Nonempty ι]` and `M.spectralAbscissa ≤ 0`, then `0 ≤ (-1 : ℝ) ^ k * M.principalMinorSum k`
for all `k ≤ Fintype.card ι`. -/
theorem neg_one_pow_mul_principalMinorSum_nonneg_of_spectralAbscissa_nonpos [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.spectralAbscissa ≤ 0) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    0 ≤ (-1 : ℝ) ^ k * M.principalMinorSum k := by
  rw [← M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum hk]
  exact charpoly_coeff_nonneg_of_spectralAbscissa_nonpos hM (Fintype.card ι - k)

end StodolaMatrix

section GershgorinHurwitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gershgorin Hurwitz stability criterion for complex matrices (row-sum form)**: if
`(M i i).re + M.offDiagRowSum i < 0` for every row index `i : ι`, then `M` is complex Hurwitz
stable. -/
theorem isComplexHurwitzStable_of_re_diag_add_offDiagRowSum_neg {M : Matrix ι ι ℂ}
    (hdom : ∀ i : ι, (M i i).re + M.offDiagRowSum i < 0) : M.IsComplexHurwitzStable := by
  rw [isComplexHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have heig : Module.End.HasEigenvalue (Matrix.mulVecLin M) z :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨by simpa [Matrix.mulVecLin_apply] using hmv, hv⟩)
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Complex.dist_eq, ← M.offDiagRowSum_def i] at hi
  have hre : z.re - (M i i).re ≤ M.offDiagRowSum i := by
    have hsub : z.re - (M i i).re = (z - M i i).re := by simp
    rw [hsub]
    exact (RCLike.re_le_norm (K := ℂ) (z - M i i)).trans hi
  linarith [hdom i]

/-- **Gershgorin Hurwitz stability criterion for complex matrices (column-sum form)**: if
`(M j j).re + M.offDiagColSum j < 0` for every column index `j : ι`, then `M` is complex Hurwitz
stable. -/
theorem isComplexHurwitzStable_of_re_diag_add_offDiagColSum_neg {M : Matrix ι ι ℂ}
    (hdom : ∀ j : ι, (M j j).re + M.offDiagColSum j < 0) : M.IsComplexHurwitzStable := by
  rw [← isComplexHurwitzStable_transpose_iff]
  refine isComplexHurwitzStable_of_re_diag_add_offDiagRowSum_neg fun j ↦ ?_
  simpa [Matrix.transpose_apply, Matrix.offDiagRowSum_transpose] using hdom j

/-- **Gershgorin Hurwitz stability criterion for real matrices (row-sum form)**: if
`M i i + M.offDiagRowSum i < 0` for every row index `i : ι`, then `M` is Hurwitz stable. -/
theorem isHurwitzStable_of_diag_add_offDiagRowSum_neg {M : Matrix ι ι ℝ}
    (hdom : ∀ i : ι, M i i + M.offDiagRowSum i < 0) : M.IsHurwitzStable := by
  rw [← isComplexHurwitzStable_map_real_iff]
  refine isComplexHurwitzStable_of_re_diag_add_offDiagRowSum_neg fun i ↦ ?_
  have hsum : (M.map (algebraMap ℝ ℂ)).offDiagRowSum i = M.offDiagRowSum i := by
    simp [offDiagRowSum_def, Matrix.map_apply]
  rw [hsum, Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_re]
  exact hdom i

/-- **Gershgorin Hurwitz stability criterion for real matrices (column-sum form)**: if
`M j j + M.offDiagColSum j < 0` for every column index `j : ι`, then `M` is Hurwitz stable. -/
theorem isHurwitzStable_of_diag_add_offDiagColSum_neg {M : Matrix ι ι ℝ}
    (hdom : ∀ j : ι, M j j + M.offDiagColSum j < 0) : M.IsHurwitzStable := by
  rw [← isComplexHurwitzStable_map_real_iff]
  refine isComplexHurwitzStable_of_re_diag_add_offDiagColSum_neg fun j ↦ ?_
  have hsum : (M.map (algebraMap ℝ ℂ)).offDiagColSum j = M.offDiagColSum j := by
    simp [offDiagColSum_def, Matrix.map_apply]
  rw [hsum, Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_re]
  exact hdom j

end GershgorinHurwitz

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section MatrixWitness

/-- Positive coupled `3 × 3` Gershgorin–Stodola witness: the symmetric coupled matrix
`[[-4, 1, 1], [1, -5, 1], [1, 1, -6]]` is Hurwitz stable by Gershgorin's criterion and satisfies
`0 < (-1 : ℝ) ^ k * M.principalMinorSum k` for every `k ≤ 3`. -/
theorem stodola_gershgorin_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(-4 : ℝ), 1, 1], ![1, -5, 1], ![1, 1, -6]]
    M.IsHurwitzStable ∧ ∀ k : ℕ, k ≤ 3 → 0 < (-1 : ℝ) ^ k * M.principalMinorSum k := by
  intro M
  have hdom : ∀ i : Fin 3, M i i + M.offDiagRowSum i < 0 := fun i ↦ by
    rw [M.offDiagRowSum_def i, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;>
      simp [M] <;>
      norm_num
  have hstab : M.IsHurwitzStable := isHurwitzStable_of_diag_add_offDiagRowSum_neg hdom
  exact ⟨hstab, fun k hk ↦ hstab.neg_one_pow_mul_principalMinorSum_pos (by simpa using hk)⟩

end MatrixWitness

end Matrix

namespace Polynomial

section PolynomialWitness

/-- Sharpness witness: `X ^ 3 + X ^ 2 + X + C 2 : ℝ[X]` has strictly positive coefficients of all
degrees `0..3`, yet is not Hurwitz stable (showing that Stodola's coefficient-positivity condition
is necessary but not sufficient for Hurwitz stability). -/
theorem stodola_not_sufficient_witness :
    let p : ℝ[X] := X ^ 3 + X ^ 2 + X + C 2
    (∀ k : ℕ, k ≤ 3 → 0 < p.coeff k) ∧ ¬ PaperLib.Polynomial.IsHurwitzStable p := by
  intro p
  have hp : p = X ^ 3 + C (1 : ℝ) * X ^ 2 + C (1 : ℝ) * X + C (2 : ℝ) := by
    simp [p]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · interval_cases k <;> simp [p, coeff_X]
  · rw [hp, isHurwitzStable_cubic_iff]
    norm_num

end PolynomialWitness

end Polynomial
