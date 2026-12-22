module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Uniform Algebraic Jackson Approximation Rates on $C^{m,\alpha}([-1, 1])$

This module establishes the uniform algebraic Jackson best-approximation rate
`E_n(f) ≤ C κ / n^{m + α}` for functions `f ∈ C^m([-1, 1])` whose `m`-th within-interval
derivative satisfies an `α`-Hölder condition (`α > 0`), together with the resulting
`O(κ (1 + log n) / n^{m + α})` Clenshaw–Curtis interpolation rate via the Chebyshev–Lobatto
Lebesgue constant bound.

## Main declarations

* `Polynomial.Chebyshev.exists_bestUniformError_le_of_iteratedDeriv_holder`
* `Polynomial.Chebyshev.exists_norm_sub_clenshawCurtisProjector_le_of_holder`

## References

* Daniele Avitabile, *Projection methods for Neural Field equations*, arXiv:2112.03244 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

private noncomputable def cosPullbackCoeff : ℕ → ℕ → ℝ → ℝ
  | 0, 0 => fun _ ↦ 1
  | 0, _ + 1 => fun _ ↦ 0
  | r + 1, 0 => deriv (cosPullbackCoeff r 0)
  | r + 1, j + 1 =>
    fun θ ↦ deriv (cosPullbackCoeff r (j + 1)) θ - Real.sin θ * cosPullbackCoeff r j θ

private lemma cosPullbackCoeff_eq_zero_of_gt {r j : ℕ} (h : r < j) :
    cosPullbackCoeff r j = fun _ ↦ 0 := by
  induction r generalizing j with
  | zero => cases j with | zero => omega | succ j => rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      ext θ; simp [cosPullbackCoeff, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]

private lemma contDiff_cosPullbackCoeff (r j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cosPullbackCoeff r j) := by
  induction r generalizing j with
  | zero => cases j <;> simp only [cosPullbackCoeff] <;> exact contDiff_const
  | succ r ih =>
    cases j with
    | zero => simpa only [cosPullbackCoeff] using (contDiff_infty_iff_deriv.mp (ih 0)).2
    | succ j =>
      simp only [cosPullbackCoeff]
      exact (contDiff_infty_iff_deriv.mp (ih (j + 1))).2.sub (Real.contDiff_sin.mul (ih j))

private lemma periodic_cosPullbackCoeff (r j : ℕ) :
    Function.Periodic (cosPullbackCoeff r j) (2 * Real.pi) := by
  induction r generalizing j with
  | zero => cases j <;> intro θ <;> simp [cosPullbackCoeff]
  | succ r ih =>
    cases j with
    | zero => exact (ih 0).deriv
    | succ j => intro θ; simp only [cosPullbackCoeff, (ih (j + 1)).deriv θ, Real.sin_periodic θ,
        ih j θ]

private lemma exists_bound_cosPullbackCoeff (r j : ℕ) :
    ∃ B > (0 : ℝ), (∀ θ, |cosPullbackCoeff r j θ| ≤ B) ∧
      ∀ θ φ, |cosPullbackCoeff r j θ - cosPullbackCoeff r j φ| ≤ B * |θ - φ| := by
  have hcd := contDiff_cosPullbackCoeff r j
  have hper := periodic_cosPullbackCoeff r j
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 (2 * Real.pi)) hcd.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 (2 * Real.pi)) (hcd.continuous_deriv (by simp)).continuousOn
  set B : ℝ := max 1 (max M₀ M₁)
  have hper_bd : ∀ {u : ℝ → ℝ}, Function.Periodic u (2 * Real.pi) →
      (∀ z ∈ Set.Icc 0 (2 * Real.pi), ‖u z‖ ≤ B) → ∀ θ, ‖u θ‖ ≤ B := by
    intro u hpu huB θ
    have hp : 0 < 2 * Real.pi := by positivity
    set z := θ - ((Int.floor (θ / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi)
    have hz : z ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by linarith [(le_div_iff₀ hp).mp (Int.floor_le (θ / (2 * Real.pi)))],
        by linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩
    have heq : u θ = u z := by
      have := hpu.int_mul (Int.floor (θ / (2 * Real.pi))) z
      dsimp only [z] at this ⊢; rw [← this]; ring_nf
    rw [heq]; exact huB z hz
  have hbd₀ : ∀ θ, |cosPullbackCoeff r j θ| ≤ B := fun θ ↦ by
    rw [← Real.norm_eq_abs]
    exact hper_bd hper
      (fun z hz ↦ (hM₀ z hz).trans ((le_max_left M₀ M₁).trans (le_max_right 1 _))) θ
  have hbd₁ : ∀ θ, ‖deriv (cosPullbackCoeff r j) θ‖ ≤ B :=
    hper_bd hper.deriv
      (fun z hz ↦ (hM₁ z hz).trans ((le_max_right M₀ M₁).trans (le_max_right 1 _)))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hbd₀, fun θ φ ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hcd.differentiable (by simp) x) (fun x _ ↦ hbd₁ x) (mem_univ φ) (mem_univ θ)

private lemma contDiff_and_iteratedDeriv_comp_cos {h : ℝ → ℝ} {m : ℕ}
    (hh : ContDiffOn ℝ m h (Set.Icc (-1) 1)) :
    ∀ r ≤ m, ContDiff ℝ r (fun θ ↦ h (Real.cos θ)) ∧
      ∀ θ : ℝ, iteratedDeriv r (fun s ↦ h (Real.cos s)) θ =
        ∑ j ∈ Finset.range (r + 1),
          iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) * cosPullbackCoeff r j θ := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hcomp_d : ∀ {j}, j < m → ∀ θ,
      HasDerivAt (fun s ↦ iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos s))
        (iteratedDerivWithin (j + 1) h (Set.Icc (-1) 1) (Real.cos θ) * (-Real.sin θ)) θ :=
    fun {j} hjm θ ↦ by
      have hdiff : DifferentiableOn ℝ (iteratedDerivWithin j h (Set.Icc (-1) 1))
          (Set.Icc (-1) 1) :=
        hh.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hjm) hu
      have hdw : HasDerivWithinAt (iteratedDerivWithin j h (Set.Icc (-1) 1))
          (iteratedDerivWithin (j + 1) h (Set.Icc (-1) 1) (Real.cos θ))
          (Set.Icc (-1) 1) (Real.cos θ) := by
        rw [iteratedDerivWithin_succ]
        exact (hdiff (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).hasDerivWithinAt
      exact hdw.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
        (Eventually.of_forall fun s ↦ ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩)
  intro r hrm
  induction r with
  | zero =>
    exact ⟨contDiff_zero.mpr (hh.continuousOn.comp_continuous Real.continuous_cos
      fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩), fun θ ↦ by simp [cosPullbackCoeff]⟩
  | succ r ih =>
    obtain ⟨hcdr, hform⟩ := ih (Nat.le_of_succ_le hrm)
    have hhasDeriv : ∀ θ : ℝ, HasDerivAt (iteratedDeriv r (fun s ↦ h (Real.cos s)))
        (∑ j ∈ Finset.range (r + 2),
          iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) *
            cosPullbackCoeff (r + 1) j θ) θ := fun θ ↦ by
      have hterm : ∀ j ∈ Finset.range (r + 1), HasDerivAt
          (fun s ↦ iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos s) * cosPullbackCoeff r j s)
          ((iteratedDerivWithin (j + 1) h (Set.Icc (-1) 1) (Real.cos θ) * (-Real.sin θ)) *
              cosPullbackCoeff r j θ +
            iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) *
              deriv (cosPullbackCoeff r j) θ) θ := fun j hj ↦
        (hcomp_d (lt_of_lt_of_le (Finset.mem_range.mp hj) hrm) θ).mul
          (((contDiff_cosPullbackCoeff r j).differentiable (by simp) θ).hasDerivAt)
      refine ((HasDerivAt.fun_sum hterm).congr_of_eventuallyEq
        (Eventually.of_forall hform)).congr_deriv ?_
      have hrhs : ∑ j ∈ Finset.range (r + 2),
          iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) *
            cosPullbackCoeff (r + 1) j θ =
          (∑ j ∈ Finset.range (r + 1),
            iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) *
              deriv (cosPullbackCoeff r j) θ) +
          ∑ j ∈ Finset.range (r + 1),
            ((iteratedDerivWithin (j + 1) h (Set.Icc (-1) 1) (Real.cos θ) * (-Real.sin θ)) *
              cosPullbackCoeff r j θ) := by
        rw [Finset.sum_range_succ' _ (r + 1)]
        simp only [cosPullbackCoeff, mul_sub, Finset.sum_sub_distrib]
        have hd0 : ∑ k ∈ Finset.range (r + 1),
            iteratedDerivWithin (k + 1) h (Set.Icc (-1) 1) (Real.cos θ) *
              deriv (cosPullbackCoeff r (k + 1)) θ +
            iteratedDerivWithin 0 h (Set.Icc (-1) 1) (Real.cos θ) *
              deriv (cosPullbackCoeff r 0) θ =
            ∑ j ∈ Finset.range (r + 1),
              iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) *
                deriv (cosPullbackCoeff r j) θ := by
          conv_rhs => rw [Finset.sum_range_succ' _ r]
          rw [Finset.sum_range_succ _ r, cosPullbackCoeff_eq_zero_of_gt (Nat.lt_succ_self r),
            deriv_const', mul_zero, add_zero]
        have hs_neg : ∑ x ∈ Finset.range (r + 1),
            iteratedDerivWithin (x + 1) h (Set.Icc (-1) 1) (Real.cos θ) *
              (Real.sin θ * cosPullbackCoeff r x θ) =
            -(∑ j ∈ Finset.range (r + 1),
              (iteratedDerivWithin (j + 1) h (Set.Icc (-1) 1) (Real.cos θ) * (-Real.sin θ)) *
                cosPullbackCoeff r j θ) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      rw [hrhs, Finset.sum_add_distrib, add_comm]
    have hform_succ : ∀ θ : ℝ, iteratedDeriv (r + 1) (fun s ↦ h (Real.cos s)) θ =
        ∑ j ∈ Finset.range (r + 2),
          iteratedDerivWithin j h (Set.Icc (-1) 1) (Real.cos θ) *
            cosPullbackCoeff (r + 1) j θ := fun θ ↦ by
      rw [iteratedDeriv_succ]; exact (hhasDeriv θ).deriv
    have hcont_succ : Continuous (iteratedDeriv (r + 1) (fun s ↦ h (Real.cos s))) := by
      refine (continuous_finsetSum (Finset.range (r + 2)) fun j hj ↦ ?_).congr
        fun θ ↦ (hform_succ θ).symm
      have hjm : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hrm
      exact ((hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hjm) hu).comp_continuous
        Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
        (contDiff_cosPullbackCoeff (r + 1) j).continuous
    exact ⟨contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mpr ⟨hcdr,
      contDiff_one_iff_deriv.mpr ⟨fun θ ↦ (hhasDeriv θ).differentiableAt,
        by rwa [← iteratedDeriv_succ]⟩⟩, hform_succ⟩

private noncomputable def maclaurinWithinPoly (f : ℝ → ℝ) (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f (Set.Icc (-1) 1) 0) *
      Polynomial.X ^ j

private lemma maclaurinWithinPoly_mem_degreeLE (f : ℝ → ℝ) (m : ℕ) :
    maclaurinWithinPoly f m ∈ Polynomial.degreeLE ℝ m := by
  rw [Polynomial.mem_degreeLE]
  refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
  dsimp only [maclaurinWithinPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma iteratedDerivWithin_maclaurinWithinPoly_zero (f : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m) :
    iteratedDerivWithin k (fun x ↦ (maclaurinWithinPoly f m).eval x) (Set.Icc (-1) 1) 0 =
      iteratedDerivWithin k f (Set.Icc (-1) 1) 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set p := maclaurinWithinPoly f m
  have hp_cd : ContDiff ℝ k (fun x ↦ p.eval x) := by simpa using p.contDiff_aeval (𝕜 := ℝ) k
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hp_cd.contDiffAt (by norm_num : (0 : ℝ) ∈ _),
    Polynomial.iteratedDeriv_eval_zero]
  have hcoeff : p.coeff k = (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Set.Icc (-1) 1) 0 := by
    simp only [p, maclaurinWithinPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk)
      (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hk)]; simp
  rw [hcoeff, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul]

private lemma iteratedDerivWithin_maclaurinWithinPoly_top (f : ℝ → ℝ) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    iteratedDerivWithin m (fun y ↦ (maclaurinWithinPoly f m).eval y) (Set.Icc (-1) 1) x =
      iteratedDerivWithin m f (Set.Icc (-1) 1) 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set p := maclaurinWithinPoly f m
  have hp_cd : ContDiff ℝ m (fun y ↦ p.eval y) := by simpa using p.contDiff_aeval (𝕜 := ℝ) m
  have hp_deg : p.natDegree ≤ m := Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (maclaurinWithinPoly_mem_degreeLE f m))
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hp_cd.contDiffAt hx,
    Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv]
  have hdeg0 : (Polynomial.hasseDeriv m p).natDegree = 0 := by
    have := Polynomial.natDegree_hasseDeriv_le p m; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C, Polynomial.hasseDeriv_coeff,
    Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have hzero := iteratedDerivWithin_maclaurinWithinPoly_zero f (le_rfl : m ≤ m)
  rwa [iteratedDerivWithin_eq_iteratedDeriv hu hp_cd.contDiffAt (by norm_num : (0 : ℝ) ∈ _),
    Polynomial.iteratedDeriv_eval_zero] at hzero

private lemma eq_on_Icc_of_holder_gt_one {g : ℝ → ℝ} {α κ : ℝ} (hα : 1 < α)
    (hH : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      |g z - g z'| ≤ κ * |z - z'| ^ α) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = g 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rfl
  · by_contra hne
    have hd_pos : 0 < |g x - g 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hstep : ∀ N : ℕ, 1 ≤ N → |g x - g 0| ≤ κ * |x| ^ α / ((N : ℝ) ^ (α - 1)) := fun N hN ↦ by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      let u : ℕ → ℝ := fun k ↦ ((k : ℝ) / (N : ℝ)) * x
      have hu_mem : ∀ k ≤ N, u k ∈ Set.Icc (-1 : ℝ) 1 := fun k hk ↦ by
        have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
        simpa [u] using convex_Icc (-1 : ℝ) 1 h0_mem hx (a := 1 - (k : ℝ) / (N : ℝ))
          (b := (k : ℝ) / (N : ℝ)) (by linarith) ht0 (by ring)
      rw [show g x - g 0 = ∑ k ∈ Finset.range N, (g (u (k + 1)) - g (u k)) by
        rw [Finset.sum_range_sub (fun k ↦ g (u k)), show u N = x by simp [u, hN_pos.ne'],
          show u 0 = 0 by simp [u]]]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦
        hH _ (hu_mem _ (Finset.mem_range.mp hk)) _ (hu_mem _ (Finset.mem_range.mp hk).le))
        ).trans_eq ?_
      have hdiff : ∀ k : ℕ, |u (k + 1) - u k| = |x| / (N : ℝ) := fun k ↦ by
        rw [show u (k + 1) - u k = x / (N : ℝ) by
          dsimp only [u]; push_cast; field_simp [hN_pos.ne']; ring, abs_div, abs_of_pos hN_pos]
      simp_rw [hdiff, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Real.div_rpow (abs_nonneg x) hN_pos.le,
        show (N : ℝ) ^ α = (N : ℝ) * (N : ℝ) ^ (α - 1) by
          conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hN_pos, Real.rpow_one]]
      field_simp [hN_pos.ne', (Real.rpow_pos_of_pos hN_pos (α - 1)).ne']
    have htend : Tendsto (fun N : ℕ ↦ κ * |x| ^ α / ((N : ℝ) ^ (α - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by linarith : 0 < α - 1)).comp tendsto_natCast_atTop_atTop)
    linarith [ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun N hN ↦ hstep N hN)]

private lemma exists_poly_norm_sub_le_trigPoly {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ContinuousOn h (Set.Icc (-1) 1)) {n : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) n)
    (herr : ∀ θ : ℝ, ‖(h (Real.cos θ) : ℂ) - Q (θ : AddCircle (2 * Real.pi))‖ ≤ M) :
    ∃ p ∈ Polynomial.degreeLE ℝ n,
      ‖(⟨fun x ↦ h x.val, hh.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
          C(Set.Icc (-1 : ℝ) 1, ℝ)) - p.toContinuousMapOn (Set.Icc (-1) 1)‖ ≤ M := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c := (AddCircle.trigPolyBasis (T := 2 * Real.pi) n).repr ⟨Q, hQ⟩
  let p : ℝ[X] := ∑ k : Finset.Icc (-(n : ℤ)) n, (c k).re • T ℝ k.val.natAbs
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
    have := Finset.mem_Icc.mp k.property; exact_mod_cast (show k.val.natAbs ≤ n by omega)
  refine ⟨p, hp_mem, (ContinuousMap.norm_le _ hM).mpr fun x ↦ ?_⟩
  set θ : ℝ := Real.arccos x.val
  have hcosθ : Real.cos θ = x.val := Real.cos_arccos x.property.1 x.property.2
  have hQ_eval : ∀ φ : ℝ, Q (φ : AddCircle (2 * Real.pi)) =
      ∑ k : Finset.Icc (-(n : ℤ)) n, c k * Complex.exp ((k.val : ℂ) * (φ : ℂ) * Complex.I) := by
    intro φ
    have hrepr := congr_arg (fun F : AddCircle.trigPolySubspace (2 * Real.pi) n ↦
      (F : C(AddCircle (2 * Real.pi), ℂ)) (φ : AddCircle (2 * Real.pi)))
      ((AddCircle.trigPolyBasis (T := 2 * Real.pi) n).sum_repr ⟨Q, hQ⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddCircle.coe_trigPolyBasis] at hrepr
    rw [hrepr]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]; congr 2
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  have hp_cos : p.eval (Real.cos θ) =
      ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re := by
    rw [hQ_eval θ, hQ_eval (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT_cos : (T ℝ k.val.natAbs).eval (Real.cos θ) = Real.cos ((k.val : ℝ) * θ) := by
      rw [T_real_cos]
      rcases le_or_gt 0 k.val with hk0 | hk0
      · rw [show ((k.val.natAbs : ℤ) : ℝ) = (k.val : ℝ) by rw [Int.natAbs_of_nonneg hk0]]
      · rw [show ((k.val.natAbs : ℤ) : ℝ) = -(k.val : ℝ) by
          exact_mod_cast Int.ofNat_natAbs_of_nonpos hk0.le, neg_mul, Real.cos_neg]
    rw [hT_cos]
    have hexp_sum : (c k * Complex.exp ((k.val : ℂ) * (θ : ℂ) * Complex.I) +
          c k * Complex.exp ((k.val : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I)) / 2 =
        c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) := by
      rw [← mul_add, mul_div_assoc]; congr 1
      set ψ : ℂ := (((k.val : ℝ) * θ : ℝ) : ℂ)
      rw [Complex.ofReal_neg,
        show (k.val : ℂ) * (θ : ℂ) * Complex.I = ψ * Complex.I by dsimp only [ψ]; push_cast; ring,
        show (k.val : ℂ) * -(θ : ℂ) * Complex.I = -ψ * Complex.I by dsimp only [ψ]; push_cast; ring,
        Complex.ofReal_cos, show (((k.val : ℝ) * θ : ℝ) : ℂ) = ψ from rfl, Complex.cos]
    rw [hexp_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hf_sub : h x.val - p.eval x.val =
      ((((h (Real.cos θ) : ℂ) - Q (θ : AddCircle (2 * Real.pi))) +
        ((h (Real.cos (-θ)) : ℂ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2).re := by
    rw [← hcosθ, Real.cos_neg, hp_cos,
      show (((h (Real.cos θ) : ℂ) - Q (θ : AddCircle (2 * Real.pi))) +
          ((h (Real.cos θ) : ℂ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2 =
        (h (Real.cos θ) : ℂ) -
          (Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2 by ring,
      Complex.sub_re, Complex.ofReal_re]
  simp only [sub_apply, ContinuousMap.coe_mk, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs, hf_sub]
  refine ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_div, Complex.norm_ofNat])).trans ?_
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (herr θ) (herr (-θ))))
    two_pos.le).trans_eq (by ring)

private lemma exists_bestUniformError_le_of_holder_le_one (m : ℕ) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (κ : ℝ), 0 ≤ κ →
      (hf : ContDiffOn ℝ m f (Set.Icc (-1) 1)) →
      (∀ z ∈ Set.Icc (-1) 1, ∀ z' ∈ Set.Icc (-1) 1,
        |iteratedDerivWithin m f (Set.Icc (-1) 1) z -
          iteratedDerivWithin m f (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| ^ α) →
      ∀ n : ℕ, max 1 m ≤ n →
        Polynomial.bestUniformError (-1) 1 n
          ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦
              x.property⟩ ≤
          C * κ / (n : ℝ) ^ ((m : ℝ) + α) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  choose B hB_pos hB_val hB_lip using fun j ↦ exists_bound_cosPullbackCoeff m j
  set Bmax : ℝ := ∑ j ∈ Finset.range (m + 1), B j
  have hBmax_pos : 0 < Bmax :=
    Finset.sum_pos (fun j _ ↦ hB_pos j) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  set K_H : ℝ := 2 * ((m : ℝ) + 1) * Bmax * ((2 : ℝ) ^ (1 - α) + Real.pi ^ (1 - α))
  have hK_H_pos : 0 < K_H := by positivity
  set C_J : ℝ := (4 * (2 + Real.sqrt 2) * Real.pi) ^ m *
    ((1 + 1 / Real.sqrt 2) * K_H * (4 * Real.pi) ^ α)
  refine ⟨C_J, by positivity, fun f κ hκ hf hH n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 m).trans hn)
  set P := maclaurinWithinPoly f m
  have hP_mem : P ∈ Polynomial.degreeLE ℝ n := Polynomial.degreeLE_mono
    (Nat.cast_le.mpr ((le_max_right 1 m).trans hn)) (maclaurinWithinPoly_mem_degreeLE f m)
  set p_fn : ℝ → ℝ := fun x ↦ P.eval x
  set h : ℝ → ℝ := f - p_fn
  have hP_cd : ContDiffOn ℝ m p_fn (Set.Icc (-1) 1) :=
    (by simpa [p_fn] using P.contDiff_aeval (𝕜 := ℝ) m : ContDiff ℝ m p_fn).contDiffOn
  have hh_cd : ContDiffOn ℝ m h (Set.Icc (-1) 1) := hf.sub hP_cd
  have hh_zero : ∀ j ≤ m, iteratedDerivWithin j h (Set.Icc (-1) 1) 0 = 0 := fun j hjm ↦ by
    rw [iteratedDerivWithin_sub h0_mem hu ((hf.of_le (Nat.cast_le.mpr hjm)) 0 h0_mem)
        ((hP_cd.of_le (Nat.cast_le.mpr hjm)) 0 h0_mem),
      iteratedDerivWithin_maclaurinWithinPoly_zero f hjm, sub_self]
  have hh_top_holder : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin m h (Set.Icc (-1) 1) z -
        iteratedDerivWithin m h (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| ^ α := fun z hz z' hz' ↦ by
    rw [iteratedDerivWithin_sub hz hu (hf z hz) (hP_cd z hz),
      iteratedDerivWithin_sub hz' hu (hf z' hz') (hP_cd z' hz'),
      iteratedDerivWithin_maclaurinWithinPoly_top f m hz,
      iteratedDerivWithin_maclaurinWithinPoly_top f m hz', sub_sub_sub_cancel_right]
    exact hH z hz z' hz'
  have hh_sup : ∀ k ≤ m, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin (m - k) h (Set.Icc (-1) 1) z| ≤ κ := by
    intro k hk; induction k with
    | zero =>
      intro z hz; rw [Nat.sub_zero]
      have h1 := hh_top_holder z hz 0 h0_mem
      rw [hh_zero m le_rfl, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_of_le_one_right hκ
        (Real.rpow_le_one (abs_nonneg z) (abs_le.mpr hz) hα.le))
    | succ k ihk =>
      intro z hz
      have hdiff : DifferentiableOn ℝ (iteratedDerivWithin (m - (k + 1)) h (Set.Icc (-1) 1))
          (Set.Icc (-1) 1) :=
        hh_cd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (by omega)) hu
      have hbd : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          ‖derivWithin (iteratedDerivWithin (m - (k + 1)) h (Set.Icc (-1) 1))
            (Set.Icc (-1) 1) y‖ ≤ κ := fun y hy ↦ by
        rw [← iteratedDerivWithin_succ, show m - (k + 1) + 1 = m - k by omega, Real.norm_eq_abs]
        exact ihk (Nat.le_of_succ_le hk) y hy
      have hlip := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
        hdiff hbd h0_mem hz
      rw [hh_zero (m - (k + 1)) (by omega), sub_zero, sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs] at hlip
      exact hlip.trans (mul_le_of_le_one_right hκ (abs_le.mpr hz))
  have hh_val : ∀ j ≤ m, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin j h (Set.Icc (-1) 1) z| ≤ κ := fun j hjm z hz ↦ by
    simpa [Nat.sub_sub_self hjm] using hh_sup (m - j) (Nat.sub_le m j) z hz
  have hh_holder_all : ∀ j ≤ m, ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin j h (Set.Icc (-1) 1) z -
        iteratedDerivWithin j h (Set.Icc (-1) 1) z'| ≤
        ((2 : ℝ) ^ (1 - α) * κ) * |z - z'| ^ α := fun j hjm z hz z' hz' ↦ by
    rcases eq_or_lt_of_le hjm with rfl | hj_lt
    · refine (hh_top_holder z hz z' hz').trans ?_
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - α) := Real.one_le_rpow (by norm_num) (by linarith)
      exact (show κ * |z - z'| ^ α = 1 * κ * |z - z'| ^ α by ring).trans_le (by gcongr)
    · have hdiff : DifferentiableOn ℝ (iteratedDerivWithin j h (Set.Icc (-1) 1))
          (Set.Icc (-1) 1) :=
        hh_cd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj_lt) hu
      have hbd : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          ‖derivWithin (iteratedDerivWithin j h (Set.Icc (-1) 1)) (Set.Icc (-1) 1) y‖ ≤ κ :=
        fun y hy ↦ by
          rw [← iteratedDerivWithin_succ, Real.norm_eq_abs]; exact hh_val (j + 1) hj_lt y hy
      have hlip : |iteratedDerivWithin j h (Set.Icc (-1) 1) z -
          iteratedDerivWithin j h (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| := by
        simpa only [Real.norm_eq_abs] using
          (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hdiff hbd hz' hz
      rcases eq_or_lt_of_le (abs_nonneg (z - z')) with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow hα.ne', mul_zero]; exact hlip.trans (by rw [← hd0, mul_zero])
      · have hdist2 : |z - z'| ≤ 2 :=
          abs_le.mpr ⟨by linarith [hz.1, hz'.2], by linarith [hz.2, hz'.1]⟩
        have h1m : 0 ≤ 1 - α := by linarith
        have hpow : |z - z'| = |z - z'| ^ (1 - α) * |z - z'| ^ α := by
          rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
        calc |iteratedDerivWithin j h (Set.Icc (-1) 1) z -
              iteratedDerivWithin j h (Set.Icc (-1) 1) z'|
            ≤ κ * |z - z'| := hlip
          _ = |z - z'| ^ (1 - α) * κ * |z - z'| ^ α := by nth_rw 1 [hpow]; ring
          _ ≤ (2 : ℝ) ^ (1 - α) * κ * |z - z'| ^ α := by gcongr
  obtain ⟨hgR_cd, hgR_iter⟩ := contDiff_and_iteratedDeriv_comp_cos hh_cd m le_rfl
  let G : ℝ → ℂ := fun θ ↦ (h (Real.cos θ) : ℂ)
  have hG_cd : ContDiff ℝ m G := Complex.ofRealCLM.contDiff.comp hgR_cd
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_iter : ∀ θ : ℝ, iteratedDeriv m G θ =
      ((iteratedDeriv m (fun s ↦ h (Real.cos s)) θ : ℝ) : ℂ) := by
    have hiter_clm : ∀ (k : ℕ) (u : ℝ → ℝ), ContDiff ℝ k u →
        ∀ θ : ℝ, iteratedDeriv k (Complex.ofRealCLM ∘ u) θ = ((iteratedDeriv k u θ : ℝ) : ℂ) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
        intro u hu_cd θ
        have hd_eq : deriv (Complex.ofRealCLM ∘ u) = Complex.ofRealCLM ∘ deriv u := by
          ext s; exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
            ((hu_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero k) s).hasDerivAt))).deriv
        rw [iteratedDeriv_succ', hd_eq,
          ihk (deriv u) ((contDiff_succ_iff_deriv.mp hu_cd).2.2) θ, ← iteratedDeriv_succ']
    exact hiter_clm m _ hgR_cd
  have hgR_holder_real : ∀ θ φ : ℝ, |θ - φ| ≤ Real.pi →
      |iteratedDeriv m (fun s ↦ h (Real.cos s)) θ -
        iteratedDeriv m (fun s ↦ h (Real.cos s)) φ| ≤ K_H * κ * |θ - φ| ^ α := by
    intro θ φ hθφ
    rw [hgR_iter θ, hgR_iter φ, ← Finset.sum_sub_distrib]
    have hcos_rpow : |Real.cos θ - Real.cos φ| ^ α ≤ |θ - φ| ^ α :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ φ) hα.le
    have hφ_rpow : |θ - φ| ≤ Real.pi ^ (1 - α) * |θ - φ| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg (θ - φ)) with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow hα.ne', mul_zero]
      · have h1m : 0 ≤ 1 - α := by linarith
        exact (by rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one] :
          |θ - φ| = |θ - φ| ^ (1 - α) * |θ - φ| ^ α).trans_le (by gcongr)
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun _ ↦ Bmax * (((2 : ℝ) ^ (1 - α) + Real.pi ^ (1 - α)) * κ * |θ - φ| ^ α))
      fun j hj ↦ ?_)).trans ?_
    · have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hBj_le : B j ≤ Bmax := Finset.single_le_sum (fun i _ ↦ (hB_pos i).le) hj
      set dj := iteratedDerivWithin j h (Set.Icc (-1) 1)
      rw [show dj (Real.cos θ) * cosPullbackCoeff m j θ -
            dj (Real.cos φ) * cosPullbackCoeff m j φ =
          (dj (Real.cos θ) - dj (Real.cos φ)) * cosPullbackCoeff m j θ +
          dj (Real.cos φ) * (cosPullbackCoeff m j θ - cosPullbackCoeff m j φ) by ring]
      have ha1 := hh_holder_all j hjm (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
        (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
      have hb1 := (hB_val j θ).trans hBj_le
      have ht1 : |(dj (Real.cos θ) - dj (Real.cos φ)) * cosPullbackCoeff m j θ| ≤
          Bmax * ((2 : ℝ) ^ (1 - α) * κ * |θ - φ| ^ α) := by
        calc |(dj (Real.cos θ) - dj (Real.cos φ)) * cosPullbackCoeff m j θ|
            = |dj (Real.cos θ) - dj (Real.cos φ)| * |cosPullbackCoeff m j θ| := abs_mul _ _
          _ ≤ (2 ^ (1 - α) * κ * |Real.cos θ - Real.cos φ| ^ α) * Bmax := by gcongr
          _ ≤ (2 ^ (1 - α) * κ * |θ - φ| ^ α) * Bmax := by gcongr
          _ = Bmax * ((2 : ℝ) ^ (1 - α) * κ * |θ - φ| ^ α) := by ring
      have ha2 := hh_val j hjm (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
      have hb2 := (hB_lip j θ φ).trans (mul_le_mul_of_nonneg_right hBj_le (abs_nonneg _))
      have ht2 : |dj (Real.cos φ) * (cosPullbackCoeff m j θ - cosPullbackCoeff m j φ)| ≤
          Bmax * (Real.pi ^ (1 - α) * κ * |θ - φ| ^ α) := by
        calc |dj (Real.cos φ) * (cosPullbackCoeff m j θ - cosPullbackCoeff m j φ)|
            = |dj (Real.cos φ)| * |cosPullbackCoeff m j θ - cosPullbackCoeff m j φ| := abs_mul _ _
          _ ≤ κ * (Bmax * |θ - φ|) := by gcongr
          _ ≤ κ * (Bmax * (Real.pi ^ (1 - α) * |θ - φ| ^ α)) := by gcongr
          _ = Bmax * (Real.pi ^ (1 - α) * κ * |θ - φ| ^ α) := by ring
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, K_H, Nat.cast_add,
        Nat.cast_one]
      nlinarith [show 0 ≤ Bmax * (((2 : ℝ) ^ (1 - α) + Real.pi ^ (1 - α)) * κ *
        |θ - φ| ^ α) by positivity]
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set gm := AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv m G)
    (hG_per.iteratedDeriv m) (hG_cd.continuous_iteratedDeriv m le_rfl)
  have hgm_holder : ∀ x y : AddCircle (2 * Real.pi),
      ‖gm x - gm y‖ ≤ (K_H * κ) * dist x y ^ α := fun x y ↦ by
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    set ybar : AddCircle (2 * Real.pi) := (y₀ : AddCircle (2 * Real.pi))
    change ‖gm x - gm ybar‖ ≤ (K_H * κ) * dist x ybar ^ α
    obtain ⟨u, hu_coe, hu_abs⟩ :=
      AddCircle.exists_coe_eq_and_abs_eq_norm (p := 2 * Real.pi) (x - ybar)
    have hu_half : |u| ≤ Real.pi := by
      have hle := AddCircle.norm_le_half_period (2 * Real.pi) (x := x - ybar) (by positivity)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
      linarith
    have hx_eq : x = ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, hu_coe]; change x = ybar + (x - ybar); abel
    rw [show dist x ybar = |u| by rw [dist_eq_norm, hu_abs], hx_eq]
    change ‖gm ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) -
        gm (y₀ : AddCircle (2 * Real.pi))‖ ≤ (K_H * κ) * |u| ^ α
    rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe, hG_iter, hG_iter,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : |(y₀ + u) - y₀| = |u| := by ring_nf
    simpa only [hdiff] using hgR_holder_real (y₀ + u) y₀ (by rw [hdiff]; linarith [hu_half])
  set δ : ℝ := 2 * (2 * Real.pi) / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have htrig_m : AddCircle.bestTrigError n gm ≤ (1 + 1 / Real.sqrt 2) * ((K_H * κ) * δ ^ α) :=
    (AddCircle.bestTrigError_le_supModulus n gm).trans (mul_le_mul_of_nonneg_left
      (AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow hα.le (by positivity) hgm_holder
        hδ_pos.le) (by positivity))
  set g0 := AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cd.continuous
  have htrig_0 : AddCircle.bestTrigError n g0 ≤ C_J * κ / ((n : ℝ) + 1) ^ ((m : ℝ) + α) := by
    refine ((AddCircle.bestTrigError_liftPeriodic_le_iteratedDeriv (T := 2 * Real.pi)
      m n hG_per hG_cd).trans (mul_le_mul_of_nonneg_left htrig_m (by positivity))).trans_eq ?_
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show δ ^ α = (4 * Real.pi) ^ α / ((n : ℝ) + 1) ^ α by
          dsimp only [δ]
          rw [show 2 * (2 * Real.pi) = 4 * Real.pi by ring,
            Real.div_rpow (by positivity) hn1_pos.le],
        show (2 * (2 + Real.sqrt 2) * (2 * Real.pi) / ((n : ℝ) + 1)) ^ m =
          (4 * (2 + Real.sqrt 2) * Real.pi) ^ m / ((n : ℝ) + 1) ^ ((m : ℝ)) by
          rw [show 2 * (2 + Real.sqrt 2) * (2 * Real.pi) = 4 * (2 + Real.sqrt 2) * Real.pi by
                ring, div_pow, Real.rpow_natCast],
        Real.rpow_add hn1_pos]
    dsimp only [C_J]
    field_simp [(Real.rpow_pos_of_pos hn1_pos m).ne', (Real.rpow_pos_of_pos hn1_pos α).ne']
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq n g0
  obtain ⟨p, hp_mem, hp_err⟩ := exists_poly_norm_sub_le_trigPoly (norm_nonneg (g0 - Q))
    hh_cd.continuousOn hQ_mem fun θ ↦ by
      change ‖G θ - Q (θ : AddCircle (2 * Real.pi))‖ ≤ ‖g0 - Q‖
      rw [← AddCircle.liftPeriodic_coe G hG_per hG_cd.continuous θ]
      exact ContinuousMap.norm_coe_le_norm (g0 - Q) (θ : AddCircle (2 * Real.pi))
  let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  let h_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ h x.val, hh_cd.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hf_decomp : f_cont - (P + p).toContinuousMapOn (Set.Icc (-1) 1) =
      h_cont - p.toContinuousMapOn (Set.Icc (-1) 1) := by
    ext x; simp [f_cont, h_cont, h, p_fn, Polynomial.toContinuousMapOn]; ring
  have hn_le_n1 : (n : ℝ) ^ ((m : ℝ) + α) ≤ ((n : ℝ) + 1) ^ ((m : ℝ) + α) :=
    Real.rpow_le_rpow hn_pos.le (by linarith) (by positivity)
  exact ((Polynomial.bestUniformError_le_of_mem_degreeLE f_cont (Submodule.add_mem _ hP_mem hp_mem)
    ).trans_eq (congr_arg norm hf_decomp)).trans
    ((hp_err.trans_eq hQ_err).trans (htrig_0.trans (by gcongr)))

/-- **Uniform algebraic Jackson theorem on $C^{m,\alpha}([-1, 1])$**:
for every integer smoothness order $m \ge 0$ and Hölder exponent $\alpha > 0$, there exists a
constant $C > 0$ (depending only on $m$ and $\alpha$) such that for every $\kappa \ge 0$, every
$f \in C^m([-1, 1])$ whose $m$-th within-interval derivative satisfies
$|f^{(m)}(z) - f^{(m)}(z')| \le \kappa |z - z'|^\alpha$ on $[-1, 1]$, and every degree
$n \ge \max(1, m)$, the best uniform polynomial approximation error satisfies
$E_n(f) \le C \kappa / n^{m + \alpha}$. -/
theorem exists_bestUniformError_le_of_iteratedDeriv_holder (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (κ : ℝ), 0 ≤ κ →
      (hf : ContDiffOn ℝ m f (Set.Icc (-1) 1)) →
      (∀ z ∈ Set.Icc (-1) 1, ∀ z' ∈ Set.Icc (-1) 1,
        |iteratedDerivWithin m f (Set.Icc (-1) 1) z -
          iteratedDerivWithin m f (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| ^ α) →
      ∀ n : ℕ, max 1 m ≤ n →
        Polynomial.bestUniformError (-1) 1 n
          ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦
              x.property⟩ ≤
          C * κ / (n : ℝ) ^ ((m : ℝ) + α) := by
  rcases le_or_gt α 1 with hα1 | hα_gt1
  · exact exists_bestUniformError_le_of_holder_le_one m hα hα1
  · obtain ⟨C₁, _, h1⟩ := exists_bestUniformError_le_of_holder_le_one m zero_lt_one le_rfl
    refine ⟨1, zero_lt_one, fun f κ hκ hf hH n hn ↦ ?_⟩
    have hconst := eq_on_Icc_of_holder_gt_one hα_gt1 hH
    have herr0 := h1 f 0 le_rfl hf (fun z hz z' hz' ↦ by
      rw [hconst z hz, hconst z' hz', sub_self, abs_zero, zero_mul]) n hn
    rw [mul_zero, zero_div] at herr0
    exact herr0.trans (by positivity)

/-- **Uniform Chebyshev–Lobatto interpolation rate on $C^{m,\alpha}([-1, 1])$**:
for every $m \in \mathbb{N}$ and $\alpha > 0$, there exists $C > 0$ such that for every
$\kappa \ge 0$, every $f \in C^m([-1, 1])$ with $\alpha$-Hölder $m$-th within-interval derivative
of constant $\kappa$, and every $n \ge \max(1, m)$,
$\|f - L_n^{\mathrm{CC}} f\|_{C([-1, 1])} \le C \kappa (1 + \log n) / n^{m + \alpha}$. -/
theorem exists_norm_sub_clenshawCurtisProjector_le_of_holder (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (κ : ℝ), 0 ≤ κ →
      (hf : ContDiffOn ℝ m f (Set.Icc (-1) 1)) →
      (∀ z ∈ Set.Icc (-1) 1, ∀ z' ∈ Set.Icc (-1) 1,
        |iteratedDerivWithin m f (Set.Icc (-1) 1) z -
          iteratedDerivWithin m f (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| ^ α) →
      ∀ n : ℕ, max 1 m ≤ n →
        ‖(⟨fun x ↦ f x.val,
            hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
          clenshawCurtisProjector n
            ⟨fun x ↦ f x.val,
              hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
          C * κ * (1 + Real.log n) / (n : ℝ) ^ ((m : ℝ) + α) := by
  obtain ⟨C₁, hC₁, hLeb⟩ := exists_lebesgueConstant_clenshawCurtisNode_le
  obtain ⟨C₂, hC₂, hJack⟩ := exists_bestUniformError_le_of_iteratedDeriv_holder m hα
  refine ⟨(1 + C₁) * C₂, by positivity, fun f κ hκ hf hH n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 m).trans hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hquasi := Lagrange.norm_sub_nodalProjector_le (clenshawCurtisNode_mem_Icc n)
    (injective_clenshawCurtisNode n) f_cont
  rw [← clenshawCurtisProjector_def] at hquasi
  have h1 : 1 + Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤
      (1 + C₁) * (1 + Real.log (n : ℝ)) := by have := hLeb n hn1; nlinarith
  exact (hquasi.trans (mul_le_mul h1 (hJack f κ hκ hf hH n hn)
    (Polynomial.bestUniformError_nonneg (-1) 1 n f_cont) (by positivity))).trans_eq (by ring)

end Polynomial.Chebyshev

end
