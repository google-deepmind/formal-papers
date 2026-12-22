/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceSymbol

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Smooth Spectral Factorization and Dual Biorthogonal Polynomials on the Half-Space

This module defines the monic upper-half-plane spectral factor `plusFactorPoly` of the complexified
half-space elliptic symbol polynomial, proves that its coefficients are `C^∞` on an open
neighborhood of the closed unit hemisphere via Newton's identities and contour-integral power sums,
constructs the dual polynomials `dualPoly`, and proves the contour biorthogonality identity.
Everything is proved unconditionally under standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.plusFactorPoly`, `HigherOrderElliptic.plusFactorPoly_dvd`,
  `HigherOrderElliptic.exists_open_nhds_hemisphere_contDiffOn_plusFactorPoly_coeff`:
  monic upper-half-plane factor of degree `m`, divisibility, and smoothness of its coefficients.
* `HigherOrderElliptic.dualPoly`,
  `HigherOrderElliptic.circleIntegral_dualPoly_div_plusFactorPoly`:
  dual biorthogonal polynomials and the exact contour biorthogonality relation.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal Real

/-! ### 3. Smooth Monic Upper-Half-Plane Factor and Dual Biorthogonal Polynomials -/

section SpectralFactorAndDual

/-- Monic upper-half-plane spectral factor `∏_{Im r > 0} (τ - r)` of `halfSpaceSymbolPoly`. -/
def plusFactorPoly {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : Polynomial ℂ :=
  (((halfSpaceSymbolPoly m c η μ).roots.filter fun r : ℂ ↦ 0 < r.im).map
    fun r ↦ Polynomial.X - Polynomial.C r).prod

theorem plusFactorPoly_def {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    plusFactorPoly m c η μ =
      (((halfSpaceSymbolPoly m c η μ).roots.filter fun r : ℂ ↦ 0 < r.im).map
        fun r ↦ Polynomial.X - Polynomial.C r).prod := by rfl

theorem plusFactorPoly_monic {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    (plusFactorPoly m c η μ).Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r

theorem plusFactorPoly_roots {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    (plusFactorPoly m c η μ).roots =
      (halfSpaceSymbolPoly m c η μ).roots.filter fun r : ℂ ↦ 0 < r.im :=
  Polynomial.roots_multiset_prod_X_sub_C _

theorem plusFactorPoly_natDegree {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hS : ‖η‖ ^ 2 + μ ^ 2 = 1) :
    (plusFactorPoly m c η μ).natDegree = m := by
  rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), plusFactorPoly_roots]
  exact card_upperRoots_halfSpaceSymbolPoly hm hc hS

theorem plusFactorPoly_dvd {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    plusFactorPoly m c η μ ∣ halfSpaceSymbolPoly m c η μ := by
  set p := halfSpaceSymbolPoly m c η μ
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  refine ⟨Polynomial.C p.leadingCoeff *
    ((p.roots.filter fun r : ℂ ↦ ¬ 0 < r.im).map fun r ↦ Polynomial.X - Polynomial.C r).prod, ?_⟩
  calc p = Polynomial.C p.leadingCoeff * (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
        hfac.symm
    _ = Polynomial.C p.leadingCoeff *
          (((p.roots.filter fun r : ℂ ↦ 0 < r.im) + (p.roots.filter fun r : ℂ ↦ ¬ 0 < r.im)).map
            fun r ↦ Polynomial.X - Polynomial.C r).prod := by rw [Multiset.filter_add_not]
    _ = plusFactorPoly m c η μ * (Polynomial.C p.leadingCoeff *
          ((p.roots.filter fun r : ℂ ↦ ¬ 0 < r.im).map
            fun r ↦ Polynomial.X - Polynomial.C r).prod) := by
        rw [Multiset.map_add, Multiset.prod_add, plusFactorPoly_def]; ring

theorem plusFactorPoly_eval_ne_zero_of_im_le_zero {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) {z : ℂ} (hz : z.im ≤ 0) :
    (plusFactorPoly m c η μ).eval z ≠ 0 := fun h0 ↦ by
  have hmem := (Polynomial.mem_roots (plusFactorPoly_monic m c η μ).ne_zero).2 h0
  rw [plusFactorPoly_roots, Multiset.mem_filter] at hmem; linarith [hmem.2]

private def revProd (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod

private lemma revProd_coeff_zero (s : Multiset ℂ) : (revProd s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [revProd]
  | @cons r s ih =>
    rw [revProd, Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, ↓reduceIte, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, sub_zero, one_mul]
    exact ih

private lemma revProd_coeff_of_gt (s : Multiset ℂ) {k : ℕ} (hk : s.card < k) :
    (revProd s).coeff k = 0 := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.card_zero] at hk
    simp [revProd, Polynomial.coeff_one, Nat.ne_of_gt hk]
  | @cons r s ih =>
    have hmul : revProd (r ::ₘ s) = revProd s - Polynomial.C r * (Polynomial.X * revProd s) := by
      simp only [revProd, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases k with _ | k
    · simp at hk
    · rw [Polynomial.coeff_X_mul, ih (by simp at hk; omega), ih (by simp at hk; omega)]; ring

private lemma coeff_prod_X_sub_C_eq_revProd (s : Multiset ℂ) {k : ℕ} (hk : k ≤ s.card) :
    ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff (s.card - k) =
      (revProd s).coeff k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [revProd]
  | @cons r s ih =>
    set P := (s.map fun w ↦ Polynomial.X - Polynomial.C w).prod
    have hP_mon : P.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w
    have hP_deg : P.natDegree = s.card := by
      rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P),
        Polynomial.roots_multiset_prod_X_sub_C]
    have hL : ((r ::ₘ s).map fun w ↦ Polynomial.X - Polynomial.C w).prod =
        Polynomial.X * P - Polynomial.C r * P := by
          simp only [P, Multiset.map_cons, Multiset.prod_cons]; ring
    have hR : revProd (r ::ₘ s) = revProd s - Polynomial.C r * (Polynomial.X * revProd s) := by
      simp only [revProd, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hL, hR, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Multiset.card_cons]
    rcases k with _ | k
    · simp only [Nat.sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, mul_zero,
        sub_zero, revProd_coeff_zero]
      rw [show P.coeff s.card = 1 from by rw [← hP_deg]; exact hP_mon.leadingCoeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    · simp only [Multiset.card_cons] at hk
      simp only [Nat.add_sub_add_right, Polynomial.coeff_X_mul]
      by_cases hlt : k < s.card
      · rw [show s.card - k = (s.card - (k + 1)) + 1 by omega, Polynomial.coeff_X_mul,
          ih (by omega), show s.card - (k + 1) + 1 = s.card - k by omega, ih (by omega)]
      · obtain rfl : k = s.card := by omega
        rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, revProd_coeff_of_gt s (Nat.lt_succ_self _),
          ← ih le_rfl, Nat.sub_self]

private def newtonCoeff (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => -(((k + 1 : ℂ))⁻¹) * ∑ j ∈ Finset.range (k + 1), newtonCoeff f (k - j) * f (j + 1)

private lemma newton_identity_revProd (s : Multiset ℂ) (k : ℕ) :
    ((k + 1 : ℂ)) * (revProd s).coeff (k + 1) =
      -∑ j ∈ Finset.range (k + 1), (revProd s).coeff (k - j) * (s.map (· ^ (j + 1))).sum := by
  induction s using Multiset.induction_on generalizing k with
  | empty => simp [revProd, Polynomial.coeff_one]
  | @cons r s ih =>
    have hR : revProd (r ::ₘ s) = revProd s - Polynomial.C r * (Polynomial.X * revProd s) := by
      simp only [revProd, Multiset.map_cons, Multiset.prod_cons]; ring
    have hc_s : ∀ n, (revProd (r ::ₘ s)).coeff (n + 1) =
        (revProd s).coeff (n + 1) - r * (revProd s).coeff n := fun n ↦ by
      rw [hR, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hc_0 : (revProd (r ::ₘ s)).coeff 0 = (revProd s).coeff 0 := by
      rw [revProd_coeff_zero, revProd_coeff_zero]
    have hsplit : ∑ j ∈ Finset.range (k + 1),
        (revProd (r ::ₘ s)).coeff (k - j) * ((r ::ₘ s).map (· ^ (j + 1))).sum =
        ∑ j ∈ Finset.range (k + 1), (revProd (r ::ₘ s)).coeff (k - j) * (s.map (· ^ (j + 1))).sum +
        ∑ j ∈ Finset.range (k + 1), (revProd (r ::ₘ s)).coeff (k - j) * r ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Multiset.map_cons, Multiset.sum_cons, mul_add,
        add_comm]
    have hpart1 : ∑ j ∈ Finset.range (k + 1),
        (revProd (r ::ₘ s)).coeff (k - j) * (s.map (· ^ (j + 1))).sum =
        -(((k + 1 : ℂ)) * (revProd s).coeff (k + 1)) + r * ((k : ℂ) * (revProd s).coeff k) := by
      rcases k with _ | k
      · have h0 := ih 0; simp only [Nat.cast_zero, zero_add, one_mul, Finset.range_one,
          Finset.sum_singleton, Nat.sub_self, zero_mul, mul_zero, add_zero, pow_one] at h0 ⊢
        rw [hc_0, h0]; ring
      · have hhead : ∑ j ∈ Finset.range (k + 2),
            (revProd (r ::ₘ s)).coeff (k + 1 - j) * (s.map (· ^ (j + 1))).sum =
            ∑ j ∈ Finset.range (k + 2), (revProd s).coeff (k + 1 - j) * (s.map (· ^ (j + 1))).sum -
            r * ∑ j ∈ Finset.range (k + 1), (revProd s).coeff (k - j) * (s.map (· ^ (j +
              1))).sum := by
          conv_lhs => rw [Finset.sum_range_succ]
          conv_rhs => rw [Finset.sum_range_succ]
          rw [Nat.sub_self, hc_0, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt := Finset.mem_range.1 hj
          rw [show k + 1 - j = (k - j) + 1 by omega, hc_s]; ring
        rw [hhead]; have ih1 := ih (k + 1); have ih2 := ih k; push_cast at ih1 ih2 ⊢
        linear_combination ih1 - r * ih2
    have hpart2 : ∑ j ∈ Finset.range (k + 1),
        (revProd (r ::ₘ s)).coeff (k - j) * r ^ (j + 1) = r * (revProd s).coeff k := by
      clear hsplit hpart1
      induction k with
      | zero => simp [hc_0, mul_comm]
      | succ k ihk =>
        rw [Finset.sum_range_succ',
          show ∑ j ∈ Finset.range (k + 1), (revProd (r ::ₘ s)).coeff (k + 1 - (j + 1)) * r ^ (j +
            1 + 1) =
            r * ∑ j ∈ Finset.range (k + 1), (revProd (r ::ₘ s)).coeff (k - j) * r ^ (j + 1) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Nat.add_sub_add_right, pow_succ']; ring,
          ihk, Nat.sub_zero, hc_s]; ring
    rw [hsplit, hpart1, hpart2, hc_s]; ring

private lemma coeff_revProd_eq_newtonCoeff (s : Multiset ℂ) (k : ℕ) :
    (revProd s).coeff k = newtonCoeff (fun j ↦ (s.map (· ^ j)).sum) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [newtonCoeff]; exact revProd_coeff_zero s
    · rw [newtonCoeff]
      have hne : ((k + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hni := newton_identity_revProd s k
      have hsum : ∑ j ∈ Finset.range (k + 1), (revProd s).coeff (k - j) * (s.map (· ^ (j +
        1))).sum =
          ∑ j ∈ Finset.range (k + 1),
            newtonCoeff (fun j ↦ (s.map (· ^ j)).sum) (k - j) * (s.map (· ^ (j + 1))).sum :=
        Finset.sum_congr rfl fun j _ ↦ by rw [ih (k - j) (by omega)]
      rw [hsum] at hni
      simpa [← mul_assoc, inv_mul_cancel₀ hne] using congrArg (fun z : ℂ ↦ ((k + 1 : ℂ))⁻¹ * z) hni

private lemma contDiffOn_newtonCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : ℕ → E → ℂ} (hf : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ newtonCoeff (fun j ↦ f j x) k) U := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp only [newtonCoeff]; exact contDiffOn_const
    · simp only [newtonCoeff]
      exact contDiffOn_const.mul <| ContDiffOn.sum fun j _ ↦ (ih (k - j) (by omega)).mul (hf (j +
        1))

private lemma contDiff_circleMap_real (cc : ℂ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleMap cc R) := by
  have heq : circleMap cc R = fun θ : ℝ ↦ cc + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    funext fun θ ↦ by simp [circleMap]
  rw [heq]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    ((contDiff_id : ContDiff ℂ (⊤ : ℕ∞) id).cexp).restrict_scalars ℝ
  have hof : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) :=
    Complex.ofRealCLM.contDiff.of_le le_top
  exact contDiff_const.add <| contDiff_const.mul <| hexp.comp <| hof.mul contDiff_const

/-- There exists an open neighborhood `U` of the closed unit hemisphere on which `plusFactorPoly`
has constant degree `m`, stays nonzero on the fixed upper-half-plane circle, and has smooth
(`C^∞`) coefficients. -/
theorem exists_open_nhds_hemisphere_contDiffOn_plusFactorPoly_coeff {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {R₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbounds : ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
      ‖η‖ ^ 2 + μ ^ 2 = 1 → 0 ≤ μ →
      ∀ τ : ℂ, (halfSpaceSymbolPoly m c η μ).eval τ = 0 → ‖τ‖ ≤ R₀ ∧ c₀ ≤ |τ.im|) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d) × ℝ),
      IsOpen U ∧
      {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2} ⊆ U ∧
      (∀ p ∈ U, ∀ z ∈ Metric.sphere (upperHalfPlaneCircleCenter R₀ c₀)
        (upperHalfPlaneCircleRadius R₀ c₀),
          (halfSpaceSymbolPoly m c p.1 p.2).eval z ≠ 0 ∧
            (plusFactorPoly m c p.1 p.2).eval z ≠ 0) ∧
      (∀ p ∈ U, (plusFactorPoly m c p.1 p.2).natDegree = m) ∧
      (∀ r : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (plusFactorPoly m c p.1 p.2).coeff r) U) := by
  classical
  obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticOn_def _ _ _).1 hc
  set cc := upperHalfPlaneCircleCenter R₀ c₀
  set R := upperHalfPlaneCircleRadius R₀ c₀
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos hc₀
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}
  let R_big : ℝ := max (2 * ((R₀ ^ 2 + c₀ ^ 2) / c₀) + 1)
    (1 + ((∑ α ∈ multiIndicesEq (d + 1) (2 * m), ‖c α‖) * 2 ^ (2 * m) + 2 ^ (2 * m)) / lam)
  let B : Set ℂ := Metric.closedBall (0 : ℂ) R_big ∩ (Metric.ball cc R)ᶜ ∩ {z : ℂ | 0 ≤ z.im}
  have hB_compact : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) R_big).of_isClosed_subset
      ((isClosed_closedBall.inter isOpen_ball.isClosed_compl).inter
        (isClosed_le continuous_const Complex.continuous_im)) fun _ h ↦ h.1.1
  have hsp_sub_B : Metric.sphere cc R ⊆ B := fun z hz ↦ by
    have hle1 : 2 * ((R₀ ^ 2 + c₀ ^ 2) / c₀) + 1 ≤ R_big := le_max_left _ _
    have hzn := norm_le_of_mem_upperHalfPlaneSphere hc₀ hz
    have him := im_ge_of_mem_upperHalfPlaneClosedBall (Metric.sphere_subset_closedBall hz)
    refine ⟨⟨?_, by simp [Metric.mem_ball, Metric.mem_sphere.1 hz]⟩,
      show (0 : ℝ) ≤ z.im by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hzn.trans (by linarith)
  have hS_no_B : ∀ p ∈ S, ∀ z ∈ B, (halfSpaceSymbolPoly m c p.1 p.2).eval z ≠ 0 := by
    intro p hp z hz h0
    have ⟨hnorm, him_abs⟩ := hbounds p.1 p.2 hp.1 hp.2 z h0
    have hz2 : 0 ≤ z.im := hz.2
    have him_pos : 0 < z.im := by
      rcases eq_or_lt_of_le hz2 with heq | hlt
      · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [← heq])] at h0
        exact absurd h0 (halfSpaceSymbolPoly_eval_real_ne_zero hc (by linarith [hp.1]) z.re)
      · exact hlt
    exact hz.1.2 (mem_upperHalfPlaneBall_of_bounds hc₀ hnorm
      (by rwa [abs_of_pos him_pos] at him_abs))
  have hSB_ne : (S ×ˢ B).Nonempty :=
    ⟨((0, 1), cc + (R : ℂ)), ⟨by simp, zero_le_one⟩,
      hsp_sub_B (by simp [abs_of_pos hR])⟩
  obtain ⟨q₀, hq₀, hq₀_min⟩ := ((isCompact_unitHemisphere d).prod hB_compact).exists_isMinOn hSB_ne
    (continuous_norm.comp (continuous_halfSpaceSymbolPoly_eval m c)).continuousOn
  let δB : ℝ := ‖(halfSpaceSymbolPoly m c q₀.1.1 q₀.1.2).eval q₀.2‖
  have hδB : 0 < δB := norm_pos_iff.2 (hS_no_B q₀.1 hq₀.1 q₀.2 hq₀.2)
  have huc := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ) 2).prod
    hB_compact).uniformContinuousOn_of_continuous
      (continuous_halfSpaceSymbolPoly_eval m c).continuousOn
  obtain ⟨ε₀, hε₀, huc_bound⟩ := Metric.uniformContinuousOn_iff.1 huc (δB / 2) (by linarith)
  let ε : ℝ := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Metric.thickening ε S
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hU_norm2 : ∀ p ∈ U, ‖p.1‖ ≤ 2 ∧ |p.2| ≤ 2 := fun p hp ↦ by
    obtain ⟨p₀, hp₀, hd⟩ := Metric.mem_thickening_iff.1 hp
    have hd' : dist p p₀ < 1 / 2 := hd.trans_le (min_le_right _ _)
    have hd1 : ‖p.1 - p₀.1‖ ≤ dist p p₀ := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - p₀.2| ≤ dist p p₀ := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hp₀1 : ‖p₀.1‖ ≤ 1 := by nlinarith [sq_nonneg p₀.2, norm_nonneg p₀.1, hp₀.1]
    have hp₀2 : |p₀.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖p₀.1‖, hp₀.1]
    exact ⟨by linarith [norm_sub_norm_le p.1 p₀.1], by linarith [abs_sub_abs_le_abs_sub p.2 p₀.2]⟩
  have hU_no_B : ∀ p ∈ U, ∀ z ∈ B, (halfSpaceSymbolPoly m c p.1 p.2).eval z ≠ 0 := by
    intro p hp z hz h0
    obtain ⟨p₀, hp₀, hd⟩ := Metric.mem_thickening_iff.1 hp
    have hpK : (p, z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ) 2 ×ˢ B := ⟨by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨(hU_norm2 p hp).1, by simpa [Real.norm_eq_abs] using (hU_norm2 p hp).2⟩, hz⟩
    have hp₀K : (p₀, z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ) 2 ×ˢ B := ⟨by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨by nlinarith [sq_nonneg p₀.2, norm_nonneg p₀.1, hp₀.1],
        by rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg ‖p₀.1‖, hp₀.1]⟩, hz⟩
    have hdist : dist (p, z) (p₀, z) < ε₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd.trans_le (min_le_left _ _)
    have hdiff := huc_bound (p, z) hpK (p₀, z) hp₀K hdist
    rw [Complex.dist_eq, h0, zero_sub, norm_neg] at hdiff
    have hge : δB ≤ ‖(halfSpaceSymbolPoly m c p₀.1 p₀.2).eval z‖ :=
      hq₀_min (show (p₀, z) ∈ S ×ˢ B from ⟨hp₀, hz⟩)
    linarith
  have hU_filter : ∀ p ∈ U,
      (halfSpaceSymbolPoly m c p.1 p.2).roots.filter (fun r : ℂ ↦ 0 < r.im) =
        (halfSpaceSymbolPoly m c p.1 p.2).roots.filter (· ∈ Metric.ball cc R) := fun p hp ↦ by
    refine Multiset.filter_congr fun r hr ↦ ?_
    have h0 : (halfSpaceSymbolPoly m c p.1 p.2).eval r = 0 :=
      (Polynomial.mem_roots (halfSpaceSymbolPoly_ne_zero hm hc p.1 p.2)).1 hr
    have hnr : ‖r‖ ≤ R_big := (norm_root_halfSpaceSymbolPoly_le hm hlam
      (fun ξ ↦ hbound 0 (Set.mem_univ 0) ξ) (by norm_num)
        (hU_norm2 p hp).1 (hU_norm2 p hp).2 h0).trans
      (le_max_right _ _)
    refine ⟨fun hpos ↦ by_contra fun hnb ↦
      hU_no_B p hp r ⟨⟨by simpa [Metric.mem_closedBall] using hnr, hnb⟩, hpos.le⟩ h0,
      fun hball ↦ by
        linarith [im_ge_of_mem_upperHalfPlaneClosedBall (Metric.ball_subset_closedBall hball)]⟩
  have hcont_deriv_U : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
      (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval q.2) := by
    have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
        (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval q.2) =
        fun q ↦ ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          c α * (∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) *
            ((α (Fin.last d) : ℂ) * q.2 ^ (α (Fin.last d) - 1)) :=
      funext fun q ↦ halfSpaceSymbolPoly_derivative_eval m c q.1.1 q.1.2 q.2
    rw [heq]; fun_prop
  have hU_card : ∀ p ∈ U,
      ((halfSpaceSymbolPoly m c p.1 p.2).roots.filter fun r : ℂ ↦ 0 < r.im).card = m := by
    intro p hp
    obtain ⟨p₀, hp₀, hmem⟩ := Metric.mem_thickening_iff.1 hp
    let γ : ℝ → EuclideanSpace ℝ (Fin d) × ℝ := fun t ↦ (1 - t) • p₀ + t • p
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ⟨ht0, ht1⟩ ↦
      Metric.mem_thickening_iff.2 ⟨p₀, hp₀, (convex_ball p₀ ε)
        (Metric.mem_ball_self hε) hmem (by linarith) ht0 (by ring)⟩
    have hcard := card_roots_ball_eq_of_homotopy (P :=
      fun t ↦ halfSpaceSymbolPoly m c (γ t).1 (γ t).2)
      hR (fun t _ ↦ halfSpaceSymbolPoly_ne_zero hm hc (γ t).1 (γ t).2)
      (fun t ht z hz ↦ hU_no_B (γ t) (hγ_mem t ht) z (hsp_sub_B hz))
      ((continuous_halfSpaceSymbolPoly_eval m c).comp
        ((by fun_prop : Continuous γ).prodMap continuous_id)).continuousOn
      (hcont_deriv_U.comp ((by fun_prop : Continuous γ).prodMap continuous_id)).continuousOn
    rw [← hU_filter (γ 1) (hγ_mem 1 ⟨zero_le_one, le_rfl⟩),
      ← hU_filter (γ 0) (hγ_mem 0 ⟨le_rfl, zero_le_one⟩)] at hcard
    simp only [γ, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at hcard
    exact hcard.trans (card_upperRoots_halfSpaceSymbolPoly hm hc hp₀.1)
  let powSum : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun k p ↦
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(cc, R), z ^ k * ((halfSpaceSymbolPoly m c p.1 p.2).derivative.eval z /
        (halfSpaceSymbolPoly m c p.1 p.2).eval z)
  have hcm : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      circleMap cc R q.2) := (contDiff_circleMap_real cc R).comp contDiff_snd
  have hηc : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (q.1.1 i : ℂ)) := fun i ↦
    (Complex.ofRealCLM.contDiff.of_le le_top).comp
      (((EuclideanSpace.proj (𝕜 :=
        ℝ) i).contDiff.of_le le_top).comp (contDiff_fst.comp contDiff_fst))
  have hcd_prod : ∀ α : MultiIndex (d + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        ∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) := fun α ↦ by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact ((hηc a).pow _).mul ih
  have hcd_eval : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (halfSpaceSymbolPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2)) := by
    rw [show (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        (halfSpaceSymbolPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2)) =
        fun q ↦ ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          c α * (∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) *
            (circleMap cc R q.2) ^ (α (Fin.last d)) +
          (q.1.2 : ℂ) ^ (2 * m) from funext fun q ↦ halfSpaceSymbolPoly_eval m c q.1.1 q.1.2 _]
    exact (ContDiff.sum fun α _ ↦ (contDiff_const.mul (hcd_prod α)).mul (hcm.pow _)).add
      (((Complex.ofRealCLM.contDiff.of_le le_top).comp (contDiff_snd.comp contDiff_fst)).pow _)
  have hcd_deriv : ContDiff ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval (circleMap cc R q.2)) := by
    rw [show (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval (circleMap cc R q.2)) =
        fun q ↦ ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          c α * (∏ i : Fin d, (q.1.1 i : ℂ) ^ (α i.castSucc)) *
            ((α (Fin.last d) : ℂ) * (circleMap cc R q.2) ^ (α (Fin.last d) - 1)) from
      funext fun q ↦ halfSpaceSymbolPoly_derivative_eval m c q.1.1 q.1.2 _]
    exact ContDiff.sum fun α _ ↦
      (contDiff_const.mul (hcd_prod α)).mul (contDiff_const.mul (hcm.pow _))
  have hpowSum_smooth : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (powSum k) U := fun k ↦ by
    refine contDiffOn_const.mul ?_
    let f : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ → ℂ := fun p θ ↦
      (circleMap 0 R θ * Complex.I) * (circleMap cc R θ) ^ k *
        ((halfSpaceSymbolPoly m c p.1 p.2).derivative.eval (circleMap cc R θ) /
          (halfSpaceSymbolPoly m c p.1 p.2).eval (circleMap cc R θ))
    have heq : (fun p ↦ ∮ z in C(cc, R), z ^ k *
        ((halfSpaceSymbolPoly m c p.1 p.2).derivative.eval z /
          (halfSpaceSymbolPoly m c p.1 p.2).eval z)) =
        fun p ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f p θ :=
      funext fun p ↦ by simp only [circleIntegral, f, deriv_circleMap, smul_eq_mul, mul_assoc]
    rw [heq]
    have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z⁻¹) ({(0 : ℂ)}ᶜ : Set ℂ) :=
      ((contDiffOn_id : ContDiffOn ℂ (⊤ : ℕ∞) id ({(0 : ℂ)}ᶜ : Set ℂ)).inv
        fun _ hz ↦ Set.mem_compl_singleton_iff.1 hz).restrict_scalars ℝ
    have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval (circleMap cc R q.2) /
          (halfSpaceSymbolPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2))
        (U ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
      have heq_div : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval (circleMap cc R q.2) /
            (halfSpaceSymbolPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2)) =
          fun q ↦ (halfSpaceSymbolPoly m c q.1.1 q.1.2).derivative.eval (circleMap cc R q.2) *
            ((halfSpaceSymbolPoly m c q.1.1 q.1.2).eval (circleMap cc R q.2))⁻¹ :=
        funext fun q ↦ div_eq_mul_inv _ _
      rw [heq_div]
      exact hcd_deriv.contDiffOn.mul
        (hinv_cd.comp (hcd_eval.contDiffOn (s := U ×ˢ Set.uIcc 0 (2 * Real.pi))) fun q hq ↦
          Set.mem_compl_singleton_iff.2 <|
            hU_no_B q.1 hq.1 (circleMap cc R q.2) (hsp_sub_B (circleMap_mem_sphere cc hR.le q.2)))
    have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (U ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      ((((contDiff_circleMap_real 0 R).comp contDiff_snd).mul contDiff_const).mul
        (hcm.pow k)).contDiffOn.mul hdiv
    exact hf_cd.parametric_intervalIntegral hU_open
  refine ⟨U, hU_open, Metric.self_subset_thickening hε S, ?_, ?_, ?_⟩
  · intro p hp z hz
    have hq := hU_no_B p hp z (hsp_sub_B hz)
    refine ⟨hq, fun h0 ↦ hq ?_⟩
    obtain ⟨q', hq'⟩ := plusFactorPoly_dvd m c p.1 p.2
    rw [hq', Polynomial.eval_mul, h0, zero_mul]
  · intro p hp
    rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), plusFactorPoly_roots]
    exact hU_card p hp
  · intro r
    by_cases hr : r ≤ m
    · refine (contDiffOn_newtonCoeff hpowSum_smooth (m - r)).congr fun p hp ↦ ?_
      have hcard := hU_card p hp
      have hpow_eq : ∀ j, powSum j p =
          (((halfSpaceSymbolPoly m c p.1 p.2).roots.filter fun r : ℂ ↦ 0 < r.im).map
            (· ^ j)).sum := fun j ↦ by
        have h := circleIntegral_pow_mul_deriv_div_eq_sum_roots
          (halfSpaceSymbolPoly_ne_zero hm hc p.1 p.2) hR
          (fun z hz ↦ hU_no_B p hp z (hsp_sub_B hz)) j
        simpa only [powSum, ← hU_filter p hp] using h
      have hnewton : newtonCoeff (fun j ↦ powSum j p) (m - r) =
          (revProd ((halfSpaceSymbolPoly m c p.1 p.2).roots.filter fun r : ℂ ↦ 0 < r.im)).coeff
            (m - r) := by rw [coeff_revProd_eq_newtonCoeff]; congr 1; funext j; exact hpow_eq j
      rw [plusFactorPoly_def, hnewton,
        ← coeff_prod_X_sub_C_eq_revProd _ (by rw [hcard]; omega), hcard, Nat.sub_sub_self hr]
    · refine contDiffOn_const.congr fun p hp ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), plusFactorPoly_roots,
        hU_card p hp]; omega

/-- Dual polynomials `Q_j(τ) = (-i)^j ∑_{s=0}^{m - 1 - j} a_{j + 1 + s} τ^s` associated to the
monic upper-half-plane factor `plusFactorPoly(τ) = ∑_{r=0}^m a_r τ^r`. -/
def dualPoly {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (j : Fin m) : Polynomial ℂ :=
  Polynomial.C ((-Complex.I) ^ (j : ℕ)) *
    ∑ s ∈ Finset.range (m - (j : ℕ)),
      Polynomial.C ((plusFactorPoly m c η μ).coeff ((j : ℕ) + 1 + s)) * Polynomial.X ^ s

theorem dualPoly_def {d : ℕ} (m : ℕ) (c : MultiIndex (d + 1) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (j : Fin m) :
    dualPoly m c η μ j =
      Polynomial.C ((-Complex.I) ^ (j : ℕ)) *
        ∑ s ∈ Finset.range (m - (j : ℕ)),
          Polynomial.C ((plusFactorPoly m c η μ).coeff ((j : ℕ) + 1 + s)) * Polynomial.X ^ s := by
  rfl

private lemma circleIntegral_poly_div_eq_of_roots_mem_ball {P A : Polynomial ℂ} (hP : P ≠ 0)
    {c₁ c₂ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (h1 : ∀ r ∈ P.roots, r ∈ Metric.ball c₁ R₁) (h2 : ∀ r ∈ P.roots, r ∈ Metric.ball c₂ R₂) :
    ∮ z in C(c₁, R₁), A.eval z / P.eval z = ∮ z in C(c₂, R₂), A.eval z / P.eval z := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P A with
  | ind n ih =>
    rcases n with _ | n
    · have hd : Differentiable ℂ (fun z : ℂ ↦ A.eval z / P.eval z) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn]; simp only [Polynomial.eval_C]
        exact A.differentiable.div_const _
      rw [hd.differentiableOn.diffContOnCl.circleIntegral_eq_zero hR₁.le,
        hd.differentiableOn.diffContOnCl.circleIntegral_eq_zero hR₂.le]
    · obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root P (by
        rw [Polynomial.degree_eq_natDegree hP, hn]; norm_cast)
      have hr_mem : r ∈ P.roots := (Polynomial.mem_roots hP).2 hr_root
      set k := P.rootMultiplicity r
      have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hP).2 hr_root
      obtain ⟨P₂, hP₂⟩ := Polynomial.pow_rootMultiplicity_dvd P r
      have hP₂_ne : P₂ ≠ 0 := right_ne_zero_of_mul (hP₂ ▸ hP)
      have hndvd : ¬ (Polynomial.X - Polynomial.C r) ∣ P₂ := fun ⟨Q, hQ⟩ ↦ by
        have hle := (Polynomial.le_rootMultiplicity_iff hP).2 ⟨Q, by rw [hP₂, hQ, pow_succ]; ring⟩
        omega
      obtain ⟨U, V, hUV⟩ :=
        ((Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.2 hndvd).pow_left (m := k)
      have hdeg2 : P₂.natDegree < n + 1 := by
        have hmul := Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero r)) hP₂_ne
        rw [← hP₂, hn, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
          mul_one] at hmul; omega
      have hroots2 : ∀ w ∈ P₂.roots, w ∈ P.roots := fun w hw ↦
        (Polynomial.mem_roots hP).2 (show P.eval w = 0 by
          rw [hP₂, Polynomial.eval_mul, (Polynomial.mem_roots hP₂_ne).1 hw, mul_zero])
      have hsplit_int : ∀ {cc : ℂ} {R : ℝ} (_hR : 0 < R),
          (∀ w ∈ P.roots, w ∈ Metric.ball cc R) →
          ∮ z in C(cc, R), A.eval z / P.eval z =
            (∮ z in C(cc, R), (A * U).eval z / P₂.eval z) +
            (2 * Real.pi * Complex.I / ((k - 1).factorial : ℂ)) *
              iteratedDeriv (k - 1) (fun z ↦ (A * V).eval z) r := by
        intro cc R hR hball
        have hnoP : ∀ z ∈ Metric.sphere cc R, P.eval z ≠ 0 := fun z hz h0 ↦ by
          linarith [Metric.mem_ball.1 (hball z ((Polynomial.mem_roots hP).2 h0)),
            Metric.mem_sphere.1 hz]
        have hnoP₂ : ∀ z ∈ Metric.sphere cc R, P₂.eval z ≠ 0 := fun z hz h0 ↦
          hnoP z hz (by rw [hP₂, Polynomial.eval_mul, h0, mul_zero])
        have hnor : ∀ z ∈ Metric.sphere cc R, z - r ≠ 0 := fun z hz h0 ↦
          hnoP z hz (by rw [sub_eq_zero.1 h0]; exact hr_root)
        have hcongr : ∮ z in C(cc, R), A.eval z / P.eval z =
            ∮ z in C(cc, R), ((A * U).eval z / P₂.eval z +
              (1 / (z - r) ^ ((k - 1) + 1)) • (A * V).eval z) := by
          refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
          have huvz : U.eval z * (z - r) ^ k + V.eval z * P₂.eval z = 1 := by
            simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] using
              congrArg (Polynomial.eval z) hUV
          have hPz : P.eval z = (z - r) ^ k * P₂.eval z := by
            rw [hP₂]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]; rfl
          rw [hPz, smul_eq_mul, show (k - 1) + 1 = k by omega]
          field_simp [pow_ne_zero k (hnor z hz), hnoP₂ z hz]
          rw [Polynomial.eval_mul, Polynomial.eval_mul]
          linear_combination A.eval z * huvz.symm
        have hint1 : CircleIntegrable (fun z : ℂ ↦ (A * U).eval z / P₂.eval z) cc R :=
          ContinuousOn.circleIntegrable hR.le <|
            (A * U).continuous.continuousOn.div P₂.continuous.continuousOn hnoP₂
        have hint2 : CircleIntegrable
            (fun z : ℂ ↦ (1 / (z - r) ^ ((k - 1) + 1)) • (A * V).eval z) cc R :=
          ContinuousOn.circleIntegrable hR.le <|
            ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow ((k - 1) + 1))
              fun z hz ↦ pow_ne_zero _ (hnor z hz)).smul (A * V).continuous.continuousOn)
        rw [hcongr, circleIntegral.integral_add hint1 hint2]
        congr 1
        simpa [smul_eq_mul] using ((A * V).differentiable.differentiableOn
          (s := Metric.closedBall cc R)).circleIntegral_one_div_sub_pow_smul (k -
            1) (hball r hr_mem)
      rw [hsplit_int hR₁ h1, hsplit_int hR₂ h2,
        ih P₂.natDegree hdeg2 hP₂_ne (fun w hw ↦ h1 w (hroots2 w hw))
          (fun w hw ↦ h2 w (hroots2 w hw)) rfl]

/-- Contour biorthogonality identity for the dual polynomials `dualPoly` against `plusFactorPoly`:
`(2πi)⁻¹ ∮ (i z)^ℓ Q_j(z) / P_+(z) dz = δ_{ℓ j}` for all `0 ≤ ℓ, j < m`. -/
theorem circleIntegral_dualPoly_div_plusFactorPoly {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {R₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbounds : ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
      ‖η‖ ^ 2 + μ ^ 2 = 1 → 0 ≤ μ →
      ∀ τ : ℂ, (halfSpaceSymbolPoly m c η μ).eval τ = 0 → ‖τ‖ ≤ R₀ ∧ c₀ ≤ |τ.im|)
    {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hS : ‖η‖ ^ 2 + μ ^ 2 = 1) (hμ : 0 ≤ μ)
    {ℓ : ℕ} (hℓ : ℓ < m) (j : Fin m) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(upperHalfPlaneCircleCenter R₀ c₀, upperHalfPlaneCircleRadius R₀ c₀),
        (Complex.I * z) ^ ℓ * (dualPoly m c η μ j).eval z /
          (plusFactorPoly m c η μ).eval z =
      if ℓ = (j : ℕ) then 1 else 0 := by
  set cc := upperHalfPlaneCircleCenter R₀ c₀
  set R := upperHalfPlaneCircleRadius R₀ c₀
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos hc₀
  set P := plusFactorPoly m c η μ
  have hP_mon : P.Monic := plusFactorPoly_monic m c η μ
  have hP_ne : P ≠ 0 := hP_mon.ne_zero
  have hP_deg : P.natDegree = m := plusFactorPoly_natDegree hm hc hS
  have hP_roots_norm : ∀ r ∈ P.roots, ‖r‖ ≤ R₀ ∧ c₀ ≤ r.im := fun r hr ↦ by
    rw [plusFactorPoly_roots, Multiset.mem_filter] at hr
    have ⟨hnr, him_abs⟩ := hbounds η μ hS hμ r
      ((Polynomial.mem_roots (halfSpaceSymbolPoly_ne_zero hm hc η μ)).1 hr.1)
    exact ⟨hnr, by rwa [abs_of_pos hr.2] at him_abs⟩
  have hP_roots_ball : ∀ r ∈ P.roots, r ∈ Metric.ball cc R := fun r hr ↦
    mem_upperHalfPlaneBall_of_bounds hc₀ (hP_roots_norm r hr).1 (hP_roots_norm r hr).2
  let Qj : Polynomial ℂ := ∑ s ∈ Finset.range (m - (j : ℕ)),
    Polynomial.C (P.coeff ((j : ℕ) + 1 + s)) * Polynomial.X ^ s
  let Rj : Polynomial ℂ :=
    ∑ r ∈ Finset.range ((j : ℕ) + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r
  have hPQ : Polynomial.X ^ ((j : ℕ) + 1) * Qj + Rj = P := by
    have hsum : P = ∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
      conv_lhs => rw [P.as_sum_range, hP_deg]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hsum, show m + 1 = ((j : ℕ) + 1) + (m - (j : ℕ)) by omega, Finset.sum_range_add, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_add]; ring
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  suffices hcore : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(cc, R), z ^ ℓ * Qj.eval z / P.eval z = if ℓ = (j : ℕ) then 1 else 0 by
    have hpull : ∮ z in C(cc, R), (Complex.I * z) ^ ℓ * (dualPoly m c η μ j).eval z / P.eval z =
        (Complex.I ^ ℓ * (-Complex.I) ^ (j : ℕ)) * ∮ z in C(cc, R),
          z ^ ℓ * Qj.eval z / P.eval z := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
      rw [dualPoly_def, Polynomial.eval_mul, Polynomial.eval_C, mul_pow]; ring
    rw [hpull, show (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((Complex.I ^ ℓ * (-Complex.I) ^ (j : ℕ)) *
        ∮ z in C(cc, R), z ^ ℓ * Qj.eval z / P.eval z) =
        (Complex.I ^ ℓ * (-Complex.I) ^ (j : ℕ)) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(cc, R), z ^ ℓ * Qj.eval z / P.eval z) by ring,
      hcore]
    split_ifs with heq
    · subst heq; rw [mul_one, ← mul_pow]; simp
    · simp
  let I_val : ℂ := ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(cc, R), z ^ ℓ * Qj.eval z / P.eval z) - (if ℓ = (j : ℕ) then 1 else 0)
  suffices hI0 : I_val = 0 by exact sub_eq_zero.1 hI0
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hc₀ (by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP_ne, hP_deg]; norm_cast; omega)
    have ⟨hnr, him⟩ := hP_roots_norm r ((Polynomial.mem_roots hP_ne).2 hr)
    linarith [Complex.abs_im_le_norm r, abs_of_pos (lt_of_lt_of_le hc₀ him)])
  have hlarge : ∀ R' : ℝ, 2 * R₀ + 1 < R' →
      I_val = -(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, R'), z ^ ℓ * Rj.eval z / (z ^ ((j : ℕ) + 1) * P.eval z) := by
    intro R' hR'
    have hR'_pos : 0 < R' := by linarith
    have hP_ball' : ∀ r ∈ P.roots, r ∈ Metric.ball (0 : ℂ) R' := fun r hr ↦ by
      rw [Metric.mem_ball, dist_zero_right]; linarith [(hP_roots_norm r hr).1]
    have heq_circ : ∮ z in C(cc, R), z ^ ℓ * Qj.eval z / P.eval z =
        ∮ z in C(0, R'), z ^ ℓ * Qj.eval z / P.eval z := by
      have h := circleIntegral_poly_div_eq_of_roots_mem_ball (A := Polynomial.X ^ ℓ * Qj) hP_ne
        hR hR'_pos hP_roots_ball hP_ball'
      simp_rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h; exact h
    have hnoP' : ∀ z ∈ Metric.sphere (0 : ℂ) R', P.eval z ≠ 0 := fun z hz h0 ↦ by
      linarith [Metric.mem_ball.1 (hP_ball' z ((Polynomial.mem_roots hP_ne).2 h0)),
        Metric.mem_sphere.1 hz]
    have hnoz' : ∀ z ∈ Metric.sphere (0 : ℂ) R', z ≠ 0 := fun z hz h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
    have hcongr : ∮ z in C(0, R'), z ^ ℓ * Qj.eval z / P.eval z =
        ∮ z in C(0, R'), (z ^ ℓ / z ^ ((j : ℕ) + 1) -
          z ^ ℓ * Rj.eval z / (z ^ ((j : ℕ) + 1) * P.eval z)) := by
      refine circleIntegral.integral_congr hR'_pos.le fun z hz ↦ ?_
      have hPQz : z ^ ((j : ℕ) + 1) * Qj.eval z + Rj.eval z = P.eval z := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X] using
          congrArg (Polynomial.eval z) hPQ
      have h1 := pow_ne_zero ((j : ℕ) + 1) (hnoz' z hz)
      have h2 := hnoP' z hz
      rw [div_sub_div _ _ h1 (mul_ne_zero h1 h2),
        div_eq_div_iff h2 (mul_ne_zero h1 (mul_ne_zero h1 h2)),
        ← hPQz]
      ring
    have hint1 : CircleIntegrable (fun z : ℂ ↦ z ^ ℓ / z ^ ((j : ℕ) + 1)) 0 R' :=
      ContinuousOn.circleIntegrable hR'_pos.le <|
        (continuous_pow ℓ).continuousOn.div (continuous_pow ((j : ℕ) + 1)).continuousOn
          fun z hz ↦ pow_ne_zero _ (hnoz' z hz)
    have hint2 : CircleIntegrable
        (fun z : ℂ ↦ z ^ ℓ * Rj.eval z / (z ^ ((j : ℕ) + 1) * P.eval z)) 0 R' :=
      ContinuousOn.circleIntegrable hR'_pos.le <|
        ((continuous_pow ℓ).continuousOn.mul Rj.continuous.continuousOn).div
          ((continuous_pow ((j : ℕ) + 1)).continuousOn.mul P.continuous.continuousOn)
          fun z hz ↦ mul_ne_zero (pow_ne_zero _ (hnoz' z hz)) (hnoP' z hz)
    have hmain_int : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, R'), z ^ ℓ / z ^ ((j : ℕ) + 1) = if ℓ = (j : ℕ) then 1 else 0 := by
      rcases lt_trichotomy ℓ (j : ℕ) with hlt | heq | hgt
      · rw [ite_eq_right_iff.2 (by omega)]
        have hcongr1 : ∮ z in C(0, R'), z ^ ℓ / z ^ ((j : ℕ) + 1) =
            ∮ z in C(0, R'), (1 / (z - 0) ^ (((j : ℕ) - ℓ) + 1)) • (1 : ℂ) := by
          refine circleIntegral.integral_congr hR'_pos.le fun z hz ↦ ?_
          simp only [sub_zero, smul_eq_mul, mul_one, one_div]
          rw [show (j : ℕ) + 1 = ℓ + (((j : ℕ) - ℓ) + 1) by omega, pow_add]
          field_simp [pow_ne_zero ℓ (hnoz' z hz)]
        rw [hcongr1, (differentiableOn_const (1 : ℂ)).circleIntegral_one_div_sub_center_pow_smul
          hR'_pos ((j : ℕ) - ℓ), show iteratedDeriv ((j : ℕ) - ℓ) (fun _ : ℂ ↦ (1 : ℂ)) 0 =
            0 from by
          rw [show (j : ℕ) - ℓ = ((j : ℕ) - ℓ - 1) + 1 by omega, iteratedDeriv_succ']; simp]; simp
      · rw [heq, ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
        have hcongr1 : ∮ z in C(0, R'), z ^ (j : ℕ) / z ^ ((j : ℕ) + 1) =
            ∮ z in C(0, R'), (z - 0)⁻¹ := circleIntegral.integral_congr hR'_pos.le fun z hz ↦ by
          rw [sub_zero, pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ (hnoz' z hz)),
            one_div]
        rw [hcongr1, circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hR'_pos),
          inv_mul_cancel₀ h2piI]
      · rw [ite_eq_right_iff.2 (by omega)]
        have hcongr1 : ∮ z in C(0, R'), z ^ ℓ / z ^ ((j : ℕ) + 1) =
            ∮ z in C(0, R'), z ^ (ℓ - ((j : ℕ) + 1)) :=
              circleIntegral.integral_congr hR'_pos.le fun z hz ↦ by
          conv_lhs => rw [show ℓ = ((j : ℕ) + 1) + (ℓ - ((j : ℕ) + 1)) by omega]
          rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (hnoz' z hz))]
        rw [hcongr1, (differentiable_pow _).differentiableOn.diffContOnCl.circleIntegral_eq_zero
          hR'_pos.le, mul_zero]
    dsimp only [I_val]
    rw [heq_circ, hcongr, circleIntegral.integral_sub hint1 hint2, mul_sub, hmain_int]; ring
  let MR : ℝ := ∑ r ∈ Finset.range ((j : ℕ) + 1), ‖P.coeff r‖
  let C_b : ℝ := 2 ^ m * MR
  have hI_le : ∀ R' : ℝ, 2 * R₀ + 1 < R' → ‖I_val‖ ≤ C_b / R' := by
    intro R' hR'
    have hR'_gt1 : 1 < R' := by linarith
    rw [hlarge R' hR', norm_mul, norm_neg, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) R',
        ‖z ^ ℓ * Rj.eval z / (z ^ ((j : ℕ) + 1) * P.eval z)‖ ≤ C_b / R' ^ 2 := by
      intro z hz
      have hzn : ‖z‖ = R' := by simpa [Metric.mem_sphere] using hz
      have hRj_le : ‖Rj.eval z‖ ≤ MR * R' ^ (j : ℕ) := by
        rw [show Rj.eval z = ∑ r ∈ Finset.range ((j : ℕ) + 1), P.coeff r * z ^ r by
          rw [← Polynomial.coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp]
        refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr ↦ ?_; rw [norm_mul, norm_pow, hzn]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hR'_gt1.le (Nat.le_of_lt_succ (Finset.mem_range.1 hr))) (norm_nonneg _)
      have hP_ge : (R' / 2) ^ m ≤ ‖P.eval z‖ := by
        have hfac : P.eval z = (P.roots.map fun r ↦ z - r).prod := by
          have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
            (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
          rw [hP_mon.leadingCoeff, map_one, one_mul] at h
          conv_lhs => rw [← h]
          rw [← Polynomial.coe_evalRingHom, map_multiset_prod, Multiset.map_map]
          exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
        have hcards : P.roots.card = m := by
          rw [← hP_deg]
          exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
        rw [hfac, ← hcards]
        have hle_prod : ∀ s : Multiset ℂ, (∀ r ∈ s, R' / 2 ≤ ‖z - r‖) →
            (R' / 2) ^ s.card ≤ ‖(s.map fun r ↦ z - r).prod‖ := fun s ↦ by
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | @cons r s ih =>
            intro h
            simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
              norm_mul]
            exact mul_le_mul (h r (Multiset.mem_cons_self r s))
              (ih fun w hw ↦ h w (Multiset.mem_cons_of_mem hw)) (by positivity) (norm_nonneg _)
        exact hle_prod P.roots fun r hr ↦ by linarith [norm_sub_norm_le z r, (hP_roots_norm r hr).1]
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hzn]
      have hnum : R' ^ ℓ * ‖Rj.eval z‖ ≤ MR * R' ^ (ℓ + (j : ℕ)) :=
        (mul_le_mul_of_nonneg_left hRj_le (by positivity)).trans_eq (by rw [pow_add]; ring)
      have hden : (R' / 2) ^ m * R' ^ ((j : ℕ) + 1) ≤ R' ^ ((j : ℕ) + 1) * ‖P.eval z‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hP_ge (by positivity)
      calc R' ^ ℓ * ‖Rj.eval z‖ / (R' ^ ((j : ℕ) + 1) * ‖P.eval z‖)
          ≤ (MR * R' ^ (ℓ + (j : ℕ))) / ((R' / 2) ^ m * R' ^ ((j : ℕ) + 1)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = C_b / R' ^ (m + 1 - ℓ) := by
            have hpow_eq : R' ^ m * R' ^ ((j : ℕ) + 1) = R' ^ (ℓ + (j : ℕ)) * R' ^ (m + 1 - ℓ) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [div_pow, div_mul_eq_mul_div, hpow_eq, show C_b = 2 ^ m * MR from rfl]
            field_simp [show R' ≠ 0 by linarith]
        _ ≤ C_b / R' ^ 2 := by
            gcongr
            · exact hR'_gt1.le
            · omega
    have hint_le :=
      circleIntegral.norm_integral_le_of_norm_le_const (by linarith : (0 : ℝ) ≤ R') hpt
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R'), z ^ ℓ * Rj.eval z / (z ^ ((j : ℕ) + 1) * P.eval z)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R' * (C_b / R' ^ 2)) := by gcongr
      _ = C_b / R' := by field_simp [Real.pi_ne_zero, show R' ≠ 0 by linarith]
  by_contra hne
  have hpos : 0 < ‖I_val‖ := norm_pos_iff.2 hne
  let R' : ℝ := max (2 * R₀ + 1) (C_b / ‖I_val‖) + 1
  have hle := hI_le R' (by linarith [le_max_left (2 * R₀ + 1) (C_b / ‖I_val‖)])
  have hgt : C_b / ‖I_val‖ < R' := by linarith [le_max_right (2 * R₀ + 1) (C_b / ‖I_val‖)]
  have hR'_pos : 0 < R' := lt_of_le_of_lt (div_nonneg (by positivity) hpos.le) hgt
  have h1 : C_b < ‖I_val‖ * R' := by linarith [(div_lt_iff₀ hpos).1 hgt]
  have h2 : ‖I_val‖ * R' ≤ C_b := (le_div_iff₀ hR'_pos).1 hle
  linarith

end SpectralFactorAndDual


end HigherOrderElliptic

end
