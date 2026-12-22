/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Analysis.Complex.AnalyticBesov.QuadWeightBloch
import PaperLib.Analysis.Complex.AnalyticBesov.QuadWeightBoundary
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.TreilReduction
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Small-Bloch Blaschke Products

Develops finite rational-to-Blaschke realizations and the Aleksandrov–Anderson–Nicolau (1999)
existence theorem for infinite Blaschke products with arbitrarily small Bloch seminorm:

1. **Finite rational-to-Blaschke theorem (`Complex.finiteBlaschke_of_poly_add_pow`)**:
   if $P \in \mathbb{C}[z]$ has $\deg P \le K < M$ and $|P(z)| \le 1 / 2$ on
   $\overline{\mathbb{D}}$, then $(P(z) + z^M) / (1 + \sum_{j=0}^K \overline{p_j} z^{M - j})$
   agrees on $\overline{\mathbb{D}}$ with a finite Blaschke product of degree $M$.
2. **Aleksandrov–Anderson–Nicolau Theorem 2 (`Complex.exists_infinite_blaschke_seminorm_le`)**:
   for every $\varepsilon > 0$, there exists an infinite Blaschke sequence $\sigma : \mathbb{N} \to
   \mathbb{D} \setminus \{0\}$ whose Blaschke product $B_\sigma$ satisfies $|B_\sigma(0)| \ge 1/4$
   and $\|B_\sigma\|_{\mathscr{B}_0} \le \varepsilon$ (Bloch seminorm $\le \varepsilon$).

## Main declarations

* `Complex.finiteBlaschke_of_poly_add_pow`: finite rational-to-Blaschke representation for
  $P(z) + z^M$.
* `Complex.exists_infinite_blaschke_seminorm_le`: Aleksandrov–Anderson–Nicolau infinite Blaschke
  product with arbitrarily small Bloch seminorm and $|B(0)| \ge 1 / 4$.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open Filter Finset MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Finite Rational-to-Blaschke Theorem -/

section FiniteRationalToBlaschke

private lemma multiset_map_div_prod {A : Multiset ℂ} {num den : ℂ → ℂ}
    (hden : ∀ a ∈ A, den a ≠ 0) :
    (A.map fun a ↦ num a / den a).prod = (A.map num).prod / (A.map den).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons,
      ih fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb)]
    have ha : den a ≠ 0 := hden a (Multiset.mem_cons_self a s)
    field_simp [ha]

private lemma polynomial_eval_eq_sum_range {K : ℕ} (P : Polynomial ℂ) (hdeg : P.natDegree ≤ K)
    (z : ℂ) : P.eval z = ∑ j ∈ Finset.range (K + 1), P.coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

/-- **Finite rational-to-Blaschke theorem**: if `P : Polynomial ℂ` has degree at most `K < M` and
`‖P.eval z‖ ≤ 1 / 2` on `Metric.closedBall (0 : ℂ) 1`, then there exist `u : Circle` and
`A : Multiset ℂ` with `A.card = M` and `Complex.IsUnitDiscBlaschkeZeros A` such that
`blaschkeProduct u A z = (P.eval z + z ^ M) /`
`  (1 + ∑ j ∈ range (K + 1), star (P.coeff j) * z ^ (M - j))`
for all `z ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem finiteBlaschke_of_poly_add_pow {K M : ℕ} (hKM : K < M) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ K) (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P.eval z‖ ≤ 1 / 2) :
    ∃ (u : Circle) (A : Multiset ℂ), A.card = M ∧ IsUnitDiscBlaschkeZeros A ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        blaschkeProduct u A z =
          (P.eval z + z ^ M) /
            (1 + ∑ j ∈ Finset.range (K + 1), star (P.coeff j) * z ^ (M - j)) := by
  let N : Polynomial ℂ := Polynomial.X ^ M + P
  have hP_deg : P.degree < (M : WithBot ℕ) := by
    rcases eq_or_ne P 0 with rfl | hne
    · simp
    · rw [Polynomial.degree_eq_natDegree hne]
      exact_mod_cast hdeg.trans_lt hKM
  have hN_monic : N.Monic := Polynomial.monic_X_pow_add hP_deg
  have hN_natDeg : N.natDegree = M := by
    have hd : N.degree = (M : WithBot ℕ) := by
      rw [show N = Polynomial.X ^ M + P from rfl,
        Polynomial.degree_add_eq_left_of_degree_lt (by simpa using hP_deg)]
      simp
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hN_splits : N.Splits := IsAlgClosed.splits N
  have hcard : N.roots.card = M := by
    rw [Polynomial.splits_iff_card_roots.mp hN_splits, hN_natDeg]
  have hN_prod : ∀ z : ℂ, N.eval z = (N.roots.map fun a ↦ z - a).prod := fun z ↦ by
    simpa [Multiset.map_map, Function.comp_def] using
      hN_splits.eval_eq_prod_roots_of_monic hN_monic z
  have hA_zeros : IsUnitDiscBlaschkeZeros N.roots := by
    intro a ha
    by_contra! ha_ge
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let Q : Polynomial ℂ := ∑ j ∈ Finset.range (K + 1),
      Polynomial.C (P.coeff j) * Polynomial.X ^ (K - j)
    have hQ_eval : ∀ w : ℂ, w ≠ 0 → Q.eval w = w ^ K * P.eval w⁻¹ := fun w hw ↦ by
      rw [polynomial_eval_eq_sum_range P hdeg w⁻¹, Finset.mul_sum]
      change (Polynomial.evalRingHom w) Q = _
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [inv_pow, show w ^ K * (P.coeff j * (w ^ j)⁻¹) = P.coeff j * (w ^ K * (w ^ j)⁻¹) by ring]
      congr 1
      have hpow : w ^ K = w ^ (K - j) * w ^ j := by rw [← pow_add, Nat.sub_add_cancel hjK]
      rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hw), mul_one]
    have hQ_diff : DiffContOnCl ℂ (fun w ↦ Q.eval w) (ball (0 : ℂ) 1) :=
      ⟨Q.differentiable.differentiableOn, Q.continuous.continuousOn⟩
    have hQ_front : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖Q.eval w‖ ≤ 1 / 2 := fun w hw ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hwinv : w⁻¹ ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_inv, hw, inv_one]
      rw [hQ_eval w hw0, norm_mul, norm_pow, hw, one_pow, one_mul]
      exact hP w⁻¹ hwinv
    have hainv_cl : a⁻¹ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ ha_ge
    have hQ_le := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQ_diff hQ_front hainv_cl
    have hN_root : P.eval a + a ^ M = 0 := by
      have hr : N.IsRoot a := Polynomial.isRoot_of_mem_roots ha
      simpa [N, add_comm] using hr
    have hPa : P.eval a = -a ^ M := eq_neg_of_add_eq_zero_left hN_root
    have hQ_val : Q.eval a⁻¹ = -(a ^ (M - K)) := by
      rw [hQ_eval a⁻¹ (inv_ne_zero ha0), inv_inv, hPa, mul_neg]
      congr 1
      have hpow : a ^ M = a ^ K * a ^ (M - K) := by rw [← pow_add, Nat.add_sub_of_le hKM.le]
      rw [hpow, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero K ha0), one_mul]
    rw [hQ_val, norm_neg, norm_pow] at hQ_le
    have hge1 : (1 : ℝ) ≤ ‖a‖ ^ (M - K) := one_le_pow₀ ha_ge
    linarith
  refine ⟨1, N.roots, hcard, hA_zeros, fun z hz ↦ ?_⟩
  have hden_eq : (N.roots.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
      1 + ∑ j ∈ Finset.range (K + 1), star (P.coeff j) * z ^ (M - j) := by
    by_cases hz0 : z = 0
    · subst hz0
      have hsum0 : ∑ j ∈ Finset.range (K + 1), star (P.coeff j) * (0 : ℂ) ^ (M - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpos : M - j ≠ 0 := by omega
          simp [zero_pow hpos]
      rw [hsum0, add_zero]
      exact Multiset.prod_eq_one fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩; simp
    · have hcz0 : star z ≠ 0 := star_ne_zero.mpr hz0
      have hLHS : (N.roots.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
          z ^ M * star (N.eval (star z)⁻¹) := by
        rw [hN_prod (star z)⁻¹, ← starRingEnd_apply, map_multiset_prod (starRingEnd ℂ),
          Multiset.map_map,
          show z ^ M = (N.roots.map fun _ ↦ z).prod by simp [hcard], ← Multiset.prod_map_mul]
        congr 1
        refine Multiset.map_congr rfl fun a _ ↦ ?_
        simp only [Function.comp_apply, map_sub, map_inv₀, starRingEnd_apply]
        rw [star_involutive, mul_sub, mul_inv_cancel₀ hz0]
        ring
      have hRHS : z ^ M * star (N.eval (star z)⁻¹) =
          1 + ∑ j ∈ Finset.range (K + 1), star (P.coeff j) * z ^ (M - j) := by
        have hNeval : N.eval (star z)⁻¹ =
            (star z)⁻¹ ^ M + ∑ j ∈ Finset.range (K + 1), P.coeff j * (star z)⁻¹ ^ j := by
          dsimp [N]
          rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            polynomial_eval_eq_sum_range P hdeg]
        rw [hNeval, star_add, star_pow, star_inv₀, star_involutive, star_sum, mul_add, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero M hz0), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [star_mul, star_pow, star_inv₀, star_involutive, inv_pow,
          show z ^ M * ((z ^ j)⁻¹ * star (P.coeff j)) =
            star (P.coeff j) * (z ^ M * (z ^ j)⁻¹) by ring]
        congr 1
        have hpow : z ^ M = z ^ (M - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hz0), mul_one]
      exact hLHS.trans hRHS
  rw [blaschkeProduct_def, Circle.coe_one, one_mul]
  have hfac_eq : (N.roots.map fun a ↦ blaschkeFactor a z).prod =
      (N.roots.map fun a ↦ z - a).prod / (N.roots.map fun a ↦ 1 - starRingEnd ℂ a * z).prod := by
    have hmap : (N.roots.map fun a ↦ blaschkeFactor a z) =
        N.roots.map fun a ↦ (z - a) / (1 - starRingEnd ℂ a * z) :=
      Multiset.map_congr rfl fun a _ ↦ blaschkeFactor_def a z
    rw [hmap]
    exact multiset_map_div_prod fun a ha ↦
      one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA_zeros ha hz
  rw [hfac_eq, ← hN_prod z, hden_eq]
  simp [N, add_comm]

end FiniteRationalToBlaschke

/-! ### 2. Aleksandrov–Anderson–Nicolau Infinite Small-Bloch Blaschke Product -/

section SmallBlochBlaschke

private lemma toCircle_coe_eq_unitCircleTurn (φ : ℝ) :
    (AddCircle.toCircle (φ : UnitAddCircle) : ℂ) = unitCircleTurn φ := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, unitCircleTurn_def]
  congr 1; push_cast; ring

private lemma volume_singleton_unitAddCircle (x : UnitAddCircle) :
    volume ({x} : Set UnitAddCircle) = 0 := by
  have hmp :
      Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) = volume := by
    simpa [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [← hmp, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton x),
    Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton x))]
  have hsub : (((↑) : ℝ → UnitAddCircle) ⁻¹' {x} ∩ Ioc (0 : ℝ) 1).Subsingleton := by
    rintro a ⟨ha, ha_ioc⟩ b ⟨hb, hb_ioc⟩
    have ha' : a ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using ha_ioc
    have hb' : b ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hb_ioc
    have heq : (a : UnitAddCircle) = (b : UnitAddCircle) := ha.trans hb.symm
    have h1 := congrArg (fun t : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 t : ℝ)) heq
    simpa [AddCircle.equivIoc_coe_eq ha', AddCircle.equivIoc_coe_eq hb'] using h1
  exact hsub.countable.measure_zero volume

private lemma volume_countable_unitAddCircle {s : Set UnitAddCircle} (hs : s.Countable) :
    volume s = 0 := by
  rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff hs]
  exact fun x _ ↦ volume_singleton_unitAddCircle x

private lemma circleAverage_eq_integral_unitAddCircle (g : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ t : UnitAddCircle, g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hmeas : ∫ t : UnitAddCircle, g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) =
      ∫ x in (0 : ℝ)..1, g ((r : ℂ) * (AddCircle.toCircle (x : UnitAddCircle) : ℂ)) := by
    have h := UnitAddCircle.integral_preimage (t := (0 : ℝ))
      (f := fun t : UnitAddCircle ↦ g ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
    simpa [intervalIntegral.integral_of_le zero_le_one] using h.symm
  rw [hmeas]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ ↦ g (circleMap 0 r θ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := 2 * Real.pi) (by positivity)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1
  simp only [circleMap, zero_add, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

private noncomputable def expQuadHerglotzMap (δ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(1 / 4 : ℂ) * weightHerglotz δ z)

private lemma neg_quarter_mul_re (w : ℂ) :
    (-(1 / 4 : ℂ) * w).re = -(1 / 4 : ℝ) * w.re := by
  have h : (-(1 / 4 : ℂ)) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul]

private lemma norm_expQuadHerglotzMap (δ : ℝ) (z : ℂ) :
    ‖expQuadHerglotzMap δ z‖ = Real.exp (-(1 / 4 : ℝ) * (weightHerglotz δ z).re) := by
  rw [expQuadHerglotzMap, Complex.norm_exp, neg_quarter_mul_re]

private lemma isBoundedHolomorphicOn_expQuadHerglotzMap {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (expQuadHerglotzMap δ) := by
  refine ⟨((differentiableOn_const (-(1 / 4 : ℂ))).mul
    (differentiableOn_weightHerglotz hδ0 hδ1)).cexp, 1, zero_le_one, fun z hz ↦ ?_⟩
  rw [norm_expQuadHerglotzMap, Real.exp_le_one_iff]
  linarith [weightHerglotz_re_nonneg hδ0 hδ1 hz]

private lemma isInnerElement_expQuadHerglotz {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsInnerElement
      (toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1)) := by
  set Θ := toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1)
  have hΘ_norm : ‖Θ‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
    change ‖Θ.val z‖ ≤ 1
    rw [coe_toHInftyBanachAlg_apply, norm_expQuadHerglotzMap, Real.exp_le_one_iff]
    linarith [weightHerglotz_re_nonneg hδ0.le hδ1 z.property]
  refine ⟨hΘ_norm, ?_⟩
  let r : ℕ → ℝ := fun m ↦ 1 - (4 : ℝ)⁻¹ ^ (m + 1)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by
    have hle : (4 : ℝ)⁻¹ ^ (m + 1) ≤ (4 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    dsimp [r]; linarith
  have hr_lt : ∀ m : ℕ, r m < 1 := fun m ↦ by
    dsimp [r]; linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) by positivity]
  have hz_mem : ∀ (m : ℕ) (t : UnitAddCircle),
      (r m : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := fun m t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos m).le, Circle.norm_coe, mul_one]
    exact hr_lt m
  let g : ℕ → UnitAddCircle → ℝ := fun m t ↦
    Real.sqrt ((weightHerglotz δ ((r m : ℂ) * (AddCircle.toCircle t : ℂ))).re)
  have hg_cont : ∀ m : ℕ, Continuous (g m) := fun m ↦ by
    refine (Complex.continuous_re.comp
      ((differentiableOn_weightHerglotz hδ0.le hδ1).continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        (hz_mem m))).sqrt
  have hg_int_tendsto : Tendsto (fun m : ℕ ↦ ∫ t : UnitAddCircle, g m t) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ∫ t : UnitAddCircle, g m t) = fun m : ℕ ↦
        ∫ φ in (0 : ℝ)..1, Real.sqrt ((weightHerglotz δ
          (((1 - (4 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) * unitCircleTurn φ)).re) := by
      ext m
      have hpre := UnitAddCircle.integral_preimage (t := (0 : ℝ)) (f := g m)
      simp only [zero_add, ← intervalIntegral.integral_of_le zero_le_one] at hpre
      rw [← hpre]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      simp only [g, r, toCircle_coe_eq_unitCircleTurn]
    rw [heq]
    exact tendsto_integral_sqrt_re_weightHerglotz hδ0 hδ1
  have heLp_tendsto : Tendsto (fun m : ℕ ↦ eLpNorm (g m - 0) 1 (volume : Measure UnitAddCircle))
      atTop (𝓝 0) := by
    have heLp_eq : ∀ m : ℕ, eLpNorm (g m - 0) 1 (volume : Measure UnitAddCircle) =
        ENNReal.ofReal (∫ t : UnitAddCircle, g m t) := fun m ↦ by
      have hg_int : Integrable (g m) (volume : Measure UnitAddCircle) :=
        (hg_cont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hg_cont m).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
      congr 1
      exact integral_congr_ae
        (Eventually.of_forall fun t ↦ Real.norm_of_nonneg (Real.sqrt_nonneg _))
    simp_rw [heLp_eq]
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hg_int_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp_tendsto).exists_seq_tendsto_ae
  filter_upwards [fatouRadialLimitProperty Θ, hns_ae] with t ⟨L, hL⟩ ht_zero
  refine ⟨L, hL, ?_⟩
  have hns_tend : Tendsto (fun k : ℕ ↦ r (ns k)) atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ hr_lt (ns k)⟩
    have h4pow : Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ (ns k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1 |>.comp hns_mono.tendsto_atTop)
    simpa [r] using tendsto_const_nhds.sub h4pow
  have hlim_L : Tendsto (fun k : ℕ ↦
      ‖bcfZeroExtend Θ.val ((r (ns k) : ℂ) * (AddCircle.toCircle t : ℂ))‖) atTop (𝓝 ‖L‖) :=
    tendsto_norm.comp ((hasRadialBoundaryLimitAt_iff.mp hL).comp hns_tend)
  have hlim_1 : Tendsto (fun k : ℕ ↦
      ‖bcfZeroExtend Θ.val ((r (ns k) : ℂ) * (AddCircle.toCircle t : ℂ))‖) atTop (𝓝 1) := by
    have heq : (fun k : ℕ ↦ ‖bcfZeroExtend Θ.val ((r (ns k) : ℂ) * (AddCircle.toCircle t : ℂ))‖) =
        fun k : ℕ ↦ Real.exp (-(1 / 4 : ℝ) * (g (ns k) t) ^ 2) := by
      ext k
      rw [bcfZeroExtend_of_mem Θ.val (hz_mem (ns k) t), coe_toHInftyBanachAlg_apply,
        norm_expQuadHerglotzMap, Real.sq_sqrt
          (weightHerglotz_re_nonneg hδ0.le hδ1 (hz_mem (ns k) t))]
    rw [heq]
    have hsq : Tendsto (fun k : ℕ ↦ -(1 / 4 : ℝ) * (g (ns k) t) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (ht_zero.pow 2) :
        Tendsto _ atTop (𝓝 (-(1 / 4 : ℝ) * 0 ^ 2)))
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hsq
  exact tendsto_nhds_unique hlim_L hlim_1

private lemma norm_zero_outerPart_frostman_eq_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : ball (0 : ℂ) 1} {r : ℕ → ℝ} (hr : ∀ n : ℕ, 0 < r n ∧ r n < 1)
    (hlog_tend : Tendsto (fun n : ℕ ↦
      ∫⁻ t : UnitAddCircle, ENNReal.ofReal (-Real.log ‖(frostmanShift w
        (toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1))
        (isInnerElement_expQuadHerglotz hδ0 hδ1).1).val
        ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr n).1.le,
            Circle.norm_coe, mul_one]; exact (hr n).2⟩‖)) atTop (𝓝 0))
    {B₀ S : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB₀_bl : IsBlaschkeElement B₀)
    (hfac : frostmanShift w
        (toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1))
        (isInnerElement_expQuadHerglotz hδ0 hδ1).1 = B₀ * S)
    (hS_ne : ∀ z : ball (0 : ℂ) 1, S.val z ≠ 0) (hS_le1 : ‖S‖ ≤ 1) :
    ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ = 1 := by
  set Θ := toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1)
  have hΘ : IsInnerElement Θ := isInnerElement_expQuadHerglotz hδ0 hδ1
  set B := frostmanShift w Θ hΘ.1
  have hB₀_le1 : ‖B₀‖ ≤ 1 := hB₀_bl.norm_le_one
  have hlog_le : ∀ n : ℕ, ENNReal.ofReal (-Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖) ≤
      ∫⁻ t : UnitAddCircle, ENNReal.ofReal (-Real.log ‖B.val
        ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr n).1.le,
            Circle.norm_coe, mul_one]
          exact (hr n).2⟩‖) := by
    intro n
    let F : ℂ → ℂ := bcfZeroExtend S.val
    have hF_an : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) |r n|) :=
      (S.property.analyticOnNhd isOpen_ball).mono (by
        rw [abs_of_pos (hr n).1]; exact closedBall_subset_ball (hr n).2)
    have hF_ne : ∀ z ∈ closedBall (0 : ℂ) |r n|, F z ≠ 0 := fun z hz ↦ by
      rw [abs_of_pos (hr n).1] at hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (hr n).2 hz
      dsimp [F]; rw [bcfZeroExtend_of_mem S.val hz_ball]
      exact hS_ne ⟨z, hz_ball⟩
    have havg := hF_an.circleAverage_log_norm_of_ne_zero hF_ne
    rw [circleAverage_eq_integral_unitAddCircle] at havg
    have hz_mem : ∀ t : UnitAddCircle,
        (r n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := fun t ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr n).1.le,
        Circle.norm_coe, mul_one]
      exact (hr n).2
    have hint_S : Integrable (fun t : UnitAddCircle ↦
        -Real.log ‖F ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖) volume := by
      refine (Continuous.log ?_ ?_).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      · exact (S.property.continuousOn.comp_continuous
          (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
          hz_mem).norm
      · intro t
        refine norm_ne_zero_iff.mpr ?_
        dsimp [F]; rw [bcfZeroExtend_of_mem S.val (hz_mem t)]
        exact hS_ne ⟨_, hz_mem t⟩
    have hnn_S : ∀ t : UnitAddCircle,
        0 ≤ -Real.log ‖F ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖ := fun t ↦ by
      refine neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) ?_)
      dsimp [F]; rw [bcfZeroExtend_of_mem S.val (hz_mem t)]
      exact (BoundedContinuousFunction.norm_coe_le_norm S.val ⟨_, hz_mem t⟩).trans hS_le1
    have hEq_lint :
        ENNReal.ofReal (-Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖) =
          ∫⁻ t : UnitAddCircle, ENNReal.ofReal
            (-Real.log ‖F ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖) := by
      have hF0 : F 0 = S.val ⟨0, mem_ball_self zero_lt_one⟩ :=
        bcfZeroExtend_of_mem S.val (mem_ball_self zero_lt_one)
      rw [← hF0, ← havg, ← integral_neg,
        ofReal_integral_eq_lintegral_ofReal hint_S (Eventually.of_forall hnn_S)]
    rw [hEq_lint]
    refine lintegral_mono_ae ?_
    have hzero_count : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        ∃ hz : z ∈ ball (0 : ℂ) 1, B₀.val ⟨z, hz⟩ = 0}.Countable := by
      rcases hB₀_bl with ⟨u₀, A, hA, rfl⟩ | ⟨u₀, σ₀, hσ₀, rfl⟩
      · have hsub : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
            ∃ hz : z ∈ ball (0 : ℂ) 1, (finiteBlaschkeHInfty u₀ hA).val ⟨z, hz⟩ = 0} ⊆
            (A.toFinset : Set ℂ) := by
          rintro z ⟨hz, _, h0⟩
          rw [coe_finiteBlaschkeHInfty_apply] at h0
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
            ((blaschkeProduct_eq_zero_iff u₀ (isUnitDiscBlaschkeZeros_iff.mpr hA) hz).mp h0))
        exact (A.toFinset.finite_toSet.countable).mono hsub
      · have hsub : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
            ∃ hz : z ∈ ball (0 : ℂ) 1, (blaschkeSeqHInfty u₀ hσ₀).val ⟨z, hz⟩ = 0} ⊆
            Set.range σ₀ := by
          rintro z ⟨hz, _, h0⟩
          obtain ⟨k, hk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff u₀ hσ₀ ⟨z, hz⟩).mp h0
          exact ⟨k, hk.symm⟩
        exact (Set.countable_range σ₀).mono hsub
    have hpre_count : ({t : UnitAddCircle |
        B₀.val ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), hz_mem t⟩ = 0}).Countable := by
      have hinj : Function.Injective
          (fun t : UnitAddCircle ↦ (r n : ℂ) * (AddCircle.toCircle t : ℂ)) := fun t₁ t₂ heq ↦
        AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
          (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr n).1.ne') heq))
      have hsub :
          {t : UnitAddCircle | B₀.val ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), hz_mem t⟩ = 0} ⊆
            (fun t : UnitAddCircle ↦ (r n : ℂ) * (AddCircle.toCircle t : ℂ)) ⁻¹'
              {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
                ∃ hz : z ∈ ball (0 : ℂ) 1, B₀.val ⟨z, hz⟩ = 0} :=
        fun t ht ↦ ⟨hz_mem t, hz_mem t, ht⟩
      exact (hzero_count.preimage hinj).mono hsub
    have hae_ne : ∀ᵐ t : UnitAddCircle ∂volume,
        B₀.val ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), hz_mem t⟩ ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact volume_countable_unitAddCircle hpre_count
    filter_upwards [hae_ne] with t ht
    have hfac_t : B.val ⟨_, hz_mem t⟩ = B₀.val ⟨_, hz_mem t⟩ * S.val ⟨_, hz_mem t⟩ := by
      simpa [Subalgebra.coe_mul] using
        congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.val ⟨_, hz_mem t⟩) hfac
    have hB_ne_t : B.val ⟨_, hz_mem t⟩ ≠ 0 := by
      rw [hfac_t]; exact mul_ne_zero ht (hS_ne ⟨_, hz_mem t⟩)
    have hB_le_S : ‖B.val ⟨_, hz_mem t⟩‖ ≤ ‖S.val ⟨_, hz_mem t⟩‖ := by
      rw [hfac_t, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((BoundedContinuousFunction.norm_coe_le_norm B₀.val ⟨_, hz_mem t⟩).trans hB₀_le1)
    have hS_eq_F : ‖F ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖ = ‖S.val ⟨_, hz_mem t⟩‖ := by
      dsimp [F]; rw [bcfZeroExtend_of_mem S.val (hz_mem t)]
    rw [hS_eq_F]
    exact ENNReal.ofReal_le_ofReal
      (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hB_ne_t) hB_le_S))
  have hlog0 : ENNReal.ofReal (-Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlog_tend
        (fun _ ↦ bot_le) hlog_le)
  have hle0 : -Real.log ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hlog0
  have hS0_pos : 0 < ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ :=
    norm_pos_iff.mpr (hS_ne ⟨0, mem_ball_self zero_lt_one⟩)
  have h1_le : 1 ≤ ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ :=
    (Real.log_nonneg_iff hS0_pos).mp (by linarith)
  have hle1 : ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm S.val ⟨0, mem_ball_self zero_lt_one⟩).trans hS_le1
  exact le_antisymm hle1 h1_le

private lemma isBlaschkeElement_frostman_expQuad {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (w : ball (0 : ℂ) 1) (u : Circle) (σ : ℕ → ℂ) (hσ : IsBlaschkeSeq σ),
      ‖w.val‖ < 1 / 8 ∧
      (∀ n : ℕ, σ n ≠ 0) ∧
      frostmanShift w
          (toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1))
          (isInnerElement_expQuadHerglotz hδ0 hδ1).1 =
        blaschkeSeqHInfty u hσ := by
  set Θ := toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap hδ0.le hδ1)
  have hΘ : IsInnerElement Θ := isInnerElement_expQuadHerglotz hδ0 hδ1
  obtain ⟨w, r, hr, hw_lt, hB0_ne, _, hlog_tend⟩ :=
    exists_frostmanShift_log_tendsto_zero hΘ (η := 1 / 8) (by norm_num) (by norm_num)
  set B := frostmanShift w Θ hΘ.1
  have hB_ne : B ≠ 0 := fun h0 ↦ hB0_ne (by simp [h0])
  obtain ⟨B₀, S, hB₀_bl, hfac, hS_ne, hS_norm, _⟩ := exists_blaschke_mul_nonvanishing hB_ne
  have hS_le1 : ‖S‖ ≤ 1 := hS_norm.trans (norm_frostmanShift_le_one w Θ hΘ.1)
  have hS0_norm : ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ = 1 :=
    norm_zero_outerPart_frostman_eq_one hδ0 hδ1 hr hlog_tend hB₀_bl hfac hS_ne hS_le1
  let uS : Circle := ⟨S.val ⟨0, mem_ball_self zero_lt_one⟩, mem_sphere_zero_iff_norm.mpr hS0_norm⟩
  have hS_const : S = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (uS : ℂ) := by
    have hmax : ∀ z ∈ ball (0 : ℂ) 1,
        ‖bcfZeroExtend S.val z‖ ≤ ‖bcfZeroExtend S.val 0‖ := fun z hz ↦ by
      rw [bcfZeroExtend_of_mem S.val hz, bcfZeroExtend_of_mem S.val (mem_ball_self zero_lt_one),
        hS0_norm]
      exact (BoundedContinuousFunction.norm_coe_le_norm S.val ⟨z, hz⟩).trans hS_le1
    have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball S.property (mem_ball_self zero_lt_one)
      (isMaxOn_iff.mpr hmax)
    apply Subtype.ext; ext z
    have h1 := heqOn z.property
    rw [bcfZeroExtend_of_mem S.val z.property, bcfZeroExtend_of_mem S.val
        (mem_ball_self zero_lt_one)] at h1
    simpa [uS, Algebra.algebraMap_eq_smul_one] using h1
  rcases hB₀_bl with ⟨u₀, A, hA, rfl⟩ | ⟨u₀, σ, hσ, rfl⟩
  · exfalso
    obtain ⟨r₀, _, hr₀1, hr₀⟩ := exists_radius_norm_blaschkeProduct_ge u₀ hA
      (by norm_num : (0 : ℝ) < 1 / 2)
    have h4tend : Tendsto (fun n : ℕ ↦ 1 - (4 : ℝ)⁻¹ ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num))
    have hΘ_tend : Tendsto (fun n : ℕ ↦
        ‖expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))‖) atTop (𝓝 0) := by
      have hre_atTop : Tendsto (fun n : ℕ ↦
          (weightHerglotz δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))).re) atTop atTop := by
        refine tendsto_atTop_mono' _ (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦
          weightHerglotz_one_sub_four_inv_re_ge hδ0.le hδ1 hn) ?_
        exact (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_div_const (by norm_num)
      have hneg_atBot : Tendsto (fun n : ℕ ↦
          -(1 / 4 : ℝ) * (weightHerglotz δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))).re) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) hre_atTop
      simpa [norm_expQuadHerglotzMap, Function.comp_def] using
        Real.tendsto_exp_atBot.comp hneg_atBot
    have hB_tend : Tendsto (fun n : ℕ ↦
        ‖(expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) - w.val) /
          (1 - starRingEnd ℂ w.val *
            expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ)))‖)
        atTop (𝓝 ‖w.val‖) := by
      have hnum : Tendsto (fun n : ℕ ↦
          ‖expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) - w.val‖) atTop (𝓝 ‖w.val‖) := by
        have h0 : Tendsto (fun n : ℕ ↦
            ‖expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) - w.val‖ -
                ‖w.val‖) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hΘ_tend
          rw [Real.norm_eq_abs]
          have hbd := abs_norm_sub_norm_le
            (expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) - w.val) (-w.val)
          rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hbd
          exact hbd
        simpa using h0.add (tendsto_const_nhds (x := ‖w.val‖))
      have hden : Tendsto (fun n : ℕ ↦
          ‖1 - starRingEnd ℂ w.val *
            expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))‖) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦
            ‖1 - starRingEnd ℂ w.val *
              expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))‖ - 1) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hΘ_tend
          rw [Real.norm_eq_abs]
          have hbd := abs_norm_sub_norm_le
            (1 - starRingEnd ℂ w.val *
              expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))) 1
          rw [norm_one, sub_sub_cancel_left, norm_neg, norm_mul, norm_conj] at hbd
          exact hbd.trans (mul_le_of_le_one_left (norm_nonneg _)
              (mem_ball_zero_iff.mp w.property).le)
        simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [div_one] using (hnum.div hden one_ne_zero).congr fun n ↦ (norm_div _ _).symm
    obtain ⟨N₁, hN₁⟩ := (h4tend.eventually (Ici_mem_nhds hr₀1)).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := (hB_tend.eventually (gt_mem_nhds hw_lt)).exists_forall_of_atTop
    set N : ℕ := max 1 (max N₁ N₂)
    have hN_ge1 : 1 ≤ N := le_max_left _ _
    have hN_r0 : r₀ ≤ 1 - (4 : ℝ)⁻¹ ^ N := hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _))
    have hN_B : ‖(expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ)) - w.val) /
        (1 - starRingEnd ℂ w.val *
          expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ)))‖ < 1 / 8 :=
      hN₂ N (le_trans (le_max_right _ _) (le_max_right _ _))
    have hN_pos : 0 < 1 - (4 : ℝ)⁻¹ ^ N := by
      have : (4 : ℝ)⁻¹ ^ N ≤ (4 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hN_ge1
      linarith
    have hN_lt1 : 1 - (4 : ℝ)⁻¹ ^ N < 1 := by
      linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ N by positivity]
    have hzN : (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hN_pos.le]; exact hN_lt1
    have hN_ge_half : 1 / 2 ≤ ‖blaschkeProduct u₀ A (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ))‖ := by
      have := hr₀ (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ)) hzN
        (by rw [Complex.norm_of_nonneg hN_pos.le]; exact hN_r0)
      linarith
    have hBN_eq : ‖B.val ⟨_, hzN⟩‖ = ‖blaschkeProduct u₀ A (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ))‖ := by
      have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ ‖f.val ⟨_, hzN⟩‖) hfac
      rw [hS_const] at h1
      simpa [Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Circle.norm_coe] using h1
    have hBN_val : ‖B.val ⟨_, hzN⟩‖ =
        ‖(expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ)) - w.val) /
          (1 - starRingEnd ℂ w.val *
            expQuadHerglotzMap δ (((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ)))‖ := by
      dsimp [B]
      rw [coe_frostmanShift_apply, coe_toHInftyBanachAlg_apply]
    linarith
  have hB_eq : B = blaschkeSeqHInfty (u₀ * uS) hσ := by
    apply Subtype.ext; ext z
    have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.val z) hfac
    rw [hS_const] at h1
    change B.val z = blaschkeSeqMap (u₀ * uS) σ z.val
    rw [h1]
    have hS_val : (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (uS : ℂ)).val z = (uS : ℂ) := rfl
    change (blaschkeSeqHInfty u₀ hσ).val z *
        (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (uS : ℂ)).val z = _
    rw [hS_val, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, blaschkeSeqMap_def, Circle.coe_mul]
    ring
  have hσ_ne : ∀ n : ℕ, σ n ≠ 0 := fun n h0 ↦ by
    have hz0 : (blaschkeSeqHInfty (u₀ * uS) hσ).val ⟨0, mem_ball_self zero_lt_one⟩ = 0 :=
      (coe_blaschkeSeqHInfty_eq_zero_iff (u₀ * uS) hσ ⟨0, mem_ball_self zero_lt_one⟩).mpr
        ⟨n, h0.symm⟩
    rw [← hB_eq] at hz0
    exact hB0_ne hz0
  exact ⟨w, u₀ * uS, σ, hσ, hw_lt, hσ_ne, hB_eq⟩

/-- Every $\mathbb{N}$-indexed Blaschke sequence in $B(0, 1)$ has infinite range. -/
theorem IsBlaschkeSeq.infinite_range {σ : ℕ → ℂ} (hσ : IsBlaschkeSeq σ) :
    (Set.range σ).Infinite := by
  intro hfin
  have hne : hfin.toFinset.Nonempty := ⟨σ 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  set M : ℝ := hfin.toFinset.sup' hne fun z ↦ ‖z‖
  have hM_lt : M < 1 := (Finset.sup'_lt_iff hne).mpr fun z hz ↦
    mem_ball_zero_iff.mp (by rcases hfin.mem_toFinset.mp hz with ⟨n, rfl⟩; exact hσ.1 n)
  have hlow : ∀ n : ℕ, 1 - M ≤ 1 - ‖σ n‖ := fun n ↦
    sub_le_sub_left (Finset.le_sup' (fun z ↦ ‖z‖) (hfin.mem_toFinset.mpr ⟨n, rfl⟩)) 1
  have hlim := hσ.2.tendsto_atTop_zero
  have hge := ge_of_tendsto hlim (Eventually.of_forall hlow)
  linarith

private lemma norm_deriv_frostman_expQuad_le {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32)
    (ht_sq : 2 ^ 22 * t ^ 2 ≤ ε) {w : ball (0 : ℂ) 1} {u : Circle} {σ : ℕ → ℂ}
    {hσ : IsBlaschkeSeq σ} (hw_lt : ‖w.val‖ < 1 / 8)
    (hB_eq : frostmanShift w
        (toHInftyBanachAlg (isBoundedHolomorphicOn_expQuadHerglotzMap
          (pow_pos ht0 4).le (by
            have : t ^ 4 ≤ (1 / 32 : ℝ) ^ 4 := pow_le_pow_left₀ ht0.le ht1 4
            linarith)))
        (isInnerElement_expQuadHerglotz (pow_pos ht0 4) (by
          have : t ^ 4 ≤ (1 / 32 : ℝ) ^ 4 := pow_le_pow_left₀ ht0.le ht1 4; linarith)).1 =
      blaschkeSeqHInfty u hσ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (blaschkeSeqMap 1 σ) z‖ ≤ ε := by
  set δ : ℝ := t ^ 4
  have hδ0 : 0 < δ := pow_pos ht0 4
  have hδ1 : δ < 1 := by
    have : t ^ 4 ≤ (1 / 32 : ℝ) ^ 4 := pow_le_pow_left₀ ht0.le ht1 4
    linarith
  let φ : ℂ → ℂ := fun ζ ↦
    (expQuadHerglotzMap δ ζ - w.val) / (1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ ζ)
  have hev : blaschkeSeqMap 1 σ =ᶠ[𝓝 z] fun ζ ↦ ((u : ℂ)⁻¹) * φ ζ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, ?_⟩
    intro ζ hζ
    have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.val ⟨ζ, hζ⟩) hB_eq
    rw [coe_frostmanShift_apply, coe_toHInftyBanachAlg_apply, coe_blaschkeSeqHInfty_apply,
      blaschkeSeqMap_def] at h1
    dsimp only at h1
    have h2 : φ ζ = (u : ℂ) * blaschkeSeqMap 1 σ ζ := by
      simpa only [φ, blaschkeSeqMap_def, Circle.coe_one, one_mul] using h1
    dsimp only
    rw [h2, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_mul]
  have hderiv_eq : ‖deriv (blaschkeSeqMap 1 σ) z‖ = ‖deriv φ z‖ := by
    rw [hev.deriv_eq, deriv_const_mul_field, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
  have hH_diff : DifferentiableAt ℂ (weightHerglotz δ) z :=
    (differentiableOn_weightHerglotz hδ0.le hδ1).differentiableAt (isOpen_ball.mem_nhds hz)
  have hΘ_hasDeriv : HasDerivAt (expQuadHerglotzMap δ)
      (-(1 / 4 : ℂ) * expQuadHerglotzMap δ z * deriv (weightHerglotz δ) z) z := by
    have h1 : HasDerivAt (fun ζ ↦ -(1 / 4 : ℂ) * weightHerglotz δ ζ)
        (-(1 / 4 : ℂ) * deriv (weightHerglotz δ) z) z :=
      hH_diff.hasDerivAt.const_mul (-(1 / 4 : ℂ))
    exact h1.cexp.congr_deriv (by rw [expQuadHerglotzMap]; ring)
  have hΘ_norm : ‖expQuadHerglotzMap δ z‖ ≤ 1 := by
    rw [norm_expQuadHerglotzMap, Real.exp_le_one_iff]
    linarith [weightHerglotz_re_nonneg hδ0.le hδ1 hz]
  have hden_ge : (7 / 8 : ℝ) ≤ ‖1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ z‖ := by
    have h1 : ‖starRingEnd ℂ w.val * expQuadHerglotzMap δ z‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_conj]
      nlinarith [norm_nonneg w.val, norm_nonneg (expQuadHerglotzMap δ z)]
    linarith [norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w.val * expQuadHerglotzMap δ z),
      norm_one (α := ℂ)]
  have hden_ne : 1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ z ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith)
  have hφ_hasDeriv : HasDerivAt φ
      ((((1 - ‖w.val‖ ^ 2 : ℝ) : ℂ) *
          (-(1 / 4 : ℂ) * expQuadHerglotzMap δ z * deriv (weightHerglotz δ) z)) /
        (1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ z) ^ 2) z := by
    have hnum_hd : HasDerivAt (fun ζ ↦ expQuadHerglotzMap δ ζ - w.val)
        (-(1 / 4 : ℂ) * expQuadHerglotzMap δ z * deriv (weightHerglotz δ) z) z :=
      hΘ_hasDeriv.sub_const w.val
    have hden_hd : HasDerivAt (fun ζ ↦ 1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ ζ)
        (-(starRingEnd ℂ w.val *
          (-(1 / 4 : ℂ) * expQuadHerglotzMap δ z * deriv (weightHerglotz δ) z))) z :=
      (hΘ_hasDeriv.const_mul (starRingEnd ℂ w.val)).const_sub 1
    convert hnum_hd.div hden_hd hden_ne using 1
    have hcw : starRingEnd ℂ w.val * w.val = (‖w.val‖ : ℂ) ^ 2 := Complex.conj_mul' w.val
    push_cast; rw [← hcw]; ring
  have hφ_norm : ‖deriv φ z‖ ≤
      2 * ((1 / 4 : ℝ) * ‖expQuadHerglotzMap δ z‖ * ‖deriv (weightHerglotz δ) z‖) := by
    rw [hφ_hasDeriv.deriv, norm_div, norm_mul, Complex.norm_of_nonneg
      (by nlinarith [mem_ball_zero_iff.mp w.property, norm_nonneg w.val] : 0 ≤ 1 - ‖w.val‖ ^ 2),
      norm_pow]
    have h1w : 1 - ‖w.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.val]
    have hΘ'_norm : ‖-(1 / 4 : ℂ) * expQuadHerglotzMap δ z * deriv (weightHerglotz δ) z‖ =
        (1 / 4 : ℝ) * ‖expQuadHerglotzMap δ z‖ * ‖deriv (weightHerglotz δ) z‖ := by
      rw [norm_mul, norm_mul, norm_neg, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    rw [hΘ'_norm]
    have hden_sq : (49 / 64 : ℝ) ≤ ‖1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ z‖ ^ 2 := by
      calc (49 / 64 : ℝ) = (7 / 8 : ℝ) ^ 2 := by norm_num
        _ ≤ ‖1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ z‖ ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hden_ge 2
    have hnum_le : (1 - ‖w.val‖ ^ 2) *
        ((1 / 4 : ℝ) * ‖expQuadHerglotzMap δ z‖ * ‖deriv (weightHerglotz δ) z‖) ≤
        (1 / 4 : ℝ) * ‖expQuadHerglotzMap δ z‖ * ‖deriv (weightHerglotz δ) z‖ :=
      mul_le_of_le_one_left (by positivity) h1w
    exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq).trans (by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 49 / 64)]
      nlinarith [norm_nonneg (expQuadHerglotzMap δ z), norm_nonneg (deriv (weightHerglotz δ) z)])
  have hx_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) * x ≤ 1 := fun x _ ↦ by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x), mul_one]
    linarith [Real.add_one_le_exp x]
  have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hbloch_H := norm_deriv_weightHerglotz_le ht0 ht1 hz
  calc (1 - ‖z‖ ^ 2) * ‖deriv (blaschkeSeqMap 1 σ) z‖
      = (1 - ‖z‖ ^ 2) * ‖deriv φ z‖ := by rw [hderiv_eq]
    _ ≤ (1 - ‖z‖ ^ 2) *
          (2 * ((1 / 4 : ℝ) * ‖expQuadHerglotzMap δ z‖ * ‖deriv (weightHerglotz δ) z‖)) :=
        mul_le_mul_of_nonneg_left hφ_norm h1z_nn
    _ = 2 * ((1 / 4 : ℝ) * ‖expQuadHerglotzMap δ z‖ *
          ((1 - ‖z‖ ^ 2) * ‖deriv (weightHerglotz δ) z‖)) := by ring
    _ ≤ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (weightHerglotz δ z).re) *
          (2 ^ 21 * t ^ 2 * (weightHerglotz δ z).re)) := by
        rw [norm_expQuadHerglotzMap]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbloch_H (by positivity)) (by norm_num)
    _ = 2 ^ 22 * t ^ 2 *
          (Real.exp (-((1 / 4 : ℝ) * (weightHerglotz δ z).re)) *
            ((1 / 4 : ℝ) * (weightHerglotz δ z).re)) := by
        rw [neg_mul]; ring
    _ ≤ 2 ^ 22 * t ^ 2 * 1 := by
        exact mul_le_mul_of_nonneg_left
          (hx_exp ((1 / 4 : ℝ) * (weightHerglotz δ z).re)
            (mul_nonneg (by norm_num) (weightHerglotz_re_nonneg hδ0.le hδ1 hz)))
          (by positivity)
    _ ≤ ε := by linarith

/-- **Aleksandrov–Anderson–Nicolau small-Bloch Blaschke existence**: for every $\varepsilon > 0$,
there exists an infinite Blaschke sequence $\sigma : \mathbb{N} \to \mathbb{D} \setminus \{0\}$
whose normalized Blaschke product $B_\sigma = \mathrm{blaschkeSeqMap}\, 1\, \sigma$ satisfies
$|B_\sigma(0)| \ge 1/4$ and $(1 - |z|^2) |B'_\sigma(z)| \le \varepsilon$ on $\mathbb{D}$
(hence Bloch seminorm $\le \varepsilon$). -/
theorem exists_infinite_blaschke_seminorm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℕ → ℂ, IsBlaschkeSeq σ ∧ (∀ n : ℕ, σ n ≠ 0) ∧
      (1 / 4 : ℝ) ≤ ‖blaschkeSeqMap 1 σ 0‖ ∧
      (∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv (blaschkeSeqMap 1 σ) z‖ ≤ ε) := by
  set t : ℝ := min (1 / 32) (Real.sqrt (ε / 2 ^ 22))
  have ht0 : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have ht1 : t ≤ 1 / 32 := min_le_left _ _
  have ht_sq : 2 ^ 22 * t ^ 2 ≤ ε := by
    have hle : t ≤ Real.sqrt (ε / 2 ^ 22) := min_le_right _ _
    have hsq : t ^ 2 ≤ ε / 2 ^ 22 := by
      calc t ^ 2 ≤ (Real.sqrt (ε / 2 ^ 22)) ^ 2 := pow_le_pow_left₀ ht0.le hle 2
        _ = ε / 2 ^ 22 := Real.sq_sqrt (by positivity)
    linarith
  set δ : ℝ := t ^ 4
  have hδ0 : 0 < δ := pow_pos ht0 4
  have hδ1 : δ < 1 := by
    have : t ^ 4 ≤ (1 / 32 : ℝ) ^ 4 := pow_le_pow_left₀ ht0.le ht1 4
    linarith
  obtain ⟨w, u, σ, hσ, hw_lt, hσ_ne, hB_eq⟩ := isBlaschkeElement_frostman_expQuad hδ0 hδ1
  refine ⟨σ, hσ, hσ_ne, ?_, fun z hz ↦
    norm_deriv_frostman_expQuad_le ht0 ht1 ht_sq hw_lt hB_eq hz⟩
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hB0 : ‖blaschkeSeqMap 1 σ 0‖ =
      ‖(expQuadHerglotzMap δ 0 - w.val) / (1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ 0)‖ := by
    have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.val ⟨0, h0_mem⟩) hB_eq
    rw [coe_frostmanShift_apply, coe_toHInftyBanachAlg_apply, coe_blaschkeSeqHInfty_apply,
      blaschkeSeqMap_def] at h1
    have hnorm : ‖(u : ℂ) * ∏' k, normalizedBlaschkeFactor (σ k) 0‖ =
        ‖∏' k, normalizedBlaschkeFactor (σ k) 0‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul]
    rw [blaschkeSeqMap_def, Circle.coe_one, one_mul, ← hnorm, ← h1]
  have hΘ0_norm : ‖expQuadHerglotzMap δ 0‖ = Real.exp (-(1 / 4 : ℝ)) := by
    rw [norm_expQuadHerglotzMap, weightHerglotz_zero, Complex.one_re, mul_one]
  have hΘ0_ge : (3 / 4 : ℝ) ≤ ‖expQuadHerglotzMap δ 0‖ := by
    rw [hΘ0_norm]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hΘ0_le : ‖expQuadHerglotzMap δ 0‖ ≤ 1 := by
    rw [hΘ0_norm, Real.exp_le_one_iff]; norm_num
  have hnum_ge : (5 / 8 : ℝ) ≤ ‖expQuadHerglotzMap δ 0 - w.val‖ := by
    linarith [norm_sub_norm_le (expQuadHerglotzMap δ 0) w.val]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ 0‖ := by
    have h1 : ‖starRingEnd ℂ w.val * expQuadHerglotzMap δ 0‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_conj]; nlinarith [norm_nonneg w.val, norm_nonneg (expQuadHerglotzMap δ 0)]
    linarith [norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w.val * expQuadHerglotzMap δ 0),
      norm_one (α := ℂ)]
  have hden_le : ‖1 - starRingEnd ℂ w.val * expQuadHerglotzMap δ 0‖ ≤ 9 / 8 := by
    have h1 : ‖starRingEnd ℂ w.val * expQuadHerglotzMap δ 0‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_conj]; nlinarith [norm_nonneg w.val, norm_nonneg (expQuadHerglotzMap δ 0)]
    linarith [norm_sub_le (1 : ℂ) (starRingEnd ℂ w.val * expQuadHerglotzMap δ 0),
      norm_one (α := ℂ)]
  rw [hB0, norm_div, le_div_iff₀ hden_pos]
  nlinarith

/-- Corollary in `Complex.DiskBlochSpace`: for every $\varepsilon > 0$, there exists an infinite
Blaschke sequence $\sigma : \mathbb{N} \to \mathbb{D} \setminus \{0\}$ whose bundled Blaschke
product $B_\sigma \in \mathscr{B}(\mathbb{D})$ satisfies $|B_\sigma(0)| \ge 1/4$ and
$\|B_\sigma\|_{\mathscr{B}_0} \le \varepsilon$. -/
theorem exists_infinite_blaschke_diskBlochSpace_seminorm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : ℕ → ℂ) (hσ : IsBlaschkeSeq σ),
      (∀ n : ℕ, σ n ≠ 0) ∧
      (1 / 4 : ℝ) ≤ ‖DiskBlochSpace.ofHInfty (blaschkeSeqHInfty 1 hσ) 0‖ ∧
      (DiskBlochSpace.ofHInfty (blaschkeSeqHInfty 1 hσ)).seminorm ≤ ε := by
  obtain ⟨σ, hσ, hσ_ne, h0, hsem⟩ := exists_infinite_blaschke_seminorm_le hε
  refine ⟨σ, hσ, hσ_ne, ?_, ?_⟩
  · simpa [DiskBlochSpace.ofHInfty_apply_of_mem _ (mem_ball_self zero_lt_one)] using h0
  · rw [DiskBlochSpace.seminorm_le_iff]
    intro z hz
    have hderiv : deriv (DiskBlochSpace.ofHInfty (blaschkeSeqHInfty 1 hσ)) z =
        deriv (blaschkeSeqMap 1 σ) z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, ?_⟩
      intro w hw
      rw [DiskBlochSpace.ofHInfty_apply_of_mem _ hw, coe_blaschkeSeqHInfty_apply]
    rw [hderiv]
    exact hsem z hz

end SmallBlochBlaschke

end Complex
