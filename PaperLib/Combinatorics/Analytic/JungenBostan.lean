/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import PaperLib.RingTheory.PowerSeries.DFinite
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Sequences
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Jungen's Theorem and Bostan's Transcendence Criterion

This module proves Jungen's transcendence theorem and Bostan's two-sided coefficient-bound
criterion showing that formal power series with polynomial-divided geometric asymptotics
`c * γ ^ n / n ^ m` (`m ≥ 1`, `γ > 0`, `c ≠ 0`) or two-sided bounds
`c * K ^ n / n ^ m ≤ a n ≤ C * K ^ n / n ^ m` (`0 < c ≤ C`, `K > 0`, `m ≥ 1`) cannot be
algebraic over the polynomial ring, under standard Lean axioms.

1. **Iterated Euler operator and algebraic power series**: the Euler derivation `θ g = X * d⁄dX g`
   multiplies the `n`-th coefficient by `n` (`PowerSeries.coeff_theta_iterate`), preserves
   algebraicity over `k[X]` in characteristic zero (`PowerSeries.isAlgebraic_theta_iterate`),
   and commutes with base change (`PowerSeries.isAlgebraic_map_algebraMap_of_isAlgebraic`).
2. **Logarithmic singularity obstruction** (`PowerSeries.not_isAlgebraic_of_tendsto_log_ratio`):
   any series `F : ℂ⟦X⟧` on the open disc `|z| < γ⁻¹` whose radial quotient
   `F((1 - w_r) / γ) / (-log w_r)` converges to a nonzero limit `L` along a positive sequence
   `w_r → 0⁺` is transcendental over `ℂ[X]`.
3. **Jungen's theorem** (`PowerSeries.not_isAlgebraic_of_isEquivalent_mul_pow_div`): applying
   `θ^[m - 1]` reduces `a n ~ c * γ ^ n / n ^ m` (`m ≥ 1`) to `n⁻¹` decay, where Abel summation
   against `-log (1 - x) = ∑ x ^ n / n` yields radial convergence of the log ratio to `c ≠ 0`.
4. **Bostan's criterion** (`PowerSeries.not_isAlgebraic_of_bounds_mul_pow_div`,
   `PowerSeries.not_isAlgebraic_map_of_bounds_mul_pow_div`): two-sided bounds
   `c * K ^ n / n ^ m ≤ a n ≤ C * K ^ n / n ^ m` confine the real log ratio eventually to
   `[c / 2, 2 * C]`, so sequential compactness produces a nonzero subsequential limit and
   transcendence follows over both `ℂ[X]` and `ℝ[X]`.

## Main declarations

* `PowerSeries.coeff_theta_iterate`, `PowerSeries.isAlgebraic_theta_iterate`,
  `PowerSeries.isAlgebraic_map_algebraMap_of_isAlgebraic`,
  `PowerSeries.isAlgebraic_iff_exists_poly_sum_eq_zero`.
* `PowerSeries.not_isAlgebraic_of_tendsto_log_ratio`: core logarithmic-blowup transcendence
  criterion on open discs.
* `PowerSeries.not_isAlgebraic_of_isEquivalent_mul_pow_div`,
  `PowerSeries.not_isAlgebraic_of_isEquivalent_coeff_mul_pow_div`: Jungen's theorem.
* `PowerSeries.not_isAlgebraic_map_of_bounds_mul_pow_div`,
  `PowerSeries.not_isAlgebraic_of_bounds_mul_pow_div`,
  `PowerSeries.not_isAlgebraic_map_of_coeff_bounds_mul_pow_div`,
  `PowerSeries.not_isAlgebraic_of_coeff_bounds_mul_pow_div`: Bostan's transcendence criterion.
* `PowerSeries.not_isAlgebraic_harmonicSeries`,
  `PowerSeries.not_isAlgebraic_harmonicSeries_complex`,
  `PowerSeries.isAlgebraic_mk_one`: non-vacuity and sharpness (`m = 0`) witnesses.

## References

* Miklós Bóna, *Long increasing subsequences and non-algebraicity*, arXiv:2310.13649 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics
open scoped Polynomial PowerSeries Topology

namespace PowerSeries

/-! ### Part 1: Euler Theta Operator and Algebraic Power Series -/

section AlgebraicTheta

/-- Applying the Euler operator `g ↦ X * d⁄dX g` `m` times multiplies the `n`-th coefficient
of a power series by `n ^ m`. -/
theorem coeff_theta_iterate {R : Type*} [CommSemiring R] (f : R⟦X⟧) (m n : ℕ) :
    coeff n ((fun g : R⟦X⟧ ↦ X * d⁄dX g)^[m] f) = (n : R) ^ m * coeff n f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero =>
      rw [coeff_zero_X_mul, Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, ih, pow_succ']
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-- In characteristic zero, the iterated Euler operator `g ↦ X * d⁄dX g` preserves algebraicity
over `k[X]`. -/
theorem isAlgebraic_theta_iterate {k K : Type*} [Field k] [Field K] [CharZero K]
    [Algebra k K] {f : K⟦X⟧} (hf : IsAlgebraic k[X] f) (m : ℕ) :
    IsAlgebraic k[X] ((fun g : K⟦X⟧ ↦ X * d⁄dX g)^[m] f) := by
  have hX : IsAlgebraic k[X] (X : K⟦X⟧) := by
    rw [show (X : K⟦X⟧) = algebraMap k[X] K⟦X⟧ Polynomial.X by
      rw [algebraMap_apply', Polynomial.coe_X, map_X]]
    exact isAlgebraic_algebraMap Polynomial.X
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isAlgebraic_mul_of_isAlgebraic hX (isAlgebraic_derivative_of_isAlgebraic ih)

/-- Base change of coefficients along a field extension `k → K` preserves algebraicity of a
formal power series over the polynomial ring. -/
theorem isAlgebraic_map_algebraMap_of_isAlgebraic {k K : Type*} [Field k] [Field K]
    [Algebra k K] {f : k⟦X⟧} (hf : IsAlgebraic k[X] f) :
    IsAlgebraic K[X] (f.map (algebraMap k K)) := by
  obtain ⟨P, hP_ne, hP_aeval⟩ := hf
  let φ : k[X] →+* K[X] := Polynomial.mapRingHom (algebraMap k K)
  let ψ : k⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap k K)
  have hφ_inj : Function.Injective φ := Polynomial.map_injective _ (algebraMap k K).injective
  have hP_map_ne : P.map φ ≠ 0 := by
    intro h0
    exact hP_ne (Polynomial.map_injective φ hφ_inj (h0.trans (Polynomial.map_zero φ).symm))
  refine ⟨P.map φ, hP_map_ne, ?_⟩
  have hcomm : (algebraMap K[X] K⟦X⟧).comp φ = ψ.comp (algebraMap k[X] k⟦X⟧) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [φ, ψ, algebraMap_apply']
    · simp [φ, ψ, algebraMap_apply']
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hP_aeval, map_zero]

/-- A power series `f : K⟦X⟧` is algebraic over `k[X]` if and only if it satisfies a nontrivial
polynomial equation `∑ j, algebraMap k[X] K⟦X⟧ (P j) * f ^ j = 0` with nonzero leading
coefficient `P (Fin.last d) ≠ 0`. -/
theorem isAlgebraic_iff_exists_poly_sum_eq_zero {k K : Type*} [CommRing k] [CommRing K]
    [Algebra k K] {f : K⟦X⟧} :
    IsAlgebraic k[X] f ↔
      ∃ (d : ℕ) (P : Fin (d + 1) → k[X]), P (Fin.last d) ≠ 0 ∧
        ∑ j, algebraMap k[X] K⟦X⟧ (P j) * f ^ (j : ℕ) = 0 := by
  constructor
  · rintro ⟨Q, hQ_ne, hQ_aeval⟩
    refine ⟨Q.natDegree, fun j ↦ Q.coeff j, ?_, ?_⟩
    · simpa [Fin.val_last] using Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    · rw [← hQ_aeval, Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      simp [Algebra.smul_def]
  · rintro ⟨d, P, hPd, hsum⟩
    refine ⟨∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (P j), fun h0 ↦ hPd ?_, ?_⟩
    · have hc := congrArg (fun p : (k[X])[X] ↦ p.coeff d) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single (Fin.last d)] at hc
      · simpa using hc
      · intro j _ hj
        rw [ite_eq_right_iff]
        intro hjd
        exact absurd (Fin.ext hjd.symm) hj
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [map_sum, Polynomial.aeval_monomial]
      exact hsum

end AlgebraicTheta

/-! ### Part 2: Core Logarithmic Singularity Obstruction -/

section LogObstruction

private theorem tendsto_neg_log_atTop {w : ℕ → ℝ} (hw : ∀ r, 0 < w r ∧ w r < 1)
    (hw0 : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun r ↦ -Real.log (w r)) atTop atTop := by
  have hw_gt : Tendsto w atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw0
      (Eventually.of_forall fun r ↦ (hw r).1)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hw_gt)

private theorem tendsto_pow_mul_neg_log_nhds_zero {w : ℕ → ℝ} (hw : ∀ r, 0 < w r ∧ w r < 1)
    (hw0 : Tendsto w atTop (𝓝 0)) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Tendsto (fun r ↦ w r ^ a * (-Real.log (w r)) ^ b) atTop (𝓝 0) := by
  have hu : Tendsto (fun r ↦ -Real.log (w r)) atTop atTop := tendsto_neg_log_atTop hw hw0
  have heq : (fun r ↦ w r ^ a * (-Real.log (w r)) ^ b) =
      fun r ↦ w r ^ (a - 1) * ((-Real.log (w r)) ^ b * Real.exp (-(-Real.log (w r)))) := by
    ext r
    have hpow : w r ^ a = w r ^ (a - 1) * w r := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_add, pow_one]
    rw [neg_neg, Real.exp_log (hw r).1, hpow]
    ring
  rw [heq, show (0 : ℝ) = 0 ^ (a - 1) * 0 by simp]
  exact (hw0.pow (a - 1)).mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero b).comp hu)

private theorem tendsto_inv_neg_log_pow_complex {w : ℕ → ℝ} (hw : ∀ r, 0 < w r ∧ w r < 1)
    (hw0 : Tendsto w atTop (𝓝 0)) {b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun r ↦ ((-Real.log (w r) : ℂ)⁻¹) ^ b) atTop (𝓝 0) := by
  have hreal : Tendsto (fun r ↦ (-Real.log (w r))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_neg_log_atTop hw hw0)
  have hcomp : Tendsto (fun r ↦ ((-Real.log (w r) : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
  simpa [zero_pow (by omega : b ≠ 0)] using hcomp.pow b

private theorem hasSum_pow_div_natCast_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n / (n : ℝ)) (-Real.log (1 - x)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using Real.hasSum_pow_div_log_of_abs_lt_one hx

/-- **Logarithmic blowup obstruction to algebraicity.** If `F : ℂ⟦X⟧` lies on the open disc of
radius `γ⁻¹` (`γ > 0`) and `F(((1 - w r) / γ : ℝ)) / (-Real.log (w r))` tends to a nonzero
complex limit `L` along a positive sequence `w r ∈ (0, 1)` tending to `0`, then `F` is not
algebraic over `ℂ[X]`. -/
theorem not_isAlgebraic_of_tendsto_log_ratio {F : ℂ⟦X⟧} {γ : ℝ} (hγ : 0 < γ)
    (hdisc : F.OnOpenDisc γ⁻¹) {w : ℕ → ℝ} (hw : ∀ r, 0 < w r ∧ w r < 1)
    (hw0 : Tendsto w atTop (𝓝 0)) {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun r ↦ F.evalAt (((1 - w r) / γ : ℝ) : ℂ) /
      (-Real.log (w r) : ℂ)) atTop (𝓝 L)) :
    ¬ IsAlgebraic ℂ[X] F := by
  classical
  intro hAlg
  obtain ⟨d, P, hPd, hsum⟩ := isAlgebraic_iff_exists_poly_sum_eq_zero.mp hAlg
  let S : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ P j ≠ 0
  have hS : S.Nonempty := ⟨Fin.last d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPd⟩⟩
  let v : Fin (d + 1) → ℕ := fun j ↦ (P j).rootMultiplicity (γ⁻¹ : ℂ)
  let Q : Fin (d + 1) → ℂ[X] := fun j ↦
    if hj : P j ≠ 0 then
      (Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (P j) hj (γ⁻¹ : ℂ)).choose
    else 0
  have hPQ : ∀ j ∈ S, P j = (Polynomial.X - Polynomial.C (γ⁻¹ : ℂ)) ^ v j * Q j := by
    intro j hj
    have hj0 : P j ≠ 0 := (Finset.mem_filter.mp hj).2
    simpa [Q, hj0] using
      (Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
        (P j) hj0 (γ⁻¹ : ℂ)).choose_spec.1
  have hQ_eval : ∀ j ∈ S, (Q j).eval (γ⁻¹ : ℂ) ≠ 0 := by
    intro j hj
    have hj0 : P j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hndvd : ¬ (Polynomial.X - Polynomial.C (γ⁻¹ : ℂ)) ∣ Q j := by
      simpa [Q, hj0] using
        (Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
          (P j) hj0 (γ⁻¹ : ℂ)).choose_spec.2
    intro h0
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let v_min : ℕ := S.inf' hS v
  obtain ⟨j₀, hj₀S, hj₀v⟩ := S.exists_mem_eq_inf' hS v
  let S_min : Finset (Fin (d + 1)) := S.filter fun j ↦ v j = v_min
  have hS_min : S_min.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hj₀v.symm⟩⟩
  let j_max : Fin (d + 1) := S_min.max' hS_min
  have hj_max_mem : j_max ∈ S_min := Finset.max'_mem S_min hS_min
  have hj_max_S : j_max ∈ S := (Finset.mem_filter.mp hj_max_mem).1
  have hv_max : v j_max = v_min := (Finset.mem_filter.mp hj_max_mem).2
  have hv_le : ∀ j ∈ S, v_min ≤ v j := fun j hj ↦ S.inf'_le v hj
  have hj_le_max : ∀ j ∈ S, v j = v_min → j ≤ j_max := fun j hj hv ↦
    Finset.le_max' S_min j (Finset.mem_filter.mpr ⟨hj, hv⟩)
  let z : ℕ → ℂ := fun r ↦ (((1 - w r) / γ : ℝ) : ℂ)
  have hz_lt : ∀ r, ‖z r‖ < γ⁻¹ := by
    intro r
    have hw1 : 0 < 1 - w r := sub_pos.mpr (hw r).2
    have hpos : 0 < (1 - w r) / γ := div_pos hw1 hγ
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.mpr hγ) (sub_lt_self 1 (hw r).1)
  have hz_lim : Tendsto z atTop (𝓝 (γ⁻¹ : ℂ)) := by
    have hreal : Tendsto (fun r ↦ (1 - w r) / γ) atTop (𝓝 γ⁻¹) := by
      simpa [sub_zero, one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hw0).div_const γ
    simpa [z, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  let F₀ : OnOpenDisc.subring ℂ γ⁻¹ := ⟨F, OnOpenDisc.mem_subring.mpr hdisc⟩
  have hrel_sub :
      ∑ j : Fin (d + 1), OnOpenDisc.polynomialHom (R₀ := γ⁻¹) (P j) * F₀ ^ (j : ℕ) = 0 := by
    apply (OnOpenDisc.subring ℂ γ⁻¹).subtype_injective
    simp only [map_sum, map_mul, map_pow, map_zero, Subring.coe_subtype,
      OnOpenDisc.coe_polynomialHom]
    simpa [F₀, Algebra.algebraMap_self, PowerSeries.algebraMap_apply'] using hsum
  have heval_zero : ∀ r : ℕ,
      ∑ j ∈ S, (P j).eval (z r) * (F.evalAt (z r)) ^ (j : ℕ) = 0 := by
    intro r
    have h0 := congrArg (OnOpenDisc.evalAtHom ℂ (hz_lt r)) hrel_sub
    rw [map_zero, map_sum] at h0
    simp_rw [map_mul, map_pow] at h0
    have hfull : ∑ j : Fin (d + 1), (P j).eval (z r) * (F.evalAt (z r)) ^ (j : ℕ) = 0 := by
      simpa [OnOpenDisc.evalAtHom_apply, OnOpenDisc.coe_polynomialHom, evalAt_coe,
        Polynomial.coe_aeval_eq_eval, F₀] using h0
    rw [← hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ P j ≠ 0)]
    have hother : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ P j ≠ 0),
        (P j).eval (z r) * (F.evalAt (z r)) ^ (j : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : P j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
      simp [hj0]
    rw [hother, add_zero]
  let U : ℕ → ℂ := fun r ↦ (-Real.log (w r) : ℂ)
  let R : ℕ → ℂ := fun r ↦ F.evalAt (z r) / U r
  have hU_ne : ∀ r, U r ≠ 0 := fun r ↦ by
    dsimp only [U]
    rw [← Complex.ofReal_neg]
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.log_neg (hw r).1 (hw r).2).ne)
  have hw_ne : ∀ r, (w r : ℂ) ≠ 0 := fun r ↦ Complex.ofReal_ne_zero.mpr (hw r).1.ne'
  let term : Fin (d + 1) → ℕ → ℂ := fun j r ↦
    ((P j).eval (z r) * (F.evalAt (z r)) ^ (j : ℕ)) /
      ((w r : ℂ) ^ v_min * (U r) ^ (j_max : ℕ))
  have hterm_sum_zero : ∀ r : ℕ, ∑ j ∈ S, term j r = 0 := fun r ↦ by
    simp only [term, div_eq_mul_inv, ← Finset.sum_mul, heval_zero r, zero_mul]
  let L_lim : ℂ := (-(γ⁻¹ : ℂ)) ^ v_min * (Q j_max).eval (γ⁻¹ : ℂ) * L ^ (j_max : ℕ)
  have hterm_lim : ∀ j ∈ S,
      Tendsto (term j) atTop (𝓝 (if j = j_max then L_lim else 0)) := by
    intro j hj
    have hz_sub : ∀ r, z r - (γ⁻¹ : ℂ) = (-(γ⁻¹ : ℂ)) * (w r : ℂ) := fun r ↦ by
      simp only [z]
      push_cast
      have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
      field_simp
      ring
    have hF_eq : ∀ r, F.evalAt (z r) = U r * R r := fun r ↦ by
      simp only [R]
      exact (mul_div_cancel₀ _ (hU_ne r)).symm
    have hQ_lim : Tendsto (fun r ↦ (Q j).eval (z r)) atTop (𝓝 ((Q j).eval (γ⁻¹ : ℂ))) :=
      (Q j).continuous.continuousAt.tendsto.comp hz_lim
    have hR_lim : Tendsto (fun r ↦ (R r) ^ (j : ℕ)) atTop (𝓝 (L ^ (j : ℕ))) := hlim.pow j
    have hbase : Tendsto (fun r ↦ (-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (z r) * (R r) ^ (j : ℕ))
        atTop (𝓝 ((-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (γ⁻¹ : ℂ) * L ^ (j : ℕ))) :=
      (tendsto_const_nhds.mul hQ_lim).mul hR_lim
    by_cases hjj : j = j_max
    · subst hjj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have heq : term j_max = fun r ↦
          (-(γ⁻¹ : ℂ)) ^ v_min * (Q j_max).eval (z r) * (R r) ^ (j_max : ℕ) := by
        ext r
        simp only [term]
        rw [hPQ j_max hj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, hz_sub, mul_pow, hv_max, hF_eq, mul_pow]
        have hden1 : (w r : ℂ) ^ v_min ≠ 0 := pow_ne_zero _ (hw_ne r)
        have hden2 : (U r) ^ (j_max : ℕ) ≠ 0 := pow_ne_zero _ (hU_ne r)
        field_simp
      rw [heq]
      simpa only [L_lim, hv_max] using hbase
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjj)]
      rcases (hv_le j hj).eq_or_lt with hv_eq | hv_lt
      · have hj_lt : (j : ℕ) < (j_max : ℕ) :=
          lt_of_le_of_ne (Fin.le_def.mp (hj_le_max j hj hv_eq.symm)) (Fin.val_ne_of_ne hjj)
        have heq : term j = fun r ↦
            (-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (z r) * (R r) ^ (j : ℕ) *
              ((U r)⁻¹) ^ ((j_max : ℕ) - (j : ℕ)) := by
          ext r
          simp only [term]
          rw [hPQ j hj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, hz_sub, mul_pow, ← hv_eq, hF_eq, mul_pow]
          have hjmax_split : (j_max : ℕ) = (j : ℕ) + ((j_max : ℕ) - (j : ℕ)) := by omega
          conv_lhs => rw [hjmax_split, pow_add]
          rw [inv_pow]
          have hden1 : (w r : ℂ) ^ v_min ≠ 0 := pow_ne_zero _ (hw_ne r)
          have hden2 : (U r) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (hU_ne r)
          have hden3 : (U r) ^ ((j_max : ℕ) - (j : ℕ)) ≠ 0 := pow_ne_zero _ (hU_ne r)
          field_simp
        rw [heq, show (0 : ℂ) =
            ((-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (γ⁻¹ : ℂ) * L ^ (j : ℕ)) * 0 by ring]
        exact hbase.mul (tendsto_inv_neg_log_pow_complex hw hw0 (by omega))
      · rcases le_or_gt (j : ℕ) (j_max : ℕ) with hle | hlt
        · have heq : term j = fun r ↦
              (-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (z r) * (R r) ^ (j : ℕ) *
                ((w r : ℂ) ^ (v j - v_min)) * ((U r)⁻¹) ^ ((j_max : ℕ) - (j : ℕ)) := by
            ext r
            simp only [term]
            rw [hPQ j hj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, hz_sub, mul_pow, hF_eq, mul_pow]
            have hv_split : v j = v_min + (v j - v_min) := by omega
            have hj_split : (j_max : ℕ) = (j : ℕ) + ((j_max : ℕ) - (j : ℕ)) := by omega
            rw [show (w r : ℂ) ^ v j = (w r : ℂ) ^ v_min * (w r : ℂ) ^ (v j - v_min) by
              conv_lhs => rw [hv_split, pow_add]]
            rw [show (U r) ^ (j_max : ℕ) = (U r) ^ (j : ℕ) * (U r) ^ ((j_max : ℕ) - (j : ℕ)) by
              conv_lhs => rw [hj_split, pow_add]]
            rw [inv_pow]
            have hden1 : (w r : ℂ) ^ v_min ≠ 0 := pow_ne_zero _ (hw_ne r)
            have hden2 : (U r) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (hU_ne r)
            have hden3 : (U r) ^ ((j_max : ℕ) - (j : ℕ)) ≠ 0 := pow_ne_zero _ (hU_ne r)
            field_simp
          have hw_pow : Tendsto (fun r ↦ (w r : ℂ) ^ (v j - v_min)) atTop (𝓝 0) := by
            have hw_c : Tendsto (fun r ↦ (w r : ℂ)) atTop (𝓝 0) := by
              simpa [Function.comp_def] using
                Complex.continuous_ofReal.continuousAt.tendsto.comp hw0
            simpa [zero_pow (Nat.sub_pos_of_lt hv_lt).ne'] using hw_c.pow (v j - v_min)
          have hU_bdd : Tendsto (fun r ↦ ((U r)⁻¹) ^ ((j_max : ℕ) - (j : ℕ))) atTop
              (𝓝 (if (j_max : ℕ) = (j : ℕ) then 1 else 0)) := by
            by_cases heq_j : (j_max : ℕ) = (j : ℕ)
            · simp [heq_j]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq_j)]
              exact tendsto_inv_neg_log_pow_complex hw hw0 (by omega)
          rw [heq, show (0 : ℂ) =
              ((-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (γ⁻¹ : ℂ) * L ^ (j : ℕ)) * 0 *
                (if (j_max : ℕ) = (j : ℕ) then 1 else 0) by ring]
          exact (hbase.mul hw_pow).mul hU_bdd
        · have heq : term j = fun r ↦
              (-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (z r) * (R r) ^ (j : ℕ) *
                (((w r ^ (v j - v_min) * (-Real.log (w r)) ^ ((j : ℕ) - (j_max : ℕ)) : ℝ) :
                  ℂ)) := by
            ext r
            simp only [term]
            rw [hPQ j hj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, hz_sub, mul_pow, hF_eq, mul_pow]
            have hv_split : v j = v_min + (v j - v_min) := by omega
            have hj_split : (j : ℕ) = (j_max : ℕ) + ((j : ℕ) - (j_max : ℕ)) := by omega
            rw [show (w r : ℂ) ^ v j = (w r : ℂ) ^ v_min * (w r : ℂ) ^ (v j - v_min) by
              conv_lhs => rw [hv_split, pow_add]]
            rw [show (U r) ^ (j : ℕ) = (U r) ^ (j_max : ℕ) * (U r) ^ ((j : ℕ) - (j_max : ℕ)) by
              conv_lhs => rw [hj_split, pow_add]]
            have hU_rpow : (U r) ^ ((j : ℕ) - (j_max : ℕ)) =
                (((-Real.log (w r)) ^ ((j : ℕ) - (j_max : ℕ)) : ℝ) : ℂ) := by
              simp [U]
            rw [hU_rpow]
            push_cast
            have hden1 : (w r : ℂ) ^ v_min ≠ 0 := pow_ne_zero _ (hw_ne r)
            have hden2 : (U r) ^ (j_max : ℕ) ≠ 0 := pow_ne_zero _ (hU_ne r)
            field_simp
          have hlog_pow : Tendsto (fun r ↦
              (((w r ^ (v j - v_min) * (-Real.log (w r)) ^ ((j : ℕ) - (j_max : ℕ)) : ℝ) :
                ℂ))) atTop (𝓝 0) := by
            simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_pow_mul_neg_log_nhds_zero hw hw0 (Nat.sub_pos_of_lt hv_lt)
                ((j : ℕ) - (j_max : ℕ)))
          rw [heq, show (0 : ℂ) =
              ((-(γ⁻¹ : ℂ)) ^ v j * (Q j).eval (γ⁻¹ : ℂ) * L ^ (j : ℕ)) * 0 by ring]
          exact hbase.mul hlog_pow
  have hsum_lim : Tendsto (fun r ↦ ∑ j ∈ S, term j r) atTop (𝓝 L_lim) := by
    simpa [Finset.sum_ite_eq', hj_max_S] using tendsto_finsetSum S hterm_lim
  have hsum_zero : Tendsto (fun r ↦ ∑ j ∈ S, term j r) atTop (𝓝 0) := by
    simp only [hterm_sum_zero]
    exact tendsto_const_nhds
  have hL_zero : L_lim = 0 := tendsto_nhds_unique hsum_lim hsum_zero
  have hγ_ne : (-(γ⁻¹ : ℂ)) ^ v_min ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne')))
  have hQj_ne : (Q j_max).eval (γ⁻¹ : ℂ) ≠ 0 := hQ_eval j_max hj_max_S
  have hLpow_ne : L ^ (j_max : ℕ) ≠ 0 := pow_ne_zero _ hL
  exact mul_ne_zero (mul_ne_zero hγ_ne hQj_ne) hLpow_ne hL_zero

end LogObstruction

/-! ### Part 3: Jungen's Theorem -/

section Jungen

private theorem onOpenDisc_of_isEquivalent_mul_pow_div {F : ℂ⟦X⟧} {c : ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hF : (fun n : ℕ ↦ coeff n F) ~[atTop] fun n ↦ c * (γ : ℂ) ^ n / (n : ℂ)) :
    F.OnOpenDisc γ⁻¹ := by
  rw [onOpenDisc_iff]
  intro r hr hrγ
  rw [isRestricted_iff']
  obtain ⟨C, hC_nonneg, hC⟩ := hF.isBigO.exists_nonneg
  have hγr_nonneg : 0 ≤ γ * r := mul_nonneg hγ.le hr.le
  have hγr_lt : γ * r < 1 := by
    calc γ * r < γ * γ⁻¹ := mul_lt_mul_of_pos_left hrγ hγ
      _ = 1 := mul_inv_cancel₀ hγ.ne'
  have hpow : Tendsto (fun n : ℕ ↦ (C * ‖c‖) * (γ * r) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγr_nonneg hγr_lt)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hpow
  filter_upwards [hC.bound, eventually_ge_atTop 1] with n hn_bound hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnorm_rhs : ‖c * (γ : ℂ) ^ n / (n : ℂ)‖ ≤ ‖c‖ * γ ^ n := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ.le,
      Complex.norm_natCast]
    exact div_le_self (by positivity) hn_ge1
  calc ‖coeff n F‖ * r ^ n
      ≤ (C * ‖c * (γ : ℂ) ^ n / (n : ℂ)‖) * r ^ n :=
        mul_le_mul_of_nonneg_right hn_bound (pow_nonneg hr.le n)
    _ ≤ (C * (‖c‖ * γ ^ n)) * r ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_rhs hC_nonneg)
          (pow_nonneg hr.le n)
    _ = (C * ‖c‖) * (γ * r) ^ n := by rw [mul_pow]; ring

/-- **Jungen's theorem** (coefficient-equivalence form): if `m ≥ 1`, `c ≠ 0`, `γ > 0`, and
`a n ~ c * γ ^ n / n ^ m` as `n → ∞`, then the formal power series `mk a : ℂ⟦X⟧` is not
algebraic over `ℂ[X]`. -/
theorem not_isAlgebraic_of_isEquivalent_mul_pow_div {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : c ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) {a : ℕ → ℂ}
    (ha : a ~[atTop] fun n ↦ c * (γ : ℂ) ^ n / (n : ℂ) ^ m) :
    ¬ IsAlgebraic ℂ[X] (mk a) := by
  intro hAlg
  let F : ℂ⟦X⟧ := (fun g : ℂ⟦X⟧ ↦ X * d⁄dX g)^[m - 1] (mk a)
  have hF_alg : IsAlgebraic ℂ[X] F := isAlgebraic_theta_iterate hAlg (m - 1)
  have hF_coeff : ∀ n : ℕ, coeff n F = (n : ℂ) ^ (m - 1) * a n := fun n ↦ by
    simp only [F, coeff_theta_iterate, coeff_mk]
  have hF_asymp : (fun n : ℕ ↦ coeff n F) ~[atTop] fun n ↦ c * (γ : ℂ) ^ n / (n : ℂ) := by
    have hmul : (fun n : ℕ ↦ (n : ℂ) ^ (m - 1) * a n) ~[atTop]
        fun n ↦ (n : ℂ) ^ (m - 1) * (c * (γ : ℂ) ^ n / (n : ℂ) ^ m) :=
      IsEquivalent.refl.mul ha
    refine (hmul.congr_left (Eventually.of_forall fun n ↦ (hF_coeff n).symm)).trans_eventuallyEq
      ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (n : ℂ) ^ m = (n : ℂ) ^ (m - 1) * (n : ℂ) := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [hpow]
    field_simp
  have hdisc : F.OnOpenDisc γ⁻¹ := onOpenDisc_of_isEquivalent_mul_pow_div hγ hF_asymp
  let w : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 2)
  have hw : ∀ r : ℕ, 0 < w r ∧ w r < 1 := fun r ↦ by
    have hr2 : (1 : ℝ) < (r : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hr2⟩
  have hw0 : Tendsto w atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun r ↦ F.evalAt (((1 - w r) / γ : ℝ) : ℂ) /
      (-Real.log (w r) : ℂ)) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hδ_pos : 0 < ε / (2 * ‖c‖) := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hF_asymp.isLittleO.bound hδ_pos)
    let N : ℕ := max N₀ 1
    let B : ℝ := ∑ n ∈ Finset.range N, ‖coeff n F - c * (γ : ℂ) ^ n / (n : ℂ)‖ * γ⁻¹ ^ n
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlog_tend : Tendsto (fun r ↦ -Real.log (w r)) atTop atTop :=
      tendsto_neg_log_atTop hw hw0
    obtain ⟨R₀, hR₀⟩ :=
      Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop hlog_tend :
        Tendsto (fun r ↦ B / (-Real.log (w r))) atTop (𝓝 0)) (ε / 2) (half_pos hε)
    refine ⟨R₀, fun r hr ↦ ?_⟩
    let x : ℝ := 1 - w r
    let z : ℂ := ((x / γ : ℝ) : ℂ)
    have hx_pos : 0 < x := sub_pos.mpr (hw r).2
    have hx_lt : x < 1 := sub_lt_self 1 (hw r).1
    have hx_abs : |x| < 1 := by rwa [abs_of_pos hx_pos]
    have hz_norm : ‖z‖ < γ⁻¹ := by
      have hz_pos : 0 < x / γ := div_pos hx_pos hγ
      rw [Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_eq_mul_inv]
      exact mul_lt_of_lt_one_left (inv_pos.mpr hγ) hx_lt
    have hz_norm_le : ‖z‖ ≤ γ⁻¹ := hz_norm.le
    have hlog_pos : 0 < -Real.log (w r) :=
      neg_pos.mpr (Real.log_neg (hw r).1 (hw r).2)
    have hF_sum : HasSum (fun n : ℕ ↦ coeff n F * z ^ n) (F.evalAt z) := by
      simpa [smul_eq_mul] using hdisc.hasSum_evalAt hz_norm
    have hreal_log : HasSum (fun n : ℕ ↦ x ^ n / (n : ℝ)) (-Real.log (w r)) := by
      simpa [x, sub_sub_cancel] using hasSum_pow_div_natCast_real hx_abs
    have hC_log : HasSum (fun n : ℕ ↦ c * (γ : ℂ) ^ n / (n : ℂ) * z ^ n)
        (c * (-Real.log (w r) : ℂ)) := by
      have h1 : HasSum (fun n : ℕ ↦ ((x ^ n / (n : ℝ) : ℝ) : ℂ)) (-Real.log (w r) : ℂ) := by
        simpa using Complex.ofRealCLM.hasSum hreal_log
      have h2 := h1.mul_left c
      refine h2.congr_fun fun n ↦ ?_
      cases n with
      | zero => simp
      | succ n =>
        simp only [z, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, div_pow]
        have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
        have hnc : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp
    have hdiff : HasSum (fun n : ℕ ↦ (coeff n F - c * (γ : ℂ) ^ n / (n : ℂ)) * z ^ n)
        (F.evalAt z - c * (-Real.log (w r) : ℂ)) := by
      simpa only [sub_mul] using hF_sum.sub hC_log
    have hsplit := hdiff.summable.sum_add_tsum_nat_add N
    rw [hdiff.tsum_eq] at hsplit
    have hprefix : ‖∑ n ∈ Finset.range N,
        (coeff n F - c * (γ : ℂ) ^ n / (n : ℂ)) * z ^ n‖ ≤ B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_norm_le n)
        (norm_nonneg _)
    have htail_term : ∀ k : ℕ,
        ‖(coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) * z ^ (k + N)‖ ≤
          (ε / 2) * (x ^ (k + N) / ((k + N : ℕ) : ℝ)) := fun k ↦ by
      have hkN0 : N₀ ≤ k + N := le_trans (le_max_left N₀ 1) (Nat.le_add_left N k)
      have hkN1 : 1 ≤ k + N := le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)
      have hbd := hN₀ (k + N) hkN0
      dsimp only [Pi.sub_apply] at hbd
      have hnorm_zpow : ‖z ^ (k + N)‖ = x ^ (k + N) / γ ^ (k + N) := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (div_pos hx_pos hγ).le, div_pow]
      have hnorm_rhs : ‖c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)‖ =
          ‖c‖ * γ ^ (k + N) / ((k + N : ℕ) : ℝ) := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ.le,
          Complex.norm_natCast]
      rw [norm_mul, hnorm_zpow]
      calc ‖coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)‖ *
            (x ^ (k + N) / γ ^ (k + N))
          ≤ ((ε / (2 * ‖c‖)) * (‖c‖ * γ ^ (k + N) / ((k + N : ℕ) : ℝ))) *
              (x ^ (k + N) / γ ^ (k + N)) := by
            gcongr; rwa [hnorm_rhs] at hbd
        _ = (ε / 2) * (x ^ (k + N) / ((k + N : ℕ) : ℝ)) := by
            have hγpow : γ ^ (k + N) ≠ 0 := pow_ne_zero _ hγ.ne'
            have hnc : ‖c‖ ≠ 0 := hc_pos.ne'
            field_simp
    have htail_sum :
        ‖∑' k : ℕ, (coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) *
            z ^ (k + N)‖ ≤
          (ε / 2) * (-Real.log (w r)) := by
      have hs_tail : Summable fun k : ℕ ↦ (ε / 2) * (x ^ (k + N) / ((k + N : ℕ) : ℝ)) :=
        ((summable_nat_add_iff N).mpr hreal_log.summable).mul_left (ε / 2)
      have hnorm_tail : Summable fun k : ℕ ↦
          ‖(coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) * z ^ (k + N)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_term hs_tail
      have hts1 : ‖∑' k : ℕ, (coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) *
            z ^ (k + N)‖ ≤
          ∑' k : ℕ, ‖(coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) *
            z ^ (k + N)‖ := norm_tsum_le_tsum_norm hnorm_tail
      have hts2 : ∑' k : ℕ, ‖(coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) *
            z ^ (k + N)‖ ≤
          ∑' k : ℕ, (ε / 2) * (x ^ (k + N) / ((k + N : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum htail_term hnorm_tail hs_tail
      have htail_le_log : ∑' k : ℕ, (x ^ (k + N) / ((k + N : ℕ) : ℝ)) ≤ -Real.log (w r) := by
        have hs_real := hreal_log.summable.sum_add_tsum_nat_add N
        rw [hreal_log.tsum_eq] at hs_real
        have hpref_nonneg : 0 ≤ ∑ n ∈ Finset.range N, x ^ n / (n : ℝ) :=
          Finset.sum_nonneg fun n _ ↦ div_nonneg (pow_nonneg hx_pos.le n) (Nat.cast_nonneg n)
        linarith
      calc ‖∑' k : ℕ, (coeff (k + N) F - c * (γ : ℂ) ^ (k + N) / ((k + N : ℕ) : ℂ)) *
              z ^ (k + N)‖
          ≤ ∑' k : ℕ, (ε / 2) * (x ^ (k + N) / ((k + N : ℕ) : ℝ)) := hts1.trans hts2
        _ = (ε / 2) * ∑' k : ℕ, (x ^ (k + N) / ((k + N : ℕ) : ℝ)) := tsum_mul_left
        _ ≤ (ε / 2) * (-Real.log (w r)) :=
            mul_le_mul_of_nonneg_left htail_le_log (half_pos hε).le
    have htotal : ‖F.evalAt z - c * (-Real.log (w r) : ℂ)‖ ≤ B + (ε / 2) * (-Real.log (w r)) := by
      rw [← hsplit]
      exact (norm_add_le _ _).trans (add_le_add hprefix htail_sum)
    have hB_lt : B / (-Real.log (w r)) < ε / 2 := by
      have h := hR₀ r hr
      rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg hB_nonneg hlog_pos.le)] at h
      exact h
    rw [dist_eq_norm]
    have hlog_nz : Real.log (w r) ≠ 0 := (Real.log_neg (hw r).1 (hw r).2).ne
    have hlog_ne : (-Real.log (w r) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_neg]
      exact Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    calc ‖F.evalAt z / (-Real.log (w r) : ℂ) - c‖
        = ‖(F.evalAt z - c * (-Real.log (w r) : ℂ)) / (-Real.log (w r) : ℂ)‖ := by
          congr 1; rw [sub_div, mul_div_cancel_right₀ _ hlog_ne]
      _ = ‖F.evalAt z - c * (-Real.log (w r) : ℂ)‖ / (-Real.log (w r)) := by
          rw [norm_div, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
      _ ≤ (B + (ε / 2) * (-Real.log (w r))) / (-Real.log (w r)) :=
          div_le_div_of_nonneg_right htotal hlog_pos.le
      _ = B / (-Real.log (w r)) + ε / 2 := by field_simp [hlog_nz]; ring
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact not_isAlgebraic_of_tendsto_log_ratio hγ hdisc hw hw0 hc hlim hF_alg

/-- **Jungen's theorem** (power-series form): if `m ≥ 1`, `c ≠ 0`, `γ > 0`, and
`coeff n f ~ c * γ ^ n / n ^ m` as `n → ∞`, then `f : ℂ⟦X⟧` is not algebraic over `ℂ[X]`. -/
theorem not_isAlgebraic_of_isEquivalent_coeff_mul_pow_div {f : ℂ⟦X⟧} {m : ℕ} (hm : 1 ≤ m)
    {c : ℂ} (hc : c ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    (hf : (fun n : ℕ ↦ coeff n f) ~[atTop] fun n ↦ c * (γ : ℂ) ^ n / (n : ℂ) ^ m) :
    ¬ IsAlgebraic ℂ[X] f := by
  have hmk : f = mk (fun n : ℕ ↦ coeff n f) := by
    ext n
    simp
  rw [hmk]
  exact not_isAlgebraic_of_isEquivalent_mul_pow_div hm hc hγ hf

end Jungen

/-! ### Part 4: Bostan's Criterion and Witnesses -/

section Bostan

private theorem map_derivative_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R⟦X⟧) : (d⁄dX f).map φ = d⁄dX (f.map φ) := by
  ext n
  simp [coeff_derivative]

private theorem map_theta_iterate {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R⟦X⟧) (m : ℕ) :
    ((fun g : R⟦X⟧ ↦ X * d⁄dX g)^[m] f).map φ =
      (fun g : S⟦X⟧ ↦ X * d⁄dX g)^[m] (f.map φ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_X,
      map_derivative_eq]

private theorem onOpenDisc_of_coeff_bounds {f : ℝ⟦X⟧} {C K : ℝ} (hK : 0 < K)
    (hupper : ∀ n : ℕ, 1 ≤ n → |coeff n f| ≤ C * K ^ n) :
    f.OnOpenDisc K⁻¹ := by
  rw [onOpenDisc_iff]
  intro r hr hrK
  rw [isRestricted_iff']
  have hKr_nonneg : 0 ≤ K * r := mul_nonneg hK.le hr.le
  have hKr_lt : K * r < 1 := by
    calc K * r < K * K⁻¹ := mul_lt_mul_of_pos_left hrK hK
      _ = 1 := mul_inv_cancel₀ hK.ne'
  have hpow : Tendsto (fun n : ℕ ↦ C * (K * r) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hKr_nonneg hKr_lt)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn1
  calc ‖coeff n f‖ * r ^ n ≤ (C * K ^ n) * r ^ n := by
        gcongr; simpa [Real.norm_eq_abs] using hupper n hn1
    _ = C * (K * r) ^ n := by rw [mul_pow]; ring

/-- **Bostan's criterion** (complexified form): if `m ≥ 1`, `c, C, K > 0`, and
`c * K ^ n / n ^ m ≤ a n ≤ C * K ^ n / n ^ m` for all `n ≥ 1`, then `(mk a).map (algebraMap ℝ ℂ)`
is not algebraic over `ℂ[X]`. -/
theorem not_isAlgebraic_map_of_bounds_mul_pow_div {m : ℕ} (hm : 1 ≤ m) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hK : 0 < K) {a : ℕ → ℝ}
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ^ m ≤ a n ∧ a n ≤ C * K ^ n / (n : ℝ) ^ m) :
    ¬ IsAlgebraic ℂ[X] ((mk a).map (algebraMap ℝ ℂ)) := by
  intro hAlg
  let f : ℝ⟦X⟧ := (fun g : ℝ⟦X⟧ ↦ X * d⁄dX g)^[m - 1] (mk a)
  let F : ℂ⟦X⟧ := (fun g : ℂ⟦X⟧ ↦ X * d⁄dX g)^[m - 1] ((mk a).map (algebraMap ℝ ℂ))
  have hF_alg : IsAlgebraic ℂ[X] F := isAlgebraic_theta_iterate hAlg (m - 1)
  have hF_eq : F = f.map (algebraMap ℝ ℂ) :=
    (map_theta_iterate (algebraMap ℝ ℂ) (mk a) (m - 1)).symm
  have hf_bounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ≤ coeff n f ∧ coeff n f ≤ C * K ^ n / (n : ℝ) := by
    intro n hn1
    have hcoeff : coeff n f = (n : ℝ) ^ (m - 1) * a n := by
      simp only [f, coeff_theta_iterate, coeff_mk]
    have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_pow_nonneg : 0 ≤ (n : ℝ) ^ (m - 1) := by positivity
    obtain ⟨hlo, hhi⟩ := hbounds n hn1
    rw [hcoeff]
    have hpow_lo := mul_le_mul_of_nonneg_left hlo hn_pow_nonneg
    have hpow_hi := mul_le_mul_of_nonneg_left hhi hn_pow_nonneg
    have hid_lo : (n : ℝ) ^ (m - 1) * (c * K ^ n / (n : ℝ) ^ m) = c * K ^ n / (n : ℝ) := by
      rw [hpow]
      field_simp [hn_pos.ne']
    have hid_hi : (n : ℝ) ^ (m - 1) * (C * K ^ n / (n : ℝ) ^ m) = C * K ^ n / (n : ℝ) := by
      rw [hpow]
      field_simp [hn_pos.ne']
    exact ⟨hid_lo ▸ hpow_lo, hid_hi ▸ hpow_hi⟩
  have hf_disc : f.OnOpenDisc K⁻¹ := by
    refine onOpenDisc_of_coeff_bounds (C := C) hK fun n hn1 ↦ ?_
    obtain ⟨hlo, hhi⟩ := hf_bounds n hn1
    have hnonneg : 0 ≤ coeff n f := le_trans (by positivity) hlo
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [abs_of_nonneg hnonneg]
    exact hhi.trans (div_le_self (by positivity) hn_ge1)
  have hF_disc : F.OnOpenDisc K⁻¹ := by
    rw [hF_eq]
    exact hf_disc.map (algebraMap ℝ ℂ) (C := 1) fun x ↦ by simp [Complex.norm_real]
  let w : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 2)
  have hw : ∀ r : ℕ, 0 < w r ∧ w r < 1 := fun r ↦ by
    have hr2 : (1 : ℝ) < (r : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hr2⟩
  have hw0 : Tendsto w atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ratio : ℕ → ℝ := fun r ↦ f.evalAt ((1 - w r) / K) / (-Real.log (w r))
  have hratio_Icc : ∀ᶠ r in atTop, ratio r ∈ Set.Icc (c / 2) (2 * C) := by
    have hlog_tend : Tendsto (fun r ↦ -Real.log (w r)) atTop atTop :=
      tendsto_neg_log_atTop hw hw0
    have hdiv_tend : Tendsto (fun r ↦ |coeff 0 f| / (-Real.log (w r))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_tend
    have hc_ev : ∀ᶠ r in atTop, |coeff 0 f| / (-Real.log (w r)) ≤ c / 2 :=
      hdiv_tend.eventually (Iic_mem_nhds (half_pos hc))
    have hC_ev : ∀ᶠ r in atTop, |coeff 0 f| / (-Real.log (w r)) ≤ C :=
      hdiv_tend.eventually (Iic_mem_nhds hC)
    filter_upwards [hc_ev, hC_ev] with r hrc hrC
    let x : ℝ := 1 - w r
    have hx_pos : 0 < x := sub_pos.mpr (hw r).2
    have hx_lt : x < 1 := sub_lt_self 1 (hw r).1
    have hx_abs : |x| < 1 := by rwa [abs_of_pos hx_pos]
    have hxK_norm : ‖x / K‖ < K⁻¹ := by
      have hpos : 0 < x / K := div_pos hx_pos hK
      rw [Real.norm_of_nonneg hpos.le, div_eq_mul_inv]
      exact mul_lt_of_lt_one_left (inv_pos.mpr hK) hx_lt
    have hlog_pos : 0 < -Real.log (w r) := neg_pos.mpr (Real.log_neg (hw r).1 (hw r).2)
    have hlog_nz : Real.log (w r) ≠ 0 := (Real.log_neg (hw r).1 (hw r).2).ne
    have hf_sum : HasSum (fun n : ℕ ↦ coeff n f * (x / K) ^ n) (f.evalAt (x / K)) := by
      simpa [smul_eq_mul] using hf_disc.hasSum_evalAt hxK_norm
    have hf_shift : HasSum (fun k : ℕ ↦ coeff (k + 1) f * (x / K) ^ (k + 1))
        (f.evalAt (x / K) - coeff 0 f) := by
      have h := (hasSum_nat_add_iff' 1).mpr hf_sum
      simpa [sub_eq_add_neg, add_comm] using h
    have hlog_sum : HasSum (fun n : ℕ ↦ x ^ n / (n : ℝ)) (-Real.log (w r)) := by
      simpa [x, sub_sub_cancel] using hasSum_pow_div_natCast_real hx_abs
    have hlog_shift : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (w r)) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hlog_sum
    have hterm_bounds : ∀ k : ℕ,
        c * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ≤ coeff (k + 1) f * (x / K) ^ (k + 1) ∧
          coeff (k + 1) f * (x / K) ^ (k + 1) ≤ C * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      intro k
      obtain ⟨hlo, hhi⟩ := hf_bounds (k + 1) (Nat.succ_pos k)
      have hxK_pow : 0 ≤ (x / K) ^ (k + 1) := pow_nonneg (div_pos hx_pos hK).le _
      have hid : ∀ A : ℝ, (A * K ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (x / K) ^ (k + 1) =
          A * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun A ↦ by
        rw [div_pow]
        have hKpow : K ^ (k + 1) ≠ 0 := pow_ne_zero _ hK.ne'
        field_simp
      exact ⟨(hid c) ▸ mul_le_mul_of_nonneg_right hlo hxK_pow,
        (hid C) ▸ mul_le_mul_of_nonneg_right hhi hxK_pow⟩
    have hsum_lo : c * (-Real.log (w r)) ≤ f.evalAt (x / K) - coeff 0 f :=
      hasSum_le (fun k ↦ (hterm_bounds k).1) (hlog_shift.mul_left c) hf_shift
    have hsum_hi : f.evalAt (x / K) - coeff 0 f ≤ C * (-Real.log (w r)) :=
      hasSum_le (fun k ↦ (hterm_bounds k).2) hf_shift (hlog_shift.mul_left C)
    have hc0_lo : -(coeff 0 f) ≤ |coeff 0 f| := neg_le_abs _
    have hc0_hi : coeff 0 f ≤ |coeff 0 f| := le_abs_self _
    have hdiv_lo : c / 2 ≤ ratio r := by
      have h1 : c + coeff 0 f / (-Real.log (w r)) ≤ ratio r := by
        have hsum_lo' : c * (-Real.log (w r)) + coeff 0 f ≤ f.evalAt (x / K) := by linarith
        have hsplit : (c * (-Real.log (w r)) + coeff 0 f) / (-Real.log (w r)) =
            c + coeff 0 f / (-Real.log (w r)) := by
          field_simp [hlog_nz]; ring
        rw [← hsplit]
        exact div_le_div_of_nonneg_right hsum_lo' hlog_pos.le
      have h2 : -|coeff 0 f| / (-Real.log (w r)) ≤ coeff 0 f / (-Real.log (w r)) := by
        gcongr
        linarith
      have h3 : -(c / 2) ≤ -|coeff 0 f| / (-Real.log (w r)) := by
        rw [neg_div]
        exact neg_le_neg hrc
      linarith
    have hdiv_hi : ratio r ≤ 2 * C := by
      have h1 : ratio r ≤ C + coeff 0 f / (-Real.log (w r)) := by
        have hsum_hi' : f.evalAt (x / K) ≤ C * (-Real.log (w r)) + coeff 0 f := by linarith
        have hsplit : (C * (-Real.log (w r)) + coeff 0 f) / (-Real.log (w r)) =
            C + coeff 0 f / (-Real.log (w r)) := by
          field_simp [hlog_nz]; ring
        rw [← hsplit]
        exact div_le_div_of_nonneg_right hsum_hi' hlog_pos.le
      have h2 : coeff 0 f / (-Real.log (w r)) ≤ |coeff 0 f| / (-Real.log (w r)) := by
        gcongr
      linarith
    exact ⟨hdiv_lo, hdiv_hi⟩
  obtain ⟨L₀, hL₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_Icc.tendsto_subseq' hratio_Icc.frequently
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (half_pos hc) hL₀_mem.1
  have hL₀_ne : (L₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₀_pos.ne'
  let w' : ℕ → ℝ := w ∘ φ
  have hw' : ∀ k : ℕ, 0 < w' k ∧ w' k < 1 := fun k ↦ hw (φ k)
  have hw0' : Tendsto w' atTop (𝓝 0) := hw0.comp hφ_mono.tendsto_atTop
  have hlim_c : Tendsto (fun k ↦ F.evalAt (((1 - w' k) / K : ℝ) : ℂ) /
      (-Real.log (w' k) : ℂ)) atTop (𝓝 (L₀ : ℂ)) := by
    have heq : (fun k ↦ F.evalAt (((1 - w' k) / K : ℝ) : ℂ) / (-Real.log (w' k) : ℂ)) =
        fun k ↦ ((ratio (φ k) : ℝ) : ℂ) := by
      ext k
      have hev : F.evalAt (((1 - w' k) / K : ℝ) : ℂ) = ((f.evalAt ((1 - w' k) / K) : ℝ) : ℂ) := by
        rw [hF_eq, evalAt_map_algebraMap, evalAt_def, evalAt_def, Complex.ofReal_tsum]
        refine tsum_congr fun n ↦ ?_
        simp [Algebra.smul_def]
      rw [hev]
      simp [ratio, w']
    rw [heq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hφ_lim
  exact not_isAlgebraic_of_tendsto_log_ratio hK hF_disc hw' hw0' hL₀_ne hlim_c hF_alg

/-- **Bostan's criterion** (real power-series form): if `m ≥ 1`, `c, C, K > 0`, and
`c * K ^ n / n ^ m ≤ a n ≤ C * K ^ n / n ^ m` for all `n ≥ 1`, then `mk a : ℝ⟦X⟧` is not
algebraic over `ℝ[X]`. -/
theorem not_isAlgebraic_of_bounds_mul_pow_div {m : ℕ} (hm : 1 ≤ m) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hK : 0 < K) {a : ℕ → ℝ}
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ^ m ≤ a n ∧ a n ≤ C * K ^ n / (n : ℝ) ^ m) :
    ¬ IsAlgebraic ℝ[X] (mk a) :=
  fun h ↦ not_isAlgebraic_map_of_bounds_mul_pow_div hm hc hC hK hbounds
    (isAlgebraic_map_algebraMap_of_isAlgebraic h)

/-- **Bostan's criterion** (complexified coefficient form for an arbitrary `f : ℝ⟦X⟧`). -/
theorem not_isAlgebraic_map_of_coeff_bounds_mul_pow_div {f : ℝ⟦X⟧} {m : ℕ} (hm : 1 ≤ m)
    {c C K : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ^ m ≤ coeff n f ∧ coeff n f ≤ C * K ^ n / (n : ℝ) ^ m) :
    ¬ IsAlgebraic ℂ[X] (f.map (algebraMap ℝ ℂ)) := by
  have hmk : f = mk (fun n : ℕ ↦ coeff n f) := by
    ext n
    simp
  rw [hmk]
  exact not_isAlgebraic_map_of_bounds_mul_pow_div hm hc hC hK hbounds

/-- **Bostan's criterion** (coefficient form for an arbitrary `f : ℝ⟦X⟧`). -/
theorem not_isAlgebraic_of_coeff_bounds_mul_pow_div {f : ℝ⟦X⟧} {m : ℕ} (hm : 1 ≤ m)
    {c C K : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ^ m ≤ coeff n f ∧ coeff n f ≤ C * K ^ n / (n : ℝ) ^ m) :
    ¬ IsAlgebraic ℝ[X] f :=
  fun h ↦ not_isAlgebraic_map_of_coeff_bounds_mul_pow_div hm hc hC hK hbounds
    (isAlgebraic_map_algebraMap_of_isAlgebraic h)

end Bostan

/-! ### Part 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Bostan's criterion: the harmonic-coefficient series
`∑_{n ≥ 1} X ^ n / n = -log (1 - X)` in `ℝ⟦X⟧` is not algebraic over `ℝ[X]`. -/
theorem not_isAlgebraic_harmonicSeries :
    ¬ IsAlgebraic ℝ[X] (mk fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ)⁻¹) := by
  refine not_isAlgebraic_of_bounds_mul_pow_div (m := 1) le_rfl (c := 1) (C := 1) (K := 1)
    one_pos one_pos one_pos fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by omega
  simp [hn0, one_div]

/-- Non-vacuity witness for Jungen's theorem: the complex harmonic-coefficient series
`∑_{n ≥ 1} X ^ n / n` in `ℂ⟦X⟧` is not algebraic over `ℂ[X]`. -/
theorem not_isAlgebraic_harmonicSeries_complex :
    ¬ IsAlgebraic ℂ[X] (mk fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (n : ℂ)⁻¹) := by
  refine not_isAlgebraic_of_isEquivalent_mul_pow_div (m := 1) le_rfl (c := 1) one_ne_zero
    (γ := 1) one_pos ?_
  refine (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp [hn0, one_div]

/-- Sharpness witness for `1 ≤ m`: the geometric series `mk 1 = ∑ X ^ n` satisfies
`coeff n (mk 1) = 1 * 1 ^ n / n ^ 0` (exponent `m = 0`), yet IS algebraic over `ℝ[X]` because
`(1 - X) * mk 1 = 1`. -/
theorem isAlgebraic_mk_one : IsAlgebraic ℝ[X] (mk (1 : ℕ → ℝ)) := by
  refine ⟨Polynomial.C (1 - Polynomial.X) * Polynomial.X - 1, fun h0 ↦ ?_, ?_⟩
  · have h1 := congrArg (fun p : (ℝ[X])[X] ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
      Polynomial.coeff_one, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    have h00 := congrArg (fun q : ℝ[X] ↦ q.coeff 0) h1
    simp at h00
  · have hgeom : (1 - X : ℝ⟦X⟧) * mk (1 : ℕ → ℝ) = 1 := by
      ext n
      cases n with
      | zero => simp [sub_mul]
      | succ n => simp [sub_mul, coeff_succ_X_mul]
    have hX : algebraMap ℝ[X] ℝ⟦X⟧ Polynomial.X = X := by
      rw [algebraMap_apply', Polynomial.coe_X, map_X]
    simp only [map_sub, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C, hX, hgeom,
      sub_self]

end Witnesses

end PowerSeries
