module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Normalized Finite Blaschke Products, Rybkin's $L^1$ Estimate, and Composition Closure

This module develops four reusable tools for finite Blaschke products on the unit disc
`Metric.ball (0 : ℂ) 1` and their boundary extensions on the unit circle:

1. **Origin-fixing finite Blaschke products with positive derivative at `0`**:
   `Complex.normalizedBlaschkeFactor_eq_norm_div`, `Complex.normalizedBlaschkeFactor_apply_zero`,
   and `Complex.exists_normalized_blaschkeProduct_of_deriv_zero_pos`, rewriting a finite Blaschke
   product fixing `0` with positive real derivative at `0` as
   $z \prod_{a \in A'} b_a^{\mathrm{norm}}(z)$ with $B'(0) = \prod_{a \in A'} \|a\| \le \|a\|$.
2. **Exact boundary argument identity and circle chord bounds**:
   `Complex.blaschkeArgTerm`, `Complex.normalizedBlaschkeFactor_exp_I_eq_exp_blaschkeArgTerm`,
   `Complex.arg_normalizedBlaschkeFactor_exp_I`, `Complex.norm_sub_le_abs_arg_div`, and
   `Multiset.norm_prod_sub_one_le`.
3. **Rybkin's $L^1$ estimate and Frostman envelope**:
   `Complex.rybkinBound`, `Complex.rybkinBound_mono`, `Complex.integral_abs_blaschkeArgTerm_le`,
   `Complex.integrable_norm_normalizedBlaschkeFactor_sub_one`,
   `Complex.integral_norm_normalizedBlaschkeFactor_sub_one_le`,
   `Complex.summable_one_sub_of_summable_frostman`,
   `Complex.summable_one_sub_of_summable_frostman_of_tendsto_one`,
   `Complex.summable_rybkinBound_of_summable_frostman`, and the sharpness witness
   `Complex.exists_summable_frostman_not_summable_one_sub`.
4. **Finite Blaschke characterization and closure under composition**:
   `Complex.analyticOrderAt_blaschkeProduct`, `Complex.finsum_analyticOrderNatAt_blaschkeProduct`,
   `Complex.exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one`, and
   `Complex.exists_blaschkeProduct_comp`.

## Main declarations

- `Complex.normalizedBlaschkeFactor_eq_norm_div`, `Complex.normalizedBlaschkeFactor_apply_zero`,
  `Complex.exists_normalized_blaschkeProduct_of_deriv_zero_pos`, `Complex.blaschkeArgTerm`,
  `Complex.normalizedBlaschkeFactor_exp_I_eq_exp_blaschkeArgTerm`,
  `Complex.arg_normalizedBlaschkeFactor_exp_I`, `Complex.norm_sub_le_abs_arg_div`,
  `Multiset.norm_prod_sub_one_le`, `Complex.rybkinBound`, `Complex.rybkinBound_mono`,
  `Complex.integral_abs_blaschkeArgTerm_le`,
  `Complex.integrable_norm_normalizedBlaschkeFactor_sub_one`,
  `Complex.integral_norm_normalizedBlaschkeFactor_sub_one_le`,
  `Complex.summable_one_sub_of_summable_frostman`,
  `Complex.summable_one_sub_of_summable_frostman_of_tendsto_one`,
  `Complex.summable_rybkinBound_of_summable_frostman`,
  `Complex.exists_summable_frostman_not_summable_one_sub`,
  `Complex.analyticOrderAt_blaschkeProduct`, `Complex.finsum_analyticOrderNatAt_blaschkeProduct`,
  `Complex.exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one`,
  `Complex.exists_blaschkeProduct_comp`

## References

* Gustavo Rodrigues Ferreira, *A note on forward iteration of inner functions*, arXiv:2206.00374
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric Filter MeasureTheory Real
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Normalized finite Blaschke products fixing the origin -/

section NormalizedBlaschkeOrigin

/-- Alternative ratio representation of the normalized Blaschke factor for nonzero center $a$:
$b_a^{\mathrm{norm}}(z) = (\|a\| / a) \cdot (a - z) / (1 - \overline{a} z)$. -/
theorem normalizedBlaschkeFactor_eq_norm_div {a : ℂ} (ha0 : a ≠ 0) (z : ℂ) :
    normalizedBlaschkeFactor a z =
      ((‖a‖ : ℂ) / a) * ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
  congr 1
  have hnorm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  rw [div_eq_div_iff hnorm ha0, Complex.conj_mul' a, sq]

/-- Evaluating any normalized Blaschke factor at $0$ yields $\|a\|$. -/
@[simp, grind =]
theorem normalizedBlaschkeFactor_apply_zero (a : ℂ) :
    normalizedBlaschkeFactor a 0 = (‖a‖ : ℂ) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · rw [normalizedBlaschkeFactor_eq_norm_div ha0]
    simp [div_mul_cancel₀ _ ha0]

private lemma blaschkeFactor_eq_phase_mul_normalizedBlaschkeFactor {a : ℂ} (ha0 : a ≠ 0) (z : ℂ) :
    blaschkeFactor a z = (-(a / (‖a‖ : ℂ))) * normalizedBlaschkeFactor a z := by
  have hnorm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  rw [blaschkeFactor_def, normalizedBlaschkeFactor_eq_norm_div ha0]
  field_simp [ha0, hnorm]
  ring

private lemma blaschkeProduct_eq_phase_mul_normalizedProd (u : Circle) {A' : Multiset ℂ}
    (hA'0 : ∀ a ∈ A', a ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ,
      blaschkeProduct u A' z = c * (A'.map fun a ↦ normalizedBlaschkeFactor a z).prod := by
  induction A' using Multiset.induction_on with
  | empty =>
    exact ⟨(u : ℂ), Circle.norm_coe u, fun z ↦ by simp [blaschkeProduct_zero]⟩
  | cons a s ih =>
    have ha0 : a ≠ 0 := hA'0 a (Multiset.mem_cons_self a s)
    have hs0 : ∀ b ∈ s, b ≠ 0 := fun b hb ↦ hA'0 b (Multiset.mem_cons_of_mem hb)
    obtain ⟨c, hc, hprod⟩ := ih hs0
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    refine ⟨(-(a / (‖a‖ : ℂ))) * c, ?_, fun z ↦ ?_⟩
    · rw [norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg hapos.le, div_self hapos.ne', hc,
        one_mul]
    · rw [blaschkeProduct_cons, hprod z, blaschkeFactor_eq_phase_mul_normalizedBlaschkeFactor ha0 z,
        Multiset.map_cons, Multiset.prod_cons]
      ring

private lemma multiset_map_norm_prod_le_one {B : Multiset ℂ} (hB : ∀ x ∈ B, ‖x‖ < 1) :
    (B.map norm).prod ≤ 1 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hb : ‖b‖ ≤ 1 := (hB b (Multiset.mem_cons_self b t)).le
    have ht : (t.map norm).prod ≤ 1 := ih fun x hx ↦ hB x (Multiset.mem_cons_of_mem hx)
    have ht0 : 0 ≤ (t.map norm).prod :=
      Multiset.prod_nonneg fun r hr ↦ by
        rcases Multiset.mem_map.mp hr with ⟨x, _, rfl⟩
        exact norm_nonneg x
    nlinarith [norm_nonneg b]

private lemma multiset_map_norm_prod_le_of_mem {A' : Multiset ℂ} (hA' : ∀ a ∈ A', ‖a‖ < 1)
    {a : ℂ} (ha : a ∈ A') :
    (A'.map norm).prod ≤ ‖a‖ := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.prod_cons]
  have hB : (B.map norm).prod ≤ 1 :=
    multiset_map_norm_prod_le_one fun x hx ↦ hA' x (Multiset.mem_cons_of_mem hx)
  nlinarith [norm_nonneg a]

/-- A finite Blaschke product fixing the origin with positive real derivative at $0$ factors as
$B(z) = z \prod_{a \in A'} b_a^{\mathrm{norm}}(z)$ over its multiset $A'$ of nonzero zeros in
$B(0, 1)$, with $B'(0) = \prod_{a \in A'} \|a\|$ and $\mathrm{Re}(B'(0)) \le \|a\|$ for
every $a \in A'$. -/
theorem exists_normalized_blaschkeProduct_of_deriv_zero_pos (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (h0 : blaschkeProduct u A 0 = 0)
    (him : (deriv (blaschkeProduct u A) 0).im = 0)
    (hre : 0 < (deriv (blaschkeProduct u A) 0).re) :
    ∃ A' : Multiset ℂ,
      A = 0 ::ₘ A' ∧
      (∀ a ∈ A', a ≠ 0 ∧ ‖a‖ < 1) ∧
      A'.card + 1 = A.card ∧
      (∀ z : ℂ, blaschkeProduct u A z = z * (A'.map fun a ↦ normalizedBlaschkeFactor a z).prod) ∧
      deriv (blaschkeProduct u A) 0 = (((A'.map norm).prod : ℝ) : ℂ) ∧
      ∀ a ∈ A', (deriv (blaschkeProduct u A) 0).re ≤ ‖a‖ := by
  classical
  have hmem0 : (0 : ℂ) ∈ A :=
    (blaschkeProduct_eq_zero_iff u hA (mem_ball_self zero_lt_one)).mp h0
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hmem0
  have hA'_zeros : IsUnitDiscBlaschkeZeros A' := (isUnitDiscBlaschkeZeros_cons.mp hA).2
  have hA'_ne : ∀ a ∈ A', a ≠ 0 := by
    intro a ha ha0
    subst ha0
    have hcount : 2 ≤ (0 ::ₘ A').count (0 : ℂ) := by
      rw [Multiset.count_cons_self]
      exact Nat.succ_le_succ (Multiset.count_pos.mpr ha)
    have hd0 : deriv (blaschkeProduct u (0 ::ₘ A')) 0 = 0 :=
      (hasDerivAt_blaschkeProduct_zero_of_two_le_count u hA hcount).deriv
    rw [hd0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hfactor : ∀ z : ℂ, blaschkeProduct u (0 ::ₘ A') z = z * blaschkeProduct u A' z := by
    intro z
    rw [blaschkeProduct_cons, blaschkeFactor_zero]
  have hdiffA' : DifferentiableAt ℂ (blaschkeProduct u A') 0 :=
    differentiableAt_blaschkeProduct_of_mem_closedBall u hA'_zeros
      (mem_closedBall_self zero_le_one)
  have hderiv0 : deriv (blaschkeProduct u (0 ::ₘ A')) 0 = blaschkeProduct u A' 0 := by
    have hd : HasDerivAt (fun z ↦ z * blaschkeProduct u A' z)
        (1 * blaschkeProduct u A' 0 + 0 * deriv (blaschkeProduct u A') 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hdiffA'.hasDerivAt
    have hd' : HasDerivAt (blaschkeProduct u (0 ::ₘ A')) (blaschkeProduct u A' 0) 0 := by
      simpa using hd.congr_of_eventuallyEq (Eventually.of_forall hfactor)
    exact hd'.deriv
  obtain ⟨c, hc_norm, hc_eq⟩ := blaschkeProduct_eq_phase_mul_normalizedProd u hA'_ne
  have hprod0 : (A'.map fun a ↦ normalizedBlaschkeFactor a 0).prod =
      (((A'.map norm).prod : ℝ) : ℂ) := by
    have hmap : (A'.map fun a ↦ normalizedBlaschkeFactor a 0) =
        (A'.map norm).map Complex.ofRealHom := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun a _ ↦ normalizedBlaschkeFactor_apply_zero a
    rw [hmap, ← map_multiset_prod Complex.ofRealHom]
    rfl
  have hP_pos : 0 < (A'.map norm).prod :=
    Multiset.prod_pos fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨a, ha, rfl⟩
      exact norm_pos_iff.mpr (hA'_ne a ha)
  have hd_eq : deriv (blaschkeProduct u (0 ::ₘ A')) 0 = c * (((A'.map norm).prod : ℝ) : ℂ) := by
    rw [hderiv0, hc_eq 0, hprod0]
  have hcim : c.im = 0 := by
    rw [hd_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him).resolve_right hP_pos.ne'
  have hcre_pos : 0 < c.re := by
    rw [hd_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    exact pos_of_mul_pos_left hre hP_pos.le
  have hc_one : c = 1 := by
    have hceq : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
    have hcre_one : c.re = 1 := by
      rw [hceq, Complex.norm_of_nonneg hcre_pos.le] at hc_norm
      exact hc_norm
    rw [hceq, hcre_one, Complex.ofReal_one]
  have hderiv_final : deriv (blaschkeProduct u (0 ::ₘ A')) 0 = (((A'.map norm).prod : ℝ) : ℂ) := by
    rw [hd_eq, hc_one, one_mul]
  refine ⟨A', rfl, fun a ha ↦ ⟨hA'_ne a ha, hA'_zeros a ha⟩, by simp, fun z ↦ ?_,
    hderiv_final, fun a ha ↦ ?_⟩
  · rw [hfactor z, hc_eq z, hc_one, one_mul]
  · rw [hderiv_final, Complex.ofReal_re]
    exact multiset_map_norm_prod_le_of_mem hA'_zeros ha

end NormalizedBlaschkeOrigin

/-! ### Exact boundary argument identity and circle chord bounds -/

section BoundaryArgumentAndChordBounds

/-- Boundary argument term
$-2 \arctan\!\bigl((1 - r) / ((1 + r) \tan((\theta - \alpha) / 2))\bigr)$ of a normalized
Blaschke factor centered at $r e^{i\alpha}$ evaluated at $e^{i\theta}$. -/
noncomputable def blaschkeArgTerm (r α θ : ℝ) : ℝ :=
  -2 * Real.arctan ((1 - r) / ((1 + r) * Real.tan ((θ - α) / 2)))

/-- Definitional unfolding of `Complex.blaschkeArgTerm`. -/
theorem blaschkeArgTerm_def (r α θ : ℝ) :
    blaschkeArgTerm r α θ =
      -2 * Real.arctan ((1 - r) / ((1 + r) * Real.tan ((θ - α) / 2))) := rfl

/-- The boundary argument term always lies strictly inside $(-\pi, \pi)$. -/
theorem abs_blaschkeArgTerm_lt_pi (r α θ : ℝ) : |blaschkeArgTerm r α θ| < Real.pi := by
  rw [blaschkeArgTerm_def, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlt : |Real.arctan ((1 - r) / ((1 + r) * Real.tan ((θ - α) / 2)))| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  linarith

/-- Adding $2\pi$ to the boundary angle leaves `Complex.blaschkeArgTerm` unchanged. -/
@[simp]
theorem blaschkeArgTerm_add_two_pi (r α θ : ℝ) :
    blaschkeArgTerm r α (θ + 2 * Real.pi) = blaschkeArgTerm r α θ := by
  rw [blaschkeArgTerm_def, blaschkeArgTerm_def]
  have harg : (θ + 2 * Real.pi - α) / 2 = (θ - α) / 2 + Real.pi := by ring
  rw [harg, Real.tan_add_pi]

/-- `Complex.blaschkeArgTerm r α` is $2\pi$-periodic in the boundary angle. -/
theorem blaschkeArgTerm_periodic (r α : ℝ) :
    Function.Periodic (blaschkeArgTerm r α) (2 * Real.pi) :=
  fun θ ↦ blaschkeArgTerm_add_two_pi r α θ

/-- `Complex.blaschkeArgTerm r α` is odd about $\theta = \alpha$. -/
theorem blaschkeArgTerm_sub_self_neg (r α u : ℝ) :
    blaschkeArgTerm r α (α - u) = -blaschkeArgTerm r α (α + u) := by
  rw [blaschkeArgTerm_def, blaschkeArgTerm_def]
  have h1 : (α - u - α) / 2 = -(u / 2) := by ring
  have h2 : (α + u - α) / 2 = u / 2 := by ring
  rw [h1, h2, Real.tan_neg, mul_neg, div_neg, Real.arctan_neg]
  ring

/-- Translation invariance of `Complex.blaschkeArgTerm` in the center angle $\alpha$. -/
theorem blaschkeArgTerm_add_right (r α θ : ℝ) :
    blaschkeArgTerm r α (θ + α) = blaschkeArgTerm r 0 θ := by
  simp [blaschkeArgTerm_def]

/-- Nontriviality witness: `Complex.blaschkeArgTerm` takes a strictly negative value at
$(r, \alpha, \theta) = (1 / 2, 0, \pi / 2)$. -/
theorem blaschkeArgTerm_half_zero_pi_div_two_lt_zero :
    blaschkeArgTerm (1 / 2) 0 (Real.pi / 2) < 0 := by
  rw [blaschkeArgTerm_def]
  have harg : (Real.pi / 2 - 0) / 2 = Real.pi / 4 := by ring
  rw [harg, Real.tan_pi_div_four]
  have hpos : 0 < Real.arctan ((1 - (1 / 2 : ℝ)) / ((1 + (1 / 2 : ℝ)) * 1)) := by
    rw [Real.arctan_pos]
    norm_num
  linarith

private lemma exp_mul_I_eq_sq_half (u : ℝ) :
    Complex.exp ((u : ℂ) * Complex.I) =
      Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((u / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exp_mul_I_eq_one_add_I_tan_div {u : ℝ} (hcos : Real.cos (u / 2) ≠ 0) :
    Complex.exp ((u : ℂ) * Complex.I) =
      (1 + Complex.I * (Real.tan (u / 2) : ℂ)) / (1 - Complex.I * (Real.tan (u / 2) : ℂ)) := by
  have hcos_c : (Real.cos (u / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hden_ne : (1 : ℂ) - Complex.I * (Real.tan (u / 2) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero,
      Complex.zero_re] at hre
    exact one_ne_zero hre
  have hcs_sq : ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) *
      ((Real.cos (u / 2) : ℂ) - (Real.sin (u / 2) : ℂ) * Complex.I) = 1 := by
    have hpyth_c : ((Real.cos (u / 2) : ℂ) ^ 2 + (Real.sin (u / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (u / 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hpyth_c - (Real.sin (u / 2) : ℂ) ^ 2 * hI2
  rw [eq_div_iff hden_ne, exp_mul_I_eq_sq_half, Complex.exp_mul_I,
    show (Complex.cos ((u / 2 : ℝ) : ℂ) + Complex.sin ((u / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) by
      rw [Complex.ofReal_cos, Complex.ofReal_sin],
    Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hnum : (1 : ℂ) - Complex.I * ((Real.sin (u / 2) : ℂ) / (Real.cos (u / 2) : ℂ)) =
      ((Real.cos (u / 2) : ℂ) - (Real.sin (u / 2) : ℂ) * Complex.I) / (Real.cos (u / 2) : ℂ) := by
    field_simp [hcos_c]
  have hnum' : (1 : ℂ) + Complex.I * ((Real.sin (u / 2) : ℂ) / (Real.cos (u / 2) : ℂ)) =
      ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) / (Real.cos (u / 2) : ℂ) := by
    field_simp [hcos_c]
  rw [hnum, hnum']
  calc ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) *
        ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) *
        (((Real.cos (u / 2) : ℂ) - (Real.sin (u / 2) : ℂ) * Complex.I) / (Real.cos (u / 2) : ℂ))
      = ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) *
        (((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) *
          ((Real.cos (u / 2) : ℂ) - (Real.sin (u / 2) : ℂ) * Complex.I)) /
        (Real.cos (u / 2) : ℂ) := by ring
    _ = ((Real.cos (u / 2) : ℂ) + (Real.sin (u / 2) : ℂ) * Complex.I) /
        (Real.cos (u / 2) : ℂ) := by rw [hcs_sq, mul_one]

/-- Exact unimodular boundary formula for a normalized Blaschke factor: for $0 < \|a\| < 1$ and
$e^{i\theta} \ne e^{i\arg a}$, `normalizedBlaschkeFactor a (exp (θ * I))` equals
`exp ((Complex.blaschkeArgTerm ‖a‖ (arg a) θ) * I)`. -/
theorem normalizedBlaschkeFactor_exp_I_eq_exp_blaschkeArgTerm {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1) {θ : ℝ}
    (hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ Complex.exp ((Complex.arg a : ℂ) * Complex.I)) :
    normalizedBlaschkeFactor a (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((blaschkeArgTerm ‖a‖ (Complex.arg a) θ : ℂ) * Complex.I) := by
  set r : ℝ := ‖a‖
  set α : ℝ := Complex.arg a
  set u : ℝ := θ - α
  have hr_pos : 0 < r := norm_pos_iff.mpr ha0
  have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have ha_polar : a = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I a).symm
  have hconj_a : starRingEnd ℂ a = (r : ℂ) * Complex.exp ((-(α : ℂ)) * Complex.I) := by
    rw [ha_polar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_mul]
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((u : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast [u]; ring
  have hcancel : Complex.exp ((-(α : ℂ)) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hred : normalizedBlaschkeFactor a (Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r : ℂ) - Complex.exp ((u : ℂ) * Complex.I)) /
        (1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) := by
    rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    have hr_def : ‖a‖ = r := rfl
    rw [hr_def, hconj_a, ha_polar, hexp_θ,
      show (r : ℂ) * Complex.exp ((-(α : ℂ)) * Complex.I) / (r : ℂ) =
        Complex.exp ((-(α : ℂ)) * Complex.I) by field_simp [hr_c_ne],
      ← mul_div_assoc]
    congr 1
    · linear_combination
        ((r : ℂ) - Complex.exp ((u : ℂ) * Complex.I)) * hcancel
    · linear_combination
        -(r : ℂ) * Complex.exp ((u : ℂ) * Complex.I) * hcancel
  rw [hred]
  have hu_ne : Complex.exp ((u : ℂ) * Complex.I) ≠ 1 := fun h1 ↦
    hne (by rw [hexp_θ, h1, mul_one])
  by_cases hcos : Real.cos (u / 2) = 0
  · have hsin_sq : (Real.sin (u / 2) : ℂ) ^ 2 = 1 := by
      have hpyth := Real.cos_sq_add_sin_sq (u / 2)
      rw [hcos, zero_pow two_ne_zero, zero_add] at hpyth
      exact_mod_cast hpyth
    have hexp_neg1 : Complex.exp ((u : ℂ) * Complex.I) = -1 := by
      rw [exp_mul_I_eq_sq_half, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos, Complex.ofReal_zero, zero_add]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hsin_sq * Complex.I ^ 2 + hI2
    have hr1_ne : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + r ≠ 0)
    have htan0 : Real.tan (u / 2) = 0 := by rw [Real.tan_eq_sin_div_cos, hcos, div_zero]
    rw [hexp_neg1, blaschkeArgTerm_def]
    simp only [show θ - α = u from rfl, htan0, mul_zero, div_zero, Real.arctan_zero, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [show (r : ℂ) - -1 = 1 + (r : ℂ) by ring, show 1 - (r : ℂ) * -1 = 1 + (r : ℂ) by ring,
      div_self hr1_ne]
  · set t : ℝ := Real.tan (u / 2)
    have ht_ne : t ≠ 0 := by
      intro ht0
      have hsin0 : Real.sin (u / 2) = 0 := by
        dsimp [t] at ht0
        rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at ht0
        exact ht0.resolve_right hcos
      have hcos_sq : (Real.cos (u / 2) : ℂ) ^ 2 = 1 := by
        have hpyth := Real.cos_sq_add_sin_sq (u / 2)
        rw [hsin0, zero_pow two_ne_zero, add_zero] at hpyth
        exact_mod_cast hpyth
      apply hu_ne
      rw [exp_mul_I_eq_sq_half, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hsin0, Complex.ofReal_zero, zero_mul, add_zero, ← sq]
      exact hcos_sq
    set s : ℝ := (1 - r) / ((1 + r) * t)
    set β : ℝ := Real.arctan s
    have hβ_cos : Real.cos (-β) ≠ 0 := by
      rw [Real.cos_neg]
      exact (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan s,
        Real.arctan_lt_pi_div_two s⟩).ne'
    have hrhs : Complex.exp ((blaschkeArgTerm r α θ : ℂ) * Complex.I) =
        (1 - Complex.I * (s : ℂ)) / (1 + Complex.I * (s : ℂ)) := by
      have heq_arg : blaschkeArgTerm r α θ = -2 * β := rfl
      rw [heq_arg]
      have hhalf : (-2 * β) / 2 = -β := by ring
      have h := exp_mul_I_eq_one_add_I_tan_div (u := -2 * β) (by rwa [hhalf])
      rw [hhalf, Real.tan_neg, Real.tan_arctan] at h
      push_cast at h ⊢
      rw [h]; congr 1 <;> ring
    rw [hrhs, exp_mul_I_eq_one_add_I_tan_div hcos]
    have h1_t : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
    have h1_s : (1 : ℂ) + Complex.I * (s : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
    have hden_lhs : (1 : ℂ) -
        (r : ℂ) * ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ≠ 0 := by
      rw [← exp_mul_I_eq_one_add_I_tan_div hcos]
      intro h0
      have hn := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr_pos.le,
        norm_one] at hn
      linarith
    have hs_eq : (s : ℂ) * ((1 + (r : ℂ)) * (t : ℂ)) = 1 - (r : ℂ) := by
      have hs_r : s * ((1 + r) * t) = 1 - r :=
        div_mul_cancel₀ (1 - r) (mul_ne_zero (by linarith : (1 : ℝ) + r ≠ 0) ht_ne)
      exact_mod_cast hs_r
    rw [div_eq_div_iff hden_lhs h1_s]
    apply mul_right_cancel₀ h1_t
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((r : ℂ) - (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) *
          (1 + Complex.I * (s : ℂ)) * (1 - Complex.I * (t : ℂ))
        = ((r : ℂ) * (1 - Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ))) *
          (1 + Complex.I * (s : ℂ)) := by field_simp [h1_t]
      _ = ((1 - Complex.I * (t : ℂ)) - (r : ℂ) * (1 + Complex.I * (t : ℂ))) *
          (1 - Complex.I * (s : ℂ)) := by
            linear_combination 2 * hs_eq -
              2 * ((1 + (r : ℂ)) * (t : ℂ)) * (s : ℂ) * hI2
      _ = (1 - Complex.I * (s : ℂ)) *
          (1 - (r : ℂ) * ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)))) *
          (1 - Complex.I * (t : ℂ)) := by field_simp [h1_t]

/-- Principal argument identity for a normalized Blaschke factor on the unit circle:
$\arg(b_a^{\mathrm{norm}}(e^{i\theta}))$ equals `Complex.blaschkeArgTerm ‖a‖ (Complex.arg a) θ`
whenever $0 < \|a\| < 1$ and $e^{i\theta} \ne e^{i\arg a}$. -/
theorem arg_normalizedBlaschkeFactor_exp_I {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) {θ : ℝ}
    (hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ Complex.exp ((Complex.arg a : ℂ) * Complex.I)) :
    Complex.arg (normalizedBlaschkeFactor a (Complex.exp ((θ : ℂ) * Complex.I))) =
      blaschkeArgTerm ‖a‖ (Complex.arg a) θ := by
  rw [normalizedBlaschkeFactor_exp_I_eq_exp_blaschkeArgTerm ha0 ha hne, Complex.arg_exp_mul_I]
  have hlt := abs_lt.mp (abs_blaschkeArgTerm_lt_pi ‖a‖ (Complex.arg a) θ)
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hlt.1, by linarith [hlt.2]⟩

/-- Chord-to-argument bound between unimodular complex numbers: if $\|z\| = \|w\| = 1$, then
$\|z - w\| \le |\arg(z / w)|$. -/
theorem norm_sub_le_abs_arg_div {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ≤ |Complex.arg (z / w)| := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hzw_norm : ‖z / w‖ = 1 := by rw [norm_div, hz, hw, div_one]
  set θ : ℝ := Complex.arg (z / w)
  have hpolar : z / w = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z / w)
    rw [hzw_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hsub : z - w = (z / w - 1) * w := by field_simp [hw0]
  calc ‖z - w‖
      = ‖z / w - 1‖ := by rw [hsub, norm_mul, hw, mul_one]
    _ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by rw [hpolar, mul_comm _ Complex.I]
    _ ≤ |θ| := (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

/-- Telescoping bound for a finite product of contractive elements in a seminormed commutative ring:
if $\|z\| \le 1$ for every $z \in s$, then $\|\prod_{z \in s} z - 1\| \le \sum_{z \in s} \|z - 1\|$.
-/
theorem _root_.Multiset.norm_prod_sub_one_le {R : Type*} [SeminormedCommRing R]
    {s : Multiset R} (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    ‖s.prod - 1‖ ≤ (s.map fun z ↦ ‖z - 1‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, ‖z‖ ≤ 1 := fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have hsplit : a * t.prod - 1 = a * (t.prod - 1) + (a - 1) := by ring
    rw [hsplit]
    calc ‖a * (t.prod - 1) + (a - 1)‖
        ≤ ‖a * (t.prod - 1)‖ + ‖a - 1‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖t.prod - 1‖ + ‖a - 1‖ := add_le_add_left (norm_mul_le _ _) _
      _ ≤ 1 * ‖t.prod - 1‖ + ‖a - 1‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) _
      _ = ‖t.prod - 1‖ + ‖a - 1‖ := by rw [one_mul]
      _ ≤ (t.map fun z ↦ ‖z - 1‖).sum + ‖a - 1‖ := add_le_add_left (ih ht) _
      _ = ‖a - 1‖ + (t.map fun z ↦ ‖z - 1‖).sum := add_comm _ _

end BoundaryArgumentAndChordBounds

/-! ### Rybkin's $L^1$ integral estimate and Frostman envelope -/

section RybkinEstimateAndFrostman

/-- Rybkin's Frostman envelope function
$R(x) := (2 + \log(2\pi^2)) x + 2 x \log(1 / x)$. -/
noncomputable def rybkinBound (x : ℝ) : ℝ :=
  (2 + Real.log (2 * Real.pi ^ 2)) * x + 2 * x * Real.log (1 / x)

/-- Definitional unfolding of `Complex.rybkinBound`. -/
theorem rybkinBound_def (x : ℝ) :
    rybkinBound x = (2 + Real.log (2 * Real.pi ^ 2)) * x + 2 * x * Real.log (1 / x) := rfl

/-- At $x = 0$, the Rybkin envelope vanishes. -/
@[simp, grind =]
theorem rybkinBound_zero : rybkinBound 0 = 0 := by
  simp [rybkinBound_def]

/-- The Rybkin envelope is nonnegative on $[0, 1]$. -/
theorem rybkinBound_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ rybkinBound x := by
  rw [rybkinBound_def]
  have hlogpi : 0 < Real.log (2 * Real.pi ^ 2) := by
    apply Real.log_pos
    nlinarith [Real.pi_gt_three]
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hlogx : 0 ≤ Real.log (1 / x) :=
      Real.log_nonneg ((one_le_div hx_pos).mpr hx.2)
    positivity

/-- Nontriviality witness: the Rybkin envelope is strictly positive at $x = 1 / 2$. -/
theorem rybkinBound_half_pos : 0 < rybkinBound (1 / 2) := by
  rw [rybkinBound_def]
  have hlogpi : 0 < Real.log (2 * Real.pi ^ 2) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  have hlog2 : 0 ≤ Real.log (1 / (1 / 2 : ℝ)) :=
    Real.log_nonneg (by norm_num)
  positivity

/-- Monotonicity of Rybkin's Frostman envelope on $[0, 1]$. -/
theorem rybkinBound_mono : MonotoneOn rybkinBound (Set.Icc (0 : ℝ) 1) := by
  have heq : ∀ x : ℝ, rybkinBound x =
      (2 + Real.log (2 * Real.pi ^ 2)) * x - 2 * (x * Real.log x) := by
    intro x
    rw [rybkinBound_def, one_div, Real.log_inv]
    ring
  have hcont : ContinuousOn rybkinBound (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous rybkinBound := by
      have hfun : rybkinBound =
          fun x ↦ (2 + Real.log (2 * Real.pi ^ 2)) * x - 2 * (x * Real.log x) := funext heq
      rw [hfun]
      exact (continuous_const.mul continuous_id).sub
        (continuous_const.mul Real.continuous_mul_log)
    exact hc.continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt rybkinBound (Real.log (2 * Real.pi ^ 2) - 2 * Real.log x) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 + Real.log (2 * Real.pi ^ 2)) * y)
        (2 + Real.log (2 * Real.pi ^ 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 + Real.log (2 * Real.pi ^ 2))
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
      have hval : (1 : ℝ) * Real.log x + x * x⁻¹ = Real.log x + 1 := by
        rw [one_mul, mul_inv_cancel₀ hx0]
      rwa [hval] at hm
    have h3 : HasDerivAt (fun y : ℝ ↦ (2 + Real.log (2 * Real.pi ^ 2)) * y - 2 * (y * Real.log y))
        ((2 + Real.log (2 * Real.pi ^ 2)) - 2 * (Real.log x + 1)) x :=
      h1.sub (h2.const_mul 2)
    have hval : (2 + Real.log (2 * Real.pi ^ 2)) - 2 * (Real.log x + 1) =
        Real.log (2 * Real.pi ^ 2) - 2 * Real.log x := by ring
    rw [hval] at h3
    exact h3.congr_of_eventuallyEq (Eventually.of_forall heq)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
  rw [(hderiv x hx).deriv]
  rw [interior_Icc] at hx
  have hlogpi : 0 < Real.log (2 * Real.pi ^ 2) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  have hlogx : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
  linarith

private lemma intervalIntegrable_abs_blaschkeArgTerm (r α a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ |blaschkeArgTerm r α θ|) volume a b := by
  have htan_meas : Measurable (fun θ : ℝ ↦ Real.tan ((θ - α) / 2)) := by
    have hlin : Measurable (fun θ : ℝ ↦ (θ - α) / 2) :=
      (measurable_id.sub measurable_const).div_const 2
    have htan : (fun θ : ℝ ↦ Real.tan ((θ - α) / 2)) =
        fun θ ↦ Real.sin ((θ - α) / 2) / Real.cos ((θ - α) / 2) :=
      funext fun θ ↦ Real.tan_eq_sin_div_cos _
    rw [htan]
    exact (Real.continuous_sin.measurable.comp hlin).div
      (Real.continuous_cos.measurable.comp hlin)
  have hmeas : Measurable (fun θ : ℝ ↦ |blaschkeArgTerm r α θ|) := by
    have harg : Measurable (fun θ : ℝ ↦ (1 - r) / ((1 + r) * Real.tan ((θ - α) / 2))) :=
      measurable_const.div (measurable_const.mul htan_meas)
    have harctan : Measurable (fun θ : ℝ ↦ blaschkeArgTerm r α θ) :=
      measurable_const.mul (Real.measurable_arctan.comp harg)
    exact continuous_abs.measurable.comp harctan
  have hbound : ∀ θ : ℝ, ‖|blaschkeArgTerm r α θ|‖ ≤ Real.pi := by
    intro θ
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_blaschkeArgTerm_lt_pi r α θ).le
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Real.pi))
    hmeas.aestronglyMeasurable (Eventually.of_forall hbound)

/-- Rybkin's $L^1$ integral estimate for a single normalized Blaschke factor's boundary argument:
for $0 < r < 1$ and $\alpha \in \mathbb{R}$, $(2\pi)^{-1} \int_0^{2\pi} |\Phi(r, \alpha, \theta)|
\,d\theta$ (with $\Phi$ given by `Complex.blaschkeArgTerm`) is bounded above by
$(2 + \log(2\pi^2))(1 - r) + 2(1 - r)\log\frac{1}{1 - r}$. -/
theorem integral_abs_blaschkeArgTerm_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |blaschkeArgTerm r α θ| ≤
      (2 + Real.log (2 * Real.pi ^ 2)) * (1 - r) + 2 * (1 - r) * Real.log (1 / (1 - r)) := by
  set δ : ℝ := 1 - r
  have hδ0 : 0 < δ := sub_pos.mpr hr1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith
  have hper : Function.Periodic (fun θ : ℝ ↦ |blaschkeArgTerm r α θ|) (2 * Real.pi) :=
    fun θ ↦ by simp [blaschkeArgTerm_add_two_pi]
  have hshift1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), |blaschkeArgTerm r α θ|) =
      ∫ θ in (α - Real.pi)..(α + Real.pi), |blaschkeArgTerm r α θ| := by
    have h := hper.intervalIntegral_add_eq (α - Real.pi) 0
    have h1 : α - Real.pi + 2 * Real.pi = α + Real.pi := by ring
    rw [zero_add, h1] at h
    exact h.symm
  have hshift2 : (∫ θ in (α - Real.pi)..(α + Real.pi), |blaschkeArgTerm r α θ|) =
      ∫ u in (-Real.pi)..Real.pi, |blaschkeArgTerm r 0 u| := by
    have h := intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ |blaschkeArgTerm r α θ|) α
      (a := -Real.pi) (b := Real.pi)
    have h1 : -Real.pi + α = α - Real.pi := by ring
    have h2 : Real.pi + α = α + Real.pi := by ring
    rw [h1, h2] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [blaschkeArgTerm_add_right]
  have heven : (∫ u in (-Real.pi)..Real.pi, |blaschkeArgTerm r 0 u|) =
      2 * ∫ u in (0 : ℝ)..Real.pi, |blaschkeArgTerm r 0 u| := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_blaschkeArgTerm r 0 (-Real.pi) 0)
      (intervalIntegrable_abs_blaschkeArgTerm r 0 0 Real.pi)
    have hneg : (∫ u in (-Real.pi)..(0 : ℝ), |blaschkeArgTerm r 0 u|) =
        ∫ u in (0 : ℝ)..Real.pi, |blaschkeArgTerm r 0 u| := by
      have hsub := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ |blaschkeArgTerm r 0 u|)
        (a := -Real.pi) (b := 0)
      simp only [neg_zero, neg_neg] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hodd := blaschkeArgTerm_sub_self_neg r 0 u
      simp only [zero_sub, zero_add] at hodd
      rw [hodd, abs_neg]
    rw [← hsplit, hneg, two_mul]
  have hscale : (∫ u in (0 : ℝ)..Real.pi, |blaschkeArgTerm r 0 u|) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), |blaschkeArgTerm r 0 (2 * t)| := by
    have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ |blaschkeArgTerm r 0 u|)
      (two_ne_zero (α := ℝ)) (a := 0) (b := Real.pi / 2)
    have h1 : (2 : ℝ) * 0 = 0 := by ring
    have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [h1, h2, smul_eq_mul] at h
    have h' := congrArg (fun x : ℝ ↦ 2 * x) h
    simpa [mul_assoc] using h'.symm
  have hred : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |blaschkeArgTerm r α θ| =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), |blaschkeArgTerm r 0 (2 * t)| := by
    rw [hshift1, hshift2, heven, hscale]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne]
  rw [hred]
  have hint_0_δ : IntervalIntegrable (fun t : ℝ ↦ |blaschkeArgTerm r 0 (2 * t)|) volume 0 δ := by
    have h := (intervalIntegrable_abs_blaschkeArgTerm r 0 (2 * 0) (2 * δ)).comp_mul_left (c := 2)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using h
  have hint_δ_pi : IntervalIntegrable (fun t : ℝ ↦ |blaschkeArgTerm r 0 (2 * t)|)
      volume δ (Real.pi / 2) := by
    have h := (intervalIntegrable_abs_blaschkeArgTerm r 0 (2 * δ) (2 * (Real.pi / 2))).comp_mul_left
      (c := 2)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using h
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_δ hint_δ_pi, mul_add]
  have hpart1 : (2 / Real.pi) * ∫ t in (0 : ℝ)..δ, |blaschkeArgTerm r 0 (2 * t)| ≤ 2 * δ := by
    have hle : (∫ t in (0 : ℝ)..δ, |blaschkeArgTerm r 0 (2 * t)|) ≤
        ∫ _t in (0 : ℝ)..δ, Real.pi :=
      intervalIntegral.integral_mono_on hδ0.le hint_0_δ intervalIntegrable_const
        fun t _ ↦ (abs_blaschkeArgTerm_lt_pi r 0 (2 * t)).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
    calc (2 / Real.pi) * ∫ t in (0 : ℝ)..δ, |blaschkeArgTerm r 0 (2 * t)|
        ≤ (2 / Real.pi) * (δ * Real.pi) := mul_le_mul_of_nonneg_left hle h2pi_nn
      _ = 2 * δ := by field_simp [Real.pi_pos.ne']
  have hpart2 : (2 / Real.pi) * ∫ t in δ..(Real.pi / 2), |blaschkeArgTerm r 0 (2 * t)| ≤
      (4 / Real.pi) * δ * Real.log ((Real.pi / 2) / δ) := by
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ 2 * (δ * t⁻¹)) volume δ (Real.pi / 2) := by
      have h0not : ∀ t ∈ Set.uIcc δ (Real.pi / 2), t ≠ 0 := by
        intro t ht
        rw [Set.uIcc_of_le hδ_lt_pi2.le] at ht
        linarith [ht.1]
      have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume δ (Real.pi / 2) :=
        intervalIntegral.intervalIntegrable_inv h0not continuousOn_id
      exact (hinv.const_mul δ).const_mul 2
    have hle_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc δ (Real.pi / 2))),
        |blaschkeArgTerm r 0 (2 * t)| ≤ 2 * (δ * t⁻¹) := by
      have hne_pt : ∀ᵐ t ∂volume, t ≠ Real.pi / 2 := by
        simp [ae_iff]
      have hne_rest : ∀ᵐ t ∂(volume.restrict (Set.Icc δ (Real.pi / 2))), t ≠ Real.pi / 2 :=
        ae_restrict_of_ae hne_pt
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_rest] with t htmem htne
      have ht_pos : 0 < t := lt_of_lt_of_le hδ0 htmem.1
      have ht_lt : t < Real.pi / 2 := lt_of_le_of_ne htmem.2 htne
      have htan_ge : t ≤ Real.tan t := Real.le_tan ht_pos.le ht_lt
      have htan_pos : 0 < Real.tan t := lt_of_lt_of_le ht_pos htan_ge
      have harg_nn : 0 ≤ δ / ((1 + r) * Real.tan t) := by positivity
      have harg_le : δ / ((1 + r) * Real.tan t) ≤ δ * t⁻¹ := by
        rw [← div_eq_mul_inv]
        have hden_ge : t ≤ (1 + r) * Real.tan t := by nlinarith
        exact div_le_div_of_nonneg_left hδ0.le ht_pos hden_ge
      rw [blaschkeArgTerm_def]
      have h2t : (2 * t - 0) / 2 = t := by ring
      rw [h2t, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Real.arctan_nonneg.mpr harg_nn)]
      calc 2 * Real.arctan (δ / ((1 + r) * Real.tan t))
          ≤ 2 * Real.arctan (δ * t⁻¹) :=
            mul_le_mul_of_nonneg_left (Real.arctan_mono harg_le) (by norm_num)
        _ ≤ 2 * (δ * t⁻¹) :=
            mul_le_mul_of_nonneg_left (Real.arctan_le_self (by positivity)) (by norm_num)
    have hint_le :=
      intervalIntegral.integral_mono_ae_restrict hδ_lt_pi2.le hint_δ_pi hint_inv hle_ae
    have hint_eval : (∫ t in δ..(Real.pi / 2), 2 * (δ * t⁻¹)) =
        2 * δ * Real.log ((Real.pi / 2) / δ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hδ0 (by positivity : (0 : ℝ) < Real.pi / 2)]
      ring
    rw [hint_eval] at hint_le
    calc (2 / Real.pi) * ∫ t in δ..(Real.pi / 2), |blaschkeArgTerm r 0 (2 * t)|
        ≤ (2 / Real.pi) * (2 * δ * Real.log ((Real.pi / 2) / δ)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (4 / Real.pi) * δ * Real.log ((Real.pi / 2) / δ) := by ring
  have hlog_split : Real.log ((Real.pi / 2) / δ) = Real.log (Real.pi / 2) + Real.log (1 / δ) := by
    rw [show (Real.pi / 2) / δ = (Real.pi / 2) * (1 / δ) by ring,
      Real.log_mul (by positivity) (by positivity)]
  have h4pi_le_2 : 4 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hlog_pi2_nn : 0 ≤ Real.log (Real.pi / 2) := Real.log_nonneg (by linarith)
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hlog_pi2_le : 2 * Real.log (Real.pi / 2) ≤ Real.log (2 * Real.pi ^ 2) := by
    rw [show (2 : ℝ) * Real.log (Real.pi / 2) = Real.log ((Real.pi / 2) ^ 2) by
      rw [Real.log_pow]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hcoeff1 : (4 / Real.pi) * Real.log (Real.pi / 2) ≤ Real.log (2 * Real.pi ^ 2) :=
    (mul_le_mul_of_nonneg_right h4pi_le_2 hlog_pi2_nn).trans hlog_pi2_le
  have hterm1 : (4 / Real.pi) * δ * Real.log (Real.pi / 2) ≤ Real.log (2 * Real.pi ^ 2) * δ := by
    calc (4 / Real.pi) * δ * Real.log (Real.pi / 2)
        = ((4 / Real.pi) * Real.log (Real.pi / 2)) * δ := by ring
      _ ≤ Real.log (2 * Real.pi ^ 2) * δ := mul_le_mul_of_nonneg_right hcoeff1 hδ0.le
  have hterm2 : (4 / Real.pi) * δ * Real.log (1 / δ) ≤ 2 * δ * Real.log (1 / δ) := by
    nlinarith [mul_le_mul_of_nonneg_right h4pi_le_2 (mul_nonneg hδ0.le hlog_inv_nn)]
  rw [hlog_split, mul_add] at hpart2
  have hgoal : (2 + Real.log (2 * Real.pi ^ 2)) * δ + 2 * δ * Real.log (1 / δ) =
      2 * δ + Real.log (2 * Real.pi ^ 2) * δ + 2 * δ * Real.log (1 / δ) := by ring
  linarith

private lemma continuous_normalizedBlaschkeFactor_toCircle {a : ℂ} (ha : ‖a‖ < 1) :
    Continuous (fun t : UnitAddCircle ↦ normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ)) := by
  have htoCircle : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
    continuous_subtypeVal.comp (AddCircle.continuous_toCircle)
  by_cases ha0 : a = 0
  · simpa [ha0] using htoCircle
  · have heq : (fun t : UnitAddCircle ↦ normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ)) =
        fun t ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) *
          ((a - (AddCircle.toCircle t : ℂ)) /
            (1 - starRingEnd ℂ a * (AddCircle.toCircle t : ℂ))) := by
      ext t
      rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    rw [heq]
    refine continuous_const.mul ((continuous_const.sub htoCircle).div
      (continuous_const.sub (continuous_const.mul htoCircle)) fun t ↦ ?_)
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (Circle.norm_coe (AddCircle.toCircle t)).le ha

/-- For every center $a \in B(0, 1)$, the boundary deviation
$t \mapsto \|b_a^{\mathrm{norm}}(e^{2\pi i t}) - 1\|$ is integrable on `UnitAddCircle`. -/
theorem integrable_norm_normalizedBlaschkeFactor_sub_one {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (fun t : UnitAddCircle ↦
      ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖) := by
  have hcont : Continuous (fun t : UnitAddCircle ↦
      ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖) :=
    ((continuous_normalizedBlaschkeFactor_toCircle ha).sub continuous_const).norm
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Rybkin's $L^1$ estimate on `UnitAddCircle`: for $0 < \|a\| < 1$,
$\int_{\mathbb{T}} \|b_a^{\mathrm{norm}}(z) - 1\|\,dm(z) \le
(2 + \log(2\pi^2))(1 - \|a\|) + 2(1 - \|a\|)\log\frac{1}{1 - \|a\|}$. -/
theorem integral_norm_normalizedBlaschkeFactor_sub_one_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    ∫ t : UnitAddCircle, ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖ ≤
      (2 + Real.log (2 * Real.pi ^ 2)) * (1 - ‖a‖) +
        2 * (1 - ‖a‖) * Real.log (1 / (1 - ‖a‖)) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  let f : ℂ → ℝ := fun z ↦ ‖normalizedBlaschkeFactor a z - 1‖
  have hhaar : (∫ t : UnitAddCircle, f (AddCircle.toCircle t : ℂ)) =
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [hvol]
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) f 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h, circleAverage_def, smul_eq_mul, one_div]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap]
  rw [show (∫ t : UnitAddCircle, ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖) =
      ∫ t : UnitAddCircle, f (AddCircle.toCircle t : ℂ) from rfl, hhaar]
  have hf_cont : Continuous (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hexp : Continuous (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have hnorm : Continuous (fun θ : ℝ ↦
        normalizedBlaschkeFactor a (Complex.exp ((θ : ℂ) * Complex.I))) := by
      have heq : (fun θ : ℝ ↦ normalizedBlaschkeFactor a (Complex.exp ((θ : ℂ) * Complex.I))) =
          fun θ : ℝ ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) *
            ((a - Complex.exp ((θ : ℂ) * Complex.I)) /
              (1 - starRingEnd ℂ a * Complex.exp ((θ : ℂ) * Complex.I))) := by
        ext θ
        rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      rw [heq]
      refine continuous_const.mul ((continuous_const.sub hexp).div
        (continuous_const.sub (continuous_const.mul hexp)) fun θ ↦ ?_)
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (Complex.norm_exp_ofReal_mul_I θ).le ha
    exact (hnorm.sub continuous_const).norm
  have hbad_countable :
      Set.Countable {θ : ℝ | Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg a : ℂ) * Complex.I)} := by
    have hsub : {θ : ℝ | Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg a : ℂ) * Complex.I)} ⊆
        Set.range (fun k : ℤ ↦ Complex.arg a + k * (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.mem_ofPred_eq, Complex.exp_eq_exp_iff_exists_int] at hθ
      rcases hθ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have him := congrArg Complex.im hk
      have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_cast
      have h2pi_im : ((2 : ℂ) * (Real.pi : ℂ)).im = 0 := by norm_cast
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, h2pi_re, h2pi_im] at him
      linarith
    exact (Set.countable_range _).mono hsub
  have hae : ∀ᵐ θ : ℝ ∂volume,
      f (Complex.exp ((θ : ℂ) * Complex.I)) ≤ |blaschkeArgTerm ‖a‖ (Complex.arg a) θ| := by
    have hgood : ∀ᵐ θ : ℝ ∂volume,
        Complex.exp ((θ : ℂ) * Complex.I) ≠ Complex.exp ((Complex.arg a : ℂ) * Complex.I) := by
      simpa [ae_iff] using hbad_countable.measure_zero (volume : Measure ℝ)
    filter_upwards [hgood] with θ hne
    dsimp [f]
    rw [normalizedBlaschkeFactor_exp_I_eq_exp_blaschkeArgTerm ha0 ha hne, mul_comm _ Complex.I]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)
  have hint_le : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I))) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |blaschkeArgTerm ‖a‖ (Complex.arg a) θ| :=
    intervalIntegral.integral_mono_ae Real.two_pi_pos.le
      (hf_cont.intervalIntegrable _ _)
      (intervalIntegrable_abs_blaschkeArgTerm ‖a‖ (Complex.arg a) 0 (2 * Real.pi)) hae
  calc (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I))
      ≤ (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), |blaschkeArgTerm ‖a‖ (Complex.arg a) θ| :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ (2 + Real.log (2 * Real.pi ^ 2)) * (1 - ‖a‖) +
          2 * (1 - ‖a‖) * Real.log (1 / (1 - ‖a‖)) :=
        integral_abs_blaschkeArgTerm_le (norm_pos_iff.mpr ha0) ha (Complex.arg a)

/-- Under a uniform positive lower bound $c \le x_n \le 1$, the Frostman summability condition
$\sum_n (1 - x_n) \log\frac{1}{1 - x_n} < \infty$ implies $\sum_n (1 - x_n) < \infty$. -/
theorem summable_one_sub_of_summable_frostman {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : ∀ n, x n ∈ Set.Icc c 1)
    (hsum : Summable (fun n ↦ (1 - x n) * Real.log (1 / (1 - x n)))) :
    Summable (fun n ↦ 1 - x n) := by
  by_cases hc1 : 1 ≤ c
  · have hzero : (fun n ↦ 1 - x n) = 0 := by
      ext n
      have h1 := (hx n).1
      have h2 := (hx n).2
      simp only [Pi.zero_apply]
      linarith
    rw [hzero]
    exact summable_zero
  · push Not at hc1
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
    have h1c_lt : 1 - c < 1 := by linarith
    have hL_pos : 0 < Real.log (1 / (1 - c)) :=
      Real.log_pos ((one_lt_div h1c_pos).mpr h1c_lt)
    refine Summable.of_nonneg_of_le (fun n ↦ sub_nonneg.mpr (hx n).2) (fun n ↦ ?_)
      (hsum.mul_left (Real.log (1 / (1 - c)))⁻¹)
    rcases eq_or_lt_of_le (hx n).2 with hx1 | hxlt
    · simp [hx1]
    · have hu_pos : 0 < 1 - x n := sub_pos.mpr hxlt
      have hu_le : 1 - x n ≤ 1 - c := by linarith [(hx n).1]
      have hlog_ge : Real.log (1 / (1 - c)) ≤ Real.log (1 / (1 - x n)) :=
        Real.log_le_log (one_div_pos.mpr h1c_pos) (one_div_le_one_div_of_le hu_pos hu_le)
      have hmul : Real.log (1 / (1 - c)) * (1 - x n) ≤
          (1 - x n) * Real.log (1 / (1 - x n)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlog_ge hu_pos.le
      calc 1 - x n
          = (Real.log (1 / (1 - c)))⁻¹ * (Real.log (1 / (1 - c)) * (1 - x n)) := by
            field_simp [hL_pos.ne']
        _ ≤ (Real.log (1 / (1 - c)))⁻¹ * ((1 - x n) * Real.log (1 / (1 - x n))) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hL_pos.le)

/-- If $x_n \in (0, 1]$ tends to $1$ and satisfies the Frostman summability condition, then
$\sum_n (1 - x_n) < \infty$. -/
theorem summable_one_sub_of_summable_frostman_of_tendsto_one {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ioc (0 : ℝ) 1) (htend : Tendsto x atTop (𝓝 1))
    (hsum : Summable (fun n ↦ (1 - x n) * Real.log (1 / (1 - x n)))) :
    Summable (fun n ↦ 1 - x n) := by
  have hev : ∀ᶠ n in atTop, (1 / 2 : ℝ) < x n :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [← summable_nat_add_iff N]
  refine summable_one_sub_of_summable_frostman (c := 1 / 2) (by norm_num) (fun n ↦ ?_) ?_
  · exact ⟨(hN (n + N) (Nat.le_add_left N n)).le, (hx (n + N)).2⟩
  · exact (summable_nat_add_iff N).mpr hsum

/-- Under a uniform positive lower bound $c \le x_n \le 1$, the Frostman summability condition
implies summability of the Rybkin envelope `Complex.rybkinBound (1 - x n)`. -/
theorem summable_rybkinBound_of_summable_frostman {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : ∀ n, x n ∈ Set.Icc c 1)
    (hsum : Summable (fun n ↦ (1 - x n) * Real.log (1 / (1 - x n)))) :
    Summable (fun n ↦ rybkinBound (1 - x n)) := by
  have h1 := summable_one_sub_of_summable_frostman hc hx hsum
  simpa [rybkinBound_def, mul_assoc] using
    (h1.mul_left (2 + Real.log (2 * Real.pi ^ 2))).add (hsum.mul_left 2)

/-- Sharpness witness for the lower bound in `Complex.summable_one_sub_of_summable_frostman`:
the sequence $x_n = 2^{-(n+1)} \in (0, 1]$ satisfies the Frostman summability condition
$\sum_n (1 - x_n) \log\frac{1}{1 - x_n} < \infty$, yet $\sum_n (1 - x_n)$ diverges. -/
theorem exists_summable_frostman_not_summable_one_sub :
    ∃ x : ℕ → ℝ,
      (∀ n, x n ∈ Set.Ioc (0 : ℝ) 1) ∧
      Summable (fun n ↦ (1 - x n) * Real.log (1 / (1 - x n))) ∧
      ¬ Summable (fun n ↦ 1 - x n) := by
  let x : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hx_pos : ∀ n, 0 < x n := fun n ↦ pow_pos (by norm_num) (n + 1)
  have hx_le_half : ∀ n, x n ≤ 1 / 2 := fun n ↦ by
    dsimp [x]
    calc (1 / 2 : ℝ) ^ (n + 1)
        = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := pow_succ _ _
      _ ≤ 1 * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := one_mul _
  refine ⟨x, fun n ↦ ⟨hx_pos n, by linarith [hx_le_half n]⟩, ?_, ?_⟩
  · have hgeom : Summable x := by
      have h := summable_geometric_two
      exact (summable_nat_add_iff 1).mpr h
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
    · have hu_pos : 0 < 1 - x n := by linarith [hx_le_half n]
      have hu_lt1 : 1 - x n < 1 := by linarith [hx_pos n]
      exact mul_nonneg hu_pos.le (Real.log_nonneg ((one_le_div hu_pos).mpr hu_lt1.le))
    · have hu_pos : 0 < 1 - x n := by linarith [hx_le_half n]
      have hlog : Real.log (1 / (1 - x n)) ≤ 1 / (1 - x n) - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
      calc (1 - x n) * Real.log (1 / (1 - x n))
          ≤ (1 - x n) * (1 / (1 - x n) - 1) := mul_le_mul_of_nonneg_left hlog hu_pos.le
        _ = x n := by field_simp [hu_pos.ne']; ring
  · intro hsum
    have htend := hsum.tendsto_atTop_zero
    have hlt : ∀ᶠ n in atTop, 1 - x n < 1 / 2 :=
      htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨n, hn⟩ := hlt.exists
    linarith [hx_le_half n]

end RybkinEstimateAndFrostman

/-! ### Finite Blaschke characterization and closure under composition -/

section CharacterizationAndComposition

private lemma analyticOrderAt_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeFactor a) z = if z = a then 1 else 0 := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hz).le ha
  have hne_one : starRingEnd ℂ a * z ≠ 1 := fun h ↦ hden (by rw [h, sub_self])
  have hana : AnalyticAt ℂ (blaschkeFactor a) z := analyticOnNhd_blaschkeFactor a z hne_one
  split_ifs with hza
  · subst hza
    have hfac : blaschkeFactor z = (fun w ↦ w - z) * (fun w ↦ (1 - starRingEnd ℂ z * w)⁻¹) := by
      ext w
      simp [blaschkeFactor_def, div_eq_mul_inv]
    rw [hfac]
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z := analyticAt_id.sub analyticAt_const
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - starRingEnd ℂ z * w)⁻¹) z :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden
    rw [analyticOrderAt_mul h1 h2]
    have ho1 : analyticOrderAt (fun w : ℂ ↦ w - z) z = 1 :=
      analyticOrderAt_id_sub_const_self
    have ho2 : analyticOrderAt (fun w : ℂ ↦ (1 - starRingEnd ℂ z * w)⁻¹) z = 0 :=
      h2.analyticOrderAt_eq_zero.mpr (inv_ne_zero hden)
    rw [ho1, ho2, add_zero]
  · refine hana.analyticOrderAt_eq_zero.mpr ?_
    rw [blaschkeFactor_def]
    exact div_ne_zero (sub_ne_zero.mpr hza) hden

/-- At every point $z \in B(0, 1)$, the analytic order of vanishing of a finite Blaschke product
$B_{u, A}$ equals the multiplicity of $z$ in $A$. -/
theorem analyticOrderAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeProduct u A) z = (A.count z : ℕ∞) := by
  classical
  induction A using Multiset.induction_on with
  | empty =>
    have heq : blaschkeProduct u 0 = fun _ : ℂ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
    rw [heq, Multiset.count_zero, Nat.cast_zero]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u)
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    have heq : blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s :=
      funext (blaschkeProduct_cons u a s)
    rw [heq]
    have h1 : AnalyticAt ℂ (blaschkeFactor a) z :=
      analyticOnNhd_blaschkeFactor a z
        (closedBall_subset_setOf_conj_mul_ne_one (isUnitDiscBlaschkeZeros_singleton.mpr hA.1)
          (ball_subset_closedBall hz) a (Multiset.mem_singleton_self a))
    have h2 : AnalyticAt ℂ (blaschkeProduct u s) z :=
      analyticOnNhd_blaschkeProduct_closedBall u hA.2 z (ball_subset_closedBall hz)
    rw [analyticOrderAt_mul h1 h2, analyticOrderAt_blaschkeFactor hA.1 hz, ih hA.2,
      Multiset.count_cons]
    split_ifs with hza
    · simp [add_comm]
    · simp

/-- The total number of zeros (counted with multiplicity) of a finite Blaschke product $B_{u, A}$
in the open unit disc $B(0, 1)$ equals its degree $|A|$. -/
theorem finsum_analyticOrderNatAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (blaschkeProduct u A) z) = A.card := by
  classical
  have hS : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (blaschkeProduct u A) z = A.count z := by
    intro z hz
    rw [analyticOrderNatAt, analyticOrderAt_blaschkeProduct u hA hz, ENat.toNat_natCast]
  have hsub : (A.toFinset : Set ℂ) ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset] at hz
    exact mem_ball_zero_iff.mpr (hA z hz)
  have hsupp : ball (0 : ℂ) 1 ∩
      Function.support (fun z ↦ analyticOrderNatAt (blaschkeProduct u A) z) ⊆
      (A.toFinset : Set ℂ) := by
    intro z ⟨hzb, hzs⟩
    rw [Function.mem_support, hS z hzb] at hzs
    exact Finset.mem_coe.mpr
      (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hzs)))
  rw [finsum_mem_eq_sum_of_subset _ hsupp hsub]
  calc ∑ z ∈ A.toFinset, analyticOrderNatAt (blaschkeProduct u A) z
      = ∑ z ∈ A.toFinset, A.count z :=
        Finset.sum_congr rfl fun z hz ↦ hS z (hsub (Finset.mem_coe.mpr hz))
    _ = A.card := (Multiset.toFinset_sum_count_eq A)

private lemma finsum_analyticOrderNatAt_mul_ball {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1))
    (hf_ne : ∃ w ∈ closedBall (0 : ℂ) 1, f w ≠ 0)
    (hg_ne : ∃ w ∈ closedBall (0 : ℂ) 1, g w ≠ 0) :
    (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (fun w ↦ f w * g w) z) =
      (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f z) +
        (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt g z) := by
  classical
  obtain ⟨wf, hwf, hfw⟩ := hf_ne
  obtain ⟨wg, hwg, hgw⟩ := hg_ne
  have hft : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 1).isPreconnected hwf
      (ball_subset_closedBall hz) (by simp [(hf wf hwf).analyticOrderAt_eq_zero.mpr hfw])
  have hgt : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt g z ≠ ⊤ := fun z hz ↦
    hg.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 1).isPreconnected hwg
      (ball_subset_closedBall hz) (by simp [(hg wg hwg).analyticOrderAt_eq_zero.mpr hgw])
  obtain ⟨Sf, hSf, _⟩ := hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hwf hfw
  obtain ⟨Sg, hSg, _⟩ := hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hwg hgw
  let S : Finset ℂ := Sf ∪ Sg
  have hS_sub : (S : Set ℂ) ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    exact hz.elim (fun h ↦ (hSf z).mp h |>.1) (fun h ↦ (hSg z).mp h |>.1)
  have hmul_ord : ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (fun w ↦ f w * g w) z =
        analyticOrderNatAt f z + analyticOrderNatAt g z := by
    intro z hz
    have h1 := hf z (ball_subset_closedBall hz)
    have h2 := hg z (ball_subset_closedBall hz)
    change analyticOrderNatAt (f * g) z = analyticOrderNatAt f z + analyticOrderNatAt g z
    exact analyticOrderNatAt_mul h1 h2 (hft z hz) (hgt z hz)
  have hsupp_fg : ball (0 : ℂ) 1 ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ f w * g w) z) ⊆
      (S : Set ℂ) := by
    intro z ⟨hzb, hzs⟩
    rw [Function.mem_support, hmul_ord z hzb] at hzs
    have hne : analyticOrderNatAt f z ≠ 0 ∨ analyticOrderNatAt g z ≠ 0 := by omega
    rw [Finset.mem_coe, Finset.mem_union]
    exact hne.imp (fun h ↦ (hSf z).mpr ⟨hzb, apply_eq_zero_of_analyticOrderNatAt_ne_zero h⟩)
      (fun h ↦ (hSg z).mpr ⟨hzb, apply_eq_zero_of_analyticOrderNatAt_ne_zero h⟩)
  have hsupp_f : ball (0 : ℂ) 1 ∩ Function.support (fun z ↦ analyticOrderNatAt f z) ⊆ (S : Set ℂ) :=
    fun z ⟨hzb, hzs⟩ ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
      ((hSf z).mpr ⟨hzb, apply_eq_zero_of_analyticOrderNatAt_ne_zero hzs⟩))
  have hsupp_g : ball (0 : ℂ) 1 ∩ Function.support (fun z ↦ analyticOrderNatAt g z) ⊆ (S : Set ℂ) :=
    fun z ⟨hzb, hzs⟩ ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
      ((hSg z).mpr ⟨hzb, apply_eq_zero_of_analyticOrderNatAt_ne_zero hzs⟩))
  rw [finsum_mem_eq_sum_of_subset _ hsupp_fg hS_sub,
    finsum_mem_eq_sum_of_subset _ hsupp_f hS_sub,
    finsum_mem_eq_sum_of_subset _ hsupp_g hS_sub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z hz ↦ hmul_ord z (hS_sub (Finset.mem_coe.mpr hz))

private lemma exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one_aux :
    ∀ n : ℕ, ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1) →
      (∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) →
      (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f z) = n →
      ∃ (u : Circle) (A : Multiset ℂ),
        IsUnitDiscBlaschkeZeros A ∧
        A.card = n ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct u A z
  | 0, f, hf, hsphere, hcount => by
    have h1_mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have h1_ne : f 1 ≠ 0 := by
      intro h0
      have hn := hsphere 1 h1_mem
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hno_ball : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 :=
      (hf.finsum_analyticOrderNatAt_ball_eq_zero_iff
        ⟨1, sphere_subset_closedBall h1_mem, h1_ne⟩).mp hcount
    have hno_closed : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0 := by
      intro z hz
      rw [← ball_union_sphere] at hz
      rcases hz with hzb | hzs
      · exact hno_ball z hzb
      · intro h0
        have hn := hsphere z hzs
        rw [h0, norm_zero] at hn
        norm_num at hn
    have hle_one : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
      intro z hz
      have hd : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
        ⟨hf.differentiableOn.mono ball_subset_closedBall,
          by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hf.differentiableOn.continuousOn⟩
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
        (fun w hw ↦ ?_) (by rwa [closure_ball (0 : ℂ) one_ne_zero])
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      exact (hsphere w hw).le
    have hge_one : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖f z‖ := by
      intro z hz
      have hinv : AnalyticOnNhd ℂ (fun w ↦ (f w)⁻¹) (closedBall (0 : ℂ) 1) :=
        fun w hw ↦ (hf w hw).inv (hno_closed w hw)
      have hd : DiffContOnCl ℂ (fun w ↦ (f w)⁻¹) (ball (0 : ℂ) 1) :=
        ⟨hinv.differentiableOn.mono ball_subset_closedBall,
          by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hinv.differentiableOn.continuousOn⟩
      have hinv_le : ‖(f z)⁻¹‖ ≤ 1 := by
        refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
          (fun w hw ↦ ?_) (by rwa [closure_ball (0 : ℂ) one_ne_zero])
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        rw [norm_inv, hsphere w hw, inv_one]
      rw [norm_inv] at hinv_le
      have hpos : 0 < ‖f z‖ := norm_pos_iff.mpr (hno_closed z hz)
      exact (inv_le_one_iff₀.mp hinv_le).resolve_left hpos.not_ge
    have hnorm_one : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ = 1 :=
      fun z hz ↦ le_antisymm (hle_one z hz) (hge_one z hz)
    have hconst_ball : Set.EqOn f (fun _ ↦ f 0) (ball (0 : ℂ) 1) := by
      refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
        (hf.differentiableOn.mono ball_subset_closedBall) (mem_ball_self zero_lt_one) ?_
      intro z hz
      change ‖f z‖ ≤ ‖f 0‖
      rw [hnorm_one z (ball_subset_closedBall hz), hnorm_one 0 (mem_closedBall_self zero_le_one)]
    have hconst_closed : Set.EqOn f (fun _ ↦ f 0) (closedBall (0 : ℂ) 1) :=
      hconst_ball.of_subset_closure hf.differentiableOn.continuousOn continuousOn_const
        ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
    let u : Circle :=
      ⟨f 0, mem_sphere_zero_iff_norm.mpr (hnorm_one 0 (mem_closedBall_self zero_le_one))⟩
    refine ⟨u, 0, isUnitDiscBlaschkeZeros_zero, rfl, fun z hz ↦ ?_⟩
    rw [blaschkeProduct_zero]
    exact hconst_closed hz
  | n + 1, f, hf, hsphere, hcount => by
    have h1_mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have h1_ne : f 1 ≠ 0 := by
      intro h0
      have hn := hsphere 1 h1_mem
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hex_zero : ∃ a ∈ ball (0 : ℂ) 1, f a = 0 := by
      by_contra hnone
      push Not at hnone
      have h0 := (hf.finsum_analyticOrderNatAt_ball_eq_zero_iff
        ⟨1, sphere_subset_closedBall h1_mem, h1_ne⟩).mpr hnone
      omega
    obtain ⟨a, ha_ball, hfa⟩ := hex_zero
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
    let f₁ : ℂ → ℂ := fun z ↦ dslope f a z * (1 - starRingEnd ℂ a * z)
    have hf₁_ana : AnalyticOnNhd ℂ f₁ (closedBall (0 : ℂ) 1) := by
      intro z hz
      exact ((hf z hz).dslope a).mul
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    have hfactor : ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeFactor a z * f₁ z := by
      intro z hz
      have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hz) ha_lt
      dsimp [f₁]
      rw [blaschkeFactor_def, div_mul_eq_mul_div, ← mul_assoc,
        mul_div_cancel_right₀ _ hden]
      have hd := sub_smul_dslope f a z
      rw [smul_eq_mul, hfa, sub_zero] at hd
      exact hd.symm
    have hf₁_sphere : ∀ z ∈ sphere (0 : ℂ) 1, ‖f₁ z‖ = 1 := by
      intro z hz
      have hfac := hfactor z (sphere_subset_closedBall hz)
      have hn := congrArg norm hfac
      rw [hsphere z hz, norm_mul, norm_blaschkeFactor_eq_one ha_lt hz, one_mul] at hn
      exact hn.symm
    have hf₁_ne : ∃ w ∈ closedBall (0 : ℂ) 1, f₁ w ≠ 0 := by
      refine ⟨1, sphere_subset_closedBall h1_mem, fun h0 ↦ ?_⟩
      have hn := hf₁_sphere 1 h1_mem
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hbf_ana : AnalyticOnNhd ℂ (blaschkeFactor a) (closedBall (0 : ℂ) 1) :=
      (analyticOnNhd_blaschkeFactor a).mono
        (fun z hz ↦ closedBall_subset_setOf_conj_mul_ne_one
          (isUnitDiscBlaschkeZeros_singleton.mpr ha_lt) hz a (Multiset.mem_singleton_self a))
    have hbf_ne : ∃ w ∈ closedBall (0 : ℂ) 1, blaschkeFactor a w ≠ 0 := by
      refine ⟨1, sphere_subset_closedBall h1_mem, fun h0 ↦ ?_⟩
      have hn := norm_blaschkeFactor_eq_one ha_lt h1_mem
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hcount_eq : (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f z) =
        (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (blaschkeFactor a) z) +
          (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f₁ z) := by
      have hcongr : ∀ z ∈ ball (0 : ℂ) 1,
          analyticOrderNatAt f z = analyticOrderNatAt (fun w ↦ blaschkeFactor a w * f₁ w) z := by
        intro z hz
        rw [analyticOrderNatAt, analyticOrderNatAt]
        congr 1
        refine analyticOrderAt_congr ?_
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact hfactor w (ball_subset_closedBall hw)
      rw [finsum_mem_congr rfl hcongr]
      exact finsum_analyticOrderNatAt_mul_ball hbf_ana hf₁_ana hbf_ne hf₁_ne
    have hbf_count : (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (blaschkeFactor a) z) = 1 := by
      have heq : blaschkeFactor a = blaschkeProduct 1 {a} := by
        ext z
        simp [blaschkeProduct_singleton]
      rw [heq,
        finsum_analyticOrderNatAt_blaschkeProduct 1 (isUnitDiscBlaschkeZeros_singleton.mpr ha_lt)]
      simp
    have hf₁_count : (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f₁ z) = n := by omega
    obtain ⟨u, A₁, hA₁, hcard₁, hf₁_eq⟩ :=
      exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one_aux
        n hf₁_ana hf₁_sphere hf₁_count
    refine ⟨u, a ::ₘ A₁, isUnitDiscBlaschkeZeros_cons.mpr ⟨ha_lt, hA₁⟩, by simp [hcard₁],
      fun z hz ↦ ?_⟩
    rw [hfactor z hz, hf₁_eq z hz, blaschkeProduct_cons]

/-- Characterization of finite Blaschke products: any function analytic on a neighborhood of
$\overline{B}(0, 1)$ with unit modulus on $S^1$ agrees on $\overline{B}(0, 1)$ with a finite
Blaschke product $B_{u, A}$ whose degree $|A|$ equals the zero count of $f$ in $B(0, 1)$. -/
theorem exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    (hsphere : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) :
    ∃ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      A.card = ∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt f z ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct u A z :=
  exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one_aux _ hf hsphere rfl

private lemma finsum_analyticOrderNatAt_blaschkeProduct_comp (u₁ u₂ : Circle)
    {A₁ A₂ : Multiset ℂ} (hA₁ : IsUnitDiscBlaschkeZeros A₁) (hA₂ : IsUnitDiscBlaschkeZeros A₂) :
    (∑ᶠ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (fun w ↦ blaschkeProduct u₂ A₂ (blaschkeProduct u₁ A₁ w)) z) =
      A₁.card * A₂.card := by
  let B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  have hB₁_ana : AnalyticOnNhd ℂ B₁ (closedBall (0 : ℂ) 1) :=
    analyticOnNhd_blaschkeProduct_closedBall u₁ hA₁
  have hB₁_maps : MapsTo B₁ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [← ball_union_sphere] at hz
    rcases hz with hzb | hzs
    · exact mem_closedBall_zero_iff.mpr (norm_blaschkeProduct_le_one u₁ hA₁ hzb)
    · exact mem_closedBall_zero_iff.mpr (norm_blaschkeProduct_eq_one u₁ hA₁ hzs).le
  induction A₂ using Multiset.induction_on with
  | empty =>
    have hconst : (fun w ↦ blaschkeProduct u₂ 0 (B₁ w)) = fun _ ↦ (u₂ : ℂ) := by
      ext w
      exact blaschkeProduct_zero u₂ (B₁ w)
    rw [hconst, Multiset.card_zero, mul_zero]
    exact TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero
      fun _ _ ↦ Circle.coe_ne_zero u₂
  | cons w s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA₂
    have heq : (fun z ↦ blaschkeProduct u₂ (w ::ₘ s) (B₁ z)) =
        fun z ↦ blaschkeFactor w (B₁ z) * blaschkeProduct u₂ s (B₁ z) := by
      ext z
      exact blaschkeProduct_cons u₂ w s (B₁ z)
    rw [heq]
    have hfac_ana : AnalyticOnNhd ℂ (fun z ↦ blaschkeFactor w (B₁ z)) (closedBall (0 : ℂ) 1) := by
      intro z hz
      have hbf : AnalyticAt ℂ (blaschkeFactor w) (B₁ z) :=
        analyticOnNhd_blaschkeFactor w (B₁ z)
          (closedBall_subset_setOf_conj_mul_ne_one (isUnitDiscBlaschkeZeros_singleton.mpr hA₂.1)
            (hB₁_maps hz) w (Multiset.mem_singleton_self w))
      exact hbf.comp (hB₁_ana z hz)
    have hs_ana : AnalyticOnNhd ℂ (fun z ↦ blaschkeProduct u₂ s (B₁ z)) (closedBall (0 : ℂ) 1) :=
      fun z hz ↦ (analyticOnNhd_blaschkeProduct_closedBall u₂ hA₂.2 (B₁ z) (hB₁_maps hz)).comp
        (hB₁_ana z hz)
    have h1_mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hB₁_1 : B₁ 1 ∈ sphere (0 : ℂ) 1 := mapsTo_blaschkeProduct_sphere u₁ hA₁ h1_mem
    have hfac_ne : ∃ z ∈ closedBall (0 : ℂ) 1, blaschkeFactor w (B₁ z) ≠ 0 := by
      refine ⟨1, sphere_subset_closedBall h1_mem, fun h0 ↦ ?_⟩
      have hn := norm_blaschkeFactor_eq_one hA₂.1 hB₁_1
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hs_ne : ∃ z ∈ closedBall (0 : ℂ) 1, blaschkeProduct u₂ s (B₁ z) ≠ 0 := by
      refine ⟨1, sphere_subset_closedBall h1_mem, fun h0 ↦ ?_⟩
      have hn := norm_blaschkeProduct_eq_one u₂ hA₂.2 hB₁_1
      rw [h0, norm_zero] at hn
      norm_num at hn
    rw [finsum_analyticOrderNatAt_mul_ball hfac_ana hs_ana hfac_ne hs_ne, ih hA₂.2]
    have hfac_ord : ∀ z ∈ ball (0 : ℂ) 1,
        analyticOrderNatAt (fun ζ ↦ blaschkeFactor w (B₁ ζ)) z =
          analyticOrderNatAt (fun ζ ↦ B₁ ζ - w) z := by
      intro z hz
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have hden_ne : 1 - starRingEnd ℂ w * B₁ z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp (hB₁_maps hzc)) hA₂.1
      have hsub_ana : AnalyticAt ℂ (fun ζ ↦ B₁ ζ - w) z :=
        (hB₁_ana z hzc).sub analyticAt_const
      have hinv_ana : AnalyticAt ℂ (fun ζ ↦ (1 - starRingEnd ℂ w * B₁ ζ)⁻¹) z :=
        (analyticAt_const.sub (analyticAt_const.mul (hB₁_ana z hzc))).inv hden_ne
      have hinv_ord : analyticOrderAt (fun ζ ↦ (1 - starRingEnd ℂ w * B₁ ζ)⁻¹) z = 0 :=
        hinv_ana.analyticOrderAt_eq_zero.mpr (inv_ne_zero hden_ne)
      have hsplit : (fun ζ ↦ blaschkeFactor w (B₁ ζ)) =
          (fun ζ ↦ B₁ ζ - w) * (fun ζ ↦ (1 - starRingEnd ℂ w * B₁ ζ)⁻¹) := by
        ext ζ
        simp [blaschkeFactor_def, div_eq_mul_inv]
      rw [hsplit, analyticOrderNatAt, analyticOrderNatAt,
        analyticOrderAt_mul hsub_ana hinv_ana, hinv_ord, add_zero]
    have hrouche : (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (fun ζ ↦ B₁ ζ - w) z) = A₁.card := by
      have hsub_ana : AnalyticOnNhd ℂ (fun ζ ↦ B₁ ζ - w) (closedBall (0 : ℂ) 1) :=
        fun z hz ↦ (hB₁_ana z hz).sub analyticAt_const
      have hR := TauCeti.rouche hB₁_ana hsub_ana fun z hz ↦ by
        simp only [sub_sub_cancel, norm_blaschkeProduct_eq_one u₁ hA₁ hz, B₁]
        exact hA₂.1
      rw [← hR]
      exact finsum_analyticOrderNatAt_blaschkeProduct u₁ hA₁
    rw [finsum_mem_congr rfl hfac_ord, hrouche, Multiset.card_cons]
    ring

/-- Closure of finite Blaschke products under composition with exact degree multiplicativity:
for unit-disc zero multisets $A_1, A_2$, the composition $B_{u_2, A_2} \circ B_{u_1, A_1}$ agrees
on $\overline{B}(0, 1)$ with a finite Blaschke product $B_{u, A}$ of degree
$|A| = |A_1| \cdot |A_2|$. -/
theorem exists_blaschkeProduct_comp (u₁ u₂ : Circle) {A₁ A₂ : Multiset ℂ}
    (hA₁ : IsUnitDiscBlaschkeZeros A₁) (hA₂ : IsUnitDiscBlaschkeZeros A₂) :
    ∃ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      A.card = A₁.card * A₂.card ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        blaschkeProduct u₂ A₂ (blaschkeProduct u₁ A₁ z) = blaschkeProduct u A z := by
  have hB₁_maps : MapsTo (blaschkeProduct u₁ A₁) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [← ball_union_sphere] at hz
    rcases hz with hzb | hzs
    · exact mem_closedBall_zero_iff.mpr (norm_blaschkeProduct_le_one u₁ hA₁ hzb)
    · exact mem_closedBall_zero_iff.mpr (norm_blaschkeProduct_eq_one u₁ hA₁ hzs).le
  have hcomp_ana : AnalyticOnNhd ℂ
      (fun z ↦ blaschkeProduct u₂ A₂ (blaschkeProduct u₁ A₁ z)) (closedBall (0 : ℂ) 1) :=
    fun z hz ↦ (analyticOnNhd_blaschkeProduct_closedBall u₂ hA₂ _ (hB₁_maps hz)).comp
      (analyticOnNhd_blaschkeProduct_closedBall u₁ hA₁ z hz)
  have hcomp_sphere : ∀ z ∈ sphere (0 : ℂ) 1,
      ‖blaschkeProduct u₂ A₂ (blaschkeProduct u₁ A₁ z)‖ = 1 :=
    fun z hz ↦ norm_blaschkeProduct_eq_one u₂ hA₂ (mapsTo_blaschkeProduct_sphere u₁ hA₁ hz)
  obtain ⟨u, A, hA, hcard, heq⟩ :=
    exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one hcomp_ana hcomp_sphere
  refine ⟨u, A, hA, ?_, heq⟩
  rw [hcard]
  exact finsum_analyticOrderNatAt_blaschkeProduct_comp u₁ u₂ hA₁ hA₂

end CharacterizationAndComposition

end Complex
