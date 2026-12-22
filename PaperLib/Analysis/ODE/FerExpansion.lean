/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Analytic.IntervalIntegral
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral

/-!
# Banach-Algebra Fer Expansion, Propagator Factorization, and Structural Invariance

This module develops the continuous Fer expansion in a complete normed algebra `B` over `ℝ` and `ℂ`
(such as `Matrix n n ℂ` equipped with the $L^\infty$ operator norm):

1. **Fer generators, exponents, and prefix products**: for a path `h : ℝ → B`, we define the
   first-order Fer exponent `TauCeti.ferExponentOf h t = (-Complex.I) • ∫ s in 0..t, h s` and the
   transformed generator `TauCeti.ferStep h t` given by
   `exp (-ad_{ferExponentOf h t}) (h t) - ∫₀¹ exp (-x ad_{ferExponentOf h t}) (h t) dx`.
   Iterating `ferStep` defines the `j`-th Fer Hamiltonian `TauCeti.ferHamiltonian H j`, the `j`-th
   Fer exponent `TauCeti.ferExponent H j t`, and the ordered exponential prefix product
   `TauCeti.ferPrefixProduct H j t = ∏_{k=0}^{j-1} exp (ferExponent H k t)`.
2. **Continuity, Duhamel differentiation, and Dyson propagator factorization**: combining the
   Fréchet derivative of the Banach-algebra exponential with the integral formula for the Banach
   `dexp` factor yields `TauCeti.hasDerivAt_exp_of_hasDerivAt`. For any continuous `H : ℝ → B`, we
   prove `TauCeti.fer_dysonSeriesLeft_step` and the general `j`-step factorization
   `TauCeti.fer_dysonSeriesLeft_factorization`, expressing
   `dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t` as
   `ferPrefixProduct H j t * dysonSeriesLeft (fun s ↦ (-Complex.I) • ferHamiltonian H j s) t`.
3. **Double-integral and nested-commutator power series representations**: we prove the Duhamel
   double-integral representation `TauCeti.ferStep_eq_double_integral` (and
   `TauCeti.ferHamiltonian_succ_eq_double_integral`), the operator exponential series
   `TauCeti.exp_continuousCommutator_smul_eq_tsum`, and the norm-convergent nested-commutator
   expansion `TauCeti.ferStep_eq_tsum` (with `TauCeti.summable_ferStep_term` and
   `TauCeti.ferHamiltonian_succ_eq_tsum`).
4. **Lie subalgebra invariance, self-commuting termination, unitarity, and real-analyticity**:
   we show that `ferStep` and `ferHamiltonian` preserve closed real Lie subalgebras invariant under
   `(x, y) ↦ (-Complex.I) • (x * y - y * x)`, vanish identically from `j = 1` onward for
   pairwise-commuting paths, preserve self-adjointness and yield unitary Fer factors and prefix
   products in Banach star-algebras (and `Matrix.unitaryGroup n ℂ`), and preserve global
   real-analyticity (`AnalyticOnNhd ℝ · Set.univ`).

## Main declarations

* `TauCeti.ferExponentOf`, `TauCeti.ferStep`, `TauCeti.ferHamiltonian`, `TauCeti.ferExponent`,
  `TauCeti.ferPrefixProduct` (with `_def` and `@[simp]` evaluation lemmas).
* `TauCeti.continuous_ferExponentOf`, `TauCeti.ferExponentOf_zero`,
  `TauCeti.hasDerivAt_ferExponentOf`, `TauCeti.hasDerivAt_exp_of_hasDerivAt`,
  `TauCeti.continuous_ferStep`, `TauCeti.continuous_ferHamiltonian`.
* `TauCeti.fer_dysonSeriesLeft_step`, `TauCeti.fer_dysonSeriesLeft_factorization`.
* `TauCeti.ferStep_eq_double_integral`, `TauCeti.ferHamiltonian_succ_eq_double_integral`,
  `TauCeti.exp_continuousCommutator_smul_eq_tsum`, `TauCeti.summable_ferStep_term`,
  `TauCeti.ferStep_eq_tsum`, `TauCeti.ferHamiltonian_succ_eq_tsum`.
* `TauCeti.ferStep_mem_lieSubalgebra`, `TauCeti.ferHamiltonian_mem_lieSubalgebra`,
  `TauCeti.commute_ferExponentOf_of_commute`, `TauCeti.ferStep_eq_zero_of_commute`,
  `TauCeti.ferHamiltonian_eq_zero_of_commute`.
* `TauCeti.ferExponent_exp_mem_unitary`, `TauCeti.ferPrefixProduct_mem_unitary`,
  `TauCeti.analyticOnNhd_ferStep`, `TauCeti.analyticOnNhd_ferHamiltonian`.
* `Matrix.ferPrefixProduct_mem_unitaryGroup`, `Matrix.pauliZFinTwo`, `Matrix.pauliXFinTwo`,
  `Matrix.ferStep_pauliZFinTwo_eq_zero`, `Matrix.ferPrefixProduct_pauliXZFinTwo_mem_unitaryGroup`,
  `Matrix.nilpotentUpperFinThree`, `Matrix.ferStep_nilpotentUpperFinThree_ne_zero`.

## References

* Lorenzo Bagnasacco, Daniel Burgarth, Vittorio Giovannetti, Kazuya Yuasa, *Fer expansion of
  driven spins: closed-form recursion and no-go theorems for termination*, arXiv:2610.27979
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal NNReal

namespace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### Exponential Curve Derivative and Real Banach-Algebra Fer Helpers -/

section BanachExpHelpers

private theorem normedSpace_eq_complexToReal {B : Type*} [NormedAddCommGroup B]
    [instR : NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] :
    instR = NormedSpace.complexToReal := by
  ext r x
  change r • x = (r : ℂ) • x
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

private theorem normedSpace_real_eq_complexToReal {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [NormedAlgebra ℂ B] [IsScalarTower ℝ ℂ B] :
    (NormedAlgebra.toNormedSpace B : NormedSpace ℝ B) = NormedSpace.complexToReal :=
  @normedSpace_eq_complexToReal B _ (NormedAlgebra.toNormedSpace B) _ _

private lemma intervalIntegral_mem_of_isClosed {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {L : Submodule ℝ B} (hL : IsClosed (L : Set B))
    {f : ℝ → B} (hf : Continuous f) (hfL : ∀ s, f s ∈ L) (a b : ℝ) :
    (∫ s in a..b, f s) ∈ L := by
  have hlt : ∀ u v : ℝ, u < v → (∫ s in u..v, f s) ∈ L := fun u v huv ↦ by
    rw [intervalIntegral.integral_of_le huv.le]
    have hpos : volume (Ioc u v) ≠ 0 := by
      rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.mpr huv
    have hfin : volume (Ioc u v) ≠ ∞ := by simp
    have havg : (⨍ s in Ioc u v, f s) ∈ L :=
      L.convex.set_average_mem hL hpos hfin (Eventually.of_forall hfL)
        (hf.intervalIntegrable u v).1
    have hsmul : volume.real (Ioc u v) • (⨍ s in Ioc u v, f s) = ∫ s in Ioc u v, f s := by
      rw [setAverage_eq, smul_inv_smul₀]
      rw [Measure.real, ENNReal.toReal_ne_zero]
      exact ⟨hpos, hfin⟩
    rw [← hsmul]
    exact L.smul_mem _ havg
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt a b hab
  · simp [L.zero_mem]
  · rw [intervalIntegral.integral_symm]
    exact L.neg_mem (hlt b a hba)

private lemma tsum_mem_of_isClosed {B : Type*} [AddCommMonoid B] [Module ℝ B]
    [TopologicalSpace B] {L : Submodule ℝ B} (hL : IsClosed (L : Set B))
    {g : ℕ → B} (hg_sum : Summable g) (hgL : ∀ n, g n ∈ L) :
    (∑' n, g n) ∈ L :=
  hL.mem_of_tendsto hg_sum.hasSum (Eventually.of_forall fun _ ↦ L.sum_mem fun n _ ↦ hgL n)

private def ferStepWith {B : Type*} [NormedRing B] [instR : NormedSpace ℝ B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] (Y X : B) : B :=
  NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ Y) X -
    ∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) X

private def hasDerivAtWith {B : Type*} [NormedRing B] (instR : NormedSpace ℝ B)
    (hcs : @ContinuousSMul ℝ B instR.toModule.toSMul _ _)
    (f : ℝ → B) (f' : B) (t : ℝ) : Prop :=
  @HasDerivAt ℝ _ B _ instR.toModule _ hcs f f' t

private lemma hasDerivAtWith_congr_deriv {B : Type*} [NormedRing B] (instR : NormedSpace ℝ B)
    (hcs : @ContinuousSMul ℝ B instR.toModule.toSMul _ _)
    {f : ℝ → B} {f' g' : B} {t : ℝ}
    (hf : hasDerivAtWith instR hcs f f' t) (heq : f' = g') :
    hasDerivAtWith instR hcs f g' t :=
  @HasDerivAt.congr_deriv ℝ _ B _ instR _ _ _ _ hf heq

private lemma intervalIntegral_mem_with {B : Type*} [NormedRing B] [CompleteSpace B]
    (instR : NormedSpace ℝ B) (L : @Submodule ℝ B _ _ instR.toModule)
    (hL : IsClosed (L : Set B)) {f : ℝ → B} (hf : Continuous f) (hfL : ∀ s, f s ∈ L)
    (a b : ℝ) : (∫ s in a..b, f s) ∈ L :=
  @intervalIntegral_mem_of_isClosed B _ instR _ L hL f hf hfL a b

private lemma intervalIntegral_complexToReal_eq {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [NormedAlgebra ℂ B] [IsScalarTower ℝ ℂ B]
    (f : ℝ → B) (a b : ℝ) :
    (@intervalIntegral B _ NormedSpace.complexToReal f a b volume) =
      (@intervalIntegral B _ (NormedAlgebra.toNormedSpace B) f a b volume) := by
  have heq : ∀ (instR : NormedSpace ℝ B),
      (@intervalIntegral B _ instR f a b volume) =
        (@intervalIntegral B _ (NormedAlgebra.toNormedSpace B) f a b volume) := by
    intro instR
    have hinst : instR = NormedAlgebra.toNormedSpace B :=
      normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
    subst hinst
    rfl
  exact heq NormedSpace.complexToReal

private lemma continuousSMul_real {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] :
    ContinuousSMul ℝ B := by
  have : IsBoundedSMul ℝ B :=
    IsBoundedSMul.of_norm_smul_le fun r x ↦ NormedAlgebra.norm_smul_le r x
  exact inferInstance

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma integral_add_id_smul (A C : B) :
    (∫ s in (0 : ℝ)..1, (A + s • C)) = A + (2⁻¹ : ℝ) • C := by
  have : ContinuousSMul ℝ B := continuousSMul_real
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ A) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ ↦ s • C) volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    sub_zero, one_smul, intervalIntegral.integral_smul_const, integral_id]
  norm_num

/-- **Duhamel derivative of an exponential curve.** If `F : ℝ → B` has derivative `F'` at `t`,
then `s ↦ NormedSpace.exp (F s)` has derivative
`NormedSpace.exp (F t) * ∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • ad (F t))) F'` at `t`
(with `ad = continuousCommutator ℝ`). -/
theorem hasDerivAt_exp_of_hasDerivAt {F : ℝ → B} {F' : B} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ NormedSpace.exp (F s))
      (NormedSpace.exp (F t) *
        ∫ x in (0 : ℝ)..1,
          NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ (F t))) F') t := by
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (F s))
      (TauCeti.expFDeriv ℝ (F t) F') t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (F t)).comp_hasDerivAt t hF
  refine hexp.congr_deriv ?_
  rw [TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
    TauCeti.Lie.banachDexpFactor_eq_integral_exp]
  have hcont : Continuous
      (fun x : ℝ ↦ NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ (F t)))) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1) F']

/-- **Power-series expansion of the scaled adjoint exponential.** For any `γ : ℝ` and `Y, X : B`,
`NormedSpace.exp (γ • continuousCommutator ℝ Y) X` equals the norm-convergent series
`∑' n : ℕ, (γ ^ n / (n.factorial : ℝ)) • ((continuousCommutator ℝ Y) ^ n) X`. -/
theorem exp_continuousCommutator_smul_eq_tsum (γ : ℝ) (Y X : B) :
    NormedSpace.exp (γ • TauCeti.Lie.continuousCommutator ℝ Y) X =
      ∑' n : ℕ, (γ ^ n / (n.factorial : ℝ)) • ((TauCeti.Lie.continuousCommutator ℝ Y) ^ n) X := by
  set T : B →L[ℝ] B := TauCeti.Lie.continuousCommutator ℝ Y
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (ContinuousLinearMap.apply ℝ B X)
    (∑' n : ℕ, (n.factorial⁻¹ : ℝ) • (γ • T) ^ n) = _
  rw [(ContinuousLinearMap.apply ℝ B X).map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (γ • T))]
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousLinearMap.apply_apply, smul_pow, smul_smul, smul_apply,
    div_eq_mul_inv, mul_comm (γ ^ n)]

private lemma exp_neg_smul_continuousCommutator_apply (x : ℝ) (Y X : B) :
    NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) X =
      NormedSpace.exp (-(x • Y)) * X * NormedSpace.exp (x • Y) := by
  have hscale :
      -(x • TauCeti.Lie.continuousCommutator ℝ Y) =
        TauCeti.Lie.continuousCommutator ℝ ((-x) • Y) := by
    rw [← neg_smul, map_smul]
  rw [hscale, TauCeti.Lie.exp_continuousCommutator_apply, neg_smul, neg_neg]

private lemma exp_neg_continuousCommutator_apply (Y X : B) :
    NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ Y) X =
      NormedSpace.exp (-Y) * X * NormedSpace.exp Y := by
  simpa only [one_smul] using exp_neg_smul_continuousCommutator_apply 1 Y X

private lemma summable_pow_continuousCommutator_apply (c : ℝ) (T : B →L[ℝ] B) (X : B) :
    Summable fun k : ℕ ↦ (c ^ k / (k.factorial : ℝ)) • (T ^ k) X := by
  rw [← summable_nat_add_iff 1]
  refine .of_norm_bounded
    ((Real.summable_pow_div_factorial (|c| * ‖T‖)).mul_left (|c| * ‖T‖ * ‖X‖)) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hdiv : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
  calc (|c| ^ (k + 1) / ((k + 1).factorial : ℝ)) * ‖(T ^ (k + 1)) X‖
      ≤ (|c| ^ (k + 1) / ((k + 1).factorial : ℝ)) * (‖T ^ (k + 1)‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ (|c| ^ (k + 1) / ((k + 1).factorial : ℝ)) * (‖T‖ ^ (k + 1) * ‖X‖) := by
        gcongr
        exact norm_pow_le' T k.succ_pos
    _ = (1 / ((k + 1).factorial : ℝ)) * (|c| ^ (k + 1) * ‖T‖ ^ (k + 1) * ‖X‖) := by ring
    _ ≤ (1 / (k.factorial : ℝ)) * (|c| ^ (k + 1) * ‖T‖ ^ (k + 1) * ‖X‖) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = |c| * ‖T‖ * ‖X‖ * ((|c| * ‖T‖) ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ', pow_succ', mul_pow]
        ring

private def ferStepAux (Y X : B) : B :=
  NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ Y) X -
    ∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) X

private lemma ferStepAux_eq_double_integral (Y X : B) :
    ferStepAux Y X =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x,
        NormedSpace.exp (-((1 - y) • Y)) * (X * Y - Y * X) * NormedSpace.exp ((1 - y) • Y) := by
  let g : ℝ → B := fun u ↦ NormedSpace.exp (-(u • Y)) * X * NormedSpace.exp (u • Y)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun u : ℝ ↦ NormedSpace.exp (-(u • Y))) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
    have h2 : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • Y)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..x,
        NormedSpace.exp (-((1 - y) • Y)) * (X * Y - Y * X) *
          NormedSpace.exp ((1 - y) • Y)) = g 1 - g (1 - x) := fun x ↦ by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ -g (1 - s))
          (NormedSpace.exp (-((1 - y) • Y)) * (X * Y - Y * X) *
            NormedSpace.exp ((1 - y) • Y)) y := fun y _ ↦ by
      have hu : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      have hleft_arg : HasDerivAt (fun s : ℝ ↦ -((1 - s) • Y)) Y y := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (s - 1) • Y) ((1 : ℝ) • Y) y :=
          ((hasDerivAt_id y).sub_const (1 : ℝ)).smul_const Y
        convert hlin using 1
        · ext s
          rw [← neg_smul, neg_sub]
        · rw [one_smul]
      have hleft : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-((1 - s) • Y)))
          (NormedSpace.exp (-((1 - y) • Y)) * Y) y := by
        have hc := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (-((1 - y) • Y))).comp_hasDerivAt y hleft_arg
        refine hc.congr_deriv ?_
        rw [TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
          TauCeti.Lie.banachDexpFactor_apply_eq_integral]
        have hint :
            (∫ s in (0 : ℝ)..1,
              NormedSpace.exp (-(s • (-((1 - y) • Y)))) * Y *
                NormedSpace.exp (s • (-((1 - y) • Y)))) =
              ∫ _ in (0 : ℝ)..1, Y := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hcomm : Commute Y (s • (-((1 - y) • Y))) :=
            ((Commute.refl Y).smul_right (1 - y)).neg_right.smul_right s
          rw [mul_assoc, hcomm.exp_right.eq, ← mul_assoc,
            ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
            neg_add_cancel, NormedSpace.exp_zero, one_mul]
        rw [hint, intervalIntegral.integral_const, sub_zero, one_smul]
      have hright_arg : HasDerivAt (fun s : ℝ ↦ (1 - s) • Y) (-Y) y := by
        simpa using hu.smul_const Y
      have hright : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((1 - s) • Y))
          (NormedSpace.exp ((1 - y) • Y) * (-Y)) y := by
        have hc := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((1 - y) • Y)).comp_hasDerivAt y hright_arg
        refine hc.congr_deriv ?_
        rw [TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
          TauCeti.Lie.banachDexpFactor_apply_eq_integral]
        have hint :
            (∫ s in (0 : ℝ)..1,
              NormedSpace.exp (-(s • ((1 - y) • Y))) * (-Y) *
                NormedSpace.exp (s • ((1 - y) • Y))) =
              ∫ _ in (0 : ℝ)..1, (-Y) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hcomm : Commute (-Y) (s • ((1 - y) • Y)) :=
            (((Commute.refl Y).smul_right (1 - y)).smul_right s).neg_left
          rw [mul_assoc, hcomm.exp_right.eq, ← mul_assoc,
            ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
            neg_add_cancel, NormedSpace.exp_zero, one_mul]
        rw [hint, intervalIntegral.integral_const, sub_zero, one_smul]
      have hprod := ((hleft.mul_const X).mul hright).neg
      refine hprod.congr_deriv ?_
      have hcomm_y : NormedSpace.exp ((1 - y) • Y) * Y = Y * NormedSpace.exp ((1 - y) • Y) :=
        ((Commute.refl Y).smul_right (1 - y)).exp_right.eq.symm
      rw [mul_neg, hcomm_y]
      noncomm_ring
    have hint_cont : Continuous (fun y : ℝ ↦
        NormedSpace.exp (-((1 - y) • Y)) * (X * Y - Y * X) * NormedSpace.exp ((1 - y) • Y)) := by
      have h1 : Continuous (fun y : ℝ ↦ NormedSpace.exp (-((1 - y) • Y))) :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const).neg
      have h2 : Continuous (fun y : ℝ ↦ NormedSpace.exp ((1 - y) • Y)) :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const)
      exact (h1.mul continuous_const).mul h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_cont.intervalIntegrable 0 x)
    rw [hftc]
    simp [g, sub_eq_neg_add, add_comm]
  have houter :
      (∫ x in (0 : ℝ)..1, (g 1 - g (1 - x))) = g 1 - ∫ x in (0 : ℝ)..1, g x := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ g 1) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ ↦ g (1 - x)) volume 0 1 :=
      (hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, sub_zero, one_smul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left g 1 (a := 0) (b := 1)
    simpa only [sub_self, sub_zero] using hsub
  have hcongr :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x,
        NormedSpace.exp (-((1 - y) • Y)) * (X * Y - Y * X) *
          NormedSpace.exp ((1 - y) • Y)) =
        ∫ x in (0 : ℝ)..1, (g 1 - g (1 - x)) :=
    intervalIntegral.integral_congr fun x _ ↦ hinner x
  rw [hcongr, houter, ferStepAux]
  have hg1 : NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ Y) X = g 1 := by
    simpa only [g, one_smul] using exp_neg_continuousCommutator_apply Y X
  have hg_int :
      (∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) X) =
        ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_congr fun x _ ↦ exp_neg_smul_continuousCommutator_apply x Y X
  rw [hg1, hg_int]

private lemma summable_ferStepAux_term (Y X : B) :
    Summable fun n : ℕ ↦
      ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
        ((TauCeti.Lie.continuousCommutator ℝ Y) ^ (n + 1)) X := by
  set T : B →L[ℝ] B := TauCeti.Lie.continuousCommutator ℝ Y
  refine .of_norm_bounded ((Real.summable_pow_div_factorial ‖T‖).mul_left (‖T‖ * ‖X‖)) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  have hfac : (n.factorial : ℝ) ≤ (((n + 2) * n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n.factorial (by omega)
  have hdiv : (1 : ℝ) / (((n + 2) * n.factorial : ℕ) : ℝ) ≤ 1 / (n.factorial : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
  calc (1 / (((n + 2) * n.factorial : ℕ) : ℝ)) * ‖(T ^ (n + 1)) X‖
      ≤ (1 / (n.factorial : ℝ)) * (‖T ^ (n + 1)‖ * ‖X‖) :=
        mul_le_mul hdiv (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
    _ ≤ (1 / (n.factorial : ℝ)) * (‖T‖ ^ (n + 1) * ‖X‖) := by
        gcongr
        exact norm_pow_le' T n.succ_pos
    _ = ‖T‖ * ‖X‖ * (‖T‖ ^ n / (n.factorial : ℝ)) := by
        rw [pow_succ']
        ring

private lemma ferStepAux_eq_tsum (Y X : B) :
    ferStepAux Y X =
      ∑' n : ℕ,
        ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          ((TauCeti.Lie.continuousCommutator ℝ Y) ^ (n + 1)) X := by
  have : ContinuousSMul ℝ B := continuousSMul_real
  set T : B →L[ℝ] B := TauCeti.Lie.continuousCommutator ℝ Y
  let a : ℕ → B := fun k ↦ ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • (T ^ k) X
  let b : ℕ → B := fun k ↦ ((k + 1 : ℝ)⁻¹) • a k
  have ha_norm : Summable (fun k : ℕ ↦ ‖a k‖) := by
    rw [← summable_nat_add_iff 1]
    refine .of_norm_bounded ((Real.summable_pow_div_factorial ‖T‖).mul_left (‖T‖ * ‖X‖)) fun k ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [a]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hdiv : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
    calc (1 / ((k + 1).factorial : ℝ)) * ‖(T ^ (k + 1)) X‖
        ≤ (1 / (k.factorial : ℝ)) * (‖T ^ (k + 1)‖ * ‖X‖) :=
          mul_le_mul hdiv (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
      _ ≤ (1 / (k.factorial : ℝ)) * (‖T‖ ^ (k + 1) * ‖X‖) := by
          gcongr
          exact norm_pow_le' T k.succ_pos
      _ = ‖T‖ * ‖X‖ * (‖T‖ ^ k / (k.factorial : ℝ)) := by
          rw [pow_succ']
          ring
  have ha_sum : Summable a := .of_norm ha_norm
  have hb_sum : Summable b := by
    refine .of_norm_bounded ha_norm fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ) + 1| := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk1)
  have hterm1 : NormedSpace.exp (-T) X = a 0 + ∑' n : ℕ, a (n + 1) := by
    rw [← neg_one_smul ℝ T, exp_continuousCommutator_smul_eq_tsum (-1) Y X,
      ha_sum.tsum_eq_zero_add]
  have hterm2 :
      (∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • T)) X) = a 0 + ∑' n : ℕ, b (n + 1) := by
    let f : ℕ → C(ℝ, B) := fun k ↦
      ⟨fun x ↦ x ^ k • a k,
        (@continuous_smul ℝ B _ _ _ continuousSMul_real).comp
          ((continuous_pow k).prodMk continuous_const)⟩
    have hf_norm : Summable fun k : ℕ ↦
        ‖(f k).restrict (⟨uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
      refine ha_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_
      have hx : (0 : ℝ) ≤ x ∧ (x : ℝ) ≤ 1 := by simpa using x.property
      have hx_abs : |(x : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk, norm_smul,
        Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx_abs)
    have hint_k (k : ℕ) : (∫ x in (0 : ℝ)..1, f k x) = b k := by
      change (∫ x in (0 : ℝ)..1, x ^ k • a k) = ((k + 1 : ℝ)⁻¹) • a k
      rw [intervalIntegral.integral_smul_const, integral_pow]
      norm_num
    have hcongr :
        (∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • T)) X) =
          ∫ x in (0 : ℝ)..1, ∑' k : ℕ, f k x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← neg_smul, exp_continuousCommutator_smul_eq_tsum (-x) Y X]
      refine tsum_congr fun k ↦ ?_
      change ((-x) ^ k / (k.factorial : ℝ)) • (T ^ k) X =
        x ^ k • ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • (T ^ k) X
      rw [neg_pow, mul_comm ((-1 : ℝ) ^ k), mul_div_assoc, mul_smul]
    rw [hcongr, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_norm]
    have htsum_b : (∑' k : ℕ, ∫ x in (0 : ℝ)..1, f k x) = ∑' k : ℕ, b k :=
      tsum_congr hint_k
    rw [htsum_b, hb_sum.tsum_eq_zero_add]
    have hb0 : b 0 = a 0 := by simp [b]
    rw [hb0]
  rw [ferStepAux, hterm1, hterm2, add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).2 ha_sum).tsum_sub ((summable_nat_add_iff 1).2 hb_sum)]
  refine tsum_congr fun n ↦ ?_
  dsimp only [b, a]
  rw [smul_smul, ← sub_smul]
  congr 1
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma ferStepAux_mem_of_ad_mem {L : Submodule ℝ B} (hL_closed : IsClosed (L : Set B))
    {Y X : B} (hX : X ∈ L) (hT_mem : ∀ z ∈ L, TauCeti.Lie.continuousCommutator ℝ Y z ∈ L) :
    ferStepAux Y X ∈ L := by
  set T : B →L[ℝ] B := TauCeti.Lie.continuousCommutator ℝ Y
  have hT_pow : ∀ n : ℕ, ∀ z ∈ L, (T ^ n) z ∈ L := fun n ↦ by
    induction n with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      rw [pow_succ']
      exact hT_mem _ (ih z hz)
  have hexp_mem : ∀ γ : ℝ, NormedSpace.exp (γ • T) X ∈ L := fun γ ↦ by
    rw [exp_continuousCommutator_smul_eq_tsum γ Y X]
    refine tsum_mem_of_isClosed hL_closed
      (summable_pow_continuousCommutator_apply γ T X) fun n ↦ ?_
    exact L.smul_mem _ (hT_pow n X hX)
  have hterm1 : NormedSpace.exp (-T) X ∈ L := by
    rw [← neg_one_smul ℝ T]
    exact hexp_mem (-1)
  have hintegrand_cont : Continuous (fun r : ℝ ↦ NormedSpace.exp (-(r • T)) X) :=
    (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const).neg).clm_apply continuous_const
  have hintegrand_mem : ∀ r : ℝ, NormedSpace.exp (-(r • T)) X ∈ L := fun r ↦ by
    rw [← neg_smul]
    exact hexp_mem (-r)
  have hterm2 : (∫ r in (0 : ℝ)..1, NormedSpace.exp (-(r • T)) X) ∈ L :=
    intervalIntegral_mem_of_isClosed hL_closed hintegrand_cont hintegrand_mem 0 1
  exact L.sub_mem hterm1 hterm2

private lemma star_ferStepAux [StarRing B] [ContinuousStar B] [StarModule ℝ B]
    {Y X : B} (hY_skew : star Y = -Y) (hX_sa : star X = X) :
    star (ferStepAux Y X) = ferStepAux Y X := by
  let starCLM : B →L[ℝ] B :=
    { (starAddEquiv : B ≃+ B) with
      map_smul' := fun r x ↦ star_smul r x
      cont := continuous_star }
  have hconj_sa : ∀ r : ℝ,
      star (NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y)) =
        NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y) := fun r ↦ by
    rw [star_mul, star_mul, NormedSpace.star_exp, NormedSpace.star_exp, hX_sa,
      star_neg, star_smul, star_trivial r, hY_skew,
      smul_neg, neg_neg, ← mul_assoc]
  rw [ferStepAux, star_sub, exp_neg_continuousCommutator_apply Y X,
    show NormedSpace.exp (-Y) * X * NormedSpace.exp Y =
      NormedSpace.exp (-((1 : ℝ) • Y)) * X * NormedSpace.exp ((1 : ℝ) • Y) by simp,
    hconj_sa 1]
  congr 1
  have hcongr :
      (∫ r in (0 : ℝ)..1, NormedSpace.exp (-(r • TauCeti.Lie.continuousCommutator ℝ Y)) X) =
        ∫ r in (0 : ℝ)..1, NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y) :=
    intervalIntegral.integral_congr fun r _ ↦ exp_neg_smul_continuousCommutator_apply r Y X
  have hint_cont : Continuous (fun r : ℝ ↦
      NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y)) := by
    have h1 : Continuous (fun r : ℝ ↦ NormedSpace.exp (-(r • Y))) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
    have h2 : Continuous (fun r : ℝ ↦ NormedSpace.exp (r • Y)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hstar_eq :
      (fun r : ℝ ↦ star (NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y))) =
        fun r : ℝ ↦ starCLM (NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y)) := rfl
  have hstar_int :
      star (∫ r in (0 : ℝ)..1, NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y)) =
        starCLM (∫ r in (0 : ℝ)..1,
          NormedSpace.exp (-(r • Y)) * X * NormedSpace.exp (r • Y)) := rfl
  rw [hcongr, hstar_int,
    ← starCLM.intervalIntegral_comp_comm (hint_cont.intervalIntegrable 0 1), ← hstar_eq]
  exact intervalIntegral.integral_congr fun r _ ↦ hconj_sa r

private lemma fer_step_deriv_identity (Y X d : B) (f : B → B)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_mul_left : ∀ a b, a * f b = f (a * b))
    (hf_mul_right : ∀ a b, f a * b = f (a * b))
    (hf_int :
      (∫ x in (0 : ℝ)..1,
          f (NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) X)) =
        f (∫ x in (0 : ℝ)..1,
          NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) X)) :
    (NormedSpace.exp Y *
        ∫ x in (0 : ℝ)..1,
          NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ Y)) (f X)) * d +
      NormedSpace.exp Y * (f (ferStepAux Y X) * d) =
    f X * (NormedSpace.exp Y * d) := by
  set T : B →L[ℝ] B := TauCeti.Lie.continuousCommutator ℝ Y
  set I : B := ∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • T)) X
  set E : B := NormedSpace.exp (-T) X
  have hint_f :
      (∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • T)) (f X)) = f I := by
    have hcongr :
        (∫ x in (0 : ℝ)..1, NormedSpace.exp (-(x • T)) (f X)) =
          ∫ x in (0 : ℝ)..1, f (NormedSpace.exp (-(x • T)) X) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [exp_neg_smul_continuousCommutator_apply, exp_neg_smul_continuousCommutator_apply,
        hf_mul_left, hf_mul_right]
    rw [hcongr, hf_int]
  have hE : NormedSpace.exp Y * E = X * NormedSpace.exp Y := by
    rw [show E = NormedSpace.exp (-Y) * X * NormedSpace.exp Y from
        exp_neg_continuousCommutator_apply Y X,
      ← mul_assoc, ← mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.refl Y).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, one_mul]
  have hcancel :
      NormedSpace.exp Y * f I + NormedSpace.exp Y * f (ferStepAux Y X) =
        f X * NormedSpace.exp Y := by
    change NormedSpace.exp Y * f I + NormedSpace.exp Y * f (E - I) = f X * NormedSpace.exp Y
    rw [hf_mul_left, hf_mul_left, ← hf_add, ← mul_add, add_sub_cancel, hE, ← hf_mul_right]
  rw [hint_f]
  calc
    (NormedSpace.exp Y * f I) * d + NormedSpace.exp Y * (f (ferStepAux Y X) * d)
      = (NormedSpace.exp Y * f I + NormedSpace.exp Y * f (ferStepAux Y X)) * d := by
        rw [add_mul, mul_assoc, mul_assoc]
    _ = (f X * NormedSpace.exp Y) * d := by rw [hcancel]
    _ = f X * (NormedSpace.exp Y * d) := mul_assoc _ _ _

end BanachExpHelpers

/-! ### Fer Expansion Definitions, Continuity, and Differentiation -/

section Definitions

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The first-order Fer exponent `(-Complex.I) • ∫ s in (0 : ℝ)..t, h s` associated to a
time-dependent generator `h : ℝ → B`. -/
def ferExponentOf (h : ℝ → B) (t : ℝ) : B :=
  (-Complex.I) • ∫ s in (0 : ℝ)..t, h s

/-- Unfolded formula for `TauCeti.ferExponentOf`. -/
theorem ferExponentOf_def (h : ℝ → B) (t : ℝ) :
    ferExponentOf h t = (-Complex.I) • ∫ s in (0 : ℝ)..t, h s := rfl

/-- At `t = 0`, the Fer exponent `TauCeti.ferExponentOf h 0` vanishes. -/
@[simp, grind =]
theorem ferExponentOf_zero (h : ℝ → B) : ferExponentOf h 0 = 0 := by
  simp [ferExponentOf]

/-- Single Fer reduction step transforming a generator `h : ℝ → B` into the residual generator
`exp (-ad_{ferExponentOf h t}) (h t) - ∫₀¹ exp (-x • ad_{ferExponentOf h t}) (h t) dx`. -/
def ferStep (h : ℝ → B) (t : ℝ) : B :=
  NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t)) (h t) -
    ∫ x in (0 : ℝ)..1,
      NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t))) (h t)

/-- Unfolded formula for `TauCeti.ferStep`. -/
theorem ferStep_def (h : ℝ → B) (t : ℝ) :
    ferStep h t =
      NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t)) (h t) -
        ∫ x in (0 : ℝ)..1,
          NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t))) (h t) :=
  rfl

/-- Iterated `j`-th Fer Hamiltonian `H_j`, starting from `ferHamiltonian H 0 = H` and advancing
by `ferHamiltonian H (j + 1) = ferStep (ferHamiltonian H j)`. -/
def ferHamiltonian (H : ℝ → B) : ℕ → ℝ → B
  | 0 => H
  | j + 1 => ferStep (ferHamiltonian H j)

@[simp, grind =]
theorem ferHamiltonian_zero (H : ℝ → B) : ferHamiltonian H 0 = H := rfl

@[simp, grind =]
theorem ferHamiltonian_succ (H : ℝ → B) (j : ℕ) :
    ferHamiltonian H (j + 1) = ferStep (ferHamiltonian H j) := rfl

/-- Defining recursion for `TauCeti.ferHamiltonian` in `Nat.rec` form. -/
theorem ferHamiltonian_def (H : ℝ → B) (j : ℕ) :
    ferHamiltonian H j = Nat.rec H (fun _ ih ↦ ferStep ih) j := by
  induction j with
  | zero => rfl
  | succ k ih => rw [ferHamiltonian_succ, ih]

/-- The `j`-th Fer exponent `ferExponent H j t = ferExponentOf (ferHamiltonian H j) t`. -/
def ferExponent (H : ℝ → B) (j : ℕ) (t : ℝ) : B :=
  ferExponentOf (ferHamiltonian H j) t

/-- Unfolded formula for `TauCeti.ferExponent`. -/
theorem ferExponent_def (H : ℝ → B) (j : ℕ) (t : ℝ) :
    ferExponent H j t = ferExponentOf (ferHamiltonian H j) t := rfl

@[simp, grind =]
theorem ferExponent_zero_step (H : ℝ → B) (t : ℝ) :
    ferExponent H 0 t = ferExponentOf H t := rfl

@[simp, grind =]
theorem ferExponent_zero (H : ℝ → B) (j : ℕ) :
    ferExponent H j 0 = 0 :=
  ferExponentOf_zero _

/-- The `j`-fold Fer exponential prefix product
`ferPrefixProduct H j t = exp (ferExponent H 0 t) * ⋯ * exp (ferExponent H (j - 1) t)`. -/
def ferPrefixProduct (H : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ ↦ 1
  | j + 1 => fun t ↦ ferPrefixProduct H j t * NormedSpace.exp (ferExponent H j t)

@[simp, grind =]
theorem ferPrefixProduct_zero (H : ℝ → B) (t : ℝ) :
    ferPrefixProduct H 0 t = 1 := rfl

@[simp, grind =]
theorem ferPrefixProduct_succ (H : ℝ → B) (j : ℕ) (t : ℝ) :
    ferPrefixProduct H (j + 1) t =
      ferPrefixProduct H j t * NormedSpace.exp (ferExponent H j t) := rfl

@[simp, grind =]
theorem ferPrefixProduct_at_zero (H : ℝ → B) (j : ℕ) :
    ferPrefixProduct H j 0 = 1 := by
  induction j with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Defining recursion for `TauCeti.ferPrefixProduct` in `Nat.rec` form. -/
theorem ferPrefixProduct_def (H : ℝ → B) (j : ℕ) :
    ferPrefixProduct H j =
      Nat.rec (fun _ ↦ 1) (fun k ih t ↦ ih t * NormedSpace.exp (ferExponent H k t)) j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    ext t
    rw [ferPrefixProduct_succ, ih]

/-- Continuity of `TauCeti.ferExponentOf h` for a continuous path `h : ℝ → B`. -/
theorem continuous_ferExponentOf {h : ℝ → B} (hh : Continuous h) :
    Continuous (ferExponentOf h) :=
  (intervalIntegral.continuous_primitive (fun a b ↦ hh.intervalIntegrable a b) 0).const_smul
    (-Complex.I)

variable [CompleteSpace B]

/-- Continuity of `TauCeti.ferStep h` for a continuous path `h : ℝ → B`. -/
theorem continuous_ferStep {h : ℝ → B} (hh : Continuous h) :
    Continuous (ferStep h) := by
  have hexp_cont : Continuous (NormedSpace.exp : (B →L[ℝ] B) → (B →L[ℝ] B)) :=
    (NormedSpace.contDiff_exp ℝ (k := 0)).continuous
  have hA : Continuous (fun t ↦ TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t)) :=
    (TauCeti.Lie.continuousCommutator ℝ).continuous.comp (continuous_ferExponentOf hh)
  have hterm1 : Continuous (fun t ↦
      NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t)) (h t)) :=
    (hexp_cont.comp hA.neg).clm_apply hh
  have hjoint : Continuous (fun p : ℝ × ℝ ↦
      NormedSpace.exp (-(p.2 • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h p.1)))
        (h p.1)) := by
    have hB : Continuous (fun p : ℝ × ℝ ↦
        -(p.2 • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h p.1))) :=
      (continuous_snd.smul (hA.comp continuous_fst)).neg
    exact (hexp_cont.comp hB).clm_apply (hh.comp continuous_fst)
  have hterm2 : Continuous (fun t ↦
      ∫ x in (0 : ℝ)..1,
        NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t))) (h t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
  exact hterm1.sub hterm2

/-- Continuity of every iterated Fer Hamiltonian `TauCeti.ferHamiltonian H j` for continuous `H`. -/
theorem continuous_ferHamiltonian {H : ℝ → B} (hH : Continuous H) (j : ℕ) :
    Continuous (ferHamiltonian H j) := by
  induction j with
  | zero => exact hH
  | succ k ih => exact continuous_ferStep ih

/-- For a continuous path `h : ℝ → B`, `ferExponentOf h` has derivative `(-Complex.I) • h t` at
every time `t : ℝ`. -/
theorem hasDerivAt_ferExponentOf {h : ℝ → B} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (ferExponentOf h) ((-Complex.I) • h t) t :=
  ((hh.integral_hasStrictDerivAt 0 t).hasDerivAt).const_smul (-Complex.I)

/-- If `h : ℝ → B` is continuous and pairwise self-commuting (`∀ s t, Commute (h s) (h t)`), then
`h r` commutes with `ferExponentOf h t` for all `r, t : ℝ`. -/
theorem commute_ferExponentOf_of_commute {h : ℝ → B} (hh : Continuous h)
    (hcomm : ∀ s t, Commute (h s) (h t)) (r t : ℝ) :
    Commute (h r) (ferExponentOf h t) := by
  rw [ferExponentOf_def]
  refine Commute.smul_right ?_ (-Complex.I)
  rw [Commute, SemiconjBy]
  have hint : IntervalIntegrable h volume 0 t := hh.intervalIntegrable 0 t
  have hleft := (ContinuousLinearMap.mul ℝ B (h r)).intervalIntegral_comp_comm hint
  have hright := ((ContinuousLinearMap.mul ℝ B).flip (h r)).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hleft hright
  rw [← hleft, ← hright]
  exact intervalIntegral.integral_congr fun s _ ↦ (hcomm r s).eq

private lemma analyticAt_oneSubExpNegDivSelf_op (T : B →L[ℝ] B) :
    AnalyticAt ℝ (oneSubExpNegDivSelf ℝ : (B →L[ℝ] B) → (B →L[ℝ] B)) T := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1).factorial : ℝ)⁻¹
  let p : FormalMultilinearSeries ℝ (B →L[ℝ] B) (B →L[ℝ] B) :=
    FormalMultilinearSeries.ofScalars (B →L[ℝ] B) c
  have hc_ne : ∀ᶠ n : ℕ in atTop, c n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hc_tendsto : Tendsto (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
    refine hinv.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [c, Real.norm_eq_abs, abs_inv, Nat.abs_cast, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto _ c hc_ne hc_tendsto
  have hfps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := B →L[ℝ] B) c)
      p 0 ⊤ := by
    rw [← hrad]
    exact p.hasFPowerSeriesOnBall (hrad ▸ WithTop.top_pos)
  have hsum_an : AnalyticAt ℝ (FormalMultilinearSeries.ofScalarsSum (E := B →L[ℝ] B) c) (-T) :=
    hfps.analyticAt_of_mem (by simp)
  have hcomp := hsum_an.compContinuousLinearMap (u := -ContinuousLinearMap.id ℝ (B →L[ℝ] B))
  refine hcomp.congr (Filter.Eventually.of_forall fun A ↦ ?_)
  simp only [Function.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
  rw [oneSubExpNegDivSelf_eq_tsum, FormalMultilinearSeries.ofScalars_sum_eq]

omit [CompleteSpace B] in
private lemma analyticAt_primitive_of_analyticOnNhd {H : ℝ → B} (hH : AnalyticOnNhd ℝ H Set.univ)
    (t₀ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, H s) t₀ := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun u ↦ u • ContinuousLinearMap.id ℝ ℝ
  have hL_meas : AEStronglyMeasurable L (volume.restrict (uIoc 0 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL_norm : ∀ᵐ u, u ∈ uIoc (0 : ℝ) 1 → ‖L u‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    simp only [L, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id]
    calc |u| * (1 : ℝ) ≤ |u| * 1 := le_rfl
      _ = |u| := mul_one _
      _ ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have havg : AnalyticAt ℝ (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, H (t₀ + L u (t - t₀))) t₀ :=
    (hH t₀ (Set.mem_univ t₀)).intervalIntegral_comp hL_meas hL_norm
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ t - t₀) t₀ := analyticAt_id.sub analyticAt_const
  have haff := (analyticAt_const (v := ∫ s in (0 : ℝ)..t₀, H s) (x := t₀)).add
    (hsub.fun_smul havg)
  refine haff.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  simp only [Pi.add_apply]
  have hH_cont : Continuous H := hH.continuous
  have hsplit : (∫ s in (0 : ℝ)..t, H s) = (∫ s in (0 : ℝ)..t₀, H s) + ∫ s in t₀..t, H s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable 0 t₀) (hH_cont.intervalIntegrable t₀ t)).symm
  rw [hsplit]
  congr 1
  by_cases ht : t = t₀
  · subst ht
    simp only [sub_self, intervalIntegral.integral_same]
    exact zero_smul ℝ _
  · have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    have hcomp := intervalIntegral.integral_comp_add_mul H hne t₀ (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
    have hL_eq : (fun u : ℝ ↦ H (t₀ + L u (t - t₀))) = fun u : ℝ ↦ H (t₀ + (t - t₀) * u) := by
      ext u
      simp [L, smul_eq_mul, mul_comm]
    rw [hL_eq, hcomp, smul_inv_smul₀ hne]

end Definitions

/-! ### Bridging Helper and Dyson Propagator Factorization -/

section Factorization

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℂ B]
  [IsScalarTower ℝ ℂ B]

private lemma ferStep_eq_ferStepAux (h : ℝ → B) (t : ℝ) :
    ferStep h t = ferStepAux (ferExponentOf h t) (h t) := by
  have heq : ∀ (instR : NormedSpace ℝ B)
      (h1 : @IsScalarTower ℝ B B instR.toModule.toSMul _ instR.toModule.toSMul)
      (h2 : @SMulCommClass ℝ B B instR.toModule.toSMul _),
      @ferStepWith B _ instR h1 h2 (ferExponentOf h t) (h t) =
        ferStepAux (ferExponentOf h t) (h t) := by
    intro instR h1 h2
    have hinst : instR = NormedAlgebra.toNormedSpace B :=
      normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
    subst hinst
    rfl
  exact heq NormedSpace.complexToReal _ _

variable [CompleteSpace B]

/-- **Single-step Fer factorization of the left Dyson propagator.** For any continuous path
`h : ℝ → B` and any `t : ℝ`, `dysonSeriesLeft (fun s ↦ (-Complex.I) • h s) t` equals
`NormedSpace.exp (ferExponentOf h t) * dysonSeriesLeft (fun s ↦ (-Complex.I) • ferStep h s) t`. -/
theorem fer_dysonSeriesLeft_step {h : ℝ → B} (hh : Continuous h) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • h s) t =
      NormedSpace.exp (ferExponentOf h t) *
        TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • ferStep h s) t := by
  let p : ℝ → B := fun s ↦ (-Complex.I) • h s
  let q : ℝ → B := fun s ↦ (-Complex.I) • ferStep h s
  have hp : Continuous p := hh.const_smul (-Complex.I)
  have hq : Continuous q := (continuous_ferStep hh).const_smul (-Complex.I)
  let f : ℝ → B := fun s ↦ NormedSpace.exp (ferExponentOf h s) * TauCeti.dysonSeriesLeft q s
  have hderiv : ∀ s : ℝ,
      hasDerivAtWith (NormedAlgebra.toNormedSpace B) (continuousSMul_real (B := B))
        f (p s * f s) s :=
    fun s ↦ by
      have hF :
          hasDerivAtWith (NormedAlgebra.toNormedSpace B) (continuousSMul_real (B := B))
            (ferExponentOf h) ((-Complex.I) • h s) s := by
        have haux : ∀ (instR : NormedSpace ℝ B)
            (hcs : @ContinuousSMul ℝ B instR.toModule.toSMul _ _),
            hasDerivAtWith instR hcs (ferExponentOf h) ((-Complex.I) • h s) s →
            hasDerivAtWith (NormedAlgebra.toNormedSpace B) (continuousSMul_real (B := B))
              (ferExponentOf h) ((-Complex.I) • h s) s := by
          intro instR hcs hF0
          have hinst : instR = NormedAlgebra.toNormedSpace B :=
            normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
          subst hinst
          exact hF0
        exact haux NormedSpace.complexToReal _ (hasDerivAt_ferExponentOf hh s)
      have h1 := hasDerivAt_exp_of_hasDerivAt hF
      have h2 := TauCeti.hasDerivAt_dysonSeriesLeft hq s
      refine hasDerivAtWith_congr_deriv (NormedAlgebra.toNormedSpace B)
        (continuousSMul_real (B := B)) (h1.mul h2) ?_
      dsimp only [p, q, f]
      rw [ferStep_eq_ferStepAux h s]
      exact fer_step_deriv_identity (ferExponentOf h s) (h s)
        (TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • ferStep h s) s)
        (fun x ↦ (-Complex.I) • x)
        (fun x y ↦ smul_add (-Complex.I) x y)
        (fun a b ↦ Algebra.mul_smul_comm (-Complex.I) a b)
        (fun a b ↦ Algebra.smul_mul_assoc (-Complex.I) a b)
        (by
          rw [← intervalIntegral_complexToReal_eq, ← intervalIntegral_complexToReal_eq,
            intervalIntegral.integral_smul])
  have heq := TauCeti.eq_dysonSeriesLeft_mul hp hderiv t
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0, mul_one] at heq
  exact heq.symm

/-- **General `j`-step Fer propagator factorization.** For any continuous path `H : ℝ → B`,
any order `j : ℕ`, and any `t : ℝ`, `dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t` equals
`ferPrefixProduct H j t * dysonSeriesLeft (fun s ↦ (-Complex.I) • ferHamiltonian H j s) t`. -/
theorem fer_dysonSeriesLeft_factorization {H : ℝ → B} (hH : Continuous H) (j : ℕ) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t =
      ferPrefixProduct H j t *
        TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • ferHamiltonian H j s) t := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [ih, fer_dysonSeriesLeft_step (continuous_ferHamiltonian hH k) t, ← mul_assoc,
      ferPrefixProduct_succ, ferExponent_def, ferHamiltonian_succ]

end Factorization

/-! ### Double-Integral and Nested-Commutator Power Series Representations -/

section SeriesAndDoubleIntegral

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℂ B]
  [IsScalarTower ℝ ℂ B] [CompleteSpace B]

/-- **Duhamel double-integral representation of `TauCeti.ferStep`.** For any `h : ℝ → B` and
`t : ℝ`, `ferStep h t` equals the iterated triangle integral
`∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, exp (-((1 - y) • Y)) * [h t, Y] * exp ((1 - y) • Y)`
where `Y = ferExponentOf h t` and `[h t, Y] = h t * Y - Y * h t`. -/
theorem ferStep_eq_double_integral (h : ℝ → B) (t : ℝ) :
    ferStep h t =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x,
        NormedSpace.exp (-((1 - y) • ferExponentOf h t)) *
          (h t * ferExponentOf h t - ferExponentOf h t * h t) *
          NormedSpace.exp ((1 - y) • ferExponentOf h t) := by
  rw [ferStep_eq_ferStepAux, ferStepAux_eq_double_integral, intervalIntegral_complexToReal_eq]
  refine @intervalIntegral.integral_congr B _ (NormedAlgebra.toNormedSpace B)
    _ _ volume 0 1 fun x _ ↦ ?_
  exact (intervalIntegral_complexToReal_eq _ 0 x).symm

/-- **Duhamel double-integral representation of `TauCeti.ferHamiltonian H (j + 1)`.** -/
theorem ferHamiltonian_succ_eq_double_integral (H : ℝ → B) (j : ℕ) (t : ℝ) :
    ferHamiltonian H (j + 1) t =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x,
        NormedSpace.exp (-((1 - y) • ferExponent H j t)) *
          (ferHamiltonian H j t * ferExponent H j t - ferExponent H j t * ferHamiltonian H j t) *
          NormedSpace.exp ((1 - y) • ferExponent H j t) :=
  ferStep_eq_double_integral (ferHamiltonian H j) t

/-- Summability of the nested-commutator power series for `TauCeti.ferStep h t`. -/
theorem summable_ferStep_term (h : ℝ → B) (t : ℝ) :
    Summable fun n : ℕ ↦
      ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
        ((TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t)) ^ (n + 1)) (h t) := by
  have heq : ∀ (instR : NormedSpace ℝ B)
      (h1 : @IsScalarTower ℝ B B instR.toModule.toSMul _ instR.toModule.toSMul)
      (h2 : @SMulCommClass ℝ B B instR.toModule.toSMul _),
      Summable fun n : ℕ ↦
        ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          (((@TauCeti.Lie.continuousCommutator ℝ B _ _ instR h1 h2 (ferExponentOf h t)) ^ (n + 1))
            (h t)) := by
    intro instR h1 h2
    have hinst : instR = NormedAlgebra.toNormedSpace B :=
      normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
    subst hinst
    exact summable_ferStepAux_term (ferExponentOf h t) (h t)
  exact heq NormedSpace.complexToReal _ _

/-- **Nested-commutator power series expansion of `TauCeti.ferStep`.** For any `h : ℝ → B` and
`t : ℝ`, `ferStep h t` equals the norm-convergent series
`∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) • (ad_Y ^ (n + 1)) (h t)`
where `ad_Y = continuousCommutator ℝ (ferExponentOf h t)`. -/
theorem ferStep_eq_tsum (h : ℝ → B) (t : ℝ) :
    ferStep h t =
      ∑' n : ℕ,
        ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          ((TauCeti.Lie.continuousCommutator ℝ (ferExponentOf h t)) ^ (n + 1)) (h t) := by
  rw [ferStep_eq_ferStepAux]
  have heq : ∀ (instR : NormedSpace ℝ B)
      (h1 : @IsScalarTower ℝ B B instR.toModule.toSMul _ instR.toModule.toSMul)
      (h2 : @SMulCommClass ℝ B B instR.toModule.toSMul _),
      ferStepAux (ferExponentOf h t) (h t) =
        ∑' n : ℕ,
          ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
            (((@TauCeti.Lie.continuousCommutator ℝ B _ _ instR h1 h2 (ferExponentOf h t)) ^
              (n + 1)) (h t)) := by
    intro instR h1 h2
    have hinst : instR = NormedAlgebra.toNormedSpace B :=
      normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
    subst hinst
    exact ferStepAux_eq_tsum (ferExponentOf h t) (h t)
  exact heq NormedSpace.complexToReal _ _

/-- **Nested-commutator power series expansion of `TauCeti.ferHamiltonian H (j + 1)`.** -/
theorem ferHamiltonian_succ_eq_tsum (H : ℝ → B) (j : ℕ) (t : ℝ) :
    ferHamiltonian H (j + 1) t =
      ∑' n : ℕ,
        ((-1 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          ((TauCeti.Lie.continuousCommutator ℝ (ferExponent H j t)) ^ (n + 1))
            (ferHamiltonian H j t) :=
  ferStep_eq_tsum (ferHamiltonian H j) t

end SeriesAndDoubleIntegral

/-! ### Lie Subalgebra Invariance and Self-Commuting Termination -/

section InvarianceAndCommute

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℂ B]
  [IsScalarTower ℝ ℂ B] [CompleteSpace B]

/-- **Lie subalgebra invariance of `TauCeti.ferStep`.** If `L : Submodule ℝ B` is closed and
closed under `(x, y) ↦ (-Complex.I) • (x * y - y * x)`, and `h : ℝ → B` is continuous and takes
values in `L`, then `ferStep h t ∈ L` for all `t : ℝ`. -/
theorem ferStep_mem_lieSubalgebra {L : Submodule ℝ B} (hL_closed : IsClosed (L : Set B))
    (hL_lie : ∀ x ∈ L, ∀ y ∈ L, (-Complex.I) • (x * y - y * x) ∈ L)
    {h : ℝ → B} (hh : Continuous h) (hhL : ∀ t, h t ∈ L) (t : ℝ) :
    ferStep h t ∈ L := by
  rw [ferStep_eq_ferStepAux]
  have heq : ∀ (instR : NormedSpace ℝ B)
      (h1 : @IsScalarTower ℝ B B instR.toModule.toSMul _ instR.toModule.toSMul)
      (h2 : @SMulCommClass ℝ B B instR.toModule.toSMul _)
      (L' : @Submodule ℝ B _ _ instR.toModule),
      IsClosed (L' : Set B) →
      (∀ x ∈ L', ∀ y ∈ L', (-Complex.I) • (x * y - y * x) ∈ L') →
      (∀ s, h s ∈ L') →
      ferStepAux (ferExponentOf h t) (h t) ∈ L' := by
    intro instR h1 h2 L' hL' hlie' hhL'
    have hint_mem : (@intervalIntegral B _ instR h 0 t volume) ∈ L' :=
      intervalIntegral_mem_with instR L' hL' hh hhL' 0 t
    have hinst : instR = NormedAlgebra.toNormedSpace B :=
      normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
    subst hinst
    refine ferStepAux_mem_of_ad_mem hL' (hhL' t) fun z hz ↦ ?_
    have hcomm :
        (@TauCeti.Lie.continuousCommutator ℝ B _ _ (NormedAlgebra.toNormedSpace B) _ _
          (ferExponentOf h t)) z =
          (-Complex.I) •
            ((@intervalIntegral B _ (NormedAlgebra.toNormedSpace B) h 0 t volume) * z -
              z * (@intervalIntegral B _ (NormedAlgebra.toNormedSpace B) h 0 t volume)) := by
      rw [@TauCeti.Lie.continuousCommutator_apply ℝ B _ _ (NormedAlgebra.toNormedSpace B) _ _,
        ferExponentOf_def, intervalIntegral_complexToReal_eq h 0 t,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
    rw [hcomm]
    exact hlie' _ hint_mem z hz
  exact heq NormedSpace.complexToReal
    (by have : NormedSpace ℝ B := NormedSpace.complexToReal; infer_instance)
    (by have : NormedSpace ℝ B := NormedSpace.complexToReal; infer_instance)
    L hL_closed hL_lie hhL

/-- **Lie subalgebra invariance of `TauCeti.ferHamiltonian`.** Under the hypotheses of
`TauCeti.ferStep_mem_lieSubalgebra`, `ferHamiltonian H j t ∈ L` for all `j : ℕ` and `t : ℝ`. -/
theorem ferHamiltonian_mem_lieSubalgebra {L : Submodule ℝ B} (hL_closed : IsClosed (L : Set B))
    (hL_lie : ∀ x ∈ L, ∀ y ∈ L, (-Complex.I) • (x * y - y * x) ∈ L)
    {H : ℝ → B} (hH : Continuous H) (hHL : ∀ t, H t ∈ L) (j : ℕ) (t : ℝ) :
    ferHamiltonian H j t ∈ L := by
  induction j generalizing t with
  | zero => exact hHL t
  | succ k ih =>
    exact ferStep_mem_lieSubalgebra hL_closed hL_lie (continuous_ferHamiltonian hH k) ih t

/-- **First-step termination for self-commuting generators.** If `h : ℝ → B` is continuous and
pairwise self-commuting, then `ferStep h t = 0` for all `t : ℝ`. -/
theorem ferStep_eq_zero_of_commute {h : ℝ → B} (hh : Continuous h)
    (hcomm : ∀ s t, Commute (h s) (h t)) (t : ℝ) :
    ferStep h t = 0 := by
  rw [ferStep_eq_double_integral]
  have hzero : h t * ferExponentOf h t - ferExponentOf h t * h t = 0 :=
    sub_eq_zero.mpr (commute_ferExponentOf_of_commute hh hcomm t t).eq
  simp [hzero]

/-- **Higher-order termination for self-commuting generators.** If `H : ℝ → B` is continuous and
pairwise self-commuting, then `ferHamiltonian H j t = 0` for all `1 ≤ j` and `t : ℝ`. -/
theorem ferHamiltonian_eq_zero_of_commute {H : ℝ → B} (hH : Continuous H)
    (hcomm : ∀ s t, Commute (H s) (H t)) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    ferHamiltonian H j t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  clear hj
  induction k generalizing t with
  | zero => exact ferStep_eq_zero_of_commute hH hcomm t
  | succ m ih =>
    have hzero : ferHamiltonian H (m + 1) = fun _ ↦ 0 := funext ih
    rw [ferHamiltonian_succ, hzero, ferStep_def]
    simp

end InvarianceAndCommute

/-! ### Unitarity and Real-Analyticity Preservation -/

section AnalyticPreservation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma star_intervalIntegral_of_continuous [StarRing B] [ContinuousStar B]
    [StarModule ℂ B] {f : ℝ → B} (hf : Continuous f) (a b : ℝ) :
    star (∫ s in a..b, f s) = ∫ s in a..b, star (f s) := by
  let starCLM : B →L[ℝ] B :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by
        change star ((r : ℂ) • x) = (r : ℂ) • star x
        rw [star_smul, Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  exact (starCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

/-- **Global real-analyticity preservation under `TauCeti.ferStep`.** If `H : ℝ → B` is
real-analytic on all of `ℝ` (`AnalyticOnNhd ℝ H Set.univ`), then `ferStep H` is also real-analytic
on `ℝ`. -/
theorem analyticOnNhd_ferStep {H : ℝ → B} (hH : AnalyticOnNhd ℝ H Set.univ) :
    AnalyticOnNhd ℝ (ferStep H) Set.univ := by
  intro t₀ _
  have hprim : AnalyticAt ℝ (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, H s) t₀ :=
    analyticAt_primitive_of_analyticOnNhd hH t₀
  have hexp_of : AnalyticAt ℝ (ferExponentOf H) t₀ :=
    hprim.const_smul (c := -Complex.I)
  have hT : AnalyticAt ℝ (fun t : ℝ ↦ TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t)) t₀ :=
    ((TauCeti.Lie.continuousCommutator ℝ).analyticAt (ferExponentOf H t₀)).fun_comp hexp_of
  have hHt : AnalyticAt ℝ H t₀ := hH t₀ (Set.mem_univ t₀)
  have happly_an : AnalyticAt ℝ (fun p : (B →L[ℝ] B) × B ↦ p.1 p.2)
      (NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t₀)), H t₀) :=
    (ContinuousLinearMap.id ℝ (B →L[ℝ] B)).analyticAt_bilinear _
  have hterm1 : AnalyticAt ℝ (fun t : ℝ ↦
      NormedSpace.exp (-TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t)) (H t)) t₀ :=
    happly_an.comp₂ ((NormedSpace.exp_analytic _).comp hT.neg) hHt
  have hterm2_eq :
      (fun t : ℝ ↦
        ∫ x in (0 : ℝ)..1,
          NormedSpace.exp (-(x • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t))) (H t)) =
        fun t : ℝ ↦
          oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t)) (H t) := by
    ext t
    set T := TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t)
    have hint : IntervalIntegrable (fun x : ℝ ↦ NormedSpace.exp (-(x • T))) volume 0 1 :=
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg).intervalIntegrable
        0 1
    rw [← ContinuousLinearMap.intervalIntegral_apply hint (H t),
      oneSubExpNegDivSelf_eq_integral_exp T]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_neg]
  have happly_an2 : AnalyticAt ℝ (fun p : (B →L[ℝ] B) × B ↦ p.1 p.2)
      (oneSubExpNegDivSelf ℝ (TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t₀)), H t₀) :=
    (ContinuousLinearMap.id ℝ (B →L[ℝ] B)).analyticAt_bilinear _
  have hterm2 : AnalyticAt ℝ (fun t : ℝ ↦
      ∫ x in (0 : ℝ)..1,
        NormedSpace.exp
          (-(x • TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t))) (H t)) t₀ := by
    rw [hterm2_eq]
    have hpsi := analyticAt_oneSubExpNegDivSelf_op
      (TauCeti.Lie.continuousCommutator ℝ (ferExponentOf H t₀))
    exact happly_an2.comp₂ (hpsi.fun_comp_of_eq hT rfl) hHt
  exact hterm1.sub hterm2

/-- **Global real-analyticity preservation under `TauCeti.ferHamiltonian`.** If `H : ℝ → B` is
real-analytic on `ℝ`, then `ferHamiltonian H j` is real-analytic on `ℝ` for every `j : ℕ`. -/
theorem analyticOnNhd_ferHamiltonian {H : ℝ → B} (hH : AnalyticOnNhd ℝ H Set.univ) (j : ℕ) :
    AnalyticOnNhd ℝ (ferHamiltonian H j) Set.univ := by
  induction j with
  | zero => exact hH
  | succ k ih => exact analyticOnNhd_ferStep ih

end AnalyticPreservation

section UnitaryPreservation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℂ B]
  [IsScalarTower ℝ ℂ B]

private lemma starModule_real_of_tower [StarRing B] [StarModule ℂ B] :
    StarModule ℝ B :=
  ⟨fun r x ↦ by
    rw [← smul_one_smul ℂ r x, star_smul, Complex.star_def, Complex.real_smul, mul_one,
      Complex.conj_ofReal, star_trivial r]
    exact IsScalarTower.algebraMap_smul ℂ r (star x)⟩

variable [CompleteSpace B]

private lemma star_ferStep_of_isSelfAdjoint [StarRing B] [ContinuousStar B] [StarModule ℂ B]
    {h : ℝ → B} (hh : Continuous h) (hsa : ∀ t, star (h t) = h t) (t : ℝ) :
    star (ferStep h t) = ferStep h t := by
  have hY_skew : star (ferExponentOf h t) = -ferExponentOf h t := by
    rw [ferExponentOf_def, star_smul, star_intervalIntegral_of_continuous hh 0 t]
    have hint_sa : (∫ s in (0 : ℝ)..t, star (h s)) = ∫ s in (0 : ℝ)..t, h s :=
      intervalIntegral.integral_congr fun s _ ↦ hsa s
    rw [hint_sa, Complex.star_def, map_neg, Complex.conj_I, neg_neg, neg_smul, neg_neg]
  have : StarModule ℝ B := starModule_real_of_tower
  rw [ferStep_eq_ferStepAux]
  exact star_ferStepAux hY_skew (hsa t)

private lemma ferHamiltonian_isSelfAdjoint [StarRing B] [ContinuousStar B] [StarModule ℂ B]
    {H : ℝ → B} (hH : Continuous H) (hsa : ∀ t, star (H t) = H t) (j : ℕ) (t : ℝ) :
    star (ferHamiltonian H j t) = ferHamiltonian H j t := by
  induction j generalizing t with
  | zero => exact hsa t
  | succ k ih =>
    exact star_ferStep_of_isSelfAdjoint (continuous_ferHamiltonian hH k) ih t

/-- **Unitarity of individual Fer exponential factors.** For a continuous self-adjoint path
`H : ℝ → B` (`∀ t, star (H t) = H t`), every Fer exponential factor
`NormedSpace.exp (ferExponent H j t)` belongs to `unitary B`. -/
theorem ferExponent_exp_mem_unitary [StarRing B] [ContinuousStar B] [StarModule ℂ B]
    {H : ℝ → B} (hH : Continuous H) (hsa : ∀ t, star (H t) = H t) (j : ℕ) (t : ℝ) :
    NormedSpace.exp (ferExponent H j t) ∈ unitary B := by
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, ferExponent_def, ferExponentOf_def, star_smul,
    star_intervalIntegral_of_continuous (continuous_ferHamiltonian hH j) 0 t]
  have hint_sa :
      (∫ s in (0 : ℝ)..t, star (ferHamiltonian H j s)) =
        ∫ s in (0 : ℝ)..t, ferHamiltonian H j s :=
    intervalIntegral.integral_congr fun s _ ↦ ferHamiltonian_isSelfAdjoint hH hsa j s
  rw [hint_sa, Complex.star_def, map_neg, Complex.conj_I, neg_neg, neg_smul, neg_neg]

/-- **Unitarity of Fer prefix products.** For a continuous self-adjoint path `H : ℝ → B`
(`∀ t, star (H t) = H t`), the `j`-fold Fer prefix product `ferPrefixProduct H j t` belongs to
`unitary B` for all `j : ℕ` and `t : ℝ`. -/
theorem ferPrefixProduct_mem_unitary [StarRing B] [ContinuousStar B] [StarModule ℂ B]
    {H : ℝ → B} (hH : Continuous H) (hsa : ∀ t, star (H t) = H t) (j : ℕ) (t : ℝ) :
    ferPrefixProduct H j t ∈ unitary B := by
  induction j with
  | zero => exact (unitary B).one_mem
  | succ k ih =>
    rw [ferPrefixProduct_succ]
    exact (unitary B).mul_mem ih (ferExponent_exp_mem_unitary hH hsa k t)

end UnitaryPreservation

end TauCeti

/-! ### Matrix Unitary Specialization and Concrete Witnesses -/

namespace Matrix

section OperatorMatrixFer

open scoped Matrix Matrix.Norms.Operator

section UnitaryGroupFer

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpContinuousStar

/-- **Unitarity of Fer prefix products in complex matrix groups.** Under the $L^\infty$ operator
norm on `Matrix n n ℂ`, if `H : ℝ → Matrix n n ℂ` is continuous and Hermitian
(`∀ t, (H t)ᴴ = H t`), then `TauCeti.ferPrefixProduct H j t` lies in `Matrix.unitaryGroup n ℂ`
for all `j : ℕ` and `t : ℝ`. -/
theorem ferPrefixProduct_mem_unitaryGroup {H : ℝ → Matrix n n ℂ} (hH : Continuous H)
    (hherm : ∀ t, (H t)ᴴ = H t) (j : ℕ) (t : ℝ) :
    TauCeti.ferPrefixProduct H j t ∈ Matrix.unitaryGroup n ℂ :=
  TauCeti.ferPrefixProduct_mem_unitary hH
    (fun s ↦ (star_eq_conjTranspose (H s)).trans (hherm s)) j t

end UnitaryGroupFer

section Witnesses

attribute [local instance] Matrix.linftyOpContinuousStar

/-- Diagonal `2 × 2` Pauli-$Z$ Hermitian matrix `diag(1, -1)`. -/
def pauliZFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Unfolded `Matrix.of` formula for `Matrix.pauliZFinTwo`. -/
theorem pauliZFinTwo_def :
    pauliZFinTwo = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then -1 else 0) := rfl

/-- Entrywise evaluation of `Matrix.pauliZFinTwo`. -/
@[simp, grind =]
theorem pauliZFinTwo_apply (i j : Fin 2) :
    pauliZFinTwo i j =
      if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then -1 else 0 := rfl

/-- `Matrix.pauliZFinTwo` is Hermitian (`pauliZFinTwoᴴ = pauliZFinTwo`). -/
@[simp]
theorem pauliZFinTwo_conjTranspose : pauliZFinTwoᴴ = pauliZFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Off-diagonal `2 × 2` Pauli-$X$ Hermitian matrix `[[0, 1], [1, 0]]`. -/
def pauliXFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Unfolded `Matrix.of` formula for `Matrix.pauliXFinTwo`. -/
theorem pauliXFinTwo_def :
    pauliXFinTwo = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (1 : ℂ) else if i = 1 ∧ j = 0 then 1 else 0) := rfl

/-- Entrywise evaluation of `Matrix.pauliXFinTwo`. -/
@[simp, grind =]
theorem pauliXFinTwo_apply (i j : Fin 2) :
    pauliXFinTwo i j =
      if i = 0 ∧ j = 1 then (1 : ℂ) else if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- `Matrix.pauliXFinTwo` is Hermitian (`pauliXFinTwoᴴ = pauliXFinTwo`). -/
@[simp]
theorem pauliXFinTwo_conjTranspose : pauliXFinTwoᴴ = pauliXFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Commuting witness: for the constant Hermitian generator `pauliZFinTwo`, `TauCeti.ferStep`
vanishes identically and `TauCeti.ferHamiltonian` vanishes for all `1 ≤ j`. -/
theorem ferStep_pauliZFinTwo_eq_zero (t : ℝ) :
    TauCeti.ferStep (fun _ : ℝ ↦ pauliZFinTwo) t = 0 :=
  TauCeti.ferStep_eq_zero_of_commute continuous_const (fun _ _ ↦ Commute.refl _) t

/-- Non-commuting unitary witness: for the time-dependent Hermitian path
`H(t) = pauliZFinTwo + t • pauliXFinTwo`, every Fer prefix product lies in
`Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem ferPrefixProduct_pauliXZFinTwo_mem_unitaryGroup (j : ℕ) (t : ℝ) :
    TauCeti.ferPrefixProduct (fun s : ℝ ↦ pauliZFinTwo + s • pauliXFinTwo) j t ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ferPrefixProduct_mem_unitaryGroup
    (H := fun s : ℝ ↦ pauliZFinTwo + s • pauliXFinTwo)
    (continuous_const.add (continuous_id.smul continuous_const)) (fun s ↦ ?_) j t
  rw [conjTranspose_add, conjTranspose_smul, star_trivial, pauliZFinTwo_conjTranspose,
    pauliXFinTwo_conjTranspose]

/-- Strictly upper-triangular `3 × 3` matrix with a single `1` at `(0, 1)` or `(1, 2)` depending on
`k`: `nilpotentUpperFinThree 0 = E_{01}` and `nilpotentUpperFinThree 1 = E_{12}`. -/
def nilpotentUpperFinThree (k : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if k = 0 then (if i = 0 ∧ j = 1 then 1 else 0)
    else (if i = 1 ∧ j = 2 then 1 else 0)

/-- Unfolded `Matrix.of` formula for `Matrix.nilpotentUpperFinThree`. -/
theorem nilpotentUpperFinThree_def (k : Fin 2) :
    nilpotentUpperFinThree k = Matrix.of (fun i j : Fin 3 ↦
      if k = 0 then (if i = 0 ∧ j = 1 then (1 : ℂ) else 0)
      else (if i = 1 ∧ j = 2 then 1 else 0)) := rfl

/-- Entrywise evaluation of `Matrix.nilpotentUpperFinThree`. -/
@[simp, grind =]
theorem nilpotentUpperFinThree_apply (k : Fin 2) (i j : Fin 3) :
    nilpotentUpperFinThree k i j =
      if k = 0 then (if i = 0 ∧ j = 1 then 1 else 0)
      else (if i = 1 ∧ j = 2 then 1 else 0) := rfl

private lemma nilpotentUpperFinThree_mul_table :
    nilpotentUpperFinThree 0 * nilpotentUpperFinThree 0 = 0 ∧
    nilpotentUpperFinThree 1 * nilpotentUpperFinThree 1 = 0 ∧
    nilpotentUpperFinThree 1 * nilpotentUpperFinThree 0 = 0 ∧
    nilpotentUpperFinThree 0 * (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) = 0 ∧
    nilpotentUpperFinThree 1 * (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) = 0 ∧
    (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) * nilpotentUpperFinThree 0 = 0 ∧
    (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) * nilpotentUpperFinThree 1 = 0 ∧
    (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) 0 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
  simp [Matrix.mul_apply]

/-- Non-commuting sharpness witness: for `H(t) = E_{01} + t • E_{12}` in `Matrix (Fin 3) (Fin 3) ℂ`,
`TauCeti.ferStep H 1 ≠ 0` (with `(0, 2)` entry equal to `Complex.I / 4`). -/
theorem ferStep_nilpotentUpperFinThree_ne_zero :
    TauCeti.ferStep
      (fun s : ℝ ↦ nilpotentUpperFinThree 0 + s • nilpotentUpperFinThree 1) 1 ≠ 0 := by
  let E0 := nilpotentUpperFinThree 0
  let E1 := nilpotentUpperFinThree 1
  let H : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s ↦ E0 + s • E1
  obtain ⟨h00, h11, h10, h001, h101, h010, h011, h02_val⟩ := nilpotentUpperFinThree_mul_table
  have hY : TauCeti.ferExponentOf H 1 =
      (-Complex.I) • E0 + (-(Complex.I / 2)) • E1 := by
    rw [TauCeti.ferExponentOf_def]
    have hint : (∫ s in (0 : ℝ)..1, H s) = E0 + (2⁻¹ : ℝ) • E1 :=
      TauCeti.integral_add_id_smul E0 E1
    rw [hint, smul_add, ← smul_one_smul ℂ (2⁻¹ : ℝ) E1, Complex.real_smul, mul_one, smul_smul]
    congr 2
    push_cast
    ring
  set T := TauCeti.Lie.continuousCommutator ℝ (TauCeti.ferExponentOf H 1)
  have hT1 : T (H 1) = (-(Complex.I / 2)) • (E0 * E1) := by
    dsimp only [T]
    rw [TauCeti.Lie.continuousCommutator_apply, hY]
    have hH1 : H 1 = E0 + E1 := by simp [H]
    rw [hH1]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    change (-Complex.I) • (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 0) +
        (-(Complex.I / 2)) • (nilpotentUpperFinThree 1 * nilpotentUpperFinThree 0) +
        ((-Complex.I) • (E0 * E1) +
          (-(Complex.I / 2)) • (nilpotentUpperFinThree 1 * nilpotentUpperFinThree 1)) -
        ((-Complex.I) • (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 0 +
            nilpotentUpperFinThree 1 * nilpotentUpperFinThree 0) +
          (-(Complex.I / 2)) • (E0 * E1 +
            nilpotentUpperFinThree 1 * nilpotentUpperFinThree 1)) = _
    rw [h00, h11, h10]
    simp only [smul_zero, add_zero, zero_add]
    rw [← sub_smul]
    congr 1
    ring
  have hT2 : T (T (H 1)) = 0 := by
    dsimp only [T]
    rw [TauCeti.Lie.continuousCommutator_apply, hT1, hY]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    change (-(Complex.I / 2)) • ((-Complex.I) •
          (nilpotentUpperFinThree 0 * (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1)) +
        (-(Complex.I / 2)) •
          (nilpotentUpperFinThree 1 * (nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1))) -
      ((-Complex.I) • (-(Complex.I / 2)) •
          ((nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) * nilpotentUpperFinThree 0) +
        (-(Complex.I / 2)) • (-(Complex.I / 2)) •
          ((nilpotentUpperFinThree 0 * nilpotentUpperFinThree 1) * nilpotentUpperFinThree 1)) = 0
    rw [h001, h101, h010, h011]
    simp only [smul_zero, add_zero, sub_self]
  have hT_pow : ∀ n : ℕ, (T ^ (n + 2)) (H 1) = 0 := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_succ']
      change T ((T ^ 1) (H 1)) = 0
      rw [pow_one, hT2]
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ (k + 2)) (H 1)) = 0
      rw [ih, map_zero]
  have hsum : TauCeti.ferStep H 1 = (Complex.I / 4) • (E0 * E1) := by
    rw [TauCeti.ferStep_eq_tsum H 1, tsum_eq_single 0]
    · norm_num [hT1]
      rw [← TauCeti.Lie.continuousCommutator_apply ℝ (TauCeti.ferExponentOf H 1) (H 1)]
      change -((1 / 2 : ℝ) • T (H 1)) = _
      rw [hT1, ← smul_one_smul ℂ (1 / 2 : ℝ) _, Complex.real_smul, mul_one, ← neg_smul, smul_smul]
      congr 1
      push_cast
      ring
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change ((-1 : ℝ) ^ (m + 2) / (((m + 3) * (m + 1).factorial : ℕ) : ℝ)) •
        (T ^ (m + 2)) (H 1) = 0
      rw [hT_pow m, smul_zero]
  intro hzero
  have h02 := congrFun (congrFun hzero 0) 2
  rw [hsum, Matrix.smul_apply, h02_val, smul_eq_mul, mul_one, Matrix.zero_apply] at h02
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply hI
  linear_combination 4 * h02

end Witnesses

end OperatorMatrixFer

end Matrix

end
