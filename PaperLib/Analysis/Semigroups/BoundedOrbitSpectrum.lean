module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Spectral Necessary Conditions for Bounded Orbits and Bounded Uniqueness

This module proves Daleckii--Krein's classical spectral necessary conditions for boundedness and
bounded uniqueness of linear differential equations governed by a bounded linear operator
`A : X →L[ℂ] X` on a complex Banach space `X`:

1. **First-order homogeneous equations** (`u' = A u`): if all solutions are bounded on `ℝ` (or
   all operator-exponential orbits `t ↦ NormedSpace.exp ((t : ℂ) • A) x` are bounded on `ℝ`),
   then `spectrum ℂ A` lies on the imaginary axis (`μ.re = 0`), corresponding to
   Daleckii--Krein (1974), Chapter II, §3, Theorem 3.1.
2. **Second-order homogeneous equations** (`u'' = A u`): if all solutions are bounded on `ℝ`, then
   `spectrum ℂ A` lies in the nonpositive real half-line `(-∞, 0]` (`μ.im = 0 ∧ μ.re ≤ 0`), via
   reduction to the first-order system `(u, v)' = (v, A u)` and an integral estimate bounding `u'`
   in terms of `u`, corresponding to Daleckii--Krein (1974), Chapter II, §3, Theorem 3.2.
3. **Inhomogeneous bounded uniqueness** (`u' = A u + f`): if for every bounded continuous
   `f : ℝ → X` the equation has a unique bounded differentiable solution `u : ℝ → X`
   (`ContinuousLinearMap.HasBoundedUniqueness A`), then `spectrum ℂ A` is disjoint from the
   imaginary axis `i ℝ`, corresponding to the necessity direction of Daleckii--Krein (1974),
   Chapter II, §4, Theorem 4.1.

## Main declarations

* `ContinuousLinearMap.spectrum_re_eq_zero_of_forall_norm_exp_le`
* `ContinuousLinearMap.spectrum_re_eq_zero_of_forall_bounded_exp`
* `ContinuousLinearMap.spectrum_re_eq_zero_of_forall_bounded_ode`
* `ContinuousLinearMap.spectrum_nonpos_real_of_forall_bounded_secondOrder`
* `ContinuousLinearMap.HasBoundedUniqueness`, `ContinuousLinearMap.hasBoundedUniqueness_def`,
  `ContinuousLinearMap.hasBoundedUniqueness_iff`
* `ContinuousLinearMap.notMem_spectrum_imag_of_hasBoundedUniqueness`,
  `ContinuousLinearMap.re_ne_zero_of_mem_spectrum_of_hasBoundedUniqueness`
* Concrete witnesses on `ℂ` verifying both positive and negative cases for first-order,
  second-order, and inhomogeneous bounded uniqueness equations.

## References

* A. R. Mirotin, *On the spectra of multidimensional normal discrete Hausdorff operators*,
  arXiv:2307.03271 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set

namespace ContinuousLinearMap

section BoundedOrbits

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma hasDerivAt_ofReal (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

private lemma hasDerivAt_cexp_neg_mul_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)))
      (-μ * Complex.exp (-μ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -μ * (s : ℂ)) (-μ) t := by
    simpa [mul_one] using (hasDerivAt_ofReal t).const_mul (-μ)
  exact ((Complex.hasDerivAt_exp (-μ * (t : ℂ))).scomp t h1).congr_deriv (by
    rw [smul_eq_mul, mul_comm])

private lemma hasDerivAt_cexp_mul_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
      (μ * Complex.exp (μ * (t : ℂ))) t := by
  simpa using hasDerivAt_cexp_neg_mul_ofReal (-μ) t

private lemma hasDerivAt_exp_ofReal_smul (A : X →L[ℂ] X) [CompleteSpace X] (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) t := by
  have h0 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) (t : ℂ) :=
    hasDerivAt_exp_smul_const A (t : ℂ)
  convert (h0.scomp t (hasDerivAt_ofReal t)).congr_deriv (one_smul _ _) using 1; rfl

private lemma commute_self_exp_ofReal_smul (A : X →L[ℂ] X) (t : ℝ) :
    Commute A (NormedSpace.exp ((t : ℂ) • A)) :=
  ((Commute.refl A).smul_right (t : ℂ)).exp_right

private lemma hasDerivAt_cexp_neg_smul_exp (A : X →L[ℂ] X) [CompleteSpace X]
    (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) • NormedSpace.exp ((s : ℂ) • A))
      (-(Complex.exp (-μ * (t : ℂ)) • ((μ • (1 : X →L[ℂ] X) - A) *
        NormedSpace.exp ((t : ℂ) • A)))) t := by
  have hf := hasDerivAt_cexp_neg_mul_ofReal μ t
  have hg := hasDerivAt_exp_ofReal_smul A t
  refine (hf.smul hg).congr_deriv ?_
  have hcomm := (commute_self_exp_ofReal_smul A t).eq
  have hterm : (-μ * Complex.exp (-μ * (t : ℂ))) • NormedSpace.exp ((t : ℂ) • A) =
      -(Complex.exp (-μ * (t : ℂ)) •
        ((μ • (1 : X →L[ℂ] X)) * NormedSpace.exp ((t : ℂ) • A))) := by
    rw [smul_mul_assoc, one_mul, smul_smul, ← neg_smul]
    congr 1
    ring
  rw [hterm, ← hcomm, sub_mul, smul_sub, neg_sub, sub_eq_add_neg, add_comm]

variable [CompleteSpace X]

private lemma notMem_spectrum_of_re_pos_of_exp_bounded {A : X →L[ℂ] X} {M : ℝ}
    (hM : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ M) {μ : ℂ} (hμ : 0 < μ.re) :
    μ ∉ spectrum ℂ A := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  obtain ⟨T, hTpos, hTlt⟩ : ∃ T : ℝ, 0 < T ∧ Real.exp (-μ.re * T) * M < 1 := by
    have hlim : Tendsto (fun T : ℝ ↦ Real.exp (-μ.re * T) * M) atTop (nhds 0) := by
      have h_neg : Tendsto (fun T : ℝ ↦ -(μ.re * T)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hμ)
      have hlim' : Tendsto (fun T : ℝ ↦ Real.exp (-(μ.re * T)) * M) atTop (nhds (0 * M)) :=
        (Real.tendsto_exp_atBot.comp h_neg).mul_const M
      simpa only [zero_mul, neg_mul] using hlim'
    exact ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  let B : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - A
  let φ : ℝ → (X →L[ℂ] X) :=
    fun t ↦ Complex.exp (-μ * (t : ℂ)) • NormedSpace.exp ((t : ℂ) • A)
  let I : X →L[ℂ] X := ∫ t in (0 : ℝ)..T, φ t
  have hcont : Continuous φ :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      ((differentiable_exp_smul_const ℂ A).continuous.comp Complex.continuous_ofReal)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt φ (-(φ t * B)) t := fun t _ ↦ by
    refine (hasDerivAt_cexp_neg_smul_exp A μ t).congr_deriv ?_
    have hcomm1 : Commute B (NormedSpace.exp ((t : ℂ) • A)) :=
      ((Commute.one_left _).smul_left μ).sub_left (commute_self_exp_ofReal_smul A t)
    dsimp only [φ, B]
    rw [smul_mul_assoc, hcomm1.eq, ← smul_mul_assoc]
  have hint_deriv : IntervalIntegrable (fun t ↦ -(φ t * B)) volume 0 T :=
    (hcont.mul continuous_const).neg.intervalIntegrable 0 T
  have hftc : (∫ t in (0 : ℝ)..T, -(φ t * B)) = φ T - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  have hint : IntervalIntegrable φ volume 0 T := hcont.intervalIntegrable 0 T
  let mulR : (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) :=
    ((ContinuousLinearMap.mul ℝ (X →L[ℂ] X)).flip B)
  let mulL : (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) :=
    ContinuousLinearMap.mul ℝ (X →L[ℂ] X) B
  have hmul_right : I * B = (1 : X →L[ℂ] X) - φ T := by
    have h1 : (∫ t in (0 : ℝ)..T, -(φ t * B)) = -(I * B) := by
      rw [intervalIntegral.integral_neg]
      congr 1
      exact mulR.intervalIntegral_comp_comm hint
    rw [h1] at hftc
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [hφ0] at hftc
    rw [← neg_neg (I * B), hftc]
    abel
  have hnorm_φT : ‖(1 : X →L[ℂ] X) - I * B‖ < 1 := by
    have heq : (1 : X →L[ℂ] X) - I * B = φ T := by rw [hmul_right]; abel
    rw [heq]
    calc ‖φ T‖ = ‖Complex.exp (-μ * (T : ℂ))‖ * ‖NormedSpace.exp ((T : ℂ) • A)‖ := norm_smul _ _
      _ = Real.exp ((-μ * (T : ℂ)).re) * ‖NormedSpace.exp ((T : ℂ) • A)‖ := by
          rw [Complex.norm_exp]
      _ = Real.exp (-μ.re * T) * ‖NormedSpace.exp ((T : ℂ) • A)‖ := by simp
      _ ≤ Real.exp (-μ.re * T) * M :=
          mul_le_mul_of_nonneg_left (hM T hTpos.le) (Real.exp_nonneg _)
      _ < 1 := hTlt
  have hu_prod : IsUnit (I * B) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm_φT
  have hcomm_I : Commute I B := by
    have hcomm_pt : ∀ t : ℝ, Commute (φ t) B := fun t ↦
      (((Commute.one_right _).smul_right μ).sub_right
        (commute_self_exp_ofReal_smul A t).symm).smul_left _
    dsimp only [Commute, SemiconjBy, I]
    have hL : B * (∫ t in (0 : ℝ)..T, φ t) = ∫ t in (0 : ℝ)..T, B * φ t :=
      (mulL.intervalIntegral_comp_comm hint).symm
    have hR : (∫ t in (0 : ℝ)..T, φ t) * B = ∫ t in (0 : ℝ)..T, φ t * B :=
      (mulR.intervalIntegral_comp_comm hint).symm
    rw [hR, hL]
    exact intervalIntegral.integral_congr fun t _ ↦ (hcomm_pt t).eq
  have hu_sub : IsUnit B := (hcomm_I.isUnit_mul_iff.mp hu_prod).2
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact fun h ↦ h hu_sub

/-- **Daleckii--Krein (II.3, Theorem 3.1, uniform exponential form)**: if `‖exp (t • A)‖` is
uniformly bounded for all `t ∈ ℝ`, then `spectrum ℂ A` is contained in the imaginary axis. -/
theorem spectrum_re_eq_zero_of_forall_norm_exp_le {A : X →L[ℂ] X} {M : ℝ}
    (hM : ∀ t : ℝ, ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ M) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    μ.re = 0 := by
  rcases lt_trichotomy μ.re 0 with hneg | hzero | hpos
  · have hM_neg : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • (-A))‖ ≤ M := fun t _ ↦ by
      simpa only [smul_neg, ← neg_smul, ← Complex.ofReal_neg] using hM (-t)
    have hnot := notMem_spectrum_of_re_pos_of_exp_bounded hM_neg (μ := -μ) (by simpa using hneg)
    exfalso
    apply hnot
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add]
    have hneg_unit : -(μ • (1 : X →L[ℂ] X)) + A = -(μ • (1 : X →L[ℂ] X) - A) := by abel
    rw [hneg_unit, IsUnit.neg_iff, ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
    exact hμ
  · exact hzero
  · exact False.elim (notMem_spectrum_of_re_pos_of_exp_bounded (fun t _ ↦ hM t) hpos hμ)

/-- **Daleckii--Krein (II.3, Theorem 3.1, Banach--Steinhaus form)**: if every exponential orbit
`t ↦ exp (t • A) x` is bounded on `ℝ`, then `spectrum ℂ A` is contained in the imaginary axis. -/
theorem spectrum_re_eq_zero_of_forall_bounded_exp {A : X →L[ℂ] X}
    (hb : ∀ x : X, ∃ C : ℝ, ∀ t : ℝ, ‖NormedSpace.exp ((t : ℂ) • A) x‖ ≤ C)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : μ.re = 0 := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A)) fun x ↦ by
    obtain ⟨C, hC⟩ := hb x
    exact ⟨C, fun t ↦ hC t⟩
  exact spectrum_re_eq_zero_of_forall_norm_exp_le hM hμ

/-- **Daleckii--Krein (II.3, Theorem 3.1, ODE form)**: if every differentiable solution
`u : ℝ → X` of `u' = A u` on `ℝ` is bounded on `ℝ`, then `spectrum ℂ A` is contained in the
imaginary axis `i ℝ`. -/
theorem spectrum_re_eq_zero_of_forall_bounded_ode {A : X →L[ℂ] X}
    (hb : ∀ u : ℝ → X, Differentiable ℝ u → (∀ t : ℝ, deriv u t = A (u t)) →
      ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : μ.re = 0 := by
  refine spectrum_re_eq_zero_of_forall_bounded_exp (fun x ↦ ?_) hμ
  let u : ℝ → X := fun t ↦ NormedSpace.exp ((t : ℂ) • A) x
  have hderiv : ∀ t : ℝ, HasDerivAt u (A (u t)) t := fun t ↦ by
    let ev : (X →L[ℂ] X) →L[ℝ] X := (ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ
    have hd := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_ofReal_smul A t)
    refine hd.congr_deriv ?_
    have hcomm := (commute_self_exp_ofReal_smul A t).eq
    change (NormedSpace.exp ((t : ℂ) • A) * A) x = A (u t)
    rw [← hcomm, mul_apply_eq_comp]
  exact hb u (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv)

private lemma secondOrder_bounded_deriv_of_bounded {A : X →L[ℂ] X}
    {u : ℝ → X} (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (heq : ∀ t : ℝ, deriv (deriv u) t = A (u t)) {C : ℝ} (hC : ∀ t : ℝ, ‖u t‖ ≤ C) :
    ∃ C' : ℝ, ∀ t : ℝ, ‖deriv u t‖ ≤ C' := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨2 * C + ‖A‖ * C, fun t ↦ ?_⟩
  have hdiff_s (s : ℝ) : ‖deriv u (t + s) - deriv u t‖ ≤ |s| * (‖A‖ * C) := by
    have hderiv_v : ∀ v : ℝ, HasDerivAt (deriv u) (A (u v)) v := fun v ↦
      (hu2 v).hasDerivAt.congr_deriv (heq v)
    have hcont : Continuous (fun v : ℝ ↦ A (u v)) := A.continuous.comp hu1.continuous
    have hftc : deriv u (t + s) - deriv u t = ∫ v in t..(t + s), A (u v) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv_v v)
        (hcont.intervalIntegrable t (t + s))).symm
    rw [hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + s)
      (f := fun v ↦ A (u v)) (C := ‖A‖ * C) fun v _ ↦
        (A.le_opNorm (u v)).trans (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg A))
    simpa [sub_eq_add_neg, mul_comm] using hnorm
  have hftc_u : u (t + 1) - u t = ∫ s in (0 : ℝ)..1, deriv u (t + s) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ u (t + r)) (deriv u (t + s)) s := fun s ↦ by
      have hadd : HasDerivAt (fun r : ℝ ↦ t + r) 1 s := (hasDerivAt_id s).const_add t
      exact ((hu1 (t + s)).hasDerivAt.scomp s hadd).congr_deriv (one_smul _ _)
    have hcont : Continuous (fun s : ℝ ↦ deriv u (t + s)) :=
      hu2.continuous.comp (continuous_const.add continuous_id)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hcont.intervalIntegrable 0 1)).symm
  have hconst_int : deriv u t = ∫ _ in (0 : ℝ)..1, deriv u t := by simp
  have hsub : (u (t + 1) - u t) - deriv u t =
      ∫ s in (0 : ℝ)..1, (deriv u (t + s) - deriv u t) := by
    have hcont1 : Continuous (fun s : ℝ ↦ deriv u (t + s)) :=
      hu2.continuous.comp (continuous_const.add continuous_id)
    rw [hftc_u]
    nth_rw 1 [hconst_int]
    exact (intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)).symm
  have hbound_sub : ‖(u (t + 1) - u t) - deriv u t‖ ≤ ‖A‖ * C := by
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ deriv u (t + s) - deriv u t) (C := ‖A‖ * C) fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        calc ‖deriv u (t + s) - deriv u t‖ ≤ |s| * (‖A‖ * C) := hdiff_s s
          _ ≤ 1 * (‖A‖ * C) := mul_le_mul_of_nonneg_right hs_abs (by positivity)
          _ = ‖A‖ * C := one_mul _
    simpa using hnorm
  have htri : ‖deriv u t‖ ≤ ‖u (t + 1) - u t‖ + ‖(u (t + 1) - u t) - deriv u t‖ := by
    have hrew : deriv u t = (u (t + 1) - u t) - ((u (t + 1) - u t) - deriv u t) := by abel
    conv_lhs => rw [hrew]
    exact norm_sub_le _ _
  have hu_diff : ‖u (t + 1) - u t‖ ≤ 2 * C := by
    calc ‖u (t + 1) - u t‖ ≤ ‖u (t + 1)‖ + ‖u t‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC (t + 1)) (hC t)
      _ = 2 * C := by ring
  linarith

private noncomputable def companionOp (A : X →L[ℂ] X) : X × X →L[ℂ] X × X :=
  (ContinuousLinearMap.snd ℂ X X).prod (A.comp (ContinuousLinearMap.fst ℂ X X))

omit [CompleteSpace X] in
private lemma companionOp_apply (A : X →L[ℂ] X) (p : X × X) :
    companionOp A p = (p.2, A p.1) := rfl

omit [CompleteSpace X] in
private lemma mem_spectrum_companionOp_of_sq_mem {A : X →L[ℂ] X} {ω μ : ℂ}
    (hω : ω ^ 2 = μ) (hμ : μ ∈ spectrum ℂ A) :
    ω ∈ spectrum ℂ (companionOp A) := by
  by_contra hnot
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hnot
  obtain ⟨R, hR⟩ := hnot
  let Q : X →L[ℂ] X :=
    (ContinuousLinearMap.fst ℂ X X).comp (R.inv.comp (ContinuousLinearMap.inr ℂ X X))
  have hR_left : ∀ p : X × X, R.inv ((ω • (1 : X × X →L[ℂ] X × X) - companionOp A) p) = p :=
    fun p ↦ by
      have := congrArg (fun T : X × X →L[ℂ] X × X ↦ T p) (hR ▸ R.inv_mul)
      simpa [ContinuousLinearMap.mul_apply'] using this
  have hR_right : ∀ p : X × X, (ω • (1 : X × X →L[ℂ] X × X) - companionOp A) (R.inv p) = p :=
    fun p ↦ by
      have := congrArg (fun T : X × X →L[ℂ] X × X ↦ T p) (hR ▸ R.mul_inv)
      simpa [ContinuousLinearMap.mul_apply'] using this
  have h_right : ∀ y : X, (μ • (1 : X →L[ℂ] X) - A) (Q y) = y := fun y ↦ by
    have h1 := hR_right (0, y)
    have hfst : ω • (R.inv (0, y)).1 - (R.inv (0, y)).2 = 0 := by
      simpa [companionOp_apply] using congrArg Prod.fst h1
    have hsnd : ω • (R.inv (0, y)).2 - A (R.inv (0, y)).1 = y := by
      simpa [companionOp_apply] using congrArg Prod.snd h1
    have h2 : (R.inv (0, y)).2 = ω • (R.inv (0, y)).1 := sub_eq_zero.mp hfst |>.symm
    change μ • (R.inv (0, y)).1 - A (R.inv (0, y)).1 = y
    rw [← hω, sq, mul_smul, ← h2]
    exact hsnd
  have h_left : ∀ x : X, Q ((μ • (1 : X →L[ℂ] X) - A) x) = x := fun x ↦ by
    have hp : (ω • (1 : X × X →L[ℂ] X × X) - companionOp A) (x, ω • x) =
        (0, (μ • (1 : X →L[ℂ] X) - A) x) := by
      apply Prod.ext
      · simp [companionOp_apply]
      · simp [companionOp_apply, ← hω, sq, mul_smul]
    have h1 := hR_left (x, ω • x)
    rw [hp] at h1
    exact congrArg Prod.fst h1
  have hu : IsUnit (μ • (1 : X →L[ℂ] X) - A) :=
    ⟨⟨μ • (1 : X →L[ℂ] X) - A, Q, ContinuousLinearMap.ext h_right,
      ContinuousLinearMap.ext h_left⟩, rfl⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ hu

/-- **Daleckii--Krein (II.3, Theorem 3.2)**: if every twice-differentiable solution `u : ℝ → X`
of the second-order equation `u'' = A u` on `ℝ` is bounded on `ℝ`, then `spectrum ℂ A` is
contained in the nonpositive real half-line `(-∞, 0]`. -/
theorem spectrum_nonpos_real_of_forall_bounded_secondOrder {A : X →L[ℂ] X}
    (hb : ∀ u : ℝ → X, Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ t : ℝ, deriv (deriv u) t = A (u t)) → ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : μ.im = 0 ∧ μ.re ≤ 0 := by
  have h_comp_spec : ∀ ω ∈ spectrum ℂ (companionOp A), ω.re = 0 := by
    intro ω hω
    refine spectrum_re_eq_zero_of_forall_bounded_ode (A := companionOp A) (fun w hw heq ↦ ?_) hω
    let u : ℝ → X := fun t ↦ (w t).1
    let v : ℝ → X := fun t ↦ (w t).2
    have hu1 : Differentiable ℝ u := (ContinuousLinearMap.fst ℝ X X).differentiable.comp hw
    have hv1 : Differentiable ℝ v := (ContinuousLinearMap.snd ℝ X X).differentiable.comp hw
    have hdu : ∀ t : ℝ, deriv u t = v t := fun t ↦ by
      have hd :=
        ((ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hw t).hasDerivAt).deriv
      change deriv u t = (deriv w t).1 at hd
      rw [hd, heq t]
      rfl
    have hdu_fun : deriv u = v := funext hdu
    have hu2 : Differentiable ℝ (deriv u) := by
      rw [hdu_fun]
      exact hv1
    have hd2u : ∀ t : ℝ, deriv (deriv u) t = A (u t) := fun t ↦ by
      have hd :=
        ((ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hw t).hasDerivAt).deriv
      change deriv v t = (deriv w t).2 at hd
      rw [hdu_fun, hd, heq t]
      rfl
    obtain ⟨C, hC⟩ := hb u hu1 hu2 hd2u
    obtain ⟨C', hC'⟩ := secondOrder_bounded_deriv_of_bounded hu1 hu2 hd2u hC
    refine ⟨max C C', fun t ↦ ?_⟩
    rw [Prod.norm_def]
    have hvt : ‖v t‖ ≤ C' := by
      rw [← hdu t]
      exact hC' t
    exact max_le_max (hC t) hvt
  obtain ⟨ω, hω⟩ := Complex.isSquare μ
  have hω_sq : ω ^ 2 = μ := by rw [sq, hω]
  have hω_re : ω.re = 0 := h_comp_spec ω (mem_spectrum_companionOp_of_sq_mem hω_sq hμ)
  have hμ_eq : μ = -((ω.im ^ 2 : ℝ) : ℂ) := by
    have hω_eq : ω = (ω.im : ℂ) * Complex.I := Complex.ext (by simp [hω_re]) (by simp)
    calc μ = ω ^ 2 := hω_sq.symm
      _ = ((ω.im : ℂ) * Complex.I) ^ 2 := by conv_lhs => rw [hω_eq]
      _ = -((ω.im ^ 2 : ℝ) : ℂ) := by rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hμ_eq]
  refine ⟨by simp only [Complex.neg_im, Complex.ofReal_im, neg_zero], ?_⟩
  simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
  exact sq_nonneg _

end BoundedOrbits

section BoundedUniqueness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Bounded uniqueness property (Daleckii--Krein, II.4)**: a bounded linear operator
`A : X →L[ℂ] X` enjoys the bounded uniqueness property if for every bounded continuous forcing
`f : ℝ → X`, the inhomogeneous differential equation `u'(t) = A (u t) + f(t)` admits a unique
bounded differentiable solution `u : ℝ → X` on `ℝ`. -/
@[expose]
def HasBoundedUniqueness (A : X →L[ℂ] X) : Prop :=
  ∀ f : ℝ → X, Continuous f → (∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M) →
    ∃! u : ℝ → X, Differentiable ℝ u ∧ (∀ t : ℝ, deriv u t = A (u t) + f t) ∧
      ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C

/-- Definitional unfolding of `ContinuousLinearMap.HasBoundedUniqueness`. -/
theorem hasBoundedUniqueness_def (A : X →L[ℂ] X) :
    A.HasBoundedUniqueness =
      (∀ f : ℝ → X, Continuous f → (∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M) →
        ∃! u : ℝ → X, Differentiable ℝ u ∧ (∀ t : ℝ, deriv u t = A (u t) + f t) ∧
          ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) :=
  rfl

/-- Characterization of `ContinuousLinearMap.HasBoundedUniqueness`. -/
@[simp, grind =]
theorem hasBoundedUniqueness_iff (A : X →L[ℂ] X) :
    A.HasBoundedUniqueness ↔
      ∀ f : ℝ → X, Continuous f → (∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M) →
        ∃! u : ℝ → X, Differentiable ℝ u ∧ (∀ t : ℝ, deriv u t = A (u t) + f t) ∧
          ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C :=
  Iff.rfl

private lemma norm_cexp_ofReal_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma hasDerivAt_cexp_mul_I_smul (ω : ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (((ω : ℂ) * Complex.I) * (s : ℂ)) • x)
      (((ω : ℂ) * Complex.I) • (Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) • x)) t := by
  have hd := (hasDerivAt_cexp_mul_ofReal ((ω : ℂ) * Complex.I) t).smul_const x
  refine hd.congr_deriv ?_
  rw [smul_smul]

/-- **Daleckii--Krein (II.4, Theorem 4.1, necessity)**: if `A : X →L[ℂ] X` on a complex Banach
space `X` has the bounded uniqueness property, then `spectrum ℂ A` is disjoint from `i ℝ`. -/
theorem notMem_spectrum_imag_of_hasBoundedUniqueness [CompleteSpace X] {A : X →L[ℂ] X}
    (hA : A.HasBoundedUniqueness) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∉ spectrum ℂ A := by
  let μ : ℂ := (ω : ℂ) * Complex.I
  let T : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - A
  have h_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hAx : A x = μ • x := (sub_eq_zero.mp hx).symm
    let u₀ : ℝ → X := fun t ↦ Complex.exp (μ * (t : ℂ)) • x
    have h0 : Differentiable ℝ (0 : ℝ → X) ∧ (∀ t : ℝ, deriv (0 : ℝ → X) t = A 0 + 0) ∧
        ∃ C : ℝ, ∀ t : ℝ, ‖(0 : ℝ → X) t‖ ≤ C :=
      ⟨differentiable_const 0, fun t ↦ by simp, ⟨0, fun t ↦ by simp⟩⟩
    have hu₀ : Differentiable ℝ u₀ ∧ (∀ t : ℝ, deriv u₀ t = A (u₀ t) + 0) ∧
        ∃ C : ℝ, ∀ t : ℝ, ‖u₀ t‖ ≤ C := by
      have hd : ∀ t : ℝ, HasDerivAt u₀ (μ • u₀ t) t := fun t ↦ hasDerivAt_cexp_mul_I_smul ω x t
      refine ⟨fun t ↦ (hd t).differentiableAt, fun t ↦ ?_, ⟨‖x‖, fun t ↦ ?_⟩⟩
      · rw [(hd t).deriv, add_zero]
        dsimp only [u₀]
        rw [map_smul, hAx, smul_comm]
      · dsimp only [u₀]
        rw [norm_smul, show μ * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
            simp only [μ, Complex.ofReal_mul]; ring,
          norm_cexp_ofReal_mul_I, one_mul]
    obtain ⟨_, _, huniq⟩ := hA 0 continuous_zero ⟨0, fun t ↦ by simp⟩
    have heq : u₀ = 0 := (huniq u₀ hu₀).trans (huniq 0 h0).symm
    simpa [u₀] using congrFun heq 0
  have h_surj : Function.Surjective T := by
    intro y
    let f : ℝ → X := fun t ↦ -(Complex.exp (μ * (t : ℂ)) • y)
    have hf_cont : Continuous f :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        continuous_const).neg
    have hf_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M := ⟨‖y‖, fun t ↦ by
      dsimp only [f]
      rw [norm_neg, norm_smul, show μ * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
          simp only [μ, Complex.ofReal_mul]; ring,
        norm_cexp_ofReal_mul_I, one_mul]⟩
    obtain ⟨u, ⟨hu_diff, hu_ode, ⟨C, hu_bdd⟩⟩, hu_uniq⟩ := hA f hf_cont hf_bdd
    have hshift : ∀ s t : ℝ, Complex.exp (-μ * (s : ℂ)) • u (t + s) = u t := fun s ↦ by
      let v : ℝ → X := fun t ↦ Complex.exp (-μ * (s : ℂ)) • u (t + s)
      have hv_diff : Differentiable ℝ v :=
        (hu_diff.comp (differentiable_id.add_const s)).const_smul _
      have hv_ode : ∀ t : ℝ, deriv v t = A (v t) + f t := fun t ↦ by
        have hadd : HasDerivAt (fun r : ℝ ↦ r + s) 1 t := (hasDerivAt_id t).add_const s
        have hcomp : HasDerivAt (fun r : ℝ ↦ u (r + s)) (deriv u (t + s)) t :=
          ((hu_diff (t + s)).hasDerivAt.scomp t hadd).congr_deriv (one_smul _ _)
        have hconst_smul : HasDerivAt v (Complex.exp (-μ * (s : ℂ)) • deriv u (t + s)) t :=
          hcomp.const_smul (Complex.exp (-μ * (s : ℂ)))
        rw [hconst_smul.deriv, hu_ode (t + s), smul_add, map_smul]
        congr 1
        dsimp only [f]
        rw [smul_neg, neg_inj, smul_smul, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hv_bdd : ∃ C' : ℝ, ∀ t : ℝ, ‖v t‖ ≤ C' := ⟨C, fun t ↦ by
        dsimp only [v]
        rw [norm_smul, show -μ * (s : ℂ) = ((-ω * s : ℝ) : ℂ) * Complex.I by
            simp only [μ, Complex.ofReal_mul, Complex.ofReal_neg]; ring,
          norm_cexp_ofReal_mul_I, one_mul]
        exact hu_bdd (t + s)⟩
      exact congrFun (hu_uniq v ⟨hv_diff, hv_ode, hv_bdd⟩)
    have hu_formula : ∀ s : ℝ, u s = Complex.exp (μ * (s : ℂ)) • u 0 := fun s ↦ by
      have h0 := hshift s 0
      rw [zero_add] at h0
      calc u s = (Complex.exp (μ * (s : ℂ)) * Complex.exp (-μ * (s : ℂ))) • u s := by
            rw [← Complex.exp_add]; simp
        _ = Complex.exp (μ * (s : ℂ)) • (Complex.exp (-μ * (s : ℂ)) • u s) :=
            (smul_smul _ _ _).symm
        _ = Complex.exp (μ * (s : ℂ)) • u 0 := by rw [h0]
    have hderiv0 : deriv u 0 = μ • u 0 := by
      have h_eq : u = fun s : ℝ ↦ Complex.exp (((ω : ℂ) * Complex.I) * (s : ℂ)) • u 0 :=
        funext hu_formula
      rw [h_eq]
      exact (hasDerivAt_cexp_mul_I_smul ω (u 0) 0).deriv
    have hode0 : deriv u 0 = A (u 0) - y := by
      simpa [f, sub_eq_add_neg] using hu_ode 0
    refine ⟨-u 0, ?_⟩
    have heq : μ • u 0 = A (u 0) - y := hderiv0.symm.trans hode0
    change μ • (-u 0) - A (-u 0) = y
    rw [smul_neg, map_neg, heq]
    abel
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact fun h ↦ h (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨h_inj, h_surj⟩)

/-- Equivalent real-part form of `notMem_spectrum_imag_of_hasBoundedUniqueness`: under
`HasBoundedUniqueness A`, every `μ ∈ spectrum ℂ A` satisfies `μ.re ≠ 0`. -/
theorem re_ne_zero_of_mem_spectrum_of_hasBoundedUniqueness [CompleteSpace X] {A : X →L[ℂ] X}
    (hA : A.HasBoundedUniqueness) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : μ.re ≠ 0 := by
  intro hre
  have h_eq : μ = (μ.im : ℂ) * Complex.I := Complex.ext (by simpa using hre) (by simp)
  exact notMem_spectrum_imag_of_hasBoundedUniqueness hA μ.im (h_eq ▸ hμ)

end BoundedUniqueness

section Witnesses

/-- Negative witness on `ℂ`: `i • 1` has `i ∈ spectrum ℂ (i • 1)`, so it fails
`HasBoundedUniqueness`. -/
theorem not_hasBoundedUniqueness_I_smul_one :
    ¬ HasBoundedUniqueness (Complex.I • (1 : ℂ →L[ℂ] ℂ)) := by
  intro h
  have hmem : Complex.I ∈ spectrum ℂ (Complex.I • (1 : ℂ →L[ℂ] ℂ)) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_self]
    exact not_isUnit_zero
  exact notMem_spectrum_imag_of_hasBoundedUniqueness h 1 (by simpa using hmem)

/-- Positive witness on `ℂ`: `-1` has the bounded uniqueness property, since for any bounded
continuous `f : ℝ → ℂ` the unique bounded solution to `u' = -u + f` is
`u(t) = e^{-t} (∫_{-∞}^0 e^s f(s) ds + ∫_0^t e^s f(s) ds)`. -/
theorem hasBoundedUniqueness_neg_one :
    HasBoundedUniqueness (-(1 : ℂ →L[ℂ] ℂ)) := by
  intro f hf_cont ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  let g : ℝ → ℂ := fun s ↦ (Real.exp s : ℂ) * f s
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).mul hf_cont
  have hg_Iic : ∀ t : ℝ, IntegrableOn g (Set.Iic t) := fun t ↦ by
    refine ((integrableOn_exp_Iic t).const_mul M).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
    calc Real.exp s * ‖f s‖ ≤ Real.exp s * M :=
          mul_le_mul_of_nonneg_left (hM s) (Real.exp_pos s).le
      _ = M * Real.exp s := mul_comm _ _
  let c₀ : ℂ := ∫ s in Set.Iic (0 : ℝ), g s
  let u : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (c₀ + ∫ s in (0 : ℝ)..t, g s)
  have hu_eq_Iic : ∀ t : ℝ, c₀ + ∫ s in (0 : ℝ)..t, g s = ∫ s in Set.Iic t, g s := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht]
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 t) := Set.Iic_disjoint_Ioc le_rfl
      have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 t = Set.Iic t := Set.Iic_union_Ioc_eq_Iic ht
      rw [← setIntegral_union hdisj measurableSet_Ioc (hg_Iic 0) (hg_Iic t |>.mono_set
        (Set.Ioc_subset_Iic_self)), hunion]
    · rw [intervalIntegral.integral_of_ge ht]
      have hdisj : Disjoint (Set.Iic t) (Set.Ioc t 0) := Set.Iic_disjoint_Ioc le_rfl
      have hunion : Set.Iic t ∪ Set.Ioc t 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic ht
      have hsplit : c₀ = (∫ s in Set.Iic t, g s) + ∫ s in Set.Ioc t 0, g s := by
        dsimp only [c₀]
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc (hg_Iic t)
          ((hg_Iic 0).mono_set (Set.Ioc_subset_Iic_self))]
      rw [hsplit, add_neg_cancel_right]
  have hu_hasDeriv : ∀ t : ℝ, HasDerivAt u (-u t + f t) t := fun t ↦ by
    have h_exp_neg : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
      have hd := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa using hd.ofReal_comp
    have h_int : HasDerivAt (fun x : ℝ ↦ c₀ + ∫ s in (0 : ℝ)..x, g s) (g t) t := by
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter volume (nhds t))
        hg_cont.continuousAt
      simpa using hint.const_add c₀
    refine (h_exp_neg.mul h_int).congr_deriv ?_
    have hexp_cancel : (Real.exp (-t) : ℂ) * (Real.exp t : ℂ) = 1 := by
      norm_cast
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [u, g]
    calc -(Real.exp (-t) : ℂ) * (c₀ + ∫ s in (0 : ℝ)..t, (Real.exp s : ℂ) * f s) +
          (Real.exp (-t) : ℂ) * ((Real.exp t : ℂ) * f t)
        = -((Real.exp (-t) : ℂ) * (c₀ + ∫ s in (0 : ℝ)..t, (Real.exp s : ℂ) * f s)) +
          ((Real.exp (-t) : ℂ) * (Real.exp t : ℂ)) * f t := by ring
      _ = -((Real.exp (-t) : ℂ) * (c₀ + ∫ s in (0 : ℝ)..t, (Real.exp s : ℂ) * f s)) + f t := by
          rw [hexp_cancel, one_mul]
  have hu_bdd : ∀ t : ℝ, ‖u t‖ ≤ M := fun t ↦ by
    have hnorm_Iic : ‖∫ s in Set.Iic t, g s‖ ≤ M * Real.exp t := by
      calc ‖∫ s in Set.Iic t, g s‖ ≤ ∫ s in Set.Iic t, ‖g s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic t, M * Real.exp s := by
            refine setIntegral_mono_on ((hg_Iic t).norm) ((integrableOn_exp_Iic t).const_mul M)
              measurableSet_Iic fun s _ ↦ ?_
            dsimp only [g]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
            exact mul_le_mul_of_nonneg_left (hM s) (Real.exp_pos s).le |>.trans_eq (mul_comm _ _)
        _ = M * Real.exp t := by rw [integral_const_mul, integral_exp_Iic]
    dsimp only [u]
    rw [hu_eq_Iic, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    calc Real.exp (-t) * ‖∫ s in Set.Iic t, g s‖
        ≤ Real.exp (-t) * (M * Real.exp t) :=
          mul_le_mul_of_nonneg_left hnorm_Iic (Real.exp_pos (-t)).le
      _ = M * (Real.exp (-t) * Real.exp t) := by ring
      _ = M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_hasDeriv t).differentiableAt
  refine ⟨u, ⟨hu_diff, fun t ↦ ?_, ⟨M, hu_bdd⟩⟩, ?_⟩
  · simpa [neg_smul] using (hu_hasDeriv t).deriv
  · intro v ⟨hv_diff, hv_ode, ⟨C, hv_bdd⟩⟩
    ext t
    let w : ℝ → ℂ := fun s ↦ (Real.exp s : ℂ) * (v s - u s)
    have hw_deriv : ∀ s : ℝ, deriv w s = 0 := fun s ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ (Real.exp r : ℂ)) (Real.exp s : ℂ) s :=
        (Real.hasDerivAt_exp s).ofReal_comp
      have hsub : HasDerivAt (fun r : ℝ ↦ v r - u r) (-(v s - u s)) s := by
        have h1 := (hv_diff s).hasDerivAt.sub (hu_hasDeriv s)
        refine h1.congr_deriv ?_
        rw [hv_ode s]
        simp only [neg_apply, one_apply_eq_self]
        ring
      have hd := hexp.mul hsub
      exact hd.deriv.trans (by ring)
    have hw_diff : Differentiable ℝ w :=
      ((Complex.ofRealCLM.differentiable.comp Real.differentiable_exp).mul
        (hv_diff.sub hu_diff))
    have hw_const : ∀ s : ℝ, w s = w t := fun s ↦ is_const_of_deriv_eq_zero hw_diff hw_deriv s t
    have hwt_zero : w t = 0 := by
      have hlim : Tendsto (fun s : ℝ ↦ Real.exp s * (C + M)) atBot (nhds 0) := by
        simpa [zero_mul] using Real.tendsto_exp_atBot.mul_const (C + M)
      refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun s ↦ ?_)
      rw [← hw_const s]
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hv_bdd s) (hu_bdd s)))
        (Real.exp_pos s).le
    have hdiff_zero : v t - u t = 0 := (mul_eq_zero.mp hwt_zero).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))
    exact sub_eq_zero.mp hdiff_zero

/-- Positive first-order ODE witness on `ℂ`: every differentiable solution of `u' = i u` on `ℝ`
is bounded (matching `spectrum ℂ (i • 1) = {i} ⊆ i ℝ`). -/
theorem forall_bounded_ode_I_smul_one :
    ∀ u : ℝ → ℂ, Differentiable ℝ u →
      (∀ t : ℝ, deriv u t = (Complex.I • (1 : ℂ →L[ℂ] ℂ)) (u t)) →
      ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C := by
  intro u hu heq
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) * u t
  have hw_deriv : ∀ t : ℝ, deriv w t = 0 := fun t ↦ by
    have h1 := hasDerivAt_cexp_neg_mul_ofReal Complex.I t
    have h2 := (hu t).hasDerivAt
    have hd := h1.mul h2
    refine hd.deriv.trans ?_
    rw [heq t]
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
    ring
  have hw_diff : Differentiable ℝ w :=
    Differentiable.mul (fun t ↦ (hasDerivAt_cexp_neg_mul_ofReal Complex.I t).differentiableAt) hu
  have hw_const : ∀ t : ℝ, w t = w 0 := fun t ↦
    is_const_of_deriv_eq_zero hw_diff hw_deriv t 0
  refine ⟨‖u 0‖, fun t ↦ ?_⟩
  have h1 := congrArg norm (hw_const t)
  simp only [w, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, norm_mul] at h1
  have hnorm_e : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
    have heq' : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_neg]
      ring
    rw [heq', norm_cexp_ofReal_mul_I]
  rw [hnorm_e, one_mul] at h1
  exact h1.le

/-- Negative first-order ODE witness on `ℂ`: `u(t) = e^t` solves `u' = u` and is unbounded on `ℝ`
(matching `1 ∈ spectrum ℂ 1` with `1.re ≠ 0`). -/
theorem not_forall_bounded_ode_one :
    ¬ (∀ u : ℝ → ℂ, Differentiable ℝ u →
      (∀ t : ℝ, deriv u t = (1 : ℂ →L[ℂ] ℂ) (u t)) →
      ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) := by
  intro hb
  have h1 : (1 : ℂ) ∈ spectrum ℂ (1 : ℂ →L[ℂ] ℂ) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, sub_self]
    exact not_isUnit_zero
  have hre := spectrum_re_eq_zero_of_forall_bounded_ode hb h1
  simp at hre

/-- Negative second-order ODE witness on `ℂ`: `u'' = u` has unbounded solutions on `ℝ`
(matching `1 ∈ spectrum ℂ 1` failing `μ.re ≤ 0`). -/
theorem not_forall_bounded_secondOrder_one :
    ¬ (∀ u : ℝ → ℂ, Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ t : ℝ, deriv (deriv u) t = (1 : ℂ →L[ℂ] ℂ) (u t)) →
      ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) := by
  intro hb
  have h1 : (1 : ℂ) ∈ spectrum ℂ (1 : ℂ →L[ℂ] ℂ) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, sub_self]
    exact not_isUnit_zero
  have ⟨_, hle⟩ := spectrum_nonpos_real_of_forall_bounded_secondOrder hb h1
  norm_num at hle

end Witnesses

end ContinuousLinearMap
