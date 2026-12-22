/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import all TauCeti.Analysis.ODE.DysonSeries

/-!
# Carathéodory Peano–Baker / Dyson Series, Uniqueness, and Matrix Liouville–Jacobi Formula

This module develops the Carathéodory theory of time-ordered Dyson (Peano–Baker) series in
complete real Banach algebras and finite matrix algebras for bounded integrable coefficient paths on
compact intervals `[0, b]` (and `[a, b]`):

1. **Bounded integrable paths**: `PeanoBaker.IsBoundedIntegrableOn` with its algebra closure
   properties (`.neg`, `.add`, `.smul`, `.mul`, `.mono_Icc`), continuity embedding
   `PeanoBaker.isBoundedIntegrableOn_of_continuousOn`, and entrywise characterization on matrices
   `PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise`.
2. **Left iterated integrals and series**: `PeanoBaker.dysonTermLeft`, its recursion
   `PeanoBaker.dysonTermLeft_succ`, and the series expansions
   `PeanoBaker.dysonSeries_eq_tsum_dysonTerm` and
   `PeanoBaker.dysonSeriesLeft_eq_tsum_dysonTermLeft`.
3. **Convergence, Volterra equations, and AC / a.e. ODE satisfaction on `[0, b]`**: factorial
   bounds, continuity of iterated integrals, uniform convergence, Volterra integral equations,
   absolute continuity, a.e. differentiability, and `HasDerivWithinAt` under `ContinuousOn`.
4. **Carathéodory linear uniqueness, invertibility, and commutative exponential**: uniqueness on
   `[a, b]` for left, right, and commutator linear equations via `ODE.IsCaratheodoryLipschitzOn`,
   all four reciprocal identities and unit status on `[0, b]`, and the commutative exponential
   identity via `TauCeti.hasFDerivAt_exp`.
5. **Matrix Liouville–Jacobi determinant formulas and `2 × 2` witnesses**: determinant formulas
   for `dysonSeriesLeft`, `dysonSeries`, and `NormedSpace.exp (∫ s in 0..t, A s)` over any
   `RCLike 𝕜`, together with a discontinuous bounded integrable witness on `[0, 2]` and a
   non-commuting continuous witness on `[0, 1]`.

## Main declarations

* `PeanoBaker.IsBoundedIntegrableOn`, `PeanoBaker.isBoundedIntegrableOn_def`,
  `PeanoBaker.isBoundedIntegrableOn_iff`, `PeanoBaker.isBoundedIntegrableOn_of_continuousOn`,
  `PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise`.
* `PeanoBaker.dysonTermLeft`, `PeanoBaker.dysonTermLeft_def`, `PeanoBaker.dysonTermLeft_zero`,
  `PeanoBaker.dysonTermLeft_succ`, `PeanoBaker.dysonTermLeft_succ_zero`,
  `PeanoBaker.dysonSeries_eq_tsum_dysonTerm`, `PeanoBaker.dysonSeriesLeft_eq_tsum_dysonTermLeft`.
* `PeanoBaker.norm_dysonTerm_le_Icc`, `PeanoBaker.norm_dysonTermLeft_le_Icc`,
  `PeanoBaker.continuousOn_dysonTerm_Icc_of_isBoundedIntegrableOn`,
  `PeanoBaker.continuousOn_dysonTermLeft_Icc_of_isBoundedIntegrableOn`,
  `PeanoBaker.summable_dysonTerm_of_isBoundedIntegrableOn`,
  `PeanoBaker.summable_dysonTermLeft_of_isBoundedIntegrableOn`,
  `PeanoBaker.tendstoUniformlyOn_dysonSeries_of_isBoundedIntegrableOn`,
  `PeanoBaker.tendstoUniformlyOn_dysonSeriesLeft_of_isBoundedIntegrableOn`,
  `PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn`,
  `PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn`,
  `PeanoBaker.absolutelyContinuousOnInterval_dysonSeries`,
  `PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn`,
  `PeanoBaker.hasDerivWithinAt_dysonSeries_of_continuousOn`,
  `PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft`,
  `PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn`,
  `PeanoBaker.hasDerivWithinAt_dysonSeriesLeft_of_continuousOn`.
* `PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn`,
  `PeanoBaker.eqOn_of_hasDeriv_mul_right_of_isBoundedIntegrableOn`,
  `PeanoBaker.eqOn_of_hasDeriv_commutator_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeries_neg_mul_dysonSeriesLeft_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeries_mul_dysonSeriesLeft_neg_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeriesLeft_neg_mul_dysonSeries_of_isBoundedIntegrableOn`,
  `PeanoBaker.isUnit_dysonSeriesLeft_of_isBoundedIntegrableOn`,
  `PeanoBaker.isUnit_dysonSeries_of_isBoundedIntegrableOn`,
  `PeanoBaker.dysonSeriesLeft_eq_exp_integral_of_commute`,
  `PeanoBaker.dysonSeries_eq_exp_integral_of_commute`.
* `Matrix.trace_intervalIntegral`, `Matrix.det_dysonSeriesLeft_of_isBoundedIntegrableOn`,
  `Matrix.det_dysonSeries_of_isBoundedIntegrableOn`, `Matrix.det_exp_integral_eq`,
  `Matrix.det_exp_integral_eq_trace`.
* `Matrix.discontinuousDiagIndicatorPath`, `Matrix.isBoundedIntegrableOn_discontinuousDiag`,
  `Matrix.not_continuousOn_discontinuousDiag`, `Matrix.det_dysonSeriesLeft_discontinuousDiag`,
  `Matrix.nonCommutingUpperPath`, `Matrix.dysonSeriesLeft_nonCommutingUpperPath_ne_exp_integral`.

## References

* Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation*, arXiv:1006.4804 (2011)
  (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Nat NNReal Topology

noncomputable section

private lemma integrableOn_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (L : E →ₗ[ℝ] F) (hL : Continuous L) :
    IntegrableOn (fun t ↦ L (f t)) s volume :=
  ContinuousLinearMap.integrable_comp ⟨L, hL⟩ hf

private lemma intervalIntegral_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (L : E →ₗ[ℝ] F) (hL : Continuous L) :
    (∫ t in a..b, L (f t)) = L (∫ t in a..b, f t) :=
  ContinuousLinearMap.intervalIntegral_comp_comm ⟨L, hL⟩ hf

private lemma integrableOn_finsetSum_normed {E ι : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t volume :=
  integrable_finsetSum s hf

namespace PeanoBaker

open TauCeti

/-! ### Bounded integrable paths on compact intervals -/

section BoundedIntegrable

/-- A path `p : ℝ → E` is **bounded and integrable** on `[a, b]` if `a ≤ b`, `p` is Bochner
integrable on `Set.Icc a b`, and `‖p t‖` is uniformly bounded on `Set.Icc a b`. -/
@[expose] def IsBoundedIntegrableOn {E : Type*} [NormedAddCommGroup E] (p : ℝ → E)
    (a b : ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn p (Icc a b) volume ∧ ∃ C : ℝ, ∀ t ∈ Icc a b, ‖p t‖ ≤ C

/-- Definitional unfolding of `PeanoBaker.IsBoundedIntegrableOn`. -/
theorem isBoundedIntegrableOn_def {E : Type*} [NormedAddCommGroup E] (p : ℝ → E) (a b : ℝ) :
    IsBoundedIntegrableOn p a b =
      (a ≤ b ∧ IntegrableOn p (Icc a b) volume ∧ ∃ C : ℝ, ∀ t ∈ Icc a b, ‖p t‖ ≤ C) := rfl

/-- Characterization of `PeanoBaker.IsBoundedIntegrableOn`. -/
@[grind =]
theorem isBoundedIntegrableOn_iff {E : Type*} [NormedAddCommGroup E] (p : ℝ → E) (a b : ℝ) :
    IsBoundedIntegrableOn p a b ↔
      a ≤ b ∧ IntegrableOn p (Icc a b) volume ∧ ∃ C : ℝ, ∀ t ∈ Icc a b, ‖p t‖ ≤ C := Iff.rfl

section Accessors

variable {E : Type*} [NormedAddCommGroup E] {p q : ℝ → E} {a b : ℝ}

/-- Endpoint order `a ≤ b` extracted from `IsBoundedIntegrableOn p a b`. -/
theorem IsBoundedIntegrableOn.le (hp : IsBoundedIntegrableOn p a b) : a ≤ b := hp.1

/-- Bochner integrability on `Set.Icc a b` extracted from `IsBoundedIntegrableOn p a b`. -/
theorem IsBoundedIntegrableOn.integrableOn (hp : IsBoundedIntegrableOn p a b) :
    IntegrableOn p (Icc a b) volume := hp.2.1

/-- Uniform norm bound on `Set.Icc a b` extracted from `IsBoundedIntegrableOn p a b`. -/
theorem IsBoundedIntegrableOn.exists_bound (hp : IsBoundedIntegrableOn p a b) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ‖p t‖ ≤ C := hp.2.2

/-- Nonnegative uniform norm bound on `Set.Icc a b` for `IsBoundedIntegrableOn p a b`. -/
theorem IsBoundedIntegrableOn.exists_nonneg_bound (hp : IsBoundedIntegrableOn p a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖p t‖ ≤ C := by
  obtain ⟨C, hC⟩ := hp.exists_bound
  exact ⟨C, (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hp.le)), hC⟩

/-- Interval integrability on `a..b` from `IsBoundedIntegrableOn p a b`. -/
theorem IsBoundedIntegrableOn.intervalIntegrable (hp : IsBoundedIntegrableOn p a b) :
    IntervalIntegrable p volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hp.le).mpr hp.integrableOn

/-- Interval integrability on any subinterval `c..d` with endpoints in `[a, b]`. -/
theorem IsBoundedIntegrableOn.intervalIntegrable_of_mem (hp : IsBoundedIntegrableOn p a b)
    {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable p volume c d := by
  rcases le_total c d with hcd | hdc
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hp.integrableOn.mono_set (Icc_subset_Icc hc.1 hd.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hdc).mpr
      (hp.integrableOn.mono_set (Icc_subset_Icc hd.1 hc.2))).symm

/-- Negation preserves `IsBoundedIntegrableOn`. -/
theorem IsBoundedIntegrableOn.neg (hp : IsBoundedIntegrableOn p a b) :
    IsBoundedIntegrableOn (-p) a b := by
  obtain ⟨C, hC⟩ := hp.exists_bound
  exact ⟨hp.le, hp.integrableOn.neg, C, fun t ht ↦ by
    simpa only [Pi.neg_apply, norm_neg] using hC t ht⟩

/-- Addition preserves `IsBoundedIntegrableOn`. -/
theorem IsBoundedIntegrableOn.add (hp : IsBoundedIntegrableOn p a b)
    (hq : IsBoundedIntegrableOn q a b) :
    IsBoundedIntegrableOn (p + q) a b := by
  obtain ⟨Cp, hCp⟩ := hp.exists_bound
  obtain ⟨Cq, hCq⟩ := hq.exists_bound
  exact ⟨hp.le, hp.integrableOn.add hq.integrableOn, Cp + Cq, fun t ht ↦
    (norm_add_le _ _).trans (add_le_add (hCp t ht) (hCq t ht))⟩

/-- Scalar multiplication preserves `IsBoundedIntegrableOn`. -/
theorem IsBoundedIntegrableOn.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (hp : IsBoundedIntegrableOn p a b) :
    IsBoundedIntegrableOn (c • p) a b := by
  obtain ⟨C, _, hC⟩ := hp.exists_nonneg_bound
  exact ⟨hp.le, hp.integrableOn.smul c, ‖c‖ * C, fun t ht ↦
    (norm_smul_le c (p t)).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c))⟩

/-- Restricting to `[c, d] ⊆ [a, b]` with `c ≤ d` preserves `IsBoundedIntegrableOn`. -/
theorem IsBoundedIntegrableOn.mono_Icc (hp : IsBoundedIntegrableOn p a b) {c d : ℝ}
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsBoundedIntegrableOn p c d := by
  obtain ⟨C, hC⟩ := hp.exists_bound
  exact ⟨hcd, hp.integrableOn.mono_set hsub, C, fun t ht ↦ hC t (hsub ht)⟩

/-- Continuous functions on `[a, b]` (with `a ≤ b`) are bounded and integrable on `[a, b]`. -/
theorem isBoundedIntegrableOn_of_continuousOn {p : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) :
    IsBoundedIntegrableOn p a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact ⟨hab, hp.integrableOn_Icc, C, hC⟩

/-- Post-composition by a continuous `ℝ`-linear map preserves `IsBoundedIntegrableOn`. -/
theorem IsBoundedIntegrableOn.clm_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hp : IsBoundedIntegrableOn p a b) :
    IsBoundedIntegrableOn (fun t ↦ L (p t)) a b := by
  obtain ⟨C, _, hC⟩ := hp.exists_nonneg_bound
  exact ⟨hp.le, L.integrable_comp hp.integrableOn, ‖L‖ * C, fun t ht ↦
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg L))⟩

end Accessors

/-- Multiplication in a normed ring preserves `IsBoundedIntegrableOn`. -/
theorem IsBoundedIntegrableOn.mul {B : Type*} [NormedRing B] {p q : ℝ → B} {a b : ℝ}
    (hp : IsBoundedIntegrableOn p a b) (hq : IsBoundedIntegrableOn q a b) :
    IsBoundedIntegrableOn (p * q) a b := by
  obtain ⟨Cp, hCp0, hCp⟩ := hp.exists_nonneg_bound
  obtain ⟨Cq, _, hCq⟩ := hq.exists_nonneg_bound
  have hint : IntegrableOn (p * q) (Icc a b) volume :=
    hq.integrableOn.bdd_mul hp.integrableOn.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hCp)
  exact ⟨hp.le, hint, Cp * Cq, fun t ht ↦
    (norm_mul_le _ _).trans (mul_le_mul (hCp t ht) (hCq t ht) (norm_nonneg _) hCp0)⟩

/-- Entrywise characterization of `IsBoundedIntegrableOn` for finite matrices under the
`L∞` operator norm. -/
theorem isBoundedIntegrableOn_matrix_iff_entrywise {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [RCLike 𝕜] {A : ℝ → Matrix m n 𝕜} {a b : ℝ} :
    IsBoundedIntegrableOn A a b ↔
      a ≤ b ∧ ∀ i j, IsBoundedIntegrableOn (fun t ↦ A t i j) a b := by
  classical
  constructor
  · intro hA
    refine ⟨hA.le, fun i j ↦ ?_⟩
    obtain ⟨C, hC⟩ := hA.exists_bound
    have hint : IntegrableOn (fun t ↦ A t i j) (Icc a b) volume :=
      integrableOn_clm_comp hA.integrableOn
        { toFun := fun M : Matrix m n 𝕜 ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        ((continuous_apply j).comp (continuous_apply i))
    exact ⟨hA.le, hint, C, fun t ht ↦ (Matrix.norm_apply_le_linfty_opNorm _ _ _).trans (hC t ht)⟩
  · rintro ⟨hab, hentry⟩
    choose C hC using fun i j ↦ (hentry i j).exists_nonneg_bound
    have hCsum : 0 ≤ ∑ i : m, ∑ j : n, C i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC i j).1
    refine ⟨hab, ?_, ∑ i : m, ∑ j : n, C i j, fun t ht ↦ ?_⟩
    · have hsum : A = fun t ↦ ∑ i : m, ∑ j : n, A t i j • Matrix.single i j (1 : 𝕜) := by
        ext t i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (by simp),
          Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc]) (by simp)]
        simp
      rw [hsum]
      refine integrableOn_finsetSum_normed Finset.univ fun i _ ↦
        integrableOn_finsetSum_normed Finset.univ fun j _ ↦ ?_
      exact (hentry i j).integrableOn.smul_const (Matrix.single i j (1 : 𝕜))
    · rw [Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset m).sup fun i ↦ ∑ j : n, ‖A t i j‖₊ : ℝ≥0) ≤
          (∑ i : m, ∑ j : n, C i j).toNNReal := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hCsum]
        exact (Finset.sum_le_sum fun j _ ↦ (hC i j).2 t ht).trans (Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hC i' j').1) (Finset.mem_univ i))
      have hcoe : (((Finset.univ : Finset m).sup fun i ↦ ∑ j : n, ‖A t i j‖₊ : ℝ≥0) : ℝ) ≤
          ((∑ i : m, ∑ j : n, C i j).toNNReal : ℝ) := by exact_mod_cast hsup
      rwa [Real.coe_toNNReal _ hCsum] at hcoe

end BoundedIntegrable

/-! ### Left Dyson iterated integrals and series expansion -/

section DysonTermLeft

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The `k`-th term of the left Dyson series of `p : ℝ → B`, obtained via the opposite algebra
as `MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) k t)`. -/
@[expose] def dysonTermLeft (p : ℝ → B) (k : ℕ) (t : ℝ) : B :=
  MulOpposite.unop (dysonTerm (fun s ↦ MulOpposite.op (p s)) k t)

/-- Definitional unfolding of `PeanoBaker.dysonTermLeft`. -/
theorem dysonTermLeft_def (p : ℝ → B) (k : ℕ) (t : ℝ) :
    dysonTermLeft p k t = MulOpposite.unop (dysonTerm (fun s ↦ MulOpposite.op (p s)) k t) := rfl

@[simp]
theorem dysonTermLeft_zero (p : ℝ → B) (t : ℝ) : dysonTermLeft p 0 t = 1 := by
  simp [dysonTermLeft_def]

/-- Inductive integral recursion for `PeanoBaker.dysonTermLeft`. -/
theorem dysonTermLeft_succ (p : ℝ → B) (k : ℕ) (t : ℝ) :
    dysonTermLeft p (k + 1) t = ∫ s in (0 : ℝ)..t, p s * dysonTermLeft p k s := by
  let L : Bᵐᵒᵖ ≃L[ℝ] B := (MulOpposite.opContinuousLinearEquiv ℝ).symm
  have hcomm : ∀ a b : ℝ, ∀ f : ℝ → Bᵐᵒᵖ,
      L (∫ s in a..b, f s) = ∫ s in a..b, L (f s) := fun a b f ↦ by
    simp only [intervalIntegral, L.map_sub, L.integral_comp_comm]
  rw [dysonTermLeft_def, dysonTerm_succ]
  change L (∫ s in (0 : ℝ)..t,
    dysonTerm (fun s ↦ MulOpposite.op (p s)) k s * MulOpposite.op (p s)) =
    ∫ s in (0 : ℝ)..t, p s * dysonTermLeft p k s
  rw [hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change MulOpposite.unop (MulOpposite.op (dysonTermLeft p k s) * MulOpposite.op (p s)) = _
  simp [dysonTermLeft_def]

@[simp]
theorem dysonTermLeft_succ_zero (p : ℝ → B) (k : ℕ) : dysonTermLeft p (k + 1) 0 = 0 := by
  simp [dysonTermLeft_succ]

/-- The series expansion `TauCeti.dysonSeries p t = ∑' k, dysonTerm p k t` for general paths. -/
theorem dysonSeries_eq_tsum_dysonTerm (p : ℝ → B) (t : ℝ) :
    dysonSeries p t = ∑' k, dysonTerm p k t := by rfl

/-- The left Dyson series `TauCeti.dysonSeriesLeft p t` equals `∑' k, dysonTermLeft p k t`. -/
theorem dysonSeriesLeft_eq_tsum_dysonTermLeft (p : ℝ → B) (t : ℝ) :
    dysonSeriesLeft p t = ∑' k, dysonTermLeft p k t := by
  let L : Bᵐᵒᵖ ≃L[ℝ] B := (MulOpposite.opContinuousLinearEquiv ℝ).symm
  have h1 : dysonSeriesLeft p t = L (dysonSeries (fun s ↦ MulOpposite.op (p s)) t) := by
    rw [← MulOpposite.unop_op (dysonSeriesLeft p t), op_dysonSeriesLeft]
    rfl
  rw [h1, dysonSeries_eq_tsum_dysonTerm]
  by_cases hsum : Summable (fun k ↦ dysonTerm (fun s ↦ MulOpposite.op (p s)) k t)
  · exact L.toContinuousLinearMap.map_tsum hsum
  · have hsum' : ¬ Summable (fun k ↦ dysonTermLeft p k t) := fun h ↦
      hsum (by simpa [L, dysonTermLeft_def] using h.mapL L.symm.toContinuousLinearMap)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum', map_zero]

end DysonTermLeft

/-! ### Convergence, Volterra equations, and AC / a.e. differentiability on `[0, b]` -/

section ConvergenceIcc

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- Factorial norm bound for `dysonTerm p k t` on `[0, b]` assuming `‖p s‖ ≤ C` on `[0, b]`. -/
theorem norm_dysonTerm_le_Icc {p : ℝ → B} {b C : ℝ}
    (hC : ∀ s ∈ Icc 0 b, ‖p s‖ ≤ C) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖dysonTerm p k t‖ ≤ ‖(1 : B)‖ * (C * t) ^ k / k ! := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩)
    set K : ℝ := ‖(1 : B)‖ * C ^ (k + 1) / (k ! : ℝ)
    have hbound : ∀ s ∈ Ioc (0 : ℝ) t, ‖dysonTerm p k s * p s‖ ≤ K * s ^ k := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hsb : s ∈ Icc 0 b := ⟨hs0, hs.2.trans ht.2⟩
      calc ‖dysonTerm p k s * p s‖
        _ ≤ ‖dysonTerm p k s‖ * ‖p s‖ := norm_mul_le _ _
        _ ≤ (‖(1 : B)‖ * (C * s) ^ k / k !) * C :=
            mul_le_mul (ih hsb) (hC s hsb) (norm_nonneg _) (by positivity)
        _ = K * s ^ k := by simp only [K]; ring
    rw [dysonTerm_succ]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall hbound)
      ((by fun_prop : Continuous fun s : ℝ ↦ K * s ^ k).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow k.succ_ne_zero,
      sub_zero, Nat.factorial_succ]
    simp only [K]
    push_cast
    field_simp
    ring

/-- Factorial norm bound for `dysonTermLeft p k t` on `[0, b]` assuming `‖p s‖ ≤ C` on `[0, b]`. -/
theorem norm_dysonTermLeft_le_Icc {p : ℝ → B} {b C : ℝ}
    (hC : ∀ s ∈ Icc 0 b, ‖p s‖ ≤ C) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖dysonTermLeft p k t‖ ≤ ‖(1 : B)‖ * (C * t) ^ k / k ! := by
  have hC' : ∀ s ∈ Icc 0 b, ‖MulOpposite.op (p s)‖ ≤ C := fun s hs ↦ by
    simpa only [MulOpposite.norm_op] using hC s hs
  have h1 : ‖(1 : Bᵐᵒᵖ)‖ = ‖(1 : B)‖ := by
    rw [← MulOpposite.op_one, MulOpposite.norm_op]
  simpa only [dysonTermLeft_def, MulOpposite.norm_unop, h1] using
    norm_dysonTerm_le_Icc hC' k ht

private lemma isBoundedIntegrableOn_op {p : ℝ → B} {a b : ℝ}
    (hp : IsBoundedIntegrableOn p a b) :
    IsBoundedIntegrableOn (fun s ↦ MulOpposite.op (p s)) a b :=
  hp.clm_comp (MulOpposite.opContinuousLinearEquiv ℝ : B ≃L[ℝ] Bᵐᵒᵖ).toContinuousLinearMap

/-- Continuity of `dysonTerm p k` on `[0, b]` for a bounded integrable path `p`. -/
theorem continuousOn_dysonTerm_Icc_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (k : ℕ) :
    ContinuousOn (dysonTerm p k) (Icc 0 b) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have hmul : IsBoundedIntegrableOn (fun s ↦ dysonTerm p k s * p s) 0 b :=
      (isBoundedIntegrableOn_of_continuousOn hp.le ih).mul hp
    have hI : IntegrableOn (fun s ↦ dysonTerm p k s * p s) (uIcc 0 b) volume := by
      rw [uIcc_of_le hp.le]
      exact hmul.integrableOn
    have hprim := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hp.le] at hprim
    have hfun : dysonTerm p (k + 1) = fun t ↦ ∫ s in (0 : ℝ)..t, dysonTerm p k s * p s :=
      funext (dysonTerm_succ p k)
    rw [hfun]
    exact hprim

/-- Continuity of `dysonTermLeft p k` on `[0, b]` for a bounded integrable path `p`. -/
theorem continuousOn_dysonTermLeft_Icc_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (k : ℕ) :
    ContinuousOn (dysonTermLeft p k) (Icc 0 b) :=
  MulOpposite.continuous_unop.comp_continuousOn
    (continuousOn_dysonTerm_Icc_of_isBoundedIntegrableOn (isBoundedIntegrableOn_op hp) k)

private lemma norm_dysonTerm_le_Icc_const {p : ℝ → B} {b C : ℝ} (hb : 0 ≤ b)
    (hC : ∀ s ∈ Icc 0 b, ‖p s‖ ≤ C) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖dysonTerm p k t‖ ≤ ‖(1 : B)‖ * ((C * b) ^ k / k !) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hb⟩)
  have hCt0 : 0 ≤ C * t := mul_nonneg hC0 ht.1
  refine (norm_dysonTerm_le_Icc hC k ht).trans ?_
  rw [mul_div_assoc]
  gcongr
  exact ht.2

variable [CompleteSpace B]

private lemma summable_factorial_bound (x c : ℝ) :
    Summable (fun k : ℕ ↦ c * (x ^ k / (k ! : ℝ))) :=
  (Real.summable_pow_div_factorial x).mul_left c

/-- Pointwise summability of the right Dyson series on `[0, b]` for bounded integrable `p`. -/
theorem summable_dysonTerm_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    Summable (fun k ↦ dysonTerm p k t) := by
  obtain ⟨C, hC⟩ := hp.exists_bound
  exact .of_norm_bounded (summable_factorial_bound (C * b) ‖(1 : B)‖)
    fun k ↦ norm_dysonTerm_le_Icc_const hp.le hC k ht

/-- Pointwise summability of the left Dyson series on `[0, b]` for bounded integrable `p`. -/
theorem summable_dysonTermLeft_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    Summable (fun k ↦ dysonTermLeft p k t) :=
  (summable_dysonTerm_of_isBoundedIntegrableOn (isBoundedIntegrableOn_op hp) ht).mapL
    (MulOpposite.opContinuousLinearEquiv ℝ).symm.toContinuousLinearMap

/-- Uniform convergence of the partial sums of `dysonSeries p` on `[0, b]`. -/
theorem tendstoUniformlyOn_dysonSeries_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, dysonTerm p k t)
      (dysonSeries p) atTop (Icc 0 b) := by
  obtain ⟨C, hC⟩ := hp.exists_bound
  have hfun : dysonSeries p = fun t ↦ ∑' k, dysonTerm p k t :=
    funext (dysonSeries_eq_tsum_dysonTerm p)
  rw [hfun]
  exact tendstoUniformlyOn_tsum_nat (summable_factorial_bound (C * b) ‖(1 : B)‖)
    fun k t ht ↦ norm_dysonTerm_le_Icc_const hp.le hC k ht

/-- Uniform convergence of the partial sums of `dysonSeriesLeft p` on `[0, b]`. -/
theorem tendstoUniformlyOn_dysonSeriesLeft_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, dysonTermLeft p k t)
      (dysonSeriesLeft p) atTop (Icc 0 b) := by
  obtain ⟨C, hC0, hC⟩ := hp.exists_nonneg_bound
  have hfun : dysonSeriesLeft p = fun t ↦ ∑' k, dysonTermLeft p k t :=
    funext (dysonSeriesLeft_eq_tsum_dysonTermLeft p)
  rw [hfun]
  refine tendstoUniformlyOn_tsum_nat (summable_factorial_bound (C * b) ‖(1 : B)‖) fun k t ht ↦ ?_
  have hCt0 : 0 ≤ C * t := mul_nonneg hC0 ht.1
  refine (norm_dysonTermLeft_le_Icc hC k ht).trans ?_
  rw [mul_div_assoc]
  gcongr
  exact ht.2

/-- Continuity of `dysonSeries p` on `[0, b]` for bounded integrable `p`. -/
theorem continuousOn_dysonSeries_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    ContinuousOn (dysonSeries p) (Icc 0 b) :=
  (tendstoUniformlyOn_dysonSeries_of_isBoundedIntegrableOn hp).continuousOn
    (Frequently.of_forall fun _ ↦ continuousOn_finsetSum _ fun k _ ↦
      continuousOn_dysonTerm_Icc_of_isBoundedIntegrableOn hp k)

/-- Continuity of `dysonSeriesLeft p` on `[0, b]` for bounded integrable `p`. -/
theorem continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    ContinuousOn (dysonSeriesLeft p) (Icc 0 b) :=
  (tendstoUniformlyOn_dysonSeriesLeft_of_isBoundedIntegrableOn hp).continuousOn
    (Frequently.of_forall fun _ ↦ continuousOn_finsetSum _ fun k _ ↦
      continuousOn_dysonTermLeft_Icc_of_isBoundedIntegrableOn hp k)

/-- **Volterra integral equation for `dysonSeries p` on `[0, b]`**: for a bounded integrable path
`p`, every `t ∈ [0, b]` satisfies `dysonSeries p t = 1 + ∫ s in 0..t, dysonSeries p s * p s`. -/
theorem dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    dysonSeries p t = 1 + ∫ s in (0 : ℝ)..t, dysonSeries p s * p s := by
  obtain ⟨C, hC0, hC⟩ := hp.exists_nonneg_bound
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (fun s ↦ dysonTerm p k s * p s)
      (volume.restrict (Ι (0 : ℝ) t)) := fun k ↦ by
    have hmul := ((isBoundedIntegrableOn_of_continuousOn hp.le
      (continuousOn_dysonTerm_Icc_of_isBoundedIntegrableOn hp k)).mul hp).mono_Icc ht.1 hsub
    rw [uIoc_of_le ht.1]
    exact (hmul.integrableOn.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hCb0 : 0 ≤ C * b := mul_nonneg hC0 hp.le
  have hF_bound : ∀ k : ℕ, ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) t →
      ‖dysonTerm p k s * p s‖ ≤ ‖(1 : B)‖ * ((C * b) ^ k / k !) * C := fun k ↦
    Eventually.of_forall fun s hs ↦ by
      have hst : s ∈ Icc 0 b := hsub (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hs))
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_dysonTerm_le_Icc_const hp.le hC k hst)
        (hC s hst) (norm_nonneg _) (by positivity))
  have hF_lim : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) t →
      HasSum (fun k ↦ dysonTerm p k s * p s) (dysonSeries p s * p s) :=
    Eventually.of_forall fun s hs ↦ by
      have hst : s ∈ Icc 0 b := hsub (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hs))
      have hs_has : HasSum (fun k ↦ dysonTerm p k s) (dysonSeries p s) := by
        rw [dysonSeries_eq_tsum_dysonTerm]
        exact (summable_dysonTerm_of_isBoundedIntegrableOn hp hst).hasSum
      exact hs_has.mul_right (p s)
  have hsum_int : HasSum (fun k ↦ ∫ s in (0 : ℝ)..t, dysonTerm p k s * p s)
      (∫ s in (0 : ℝ)..t, dysonSeries p s * p s) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ ‖(1 : B)‖ * ((C * b) ^ k / k !) * C) hF_meas hF_bound
      (Eventually.of_forall fun _ _ ↦ (summable_factorial_bound (C * b) ‖(1 : B)‖).mul_right C)
      intervalIntegrable_const hF_lim
  have hsplit := (summable_dysonTerm_of_isBoundedIntegrableOn hp ht).tsum_eq_zero_add
  rw [dysonSeries_eq_tsum_dysonTerm, hsplit, dysonTerm_zero]
  congr 1
  simpa only [dysonTerm_succ] using hsum_int.tsum_eq

/-- **Volterra integral equation for `dysonSeriesLeft p` on `[0, b]`**: for bounded integrable
`p`, every `t ∈ [0, b]` satisfies
`dysonSeriesLeft p t = 1 + ∫ s in 0..t, p s * dysonSeriesLeft p s`. -/
theorem dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    dysonSeriesLeft p t = 1 + ∫ s in (0 : ℝ)..t, p s * dysonSeriesLeft p s := by
  let L : Bᵐᵒᵖ ≃L[ℝ] B := (MulOpposite.opContinuousLinearEquiv ℝ).symm
  have hcomm : ∀ f : ℝ → Bᵐᵒᵖ, L (∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..t, L (f s) :=
    fun f ↦ by simp only [intervalIntegral, L.map_sub, L.integral_comp_comm]
  have h := congrArg L
    (dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn (isBoundedIntegrableOn_op hp) ht)
  have hL : L (dysonSeries (fun r ↦ MulOpposite.op (p r)) t) = dysonSeriesLeft p t := by
    rw [← op_dysonSeriesLeft]
    exact MulOpposite.unop_op _
  have hL1 : L 1 = 1 := rfl
  rw [hL, map_add, hL1, hcomm] at h
  rw [h]
  refine congrArg (1 + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  have hLs : L (dysonSeries (fun r ↦ MulOpposite.op (p r)) s) = dysonSeriesLeft p s := by
    rw [← op_dysonSeriesLeft]
    exact MulOpposite.unop_op _
  have hmul_unop :
      MulOpposite.unop (dysonSeries (fun r ↦ MulOpposite.op (p r)) s * MulOpposite.op (p s)) =
        p s * MulOpposite.unop (dysonSeries (fun r ↦ MulOpposite.op (p r)) s) := by
    rw [MulOpposite.unop_mul, MulOpposite.unop_op]
  exact hmul_unop.trans (congrArg (p s * ·) hLs)

/-- Absolute continuity of `dysonSeries p` on `[0, b]` for bounded integrable `p`. -/
theorem absolutelyContinuousOnInterval_dysonSeries {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    AbsolutelyContinuousOnInterval (dysonSeries p) 0 b := by
  have hmul : IsBoundedIntegrableOn (fun s ↦ dysonSeries p s * p s) 0 b :=
    (isBoundedIntegrableOn_of_continuousOn hp.le
      (continuousOn_dysonSeries_of_isBoundedIntegrableOn hp)).mul hp
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := dysonSeries p) hp.le hmul.integrableOn).mpr fun t ht ↦ by
      rw [dysonSeries_zero]
      exact dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn hp ht).1

/-- Almost-everywhere differential equation `Γ' t = Γ t * p t` for `dysonSeries p` on `[0, b]`. -/
theorem ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt (dysonSeries p) (dysonSeries p t * p t) t := by
  have hmul : IsBoundedIntegrableOn (fun s ↦ dysonSeries p s * p s) 0 b :=
    (isBoundedIntegrableOn_of_continuousOn hp.le
      (continuousOn_dysonSeries_of_isBoundedIntegrableOn hp)).mul hp
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := dysonSeries p) hp.le hmul.integrableOn).mpr fun t ht ↦ by
      rw [dysonSeries_zero]
      exact dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn hp ht).2

/-- Absolute continuity of `dysonSeriesLeft p` on `[0, b]` for bounded integrable `p`. -/
theorem absolutelyContinuousOnInterval_dysonSeriesLeft {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    AbsolutelyContinuousOnInterval (dysonSeriesLeft p) 0 b := by
  have hmul : IsBoundedIntegrableOn (fun s ↦ p s * dysonSeriesLeft p s) 0 b :=
    hp.mul (isBoundedIntegrableOn_of_continuousOn hp.le
      (continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hp))
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := dysonSeriesLeft p) hp.le hmul.integrableOn).mpr fun t ht ↦ by
      rw [dysonSeriesLeft_zero]
      exact dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hp ht).1

/-- Almost-everywhere differential equation `Γ' t = p t * Γ t` for `dysonSeriesLeft p` on
`[0, b]`. -/
theorem ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt (dysonSeriesLeft p) (p t * dysonSeriesLeft p t) t := by
  have hmul : IsBoundedIntegrableOn (fun s ↦ p s * dysonSeriesLeft p s) 0 b :=
    hp.mul (isBoundedIntegrableOn_of_continuousOn hp.le
      (continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hp))
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := dysonSeriesLeft p) hp.le hmul.integrableOn).mpr fun t ht ↦ by
      rw [dysonSeriesLeft_zero]
      exact dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hp ht).2

/-- Pointwise `HasDerivWithinAt` on `[0, b]` for `dysonSeries p` when `p` is continuous on
`[0, b]`. -/
theorem hasDerivWithinAt_dysonSeries_of_continuousOn {p : ℝ → B} {b t : ℝ}
    (hp : ContinuousOn p (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (dysonSeries p) (dysonSeries p t * p t) (Icc 0 b) t := by
  have hbp := isBoundedIntegrableOn_of_continuousOn (ht.1.trans ht.2) hp
  have hg : ContinuousOn (fun s ↦ dysonSeries p s * p s) (Icc 0 b) :=
    (continuousOn_dysonSeries_of_isBoundedIntegrableOn hbp).mul hp
  have hfact : Fact (t ∈ Icc 0 b) := ⟨ht⟩
  have hint := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
    (hg.intervalIntegrable_of_Icc (ht.1.trans ht.2) |>.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (ht.1.trans ht.2) ▸ ht)))
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  exact (hint.const_add (1 : B)).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun u hu ↦
      dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn hbp hu)
    (dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn hbp ht)

/-- Pointwise `HasDerivWithinAt` on `[0, b]` for `dysonSeriesLeft p` when `p` is continuous on
`[0, b]`. -/
theorem hasDerivWithinAt_dysonSeriesLeft_of_continuousOn {p : ℝ → B} {b t : ℝ}
    (hp : ContinuousOn p (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (dysonSeriesLeft p) (p t * dysonSeriesLeft p t) (Icc 0 b) t := by
  have hbp := isBoundedIntegrableOn_of_continuousOn (ht.1.trans ht.2) hp
  have hg : ContinuousOn (fun s ↦ p s * dysonSeriesLeft p s) (Icc 0 b) :=
    hp.mul (continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hbp)
  have hfact : Fact (t ∈ Icc 0 b) := ⟨ht⟩
  have hint := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
    (hg.intervalIntegrable_of_Icc (ht.1.trans ht.2) |>.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (ht.1.trans ht.2) ▸ ht)))
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  exact (hint.const_add (1 : B)).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun u hu ↦
      dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hbp hu)
    (dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hbp ht)

end ConvergenceIcc

/-! ### Carathéodory linear uniqueness, reciprocal laws, and commutative exponentials -/

section UniquenessAndReciprocal

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma eqOn_of_eq_add_integral_clm {A : ℝ → B →L[ℝ] B} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) volume)
    {Y₁ Y₂ : ℝ → B} (hY₁ : ContinuousOn Y₁ (Icc a b)) (hY₂ : ContinuousOn Y₂ (Icc a b))
    (h0 : Y₁ a = Y₂ a)
    (h₁ : ∀ t ∈ Icc a b, Y₁ t = Y₁ a + ∫ s in a..t, A s (Y₁ s))
    (h₂ : ∀ t ∈ Icc a b, Y₂ t = Y₂ a + ∫ s in a..t, A s (Y₂ s)) :
    EqOn Y₁ Y₂ (Icc a b) := by
  have hf := ODE.isCaratheodoryLipschitzOn_linear hab hA hAnorm (integrableOn_zero (μ := volume))
  have heq₁ := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := Y₁ a) hY₁ fun t ht ↦ by
    simpa only [add_zero] using h₁ t ht
  have heq₂ := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := Y₁ a) hY₂ fun t ht ↦ by
    simpa only [add_zero, h0] using h₂ t ht
  exact heq₁.trans heq₂.symm

private lemma eqOn_of_clm_mul_isBoundedIntegrableOn (L : B →L[ℝ] B →L[ℝ] B) {p Y₁ Y₂ : ℝ → B}
    {a b : ℝ} (hp : IsBoundedIntegrableOn p a b)
    (hY₁ : ContinuousOn Y₁ (Icc a b)) (hY₂ : ContinuousOn Y₂ (Icc a b)) (h0 : Y₁ a = Y₂ a)
    (h₁ : ∀ t ∈ Icc a b, Y₁ t = Y₁ a + ∫ s in a..t, L (p s) (Y₁ s))
    (h₂ : ∀ t ∈ Icc a b, Y₂ t = Y₂ a + ∫ s in a..t, L (p s) (Y₂ s)) :
    EqOn Y₁ Y₂ (Icc a b) := by
  have hA : AEStronglyMeasurable (fun s ↦ L (p s)) (volume.restrict (Icc a b)) :=
    L.continuous.comp_aestronglyMeasurable hp.integrableOn.aestronglyMeasurable
  have hAnorm : IntegrableOn (fun s ↦ ‖L (p s)‖) (Icc a b) volume :=
    (hp.integrableOn.norm.const_mul ‖L‖).mono' hA.norm
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact L.le_opNorm (p s))
  exact eqOn_of_eq_add_integral_clm hp.le hA hAnorm hY₁ hY₂ h0 h₁ h₂

/-- **Carathéodory uniqueness for left linear ODEs on `[a, b]`**: two continuous solutions of
`Y t = Y a + ∫ s in a..t, p s * Y s` with the same value at `a` agree on `[a, b]`. -/
theorem eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn {p Y₁ Y₂ : ℝ → B} {a b : ℝ}
    (hp : IsBoundedIntegrableOn p a b)
    (hY₁ : ContinuousOn Y₁ (Icc a b)) (hY₂ : ContinuousOn Y₂ (Icc a b)) (h0 : Y₁ a = Y₂ a)
    (h₁ : ∀ t ∈ Icc a b, Y₁ t = Y₁ a + ∫ s in a..t, p s * Y₁ s)
    (h₂ : ∀ t ∈ Icc a b, Y₂ t = Y₂ a + ∫ s in a..t, p s * Y₂ s) :
    EqOn Y₁ Y₂ (Icc a b) :=
  eqOn_of_clm_mul_isBoundedIntegrableOn (ContinuousLinearMap.mul ℝ B) hp hY₁ hY₂ h0 h₁ h₂

/-- **Carathéodory uniqueness for right linear ODEs on `[a, b]`**: two continuous solutions of
`Y t = Y a + ∫ s in a..t, Y s * p s` with the same value at `a` agree on `[a, b]`. -/
theorem eqOn_of_hasDeriv_mul_right_of_isBoundedIntegrableOn {p Y₁ Y₂ : ℝ → B} {a b : ℝ}
    (hp : IsBoundedIntegrableOn p a b)
    (hY₁ : ContinuousOn Y₁ (Icc a b)) (hY₂ : ContinuousOn Y₂ (Icc a b)) (h0 : Y₁ a = Y₂ a)
    (h₁ : ∀ t ∈ Icc a b, Y₁ t = Y₁ a + ∫ s in a..t, Y₁ s * p s)
    (h₂ : ∀ t ∈ Icc a b, Y₂ t = Y₂ a + ∫ s in a..t, Y₂ s * p s) :
    EqOn Y₁ Y₂ (Icc a b) :=
  eqOn_of_clm_mul_isBoundedIntegrableOn (ContinuousLinearMap.mul ℝ B).flip hp hY₁ hY₂ h0 h₁ h₂

/-- **Carathéodory uniqueness for commutator linear ODEs on `[a, b]`**: two continuous solutions of
`Y t = Y a + ∫ s in a..t, (p s * Y s - Y s * p s)` with the same value at `a` agree on `[a, b]`. -/
theorem eqOn_of_hasDeriv_commutator_of_isBoundedIntegrableOn {p Y₁ Y₂ : ℝ → B} {a b : ℝ}
    (hp : IsBoundedIntegrableOn p a b)
    (hY₁ : ContinuousOn Y₁ (Icc a b)) (hY₂ : ContinuousOn Y₂ (Icc a b)) (h0 : Y₁ a = Y₂ a)
    (h₁ : ∀ t ∈ Icc a b, Y₁ t = Y₁ a + ∫ s in a..t, (p s * Y₁ s - Y₁ s * p s))
    (h₂ : ∀ t ∈ Icc a b, Y₂ t = Y₂ a + ∫ s in a..t, (p s * Y₂ s - Y₂ s * p s)) :
    EqOn Y₁ Y₂ (Icc a b) :=
  eqOn_of_clm_mul_isBoundedIntegrableOn
    (ContinuousLinearMap.mul ℝ B - (ContinuousLinearMap.mul ℝ B).flip) hp hY₁ hY₂ h0 h₁ h₂

omit [CompleteSpace B] in
private lemma ac_mul_of_ac {u v : ℝ → B} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ u t * v t) a b :=
  (hu.prodMk hv).comp_of_contDiffAt
    (fun _ _ ↦ (contDiff_mul : ContDiff ℝ 1 (fun q : B × B ↦ q.1 * q.2)).contDiffAt)

/-- Left-right reciprocal identity on `[0, b]`: `dysonSeries (-p) t * dysonSeriesLeft p t = 1`. -/
theorem dysonSeries_neg_mul_dysonSeriesLeft_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    dysonSeries (-p) t * dysonSeriesLeft p t = 1 := by
  let F : ℝ → B := fun s ↦ dysonSeries (-p) s * dysonSeriesLeft p s
  have hF_ac : AbsolutelyContinuousOnInterval F 0 b :=
    ac_mul_of_ac (absolutelyContinuousOnInterval_dysonSeries hp.neg)
      (absolutelyContinuousOnInterval_dysonSeriesLeft hp)
  have hF_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 b), HasDerivAt F 0 s := by
    filter_upwards [ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hp.neg,
      ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hp] with s hs1 hs2
    exact (hs1.mul hs2).congr_deriv (by
      simp only [Pi.neg_apply, mul_neg, neg_mul, mul_assoc, neg_add_cancel])
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := F) hp.le (integrableOn_zero (μ := volume))).mp ⟨hF_ac, hF_deriv⟩ t ht
  simpa only [F, dysonSeries_zero, dysonSeriesLeft_zero, mul_one,
    intervalIntegral.integral_zero, add_zero] using heq

/-- Right-left reciprocal identity on `[0, b]`: `dysonSeriesLeft p t * dysonSeries (-p) t = 1`. -/
theorem dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    dysonSeriesLeft p t * dysonSeries (-p) t = 1 := by
  let G : ℝ → B := fun s ↦ dysonSeriesLeft p s * dysonSeries (-p) s
  have hG_ac : AbsolutelyContinuousOnInterval G 0 b :=
    ac_mul_of_ac (absolutelyContinuousOnInterval_dysonSeriesLeft hp)
      (absolutelyContinuousOnInterval_dysonSeries hp.neg)
  have hG_cont : ContinuousOn G (Icc 0 b) :=
    (continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hp).mul
      (continuousOn_dysonSeries_of_isBoundedIntegrableOn hp.neg)
  have hG_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 b),
      HasDerivAt G (p s * G s - G s * p s) s := by
    filter_upwards [ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hp,
      ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hp.neg] with s hs1 hs2
    exact (hs1.mul hs2).congr_deriv (by simp only [G, Pi.neg_apply, mul_neg]; noncomm_ring)
  have hint : IntegrableOn (fun s ↦ p s * G s - G s * p s) (Icc 0 b) volume := by
    have hGb := isBoundedIntegrableOn_of_continuousOn hp.le hG_cont
    exact (hp.mul hGb).integrableOn.sub (hGb.mul hp).integrableOn
  have hG_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := G) hp.le hint).mp ⟨hG_ac, hG_deriv⟩
  have hG0 : G 0 = 1 := by simp [G]
  exact eqOn_of_hasDeriv_commutator_of_isBoundedIntegrableOn hp hG_cont continuousOn_const
    (by simp [G]) (fun s hs ↦ by simpa only [hG0] using hG_int s hs)
    (fun s _ ↦ by simp) ht

/-- Second-orientation reciprocal identity on `[0, b]`:
`dysonSeries p t * dysonSeriesLeft (-p) t = 1`. -/
theorem dysonSeries_mul_dysonSeriesLeft_neg_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    dysonSeries p t * dysonSeriesLeft (-p) t = 1 := by
  simpa only [neg_neg] using
    dysonSeries_neg_mul_dysonSeriesLeft_of_isBoundedIntegrableOn hp.neg ht

/-- Second-orientation left-right reciprocal identity on `[0, b]`:
`dysonSeriesLeft (-p) t * dysonSeries p t = 1`. -/
theorem dysonSeriesLeft_neg_mul_dysonSeries_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    dysonSeriesLeft (-p) t * dysonSeries p t = 1 := by
  simpa only [neg_neg] using
    dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hp.neg ht

/-- On `[0, b]`, `dysonSeriesLeft p t` is invertible for bounded integrable `p`. -/
theorem isUnit_dysonSeriesLeft_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    IsUnit (dysonSeriesLeft p t) :=
  ⟨⟨_, _, dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hp ht,
    dysonSeries_neg_mul_dysonSeriesLeft_of_isBoundedIntegrableOn hp ht⟩, rfl⟩

/-- On `[0, b]`, `dysonSeries p t` is invertible for bounded integrable `p`. -/
theorem isUnit_dysonSeries_of_isBoundedIntegrableOn {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b) (ht : t ∈ Icc 0 b) :
    IsUnit (dysonSeries p t) :=
  ⟨⟨_, _, dysonSeries_mul_dysonSeriesLeft_neg_of_isBoundedIntegrableOn hp ht,
    dysonSeriesLeft_neg_mul_dysonSeries_of_isBoundedIntegrableOn hp ht⟩, rfl⟩

private lemma expFDeriv_apply_eq_mul_exp_of_commute {x y : B} (hcomm : Commute x y) :
    expFDeriv ℝ x y = y * NormedSpace.exp x := by
  rw [expFDeriv_apply]
  have hterm : ∀ n : ℕ, expFDerivTerm ℝ x n y = y * ((n !⁻¹ : ℝ) • x ^ n) := by
    intro n
    rw [expFDerivTerm_apply]
    have hsum : (∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y * x ^ i) =
        ((n + 1 : ℝ) • (y * x ^ n)) := by
      have hcongr : (∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y * x ^ i) =
          ∑ _ ∈ Finset.range (n + 1), (y * x ^ n) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [(hcomm.pow_left (n - i)).eq, mul_assoc, ← pow_add, Nat.sub_add_cancel hi_le]
      rw [hcongr, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ (n + 1)]
      push_cast
      rfl
    rw [hsum, smul_smul, mul_comm ((n + 1).factorial⁻¹ : ℝ) ((n : ℝ) + 1)]
    have hfac : ((n : ℝ) + 1) * ((n + 1).factorial : ℝ)⁻¹ = (n !⁻¹ : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [hfac, mul_smul_comm]
  simp_rw [hterm]
  rw [((NormedSpace.expSeries_summable' (𝕂 := ℝ) x).hasSum.mul_left y).tsum_eq]
  rw [NormedSpace.exp_eq_tsum ℝ]

private lemma expFDeriv_apply_eq_exp_mul_of_commute {x y : B} (hcomm : Commute x y) :
    expFDeriv ℝ x y = NormedSpace.exp x * y := by
  rw [expFDeriv_apply_eq_mul_exp_of_commute hcomm, (hcomm.symm.exp_right).eq]

private lemma exp_integral_ac_and_deriv {p : ℝ → B} {b : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b)
    (hcomm : ∀ t ∈ Icc 0 b, Commute (p t) (∫ s in (0 : ℝ)..t, p s)) :
    let E : ℝ → B := fun t ↦ NormedSpace.exp (∫ s in (0 : ℝ)..t, p s)
    ContinuousOn E (Icc 0 b) ∧
      (∀ t ∈ Icc 0 b, E t = 1 + ∫ s in (0 : ℝ)..t, p s * E s) ∧
      (∀ t ∈ Icc 0 b, E t = 1 + ∫ s in (0 : ℝ)..t, E s * p s) := by
  intro E
  let P : ℝ → B := fun t ↦ ∫ s in (0 : ℝ)..t, p s
  have hP_ac : AbsolutelyContinuousOnInterval P 0 b :=
    hp.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hP_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt P (p t) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := P) hp.le hp.integrableOn).mpr fun t _ ↦ by simp [P]).2
  have hE_ac : AbsolutelyContinuousOnInterval E 0 b :=
    hP_ac.comp_of_contDiffAt fun x _ ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt.of_le le_top
  have hE_cont : ContinuousOn E (Icc 0 b) := hE_ac.continuousOn'.mono (uIcc_of_le hp.le).symm.subset
  have hE_deriv_left : ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt E (p t * E t) t := by
    filter_upwards [hP_deriv, ae_restrict_mem measurableSet_Icc] with t hPt ht
    exact ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (P t)).comp_hasDerivAt t hPt).congr_deriv
      (expFDeriv_apply_eq_mul_exp_of_commute (hcomm t ht).symm)
  have hE_deriv_right : ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt E (E t * p t) t := by
    filter_upwards [hP_deriv, ae_restrict_mem measurableSet_Icc] with t hPt ht
    exact ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (P t)).comp_hasDerivAt t hPt).congr_deriv
      (expFDeriv_apply_eq_exp_mul_of_commute (hcomm t ht).symm)
  have hEb := isBoundedIntegrableOn_of_continuousOn hp.le hE_cont
  have hE_left := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := E) hp.le (hp.mul hEb).integrableOn).mp ⟨hE_ac, hE_deriv_left⟩
  have hE_right := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := E) hp.le (hEb.mul hp).integrableOn).mp ⟨hE_ac, hE_deriv_right⟩
  have hE0 : E 0 = 1 := by simp [E]
  exact ⟨hE_cont, fun t ht ↦ by simpa only [hE0, Pi.mul_apply] using hE_left t ht,
    fun t ht ↦ by simpa only [hE0, Pi.mul_apply] using hE_right t ht⟩

/-- **Commutative exponential identity for `dysonSeriesLeft` on `[0, b]`**: if `p` is bounded and
integrable on `[0, b]` and `p t` commutes with `∫ s in 0..t, p s` for every `t ∈ [0, b]`, then
`dysonSeriesLeft p t = NormedSpace.exp (∫ s in 0..t, p s)` for all `t ∈ [0, b]`. -/
theorem dysonSeriesLeft_eq_exp_integral_of_commute {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b)
    (hcomm : ∀ t ∈ Icc 0 b, Commute (p t) (∫ s in (0 : ℝ)..t, p s)) (ht : t ∈ Icc 0 b) :
    dysonSeriesLeft p t = NormedSpace.exp (∫ s in (0 : ℝ)..t, p s) := by
  obtain ⟨hE_cont, hE_left, _⟩ := exp_integral_ac_and_deriv hp hcomm
  exact eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn hp
    (continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hp) hE_cont (by simp)
    (fun s hs ↦ by
      simpa only [dysonSeriesLeft_zero] using
        dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hp hs)
    (fun s hs ↦ by
      simpa only [intervalIntegral.integral_same, NormedSpace.exp_zero] using hE_left s hs)
    ht

/-- **Commutative exponential identity for `dysonSeries` on `[0, b]`**: if `p` is bounded and
integrable on `[0, b]` and `p t` commutes with `∫ s in 0..t, p s` for every `t ∈ [0, b]`, then
`dysonSeries p t = NormedSpace.exp (∫ s in 0..t, p s)` for all `t ∈ [0, b]`. -/
theorem dysonSeries_eq_exp_integral_of_commute {p : ℝ → B} {b t : ℝ}
    (hp : IsBoundedIntegrableOn p 0 b)
    (hcomm : ∀ t ∈ Icc 0 b, Commute (p t) (∫ s in (0 : ℝ)..t, p s)) (ht : t ∈ Icc 0 b) :
    dysonSeries p t = NormedSpace.exp (∫ s in (0 : ℝ)..t, p s) := by
  obtain ⟨hE_cont, _, hE_right⟩ := exp_integral_ac_and_deriv hp hcomm
  exact eqOn_of_hasDeriv_mul_right_of_isBoundedIntegrableOn hp
    (continuousOn_dysonSeries_of_isBoundedIntegrableOn hp) hE_cont (by simp)
    (fun s hs ↦ by
      simpa only [dysonSeries_zero] using
        dysonSeries_eq_one_add_integral_of_isBoundedIntegrableOn hp hs)
    (fun s hs ↦ by
      simpa only [intervalIntegral.integral_same, NormedSpace.exp_zero] using hE_right s hs)
    ht

end UniquenessAndReciprocal

end PeanoBaker

/-! ### Matrix Liouville–Jacobi determinant formulas -/

namespace Matrix

section LiouvilleJacobi

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

private lemma isBoundedIntegrableOn_trace {A : ℝ → Matrix n n 𝕜} {a b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A a b) :
    PeanoBaker.IsBoundedIntegrableOn (fun s ↦ (A s).trace) a b :=
  hA.clm_comp
    ({ toLinearMap := (Matrix.traceLinearMap n 𝕜 𝕜).restrictScalars ℝ
       cont := continuous_id.matrix_trace } : Matrix n n 𝕜 →L[ℝ] 𝕜)

/-- Trace commutes with interval integration on subintervals of `[a, b]` for bounded
integrable matrix paths. -/
theorem trace_intervalIntegral {A : ℝ → Matrix n n 𝕜} {a b c d : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    (∫ s in c..d, A s).trace = ∫ s in c..d, (A s).trace :=
  (intervalIntegral_clm_comp (hA.intervalIntegrable_of_mem hc hd)
    ((Matrix.traceLinearMap n 𝕜 𝕜).restrictScalars ℝ) continuous_id.matrix_trace).symm

variable [DecidableEq n]

private lemma det_dyson_integral_eq {A X : ℝ → Matrix n n 𝕜} {b : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b)
    (hX_ac : AbsolutelyContinuousOnInterval X 0 b) (hX_0 : X 0 = 1)
    (hX_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 b),
      HasDerivAt (fun r ↦ (X r).det) ((A s).trace * (X s).det) s)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    (X t).det = NormedSpace.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  have htr := isBoundedIntegrableOn_trace hA
  have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (X s).det) 0 b :=
    hX_ac.comp_of_contDiffAt fun _ _ ↦
      ((Matrix.contDiff_det (𝕜 := 𝕜) (n := n) (r := 1)).restrict_scalars ℝ).contDiffAt
  have hφ_cont : ContinuousOn (fun s ↦ (X s).det) (Icc 0 b) :=
    hφ_ac.continuousOn'.mono (uIcc_of_le hA.le).symm.subset
  have hφb := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hA.le hφ_cont
  have hφ_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun s ↦ (X s).det) hA.le (htr.mul hφb).integrableOn).mp ⟨hφ_ac, hX_deriv⟩
  have htr_eq : ∀ s ∈ Icc 0 b,
      TauCeti.dysonSeriesLeft (fun r ↦ (A r).trace) s =
        NormedSpace.exp (∫ r in (0 : ℝ)..s, (A r).trace) :=
    fun s hs ↦ PeanoBaker.dysonSeriesLeft_eq_exp_integral_of_commute htr
      (fun _ _ ↦ Commute.all _ _) hs
  rw [← htr_eq t ht]
  exact PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn htr hφ_cont
    (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn htr) (by simp [hX_0])
    (fun s hs ↦ by simpa only [hX_0, Matrix.det_one, Pi.mul_apply] using hφ_int s hs)
    (fun s hs ↦ by
      simpa only [TauCeti.dysonSeriesLeft_zero] using
        PeanoBaker.dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn htr hs)
    ht

/-- **Matrix Liouville–Jacobi theorem for `dysonSeriesLeft` on `[0, b]`**: for a bounded
integrable path `A : ℝ → Matrix n n 𝕜`, every `t ∈ [0, b]` satisfies
`(dysonSeriesLeft A t).det = NormedSpace.exp (∫ s in 0..t, (A s).trace)`. -/
theorem det_dysonSeriesLeft_of_isBoundedIntegrableOn {A : ℝ → Matrix n n 𝕜} {b t : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (ht : t ∈ Icc 0 b) :
    (TauCeti.dysonSeriesLeft A t).det = NormedSpace.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 b),
      HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft A r).det)
        ((A s).trace * (TauCeti.dysonSeriesLeft A s).det) s := by
    filter_upwards [PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hA] with s hs
    refine (((Matrix.differentiable_det (TauCeti.dysonSeriesLeft A s)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s hs).congr_deriv ?_
    change fderiv 𝕜 Matrix.det (TauCeti.dysonSeriesLeft A s) (A s * TauCeti.dysonSeriesLeft A s) = _
    rw [Matrix.fderiv_det_apply_adjugate, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((TauCeti.dysonSeriesLeft A s).adjugate * A s), ← Matrix.mul_assoc,
      Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      mul_comm]
  exact det_dyson_integral_eq hA (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hA)
    (TauCeti.dysonSeriesLeft_zero A) hderiv ht

/-- **Matrix Liouville–Jacobi theorem for `dysonSeries` on `[0, b]`**: for a bounded integrable
path `A : ℝ → Matrix n n 𝕜`, every `t ∈ [0, b]` satisfies
`(dysonSeries A t).det = NormedSpace.exp (∫ s in 0..t, (A s).trace)`. -/
theorem det_dysonSeries_of_isBoundedIntegrableOn {A : ℝ → Matrix n n 𝕜} {b t : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (ht : t ∈ Icc 0 b) :
    (TauCeti.dysonSeries A t).det = NormedSpace.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 b),
      HasDerivAt (fun r ↦ (TauCeti.dysonSeries A r).det)
        ((A s).trace * (TauCeti.dysonSeries A s).det) s := by
    filter_upwards [PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hA] with s hs
    refine (((Matrix.differentiable_det (TauCeti.dysonSeries A s)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s hs).congr_deriv ?_
    change fderiv 𝕜 Matrix.det (TauCeti.dysonSeries A s) (TauCeti.dysonSeries A s * A s) = _
    rw [Matrix.fderiv_det_apply_adjugate, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  exact det_dyson_integral_eq hA (PeanoBaker.absolutelyContinuousOnInterval_dysonSeries hA)
    (TauCeti.dysonSeries_zero A) hderiv ht

/-- **Determinant of the exponential of a matrix integral**: for a bounded integrable path
`A : ℝ → Matrix n n 𝕜` on `[0, b]` and `t ∈ [0, b]`,
`(NormedSpace.exp (∫ s in 0..t, A s)).det = NormedSpace.exp (∫ s in 0..t, (A s).trace)`. -/
theorem det_exp_integral_eq {A : ℝ → Matrix n n 𝕜} {b t : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (ht : t ∈ Icc 0 b) :
    (NormedSpace.exp (∫ s in (0 : ℝ)..t, A s)).det =
      NormedSpace.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  rw [Matrix.det_exp, trace_intervalIntegral hA (left_mem_Icc.mpr hA.le) ht]

/-- Determinant of the exponential of a matrix integral expressed via the trace of the integral. -/
theorem det_exp_integral_eq_trace (A : ℝ → Matrix n n 𝕜) (a t : ℝ) :
    (NormedSpace.exp (∫ s in a..t, A s)).det = NormedSpace.exp ((∫ s in a..t, A s).trace) :=
  Matrix.det_exp _

end LiouvilleJacobi

/-! ### Concrete nontrivial `2 × 2` witnesses -/

section Witnesses

/-- Discontinuous `2 × 2` diagonal indicator path `1_{[0, 1]}(t) · diag(1, 2)` on `ℝ`. -/
@[expose] def discontinuousDiagIndicatorPath (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Icc (0 : ℝ) 1).indicator
    (fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (1 : ℝ) else 2 else 0) t

/-- Entrywise evaluation of `Matrix.discontinuousDiagIndicatorPath`. -/
@[simp, grind =]
theorem discontinuousDiagIndicatorPath_apply (t : ℝ) (i j : Fin 2) :
    discontinuousDiagIndicatorPath t i j =
      if t ∈ Icc (0 : ℝ) 1 then
        if i = j then if i = 0 then (1 : ℝ) else 2 else 0
      else 0 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [discontinuousDiagIndicatorPath, ht]

/-- `Matrix.discontinuousDiagIndicatorPath` is bounded and integrable on `[0, 2]`. -/
theorem isBoundedIntegrableOn_discontinuousDiag :
    PeanoBaker.IsBoundedIntegrableOn discontinuousDiagIndicatorPath 0 2 := by
  rw [PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise]
  refine ⟨by norm_num, fun i j ↦ ⟨by norm_num, ?_, 2, fun t _ ↦ ?_⟩⟩
  · have hmeas : Measurable (fun t : ℝ ↦ discontinuousDiagIndicatorPath t i j) := by
      have hfun : (fun t : ℝ ↦ discontinuousDiagIndicatorPath t i j) =
          (Icc (0 : ℝ) 1).indicator
            (fun _ ↦ if i = j then if i = 0 then (1 : ℝ) else 2 else 0) := by
        ext t
        by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [ht]
      rw [hfun]
      exact measurable_const.indicator measurableSet_Icc
    exact IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable 2
      (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> fin_cases i <;> fin_cases j <;> simp [ht])
  · by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> fin_cases i <;> fin_cases j <;> simp [ht]

/-- `Matrix.discontinuousDiagIndicatorPath` is not continuous on `[0, 2]`. -/
theorem not_continuousOn_discontinuousDiag :
    ¬ ContinuousOn discontinuousDiagIndicatorPath (Icc 0 2) := by
  intro hcont
  have heval : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have hev : ContinuousWithinAt (fun t ↦ discontinuousDiagIndicatorPath t 0 0) (Icc 0 2) 1 :=
    heval.continuousAt.comp_continuousWithinAt (hcont 1 (by norm_num))
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝[Icc (0 : ℝ) 2] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ?_)
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      exact ⟨by positivity, by linarith⟩
  have htend := hev.tendsto.comp hseq
  have hzero : ∀ n : ℕ, discontinuousDiagIndicatorPath (1 + 1 / ((n : ℝ) + 2)) 0 0 = 0 := by
    intro n
    have hnot : (1 : ℝ) + 1 / ((n : ℝ) + 2) ∉ Icc (0 : ℝ) 1 := fun hmem ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith [hmem.2]
    rw [discontinuousDiagIndicatorPath_apply, ite_eq_right (fun h ↦ absurd h hnot)]
  have htend' :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (discontinuousDiagIndicatorPath 1 0 0)) :=
    htend.congr fun n ↦ hzero n
  have h10 : (0 : ℝ) = 1 := by
    have hval := tendsto_const_nhds_iff.mp htend'
    have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rw [discontinuousDiagIndicatorPath_apply] at hval
    simp only [eq_true hmem1, Fin.isValue, ↓reduceIte] at hval
    exact hval
  norm_num at h10

/-- On `[0, 2]`, `discontinuousDiagIndicatorPath` satisfies the Liouville–Jacobi determinant
formula `(dysonSeriesLeft A 2).det = Real.exp 3 ≠ 1` and the reciprocal identities. -/
theorem det_dysonSeriesLeft_discontinuousDiag :
    (TauCeti.dysonSeriesLeft discontinuousDiagIndicatorPath 2).det = Real.exp 3 ∧
      (TauCeti.dysonSeriesLeft discontinuousDiagIndicatorPath 2).det ≠ 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 2,
        TauCeti.dysonSeries (-discontinuousDiagIndicatorPath) t *
            TauCeti.dysonSeriesLeft discontinuousDiagIndicatorPath t = 1 ∧
          TauCeti.dysonSeriesLeft discontinuousDiagIndicatorPath t *
            TauCeti.dysonSeries (-discontinuousDiagIndicatorPath) t = 1 := by
  have hbp := isBoundedIntegrableOn_discontinuousDiag
  have htr : (∫ s in (0 : ℝ)..2, (discontinuousDiagIndicatorPath s).trace) = 3 := by
    have hfun : (fun s : ℝ ↦ (discontinuousDiagIndicatorPath s).trace) =
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ (3 : ℝ)) := by
      ext s
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · simp [Matrix.trace, hs]; norm_num
      · simp [Matrix.trace, hs]
    rw [hfun, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      MeasureTheory.setIntegral_indicator measurableSet_Icc,
      MeasureTheory.setIntegral_const, smul_eq_mul,
      show Ioc (0 : ℝ) 2 ∩ Icc 0 1 = Ioc 0 1 by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h1.le, h2⟩⟩⟩,
      Real.volume_real_Ioc_of_le zero_le_one]
    norm_num
  have hdet := Matrix.det_dysonSeriesLeft_of_isBoundedIntegrableOn hbp
    (by norm_num : (2 : ℝ) ∈ Icc 0 2)
  rw [htr, ← Real.exp_eq_exp_ℝ] at hdet
  refine ⟨hdet, ?_, fun t ht ↦
    ⟨PeanoBaker.dysonSeries_neg_mul_dysonSeriesLeft_of_isBoundedIntegrableOn hbp ht,
     PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hbp ht⟩⟩
  rw [hdet]
  exact ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))

/-- Continuous non-commuting `2 × 2` matrix path `[[1, 2t - 1], [0, 0]]` on `ℝ`. -/
@[expose] def nonCommutingUpperPath (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then (1 : ℝ) else 2 * t - 1 else 0

/-- Entrywise evaluation of `Matrix.nonCommutingUpperPath`. -/
@[simp, grind =]
theorem nonCommutingUpperPath_apply (t : ℝ) (i j : Fin 2) :
    nonCommutingUpperPath t i j =
      if i = 0 then if j = 0 then (1 : ℝ) else 2 * t - 1 else 0 := rfl

private def nonCommutingUpperSol (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then Real.exp t else Real.exp t - 2 * t - 1
    else if j = 0 then 0 else 1

/-- Sharpness witness for commutativity: for the continuous non-commuting path
`nonCommutingUpperPath` on `[0, 1]`,
`dysonSeriesLeft A 1 ≠ NormedSpace.exp (∫ s in 0..1, A s)`. -/
theorem dysonSeriesLeft_nonCommutingUpperPath_ne_exp_integral :
    Continuous nonCommutingUpperPath ∧
      TauCeti.dysonSeriesLeft nonCommutingUpperPath 1 ≠
        NormedSpace.exp (∫ s in (0 : ℝ)..1, nonCommutingUpperPath s) := by
  have hcont : Continuous nonCommutingUpperPath := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [nonCommutingUpperPath_apply, hi, hj, ite_true, ite_false] <;> fun_prop
  refine ⟨hcont, ?_⟩
  have hbp := PeanoBaker.isBoundedIntegrableOn_of_continuousOn zero_le_one hcont.continuousOn
  have hY_cont : ContinuousOn nonCommutingUpperSol (Icc 0 1) := by
    refine Continuous.continuousOn (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [nonCommutingUpperSol, Matrix.of_apply, hi, hj, ite_true, ite_false] <;> fun_prop
  have hY_deriv : ∀ t : ℝ,
      HasDerivAt nonCommutingUpperSol (nonCommutingUpperPath t * nonCommutingUpperSol t) t := by
    intro t
    have hentry : ∀ i j : Fin 2,
        HasDerivAt (fun s ↦ nonCommutingUpperSol s i j)
          ((nonCommutingUpperPath t * nonCommutingUpperSol t) i j) t := by
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [nonCommutingUpperSol, Matrix.mul_apply] using Real.hasDerivAt_exp t
      · have hd := ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).const_mul 2)).sub
          (hasDerivAt_const t 1)
        refine hd.congr_deriv ?_
        simp [nonCommutingUpperSol, Matrix.mul_apply]
        ring
      · simpa [nonCommutingUpperSol, Matrix.mul_apply] using hasDerivAt_const t (0 : ℝ)
      · simpa [nonCommutingUpperSol, Matrix.mul_apply] using hasDerivAt_const t (1 : ℝ)
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hentry i j
  have hY_int : ∀ t ∈ Icc (0 : ℝ) 1,
      nonCommutingUpperSol t = nonCommutingUpperSol 0 +
        ∫ s in (0 : ℝ)..t, nonCommutingUpperPath s * nonCommutingUpperSol s := by
    intro t ht
    have hmul := PeanoBaker.isBoundedIntegrableOn_of_continuousOn zero_le_one
      (hcont.continuousOn.mul hY_cont)
    have hint := hmul.intervalIntegrable_of_mem (left_mem_Icc.mpr zero_le_one) ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hY_deriv s) hint]
    abel
  have hY0 : nonCommutingUpperSol 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nonCommutingUpperSol]
  have hsol_eq : TauCeti.dysonSeriesLeft nonCommutingUpperPath 1 = nonCommutingUpperSol 1 :=
    PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn hbp
      (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hbp) hY_cont
      (by simp [hY0])
      (fun t ht ↦ by
        simpa only [TauCeti.dysonSeriesLeft_zero] using
          PeanoBaker.dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn hbp ht)
      (fun t ht ↦ hY_int t ht) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  have hint_A : (∫ s in (0 : ℝ)..1, nonCommutingUpperPath s) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
    ext i j
    have hev := (intervalIntegral_clm_comp hbp.intervalIntegrable
      { toFun := fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ((continuous_apply j).comp (continuous_apply i))).symm
    change (∫ s in (0 : ℝ)..1, nonCommutingUpperPath s) i j =
      ∫ s in (0 : ℝ)..1, nonCommutingUpperPath s i j at hev
    rw [hev]
    fin_cases i <;> fin_cases j
    · simp
    · have h01 : (∫ s in (0 : ℝ)..1, (2 * s - 1)) = 0 := by
        have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 - x) (2 * s - 1) s := fun s ↦ by
          simpa using ((hasDerivAt_pow 2 s).fun_sub (hasDerivAt_id s))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        norm_num
      simpa using h01
    · simp
    · simp
  rw [hsol_eq, hint_A, Matrix.exp_diagonal]
  intro hbad
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hbad
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [nonCommutingUpperSol, Matrix.of_apply, Fin.isValue, h10, ↓reduceIte] at h01
  rw [Matrix.diagonal_apply_ne _ h10.symm] at h01
  linarith [Real.exp_one_lt_d9]

end Witnesses

end Matrix

end
