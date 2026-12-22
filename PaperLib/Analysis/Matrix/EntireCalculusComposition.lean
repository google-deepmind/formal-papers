/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.EntireCalculus
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast

/-!
# Multiplicativity, Uniform Continuity, Composition, and Jordan Formulas for `Matrix.entireEval`

This module extends `PaperLib.Analysis.Matrix.EntireCalculus` for the power-series matrix
functional calculus `Matrix.entireEval` on arbitrary finite index types `ι` (`[Fintype ι]`,
`[DecidableEq ι]`) under standard Lean axioms:

1. **Norm summability and linearity extensions**:
   * `Matrix.summable_norm_entireCoeff_smul_pow`: absolute summability in the `L∞` operator norm.
   * `Matrix.entireEval_neg`, `Matrix.entireEval_fun_neg`, `Matrix.entireEval_finset_sum`:
     negation and finite-sum linearity on `Matrix ι ι ℂ`.
2. **Multiplicativity and scalar scaling**:
   * `Matrix.entireEval_mul`, `Matrix.entireEval_fun_mul`, `Matrix.entireEval_pow_fn`:
     Banach-algebra Cauchy product `(f * g)(A) = f(A) * g(A)` and natural powers.
   * `Matrix.entireEval_comp_const_mul`: dilation law `entireEval (fun z ↦ f (c * z)) A =
     entireEval f (c • A)`.
3. **Uniform convergence continuity and composition law**:
   * `Matrix.tendsto_entireEval_of_tendstoUniformlyOn_closedBall`: uniform convergence of entire
     functions on `Metric.closedBall (0 : ℂ) (‖A‖ + 1)` implies norm convergence of `entireEval`.
   * `Matrix.entireEval_comp`: composition law `(g ∘ f)(A) = g(f(A))` for entire `f, g : ℂ → ℂ`.
4. **Bridges to `Matrix.upperJordanBlock` and `Matrix.sigmaBlockDiag`**:
   * `Matrix.entireEval_upperJordanBlock_eq_sum`, `Matrix.entireEval_upperJordanBlock_apply`:
     Taylor-polynomial and entrywise formulas on `Matrix.upperJordanBlock`.
   * `Matrix.entireEval_sigmaBlockDiag`: commutation with flattened block-diagonal sums.

## Main declarations

* `Matrix.summable_norm_entireCoeff_smul_pow`
* `Matrix.entireEval_neg`, `Matrix.entireEval_fun_neg`, `Matrix.entireEval_finset_sum`
* `Matrix.entireEval_mul`, `Matrix.entireEval_fun_mul`, `Matrix.entireEval_pow_fn`
* `Matrix.entireEval_comp_const_mul`
* `Matrix.tendsto_entireEval_of_tendstoUniformlyOn_closedBall`, `Matrix.entireEval_comp`
* `Matrix.entireEval_upperJordanBlock_eq_sum`, `Matrix.entireEval_upperJordanBlock_apply`,
  `Matrix.entireEval_sigmaBlockDiag`

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Matrix

open Filter Finset MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Operator Nat Real

section GeneralIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_pow_le_norm_pow_all (A : Matrix ι ι ℂ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  cases k with
  | zero =>
    by_cases hι : Nonempty ι
    · simp
    · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
      simp [Subsingleton.elim (1 : Matrix ι ι ℂ) 0]
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

/-- Absolute summability of `fun m ↦ ‖Complex.entireCoeff f m • A ^ m‖` in the `L∞` operator
norm for any entire `f : ℂ → ℂ` and square complex matrix `A : Matrix ι ι ℂ`. -/
theorem summable_norm_entireCoeff_smul_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (A : Matrix ι ι ℂ) :
    Summable fun m : ℕ ↦ ‖Complex.entireCoeff f m • A ^ m‖ := by
  have hmaj : Summable fun m : ℕ ↦ ‖Complex.entireCoeff f m‖ * ‖A‖ ^ m :=
    hf.summable_norm_entireCoeff_mul_pow ‖A‖
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_norm_pow_all A m) (norm_nonneg _)

/-- Negation under `Matrix.entireEval`. -/
theorem entireEval_neg (f : ℂ → ℂ) (A : Matrix ι ι ℂ) :
    entireEval (-f) A = -entireEval f A := by
  rw [entireEval_def, entireEval_def, ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  have hcoeff : Complex.entireCoeff (-f) m = -Complex.entireCoeff f m := by
    rw [Complex.entireCoeff_def, Complex.entireCoeff_def, iteratedDeriv_neg, neg_div]
  rw [hcoeff, neg_smul]

/-- Pointwise negation under `Matrix.entireEval`. -/
theorem entireEval_fun_neg (f : ℂ → ℂ) (A : Matrix ι ι ℂ) :
    entireEval (fun z ↦ -f z) A = -entireEval f A :=
  entireEval_neg f A

/-- Finite-sum linearity of `Matrix.entireEval` for entire functions. -/
theorem entireEval_finset_sum {κ : Type*} (s : Finset κ) {f : κ → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (A : Matrix ι ι ℂ) :
    entireEval (∑ i ∈ s, f i) A = ∑ i ∈ s, entireEval (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact entireEval_zero A
  | insert a s ha ih =>
    have hs_fun : (∑ i ∈ s, f i) = fun z ↦ ∑ i ∈ s, f i z := by
      ext z; simp
    have hs_diff : Differentiable ℂ (∑ i ∈ s, f i) := by
      rw [hs_fun]
      exact fun z ↦ DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) z
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      entireEval_add (hf a (Finset.mem_insert_self a s)) hs_diff A,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Multiplicativity of `Matrix.entireEval`** for entire functions `f, g : ℂ → ℂ` on any finite
index type `ι`, proved via the Cauchy product in the Banach algebra `Matrix ι ι ℂ`. -/
theorem entireEval_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (A : Matrix ι ι ℂ) :
    entireEval (f * g) A = entireEval f A * entireEval g A := by
  let u : ℕ → Matrix ι ι ℂ := fun k ↦ Complex.entireCoeff f k • A ^ k
  let v : ℕ → Matrix ι ι ℂ := fun k ↦ Complex.entireCoeff g k • A ^ k
  have hcauchy : (∑' k : ℕ, u k) * (∑' k : ℕ, v k) =
      ∑' m : ℕ, ∑ i ∈ Finset.range (m + 1), u i * v (m - i) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_entireCoeff_smul_pow hf A) (summable_norm_entireCoeff_smul_pow hg A)
  rw [entireEval_def, entireEval_def, entireEval_def, hcauchy]
  refine tsum_congr fun m ↦ ?_
  have hderiv : iteratedDeriv m (f * g) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0 :=
    iteratedDeriv_mul (hf.contDiff (n := (m : ℕ))).contDiffAt
      (hg.contDiff (n := (m : ℕ))).contDiffAt
  rw [Complex.entireCoeff_def, hderiv, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : A ^ i * A ^ (m - i) = A ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' him]
  have hchoose : (Nat.choose m i : ℂ) / (m.factorial : ℂ) =
      (i.factorial : ℂ)⁻¹ * ((m - i).factorial : ℂ)⁻¹ := by
    have hnat : ((Nat.choose m i * i.factorial * (m - i).factorial : ℕ) : ℂ) =
        ((m.factorial : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
    have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmi0 : ((m - i).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast at hnat
    by_cases hc0 : (Nat.choose m i : ℂ) = 0
    · rw [hc0, zero_mul, zero_mul] at hnat
      exact absurd hnat.symm hm0
    · rw [← hnat]
      field_simp [hc0, hi0, hmi0]
  simp only [u, v, smul_mul_smul_comm, hpow, Complex.entireCoeff_def]
  congr 1
  calc
    (Nat.choose m i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0 / (m.factorial : ℂ)
        = ((Nat.choose m i : ℂ) / (m.factorial : ℂ)) *
            (iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0) := by ring
    _ = ((i.factorial : ℂ)⁻¹ * ((m - i).factorial : ℂ)⁻¹) *
          (iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0) := by rw [hchoose]
    _ = (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (m - i) g 0 / ((m - i).factorial : ℂ)) := by ring

/-- Pointwise multiplicativity of `Matrix.entireEval` for entire functions. -/
theorem entireEval_fun_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (A : Matrix ι ι ℂ) :
    entireEval (fun z ↦ f z * g z) A = entireEval f A * entireEval g A :=
  entireEval_mul hf hg A

/-- Natural-number powers commute with `Matrix.entireEval` for any entire function `f : ℂ → ℂ`. -/
theorem entireEval_pow_fn {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ) (A : Matrix ι ι ℂ) :
    entireEval (fun z ↦ f z ^ m) A = entireEval f A ^ m := by
  induction m with
  | zero =>
    simp [Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    have hpow_fn : (fun z ↦ f z ^ (m + 1)) = f ^ m * f := by
      ext z; simp [pow_succ]
    have hpow_m : f ^ m = fun z ↦ f z ^ m := rfl
    rw [hpow_fn, entireEval_mul (hf.pow m) hf A, hpow_m, ih, pow_succ]

/-- Dilation law for `Matrix.entireEval`: evaluating `fun z ↦ f (c * z)` at `A` equals
evaluating `f` at `c • A`. -/
theorem entireEval_comp_const_mul (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (A : Matrix ι ι ℂ) :
    entireEval (fun z ↦ f (c * z)) A = entireEval f (c • A) := by
  rw [entireEval_def, entireEval_def]
  refine tsum_congr fun m ↦ ?_
  have hdm : iteratedDeriv m (fun z ↦ f (c * z)) 0 = c ^ m * iteratedDeriv m f 0 := by
    have h := congrFun (iteratedDeriv_comp_const_mul (hf.contDiff (n := (m : ℕ))) c) 0
    simpa using h
  rw [Complex.entireCoeff_def, Complex.entireCoeff_def, hdm, smul_pow, smul_smul]
  congr 1
  ring

private lemma norm_entireCoeff_le_of_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r C : ℝ} (hr : 0 < r) (hC : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ C) (k : ℕ) :
    ‖Complex.entireCoeff f k‖ ≤ C / r ^ k := by
  have hdiff_ball : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r) := hf.differentiableOn
  have hcauchy := hdiff_ball.circleIntegral_one_div_sub_center_pow_smul hr k
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero]
  have hcoeff : Complex.entireCoeff f k =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), (z ^ (k + 1))⁻¹ * f z := by
    have h1 := congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·) hcauchy
    simp only [sub_zero, one_mul, smul_eq_mul, div_eq_mul_inv] at h1
    have hrhs : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ((2 * Real.pi * Complex.I * (k.factorial : ℂ)⁻¹) * iteratedDeriv k f 0) =
        Complex.entireCoeff f k := by
      rw [Complex.entireCoeff_def, div_eq_mul_inv]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul, mul_comm]
    exact hrhs.symm.trans h1.symm
  rw [hcoeff]
  calc
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), (z ^ (k + 1))⁻¹ * f z‖
        ≤ r * ((r ^ (k + 1))⁻¹ * C) := by
          refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
            fun z hz ↦ ?_
          have hznorm : ‖z‖ = r := by simpa using mem_sphere_iff_norm.mp hz
          rw [norm_mul, norm_inv, norm_pow, hznorm]
          exact mul_le_mul_of_nonneg_left (hC z hz) (by positivity)
    _ = C / r ^ k := by
          rw [pow_succ', mul_inv]
          field_simp [hr.ne']

/-- Uniform convergence of entire functions on `Metric.closedBall (0 : ℂ) (‖A‖ + 1)` implies
convergence of `Matrix.entireEval · A` in `Matrix ι ι ℂ`. -/
theorem tendsto_entireEval_of_tendstoUniformlyOn_closedBall {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ N, Differentiable ℂ (F N)) (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ)
    (hunif : TendstoUniformlyOn F f atTop (Metric.closedBall (0 : ℂ) (‖A‖ + 1))) :
    Tendsto (fun N ↦ entireEval (F N) A) atTop (𝓝 (entireEval f A)) := by
  let r : ℝ := ‖A‖ + 1
  have hr : 0 < r := by positivity
  let q : ℝ := ‖A‖ / r
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one hr]; linarith
  have hgeom : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq0 hq1
  have hgeom_sum : ∑' k : ℕ, q ^ k = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  change Tendsto (fun N ↦ entireEval (F N) A) atTop
    (@nhds _ (Matrix.linftyOpTopologicalSpace _ _ _) (entireEval f A))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε * (1 - q) / 2
  have hδ : 0 < δ := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif δ hδ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, ← entireEval_sub (hF N) hf A]
  have hbound : ∀ k : ℕ, ‖Complex.entireCoeff (F N - f) k • A ^ k‖ ≤ δ * q ^ k := by
    intro k
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖(F N - f) z‖ ≤ δ := fun z hz ↦ by
      have hmem : z ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hz
      rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
      exact (hN₀ N hN z hmem).le
    have hcauchy := norm_entireCoeff_le_of_sphere ((hF N).sub hf) hr hsphere k
    calc
      ‖Complex.entireCoeff (F N - f) k • A ^ k‖
          = ‖Complex.entireCoeff (F N - f) k‖ * ‖A ^ k‖ := norm_smul _ _
      _ ≤ (δ / r ^ k) * ‖A‖ ^ k := by
          gcongr
          exact norm_pow_le_norm_pow_all A k
      _ = δ * q ^ k := by simp only [q, div_pow]; ring
  have hsum_le : ‖entireEval (F N - f) A‖ ≤ ∑' k : ℕ, δ * q ^ k := by
    rw [entireEval_def]
    calc
      ‖∑' m : ℕ, Complex.entireCoeff (F N - f) m • A ^ m‖
          ≤ ∑' k : ℕ, ‖Complex.entireCoeff (F N - f) k • A ^ k‖ :=
            norm_tsum_le_tsum_norm (summable_norm_entireCoeff_smul_pow ((hF N).sub hf) A)
      _ ≤ ∑' k : ℕ, δ * q ^ k :=
            Summable.tsum_le_tsum hbound (summable_norm_entireCoeff_smul_pow ((hF N).sub hf) A)
              (hgeom.mul_left δ)
  calc
    ‖entireEval (F N - f) A‖ ≤ ∑' k : ℕ, δ * q ^ k := hsum_le
    _ = δ * (1 - q)⁻¹ := by rw [tsum_mul_left, hgeom_sum]
    _ = ε / 2 := by dsimp [δ]; field_simp [h1q.ne']
    _ < ε := half_lt_self hε

/-- **Composition law for `Matrix.entireEval`**: for any entire functions `f, g : ℂ → ℂ` and any
square complex matrix `A : Matrix ι ι ℂ`, `entireEval (g ∘ f) A = entireEval g (entireEval f A)`. -/
theorem entireEval_comp {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (A : Matrix ι ι ℂ) :
    entireEval (g ∘ f) A = entireEval g (entireEval f A) := by
  let B : Matrix ι ι ℂ := entireEval f A
  let P : ℕ → Polynomial ℂ := fun N ↦
    ∑ m ∈ Finset.range N, Polynomial.monomial m (Complex.entireCoeff g m)
  have hP_apply (N : ℕ) (z : ℂ) :
      (P N).eval (f z) = ∑ m ∈ Finset.range N, Complex.entireCoeff g m * f z ^ m := by
    dsimp [P]
    change Polynomial.evalRingHom (f z)
      (∑ m ∈ Finset.range N, Polynomial.monomial m (Complex.entireCoeff g m)) = _
    rw [map_sum]
    simp [Polynomial.eval_monomial]
  have hP_eval (N : ℕ) : entireEval ((P N).eval ∘ f) A = Polynomial.aeval B (P N) := by
    have hcomp_eq : ((P N).eval ∘ f) =
        ∑ m ∈ Finset.range N, fun z ↦ Complex.entireCoeff g m * f z ^ m := by
      ext z
      simp [hP_apply]
    rw [hcomp_eq, entireEval_finset_sum]
    · simp only [P, map_sum, Polynomial.aeval_monomial]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfm : Differentiable ℂ (fun z ↦ f z ^ m) := hf.pow m
      have hsmul_fn : (fun z ↦ Complex.entireCoeff g m * f z ^ m) =
          Complex.entireCoeff g m • (fun z ↦ f z ^ m) := rfl
      rw [hsmul_fn, entireEval_smul, entireEval_pow_fn hf m A, Algebra.smul_def]
    · intro m _
      exact (hf.pow m).const_mul _
  have htend_rhs : Tendsto (fun N ↦ Polynomial.aeval B (P N)) atTop (𝓝 (entireEval g B)) := by
    have hsum := (hasSum_entireEval hg B).tendsto_sum_nat
    refine hsum.congr fun N ↦ ?_
    simp [P, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
  have hunif : TendstoUniformlyOn (fun N z ↦ (P N).eval (f z)) (g ∘ f) atTop
      (Metric.closedBall (0 : ℂ) (‖A‖ + 1)) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (‖A‖ + 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    let M' : ℝ := max M 0
    have hM'0 : 0 ≤ M' := le_max_right M 0
    have hsum_M : Summable fun m : ℕ ↦ ‖Complex.entireCoeff g m‖ * M' ^ m :=
      hg.summable_norm_entireCoeff_mul_pow M'
    have hu0_fin : TendstoUniformlyOn
        (fun (t : Finset ℕ) (z : ℂ) ↦ ∑ m ∈ t, Complex.entireCoeff g m * f z ^ m)
        (fun z : ℂ ↦ ∑' m : ℕ, Complex.entireCoeff g m * f z ^ m)
        atTop (Metric.closedBall (0 : ℂ) (‖A‖ + 1)) :=
      tendstoUniformlyOn_tsum hsum_M fun m z hz ↦ by
        have hfz : ‖f z‖ ≤ M' := (hM z hz).trans (le_max_left M 0)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfz m) (norm_nonneg _)
    have hu0 : TendstoUniformlyOn
        (fun N z ↦ ∑ m ∈ Finset.range N, Complex.entireCoeff g m * f z ^ m)
        (fun z ↦ ∑' m : ℕ, Complex.entireCoeff g m * f z ^ m)
        atTop (Metric.closedBall (0 : ℂ) (‖A‖ + 1)) :=
      fun u hu ↦ tendsto_finset_range.eventually (hu0_fin u hu)
    have hlim : EqOn
        (fun z ↦ ∑' m : ℕ, Complex.entireCoeff g m * f z ^ m)
        (g ∘ f) (Metric.closedBall (0 : ℂ) (‖A‖ + 1)) := by
      intro z _
      exact (hg.hasSum_entireCoeff (f z)).tsum_eq
    refine (hu0.congr_right hlim).congr (Filter.Eventually.of_forall fun N ↦ ?_)
    intro z _
    exact (hP_apply N z).symm
  have hP_diff (N : ℕ) : Differentiable ℂ (fun z ↦ (P N).eval (f z)) := by
    have hpe : (fun z ↦ (P N).eval (f z)) =
        fun z ↦ ∑ m ∈ Finset.range N, Complex.entireCoeff g m * f z ^ m := by
      ext z
      exact hP_apply N z
    rw [hpe]
    exact fun z ↦ DifferentiableAt.fun_sum fun m _ ↦ ((hf.pow m).const_mul _).differentiableAt
  have htend_lhs := tendsto_entireEval_of_tendstoUniformlyOn_closedBall
    hP_diff (hg.comp hf) A hunif
  change Tendsto (fun N ↦ entireEval ((P N).eval ∘ f) A) atTop (𝓝 (entireEval (g ∘ f) A))
    at htend_lhs
  simp_rw [hP_eval] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

end GeneralIndex

section JordanAndSigma

/-- Entrywise Taylor jet formula for `Matrix.entireEval f (Matrix.upperJordanBlock k a)`:
the `(i, j)` entry is `iteratedDeriv (j - i) f a / (j - i)!` for `i ≤ j` and `0` below the
diagonal. -/
theorem entireEval_upperJordanBlock_apply {k : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) (i j : Fin k) :
    entireEval f (upperJordanBlock k a) i j =
      if (i : ℕ) ≤ j then
        iteratedDeriv ((j : ℕ) - (i : ℕ)) f a / (((j : ℕ) - (i : ℕ)).factorial : ℂ)
      else 0 := by
  rw [upperJordanBlock_eq_algebraMap_add]
  exact entireEval_add_superdiagonalShift_apply hf a i j

private lemma superdiagonalShift_pow_apply_c (k r : ℕ) (i j : Fin k) :
    ((TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) ^ r) i j =
      if (j : ℕ) = (i : ℕ) + r then 1 else 0 := by
  rw [PaperLib.Matrix.superdiagonalShift_pow_apply]
  simp [eq_comm]

/-- Polynomial shift sum formula for `Matrix.entireEval f (Matrix.upperJordanBlock k a)`:
the series truncates to `∑ r ∈ Finset.range k, (iteratedDeriv r f a / r!) • shift ^ r`. -/
theorem entireEval_upperJordanBlock_eq_sum {k : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) :
    entireEval f (upperJordanBlock k a) =
      ∑ r ∈ Finset.range k,
        (iteratedDeriv r f a / (r.factorial : ℂ)) • TauCeti.superdiagonalShift k ^ r := by
  ext i j
  rw [entireEval_upperJordanBlock_apply hf a i j, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, superdiagonalShift_pow_apply_c]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp only [hij, ↓reduceIte]
    have hr_lt : (j : ℕ) - (i : ℕ) < k := by omega
    rw [eq_comm, Finset.sum_eq_single ((j : ℕ) - (i : ℕ))]
    · have heq : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
      rw [ite_eq_left heq, mul_one]
    · intro r _ hne
      have hne' : (j : ℕ) ≠ (i : ℕ) + r := by omega
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_range.mpr hr_lt) hmem
  · simp only [hij, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (j : ℕ) ≠ (i : ℕ) + r := by omega
    simp [hne]

/-- `Matrix.entireEval` commutes with flattened block-diagonal sums `Matrix.sigmaBlockDiag`. -/
theorem entireEval_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    entireEval f (sigmaBlockDiag r hsum B) =
      sigmaBlockDiag r hsum fun i ↦ entireEval f (B i) := by
  rw [sigmaBlockDiag_def, entireEval_reindex hf, entireEval_blockDiagonal' hf, sigmaBlockDiag_def]

end JordanAndSigma

end Matrix
