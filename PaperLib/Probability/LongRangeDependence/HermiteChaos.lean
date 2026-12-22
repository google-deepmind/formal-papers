module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Multivariate Gaussian Hermite Tilted MGF and Four-Variable Diagram Formula

Multivariate Gaussian Hermite chaos identities built on `ProbabilityTheory.HasGaussianLaw`,
`ProbabilityTheory.gaussianReal`, `Polynomial.hermite`, and `TauCeti`'s Hermite generating function
and Gaussian polynomial integrability (`Polynomial.hasSum_hermite_generating_function`,
`TauCeti.memLp_eval_gaussianReal`).

## Main declarations

* `ProbabilityTheory.integral_exp_tilt_prod_of_isGaussian`: multivariate tilted Gaussian MGF
  `∫ ω, ∏ i, exp (t i * X i ω - (t i) ^ 2 / 2) ∂P = exp (∑_{i < j} t i * t j * R i j)`.
* `ProbabilityTheory.integral_hermite_mul_two`: bivariate Hermite covariance formula
  `∫ ω, H_m(X 0) * H_n(X 1) ∂P = δ_{m n} * m! * (R 0 1) ^ m`.
* `ProbabilityTheory.integral_hermite_two_mul_three`: exact rank-2 triple product
  `∫ ω, H_2(X 0) * H_2(X 1) * H_2(X 2) ∂P = 8 * R 0 1 * R 1 2 * R 2 0`.
* `ProbabilityTheory.hermiteDiagramTriples`, `ProbabilityTheory.hermiteDiagramWeight`,
  `ProbabilityTheory.hermiteFourMomentConst` (with `_def`, `_apply`, membership, positivity):
  combinatorial triples, weights, and fourth-moment constants for four-variable Hermite diagrams.
* `ProbabilityTheory.integral_hermite_mul_four_eq_sum`: exact four-variable Hermite diagram
  formula.
* `ProbabilityTheory.cov_hermite_mul_eq_sum_connected`, `ProbabilityTheory.abs_cov_hermite_mul_le`:
  connected-diagram covariance identity and absolute bound.
* `ProbabilityTheory.integral_sum_hermite_pow_four_le`: fourth-moment partial-sum bound for
  degree-`m` Hermite partial sums of a Gaussian sequence.
* `ProbabilityTheory.integral_hermite_two_cube_gaussianReal`,
  `ProbabilityTheory.integral_hermite_two_pow_four_gaussianReal`: standard Gaussian witnesses
  (`8` and `60`).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Nat NNReal ENNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Positive Hermite Majorant and Multivariate Power-Series Uniqueness -/

private noncomputable def absHermite : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => Polynomial.X * absHermite n + Polynomial.derivative (absHermite n)

private lemma coeff_absHermite_nonneg (n k : ℕ) : 0 ≤ (absHermite n).coeff k := by
  induction n generalizing k with
  | zero => change 0 ≤ (1 : Polynomial ℤ).coeff k; rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    rw [absHermite, Polynomial.coeff_add, Polynomial.coeff_derivative]
    cases k with
    | zero => simpa using ih 1
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      nlinarith [ih k, ih (k + 2), (by positivity : (0 : ℤ) ≤ ((k + 1 + 1 : ℕ) : ℤ))]

private lemma abs_coeff_hermite_le (n k : ℕ) :
    |(Polynomial.hermite n).coeff k| ≤ (absHermite n).coeff k := by
  induction n generalizing k with
  | zero =>
    change |(1 : Polynomial ℤ).coeff k| ≤ (1 : Polynomial ℤ).coeff k
    rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    rw [Polynomial.hermite_succ, absHermite, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    cases k with
    | zero => simpa using ih 1
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      set m : ℤ := ((k + 1 : ℕ) : ℤ) + 1
      have hm : 0 ≤ m := by positivity
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hm]
      exact add_le_add (ih k) (mul_le_mul_of_nonneg_right (ih (k + 1 + 1)) hm)

private lemma aeval_absHermite_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Polynomial.aeval y (absHermite n) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa [zsmul_eq_mul] using mul_nonneg
    (by exact_mod_cast coeff_absHermite_nonneg n k) (pow_nonneg hy k)

private lemma abs_aeval_hermite_le (n : ℕ) (x : ℝ) :
    |Polynomial.aeval x (Polynomial.hermite n)| ≤ Polynomial.aeval |x| (absHermite n) := by
  let D : ℕ := max (Polynomial.hermite n).natDegree (absHermite n).natDegree
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ _ : _ ≤ D)),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _ : _ ≤ D))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [zsmul_eq_mul, zsmul_eq_mul, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_coeff_hermite_le n k)
    (pow_nonneg (abs_nonneg x) k)

private lemma iteratedDeriv_cexp_pos_quadratic (y : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (y * w + w ^ 2 / 2)) z =
      Polynomial.aeval (y + z) (absHermite n) * Complex.exp (y * z + z ^ 2 / 2) := by
  induction n generalizing z with
  | zero => simp [absHermite]
  | succ n ih =>
    have hP := ((absHermite n).hasDerivAt_aeval (y + z)).comp z ((hasDerivAt_id' z).const_add y)
    have hE : HasDerivAt (fun w : ℂ ↦ Complex.exp (y * w + w ^ 2 / 2))
        (Complex.exp (y * z + z ^ 2 / 2) * (y + z)) z :=
      (((hasDerivAt_id' z).const_mul y).add ((hasDerivAt_pow 2 z).div_const 2)).cexp.congr_deriv
        (by norm_num)
    rw [iteratedDeriv_succ, funext ih]
    exact (hP.mul hE).deriv.trans (by simp [absHermite, Polynomial.aeval_X]; ring)

private lemma hasSum_absHermite_generating_function (y r : ℝ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval y (absHermite n) * r ^ n / (n.factorial : ℝ))
      (Real.exp (y * r + r ^ 2 / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  have hf : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((y : ℂ) * z + z ^ 2 / 2)) := by fun_prop
  convert Complex.hasSum_taylorSeries_of_entire hf 0 (r : ℂ) using 1
  · ext n
    simp only [sub_zero, iteratedDeriv_cexp_pos_quadratic, add_zero, mul_zero, zero_pow two_ne_zero,
      zero_div, Complex.exp_zero, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, smul_eq_mul]
    rw [show (Polynomial.aeval y (absHermite n) : ℂ) = Polynomial.aeval (y : ℂ) (absHermite n) by
      simpa using (Polynomial.aeval_algHom_apply
        (Complex.ofRealAm.restrictScalars ℤ) y (absHermite n)).symm]; ring
  · push_cast; rfl

private lemma hasSum_hermite_generating_function_real (x t : ℝ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.hermite n) * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * t - t ^ 2 / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  convert Polynomial.hasSum_hermite_generating_function (x : ℂ) (t : ℂ) using 1
  · ext n; push_cast; congr 2
    exact (Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) x
      (Polynomial.hermite n)).symm
  · push_cast; rfl

private lemma hasSum_and_summable_norm_prod_fin {k : ℕ} {f : Fin k → ℕ → ℝ} {S : Fin k → ℝ}
    (hf : ∀ i, HasSum (f i) (S i)) (habs : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : Fin k → ℕ ↦ ∏ i, f i (α i)) (∏ i, S i) ∧
      Summable (fun α : Fin k → ℕ ↦ ‖∏ i, f i (α i)‖) := by
  induction k with
  | zero =>
    refine ⟨?_, (hasSum_fintype _).summable⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
  | succ k ih =>
    obtain ⟨hS, hN⟩ := ih (fun j ↦ hf j.succ) (fun j ↦ habs j.succ)
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun α ↦ (α 0, fun j ↦ α j.succ),
        left_inv := fun ⟨_, _⟩ ↦ rfl,
        right_inv := fun α ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    let g : (Fin k → ℕ) → ℝ := fun β ↦ ∏ j : Fin k, f j.succ (β j)
    have hmul := HasSum.mul (hf 0) hS
      (summable_mul_of_summable_norm (f := f 0) (g := g) (habs 0) hN)
    have hnorm := Summable.mul_norm (f := f 0) (g := g) (habs 0) hN
    refine ⟨Fin.prod_univ_succ S ▸ eqv.hasSum_iff.mp (hmul.congr_fun fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv]),
      eqv.summable_iff.mp (hnorm.congr fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv, g])⟩

private lemma hasSum_and_summable_norm_prod_fintype {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    {S : ι → ℝ} (hf : ∀ i, HasSum (f i) (S i)) (habs : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, f i (α i)) (∏ i, S i) ∧
      Summable (fun α : ι → ℕ ↦ ‖∏ i, f i (α i)‖) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨hS, hN⟩ := hasSum_and_summable_norm_prod_fin (f := fun j ↦ f (e.symm j))
    (S := fun j ↦ S (e.symm j)) (fun j ↦ hf (e.symm j)) (fun j ↦ habs (e.symm j))
  let eqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  have hprod : ∀ β : Fin (Fintype.card ι) → ℕ,
      ∏ i : ι, f i (eqv β i) = ∏ j : Fin (Fintype.card ι), f (e.symm j) (β j) := fun β ↦
    (Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp [eqv, Equiv.piCongrLeft']).symm
  refine ⟨?_, eqv.summable_iff.mp (hN.congr fun β ↦ congrArg norm (hprod β).symm)⟩
  rw [← Fintype.prod_equiv e.symm (fun j ↦ S (e.symm j)) S (fun _ ↦ rfl)]
  exact eqv.hasSum_iff.mp (hS.congr_fun hprod)

private lemma eq_zero_of_tsum_mul_pow_eq_zero {c : ℕ → ℝ}
    (hs : ∀ t : ℝ, Summable fun n : ℕ ↦ |c n| * |t| ^ n)
    (h0 : ∀ t : ℝ, ∑' n : ℕ, c n * t ^ n = 0) : ∀ n, c n = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm (r := 1)
    ((hs 1).congr fun n ↦ by simp [p, Real.norm_eq_abs])
  have hball : HasFPowerSeriesOnBall (0 : ℝ → ℝ) p 0 1 :=
    { r_le := by simpa using hrad
      r_pos := zero_lt_one
      hasSum := fun {y} _ ↦ by
        have hsum : Summable fun n : ℕ ↦ c n * y ^ n :=
          (hs y).of_norm_bounded fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact (h0 y ▸ hsum.hasSum).congr_fun fun n ↦ by
          simp [p, smul_eq_mul, mul_comm] }
  exact fun n ↦ (FormalMultilinearSeries.ofScalars_eq_zero ℝ n).mp
    (congrFun hball.hasFPowerSeriesAt.eq_zero n)

private lemma eq_zero_of_tsum_mul_prod_pow_eq_zero {k : ℕ} {c : (Fin k → ℕ) → ℝ}
    (hs : ∀ t : Fin k → ℝ, Summable fun α : Fin k → ℕ ↦ |c α| * ∏ i, |t i| ^ α i)
    (h0 : ∀ t : Fin k → ℝ, ∑' α : Fin k → ℕ, c α * ∏ i, (t i) ^ α i = 0) :
    ∀ α, c α = 0 := by
  induction k with
  | zero =>
    intro α; have h := h0 Fin.elim0
    rw [tsum_eq_single α (fun β hβα ↦ absurd (Subsingleton.elim β α) hβα)] at h; simpa using h
  | succ k ih =>
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun α ↦ (α 0, fun j ↦ α j.succ),
        left_inv := fun ⟨_, _⟩ ↦ rfl,
        right_inv := fun α ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    have hpair_abs : ∀ s : ℝ, ∀ t' : Fin k → ℝ,
        Summable fun p : ℕ × (Fin k → ℕ) ↦
          |c (Fin.cons p.1 p.2)| * (|s| ^ p.1 * ∏ j, |t' j| ^ p.2 j) := fun s t' ↦
      (eqv.summable_iff.mpr (hs (Fin.cons s t'))).congr fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv]
    have hslice : ∀ n : ℕ, ∀ t' : Fin k → ℝ,
        ∑' β : Fin k → ℕ, c (Fin.cons n β) * ∏ j, (t' j) ^ β j = 0 := fun n t' ↦ by
      refine eq_zero_of_tsum_mul_pow_eq_zero
        (c := fun m ↦ ∑' β : Fin k → ℕ, c (Fin.cons m β) * ∏ j, (t' j) ^ β j)
        (fun s ↦ ?_) (fun s ↦ ?_) n
      · refine (hpair_abs s t').prod.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
        have hβ : Summable fun β : Fin k → ℕ ↦ ‖c (Fin.cons m β) * ∏ j, (t' j) ^ β j‖ :=
          ((hpair_abs 1 t').prod_factor m).congr fun β ↦ by simp [Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hβ) (by positivity)).trans_eq ?_
        rw [← tsum_mul_right]; congr 1; ext β
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]; simp only [abs_pow]; ring
      · have hst : Summable fun p : ℕ × (Fin k → ℕ) ↦
            c (Fin.cons p.1 p.2) * (s ^ p.1 * ∏ j, (t' j) ^ p.2 j) :=
          (hpair_abs s t').of_norm_bounded fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]; simp only [abs_pow]; rfl
        have hprod : ∑' m : ℕ, ∑' β : Fin k → ℕ,
            c (Fin.cons m β) * (s ^ m * ∏ j, (t' j) ^ β j) = 0 := by
          rw [← hst.tsum_prod, ← h0 (Fin.cons s t'), ← eqv.tsum_eq]
          congr 1; ext p; simp [Fin.prod_univ_succ, eqv]
        rw [← hprod]; congr 1; ext m; rw [← tsum_mul_right]; congr 1; ext β; ring
    intro α
    simpa [show Fin.cons (α 0) (fun j ↦ α j.succ) = α by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i] using
      ih (fun t' ↦ ((hpair_abs 1 t').prod_factor (α 0)).congr fun _ ↦ by simp)
        (hslice (α 0)) (fun j ↦ α j.succ)

/-! ### 2. Multivariate Tilted Gaussian MGF -/

section MultivariateGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasGaussianLaw_linear_comb {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (t : Fin k → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i : Fin k, t i * X i ω) P := by
  let L : (Fin k → ℝ) →L[ℝ] ℝ := ∑ i : Fin k, t i • ContinuousLinearMap.proj i
  simpa only [show (L ∘ fun ω i ↦ X i ω) = fun ω ↦ ∑ i : Fin k, t i * X i ω by
    ext ω; simp [L, smul_eq_mul]] using hX.map L

private lemma integrable_exp_linear_comb {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (t : Fin k → ℝ) :
    Integrable (fun ω ↦ Real.exp (∑ i : Fin k, t i * X i ω)) P := by
  have hY := hasGaussianLaw_linear_comb hX t
  have hint := integrable_exp_mul_gaussianReal (μ := ∫ ω, ∑ i : Fin k, t i * X i ω ∂P)
    (v := Var[fun ω ↦ ∑ i : Fin k, t i * X i ω; P].toNNReal) 1
  rw [← hY.map_eq_gaussianReal] at hint
  exact (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const_mul 1)).aestronglyMeasurable
    hY.aemeasurable).mp hint |>.congr (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma integrable_exp_abs_prod {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (t : Fin k → ℝ) :
    Integrable (fun ω ↦ ∏ i : Fin k, Real.exp (|t i| * |X i ω| + (t i) ^ 2 / 2)) P := by
  have hdom : Integrable
      (fun ω ↦ Real.exp (∑ i : Fin k, (t i) ^ 2 / 2) *
        ∑ s : Finset (Fin k),
          Real.exp (∑ i : Fin k, (if i ∈ s then |t i| else -|t i|) * X i ω)) P :=
    (integrable_finsetSum Finset.univ fun s _ ↦
      integrable_exp_linear_comb hX (fun i ↦ if i ∈ s then |t i| else -|t i|)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ∏ i : Fin k, Real.exp (|t i| * |X i ω| + (t i) ^ 2 / 2)) P :=
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      Real.continuous_exp.measurable.comp_aemeasurable
        (((hX.eval i).aemeasurable.norm.const_mul |t i|).add
          aemeasurable_const)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _),
    show ∏ i : Fin k, Real.exp (|t i| * |X i ω| + (t i) ^ 2 / 2) =
      Real.exp (∑ i : Fin k, (t i) ^ 2 / 2) * ∏ i : Fin k, Real.exp (|t i| * |X i ω|) by
        rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  gcongr
  calc ∏ i : Fin k, Real.exp (|t i| * |X i ω|)
      ≤ ∏ i : Fin k, (Real.exp (|t i| * X i ω) + Real.exp (-|t i| * X i ω)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
        rcases le_total 0 (X i ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-|t i| * X i ω)]
        · rw [abs_of_nonpos h, show |t i| * -X i ω = -|t i| * X i ω by ring]
          linarith [Real.exp_pos (|t i| * X i ω)]
    _ = ∑ s : Finset (Fin k),
          Real.exp (∑ i : Fin k, (if i ∈ s then |t i| else -|t i|) * X i ω) := by
        rw [Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1; symm
        simp_rw [ite_mul]
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp

private lemma continuous_aeval_int_poly (q : Polynomial ℤ) :
    Continuous (fun y : ℝ ↦ Polynomial.aeval y q) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (q.map (algebraMap ℤ ℝ)).continuous

private lemma memLp_two_aeval_int_poly {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (q : Polynomial ℤ) :
    MemLp (fun ω ↦ Polynomial.aeval (Y ω) q) 2 P := by
  have hg := TauCeti.memLp_eval_gaussianReal P[Y] Var[Y; P].toNNReal
    (q.map (algebraMap ℤ ℝ)) (p := 2) (by norm_num)
  rw [← hY.map_eq_gaussianReal] at hg
  exact ((memLp_map_measure_iff (q.map (algebraMap ℤ ℝ)).continuous.aestronglyMeasurable
    hY.aemeasurable).mp hg).ae_eq (Filter.Eventually.of_forall fun _ ↦ by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map])

private lemma integrable_prod_aeval_hermite {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (α : Fin k → ℕ) :
    Integrable (fun ω ↦ ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (α i))) P := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (α i))) P :=
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      (continuous_aeval_int_poly _).measurable.comp_aemeasurable
        (hX.eval i).aemeasurable).aestronglyMeasurable
  refine ((integrable_exp_abs_prod hX (fun _ ↦ 1)).const_mul
    (∏ i : Fin k, ((α i).factorial : ℝ))).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hs := hasSum_absHermite_generating_function |X i ω| 1
  have hterm : Polynomial.aeval |X i ω| (absHermite (α i)) / ((α i).factorial : ℝ) ≤
      Real.exp (|X i ω| + 1 / 2) := by
    simpa [one_pow, mul_one] using hs.summable.le_tsum (α i) (fun n _ ↦
      div_nonneg (mul_nonneg (aeval_absHermite_nonneg n (abs_nonneg _)) (by positivity))
        (Nat.cast_nonneg _)) |>.trans_eq (by simpa [mul_one, one_pow] using hs.tsum_eq)
  have hfac : (0 : ℝ) < ((α i).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine (abs_aeval_hermite_le (α i) (X i ω)).trans ?_
  rw [div_le_iff₀ hfac, mul_comm] at hterm
  simpa using hterm

/-- **Multivariate tilted Gaussian moment-generating identity.** For a centered, unit-variance
jointly Gaussian tuple `X : Fin k → Ω → ℝ` and any real vector `t : Fin k → ℝ`,
`∫ ω, ∏ i, exp (t i * X i ω - (t i) ^ 2 / 2) ∂P = exp (∑_{i < j} t i * t j * R i j)`
where `R i j = ∫ ω, X i ω * X j ω ∂P`. -/
theorem integral_exp_tilt_prod_of_isGaussian {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (t : Fin k → ℝ) :
    ∫ ω, ∏ i : Fin k, Real.exp (t i * X i ω - (t i) ^ 2 / 2) ∂P =
      Real.exp (∑ i : Fin k, ∑ j : Fin k,
        if i < j then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin k, t i * X i ω
  have hY : HasGaussianLaw Y P := hasGaussianLaw_linear_comb hX t
  have hY_mean : ∫ ω, Y ω ∂P = 0 := by
    dsimp only [Y]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hX.eval i).integrable.const_mul (t i)]
    simp [integral_const_mul, hmean]
  have hY_var : Var[Y; P] =
      (∑ i : Fin k, (t i) ^ 2) +
        2 * ∑ i : Fin k, ∑ j : Fin k,
          if i < j then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0 := by
    rw [variance_eq_integral hY.aemeasurable, hY_mean]
    simp only [sub_zero, Y, sq, Finset.sum_mul, Finset.mul_sum]
    have hint : ∀ i j : Fin k, Integrable (fun ω ↦ (t i * X i ω) * (t j * X j ω)) P := fun i j ↦
      (((memLp_two_aeval_int_poly (hX.eval i) Polynomial.X).integrable_mul
        (memLp_two_aeval_int_poly (hX.eval j) Polynomial.X)).const_mul (t i * t j)).congr
          (Filter.Eventually.of_forall fun _ ↦ by simp; ring)
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hint i j]
    simp_rw [integral_finsetSum Finset.univ fun i _ ↦ hint i _,
      show ∀ i j : Fin k, ∫ ω, (t i * X i ω) * (t j * X j ω) ∂P =
        t i * t j * ∫ ω, X i ω * X j ω ∂P from fun i j ↦ by
          rw [← integral_const_mul]; congr 1; ext ω; ring]
    rw [Finset.sum_comm]
    have hsplit : ∑ i : Fin k, ∑ j : Fin k, t i * t j * ∫ ω, X i ω * X j ω ∂P =
        (∑ i : Fin k, ∑ j : Fin k, if i = j then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if j < i then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [ite_eq_right hij.ne, ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le)]; ring
      · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl i)]; ring
      · rw [ite_eq_right hji.ne', ite_eq_right (not_lt.mpr hji.le), ite_eq_left hji]; ring
    have hdiag : ∑ i : Fin k, ∑ j : Fin k,
        (if i = j then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) = ∑ i : Fin k, (t i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq Finset.univ i]; simp [← sq, hvar i]
    have hlow : ∑ i : Fin k, ∑ j : Fin k,
        (if j < i then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) =
        ∑ i : Fin k, ∑ j : Fin k,
          (if i < j then t i * t j * ∫ ω, X i ω * X j ω ∂P else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [show (∫ ω, X j ω * X i ω ∂P) = ∫ ω, X i ω * X j ω ∂P by congr 1; ext ω; ring]; ring
      · rfl
    rw [hsplit, hdiag, hlow]; simp only [sq, ← Finset.mul_sum]; ring
  have hlaw : HasLaw Y (gaussianReal 0 Var[Y; P].toNNReal) P :=
    ⟨hY.aemeasurable, by simpa only [hY_mean] using hY.map_eq_gaussianReal⟩
  have hmgf : ∫ ω, Real.exp (Y ω) ∂P = Real.exp (Var[Y; P] / 2) := by
    simpa only [mgf, one_mul, zero_add, one_pow, mul_one,
      Real.coe_toNNReal _ (variance_nonneg Y P)] using mgf_gaussianReal hlaw 1
  have hprod_eq : (fun ω ↦ ∏ i : Fin k, Real.exp (t i * X i ω - (t i) ^ 2 / 2)) =
      fun ω ↦ Real.exp (-(∑ i : Fin k, (t i) ^ 2 / 2)) * Real.exp (Y ω) := by
    ext ω; rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    simp only [Y, Finset.sum_sub_distrib]; ring
  rw [hprod_eq, integral_const_mul, hmgf, ← Real.exp_add, hY_var, ← Finset.sum_div]
  congr 1; ring

/-! ### 3. General Multivariate Hermite Diagram Extraction and Rank-2 Triple Product -/

private abbrev StrictPair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

private def pairDeg {k : ℕ} (w : StrictPair k → ℕ) (i : Fin k) : ℕ :=
  (∑ p : StrictPair k, if p.val.1 = i then w p else 0) +
    (∑ p : StrictPair k, if p.val.2 = i then w p else 0)

private def pairDegFiber (k : ℕ) (α : Fin k → ℕ) : Finset (StrictPair k → ℕ) :=
  (Fintype.piFinset fun p : StrictPair k ↦ Finset.range (α p.val.1 + 1)).filter
    fun w ↦ pairDeg w = α

private lemma mem_pairDegFiber {k : ℕ} {α : Fin k → ℕ} {w : StrictPair k → ℕ} :
    w ∈ pairDegFiber k α ↔ pairDeg w = α := by
  simp only [pairDegFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h p
  have h1 : w p ≤ ∑ q : StrictPair k, if q.val.1 = p.val.1 then w q else 0 := by
    simpa using Finset.single_le_sum (f :=
      fun q : StrictPair k ↦ if q.val.1 = p.val.1 then w q else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  have hle : w p ≤ α p.val.1 := h ▸ h1.trans (Nat.le_add_right _ _)
  omega

private lemma prod_strictPair_pow_eq {k : ℕ} (t : Fin k → ℝ) (w : StrictPair k → ℕ) :
    ∏ p : StrictPair k, (t p.val.1 * t p.val.2) ^ (w p) = ∏ i : Fin k, (t i) ^ (pairDeg w i) := by
  have hcoord : ∀ idx : StrictPair k → Fin k,
      ∏ p : StrictPair k, (t (idx p)) ^ (w p) =
        ∏ i : Fin k, (t i) ^ (∑ p : StrictPair k, if idx p = i then w p else 0) := fun idx ↦ by
    simp_rw [← Finset.prod_pow_eq_pow_sum]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_eq_single (idx p)]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [mul_pow, Finset.prod_mul_distrib, hcoord (fun p ↦ p.val.1), hcoord (fun p ↦ p.val.2)]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, pairDeg]

private lemma sum_strictPair_eq {k : ℕ} (f : Fin k → Fin k → ℝ) :
    ∑ i : Fin k, ∑ j : Fin k, (if i < j then f i j else 0) =
      ∑ p : StrictPair k, f p.val.1 p.val.2 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  exact (Finset.sum_bij (fun (p : StrictPair k) _ ↦ p.val) (fun p _ ↦ by simp [p.property])
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma hasSum_integral_hermite_series {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (t : Fin k → ℝ) :
    HasSum (fun β : Fin k → ℕ ↦
        ((∫ ω, ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) ∂P) /
          ∏ i : Fin k, ((β i).factorial : ℝ)) * ∏ i : Fin k, (t i) ^ (β i))
      (∫ ω, ∏ i : Fin k, Real.exp (t i * X i ω - (t i) ^ 2 / 2) ∂P) ∧
    Summable (fun β : Fin k → ℕ ↦
        |(∫ ω, ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) ∂P) /
          ∏ i : Fin k, ((β i).factorial : ℝ)| * ∏ i : Fin k, |t i| ^ (β i)) := by
  let F : (Fin k → ℕ) → Ω → ℝ := fun β ω ↦
    ∏ i : Fin k, (Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) *
      (t i) ^ (β i) / ((β i).factorial : ℝ))
  let G : (Fin k → ℕ) → Ω → ℝ := fun β ω ↦
    ∏ i : Fin k, (Polynomial.aeval |X i ω| (absHermite (β i)) *
      |t i| ^ (β i) / ((β i).factorial : ℝ))
  have hG_hasSum : ∀ ω, HasSum (fun β ↦ G β ω)
      (∏ i : Fin k, Real.exp (|t i| * |X i ω| + (t i) ^ 2 / 2)) := fun ω ↦
    (hasSum_and_summable_norm_prod_fin
      (f := fun i n ↦ Polynomial.aeval |X i ω| (absHermite n) * |t i| ^ n / (n.factorial : ℝ))
      (fun i ↦ by simpa [mul_comm |t i| |X i ω|, sq_abs] using
        hasSum_absHermite_generating_function |X i ω| |t i|)
      (fun i ↦ (hasSum_absHermite_generating_function |X i ω| |t i|).summable.congr fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
          (mul_nonneg (aeval_absHermite_nonneg n (abs_nonneg _)) (by positivity))
          (Nat.cast_nonneg _))])).1
  have hF_hasSum : ∀ ω, HasSum (fun β ↦ F β ω)
      (∏ i : Fin k, Real.exp (t i * X i ω - (t i) ^ 2 / 2)) := fun ω ↦
    (hasSum_and_summable_norm_prod_fin
      (f := fun i n ↦
        Polynomial.aeval (X i ω) (Polynomial.hermite n) * (t i) ^ n / (n.factorial : ℝ))
      (fun i ↦ by simpa [mul_comm (t i) (X i ω)] using
        hasSum_hermite_generating_function_real (X i ω) (t i))
      (fun i ↦ (hasSum_absHermite_generating_function |X i ω| |t i|).summable.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          gcongr; exact abs_aeval_hermite_le n (X i ω))).1
  have hF_le_G : ∀ β ω, ‖F β ω‖ ≤ G β ω := fun β ω ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    gcongr; exact abs_aeval_hermite_le (β i) (X i ω)
  have hG_nn : ∀ β ω, 0 ≤ G β ω := fun β ω ↦ Finset.prod_nonneg fun _ _ ↦
    div_nonneg (mul_nonneg (aeval_absHermite_nonneg _ (abs_nonneg _)) (by positivity))
      (Nat.cast_nonneg _)
  have hF_meas : ∀ β, AEStronglyMeasurable (F β) P := fun β ↦
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      ((((continuous_aeval_int_poly _).measurable.comp_aemeasurable
        (hX.eval i).aemeasurable).mul_const _).div_const _)).aestronglyMeasurable
  have hG_meas : ∀ β, AEStronglyMeasurable (G β) P := fun β ↦
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      ((((continuous_aeval_int_poly _).measurable.comp_aemeasurable
        (hX.eval i).aemeasurable.norm).mul_const _).div_const _)).aestronglyMeasurable
  have hG_int : Integrable (fun ω ↦ ∑' β, G β ω) P :=
    (integrable_exp_abs_prod hX t).congr
      (Filter.Eventually.of_forall fun ω ↦ (hG_hasSum ω).tsum_eq.symm)
  have hF_int := hasSum_integral_of_dominated_convergence G hF_meas
    (fun β ↦ Filter.Eventually.of_forall (hF_le_G β))
    (Filter.Eventually.of_forall fun ω ↦ (hG_hasSum ω).summable)
    hG_int (Filter.Eventually.of_forall hF_hasSum)
  have hG_int_sum := hasSum_integral_of_dominated_convergence G hG_meas
    (fun β ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn β ω)])
    (Filter.Eventually.of_forall fun ω ↦ (hG_hasSum ω).summable)
    hG_int (Filter.Eventually.of_forall hG_hasSum)
  have hF_eq : ∀ β, ∫ ω, F β ω ∂P =
      ((∫ ω, ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) ∂P) /
        ∏ i : Fin k, ((β i).factorial : ℝ)) * ∏ i : Fin k, (t i) ^ (β i) := fun β ↦ by
    rw [show F β = fun ω ↦ ((∏ i, (t i) ^ (β i)) / ∏ i, ((β i).factorial : ℝ)) *
      ∏ i, Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) by
        ext ω; simp only [F, Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring,
      integral_const_mul]; ring
  refine ⟨hF_int.congr_fun fun β ↦ (hF_eq β).symm,
    hG_int_sum.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun β ↦ ?_⟩
  have hG_int_β : Integrable (G β) P :=
    hG_int.mono' (hG_meas β) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn β ω)]
      exact (hG_hasSum ω).summable.le_tsum β (fun γ _ ↦ hG_nn γ ω))
  rw [show |(∫ ω, ∏ i, Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) ∂P) /
      ∏ i, ((β i).factorial : ℝ)| * ∏ i, |t i| ^ (β i) = |∫ ω, F β ω ∂P| by
        rw [hF_eq β, abs_mul, Finset.abs_prod]; simp only [abs_pow]]
  calc |∫ ω, F β ω ∂P| = ‖∫ ω, F β ω ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖F β ω‖ ∂P := norm_integral_le_integral_norm (F β)
    _ ≤ ∫ ω, G β ω ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hG_int_β
        (Filter.Eventually.of_forall (hF_le_G β))

private lemma hasSum_exp_pairDeg_series {k : ℕ} (R : Fin k → Fin k → ℝ) (t : Fin k → ℝ) :
    HasSum (fun β : Fin k → ℕ ↦
        (∑ w ∈ pairDegFiber k β,
          ∏ p : StrictPair k, (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)) *
          ∏ i : Fin k, (t i) ^ (β i))
      (Real.exp (∑ i : Fin k, ∑ j : Fin k, if i < j then t i * t j * R i j else 0)) ∧
    Summable (fun β : Fin k → ℕ ↦
        |∑ w ∈ pairDegFiber k β,
          ∏ p : StrictPair k, (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)| *
          ∏ i : Fin k, |t i| ^ (β i)) := by
  have hexp_hasSum : ∀ p : StrictPair k,
      HasSum (fun n : ℕ ↦ (R p.val.1 p.val.2 * (t p.val.1 * t p.val.2)) ^ n / (n.factorial : ℝ))
        (Real.exp (t p.val.1 * t p.val.2 * R p.val.1 p.val.2)) := fun p ↦ by
    simpa only [mul_comm (t p.val.1 * t p.val.2) (R p.val.1 p.val.2)] using
      Real.exp_eq_exp_ℝ ▸
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (R p.val.1 p.val.2 * (t p.val.1 * t p.val.2))
  have hexp_abs : ∀ p : StrictPair k,
      Summable fun n : ℕ ↦
        ‖(R p.val.1 p.val.2 * (t p.val.1 * t p.val.2)) ^ n / (n.factorial : ℝ)‖ := fun p ↦
    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ)
      |R p.val.1 p.val.2 * (t p.val.1 * t p.val.2)|).summable.congr fun n ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  obtain ⟨hS, hN⟩ := hasSum_and_summable_norm_prod_fintype hexp_hasSum hexp_abs
  have hprod_hasSum : HasSum
      (fun w : StrictPair k → ℕ ↦
        (∏ p : StrictPair k, (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)) *
          ∏ i : Fin k, (t i) ^ (pairDeg w i))
      (Real.exp (∑ i : Fin k, ∑ j : Fin k, if i < j then t i * t j * R i j else 0)) := by
    rw [sum_strictPair_eq (fun i j ↦ t i * t j * R i j), Real.exp_sum]
    refine hS.congr_fun fun w ↦ ?_
    rw [← prod_strictPair_pow_eq t w, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  have hprod_abs : Summable
      (fun w : StrictPair k → ℕ ↦
        |∏ p : StrictPair k, (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)| *
          ∏ i : Fin k, |t i| ^ (pairDeg w i)) :=
    hN.congr fun w ↦ by
      rw [← prod_strictPair_pow_eq (fun i ↦ |t i|) w]
      simp only [Real.norm_eq_abs, Finset.abs_prod, abs_div, abs_pow, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  have hfib_sum : ∀ (β : Fin k → ℕ) (g : (StrictPair k → ℕ) → ℝ),
      (∑' b : ↑(pairDeg (k := k) ⁻¹' {β}), g b.val) = ∑ w ∈ pairDegFiber k β, g w := fun β g ↦ by
    have hset : (pairDeg (k := k) ⁻¹' {β}) = ↑(pairDegFiber k β) := by
      ext w; simp [mem_pairDegFiber]
    rw [tsum_congr_set_coe g hset, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (pairDegFiber k β) g
  refine ⟨(hprod_hasSum.tsum_fiberwise (pairDeg (k := k))).congr_fun fun β ↦ ?_,
    (hprod_abs.hasSum.tsum_fiberwise (pairDeg (k := k))).summable.of_nonneg_of_le
      (fun _ ↦ by positivity) fun β ↦ ?_⟩
  · rw [hfib_sum β (fun w ↦ (∏ p : StrictPair k,
    (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)) *
      ∏ i : Fin k, (t i) ^ (pairDeg w i)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [mem_pairDegFiber.mp hw]
  · rw [hfib_sum β (fun w ↦ |∏ p : StrictPair k,
    (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)| *
      ∏ i : Fin k, |t i| ^ (pairDeg w i))]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw ↦ by rw [mem_pairDegFiber.mp hw]

private lemma integral_prod_hermite_eq_sum_pairDegFiber {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (α : Fin k → ℕ) :
    ∫ ω, ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (α i)) ∂P =
      (∏ i : Fin k, ((α i).factorial : ℝ)) *
        ∑ w ∈ pairDegFiber k α,
          ∏ p : StrictPair k,
            (∫ ω, X p.val.1 ω * X p.val.2 ω ∂P) ^ (w p) / ((w p).factorial : ℝ) := by
  let R : Fin k → Fin k → ℝ := fun i j ↦ ∫ ω, X i ω * X j ω ∂P
  let A : (Fin k → ℕ) → ℝ := fun β ↦
    (∫ ω, ∏ i : Fin k, Polynomial.aeval (X i ω) (Polynomial.hermite (β i)) ∂P) /
      ∏ i : Fin k, ((β i).factorial : ℝ)
  let B : (Fin k → ℕ) → ℝ := fun β ↦
    ∑ w ∈ pairDegFiber k β,
      ∏ p : StrictPair k, (R p.val.1 p.val.2) ^ (w p) / ((w p).factorial : ℝ)
  have hdiff : ∀ β, A β - B β = 0 := by
    refine eq_zero_of_tsum_mul_prod_pow_eq_zero (fun t ↦ ?_) (fun t ↦ ?_)
    · refine (((hasSum_integral_hermite_series hX t).2).add
        ((hasSum_exp_pairDeg_series R t).2)).of_nonneg_of_le (fun _ ↦ by positivity) fun β ↦ ?_
      refine (mul_le_mul_of_nonneg_right (abs_sub (A β) (B β))
        (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq (by ring)
    · have hsub := (hasSum_integral_hermite_series hX t).1.sub (hasSum_exp_pairDeg_series R t).1
      rw [integral_exp_tilt_prod_of_isGaussian hX hmean hvar t, sub_self] at hsub
      simpa only [sub_mul] using hsub.tsum_eq
  have hAB : A α = B α := sub_eq_zero.mp (hdiff α)
  have hfac_ne : (∏ i : Fin k, ((α i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))
  dsimp only [A, B, R] at hAB; rw [div_eq_iff hfac_ne] at hAB; linarith

/-- **Bivariate Hermite covariance identity.** For a centered unit-variance jointly Gaussian pair
`(X 0, X 1)` and any degrees `m, n : ℕ`,
`∫ ω, H_m(X 0 ω) * H_n(X 1 ω) ∂P = if m = n then m! * (∫ ω, X 0 ω * X 1 ω ∂P) ^ m else 0`. -/
theorem integral_hermite_mul_two {X : Fin 2 → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (m n : ℕ) :
    ∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite n) ∂P =
      if m = n then (m.factorial : ℝ) * (∫ ω, X 0 ω * X 1 ω ∂P) ^ m else 0 := by
  let α : Fin 2 → ℕ := fun i ↦ if i = 0 then m else n
  have h := integral_prod_hermite_eq_sum_pairDegFiber hX hmean hvar α
  simp only [Fin.prod_univ_two, α, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h; rw [h]
  let p01 : StrictPair 2 := ⟨(0, 1), by decide⟩
  have huniv : (Finset.univ : Finset (StrictPair 2)) = {p01} := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [p01]
  have hp_deg : ∀ w : StrictPair 2 → ℕ, pairDeg w 0 = w p01 ∧ pairDeg w 1 = w p01 := fun w ↦ by
    simp [pairDeg, huniv, p01]
  split_ifs with hmn
  · subst hmn
    have hfib : pairDegFiber 2 α = {fun _ ↦ m} := by
      ext w; simp only [mem_pairDegFiber, Finset.mem_singleton, funext_iff]
      refine ⟨fun hw p ↦ ?_, fun hw i ↦ ?_⟩
      · have hp : p = p01 := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ p)
        simpa [hp, (hp_deg w).1, α] using hw 0
      · fin_cases i <;> simp [(hp_deg w).1, (hp_deg w).2, hw p01, α]
    rw [hfib, Finset.sum_singleton, huniv, Finset.prod_singleton]
    dsimp only [p01]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  · have hfib : pairDegFiber 2 α = ∅ := by
      ext w; simp only [mem_pairDegFiber, Finset.notMem_empty, iff_false]
      intro hw
      have h0 : w p01 = m := by simpa [(hp_deg w).1, α] using congrFun hw 0
      have h1 : w p01 = n := by simpa [(hp_deg w).2, α] using congrFun hw 1
      exact hmn (h0.symm.trans h1)
    rw [hfib, Finset.sum_empty, mul_zero]

/-- **Exact rank-2 triple product of probabilists' Hermite polynomials.** For a centered
unit-variance jointly Gaussian triple `X : Fin 3 → Ω → ℝ`,
`∫ ω, H_2(X 0 ω) * H_2(X 1 ω) * H_2(X 2 ω) ∂P = 8 * R 0 1 * R 1 2 * R 2 0`. -/
theorem integral_hermite_two_mul_three {X : Fin 3 → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) :
    ∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite 2) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite 2) *
        Polynomial.aeval (X 2 ω) (Polynomial.hermite 2) ∂P =
      8 * (∫ ω, X 0 ω * X 1 ω ∂P) * (∫ ω, X 1 ω * X 2 ω ∂P) * (∫ ω, X 2 ω * X 0 ω ∂P) := by
  have h := integral_prod_hermite_eq_sum_pairDegFiber hX hmean hvar (fun _ : Fin 3 ↦ 2)
  simp only [Fin.prod_univ_three, Nat.factorial_two, Nat.cast_ofNat] at h; rw [h]
  let p01 : StrictPair 3 := ⟨(0, 1), by decide⟩
  let p02 : StrictPair 3 := ⟨(0, 2), by decide⟩
  let p12 : StrictPair 3 := ⟨(1, 2), by decide⟩
  have huniv : (Finset.univ : Finset (StrictPair 3)) = {p01, p02, p12} := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [p01, p02, p12]
  have hdeg : ∀ w : StrictPair 3 → ℕ,
      pairDeg w 0 = w p01 + w p02 ∧ pairDeg w 1 = w p01 + w p12 ∧
      pairDeg w 2 = w p02 + w p12 := fun w ↦ by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      simp only [pairDeg, huniv, Finset.sum_insert (by decide : p01 ∉ ({p02, p12} : Finset _)),
        Finset.sum_insert (by decide : p02 ∉ ({p12} : Finset _)), Finset.sum_singleton,
        p01, p02, p12, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    omega
  have hfib : pairDegFiber 3 (fun _ ↦ 2) = {fun _ ↦ 1} := by
    ext w; simp only [mem_pairDegFiber, Finset.mem_singleton, funext_iff]
    refine ⟨fun hw p ↦ ?_, fun hw i ↦ ?_⟩
    · have h0 : w p01 + w p02 = 2 := by simpa [(hdeg w).1] using hw 0
      have h1 : w p01 + w p12 = 2 := by simpa [(hdeg w).2.1] using hw 1
      have h2 : w p02 + w p12 = 2 := by simpa [(hdeg w).2.2] using hw 2
      have hp : p ∈ ({p01, p02, p12} : Finset (StrictPair 3)) := huniv ▸ Finset.mem_univ p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> omega
    · fin_cases i <;> simp [(hdeg w).1, (hdeg w).2.1, (hdeg w).2.2, hw]
  rw [hfib, Finset.sum_singleton, huniv,
    Finset.prod_insert (by decide : p01 ∉ ({p02, p12} : Finset _)),
    Finset.prod_insert (by decide : p02 ∉ ({p12} : Finset _)), Finset.prod_singleton]
  dsimp only [p01, p02, p12]
  rw [show (∫ ω, X 0 ω * X 2 ω ∂P) = ∫ ω, X 2 ω * X 0 ω ∂P by congr 1; ext ω; ring]; norm_num; ring

end MultivariateGaussian

/-! ### 4. Four-Variable Hermite Diagram Formula, Connected Covariance, and Fourth-Moment Bound -/

/-- Index set of nonnegative integer triples `(a, b, c)` summing to `m`, parametrizing the
four-variable Hermite diagram pairings `(01, 23)`, `(02, 13)`, and `(03, 12)`. -/
def hermiteDiagramTriples (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun t ↦ t.1 + t.2.1 + t.2.2 = m

/-- Definitional expansion of `hermiteDiagramTriples`. -/
lemma hermiteDiagramTriples_def :
    hermiteDiagramTriples = fun m : ℕ ↦
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = m := rfl

/-- Pointwise evaluation formula for `hermiteDiagramTriples`. -/
lemma hermiteDiagramTriples_apply (m : ℕ) :
    hermiteDiagramTriples m =
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = m := rfl

/-- Membership characterization for `hermiteDiagramTriples m`. -/
@[simp, grind =]
lemma mem_hermiteDiagramTriples {m : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ hermiteDiagramTriples m ↔ t.1 + t.2.1 + t.2.2 = m := by
  simp only [hermiteDiagramTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]; omega

/-- At degree `0`, `hermiteDiagramTriples 0` is the singleton `{(0, 0, 0)}`. -/
@[simp]
lemma hermiteDiagramTriples_zero : hermiteDiagramTriples 0 = {(0, 0, 0)} := by
  ext ⟨a, b, c⟩; simp only [mem_hermiteDiagramTriples, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- Every `hermiteDiagramTriples m` is nonempty (witnessed by `(m, 0, 0)`). -/
lemma hermiteDiagramTriples_nonempty (m : ℕ) : (hermiteDiagramTriples m).Nonempty :=
  ⟨(m, 0, 0), by simp⟩

/-- Combinatorial weight `(m!)^4 / ((a!)^2 * (b!)^2 * (c!)^2)` associated to a four-variable
Hermite diagram triple `(a, b, c)` of degree `m`. -/
noncomputable def hermiteDiagramWeight (m a b c : ℕ) : ℝ :=
  ((m.factorial : ℝ) ^ 4) /
    (((a.factorial : ℝ) ^ 2) * ((b.factorial : ℝ) ^ 2) * ((c.factorial : ℝ) ^ 2))

/-- Definitional expansion of `hermiteDiagramWeight`. -/
lemma hermiteDiagramWeight_def :
    hermiteDiagramWeight = fun m a b c : ℕ ↦
      ((m.factorial : ℝ) ^ 4) /
        (((a.factorial : ℝ) ^ 2) * ((b.factorial : ℝ) ^ 2) * ((c.factorial : ℝ) ^ 2)) := rfl

/-- Pointwise evaluation formula for `hermiteDiagramWeight`. -/
@[simp, grind =]
lemma hermiteDiagramWeight_apply (m a b c : ℕ) :
    hermiteDiagramWeight m a b c =
      ((m.factorial : ℝ) ^ 4) /
        (((a.factorial : ℝ) ^ 2) * ((b.factorial : ℝ) ^ 2) * ((c.factorial : ℝ) ^ 2)) := rfl

/-- Every four-variable Hermite diagram weight is strictly positive. -/
lemma hermiteDiagramWeight_pos (m a b c : ℕ) : 0 < hermiteDiagramWeight m a b c := by
  rw [hermiteDiagramWeight_apply]
  have hm : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have ha : (0 : ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hb : (0 : ℝ) < b.factorial := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hc : (0 : ℝ) < c.factorial := Nat.cast_pos.mpr (Nat.factorial_pos c)
  positivity

/-- Explicit universal constant `3 * ∑ t ∈ hermiteDiagramTriples m, hermiteDiagramWeight m t`
controlling fourth moments of partial sums of degree-`m` Hermite polynomials. -/
noncomputable def hermiteFourMomentConst (m : ℕ) : ℝ :=
  3 * ∑ t ∈ hermiteDiagramTriples m, hermiteDiagramWeight m t.1 t.2.1 t.2.2

/-- Definitional expansion of `hermiteFourMomentConst`. -/
lemma hermiteFourMomentConst_def :
    hermiteFourMomentConst = fun m : ℕ ↦
      3 * ∑ t ∈ hermiteDiagramTriples m, hermiteDiagramWeight m t.1 t.2.1 t.2.2 := rfl

/-- Pointwise evaluation formula for `hermiteFourMomentConst`. -/
lemma hermiteFourMomentConst_apply (m : ℕ) :
    hermiteFourMomentConst m =
      3 * ∑ t ∈ hermiteDiagramTriples m, hermiteDiagramWeight m t.1 t.2.1 t.2.2 := rfl

/-- The fourth-moment Hermite constant `hermiteFourMomentConst m` is strictly positive for every
degree `m : ℕ`. -/
lemma hermiteFourMomentConst_pos (m : ℕ) : 0 < hermiteFourMomentConst m :=
  mul_pos (by norm_num) (Finset.sum_pos
    (fun t _ ↦ hermiteDiagramWeight_pos m t.1 t.2.1 t.2.2) (hermiteDiagramTriples_nonempty m))

section FourVariableDiagrams

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Exact four-variable Hermite diagram formula.** For a centered unit-variance jointly Gaussian
quadruple `X : Fin 4 → Ω → ℝ` and any degree `m : ℕ`,
`∫ ω, H_m(X 0) * H_m(X 1) * H_m(X 2) * H_m(X 3) ∂P` equals the sum over `(a, b, c)` with
`a + b + c = m` of
`hermiteDiagramWeight m a b c * (R 0 1 * R 2 3)^a * (R 0 2 * R 1 3)^b * (R 0 3 * R 1 2)^c`. -/
theorem integral_hermite_mul_four_eq_sum {X : Fin 4 → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (m : ℕ) :
    ∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 2 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 3 ω) (Polynomial.hermite m) ∂P =
      ∑ t ∈ hermiteDiagramTriples m,
        hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
          ((∫ ω, X 0 ω * X 1 ω ∂P) * (∫ ω, X 2 ω * X 3 ω ∂P)) ^ t.1 *
          ((∫ ω, X 0 ω * X 2 ω ∂P) * (∫ ω, X 1 ω * X 3 ω ∂P)) ^ t.2.1 *
          ((∫ ω, X 0 ω * X 3 ω ∂P) * (∫ ω, X 1 ω * X 2 ω ∂P)) ^ t.2.2 := by
  have h := integral_prod_hermite_eq_sum_pairDegFiber hX hmean hvar (fun _ : Fin 4 ↦ m)
  simp only [Fin.prod_univ_four] at h; rw [h, Finset.mul_sum]
  let p01 : StrictPair 4 := ⟨(0, 1), by decide⟩; let p23 : StrictPair 4 := ⟨(2, 3), by decide⟩
  let p02 : StrictPair 4 := ⟨(0, 2), by decide⟩; let p13 : StrictPair 4 := ⟨(1, 3), by decide⟩
  let p03 : StrictPair 4 := ⟨(0, 3), by decide⟩; let p12 : StrictPair 4 := ⟨(1, 2), by decide⟩
  have huniv : (Finset.univ : Finset (StrictPair 4)) = {p01, p23, p02, p13, p03, p12} := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | simp [p01, p23, p02, p13, p03, p12]
  have hsum6 : ∀ f : StrictPair 4 → ℕ,
      ∑ p : StrictPair 4, f p = f p01 + f p23 + f p02 + f p13 + f p03 + f p12 := fun f ↦ by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; omega
  have hprod6 : ∀ f : StrictPair 4 → ℝ,
      ∏ p : StrictPair 4, f p = f p01 * f p23 * f p02 * f p13 * f p03 * f p12 := fun f ↦ by
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]; ring
  have hdeg : ∀ w : StrictPair 4 → ℕ,
      pairDeg w 0 = w p01 + w p02 + w p03 ∧ pairDeg w 1 = w p01 + w p13 + w p12 ∧
      pairDeg w 2 = w p23 + w p02 + w p12 ∧ pairDeg w 3 = w p23 + w p13 + w p03 := fun w ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [pairDeg, hsum6, p01, p23, p02, p13, p03, p12, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, add_zero, zero_add]
    all_goals omega
  let embed : ℕ × ℕ × ℕ → StrictPair 4 → ℕ := fun t p ↦
    if p = p01 ∨ p = p23 then t.1 else if p = p02 ∨ p = p13 then t.2.1 else t.2.2
  have hv : ∀ t : ℕ × ℕ × ℕ,
      embed t p01 = t.1 ∧ embed t p23 = t.1 ∧ embed t p02 = t.2.1 ∧
      embed t p13 = t.2.1 ∧ embed t p03 = t.2.2 ∧ embed t p12 = t.2.2 := fun t ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [embed, p01, p23, p02, p13, p03, p12]
  refine (Finset.sum_bij (fun t _ ↦ embed t) ?_ ?_ ?_ ?_).symm
  · intro t ht
    rw [mem_pairDegFiber]; rw [mem_hermiteDiagramTriples] at ht
    ext i; fin_cases i <;> simp [(hdeg _).1, (hdeg _).2.1, (hdeg _).2.2.1, (hdeg _).2.2.2, hv t, ht]
  · intro t₁ _ t₂ _ heq
    have h1 := congrFun heq p01; have h2 := congrFun heq p02; have h3 := congrFun heq p03
    simp only [hv t₁, hv t₂] at h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)
  · intro w hw
    rw [mem_pairDegFiber] at hw
    have h0 : w p01 + w p02 + w p03 = m := by simpa [(hdeg w).1] using congrFun hw 0
    have h1 : w p01 + w p13 + w p12 = m := by simpa [(hdeg w).2.1] using congrFun hw 1
    have h2 : w p23 + w p02 + w p12 = m := by simpa [(hdeg w).2.2.1] using congrFun hw 2
    have h3 : w p23 + w p13 + w p03 = m := by simpa [(hdeg w).2.2.2] using congrFun hw 3
    refine ⟨(w p01, w p02, w p03), mem_hermiteDiagramTriples.mpr h0, ?_⟩
    ext p
    have hp : p ∈ ({p01, p23, p02, p13, p03, p12} : Finset (StrictPair 4)) :=
      huniv ▸ Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hv] <;> omega
  · intro t _
    rw [hprod6, (hv t).1, (hv t).2.1, (hv t).2.2.1, (hv t).2.2.2.1, (hv t).2.2.2.2.1,
      (hv t).2.2.2.2.2, hermiteDiagramWeight_apply, mul_pow, mul_pow, mul_pow]
    dsimp only [p01, p23, p02, p13, p03, p12]; ring

/-- **Connected-diagram covariance identity for four-variable Hermite products.** Subtracting
`(∫ H_m(X 0) H_m(X 1)) * (∫ H_m(X 2) H_m(X 3))` from the four-variable Hermite diagram formula
removes exactly the disconnected `(m, 0, 0)` triple, leaving the sum over connected triples with
`1 ≤ t.2.1 + t.2.2`. -/
theorem cov_hermite_mul_eq_sum_connected {X : Fin 4 → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (m : ℕ) :
    ∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 2 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 3 ω) (Polynomial.hermite m) ∂P -
      (∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite m) ∂P) *
      (∫ ω, Polynomial.aeval (X 2 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 3 ω) (Polynomial.hermite m) ∂P) =
      ∑ t ∈ (hermiteDiagramTriples m).filter (fun t ↦ 1 ≤ t.2.1 + t.2.2),
        hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
          ((∫ ω, X 0 ω * X 1 ω ∂P) * (∫ ω, X 2 ω * X 3 ω ∂P)) ^ t.1 *
          ((∫ ω, X 0 ω * X 2 ω ∂P) * (∫ ω, X 1 ω * X 3 ω ∂P)) ^ t.2.1 *
          ((∫ ω, X 0 ω * X 3 ω ∂P) * (∫ ω, X 1 ω * X 2 ω ∂P)) ^ t.2.2 := by
  have hpair : ∀ a b : Fin 4,
      HasGaussianLaw (fun ω (i : Fin 2) ↦ (if i = 0 then X a else X b) ω) P := fun a b ↦ by
    let L : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.proj (if i = 0 then a else b)
    simpa only [show (L ∘ fun ω i ↦ X i ω) = fun ω (i : Fin 2) ↦ (if i = 0 then X a else X b) ω by
      ext ω i; fin_cases i <;> rfl] using hX.map L
  have h01 := integral_hermite_mul_two (hpair 0 1)
    (fun i ↦ by fin_cases i <;> exact hmean _) (fun i ↦ by fin_cases i <;> exact hvar _) m m
  have h23 := integral_hermite_mul_two (hpair 2 3)
    (fun i ↦ by fin_cases i <;> exact hmean _) (fun i ↦ by fin_cases i <;> exact hvar _) m m
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h01 h23
  rw [integral_hermite_mul_four_eq_sum hX hmean hvar m, h01, h23,
    ← Finset.add_sum_erase _ _ (by simp : (m, 0, 0) ∈ hermiteDiagramTriples m)]
  have herase : (hermiteDiagramTriples m).erase (m, 0, 0) =
      (hermiteDiagramTriples m).filter (fun t ↦ 1 ≤ t.2.1 + t.2.2) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_erase, Finset.mem_filter, mem_hermiteDiagramTriples, ne_eq, Prod.mk.injEq]
    omega
  rw [herase]
  have hdisconn : hermiteDiagramWeight m m 0 0 *
      ((∫ ω, X 0 ω * X 1 ω ∂P) * (∫ ω, X 2 ω * X 3 ω ∂P)) ^ m *
      ((∫ ω, X 0 ω * X 2 ω ∂P) * (∫ ω, X 1 ω * X 3 ω ∂P)) ^ 0 *
      ((∫ ω, X 0 ω * X 3 ω ∂P) * (∫ ω, X 1 ω * X 2 ω ∂P)) ^ 0 =
      ((m.factorial : ℝ) * (∫ ω, X 0 ω * X 1 ω ∂P) ^ m) *
      ((m.factorial : ℝ) * (∫ ω, X 2 ω * X 3 ω ∂P) ^ m) := by
    rw [hermiteDiagramWeight_apply, mul_pow]
    simp only [Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, pow_zero]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  dsimp only; linarith

/-- **Absolute connected-diagram covariance bound.** Triangle-inequality upper bound on the
four-variable Hermite product covariance over connected diagram triples (`1 ≤ t.2.1 + t.2.2`). -/
theorem abs_cov_hermite_mul_le {X : Fin 4 → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (m : ℕ) :
    |∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 2 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 3 ω) (Polynomial.hermite m) ∂P -
      (∫ ω, Polynomial.aeval (X 0 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 1 ω) (Polynomial.hermite m) ∂P) *
      (∫ ω, Polynomial.aeval (X 2 ω) (Polynomial.hermite m) *
        Polynomial.aeval (X 3 ω) (Polynomial.hermite m) ∂P)| ≤
      ∑ t ∈ (hermiteDiagramTriples m).filter (fun t ↦ 1 ≤ t.2.1 + t.2.2),
        hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
          (|∫ ω, X 0 ω * X 1 ω ∂P| * |∫ ω, X 2 ω * X 3 ω ∂P|) ^ t.1 *
          (|∫ ω, X 0 ω * X 2 ω ∂P| * |∫ ω, X 1 ω * X 3 ω ∂P|) ^ t.2.1 *
          (|∫ ω, X 0 ω * X 3 ω ∂P| * |∫ ω, X 1 ω * X 2 ω ∂P|) ^ t.2.2 := by
  rw [cov_hermite_mul_eq_sum_connected hX hmean hvar m]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
  simp only [abs_mul, abs_pow, abs_of_pos (hermiteDiagramWeight_pos m t.1 t.2.1 t.2.2)]

private lemma pow_mul_pow_mul_pow_le_sum_pow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b c m : ℕ} (habc : a + b + c = m) :
    x ^ a * y ^ b * z ^ c ≤ x ^ m + y ^ m + z ^ m := by
  have h1 : x ^ a * y ^ b * z ^ c ≤ (max x (max y z)) ^ m := by
    rw [← habc, pow_add, pow_add]
    gcongr
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rcases max_choice x (max y z) with hMx | hMyz
  · rw [hMx] at h1; linarith [pow_nonneg hy m, pow_nonneg hz m]
  · rcases max_choice y z with hMy | hMz <;> rw [hMyz] at h1
    · rw [hMy] at h1; linarith [pow_nonneg hx m, pow_nonneg hz m]
    · rw [hMz] at h1; linarith [pow_nonneg hx m, pow_nonneg hy m]

/-- **Fourth-moment partial-sum bound for Hermite polynomials of a Gaussian sequence.** If every
4-tuple `(X a, X b, X c, X d)` is centered unit-variance jointly Gaussian with pairwise
correlations `R i j = ∫ ω, X i ω * X j ω ∂P`, then for every degree `m : ℕ` and length `l : ℕ`,
`∫ ω, (∑ i < l, H_m(X i ω)) ^ 4 ∂P` is bounded by
`hermiteFourMomentConst m * (∑ i < l, ∑ j < l, |R i j| ^ m) ^ 2`. -/
theorem integral_sum_hermite_pow_four_le {X : ℕ → Ω → ℝ}
    (hG : ∀ a b c d : ℕ, HasGaussianLaw (fun ω (i : Fin 4) ↦ ![X a, X b, X c, X d] i ω) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) (m l : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range l, Polynomial.aeval (X i ω) (Polynomial.hermite m)) ^ 4 ∂P ≤
      hermiteFourMomentConst m *
        (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, |∫ ω, X i ω * X j ω ∂P| ^ m) ^ 2 := by
  let R : ℕ → ℕ → ℝ := fun a b ↦ ∫ ω, X a ω * X b ω ∂P
  let S : ℝ := ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, |R i j| ^ m
  let U : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.range l
  have hmemU : ∀ u : Fin 4 → ℕ, u ∈ U ↔ ∀ a, u a ∈ Finset.range l := fun u ↦ Fintype.mem_piFinset
  have hexp : ∀ ω, (∑ i ∈ Finset.range l, Polynomial.aeval (X i ω) (Polynomial.hermite m)) ^ 4 =
      ∑ u ∈ U, ∏ a : Fin 4, Polynomial.aeval (X (u a) ω) (Polynomial.hermite m) := fun ω ↦ by
    simpa [U, Finset.prod_const] using (Finset.prod_univ_sum (t := fun _ : Fin 4 ↦ Finset.range l)
      (f := fun _ i ↦ Polynomial.aeval (X i ω) (Polynomial.hermite m)))
  have hU_gauss : ∀ u : Fin 4 → ℕ, HasGaussianLaw (fun ω a ↦ X (u a) ω) P := fun u ↦ by
    convert hG (u 0) (u 1) (u 2) (u 3) using 1
    ext ω a; fin_cases a <;> rfl
  simp_rw [hexp]
  rw [integral_finsetSum U fun u _ ↦ integrable_prod_aeval_hermite (hU_gauss u) (fun _ ↦ m)]
  have h4term : ∀ u : Fin 4 → ℕ,
      ∫ ω, ∏ a : Fin 4, Polynomial.aeval (X (u a) ω) (Polynomial.hermite m) ∂P =
      ∑ t ∈ hermiteDiagramTriples m,
        hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
          (R (u 0) (u 1) * R (u 2) (u 3)) ^ t.1 *
          (R (u 0) (u 2) * R (u 1) (u 3)) ^ t.2.1 *
          (R (u 0) (u 3) * R (u 1) (u 2)) ^ t.2.2 := fun u ↦ by
    simpa only [Fin.prod_univ_four, R] using
      integral_hermite_mul_four_eq_sum (hU_gauss u) (fun a ↦ hmean (u a)) (fun a ↦ hvar (u a)) m
  simp_rw [h4term]; rw [Finset.sum_comm, hermiteFourMomentConst_apply,
    show 3 * (∑ t ∈ hermiteDiagramTriples m, hermiteDiagramWeight m t.1 t.2.1 t.2.2) * S ^ 2 =
      ∑ t ∈ hermiteDiagramTriples m, hermiteDiagramWeight m t.1 t.2.1 t.2.2 * (3 * S ^ 2) by
        rw [← Finset.sum_mul]; ring]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hermiteDiagramWeight_pos m t.1 t.2.1 t.2.2).le
  have hperm : ∀ σ : Equiv.Perm (Fin 4),
      ∑ u ∈ U, (|R (u (σ 0)) (u (σ 1))| * |R (u (σ 2)) (u (σ 3))|) ^ m = S ^ 2 := fun σ ↦ by
    have hbij : ∑ u ∈ U, (|R (u (σ 0)) (u (σ 1))| * |R (u (σ 2)) (u (σ 3))|) ^ m =
        ∑ v ∈ U, (|R (v 0) (v 1)| * |R (v 2) (v 3)|) ^ m :=
      Finset.sum_bij (fun u _ ↦ u ∘ σ)
        (fun u hu ↦ (hmemU _).mpr fun a ↦ (hmemU u).mp hu (σ a))
        (fun u₁ _ u₂ _ h ↦ funext fun b ↦ by
          simpa [Function.comp_apply] using congrFun h (σ.symm b))
        (fun v hv ↦ ⟨v ∘ σ.symm, (hmemU _).mpr fun a ↦ (hmemU v).mp hv (σ.symm a),
          by ext a; simp⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    let e4 : ((ℕ × ℕ) × ℕ × ℕ) ≃ (Fin 4 → ℕ) :=
      { toFun := fun p i ↦ match i with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2.1 | 3 => p.2.2
        invFun := fun v ↦ ((v 0, v 1), (v 2, v 3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
    have hprod4 : ∑ v ∈ U, (|R (v 0) (v 1)| * |R (v 2) (v 3)|) ^ m =
        ∑ p ∈ (Finset.range l ×ˢ Finset.range l) ×ˢ (Finset.range l ×ˢ Finset.range l),
          (|R p.1.1 p.1.2| ^ m) * (|R p.2.1 p.2.2| ^ m) :=
      Finset.sum_bij (fun v _ ↦ e4.symm v)
        (fun v hv ↦ by
          simp [e4, (hmemU v).mp hv 0, (hmemU v).mp hv 1, (hmemU v).mp hv 2, (hmemU v).mp hv 3])
        (fun _ _ _ _ h ↦ e4.symm.injective h)
        (fun p hp ↦ ⟨e4 p, (hmemU _).mpr fun i ↦ by
          simp only [Finset.mem_product] at hp; fin_cases i <;> simp [e4, hp],
          e4.symm_apply_apply p⟩)
        (fun _ _ ↦ by simp [e4, mul_pow])
    rw [hprod4, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_product, sq]
    rfl
  have hS1 : ∑ u ∈ U, (|R (u 0) (u 1)| * |R (u 2) (u 3)|) ^ m = S ^ 2 := by
    simpa using hperm 1
  have hS2 : ∑ u ∈ U, (|R (u 0) (u 2)| * |R (u 1) (u 3)|) ^ m = S ^ 2 := by
    simpa [Equiv.swap_apply_def] using hperm (Equiv.swap (1 : Fin 4) 2)
  have hS3 : ∑ u ∈ U, (|R (u 0) (u 3)| * |R (u 1) (u 2)|) ^ m = S ^ 2 := by
    have h3 : ∑ u ∈ U, (|R (u 0) (u 3)| * |R (u 2) (u 1)|) ^ m = S ^ 2 := by
      simpa [Equiv.swap_apply_def] using hperm (Equiv.swap (1 : Fin 4) 3)
    rw [← h3]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show R (u 2) (u 1) = R (u 1) (u 2) by dsimp [R]; congr 1; ext ω; ring]
  calc ∑ u ∈ U, (R (u 0) (u 1) * R (u 2) (u 3)) ^ t.1 *
        ((R (u 0) (u 2) * R (u 1) (u 3)) ^ t.2.1 * (R (u 0) (u 3) * R (u 1) (u 2)) ^ t.2.2)
      ≤ ∑ u ∈ U, ((|R (u 0) (u 1)| * |R (u 2) (u 3)|) ^ m +
        (|R (u 0) (u 2)| * |R (u 1) (u 3)|) ^ m +
        (|R (u 0) (u 3)| * |R (u 1) (u 2)|) ^ m) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hle := le_abs_self ((R (u 0) (u 1) * R (u 2) (u 3)) ^ t.1 *
          ((R (u 0) (u 2) * R (u 1) (u 3)) ^ t.2.1 * (R (u 0) (u 3) * R (u 1) (u 2)) ^ t.2.2))
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_mul, abs_mul, abs_mul] at hle
        exact hle.trans (by
          rw [← mul_assoc]
          exact pow_mul_pow_mul_pow_le_sum_pow (by positivity) (by positivity) (by positivity)
            (mem_hermiteDiagramTriples.mp ht))
    _ = 3 * S ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        rw [hS1, hS2, hS3]; ring

end FourVariableDiagrams

/-! ### 5. Concrete Standard Gaussian Witnesses -/

private lemma hasGaussianLaw_const_tuple (k : ℕ) :
    HasGaussianLaw (fun x (_ : Fin k) ↦ x) (gaussianReal 0 1) := by
  let L : ℝ →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  simpa only [show (L ∘ id) = fun x (_ : Fin k) ↦ x by ext x i; rfl] using
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    sub_zero, NNReal.coe_one] using variance_fun_id_gaussianReal (μ := 0) (v := 1)

/-- Concrete witness on `gaussianReal 0 1`: the third moment of the degree-2 probabilists' Hermite
polynomial `H_2(x) = x ^ 2 - 1` equals `8`. -/
theorem integral_hermite_two_cube_gaussianReal :
    ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite 2)) ^ 3 ∂gaussianReal 0 1 = 8 := by
  have h := integral_hermite_two_mul_three (X := fun (_ : Fin 3) (x : ℝ) ↦ x)
    (hasGaussianLaw_const_tuple 3) (fun _ ↦ integral_id_gaussianReal)
    (fun _ ↦ integral_sq_gaussianReal_zero_one)
  have hsq : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
    simpa only [← sq] using integral_sq_gaussianReal_zero_one
  rw [show (fun x : ℝ ↦ (Polynomial.aeval x (Polynomial.hermite 2)) ^ 3) =
      fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 2) *
        Polynomial.aeval x (Polynomial.hermite 2) *
        Polynomial.aeval x (Polynomial.hermite 2) by ext x; ring, h, hsq]; norm_num

/-- Concrete witness on `gaussianReal 0 1`: the fourth moment of the degree-2 probabilists' Hermite
polynomial `H_2(x) = x ^ 2 - 1` equals `60`. -/
theorem integral_hermite_two_pow_four_gaussianReal :
    ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite 2)) ^ 4 ∂gaussianReal 0 1 = 60 := by
  have h := integral_hermite_mul_four_eq_sum (X := fun (_ : Fin 4) (x : ℝ) ↦ x)
    (hasGaussianLaw_const_tuple 4) (fun _ ↦ integral_id_gaussianReal)
    (fun _ ↦ integral_sq_gaussianReal_zero_one) 2
  have hsq : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
    simpa only [← sq] using integral_sq_gaussianReal_zero_one
  have htri2 : hermiteDiagramTriples 2 =
      {(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)} := by decide
  rw [show (fun x : ℝ ↦ (Polynomial.aeval x (Polynomial.hermite 2)) ^ 4) =
      fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 2) *
        Polynomial.aeval x (Polynomial.hermite 2) *
        Polynomial.aeval x (Polynomial.hermite 2) *
        Polynomial.aeval x (Polynomial.hermite 2) by ext x; ring, h, hsq, htri2]
  simp only [mul_one, one_pow, hermiteDiagramWeight_apply]; norm_num [Nat.factorial]

end ProbabilityTheory
