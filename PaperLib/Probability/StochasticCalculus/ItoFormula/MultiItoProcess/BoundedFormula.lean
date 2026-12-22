module

public import PaperLib.Probability.HypoellipticDiffusion.PowerSeriesIto
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Polynomial and `C²` Itô Formulas for Locally Bounded Multi-Brownian Itô Processes

This module proves the one-dimensional polynomial and global `C²` Itô formulas for locally bounded
multi-Brownian Itô processes (`ProbabilityTheory.IsBoundedMultiItoProcess`):

1. `ProbabilityTheory.IsBoundedMultiItoProcess.comp_polynomial`: proved by finite linear
   combination of `IsBoundedMultiItoProcess.pow`.
2. `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff`: proved via Bernstein uniform
   polynomial approximation of $F''$ integrated twice on $[-M, M]$ and passed to the limit in $L^1$
   using the Itô isometry.

## Main declarations

* `ProbabilityTheory.IsBoundedMultiItoProcess.comp_polynomial`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open PaperLib.ProbabilityTheory
  (isBoundedMultiItoProcess_congr_drift_diff isBoundedMultiItoProcess_finsetSum)
open scoped NNReal ENNReal Topology

/-! ### 1. Bernstein polynomial approximation and `L²`/`L¹` helpers -/

section PrivateHelpers

private lemma continuous_deriv_deriv_of_contDiff_two {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv_one

private noncomputable def polyIntegral (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Q.support, Polynomial.C (Q.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)

private lemma derivative_polyIntegral (Q : Polynomial ℝ) : (polyIntegral Q).derivative = Q := by
  classical
  simp only [polyIntegral, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
    Nat.add_sub_cancel]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Q.as_sum_support_C_mul_X_pow.symm
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  congr 2; push_cast; field_simp

private lemma integral_sq_eq_eLpNorm_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, (f x) ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (p := 2) (f := f)
    (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  have h2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have h3 : (eLpNorm f 2 μ).toReal = (∫ x, (f x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [h1, ENNReal.toReal_ofNat, h2, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h3, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    one_div_mul_cancel two_ne_zero, Real.rpow_one]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  have hcs := ENNReal.toReal_mono hZ.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (μ := P) (f := Z))
  rw [eLpNorm_one_eq_lintegral_eNorm hZ.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hZ.aestronglyMeasurable] at hcs
  have hsq : (eLpNorm Z 2 P).toReal = Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
    rw [integral_sq_eq_eLpNorm_toReal_sq hZ, Real.sqrt_sq ENNReal.toReal_nonneg]
  simpa only [Real.norm_eq_abs, hsq] using hcs

private lemma abs_le_two_mul_iSup_of_hasDerivAt {M : ℝ} (hM : 0 < M) {g g' : ℝ → ℝ}
    (hg' : Continuous g') (hd : ∀ y, HasDerivAt g (g' y) y) (hg0 : g (-M) = 0)
    (x : Icc (-M) M) :
    |g x.val| ≤ (2 * M) * ⨆ y : Icc (-M) M, |g' y.val| := by
  have : Nonempty (Icc (-M) M) := ⟨⟨-M, left_mem_Icc.mpr (by linarith)⟩⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg'.continuousOn
  have hbdd : BddAbove (range fun y : Icc (-M) M ↦ |g' y.val|) :=
    ⟨C, by rintro _ ⟨y, rfl⟩; simpa only [Real.norm_eq_abs] using hC y.val y.property⟩
  have hgx : g x.val = ∫ y in (-M)..x.val, g' y := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -M) (b := x.val)
      (fun y _ ↦ hd y) (hg'.intervalIntegrable _ _)
    rw [hg0, sub_zero] at hftc; exact hftc.symm
  rw [hgx]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -M) (b := x.val)
    (C := ⨆ y : Icc (-M) M, |g' y.val|) (f := g') fun y hy ↦ by
    rw [uIoc_of_le x.property.1] at hy; rw [Real.norm_eq_abs]
    exact le_ciSup hbdd ⟨y, ⟨hy.1.le, hy.2.trans x.property.2⟩⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr x.property.1)] at hbd
  exact (hbd.trans (mul_le_mul_of_nonneg_left (by linarith [x.property.2])
    (Real.iSup_nonneg fun _ ↦ abs_nonneg _))).trans_eq (mul_comm _ _)

private lemma exists_poly_approx_contDiff_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {M : ℝ} (hM : 0 < M) :
    ∃ Pn : ℕ → Polynomial ℝ,
      Tendsto (fun n ↦ ⨆ x : Icc (-M) M, |F x.val - (Pn n).eval x.val|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ⨆ x : Icc (-M) M, |deriv F x.val - (Pn n).derivative.eval x.val|)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ⨆ x : Icc (-M) M,
        |deriv (deriv F) x.val - (Pn n).derivative.derivative.eval x.val|) atTop (𝓝 0) := by
  let f : C(unitInterval, ℝ) := ⟨fun u ↦ deriv (deriv F) (-M + 2 * M * (u : ℝ)),
    (continuous_deriv_deriv_of_contDiff_two hF).comp
      (continuous_const.add (continuous_const.mul continuous_subtypeVal))⟩
  let uPoly : Polynomial ℝ := Polynomial.C (1 / (2 * M)) * (Polynomial.X + Polynomial.C M)
  let Qn (n : ℕ) : Polynomial ℝ := ∑ k : Fin (n + 1),
    Polynomial.C (f (bernstein.z k)) * (bernsteinPolynomial ℝ n k.val).comp uPoly
  let Rn (n : ℕ) : Polynomial ℝ :=
    polyIntegral (Qn n) + Polynomial.C (deriv F (-M) - (polyIntegral (Qn n)).eval (-M))
  let Pn (n : ℕ) : Polynomial ℝ :=
    polyIntegral (Rn n) + Polynomial.C (F (-M) - (polyIntegral (Rn n)).eval (-M))
  have hPn' (n : ℕ) : (Pn n).derivative = Rn n := by simp [Pn, derivative_polyIntegral]
  have hPn'' (n : ℕ) : (Pn n).derivative.derivative = Qn n := by
    rw [hPn']; simp [Rn, derivative_polyIntegral]
  have hQn_eval (n : ℕ) (x : Icc (-M) M) :
      (Qn n).eval x.val = bernsteinApproximation n f ⟨(x.val + M) / (2 * M),
        ⟨div_nonneg (by linarith [x.property.1]) (by positivity),
         div_le_one_of_le₀ (by linarith [x.property.2]) (by positivity)⟩⟩ := by
    rw [bernsteinApproximation.apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hux : (1 / (2 * M)) * (x.val + M) = (x.val + M) / (2 * M) := by ring
    simp only [uPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, bernstein_apply, bernsteinPolynomial,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, hux,
      smul_eq_mul]; ring
  have : Nonempty (Icc (-M) M) := ⟨⟨-M, left_mem_Icc.mpr (by linarith)⟩⟩
  have hbern := ContinuousMap.tendsto_iff_tendstoUniformly.mp (bernsteinApproximation_uniform f)
  have hε₂ : Tendsto (fun n ↦ ⨆ x : Icc (-M) M,
      |deriv (deriv F) x.val - (Qn n).eval x.val|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hbern (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    refine lt_of_le_of_lt (ciSup_le fun x ↦ ?_) (half_lt_self hε)
    let u : unitInterval :=
        ⟨(x.val + M) / (2 * M), ⟨div_nonneg (by linarith [x.property.1]) (by positivity),
      div_le_one_of_le₀ (by linarith [x.property.2]) (by positivity)⟩⟩
    have hfu : f u = deriv (deriv F) x.val := by
      dsimp [f, u]; congr 1; have hM0 : M ≠ 0 := hM.ne'; field_simp; ring
    have hdist := hn u; rw [Real.dist_eq, hfu, ← hQn_eval n x] at hdist; exact hdist.le
  have hε₁ : Tendsto (fun n ↦ ⨆ x : Icc (-M) M,
      |deriv F x.val - (Pn n).derivative.eval x.val|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ ciSup_le fun x ↦ abs_le_two_mul_iSup_of_hasDerivAt hM
        ((continuous_deriv_deriv_of_contDiff_two hF).sub (Qn n).continuous)
        (fun y ↦ by
          rw [← hPn'' n]
          exact ((hF.deriv' (n := 1)).differentiable (by norm_num) y).hasDerivAt.sub
            ((Pn n).derivative.hasDerivAt y))
        (by rw [hPn']; simp [Rn]) x)
      (by simpa using hε₂.const_mul (2 * M))
  have hε₀ : Tendsto (fun n ↦ ⨆ x : Icc (-M) M, |F x.val - (Pn n).eval x.val|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ ciSup_le fun x ↦ abs_le_two_mul_iSup_of_hasDerivAt hM
        ((hF.continuous_deriv (by norm_num)).sub (Pn n).derivative.continuous)
        (fun y ↦ (hF.differentiable (by norm_num) y).hasDerivAt.sub ((Pn n).hasDerivAt y))
        (by simp [Pn]) x)
      (by simpa using hε₁.const_mul (2 * M))
  exact ⟨Pn, hε₀, hε₁, hε₂.congr fun n ↦ by simp_rw [hPn'']⟩

private lemma eval_derivative_X_pow (n : ℕ) (x : ℝ) :
    (Polynomial.X ^ n : Polynomial ℝ).derivative.eval x = powDeriv n x := by
  cases n <;> simp

private lemma eval_derivative_derivative_X_pow (n : ℕ) (x : ℝ) :
    (Polynomial.X ^ n : Polynomial ℝ).derivative.derivative.eval x = powDeriv2 n x := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      simp only [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.derivative_C_mul_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        powDeriv2_add_two]

private lemma le_ciSup_abs_on_Icc {R : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    {x : ℝ} (hx : x ∈ Icc (-R) R) :
    |φ x| ≤ ⨆ y : Icc (-R) R, |φ y.val| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hφ.continuousOn
  have hbdd : BddAbove (range fun y : Icc (-R) R ↦ |φ y.val|) :=
    ⟨C, by rintro _ ⟨y, rfl⟩; simpa only [Real.norm_eq_abs] using hC y.val y.property⟩
  exact le_ciSup hbdd ⟨x, hx⟩

end PrivateHelpers

namespace ProbabilityTheory

/-! ### 2. Polynomial and `C²` Itô formulas for `IsBoundedMultiItoProcess` -/

section BoundedItoFormula

variable {κ : Type*} [Fintype κ]

/-- **Polynomial 1D Itô formula** for locally bounded multi-Brownian Itô processes. -/
theorem IsBoundedMultiItoProcess.comp_polynomial
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) (P : Polynomial ℝ) :
    IsBoundedMultiItoProcess (fun t ω ↦ P.eval (X t ω)) (fun ω ↦ P.eval (X₀ ω))
      (fun t ω ↦ P.derivative.eval (X t ω) * a t ω +
        (1 / 2 : ℝ) * P.derivative.derivative.eval (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ P.derivative.eval (X t ω) * b k t ω) := by
  classical
  have hsum := isBoundedMultiItoProcess_finsetSum P.support
    fun n _ ↦ (hX.pow n).const_mul (P.coeff n)
  have hX_eq : (fun t ω ↦ ∑ n ∈ P.support, P.coeff n * (X t ω) ^ n) =
      fun t ω ↦ P.eval (X t ω) := by
    ext t ω; conv_rhs => rw [P.as_sum_support_C_mul_X_pow]; simp [Polynomial.eval_finsetSum]
  have hX0_eq : (fun ω ↦ ∑ n ∈ P.support, P.coeff n * (X₀ ω) ^ n) =
      fun ω ↦ P.eval (X₀ ω) := by
    ext ω; conv_rhs => rw [P.as_sum_support_C_mul_X_pow]; simp [Polynomial.eval_finsetSum]
  have hP'_eval (x : ℝ) : P.derivative.eval x = ∑ n ∈ P.support, P.coeff n * powDeriv n x := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, eval_derivative_X_pow]
  have hP''_eval (x : ℝ) : P.derivative.derivative.eval x =
      ∑ n ∈ P.support, P.coeff n * powDeriv2 n x := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, eval_derivative_derivative_X_pow]
  rw [hX_eq, hX0_eq] at hsum
  refine isBoundedMultiItoProcess_congr_drift_diff hsum (fun t ω ↦ ?_) (fun k t ω ↦ ?_)
  · rw [hP'_eval, hP''_eval, Finset.sum_mul, Finset.mul_sum (s := P.support), Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [hP'_eval, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Global `C²` 1D Itô formula** for locally bounded multi-Brownian Itô processes, proved via
Bernstein uniform polynomial approximation of `F''` integrated twice on `[-M, M]`. -/
theorem IsBoundedMultiItoProcess.comp_contDiff
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    IsBoundedMultiItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ deriv F (X t ω) * a t ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ deriv F (X t ω) * b k t ω) := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hF_cont : Continuous F := hF.continuous
  have hF'_cont : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  have hF''_cont : Continuous (deriv (deriv F)) := continuous_deriv_deriv_of_contDiff_two hF
  let aF : ℝ≥0 → MultiWienerSpace κ → ℝ := fun t ω ↦
    deriv F (X t ω) * a t ω + (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2
  let bF : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k t ω ↦ deriv F (X t ω) * b k t ω
  have hcomp_pred {φ : ℝ → ℝ} (hφ : Continuous φ) :
      IsStronglyPredictable ℱ (fun t ω ↦ φ (X t ω)) :=
    hφ.comp_stronglyMeasurable hX.isStronglyPredictable_X
  have hcomp_bdd {φ : ℝ → ℝ} (hφ : Continuous φ) (T : ℝ≥0) :
      ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |φ (X t ω)| ≤ M := by
    obtain ⟨MX, hMX⟩ := hX.local_bound_X T; let R : ℝ := max 0 MX
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hφ.continuousOn
    refine ⟨M, fun t ht ω ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using
      hM (X t ω) (abs_le.mp ((hMX t ht ω).trans (le_max_right 0 MX)))
  have hpred_aF : IsStronglyPredictable ℱ aF := by
    have hsum : IsStronglyPredictable ℱ (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
          ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        (continuous_pow 2).comp_stronglyMeasurable (hX.isStronglyPredictable_diff k)
    exact ((hcomp_pred hF'_cont).mul hX.isStronglyPredictable_drift).add
      (((hcomp_pred hF''_cont).const_mul (1 / 2 : ℝ)).mul hsum)
  have hbdd_aF (T : ℝ≥0) : ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |aF t ω| ≤ M := by
    obtain ⟨Mg', hMg'⟩ := hcomp_bdd hF'_cont T; obtain ⟨Mg'', hMg''⟩ := hcomp_bdd hF''_cont T
    obtain ⟨Ma, hMa⟩ := hX.local_bound_drift T; obtain ⟨Mb, hMb⟩ := hX.local_bound_diff T
    let M1 := max 0 Mg'; let M2 := max 0 Mg''; let M3 := max 0 Ma; let M4 := max 0 Mb
    refine ⟨M1 * M3 + (1 / 2 : ℝ) * M2 * ((Fintype.card κ : ℝ) * M4 ^ 2), fun t ht ω ↦ ?_⟩
    have h1 : |deriv F (X t ω) * a t ω| ≤ M1 * M3 := by
      rw [abs_mul]; exact mul_le_mul ((hMg' t ht ω).trans (le_max_right _ _))
        ((hMa t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
    have hsum : |∑ k : κ, (b k t ω) ^ 2| ≤ (Fintype.card κ : ℝ) * M4 ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hle : ∑ k : κ, (b k t ω) ^ 2 ≤ ∑ _k : κ, M4 ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hMb k t ht ω).trans (le_max_right _ _)) 2
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle
    have h2 : |(1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2| ≤
        (1 / 2 : ℝ) * M2 * ((Fintype.card κ : ℝ) * M4 ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hMg'' t ht ω).trans (le_max_right _ _))
        (by positivity)) hsum (abs_nonneg _) (mul_nonneg (by positivity) (le_max_left _ _))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hpred_bF (k : κ) : IsStronglyPredictable ℱ (bF k) :=
    (hcomp_pred hF'_cont).mul (hX.isStronglyPredictable_diff k)
  have hbdd_bF (T : ℝ≥0) : ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |bF k t ω| ≤ M := by
    obtain ⟨Mg', hMg'⟩ := hcomp_bdd hF'_cont T; obtain ⟨Mb, hMb⟩ := hX.local_bound_diff T
    refine ⟨max 0 Mg' * max 0 Mb, fun k t ht ω ↦ ?_⟩; rw [abs_mul]
    exact mul_le_mul ((hMg' t ht ω).trans (le_max_right _ _))
      ((hMb k t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hbi_bF (k : κ) : BrownianIntegrable ℱ P (bF k) :=
    brownianIntegrable_of_local_bound (hpred_bF k) fun T ↦ by
      obtain ⟨M, hM⟩ := hbdd_bF T; exact ⟨M, hM k⟩
  refine ⟨hcomp_pred hF_cont, hX.ae_continuous_X.mono fun _ h ↦ hF_cont.comp h,
    hcomp_bdd hF_cont, hpred_aF, hbdd_aF, hpred_bF, hbdd_bF, fun t ↦ ?_⟩
  obtain ⟨MX, hMX⟩ := hX.local_bound_X t; obtain ⟨Ma, hMa⟩ := hX.local_bound_drift t
  obtain ⟨Mb, hMb⟩ := hX.local_bound_diff t
  let R : ℝ := max 1 MX
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 MX)
  have hX_R : ∀ s ≤ t, ∀ ω, X s ω ∈ Icc (-R) R := fun s hs ω ↦
    abs_le.mp ((hMX s hs ω).trans (le_max_right 1 MX))
  let Ma' := max 0 Ma; let Mb' := max 0 Mb
  obtain ⟨Pn, hε₀_lim, hε₁_lim, hε₂_lim⟩ := exists_poly_approx_contDiff_two hF hR_pos
  let ε₀ (n : ℕ) : ℝ := ⨆ x : Icc (-R) R, |F x.val - (Pn n).eval x.val|
  let ε₁ (n : ℕ) : ℝ := ⨆ x : Icc (-R) R, |deriv F x.val - (Pn n).derivative.eval x.val|
  let ε₂ (n : ℕ) : ℝ :=
    ⨆ x : Icc (-R) R, |deriv (deriv F) x.val - (Pn n).derivative.derivative.eval x.val|
  have : Nonempty (Icc (-R) R) := ⟨⟨-R, left_mem_Icc.mpr (by linarith)⟩⟩
  have hε₁_nn (n : ℕ) : 0 ≤ ε₁ n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hε₂_nn (n : ℕ) : 0 ≤ ε₂ n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hdiff_F (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-R) R) : |F x - (Pn n).eval x| ≤ ε₀ n :=
    le_ciSup_abs_on_Icc (hF_cont.sub (Pn n).continuous) hx
  have hdiff_F' (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-R) R) :
      |deriv F x - (Pn n).derivative.eval x| ≤ ε₁ n :=
    le_ciSup_abs_on_Icc (hF'_cont.sub (Pn n).derivative.continuous) hx
  have hdiff_F'' (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-R) R) :
      |deriv (deriv F) x - (Pn n).derivative.derivative.eval x| ≤ ε₂ n :=
    le_ciSup_abs_on_Icc (hF''_cont.sub (Pn n).derivative.derivative.continuous) hx
  let aN (n : ℕ) : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦
    (Pn n).derivative.eval (X s ω) * a s ω +
      (1 / 2 : ℝ) * (Pn n).derivative.derivative.eval (X s ω) * ∑ k : κ, (b k s ω) ^ 2
  let bN (n : ℕ) : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k s ω ↦
    (Pn n).derivative.eval (X s ω) * b k s ω
  have hN_ito (n : ℕ) := hX.comp_polynomial (Pn n)
  let LHS : MultiWienerSpace κ → ℝ := fun ω ↦
    F (X t ω) - (F (X₀ ω) + (∫ s in Ioc 0 t, aF s ω ∂nnvolume) + multiItoIntegral bF t ω)
  have hLHS_int : Integrable LHS P := by
    obtain ⟨Mg, hMg⟩ := hcomp_bdd hF_cont t; obtain ⟨MaF, hMaF⟩ := hbdd_aF t
    have hgXt : Integrable (fun ω ↦ F (X t ω)) P :=
      (integrable_const (max 0 Mg)).mono'
        (((hcomp_pred hF_cont).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hMg t le_rfl ω).trans (le_max_right _ _))
    have hgX0 : Integrable (fun ω ↦ F (X₀ ω)) P :=
      ((integrable_const (max 0 Mg)).mono'
        (((hcomp_pred hF_cont).stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hMg 0 zero_le ω).trans (le_max_right _ _))).congr
        (hX.zero_ae_eq.mono fun ω hω ↦ by simp [hω])
    have haF_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, aF s ω ∂nnvolume) P := by
      have hprod : Integrable (Function.uncurry aF) ((timeMeasure t).prod P) :=
        (integrable_const (max 0 MaF)).mono'
          (hpred_aF.mono ℱ.predictable_le_prod).aestronglyMeasurable
          ((ae_fst_mem_Ioc_timeMeasure_prod (P := P) t).mono fun p hp ↦ by
            rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
            exact (hMaF p.1 hp.2 p.2).trans (le_max_right _ _))
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
        hprod.integral_prod_right
    have hbF_int : Integrable (multiItoIntegral bF t) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hcW k) (hbi_bF k) t).integrable one_le_two
    exact hgXt.sub ((hgX0.add haF_int).add hbF_int)
  let err (n : ℕ) : ℝ := 2 * ε₀ n +
    (t : ℝ) * (Ma' * ε₁ n + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2 * ε₂ n) +
    (Fintype.card κ : ℝ) * Real.sqrt (t : ℝ) * Mb' * ε₁ n
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa [err] using ((hε₀_lim.const_mul 2).add
      (((hε₁_lim.const_mul Ma').add
        (hε₂_lim.const_mul ((1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2))).const_mul (t : ℝ))).add
      (hε₁_lim.const_mul ((Fintype.card κ : ℝ) * Real.sqrt (t : ℝ) * Mb'))
  have hbound_n (n : ℕ) : ∫ ω, |LHS ω| ∂P ≤ err n := by
    let Δb (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦ bF k s ω - bN n k s ω
    have hbi_Δb (k : κ) : BrownianIntegrable ℱ P (Δb k) :=
      brownianIntegrable_of_local_bound
        ((hpred_bF k).sub ((hN_ito n).isStronglyPredictable_diff k)) fun T ↦ by
        obtain ⟨M1, hM1⟩ := hbdd_bF T; obtain ⟨M2, hM2⟩ := (hN_ito n).local_bound_diff T
        exact ⟨M1 + M2, fun s hs ω ↦ (abs_sub _ _).trans (add_le_add (hM1 k s hs ω) (hM2 k s hs ω))⟩
    have hito_sub (k : κ) :=
      ((hW k).itoIntegral_sub_indist (hcW k) (hbi_bF k)
        ((hN_ito n).brownianIntegrable_diff k)).ae_eq_eval t
    have hito_L1 (k : κ) :
        ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P ≤ Real.sqrt (t : ℝ) * Mb' * ε₁ n := by
      have hiso := (hW k).integral_sq_itoIntegral (hcW k) (hbi_Δb k) t
      have hsq_le : ∫ p, (Δb k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
          (t : ℝ) * (Mb' * ε₁ n) ^ 2 := by
        have hvol : ((timeMeasure t).prod P).real univ = (t : ℝ) := by
          rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := P), mul_one,
            timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ,
            nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
        refine (integral_mono_ae ((hbi_Δb k).memLp_timeMeasure t).integrable_sq (integrable_const _)
          ((ae_fst_mem_Ioc_timeMeasure_prod (P := P) t).mono fun p hp ↦ ?_)).trans_eq
          (by rw [integral_const, hvol, smul_eq_mul])
        change (Δb k p.1 p.2) ^ 2 ≤ (Mb' * ε₁ n) ^ 2
        rw [show Δb k p.1 p.2 =
          (deriv F (X p.1 p.2) - (Pn n).derivative.eval (X p.1 p.2)) * b k p.1 p.2 by
          dsimp [Δb, bF, bN]; ring, ← sq_abs, abs_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ 2; rw [mul_comm Mb']
        exact mul_le_mul (hdiff_F' n (hX_R p.1 hp.2 p.2))
          ((hMb k p.1 hp.2 p.2).trans (le_max_right _ _)) (abs_nonneg _) (hε₁_nn n)
      calc ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P
          ≤ Real.sqrt (∫ ω, ((hW k).itoIntegral (Δb k) t ω) ^ 2 ∂P) :=
            integral_abs_le_sqrt_integral_sq ((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t)
        _ ≤ Real.sqrt ((t : ℝ) * (Mb' * ε₁ n) ^ 2) := by rw [hiso]; exact Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (t : ℝ) * Mb' * ε₁ n := by
            rw [Real.sqrt_mul t.coe_nonneg,
              Real.sqrt_sq (mul_nonneg (le_max_left _ _) (hε₁_nn n)), mul_assoc]
    let cDet : ℝ := 2 * ε₀ n +
      (t : ℝ) * (Ma' * ε₁ n + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2 * ε₂ n)
    have hpt : (fun ω ↦ |LHS ω|) ≤ᵐ[P]
        fun ω ↦ cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω| := by
      filter_upwards [(hN_ito n).ae_eq t, hX.zero_ae_eq,
        ae_integrableOn_and_continuous_integral_Ioc
          (brownianIntegrable_of_local_bound hpred_aF hbdd_aF),
        ae_integrableOn_and_continuous_integral_Ioc
          (brownianIntegrable_of_local_bound (hN_ito n).isStronglyPredictable_drift
            (hN_ito n).local_bound_drift),
        ae_all_iff.mpr hito_sub] with ω hNeq hX0 haF_i haN_i hsub
      have hX0_R : X₀ ω ∈ Icc (-R) R := by rw [← hX0]; exact hX_R 0 zero_le ω
      have hLHS_rew : LHS ω = (F (X t ω) - (Pn n).eval (X t ω)) -
          (F (X₀ ω) - (Pn n).eval (X₀ ω)) -
          (∫ s in Ioc 0 t, (aF s ω - aN n s ω) ∂nnvolume) -
          ∑ k : κ, (hW k).itoIntegral (Δb k) t ω := by
        have hmi_sub : multiItoIntegral bF t ω - multiItoIntegral (bN n) t ω =
            ∑ k : κ, (hW k).itoIntegral (Δb k) t ω := by
          simp only [multiItoIntegral_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (hsub k).symm
        have hint_sub := (integral_sub (haF_i.1 t) (haN_i.1 t)).symm
        dsimp only [LHS]; linarith
      have hdrift_bd : |∫ s in Ioc 0 t, (aF s ω - aN n s ω) ∂nnvolume| ≤
          (t : ℝ) * (Ma' * ε₁ n + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2 * ε₂ n) := by
        have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Ioc 0 t)
          (C := Ma' * ε₁ n + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2 * ε₂ n)
          (by simp [nnvolume_Ioc]) (f := fun s ↦ aF s ω - aN n s ω) fun s hs ↦ by
          rw [Real.norm_eq_abs, show aF s ω - aN n s ω =
              (deriv F (X s ω) - (Pn n).derivative.eval (X s ω)) * a s ω +
              (1 / 2 : ℝ) * (deriv (deriv F) (X s ω) -
                (Pn n).derivative.derivative.eval (X s ω)) * ∑ k : κ, (b k s ω) ^ 2 by
            dsimp [aF, aN]; ring]
          have ht1 : |(deriv F (X s ω) - (Pn n).derivative.eval (X s ω)) * a s ω| ≤
              Ma' * ε₁ n := by
            rw [abs_mul, mul_comm Ma']
            exact mul_le_mul (hdiff_F' n (hX_R s hs.2 ω))
              ((hMa s hs.2 ω).trans (le_max_right _ _)) (abs_nonneg _) (hε₁_nn n)
          have hsum_sq : |∑ k : κ, (b k s ω) ^ 2| ≤ (Fintype.card κ : ℝ) * Mb' ^ 2 := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            have hle : ∑ k : κ, (b k s ω) ^ 2 ≤ ∑ _k : κ, Mb' ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((hMb k s hs.2 ω).trans (le_max_right _ _)) 2
            simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle
          have ht2 : |(1 / 2 : ℝ) * (deriv (deriv F) (X s ω) -
                (Pn n).derivative.derivative.eval (X s ω)) * ∑ k : κ, (b k s ω) ^ 2| ≤
              (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2 * ε₂ n := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            linarith [mul_le_mul
              (mul_le_mul_of_nonneg_left (hdiff_F'' n (hX_R s hs.2 ω))
                (by norm_num : (0 : ℝ) ≤ 1 / 2))
              hsum_sq (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hε₂_nn n))]
          exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
        rw [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
        linarith
      have hsum_abs := Finset.abs_sum_le_sum_abs (fun k ↦ (hW k).itoIntegral (Δb k) t ω) Finset.univ
      have h1 := hdiff_F n (hX_R t le_rfl ω); have h2 := hdiff_F n hX0_R
      rw [hLHS_rew]; dsimp only [cDet]
      linarith [abs_sub ((F (X t ω) - (Pn n).eval (X t ω)) - (F (X₀ ω) - (Pn n).eval (X₀ ω)) -
          (∫ s in Ioc 0 t, (aF s ω - aN n s ω) ∂nnvolume))
          (∑ k : κ, (hW k).itoIntegral (Δb k) t ω),
        abs_sub ((F (X t ω) - (Pn n).eval (X t ω)) - (F (X₀ ω) - (Pn n).eval (X₀ ω)))
          (∫ s in Ioc 0 t, (aF s ω - aN n s ω) ∂nnvolume),
        abs_sub (F (X t ω) - (Pn n).eval (X t ω)) (F (X₀ ω) - (Pn n).eval (X₀ ω))]
    have hsum_int : Integrable (fun ω ↦ ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω|) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs
    calc ∫ ω, |LHS ω| ∂P
        ≤ ∫ ω, (cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω|) ∂P :=
          integral_mono_ae hLHS_int.abs ((integrable_const cDet).add hsum_int) hpt
      _ = cDet + ∑ k : κ, ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P := by
          rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_finsetSum Finset.univ fun k _ ↦
              (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs]
      _ ≤ cDet + ∑ _k : κ, (Real.sqrt (t : ℝ) * Mb' * ε₁ n) :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hito_L1 k)
      _ = err n := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cDet, err]; ring
  have hint_zero : ∫ ω, |LHS ω| ∂P = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds herr_lim hbound_n)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hLHS_int.abs).mp
    hint_zero] with ω hω
  have h0 : LHS ω = 0 := abs_eq_zero.mp hω
  dsimp only [LHS] at h0; linarith

end BoundedItoFormula

end ProbabilityTheory

end
end
