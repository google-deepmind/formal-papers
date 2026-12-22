module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Probability.Concentration.LeverageScoreSampling
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# One-Sided Matrix Bernstein Inequalities and Empirical Covariance Shrinkage

This module establishes the canonical one-sided scalar, Hermitian continuous functional calculus
(CFC), and $L^2$ iterated-Lieb Matrix Bernstein moment-generating function (MGF) bridge over any
`RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), extends the intrinsic-dimension Matrix
Bernstein framework of `PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic` from
two-sided operator-norm bounds (`‖Z i‖ ≤ b`) to **one-sided upper eigenvalue bounds**
(`Z i ≤ b • 1`), derives without-replacement concentration over uniform `m`-subsets
(`Finset.powersetCard m`), and proves the matrix empirical covariance shrinkage bound of
Rudi–Camoriano–Rosasco (2015, Proposition 8):

1. **One-sided scalar, `[RCLike 𝕜]` CFC, and $L^2$ iterated-Lieb MGF bounds**:
   - `Real.exp_mul_le_one_add_add_sq_of_le`: for `x ≤ b`, `0 ≤ b`, `0 ≤ θ`, `θ * b < 3`,
     `Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2` with no lower
     bound on `x`.
   - `PaperLib.Matrix.exp_smul_le_one_add_add_sq_of_le` (and real-symmetric specialization
     `Matrix.exp_smul_le_one_add_add_sq_of_le`): Hermitian matrix lift via continuous functional
     calculus (`A ≤ b • 1`) over any `[RCLike 𝕜]`.
   - `PaperLib.Matrix.integrable_re_trace_exp_sum_of_le`,
     `PaperLib.Matrix.integral_re_trace_exp_sum_le_re_trace_exp_of_le`, and
     `PaperLib.Matrix.integral_re_trace_exp_sum_le_of_le`: closed-ball indicator truncation,
     dominated convergence, and Fatou extension of iterated Lieb concavity to independent centered
     `L²` Hermitian summands bounded only above (`Z i ω ≤ b • 1` a.e.).
2. **One-sided intrinsic-dimension Matrix Bernstein**:
   - Independent sums (`Matrix.integral_trace_exp_sum_sub_one_le_of_le`,
     `Matrix.intrinsic_matrix_bernstein_lambdaMax_of_le`), requiring only an arbitrary norm bound
     `B` for integrability and the sharp one-sided upper bound `Z i ω ≤ b • 1` in the exponent.
   - Without-replacement sums via uniform permutations
     (`Matrix.probReal_lambdaMax_sum_withoutReplacement_ge_le_of_le`) and via uniform `m`-subsets
     in `(Finset.univ : Finset (Fin n)).powersetCard m`
     (`Matrix.probReal_lambdaMax_sum_powersetCard_ge_le_of_le`), established by proving that the
     prefix-image map `Equiv.Perm (Fin n) → powersetCard m` has constant fiber size
     `m! * (n - m)!`.
   - Scalar Bernstein quantile inversion (`Real.bernstein_exp_neg_le_of_quantile`).
3. **Empirical covariance shrinkage without replacement (Rudi–Camoriano–Rosasco 2015, Prop. 8)**:
   - For vectors `v : Fin n → d → ℝ` with `‖WithLp.toLp 2 (v i)‖ ≤ κ`, empirical covariance
     `C := (n : ℝ)⁻¹ • ∑ i, Matrix.vecMulVec (v i) (v i)` satisfying `γ ≤ ‖C‖`, inverse square
     root `CγInvSqrt := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • 1)`, and uniform `m`-subset
     empirical covariance `C_m ω`, proves `Matrix.probReal_empiricalCov_nystrom_shrinkage_le` and
     the complementary event `Matrix.one_sub_le_probReal_empiricalCov_nystrom_shrinkage`.
4. **Sharpness and non-vacuity checks**:
   - Public negative sharpness check `Matrix.not_exp_smul_le_one_add_add_sq_of_gt_fin_two` showing
     dropping `x ≤ b` violates the scalar and matrix MGF bounds, plus private `Fin 2` non-vacuity
     witnesses for one-sided without-replacement Matrix Bernstein and empirical covariance
     shrinkage.

## Main declarations

* `Real.exp_mul_le_one_add_add_sq_of_le`, `Real.bernstein_exp_neg_le_of_quantile`
* `PaperLib.Matrix.exp_smul_le_one_add_add_sq_of_le`,
  `PaperLib.Matrix.integrable_re_trace_exp_sum_of_le`,
  `PaperLib.Matrix.integral_re_trace_exp_sum_le_re_trace_exp_of_le`,
  `PaperLib.Matrix.integral_re_trace_exp_sum_le_of_le`
* `Matrix.exp_smul_le_one_add_add_sq_of_le`, `Matrix.integral_trace_exp_sum_sub_one_le_of_le`,
  `Matrix.intrinsic_matrix_bernstein_lambdaMax_of_le`
* `Matrix.probReal_lambdaMax_sum_withoutReplacement_ge_le_of_le`,
  `Matrix.probReal_lambdaMax_sum_powersetCard_ge_le_of_le`
* `Matrix.probReal_empiricalCov_nystrom_shrinkage_le`,
  `Matrix.one_sub_le_probReal_empiricalCov_nystrom_shrinkage`
* `Matrix.not_exp_smul_le_one_add_add_sq_of_gt_fin_two`

## References

* Edoardo Caldarelli, Antoine Chatalic, Adrià Colomé, Cesare Molinari, Carlos Ocampo-Martinez,
  et al., *Linear quadratic control of nonlinear systems with Koopman operator learning and the
  Nyström method*, arXiv:2403.02811 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. One-Sided Scalar, `[RCLike 𝕜]` CFC, and $L^2$ Iterated-Lieb MGF Bounds -/

namespace Real

private lemma exp_le_one_add_add_half_sq_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun v ↦ 1 - v + v ^ 2 / 2 - Real.exp (-v)
  have hf_deriv (v : ℝ) : HasDerivAt f (-1 + v + Real.exp (-v)) v :=
    (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).add
      (((hasDerivAt_id' v).pow 2).div_const 2) |>.sub
      (hasDerivAt_id' v).neg.exp).congr_deriv (by dsimp; ring)
  have h0u := monotone_of_deriv_nonneg (fun v ↦ (hf_deriv v).differentiableAt)
    (fun v ↦ by rw [(hf_deriv v).deriv]; linarith [Real.add_one_le_exp (-v)])
    (show 0 ≤ -u by linarith)
  dsimp only [f] at h0u; norm_num at h0u; linarith

private lemma two_mul_three_pow_le_factorial_local (k : ℕ) :
    2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih

/-- **One-sided scalar Bernstein MGF inequality**: for `x ≤ b` (`0 ≤ b`, `0 ≤ θ`, `θ * b < 3`),
`Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2`, requiring no lower
bound on `x`. -/
theorem exp_mul_le_one_add_add_sq_of_le {x b θ : ℝ} (hxb : x ≤ b) (hb : 0 ≤ b)
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2 := by
  have hden_pos : 0 < 1 - θ * b / 3 := by linarith
  by_cases hx : 0 ≤ x
  · set t : ℝ := θ * x
    have ht0 : 0 ≤ t := mul_nonneg hθ hx
    have htb : t ≤ θ * b := mul_le_mul_of_nonneg_left hxb hθ
    have hshift := (hasSum_nat_add_iff' 2).mpr
      (show HasSum (fun k : ℕ ↦ t ^ k / (k.factorial : ℝ)) (Real.exp t) by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t)
    rw [show ∑ i ∈ Finset.range 2, t ^ i / (i.factorial : ℝ) = 1 + t by
      simp [Finset.sum_range_succ]] at hshift
    have hle := hasSum_le (fun k : ℕ ↦ by
      have hfac : (2 * 3 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast two_mul_three_pow_le_factorial_local k
      have hnum : t ^ (k + 2) ≤ t ^ 2 * (θ * b) ^ k := by
        rw [pow_add, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htb k) (sq_nonneg t)
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq
          (by rw [div_pow]; ring))) hshift
      ((hasSum_geometric_of_lt_one (by positivity) (by linarith : θ * b / 3 < 1)).mul_left
        (t ^ 2 / 2))
    have hsimp : (t ^ 2 / 2) * (1 - θ * b / 3)⁻¹ = (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2 := by
      simp only [t]; field_simp [hden_pos.ne']
    linarith
  · push Not at hx
    have hneg : θ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hx.le
    have h1 := exp_le_one_add_add_half_sq_of_nonpos hneg
    have hle_den : 2 * (1 - θ * b / 3) ≤ 2 := by nlinarith [mul_nonneg hθ hb]
    have hcoeff : (1 / 2 : ℝ) ≤ 1 / (2 * (1 - θ * b / 3)) :=
      one_div_le_one_div_of_le (by positivity) hle_den
    have hsq : (θ * x) ^ 2 / 2 ≤ (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2 := by
      have hrewrite1 : (θ * x) ^ 2 / 2 = (1 / 2) * (θ ^ 2 * x ^ 2) := by ring
      have hrewrite2 : (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2 =
          (1 / (2 * (1 - θ * b / 3))) * (θ ^ 2 * x ^ 2) := by ring
      rw [hrewrite1, hrewrite2]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith

/-- **Scalar Bernstein quantile inversion**: for `0 ≤ b`, `0 ≤ v`, `0 < w` with `0 < v ∨ 0 < b`,
setting `s = (2 * b / 3) * w + Real.sqrt (2 * v * w)` satisfies
`Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) ≤ Real.exp (-w)`. -/
theorem bernstein_exp_neg_le_of_quantile {b v w : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hw : 0 < w)
    (hnd : 0 < v ∨ 0 < b) :
    let s : ℝ := (2 * b / 3) * w + Real.sqrt (2 * v * w)
    Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) ≤ Real.exp (-w) := by
  intro s
  apply Real.exp_le_exp.mpr
  set r : ℝ := Real.sqrt (2 * v * w)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 2 * v * w := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < v + b * s / 3 := by
    rcases hnd with hvpos | hbpos
    · have hs_nn : 0 ≤ s := by positivity
      have : 0 ≤ b * s / 3 := by positivity
      linarith
    · have h1 : 0 < (2 * b / 3) * w := by positivity
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have : 0 < b * s / 3 := by positivity
      linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hdiff : s ^ 2 / 2 - w * (v + b * s / 3) = (b * w / 3) * r := by
    have h1 : s ^ 2 / 2 - w * (v + b * s / 3) =
        (r ^ 2 - 2 * v * w) / 2 + (b * w / 3) * r := by
      simp only [s]; ring
    rw [h1, hr_sq]; ring
  have hnn : 0 ≤ (b * w / 3) * r := by positivity
  linarith

end Real

namespace PaperLib

section RCLikeOneSidedMGF

open Filter Topology
open scoped ComplexOrder InnerProductSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma isHermitian_smul_real {𝕜 d : Type*} [RCLike 𝕜] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma isHermitian_finsetSum_rclike {𝕜 d ι : Type*} [RCLike 𝕜] {s : Finset ι}
    {f : ι → Matrix d d 𝕜} (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero hf

private lemma continuous_re_trace_rclike {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] :
    Continuous (fun M : Matrix d d 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp (show Continuous fun M : Matrix d d 𝕜 ↦ ∑ i : d, M i i by fun_prop)

private lemma aemeasurable_finsetSum_rclike {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Finite d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix d d 𝕜}
    (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZm a).add ih

private lemma posSemidef_sq_of_isHermitian {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {M : Matrix d d 𝕜} (hM : M.IsHermitian) : (M ^ 2).PosSemidef := by
  rw [show M ^ 2 = M.conjTranspose * M by rw [sq, hM.eq]]
  exact Matrix.posSemidef_conjTranspose_mul_self M

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

private lemma cfc_real_exp_eq_exp_rclike {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_rclike : Continuous (exp : Matrix d d 𝕜 → Matrix d d 𝕜) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_isHermitian_rclike {A : Matrix d d 𝕜} (hA : A.IsHermitian) {r : ℝ}
    (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  rw [← cfc_real_exp_eq_exp_rclike hA]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((show |hA.eigenvalues i| ≤ ‖A‖ by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i).trans hAr))

private lemma eigenvalues_le_of_le_smul_one_rclike {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    {b : ℝ} (hle : A ≤ b • (1 : Matrix d d 𝕜)) (i : d) : hA.eigenvalues i ≤ b := by
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (hA.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.norm_eq_one i,
    dotProduct_comm] at hi
  have h1 : RCLike.re (star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp) = 1 := by
    simpa only [one_pow, RCLike.ofReal_one, RCLike.one_re] using congrArg RCLike.re hi
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (hA.eigenvectorBasis i).ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hA.mulVec_eigenvectorBasis i, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re,
    h1, mul_one, sub_nonneg] at hq
  exact hq

/-- **One-sided Hermitian Matrix Bernstein MGF inequality over `RCLike`**: for Hermitian
`A : Matrix d d 𝕜` with `A ≤ b • 1` (`0 ≤ b`, `0 ≤ θ`, `θ * b < 3`),
`exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • A ^ 2`, requiring no lower
bound on the eigenvalues of `A`. -/
theorem Matrix.exp_smul_le_one_add_add_sq_of_le {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    {b θ : ℝ} (hAb : A ≤ b • (1 : Matrix d d 𝕜)) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • A ^ 2 := by
  set c : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3)); have hfin := A.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp_rclike (isHermitian_smul_real hA θ),
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    show (1 : Matrix d d 𝕜) + θ • A + c • A ^ 2 = cfc (fun x : ℝ ↦ 1 + θ * x + c * x ^ 2) A by
      rw [cfc_add A (fun x : ℝ ↦ 1 + θ * x) (fun x : ℝ ↦ c * x ^ 2)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ θ * x)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) A, map_one, cfc_const_mul θ _ A (hfin.continuousOn _),
        cfc_id' ℝ A hA.isSelfAdjoint, cfc_const_mul c _ A (hfin.continuousOn _),
        cfc_pow_id A 2 hA.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_mul_le_one_add_add_sq_of_le (eigenvalues_le_of_le_smul_one_rclike hA hAb i)
    hb hθ hθb

private def truncClosedBall (R : ℝ) : Matrix d d 𝕜 → Matrix d d 𝕜 :=
  (Metric.closedBall (0 : Matrix d d 𝕜) R).indicator id

private lemma measurable_truncClosedBall (R : ℝ) :
    Measurable (truncClosedBall R : Matrix d d 𝕜 → Matrix d d 𝕜) :=
  measurable_id.indicator Metric.isClosed_closedBall.measurableSet

private lemma truncClosedBall_of_norm_le {R : ℝ} {M : Matrix d d 𝕜} (hM : ‖M‖ ≤ R) :
    truncClosedBall R M = M :=
  indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hM) id

private lemma truncClosedBall_of_lt_norm {R : ℝ} {M : Matrix d d 𝕜} (hM : R < ‖M‖) :
    truncClosedBall R M = 0 :=
  indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hM) id

private lemma norm_truncClosedBall_le_self (R : ℝ) (M : Matrix d d 𝕜) :
    ‖truncClosedBall R M‖ ≤ ‖M‖ := by
  rcases le_or_gt ‖M‖ R with h | h
  · rw [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, norm_zero]; exact norm_nonneg M

private lemma norm_truncClosedBall_le {R : ℝ} (hR : 0 ≤ R) (M : Matrix d d 𝕜) :
    ‖truncClosedBall R M‖ ≤ R := by
  rcases le_or_gt ‖M‖ R with h | h
  · rwa [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, norm_zero]; exact hR

private lemma isHermitian_truncClosedBall (R : ℝ) {M : Matrix d d 𝕜} (hM : M.IsHermitian) :
    (truncClosedBall R M).IsHermitian := by
  rcases le_or_gt ‖M‖ R with h | h
  · rwa [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h]; exact Matrix.isHermitian_zero

private lemma truncClosedBall_le_smul_one (R : ℝ) {b : ℝ} (hb : 0 ≤ b)
    {M : Matrix d d 𝕜} (hM : M ≤ b • (1 : Matrix d d 𝕜)) :
    truncClosedBall R M ≤ b • (1 : Matrix d d 𝕜) := by
  rcases le_or_gt ‖M‖ R with h | h
  · rwa [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, Matrix.le_iff, sub_zero]
    exact Matrix.PosDef.one.posSemidef.smul hb

private lemma truncClosedBall_sq_le_sq (R : ℝ) {M : Matrix d d 𝕜} (hM : M.IsHermitian) :
    (truncClosedBall R M) ^ 2 ≤ M ^ 2 := by
  rcases le_or_gt ‖M‖ R with h | h
  · rw [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, zero_pow (by decide : 2 ≠ 0)]
    exact Matrix.nonneg_iff_posSemidef.mpr (posSemidef_sq_of_isHermitian hM)

private lemma isHermitian_integral_rclike {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d 𝕜} (hf_int : Integrable f μ) (hf_h : ∀ᵐ ω ∂μ, (f ω).IsHermitian) :
    (∫ ω, f ω ∂μ).IsHermitian := by
  let T : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun _ _ ↦ by simp [Matrix.conjTranspose_smul]
      cont := continuous_id.matrix_conjTranspose }
  change T (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ
  exact (T.integral_comp_comm hf_int).symm.trans (integral_congr_ae hf_h)

private lemma integral_mono_loewner_ae_rclike {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d 𝕜} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := hfg.mono fun _ ↦ Matrix.le_iff.mp
  have hH := isHermitian_integral_rclike (hg.sub hf) (hpsd.mono fun _ h ↦ h.isHermitian)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let L : Matrix d d 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M.mulVec v)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]
      cont := by fun_prop }
  change 0 ≤ L (∫ ω, (g - f) ω ∂μ); rw [(L.integral_comp_comm (hg.sub hf)).symm]
  exact integral_nonneg_of_ae (hpsd.mono fun _ h ↦ h.re_dotProduct_nonneg v)

private lemma re_trace_exp_nonneg_of_isHermitian {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    0 ≤ RCLike.re (exp A).trace := by
  rw [hA.posDef_exp.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa only [RCLike.ofReal_re] using hA.posDef_exp.posSemidef.eigenvalues_nonneg i

private lemma lintegral_ofReal_re_trace_exp_sum_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {b θ : ℝ} (hb : 0 ≤ b) (hZ_le : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, Z i ω ≤ b • (1 : Matrix d d 𝕜))
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫⁻ ω, ENNReal.ofReal (RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace) ∂μ ≤
      ENNReal.ofReal (RCLike.re (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) •
        ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ)).trace) := by
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  have hg_nn : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
  set V : Matrix d d 𝕜 := ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ
  let W (N : ℕ) (i : ι) (ω : Ω) : Matrix d d 𝕜 := truncClosedBall (N : ℝ) (Z i ω)
  let φN (N : ℕ) (ω : Ω) : ℝ := RCLike.re (exp (θ • ∑ i ∈ s_idx, W N i ω)).trace
  let φ (ω : Ω) : ℝ := RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace
  let m (N : ℕ) (i : ι) : Matrix d d 𝕜 := ∫ ω, W N i ω ∂μ
  let B (N : ℕ) : ℝ := RCLike.re (exp (θ • (∑ i ∈ s_idx, m N i) + g • V)).trace
  have hWN_meas (N : ℕ) (i : ι) : AEMeasurable (W N i) μ :=
    (measurable_truncClosedBall (N : ℝ)).comp_aemeasurable (hZ_meas i)
  have hφN_meas (N : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (φN N ω)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_re_trace_rclike.comp (continuous_exp_rclike.comp
        (continuous_const_smul θ))).measurable.comp_aemeasurable
        (aemeasurable_finsetSum_rclike (hWN_meas N) s_idx))
  have hstep (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (φN N ω) ∂μ ≤ ENNReal.ofReal (B N) := by
    let U : ι → Ω → Matrix d d 𝕜 := fun i ω ↦ θ • W N i ω
    have hW_ind : iIndepFun (W N) μ := hZ_ind.comp (fun _ ↦ truncClosedBall (N : ℝ))
      (fun _ ↦ measurable_truncClosedBall (N : ℝ))
    have hU_ind : iIndepFun U μ := hW_ind.comp (fun _ M ↦ θ • M) (fun _ ↦ measurable_const_smul θ)
    have hU_m (i : ι) : AEMeasurable (U i) μ := (hWN_meas N i).const_smul θ
    have hW_h (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, (W N i ω).IsHermitian :=
      (hZ_herm i hi).mono fun _ hω ↦ isHermitian_truncClosedBall (N : ℝ) hω
    have hU_h (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, (U i ω).IsHermitian :=
      (hW_h i hi).mono fun _ hω ↦ isHermitian_smul_real hω θ
    have hU_b (i : ι) (_ : i ∈ s_idx) : ∀ᵐ ω ∂μ, ‖U i ω‖ ≤ θ * (N : ℝ) :=
      Eventually.of_forall fun ω ↦ by
        simpa only [U, norm_smul, Real.norm_of_nonneg hθ] using
          mul_le_mul_of_nonneg_left (norm_truncClosedBall_le (Nat.cast_nonneg N) _) hθ
    have hmaster := Matrix.integral_re_trace_exp_add_sum_le hU_ind hU_m hU_h hU_b
      Matrix.isHermitian_zero
    simp only [zero_add] at hmaster
    have hterm (i : ι) (hi : i ∈ s_idx) :
        cfc Real.log (∫ ω, exp (U i ω) ∂μ) ≤ θ • m N i + g • ∫ ω, (Z i ω) ^ 2 ∂μ := by
      have hUi_int : Integrable (fun ω ↦ exp (U i ω)) μ := Integrable.of_bound
        (continuous_exp_rclike.measurable.comp_aemeasurable (hU_m i)).aestronglyMeasurable
        (Real.exp (θ * (N : ℝ))) ((hU_h i hi).and (hU_b i hi) |>.mono fun _ ⟨hh, hbd⟩ ↦
          norm_exp_le_of_isHermitian_rclike hh hbd)
      have hWi_int : Integrable (W N i) μ := Integrable.of_bound
        (hWN_meas N i).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ norm_truncClosedBall_le (Nat.cast_nonneg N) _)
      have hθWi_int : Integrable (fun ω ↦ θ • W N i ω) μ := hWi_int.smul θ
      have h12 : Integrable (fun ω ↦ (1 : Matrix d d 𝕜) + θ • W N i ω) μ :=
        (integrable_const _).add hθWi_int
      have h3 : Integrable (fun ω ↦ g • (Z i ω) ^ 2) μ := (hZ_sq_int i hi).smul g
      have hae_le : ∀ᵐ ω ∂μ, exp (U i ω) ≤
          ((fun ω ↦ (1 : Matrix d d 𝕜) + θ • W N i ω) + fun ω ↦ g • (Z i ω) ^ 2) ω := by
        filter_upwards [hZ_herm i hi, hZ_le i hi] with ω hzh hzle
        exact (PaperLib.Matrix.exp_smul_le_one_add_add_sq_of_le
          (isHermitian_truncClosedBall (N : ℝ) hzh)
          (truncClosedBall_le_smul_one (N : ℝ) hb hzle) hb hθ hθb).trans
          (add_le_add_right (Matrix.le_iff.mpr (smul_sub g ((Z i ω) ^ 2) ((W N i ω) ^ 2) ▸
            (Matrix.le_iff.mp (truncClosedBall_sq_le_sq (N : ℝ) hzh)).smul hg_nn)) _)
      have hint_le : ∫ ω, exp (U i ω) ∂μ ≤ 1 + (θ • m N i + g • ∫ ω, (Z i ω) ^ 2 ∂μ) :=
        (integral_mono_loewner_ae_rclike hUi_int (h12.add h3) hae_le).trans_eq
          (by rw [integral_add' h12 h3,
            integral_add (integrable_const (1 : Matrix d d 𝕜)) hθWi_int,
            integral_const, probReal_univ, one_smul, integral_smul, integral_smul, add_assoc])
      have hM_herm : (θ • m N i + g • ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
        (isHermitian_smul_real (isHermitian_integral_rclike hWi_int (hW_h i hi)) θ).add
          (isHermitian_smul_real (isHermitian_integral_rclike (hZ_sq_int i hi)
            ((hZ_herm i hi).mono fun _ hω ↦ (posSemidef_sq_of_isHermitian hω).isHermitian)) g)
      exact (Matrix.cfc_log_le_cfc_log_of_le
        (Matrix.posDef_integral_exp_of_norm_le (hU_m i) (hU_h i hi) (hU_b i hi))
        (hint_le.trans (Matrix.one_add_le_exp_of_isHermitian hM_herm))).trans_eq hM_herm.cfc_log_exp
    have hsum_le : ∑ i ∈ s_idx, cfc Real.log (∫ ω, exp (U i ω) ∂μ) ≤
        θ • (∑ i ∈ s_idx, m N i) + g • V :=
      (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum])
    have hsum_h : (∑ i ∈ s_idx, cfc Real.log (∫ ω, exp (U i ω) ∂μ)).IsHermitian :=
      isHermitian_finsetSum_rclike fun _ _ ↦
        Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    have hφN_int : Integrable (φN N) μ := by
      have hc : Continuous fun M : Matrix d d 𝕜 ↦ RCLike.re (exp (θ • M)).trace :=
        continuous_re_trace_rclike.comp (continuous_exp_rclike.comp (continuous_const_smul θ))
      refine Integrable.of_bound (hc.measurable.comp_aemeasurable
        (aemeasurable_finsetSum_rclike (hWN_meas N) s_idx)).aestronglyMeasurable
        ((Fintype.card d : ℝ) * Real.exp (θ * ((s_idx.card : ℝ) * (N : ℝ)))) ?_
      filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hW_h] with ω hω
      have hsh := isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ
      have hsn : ‖θ • ∑ i ∈ s_idx, W N i ω‖ ≤ θ * ((s_idx.card : ℝ) * (N : ℝ)) := by
        rw [norm_smul, Real.norm_of_nonneg hθ]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le s_idx _).trans
          ((Finset.sum_le_sum fun i _ ↦ norm_truncClosedBall_le (Nat.cast_nonneg N) _).trans
            (by simp))) hθ
      rw [Real.norm_eq_abs]
      exact (RCLike.abs_re_le_norm _).trans ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_rclike hsh hsn)
          (Nat.cast_nonneg _)))
    have hφN_nn : 0 ≤ᵐ[μ] φN N :=
      ((ae_ball_iff s_idx.countable_toSet).mpr hW_h).mono fun _ hω ↦
        re_trace_exp_nonneg_of_isHermitian
          (isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ)
    rw [← ofReal_integral_eq_lintegral_ofReal hφN_int hφN_nn]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [φN, U, smul_sum, B] using
        hmaster.trans (Matrix.re_trace_exp_le_of_le hsum_h hsum_le))
  have hm_tendsto (i : ι) (hi : i ∈ s_idx) : Tendsto (fun N : ℕ ↦ m N i) atTop (𝓝 0) := by
    rw [← hZ_mean i hi]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z i ω‖)
      (fun N ↦ (hWN_meas N i).aestronglyMeasurable) (hZ_int i hi).norm
      (fun N ↦ Eventually.of_forall fun ω ↦ norm_truncClosedBall_le_self (N : ℝ) (Z i ω))
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈‖Z i ω‖⌉₊] with N hN
    exact (truncClosedBall_of_norm_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))).symm
  have hB_tendsto : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (B N)) atTop
      (𝓝 (ENNReal.ofReal (RCLike.re (exp (g • V)).trace))) := by
    have hsum_m : Tendsto (fun N : ℕ ↦ ∑ i ∈ s_idx, m N i) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum s_idx hm_tendsto
    have harg : Tendsto (fun N : ℕ ↦ θ • (∑ i ∈ s_idx, m N i) + g • V) atTop (𝓝 (g • V)) := by
      simpa only [smul_zero, zero_add] using (hsum_m.const_smul θ).add_const (g • V)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_re_trace_rclike.comp continuous_exp_rclike).continuousAt.tendsto.comp harg)
  have hpt (ω : Ω) : liminf (fun N : ℕ ↦ ENNReal.ofReal (φN N ω)) atTop =
      ENNReal.ofReal (φ ω) := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (s_idx.sup fun i ↦ ⌈‖Z i ω‖⌉₊)] with N hN
    have hN_eq : ∀ i ∈ s_idx, W N i ω = Z i ω := fun i hi ↦
      truncClosedBall_of_norm_le ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((Finset.le_sup (f := fun i ↦ ⌈‖Z i ω‖⌉₊) hi).trans hN)))
    simp only [φ, φN, Finset.sum_congr rfl hN_eq]
  calc ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ
      = ∫⁻ ω, liminf (fun N : ℕ ↦ ENNReal.ofReal (φN N ω)) atTop ∂μ := by simp_rw [hpt]
    _ ≤ liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (φN N ω) ∂μ) atTop := lintegral_liminf_le' hφN_meas
    _ ≤ liminf (fun N : ℕ ↦ ENNReal.ofReal (B N)) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep)
    _ = ENNReal.ofReal (RCLike.re (exp (g • V)).trace) := hB_tendsto.liminf_eq

/-- **Exponential trace MGF integrability under one-sided Loewner bounds over `RCLike`**: for
independent centered `L²` Hermitian `Z i` with `Z i ω ≤ b • 1` a.e. (`0 ≤ b`, `0 ≤ θ`, `θ * b < 3`),
`ω ↦ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace` is `μ`-integrable. -/
theorem Matrix.integrable_re_trace_exp_sum_of_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι}
    (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {b θ : ℝ} (hb : 0 ≤ b) (hZ_le : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, Z i ω ≤ b • (1 : Matrix d d 𝕜))
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    Integrable (fun ω ↦ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d 𝕜 ↦ RCLike.re (exp (θ • M)).trace :=
    continuous_re_trace_rclike.comp (continuous_exp_rclike.comp (continuous_const_smul θ))
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace :=
    ((ae_ball_iff s_idx.countable_toSet).mpr hZ_herm).mono fun _ hω ↦
      re_trace_exp_nonneg_of_isHermitian (isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ)
  refine ⟨(hc.measurable.comp_aemeasurable
    (aemeasurable_finsetSum_rclike hZ_meas s_idx)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (hnn.mono fun _ hω ↦ Real.eNorm_eq_ofReal hω)]
  exact (lintegral_ofReal_re_trace_exp_sum_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
    hb hZ_le hθ hθb).trans_lt ENNReal.ofReal_lt_top

/-- **One-sided Matrix Bernstein MGF bound over `RCLike` (matrix-variance trace-exponential form)**:
for independent centered `L²` Hermitian `Z i` with `Z i ω ≤ b • 1` a.e. (`0 ≤ b`, `0 ≤ θ`,
`θ * b < 3`),
`∫ re (exp (θ • ∑ Z i)).trace ≤ re (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • ∑ ∫ (Z i)^2)).trace`. -/
theorem Matrix.integral_re_trace_exp_sum_le_re_trace_exp_of_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι}
    (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {b θ : ℝ} (hb : 0 ≤ b) (hZ_le : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, Z i ω ≤ b • (1 : Matrix d d 𝕜))
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace ∂μ ≤
      RCLike.re (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) •
        ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ)).trace := by
  have hint := PaperLib.Matrix.integrable_re_trace_exp_sum_of_le hZ_ind hZ_meas hZ_herm hZ_int
    hZ_sq_int hZ_mean hb hZ_le hθ hθb
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace :=
    ((ae_ball_iff s_idx.countable_toSet).mpr hZ_herm).mono fun _ hω ↦
      re_trace_exp_nonneg_of_isHermitian (isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ)
  have hV_h : ((θ ^ 2 / (2 * (1 - θ * b / 3))) • ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
    isHermitian_smul_real (isHermitian_finsetSum_rclike fun i hi ↦
      isHermitian_integral_rclike (hZ_sq_int i hi)
        ((hZ_herm i hi).mono fun _ hω ↦ (posSemidef_sq_of_isHermitian hω).isHermitian)) _
  have hle := lintegral_ofReal_re_trace_exp_sum_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
    hb hZ_le hθ hθb
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (re_trace_exp_nonneg_of_isHermitian hV_h)).mp hle

/-- **One-sided Matrix Bernstein MGF bound over `RCLike` (ambient-dimension norm form)**: for
independent centered `L²` Hermitian `Z i` with `Z i ω ≤ b • 1` a.e. (`0 ≤ b`, `0 ≤ θ`, `θ * b < 3`),
`∫ re (exp (θ • ∑ Z i)).trace ≤ card d * exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖∑ ∫ (Z i)^2‖)`. -/
theorem Matrix.integral_re_trace_exp_sum_le_of_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι}
    (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {b θ : ℝ} (hb : 0 ≤ b) (hZ_le : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, Z i ω ≤ b • (1 : Matrix d d 𝕜))
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) *
        Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖) := by
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  have hg_nn : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
  have hV_h : (g • ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
    isHermitian_smul_real (isHermitian_finsetSum_rclike fun i hi ↦
      isHermitian_integral_rclike (hZ_sq_int i hi)
        ((hZ_herm i hi).mono fun _ hω ↦ (posSemidef_sq_of_isHermitian hω).isHermitian)) g
  exact (PaperLib.Matrix.integral_re_trace_exp_sum_le_re_trace_exp_of_le hZ_ind hZ_meas
    hZ_herm hZ_int hZ_sq_int hZ_mean hb hZ_le hθ hθb).trans ((le_abs_self _).trans
    ((RCLike.abs_re_le_norm _).trans ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_rclike hV_h
        (by rw [norm_smul, Real.norm_of_nonneg hg_nn])) (Nat.cast_nonneg _)))))

end RCLikeOneSidedMGF

end PaperLib

namespace Matrix

private lemma isSymm_finsetSum_oneSided {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm :=
  Finset.sum_induction f IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) isSymm_zero hf

private lemma isSymm_sum_ae_oneSided {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm :=
  ((ae_ball_iff s.countable_toSet).mpr hZs).mono fun _ ↦ isSymm_finsetSum_oneSided

private lemma aemeasurable_finsetSum_oneSided {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma sum_perm_apply_eq_zero_oneSided {d : Type*} {n : ℕ} (hn : 0 < n)
    (X : Fin n → Matrix d d ℝ) (hsum : ∑ j : Fin n, X j = 0) (x : Fin n) :
    ∑ p : Equiv.Perm (Fin n), X (p x) = 0 := by
  have hconst (k : Fin n) :
      ∑ p : Equiv.Perm (Fin n), X (p k) = ∑ p : Equiv.Perm (Fin n), X (p x) :=
    (sum_congr rfl fun p _ ↦ by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]).trans
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap x k)) (fun p ↦ X (p x)))
  have hmul : (n : ℝ) • ∑ p : Equiv.Perm (Fin n), X (p x) = 0 := by
    calc (n : ℝ) • ∑ p : Equiv.Perm (Fin n), X (p x)
        = ∑ _k : Fin n, ∑ p : Equiv.Perm (Fin n), X (p x) := by
            rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      _ = ∑ k : Fin n, ∑ p : Equiv.Perm (Fin n), X (p k) :=
            sum_congr rfl fun k _ ↦ (hconst k).symm
      _ = ∑ _p : Equiv.Perm (Fin n), ∑ j : Fin n, X j := by
            rw [sum_comm]; exact sum_congr rfl fun p _ ↦ Equiv.sum_comp p X
      _ = 0 := by simp [hsum]
  exact (smul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma norm_sum_le_ae_oneSided {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} {B : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * B := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

/-- **One-sided Matrix Bernstein MGF inequality**: for real symmetric `A ≤ b • 1` (`0 ≤ b`,
`0 ≤ θ`, `θ * b < 3`),
`NormedSpace.exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • A ^ 2`,
with no lower bound on the eigenvalues of `A`. -/
theorem exp_smul_le_one_add_add_sq_of_le {A : Matrix d d ℝ} (hA : A.IsSymm)
    {b θ : ℝ} (hAb : A ≤ b • (1 : Matrix d d ℝ)) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • A ^ 2 :=
  PaperLib.Matrix.exp_smul_le_one_add_add_sq_of_le (isHermitian_iff_isSymm.mpr hA) hAb hb hθ hθb

/-! ### 2. One-Sided Independent Intrinsic-Dimension Matrix Bernstein -/

section OneSidedIndependent

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → Matrix d d ℝ}

/-- **One-sided Matrix Bernstein MGF bound for independent centered symmetric random matrices**:
assuming an arbitrary norm bound `‖Z i ω‖ ≤ B` a.e. for integrability and the sharp one-sided
upper bound `Z i ω ≤ b • 1` a.e. (`0 ≤ b`, `0 ≤ θ`, `θ * b < 3`, `∑ i ∈ s, ∫ (Z i)^2 ≤ V`). -/
theorem integral_trace_exp_sum_sub_one_le_of_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {B b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B)
    (hZ_le : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ≤ b • (1 : Matrix d d ℝ))
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ ≤
      (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace := by
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  have hZ_herm (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsHermitian :=
    (hZ_symm i hi).mono fun _ ↦ isHermitian_iff_isSymm.mpr
  have hZ_int (i : ι) (hi : i ∈ s) : Integrable (Z i) μ :=
    Integrable.of_bound (hZ_meas i).aestronglyMeasurable B (hZ_bdd i hi)
  have hZ_sq_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ (Z i ω) ^ 2) μ :=
    Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable (B ^ 2)
      ((hZ_bdd i hi).mono fun _ hω ↦
        (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hint_exp : Integrable (fun ω ↦ (exp (θ • ∑ i ∈ s, Z i ω)).trace) μ := by
    simpa only [RCLike.re_to_real] using
      PaperLib.Matrix.integrable_re_trace_exp_sum_of_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int
        hZ_mean hb hZ_le hθ hθb
  have hmgf : ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ ≤
      (exp (g • ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ)).trace := by
    simpa only [RCLike.re_to_real] using
      PaperLib.Matrix.integral_re_trace_exp_sum_le_re_trace_exp_of_le hZ_ind hZ_meas hZ_herm
        hZ_int hZ_sq_int hZ_mean hb hZ_le hθ hθb
  have hsum_s : (g • ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).IsSymm := by
    refine (isSymm_finsetSum_oneSided fun i hi ↦ ?_).smul g
    let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
      { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
    change T (∫ ω, (Z i ω) ^ 2 ∂μ) = ∫ ω, (Z i ω) ^ 2 ∂μ
    exact (T.integral_comp_comm (hZ_sq_int i hi)).symm.trans (integral_congr_ae
      ((hZ_symm i hi).mono fun _ hω ↦ by
        change (Z i _ ^ 2)ᵀ = Z i _ ^ 2; rw [sq, transpose_mul, hω.eq]))
  have hsum_le : g • ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ g • V := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hV_le).smul (div_nonneg (sq_nonneg θ) (by linarith))
  rw [show ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ =
      (∫ ω, (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace by
    simp_rw [trace_sub]
    rw [integral_sub hint_exp (integrable_const _), integral_const, probReal_univ, one_smul],
    trace_sub]
  exact sub_le_sub_right (hmgf.trans (trace_exp_le_of_le_real hsum_s hsum_le)) _

/-- **One-sided intrinsic-dimension Matrix Bernstein inequality (independent sums)**:
under an arbitrary norm bound `‖Z i ω‖ ≤ B` a.e. and a one-sided upper bound `Z i ω ≤ b • 1`
a.e. (`0 ≤ b`), the tail bound depends only on `b`, `‖V‖`, and `V.intrinsicDim`. -/
theorem intrinsic_matrix_bernstein_lambdaMax_of_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {B b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B)
    (hZ_le : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, Z i ω ≤ b • (1 : Matrix d d ℝ))
    {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      2 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) :=
  probReal_lambdaMax_ge_le_of_trace_exp_mgf (aemeasurable_finsetSum_oneSided hZ_meas s_idx)
    (isSymm_sum_ae_oneSided s_idx hZ_symm) (norm_sum_le_ae_oneSided s_idx hZ_bdd) (by
      rw [integral_finsetSum s_idx fun i hi ↦
        Integrable.of_bound (hZ_meas i).aestronglyMeasurable B (hZ_bdd i hi)]
      exact sum_eq_zero hZ_mean) hb hV
    (fun _ hθ hθb ↦ (integral_trace_exp_sum_sub_one_le_of_le hZ_ind hZ_meas hb
      hZ_symm hZ_mean hZ_bdd hZ_le hV_le hθ hθb).trans (hV.trace_exp_smul_sub_one_le _)) hs hnd

end OneSidedIndependent

/-! ### 3. One-Sided Without-Replacement Matrix Bernstein (Permutations & `powersetCard`) -/

section WithoutReplacementOneSided

private def permPrefixSubset {n m : ℕ} (hm : m ≤ n) (p : Equiv.Perm (Fin n)) :
    {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
  ⟨(Finset.univ : Finset (Fin m)).image (fun i ↦ p (Fin.castLE hm i)), by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hinj : Function.Injective (fun i : Fin m ↦ p (Fin.castLE hm i)) :=
      p.injective.comp (Fin.castLE_injective hm)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩

private lemma card_fiber_permPrefixSubset {n m : ℕ} (hm : m ≤ n)
    (a : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) :
    #(Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ permPrefixSubset hm p = a) =
      Nat.factorial m * Nat.factorial (n - m) := by
  let a₀ : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
    permPrefixSubset hm 1
  have hsame (b : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}) :
      #(Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ permPrefixSubset hm p = b) =
        #(Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ permPrefixSubset hm p = a₀) := by
    have hcard : #a₀.val = #b.val := by
      rw [(Finset.mem_powersetCard.mp a₀.prop).2, (Finset.mem_powersetCard.mp b.prop).2]
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq a₀.val b.val hcard
    have hmap (p : Equiv.Perm (Fin n)) :
        permPrefixSubset hm (τ * p) = b ↔ permPrefixSubset hm p = a₀ := by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      have hval :
          (permPrefixSubset hm (τ * p)).val = (permPrefixSubset hm p).val.map τ.toEmbedding := by
        ext x
        simp only [permPrefixSubset, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨p (Fin.castLE hm i), ⟨i, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      rw [hval, ← hτ]
      constructor
      · intro h
        ext y
        have hy := congrArg (fun s : Finset (Fin n) ↦ τ y ∈ s) h
        exact iff_of_eq (by simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hy)
      · intro h; rw [h]
    refine Finset.card_bij (fun p _ ↦ τ⁻¹ * p) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h1 : permPrefixSubset hm (τ * (τ⁻¹ * p)) = b := by simpa [mul_assoc] using hp
      exact (hmap (τ⁻¹ * p)).mp h1
    · simpa [mul_assoc] using congrArg (τ * ·) h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨τ * p, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hmap p).mpr hp
  have htot :
      #(Finset.univ : Finset (Equiv.Perm (Fin n))) =
        ∑ b : {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m},
          #(Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ permPrefixSubset hm p = b) :=
    Finset.card_eq_sum_card_fiberwise (f := permPrefixSubset hm)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hsame] at htot
  rw [Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at htot
  have hch_pos : 0 < Nat.choose n m := Nat.choose_pos hm
  have hfact : Nat.choose n m * (Nat.factorial m * Nat.factorial (n - m)) = Nat.factorial n := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hm
  rw [hsame a]
  exact Nat.eq_of_mul_eq_mul_left hch_pos (htot.symm.trans hfact.symm)

private lemma isUniformFintype_permPrefixSubset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ} (hm : m ≤ n) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) :
    IsUniformFintype (fun ω ↦ permPrefixSubset hm (π ω)) μ := by
  let α := {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}
  refine isUniformFintype_iff.mpr ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have hpre : (fun ω ↦ permPrefixSubset hm (π ω)) ⁻¹' {a} =
        π ⁻¹' ((Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ permPrefixSubset hm p = a :
          Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by
      ext ω; simp
    rw [hpre]
    exact hπ.measurable_preimage _
  · have hpre : (fun ω ↦ permPrefixSubset hm (π ω)) ⁻¹' {a} =
        π ⁻¹' ((Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦ permPrefixSubset hm p = a :
          Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by
      ext ω; simp
    rw [hpre, hπ.measure_preimage_finset, card_fiber_permPrefixSubset hm a,
      Fintype.card_perm, Fintype.card_fin]
    have hcard : Fintype.card α = Nat.choose n m := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have hfact : (Nat.choose n m : ℝ≥0∞) * ((Nat.factorial m * Nat.factorial (n - m) : ℕ) : ℝ≥0∞) =
        (Nat.factorial n : ℝ≥0∞) := by
      exact_mod_cast (by
        have h := Nat.choose_mul_factorial_mul_factorial hm
        simpa [mul_assoc] using h :
          Nat.choose n m * (Nat.factorial m * Nat.factorial (n - m)) = Nat.factorial n)
    have hch_ne0 : (Nat.choose n m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
    have hfac_ne0 : (Nat.factorial n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← hfact, ENNReal.mul_inv (Or.inl hch_ne0) (Or.inl (ENNReal.natCast_ne_top _))]
    have hmf_ne0 : ((Nat.factorial m * Nat.factorial (n - m) : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero _))
    rw [mul_left_comm, ENNReal.mul_inv_cancel hmf_ne0 (ENNReal.natCast_ne_top _), mul_one]

/-- **One-sided intrinsic-dimension Matrix Bernstein inequality without replacement**
(uniform permutation form): for symmetric `X : Fin n → Matrix d d ℝ` with `∑ X i = 0`,
one-sided bound `∀ i, X i ≤ b • 1` (`0 ≤ b`), and `((m : ℝ) / n) • ∑ (X i)^2 ≤ V`. -/
theorem probReal_lambdaMax_sum_withoutReplacement_ge_le_of_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ} (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {b : ℝ} (hb : 0 ≤ b)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm)
    (hX_sum : ∑ i : Fin n, X i = 0) (hX_le : ∀ i : Fin n, X i ≤ b • (1 : Matrix d d ℝ))
    {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V)
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ (∑ i : Fin m, X (π ω (e i))).lambdaMax} ≤
      2 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [univ_eq_empty, sum_empty, lambdaMax_zero]
    rcases hs.eq_or_lt with rfl | hspos
    · have hd1 := hV.one_le_intrinsicDim_of_ne_zero (hnd.resolve_left (lt_irrefl 0))
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, mul_zero, add_zero,
        Real.exp_zero, mul_one]
      linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | (0 : ℝ) ≤ 0})]
    · rw [show {ω : Ω | s ≤ 0} = ∅ by ext ω; simp [not_le.mpr hspos], measureReal_empty]
      exact mul_nonneg (mul_nonneg (by norm_num) hV.intrinsicDim_nonneg) (Real.exp_nonneg _)
  · have hn : 0 < n := lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective)
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let B : ℝ := ∑ j : Fin n, ‖X j‖
    have hX_bdd (j : Fin n) : ‖X j‖ ≤ B :=
      single_le_sum (fun k _ ↦ norm_nonneg (X k)) (mem_univ j)
    let ν : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    have hν : IsUniformFintype (id : Fin n → Fin n) ν :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ' : Measure (Fin m → Fin n) := Measure.pi fun _ : Fin m ↦ ν
    have _ : IsProbabilityMeasure μ' := inferInstance
    let σ : Fin m → (Fin m → Fin n) → Fin n := fun i f ↦ f i
    have hσ_ind : iIndepFun σ μ' :=
      iIndepFun_pi (X := fun (_ : Fin m) ↦ (id : Fin n → Fin n)) (fun _ ↦ aemeasurable_id)
    have hσ_unif (i : Fin m) : IsUniformFintype (σ i) μ' := isUniformFintype_iff.mpr
      ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
        rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet]
        simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
    let Z : Fin m → (Fin m → Fin n) → Matrix d d ℝ := fun i f ↦ X (f i)
    have hZ_var : ∑ i ∈ (univ : Finset (Fin m)), ∫ f, (Z i f) ^ 2 ∂μ' ≤ V := by
      have h1 (i : Fin m) : ∫ f, (Z i f) ^ 2 ∂μ' = (n : ℝ)⁻¹ • ∑ j : Fin n, (X j) ^ 2 := by
        simpa only [Fintype.card_fin] using (hσ_unif i).integral_comp (fun j ↦ (X j) ^ 2)
      simp_rw [h1, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        ← div_eq_mul_inv]; exact hV_le
    refine probReal_lambdaMax_ge_le_of_trace_exp_mgf (B := (m : ℝ) * B)
      (show Measurable (fun ω ↦ ∑ i : Fin m, X (π ω (e i))) from
        fun t _ ↦ hπ.measurable_preimage ((fun p ↦ ∑ i : Fin m, X (p (e i))) ⁻¹' t)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum_oneSided fun i _ ↦ hX_symm (π ω (e i)))
      (Filter.Eventually.of_forall fun ω ↦
        (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ hX_bdd _).trans_eq (by simp))) (by
        rw [hπ.integral_comp (fun p : Equiv.Perm (Fin n) ↦ ∑ i : Fin m, X (p (e i))), sum_comm]
        simp [sum_perm_apply_eq_zero_oneSided hn X hX_sum]) hb hV (fun θ hθ hθb ↦
        (integral_trace_exp_sum_sub_one_withoutReplacement_le e X hX_symm hπ hσ_ind hσ_unif θ).trans
          ((integral_trace_exp_sum_sub_one_le_of_le
            (hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X))
            (fun i ↦ (measurable_of_finite (Z i)).aemeasurable) hb
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_symm (f i))
            (fun i _ ↦ by
              change ∫ f, X (σ i f) ∂μ' = 0; rw [(hσ_unif i).integral_comp X, hX_sum, smul_zero])
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_bdd (f i))
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_le (f i))
            hZ_var hθ hθb).trans (hV.trace_exp_smul_sub_one_le _))) hs hnd

/-- **One-sided intrinsic-dimension Matrix Bernstein inequality without replacement**
(uniform `m`-subset form on `Finset.powersetCard m`): for `m ≤ n`, a uniform `m`-subset
`S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}`, symmetric
`X` with `∑ X i = 0`, one-sided bound `∀ i, X i ≤ b • 1`, and
`((m : ℝ) / n) • ∑ (X i)^2 ≤ V`. -/
theorem probReal_lambdaMax_sum_powersetCard_ge_le_of_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ} (hm : m ≤ n)
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) {b : ℝ} (hb : 0 ≤ b)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm)
    (hX_sum : ∑ i : Fin n, X i = 0) (hX_le : ∀ i : Fin n, X i ≤ b • (1 : Matrix d d ℝ))
    {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V)
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ (∑ i ∈ (S ω).val, X i).lambdaMax} ≤
      2 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let α := {t : Finset (Fin n) // t ∈ (Finset.univ : Finset (Fin n)).powersetCard m}
  let ν : Measure (Equiv.Perm (Fin n)) :=
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ • Measure.count
  have hν_id : IsUniformFintype (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) ν :=
    isUniformFintype_iff.mpr ⟨fun p ↦ measurableSet_singleton p, fun p ↦ by simp [ν]⟩
  have hν_sub : IsUniformFintype (permPrefixSubset hm) ν :=
    isUniformFintype_permPrefixSubset hm hν_id
  let E : Finset α := Finset.univ.filter fun a : α ↦ s ≤ (∑ i ∈ a.val, X i).lambdaMax
  have heq1 : {ω | s ≤ (∑ i ∈ (S ω).val, X i).lambdaMax} = S ⁻¹' (E : Set α) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have heq2 : {p : Equiv.Perm (Fin n) | s ≤ (∑ i : Fin m, X (p (Fin.castLEEmb hm i))).lambdaMax} =
      (permPrefixSubset hm) ⁻¹' (E : Set α) := by
    ext p
    have hsum_eq : ∑ i ∈ (permPrefixSubset hm p).val, X i =
        ∑ i : Fin m, X (p (Fin.castLEEmb hm i)) := by
      change ∑ i ∈ (Finset.univ : Finset (Fin m)).image (fun j ↦ p (Fin.castLE hm j)), X i = _
      exact Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective hm (p.injective hxy))
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, hsum_eq]
  rw [heq1, hS.measureReal_preimage_finset E, ← hν_sub.measureReal_preimage_finset E, ← heq2]
  exact probReal_lambdaMax_sum_withoutReplacement_ge_le_of_le (Fin.castLEEmb hm) hν_id hb X
    hX_symm hX_sum hX_le hV hV_le hs hnd

end WithoutReplacementOneSided

/-! ### 4. Empirical Covariance Shrinkage Without Replacement (Rudi–Camoriano–Rosasco Prop. 8) -/

section EmpiricalCovarianceShrinkage

omit [DecidableEq d] in
private lemma trace_vecMulVec_self_eq_norm_sq (u : d → ℝ) :
    (vecMulVec u u).trace = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [trace_vecMulVec, PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_vecMulVec_self_le (u : d → ℝ) :
    ‖vecMulVec u u‖ ≤ ‖WithLp.toLp 2 u‖ ^ 2 := by
  have hpsd : (vecMulVec u u).PosSemidef := by simpa using posSemidef_vecMulVec_self_star u
  rw [← hpsd.lambdaMax_eq_norm]
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    obtain ⟨i, hi⟩ := hpsd.isHermitian.exists_eigenvalues_eq_lambdaMax
    rw [← hi, ← trace_vecMulVec_self_eq_norm_sq u, hpsd.isHermitian.trace_eq_sum_eigenvalues]
    exact single_le_sum (fun j _ ↦ by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hpsd.eigenvalues_nonneg j) (mem_univ i)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rw [lambdaMax_empty]
    exact sq_nonneg _

omit [DecidableEq d] in
private lemma vecMulVec_mul_mul_vecMulVec (u : d → ℝ) (A : Matrix d d ℝ) :
    vecMulVec u u * A * vecMulVec u u = (u ⬝ᵥ A *ᵥ u) • vecMulVec u u := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma dotProduct_mulVec_le_norm_mul_sq {A : Matrix d d ℝ} (hA : A.PosSemidef) (u : d → ℝ) :
    u ⬝ᵥ A *ᵥ u ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hle : A ≤ ‖A‖ • (1 : Matrix d d ℝ) := by
      rw [← hA.lambdaMax_eq_norm]
      exact (hA.isHermitian.lambdaMax_le_iff_le_smul_one _).mp le_rfl
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg u
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    have hdot : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
    rwa [hdot] at hq
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : A = 0 := Subsingleton.elim _ _
    simp [h0]

private lemma cfc_inv_sqrt_add_smul_eq {C : Matrix d d ℝ} (hC : C.PosSemidef) (γ : ℝ) :
    cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • (1 : Matrix d d ℝ)) =
      cfc (fun t : ℝ ↦ (Real.sqrt (t + γ))⁻¹) C := by
  have hH := hC.isHermitian
  have hfin := C.finite_real_spectrum
  have hadd : C + γ • (1 : Matrix d d ℝ) = cfc (fun t : ℝ ↦ t + γ) C := by
    rw [cfc_add C (fun t : ℝ ↦ t) (fun _ : ℝ ↦ γ) (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_id' ℝ C hH.isSelfAdjoint, cfc_const γ C hH.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [hadd, ← cfc_comp (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (fun t : ℝ ↦ t + γ) C
    hH.isSelfAdjoint ((hfin.image (fun t : ℝ ↦ t + γ)).continuousOn _) (hfin.continuousOn _)]
  rfl

private lemma empiricalCov_sandwich_eq_cfc {C : Matrix d d ℝ} (hC : C.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) :
    let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • (1 : Matrix d d ℝ))
    S * C * S = cfc (fun t : ℝ ↦ t / (t + γ)) C ∧
      S * S = cfc (fun t : ℝ ↦ (t + γ)⁻¹) C := by
  intro S
  have hH := hC.isHermitian
  have hfin := C.finite_real_spectrum
  have hS : S = cfc (fun t : ℝ ↦ (Real.sqrt (t + γ))⁻¹) C := cfc_inv_sqrt_add_smul_eq hC γ
  have hsq : S * S = cfc (fun t : ℝ ↦ (t + γ)⁻¹) C := by
    rw [hS, ← cfc_mul _ _ C (hfin.continuousOn _) (hfin.continuousOn _)]
    refine cfc_congr fun t ht ↦ ?_
    rw [hH.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    have ht_nn : 0 ≤ hH.eigenvalues i + γ := add_nonneg (hC.eigenvalues_nonneg i) hγ.le
    rw [← mul_inv, Real.mul_self_sqrt ht_nn]
  refine ⟨?_, hsq⟩
  rw [hS, hH.cfc_mul, ← cfc_mul _ _ C (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun t ht ↦ ?_
  rw [hH.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  have ht_nn : 0 ≤ hH.eigenvalues i + γ := add_nonneg (hC.eigenvalues_nonneg i) hγ.le
  rw [mul_assoc, mul_comm (hH.eigenvalues i), ← mul_assoc, ← mul_inv, Real.mul_self_sqrt ht_nn,
    div_eq_inv_mul]

/-- **Empirical covariance shrinkage without replacement** (Rudi–Camoriano–Rosasco 2015,
Proposition 8): for vectors `v : Fin n → d → ℝ` with `‖WithLp.toLp 2 (v i)‖ ≤ κ`, empirical
covariance `C = n⁻¹ • ∑ i, vecMulVec (v i) (v i)` with `γ ≤ ‖C‖`, and a uniform `m`-subset
`S` of `Fin n` (`0 < m ≤ n`), the largest eigenvalue of
`CγInvSqrt * (C - C_m ω) * CγInvSqrt` exceeds
`β = 2 * w / (3 * m) + √(2 * w * κ ^ 2 / (γ * m))` (with `w = log (4 * κ ^ 2 / (γ * δ))`) with
probability at most `δ`. -/
theorem probReal_empiricalCov_nystrom_shrinkage_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (v : Fin n → d → ℝ) {κ γ δ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hv : ∀ i : Fin n, ‖WithLp.toLp 2 (v i)‖ ≤ κ)
    (hγC : γ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, vecMulVec (v i) (v i)‖)
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) :
    let C : Matrix d d ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, vecMulVec (v i) (v i)
    let CγInvSqrt : Matrix d d ℝ := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • (1 : Matrix d d ℝ))
    let C_m : Ω → Matrix d d ℝ := fun ω ↦ (m : ℝ)⁻¹ • ∑ i ∈ (S ω).val, vecMulVec (v i) (v i)
    let w : ℝ := Real.log (4 * κ ^ 2 / (γ * δ))
    let β : ℝ := 2 * w / (3 * (m : ℝ)) + Real.sqrt (2 * w * κ ^ 2 / (γ * (m : ℝ)))
    μ.real {ω | β ≤ (CγInvSqrt * (C - C_m ω) * CγInvSqrt).lambdaMax} ≤ δ := by
  intro C CγInvSqrt C_m w β
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let R : Fin n → Matrix d d ℝ := fun i ↦ vecMulVec (v i) (v i)
  have hR_psd (i : Fin n) : (R i).PosSemidef := by
    simpa [R] using posSemidef_vecMulVec_self_star (v i)
  have hC_psd : C.PosSemidef :=
    (posSemidef_sum Finset.univ fun i _ ↦ hR_psd i).smul (inv_nonneg.mpr hn_pos.le)
  have hC_norm_le : ‖C‖ ≤ κ ^ 2 := by
    calc ‖C‖ = (n : ℝ)⁻¹ * ‖∑ i : Fin n, R i‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖R i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, κ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
              (norm_vecMulVec_self_le (v i)).trans
                (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)) (inv_nonneg.mpr hn_pos.le)
      _ = κ ^ 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
  have hC_tr_le : C.trace ≤ κ ^ 2 := by
    rw [trace_smul, smul_eq_mul, trace_sum]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (R i).trace
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, κ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ by
            rw [trace_vecMulVec_self_eq_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (inv_nonneg.mpr hn_pos.le)
      _ = κ ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hγ_le_κsq : γ ≤ κ ^ 2 := hγC.trans hC_norm_le
  have harg_gt_one : 1 < 4 * κ ^ 2 / (γ * δ) := by
    rw [one_lt_div (mul_pos hγ hδ)]
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hγ.le]
  have hw_pos : 0 < w := Real.log_pos harg_gt_one
  have hβ_pos : 0 < β := by
    have h1 : 0 < 2 * w / (3 * (m : ℝ)) := by positivity
    have h2 : 0 ≤ Real.sqrt (2 * w * κ ^ 2 / (γ * (m : ℝ))) := Real.sqrt_nonneg _
    dsimp only [β]; linarith
  have hCγ_symm : CγInvSqrt.IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  obtain ⟨hM_eq, hSsq_eq⟩ := empiricalCov_sandwich_eq_cfc hC_psd hγ
  set M : Matrix d d ℝ := CγInvSqrt * C * CγInvSqrt
  have hH_C := hC_psd.isHermitian
  have hfin_C := C.finite_real_spectrum
  have hM_psd : M.PosSemidef := by
    rw [show M = CγInvSqrtᴴ * C * CγInvSqrt by
      rw [conjTranspose_eq_transpose_of_trivial, hCγ_symm.eq]]
    exact hC_psd.conjTranspose_mul_mul_same CγInvSqrt
  have hM_le_one : M ≤ (1 : Matrix d d ℝ) := by
    rw [hM_eq, show (1 : Matrix d d ℝ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) C by
      rw [cfc_const (1 : ℝ) C hH_C.isSelfAdjoint, map_one]]
    refine cfc_mono (fun t ht ↦ ?_) (hfin_C.continuousOn _) (hfin_C.continuousOn _)
    rw [hH_C.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    have hi := hC_psd.eigenvalues_nonneg i
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hM_norm_le : ‖M‖ ≤ 1 := by
    by_cases hd : Nonempty d
    · have : Nonempty d := hd
      rw [← hM_psd.lambdaMax_eq_norm, hM_psd.isHermitian.lambdaMax_le_iff_le_smul_one, one_smul]
      exact hM_le_one
    · have : IsEmpty d := not_nonempty_iff.mp hd
      have h0 : M = 0 := Subsingleton.elim _ _; simp [h0]
  have hd_ne : Nonempty d := by
    by_contra h
    have : IsEmpty d := not_nonempty_iff.mp h
    have h0 : C = 0 := Subsingleton.elim _ _
    have hγC' : γ ≤ ‖C‖ := hγC
    rw [h0, norm_zero] at hγC'; linarith
  have hM_norm_ge : (1 / 2 : ℝ) ≤ ‖M‖ := by
    obtain ⟨i₀, hi₀⟩ := hH_C.exists_eigenvalues_eq_lambdaMax
    have hlamC : hH_C.eigenvalues i₀ = ‖C‖ := hi₀.trans hC_psd.lambdaMax_eq_norm
    have hM_ge_pt : (hH_C.eigenvalues i₀ / (hH_C.eigenvalues i₀ + γ)) ≤ ‖M‖ := by
      rw [← hM_psd.lambdaMax_eq_norm]
      have hM_le_lam : M ≤ M.lambdaMax • (1 : Matrix d d ℝ) :=
        (hM_psd.isHermitian.lambdaMax_le_iff_le_smul_one _).mp le_rfl
      have hq := (Matrix.le_iff.mp hM_le_lam).re_dotProduct_nonneg
        (WithLp.ofLp (hH_C.eigenvectorBasis i₀))
      have hnorm_v : star (WithLp.ofLp (hH_C.eigenvectorBasis i₀)) ⬝ᵥ
          WithLp.ofLp (hH_C.eigenvectorBasis i₀) = 1 := by
        have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hH_C.eigenvectorBasis i₀)
        rw [EuclideanSpace.inner_eq_star_dotProduct, hH_C.eigenvectorBasis.norm_eq_one i₀] at hi
        simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, dotProduct_comm] using hi
      have heigM : M *ᵥ WithLp.ofLp (hH_C.eigenvectorBasis i₀) =
          (hH_C.eigenvalues i₀ / (hH_C.eigenvalues i₀ + γ)) •
            WithLp.ofLp (hH_C.eigenvectorBasis i₀) := by
        have hlin := hH_C.toEuclideanLin_cfc_apply_of_apply_eq_smul
          (fun t : ℝ ↦ t / (t + γ)) (μ := hH_C.eigenvalues i₀)
          (x := hH_C.eigenvectorBasis i₀) (by
            ext k
            have hmv := hH_C.mulVec_eigenvectorBasis i₀
            simpa only [toEuclideanLin, toLpLin_apply, RCLike.ofReal_real_eq_id, id_eq,
              RCLike.real_smul_eq_coe_smul, WithLp.ofLp_smul] using congrFun hmv k)
        ext k
        simpa only [hM_eq, toEuclideanLin, toLpLin_apply, RCLike.ofReal_real_eq_id, id_eq,
          WithLp.ofLp_smul] using congrFun (congrArg WithLp.ofLp hlin) k
      simp only [RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec, heigM,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm_v, mul_one, sub_nonneg] at hq
      exact hq
    have hhalf : (1 / 2 : ℝ) ≤ ‖C‖ / (‖C‖ + γ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [norm_nonneg C])]
      linarith
    exact hhalf.trans (hlamC ▸ hM_ge_pt)
  have hM_ne : M ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM_tr_le : M.trace ≤ κ ^ 2 / γ := by
    rw [hM_eq, hH_C.trace_cfc]
    calc ∑ i : d, hH_C.eigenvalues i / (hH_C.eigenvalues i + γ)
        ≤ ∑ i : d, hH_C.eigenvalues i / γ := sum_le_sum fun i _ ↦
          div_le_div_of_nonneg_left (hC_psd.eigenvalues_nonneg i) hγ (by
            linarith [hC_psd.eigenvalues_nonneg i])
      _ = C.trace / γ := by
          rw [← sum_div, hH_C.trace_eq_sum_eigenvalues]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
      _ ≤ κ ^ 2 / γ := div_le_div_of_nonneg_right hC_tr_le hγ.le
  have hM_intdim_le : M.intrinsicDim ≤ 2 * κ ^ 2 / γ := by
    rw [intrinsicDim_def]
    calc M.trace / ‖M‖ ≤ (κ ^ 2 / γ) / (1 / 2) :=
          div_le_div₀ (by positivity) hM_tr_le (by norm_num) hM_norm_ge
      _ = 2 * κ ^ 2 / γ := by ring
  have hSsq_psd : (CγInvSqrt * CγInvSqrt).PosSemidef := by
    rw [show CγInvSqrt * CγInvSqrt = CγInvSqrtᴴ * CγInvSqrt by
      rw [conjTranspose_eq_transpose_of_trivial, hCγ_symm.eq]]
    exact posSemidef_conjTranspose_mul_self CγInvSqrt
  have hSsq_norm_le : ‖CγInvSqrt * CγInvSqrt‖ ≤ γ⁻¹ := by
    rw [← hSsq_psd.lambdaMax_eq_norm, hSsq_psd.isHermitian.lambdaMax_le_iff_le_smul_one,
      hSsq_eq, show γ⁻¹ • (1 : Matrix d d ℝ) = cfc (fun _ : ℝ ↦ γ⁻¹) C by
        rw [cfc_const γ⁻¹ C hH_C.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    refine cfc_mono (fun t ht ↦ ?_) (hfin_C.continuousOn _) (hfin_C.continuousOn _)
    rw [hH_C.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact inv_anti₀ hγ (by linarith [hC_psd.eigenvalues_nonneg i])
  let Q : Fin n → Matrix d d ℝ := fun i ↦ CγInvSqrt * R i * CγInvSqrt
  let X : Fin n → Matrix d d ℝ := fun i ↦ (m : ℝ)⁻¹ • (M - Q i)
  have hQ_psd (i : Fin n) : (Q i).PosSemidef := by
    rw [show Q i = CγInvSqrtᴴ * R i * CγInvSqrt by
      rw [conjTranspose_eq_transpose_of_trivial, hCγ_symm.eq]]
    exact (hR_psd i).conjTranspose_mul_mul_same CγInvSqrt
  have hQ_sum : ∑ i : Fin n, Q i = (n : ℝ) • M := by
    have hsumR : ∑ i : Fin n, R i = (n : ℝ) • C := by
      simp only [C, R, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    calc ∑ i : Fin n, Q i = CγInvSqrt * (∑ i : Fin n, R i) * CγInvSqrt := by
            simp only [Q, mul_sum, sum_mul]
      _ = (n : ℝ) • M := by rw [hsumR, Matrix.mul_smul, Matrix.smul_mul]
  have hX_symm (i : Fin n) : (X i).IsSymm :=
    ((isHermitian_iff_isSymm.mp hM_psd.isHermitian).sub
      (isHermitian_iff_isSymm.mp (hQ_psd i).isHermitian)).smul _
  have hX_sum : ∑ i : Fin n, X i = 0 := by
    simp only [X, ← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, hQ_sum, sub_self, smul_zero]
  have hX_le (i : Fin n) : X i ≤ (m : ℝ)⁻¹ • (1 : Matrix d d ℝ) := by
    rw [Matrix.le_iff]
    have h1 : (m : ℝ)⁻¹ • (1 : Matrix d d ℝ) - X i =
        (m : ℝ)⁻¹ • (((1 : Matrix d d ℝ) - M) + Q i) := by
      simp only [X, ← smul_sub]; congr 1; abel
    rw [h1]
    exact ((Matrix.le_iff.mp hM_le_one).add (hQ_psd i)).smul (inv_nonneg.mpr hm_pos.le)
  have hQ_sq_le (i : Fin n) : (Q i) ^ 2 ≤ (κ ^ 2 / γ) • Q i := by
    have hsq_eq : (Q i) ^ 2 = (v i ⬝ᵥ (CγInvSqrt * CγInvSqrt) *ᵥ v i) • Q i := by
      calc (Q i) ^ 2
          = CγInvSqrt * (R i * (CγInvSqrt * CγInvSqrt) * R i) * CγInvSqrt := by
              simp only [Q, sq, Matrix.mul_assoc]
        _ = CγInvSqrt * ((v i ⬝ᵥ (CγInvSqrt * CγInvSqrt) *ᵥ v i) • R i) * CγInvSqrt := by
              rw [vecMulVec_mul_mul_vecMulVec]
        _ = (v i ⬝ᵥ (CγInvSqrt * CγInvSqrt) *ᵥ v i) • Q i := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsq_eq, Matrix.le_iff, ← sub_smul]
    have hcoeff : v i ⬝ᵥ (CγInvSqrt * CγInvSqrt) *ᵥ v i ≤ κ ^ 2 / γ := by
      calc v i ⬝ᵥ (CγInvSqrt * CγInvSqrt) *ᵥ v i
          ≤ ‖CγInvSqrt * CγInvSqrt‖ * ‖WithLp.toLp 2 (v i)‖ ^ 2 :=
            dotProduct_mulVec_le_norm_mul_sq hSsq_psd (v i)
        _ ≤ γ⁻¹ * κ ^ 2 := mul_le_mul hSsq_norm_le
            (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (sq_nonneg _) (inv_nonneg.mpr hγ.le)
        _ = κ ^ 2 / γ := by rw [div_eq_inv_mul]
    exact (hQ_psd i).smul (sub_nonneg.mpr hcoeff)
  set V : Matrix d d ℝ := (κ ^ 2 / ((m : ℝ) * γ)) • M
  have hV_psd : V.PosSemidef := hM_psd.smul (by positivity)
  have hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V := by
    have hsum_Xsq : ∑ i : Fin n, (X i) ^ 2 =
        ((m : ℝ) ^ 2)⁻¹ • (∑ i : Fin n, (Q i) ^ 2 - (n : ℝ) • M ^ 2) := by
      have hexp (i : Fin n) : (X i) ^ 2 =
          ((m : ℝ) ^ 2)⁻¹ • (M ^ 2 - M * Q i - Q i * M + (Q i) ^ 2) := by
        simp only [X, sq, smul_mul_smul_comm, ← mul_inv, mul_sub, sub_mul]; congr 1; abel
      simp_rw [hexp, ← smul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_sum, ← sum_mul, hQ_sum,
        Matrix.mul_smul, Matrix.smul_mul, ← sq]
      congr 1; abel
    rw [hsum_Xsq, smul_smul]
    have hcoeff_eq : (m : ℝ) / (n : ℝ) * ((m : ℝ) ^ 2)⁻¹ = ((m : ℝ) * (n : ℝ))⁻¹ := by
      field_simp [hm_pos.ne', hn_pos.ne']
    rw [hcoeff_eq]
    have hMsq_psd : (M ^ 2).PosSemidef := by
      rw [sq, show M * M = Mᴴ * M by
        rw [conjTranspose_eq_transpose_of_trivial,
          (isHermitian_iff_isSymm.mp hM_psd.isHermitian).eq]]
      exact posSemidef_conjTranspose_mul_self M
    have hsub_le : ∑ i : Fin n, (Q i) ^ 2 - (n : ℝ) • M ^ 2 ≤
        ((n : ℝ) * (κ ^ 2 / γ)) • M := by
      calc ∑ i : Fin n, (Q i) ^ 2 - (n : ℝ) • M ^ 2
          ≤ ∑ i : Fin n, (Q i) ^ 2 := by
            rw [Matrix.le_iff, sub_sub_cancel]; exact hMsq_psd.smul hn_pos.le
        _ ≤ ∑ i : Fin n, (κ ^ 2 / γ) • Q i := sum_le_sum fun i _ ↦ hQ_sq_le i
        _ = ((n : ℝ) * (κ ^ 2 / γ)) • M := by rw [← smul_sum, hQ_sum, smul_smul, mul_comm]
    calc ((m : ℝ) * (n : ℝ))⁻¹ • (∑ i : Fin n, (Q i) ^ 2 - (n : ℝ) • M ^ 2)
        ≤ ((m : ℝ) * (n : ℝ))⁻¹ • (((n : ℝ) * (κ ^ 2 / γ)) • M) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp hsub_le).smul (by positivity)
      _ = V := by
          rw [smul_smul]
          congr 1; field_simp [hm_pos.ne', hn_pos.ne', hγ.ne']
  have hsum_eq (ω : Ω) : ∑ i ∈ (S ω).val, X i = CγInvSqrt * (C - C_m ω) * CγInvSqrt := by
    have hcard : #(S ω).val = m := (Finset.mem_powersetCard.mp (S ω).prop).2
    simp only [X, ← smul_sum, sum_sub_distrib, sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul, Q, R, ← mul_sum, ← sum_mul]
    simp only [M, C_m, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have htail := probReal_lambdaMax_sum_powersetCard_ge_le_of_le hmn hS (inv_nonneg.mpr hm_pos.le)
    X hX_symm hX_sum hX_le hV_psd hV_le hβ_pos.le (Or.inl hβ_pos)
  simp_rw [hsum_eq] at htail
  have hV_intdim : V.intrinsicDim ≤ 2 * κ ^ 2 / γ := by
    rw [intrinsicDim_smul_of_pos M (by positivity)]; exact hM_intdim_le
  have hV_norm_le : ‖V‖ ≤ κ ^ 2 / ((m : ℝ) * γ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hM_norm_le)
  have hV_norm_pos : 0 < ‖V‖ := norm_pos_iff.mpr (smul_ne_zero (by positivity) hM_ne)
  have hexp_mono :
      Real.exp (-(β ^ 2 / 2) / (‖V‖ + (m : ℝ)⁻¹ * β / 3)) ≤
        Real.exp (-(β ^ 2 / 2) / (κ ^ 2 / ((m : ℝ) * γ) + (m : ℝ)⁻¹ * β / 3)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hquant :
      Real.exp (-(β ^ 2 / 2) / (κ ^ 2 / ((m : ℝ) * γ) + (m : ℝ)⁻¹ * β / 3)) ≤
        Real.exp (-w) := by
    have hβ_eq : β = (2 * (m : ℝ)⁻¹ / 3) * w +
        Real.sqrt (2 * (κ ^ 2 / ((m : ℝ) * γ)) * w) := by
      dsimp only [β]
      congr 1
      · field_simp [hm_pos.ne']
      · congr 1; field_simp [hm_pos.ne', hγ.ne']
    rw [hβ_eq]
    exact Real.bernstein_exp_neg_le_of_quantile (inv_nonneg.mpr hm_pos.le) (by positivity)
      hw_pos (Or.inl (by positivity))
  have hexp_w : Real.exp (-w) = γ * δ / (4 * κ ^ 2) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc μ.real {ω | β ≤ (CγInvSqrt * (C - C_m ω) * CγInvSqrt).lambdaMax}
      ≤ 2 * V.intrinsicDim * Real.exp (-(β ^ 2 / 2) / (‖V‖ + (m : ℝ)⁻¹ * β / 3)) := htail
    _ ≤ 2 * (2 * κ ^ 2 / γ) * Real.exp (-w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hV_intdim (by norm_num))
          (hexp_mono.trans hquant) (Real.exp_nonneg _) (by positivity)
    _ = δ := by rw [hexp_w]; field_simp [hγ.ne', hκ.ne']; norm_num

/-- High-probability complementary form of `probReal_empiricalCov_nystrom_shrinkage_le`:
under the same hypotheses,
`1 - δ ≤ μ.real {ω | (CγInvSqrt * (C - C_m ω) * CγInvSqrt).lambdaMax < β}`. -/
theorem one_sub_le_probReal_empiricalCov_nystrom_shrinkage
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (v : Fin n → d → ℝ) {κ γ δ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hv : ∀ i : Fin n, ‖WithLp.toLp 2 (v i)‖ ≤ κ)
    (hγC : γ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, vecMulVec (v i) (v i)‖)
    {S : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hS : IsUniformFintype S μ) :
    let C : Matrix d d ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, vecMulVec (v i) (v i)
    let CγInvSqrt : Matrix d d ℝ := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + γ • (1 : Matrix d d ℝ))
    let C_m : Ω → Matrix d d ℝ := fun ω ↦ (m : ℝ)⁻¹ • ∑ i ∈ (S ω).val, vecMulVec (v i) (v i)
    let w : ℝ := Real.log (4 * κ ^ 2 / (γ * δ))
    let β : ℝ := 2 * w / (3 * (m : ℝ)) + Real.sqrt (2 * w * κ ^ 2 / (γ * (m : ℝ)))
    1 - δ ≤ μ.real {ω | (CγInvSqrt * (C - C_m ω) * CγInvSqrt).lambdaMax < β} := by
  intro C CγInvSqrt C_m w β
  have _ : Nonempty {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
    ⟨permPrefixSubset hmn 1⟩
  have _ : IsProbabilityMeasure μ := hS.isProbabilityMeasure
  let A : Set Ω := {ω | β ≤ (CγInvSqrt * (C - C_m ω) * CγInvSqrt).lambdaMax}
  have hA_meas : MeasurableSet A := by
    let E : Set {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} :=
      {a | β ≤ (CγInvSqrt * (C - (m : ℝ)⁻¹ • ∑ i ∈ a.val, vecMulVec (v i) (v i)) *
        CγInvSqrt).lambdaMax}
    have hpre : A = S ⁻¹' E := by ext ω; rfl
    rw [hpre]
    exact hS.measurable_preimage E
  have hcomp : {ω | (CγInvSqrt * (C - C_m ω) * CγInvSqrt).lambdaMax < β} = Aᶜ := by
    ext ω; simp [A]
  rw [hcomp, probReal_compl_eq_one_sub hA_meas]
  linarith [probReal_empiricalCov_nystrom_shrinkage_le hn hm hmn v hκ hγ hδ hδ1 hv hγC hS]

end EmpiricalCovarianceShrinkage

/-! ### 5. Concrete `Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- Positive `Fin 2` one-sided vs. two-sided Matrix Bernstein witness (`n = 11`, `m = 1`):
with `X 0 = -10 • 1` and `X i = 1` for `i ≠ 0`, we have `∑ X i = 0`, `∀ i, X i ≤ 1 • 1` (`b = 1`),
yet `‖X 0‖ = 10 > 1`; the one-sided without-replacement bound at `s = 1`, `V = 10 • 1` holds with
exact tail probability `10 / 11`. -/
private theorem oneSided_matrix_bernstein_witness_fin_two :
    let α := {s : Finset (Fin 11) // s ∈ (Finset.univ : Finset (Fin 11)).powersetCard 1}
    let μ : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
    let X : Fin 11 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then (-10 : ℝ) • 1 else 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
    IsUniformFintype (id : α → α) μ ∧
      (∀ i : Fin 11, X i ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ‖X 0‖ = 10 ∧
      μ.real {a : α | (1 : ℝ) ≤ (∑ i ∈ a.val, X i).lambdaMax} = 10 / 11 ∧
      μ.real {a : α | (1 : ℝ) ≤ (∑ i ∈ a.val, X i).lambdaMax} ≤
        2 * V.intrinsicDim * Real.exp (-((1 : ℝ) ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
  intro α μ X V
  have hS : IsUniformFintype (id : α → α) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have hX_symm (i : Fin 11) : (X i).IsSymm := by
    dsimp only [X]; split_ifs
    · exact isSymm_one.smul _
    · exact isSymm_one
  have hX_sum : ∑ i : Fin 11, X i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 11))]
    have hrest :
        ∑ i ∈ Finset.univ.erase (0 : Fin 11), X i = (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Finset.sum_congr (g := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) rfl
          fun i hi ↦ by simp [X, (Finset.mem_erase.mp hi).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    rw [hrest]; simp [X]
  have hX_le (i : Fin 11) : X i ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [X]; split_ifs
    · rw [Matrix.le_iff, ← sub_smul]; exact PosDef.one.posSemidef.smul (by norm_num)
    · rw [one_smul]
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hnorm0 : ‖X 0‖ = 10 := by simp [X, norm_smul, hnorm_one]
  have hV_psd : V.PosSemidef := PosDef.one.posSemidef.smul (by norm_num)
  have hV_le : ((1 : ℕ) / (11 : ℕ) : ℝ) • ∑ i : Fin 11, (X i) ^ 2 ≤ V := by
    have hsum_sq : ∑ i : Fin 11, (X i) ^ 2 = (110 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 11))]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 11), (X i) ^ 2 =
          (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Finset.sum_congr (g := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) rfl
            fun i hi ↦ by simp [X, (Finset.mem_erase.mp hi).1],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        norm_num
      rw [hrest]; simp only [X, ↓reduceIte, sq, smul_mul_smul_comm, mul_one, ← add_smul]; norm_num
    rw [hsum_sq, smul_smul]; norm_num [V]
  have hcard_α : Fintype.card α = 11 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  let a₀ : α := ⟨{0}, by simp [Finset.mem_powersetCard]⟩
  have hprob : μ.real {a : α | (1 : ℝ) ≤ (∑ i ∈ a.val, X i).lambdaMax} = 10 / 11 := by
    have hset : {a : α | (1 : ℝ) ≤ (∑ i ∈ a.val, X i).lambdaMax} =
        ((Finset.univ.erase a₀ : Finset α) : Set α) := by
      ext a
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp a.prop).2
      simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, hk,
        Finset.sum_singleton]
      by_cases hk0 : k = 0
      · subst hk0
        have ha_eq : a = a₀ := Subtype.ext hk
        have hlam0 : (X 0).lambdaMax ≤ -10 :=
          ((hX_symm 0).lambdaMax_le_iff_le_smul_one (-10)).mpr (by simp [X])
        exact ⟨fun h ↦ by linarith, fun h ↦ absurd ha_eq h⟩
      · have ha_ne : a ≠ a₀ := fun h ↦
          hk0 (Finset.singleton_injective (hk ▸ congrArg Subtype.val h))
        simp only [X, hk0, ↓reduceIte, lambdaMax_one, le_refl]
        exact ⟨fun _ ↦ ha_ne, fun _ ↦ trivial⟩
    rw [hset]
    simpa only [preimage_id_eq, id_eq, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_univ, hcard_α, Nat.reduceSub, Nat.cast_ofNat] using
      hS.measureReal_preimage_finset (Finset.univ.erase a₀)
  exact ⟨hS, hX_le, hnorm0, hprob,
    probReal_lambdaMax_sum_powersetCard_ge_le_of_le (by decide : 1 ≤ 11) hS zero_le_one
      X hX_symm hX_sum hX_le hV_psd hV_le zero_le_one (Or.inl zero_lt_one)⟩

/-- Positive `Fin 2` empirical covariance shrinkage witness (`n = 2`, `m = 1`, `v = ![e₀, e₁]`,
`κ = 1`, `γ = 1 / 2`, `δ = 1 / 2`): verifies all hypotheses of
`probReal_empiricalCov_nystrom_shrinkage_le` and concludes the `≤ 1 / 2` bound. -/
private theorem empiricalCov_nystrom_shrinkage_witness_fin_two :
    let α := {s : Finset (Fin 2) // s ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1}
    let μ : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
    let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • ∑ i : Fin 2, vecMulVec (v i) (v i)
    let CγInvSqrt : Matrix (Fin 2) (Fin 2) ℝ :=
      cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (C + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let C_m : α → Matrix (Fin 2) (Fin 2) ℝ :=
      fun a ↦ (1 : ℝ)⁻¹ • ∑ i ∈ a.val, vecMulVec (v i) (v i)
    let w : ℝ := Real.log (4 * (1 : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2 : ℝ)))
    let β : ℝ := 2 * w / (3 * (1 : ℝ)) + Real.sqrt (2 * w * (1 : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 : ℝ)))
    C = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖C‖ = 1 / 2 ∧
      μ.real {a : α | β ≤ (CγInvSqrt * (C - C_m a) * CγInvSqrt).lambdaMax} ≤ 1 / 2 := by
  intro α μ v C CγInvSqrt C_m w β
  have hsum : ∑ i : Fin 2, vecMulVec (v i) (v i) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k; rw [Matrix.sum_apply, Fin.sum_univ_two]
    fin_cases j <;> fin_cases k <;> simp [v, vecMulVec_apply]
  have hC : C = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp only [C, hsum, one_div]
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hnormC : ‖C‖ = 1 / 2 := by
    rw [hC, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_one, mul_one]
  have hv (i : Fin 2) : ‖WithLp.toLp 2 (v i)‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 (v i)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; fin_cases i <;> norm_num [v]
    nlinarith [norm_nonneg (WithLp.toLp 2 (v i))]
  have hS : IsUniformFintype (id : α → α) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have hγC : (1 / 2 : ℝ) ≤ ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, vecMulVec (v i) (v i)‖ := by
    simpa [C] using hnormC.ge
  have hbound := probReal_empiricalCov_nystrom_shrinkage_le (n := 2) (m := 1)
    (by decide) (by decide) (by decide) v (κ := 1) (γ := 1 / 2) (δ := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) hv hγC hS
  exact ⟨hC, hnormC, by simpa [C, CγInvSqrt, C_m, w, β] using hbound⟩

/-- Negative sharpness witness: dropping the one-sided upper bound `x ≤ b` (`A ≤ b • 1`) breaks
both the scalar and `Fin 2` matrix MGF inequalities at `b = 0`, `θ = 1`, `x = 1`, `A = 1`. -/
theorem not_exp_smul_le_one_add_add_sq_of_gt_fin_two :
    let b : ℝ := 0
    let θ : ℝ := 1
    let x : ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    0 ≤ b ∧ 0 ≤ θ ∧ θ * b < 3 ∧ A.IsSymm ∧
      ¬ (Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2) ∧
      ¬ (exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • A ^ 2) := by
  intro b θ x A
  have he : (5 / 2 : ℝ) < Real.exp 1 := by
    have h4 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4; linarith
  have hsc : ¬ (Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2) := by
    simp only [b, θ, x]; norm_num; linarith
  have hmat : ¬ (exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • A ^ 2) := by
    intro hle
    have hH1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := isHermitian_one
    have hexp1 :
        exp (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.exp 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
      rw [← CFC.real_exp_eq_normedSpace_exp hH1.isSelfAdjoint]
      nth_rw 1 [← map_one (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ))]
      rw [cfc_algebraMap (f := Real.exp) (1 : ℝ), Algebra.algebraMap_eq_smul_one]
    simp only [b, θ, A, one_smul, one_pow, mul_zero, zero_div, sub_zero, mul_one, hexp1] at hle
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (![1, 0] : Fin 2 → ℝ)
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hq
    have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
    rw [hdot] at hq; linarith
  exact ⟨le_rfl, zero_le_one, by norm_num [b, θ], isSymm_one, hsc, hmat⟩

end Witnesses

end Matrix
