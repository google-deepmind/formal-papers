module

public import PaperLib.Probability.CentralLimitTheorem.TruncatedCharacteristics
public import PaperLib.Probability.CentralLimitTheorem.VagueConvergence

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor

/-!
# Truncated Characteristic-Function Expansions on $\mathbb{R}^d$

Develops the complex exponential Taylor bounds, uniform characteristic-function logarithm
approximations, and truncated characteristic-function decompositions on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`) needed for Kallenberg's triangular array CLT:

1. **Complex exponential Taylor bounds**:
   `ProbabilityTheory.norm_cexp_I_mul_sub_one_sub_linear_le` and
   `ProbabilityTheory.abs_one_sub_cos_sub_half_sq_le` (deduced from TauCeti's
   `TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor`).
2. **Row truncated moments** (`ProbabilityTheory.truncatedCov`,
   `ProbabilityTheory.truncatedDrift`): symmetric covariance and drift truncated at radius $h$.
3. **Uniform log-power equivalence**:
   `ProbabilityTheory.tendsto_charFun_uniform_on_closedBall`,
   `ProbabilityTheory.tendsto_uniform_mul_sub_one_of_tendsto_charFun_pow`,
   `ProbabilityTheory.tendsto_charFun_pow_of_tendsto_mul_sub_one`.
4. **Characteristic-function convergence from and to truncated moments**:
   `ProbabilityTheory.tendsto_mul_charFun_sub_one_of_truncated` and
   `ProbabilityTheory.tendsto_linearQuad_of_truncated_charFun_pow`.

## Main declarations

* `ProbabilityTheory.norm_cexp_I_mul_sub_one_sub_linear_le`,
  `ProbabilityTheory.abs_one_sub_cos_sub_half_sq_le`.
* `ProbabilityTheory.truncatedCov`, `ProbabilityTheory.truncatedCov_def`,
  `ProbabilityTheory.truncatedCov_apply`,
  `ProbabilityTheory.truncatedDrift`, `ProbabilityTheory.truncatedDrift_def`.
* `ProbabilityTheory.tendsto_charFun_uniform_on_closedBall`,
  `ProbabilityTheory.tendsto_uniform_mul_sub_one_of_tendsto_charFun_pow`,
  `ProbabilityTheory.tendsto_charFun_pow_of_tendsto_mul_sub_one`,
  `ProbabilityTheory.tendsto_mul_charFun_sub_one_of_truncated`,
  `ProbabilityTheory.tendsto_linearQuad_of_truncated_charFun_pow`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set BoundedContinuousFunction Metric
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma meas_norm_lt {d : ℕ} (r : ℝ) : MeasurableSet {x : Euc d | ‖x‖ < r} :=
  (isOpen_lt continuous_norm continuous_const).measurableSet

private lemma meas_norm_ge {d : ℕ} (r : ℝ) : MeasurableSet {x : Euc d | r ≤ ‖x‖} :=
  (isClosed_le continuous_const continuous_norm).measurableSet

private lemma frontier_norm_ge_subset {d : ℕ} (r : ℝ) :
    frontier {x : Euc d | r ≤ ‖x‖} ⊆ {x : Euc d | ‖x‖ = r} := fun _ hx ↦
  le_antisymm (not_lt.mp fun hlt ↦ hx.2 (interior_mono (s := {y : Euc d | r < ‖y‖})
    (fun _ (hy : r < ‖_‖) ↦ hy.le)
    (by simpa [(isOpen_lt continuous_const continuous_norm).interior_eq] using hlt)))
    (by simpa [(isClosed_le continuous_const continuous_norm).closure_eq] using hx.1)

private lemma frontier_norm_lt_subset {d : ℕ} (r : ℝ) :
    frontier {x : Euc d | ‖x‖ < r} ⊆ {x : Euc d | ‖x‖ = r} := fun _ hx ↦
  le_antisymm
    ((isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr
      (fun _ (hy : _ ∈ {y : Euc d | ‖y‖ < r}) ↦ le_of_lt hy) hx.1)
    (not_lt.mp fun hlt ↦ hx.2 (by simpa [(isOpen_lt continuous_norm continuous_const).interior_eq]
      using hlt))

private lemma frontier_norm_Ico_subset {d : ℕ} (a b : ℝ) :
    frontier {x : Euc d | a ≤ ‖x‖ ∧ ‖x‖ < b} ⊆ {x : Euc d | ‖x‖ = a} ∪ {x : Euc d | ‖x‖ = b} :=
  (frontier_inter_subset _ _).trans
    (Set.union_subset_union
      (Set.inter_subset_left.trans (frontier_norm_ge_subset a))
      (Set.inter_subset_right.trans (frontier_norm_lt_subset b)))

section TaylorBounds

/-- Second-order complex exponential Taylor bound: `‖exp (i θ) - 1 - i θ‖ ≤ θ^2 / 2`. -/
theorem norm_cexp_I_mul_sub_one_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  have h := TauCeti.norm_exp_ofReal_mul_I_sub_sum_le 2 θ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one, sq_abs] at h
  simpa [mul_comm Complex.I, sub_sub] using h

/-- Real cosine Taylor bound: `|1 - cos θ - θ^2 / 2| ≤ |θ|^3 / 6`. -/
theorem abs_one_sub_cos_sub_half_sq_le (θ : ℝ) :
    |1 - Real.cos θ - θ ^ 2 / 2| ≤ |θ| ^ 3 / 6 := by
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) -
      (1 + (θ : ℂ) * Complex.I - (θ : ℂ) ^ 2 / 2)).re = -(1 - Real.cos θ - θ ^ 2 / 2) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
      Complex.exp_ofReal_mul_I_re, sq]
    ring
  rw [← abs_neg, ← hre]
  exact (Complex.abs_re_le_norm _).trans (TauCeti.norm_exp_ofReal_mul_I_sub_le_cube θ)

end TaylorBounds

section TruncatedMoments

variable {d : ℕ}

private lemma inner_sq_le_norm_sq (u x : Euc d) : ⟪u, x⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← sq_abs ⟪u, x⟫, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2

private def cubicKer (u x : Euc d) : ℂ :=
  Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ) +
    ((⟪u, x⟫ ^ 2 / 2 : ℝ) : ℂ)

private lemma cubicKer_eq (u x : Euc d) :
    cubicKer u x = Complex.exp ((⟪u, x⟫ : ℂ) * Complex.I) -
      (1 + (⟪u, x⟫ : ℂ) * Complex.I - (⟪u, x⟫ : ℂ) ^ 2 / 2) := by
  simp only [cubicKer, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private lemma norm_cubicKer_le_sq (u x : Euc d) : ‖cubicKer u x‖ ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [cubicKer_eq]
  exact (TauCeti.norm_exp_ofReal_mul_I_sub_le_sq ⟪u, x⟫).trans (inner_sq_le_norm_sq u x)

private lemma norm_cubicKer_le_cube (u x : Euc d) : ‖cubicKer u x‖ ≤ ‖u‖ ^ 3 / 6 * ‖x‖ ^ 3 := by
  rw [cubicKer_eq]
  exact (TauCeti.norm_exp_ofReal_mul_I_sub_le_cube ⟪u, x⟫).trans <|
    calc |⟪u, x⟫| ^ 3 / 6 ≤ (‖u‖ * ‖x‖) ^ 3 / 6 := by gcongr; exact abs_real_inner_le_norm u x
      _ = ‖u‖ ^ 3 / 6 * ‖x‖ ^ 3 := by ring

/-- Radius-$h$ truncated covariance matrix `(∫_{\|x\| < h} x_i x_j dμ)_{i,j}` of a measure on
$\mathbb{R}^d$. -/
def truncatedCov (μ : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x in {x | ‖x‖ < h}, x i * x j ∂μ

/-- Defining equation for `ProbabilityTheory.truncatedCov`. -/
theorem truncatedCov_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    truncatedCov μ h = Matrix.of fun i j ↦ ∫ x in {x | ‖x‖ < h}, x i * x j ∂μ := by
  rw [truncatedCov]

/-- Entry formula for `ProbabilityTheory.truncatedCov`. -/
@[simp]
theorem truncatedCov_apply (μ : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ) (i j : Fin d) :
    truncatedCov μ h i j = ∫ x in {x | ‖x‖ < h}, x i * x j ∂μ := by
  rw [truncatedCov, Matrix.of_apply]

/-- Radius-$h$ truncated drift vector `∫_{\|x\| < h} x dμ` of a measure on $\mathbb{R}^d$. -/
def truncatedDrift (μ : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ x in {x | ‖x‖ < h}, x ∂μ

/-- Defining equation for `ProbabilityTheory.truncatedDrift`. -/
theorem truncatedDrift_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    truncatedDrift μ h = ∫ x in {x | ‖x‖ < h}, x ∂μ := by
  rw [truncatedDrift]

private lemma integrableOn_ball_of_continuous {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : Euc d → E} (hf : Continuous f) (h : ℝ) :
    IntegrableOn f {x | ‖x‖ < h} μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (max 0 h))).mono_set fun _ hx ↦
    mem_closedBall_zero_iff.mpr ((le_of_lt (Set.mem_ofPred_eq.mp hx)).trans (le_max_right _ _))

private lemma norm_sq_le_max_min {x : Euc d} {h : ℝ} (hx : ‖x‖ < h) :
    ‖x‖ ^ 2 ≤ max 1 (h ^ 2) * min 1 (‖x‖ ^ 2) := by
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg x])]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  · rw [min_eq_left (by nlinarith [not_le.mp hx1]), mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx.le 2).trans (le_max_right _ _)

private lemma integrableOn_levy_norm_sq_ball {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (h : ℝ) : IntegrableOn (fun x : Euc d ↦ ‖x‖ ^ 2) {x | ‖x‖ < h} ν :=
  ((hν.integrable_min_one_norm_sq.const_mul (max 1 (h ^ 2))).restrict).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (meas_norm_lt h)] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_le_max_min hx)

private lemma quadratic_truncatedCov {μ : Measure (Euc d)} [IsFiniteMeasure μ] (h : ℝ)
    (u : Euc d) :
    u.ofLp ⬝ᵥ (truncatedCov μ h).mulVec u.ofLp = ∫ x in {x | ‖x‖ < h}, ⟪u, x⟫ ^ 2 ∂μ := by
  have hint : ∀ i j : Fin d, IntegrableOn (fun x : Euc d ↦ x i * x j) {x | ‖x‖ < h} μ :=
    fun i j ↦ integrableOn_ball_of_continuous (by fun_prop) h
  have hsum : u.ofLp ⬝ᵥ (truncatedCov μ h).mulVec u.ofLp =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in {x | ‖x‖ < h}, (u i * u j) * (x i * x j) ∂μ := by
    simp only [truncatedCov, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
    exact setIntegral_congr_fun (meas_norm_lt h) fun _ _ ↦ by ring
  rw [hsum]; simp_rw [← integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (u i * u j)]
  refine setIntegral_congr_fun (meas_norm_lt h) fun x _ ↦ ?_
  rw [PiLp.inner_apply, sq]
  simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_cexp_inner {μ : Measure (Euc d)} [IsFiniteMeasure μ] (u : Euc d) :
    Integrable (fun x : Euc d ↦ Complex.exp (↑⟪x, u⟫ * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])

private lemma integrable_cexp_inner_sub_one {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    (u : Euc d) : Integrable (fun x : Euc d ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) μ :=
  Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ ↦ (norm_sub_le _ _).trans
    (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))

private lemma smul_charFun_sub_one_eq_truncated {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    (m : ℕ) (h : ℝ) (u : Euc d) :
    (m : ℂ) * (charFun μ u - 1) = Complex.I * (⟪u, (m : ℝ) • truncatedDrift μ h⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ ((m : ℝ) • truncatedCov μ h).mulVec u.ofLp : ℝ) : ℂ) +
        ∫ x in {x | ‖x‖ < h}, cubicKer u x ∂((m : ℝ≥0∞) • μ) +
        ∫ x in {x | h ≤ ‖x‖}, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂((m : ℝ≥0∞) • μ) := by
  let B : Set (Euc d) := {x | ‖x‖ < h}; have hm := meas_norm_lt (d := d) h
  have hcompl : {x : Euc d | h ≤ ‖x‖} = Bᶜ := by ext x; simp [B, not_lt]
  let L : Euc d → ℂ := fun x ↦ Complex.I * (⟪u, x⟫ : ℂ)
  let Q : Euc d → ℂ := fun x ↦ ((⟪u, x⟫ ^ 2 / 2 : ℝ) : ℂ)
  have hker := integrable_cexp_inner_sub_one (μ := μ) u
  have hcf : charFun μ u - 1 = ∫ x, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂μ := by
    have h1eq : (∫ _, (1 : ℂ) ∂μ) = 1 := by simp
    have hsub := integral_sub (integrable_cexp_inner (μ := μ) u) (integrable_const (1 : ℂ))
    rw [charFun_apply, show (∫ a, Complex.exp (↑⟪a, u⟫ * Complex.I) ∂μ) - 1 =
        ∫ a, (Complex.exp (↑⟪a, u⟫ * Complex.I) - 1) ∂μ from
      (hsub.trans (congrArg ((∫ a, Complex.exp (↑⟪a, u⟫ * Complex.I) ∂μ) - ·) h1eq)).symm]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [real_inner_comm x u, mul_comm _ Complex.I])
  have hid_int := integrableOn_ball_of_continuous (μ := μ) continuous_id h
  have hB_int : IntegrableOn L B μ :=
    ((innerSL ℝ (E := Euc d) u).integrable_comp hid_int).ofReal.const_mul Complex.I
  have hB_sq : IntegrableOn Q B μ :=
    (integrableOn_ball_of_continuous (by fun_prop : Continuous fun x : Euc d ↦ ⟪u, x⟫ ^ 2 / 2) h
      ).ofReal
  have h1 : ∫ x in B, L x ∂μ = Complex.I * (⟪u, truncatedDrift μ h⟫ : ℂ) := by
    have hin : ⟪u, truncatedDrift μ h⟫ = ∫ x in B, ⟪u, x⟫ ∂μ := by
      simpa [truncatedDrift, innerSL_apply_apply] using
        ((innerSL ℝ (E := Euc d) u).integral_comp_comm hid_int).symm
    dsimp only [L]; rw [integral_const_mul, integral_complex_ofReal, hin]
  have h2 : ∫ x in B, Q x ∂μ =
      (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ (truncatedCov μ h).mulVec u.ofLp : ℝ) : ℂ) := by
    have hhalf : ∫ x in B, ⟪u, x⟫ ^ 2 / 2 ∂μ = (1 / 2 : ℝ) * ∫ x in B, ⟪u, x⟫ ^ 2 ∂μ := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hm fun _ _ ↦ by ring
    dsimp only [Q]
    rw [integral_complex_ofReal, hhalf, ← quadratic_truncatedCov h u]; push_cast; ring
  have hB_cub : IntegrableOn (cubicKer u) B μ := (hker.integrableOn.sub hB_int).add hB_sq
  have hid : (∫ x in B, cubicKer u x ∂μ) + (∫ x in B, L x ∂μ) - ∫ x in B, Q x ∂μ =
      ∫ x in B, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂μ := by
    have hsum : IntegrableOn (fun x ↦ cubicKer u x + L x) B μ := hB_cub.add hB_int
    rw [← integral_add hB_cub hB_int, ← integral_sub hsum hB_sq]
    exact setIntegral_congr_fun hm fun x _ ↦ by dsimp only [cubicKer, L, Q]; ring
  have hsmul : ∀ (S : Set (Euc d)) (g : Euc d → ℂ),
      ∫ x in S, g x ∂((m : ℝ≥0∞) • μ) = (m : ℂ) * ∫ x in S, g x ∂μ := fun S g ↦ by
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul,
      Complex.ofReal_natCast]
  rw [hcf, ← integral_add_compl hm hker, ← hid, h1, h2]
  change _ = Complex.I * (⟪u, (m : ℝ) • truncatedDrift μ h⟫ : ℂ) -
    (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ ((m : ℝ) • truncatedCov μ h).mulVec u.ofLp : ℝ) : ℂ) +
    (∫ x in B, cubicKer u x ∂((m : ℝ≥0∞) • μ)) + _
  rw [hsmul B (cubicKer u), ← hcompl, hsmul {x | h ≤ ‖x‖} _, inner_smul_right, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]; push_cast; ring

private lemma infDivExponent_eq_truncated_cubic (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (u : Euc d) : infDivExponent c u = Complex.I * (⟪u, modifiedDrift c h⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ (modifiedCov c h).mulVec u.ofLp : ℝ) : ℂ) +
        ∫ x in {x | ‖x‖ < h}, cubicKer u x ∂c.levyMeasure +
        ∫ x in {x | h ≤ ‖x‖}, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂c.levyMeasure := by
  have hsq := integrableOn_levy_norm_sq_ball c.isLevyMeasure h
  have hinner_sq : IntegrableOn (fun x : Euc d ↦ ⟪u, x⟫ ^ 2) {x | ‖x‖ < h} c.levyMeasure :=
    (hsq.const_mul (‖u‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact inner_sq_le_norm_sq u x)
  have hsmall : IntegrableOn (fun x ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
      Complex.I * (⟪u, x⟫ : ℂ)) {x | ‖x‖ < h} c.levyMeasure :=
    (hsq.const_mul (‖u‖ ^ 2 / 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦
      (norm_cexp_I_mul_sub_one_sub_linear_le ⟪u, x⟫).trans
        (by nlinarith [inner_sq_le_norm_sq u x, sq_nonneg ‖u‖, sq_nonneg ‖x‖]))
  have hadd : (∫ x in {x | ‖x‖ < h}, Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
        Complex.I * (⟪u, x⟫ : ℂ) ∂c.levyMeasure) +
      (1 / 2 : ℂ) * ((∫ x in {x | ‖x‖ < h}, ⟪u, x⟫ ^ 2 ∂c.levyMeasure : ℝ) : ℂ) =
      ∫ x in {x | ‖x‖ < h}, cubicKer u x ∂c.levyMeasure := by
    have hQ : (1 / 2 : ℂ) * ((∫ x in {x | ‖x‖ < h}, ⟪u, x⟫ ^ 2 ∂c.levyMeasure : ℝ) : ℂ) =
        ∫ x in {x | ‖x‖ < h}, ((⟪u, x⟫ ^ 2 / 2 : ℝ) : ℂ) ∂c.levyMeasure := by
      have hhalf : ∫ x in {x | ‖x‖ < h}, ⟪u, x⟫ ^ 2 / 2 ∂c.levyMeasure =
          (1 / 2 : ℝ) * ∫ x in {x | ‖x‖ < h}, ⟪u, x⟫ ^ 2 ∂c.levyMeasure := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun (meas_norm_lt h) fun _ _ ↦ by ring
      rw [integral_complex_ofReal, hhalf]; push_cast; rfl
    rw [hQ]; exact (integral_add hsmall ((hinner_sq.div_const 2).ofReal)).symm.trans
      (setIntegral_congr_fun (meas_norm_lt h) fun _ _ ↦ rfl)
  rw [infDivExponent_eq_truncated c hh u, quadratic_modifiedCov c h u]
  simp only [Complex.ofReal_add]; linear_combination hadd

private def radialProjCubic_bcf (h : ℝ) (hh : 0 < h) (u : Euc d) : Euc d →ᵇ ℂ :=
  let proj : Euc d → Euc d := fun x ↦ (min 1 (h / max h ‖x‖)) • x
  have hproj_norm : ∀ x, ‖proj x‖ ≤ h := fun x ↦ by
    dsimp only [proj]; rw [norm_smul, Real.norm_of_nonneg
      (le_min zero_le_one (div_nonneg hh.le (le_trans hh.le (le_max_left _ _))))]
    by_cases hx : ‖x‖ ≤ h
    · rw [max_eq_left hx, div_self hh.ne', min_self, one_mul]; exact hx
    · have hlt : h < ‖x‖ := not_le.mp hx
      rw [max_eq_right hlt.le, min_eq_right ((div_le_one (hh.trans hlt)).mpr hlt.le),
        div_mul_cancel₀ _ (hh.trans hlt).ne']
  have _ : Continuous proj := Continuous.smul (continuous_const.min (continuous_const.div
    (continuous_const.max continuous_norm) fun _ ↦ (lt_of_lt_of_le hh (le_max_left _ _)).ne'))
    continuous_id
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ cubicKer u (proj x), by
    dsimp only [cubicKer]; fun_prop⟩ (2 * (‖u‖ ^ 2 * h ^ 2)) fun x y ↦ by
    have hbd : ∀ z, ‖cubicKer u (proj z)‖ ≤ ‖u‖ ^ 2 * h ^ 2 := fun z ↦
      (norm_cubicKer_le_sq u _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hproj_norm z) 2) (sq_nonneg _))
    rw [dist_eq_norm]; dsimp only [ContinuousMap.coe_mk]
    exact (norm_sub_le _ _).trans (by linarith [hbd x, hbd y])

private lemma radialProjCubic_bcf_eq_of_norm_le {h : ℝ} (hh : 0 < h) (u : Euc d) {x : Euc d}
    (hx : ‖x‖ ≤ h) : radialProjCubic_bcf h hh u x = cubicKer u x := by
  change cubicKer u ((min 1 (h / max h ‖x‖)) • x) = cubicKer u x
  rw [max_eq_left hx, div_self hh.ne', min_self, one_smul]

private def cexpInnerSubOne_bcf (u : Euc d) : Euc d →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1, by fun_prop⟩ 4 fun x y ↦ by
    have hbd : ∀ z, ‖Complex.exp (Complex.I * (⟪u, z⟫ : ℂ)) - 1‖ ≤ 2 := fun z ↦
      (norm_sub_le _ _).trans
        (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    rw [dist_eq_norm]; dsimp only [ContinuousMap.coe_mk]
    exact (norm_sub_le _ _).trans (by linarith [hbd x, hbd y])

end TruncatedMoments

section LogPowerEquiv

variable {d : ℕ}

/-- Pointwise convergence of characteristic functions of probability measures on $\mathbb{R}^d$
implies uniform convergence on every closed ball `Metric.closedBall 0 R`. -/
theorem tendsto_charFun_uniform_on_closedBall
    {ρs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ρs n)]
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    (hchar : ∀ v, Tendsto (fun n ↦ charFun (ρs n) v) atTop (𝓝 (charFun ρ₀ v)))
    {R ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖charFun (ρs n) v - charFun ρ₀ v‖ < ε := by
  have htight := (isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt
    hchar).union (isTightMeasureSet_singleton (μ := ρ₀))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_measure_norm_gt_of_isTightMeasureSet
    htight).eventually (Iio_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 16))))
  let M := max 1 M₀; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsup : ⨆ μ ∈ Set.range ρs ∪ {ρ₀}, μ {x | M < ‖x‖} ≤ ENNReal.ofReal (ε / 16) :=
    (hM₀ M (le_max_right _ _)).le
  let δ : ℝ := ε / (8 * (M + 1)); have hδ : 0 < δ := by positivity
  have hosc : ∀ (ρ : Measure (Euc d)) [IsProbabilityMeasure ρ],
      ρ {x | M < ‖x‖} ≤ ENNReal.ofReal (ε / 16) →
      ∀ v w : Euc d, ‖v - w‖ < δ → ‖charFun ρ v - charFun ρ w‖ < ε / 3 := fun ρ _ hρM v w hvw ↦ by
    let S₁ : Set (Euc d) := {x | ‖x‖ ≤ M}
    have hS₁m : MeasurableSet S₁ := (isClosed_le continuous_norm continuous_const).measurableSet
    have hint : Integrable (fun x : Euc d ↦
        ‖Complex.exp (↑⟪x, v⟫ * Complex.I) - Complex.exp (↑⟪x, w⟫ * Complex.I)‖) ρ :=
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by simp_rw [Complex.norm_exp_ofReal_mul_I]; norm_num))
    have h1 : ∫ x in S₁, ‖Complex.exp (↑⟪x, v⟫ * Complex.I) -
        Complex.exp (↑⟪x, w⟫ * Complex.I)‖ ∂ρ ≤ δ * M := by
      refine (setIntegral_mono_on hint.integrableOn (integrable_const (δ * M)).integrableOn hS₁m
        fun x hx ↦ ?_).trans (by
          rw [setIntegral_const, smul_eq_mul, mul_comm (ρ.real S₁)]
          exact mul_le_of_le_one_right (by positivity)
            (by simpa [measureReal_def] using measureReal_mono (Set.subset_univ S₁) (μ := ρ)))
      rw [show Complex.exp (↑⟪x, v⟫ * Complex.I) - Complex.exp (↑⟪x, w⟫ * Complex.I) =
          Complex.exp (↑⟪x, w⟫ * Complex.I) * (Complex.exp (Complex.I * (⟪v - w, x⟫ : ℂ)) - 1) by
          rw [mul_sub, mul_one, ← Complex.exp_add, mul_comm Complex.I, ← add_mul,
            ← Complex.ofReal_add, show ⟪x, w⟫ + ⟪v - w, x⟫ = ⟪x, v⟫ by
              rw [inner_sub_left, real_inner_comm x v, real_inner_comm x w]; ring],
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ⟪v - w, x⟫)).trans (by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm (v - w) x).trans
          (mul_le_mul hvw.le (Set.mem_ofPred_eq.mp hx) (norm_nonneg _) hδ.le))
    have h2 : ∫ x in S₁ᶜ, ‖Complex.exp (↑⟪x, v⟫ * Complex.I) -
        Complex.exp (↑⟪x, w⟫ * Complex.I)‖ ∂ρ ≤ 2 * (ε / 16) := by
      refine (setIntegral_mono_on hint.integrableOn (integrable_const (2 : ℝ)).integrableOn
        hS₁m.compl fun _ _ ↦ (norm_sub_le _ _).trans
          (by simp_rw [Complex.norm_exp_ofReal_mul_I]; norm_num)).trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm _ (2 : ℝ), show S₁ᶜ = {x | M < ‖x‖} by
        ext x; simp [S₁], measureReal_def]
      exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hρM).trans_eq
        (ENNReal.toReal_ofReal (by positivity))) zero_le_two
    have hδM : δ * M < ε / 8 := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hle : ‖charFun ρ v - charFun ρ w‖ ≤ δ * M + 2 * (ε / 16) := by
      rw [charFun_apply, charFun_apply, ← integral_sub (integrable_cexp_inner v)
        (integrable_cexp_inner w)]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_add_compl hS₁m hint).symm.trans_le (add_le_add h1 h2))
    linarith
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : Euc d) R).totallyBounded δ hδ
  choose Ny hNy using fun y : Euc d ↦ eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hchar y)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  refine ⟨htf.toFinset.sup Ny, fun n hn v hv ↦ ?_⟩
  obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.mp (hcov hv)
  have hvy_norm : ‖v - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hvy
  have h1 := hosc (ρs n) (le_trans (le_iSup₂ (f := fun μ _ ↦ μ {x | M < ‖x‖}) (ρs n)
    (Or.inl ⟨n, rfl⟩)) hsup) v y hvy_norm
  have h2 := hNy y n ((Finset.le_sup (htf.mem_toFinset.mpr hy)).trans hn)
  have h3 := hosc ρ₀ (le_trans (le_iSup₂ (f := fun μ _ ↦ μ {x | M < ‖x‖}) ρ₀
    (Or.inr (Set.mem_singleton ρ₀))) hsup) y v (by simpa [norm_sub_rev] using hvy_norm)
  have htri1 := norm_add_le (charFun (ρs n) v - charFun (ρs n) y) (charFun (ρs n) y - charFun ρ₀ y)
  have htri2 := norm_add_le (charFun (ρs n) v - charFun ρ₀ y) (charFun ρ₀ y - charFun ρ₀ v)
  simp only [sub_add_sub_cancel] at htri1 htri2; linarith

private lemma eq_zero_on_ball_of_exp_eq_one {R : ℝ} (hR : 0 < R) {f : Euc d → ℂ}
    (hfc : ContinuousOn f (Metric.ball 0 R)) (hf0 : f 0 = 0)
    (hfexp : ∀ v ∈ Metric.ball 0 R, Complex.exp (f v) = 1) :
    ∀ v ∈ Metric.ball 0 R, f v = 0 := by
  let B := Metric.ball (0 : Euc d) R
  have _ : ConnectedSpace B := isConnected_iff_connectedSpace.mp
    ((convex_ball (0 : Euc d) R).isConnected ⟨0, Metric.mem_ball_self hR⟩)
  let g : B → ℂ := fun x ↦ f x.val
  have hgc : Continuous g := continuousOn_iff_continuous_domRestrict.mp hfc
  have hTeq : {x : B | g x = 0} = {x : B | ‖g x‖ < 1} := by
    ext x; simp only [Set.mem_ofPred_eq]; refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hfexp x.val x.property)
    by_cases hk0 : k = 0; · simp [g, hk, hk0]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    change ‖f x.val‖ < 1 at h
    rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at h
    nlinarith [Real.pi_gt_three]
  have hT_univ : {x : B | g x = 0} = Set.univ := (isClopen_iff.mp
    ⟨isClosed_eq hgc continuous_const, hTeq ▸ isOpen_lt hgc.norm continuous_const⟩).resolve_left
    (Set.ne_empty_iff_nonempty.mpr ⟨⟨0, Metric.mem_ball_self hR⟩, hf0⟩)
  intro v hv; exact (by rw [hT_univ]; trivial : (⟨v, hv⟩ : B) ∈ {x : B | g x = 0})

/-- If `(charFun (μs n) v) ^ m n → exp (infDivExponent c v)` pointwise and `m n → ∞`, then
`m n * (charFun (μs n) v - 1) → infDivExponent c v` uniformly on every closed ball. -/
theorem tendsto_uniform_mul_sub_one_of_tendsto_charFun_pow
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d)
    (hchar : ∀ v, Tendsto (fun n ↦ (charFun (μs n) v) ^ (m n)) atTop
      (𝓝 (Complex.exp (infDivExponent c v)))) {R ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖(m n : ℂ) * (charFun (μs n) v - 1) - infDivExponent c v‖ < ε := by
  let ψ := infDivExponent c; have hψc := continuous_infDivExponent c
  let K := Metric.closedBall (0 : Euc d) (max 0 R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (max 0 R + 1)
  obtain ⟨M₀, hM₀⟩ :=
    (hKc.image (continuous_norm.comp (Complex.continuous_exp.comp hψc.neg))).bddAbove
  let M := max 1 M₀; have hM₀_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Mψ, hMψ⟩ := (hKc.image (continuous_norm.comp hψc)).bddAbove
  let M' := max 1 Mψ; let δ := min (1 / (2 * M)) (ε / (6 * M))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := tendsto_charFun_uniform_on_closedBall
    (ρs := fun n ↦ (μs n).convolutionPower (m n)) (ρ₀ := infDivMeasure c)
    (fun v ↦ by simpa [Measure.charFun_convolutionPower, charFun_infDivMeasure] using hchar v)
    (R := max 0 R + 1) hδ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((hm.eventually_ge_atTop 1).and
    ((((tendsto_const_nhds (x := M' + 1)).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
        ).eventually (Iic_mem_nhds zero_lt_one)).and
      (((tendsto_const_nhds (x := (M' + 1) ^ 2)).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
        ).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))))
  refine ⟨max N₁ N₂, fun n hn v hv ↦ ?_⟩
  obtain ⟨hm1, hm_le1, hm_eps⟩ := hN₂ n ((le_max_right _ _).trans hn)
  have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm1; have hm_ne : m n ≠ 0 := by omega
  have hq_bd : ∀ w ∈ K, ‖(charFun (μs n) w) ^ (m n) / Complex.exp (ψ w) - 1‖ <
      min (1 / 2) (ε / 6) := fun w hw ↦ by
    have hw_diff := hN₁ n ((le_max_left _ _).trans hn) w hw
    simp only [Measure.charFun_convolutionPower, charFun_infDivMeasure] at hw_diff
    rw [show (charFun (μs n) w) ^ (m n) / Complex.exp (ψ w) - 1 =
        Complex.exp (-ψ w) * ((charFun (μs n) w) ^ (m n) - Complex.exp (ψ w)) by
        rw [Complex.exp_neg]; field_simp [Complex.exp_ne_zero (ψ w)], norm_mul]
    calc ‖Complex.exp (-ψ w)‖ * ‖(charFun (μs n) w) ^ (m n) - Complex.exp (ψ w)‖
        ≤ M * ‖(charFun (μs n) w) ^ (m n) - Complex.exp (ψ w)‖ := mul_le_mul_of_nonneg_right
            ((hM₀ ⟨w, hw, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left hw_diff hM₀_pos
      _ ≤ min (1 / 2) (ε / 6) := le_min
            ((mul_le_mul_of_nonneg_left (min_le_left _ _) hM₀_pos.le).trans_eq
              (by field_simp [hM₀_pos.ne']))
            ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM₀_pos.le).trans_eq
              (by field_simp [hM₀_pos.ne']))
  let B := Metric.ball (0 : Euc d) (max 0 R + 1)
  have hBsub : B ⊆ K := Metric.ball_subset_closedBall
  have hR1 : (0 : ℝ) < max 0 R + 1 := by positivity
  have hcf_ne : 0 ∉ (charFun (μs n)) '' B := fun ⟨w, hw, h0⟩ ↦ by
    have hq := hq_bd w (hBsub hw)
    rw [h0, zero_pow hm_ne, zero_div, zero_sub, norm_neg, norm_one] at hq
    linarith [min_le_left (1 / 2 : ℝ) (ε / 6), hq]
  obtain ⟨θ₀, hθ₀c, hθ₀exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    ((convex_ball (0 : Euc d) (max 0 R + 1)).isSimplyConnected ⟨0, Metric.mem_ball_self hR1⟩)
    isOpen_ball continuous_charFun.continuousOn hcf_ne
  let θ : Euc d → ℂ := fun w ↦ θ₀ w - θ₀ 0
  have hθexp : ∀ w ∈ B, Complex.exp (θ w) = charFun (μs n) w := fun w hw ↦ by
    have h0exp : Complex.exp (θ₀ 0) = 1 := by simpa using hθ₀exp (Metric.mem_ball_self hR1)
    rw [Complex.exp_sub, h0exp, div_one]; exact hθ₀exp hw
  let g : Euc d → ℂ := fun w ↦ (m n : ℂ) * θ w - ψ w
  have hgexp : ∀ w ∈ B, Complex.exp (g w) = (charFun (μs n) w) ^ (m n) / Complex.exp (ψ w) :=
    fun w hw ↦ by rw [Complex.exp_sub, Complex.exp_natCast_mul, hθexp w hw]
  have hgc : ContinuousOn g B :=
    (continuousOn_const.mul (hθ₀c.sub continuousOn_const)).sub hψc.continuousOn
  have hlogc : ContinuousOn (fun w ↦ Complex.log (Complex.exp (g w))) B := fun w hw ↦
    ((continuousAt_clog (by
      have hlt : ‖Complex.exp (g w) - 1‖ < 1 :=
        (hgexp w hw ▸ hq_bd w (hBsub hw)).trans_le ((min_le_left _ _).trans (by norm_num))
      simpa [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hlt)).comp
      Complex.continuous_exp.continuousAt).comp_continuousWithinAt (hgc w hw)
  have hdiff0 := eq_zero_on_ball_of_exp_eq_one hR1 (hgc.sub hlogc) (by simp [g, ψ, θ]) fun w _ ↦ by
    dsimp only [Pi.sub_apply]
    rw [Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _), div_self (Complex.exp_ne_zero _)]
  have hvB : v ∈ B := by
    have hv' : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    simp only [B, Metric.mem_ball, dist_zero_right]; linarith [le_max_right (0 : ℝ) R]
  have hgv : g v = Complex.log (1 + (Complex.exp (g v) - 1)) := by
    simpa [add_sub_cancel] using sub_eq_zero.mp (hdiff0 v hvB)
  have hz_half : ‖Complex.exp (g v) - 1‖ ≤ 1 / 2 :=
    (hgexp v hvB ▸ hq_bd v (hBsub hvB)).le.trans (min_le_left _ _)
  have hlog_bd : ‖(m n : ℂ) * θ v - ψ v‖ < ε / 2 := by
    change ‖g v‖ < ε / 2; rw [hgv]
    have hlt : ‖Complex.exp (g v) - 1‖ < ε / 6 := by
      simpa [hgexp v hvB] using (hq_bd v (hBsub hvB)).trans_le (min_le_right _ _)
    exact (Complex.norm_log_one_add_half_le_self hz_half).trans_lt (by linarith)
  have hψv : ‖ψ v‖ ≤ M' := (hMψ ⟨v, hBsub hvB, rfl⟩).trans (le_max_right _ _)
  have hmθ_bd : (m n : ℝ) * ‖θ v‖ ≤ M' + 1 := by
    have h1 := norm_add_le ((m n : ℂ) * θ v - ψ v) (ψ v); simp only [sub_add_cancel] at h1
    have h2 : ‖(m n : ℂ) * θ v - ψ v‖ ≤ 1 := by
      change ‖g v‖ ≤ 1; rw [hgv]
      exact (Complex.norm_log_one_add_half_le_self hz_half).trans (by linarith)
    rw [norm_mul, Complex.norm_natCast] at h1; linarith
  have hexp_err : ‖(m n : ℂ) * (charFun (μs n) v - 1) - (m n : ℂ) * θ v‖ < ε / 2 := by
    rw [← hθexp v hvB, ← mul_sub, norm_mul, Complex.norm_natCast]
    calc (m n : ℝ) * ‖Complex.exp (θ v) - 1 - θ v‖
        ≤ (m n : ℝ) * ‖θ v‖ ^ 2 := mul_le_mul_of_nonneg_left
            (Complex.norm_exp_sub_one_sub_id_le (((le_div_iff₀' hm_pos).mpr hmθ_bd).trans hm_le1))
            hm_pos.le
      _ = ((m n : ℝ) * ‖θ v‖) ^ 2 / (m n : ℝ) := by field_simp [hm_pos.ne']
      _ ≤ (M' + 1) ^ 2 / (m n : ℝ) := by gcongr
      _ < ε / 2 := hm_eps
  have htri := norm_add_le ((m n : ℂ) * (charFun (μs n) v - 1) - (m n : ℂ) * θ v)
    ((m n : ℂ) * θ v - ψ v)
  simp only [sub_add_sub_cancel] at htri; linarith

/-- Conversely, if `m n * (charFun (μs n) u - 1) → infDivExponent c u` and `m n → ∞`, then
`(charFun (μs n) u) ^ m n → exp (infDivExponent c u)`. -/
theorem tendsto_charFun_pow_of_tendsto_mul_sub_one
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d)
    (u : EuclideanSpace ℝ (Fin d))
    (htend : Tendsto (fun n ↦ (m n : ℂ) * (charFun (μs n) u - 1)) atTop
      (𝓝 (infDivExponent c u))) :
    Tendsto (fun n ↦ (charFun (μs n) u) ^ (m n)) atTop
      (𝓝 (Complex.exp (infDivExponent c u))) := by
  let z : ℕ → ℂ := fun n ↦ charFun (μs n) u - 1
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have hinv := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
    refine (by simpa using hinv.mul htend :
      Tendsto (fun n ↦ (((m n : ℝ)⁻¹ : ℝ) : ℂ) * ((m n : ℂ) * z n)) atTop (𝓝 0)).congr' ?_
    filter_upwards [hm.eventually_ge_atTop 1] with n hn
    rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Complex.ofReal_one, one_mul]
  have hlog : Tendsto (fun n ↦ (m n : ℂ) * Complex.log (1 + z n)) atTop
      (𝓝 (infDivExponent c u)) := by
    have hdiff : Tendsto (fun n ↦ (m n : ℂ) * Complex.log (1 + z n) - (m n : ℂ) * z n)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using (htend.norm).mul (hz0.norm)))
      filter_upwards [hz0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn
      have hz_bd : ‖z n‖ < 1 / 2 := by simpa [dist_zero_right] using hn
      have h1z : (1 - ‖z n‖)⁻¹ / 2 ≤ 1 := by
        rw [div_le_one zero_lt_two, inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      rw [← mul_sub, norm_mul, Complex.norm_natCast]
      calc (m n : ℝ) * ‖Complex.log (1 + z n) - z n‖
          ≤ (m n : ℝ) * (‖z n‖ ^ 2 * (1 - ‖z n‖)⁻¹ / 2) := mul_le_mul_of_nonneg_left
            (Complex.norm_log_one_add_sub_self_le (hz_bd.trans (by norm_num))) (Nat.cast_nonneg _)
        _ = ((m n : ℝ) * ‖z n‖) * ‖z n‖ * ((1 - ‖z n‖)⁻¹ / 2) := by ring
        _ ≤ ((m n : ℝ) * ‖z n‖) * ‖z n‖ * 1 := mul_le_mul_of_nonneg_left h1z (by positivity)
        _ = (m n : ℝ) * ‖charFun (μs n) u - 1‖ * ‖z n‖ := by simp [z]
    simpa [z] using hdiff.add htend
  refine (Complex.continuous_exp.tendsto _ |>.comp hlog).congr' ?_
  filter_upwards [hz0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn
  have hne : charFun (μs n) u ≠ 0 := fun h0 ↦ by
    have hz_bd : ‖z n‖ < 1 / 2 := by simpa [dist_zero_right] using hn
    have : ‖z n‖ = 1 := by simp [z, h0]
    linarith
  change Complex.exp ((m n : ℂ) * Complex.log (1 + z n)) = charFun (μs n) u ^ m n
  rw [show (1 + z n) = charFun (μs n) u by simp [z], Complex.exp_natCast_mul, Complex.exp_log hne]

end LogPowerEquiv

section TruncatedBridge

variable {d : ℕ}

private lemma tendsto_smallJump_cubic_integral
    {μs : ℕ → Measure (Euc d)} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0)
    (hvague : TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_n : ∀ n, ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂((m n : ℝ≥0∞) • μs n) ≤ M)
    (hM_ν : ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂c.levyMeasure ≤ M) (u : Euc d) :
    Tendsto (fun n ↦ ∫ x in {x | ‖x‖ < h}, cubicKer u x ∂((m n : ℝ≥0∞) • μs n)) atTop
      (𝓝 (∫ x in {x | ‖x‖ < h}, cubicKer u x ∂c.levyMeasure)) := by
  let νs : ℕ → Measure (Euc d) := fun n ↦ (m n : ℝ≥0∞) • μs n
  let _ : ∀ n, IsFiniteMeasure (νs n) := fun n ↦ ⟨by simp [νs]⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_mem, hδ_null⟩ := c.isLevyMeasure.exists_norm_sphere_eq_zero
    (lt_min (by positivity : 0 < h / 2) (by positivity : 0 < ε / (4 * ((‖u‖ ^ 3 / 6 + 1) * M))))
  have hδ_lt_h : δ < h := hδ_mem.2.trans_le ((min_le_left _ _).trans (by linarith))
  let A : Set (Euc d) := {x | δ ≤ ‖x‖ ∧ ‖x‖ < h}
  have hAm : MeasurableSet A := (meas_norm_ge δ).inter (meas_norm_lt h)
  have hA_tend : Tendsto (fun n ↦ ∫ x in A, cubicKer u x ∂(νs n)) atTop
      (𝓝 (∫ x in A, cubicKer u x ∂c.levyMeasure)) := by
    have ht := hvague.tendsto_setIntegral_complex c.isLevyMeasure hδ_mem.1 hAm (fun _ hx ↦ hx.1)
      (measure_mono_null (frontier_norm_Ico_subset δ h) (measure_union_null hδ_null hcont))
      (radialProjCubic_bcf h hh u)
    rw [← setIntegral_congr_fun hAm fun _ hx ↦ radialProjCubic_bcf_eq_of_norm_le hh u hx.2.le]
    exact ht.congr fun n ↦
      setIntegral_congr_fun hAm fun _ hx ↦ radialProjCubic_bcf_eq_of_norm_le hh u hx.2.le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA_tend (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hu : {x : Euc d | ‖x‖ < h} = {x | ‖x‖ < δ} ∪ A := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, A]
    exact ⟨fun hlt ↦ (lt_or_ge ‖x‖ δ).elim Or.inl fun hge ↦ Or.inr ⟨hge, hlt⟩,
      fun h' ↦ h'.elim (fun h1 ↦ h1.trans hδ_lt_h) And.right⟩
  have hdisj : Disjoint {x : Euc d | ‖x‖ < δ} A :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1 h2.1
  have hcub_c : Continuous (cubicKer u) := by
    change Continuous fun x : Euc d ↦
      Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, x⟫ : ℂ) +
        ((⟪u, x⟫ ^ 2 / 2 : ℝ) : ℂ); fun_prop
  have hsm_bd : ∀ ρ : Measure (Euc d),
      IntegrableOn (fun x : Euc d ↦ ‖x‖ ^ 2) {x | ‖x‖ < h} ρ →
      ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂ρ ≤ M →
      ∫ x in {x | ‖x‖ < h}, cubicKer u x ∂ρ =
        (∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂ρ) + ∫ x in A, cubicKer u x ∂ρ ∧
      ‖∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂ρ‖ ≤ ε / 4 := fun ρ hρ_sq hρ_M ↦ by
    have hint : IntegrableOn (cubicKer u) {x | ‖x‖ < h} ρ :=
      (hρ_sq.const_mul (‖u‖ ^ 2)).mono' hcub_c.aestronglyMeasurable
        (ae_of_all _ (norm_cubicKer_le_sq u))
    have hsub_δ : {x : Euc d | ‖x‖ < δ} ⊆ {x | ‖x‖ < h} := fun _ hx ↦ hx.trans hδ_lt_h
    refine ⟨hu ▸ setIntegral_union hdisj hAm (hint.mono_set (hu ▸ Set.subset_union_left))
      (hint.mono_set (hu ▸ Set.subset_union_right)), ?_⟩
    have h1 : ‖∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂ρ‖ ≤
        (‖u‖ ^ 3 / 6 * δ) * ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂ρ := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hint.mono_set hsub_δ).norm ((hρ_sq.mono_set hsub_δ).const_mul _) (meas_norm_lt δ)
        fun x hx ↦ (norm_cubicKer_le_cube u x).trans (by
          have hx' : ‖x‖ ≤ δ := (Set.mem_ofPred_eq.mp hx).le
          calc ‖u‖ ^ 3 / 6 * ‖x‖ ^ 3 = ‖u‖ ^ 3 / 6 * ‖x‖ * ‖x‖ ^ 2 := by ring
            _ ≤ (‖u‖ ^ 3 / 6 * δ) * ‖x‖ ^ 2 := by gcongr)).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hρ_sq (ae_of_all _ fun _ ↦
        sq_nonneg _) (.of_forall hsub_δ)) (mul_nonneg (by positivity) hδ_mem.1.le)
    calc ‖∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂ρ‖ ≤
          (‖u‖ ^ 3 / 6 + 1) * (ε / (4 * ((‖u‖ ^ 3 / 6 + 1) * M))) * M :=
        h1.trans (mul_le_mul (mul_le_mul (by linarith)
          (hδ_mem.2.le.trans (min_le_right _ _)) hδ_mem.1.le (by positivity))
          hρ_M (setIntegral_nonneg (meas_norm_lt h) fun _ _ ↦ sq_nonneg _) (by positivity))
      _ = ε / 4 := by field_simp [(by positivity : (‖u‖ ^ 3 / 6 + 1) ≠ 0), hM_pos.ne']
  obtain ⟨hp_n, h_n_bd⟩ :=
    hsm_bd (νs n) (integrableOn_ball_of_continuous (continuous_norm.pow 2) h) (hM_n n)
  obtain ⟨hp_ν, h_ν_bd⟩ :=
    hsm_bd c.levyMeasure (integrableOn_levy_norm_sq_ball c.isLevyMeasure h) hM_ν
  have hA_dist : ‖(∫ x in A, cubicKer u x ∂(νs n)) - (∫ x in A, cubicKer u x ∂c.levyMeasure)‖ <
      ε / 2 := by simpa [dist_eq_norm] using hN n hn
  rw [dist_eq_norm, hp_n, hp_ν]
  have htri := norm_add_le ((∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂(νs n)) -
      ∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂c.levyMeasure)
    ((∫ x in A, cubicKer u x ∂(νs n)) - ∫ x in A, cubicKer u x ∂c.levyMeasure)
  have hsub := norm_sub_le (∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂(νs n))
    (∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂c.levyMeasure)
  rw [show (∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂(νs n)) + (∫ x in A, cubicKer u x ∂(νs n)) -
      ((∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂c.levyMeasure) +
        (∫ x in A, cubicKer u x ∂c.levyMeasure)) =
      ((∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂(νs n)) -
        ∫ x in {x | ‖x‖ < δ}, cubicKer u x ∂c.levyMeasure) +
      ((∫ x in A, cubicKer u x ∂(νs n)) - ∫ x in A, cubicKer u x ∂c.levyMeasure) by ring]
  linarith

private lemma tendsto_bigJump_integral
    {μs : ℕ → Measure (Euc d)} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0)
    (hvague : TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure) (u : Euc d) :
    Tendsto (fun n ↦ ∫ x in {x | h ≤ ‖x‖},
      (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂((m n : ℝ≥0∞) • μs n)) atTop
      (𝓝 (∫ x in {x | h ≤ ‖x‖},
        (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1) ∂c.levyMeasure)) := by
  let _ : ∀ n, IsFiniteMeasure ((m n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  exact hvague.tendsto_setIntegral_complex c.isLevyMeasure hh
    (meas_norm_ge h) (fun _ hx ↦ hx) (measure_mono_null (frontier_norm_ge_subset h) hcont)
    (cexpInnerSubOne_bcf u)

/-- Sufficient criterion for `m n * (charFun (μs n) u - 1) → infDivExponent c u` from vague
convergence away from zero and convergence of truncated covariances and drifts. -/
theorem tendsto_mul_charFun_sub_one_of_truncated
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0)
    (hvague : TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure)
    (hcov : Tendsto (fun n ↦ (m n : ℝ) • truncatedCov (μs n) h) atTop (𝓝 (modifiedCov c h)))
    (hdrift : Tendsto (fun n ↦ (m n : ℝ) • truncatedDrift (μs n) h) atTop
      (𝓝 (modifiedDrift c h))) (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ (m n : ℂ) * (charFun (μs n) u - 1)) atTop (𝓝 (infDivExponent c u)) := by
  let νs : ℕ → Measure (Euc d) := fun n ↦ (m n : ℝ≥0∞) • μs n
  have htr_n : ∀ n, ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂(νs n) =
      ∑ i : Fin d, ((m n : ℝ) • truncatedCov (μs n) h) i i := fun n ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, truncatedCov, Matrix.of_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ ((integrableOn_ball_of_continuous
      (by fun_prop : Continuous fun x : Euc d ↦ x i * x i) h).const_mul (m n : ℝ)),
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
      ← integral_const_mul]
    exact setIntegral_congr_fun (meas_norm_lt h) fun x _ ↦ by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; simp [Real.norm_eq_abs, sq]
  have htr_tend : Tendsto (fun n ↦ ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂(νs n)) atTop
      (𝓝 (∑ i : Fin d, modifiedCov c h i i)) := by
    simp_rw [htr_n]; exact tendsto_finsetSum _ fun i _ ↦
      (by fun_prop : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i i).tendsto _ |>.comp hcov
  obtain ⟨M₀, hM₀⟩ := htr_tend.bddAbove_range
  let M : ℝ := max 1 (M₀ + ∑ i : Fin d, modifiedCov c h i i)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_n : ∀ n, ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂(νs n) ≤ M := fun n ↦
    (hM₀ ⟨n, rfl⟩).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      (modifiedCov_posSemidef c h).diag_nonneg) |>.trans (le_max_right _ _))
  have hM_ν : ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂c.levyMeasure ≤ M := by
    have heq_sq : ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂c.levyMeasure =
        ∑ i : Fin d, ∫ x in {x | ‖x‖ < h}, x i * x i ∂c.levyMeasure := by
      have hint_i : ∀ i : Fin d,
          IntegrableOn (fun x : Euc d ↦ x i * x i) {x | ‖x‖ < h} c.levyMeasure := fun i ↦
        (integrableOn_levy_norm_sq_ball c.isLevyMeasure h).mono' (by fun_prop)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) 2)
      rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
      exact setIntegral_congr_fun (meas_norm_lt h) fun x _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
    have h0_le : 0 ≤ M₀ :=
      (hM₀ ⟨0, rfl⟩).trans' (setIntegral_nonneg (meas_norm_lt h) fun _ _ ↦ sq_nonneg _)
    have hcov_nn : 0 ≤ ∑ i : Fin d, c.cov i i :=
      Finset.sum_nonneg fun i _ ↦ c.cov_posSemidef.diag_nonneg
    have hsum_mod : ∑ i : Fin d, modifiedCov c h i i =
        (∑ i : Fin d, c.cov i i) + ∑ i : Fin d, ∫ x in {x | ‖x‖ < h}, x i * x i ∂c.levyMeasure :=
      by simp only [modifiedCov_def, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib]
    linarith [le_max_right (1 : ℝ) (M₀ + ∑ i : Fin d, modifiedCov c h i i)]
  have h1 : Tendsto (fun n ↦ Complex.I * (⟪u, (m n : ℝ) • truncatedDrift (μs n) h⟫ : ℂ)) atTop
      (𝓝 (Complex.I * (⟪u, modifiedDrift c h⟫ : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).const_mul
      Complex.I |>.tendsto _ |>.comp hdrift
  have h2 : Tendsto (fun n ↦ (1 / 2 : ℂ) *
        ((u.ofLp ⬝ᵥ ((m n : ℝ) • truncatedCov (μs n) h).mulVec u.ofLp : ℝ) : ℂ)) atTop
      (𝓝 ((1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ (modifiedCov c h).mulVec u.ofLp : ℝ) : ℂ))) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (by
      simp only [dotProduct, Matrix.mulVec]; fun_prop :
        Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ u.ofLp ⬝ᵥ A.mulVec u.ofLp))).tendsto _
      ).comp hcov
  simp_rw [smul_charFun_sub_one_eq_truncated _ h u, infDivExponent_eq_truncated_cubic c hh u]
  exact ((h1.sub h2).add
    (tendsto_smallJump_cubic_integral c hh hcont hvague hM_pos hM_n hM_ν u)).add
    (tendsto_bigJump_integral c hh hcont hvague u)

/-- Isolates convergence of the linear-drift and quadratic-covariance terms from characteristic
function power convergence, given vague convergence away from zero and a uniform truncated second
moment bound. -/
theorem tendsto_linearQuad_of_truncated_charFun_pow
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0)
    (hchar : ∀ v, Tendsto (fun n ↦ (charFun (μs n) v) ^ (m n)) atTop
      (𝓝 (Complex.exp (infDivExponent c v))))
    (hvague : TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_n : ∀ n, ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂((m n : ℝ≥0∞) • μs n) ≤ M)
    (hM_ν : ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂c.levyMeasure ≤ M)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ Complex.I * (⟪u, (m n : ℝ) • truncatedDrift (μs n) h⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ ((m n : ℝ) • truncatedCov (μs n) h).mulVec u.ofLp : ℝ) : ℂ))
      atTop
      (𝓝 (Complex.I * (⟪u, modifiedDrift c h⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ (modifiedCov c h).mulVec u.ofLp : ℝ) : ℂ))) := by
  have hsm : Tendsto (fun n ↦ (m n : ℂ) * (charFun (μs n) u - 1)) atTop
      (𝓝 (infDivExponent c u)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := tendsto_uniform_mul_sub_one_of_tendsto_charFun_pow hm c hchar
      (R := ‖u‖) hε
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm]; exact hN n hn u (by rw [Metric.mem_closedBall, dist_zero_right])⟩
  have hsub := ((hsm.sub (tendsto_smallJump_cubic_integral c hh hcont hvague hM_pos hM_n hM_ν u)
    ).sub (tendsto_bigJump_integral c hh hcont hvague u))
  refine hsub.congr' (.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · rw [smul_charFun_sub_one_eq_truncated (m n) h u]; ring
  · rw [infDivExponent_eq_truncated_cubic c hh u]; ring_nf

end TruncatedBridge

end ProbabilityTheory
