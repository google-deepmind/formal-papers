module

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Off-Diagonal Quadratic Forms and Squared Sub-Gaussian MGF Bounds

Foundational definitions and one-dimensional squared-variable sub-gamma MGF bounds for the
Hanson–Wright inequality:

1. **Matrix off-diagonal part and quadratic-form API**: `Matrix.offDiagPart`, Frobenius splitting
   `Matrix.sum_diag_sq_add_sum_offDiagPart_sq`, diagonal operator-norm bound
   `Matrix.abs_diag_le_l2_opNorm`, `ProbabilityTheory.quadForm`, diagonal/off-diagonal splitting
   `ProbabilityTheory.quadForm_eq_diag_add_offDiag`, and expectation
   `ProbabilityTheory.integral_quadForm_eq_sum_diag`.
2. **Squared sub-Gaussian and $\chi^2_1$ MGF bounds**: Hubbard–Stratonovich
   `(256 * K ^ 2, 4 * K)` two-sided sub-gamma MGF bound for `X ^ 2 - ∫ X ^ 2`, exact `(2, 2)`
   $\chi^2_1$ bound, and standard Gaussian / Rademacher `1`-sub-Gaussian bridges.

## Main declarations

* `Matrix.offDiagPart`, `Matrix.offDiagPart_def`, `Matrix.offDiagPart_apply_diag`,
  `Matrix.offDiagPart_apply_of_ne`, `Matrix.offDiagPart_offDiagPart`, `Matrix.trace_offDiagPart`,
  `Matrix.sum_diag_sq_add_sum_offDiagPart_sq`, `Matrix.sum_sq_offDiagPart_le`,
  `Matrix.abs_diag_le_l2_opNorm`.
* `ProbabilityTheory.quadForm`, `ProbabilityTheory.quadForm_def`, `ProbabilityTheory.quadForm_zero`,
  `ProbabilityTheory.quadForm_eq_diag_add_offDiag`,
  `ProbabilityTheory.integral_quadForm_eq_sum_diag`.
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal`,
  `ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_rademacherMeasure`.

## References

* Cong Ma, Reese Pathak, Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based
  nonparametric regression*, arXiv:2205.02986 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Matrix off-diagonal part and quadratic-form API -/

namespace Matrix

variable {n : Type*}

/-- The off-diagonal part of a square real matrix, obtained by zeroing the diagonal entries. -/
def offDiagPart [DecidableEq n] (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else A i j

/-- Definitional unfolding of `Matrix.offDiagPart`. -/
lemma offDiagPart_def [DecidableEq n] (A : Matrix n n ℝ) :
    A.offDiagPart = Matrix.of fun i j ↦ if i = j then 0 else A i j := by rfl

/-- Every diagonal entry of `A.offDiagPart` is `0`. -/
@[simp, grind =] lemma offDiagPart_apply_diag [DecidableEq n] (A : Matrix n n ℝ) (i : n) :
    A.offDiagPart i i = 0 := by simp [offDiagPart_def]

/-- Every off-diagonal entry (`i ≠ j`) of `A.offDiagPart` agrees with `A i j`. -/
@[simp, grind =] lemma offDiagPart_apply_of_ne [DecidableEq n] (A : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : A.offDiagPart i j = A i j := by simp [offDiagPart_def, hij]

/-- Taking the off-diagonal part of a square real matrix is idempotent. -/
@[simp] lemma offDiagPart_offDiagPart [DecidableEq n] (A : Matrix n n ℝ) :
    A.offDiagPart.offDiagPart = A.offDiagPart := by ext i j; by_cases hij : i = j <;> simp [hij]

/-- The trace of `A.offDiagPart` vanishes. -/
@[simp] lemma trace_offDiagPart [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A.offDiagPart.trace = 0 := by simp [Matrix.trace, Matrix.diag]

/-- Splitting the squared Frobenius sum of `A` into diagonal and off-diagonal parts. -/
theorem sum_diag_sq_add_sum_offDiagPart_sq [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (∑ i : n, A i i ^ 2) + ∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2 =
      ∑ i : n, ∑ j : n, A i j ^ 2 := by
  rw [show (∑ i : n, A i i ^ 2) = ∑ i : n, ∑ j : n, if i = j then A i j ^ 2 else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij]

/-- The squared Frobenius sum of `A.offDiagPart` is at most that of `A`. -/
theorem sum_sq_offDiagPart_le [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2 ≤ ∑ i : n, ∑ j : n, A i j ^ 2 := by
  linarith [sum_diag_sq_add_sum_offDiagPart_sq A,
    show 0 ≤ ∑ i : n, A i i ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

/-- Every diagonal entry `A i i` is bounded in absolute value by the Euclidean operator norm. -/
theorem abs_diag_le_l2_opNorm [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i : n) :
    |A i i| ≤ ‖A‖ := by
  set e : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e, Pi.single_apply]
  calc |A i i| = |(A *ᵥ WithLp.ofLp e) i| := by simp [e]
    _ ≤ ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp e)‖ := le_of_sq_le_sq (by
        rw [sq_abs, PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
    _ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
    _ = ‖A‖ := by rw [he, mul_one]

end Matrix

namespace ProbabilityTheory

variable {Ω n : Type*}

private lemma ofReal_integral_exp [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) P)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) P ∧ ∫ ω, Real.exp (f ω) ∂P ≤ C := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp hint ▸ hle)⟩

/-- The quadratic form `ω ↦ ∑ i, ∑ j, A i j * X i ω * X j ω` of a matrix `A` on `X : n → Ω → ℝ`. -/
def quadForm [Fintype n] (A : Matrix n n ℝ) (X : n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : n, ∑ j : n, A i j * X i ω * X j ω

/-- Definitional unfolding of `quadForm`. -/
lemma quadForm_def [Fintype n] (A : Matrix n n ℝ) (X : n → Ω → ℝ) (ω : Ω) :
    quadForm A X ω = ∑ i : n, ∑ j : n, A i j * X i ω * X j ω := by rfl

/-- The quadratic form of the zero matrix vanishes identically. -/
@[simp, grind =] lemma quadForm_zero [Fintype n] (X : n → Ω → ℝ) (ω : Ω) :
    quadForm (0 : Matrix n n ℝ) X ω = 0 := by simp [quadForm_def]

/-- Decomposition of a quadratic form into its diagonal sum and its off-diagonal quadratic form. -/
theorem quadForm_eq_diag_add_offDiag [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X : n → Ω → ℝ) (ω : Ω) :
    quadForm A X ω = (∑ i : n, A i i * X i ω ^ 2) + quadForm A.offDiagPart X ω := by
  rw [quadForm_def, quadForm_def,
    show (∑ i : n, A i i * X i ω ^ 2) =
      ∑ i : n, ∑ j : n, if i = j then A i j * X i ω * X j ω else 0 by simp [sq, mul_assoc],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij]

/-- **Expectation of a quadratic form**: for mutually independent centered `L²` coordinates,
`∫ ω, quadForm A X ω ∂P = ∑ i, A i i * ∫ ω, X i ω ^ 2 ∂P`. -/
theorem integral_quadForm_eq_sum_diag [Fintype n] [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix n n ℝ) {X : n → Ω → ℝ} (hindep : iIndepFun X P)
    (hint : ∀ i, Integrable (X i) P) (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, quadForm A X ω ∂P = ∑ i : n, A i i * ∫ ω, X i ω ^ 2 ∂P := by
  classical
  have hterm (i j : n) : Integrable (fun ω ↦ A i j * X i ω * X j ω) P := by
    by_cases hij : i = j
    · subst hij; simpa [mul_assoc, sq] using (hsq i).const_mul (A i i)
    · simpa [mul_assoc] using
        (IndepFun.integrable_mul (hindep.indepFun hij) (hint i) (hint j)).const_mul (A i j)
  simp_rw [quadForm_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j,
    Finset.sum_eq_single i (fun j _ hij ↦ by
      rw [show (fun ω ↦ A i j * X i ω * X j ω) = fun ω ↦ A i j * (X i ω * X j ω) by
          funext ω; ring, integral_const_mul,
        IndepFun.integral_fun_mul_eq_mul_integral (hindep.indepFun hij.symm)
          (hint i).aestronglyMeasurable (hint j).aestronglyMeasurable, hmean i, zero_mul, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    show (fun ω ↦ A i i * X i ω * X i ω) = fun ω ↦ A i i * X i ω ^ 2 by funext ω; ring,
    integral_const_mul]

/-! ### 2. Squared sub-Gaussian and $\chi^2_1$ sub-gamma moment-generating functions -/

section SubGaussianSquare

private lemma exp_le_one_add_add_sq_div_two_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp u - (1 + u)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr (hs u)
  suffices Real.exp u - (1 + u) ≤ u ^ 2 / 2 * Real.exp |u| by linarith
  rw [← ht.tsum_eq, ← ((hs |u|).mul_left (u ^ 2 / 2)).tsum_eq]
  refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_) ((hs |u|).mul_left _).summable
  have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.factorial_succ, mul_assoc] using
      Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial), pow_add, sq_abs,
    mul_comm, show u ^ 2 / 2 * (|u| ^ k / (k.factorial : ℝ)) =
      u ^ 2 * |u| ^ k / (2 * (k.factorial : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_and_integral_exp_mul_sq [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ≥0}
    (hX : HasSubgaussianMGF X K P) {s : ℝ} (hs : 0 ≤ s) (hKs : 2 * (K : ℝ) * s < 1) :
    Integrable (fun ω ↦ Real.exp (s * X ω ^ 2)) P ∧
      ∫ ω, Real.exp (s * X ω ^ 2) ∂P ≤ (1 - 2 * (K : ℝ) * s) ^ (-1 / 2 : ℝ) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp (s * X ω ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * X ω)) ∂γ := by
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (√(2 * s) * X ω)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * s)] at hmgf
    rw [show s * X ω ^ 2 = 2 * s * X ω ^ 2 / 2 by ring, ← hmgf, mgf,
      ofReal_integral_exp (integrable_exp_mul_gaussianReal _)]
    exact lintegral_congr fun _ ↦ by congr 2; ring
  refine integrable_and_integral_exp_of_lintegral_le (Real.rpow_nonneg (by linarith) _)
    ((hX.aemeasurable.pow_const 2).const_mul s).exp ?_
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂P
      = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * X ω)) ∂P ∂γ :=
        (lintegral_congr hlin).trans (lintegral_lintegral_swap
          (((measurable_const.mul measurable_snd).aemeasurable.mul
            (hX.aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).exp).ennreal_ofReal)
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (((K : ℝ) * s) * g ^ 2)) ∂γ := lintegral_mono fun g ↦ by
        rw [← ofReal_integral_exp (hX.integrable_exp_mul (√(2 * s) * g))]
        refine ENNReal.ofReal_le_ofReal ((hX.mgf_le (√(2 * s) * g)).trans_eq ?_)
        congr 1; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]; ring
    _ = ENNReal.ofReal ((1 - 2 * (K : ℝ) * s) ^ (-1 / 2 : ℝ)) := by
        have hint_g : Integrable (fun g : ℝ ↦ Real.exp (1 * ((K : ℝ) * s * g ^ 2))) γ :=
          (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
            ((K : ℝ) * s) 1).mpr (by linarith)
        rw [← ofReal_integral_exp (by simpa [one_mul] using hint_g)]
        congr 1; simpa [mgf, one_mul, mul_assoc] using
          TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (K : ℝ) * s) (t := 1) (by linarith)

/-- **Sub-gamma MGF bound for the centered square of a sub-Gaussian variable**: `X ^ 2 - ∫ X ^ 2`
satisfies `HasTwoSidedSubGammaMGF` with parameters `(256 * K ^ 2, 4 * K)`. -/
theorem hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    {X : Ω → ℝ} {K : ℝ≥0} (hX : HasSubgaussianMGF X K P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P) (256 * K ^ 2) (4 * K) P := by
  rcases eq_or_ne K 0 with rfl | hK0
  · have hsq0 : (fun ω ↦ X ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hX.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun _ hω ↦ by simp [hω]
    simpa [integral_congr_ae hsq0] using HasTwoSidedSubGammaMGF.fun_zero.congr
      (hsq0.symm.mono fun _ hω ↦ by dsimp at hω ⊢; linarith)
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
  set μ₂ : ℝ := ∫ ω', X ω' ^ 2 ∂P; set r : ℝ := (8 * (K : ℝ))⁻¹
  have hsq_int : Integrable (fun ω ↦ X ω ^ 2) P := (hX.memLp 2).integrable_sq
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hint_t {t : ℝ} (hct : ((4 * K : ℝ≥0) : ℝ) * |t| < 1) :
      Integrable (fun ω ↦ Real.exp (t * X ω ^ 2)) P :=
    Integrable.mono' (integrable_and_integral_exp_mul_sq hX (s := |t|) (abs_nonneg t)
        (by push_cast at hct; linarith)).1
      (((hX.aemeasurable.pow_const 2).const_mul t).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                             exact Real.exp_le_exp.mpr
                               (mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _)))
  refine ⟨fun t hct ↦ by simpa only [mul_sub, Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg] using
      (hint_t hct).const_mul (Real.exp (-(t * μ₂))), fun t hct ↦ ?_⟩
  have h4Kt : 4 * (K : ℝ) * |t| < 1 := by push_cast at hct; linarith
  have htr_eq : 2 * (K : ℝ) * (|t| + r) = 2 * (K : ℝ) * |t| + 1 / 4 := by
    dsimp [r]; field_simp; ring
  have htr := integrable_and_integral_exp_mul_sq hX (s := |t| + r) (by positivity) (by linarith)
  have htr_le2 : ∫ ω, Real.exp ((|t| + r) * X ω ^ 2) ∂P ≤ 2 := by
    refine htr.2.trans ?_; set u : ℝ := 1 - 2 * (K : ℝ) * (|t| + r)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by dsimp [u]; linarith),
      ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr (by dsimp [u]; linarith))]
    have hu : (1 / 2 : ℝ) ≤ √u := (Real.le_sqrt (by norm_num) (by dsimp [u]; linarith)).mpr
      (by dsimp [u]; linarith)
    linarith
  have hpt (ω : Ω) : Real.exp (t * X ω ^ 2) ≤
      1 + t * X ω ^ 2 + 64 * (K : ℝ) ^ 2 * t ^ 2 * Real.exp ((|t| + r) * X ω ^ 2) := by
    have h4 : X ω ^ 4 ≤ 128 * (K : ℝ) ^ 2 * Real.exp (r * X ω ^ 2) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ r * X ω ^ 2 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        zero_add] at h
      have h2 : (r * X ω ^ 2) ^ 2 / 2 ≤ Real.exp (r * X ω ^ 2) := by
        linarith [show 0 ≤ r * X ω ^ 2 by positivity]
      rwa [show (r * X ω ^ 2) ^ 2 / 2 = X ω ^ 4 / (128 * (K : ℝ) ^ 2) by
        dsimp [r]; field_simp; ring, div_le_iff₀ (by positivity), mul_comm] at h2
    have h1 := exp_le_one_add_add_sq_div_two_mul_exp_abs (t * X ω ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (X ω))] at h1; rw [add_mul, Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h4
      (show 0 ≤ t ^ 2 / 2 * Real.exp (|t| * X ω ^ 2) by positivity)]
  have hI : ∫ ω, Real.exp (t * X ω ^ 2) ∂P ≤ Real.exp (t * μ₂ + 128 * (K : ℝ) ^ 2 * t ^ 2) := by
    have h12 : Integrable (fun ω ↦ 1 + t * X ω ^ 2) P :=
      (integrable_const (1 : ℝ)).add (hsq_int.const_mul t)
    have hmono := integral_mono (hint_t hct) (h12.add (htr.1.const_mul _)) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add h12 (htr.1.const_mul _), integral_add (integrable_const (1 : ℝ))
      (hsq_int.const_mul t), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul] at hmono
    linarith [Real.add_one_le_exp (t * μ₂ + 128 * (K : ℝ) ^ 2 * t ^ 2),
      show 64 * (K : ℝ) ^ 2 * t ^ 2 * ∫ ω, Real.exp ((|t| + r) * X ω ^ 2) ∂P ≤
        128 * (K : ℝ) ^ 2 * t ^ 2 by nlinarith [show 0 ≤ 64 * (K : ℝ) ^ 2 * t ^ 2 by positivity]]
  rw [show mgf (fun ω ↦ X ω ^ 2 - μ₂) P t = Real.exp (-(t * μ₂)) * ∫ ω, Real.exp (t * X ω ^ 2) ∂P
    by rw [mgf, ← integral_const_mul]
       exact integral_congr_ae (.of_forall fun ω ↦ by dsimp; rw [← Real.exp_add]; congr 1; ring)]
  refine (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast
  rw [show -(t * μ₂) + (t * μ₂ + 128 * (K : ℝ) ^ 2 * t ^ 2) = 128 * (K : ℝ) ^ 2 * t ^ 2 by ring,
    show (256 : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / (2 * (1 - 4 * (K : ℝ) * |t|)) =
      128 * (K : ℝ) ^ 2 * t ^ 2 / (1 - 4 * (K : ℝ) * |t|) by field_simp; ring]
  exact (le_div_iff₀ (by linarith)).mpr
    (mul_le_of_le_one_right (by positivity) (by nlinarith [abs_nonneg t]))

/-- Exact $\chi^2_1$ two-sided sub-gamma MGF bound with parameters `(2, 2)`. -/
theorem hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) : HasTwoSidedSubGammaMGF (fun ω ↦ Z ω ^ 2 - 1) 2 2 P := by
  have hsq : HasLaw (fun ω ↦ Z ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    simpa [Function.comp_def] using
      (HasLaw.mk (by fun_prop) TauCeti.Probability.gaussianReal_map_sq).comp hZ
  exact (show HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - 1) 2 2 (P.map (fun ω ↦ Z ω ^ 2)) by
    rw [hsq.map_eq]; simpa using hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1).of_map
    hsq.aemeasurable

/-- A standard Gaussian variable `HasLaw Z (gaussianReal 0 1) P` is `1`-sub-Gaussian. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) : HasSubgaussianMGF Z 1 P := by
  refine (HasSubgaussianMGF.id_map_iff hZ.aemeasurable).mp ?_; rw [hZ.map_eq]
  exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

/-- A Rademacher variable `HasLaw ε TauCeti.Probability.rademacherMeasure P` is `1`-sub-Gaussian. -/
theorem hasSubgaussianMGF_of_hasLaw_rademacherMeasure {ε : Ω → ℝ}
    (hε : HasLaw ε TauCeti.Probability.rademacherMeasure P) : HasSubgaussianMGF ε 1 P := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, ε ω ∈ Set.Icc (-1 : ℝ) 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hε.map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hε.aemeasurable hae
    (by rw [hε.integral_eq, TauCeti.Probability.integral_id_rademacherMeasure])
  rwa [show ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 by ext; push_cast; norm_num] at hsub

end SubGaussianSquare

end ProbabilityTheory
