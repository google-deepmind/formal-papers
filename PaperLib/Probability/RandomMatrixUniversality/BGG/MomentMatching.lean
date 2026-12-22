module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BulkRigidity
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# GOE Product Representation and Exact Three-Moment OU Matching Ensembles

Provides the entrywise measure-theoretic bridge between truncated generalized Wigner matrices,
their Ornstein--Uhlenbeck-regularized moment-matched counterparts `H_t`, and `GOE(N)`:

1. **GOE upper-triangular product law**: `goeEntryMeasure N` on
   `{ij : Fin N × Fin N // ij.1 ≤ ij.2}`
   and exact pushforward expectation identity `integral_gaussianEnsemble_one_eq_pi` matching
   `gaussianEnsemble 1 N` under `gaussianMatrixMeasure N` to `symMatrixOfUpper` under
   `Measure.pi (goeEntryMeasure N)`.
2. **Parametric discrete base measures**: `threePointMeasure` (realizing any valid `(0, u, s, q)`
   moments with `q > u² + s² / u` on a compact support `[-2 √(q / u), 2 √(q / u)]`) and
   `twoPointSymMeasure` (realizing `(0, a²)` on `{-a, a}`).
3. **Ornstein--Uhlenbeck convolution**: `ouConvMeasure a v μ₀` representing `a Z + G` (`Z ~ μ₀`,
   `G ~ N(0, v)`), with exact moments `1, 2, 3, 4`, fifth-moment bounds, and sub-Gaussian MGF
   preservation.
4. **Uniformly matched OU ensemble**: `exists_ou_matched_ensemble` constructs a bounded base
   ensemble `H_0` whose OU flow `H_t = e^{-t/2} H_0 + √(1 - e^{-t}) W_GOE` is uniformly
   sub-Gaussian and asymptotically Wigner for all `t ∈ [0, t₀]`, while at `t = t₀` matching the
   first three off-diagonal moments exactly and the fourth off-diagonal (and second diagonal)
   moments within `O(t₀ / N²)` (and `O(t₀ / N)`).
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### GOE upper-triangular product measure -/

/-- Upper-triangular Gaussian entry law of `GOE(N)`: variance `2 / N` on the diagonal and `1 / N`
above the diagonal. -/
def goeEntryMeasure (N : ℕ) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : Measure ℝ :=
  if p.val.1 = p.val.2 then gaussianReal 0 (Real.toNNReal (2 / (N : ℝ)))
  else gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.goeEntryMeasure`. -/
theorem goeEntryMeasure_def (N : ℕ) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    goeEntryMeasure N p =
      if p.val.1 = p.val.2 then gaussianReal 0 (Real.toNNReal (2 / (N : ℝ)))
      else gaussianReal 0 (Real.toNNReal (1 / (N : ℝ))) := (rfl)

/-- Every marginal of `goeEntryMeasure N` is a probability measure. -/
instance isProbabilityMeasure_goeEntryMeasure (N : ℕ)
    (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : IsProbabilityMeasure (goeEntryMeasure N p) := by
  rw [goeEntryMeasure_def]; split_ifs <;> infer_instance

/-- Every real centered Gaussian `gaussianReal 0 v` has sub-Gaussian MGF with parameter `v`. -/
theorem hasSubgaussianMGF_id_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := by
    simpa [id] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  mgf_le t := by
    rw [mgf_id_gaussianReal]; simp

/-- Every `goeEntryMeasure N p` has sub-Gaussian MGF with parameter `2 / N`. -/
theorem hasSubgaussianMGF_goeEntryMeasure (N : ℕ) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    HasSubgaussianMGF id (Real.toNNReal (2 / (N : ℝ))) (goeEntryMeasure N p) := by
  rw [goeEntryMeasure_def]; split_ifs
  · exact hasSubgaussianMGF_id_gaussianReal_zero _
  · have h := hasSubgaussianMGF_id_gaussianReal_zero (Real.toNNReal (1 / (N : ℝ)))
    refine ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have hle : (1 / (N : ℝ)) ≤ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith

/-- Mean of every `goeEntryMeasure N` coordinate vanishes. -/
@[simp] theorem integral_goeEntryMeasure (N : ℕ) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    ∫ x, x ∂(goeEntryMeasure N p) = 0 := by
  rw [goeEntryMeasure_def]; split_ifs <;> exact integral_id_gaussianReal

/-- Second moment of `goeEntryMeasure N p` equals `2 / N` on the diagonal and `1 / N` off it. -/
theorem integral_sq_goeEntryMeasure (N : ℕ) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    ∫ x, x ^ 2 ∂(goeEntryMeasure N p) = if p.val.1 = p.val.2 then 2 / (N : ℝ) else 1 / (N : ℝ) := by
  rw [goeEntryMeasure_def]
  split_ifs <;> rw [integral_sq_gaussianReal, Real.coe_toNNReal _ (by positivity)] <;> simp

private lemma map_realUpperCoord_gaussianEnsemble_one_eq_pi {N : ℕ} (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g ↦ realUpperCoord (gaussianEnsemble 1 N g)) =
      Measure.pi (goeEntryMeasure N) := by
  have hW := isAsymptoticWignerMatrix_gaussianEnsemble_one N hN
  rw [map_realUpperCoord_eq_pi hW]
  refine congr_arg Measure.pi (funext fun p ↦ ?_)
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hlaw : HasLaw (fun g : Fin N × Fin N → ℝ ↦ g (i, j)) (gaussianReal 0 1)
      (gaussianMatrixMeasure N) := hasLaw_eval_gaussianMatrixMeasure N (i, j)
  rw [goeEntryMeasure_def]
  dsimp only
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN2 : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  by_cases heq : i = j
  · subst heq
    have hcoord : (fun g : Fin N × Fin N → ℝ ↦ (gaussianEnsemble 1 N g i i).re) =
        fun g ↦ (Real.sqrt 2 / Real.sqrt N) * g (i, i) := by
      ext g
      rw [gaussianEnsemble_apply_self_of_eq_one g rfl i]
      simp only [Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, div_eq_mul_inv]
      ring
    simp only [↓reduceIte, hcoord]
    have hscaled := gaussianReal_const_mul hlaw (Real.sqrt 2 / Real.sqrt N)
    rw [hscaled.map_eq]
    congr 1
    · ring
    · ext
      simp only [mul_one, NNReal.coe_mk]
      rw [Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt zero_le_two, hsqN2]
  · have hlt : i < j := lt_of_le_of_ne hij heq
    have hcoord : (fun g : Fin N × Fin N → ℝ ↦ (gaussianEnsemble 1 N g i j).re) =
        fun g ↦ (Real.sqrt N)⁻¹ * g (i, j) := by
      ext g
      rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl hlt]
      simp only [Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    simp only [heq, ↓reduceIte, hcoord]
    have hscaled := gaussianReal_const_mul hlaw (Real.sqrt N)⁻¹
    rw [hscaled.map_eq]
    congr 1
    · ring
    · ext
      simp only [mul_one, NNReal.coe_mk]
      rw [Real.coe_toNNReal _ (by positivity), inv_pow, hsqN2, one_div]

/-- Exact expectation transfer from `gaussianEnsemble 1 N` under `gaussianMatrixMeasure N` to
`symMatrixOfUpper` under the upper-triangular product law `Measure.pi (goeEntryMeasure N)`. -/
theorem integral_gaussianEnsemble_one_eq_pi {N : ℕ} (hN : 1 ≤ N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hf : StronglyMeasurable f) :
    ∫ g, f (gaussianEnsemble 1 N g) ∂(gaussianMatrixMeasure N) =
      ∫ x, f (symMatrixOfUpper x) ∂(Measure.pi (goeEntryMeasure N)) := by
  have hW := isAsymptoticWignerMatrix_gaussianEnsemble_one N hN
  have hR := isRealSymmetricEnsemble_gaussianEnsemble_one N
  rw [← map_realUpperCoord_gaussianEnsemble_one_eq_pi hN]
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, _, hmeas_entry, _, _, _, _, _, _⟩
  have hmeas : Measurable (fun g : Fin N × Fin N → ℝ ↦ realUpperCoord (gaussianEnsemble 1 N g)) :=
    Measurable.of_eval fun p ↦ by
      simpa [realUpperCoord_def, Function.comp_def] using
        Complex.continuous_re.measurable.comp (hmeas_entry p.val.1 p.val.2)
  have hint := integral_map (μ := gaussianMatrixMeasure N)
    (f := fun x ↦ f (symMatrixOfUpper x)) hmeas.aemeasurable
    (hf.comp_measurable (continuous_symMatrixOfUpper N).measurable).aestronglyMeasurable
  rw [hint]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [symMatrixOfUpper_realUpperCoord (hW.isHermitian g) ((isRealSymmetricEnsemble_def _).mp hR g)]

/-! ### Parametric three-point and two-point discrete base measures -/

/-- Three-point discrete measure `p₀ δ_0 + p_pos δ_{x_pos} + p_neg δ_{-x_neg}` on `ℝ`. -/
def threePointMeasure (p₀ p_pos p_neg x_pos x_neg : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₀ • Measure.dirac 0 +
    ENNReal.ofReal p_pos • Measure.dirac x_pos +
    ENNReal.ofReal p_neg • Measure.dirac (-x_neg)

/-- Definitional expansion of `ProbabilityTheory.threePointMeasure`. -/
theorem threePointMeasure_def (p₀ p_pos p_neg x_pos x_neg : ℝ) :
    threePointMeasure p₀ p_pos p_neg x_pos x_neg =
      ENNReal.ofReal p₀ • Measure.dirac 0 +
        ENNReal.ofReal p_pos • Measure.dirac x_pos +
        ENNReal.ofReal p_neg • Measure.dirac (-x_neg) := (rfl)

/-- `threePointMeasure p₀ p_pos p_neg x_pos x_neg` is a probability measure whenever the weights
are nonnegative and sum to `1`. -/
theorem isProbabilityMeasure_threePointMeasure {p₀ p_pos p_neg x_pos x_neg : ℝ}
    (hp₀ : 0 ≤ p₀) (hp_pos : 0 ≤ p_pos) (hp_neg : 0 ≤ p_neg) (hsum : p₀ + p_pos + p_neg = 1) :
    IsProbabilityMeasure (threePointMeasure p₀ p_pos p_neg x_pos x_neg) := by
  refine ⟨?_⟩
  simp only [threePointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hp₀ hp_pos, ← ENNReal.ofReal_add (add_nonneg hp₀ hp_pos) hp_neg, hsum,
    ENNReal.ofReal_one]

/-- Every function on `ℝ` is integrable against `threePointMeasure`. -/
theorem integrable_threePointMeasure {E : Type*} [NormedAddCommGroup E]
    (p₀ p_pos p_neg x_pos x_neg : ℝ) (f : ℝ → E) :
    Integrable f (threePointMeasure p₀ p_pos p_neg x_pos x_neg) := by
  rw [threePointMeasure_def]
  exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Closed-form integral against `threePointMeasure` for nonnegative weights. -/
theorem integral_threePointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p₀ p_pos p_neg x_pos x_neg : ℝ}
    (hp₀ : 0 ≤ p₀) (hp_pos : 0 ≤ p_pos) (hp_neg : 0 ≤ p_neg) (f : ℝ → E) :
    ∫ x, f x ∂(threePointMeasure p₀ p_pos p_neg x_pos x_neg) =
      p₀ • f 0 + p_pos • f x_pos + p_neg • f (-x_neg) := by
  rw [threePointMeasure_def,
    integral_add_measure
      (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top))
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp_pos, ENNReal.toReal_ofReal hp_neg]

/-- Almost-everywhere support bound for `threePointMeasure`. -/
theorem ae_abs_le_threePointMeasure {p₀ p_pos p_neg x_pos x_neg B : ℝ}
    (hx_pos : |x_pos| ≤ B) (hx_neg : |x_neg| ≤ B) :
    ∀ᵐ x ∂(threePointMeasure p₀ p_pos p_neg x_pos x_neg), |x| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg x_pos).trans hx_pos
  have hm : MeasurableSet {x : ℝ | ¬ |x| ≤ B} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [ae_iff, threePointMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq, abs_zero, hB,
    not_true_eq_false, ↓reduceIte, hx_pos, abs_neg, hx_neg, smul_zero, add_zero]

/-- Symmetric two-point probability measure `(1 / 2) δ_a + (1 / 2) δ_{-a}` on `ℝ`. -/
def twoPointSymMeasure (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-a)

/-- Definitional expansion of `ProbabilityTheory.twoPointSymMeasure`. -/
theorem twoPointSymMeasure_def (a : ℝ) :
    twoPointSymMeasure a =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-a) := (rfl)

/-- `twoPointSymMeasure a` is a probability measure. -/
instance isProbabilityMeasure_twoPointSymMeasure (a : ℝ) :
    IsProbabilityMeasure (twoPointSymMeasure a) := by
  refine ⟨?_⟩
  simp only [twoPointSymMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-- Every function on `ℝ` is integrable against `twoPointSymMeasure a`. -/
theorem integrable_twoPointSymMeasure {E : Type*} [NormedAddCommGroup E] (a : ℝ) (f : ℝ → E) :
    Integrable f (twoPointSymMeasure a) := by
  rw [twoPointSymMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Closed-form integral against `twoPointSymMeasure a`. -/
@[simp] theorem integral_twoPointSymMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(twoPointSymMeasure a) = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f (-a) := by
  rw [twoPointSymMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity)]

/-- Almost-everywhere support bound for `twoPointSymMeasure a`. -/
theorem ae_abs_le_twoPointSymMeasure {a B : ℝ} (ha : |a| ≤ B) :
    ∀ᵐ x ∂(twoPointSymMeasure a), |x| ≤ B := by
  have hm : MeasurableSet {x : ℝ | ¬ |x| ≤ B} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [ae_iff, twoPointSymMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq, ha, not_true_eq_false,
    ↓reduceIte, abs_neg, smul_zero, add_zero]

/-- **Exact three-point moment realization**: for any `u > 0`, `s : ℝ`, and `q > u² + s² / u`,
there exists a three-point probability measure `μ` supported in `[-2 √(q / u), 2 √(q / u)]` with
exact raw moments `(0, u, s, q)`. -/
theorem exists_threePoint_of_moments {u s q : ℝ} (hu : 0 < u) (hq : u ^ 2 + s ^ 2 / u < q) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, |x| ≤ 2 * Real.sqrt (q / u)) ∧
      (∫ x, x ∂μ = 0) ∧
      (∫ x, x ^ 2 ∂μ = u) ∧
      (∫ x, x ^ 3 ∂μ = s) ∧
      (∫ x, x ^ 4 ∂μ = q) := by
  set d : ℝ := s / u
  set P : ℝ := q / u - d ^ 2
  have hP_gt_u : u < P := by
    dsimp only [P, d]
    have h1 : u + (s / u) ^ 2 < q / u := by
      rw [lt_div_iff₀ hu]
      have hsq : (u + (s / u) ^ 2) * u = u ^ 2 + s ^ 2 / u := by field_simp [hu.ne']
      linarith
    linarith
  have hP_pos : 0 < P := hu.trans hP_gt_u
  have hdisc_pos : 0 < d ^ 2 + 4 * P := by positivity
  set R : ℝ := Real.sqrt (d ^ 2 + 4 * P)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdisc_pos
  have hR2 : R ^ 2 = d ^ 2 + 4 * P := Real.sq_sqrt hdisc_pos.le
  have hR_gt_abs : |d| < R := by
    have hlt : |d| ^ 2 < R ^ 2 := by rw [sq_abs, hR2]; linarith
    nlinarith [abs_nonneg d, hR_pos]
  set x_pos : ℝ := (R + d) / 2
  set x_neg : ℝ := (R - d) / 2
  have hx_pos_gt : 0 < x_pos := by have := (abs_lt.mp hR_gt_abs).1; dsimp only [x_pos]; linarith
  have hx_neg_gt : 0 < x_neg := by have := (abs_lt.mp hR_gt_abs).2; dsimp only [x_neg]; linarith
  have hx_sum : x_pos + x_neg = R := by dsimp only [x_pos, x_neg]; ring
  have hx_sub : x_pos - x_neg = d := by dsimp only [x_pos, x_neg]; ring
  have hx_mul : x_pos * x_neg = P := by
    dsimp only [x_pos, x_neg]
    have : ((R + d) / 2) * ((R - d) / 2) = (R ^ 2 - d ^ 2) / 4 := by ring
    rw [this, hR2]; ring
  set p_pos : ℝ := u / (x_pos * R)
  set p_neg : ℝ := u / (x_neg * R)
  set p₀ : ℝ := 1 - u / P
  have hp_pos_nn : 0 ≤ p_pos := by positivity
  have hp_neg_nn : 0 ≤ p_neg := by positivity
  have hp₀_nn : 0 ≤ p₀ := by
    dsimp only [p₀]
    have : u / P ≤ 1 := (div_le_one hP_pos).mpr hP_gt_u.le
    linarith
  have hp_sum : p₀ + p_pos + p_neg = 1 := by
    dsimp only [p₀, p_pos, p_neg]
    have hadd : u / (x_pos * R) + u / (x_neg * R) = u / P := by
      have : u / (x_pos * R) + u / (x_neg * R) = u * (x_pos + x_neg) / (x_pos * x_neg * R) := by
        field_simp [hx_pos_gt.ne', hx_neg_gt.ne', hR_pos.ne']; ring
      rw [this, hx_sum, hx_mul]
      field_simp [hP_pos.ne', hR_pos.ne']
    linarith
  refine ⟨threePointMeasure p₀ p_pos p_neg x_pos x_neg,
    isProbabilityMeasure_threePointMeasure hp₀_nn hp_pos_nn hp_neg_nn hp_sum, ?_, ?_, ?_, ?_, ?_⟩
  · have hR_le : R ≤ 2 * Real.sqrt (q / u) := by
      have hq_pos : 0 < q / u := by
        have : 0 < P + d ^ 2 := by positivity
        dsimp only [P] at this; linarith
      have hle : d ^ 2 + 4 * P ≤ 4 * (q / u) := by dsimp only [P]; nlinarith [sq_nonneg d]
      calc R = Real.sqrt (d ^ 2 + 4 * P) := rfl
        _ ≤ Real.sqrt (4 * (q / u)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 4 * Real.sqrt (q / u) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (q / u) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact ae_abs_le_threePointMeasure
      (by rw [abs_of_pos hx_pos_gt]; linarith) (by rw [abs_of_pos hx_neg_gt]; linarith)
  · rw [integral_threePointMeasure hp₀_nn hp_pos_nn hp_neg_nn]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg]
    dsimp only [p_pos, p_neg]; field_simp [hx_pos_gt.ne', hx_neg_gt.ne', hR_pos.ne']; ring
  · rw [integral_threePointMeasure hp₀_nn hp_pos_nn hp_neg_nn]
    simp only [smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, neg_sq]
    dsimp only [p_pos, p_neg]
    have hcalc : u / (x_pos * R) * x_pos ^ 2 + u / (x_neg * R) * x_neg ^ 2 =
        u * (x_pos + x_neg) / R := by
      field_simp [hx_pos_gt.ne', hx_neg_gt.ne', hR_pos.ne']
    rw [hcalc, hx_sum]; field_simp [hR_pos.ne']
  · rw [integral_threePointMeasure hp₀_nn hp_pos_nn hp_neg_nn]
    simp only [smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    dsimp only [p_pos, p_neg]
    have hcalc : u / (x_pos * R) * x_pos ^ 3 + u / (x_neg * R) * (-x_neg) ^ 3 =
        u * ((x_pos + x_neg) * (x_pos - x_neg)) / R := by
      field_simp [hx_pos_gt.ne', hx_neg_gt.ne', hR_pos.ne']; ring
    rw [hcalc, hx_sum, hx_sub]
    dsimp only [d]; field_simp [hR_pos.ne', hu.ne']
  · rw [integral_threePointMeasure hp₀_nn hp_pos_nn hp_neg_nn]
    simp only [smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    dsimp only [p_pos, p_neg]
    have hcalc : u / (x_pos * R) * x_pos ^ 4 + u / (x_neg * R) * (-x_neg) ^ 4 =
        u * ((x_pos + x_neg) * ((x_pos - x_neg) ^ 2 + x_pos * x_neg)) / R := by
      field_simp [hx_pos_gt.ne', hx_neg_gt.ne', hR_pos.ne']; ring
    rw [hcalc, hx_sum, hx_sub, hx_mul]
    dsimp only [P]; field_simp [hR_pos.ne', hu.ne']; ring

/-! ### Ornstein--Uhlenbeck Gaussian convolution -/

/-- One-dimensional Ornstein--Uhlenbeck convolution law of `a Z + G`, where `Z ~ μ₀` and
`G ~ gaussianReal 0 v` are independent. -/
def ouConvMeasure (a : ℝ) (v : ℝ≥0) (μ₀ : Measure ℝ) : Measure ℝ :=
  (μ₀.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ a * p.1 + p.2)

/-- Definitional expansion of `ProbabilityTheory.ouConvMeasure`. -/
theorem ouConvMeasure_def (a : ℝ) (v : ℝ≥0) (μ₀ : Measure ℝ) :
    ouConvMeasure a v μ₀ =
      (μ₀.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ a * p.1 + p.2) := (rfl)

/-- `ouConvMeasure a v μ₀` is a probability measure whenever `μ₀` is. -/
instance isProbabilityMeasure_ouConvMeasure (a : ℝ) (v : ℝ≥0) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (ouConvMeasure a v μ₀) := by
  rw [ouConvMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Sub-Gaussian MGF preservation under `ouConvMeasure`. -/
theorem hasSubgaussianMGF_ouConvMeasure {a : ℝ} {v K₀ : ℝ≥0} {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : HasSubgaussianMGF id K₀ μ₀) :
    HasSubgaussianMGF id (Real.toNNReal (a ^ 2) * K₀ + v) (ouConvMeasure a v μ₀) := by
  have hint_prod (t : ℝ) :
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (a * p.1 + p.2)))
        (μ₀.prod (gaussianReal 0 v)) := by
    have hfun : (fun p : ℝ × ℝ ↦ Real.exp (t * (a * p.1 + p.2))) =
        fun p ↦ Real.exp ((t * a) * p.1) * Real.exp (t * p.2) := by
      ext p; rw [← Real.exp_add]; congr 1; ring
    rw [hfun]
    exact (hμ₀.integrable_exp_mul (t * a)).mul_prod
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [ouConvMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using hint_prod t
  · rw [mgf, ouConvMeasure_def, integral_map (by fun_prop) (by fun_prop)]
    have hfun : (fun p : ℝ × ℝ ↦ Real.exp (t * (a * p.1 + p.2))) =
        fun p ↦ Real.exp ((t * a) * p.1) * Real.exp (t * p.2) := by
      ext p; rw [← Real.exp_add]; congr 1; ring
    simp only [id_eq]
    rw [hfun, integral_prod_mul (f := fun z : ℝ ↦ Real.exp ((t * a) * z))
      (g := fun g : ℝ ↦ Real.exp (t * g))]
    have h1 : ∫ z, Real.exp ((t * a) * z) ∂μ₀ ≤ Real.exp ((K₀ : ℝ) * (t * a) ^ 2 / 2) := by
      simpa [mgf] using hμ₀.mgf_le (t * a)
    have h2 : ∫ g, Real.exp (t * g) ∂gaussianReal 0 v = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) t
      simpa [mgf] using h
    rw [h2]
    calc (∫ z, Real.exp ((t * a) * z) ∂μ₀) * Real.exp ((v : ℝ) * t ^ 2 / 2)
        ≤ Real.exp ((K₀ : ℝ) * (t * a) ^ 2 / 2) * Real.exp ((v : ℝ) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((↑(Real.toNNReal (a ^ 2) * K₀ + v) : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1
          rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg a)]; ring

private lemma hasSubgaussianMGF_of_ae_abs_le_and_mean_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ᵐ x ∂μ, |x| ≤ B) (hmean : ∫ x, x ∂μ = 0) :
    HasSubgaussianMGF id (Real.toNNReal (B ^ 2)) μ := by
  have hIcc : ∀ᵐ x ∂μ, id x ∈ Set.Icc (-B) B :=
    hbd.mono fun x hx ↦ abs_le.mp hx
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id) (μ := μ)
    aemeasurable_id hIcc hmean
  have hparam : (‖B - -B‖₊ / 2) ^ 2 = Real.toNNReal (B ^ 2) := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (sq_nonneg B)]
    rw [sub_neg_eq_add, Real.norm_of_nonneg (by linarith)]
    ring
  rwa [hparam] at h

private lemma integral_pow_gaussianReal_zero (v : ℝ≥0) :
    (∫ g, g ∂gaussianReal 0 v = 0) ∧
    (∫ g, g ^ 2 ∂gaussianReal 0 v = (v : ℝ)) ∧
    (∫ g, g ^ 3 ∂gaussianReal 0 v = 0) ∧
    (∫ g, g ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2) := by
  refine ⟨integral_id_gaussianReal, by rw [integral_sq_gaussianReal]; simp, ?_, ?_⟩
  · simpa [centralMoment, integral_id_gaussianReal] using
      centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  · simpa using integral_sub_pow_four_gaussianReal 0 v

private lemma integrable_pow_gaussianReal_zero (v : ℝ≥0) (k : ℕ) :
    Integrable (fun g : ℝ ↦ g ^ k) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) k).integrable_norm_pow'
  refine h.mono' (by fun_prop) (.of_forall fun g ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma integrable_abs_pow_gaussianReal_zero (v : ℝ≥0) (k : ℕ) :
    Integrable (fun g : ℝ ↦ |g| ^ k) (gaussianReal 0 v) :=
  (integrable_pow_gaussianReal_zero v k).norm.congr (.of_forall fun g ↦ by simp)

private lemma integral_abs_pow_five_gaussianReal_zero_le (v : ℝ≥0) :
    ∫ g, |g| ^ 5 ∂gaussianReal 0 v ≤ 480 * (Real.sqrt (v : ℝ)) ^ 5 := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (v : ℝ)), mul_pow]
  rw [integral_const_mul, mul_comm 480]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg (v : ℝ)) 5)
  have hpt (z : ℝ) : |z| ^ 5 ≤ 120 * (Real.exp z + Real.exp (-z)) := by
    have h5 : |z| ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp |z| := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg z) 6
      have hle : |z| ^ 5 / (Nat.factorial 5 : ℝ) ≤
          ∑ k ∈ Finset.range 6, |z| ^ k / (Nat.factorial k : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ ↦ |z| ^ k / (Nat.factorial k : ℝ))
          (fun k _ ↦ by positivity) (by simp)
      exact hle.trans hsum
    have hexp_abs : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-z)]
      · rw [abs_of_nonpos hz]; linarith [Real.exp_pos z]
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac] at h5
    linarith
  have hint_pos : Integrable (fun z : ℝ ↦ Real.exp z) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hint_neg : Integrable (fun z : ℝ ↦ Real.exp (-z)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have hmgf_pos : ∫ z, Real.exp z ∂gaussianReal 0 1 = Real.exp (1 / 2 : ℝ) := by
    have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
    simpa [mgf] using h
  have hmgf_neg : ∫ z, Real.exp (-z) ∂gaussianReal 0 1 = Real.exp (1 / 2 : ℝ) := by
    have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-1)
    simpa [mgf] using h
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  calc ∫ z, |z| ^ 5 ∂gaussianReal 0 1
      ≤ ∫ z, 120 * (Real.exp z + Real.exp (-z)) ∂gaussianReal 0 1 :=
        integral_mono (integrable_abs_pow_gaussianReal_zero 1 5)
          ((hint_pos.add hint_neg).const_mul 120) hpt
    _ = 120 * ((∫ z, Real.exp z ∂gaussianReal 0 1) + ∫ z, Real.exp (-z) ∂gaussianReal 0 1) := by
        rw [integral_const_mul, integral_add hint_pos hint_neg]
    _ = 240 * Real.exp (1 / 2 : ℝ) := by rw [hmgf_pos, hmgf_neg]; ring
    _ ≤ 480 := by linarith

private lemma integral_abs_pow_three_gaussianReal_zero_le (v : ℝ≥0) :
    ∫ g, |g| ^ 3 ∂gaussianReal 0 v ≤ 4 * (Real.sqrt (v : ℝ)) ^ 3 := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (v : ℝ)), mul_pow]
  rw [integral_const_mul, mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg (v : ℝ)) 3)
  have hpt (z : ℝ) : |z| ^ 3 ≤ 1 + z ^ 4 := by
    have h4 : |z| ^ 4 = z ^ 4 := by
      calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
        _ = (z ^ 2) ^ 2 := by rw [sq_abs]
        _ = z ^ 4 := by ring
    rcases le_total |z| 1 with hz | hz
    · have : |z| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg z) hz 3
      linarith [show 0 ≤ z ^ 4 by positivity]
    · have : |z| ^ 3 ≤ |z| ^ 4 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hz
      linarith
  have h4 : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := (integral_pow_gaussianReal_zero 1).2.2.2; simpa using this
  calc ∫ z, |z| ^ 3 ∂gaussianReal 0 1
      ≤ ∫ z, (1 + z ^ 4) ∂gaussianReal 0 1 :=
        integral_mono (integrable_abs_pow_gaussianReal_zero 1 3)
          ((integrable_const 1).add (integrable_pow_gaussianReal_zero 1 4)) hpt
    _ = 1 + ∫ z, z ^ 4 ∂gaussianReal 0 1 := by
        rw [integral_add (integrable_const 1) (integrable_pow_gaussianReal_zero 1 4)]; simp
    _ = 4 := by rw [h4]; norm_num

private lemma integrable_pow_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hbd : ∀ᵐ z ∂μ, |z| ≤ B) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) μ :=
  Integrable.of_bound (by fun_prop) (B ^ k) (hbd.mono fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) hz k)

private lemma integrable_prod_pow_mul_pow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hbd : ∀ᵐ z ∂μ, |z| ≤ B) (v : ℝ≥0) (j k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ j * p.2 ^ k) (μ.prod (gaussianReal 0 v)) :=
  (integrable_pow_of_ae_abs_le hbd j).mul_prod (integrable_pow_gaussianReal_zero v k)

/-- Exact moments `1, 2, 3, 4` of `ouConvMeasure a v μ₀` when `μ₀` is centered and bounded a.e. -/
theorem moments_ouConvMeasure {a B : ℝ} (_hB : 0 ≤ B) {v : ℝ≥0} {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hbd : ∀ᵐ z ∂μ₀, |z| ≤ B) (hmean : ∫ z, z ∂μ₀ = 0) :
    (∫ y, y ∂ouConvMeasure a v μ₀ = 0) ∧
    (∫ y, y ^ 2 ∂ouConvMeasure a v μ₀ = a ^ 2 * (∫ z, z ^ 2 ∂μ₀) + (v : ℝ)) ∧
    (∫ y, y ^ 3 ∂ouConvMeasure a v μ₀ = a ^ 3 * (∫ z, z ^ 3 ∂μ₀)) ∧
    (∫ y, y ^ 4 ∂ouConvMeasure a v μ₀ =
      a ^ 4 * (∫ z, z ^ 4 ∂μ₀) + 6 * a ^ 2 * (v : ℝ) * (∫ z, z ^ 2 ∂μ₀) + 3 * (v : ℝ) ^ 2) := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := integral_pow_gaussianReal_zero v
  have hbinom (k : ℕ) : ∫ y, y ^ k ∂ouConvMeasure a v μ₀ =
      ∑ j ∈ Finset.range (k + 1),
        (a ^ j * (k.choose j : ℝ)) *
          ((∫ z, z ^ j ∂μ₀) * (∫ g, g ^ (k - j) ∂gaussianReal 0 v)) := by
    rw [ouConvMeasure_def, integral_map (by fun_prop) (by fun_prop)]
    have hfun : (fun p : ℝ × ℝ ↦ (a * p.1 + p.2) ^ k) =
        fun p ↦ ∑ j ∈ Finset.range (k + 1),
          (a ^ j * (k.choose j : ℝ)) * (p.1 ^ j * p.2 ^ (k - j)) := by
      ext p; rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow]; ring
    rw [hfun, integral_finsetSum _ fun j _ ↦
      (integrable_prod_pow_mul_pow hbd v j (k - j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_prod_mul (f := fun z : ℝ ↦ z ^ j) (g := fun g : ℝ ↦ g ^ (k - j))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hbinom 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      Nat.cast_one, mul_one, integral_const, probReal_univ, smul_eq_mul, hmean, hg1,
      mul_zero, add_zero] at h
    exact h
  · have h := hbinom 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      Nat.cast_one, one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul, hmean,
      hg2] at h
    norm_num [Nat.choose] at h
    linarith
  · have h := hbinom 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      Nat.cast_one, one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul, hmean,
      hg2, hg3] at h
    norm_num [Nat.choose] at h
    linarith
  · have h := hbinom 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      Nat.cast_one, one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul, hmean, hg2,
      hg3, hg4] at h
    norm_num [Nat.choose] at h
    linarith

/-- Third and fifth absolute moment bounds for `ouConvMeasure a v μ₀` when `μ₀` is bounded a.e. -/
theorem abs_moments_ouConvMeasure_le {a B : ℝ} (_hB : 0 ≤ B) {v : ℝ≥0} {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hbd : ∀ᵐ z ∂μ₀, |z| ≤ B) :
    (∫ y, |y| ^ 3 ∂ouConvMeasure a v μ₀ ≤
      4 * (|a| ^ 3 * B ^ 3 + 4 * (Real.sqrt (v : ℝ)) ^ 3)) ∧
    (∫ y, |y| ^ 5 ∂ouConvMeasure a v μ₀ ≤
      16 * (|a| ^ 5 * B ^ 5 + 480 * (Real.sqrt (v : ℝ)) ^ 5)) := by
  have hbd_prod : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod (gaussianReal 0 v)), |p.1| ≤ B :=
    (measurePreserving_fst (μ := μ₀) (ν := gaussianReal 0 v)).quasiMeasurePreserving.ae hbd
  have hint_g (k : ℕ) :
      Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ k) (μ₀.prod (gaussianReal 0 v)) :=
    (measurePreserving_snd (μ := μ₀) (ν := gaussianReal 0 v)).integrable_comp_of_integrable
      (integrable_abs_pow_gaussianReal_zero v k)
  have hint_lhs (k : ℕ) (C_k : ℝ) (hC : 0 ≤ C_k)
      (hpt : ∀ x y : ℝ, |x + y| ^ k ≤ C_k * (|x| ^ k + |y| ^ k)) :
      Integrable (fun p : ℝ × ℝ ↦ |a * p.1 + p.2| ^ k) (μ₀.prod (gaussianReal 0 v)) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ C_k * (|a| ^ k * B ^ k + |p.2| ^ k))
        (μ₀.prod (gaussianReal 0 v)) := ((integrable_const _).add (hint_g k)).const_mul C_k
    refine hdom.mono' (by fun_prop) (hbd_prod.mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |a * p.1| ^ k ≤ |a| ^ k * B ^ k := by
      rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp k) (by positivity)
    exact (hpt (a * p.1) p.2).trans (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hC)
  have h3_ineq (x y : ℝ) : |x + y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
    have h1 : |x + y| ^ 3 ≤ (|x| + |y|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 3
    have h2 : (|x| + |y|) ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
      have hsq : 0 ≤ (|x| - |y|) ^ 2 * (|x| + |y|) :=
        mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg x) (abs_nonneg y))
      nlinarith
    exact h1.trans h2
  have h5_ineq (x y : ℝ) : |x + y| ^ 5 ≤ 16 * (|x| ^ 5 + |y| ^ 5) := by
    have h1 : |x + y| ^ 5 ≤ (|x| + |y|) ^ 5 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 5
    have h2 : (|x| + |y|) ^ 5 ≤ 16 * (|x| ^ 5 + |y| ^ 5) := by
      have hid : 16 * (|x| ^ 5 + |y| ^ 5) - (|x| + |y|) ^ 5 =
          (|x| - |y|) ^ 2 * (15 * |x| ^ 3 + 25 * |x| ^ 2 * |y| +
            25 * |x| * |y| ^ 2 + 15 * |y| ^ 3) := by ring
      have hpos : 0 ≤ (|x| - |y|) ^ 2 * (15 * |x| ^ 3 + 25 * |x| ^ 2 * |y| +
          25 * |x| * |y| ^ 2 + 15 * |y| ^ 3) := by positivity
      linarith
    exact h1.trans h2
  constructor
  · rw [ouConvMeasure_def, integral_map (by fun_prop) (by fun_prop)]
    have hdom : Integrable (fun p : ℝ × ℝ ↦ 4 * (|a| ^ 3 * B ^ 3 + |p.2| ^ 3))
        (μ₀.prod (gaussianReal 0 v)) := ((integrable_const _).add (hint_g 3)).const_mul 4
    have hmono := integral_mono_ae (hint_lhs 3 4 (by norm_num) h3_ineq) hdom
      (hbd_prod.mono fun p hp ↦ by
        refine (h3_ineq (a * p.1) p.2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [abs_mul, mul_pow]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp 3) (by positivity)) le_rfl)
    refine hmono.trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (hint_g 3), integral_const,
      probReal_univ, one_smul]
    have hg : ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ₀.prod (gaussianReal 0 v)) =
        ∫ g, |g| ^ 3 ∂gaussianReal 0 v := by
      rw [integral_prod _ (hint_g 3)]; simp
    rw [hg]
    linarith [integral_abs_pow_three_gaussianReal_zero_le v]
  · rw [ouConvMeasure_def, integral_map (by fun_prop) (by fun_prop)]
    have hdom : Integrable (fun p : ℝ × ℝ ↦ 16 * (|a| ^ 5 * B ^ 5 + |p.2| ^ 5))
        (μ₀.prod (gaussianReal 0 v)) := ((integrable_const _).add (hint_g 5)).const_mul 16
    have hmono := integral_mono_ae (hint_lhs 5 16 (by norm_num) h5_ineq) hdom
      (hbd_prod.mono fun p hp ↦ by
        refine (h5_ineq (a * p.1) p.2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [abs_mul, mul_pow]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp 5) (by positivity)) le_rfl)
    refine hmono.trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (hint_g 5), integral_const,
      probReal_univ, one_smul]
    have hg : ∫ p : ℝ × ℝ, |p.2| ^ 5 ∂(μ₀.prod (gaussianReal 0 v)) =
        ∫ g, |g| ^ 5 ∂gaussianReal 0 v := by
      rw [integral_prod _ (hint_g 5)]; simp
    rw [hg]
    linarith [integral_abs_pow_five_gaussianReal_zero_le v]

/-! ### Cauchy--Schwarz moment inequality and uniform OU ensemble matching -/

/-- For every centered real probability law with finite fourth moment and positive variance `v`,
`v² + (𝔼[X³])² / v ≤ 𝔼[X⁴]`. -/
theorem sq_add_sq_div_le_fourth_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp id 4 μ) (hmean : ∫ x, x ∂μ = 0)
    (hv_pos : 0 < ∫ x, x ^ 2 ∂μ) :
    (∫ x, x ^ 2 ∂μ) ^ 2 + (∫ x, x ^ 3 ∂μ) ^ 2 / (∫ x, x ^ 2 ∂μ) ≤ ∫ x, x ^ 4 ∂μ := by
  set v : ℝ := ∫ x, x ^ 2 ∂μ
  set α : ℝ := ∫ x, x ^ 3 ∂μ
  set β : ℝ := ∫ x, x ^ 4 ∂μ
  have hi (k : ℕ) (hk : k ≤ 4) : Integrable (fun x : ℝ ↦ x ^ k) μ := by
    have hm : MemLp id (k : ℝ≥0∞) μ := h4.mono_exponent (by exact_mod_cast hk)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have := hm.integrable_norm_pow (by exact_mod_cast hk0)
      refine this.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      simp [Real.norm_eq_abs]
  have hnonneg : 0 ≤ ∫ x, (x ^ 2 - (α / v) * x - v) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x : ℝ ↦ (x ^ 2 - (α / v) * x - v) ^ 2) =
      fun x ↦ (((x ^ 4 + (-2 * (α / v)) * x ^ 3) + ((α / v) ^ 2 - 2 * v) * x ^ 2) +
        (2 * α) * x ^ 1) + v ^ 2 := by
    ext x; field_simp [hv_pos.ne']; ring
  have ha1 := (hi 4 (by omega)).add ((hi 3 (by omega)).const_mul (-2 * (α / v)))
  have ha2 := ha1.add ((hi 2 (by omega)).const_mul ((α / v) ^ 2 - 2 * v))
  have ha3 := ha2.add ((hi 1 (by omega)).const_mul (2 * α))
  rw [hexp,
    integral_add (f := fun x : ℝ ↦
      ((x ^ 4 + (-2 * (α / v)) * x ^ 3) + ((α / v) ^ 2 - 2 * v) * x ^ 2) + (2 * α) * x ^ 1)
      (g := fun _ : ℝ ↦ v ^ 2) ha3 (integrable_const _),
    integral_add (f := fun x : ℝ ↦
      (x ^ 4 + (-2 * (α / v)) * x ^ 3) + ((α / v) ^ 2 - 2 * v) * x ^ 2)
      (g := fun x : ℝ ↦ (2 * α) * x ^ 1) ha2 ((hi 1 (by omega)).const_mul _),
    integral_add (f := fun x : ℝ ↦ x ^ 4 + (-2 * (α / v)) * x ^ 3)
      (g := fun x : ℝ ↦ ((α / v) ^ 2 - 2 * v) * x ^ 2) ha1 ((hi 2 (by omega)).const_mul _),
    integral_add (f := fun x : ℝ ↦ x ^ 4)
      (g := fun x : ℝ ↦ (-2 * (α / v)) * x ^ 3) (hi 4 (by omega)) ((hi 3 (by omega)).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  have hsimp : β + -2 * (α / v) * α + ((α / v) ^ 2 - 2 * v) * v + 2 * α * 0 + v ^ 2 =
      β - (v ^ 2 + α ^ 2 / v) := by
    field_simp [hv_pos.ne']; ring
  simp only [pow_one] at hnonneg
  rw [hmean] at hnonneg
  change 0 ≤ β + -2 * (α / v) * α + ((α / v) ^ 2 - 2 * v) * v + 2 * α * 0 + v ^ 2 at hnonneg
  linarith [hsimp]

/-- Rescaled Ornstein--Uhlenbeck flow entry law at time `t ≥ 0` from base law `μ₀`:
`e^{-t/2} Z + √(1 - e^{-t}) G_GOE`. -/
def ouFlowEntryMeasure (N : ℕ) (t : ℝ)
    (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (μ₀ : Measure ℝ) : Measure ℝ :=
  ouConvMeasure (Real.exp (-t / 2))
    (Real.toNNReal ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / (N : ℝ))) μ₀

/-- Definitional expansion of `ProbabilityTheory.ouFlowEntryMeasure`. -/
theorem ouFlowEntryMeasure_def (N : ℕ) (t : ℝ)
    (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (μ₀ : Measure ℝ) :
    ouFlowEntryMeasure N t p μ₀ =
      ouConvMeasure (Real.exp (-t / 2))
        (Real.toNNReal ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / (N : ℝ)))
        μ₀ := (rfl)

/-- Every `ouFlowEntryMeasure` is a probability measure whenever `μ₀` is. -/
instance isProbabilityMeasure_ouFlowEntryMeasure (N : ℕ) (t : ℝ)
    (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (ouFlowEntryMeasure N t p μ₀) := by
  rw [ouFlowEntryMeasure_def]; infer_instance

private lemma exp_neg_ge_one_sub {t : ℝ} : 1 - t ≤ Real.exp (-t) := by
  linarith [Real.add_one_le_exp (-t)]

private lemma exists_offdiag_ou_match {c₁ c₂ M₄ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hM₄ : 0 < M₄) {N : ℕ} (hN : 1 ≤ N) {t₀ : ℝ} (ht₀_pos : 0 < t₀)
    (ht₀_le : t₀ ≤ min (1 / 4) (c₁ / 8))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ y, y ∂ν = 0)
    (hvar_lo : c₁ / (2 * (N : ℝ)) ≤ ∫ y, y ^ 2 ∂ν)
    (hvar_hi : ∫ y, y ^ 2 ∂ν ≤ 2 * c₂ / (N : ℝ))
    (h4 : MemLp id 4 ν) (hm4 : ∫ y, |Real.sqrt N * y| ^ 4 ∂ν ≤ M₄) :
    let B₀ : ℝ := 2 * Real.sqrt ((16 * M₄ + 16 * c₂ ^ 2 +
      16 * (M₄ + 1) ^ 2 / c₁ + 100 * c₂ + 20) / (c₁ / 4));
    let C_m : ℝ := 32 * (M₄ + 1) ^ 2 * (2 * c₂ + 1) / c₁ ^ 2 + 8 * c₂ + 1;
    ∃ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ ∧
      (∀ᵐ z ∂μ₀, |z| ≤ B₀ / Real.sqrt N) ∧
      (∫ z, z ∂μ₀ = 0) ∧
      (∫ z, z ^ 2 ∂μ₀ = ((∫ y, y ^ 2 ∂ν) - (1 - Real.exp (-t₀)) / (N : ℝ)) / Real.exp (-t₀)) ∧
      (let μ_t := ouConvMeasure (Real.exp (-t₀ / 2))
          (Real.toNNReal ((1 - Real.exp (-t₀)) / (N : ℝ))) μ₀;
        (∫ y, y ∂μ_t = 0) ∧
        (∫ y, y ^ 2 ∂μ_t = ∫ y, y ^ 2 ∂ν) ∧
        (∫ y, y ^ 3 ∂μ_t = ∫ y, y ^ 3 ∂ν) ∧
        |∫ y, y ^ 4 ∂μ_t - ∫ y, y ^ 4 ∂ν| ≤ C_m * t₀ / (N : ℝ) ^ 2) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN2 : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  set a : ℝ := Real.exp (-t₀ / 2)
  set a2 : ℝ := Real.exp (-t₀)
  set b2 : ℝ := 1 - a2
  have ha_pos : 0 < a := Real.exp_pos _
  have ha2_eq : a ^ 2 = a2 := by dsimp only [a, a2]; rw [sq, ← Real.exp_add]; congr 1; ring
  have ha2_le1 : a2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht₀_q : t₀ ≤ 1 / 4 := ht₀_le.trans (min_le_left _ _)
  have ht₀_c : t₀ ≤ c₁ / 8 := ht₀_le.trans (min_le_right _ _)
  have ha2_ge : 3 / 4 ≤ a2 := by
    have : 1 - t₀ ≤ a2 := exp_neg_ge_one_sub
    linarith
  have ha2_pos : 0 < a2 := by linarith
  have hb2_nn : 0 ≤ b2 := sub_nonneg.mpr ha2_le1
  have hb2_le : b2 ≤ t₀ := by
    have : 1 - t₀ ≤ a2 := exp_neg_ge_one_sub
    dsimp only [b2]; linarith
  set v : ℝ := (N : ℝ) * ∫ y, y ^ 2 ∂ν
  set α : ℝ := (Real.sqrt N) ^ 3 * ∫ y, y ^ 3 ∂ν
  set β : ℝ := (N : ℝ) ^ 2 * ∫ y, y ^ 4 ∂ν
  have hv_lo : c₁ / 2 ≤ v := by
    dsimp only [v]; rw [div_eq_mul_inv, mul_inv] at hvar_lo
    have := mul_le_mul_of_nonneg_left hvar_lo hN_pos.le
    calc c₁ / 2 = (N : ℝ) * (c₁ * (2⁻¹ * (N : ℝ)⁻¹)) := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ) * ∫ y, y ^ 2 ∂ν := this
  have hv_hi : v ≤ 2 * c₂ := by
    dsimp only [v]
    have := mul_le_mul_of_nonneg_left hvar_hi hN_pos.le
    rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
  have hv_pos : 0 < v := by linarith
  have hβ_eq : β = ∫ y, |Real.sqrt N * y| ^ 4 ∂ν := by
    have h4eq : ∀ y : ℝ, |Real.sqrt N * y| ^ 4 = (N : ℝ) ^ 2 * y ^ 4 := fun y ↦ by
      rw [abs_mul, abs_of_pos hsqN_pos, mul_pow]
      have hsq : |y| ^ 4 = y ^ 4 := by
        calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
          _ = (y ^ 2) ^ 2 := by rw [sq_abs]
          _ = y ^ 4 := by ring
      have hN4 : Real.sqrt N ^ 4 = (N : ℝ) ^ 2 := by
        calc Real.sqrt N ^ 4 = (Real.sqrt N ^ 2) ^ 2 := by ring
          _ = (N : ℝ) ^ 2 := by rw [hsqN2]
      rw [hsq, hN4]
    simp_rw [h4eq, integral_const_mul]; rfl
  have hβ_le : β ≤ M₄ := hβ_eq ▸ hm4
  have hα_abs : |α| ≤ M₄ + 1 := by
    have h3 : Integrable (fun y : ℝ ↦ (Real.sqrt N * y) ^ 3) ν := by
      have hm3 : MemLp id (3 : ℝ≥0∞) ν := h4.mono_exponent (by norm_num)
      have h := hm3.integrable_norm_pow (by norm_num)
      refine (h.const_mul (Real.sqrt N ^ 3)).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, mul_pow, abs_mul, abs_pow, abs_of_pos hsqN_pos]
      simp [Real.norm_eq_abs]
    have h4i : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ 4) ν := by
      have h := h4.integrable_norm_pow (by norm_num)
      refine (h.const_mul (Real.sqrt N ^ 4)).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_pos hsqN_pos, mul_pow]
      simp [Real.norm_eq_abs]
    have hα_eq : α = ∫ y, (Real.sqrt N * y) ^ 3 ∂ν := by
      simp_rw [mul_pow, integral_const_mul]; rfl
    rw [hα_eq]
    calc |∫ y, (Real.sqrt N * y) ^ 3 ∂ν|
        ≤ ∫ y, |(Real.sqrt N * y) ^ 3| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ y, (|Real.sqrt N * y| ^ 4 + 1) ∂ν := by
          refine integral_mono h3.abs (h4i.add (integrable_const 1)) fun y ↦ ?_
          rw [abs_pow]
          rcases le_total |Real.sqrt N * y| 1 with hy | hy
          · have : |Real.sqrt N * y| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
            linarith [pow_nonneg (abs_nonneg (Real.sqrt N * y)) 4]
          · have : |Real.sqrt N * y| ^ 3 ≤ |Real.sqrt N * y| ^ 4 := by
              rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hy
            linarith
      _ = (∫ y, |Real.sqrt N * y| ^ 4 ∂ν) + 1 := by
          rw [integral_add h4i (integrable_const 1)]; simp
      _ ≤ M₄ + 1 := by linarith
  have hcs : v ^ 2 + α ^ 2 / v ≤ β := by
    have hv_raw : 0 < ∫ y, y ^ 2 ∂ν := lt_of_lt_of_le (by positivity) hvar_lo
    have h0 := sq_add_sq_div_le_fourth_moment h4 hmean hv_raw
    have hmul := mul_le_mul_of_nonneg_left h0 (sq_nonneg (N : ℝ))
    have hrew : (N : ℝ) ^ 2 * ((∫ y, y ^ 2 ∂ν) ^ 2 + (∫ y, y ^ 3 ∂ν) ^ 2 / (∫ y, y ^ 2 ∂ν)) =
        v ^ 2 + α ^ 2 / v := by
      dsimp only [v, α]
      have hsq6 : (Real.sqrt N ^ 3) ^ 2 = (N : ℝ) ^ 3 := by
        calc (Real.sqrt N ^ 3) ^ 2 = (Real.sqrt N ^ 2) ^ 3 := by ring
          _ = (N : ℝ) ^ 3 := by rw [hsqN2]
      rw [mul_pow, mul_pow, hsq6]; field_simp [hN_pos.ne', hv_raw.ne']
    rw [hrew] at hmul
    exact hmul
  set u : ℝ := (v - b2) / a2
  set s : ℝ := α / a ^ 3
  set q' : ℝ := (β - 6 * a2 * b2 * u - 3 * b2 ^ 2) / a2 ^ 2
  set q : ℝ := max q' (u ^ 2 + s ^ 2 / u + t₀)
  have hv_sub_lo : (3 / 8 : ℝ) * c₁ ≤ v - b2 := by linarith only [hv_lo, hb2_le, ht₀_c]
  have hu_lo : c₁ / 4 ≤ u := by
    dsimp only [u]; rw [le_div_iff₀ ha2_pos]; nlinarith only [hv_sub_lo, ha2_le1, hc₁]
  have hu_pos : 0 < u := by linarith only [hc₁, hu_lo]
  have hu_hi : u ≤ 8 * c₂ / 3 := by
    dsimp only [u]; rw [div_le_iff₀ ha2_pos]; nlinarith only [hv_hi, hb2_nn, ha2_ge, hc₂_pos]
  have hq_gt : u ^ 2 + s ^ 2 / u < q :=
    lt_of_lt_of_le (by linarith only [ht₀_pos]) (le_max_right _ _)
  have hgap : a2 ^ 2 * (q - q') ≤
      (32 * (M₄ + 1) ^ 2 * (2 * c₂ + 1) / c₁ ^ 2 + 8 * c₂ + 1) * t₀ := by
    rcases le_total (u ^ 2 + s ^ 2 / u + t₀) q' with hle | hle
    · have : q = q' := max_eq_left hle
      rw [this, sub_self, mul_zero]; positivity
    · have : q = u ^ 2 + s ^ 2 / u + t₀ := max_eq_right hle
      rw [this]
      have ha6 : (a ^ 3) ^ 2 = a2 ^ 3 := by
        calc (a ^ 3) ^ 2 = (a ^ 2) ^ 3 := by ring
          _ = a2 ^ 3 := by rw [ha2_eq]
      have halg : a2 ^ 2 * ((u ^ 2 + s ^ 2 / u + t₀) - q') =
          (v ^ 2 + α ^ 2 / v - β) +
          α ^ 2 * b2 / (v * (v - b2)) +
          (4 * b2 * v - 2 * b2 ^ 2 + a2 ^ 2 * t₀) := by
        have hvb_pos : 0 < v - b2 := by linarith only [hc₁, hv_sub_lo]
        dsimp only [q', u, s]
        rw [div_pow, div_pow, ha6]
        field_simp [ha2_pos.ne', hv_pos.ne', hvb_pos.ne']
        ring
      rw [halg]
      have hterm1 : v ^ 2 + α ^ 2 / v - β ≤ 0 := by linarith only [hcs]
      have hterm2 : α ^ 2 * b2 / (v * (v - b2)) ≤
          (32 * (M₄ + 1) ^ 2 * (2 * c₂ + 1) / c₁ ^ 2) * t₀ := by
        have hnum : α ^ 2 * b2 ≤ (M₄ + 1) ^ 2 * t₀ := by
          have hα2 : α ^ 2 ≤ (M₄ + 1) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα_abs 2
          exact mul_le_mul hα2 hb2_le hb2_nn (by positivity)
        have hden : (3 / 16 : ℝ) * c₁ ^ 2 ≤ v * (v - b2) := by
          nlinarith only [hv_lo, hv_sub_lo, hc₁]
        have hden_pos : 0 < (3 / 16 : ℝ) * c₁ ^ 2 := by positivity
        calc α ^ 2 * b2 / (v * (v - b2))
            ≤ ((M₄ + 1) ^ 2 * t₀) / ((3 / 16 : ℝ) * c₁ ^ 2) :=
              div_le_div₀ (by positivity) hnum hden_pos hden
          _ ≤ (32 * (M₄ + 1) ^ 2 * (2 * c₂ + 1) / c₁ ^ 2) * t₀ := by
              rw [div_le_iff₀ hden_pos]
              have hrhs : (32 * (M₄ + 1) ^ 2 * (2 * c₂ + 1) / c₁ ^ 2) * t₀ *
                  ((3 / 16 : ℝ) * c₁ ^ 2) = 6 * (2 * c₂ + 1) * ((M₄ + 1) ^ 2 * t₀) := by
                field_simp [hc₁.ne']; ring
              rw [hrhs]
              have hnn : 0 ≤ (M₄ + 1) ^ 2 * t₀ := by positivity
              nlinarith only [hnn, hc₂_pos]
      have hterm3 : 4 * b2 * v - 2 * b2 ^ 2 + a2 ^ 2 * t₀ ≤ (8 * c₂ + 1) * t₀ := by
        have h1 : 4 * b2 * v ≤ 8 * c₂ * t₀ := by nlinarith only [hb2_nn, hb2_le, hv_hi, hc₂_pos]
        have ha2_sq : a2 ^ 2 ≤ 1 := by nlinarith only [ha2_pos, ha2_le1]
        have h2 : a2 ^ 2 * t₀ ≤ t₀ := by nlinarith only [ha2_sq, ht₀_pos]
        nlinarith only [h1, h2, sq_nonneg b2]
      linarith only [hterm1, hterm2, hterm3]
  have hq_hi : q ≤ 16 * M₄ + 16 * c₂ ^ 2 + 16 * (M₄ + 1) ^ 2 / c₁ + 100 * c₂ + 20 := by
    have hq'_le : q' ≤ 16 * M₄ := by
      dsimp only [q']
      have hnum : β - 6 * a2 * b2 * u - 3 * b2 ^ 2 ≤ M₄ := by
        have h1 : 0 ≤ a2 * b2 * u := by positivity
        nlinarith only [hβ_le, h1, sq_nonneg b2]
      have ha4 : (1 / 16 : ℝ) ≤ a2 ^ 2 := by nlinarith only [ha2_ge]
      rw [div_le_iff₀ (by positivity : 0 < a2 ^ 2)]
      nlinarith only [hnum, ha4, hM₄]
    have hrhs_le : u ^ 2 + s ^ 2 / u + t₀ ≤
        16 * c₂ ^ 2 + 16 * (M₄ + 1) ^ 2 / c₁ + 100 * c₂ + 20 := by
      have hu2 : u ^ 2 ≤ 16 * c₂ ^ 2 := by nlinarith only [hu_pos, hu_hi, hc₂_pos]
      have hs2 : s ^ 2 / u ≤ 16 * (M₄ + 1) ^ 2 / c₁ := by
        have ha3 : (27 / 64 : ℝ) ≤ a2 ^ 3 := by nlinarith only [ha2_ge, sq_nonneg a2]
        have hα2 : α ^ 2 ≤ (M₄ + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα_abs 2
        have hden : (1 / 16 : ℝ) * c₁ ≤ a2 ^ 3 * u := by nlinarith only [ha3, hu_lo, hc₁]
        calc s ^ 2 / u
            = α ^ 2 / (a2 ^ 3 * u) := by
              dsimp only [s]
              rw [div_pow, show (a ^ 3) ^ 2 = a2 ^ 3 by rw [← ha2_eq]; ring, div_div]
          _ ≤ (M₄ + 1) ^ 2 / ((1 / 16 : ℝ) * c₁) :=
              div_le_div₀ (by positivity) hα2 (by positivity) hden
          _ = 16 * (M₄ + 1) ^ 2 / c₁ := by field_simp [hc₁.ne']
      linarith only [hu2, hs2, ht₀_q, hc₂_pos]
    have hrest : 0 ≤ 16 * c₂ ^ 2 + 16 * (M₄ + 1) ^ 2 / c₁ + 100 * c₂ + 20 := by positivity
    exact max_le (by linarith only [hq'_le, hrest]) (by linarith only [hrhs_le, hM₄])
  obtain ⟨μ, hμ_prob, hμ_bd, hm1, hm2, hm3, hm4'⟩ := exists_threePoint_of_moments hu_pos hq_gt
  set μ₀ : Measure ℝ := μ.map (fun x : ℝ ↦ x / Real.sqrt N)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set B₀ : ℝ := 2 * Real.sqrt ((16 * M₄ + 16 * c₂ ^ 2 +
    16 * (M₄ + 1) ^ 2 / c₁ + 100 * c₂ + 20) / (c₁ / 4))
  have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have h2sq_le : 2 * Real.sqrt (q / u) ≤ B₀ := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    exact div_le_div₀ (by positivity) hq_hi (by positivity) hu_lo
  have hμ₀_bd : ∀ᵐ z ∂μ₀, |z| ≤ B₀ / Real.sqrt N := by
    rw [ae_map_iff (by fun_prop) (measurableSet_le continuous_abs.measurable measurable_const)]
    refine hμ_bd.mono fun x hx ↦ ?_
    rw [abs_div, abs_of_pos hsqN_pos]
    exact div_le_div_of_nonneg_right (hx.trans h2sq_le) hsqN_pos.le
  have hmap_pow (k : ℕ) : ∫ z, z ^ k ∂μ₀ = (∫ x, x ^ k ∂μ) / (Real.sqrt N) ^ k := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [div_pow, integral_div]
  have hm₀1 : ∫ z, z ∂μ₀ = 0 := by
    have h := hmap_pow 1; simp only [pow_one] at h; rw [h, hm1, zero_div]
  have hm₀2 : ∫ z, z ^ 2 ∂μ₀ = u / (N : ℝ) := by
    rw [hmap_pow 2, hm2, hsqN2]
  have hm₀3 : ∫ z, z ^ 3 ∂μ₀ = s / (Real.sqrt N) ^ 3 := by
    rw [hmap_pow 3, hm3]
  have hm₀4 : ∫ z, z ^ 4 ∂μ₀ = q / (N : ℝ) ^ 2 := by
    rw [hmap_pow 4, hm4', show Real.sqrt N ^ 4 = (N : ℝ) ^ 2 by
      calc Real.sqrt N ^ 4 = (Real.sqrt N ^ 2) ^ 2 := by ring
        _ = (N : ℝ) ^ 2 := by rw [hsqN2]]
  have hm₀2_raw : ∫ z, z ^ 2 ∂μ₀ =
      ((∫ y, y ^ 2 ∂ν) - (1 - Real.exp (-t₀)) / (N : ℝ)) / Real.exp (-t₀) := by
    rw [hm₀2]; dsimp only [u, v, b2, a2]; field_simp [hN_pos.ne', ha2_pos.ne']
  set v_g : ℝ≥0 := Real.toNNReal ((1 - Real.exp (-t₀)) / (N : ℝ))
  have hv_g_coe : (v_g : ℝ) = b2 / (N : ℝ) := Real.coe_toNNReal _ (div_nonneg hb2_nn hN_pos.le)
  obtain ⟨ht1, ht2, ht3, ht4⟩ := moments_ouConvMeasure (a := a) (v := v_g)
    (div_nonneg hB₀_nn hsqN_pos.le) hμ₀_bd hm₀1
  refine ⟨μ₀, hμ₀_prob, hμ₀_bd, hm₀1, hm₀2_raw, ht1, ?_, ?_, ?_⟩
  · rw [ht2, hm₀2, ha2_eq, hv_g_coe]
    dsimp only [u, v]; field_simp [hN_pos.ne', ha2_pos.ne']; ring
  · rw [ht3, hm₀3]
    dsimp only [s, α]; field_simp [ha_pos.ne', hsqN_pos.ne']
  · rw [ht4, hm₀4, hm₀2, show a ^ 4 = a2 ^ 2 by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2_eq],
      ha2_eq, hv_g_coe]
    have hdiff : a2 ^ 2 * (q / (N : ℝ) ^ 2) + 6 * a2 * (b2 / (N : ℝ)) * (u / (N : ℝ)) +
        3 * (b2 / (N : ℝ)) ^ 2 - ∫ y, y ^ 4 ∂ν = a2 ^ 2 * (q - q') / (N : ℝ) ^ 2 := by
      dsimp only [q', β]
      field_simp [hN_pos.ne', ha2_pos.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg a2) (sub_nonneg.mpr
      (le_max_left _ _))) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right hgap (sq_nonneg _)

private lemma exists_diag_ou_match {c₂ : ℝ} (hc₂ : 0 < c₂) {N : ℕ} (hN : 1 ≤ N)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_q : t₀ ≤ 1 / 4)
    {ν : Measure ℝ}
    (hvar_hi : ∫ y, y ^ 2 ∂ν ≤ 2 * c₂ / (N : ℝ)) :
    ∃ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ ∧
      (∀ᵐ z ∂μ₀, |z| ≤ Real.sqrt (8 * c₂ / 3) / Real.sqrt N) ∧
      (∫ z, z ∂μ₀ = 0) ∧
      (0 ≤ ∫ z, z ^ 2 ∂μ₀ ∧ ∫ z, z ^ 2 ∂μ₀ ≤ (8 * c₂ / 3) / (N : ℝ)) ∧
      (let μ_t := ouConvMeasure (Real.exp (-t₀ / 2))
          (Real.toNNReal (2 * (1 - Real.exp (-t₀)) / (N : ℝ))) μ₀;
        (∫ y, y ∂μ_t = 0) ∧
        |∫ y, y ^ 2 ∂μ_t - ∫ y, y ^ 2 ∂ν| ≤ 2 * t₀ / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN2 : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  set a : ℝ := Real.exp (-t₀ / 2)
  set a2 : ℝ := Real.exp (-t₀)
  set b2 : ℝ := 1 - a2
  have ha2_eq : a ^ 2 = a2 := by dsimp only [a, a2]; rw [sq, ← Real.exp_add]; congr 1; ring
  have ha2_le1 : a2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha2_ge : 3 / 4 ≤ a2 := by linarith [exp_neg_ge_one_sub (t := t₀)]
  have ha2_pos : 0 < a2 := by linarith
  have hb2_nn : 0 ≤ b2 := sub_nonneg.mpr ha2_le1
  have hb2_le : b2 ≤ t₀ := by dsimp only [b2]; linarith [exp_neg_ge_one_sub (t := t₀)]
  set v : ℝ := (N : ℝ) * ∫ y, y ^ 2 ∂ν
  have hv_nn : 0 ≤ v := mul_nonneg hN_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hv_hi : v ≤ 2 * c₂ := by
    dsimp only [v]
    have := mul_le_mul_of_nonneg_left hvar_hi hN_pos.le
    rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
  set u : ℝ := max 0 ((v - 2 * b2) / a2)
  have hu_nn : 0 ≤ u := le_max_left _ _
  have hu_hi : u ≤ 8 * c₂ / 3 := by
    refine max_le (by positivity) ?_
    rw [div_le_iff₀ ha2_pos]; nlinarith
  set r : ℝ := Real.sqrt u / Real.sqrt N
  have hr_nn : 0 ≤ r := by positivity
  set μ₀ : Measure ℝ := twoPointSymMeasure r
  have hμ₀_bd : ∀ᵐ z ∂μ₀, |z| ≤ Real.sqrt (8 * c₂ / 3) / Real.sqrt N := by
    refine ae_abs_le_twoPointSymMeasure ?_
    rw [abs_of_nonneg hr_nn]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hu_hi) hsqN_pos.le
  have hm₀1 : ∫ z, z ∂μ₀ = 0 := by
    rw [integral_twoPointSymMeasure]; simp only [smul_eq_mul]; ring
  have hm₀2 : ∫ z, z ^ 2 ∂μ₀ = u / (N : ℝ) := by
    rw [integral_twoPointSymMeasure]
    simp only [smul_eq_mul, neg_sq]
    have hr2 : r ^ 2 = u / (N : ℝ) := by
      dsimp only [r]; rw [div_pow, Real.sq_sqrt hu_nn, hsqN2]
    linarith [hr2]
  set v_g : ℝ≥0 := Real.toNNReal (2 * (1 - Real.exp (-t₀)) / (N : ℝ))
  have hv_g_coe : (v_g : ℝ) = 2 * b2 / (N : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg zero_le_two hb2_nn) hN_pos.le)
  obtain ⟨ht1, ht2, _, _⟩ := moments_ouConvMeasure (a := a) (v := v_g)
    (by positivity) hμ₀_bd hm₀1
  refine ⟨μ₀, inferInstance, hμ₀_bd, hm₀1,
    ⟨by rw [hm₀2]; positivity, by rw [hm₀2]; exact div_le_div_of_nonneg_right hu_hi hN_pos.le⟩,
    ht1, ?_⟩
  rw [ht2, hm₀2, ha2_eq, hv_g_coe]
  have hdiff : a2 * (u / (N : ℝ)) + 2 * b2 / (N : ℝ) - ∫ y, y ^ 2 ∂ν =
      (a2 * u + 2 * b2 - v) / (N : ℝ) := by
    dsimp only [v]; field_simp [hN_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hN_pos]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  rcases le_total 0 ((v - 2 * b2) / a2) with h | h
  · have hu_eq : u = (v - 2 * b2) / a2 := max_eq_right h
    rw [hu_eq, mul_div_cancel₀ _ ha2_pos.ne']
    have h0 : v - 2 * b2 + 2 * b2 - v = 0 := by ring
    rw [h0, abs_zero]; linarith
  · have hu_eq : u = 0 := max_eq_left h
    have hv_le : v ≤ 2 * b2 := by
      have := (div_nonpos_iff.mp h).resolve_left (fun hc ↦ not_lt_of_ge hc.2 ha2_pos)
      linarith [this.1]
    rw [hu_eq, mul_zero, zero_add, abs_of_nonneg (by linarith)]
    linarith

/-- **Uniform three-moment OU matching ensemble**: for any real symmetric generalized Wigner
product law `ν` with uniform fourth moment `≤ M₄` and any `t₀ ∈ (0, min (1 / 4) (c₁ / 8)]`, there
exists a bounded centered base product law `μ₀` such that:
1. along the entire OU trajectory `t ∈ [0, t₀]`, `ouFlowEntryMeasure N t p (μ₀ p)` is uniformly
   sub-Gaussian with parameter `C_K / N`, centered, has off-diagonal variances in
   `[(c₁ / 6) / N, (3 c₂ + 2) / N]`, row-sum variance error `≤ (2 c₃ + 3 c₂ + 3) / N`, and bounded
   third and fifth absolute moments;
2. at `t = t₀`, it matches `ν` in moments `1, 2, 3` off the diagonal exactly, matches the fourth
   off-diagonal moment within `C_match * t₀ / N²`, and matches the diagonal variance within
   `2 t₀ / N`. -/
theorem exists_ou_matched_ensemble {c₁ c₂ c₃ M₄ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hM₄ : 0 < M₄) :
    ∃ (B₀ C_K C_match C_3 C_5 : ℝ),
      0 < B₀ ∧ 0 < C_K ∧ 0 < C_match ∧ 0 < C_3 ∧ 0 < C_5 ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {t₀ : ℝ}, 0 < t₀ → t₀ ≤ min (1 / 4) (c₁ / 8) →
        ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
          [∀ p, IsProbabilityMeasure (ν p)],
        (∀ p, ∫ y, y ∂(ν p) = 0) →
        (∀ p, p.val.1 ≠ p.val.2 → c₁ / (2 * (N : ℝ)) ≤ ∫ y, y ^ 2 ∂(ν p)) →
        (∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ 2 * c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (∀ p, MemLp id 4 (ν p)) →
        (∀ p, ∫ y, |Real.sqrt N * y| ^ 4 ∂(ν p) ≤ M₄) →
        ∃ μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ,
          (∀ p, IsProbabilityMeasure (μ₀ p)) ∧
          (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) ∧
          (∀ p, ∫ z, z ∂(μ₀ p) = 0) ∧
          (∀ (t : ℝ), 0 ≤ t → t ≤ t₀ →
            let μ_t := fun p ↦ ouFlowEntryMeasure N t p (μ₀ p);
            (∀ p, HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) (μ_t p)) ∧
            (∀ p, ∫ y, y ∂(μ_t p) = 0) ∧
            (∀ i j : Fin N, i ≠ j →
              (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t (upperIdx i j))) ∧
            (∀ i j : Fin N,
              ∫ y, y ^ 2 ∂(μ_t (upperIdx i j)) ≤ (3 * c₂ + 2) / (N : ℝ)) ∧
            (∀ i : Fin N,
              |∑ j : Fin N, (∫ y, y ^ 2 ∂(μ_t (upperIdx i j))) - 1| ≤
                (2 * c₃ + 3 * c₂ + 3) / (N : ℝ)) ∧
            (∀ p, ∫ y, |y| ^ 3 ∂(μ_t p) ≤ C_3 / (Real.sqrt N) ^ 3) ∧
            (∀ p, ∫ y, |y| ^ 5 ∂(μ_t p) ≤ C_5 / (Real.sqrt N) ^ 5)) ∧
          (let μ_t₀ := fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p);
            (∀ p, p.val.1 ≠ p.val.2 →
              (∫ y, y ∂(μ_t₀ p) = 0) ∧
              (∫ y, y ^ 2 ∂(μ_t₀ p) = ∫ y, y ^ 2 ∂(ν p)) ∧
              (∫ y, y ^ 3 ∂(μ_t₀ p) = ∫ y, y ^ 3 ∂(ν p)) ∧
              |∫ y, y ^ 4 ∂(μ_t₀ p) - ∫ y, y ^ 4 ∂(ν p)| ≤ C_match * t₀ / (N : ℝ) ^ 2) ∧
            (∀ p, p.val.1 = p.val.2 →
              (∫ y, y ∂(μ_t₀ p) = 0) ∧
              |∫ y, y ^ 2 ∂(μ_t₀ p) - ∫ y, y ^ 2 ∂(ν p)| ≤ 2 * t₀ / (N : ℝ))) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set B_off : ℝ := 2 * Real.sqrt ((16 * M₄ + 16 * c₂ ^ 2 +
    16 * (M₄ + 1) ^ 2 / c₁ + 100 * c₂ + 20) / (c₁ / 4))
  set B_diag : ℝ := Real.sqrt (8 * c₂ / 3)
  set B₀ : ℝ := max B_off B_diag + 1
  set C_K : ℝ := B₀ ^ 2 + 2
  set C_match : ℝ := 32 * (M₄ + 1) ^ 2 * (2 * c₂ + 1) / c₁ ^ 2 + 8 * c₂ + 1
  set C_3 : ℝ := 4 * (B₀ ^ 3 + 32)
  set C_5 : ℝ := 16 * (B₀ ^ 5 + 15360)
  have hB₀_pos : 0 < B₀ := by
    have : 0 ≤ max B_off B_diag := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
    dsimp only [B₀]; linarith
  refine ⟨B₀, C_K, C_match, C_3, C_5, hB₀_pos, by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro N hN t₀ ht₀_pos ht₀_le ν _ hmean hvar_lo hvar_hi hrow h4 hm4
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN2 : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have ht₀_q : t₀ ≤ 1 / 4 := ht₀_le.trans (min_le_left _ _)
  have ht₀_c : t₀ ≤ c₁ / 8 := ht₀_le.trans (min_le_right _ _)
  have hdiag (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :=
    exists_diag_ou_match hc₂_pos hN ht₀_pos ht₀_q (hvar_hi p)
  have hoff (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (hne : p.val.1 ≠ p.val.2) :=
    exists_offdiag_ou_match hc₁ hc₂ hM₄ hN ht₀_pos ht₀_le (hmean p) (hvar_lo p hne)
      (hvar_hi p) (h4 p) (hm4 p)
  let μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ := fun p ↦
    if h : p.val.1 = p.val.2 then Classical.choose (hdiag p)
    else Classical.choose (hoff p h)
  have hμ₀_prob (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : IsProbabilityMeasure (μ₀ p) := by
    dsimp only [μ₀]; split_ifs with h
    · exact (Classical.choose_spec (hdiag p)).1
    · exact (Classical.choose_spec (hoff p h)).1
  have hμ₀_bd (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N := by
    dsimp only [μ₀]; split_ifs with h
    · refine (Classical.choose_spec (hdiag p)).2.1.mono fun z hz ↦ hz.trans ?_
      refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
      have h1 : B_diag ≤ max B_off B_diag := le_max_right _ _
      dsimp only [B₀]; linarith only [h1]
    · refine (Classical.choose_spec (hoff p h)).2.1.mono fun z hz ↦ hz.trans ?_
      refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
      have h1 : B_off ≤ max B_off B_diag := le_max_left _ _
      change B_off ≤ B₀
      dsimp only [B₀]; linarith only [h1]
  have hμ₀_mean (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ∫ z, z ∂(μ₀ p) = 0 := by
    dsimp only [μ₀]; split_ifs with h
    · exact (Classical.choose_spec (hdiag p)).2.2.1
    · exact (Classical.choose_spec (hoff p h)).2.2.1
  have hμ₀_var_off (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (hne : p.val.1 ≠ p.val.2) :
      ∫ z, z ^ 2 ∂(μ₀ p) =
        ((∫ y, y ^ 2 ∂(ν p)) - (1 - Real.exp (-t₀)) / (N : ℝ)) / Real.exp (-t₀) := by
    dsimp only [μ₀]; simp only [hne, ↓reduceDIte]
    exact (Classical.choose_spec (hoff p hne)).2.2.2.1
  have hμ₀_var_diag (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (heq : p.val.1 = p.val.2) :
      0 ≤ ∫ z, z ^ 2 ∂(μ₀ p) ∧ ∫ z, z ^ 2 ∂(μ₀ p) ≤ (8 * c₂ / 3) / (N : ℝ) := by
    dsimp only [μ₀]; simp only [heq, ↓reduceDIte]
    exact (Classical.choose_spec (hdiag p)).2.2.2.1
  refine ⟨μ₀, hμ₀_prob, hμ₀_bd, hμ₀_mean, ?_, ?_⟩
  · intro t ht htt₀
    set a : ℝ := Real.exp (-t / 2)
    set a2 : ℝ := Real.exp (-t)
    set b2 : ℝ := 1 - a2
    set a₀2 : ℝ := Real.exp (-t₀)
    set b₀2 : ℝ := 1 - a₀2
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_le1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ha2_eq : a ^ 2 = a2 := by dsimp only [a, a2]; rw [sq, ← Real.exp_add]; congr 1; ring
    have ha2_le1 : a2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ha₀2_ge : 3 / 4 ≤ a₀2 := by linarith [exp_neg_ge_one_sub (t := t₀)]
    have ha₀2_pos : 0 < a₀2 := by linarith
    have ha2_ge : a₀2 ≤ a2 := Real.exp_le_exp.mpr (by linarith)
    have ha2_ge34 : 3 / 4 ≤ a2 := ha₀2_ge.trans ha2_ge
    have hb2_nn : 0 ≤ b2 := sub_nonneg.mpr ha2_le1
    have hb2_le1 : b2 ≤ 1 := by dsimp only [b2]; linarith [Real.exp_pos (-t)]
    have hb₀2_le : b₀2 ≤ t₀ := by dsimp only [b₀2]; linarith [exp_neg_ge_one_sub (t := t₀)]
    have hvg_nn (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        0 ≤ (if p.val.1 = p.val.2 then (2 : ℝ) else 1) * (1 - Real.exp (-t)) / (N : ℝ) :=
      div_nonneg (mul_nonneg (by split_ifs <;> norm_num) hb2_nn) hN_pos.le
    have hmom_t (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        (∫ y, y ∂ouFlowEntryMeasure N t p (μ₀ p) = 0) ∧
        (∫ y, y ^ 2 ∂ouFlowEntryMeasure N t p (μ₀ p) =
          a2 * (∫ z, z ^ 2 ∂(μ₀ p)) +
            (if p.val.1 = p.val.2 then 2 else 1) * b2 / (N : ℝ)) := by
      have _ : IsProbabilityMeasure (μ₀ p) := hμ₀_prob p
      rw [ouFlowEntryMeasure_def]
      obtain ⟨h1, h2, _, _⟩ := moments_ouConvMeasure (div_nonneg hB₀_pos.le hsqN_pos.le)
        (hμ₀_bd p) (hμ₀_mean p)
      exact ⟨h1, by rw [h2, ha2_eq, Real.coe_toNNReal _ (hvg_nn p)]⟩
    refine ⟨?_, fun p ↦ (hmom_t p).1, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      dsimp only
      have _ : IsProbabilityMeasure (μ₀ p) := hμ₀_prob p
      have hsg₀ := hasSubgaussianMGF_of_ae_abs_le_and_mean_zero
        (div_nonneg hB₀_pos.le hsqN_pos.le) (hμ₀_bd p) (hμ₀_mean p)
      rw [ouFlowEntryMeasure_def]
      have hsg := hasSubgaussianMGF_ouConvMeasure (a := a)
        (v := Real.toNNReal ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / (N : ℝ)))
        hsg₀
      refine ⟨hsg.integrable_exp_mul, fun ξ ↦ (hsg.mgf_le ξ).trans (Real.exp_le_exp.mpr ?_)⟩
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ξ)) zero_le_two
      rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg a),
        Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (hvg_nn p),
        Real.coe_toNNReal _ (by positivity)]
      rw [ha2_eq, div_pow, hsqN2]
      have h1 : a2 * (B₀ ^ 2 / (N : ℝ)) ≤ B₀ ^ 2 / (N : ℝ) :=
        mul_le_of_le_one_left (by positivity) ha2_le1
      have h2 : (if p.val.1 = p.val.2 then (2 : ℝ) else 1) * (1 - Real.exp (-t)) / (N : ℝ) ≤
          2 / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        split_ifs <;> nlinarith [hb2_nn, hb2_le1]
      dsimp only [C_K]
      rw [add_div]
      linarith only [h1, h2]
    · intro i j hij
      dsimp only
      have hne : (upperIdx i j).val.1 ≠ (upperIdx i j).val.2 := by
        rw [upperIdx_def]; split_ifs <;> [exact hij; exact hij.symm]
      rw [(hmom_t (upperIdx i j)).2, hμ₀_var_off _ hne]
      simp only [hne, ↓reduceIte, one_mul]
      have hv_lo : c₁ / (2 * (N : ℝ)) ≤ ∫ y, y ^ 2 ∂(ν (upperIdx i j)) := hvar_lo _ hne
      have hu_lo : (c₁ / 4) / (N : ℝ) ≤
          ((∫ y, y ^ 2 ∂(ν (upperIdx i j))) - b₀2 / (N : ℝ)) / a₀2 := by
        rw [le_div_iff₀ ha₀2_pos]
        have hsub : (3 / 8 : ℝ) * c₁ / (N : ℝ) ≤
            (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - b₀2 / (N : ℝ) := by
          have hb_div : b₀2 / (N : ℝ) ≤ (c₁ / 8) / (N : ℝ) :=
            div_le_div_of_nonneg_right (hb₀2_le.trans ht₀_c) hN_pos.le
          have h1 : (3 / 8 : ℝ) * c₁ / (N : ℝ) = c₁ / (2 * (N : ℝ)) - (c₁ / 8) / (N : ℝ) := by
            field_simp [hN_pos.ne']; ring
          linarith only [hv_lo, hb_div, h1]
        have h2 : (c₁ / 4) / (N : ℝ) * a₀2 ≤ (3 / 8 : ℝ) * c₁ / (N : ℝ) := by
          have ha01 : a₀2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hstep : (c₁ / 4) / (N : ℝ) * a₀2 ≤ (c₁ / 4) / (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ha01 (by positivity)
          have hstep2 : (c₁ / 4) / (N : ℝ) ≤ (3 / 8 : ℝ) * c₁ / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hc₁]) hN_pos.le
          linarith only [hstep, hstep2]
        exact h2.trans hsub
      have hterm1 : (c₁ / 6) / (N : ℝ) ≤
          a2 * (((∫ y, y ^ 2 ∂(ν (upperIdx i j))) - b₀2 / (N : ℝ)) / a₀2) := by
        calc (c₁ / 6) / (N : ℝ)
            ≤ (3 / 4 : ℝ) * ((c₁ / 4) / (N : ℝ)) := by
              rw [show (3 / 4 : ℝ) * ((c₁ / 4) / (N : ℝ)) = (3 / 16 : ℝ) * c₁ / (N : ℝ) by ring]
              exact div_le_div_of_nonneg_right (by linarith only [hc₁]) hN_pos.le
          _ ≤ a2 * (((∫ y, y ^ 2 ∂(ν (upperIdx i j))) - b₀2 / (N : ℝ)) / a₀2) :=
              mul_le_mul ha2_ge34 hu_lo (by positivity) (by linarith only [ha2_ge34])
      have hterm2 : 0 ≤ b2 / (N : ℝ) := by positivity
      linarith only [hterm1, hterm2]
    · intro i j
      dsimp only
      rw [(hmom_t (upperIdx i j)).2]
      have hvar_u : ∫ z, z ^ 2 ∂(μ₀ (upperIdx i j)) ≤ (8 * c₂ / 3) / (N : ℝ) := by
        by_cases h : (upperIdx i j).val.1 = (upperIdx i j).val.2
        · exact (hμ₀_var_diag _ h).2
        · rw [hμ₀_var_off _ h, div_le_iff₀ ha₀2_pos]
          have h1 : ∫ y, y ^ 2 ∂(ν (upperIdx i j)) ≤ 2 * c₂ / (N : ℝ) := hvar_hi _
          have h2 : 0 ≤ b₀2 / (N : ℝ) := div_nonneg (sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (by linarith))) hN_pos.le
          have h3 : (2 * c₂) / (N : ℝ) ≤ (8 * c₂ / 3) / (N : ℝ) * a₀2 := by
            have h4 : 2 * c₂ ≤ (8 * c₂ / 3) * a₀2 := by nlinarith only [ha₀2_ge, hc₂_pos]
            calc 2 * c₂ / (N : ℝ) ≤ (8 * c₂ / 3 * a₀2) / (N : ℝ) :=
                  div_le_div_of_nonneg_right h4 hN_pos.le
              _ = (8 * c₂ / 3) / (N : ℝ) * a₀2 := by ring
          linarith only [h1, h2, h3]
      have h1 : a2 * (∫ z, z ^ 2 ∂(μ₀ (upperIdx i j))) ≤ (8 * c₂ / 3) / (N : ℝ) :=
        (mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) ha2_le1).trans hvar_u
      have h2 : (if (upperIdx i j).val.1 =
          (upperIdx i j).val.2 then (2 : ℝ) else 1) * b2 / (N : ℝ) ≤
          2 / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        split_ifs <;> nlinarith only [hb2_nn, hb2_le1]
      have h3 : (8 * c₂ / 3) / (N : ℝ) + 2 / (N : ℝ) ≤ (3 * c₂ + 2) / (N : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hc₂_pos]) hN_pos.le
      linarith only [h1, h2, h3]
    · intro i
      dsimp only
      set θ : ℝ := a2 / a₀2
      have hθ_ge1 : 1 ≤ θ := (one_le_div ha₀2_pos).mpr ha2_ge
      have hθ_le : θ ≤ 4 / 3 := by dsimp only [θ]; rw [div_le_iff₀ ha₀2_pos]; linarith
      have hoff_id (j : Fin N) (hji : j ≠ i) :
          ∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i j) (μ₀ (upperIdx i j)) =
            θ * (∫ y, y ^ 2 ∂(ν (upperIdx i j))) + (1 - θ) / (N : ℝ) := by
        have hne : (upperIdx i j).val.1 ≠ (upperIdx i j).val.2 := by
          rw [upperIdx_def]; split_ifs <;> [exact hji.symm; exact hji]
        rw [(hmom_t (upperIdx i j)).2, hμ₀_var_off _ hne]
        simp only [hne, ↓reduceIte, one_mul]
        dsimp only [θ, b2, b₀2]; field_simp [hN_pos.ne', ha₀2_pos.ne']; ring
      have hsum_split :
          (∑ j : Fin N, ∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i j) (μ₀ (upperIdx i j))) -
            1 =
          θ * ((∑ j : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1) +
          ((∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i i) (μ₀ (upperIdx i i))) -
            θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i)))) +
          (θ - 1) / (N : ℝ) := by
        have hs1 := Finset.add_sum_erase Finset.univ
          (fun j : Fin N ↦
            ∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i j) (μ₀ (upperIdx i j)))
          (Finset.mem_univ i)
        have hs2 := Finset.add_sum_erase Finset.univ
          (fun j : Fin N ↦ ∫ y, y ^ 2 ∂(ν (upperIdx i j))) (Finset.mem_univ i)
        have hcongr : ∑ j ∈ Finset.univ.erase i,
            ∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i j) (μ₀ (upperIdx i j)) =
            ∑ j ∈ Finset.univ.erase i,
              (θ * (∫ y, y ^ 2 ∂(ν (upperIdx i j))) + (1 - θ) / (N : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ hoff_id j (Finset.mem_erase.mp hj).1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one] at hcongr
        have hconst : ((N : ℝ) - 1) * ((1 - θ) / (N : ℝ)) = (1 - θ) + (θ - 1) / (N : ℝ) := by
          field_simp [hN_pos.ne']; ring
        rw [hconst] at hcongr
        have hmul2 := congr_arg (fun z : ℝ ↦ θ * z) hs2
        rw [mul_add] at hmul2
        linarith only [hs1, hmul2, hcongr]
      rw [hsum_split]
      have hdiag_nn : 0 ≤ ∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i i)
          (μ₀ (upperIdx i i)) := integral_nonneg fun _ ↦ sq_nonneg _
      have hdiag_hi : ∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i i) (μ₀ (upperIdx i i)) ≤
          (8 * c₂ / 3 + 2) / (N : ℝ) := by
        rw [(hmom_t (upperIdx i i)).2]
        have heq : (upperIdx i i).val.1 = (upperIdx i i).val.2 := by rw [upperIdx_def]; simp
        simp only [heq, ↓reduceIte]
        have hu := (hμ₀_var_diag (upperIdx i i) heq).2
        have h1 : a2 * (∫ z, z ^ 2 ∂(μ₀ (upperIdx i i))) ≤ (8 * c₂ / 3) / (N : ℝ) :=
          (mul_le_of_le_one_left (hμ₀_var_diag _ heq).1 ha2_le1).trans hu
        have h2 : 2 * b2 / (N : ℝ) ≤ 2 / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hb2_le1]) hN_pos.le
        rw [add_div]; linarith only [h1, h2]
      have hνii_nn : 0 ≤ θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i))) :=
        mul_nonneg (by linarith only [hθ_ge1]) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hνii_hi : θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i))) ≤ (8 * c₂ / 3) / (N : ℝ) := by
        calc θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i)))
            ≤ (4 / 3 : ℝ) * (2 * c₂ / (N : ℝ)) :=
              mul_le_mul hθ_le (hvar_hi _) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = (8 * c₂ / 3) / (N : ℝ) := by ring
      have h1 : |θ * ((∑ j : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1)| ≤
          (4 / 3 : ℝ) * c₃ / (N : ℝ) := by
        rw [abs_mul, abs_of_pos (by linarith only [hθ_ge1] : 0 < θ)]
        calc θ * |∑ j : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1|
            ≤ (4 / 3 : ℝ) * (c₃ / (N : ℝ)) :=
              mul_le_mul hθ_le (hrow i) (abs_nonneg _) (by positivity)
          _ = (4 / 3 : ℝ) * c₃ / (N : ℝ) := by ring
      have h2 : |(∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i i) (μ₀ (upperIdx i i))) -
          θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i)))| ≤ (8 * c₂ / 3 + 2) / (N : ℝ) := by
        have hdiv : (8 * c₂ / 3) / (N : ℝ) ≤ (8 * c₂ / 3 + 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hN_pos.le
        exact abs_le.mpr ⟨by linarith only [hdiag_nn, hνii_hi, hdiv],
          by linarith only [hdiag_hi, hνii_nn]⟩
      have h3 : |(θ - 1) / (N : ℝ)| ≤ (1 / 3 : ℝ) / (N : ℝ) := by
        rw [abs_of_nonneg (div_nonneg (by linarith only [hθ_ge1]) hN_pos.le)]
        exact div_le_div_of_nonneg_right (by linarith only [hθ_le]) hN_pos.le
      calc |θ * ((∑ j : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1) +
              ((∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i i) (μ₀ (upperIdx i i))) -
                θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i)))) + (θ - 1) / (N : ℝ)|
          ≤ |θ * ((∑ j : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1)| +
            |(∫ y, y ^ 2 ∂ouFlowEntryMeasure N t (upperIdx i i) (μ₀ (upperIdx i i))) -
              θ * (∫ y, y ^ 2 ∂(ν (upperIdx i i)))| + |(θ - 1) / (N : ℝ)| := by
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (4 / 3 : ℝ) * c₃ / (N : ℝ) + (8 * c₂ / 3 + 2) / (N : ℝ) + (1 / 3 : ℝ) / (N : ℝ) := by
              linarith only [h1, h2, h3]
        _ ≤ (2 * c₃ + 3 * c₂ + 3) / (N : ℝ) := by
              rw [← add_div, ← add_div]
              exact div_le_div_of_nonneg_right (by linarith only [hc₃, hc₂_pos]) hN_pos.le
    · intro p
      dsimp only
      have _ : IsProbabilityMeasure (μ₀ p) := hμ₀_prob p
      rw [ouFlowEntryMeasure_def]
      have h := (abs_moments_ouConvMeasure_le (a := a)
        (v := Real.toNNReal ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / (N : ℝ)))
        (div_nonneg hB₀_pos.le hsqN_pos.le) (hμ₀_bd p)).1
      rw [Real.coe_toNNReal _ (hvg_nn p)] at h
      refine h.trans ?_
      have h1 : |a| ^ 3 * (B₀ / Real.sqrt N) ^ 3 ≤ B₀ ^ 3 / (Real.sqrt N) ^ 3 := by
        rw [abs_of_pos ha_pos, div_pow]
        have ha3 : a ^ 3 ≤ 1 := by
          have : a ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ ha_pos.le ha_le1 3
          simpa using this
        exact mul_le_of_le_one_left (by positivity) ha3
      have hv_le : ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) * (1 - Real.exp (-t)) / (N : ℝ)) ≤
          4 / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        split_ifs <;> nlinarith only [hb2_nn, hb2_le1]
      have h2 : (Real.sqrt ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) *
          (1 - Real.exp (-t)) / (N : ℝ))) ^ 3 ≤ 8 / (Real.sqrt N) ^ 3 := by
        have hsq : Real.sqrt ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) *
            (1 - Real.exp (-t)) / (N : ℝ)) ≤ 2 / Real.sqrt N := by
          calc Real.sqrt _ ≤ Real.sqrt (4 / (N : ℝ)) := Real.sqrt_le_sqrt hv_le
            _ = Real.sqrt 4 / Real.sqrt N := Real.sqrt_div (by norm_num) _
            _ = 2 / Real.sqrt N := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3
        rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] at h3
        exact h3
      dsimp only [C_3]
      calc 4 * (|a| ^ 3 * (B₀ / Real.sqrt N) ^ 3 +
              4 * Real.sqrt ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / ↑N) ^ 3)
          ≤ 4 * (B₀ ^ 3 / Real.sqrt N ^ 3 + 4 * (8 / Real.sqrt N ^ 3)) := by
            have := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4))
            exact mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 4 * (B₀ ^ 3 + 32) / Real.sqrt N ^ 3 := by ring
    · intro p
      dsimp only
      have _ : IsProbabilityMeasure (μ₀ p) := hμ₀_prob p
      rw [ouFlowEntryMeasure_def]
      have h := (abs_moments_ouConvMeasure_le (a := a)
        (v := Real.toNNReal ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / (N : ℝ)))
        (div_nonneg hB₀_pos.le hsqN_pos.le) (hμ₀_bd p)).2
      rw [Real.coe_toNNReal _ (hvg_nn p)] at h
      refine h.trans ?_
      have h1 : |a| ^ 5 * (B₀ / Real.sqrt N) ^ 5 ≤ B₀ ^ 5 / (Real.sqrt N) ^ 5 := by
        rw [abs_of_pos ha_pos, div_pow]
        have ha5 : a ^ 5 ≤ 1 := by
          have : a ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ ha_pos.le ha_le1 5
          simpa using this
        exact mul_le_of_le_one_left (by positivity) ha5
      have hv_le : ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) * (1 - Real.exp (-t)) / (N : ℝ)) ≤
          4 / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        split_ifs <;> nlinarith only [hb2_nn, hb2_le1]
      have h2 : (Real.sqrt ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) *
          (1 - Real.exp (-t)) / (N : ℝ))) ^ 5 ≤ 32 / (Real.sqrt N) ^ 5 := by
        have hsq : Real.sqrt ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) *
            (1 - Real.exp (-t)) / (N : ℝ)) ≤ 2 / Real.sqrt N := by
          calc Real.sqrt _ ≤ Real.sqrt (4 / (N : ℝ)) := Real.sqrt_le_sqrt hv_le
            _ = Real.sqrt 4 / Real.sqrt N := Real.sqrt_div (by norm_num) _
            _ = 2 / Real.sqrt N := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 5
        rw [div_pow, show (2 : ℝ) ^ 5 = 32 by norm_num] at h5
        exact h5
      dsimp only [C_5]
      calc 16 * (|a| ^ 5 * (B₀ / Real.sqrt N) ^ 5 +
              480 * Real.sqrt ((if p.val.1 = p.val.2 then 2 else 1) * (1 - Real.exp (-t)) / ↑N) ^ 5)
          ≤ 16 * (B₀ ^ 5 / Real.sqrt N ^ 5 + 480 * (32 / Real.sqrt N ^ 5)) := by
            have := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 480))
            exact mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 16 * (B₀ ^ 5 + 15360) / Real.sqrt N ^ 5 := by ring
  · constructor
    · intro p hne
      have hspec := (Classical.choose_spec (hoff p hne)).2.2.2.2
      have hrew : ouFlowEntryMeasure N t₀ p (μ₀ p) =
          ouConvMeasure (Real.exp (-t₀ / 2))
            (Real.toNNReal ((1 - Real.exp (-t₀)) / (N : ℝ))) (Classical.choose (hoff p hne)) := by
        rw [ouFlowEntryMeasure_def]
        dsimp only [μ₀]
        simp only [hne, ↓reduceDIte, ↓reduceIte, one_mul]
      simpa only [hrew] using hspec
    · intro p heq
      have hspec := (Classical.choose_spec (hdiag p)).2.2.2.2
      have hrew : ouFlowEntryMeasure N t₀ p (μ₀ p) =
          ouConvMeasure (Real.exp (-t₀ / 2))
            (Real.toNNReal (2 * (1 - Real.exp (-t₀)) / (N : ℝ))) (Classical.choose (hdiag p)) := by
        rw [ouFlowEntryMeasure_def]
        dsimp only [μ₀]
        simp only [heq, ↓reduceDIte, ↓reduceIte]
      simpa only [hrew] using hspec

end ProbabilityTheory
