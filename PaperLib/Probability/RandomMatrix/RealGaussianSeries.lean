module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianSeries
public import PaperLib.Probability.RandomMatrix.Hermitization
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Real-Coefficient Complex Matrix Gaussian Series: Concentration and Moments

Exponential moment bounds, Tropp's upper and lower operator-norm tail inequalities,
polylogarithmic fourth-moment bounds, and sharpness witnesses for rectangular complex matrix
Gaussian series `∑ k, (g k : ℂ) • A k` driven by independent standard real normal random
variables `g k ~ N(0, 1)`.

## Main declarations

* `ProbabilityTheory.realGaussianMatrixSeries`,
  `ProbabilityTheory.realGaussianSeriesMeasure`: the real-coefficient complex matrix Gaussian series
  `∑ k, (g k : ℂ) • A k` and its i.i.d. standard normal product law `⨂ k, N(0, 1)` on `ι → ℝ`,
  with `_def`, `@[simp, grind =] _apply`, `IsProbabilityMeasure`, and `L^p` operator-norm
  integrability (`integrable_opNorm_realGaussianMatrixSeries`,
  `integrable_opNorm_pow_realGaussianMatrixSeries`).
* `ProbabilityTheory.integrable_exp_mul_opNorm_realGaussianMatrixSeries`,
  `ProbabilityTheory.integral_exp_mul_opNorm_realGaussianMatrixSeries_le`: Laplace transform
  (exponential moment) integrability and bound
  `𝔼[exp(θ ‖Z(g)‖)] ≤ (|m| + |n|) exp((θ² / 2) v(A))` via Girko hermitization and complex
  probabilistic Lieb concavity.
* `ProbabilityTheory.measureReal_opNorm_realGaussianMatrixSeries_gt_le`,
  `ProbabilityTheory.measureReal_opNorm_realGaussianMatrixSeries_ge_le`,
  `ProbabilityTheory.one_sub_le_measureReal_opNorm_realGaussianMatrixSeries_le`,
  `ProbabilityTheory.measureReal_opNorm_realGaussianMatrixSeries_fin_gt_le`,
  `ProbabilityTheory.measureReal_opNorm_realGaussianMatrixSeries_square_gt_le`: Tropp's upper and
  lower tail bounds `P(‖Z(g)‖ > l) ≤ (|m| + |n|) exp(-l² / (2 v(A)))` and square `r × r`
  specializations.
* `ProbabilityTheory.integral_opNorm_pow_four_realGaussianMatrixSeries_le`,
  `ProbabilityTheory.exists_integral_opNorm_pow_four_realGaussianMatrixSeries_le`: polylogarithmic
  fourth-moment bound `𝔼[‖Z(g)‖⁴] ≤ (16 + 32 / (log 2)²) c² (log(|m| + |n|))⁴` when
  `v(A) ≤ c log(|m| + |n|)`.
* `ProbabilityTheory.exists_realGaussianMatrixSeries_fin_two_witness`,
  `ProbabilityTheory.counterexample_realGaussianMatrixSeries_missing_two`: concrete `Fin 2`
  non-vacuity witness and sharpness counterexample showing the factor `2` in the denominator
  `2 v(A)` cannot be omitted.

## References

* Albert Senen-Cerda, *The suboptimality ratio of projective measurements restricted to low-rank
  subspaces*, arXiv:2412.12413 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Real-Coefficient Complex Matrix Gaussian Series and Moment Integrability -/

section SeriesDefs

variable {m n ι : Type*}

/-- The rectangular complex matrix series `∑ k, (g k : ℂ) • A k` associated with a finite family
`A : ι → Matrix m n ℂ` and real scalar coefficients `g : ι → ℝ`. -/
def realGaussianMatrixSeries [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℝ) : Matrix m n ℂ :=
  ∑ k, (g k : ℂ) • A k

/-- Definitional expansion of `ProbabilityTheory.realGaussianMatrixSeries`. -/
theorem realGaussianMatrixSeries_def [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℝ) :
    realGaussianMatrixSeries A g = ∑ k, (g k : ℂ) • A k :=
  (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.realGaussianMatrixSeries`. -/
@[simp, grind =]
theorem realGaussianMatrixSeries_apply [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℝ)
    (i : m) (j : n) :
    realGaussianMatrixSeries A g i j = ∑ k, (g k : ℂ) * A k i j := by
  simp [realGaussianMatrixSeries_def, Matrix.sum_apply]

/-- At `g = 0`, `realGaussianMatrixSeries A 0` vanishes. -/
@[simp, grind =]
theorem realGaussianMatrixSeries_zero [Fintype ι] (A : ι → Matrix m n ℂ) :
    realGaussianMatrixSeries A 0 = 0 := by
  simp [realGaussianMatrixSeries_def]

/-- For the zero matrix family, `realGaussianMatrixSeries 0 g` vanishes. -/
@[simp, grind =]
theorem realGaussianMatrixSeries_zero_left [Fintype ι] (g : ι → ℝ) :
    realGaussianMatrixSeries (0 : ι → Matrix m n ℂ) g = 0 := by
  simp [realGaussianMatrixSeries_def]

/-- Negating the real coefficient vector negates `realGaussianMatrixSeries`. -/
@[simp, grind =]
theorem realGaussianMatrixSeries_neg [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℝ) :
    realGaussianMatrixSeries A (-g) = -realGaussianMatrixSeries A g := by
  simp [realGaussianMatrixSeries_def, Finset.sum_neg_distrib]

/-- Additivity of `realGaussianMatrixSeries` in the real coefficient vector. -/
theorem realGaussianMatrixSeries_add [Fintype ι] (A : ι → Matrix m n ℂ) (g h : ι → ℝ) :
    realGaussianMatrixSeries A (g + h) =
      realGaussianMatrixSeries A g + realGaussianMatrixSeries A h := by
  simp [realGaussianMatrixSeries_def, add_smul, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `realGaussianMatrixSeries`. -/
theorem realGaussianMatrixSeries_smul [Fintype ι] (A : ι → Matrix m n ℂ) (c : ℝ) (g : ι → ℝ) :
    realGaussianMatrixSeries A (c • g) = c • realGaussianMatrixSeries A g := by
  ext i j
  simp [Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- Girko hermitization commutes with forming a real-coefficient matrix series. -/
theorem realGaussianMatrixSeries_hermitize [Fintype ι] (A : ι → Matrix m n ℂ) (g : ι → ℝ) :
    PaperLib.Matrix.hermitize (realGaussianMatrixSeries A g) =
      ∑ k, g k • PaperLib.Matrix.hermitize (A k) := by
  rw [realGaussianMatrixSeries_def]
  have hsum : ∀ s : Finset ι,
      PaperLib.Matrix.hermitize (∑ k ∈ s, (g k : ℂ) • A k) =
        ∑ k ∈ s, g k • PaperLib.Matrix.hermitize (A k) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      have hsmul : (g a : ℂ) • A a = g a • A a := by
        ext i j; simp [Complex.real_smul]
      rw [Finset.sum_cons, Finset.sum_cons, PaperLib.Matrix.hermitize_add, ih, hsmul,
        PaperLib.Matrix.hermitize_real_smul]
  exact hsum Finset.univ

/-- The i.i.d. standard real Gaussian product probability measure `⨂ k : ι, N(0, 1)` on `ι → ℝ`. -/
def realGaussianSeriesMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- Definitional expansion of `ProbabilityTheory.realGaussianSeriesMeasure`. -/
theorem realGaussianSeriesMeasure_def (ι : Type*) [Fintype ι] :
    realGaussianSeriesMeasure ι = Measure.pi fun _ : ι ↦ gaussianReal 0 1 :=
  (rfl)

/-- Rectangular box measure formula for `ProbabilityTheory.realGaussianSeriesMeasure`. -/
@[simp, grind =]
theorem realGaussianSeriesMeasure_pi (ι : Type*) [Fintype ι] (s : ι → Set ℝ) :
    realGaussianSeriesMeasure ι (Set.univ.pi s) = ∏ i : ι, gaussianReal 0 1 (s i) := by
  rw [realGaussianSeriesMeasure_def, Measure.pi_pi]

instance instIsProbabilityMeasureRealGaussianSeriesMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (realGaussianSeriesMeasure ι) := by
  rw [realGaussianSeriesMeasure_def]
  infer_instance

end SeriesDefs

section Integrability

open scoped Matrix.Norms.L2Operator

private lemma continuous_realGaussianMatrixSeries {m n ι : Type*} [Fintype ι]
    (A : ι → Matrix m n ℂ) :
    Continuous (realGaussianMatrixSeries A) := by
  change Continuous fun g : ι → ℝ ↦ ∑ k, (g k : ℂ) • A k
  exact continuous_finsetSum _ fun k _ ↦
    (Complex.continuous_ofReal.comp (continuous_apply k)).smul continuous_const

private lemma opNorm_realGaussianMatrixSeries_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n]
    (A : ι → Matrix m n ℂ) (g : ι → ℝ) :
    ‖realGaussianMatrixSeries A g‖ ≤ (∑ k : ι, ‖A k‖) * ‖g‖ := by
  rw [realGaussianMatrixSeries_def]
  calc ‖∑ k : ι, (g k : ℂ) • A k‖
      ≤ ∑ k : ι, ‖(g k : ℂ) • A k‖ := norm_sum_le _ _
    _ = ∑ k : ι, |g k| * ‖A k‖ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ k : ι, ‖g‖ * ‖A k‖ :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm g k) (norm_nonneg _)
    _ = (∑ k : ι, ‖A k‖) * ‖g‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma integrable_abs_pow_gaussianReal_zero_one (p : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hmem : MemLp (id : ℝ → ℝ) (p : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal p
    have hp_ne : ((p : ℝ≥0) : ENNReal) ≠ 0 := by exact_mod_cast hp
    refine (hmem.integrable_norm_rpow hp_ne ENNReal.coe_ne_top).congr (ae_of_all _ fun t ↦ ?_)
    simp [Real.norm_eq_abs]

private lemma exists_pi_norm_eq_abs_real {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ∃ i₀ : ι, ‖v‖ = |v i₀| := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ ‖v i‖₊)
  refine ⟨i₀, ?_⟩
  have hsup : Finset.univ.sup (fun i : ι ↦ ‖v i‖₊) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ‖v i‖₊) :=
    le_antisymm (Finset.sup_le fun i hi ↦ Finset.le_sup' (fun j : ι ↦ ‖v j‖₊) hi)
      (Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup (f := fun j : ι ↦ ‖v j‖₊) hi)
  rw [Pi.norm_def, hsup, hi₀]
  simp [Real.norm_eq_abs]

private lemma integrable_norm_pow_realGaussianSeriesMeasure (ι : Type*) [Fintype ι] (p : ℕ) :
    Integrable (fun g : ι → ℝ ↦ ‖g‖ ^ p) (realGaussianSeriesMeasure ι) := by
  rw [realGaussianSeriesMeasure_def]
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (i : ι) : Integrable (fun g : ι → ℝ ↦ |g i| ^ p) μ :=
    ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp
      (integrable_abs_pow_gaussianReal_zero_one p).aestronglyMeasurable).mpr
      (integrable_abs_pow_gaussianReal_zero_one p)
  refine ((integrable_const (1 : ℝ)).add
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i)).mono'
    (continuous_norm.pow p).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg g) p)]
  by_cases hp : p = 0
  · subst hp; simp
  · by_cases hne : Nonempty ι
    · have : Nonempty ι := hne
      obtain ⟨i₀, hi₀⟩ := exists_pi_norm_eq_abs_real g
      rw [hi₀]
      have hle : |g i₀| ^ p ≤ ∑ i : ι, |g i| ^ p :=
        Finset.single_le_sum (f := fun i : ι ↦ |g i| ^ p)
          (fun i _ ↦ pow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀)
      dsimp only [Pi.add_apply]; linarith
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      rw [Subsingleton.elim g 0, norm_zero, zero_pow hp]; simp

/-- For every `p : ℕ`, the `p`-th power of the Euclidean (`ℓ₂`) operator norm
`g ↦ ‖realGaussianMatrixSeries A g‖ ^ p` is integrable under `realGaussianSeriesMeasure ι`. -/
theorem integrable_opNorm_pow_realGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n]
    (A : ι → Matrix m n ℂ) (p : ℕ) :
    Integrable (fun g ↦ ‖realGaussianMatrixSeries A g‖ ^ p) (realGaussianSeriesMeasure ι) := by
  refine ((integrable_norm_pow_realGaussianSeriesMeasure ι p).const_mul
    ((∑ k : ι, ‖A k‖) ^ p)).mono'
    ((continuous_realGaussianMatrixSeries A).norm.pow p).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_realGaussianMatrixSeries_le A g) p

/-- Integrability of the Euclidean (`ℓ₂`) operator norm `g ↦ ‖realGaussianMatrixSeries A g‖`
under `realGaussianSeriesMeasure ι`. -/
theorem integrable_opNorm_realGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n]
    (A : ι → Matrix m n ℂ) :
    Integrable (fun g ↦ ‖realGaussianMatrixSeries A g‖) (realGaussianSeriesMeasure ι) := by
  simpa only [pow_one] using integrable_opNorm_pow_realGaussianMatrixSeries A 1

end Integrability

/-! ### 2. Exponential Moment and Tropp Operator-Norm Tail Bounds -/

section TroppRealGaussianSeries

open scoped Matrix.Norms.L2Operator

private def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma clampReal_neg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clampReal R (-x) = -clampReal R x := by
  simp only [clampReal]
  rcases lt_trichotomy x (-R) with h1 | rfl | h1
  · rw [min_eq_right (by linarith : x ≤ R), max_eq_left h1.le,
      min_eq_left (by linarith : R ≤ -x), max_eq_right (by linarith : -R ≤ R), neg_neg]
  · rw [neg_neg, min_eq_right (by linarith : -R ≤ R), max_self,
      min_self, max_eq_right (by linarith : -R ≤ R), neg_neg]
  · rcases le_or_gt x R with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1.le,
        min_eq_right (by linarith : -x ≤ R), max_eq_right (by linarith : -R ≤ -x)]
    · rw [min_eq_left h2.le, max_eq_right (by linarith : -R ≤ R),
        min_eq_right (by linarith : -x ≤ R), max_eq_left (by linarith : -x ≤ -R)]

private lemma abs_clampReal_le_of_nonneg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ R :=
  abs_le.mpr ⟨le_max_left (-R) (min R x), max_le (by linarith) (min_le_left R x)⟩

private lemma abs_clampReal_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ |x| := by
  simp only [clampReal]
  rcases le_or_gt x (-R) with h1 | h1
  · rw [min_eq_right (by linarith : x ≤ R), max_eq_left h1, abs_neg, abs_of_nonneg hR]
    exact (le_neg.mpr h1).trans (neg_le_abs x)
  · rcases le_or_gt x R with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1.le]
    · rw [min_eq_left h2.le, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg hR]
      exact h2.le.trans (le_abs_self x)

private lemma tendsto_clampReal_atTop (x : ℝ) :
    Tendsto (fun N : ℕ ↦ clampReal (N : ℝ) x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with N hN
  have hxN : |x| ≤ (N : ℝ) := le_trans (Nat.le_ceil |x|) (Nat.cast_le.mpr hN)
  obtain ⟨h1, h2⟩ := abs_le.mp hxN
  simp only [clampReal, min_eq_right h2, max_eq_right h1]

private lemma cosh_clampReal_le {R : ℝ} (hR : 0 ≤ R) (y x : ℝ) :
    (Real.exp (y * clampReal R x) + Real.exp (-(y * clampReal R x))) / 2 ≤
      (Real.exp (y * x) + Real.exp (-(y * x))) / 2 := by
  have h1 : |y * clampReal R x| ≤ |y * x| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_clampReal_le_abs hR x) (abs_nonneg y)
  have hsym (u : ℝ) :
      (Real.exp u + Real.exp (-u)) / 2 = (Real.exp |u| + Real.exp (-|u|)) / 2 := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, neg_neg, add_comm]
  rw [hsym (y * clampReal R x), hsym (y * x)]
  set u := |y * clampReal R x|
  set v := |y * x|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hdiff : Real.exp v + Real.exp (-v) - (Real.exp u + Real.exp (-u)) =
      (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := by
    rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add, mul_inv]
    field_simp [(Real.exp_pos u).ne', (Real.exp_pos v).ne']; ring
  have hf1 : 0 ≤ Real.exp v - Real.exp u := sub_nonneg.mpr (Real.exp_le_exp.mpr h1)
  have hf2 : 0 ≤ 1 - Real.exp (-(u + v)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  linarith [mul_nonneg hf1 hf2]

private lemma isHermitian_real_smul {d : Type*} {A : Matrix d d ℂ} (hA : A.IsHermitian)
    (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma cfc_real_exp_eq_exp_complex {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_complex (d : Type*) [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d ℂ → Matrix d d ℂ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℝ (Matrix d d ℂ)
  exact NormedSpace.exp_continuous

private lemma continuous_re_trace (d : Type*) [Fintype d] :
    Continuous (fun M : Matrix d d ℂ ↦ M.trace.re) := by
  change Continuous fun M : Matrix d d ℂ ↦ (∑ i : d, M i i).re
  fun_prop

private lemma abs_eigenvalue_le_norm {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) (i : d) :
    |hX.eigenvalues i| ≤ ‖X‖ := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hX]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hX.eigenvalues i

private lemma norm_exp_le_of_isHermitian_complex {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← cfc_real_exp_eq_exp_complex hA]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr
    (le_trans (le_abs_self _) ((abs_eigenvalue_le_norm hA i).trans hAr))

private lemma norm_re_trace_exp_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖(exp A).trace.re‖ ≤ (Fintype.card d : ℝ) * Real.exp r := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_complex hA hAr) (Nat.cast_nonneg _)))

private lemma integrable_re_trace_exp_clamped {d κ : Type*} [Fintype d] [DecidableEq d] [Finite κ]
    (B : κ → Matrix d d ℂ) (hB : ∀ j, (B j).IsHermitian) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ)
    (s : Finset κ) (H₀ : Matrix d d ℂ) (hH₀ : H₀.IsHermitian)
    {P : Measure (κ → ℝ)} [IsProbabilityMeasure P] :
    Integrable (fun x : κ → ℝ ↦
      (exp (H₀ + ∑ j ∈ s, (θ * clampReal R (x j)) • B j)).trace.re) P := by
  have _ := Fintype.ofFinite κ
  have hc : Continuous (fun x : κ → ℝ ↦
      (exp (H₀ + ∑ j ∈ s, (θ * clampReal R (x j)) • B j)).trace.re) :=
    (continuous_re_trace d).comp ((continuous_exp_complex d).comp
      (continuous_const.add (continuous_finsetSum _ fun j _ ↦
        ((continuous_const.mul (continuous_const.max
          (continuous_const.min (continuous_apply j)))).smul continuous_const))))
  refine Integrable.of_bound hc.aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (‖H₀‖ + ∑ j ∈ s, |θ| * R * ‖B j‖)) (ae_of_all _ fun x ↦ ?_)
  refine norm_re_trace_exp_le
    (hH₀.add (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.isHermitian_zero fun j _ ↦ isHermitian_real_smul (hB j) _)) ?_
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)))
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_clampReal_le_of_nonneg hR (x j)) (abs_nonneg θ))
    (norm_nonneg _)

private lemma integral_exp_clampReal_gaussian_zero_one_le {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    (∫ x : ℝ, exp ((θ * clampReal R x) • H) ∂gaussianReal 0 (1 : ℝ≥0)) ≤
      exp ((θ ^ 2 / 2) • H ^ 2) := by
  set ν : Measure ℝ := gaussianReal 0 (1 : ℝ≥0)
  have hneg_map : ν.map Neg.neg = ν := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hbnd (x : ℝ) : ‖(θ * clampReal R x) • H‖ ≤ |θ| * R * ‖H‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_clampReal_le_of_nonneg hR x) (abs_nonneg θ)) (norm_nonneg H)
  have hint_pos : Integrable (fun x : ℝ ↦ exp ((θ * clampReal R x) • H)) ν :=
    Integrable.of_bound
      (((continuous_exp_complex d).comp
        ((continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))).smul
          continuous_const)).aestronglyMeasurable)
      (Real.exp (|θ| * R * ‖H‖))
      (ae_of_all _ fun x ↦
        norm_exp_le_of_isHermitian_complex (isHermitian_real_smul hH _) (hbnd x))
  have hint_neg : Integrable (fun x : ℝ ↦ exp ((-(θ * clampReal R x)) • H)) ν := by
    have hmp_neg : MeasurePreserving Neg.neg ν ν := ⟨measurable_neg, hneg_map⟩
    simpa only [Function.comp_def, clampReal_neg hR, mul_neg] using
      hmp_neg.integrable_comp_of_integrable hint_pos
  have hsym_int : ∫ x : ℝ, exp ((-(θ * clampReal R x)) • H) ∂ν =
      ∫ x : ℝ, exp ((θ * clampReal R x) • H) ∂ν := by
    have hmap := integral_map measurable_neg.aemeasurable
      (hneg_map.symm ▸ hint_pos.aestronglyMeasurable)
    rw [hneg_map] at hmap
    simpa only [clampReal_neg hR, mul_neg] using hmap.symm
  set f_avg : ℝ → Matrix d d ℂ := fun x ↦
    (2⁻¹ : ℝ) • (exp ((θ * clampReal R x) • H) + exp ((-(θ * clampReal R x)) • H))
  have hf_avg_int : Integrable f_avg ν := (hint_pos.add hint_neg).smul (2⁻¹ : ℝ)
  have hhalf : ∫ x : ℝ, exp ((θ * clampReal R x) • H) ∂ν = ∫ x : ℝ, f_avg x ∂ν := by
    dsimp only [f_avg]
    rw [integral_smul, integral_add hint_pos hint_neg, hsym_int, ← two_smul ℝ, smul_smul]
    norm_num
  rw [hhalf, Matrix.le_iff]
  have hHer_diff : (exp ((θ ^ 2 / 2) • H ^ 2) - ∫ x : ℝ, f_avg x ∂ν).IsHermitian := by
    refine (isHermitian_real_smul (hH.pow 2) (θ ^ 2 / 2)).posDef_exp.isHermitian.sub ?_
    ext i j
    let entryCLM (a c : d) : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M a c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hproj (a c : d) : (∫ x : ℝ, f_avg x ∂ν) a c = ∫ x : ℝ, f_avg x a c ∂ν :=
      ((entryCLM a c).integral_comp_comm hf_avg_int).symm
    rw [Matrix.conjTranspose_apply, hproj j i, hproj i j, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hxH : (f_avg x).IsHermitian := isHermitian_real_smul
      ((isHermitian_real_smul hH _).posDef_exp.isHermitian.add
        (isHermitian_real_smul hH _).posDef_exp.isHermitian) _
    simpa only [Complex.star_def, Matrix.conjTranspose_apply] using congr_fun₂ hxH i j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHer_diff fun v ↦
    Complex.nonneg_iff.mpr ⟨?_, by
      simpa only [RCLike.im_eq_complex_im] using
        (hHer_diff.im_star_dotProduct_mulVec_self v).symm⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
  let quadCLM : Matrix d d ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (star v ⬝ᵥ M *ᵥ v).re
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hquad_int : (star v ⬝ᵥ (∫ x : ℝ, f_avg x ∂ν) *ᵥ v).re =
      ∫ x : ℝ, (star v ⬝ᵥ f_avg x *ᵥ v).re ∂ν :=
    (quadCLM.integral_comp_comm hf_avg_int).symm
  rw [hquad_int]
  set U : Matrix d d ℂ := ↑hH.eigenvectorUnitary
  set lam : d → ℝ := hH.eigenvalues
  set w : d → ℝ := fun i ↦ ‖(Uᴴ *ᵥ v) i‖ ^ 2
  have hquad_cfc (f : ℝ → ℝ) : (star v ⬝ᵥ cfc f H *ᵥ v).re = ∑ i : d, f (lam i) * w i := by
    rw [hH.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    have hvec : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
      ext p
      simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.mulVec,
        Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Function.comp_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfin := H.finite_real_spectrum
  have hexp_c (c : ℝ) : exp (c • H) = cfc (fun s : ℝ ↦ Real.exp (c * s)) H := by
    rw [← cfc_real_exp_eq_exp_complex (isHermitian_real_smul hH c),
      ← cfc_comp_smul c Real.exp H Real.continuous_exp.continuousOn hH.isSelfAdjoint]
    rfl
  have hexp_sq : exp ((θ ^ 2 / 2) • H ^ 2) =
      cfc (fun s : ℝ ↦ Real.exp (θ ^ 2 / 2 * s ^ 2)) H := by
    rw [← cfc_real_exp_eq_exp_complex (isHermitian_real_smul (hH.pow 2) (θ ^ 2 / 2)),
      show (θ ^ 2 / 2) • H ^ 2 = cfc (fun s : ℝ ↦ θ ^ 2 / 2 * s ^ 2) H by
        rw [cfc_const_mul (θ ^ 2 / 2) _ H (hfin.continuousOn _), cfc_pow_id H 2 hH.isSelfAdjoint],
      ← cfc_comp' Real.exp (fun s : ℝ ↦ θ ^ 2 / 2 * s ^ 2) H
        Real.continuous_exp.continuousOn (hfin.continuousOn _)]
  have hpt_eq (x : ℝ) :
      (star v ⬝ᵥ f_avg x *ᵥ v).re =
        ∑ i : d, ((Real.exp (θ * lam i * clampReal R x) +
          Real.exp (-(θ * lam i * clampReal R x))) / 2) * w i := by
    have hcfc : f_avg x =
        cfc (fun s : ℝ ↦ (Real.exp (θ * s * clampReal R x) +
          Real.exp (-(θ * s * clampReal R x))) / 2) H := by
      dsimp only [f_avg]
      rw [hexp_c (θ * clampReal R x), hexp_c (-(θ * clampReal R x)),
        ← cfc_add H _ _ (hfin.continuousOn _) (hfin.continuousOn _),
        show (2⁻¹ : ℝ) • cfc (fun a ↦ Real.exp (θ * clampReal R x * a) +
            Real.exp (-(θ * clampReal R x) * a)) H =
          cfc (fun a ↦ (2⁻¹ : ℝ) * (Real.exp (θ * clampReal R x * a) +
            Real.exp (-(θ * clampReal R x) * a))) H by
          rw [cfc_const_mul (2⁻¹ : ℝ) _ H (hfin.continuousOn _)]]
      refine cfc_congr fun s _ ↦ ?_
      have harg1 : θ * clampReal R x * s = θ * s * clampReal R x := by ring
      have harg2 : -(θ * clampReal R x) * s = -(θ * s * clampReal R x) := by ring
      rw [harg1, harg2]; ring
    rw [hcfc, hquad_cfc]
  simp_rw [hpt_eq]
  have hint_mgf (t : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
    have h := integrableExpSet_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
    have ht : t ∈ integrableExpSet id ν := by rw [h]; trivial
    simpa [integrableExpSet] using ht
  have hmgf_val (t : ℝ) : ∫ x : ℝ, Real.exp (t * x) ∂ν = Real.exp (t ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))) t
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    exact h.trans (by congr 1; push_cast; ring)
  have hint_cosh (t : ℝ) :
      Integrable (fun x : ℝ ↦ (Real.exp (t * x) + Real.exp (-(t * x))) / 2) ν := by
    refine (((hint_mgf t).add (hint_mgf (-t))).div_const 2).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, neg_mul]
  have hint_clamp_cosh (t : ℝ) :
      Integrable (fun x : ℝ ↦ (Real.exp (t * clampReal R x) +
        Real.exp (-(t * clampReal R x))) / 2) ν := by
    refine (hint_cosh t).mono'
      ((((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.max (continuous_const.min continuous_id)))).add
        (Real.continuous_exp.comp ((continuous_const.mul
          (continuous_const.max (continuous_const.min continuous_id))).neg))).div_const
            2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact cosh_clampReal_le hR t x
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint_clamp_cosh (θ * lam i)).mul_const (w i),
    hexp_sq, hquad_cfc]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∫ x : ℝ, (Real.exp (θ * lam i * clampReal R x) +
        Real.exp (-(θ * lam i * clampReal R x))) / 2 ∂ν
      ≤ ∫ x : ℝ, (Real.exp (θ * lam i * x) + Real.exp (-(θ * lam i * x))) / 2 ∂ν :=
        integral_mono (hint_clamp_cosh (θ * lam i)) (hint_cosh (θ * lam i))
          (cosh_clampReal_le hR (θ * lam i))
    _ = Real.exp (θ ^ 2 / 2 * lam i ^ 2) := by
        have h1 : (fun x : ℝ ↦ (Real.exp (θ * lam i * x) + Real.exp (-(θ * lam i * x))) / 2) =
            fun x : ℝ ↦ (Real.exp ((θ * lam i) * x) + Real.exp ((-(θ * lam i)) * x)) * 2⁻¹ := by
          ext x; rw [neg_mul]; ring
        rw [h1, integral_mul_const, integral_add (hint_mgf _) (hint_mgf _), hmgf_val, hmgf_val]
        have hsq1 : (θ * lam i) ^ 2 / 2 = θ ^ 2 / 2 * lam i ^ 2 := by ring
        have hsq2 : (-(θ * lam i)) ^ 2 / 2 = θ ^ 2 / 2 * lam i ^ 2 := by ring
        rw [hsq1, hsq2]; ring

private lemma real_gaussian_truncated_lieb_induction_zero_one
    {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ]
    (B : κ → Matrix d d ℂ) (hB : ∀ j, (B j).IsHermitian)
    {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) (s : Finset κ)
    (H₀ : Matrix d d ℂ) (hH₀ : H₀.IsHermitian) :
    ∫ x : κ → ℝ, (exp (H₀ + ∑ j ∈ s, (θ * clampReal R (x j)) • B j)).trace.re
      ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 (1 : ℝ≥0)) ≤
        (exp (H₀ + ∑ j ∈ s, (θ ^ 2 / 2) • B j ^ 2)).trace.re := by
  classical
  set ν : Measure ℝ := gaussianReal 0 (1 : ℝ≥0)
  set P : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ ν
  induction s using Finset.cons_induction generalizing H₀ with
  | empty => simp
  | cons a t ha ih =>
    have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : κ ↦ ν) a
    set F : (κ → ℝ) → ℝ := fun x ↦
      (exp (H₀ + ∑ j ∈ Finset.cons a t ha, (θ * clampReal R (x j)) • B j)).trace.re
    have hF_int : Integrable F P :=
      integrable_re_trace_exp_clamped B hB hR θ (Finset.cons a t ha) H₀ hH₀
    have hF_prod_int : Integrable (fun q : (κ → ℝ) × ℝ ↦ F (Function.update q.1 a q.2))
        (P.prod ν) :=
      hmp.integrable_comp_of_integrable hF_int
    have hpull_F : ∫ x : κ → ℝ, F x ∂P =
        ∫ q : (κ → ℝ) × ℝ, F (Function.update q.1 a q.2) ∂(P.prod ν) := by
      have hmap := integral_map (μ := P.prod ν) hmp.measurable.aemeasurable
        (f := F) (hmp.map_eq.symm ▸ (hF_int.aestronglyMeasurable :
          AEStronglyMeasurable F (Measure.pi fun _ : κ ↦ ν)))
      rwa [hmp.map_eq] at hmap
    rw [hpull_F, integral_prod _ hF_prod_int]
    have hslice (x : κ → ℝ) :
        ∫ u : ℝ, F (Function.update x a u) ∂ν ≤
          (exp ((H₀ + (θ ^ 2 / 2) • B a ^ 2) +
            ∑ j ∈ t, (θ * clampReal R (x j)) • B j)).trace.re := by
      set H_t : Matrix d d ℂ := H₀ + ∑ j ∈ t, (θ * clampReal R (x j)) • B j
      have hHt_her : H_t.IsHermitian :=
        hH₀.add (Finset.sum_induction _ Matrix.IsHermitian
          (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero
          fun j _ ↦ isHermitian_real_smul (hB j) _)
      have hupd (u : ℝ) : F (Function.update x a u) =
          (exp (H_t + (θ * clampReal R u) • B a)).trace.re := by
        dsimp only [F, H_t]
        rw [Finset.sum_cons, Function.update_self,
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
        congr 3; abel
      simp_rw [hupd]
      have hXa_meas : AEMeasurable (fun u : ℝ ↦ (θ * clampReal R u) • B a) ν :=
        (((continuous_const.mul (continuous_const.max
          (continuous_const.min continuous_id))).smul continuous_const).measurable.aemeasurable)
      have hXa_her : ∀ᵐ u ∂ν, ((θ * clampReal R u) • B a).IsHermitian :=
        ae_of_all _ fun u ↦ isHermitian_real_smul (hB a) _
      have hXa_bdd : ∀ᵐ u ∂ν, ‖(θ * clampReal R u) • B a‖ ≤ |θ| * R * ‖B a‖ :=
        ae_of_all _ fun u ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_clampReal_le_of_nonneg hR u) (abs_nonneg θ))
            (norm_nonneg _)
      have hlieb := Matrix.integral_re_trace_exp_add_le (μ := ν) hHt_her hXa_meas hXa_her hXa_bdd
      have hpos := Matrix.posDef_integral_exp (μ := ν) hXa_meas hXa_her hXa_bdd
      have hloew := Matrix.cfc_log_le_cfc_log_of_le hpos
        (integral_exp_clampReal_gaussian_zero_one_le (hB a) hR θ)
      rw [(isHermitian_real_smul (hB a |>.pow 2) (θ ^ 2 / 2)).cfc_log_exp] at hloew
      have hmono := Matrix.re_trace_exp_le_of_le
        (hHt_her.add (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)))
        (add_le_add_right hloew H_t)
      have hle : ∫ u : ℝ, (exp (H_t + (θ * clampReal R u) • B a)).trace.re ∂ν ≤
          (exp (H_t + (θ ^ 2 / 2) • B a ^ 2)).trace.re := by
        simpa only [RCLike.re_eq_complex_re] using hlieb.trans hmono
      rwa [show H_t + (θ ^ 2 / 2) • B a ^ 2 =
        (H₀ + (θ ^ 2 / 2) • B a ^ 2) + ∑ j ∈ t, (θ * clampReal R (x j)) • B j by
          dsimp only [H_t]; abel] at hle
    have hG_int : Integrable (fun x : κ → ℝ ↦
        (exp ((H₀ + (θ ^ 2 / 2) • B a ^ 2) + ∑ j ∈ t, (θ * clampReal R (x j)) • B j)).trace.re)
        P :=
      integrable_re_trace_exp_clamped B hB hR θ t (H₀ + (θ ^ 2 / 2) • B a ^ 2)
        (hH₀.add (isHermitian_real_smul ((hB a).pow 2) _))
    simpa only [Finset.sum_cons, add_assoc] using
      (integral_mono hF_prod_int.integral_prod_left hG_int hslice).trans
        (ih (H₀ + (θ ^ 2 / 2) • B a ^ 2) (hH₀.add (isHermitian_real_smul ((hB a).pow 2) _)))

private lemma exp_mul_opNorm_le_re_trace_exp_hermitize
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (M : Matrix m n ℂ) (θ : ℝ) :
    Real.exp (θ * ‖M‖) ≤ (exp (θ • PaperLib.Matrix.hermitize M)).trace.re := by
  have hne : Nonempty (m ⊕ n) := by
    rw [← Fintype.card_pos_iff, Fintype.card_sum]; omega
  have hH := PaperLib.Matrix.isHermitian_hermitize M
  have hθH : (θ • PaperLib.Matrix.hermitize M).IsHermitian := isHermitian_real_smul hH θ
  have htr_exp : (exp (θ • PaperLib.Matrix.hermitize M)).trace.re =
      ∑ j : m ⊕ n, Real.exp (θ * hH.eigenvalues j) := by
    have hcfc : exp (θ • PaperLib.Matrix.hermitize M) =
        cfc (fun x : ℝ ↦ Real.exp (θ * x)) (PaperLib.Matrix.hermitize M) := by
      rw [← cfc_real_exp_eq_exp_complex hθH,
        ← cfc_comp_smul θ Real.exp (PaperLib.Matrix.hermitize M)
          Real.continuous_exp.continuousOn hH.isSelfAdjoint]
      rfl
    rw [hcfc, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum,
      Complex.ofReal_re]
  rw [htr_exp]
  obtain ⟨j₀, hj₀⟩ := exists_pi_norm_eq_abs_real hH.eigenvalues
  rw [← Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hH,
    PaperLib.Matrix.l2_opNorm_hermitize] at hj₀
  by_cases hpos : 0 ≤ hH.eigenvalues j₀
  · have hval : hH.eigenvalues j₀ = ‖M‖ := by
      have hj₀' := hj₀.symm
      rwa [abs_of_nonneg hpos] at hj₀'
    rw [← hval]
    exact Finset.single_le_sum (f := fun j : m ⊕ n ↦ Real.exp (θ * hH.eigenvalues j))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
  · push Not at hpos
    have hval : hH.eigenvalues j₀ = -‖M‖ := by rw [abs_of_neg hpos] at hj₀; linarith
    have hneg_her : (-PaperLib.Matrix.hermitize M).IsHermitian := hH.neg
    have hmult_eq : Finset.univ.val.map hH.eigenvalues =
        Finset.univ.val.map hneg_her.eigenvalues := by
      have hcp : (PaperLib.Matrix.hermitize M).charpoly =
          Polynomial.X ^ 0 * (-PaperLib.Matrix.hermitize M).charpoly := by
        simp [PaperLib.Matrix.charpoly_neg_hermitize M]
      simpa using hH.map_eigenvalues_of_charpoly_eq_X_pow_mul hneg_her hcp
    have hmem_neg : ‖M‖ ∈ Finset.univ.val.map hneg_her.eigenvalues := by
      have hspec : ‖M‖ ∈ spectrum ℝ (-PaperLib.Matrix.hermitize M) := by
        have hmem_M : -‖M‖ ∈ spectrum ℝ (PaperLib.Matrix.hermitize M) := by
          rw [hH.spectrum_real_eq_range_eigenvalues]; exact ⟨j₀, hval⟩
        rw [← spectrum.neg_eq]; simpa using hmem_M
      rw [hneg_her.spectrum_real_eq_range_eigenvalues] at hspec
      obtain ⟨j₁, hj₁⟩ := hspec
      exact Multiset.mem_map.mpr ⟨j₁, Finset.mem_univ j₁, hj₁⟩
    rw [← hmult_eq, Multiset.mem_map] at hmem_neg
    obtain ⟨j₁, _, hj₁⟩ := hmem_neg
    rw [← hj₁]
    exact Finset.single_le_sum (f := fun j : m ⊕ n ↦ Real.exp (θ * hH.eigenvalues j))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₁)

private lemma fromBlocks_sum_gram_le_complexMatrixVarianceStat
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (A : ι → Matrix m n ℂ) :
    Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k) ≤
      complexMatrixVarianceStat A • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
  set σsq : ℝ := complexMatrixVarianceStat A
  have hσ_nn : 0 ≤ σsq := complexMatrixVarianceStat_nonneg A
  have hblk_her : (Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0
      (∑ k, (A k)ᴴ * A k)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks
      (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.isHermitian_zero fun k _ ↦ Matrix.isHermitian_mul_conjTranspose_self (A k))
      (by simp)
      (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.isHermitian_zero fun k _ ↦ Matrix.isHermitian_conjTranspose_mul_self (A k))
  have hblk_norm : ‖Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k)‖ ≤ σsq := by
    let M_blk := Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k)
    let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M_blk
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hσ_nn fun w ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hnorm_sum (z : EuclideanSpace ℂ (m ⊕ n)) :
        ‖z‖ ^ 2 = ‖WithLp.toLp 2 (z.ofLp ∘ Sum.inl)‖ ^ 2 +
          ‖WithLp.toLp 2 (z.ofLp ∘ Sum.inr)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
    let u : EuclideanSpace ℂ m := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
    have hw_app : (T w).ofLp =
        Sum.elim ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp) ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp) := by
      simp [T, M_blk, u, v, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
    have hTw : ‖T w‖ ^ 2 =
        ‖WithLp.toLp 2 ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp)‖ ^ 2 := by
      rw [hnorm_sum (T w), hw_app]; simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hu : ‖WithLp.toLp 2 ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp)‖ ^ 2 ≤ σsq ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (((∑ k, A k * (A k)ᴴ).l2_opNorm_mulVec u).trans
        (mul_le_mul_of_nonneg_right (norm_sum_mul_conjTranspose_le_complexMatrixVarianceStat A)
          (norm_nonneg u))) 2
    have hv : ‖WithLp.toLp 2 ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp)‖ ^ 2 ≤ σsq ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (((∑ k, (A k)ᴴ * A k).l2_opNorm_mulVec v).trans
        (mul_le_mul_of_nonneg_right (norm_sum_conjTranspose_mul_le_complexMatrixVarianceStat A)
          (norm_nonneg v))) 2
    calc ‖T w‖ ^ 2 = ‖WithLp.toLp 2 ((∑ k, A k * (A k)ᴴ) *ᵥ u.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 ((∑ k, (A k)ᴴ * A k) *ᵥ v.ofLp)‖ ^ 2 := hTw
      _ ≤ σsq ^ 2 * ‖u‖ ^ 2 + σsq ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
      _ = (σsq * ‖w‖) ^ 2 := by rw [← mul_add, ← hnorm_sum w, mul_pow]
  have hfin := (Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0
    (∑ k, (A k)ᴴ * A k)).finite_real_spectrum
  rw [show σsq • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
      cfc (fun _ : ℝ ↦ σsq) (Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0
        (∑ k, (A k)ᴴ * A k)) by
    rw [cfc_const σsq _ hblk_her.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
  conv_lhs => rw [← cfc_id' ℝ _ hblk_her.isSelfAdjoint]
  refine cfc_mono (fun y hy ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hblk_her.spectrum_real_eq_range_eigenvalues] at hy
  obtain ⟨i, rfl⟩ := hy
  exact (le_abs_self _).trans ((abs_eigenvalue_le_norm hblk_her i).trans hblk_norm)

private lemma mgf_and_integrable_realGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ) (θ : ℝ) :
    ∫ g, Real.exp (θ * ‖realGaussianMatrixSeries A g‖) ∂realGaussianSeriesMeasure ι ≤
      (Fintype.card m + Fintype.card n) * Real.exp (θ ^ 2 / 2 * complexMatrixVarianceStat A) ∧
    Integrable (fun g ↦ Real.exp (θ * ‖realGaussianMatrixSeries A g‖))
      (realGaussianSeriesMeasure ι) := by
  set μ := realGaussianSeriesMeasure ι
  set σsq := complexMatrixVarianceStat A
  set D : ℝ := (Fintype.card m : ℝ) + Fintype.card n
  let B : ι → Matrix (m ⊕ n) (m ⊕ n) ℂ := fun k ↦ PaperLib.Matrix.hermitize (A k)
  have hB_her (k : ι) : (B k).IsHermitian := PaperLib.Matrix.isHermitian_hermitize (A k)
  have hB_sq_sum : ∑ k : ι, (B k) ^ 2 =
      Matrix.fromBlocks (∑ k, A k * (A k)ᴴ) 0 0 (∑ k, (A k)ᴴ * A k) := by
    simp only [B, PaperLib.Matrix.hermitize_sq]
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
  have hB_sq_le : ∑ k : ι, (B k) ^ 2 ≤ σsq • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
    rw [hB_sq_sum]; exact fromBlocks_sum_gram_le_complexMatrixVarianceStat A
  have hdecomp (g : ι → ℝ) :
      θ • PaperLib.Matrix.hermitize (realGaussianMatrixSeries A g) =
        ∑ k : ι, (θ * g k) • B k := by
    rw [realGaussianMatrixSeries_hermitize, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hfatou :
      ∫⁻ g : ι → ℝ, ENNReal.ofReal ((exp (∑ k : ι, (θ * g k) • B k)).trace.re) ∂μ ≤
        ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) := by
    let FN (N : ℕ) (g : ι → ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal ((exp (∑ k : ι, (θ * clampReal (N : ℝ) (g k)) • B k)).trace.re)
    have hFN_meas (N : ℕ) : Measurable (FN N) :=
      ENNReal.measurable_ofReal.comp ((continuous_re_trace (m ⊕ n)).comp
        ((continuous_exp_complex (m ⊕ n)).comp (continuous_finsetSum _ fun k _ ↦
          ((continuous_const.mul (continuous_const.max
            (continuous_const.min (continuous_apply k)))).smul continuous_const)))).measurable
    have hFN_lim (g : ι → ℝ) :
        Tendsto (fun N : ℕ ↦ FN N g) atTop
          (𝓝 (ENNReal.ofReal ((exp (∑ k : ι, (θ * g k) • B k)).trace.re))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((continuous_re_trace (m ⊕ n)).tendsto _).comp
        ((continuous_exp_complex (m ⊕ n)).tendsto _ |>.comp (tendsto_finsetSum _ fun k _ ↦
          ((tendsto_const_nhds.mul (tendsto_clampReal_atTop (g k))).smul tendsto_const_nhds))))
    have hFN_bound (N : ℕ) :
        ∫⁻ g : ι → ℝ, FN N g ∂μ ≤ ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) := by
      have hFN_nn (g : ι → ℝ) :
          0 ≤ (exp (∑ k : ι, (θ * clampReal (N : ℝ) (g k)) • B k)).trace.re := by
        have hHg : (∑ k : ι, (θ * clampReal (N : ℝ) (g k)) • B k).IsHermitian :=
          Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
            Matrix.isHermitian_zero fun k _ ↦ isHermitian_real_smul (hB_her k) _
        have hpd := hHg.posDef_exp
        rw [hpd.isHermitian.trace_eq_sum_eigenvalues]
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum, Complex.ofReal_re]
        exact Finset.sum_nonneg fun i _ ↦ (hpd.eigenvalues_pos i).le
      have hFN_int : Integrable (fun g : ι → ℝ ↦
          (exp (∑ k : ι, (θ * clampReal (N : ℝ) (g k)) • B k)).trace.re) μ := by
        simpa only [zero_add] using integrable_re_trace_exp_clamped B hB_her (Nat.cast_nonneg N)
          θ Finset.univ 0 Matrix.isHermitian_zero (P := μ)
      rw [show ∫⁻ g, FN N g ∂μ = ENNReal.ofReal
          (∫ g, (exp (∑ k : ι, (θ * clampReal (N : ℝ) (g k)) • B k)).trace.re ∂μ) from
        (ofReal_integral_eq_lintegral_ofReal hFN_int (ae_of_all _ hFN_nn)).symm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hind := real_gaussian_truncated_lieb_induction_zero_one B hB_her (Nat.cast_nonneg N) θ
        Finset.univ 0 Matrix.isHermitian_zero
      simp only [zero_add, ← realGaussianSeriesMeasure_def] at hind
      refine hind.trans ?_
      rw [← Finset.smul_sum]
      have hsum_her : ((θ ^ 2 / 2) • ∑ k : ι, B k ^ 2).IsHermitian :=
        isHermitian_real_smul (Finset.sum_induction _ Matrix.IsHermitian
          (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero fun k _ ↦ (hB_her k).pow 2) _
      have hloew : (θ ^ 2 / 2) • ∑ k : ι, B k ^ 2 ≤
          (θ ^ 2 / 2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
        rw [Matrix.le_iff] at hB_sq_le ⊢
        simpa only [smul_sub, smul_smul] using hB_sq_le.smul (by positivity : 0 ≤ θ ^ 2 / 2)
      have htr_id : (exp ((θ ^ 2 / 2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ))).trace.re =
          D * Real.exp (θ ^ 2 / 2 * σsq) := by
        rw [← cfc_real_exp_eq_exp_complex (isHermitian_real_smul Matrix.isHermitian_one _),
          show (θ ^ 2 / 2 * σsq) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
            algebraMap ℝ _ (θ ^ 2 / 2 * σsq) from (Algebra.algebraMap_eq_smul_one _).symm,
          cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_sum]
        simp only [Complex.real_smul, Nat.cast_add]
        rw [mul_comm, show ((Fintype.card m : ℂ) + (Fintype.card n : ℂ)) = ((D : ℝ) : ℂ) by
          simp [D], ← Complex.ofReal_mul, Complex.ofReal_re]
      simpa only [RCLike.re_eq_complex_re, htr_id] using
        Matrix.re_trace_exp_le_of_le hsum_her hloew
    calc ∫⁻ g, ENNReal.ofReal ((exp (∑ k : ι, (θ * g k) • B k)).trace.re) ∂μ
        = ∫⁻ g, liminf (fun N : ℕ ↦ FN N g) atTop ∂μ :=
          lintegral_congr fun g ↦ ((hFN_lim g).liminf_eq).symm
      _ ≤ liminf (fun N : ℕ ↦ ∫⁻ g, FN N g ∂μ) atTop := lintegral_liminf_le hFN_meas
      _ ≤ ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hFN_bound)
  have hlin_le :
      ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (θ * ‖realGaussianMatrixSeries A g‖)) ∂μ ≤
        ENNReal.ofReal (D * Real.exp (θ ^ 2 / 2 * σsq)) := by
    refine (lintegral_mono fun g ↦ ENNReal.ofReal_le_ofReal
      (exp_mul_opNorm_le_re_trace_exp_hermitize hmn _ θ)).trans ?_
    simpa only [hdecomp] using hfatou
  have hcont_lhs : Continuous (fun g : ι → ℝ ↦ Real.exp (θ * ‖realGaussianMatrixSeries A g‖)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_realGaussianMatrixSeries A).norm)
  have hint_exp : Integrable (fun g : ι → ℝ ↦
      Real.exp (θ * ‖realGaussianMatrixSeries A g‖)) μ :=
    (integrable_toReal_of_lintegral_ne_top hcont_lhs.measurable.ennreal_ofReal.aemeasurable
      (hlin_le.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (ae_of_all _ fun g ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlin_le
  exact ⟨hlin_le, hint_exp⟩

/-- **Exponential moment integrability for real-coefficient matrix Gaussian series.**
For any `2 ≤ Fintype.card m + Fintype.card n`, `A : ι → Matrix m n ℂ`, and `θ : ℝ`,
`g ↦ Real.exp (θ * ‖realGaussianMatrixSeries A g‖)` is integrable under
`realGaussianSeriesMeasure ι`. -/
theorem integrable_exp_mul_opNorm_realGaussianMatrixSeries
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ) (θ : ℝ) :
    Integrable (fun g ↦ Real.exp (θ * ‖realGaussianMatrixSeries A g‖))
      (realGaussianSeriesMeasure ι) := by
  classical
  exact (mgf_and_integrable_realGaussianMatrixSeries hmn A θ).2

/-- **Laplace transform bound for real-coefficient complex matrix Gaussian series.**
For finite `m, n, ι` with `2 ≤ Fintype.card m + Fintype.card n`, `A : ι → Matrix m n ℂ`, and
`θ : ℝ`, `𝔼[exp(θ ‖realGaussianMatrixSeries A g‖)]` is bounded by
`(|m| + |n|) exp((θ² / 2) complexMatrixVarianceStat A)`. -/
theorem integral_exp_mul_opNorm_realGaussianMatrixSeries_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ) (θ : ℝ) :
    ∫ g, Real.exp (θ * ‖realGaussianMatrixSeries A g‖) ∂realGaussianSeriesMeasure ι ≤
      (Fintype.card m + Fintype.card n) * Real.exp (θ ^ 2 / 2 * complexMatrixVarianceStat A) :=
  (mgf_and_integrable_realGaussianMatrixSeries hmn A θ).1

/-- **Tropp's Matrix Gaussian Tail Bound (non-strict inequality form).**
When `2 ≤ Fintype.card m + Fintype.card n`, `0 < complexMatrixVarianceStat A`, and `0 ≤ l`,
`P(l ≤ ‖realGaussianMatrixSeries A g‖) ≤ (|m| + |n|) exp(-l² / (2 complexMatrixVarianceStat A))`. -/
theorem measureReal_opNorm_realGaussianMatrixSeries_ge_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ)
    (hσ : 0 < complexMatrixVarianceStat A) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure ι).real {g | l ≤ ‖realGaussianMatrixSeries A g‖} ≤
      (Fintype.card m + Fintype.card n) *
        Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat A)) := by
  set μ := realGaussianSeriesMeasure ι
  set σsq := complexMatrixVarianceStat A
  set θ : ℝ := l / σsq
  have hθ : 0 ≤ θ := div_nonneg hl hσ.le
  have hsub : {g : ι → ℝ | l ≤ ‖realGaussianMatrixSeries A g‖} ⊆
      {g : ι → ℝ | Real.exp (θ * l) ≤ Real.exp (θ * ‖realGaussianMatrixSeries A g‖)} :=
    fun g hg ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg hθ)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_opNorm_realGaussianMatrixSeries hmn A θ) (Real.exp (θ * l))
  have hmgf := integral_exp_mul_opNorm_realGaussianMatrixSeries_le hmn A θ
  have hle_exp : Real.exp (θ * l) * μ.real {g | l ≤ ‖realGaussianMatrixSeries A g‖} ≤
      (Fintype.card m + Fintype.card n) * Real.exp (θ ^ 2 / 2 * σsq) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hmgf)
  have hmul : μ.real {g | l ≤ ‖realGaussianMatrixSeries A g‖} ≤
      Real.exp (-(θ * l)) * ((Fintype.card m + Fintype.card n) * Real.exp (θ ^ 2 / 2 * σsq)) := by
    rw [Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hle_exp
  have hexp_eq : Real.exp (-(θ * l)) * Real.exp (θ ^ 2 / 2 * σsq) =
      Real.exp (-l ^ 2 / (2 * σsq)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [θ]
    field_simp [hσ.ne']
    ring
  calc μ.real {g | l ≤ ‖realGaussianMatrixSeries A g‖}
      ≤ Real.exp (-(θ * l)) *
          ((Fintype.card m + Fintype.card n) * Real.exp (θ ^ 2 / 2 * σsq)) := hmul
    _ = (Fintype.card m + Fintype.card n) *
          (Real.exp (-(θ * l)) * Real.exp (θ ^ 2 / 2 * σsq)) := by ring
    _ = (Fintype.card m + Fintype.card n) * Real.exp (-l ^ 2 / (2 * σsq)) := by rw [hexp_eq]

/-- **Tropp's Matrix Gaussian Tail Bound (strict inequality form, Tropp 2015 Theorem 4.1.1).**
When `2 ≤ Fintype.card m + Fintype.card n`, `0 < complexMatrixVarianceStat A`, and `0 ≤ l`,
`P(l < ‖realGaussianMatrixSeries A g‖) ≤ (|m| + |n|) exp(-l² / (2 complexMatrixVarianceStat A))`. -/
theorem measureReal_opNorm_realGaussianMatrixSeries_gt_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ)
    (hσ : 0 < complexMatrixVarianceStat A) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure ι).real {g | l < ‖realGaussianMatrixSeries A g‖} ≤
      (Fintype.card m + Fintype.card n) *
        Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat A)) := by
  have hsub : {g : ι → ℝ | l < ‖realGaussianMatrixSeries A g‖} ⊆
      {g : ι → ℝ | l ≤ ‖realGaussianMatrixSeries A g‖} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    exact hg.le
  exact (measureReal_mono hsub).trans
    (measureReal_opNorm_realGaussianMatrixSeries_ge_le hmn A hσ hl)

/-- **Tropp's Matrix Gaussian Lower Tail Bound.**
When `2 ≤ Fintype.card m + Fintype.card n`, `0 < complexMatrixVarianceStat A`, and `0 ≤ l`,
`1 - (|m| + |n|) exp(-l² / (2 complexMatrixVarianceStat A)) ≤
P(‖realGaussianMatrixSeries A g‖ ≤ l)`. -/
theorem one_sub_le_measureReal_opNorm_realGaussianMatrixSeries_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ)
    (hσ : 0 < complexMatrixVarianceStat A) {l : ℝ} (hl : 0 ≤ l) :
    1 - (Fintype.card m + Fintype.card n) *
        Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat A)) ≤
      (realGaussianSeriesMeasure ι).real {g | ‖realGaussianMatrixSeries A g‖ ≤ l} := by
  have hm : MeasurableSet {g : ι → ℝ | l < ‖realGaussianMatrixSeries A g‖} :=
    measurableSet_Ioi.preimage (continuous_realGaussianMatrixSeries A).norm.measurable
  have hcompl : {g : ι → ℝ | ‖realGaussianMatrixSeries A g‖ ≤ l} =
      {g : ι → ℝ | l < ‖realGaussianMatrixSeries A g‖}ᶜ := by
    ext g; simp
  rw [hcompl, measureReal_compl hm, probReal_univ]
  linarith [measureReal_opNorm_realGaussianMatrixSeries_gt_le hmn A hσ hl]

/-- **Square `r × r` Tropp Matrix Gaussian Tail Bound (strict inequality form).** -/
theorem measureReal_opNorm_realGaussianMatrixSeries_fin_gt_le
    {r : ℕ} {ι : Type*} [Fintype ι] (hr : 1 ≤ r) (B : ι → Matrix (Fin r) (Fin r) ℂ)
    (hσ : 0 < complexMatrixVarianceStat B) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure ι).real {g | l < ‖realGaussianMatrixSeries B g‖} ≤
      2 * (r : ℝ) * Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat B)) := by
  have hmn : 2 ≤ Fintype.card (Fin r) + Fintype.card (Fin r) := by
    simp only [Fintype.card_fin]; omega
  simpa only [Fintype.card_fin, two_mul] using
    measureReal_opNorm_realGaussianMatrixSeries_gt_le hmn B hσ hl

/-- **Square `r × r` Tropp Matrix Gaussian Tail Bound (non-strict inequality form).** -/
theorem measureReal_opNorm_realGaussianMatrixSeries_fin_ge_le
    {r : ℕ} {ι : Type*} [Fintype ι] (hr : 1 ≤ r) (B : ι → Matrix (Fin r) (Fin r) ℂ)
    (hσ : 0 < complexMatrixVarianceStat B) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure ι).real {g | l ≤ ‖realGaussianMatrixSeries B g‖} ≤
      2 * (r : ℝ) * Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat B)) := by
  have hmn : 2 ≤ Fintype.card (Fin r) + Fintype.card (Fin r) := by
    simp only [Fintype.card_fin]; omega
  simpa only [Fintype.card_fin, two_mul] using
    measureReal_opNorm_realGaussianMatrixSeries_ge_le hmn B hσ hl

/-- **General Square Matrix Tropp Tail Bound (strict inequality form).** -/
theorem measureReal_opNorm_realGaussianMatrixSeries_square_gt_le
    {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] [Nonempty d]
    (B : ι → Matrix d d ℂ) (hσ : 0 < complexMatrixVarianceStat B) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure ι).real {g | l < ‖realGaussianMatrixSeries B g‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat B)) := by
  have hmn : 2 ≤ Fintype.card d + Fintype.card d := by
    have hd : 1 ≤ Fintype.card d := Fintype.card_pos; omega
  simpa only [two_mul] using
    measureReal_opNorm_realGaussianMatrixSeries_gt_le hmn B hσ hl

/-- **General Square Matrix Tropp Tail Bound (non-strict inequality form).** -/
theorem measureReal_opNorm_realGaussianMatrixSeries_square_ge_le
    {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] [Nonempty d]
    (B : ι → Matrix d d ℂ) (hσ : 0 < complexMatrixVarianceStat B) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure ι).real {g | l ≤ ‖realGaussianMatrixSeries B g‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat B)) := by
  have hmn : 2 ≤ Fintype.card d + Fintype.card d := by
    have hd : 1 ≤ Fintype.card d := Fintype.card_pos; omega
  simpa only [two_mul] using
    measureReal_opNorm_realGaussianMatrixSeries_ge_le hmn B hσ hl

end TroppRealGaussianSeries

/-! ### 3. Polylogarithmic Fourth-Moment Bound -/

section FourthMoment

open scoped Matrix.Norms.L2Operator

private lemma eq_zero_of_complexMatrixVarianceStat_eq_zero
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    {A : ι → Matrix m n ℂ} (hσ0 : complexMatrixVarianceStat A = 0) (k : ι) :
    A k = 0 := by
  have hmax0 : ‖∑ j, A j * (A j)ᴴ‖ ≤ 0 := by
    simpa only [hσ0] using norm_sum_mul_conjTranspose_le_complexMatrixVarianceStat A
  have hsum0 : ∑ j, A j * (A j)ᴴ = 0 := norm_le_zero_iff.mp hmax0
  ext i j
  have hdiag : (∑ l, A l * (A l)ᴴ) i i = 0 := by rw [hsum0]; rfl
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum] at hdiag
  have hreal : ∑ l : ι, ∑ r : n, Complex.normSq (A l i r) = 0 :=
    Complex.ofReal_eq_zero.mp hdiag
  have hterm0 : ∑ r : n, Complex.normSq (A k i r) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _) |>.mp hreal k
      (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ ↦ Complex.normSq_nonneg _) |>.mp hterm0 j (Finset.mem_univ j))

private lemma integral_Ioi_four_mul_cube_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ 4 * t ^ 3 * Real.exp (-a * t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), 4 * t ^ 3 * Real.exp (-a * t ^ 2) = 2 / a ^ 2 := by
  have hint_base : IntegrableOn (fun t : ℝ ↦ t ^ (3 : ℝ) * Real.exp (-a * t ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq ha (s := 3) (by norm_num)
  have hint : IntegrableOn (fun t : ℝ ↦ 4 * t ^ 3 * Real.exp (-a * t ^ 2)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_base.const_mul 4) (fun t ht ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at ht
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine ⟨hint, ?_⟩
  have heq : ∫ t in Set.Ioi (0 : ℝ), 4 * t ^ 3 * Real.exp (-a * t ^ 2) =
      4 * ∫ t in Set.Ioi (0 : ℝ), t ^ (3 : ℝ) * Real.exp (-a * t ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mem_Ioi] at ht
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]
    ring
  rw [heq, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) ha]
  have hgamma : Real.Gamma (((3 : ℝ) + 1) / 2) = 1 := by
    rw [show ((3 : ℝ) + 1) / 2 = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have hrpow : a ^ (-((3 : ℝ) + 1) / 2) = (a ^ 2)⁻¹ := by
    rw [show -((3 : ℝ) + 1) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  rw [hgamma, hrpow]; ring

/-- **Polylogarithmic Fourth-Moment Bound.**
When `2 ≤ Fintype.card m + Fintype.card n`, `0 ≤ c`, and
`complexMatrixVarianceStat A ≤ c * Real.log (Fintype.card m + Fintype.card n)`,
`𝔼[‖realGaussianMatrixSeries A g‖⁴] ≤ (16 + 32 / (Real.log 2)²) * c² * (Real.log (|m| + |n|))⁴`. -/
theorem integral_opNorm_pow_four_realGaussianMatrixSeries_le
    {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n]
    (hmn : 2 ≤ Fintype.card m + Fintype.card n) (A : ι → Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hvar : complexMatrixVarianceStat A ≤ c * Real.log (Fintype.card m + Fintype.card n)) :
    ∫ g, ‖realGaussianMatrixSeries A g‖ ^ 4 ∂realGaussianSeriesMeasure ι ≤
      (16 + 32 / (Real.log 2) ^ 2) * c ^ 2 *
        (Real.log (Fintype.card m + Fintype.card n)) ^ 4 := by
  set μ := realGaussianSeriesMeasure ι
  set σsq := complexMatrixVarianceStat A
  set D : ℝ := (Fintype.card m : ℝ) + Fintype.card n
  set L : ℝ := Real.log D
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hmn
  have hD_pos : 0 < D := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hD_ge2
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hlog2_le
  have hcL : 0 ≤ c * L := mul_nonneg hc hL_pos.le
  by_cases hσ0 : σsq = 0
  · have hA0 : ∀ k : ι, A k = 0 := eq_zero_of_complexMatrixVarianceStat_eq_zero hσ0
    have hZ0 : ∀ g : ι → ℝ, realGaussianMatrixSeries A g = 0 := fun g ↦ by
      simp [realGaussianMatrixSeries_def, hA0]
    simp only [hZ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    positivity
  have hσ_pos : 0 < σsq := lt_of_le_of_ne (complexMatrixVarianceStat_nonneg A) (Ne.symm hσ0)
  set X : (ι → ℝ) → ℝ := fun g ↦ ‖realGaussianMatrixSeries A g‖
  have hX_cont : Continuous X := (continuous_realGaussianMatrixSeries A).norm
  have hint4 : Integrable (fun g ↦ X g ^ 4) μ := integrable_opNorm_pow_realGaussianMatrixSeries A 4
  have hcake : ∫⁻ g, ENNReal.ofReal (X g ^ 4) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) := by
    have hpow_eq (g : ι → ℝ) : ∫ t in (0 : ℝ)..X g, 4 * t ^ 3 = X g ^ 4 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    simpa only [X, hpow_eq] using lintegral_comp_eq_lintegral_meas_lt_mul μ
      (ae_of_all _ fun g ↦ norm_nonneg _) hX_cont.measurable.aemeasurable
      (fun t _ ↦ (by fun_prop : Continuous fun u : ℝ ↦ 4 * u ^ 3).intervalIntegrable 0 t)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht; positivity)
  set u₀ : ℝ := 2 * Real.sqrt (σsq * L)
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_sq : u₀ ^ 2 = 4 * σsq * L := by
    dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpt_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) ≤
        (Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ENNReal.ofReal (4 * t ^ 3) +
          ENNReal.ofReal (4 * t ^ 3 * Real.exp (-(4 * σsq)⁻¹ * t ^ 2)) := by
    intro t ht
    rw [mem_Ioi] at ht
    have hcoeff_nn : 0 ≤ 4 * t ^ 3 := by positivity
    have hmeas_le : μ {g | t < X g} ≤
        (Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t +
          ENNReal.ofReal (Real.exp (-t ^ 2 / (4 * σsq))) := by
      rcases le_or_gt t u₀ with ht_le | hu₀_lt
      · have hmem : t ∈ Set.Ioc (0 : ℝ) u₀ := ⟨ht, ht_le⟩
        rw [Set.indicator_of_mem hmem]
        exact (prob_le_one (μ := μ)).trans le_self_add
      · refine le_add_of_nonneg_of_le bot_le ?_
        have htail := measureReal_opNorm_realGaussianMatrixSeries_gt_le hmn A hσ_pos ht.le
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
        change D * Real.exp (-t ^ 2 / (2 * σsq)) ≤ Real.exp (-t ^ 2 / (4 * σsq))
        rw [show D = Real.exp L from (Real.exp_log hD_pos).symm, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq_lt : 4 * σsq * L < t ^ 2 := by rw [← hu₀_sq]; exact sq_lt_sq' (by linarith) hu₀_lt
        have hL_lt : L < t ^ 2 / (4 * σsq) :=
          (lt_div_iff₀ (by positivity : 0 < 4 * σsq)).mpr (by linarith)
        linarith [show -t ^ 2 / (2 * σsq) = -(2 * (t ^ 2 / (4 * σsq))) by ring,
          show -t ^ 2 / (4 * σsq) = -(t ^ 2 / (4 * σsq)) by ring]
    calc μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3)
        ≤ ((Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t +
            ENNReal.ofReal (Real.exp (-t ^ 2 / (4 * σsq)))) * ENNReal.ofReal (4 * t ^ 3) :=
          mul_le_mul_of_nonneg_right hmeas_le bot_le
      _ = (Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ENNReal.ofReal (4 * t ^ 3) +
            ENNReal.ofReal (4 * t ^ 3 * Real.exp (-(4 * σsq)⁻¹ * t ^ 2)) := by
          rw [add_mul]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have harg : -t ^ 2 / (4 * σsq) = -(4 * σsq)⁻¹ * t ^ 2 := by ring
          rw [harg, mul_comm]
  have hpiece1 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ENNReal.ofReal (4 * t ^ 3) =
        ENNReal.ofReal (u₀ ^ 4) := by
    have hind_eq : ∀ t : ℝ,
        (Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ENNReal.ofReal (4 * t ^ 3) =
          (Set.Ioc (0 : ℝ) u₀).indicator (fun t ↦ ENNReal.ofReal (4 * t ^ 3)) t := by
      intro t; by_cases ht : t ∈ Set.Ioc (0 : ℝ) u₀ <;> simp [ht]
    simp_rw [hind_eq]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ 4 * t ^ 3) (Set.Ioc 0 u₀) :=
      (by fun_prop : Continuous fun t : ℝ ↦ 4 * t ^ 3).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        have ht0 : 0 < t := ht.1; positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hu₀_pos.le, intervalIntegral.integral_const_mul,
      integral_pow]
    ring
  obtain ⟨hint_tail, heval_tail⟩ :=
    integral_Ioi_four_mul_cube_mul_exp_neg_mul_sq (a := (4 * σsq)⁻¹) (by positivity)
  have hpiece2 :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 * t ^ 3 * Real.exp (-(4 * σsq)⁻¹ * t ^ 2)) =
        ENNReal.ofReal (32 * σsq ^ 2) := by
    have hnn_tail : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        0 ≤ 4 * t ^ 3 * Real.exp (-(4 * σsq)⁻¹ * t ^ 2) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tail hnn_tail, heval_tail]
    congr 1; field_simp [hσ_pos.ne']; ring
  have hlint_sum :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) ≤
        ENNReal.ofReal (u₀ ^ 4 + 32 * σsq ^ 2) := by
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt_le)).trans ?_
    have hf_meas : Measurable (fun t : ℝ ↦
        (Set.Ioc (0 : ℝ) u₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ENNReal.ofReal (4 * t ^ 3)) :=
      (measurable_const.indicator measurableSet_Ioc).mul
        (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [lintegral_add_left hf_meas
      (fun t : ℝ ↦ ENNReal.ofReal (4 * t ^ 3 * Real.exp (-(4 * σsq)⁻¹ * t ^ 2))),
      hpiece1, hpiece2, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hcake' : ENNReal.ofReal (∫ g, X g ^ 4 ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) :=
    (ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun g ↦ by positivity)).trans hcake
  have hint_le : ∫ g, X g ^ 4 ∂μ ≤ u₀ ^ 4 + 32 * σsq ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hcake' ▸ hlint_sum)
  have hu₀_four : u₀ ^ 4 = 16 * σsq ^ 2 * L ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu₀_sq]; ring
  have hσ_sq_le : σsq ^ 2 ≤ c ^ 2 * L ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith) hvar
  have hterm1 : 16 * σsq ^ 2 * L ^ 2 ≤ 16 * c ^ 2 * L ^ 4 := by
    calc 16 * σsq ^ 2 * L ^ 2
        ≤ 16 * (c ^ 2 * L ^ 2) * L ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_sq_le (by positivity))
            (sq_nonneg L)
      _ = 16 * c ^ 2 * L ^ 4 := by ring
  have hterm2 : 32 * σsq ^ 2 ≤ (32 / (Real.log 2) ^ 2) * c ^ 2 * L ^ 4 := by
    have hdiv_ge : 1 ≤ L ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (sq_pos_of_pos hlog2_pos)).mpr (pow_le_pow_left₀ hlog2_pos.le hlog2_le 2)
    calc 32 * σsq ^ 2 = (32 * σsq ^ 2) * 1 := (mul_one _).symm
      _ ≤ (32 * (c ^ 2 * L ^ 2)) * (L ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hσ_sq_le (by positivity)) hdiv_ge
            zero_le_one (by positivity)
      _ = (32 / (Real.log 2) ^ 2) * c ^ 2 * L ^ 4 := by ring
  calc ∫ g, X g ^ 4 ∂μ ≤ u₀ ^ 4 + 32 * σsq ^ 2 := hint_le
    _ = 16 * σsq ^ 2 * L ^ 2 + 32 * σsq ^ 2 := by rw [hu₀_four]
    _ ≤ 16 * c ^ 2 * L ^ 4 + (32 / (Real.log 2) ^ 2) * c ^ 2 * L ^ 4 := add_le_add hterm1 hterm2
    _ = (16 + 32 / (Real.log 2) ^ 2) * c ^ 2 * L ^ 4 := by ring

/-- **Existential Constant Polylogarithmic Fourth-Moment Bound.**
There exists a universal constant `C > 0` such that for all finite `m, n, ι` with
`2 ≤ Fintype.card m + Fintype.card n` and `complexMatrixVarianceStat A ≤ c * Real.log (|m| + |n|)`
(`c ≥ 0`), `𝔼[‖realGaussianMatrixSeries A g‖⁴] ≤ C * c² * (Real.log (|m| + |n|))⁴`. -/
theorem exists_integral_opNorm_pow_four_realGaussianMatrixSeries_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι] [DecidableEq m] [DecidableEq n],
        2 ≤ Fintype.card m + Fintype.card n →
        ∀ (A : ι → Matrix m n ℂ) {c : ℝ}, 0 ≤ c →
        complexMatrixVarianceStat A ≤ c * Real.log (Fintype.card m + Fintype.card n) →
        ∫ g, ‖realGaussianMatrixSeries A g‖ ^ 4 ∂realGaussianSeriesMeasure ι ≤
          C * c ^ 2 * (Real.log (Fintype.card m + Fintype.card n)) ^ 4 := by
  refine ⟨16 + 32 / (Real.log 2) ^ 2, by positivity, ?_⟩
  intro m n ι _ _ _ _ _ hmn A c hc hvar
  exact integral_opNorm_pow_four_realGaussianMatrixSeries_le hmn A hc hvar

end FourthMoment

/-! ### 4. Non-Vacuity Witness and Denominator Factor-of-2 Sharpness Counterexample -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_real_smul_one_fin_two (x : ℝ) :
    ‖(x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = |x| := by
  have hdiag : (x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (x : ℂ)) := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
  simp [Real.norm_eq_abs]

private lemma integral_abs_eval_zero_fin_one_real :
    ∫ g : Fin 1 → ℝ, |g 0| ∂realGaussianSeriesMeasure (Fin 1) = Real.sqrt (2 / Real.pi) := by
  rw [realGaussianSeriesMeasure_def]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
  have hmap := integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ continuous_abs.aestronglyMeasurable (μ := gaussianReal 0 1))
  rw [hmp.map_eq] at hmap
  rw [← hmap]
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- **Non-vacuity witness on `Fin 2`.** For `ι = Fin 1`, `m = n = Fin 2`, and `A 0 = 1`, the
variance statistic equals `1`, the expected operator norm equals `√(2 / π)`, and Tropp's
exponential tail bound `P(l < ‖Z(g)‖) ≤ 4 exp(-l² / 2)` holds for all `l ≥ 0`. -/
theorem exists_realGaussianMatrixSeries_fin_two_witness :
    ∃ A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ,
      complexMatrixVarianceStat A = 1 ∧
      (∀ l : ℝ, 0 ≤ l →
        (realGaussianSeriesMeasure (Fin 1)).real {g | l < ‖realGaussianMatrixSeries A g‖} ≤
          4 * Real.exp (-l ^ 2 / 2)) ∧
      ∫ g, ‖realGaussianMatrixSeries A g‖ ∂realGaussianSeriesMeasure (Fin 1) =
        Real.sqrt (2 / Real.pi) := by
  refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
  · simp [complexMatrixVarianceStat_def]
  · intro l hl
    have hvar : complexMatrixVarianceStat (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      simp [complexMatrixVarianceStat_def]
    have h := measureReal_opNorm_realGaussianMatrixSeries_gt_le (by decide)
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (by rw [hvar]; exact zero_lt_one) hl
    simpa [hvar, show (2 : ℝ) + 2 = 4 by norm_num] using h
  · have hpt (g : Fin 1 → ℝ) :
        ‖realGaussianMatrixSeries (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) g‖ = |g 0| := by
      simp only [realGaussianMatrixSeries_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact l2_opNorm_real_smul_one_fin_two (g 0)
    simp_rw [hpt]
    exact integral_abs_eval_zero_fin_one_real

/-- **Denominator factor-of-2 sharpness counterexample.**
At `m = n = Fin 2`, `ι = Fin 1`, `B 0 = 1`, and `l = 3`, we have `complexMatrixVarianceStat B = 1`
and `4 * Real.exp (-3 ^ 2 / complexMatrixVarianceStat B) < P(3 < ‖realGaussianMatrixSeries B g‖)`,
showing that the factor `2` in the denominator `2 * complexMatrixVarianceStat B` of Tropp's
inequality cannot be omitted. -/
theorem counterexample_realGaussianMatrixSeries_missing_two :
    let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    complexMatrixVarianceStat B = 1 ∧
      4 * Real.exp (-3 ^ 2 / complexMatrixVarianceStat B) <
        (realGaussianSeriesMeasure (Fin 1)).real {g | 3 < ‖realGaussianMatrixSeries B g‖} := by
  dsimp only
  have hvar : complexMatrixVarianceStat (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    simp [complexMatrixVarianceStat_def]
  refine ⟨hvar, ?_⟩
  rw [hvar, div_one]
  have hpt (g : Fin 1 → ℝ) :
      ‖realGaussianMatrixSeries (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) g‖ = |g 0| := by
    simp only [realGaussianMatrixSeries_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    exact l2_opNorm_real_smul_one_fin_two (g 0)
  simp_rw [hpt]
  have hmp : MeasurePreserving (fun g : Fin 1 → ℝ ↦ g 0)
      (realGaussianSeriesMeasure (Fin 1)) (gaussianReal 0 1) := by
    rw [realGaussianSeriesMeasure_def]
    exact measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
  have hs_null : NullMeasurableSet {x : ℝ | 3 < |x|} (gaussianReal 0 1) :=
    (measurableSet_Ioi.preimage continuous_abs.measurable).nullMeasurableSet
  have heq_set : {g : Fin 1 → ℝ | 3 < |g 0|} = (fun g : Fin 1 → ℝ ↦ g 0) ⁻¹' {x : ℝ | 3 < |x|} :=
    rfl
  rw [heq_set, hmp.measureReal_preimage hs_null]
  have hsub : Set.Ioi (3 : ℝ) ∪ Set.Iio (-3 : ℝ) ⊆ {x : ℝ | 3 < |x|} := by
    rintro x (hx | hx)
    · exact hx.trans_le (le_abs_self x)
    · rw [Set.mem_Iio] at hx
      exact (by linarith : (3 : ℝ) < -x).trans_le (neg_le_abs x)
  have hdisj : Disjoint (Set.Ioi (3 : ℝ)) (Set.Iio (-3 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Set.mem_Ioi] at h1; rw [Set.mem_Iio] at h2; linarith
  have hunion : (gaussianReal 0 1).real (Set.Ioi (3 : ℝ)) +
      (gaussianReal 0 1).real (Set.Iio (-3 : ℝ)) ≤
      (gaussianReal 0 1).real {x : ℝ | 3 < |x|} := by
    rw [← measureReal_union hdisj measurableSet_Iio]
    exact measureReal_mono hsub
  have hsym : (gaussianReal 0 1).real (Set.Iio (-3 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (3 : ℝ)) := by
    have hneg_map : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (3 : ℝ) = Set.Iio (-3 : ℝ) := by
      ext x; simp [lt_neg]
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi, hneg_map]
  have htail : (1 / 2 : ℝ) * gaussianPDFReal 0 1 (3 + 1 / 2) ≤
      (gaussianReal 0 1).real (Set.Ioi (3 : ℝ)) :=
    TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
      (m := 0) 1 (by norm_num) (t := 1 / 2)
  have hpdf : gaussianPDFReal 0 1 (3 + 1 / 2) ≤
      (gaussianReal 0 1).real {x : ℝ | 3 < |x|} := by
    linarith
  have hpdf_eq : gaussianPDFReal 0 1 (3 + 1 / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-49 / 8) := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    have hpi : 2 * Real.pi < (3 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
    exact (Real.sqrt_lt' (by norm_num)).mpr hpi
  have hexp_gt : 12 < Real.exp (23 / 8) := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 / 8 + 1 : ℝ) ≤ Real.exp (7 / 8) := Real.add_one_le_exp (7 / 8)
    have hsplit : Real.exp (23 / 8) = Real.exp 1 * Real.exp 1 * Real.exp (7 / 8) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]; nlinarith
  have hstrict : 4 * Real.exp (-3 ^ 2) < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-49 / 8) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp49_pos : 0 < Real.exp (-49 / 8) := Real.exp_pos _
    have h9 : Real.exp (-3 ^ 2) = Real.exp (-49 / 8) / Real.exp (23 / 8) := by
      rw [← Real.exp_sub]; congr 1; norm_num
    rw [h9]
    have h2 : 4 / Real.exp (23 / 8) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← one_div, div_lt_div_iff₀ (by positivity) hsqrt_pos]
      linarith
    calc 4 * (Real.exp (-49 / 8) / Real.exp (23 / 8))
        = (4 / Real.exp (23 / 8)) * Real.exp (-49 / 8) := by ring
      _ < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-49 / 8) :=
          mul_lt_mul_of_pos_right h2 hexp49_pos
  exact hstrict.trans_le (hpdf_eq ▸ hpdf)

end Witnesses

end ProbabilityTheory
