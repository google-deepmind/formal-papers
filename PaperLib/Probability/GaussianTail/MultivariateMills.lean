module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Savage's Multivariate Mills' Ratio

This module formalizes Savage's multivariate Mills' ratio theorem (I. R. Savage, *J. Res. Nat. Bur.
Standards Sect. B* **66B**, 1962, 93–96) for centered multivariate Gaussian upper orthant
probabilities on finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`.

For a symmetric positive-definite covariance matrix $V \in \mathbb{R}^{\iota \times \iota}$ with
precision matrix $M = V^{-1}$, threshold vector $a \in \mathbb{R}^\iota$, centered Gaussian density
$f_V$, precision drift $\Delta_i = \sum_j a_j M_{ji} = (M a)_i$, and upper orthant tail
$F(a, V) = \mathcal{N}(0, V)(\{x : \forall i,\, x_i > a_i\})$, shifting $(a_1, \infty) \times
\cdots \times (a_d, \infty)$ to $(0, \infty)^\iota$ yields
$$
  F(a, V) = f_V(a) \int_{(0, \infty)^\iota}
    \exp\!\left(-\sum_{i \in \iota} \Delta_i t_i - \frac{1}{2} t^{\mathsf{T}} M t\right)\mathrm{d}t.
$$
When $\iota$ is nonempty and $\Delta_i > 0$ for all $i \in \iota$, normalizing by the product
exponential density $p_\Delta(t) = \prod_k \Delta_k e^{-\Delta_k t_k}$ and integrating the strict
inequalities $1 - u < e^{-u} < 1$ ($u = \frac{1}{2} t^{\mathsf{T}} M t > 0$) via Fubini–Tonelli
gives Savage's strict two-sided bounds:
$$
  1 - \frac{1}{2}\sum_{i \in \iota}\sum_{j \in \iota}
    \frac{M_{ij}(1 + \delta_{ij})}{\Delta_i \Delta_j}
  < \frac{F(a, V)}{f_V(a)\bigl(\prod_{i \in \iota} \Delta_i\bigr)^{-1}}
  < 1.
$$

## Main declarations

- `ProbabilityTheory.multivariateGaussianQ`, `ProbabilityTheory.multivariateGaussianQ_def`,
  `ProbabilityTheory.multivariateMillsDrift`, `ProbabilityTheory.multivariateMillsDrift_def`,
  `ProbabilityTheory.multivariateMillsError`, `ProbabilityTheory.multivariateMillsError_def`:
  centered multivariate Gaussian upper orthant tail $F(a, V)$, precision drift $\Delta(a, M)$, and
  Savage's second-order remainder $\mathcal{E}(a, M)$.
- `ProbabilityTheory.HasLaw.measureReal_forall_gt_eq_multivariateGaussianQ`,
  `ProbabilityTheory.multivariateGaussianQ_pos`,
  `ProbabilityTheory.multivariateGaussianQ_eq_setIntegral_pdf`,
  `ProbabilityTheory.multivariateGaussianPDFReal_zero_eq_inv_det`,
  `ProbabilityTheory.multivariateGaussianPDFReal_zero_add`,
  `ProbabilityTheory.multivariateGaussianQ_eq_pdf_mul_integral_posOrthant`: probability bounds,
  strict positivity, precision-determinant density formula, and shifted positive-orthant integral
  representation.
- `ProbabilityTheory.multivariateGaussianQ_one`, `ProbabilityTheory.multivariateGaussianQ_unique`,
  `ProbabilityTheory.measurePreserving_submatrix_multivariateGaussian`,
  `ProbabilityTheory.multivariateGaussianQ_submatrix_embedding`,
  `ProbabilityTheory.multivariateGaussianQ_submatrix_finset`: identity-covariance product
  factorization $\prod_i Q(a_i)$, univariate specialization, and principal-submatrix
  marginalization along coordinate embeddings and finite subsets.
- `ProbabilityTheory.multivariateGaussianQ_div_lt_one`,
  `ProbabilityTheory.one_sub_multivariateMillsError_lt_div`,
  `ProbabilityTheory.savage_multivariate_mills_ratio`,
  `ProbabilityTheory.HasLaw.savage_multivariate_mills_ratio`,
  `ProbabilityTheory.multivariateGaussianQ_lt_pdf_mul_inv_prod_drift`,
  `ProbabilityTheory.pdf_mul_inv_prod_drift_mul_one_sub_lt_multivariateGaussianQ`: Savage's strict
  two-sided multivariate Mills' ratio bounds in normalized-ratio, random-vector, and division-free
  product forms.
- `ProbabilityTheory.multivariateGaussianQ_div_eq_one_of_isEmpty`,
  `ProbabilityTheory.not_multivariateGaussianQ_lt_pdf_mul_inv_prod_drift_fin1_neg_one`,
  `ProbabilityTheory.not_one_sub_multivariateMillsError_lt_div_fin1_neg_one`,
  `ProbabilityTheory.not_multivariateGaussianQ_div_lt_one_fin2_neg_one`,
  `ProbabilityTheory.bivariateCorrelatedCov`, `ProbabilityTheory.posDef_bivariateCorrelatedCov`,
  `ProbabilityTheory.savage_multivariate_mills_ratio_bivariateCorrelatedCov_three`,
  `ProbabilityTheory.savage_multivariate_mills_ratio_bivariateCorrelatedCov_four`: hypothesis
  sharpness for $\iota \ne \emptyset$ and $\Delta_i > 0$, together with an explicit non-diagonal
  correlated bivariate benchmark.

## References

* Nabaneet Das, Subir K. Bhandari, *Correction Factor of FWER for Normal Distribution in Nearly
  Independent Setup*, arXiv:2306.10546 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Matrix
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Definitions and basic algebraic API -/

/-- Centered multivariate Gaussian upper orthant tail probability
$F(a, V) = \mathcal{N}(0, V)(\{x \in \mathbb{R}^\iota : \forall i,\, x_i > a_i\})$. -/
def multivariateGaussianQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) : ℝ :=
  (multivariateGaussian 0 V).real {x | ∀ i, a i < x i}

/-- Defining measure formula for `ProbabilityTheory.multivariateGaussianQ`. -/
theorem multivariateGaussianQ_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a = (multivariateGaussian 0 V).real {x | ∀ i, a i < x i} := by
  rfl

/-- Precision drift vector $\Delta(a, M)_i = \sum_{j \in \iota} a_j M_{ji}$ associated with a
matrix $M \in \mathbb{R}^{\iota \times \iota}$ and threshold $a \in \mathbb{R}^\iota$. -/
def multivariateMillsDrift {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  ∑ j, a j * M j i

/-- Defining function formula for `ProbabilityTheory.multivariateMillsDrift`. -/
theorem multivariateMillsDrift_def {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    multivariateMillsDrift M a = fun i ↦ ∑ j, a j * M j i := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.multivariateMillsDrift`. -/
@[simp, grind =]
theorem multivariateMillsDrift_apply {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (i : ι) :
    multivariateMillsDrift M a i = ∑ j, a j * M j i := by
  rfl

/-- For a symmetric matrix $M$, the precision drift $\Delta(a, M)_i$ agrees with $(M a)_i$. -/
theorem multivariateMillsDrift_eq_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (a : EuclideanSpace ℝ ι) (i : ι) :
    multivariateMillsDrift M a i = (M.mulVec a.ofLp) i := by
  simp only [multivariateMillsDrift_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM.apply j i, mul_comm]

/-- For the identity matrix, the precision drift vector equals the threshold vector $a$. -/
@[simp, grind =]
theorem multivariateMillsDrift_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) :
    multivariateMillsDrift (1 : Matrix ι ι ℝ) a = a.ofLp := by
  ext i
  simp [Matrix.one_apply]

/-- Coordinatewise identity-matrix specialization of `ProbabilityTheory.multivariateMillsDrift`. -/
theorem multivariateMillsDrift_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) (i : ι) :
    multivariateMillsDrift (1 : Matrix ι ι ℝ) a i = a i := by
  rw [multivariateMillsDrift_one]

/-- Savage's second-order remainder
$\mathcal{E}(a, M) = \frac{1}{2} \sum_{i, j} \frac{M_{ij}(1 + \delta_{ij})}{\Delta_i \Delta_j}$
associated with a precision matrix $M$ and threshold $a$. -/
def multivariateMillsError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    M i j * (1 + if i = j then (1 : ℝ) else 0) /
      (multivariateMillsDrift M a i * multivariateMillsDrift M a j)

/-- Defining double-sum formula for `ProbabilityTheory.multivariateMillsError`. -/
theorem multivariateMillsError_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    multivariateMillsError M a =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        M i j * (1 + if i = j then (1 : ℝ) else 0) /
          (multivariateMillsDrift M a i * multivariateMillsDrift M a j) := by
  rfl

/-- For the identity precision matrix, Savage's remainder simplifies to $\sum_i (a_i^2)^{-1}$. -/
@[simp, grind =]
theorem multivariateMillsError_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) :
    multivariateMillsError (1 : Matrix ι ι ℝ) a = ∑ i, (a i ^ 2)⁻¹ := by
  rw [multivariateMillsError_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum :
      (∑ j, (1 : Matrix ι ι ℝ) i j * (1 + if i = j then (1 : ℝ) else 0) /
          (multivariateMillsDrift (1 : Matrix ι ι ℝ) a i *
            multivariateMillsDrift (1 : Matrix ι ι ℝ) a j)) =
        2 / (a i * a i) := by
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
      norm_num
    · intro j _ hji
      simp [Matrix.one_apply, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  rcases eq_or_ne (a i) 0 with h0 | hne
  · simp [h0]
  · field_simp [hne]

/-! ### Orthant measurability, density integral, product factorization, and marginalization -/

private lemma isOpen_upperOrthant {ι : Type*} [Finite ι] (a : EuclideanSpace ℝ ι) :
    IsOpen {x : EuclideanSpace ℝ ι | ∀ i, a i < x i} := by
  have heq : {x : EuclideanSpace ℝ ι | ∀ i, a i < x i} =
      ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Set.Ioi (a i) := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous

private lemma measurableSet_upperOrthant {ι : Type*} [Finite ι] (a : EuclideanSpace ℝ ι) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, a i < x i} :=
  (isOpen_upperOrthant a).measurableSet

/-- The centered multivariate Gaussian upper orthant tail is nonnegative. -/
@[simp]
theorem multivariateGaussianQ_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    0 ≤ multivariateGaussianQ V a :=
  measureReal_nonneg

/-- The centered multivariate Gaussian upper orthant tail is at most $1$. -/
theorem multivariateGaussianQ_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- If a random vector $X$ has centered multivariate Gaussian law $\mathcal{N}(0, V)$ under $P$,
then $P(\forall i,\, X_i > a_i) = F(a, V)$. -/
theorem HasLaw.measureReal_forall_gt_eq_multivariateGaussianQ
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 V) P) (a : EuclideanSpace ℝ ι) :
    P.real {ω | ∀ i, a i < X ω i} = multivariateGaussianQ V a :=
  hX.measureReal_eq (measurableSet_upperOrthant a)

/-- For any positive-definite covariance matrix $V$, the upper orthant tail $F(a, V)$ equals the
Lebesgue integral of `TauCeti.Probability.multivariateGaussianPDFReal 0 V` over the upper
orthant. -/
theorem multivariateGaussianQ_eq_setIntegral_pdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a =
      ∫ x in {x : EuclideanSpace ℝ ι | ∀ i, a i < x i},
        TauCeti.Probability.multivariateGaussianPDFReal 0 V x := by
  have hd : multivariateGaussian 0 V =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 V x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hmeas : AEMeasurable (TauCeti.Probability.multivariateGaussianPDFReal 0 V) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 V).aemeasurable
  have hnn := ae_of_all volume (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 V)
  rw [multivariateGaussianQ_def, hd]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_restrict_of_ae hnn) (measurableSet_upperOrthant a).nullMeasurableSet hmeas.restrict

/-- For any positive-definite covariance matrix $V$, the upper orthant tail $F(a, V)$ is strictly
positive at every threshold $a \in \mathbb{R}^\iota$. -/
theorem multivariateGaussianQ_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (a : EuclideanSpace ℝ ι) :
    0 < multivariateGaussianQ V a := by
  let U : Set (EuclideanSpace ℝ ι) := {x | ∀ i, a i < x i}
  have hU_open : IsOpen U := isOpen_upperOrthant a
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_ne : U.Nonempty :=
    ⟨WithLp.toLp 2 (fun i ↦ a i + 1), fun i ↦ lt_add_of_pos_right (a i) zero_lt_one⟩
  have hvol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hμ_pos : 0 < multivariateGaussian 0 V U := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV 0,
      withDensity_apply _ hU_meas,
      setLIntegral_pos_iff (TauCeti.Probability.measurable_multivariateGaussianPDF 0 V)]
    have hsupp : Function.support (TauCeti.Probability.multivariateGaussianPDF 0 V) ∩ U = U :=
      Set.inter_eq_self_of_subset_right fun x _ ↦
        (TauCeti.Probability.multivariateGaussianPDF_pos hV.det_pos 0 x).ne'
    rwa [hsupp]
  rw [multivariateGaussianQ_def]
  exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top _ _)

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M.mulVec y.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Precision-matrix representation of the centered multivariate Gaussian density: for
positive-definite $V$,
$f_V(a) = \frac{(\det V^{-1})^{1/2}}{(2\pi)^{|\iota|/2}}
\exp(-\frac{1}{2} a^{\mathsf{T}} V^{-1} a)$. -/
theorem multivariateGaussianPDFReal_zero_eq_inv_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (a : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 V a =
      (V⁻¹).det ^ ((1 : ℝ) / 2) / (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(1 / 2) * (a.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp)) := by
  have hdet : 0 < V.det := hV.det_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrpow_pi :
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) =
        ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ := by
    rw [show -(Fintype.card ι : ℝ) / 2 = -((Fintype.card ι : ℝ) / 2) by ring,
      Real.rpow_neg h2pi.le]
  have hrpow_det : V.det ^ (-(1 : ℝ) / 2) = (V⁻¹).det ^ ((1 : ℝ) / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hdet.le,
      ← Real.rpow_neg hdet.le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
  have hquad :
      -⟪a - 0, V⁻¹.toEuclideanLin (a - 0)⟫ / 2 =
        -(1 / 2) * (a.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp) := by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct_mulVec]
    ring
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 V) a, hrpow_pi, hrpow_det,
    hquad]
  ring

/-- Shifted-argument factorization of the centered multivariate Gaussian density: for
positive-definite $V$ with $M = V^{-1}$ and $\Delta = \Delta(a, M)$,
$f_V(a + t) = f_V(a) \exp(-\sum_i \Delta_i t_i - \frac{1}{2} t^{\mathsf{T}} M t)$. -/
theorem multivariateGaussianPDFReal_zero_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (a t : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 V (a + t) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
        Real.exp (-(∑ i, multivariateMillsDrift V⁻¹ a i * t i) -
          (1 / 2) * (t.ofLp ⬝ᵥ (V⁻¹).mulVec t.ofLp)) := by
  have hMsym : (V⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp hV.inv.isHermitian
  have h1 : a.ofLp ⬝ᵥ (V⁻¹).mulVec t.ofLp = ∑ i, multivariateMillsDrift V⁻¹ a i * t i := by
    rw [Matrix.dotProduct_mulVec]
    rfl
  have h2 : t.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp = ∑ i, multivariateMillsDrift V⁻¹ a i * t i := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← multivariateMillsDrift_eq_mulVec hMsym a i, mul_comm]
  have hexp :
      -(1 / 2) * ((a + t).ofLp ⬝ᵥ (V⁻¹).mulVec (a + t).ofLp) =
        -(1 / 2) * (a.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp) +
          (-(∑ i, multivariateMillsDrift V⁻¹ a i * t i) -
            (1 / 2) * (t.ofLp ⬝ᵥ (V⁻¹).mulVec t.ofLp)) := by
    rw [WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2]
    ring
  rw [multivariateGaussianPDFReal_zero_eq_inv_det hV (a + t),
    multivariateGaussianPDFReal_zero_eq_inv_det hV a, hexp, Real.exp_add, mul_assoc]

/-- Shifted positive-orthant integral representation of the multivariate Gaussian upper orthant
tail:
$F(a, V) = f_V(a) \int_{\{t : \forall i,\, t_i > 0\}} \exp(-\sum_i \Delta_i t_i -
\frac{1}{2} t^{\mathsf{T}} V^{-1} t)\,\mathrm{d}t$. -/
theorem multivariateGaussianQ_eq_pdf_mul_integral_posOrthant
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a =
      TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
        ∫ t in {t : EuclideanSpace ℝ ι | ∀ i, 0 < t i},
          Real.exp (-(∑ i, multivariateMillsDrift V⁻¹ a i * t i) -
            (1 / 2) * (t.ofLp ⬝ᵥ (V⁻¹).mulVec t.ofLp)) := by
  have hpre :
      (fun t : EuclideanSpace ℝ ι ↦ a + t) ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, a i < x i} =
        {t : EuclideanSpace ℝ ι | ∀ i, 0 < t i} := by
    ext t
    simp [PiLp.add_apply]
  have hshift := (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding
    (TauCeti.Probability.multivariateGaussianPDFReal 0 V)
    {x : EuclideanSpace ℝ ι | ∀ i, a i < x i}
  rw [multivariateGaussianQ_eq_setIntegral_pdf hV a, ← hshift, hpre]
  simp_rw [multivariateGaussianPDFReal_zero_add hV a]
  rw [integral_const_mul]

/-- For the identity covariance matrix, the multivariate Gaussian upper orthant tail factors into
the product of univariate standard Gaussian tails: $F(a, I) = \prod_{i \in \iota} Q(a_i)$. -/
theorem multivariateGaussianQ_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ (1 : Matrix ι ι ℝ) a = ∏ i, gaussianQ (a i) := by
  have hpre :
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
          {x : EuclideanSpace ℝ ι | ∀ i, a i < x i} =
        Set.univ.pi (fun i ↦ Set.Ioi (a i)) := by
    ext y
    simp
  rw [multivariateGaussianQ_def, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_upperOrthant a), hpre,
    Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ← gaussianQ_eq_measureReal_Ioi]

/-- Over a singleton index type `[Unique ι]`, a unit-variance covariance matrix reduces
`multivariateGaussianQ` to the univariate standard Gaussian tail `gaussianQ`. -/
theorem multivariateGaussianQ_unique {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    {V : Matrix ι ι ℝ} (hV : V default default = 1) (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a = gaussianQ (a default) := by
  have hV1 : V = (1 : Matrix ι ι ℝ) := by
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j, hV, Matrix.one_apply_eq]
  rw [hV1, multivariateGaussianQ_one, Finset.univ_unique, Finset.prod_singleton]

/-- Coordinate projection along an injective map $e \colon \kappa \hookrightarrow \iota$ carries
`multivariateGaussian μ V` (for positive-semidefinite $V$) to the multivariate Gaussian measure
with projected mean and principal submatrix covariance `V.submatrix e e`. -/
theorem measurePreserving_submatrix_multivariateGaussian
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    MeasurePreserving
      (fun x : EuclideanSpace ℝ ι ↦ (WithLp.toLp 2 fun k ↦ x (e k) : EuclideanSpace ℝ κ))
      (multivariateGaussian μ V)
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ μ (e k)) (V.submatrix e e)) where
  measurable :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable.comp
      (Measurable.of_eval fun k ↦ (EuclideanSpace.proj (e k)).continuous.measurable)
  map_eq := by
    let πe : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ :=
      fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
    have hπe_meas : Measurable πe :=
      (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable.comp
        (Measurable.of_eval fun k ↦ (EuclideanSpace.proj (e k)).continuous.measurable)
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ κ)
    funext u
    let u' : EuclideanSpace ℝ ι := LinearIsometry.piLpExtendByZero 2 ℝ ℝ e u
    have hinner : ∀ x : EuclideanSpace ℝ ι, ⟪πe x, u⟫ = ⟪x, u'⟫ := fun x ↦ by
      rw [real_inner_comm u (πe x), real_inner_comm u' x]
      simp only [u', πe, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact (LinearIsometry.sum_mul_piLpExtendByZero e u fun i ↦ x i).symm
    have hmean : ⟪u, πe μ⟫ = ⟪u', μ⟫ := by
      rw [real_inner_comm, hinner μ, real_inner_comm]
    have hquad : u'.ofLp ⬝ᵥ V.mulVec u'.ofLp = u.ofLp ⬝ᵥ (V.submatrix e e).mulVec u.ofLp := by
      have h := Matrix.inner_toEuclideanLin_piLpExtendByZero V e u
      rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct_mulVec,
        real_inner_comm, inner_toEuclideanLin_eq_dotProduct_mulVec] at h
      exact h
    rw [charFun_apply, integral_map hπe_meas.aemeasurable (by fun_prop)]
    simp_rw [hinner]
    rw [← charFun_apply, charFun_multivariateGaussian hV u',
      charFun_multivariateGaussian (hV.submatrix e) u, hmean, hquad]

/-- Principal-submatrix marginalization of `multivariateGaussianQ` along an injective coordinate
embedding $e \colon \kappa \hookrightarrow \iota$. -/
theorem multivariateGaussianQ_submatrix_embedding
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (c : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 V).real {x | ∀ k, c k < x (e k)} =
      multivariateGaussianQ (V.submatrix e e) c := by
  have hmp := measurePreserving_submatrix_multivariateGaussian e 0 hV
  have hzero :
      (WithLp.toLp 2 fun k : κ ↦ (0 : EuclideanSpace ℝ ι) (e k) : EuclideanSpace ℝ κ) = 0 := by
    ext k
    rfl
  rw [hzero] at hmp
  have hpre :
      (fun x : EuclideanSpace ℝ ι ↦ (WithLp.toLp 2 fun k ↦ x (e k) : EuclideanSpace ℝ κ)) ⁻¹'
          {y : EuclideanSpace ℝ κ | ∀ k, c k < y k} =
        {x : EuclideanSpace ℝ ι | ∀ k, c k < x (e k)} := by
    ext x
    simp
  rw [multivariateGaussianQ_def, ← hmp.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply hmp.measurable (measurableSet_upperOrthant c), hpre]

/-- Principal-submatrix marginalization of `multivariateGaussianQ` when restricting from a finite
index set $I$ to a subset $J \subseteq I$. -/
theorem multivariateGaussianQ_submatrix_finset
    {κ : Type*} [DecidableEq κ] {I J : Finset κ} {V : Matrix I I ℝ}
    (hV : V.PosSemidef) (hJI : J ⊆ I) (b : EuclideanSpace ℝ J) :
    (multivariateGaussian 0 V).real {x | ∀ j : J, b j < x ⟨j.val, hJI j.property⟩} =
      multivariateGaussianQ
        (V.submatrix (fun j : J ↦ ⟨j.val, hJI j.property⟩) (fun j : J ↦ ⟨j.val,
          hJI j.property⟩)) b := by
  let e : J ↪ I := ⟨fun j ↦ ⟨j.val, hJI j.property⟩, fun j₁ j₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  exact multivariateGaussianQ_submatrix_embedding e hV b

/-! ### Exponential product moments on the positive orthant -/

section OrthantMoments

private lemma integrableOn_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ r * Real.exp (-(r * s))) (Set.Ioi 0) := by
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun _ : ℝ ↦ (1 : ℝ))).mp (by
      have := isProbabilityMeasure_expMeasure hr
      exact integrable_const 1)
  simpa only [smul_eq_mul, mul_one] using h

private lemma integral_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), r * Real.exp (-(r * s)) = 1 := by
  have := isProbabilityMeasure_expMeasure hr
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  exact h.symm

private lemma integrableOn_id_mul_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s * (r * Real.exp (-(r * s)))) (Set.Ioi 0) := by
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun s : ℝ ↦ s ^ 1)).mp (TauCeti.Probability.integrable_pow_expMeasure hr 1)
  exact h.congr_fun (fun s _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi

private lemma integral_id_mul_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), s * (r * Real.exp (-(r * s))) = r⁻¹ := by
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun s : ℝ ↦ s)
  rw [TauCeti.Probability.integral_id_expMeasure hr] at h
  rw [h]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [smul_eq_mul, mul_comm]

private lemma integrableOn_sq_mul_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * (r * Real.exp (-(r * s)))) (Set.Ioi 0) := by
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun s : ℝ ↦ s ^ 2)).mp (TauCeti.Probability.integrable_pow_expMeasure hr 2)
  exact h.congr_fun (fun s _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi

private lemma integral_sq_mul_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * (r * Real.exp (-(r * s))) = 2 / r ^ 2 := by
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun s : ℝ ↦ s ^ 2)
  rw [TauCeti.Probability.integral_sq_expMeasure hr] at h
  rw [h]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [smul_eq_mul, mul_comm]

private def orthantExpFactor {ι : Type*} [DecidableEq ι] (r : ℝ) (i j k : ι) (s : ℝ) : ℝ :=
  (if k = i then s else 1) * (if k = j then s else 1) * (r * Real.exp (-(r * s)))

private lemma integrableOn_orthantExpFactor {ι : Type*} [DecidableEq ι] {r : ℝ} (hr : 0 < r)
    (i j k : ι) :
    IntegrableOn (orthantExpFactor r i j k) (Set.Ioi 0) := by
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
  · exact (integrableOn_sq_mul_exp_rate_Ioi hr).congr_fun
      (fun s _ ↦ by simp [orthantExpFactor, sq]) measurableSet_Ioi
  · exact (integrableOn_id_mul_exp_rate_Ioi hr).congr_fun
      (fun s _ ↦ by simp [orthantExpFactor, hkj]) measurableSet_Ioi
  · exact (integrableOn_id_mul_exp_rate_Ioi hr).congr_fun
      (fun s _ ↦ by simp [orthantExpFactor, hki]) measurableSet_Ioi
  · exact (integrableOn_exp_rate_Ioi hr).congr_fun
      (fun s _ ↦ by simp [orthantExpFactor, hki, hkj]) measurableSet_Ioi

private lemma restrict_posOrthant_pi_eq {ι : Type*} [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) =
      Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  rw [volume_pi, Measure.restrict_pi_pi]

private lemma prod_orthantExpDensity_eq {ι : Type*} [Fintype ι] (Δ : ι → ℝ) (t : ι → ℝ) :
    (∏ k, Δ k * Real.exp (-(Δ k * t k))) =
      (∏ k, Δ k) * Real.exp (-(∑ k, Δ k * t k)) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]

private lemma integrableOn_prod_orthantExpDensity {ι : Type*} [Fintype ι] {Δ : ι → ℝ}
    (hΔ : ∀ k, 0 < Δ k) :
    IntegrableOn (fun t : ι → ℝ ↦ ∏ k, Δ k * Real.exp (-(Δ k * t k)))
      (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) volume := by
  rw [IntegrableOn, restrict_posOrthant_pi_eq]
  exact Integrable.fintype_prod fun k ↦ integrableOn_exp_rate_Ioi (hΔ k)

private lemma integral_prod_orthantExpDensity {ι : Type*} [Fintype ι] {Δ : ι → ℝ}
    (hΔ : ∀ k, 0 < Δ k) :
    ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)),
      (∏ k, Δ k * Real.exp (-(Δ k * t k))) = 1 := by
  rw [restrict_posOrthant_pi_eq,
    integral_fintype_prod_eq_prod (fun k s ↦ Δ k * Real.exp (-(Δ k * s)))]
  exact Finset.prod_eq_one fun k _ ↦ integral_exp_rate_Ioi (hΔ k)

private lemma prod_orthantExpFactor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (i j : ι) (t : ι → ℝ) :
    (∏ k, orthantExpFactor (Δ k) i j k (t k)) =
      t i * t j * ∏ k, Δ k * Real.exp (-(Δ k * t k)) := by
  unfold orthantExpFactor
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

private lemma integrableOn_coord_mul_prod_orthantExpDensity {ι : Type*} [Fintype ι]
    {Δ : ι → ℝ} (hΔ : ∀ k, 0 < Δ k) (i j : ι) :
    IntegrableOn (fun t : ι → ℝ ↦ t i * t j * ∏ k, Δ k * Real.exp (-(Δ k * t k)))
      (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) volume := by
  classical
  have heq : (fun t : ι → ℝ ↦ t i * t j * ∏ k, Δ k * Real.exp (-(Δ k * t k))) =
      fun t : ι → ℝ ↦ ∏ k, orthantExpFactor (Δ k) i j k (t k) :=
    funext fun t ↦ (prod_orthantExpFactor_eq Δ i j t).symm
  rw [heq, IntegrableOn, restrict_posOrthant_pi_eq]
  exact Integrable.fintype_prod fun k ↦ integrableOn_orthantExpFactor (hΔ k) i j k

private lemma integral_coord_mul_prod_orthantExpDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : ι → ℝ} (hΔ : ∀ k, 0 < Δ k) (i j : ι) :
    ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)),
      (t i * t j * ∏ k, Δ k * Real.exp (-(Δ k * t k))) =
        (1 + if i = j then (1 : ℝ) else 0) / (Δ i * Δ j) := by
  have heq : (fun t : ι → ℝ ↦ t i * t j * ∏ k, Δ k * Real.exp (-(Δ k * t k))) =
      fun t : ι → ℝ ↦ ∏ k, orthantExpFactor (Δ k) i j k (t k) :=
    funext fun t ↦ (prod_orthantExpFactor_eq Δ i j t).symm
  rw [heq, restrict_posOrthant_pi_eq,
    integral_fintype_prod_eq_prod (fun k s ↦ orthantExpFactor (Δ k) i j k s)]
  by_cases hij : i = j
  · subst hij
    rw [Finset.prod_eq_single i]
    · have hfun : (fun s : ℝ ↦ orthantExpFactor (Δ i) i i i s) =
          fun s : ℝ ↦ s ^ 2 * (Δ i * Real.exp (-(Δ i * s))) := by
        ext s
        simp [orthantExpFactor, sq]
      rw [hfun, integral_sq_mul_exp_rate_Ioi (hΔ i)]
      simp [sq]
      ring
    · intro k _ hki
      have hfun : (fun s : ℝ ↦ orthantExpFactor (Δ k) i i k s) =
          fun s : ℝ ↦ Δ k * Real.exp (-(Δ k * s)) := by
        ext s
        simp [orthantExpFactor, hki]
      rw [hfun, integral_exp_rate_Ioi (hΔ k)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hfi : (fun s : ℝ ↦ orthantExpFactor (Δ i) i j i s) =
        fun s : ℝ ↦ s * (Δ i * Real.exp (-(Δ i * s))) := by
      ext s
      simp [orthantExpFactor, hij]
    have hfj : (fun s : ℝ ↦ orthantExpFactor (Δ j) i j j s) =
        fun s : ℝ ↦ s * (Δ j * Real.exp (-(Δ j * s))) := by
      ext s
      simp [orthantExpFactor, Ne.symm hij]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j,
          ∫ s in Set.Ioi (0 : ℝ), orthantExpFactor (Δ k) i j k s = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hfk : (fun s : ℝ ↦ orthantExpFactor (Δ k) i j k s) =
          fun s : ℝ ↦ Δ k * Real.exp (-(Δ k * s)) := by
        ext s
        simp [orthantExpFactor, hki, hkj]
      rw [hfk, integral_exp_rate_Ioi (hΔ k)]
    rw [hfi, hfj, hrest, mul_one, integral_id_mul_exp_rate_Ioi (hΔ i),
      integral_id_mul_exp_rate_Ioi (hΔ j)]
    simp only [hij, ↓reduceIte, add_zero, one_div]
    ring

private lemma quad_mul_prod_orthantExpDensity_eq {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (Δ : ι → ℝ) (t : ι → ℝ) :
    (∏ k, Δ k * Real.exp (-(Δ k * t k))) * ((1 / 2 : ℝ) * (t ⬝ᵥ M.mulVec t)) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, M i j *
        (t i * t j * ∏ k, Δ k * Real.exp (-(Δ k * t k))) := by
  have hdp : t ⬝ᵥ M.mulVec t = ∑ i, t i * ∑ j, M i j * t j :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hdp]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma integrableOn_quad_mul_prod_orthantExpDensity {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {Δ : ι → ℝ} (hΔ : ∀ k, 0 < Δ k) :
    IntegrableOn
      (fun t : ι → ℝ ↦
        (∏ k, Δ k * Real.exp (-(Δ k * t k))) * ((1 / 2 : ℝ) * (t ⬝ᵥ M.mulVec t)))
      (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) volume := by
  rw [funext (quad_mul_prod_orthantExpDensity_eq M Δ)]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrableOn_coord_mul_prod_orthantExpDensity hΔ i j).const_mul _).const_mul _

private lemma integral_quad_mul_prod_orthantExpDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι)
    (hΔ : ∀ k, 0 < multivariateMillsDrift M a k) :
    ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)),
      (∏ k, multivariateMillsDrift M a k * Real.exp (-(multivariateMillsDrift M a k * t k))) *
        ((1 / 2 : ℝ) * (t ⬝ᵥ M.mulVec t)) =
      multivariateMillsError M a := by
  set Δ := multivariateMillsDrift M a
  rw [funext (quad_mul_prod_orthantExpDensity_eq M Δ), integral_const_mul,
    multivariateMillsError_def]
  congr 1
  refine (integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (integrableOn_coord_mul_prod_orthantExpDensity hΔ i j).const_mul (M i j)).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (integral_finsetSum Finset.univ fun j _ ↦
    (integrableOn_coord_mul_prod_orthantExpDensity hΔ i j).const_mul (M i j)).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_coord_mul_prod_orthantExpDensity hΔ i j, mul_div_assoc]

private lemma volume_posOrthant_pi_pos (ι : Type*) [Fintype ι] :
    0 < (volume : Measure (ι → ℝ)) (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) := by
  have hsub : (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) ⊆
      (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) :=
    Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ioi_self
  have hunit : (volume : Measure (ι → ℝ)) (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Ioo]
  exact (hunit ▸ zero_lt_one).trans_le (measure_mono hsub)

private lemma setIntegral_lt_setIntegral_posOrthant_pi {ι : Type*} [Fintype ι]
    {f₁ f₂ : (ι → ℝ) → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) volume)
    (hf₂ : IntegrableOn f₂ (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) volume)
    (hlt : ∀ t ∈ (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)), f₁ t < f₂ t) :
    ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)), f₁ t <
      ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)), f₂ t := by
  set O : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)
  have hO_meas : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [← sub_pos, ← integral_sub hf₂ hf₁]
  have hnn : 0 ≤ᵐ[volume.restrict O] fun t ↦ f₂ t - f₁ t :=
    ae_restrict_of_forall_mem hO_meas fun t ht ↦ (sub_pos.mpr (hlt t ht)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hf₂.sub hf₁)]
  have hsupp : Function.support (fun t ↦ f₂ t - f₁ t) ∩ O = O :=
    Set.inter_eq_self_of_subset_right fun t ht ↦ (sub_pos.mpr (hlt t ht)).ne'
  rw [hsupp]
  exact volume_posOrthant_pi_pos ι

private lemma multivariateGaussianQ_div_eq_orthantIntegral
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {a : EuclideanSpace ℝ ι} (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    multivariateGaussianQ V a /
        (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
          (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) =
      ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)),
        (∏ k, multivariateMillsDrift V⁻¹ a k *
            Real.exp (-(multivariateMillsDrift V⁻¹ a k * t k))) *
          Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t)) := by
  set Δ := multivariateMillsDrift V⁻¹ a
  have hpdf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 V a :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hV.det_pos 0 a
  have hprod_pos : 0 < ∏ i, Δ i := Finset.prod_pos fun i _ ↦ hΔ i
  have hpre :
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
          {t : EuclideanSpace ℝ ι | ∀ i, 0 < t i} =
        Set.univ.pi (fun _ : ι ↦ Set.Ioi (0 : ℝ)) := by
    ext t
    simp
  have htoLp := (PiLp.volume_preserving_toLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
    (fun t : EuclideanSpace ℝ ι ↦
      Real.exp (-(∑ i, Δ i * t i) - (1 / 2) * (t.ofLp ⬝ᵥ (V⁻¹).mulVec t.ofLp)))
    {t : EuclideanSpace ℝ ι | ∀ i, 0 < t i}
  rw [multivariateGaussianQ_eq_pdf_mul_integral_posOrthant hV a, ← htoLp, hpre]
  have hint_eq :
      (∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)),
          Real.exp (-(∑ i, Δ i * t i) - (1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t))) =
        (∏ i, Δ i)⁻¹ *
          ∫ t in (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)),
            (∏ k, Δ k * Real.exp (-(Δ k * t k))) *
              Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t _ ↦ ?_
    rw [prod_orthantExpDensity_eq Δ t, sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hprod_pos.ne', one_mul]
    ring_nf
  rw [hint_eq, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_pos hpdf_pos (inv_pos.mpr hprod_pos)).ne']

end OrthantMoments

/-! ### Savage's Multivariate Mills' Ratio Theorems -/

private lemma integrableOn_prod_orthantExpDensity_mul_exp_quad
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {a : EuclideanSpace ℝ ι} (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    IntegrableOn
      (fun t : ι → ℝ ↦
        (∏ k, multivariateMillsDrift V⁻¹ a k *
            Real.exp (-(multivariateMillsDrift V⁻¹ a k * t k))) *
          Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t)))
      (Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)) volume := by
  set Δ := multivariateMillsDrift V⁻¹ a
  set O : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ)
  have hO_meas : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hcont : Continuous (fun t : ι → ℝ ↦
      (∏ k, Δ k * Real.exp (-(Δ k * t k))) *
        Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t))) := by
    refine Continuous.mul (continuous_finsetProd _ fun k _ ↦ by fun_prop) ?_
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_apply j))
  refine (integrableOn_prod_orthantExpDensity hΔ).mono' hcont.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem hO_meas fun t _ ↦ ?_
  have hp_pos : 0 < ∏ k, Δ k * Real.exp (-(Δ k * t k)) :=
    Finset.prod_pos fun k _ ↦ mul_pos (hΔ k) (Real.exp_pos _)
  have hquad_nn : 0 ≤ t ⬝ᵥ (V⁻¹).mulVec t := hV.inv.posSemidef.dotProduct_mulVec_nonneg t
  have hexp_le : Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg hp_pos.le (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right hp_pos.le hexp_le

/-- **Savage's Multivariate Mills' Ratio Upper Bound**: for nonempty finite $\iota$, symmetric
positive-definite $V$, and $a \in \mathbb{R}^\iota$ with $\Delta_i = (V^{-1} a)_i > 0$ for all $i$,
$$
  \frac{F(a, V)}{f_V(a)\bigl(\prod_{i \in \iota} \Delta_i\bigr)^{-1}} < 1.
$$ -/
theorem multivariateGaussianQ_div_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    multivariateGaussianQ V a /
        (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
          (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) < 1 := by
  rw [multivariateGaussianQ_div_eq_orthantIntegral hV hΔ]
  conv_rhs => rw [← integral_prod_orthantExpDensity hΔ]
  refine setIntegral_lt_setIntegral_posOrthant_pi
    (integrableOn_prod_orthantExpDensity_mul_exp_quad hV hΔ)
    (integrableOn_prod_orthantExpDensity hΔ) fun t ht ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ht_pos : 0 < t i₀ := ht i₀ (Set.mem_univ i₀)
  have ht_ne : t ≠ 0 := fun h ↦ by simp [h] at ht_pos
  have hquad_pos : 0 < t ⬝ᵥ (V⁻¹).mulVec t := hV.inv.dotProduct_mulVec_pos ht_ne
  have hexp_lt : Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hp_pos :
      0 < ∏ k, multivariateMillsDrift V⁻¹ a k *
        Real.exp (-(multivariateMillsDrift V⁻¹ a k * t k)) :=
    Finset.prod_pos fun k _ ↦ mul_pos (hΔ k) (Real.exp_pos _)
  exact mul_lt_of_lt_one_right hp_pos hexp_lt

/-- **Savage's Multivariate Mills' Ratio Lower Bound**: for nonempty finite $\iota$, symmetric
positive-definite $V$, and $a \in \mathbb{R}^\iota$ with $\Delta_i = (V^{-1} a)_i > 0$ for all $i$,
$$
  1 - \mathcal{E}(a, V^{-1})
  < \frac{F(a, V)}{f_V(a)\bigl(\prod_{i \in \iota} \Delta_i\bigr)^{-1}}.
$$ -/
theorem one_sub_multivariateMillsError_lt_div {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    1 - multivariateMillsError V⁻¹ a <
      multivariateGaussianQ V a /
        (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
          (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) := by
  set Δ := multivariateMillsDrift V⁻¹ a
  rw [multivariateGaussianQ_div_eq_orthantIntegral hV hΔ]
  conv_lhs =>
    rw [← integral_prod_orthantExpDensity hΔ,
      ← integral_quad_mul_prod_orthantExpDensity V⁻¹ a hΔ,
      ← integral_sub (integrableOn_prod_orthantExpDensity hΔ)
        (integrableOn_quad_mul_prod_orthantExpDensity V⁻¹ hΔ)]
  refine setIntegral_lt_setIntegral_posOrthant_pi
    ((integrableOn_prod_orthantExpDensity hΔ).sub
      (integrableOn_quad_mul_prod_orthantExpDensity V⁻¹ hΔ))
    (integrableOn_prod_orthantExpDensity_mul_exp_quad hV hΔ) fun t ht ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ht_pos : 0 < t i₀ := ht i₀ (Set.mem_univ i₀)
  have ht_ne : t ≠ 0 := fun h ↦ by simp [h] at ht_pos
  have hquad_pos : 0 < t ⬝ᵥ (V⁻¹).mulVec t := hV.inv.dotProduct_mulVec_pos ht_ne
  have hu_ne : -(1 / 2 : ℝ) * (t ⬝ᵥ (V⁻¹).mulVec t) ≠ 0 := by linarith
  have hexp_gt : 1 - (1 / 2 : ℝ) * (t ⬝ᵥ (V⁻¹).mulVec t) <
      Real.exp (-(1 / 2) * (t ⬝ᵥ (V⁻¹).mulVec t)) := by
    linarith [Real.add_one_lt_exp hu_ne]
  have hp_pos : 0 < ∏ k, Δ k * Real.exp (-(Δ k * t k)) :=
    Finset.prod_pos fun k _ ↦ mul_pos (hΔ k) (Real.exp_pos _)
  have hmul := mul_lt_mul_of_pos_left hexp_gt hp_pos
  dsimp only [Δ] at hmul ⊢
  linarith

/-- **Savage's Multivariate Mills' Ratio Theorem** (Savage, 1962): for nonempty finite $\iota$,
symmetric positive-definite $V$, and $a \in \mathbb{R}^\iota$ with $\Delta_i = (V^{-1} a)_i > 0$
for all $i \in \iota$,
$$
  1 - \mathcal{E}(a, V^{-1})
  < \frac{F(a, V)}{f_V(a)\bigl(\prod_{i \in \iota} \Delta_i\bigr)^{-1}}
  < 1.
$$ -/
theorem savage_multivariate_mills_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    1 - multivariateMillsError V⁻¹ a <
        multivariateGaussianQ V a /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) ∧
      multivariateGaussianQ V a /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) < 1 :=
  ⟨one_sub_multivariateMillsError_lt_div hV hΔ, multivariateGaussianQ_div_lt_one hV hΔ⟩

/-- Random-vector form of Savage's multivariate Mills' ratio theorem for any random vector $X$
having centered Gaussian law `multivariateGaussian 0 V` under $P$. -/
theorem HasLaw.savage_multivariate_mills_ratio
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 V) P) (hV : V.PosDef)
    {a : EuclideanSpace ℝ ι} (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    1 - multivariateMillsError V⁻¹ a <
        P.real {ω | ∀ i, a i < X ω i} /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) ∧
      P.real {ω | ∀ i, a i < X ω i} /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) < 1 := by
  rw [hX.measureReal_forall_gt_eq_multivariateGaussianQ a]
  exact ProbabilityTheory.savage_multivariate_mills_ratio hV hΔ

/-- Division-free product form of Savage's upper bound:
$F(a, V) < f_V(a)\bigl(\prod_i \Delta_i\bigr)^{-1}$. -/
theorem multivariateGaussianQ_lt_pdf_mul_inv_prod_drift
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    multivariateGaussianQ V a <
      TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
        (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹ := by
  have hden_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
      (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹ :=
    mul_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hV.det_pos 0 a)
      (inv_pos.mpr (Finset.prod_pos fun i _ ↦ hΔ i))
  have h := (div_lt_iff₀ hden_pos).mp (multivariateGaussianQ_div_lt_one hV hΔ)
  linarith

/-- Division-free product form of Savage's lower bound:
$f_V(a)\bigl(\prod_i \Delta_i\bigr)^{-1}\bigl(1 - \mathcal{E}(a, V^{-1})\bigr) < F(a, V)$. -/
theorem pdf_mul_inv_prod_drift_mul_one_sub_lt_multivariateGaussianQ
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < multivariateMillsDrift V⁻¹ a i) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
        (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹ *
          (1 - multivariateMillsError V⁻¹ a) <
      multivariateGaussianQ V a := by
  have hden_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
      (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹ :=
    mul_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hV.det_pos 0 a)
      (inv_pos.mpr (Finset.prod_pos fun i _ ↦ hΔ i))
  have h := (lt_div_iff₀ hden_pos).mp (one_sub_multivariateMillsError_lt_div hV hΔ)
  linarith

/-! ### Hypothesis sharpness and correlated bivariate benchmark -/

/-- Over an empty index type `[IsEmpty ι]`, the upper orthant event is the whole space and
`multivariateGaussianQ V a = 1`. -/
@[simp]
theorem multivariateGaussianQ_eq_one_of_isEmpty
    {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (V : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a = 1 := by
  have huniv : {x : EuclideanSpace ℝ ι | ∀ i, a i < x i} = Set.univ :=
    Set.eq_univ_of_forall fun _ i ↦ isEmptyElim i
  rw [multivariateGaussianQ_def, huniv, probReal_univ]

/-- Over an empty index type `[IsEmpty ι]`, the normalized Savage ratio equals $1$, demonstrating
that `[Nonempty ι]` is necessary for the strict upper bound `< 1`. -/
theorem multivariateGaussianQ_div_eq_one_of_isEmpty
    {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (V : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    multivariateGaussianQ V a /
        (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
          (∏ i, multivariateMillsDrift V⁻¹ a i)⁻¹) = 1 := by
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal 0 V a = 1 := by
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 V) a,
      Fintype.card_eq_zero, Matrix.det_isEmpty, sub_zero,
      inner_toEuclideanLin_eq_dotProduct_mulVec]
    have hdot : a.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp = 0 := by
      simp [dotProduct]
    rw [hdot]
    simp
  rw [multivariateGaussianQ_eq_one_of_isEmpty, hpdf]
  simp

/-- In dimension $1$ at threshold $a = -1 < 0$ ($\Delta_0 = -1 < 0$), the product upper bound
$f_V(a)\bigl(\prod_i \Delta_i\bigr)^{-1}$ is strictly negative while $F(a, V) > 0$, so the
positive-drift hypothesis `hΔ` cannot be omitted. -/
theorem not_multivariateGaussianQ_lt_pdf_mul_inv_prod_drift_fin1_neg_one :
    ¬ multivariateGaussianQ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) <
        TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) *
          (∏ i : Fin 1,
            multivariateMillsDrift (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
              (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) i)⁻¹ := by
  set a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)
  have hQ_pos : 0 < multivariateGaussianQ (1 : Matrix (Fin 1) (Fin 1) ℝ) a :=
    multivariateGaussianQ_pos Matrix.PosDef.one a
  have hpdf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) a :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 a
  have hprod :
      (∏ i : Fin 1, multivariateMillsDrift (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ a i)⁻¹ = -1 := by
    simp [a, inv_one]
  rw [hprod]
  linarith

/-- In dimension $1$ at threshold $a = -1 < 0$ ($\Delta_0 = -1 < 0$), $1 - \mathcal{E}(a, I_1) = 0$
whereas the normalized Savage ratio is strictly negative, so the ratio lower bound fails without
`hΔ`. -/
theorem not_one_sub_multivariateMillsError_lt_div_fin1_neg_one :
    ¬ 1 - multivariateMillsError (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) <
        multivariateGaussianQ (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0
              (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) *
            (∏ i : Fin 1,
              multivariateMillsDrift (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
                (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) i)⁻¹) := by
  set a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)
  have herr : 1 - multivariateMillsError (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ a = 0 := by
    simp [a, inv_one]
  have hQ_pos : 0 < multivariateGaussianQ (1 : Matrix (Fin 1) (Fin 1) ℝ) a :=
    multivariateGaussianQ_pos Matrix.PosDef.one a
  have hpdf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) a :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 a
  have hprod :
      (∏ i : Fin 1, multivariateMillsDrift (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ a i)⁻¹ = -1 := by
    simp [a, inv_one]
  have hneg :
      multivariateGaussianQ (1 : Matrix (Fin 1) (Fin 1) ℝ) a /
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) a *
          (∏ i : Fin 1, multivariateMillsDrift (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ a i)⁻¹) < 0 :=
    div_neg_of_pos_of_neg hQ_pos (by rw [hprod]; linarith)
  rw [herr]
  linarith

/-- In dimension $2$ at $V = I_2$ and $a = (-1, -1)$ ($\Delta = (-1, -1)$ with $\Delta_0 \Delta_1
= 1 > 0$), the normalized Savage ratio strictly exceeds $1$, showing that even `∏ i, Δ i > 0` does
not suffice without coordinatewise positivity `∀ i, 0 < Δ i`. -/
theorem not_multivariateGaussianQ_div_lt_one_fin2_neg_one :
    ¬ multivariateGaussianQ (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (WithLp.toLp 2 fun _ : Fin 2 ↦ (-1 : ℝ)) /
        (TauCeti.Probability.multivariateGaussianPDFReal 0
            (1 : Matrix (Fin 2) (Fin 2) ℝ) (WithLp.toLp 2 fun _ : Fin 2 ↦ (-1 : ℝ)) *
          (∏ i : Fin 2,
            multivariateMillsDrift (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
              (WithLp.toLp 2 fun _ : Fin 2 ↦ (-1 : ℝ)) i)⁻¹) < 1 := by
  set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (-1 : ℝ)
  have hQ_gt : (1 / 4 : ℝ) < multivariateGaussianQ (1 : Matrix (Fin 2) (Fin 2) ℝ) a := by
    rw [multivariateGaussianQ_one, Fin.prod_univ_two]
    have hq1 : (1 / 2 : ℝ) < gaussianQ (-1) := half_lt_gaussianQ_of_neg (by norm_num)
    simp only [a]
    nlinarith
  have hprod :
      (∏ i : Fin 2, multivariateMillsDrift (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ a i)⁻¹ = 1 := by
    simp [a, inv_one, Fin.prod_univ_two]
  have hpdf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) a :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 a
  have hpdf_lt : TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) a < 1 / 4 := by
    rw [multivariateGaussianPDFReal_zero_eq_inv_det Matrix.PosDef.one a]
    have hdet1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).det ^ ((1 : ℝ) / 2) = 1 := by simp
    have hcard : (2 * Real.pi) ^ ((Fintype.card (Fin 2) : ℝ) / 2) = 2 * Real.pi := by
      simp
    have hquad : -(1 / 2 : ℝ) * (a.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec a.ofLp) =
        -1 := by
      simp [a, inv_one, dotProduct]
    rw [hdet1, hcard, hquad, one_div]
    have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi_lt : (2 * Real.pi)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi), Real.exp_pos (-1)]
  rw [hprod, mul_one, not_lt]
  exact (one_le_div hpdf_pos).mpr (hpdf_lt.trans hQ_gt).le

/-- Non-diagonal correlated bivariate covariance matrix
$V_2 = \bigl(\begin{smallmatrix} 1 & 1/2 \\ 1/2 & 1 \end{smallmatrix}\bigr)$ on `Fin 2`. -/
def bivariateCorrelatedCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2

/-- Defining matrix formula for `ProbabilityTheory.bivariateCorrelatedCov`. -/
theorem bivariateCorrelatedCov_def :
    bivariateCorrelatedCov = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.bivariateCorrelatedCov`. -/
@[simp, grind =]
theorem bivariateCorrelatedCov_apply (i j : Fin 2) :
    bivariateCorrelatedCov i j = if i = j then (1 : ℝ) else 1 / 2 := by
  rfl

/-- Determinant $\det V_2 = 3 / 4$ of the correlated bivariate benchmark covariance matrix. -/
@[simp]
theorem det_bivariateCorrelatedCov : bivariateCorrelatedCov.det = 3 / 4 := by
  rw [Matrix.det_fin_two]
  norm_num

/-- `ProbabilityTheory.bivariateCorrelatedCov` is symmetric positive definite. -/
theorem posDef_bivariateCorrelatedCov : bivariateCorrelatedCov.PosDef := by
  have hsymm : bivariateCorrelatedCov.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : x ⬝ᵥ bivariateCorrelatedCov.mulVec x =
      (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bivariateCorrelatedCov_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  rw [star_trivial, hquad]
  rcases ne_or_eq (x 1) 0 with hx1 | hx1
  · have hpos : 0 < (3 / 4 : ℝ) * x 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx1)
    nlinarith [sq_nonneg (x 0 + x 1 / 2)]
  · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx <| funext fun i ↦ by
      fin_cases i
      · exact hx0
      · exact hx1
    rw [hx1]
    simpa using sq_pos_of_ne_zero hx0

/-- Explicit inverse precision matrix
$V_2^{-1} = \bigl(\begin{smallmatrix} 4/3 & -2/3 \\ -2/3 & 4/3 \end{smallmatrix}\bigr)$ of
`ProbabilityTheory.bivariateCorrelatedCov`. -/
theorem inv_bivariateCorrelatedCov :
    bivariateCorrelatedCov⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 3 : ℝ) else -(2 / 3) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- On the correlated bivariate benchmark $V_2$, every equal-threshold vector $(c, c)$ has
precision drift $\Delta_i = \frac{2}{3} c$. -/
theorem multivariateMillsDrift_bivariateCorrelatedCov (c : ℝ) (i : Fin 2) :
    multivariateMillsDrift bivariateCorrelatedCov⁻¹
        (WithLp.toLp 2 fun _ : Fin 2 ↦ c) i = 2 / 3 * c := by
  rw [multivariateMillsDrift_apply, inv_bivariateCorrelatedCov, Fin.sum_univ_two]
  fin_cases i <;> norm_num <;> ring

/-- At $a = (2, 2)$, the correlated bivariate benchmark $V_2$ has positive drift
$\Delta_i = 4 / 3$. -/
theorem multivariateMillsDrift_bivariateCorrelatedCov_two (i : Fin 2) :
    multivariateMillsDrift bivariateCorrelatedCov⁻¹
        (WithLp.toLp 2 fun _ : Fin 2 ↦ (2 : ℝ)) i = 4 / 3 := by
  rw [multivariateMillsDrift_bivariateCorrelatedCov]
  norm_num

/-- On the correlated bivariate benchmark $V_2$, every nonzero equal-threshold vector $(c, c)$ has
Savage remainder $\mathcal{E}((c, c), V_2^{-1}) = \frac{9}{2 c^2}$. -/
theorem multivariateMillsError_bivariateCorrelatedCov {c : ℝ} (hc : c ≠ 0) :
    multivariateMillsError bivariateCorrelatedCov⁻¹
        (WithLp.toLp 2 fun _ : Fin 2 ↦ c) = 9 / (2 * c ^ 2) := by
  rw [multivariateMillsError_def]
  simp_rw [multivariateMillsDrift_bivariateCorrelatedCov c, inv_bivariateCorrelatedCov,
    Fin.sum_univ_two]
  norm_num
  field_simp [hc]
  ring

/-- At $a = (3, 3)$, the correlated bivariate benchmark $V_2$ achieves the strictly positive lower
bound $1 - \mathcal{E}((3, 3), V_2^{-1}) = 1 / 2$. -/
theorem one_sub_multivariateMillsError_bivariateCorrelatedCov_three :
    1 - multivariateMillsError bivariateCorrelatedCov⁻¹
        (WithLp.toLp 2 fun _ : Fin 2 ↦ (3 : ℝ)) = 1 / 2 := by
  rw [multivariateMillsError_bivariateCorrelatedCov (by norm_num)]
  norm_num

/-- Instantiation of Savage's multivariate Mills' ratio theorem on the correlated bivariate
benchmark $V_2$ at $a = (3, 3)$, yielding $\frac{1}{2} < \text{ratio} < 1$. -/
theorem savage_multivariate_mills_ratio_bivariateCorrelatedCov_three :
    (1 / 2 : ℝ) <
        multivariateGaussianQ bivariateCorrelatedCov
            (WithLp.toLp 2 fun _ : Fin 2 ↦ (3 : ℝ)) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 bivariateCorrelatedCov
              (WithLp.toLp 2 fun _ : Fin 2 ↦ (3 : ℝ)) * (1 / 4 : ℝ)) ∧
      multivariateGaussianQ bivariateCorrelatedCov
            (WithLp.toLp 2 fun _ : Fin 2 ↦ (3 : ℝ)) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 bivariateCorrelatedCov
              (WithLp.toLp 2 fun _ : Fin 2 ↦ (3 : ℝ)) * (1 / 4 : ℝ)) < 1 := by
  set a₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (3 : ℝ)
  have hΔ : ∀ i : Fin 2, 0 < multivariateMillsDrift bivariateCorrelatedCov⁻¹ a₃ i := fun i ↦ by
    rw [multivariateMillsDrift_bivariateCorrelatedCov]
    norm_num
  have hprod : (∏ i : Fin 2, multivariateMillsDrift bivariateCorrelatedCov⁻¹ a₃ i)⁻¹ = 1 / 4 := by
    rw [Fin.prod_univ_two, multivariateMillsDrift_bivariateCorrelatedCov,
      multivariateMillsDrift_bivariateCorrelatedCov]
    norm_num
  have hsav := savage_multivariate_mills_ratio posDef_bivariateCorrelatedCov hΔ
  rwa [one_sub_multivariateMillsError_bivariateCorrelatedCov_three, hprod] at hsav

/-- At $a = (4, 4)$, the correlated bivariate benchmark $V_2$ achieves the strictly positive lower
bound $1 - \mathcal{E}((4, 4), V_2^{-1}) = 23 / 32$. -/
theorem one_sub_multivariateMillsError_bivariateCorrelatedCov_four :
    1 - multivariateMillsError bivariateCorrelatedCov⁻¹
        (WithLp.toLp 2 fun _ : Fin 2 ↦ (4 : ℝ)) = 23 / 32 := by
  rw [multivariateMillsError_bivariateCorrelatedCov (by norm_num)]
  norm_num

/-- Instantiation of Savage's multivariate Mills' ratio theorem on the correlated bivariate
benchmark $V_2$ at $a = (4, 4)$, yielding $\frac{23}{32} < \text{ratio} < 1$. -/
theorem savage_multivariate_mills_ratio_bivariateCorrelatedCov_four :
    (23 / 32 : ℝ) <
        multivariateGaussianQ bivariateCorrelatedCov
            (WithLp.toLp 2 fun _ : Fin 2 ↦ (4 : ℝ)) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 bivariateCorrelatedCov
              (WithLp.toLp 2 fun _ : Fin 2 ↦ (4 : ℝ)) * (9 / 64 : ℝ)) ∧
      multivariateGaussianQ bivariateCorrelatedCov
            (WithLp.toLp 2 fun _ : Fin 2 ↦ (4 : ℝ)) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 bivariateCorrelatedCov
              (WithLp.toLp 2 fun _ : Fin 2 ↦ (4 : ℝ)) * (9 / 64 : ℝ)) < 1 := by
  set a₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (4 : ℝ)
  have hΔ : ∀ i : Fin 2, 0 < multivariateMillsDrift bivariateCorrelatedCov⁻¹ a₄ i := fun i ↦ by
    rw [multivariateMillsDrift_bivariateCorrelatedCov]
    norm_num
  have hprod :
      (∏ i : Fin 2, multivariateMillsDrift bivariateCorrelatedCov⁻¹ a₄ i)⁻¹ = 9 / 64 := by
    rw [Fin.prod_univ_two, multivariateMillsDrift_bivariateCorrelatedCov,
      multivariateMillsDrift_bivariateCorrelatedCov]
    norm_num
  have hsav := savage_multivariate_mills_ratio posDef_bivariateCorrelatedCov hΔ
  rwa [one_sub_multivariateMillsError_bivariateCorrelatedCov_four, hprod] at hsav

end ProbabilityTheory
