module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Wishart.Agreement

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Wishart.LowDimension

/-!
# Matrix Quadratic-Form Laws for Gaussian Orthogonal Ensemble and Wishart Matrices

This module develops finite independent real Gaussian sum laws, the real Gaussian Orthogonal
Ensemble (GOE) predicate and canonical probability measures, exact Gaussian quadratic-form laws
for GOE perturbations, exact Gamma quadratic-form laws for Gaussian-Gram and nonsingular Wishart
matrices, and strict monotonicity of positive-parameter Gamma cumulative distribution functions on
their positivity locus:

1. **Independent real Gaussian sums**:
   `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_finset_sum_gaussianReal`,
   `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_gaussianReal`, and
   `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_const_mul_gaussianReal`, handling arbitrary
   finite sets including `s = ∅` and weighted linear combinations.
2. **Real GOE matrices and quadratic-form laws**: `PaperLib.ProbabilityTheory.IsGOEMatrix`
   (characterizing almost-surely symmetric random matrices with mutually independent
   upper-triangular entries `G i i ~ gaussianReal 0 2` and `G i j ~ gaussianReal 0 1` for `i < j`),
   the canonical coordinate-pushforward measure `PaperLib.ProbabilityTheory.goeMatrixMeasure` and
   symmetrized realization `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix`, entry
   expectations, the exact Gaussian quadratic-form law
   `PaperLib.ProbabilityTheory.IsGOEMatrix.hasLaw_quadForm`, affine perturbations
   `PaperLib.ProbabilityTheory.IsGOEMatrix.hasLaw_quadForm_add_smul`, standard normal CDF
   evaluations `PaperLib.ProbabilityTheory.IsGOEMatrix.cdf_quadForm_add_smul`, and the
   non-degeneracy witness `PaperLib.ProbabilityTheory.not_isGOEMatrix_zero`.
3. **Wishart quadratic-form laws and Gamma CDF strict monotonicity**:
   `PaperLib.ProbabilityTheory.wishartGramMeasure_map_quadForm`,
   `PaperLib.ProbabilityTheory.HasLaw.quadForm_wishartGramMeasure`,
   `PaperLib.ProbabilityTheory.HasLaw.quadForm_nonsingularWishartMeasure`,
   `PaperLib.ProbabilityTheory.HasLaw.cdf_quadForm_shifted_wishart`,
   `PaperLib.ProbabilityTheory.setOf_pos_cdf_gammaMeasure_eq_Ioi`,
   `PaperLib.ProbabilityTheory.strictMonoOn_cdf_gammaMeasure_pos`, and a concrete two-dimensional
   GOE and non-diagonal positive-definite Wishart witness.

## Main declarations

- `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_finset_sum_gaussianReal`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_gaussianReal`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_const_mul_gaussianReal`
- `PaperLib.ProbabilityTheory.goeEntryVariance`, `PaperLib.ProbabilityTheory.goeMatrixFromUpper`,
  `PaperLib.ProbabilityTheory.goeMatrixMeasure`, `PaperLib.ProbabilityTheory.IsGOEMatrix`,
  `PaperLib.ProbabilityTheory.isGOEMatrix_id_goeMatrixMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_goeMatrixMeasure_iff_isGOEMatrix`,
  `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix`,
  `PaperLib.ProbabilityTheory.isGOEMatrix_symmetrizedGaussianMatrix`,
  `PaperLib.ProbabilityTheory.isGOEMatrix_symmetrizedGaussianMatrix_pi`
- `PaperLib.ProbabilityTheory.IsGOEMatrix.hasLaw_quadForm`,
  `PaperLib.ProbabilityTheory.IsGOEMatrix.hasLaw_quadForm_add_smul`,
  `PaperLib.ProbabilityTheory.IsGOEMatrix.cdf_quadForm_add_smul`,
  `PaperLib.ProbabilityTheory.IsGOEMatrix.integral_apply`,
  `PaperLib.ProbabilityTheory.IsGOEMatrix.integrable_apply`,
  `PaperLib.ProbabilityTheory.not_isGOEMatrix_zero`
- `PaperLib.ProbabilityTheory.wishartGramMeasure_map_quadForm`,
  `PaperLib.ProbabilityTheory.HasLaw.quadForm_wishartGramMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.quadForm_nonsingularWishartMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.cdf_quadForm_shifted_wishart`
- `PaperLib.ProbabilityTheory.setOf_pos_cdf_gammaMeasure_eq_Ioi`,
  `PaperLib.ProbabilityTheory.strictMonoOn_cdf_gammaMeasure_pos`

## References

* Immanuel M. Bomze, Daniel de Vicente, *Uncertain standard quadratic optimization under
  distributional assumptions: a chance-constrained epigraphic approach*, arXiv:2411.14884 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Independent sums and linear combinations of real Gaussian variables -/

section RealGaussianSums

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite `Finset` sum of mutually independent real Gaussian random variables `X i` with laws
`gaussianReal (m i) (v i)` has law `gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)`. Handles `s = ∅`
without nonemptiness hypotheses. -/
theorem iIndepFun.hasLaw_finset_sum_gaussianReal
    {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : iIndepFun (fun i : s ↦ X i) P := hindep.precomp Subtype.val_injective
  have hsublaw : ∀ i : s, HasLaw (X i) (gaussianReal (m i) (v i)) P := fun i ↦ hX i i.property
  have key : ∀ t : Finset s,
      HasLaw (∑ i ∈ t, X (i : ι)) (gaussianReal (∑ i ∈ t, m (i : ι)) (∑ i ∈ t, v (i : ι))) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i t hi ih =>
        have hind : IndepFun (∑ j ∈ t, X (j : ι)) (X (i : ι)) P :=
          hsub.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hsublaw j).aemeasurable) hi
        have hadd := hind.symm.hasLaw_add (hsublaw i) ih
        rw [gaussianReal_conv_gaussianReal] at hadd
        simpa only [Finset.sum_insert hi] using hadd
  have hfun : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i : s, X (i : ι) := by
    funext ω
    rw [Finset.sum_apply]
    exact (Finset.sum_coe_sort s fun i ↦ X i ω).symm
  rw [hfun, ← Finset.sum_coe_sort s m, ← Finset.sum_coe_sort s v]
  exact key Finset.univ

/-- A finite `[Fintype ι]` sum of mutually independent real Gaussian random variables `X i` with
laws `gaussianReal (m i) (v i)` has law `gaussianReal (∑ i, m i) (∑ i, v i)`, including when `ι`
is empty. -/
theorem iIndepFun.hasLaw_sum_gaussianReal [Fintype ι]
    {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal (∑ i, m i) (∑ i, v i)) P :=
  iIndepFun.hasLaw_finset_sum_gaussianReal hindep Finset.univ fun i _ ↦ hX i

/-- A weighted linear combination `∑ i, a i * X i ω` of mutually independent real Gaussian random
variables `X i` with laws `gaussianReal (m i) (v i)` has law
`gaussianReal (∑ i, a i * m i) (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)`. -/
theorem iIndepFun.hasLaw_sum_const_mul_gaussianReal [Fintype ι]
    {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (a : ι → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, a i * X i ω)
      (gaussianReal (∑ i, a i * m i) (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)) P := by
  have hindep_mul : iIndepFun (fun i ω ↦ a i * X i ω) P :=
    hindep.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop
  have hX_mul : ∀ i, HasLaw (fun ω ↦ a i * X i ω)
      (gaussianReal (a i * m i) (NNReal.mk (a i ^ 2) (sq_nonneg _) * v i)) P :=
    fun i ↦ gaussianReal_const_mul (hX i) (a i)
  exact iIndepFun.hasLaw_sum_gaussianReal hindep_mul hX_mul

end RealGaussianSums

/-! ### 2. Real GOE matrices, canonical measures, and quadratic-form laws -/

section GOEMatrix

/-- Entry variance of a real Gaussian Orthogonal Ensemble matrix: `2` on the diagonal (`i = j`)
and `1` off the diagonal (`i ≠ j`). -/
def goeEntryVariance {n : ℕ} (i j : Fin n) : ℝ≥0 :=
  if i = j then 2 else 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.goeEntryVariance`. -/
theorem goeEntryVariance_def {n : ℕ} (i j : Fin n) :
    goeEntryVariance i j = if i = j then 2 else 1 := by
  rfl

/-- Diagonal entry variance of a real GOE matrix is `2`. -/
@[simp, grind =]
theorem goeEntryVariance_self {n : ℕ} (i : Fin n) : goeEntryVariance i i = 2 := by
  exact ite_eq_left rfl

/-- Off-diagonal entry variance of a real GOE matrix is `1`. -/
@[simp, grind =]
theorem goeEntryVariance_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    goeEntryVariance i j = 1 := by
  exact ite_eq_right hij

/-- Symmetry of `PaperLib.ProbabilityTheory.goeEntryVariance`. -/
theorem goeEntryVariance_symm {n : ℕ} (i j : Fin n) :
    goeEntryVariance i j = goeEntryVariance j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Positivity of `PaperLib.ProbabilityTheory.goeEntryVariance` as nonzero in `ℝ≥0`. -/
theorem goeEntryVariance_ne_zero {n : ℕ} (i j : Fin n) : goeEntryVariance i j ≠ 0 := by
  by_cases h : i = j <;> simp [h]

/-- Reconstructs an `n × n` real symmetric matrix from its on-or-above-diagonal entries
`{p : Fin n × Fin n // p.1 ≤ p.2} → ℝ` by reflecting across the diagonal. -/
def goeMatrixFromUpper {n : ℕ} (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
theorem goeMatrixFromUpper_def {n : ℕ} (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :
    goeMatrixFromUpper x =
      Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩ := by
  rfl

/-- Upper-triangular evaluation of `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
@[simp, grind =]
theorem goeMatrixFromUpper_apply_of_le {n : ℕ}
    (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) {i j : Fin n} (hij : i ≤ j) :
    goeMatrixFromUpper x i j = x ⟨(i, j), hij⟩ := by
  exact dite_eq_left hij

/-- Strictly lower-triangular evaluation of `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
@[simp, grind =]
theorem goeMatrixFromUpper_apply_of_gt {n : ℕ}
    (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) {i j : Fin n} (hij : j < i) :
    goeMatrixFromUpper x i j = x ⟨(j, i), hij.le⟩ := by
  exact dite_eq_right (not_le_of_gt hij)

/-- Lower-triangular evaluation of `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
theorem goeMatrixFromUpper_apply_of_ge {n : ℕ}
    (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) {i j : Fin n} (hij : j ≤ i) :
    goeMatrixFromUpper x i j = x ⟨(j, i), hij⟩ := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact goeMatrixFromUpper_apply_of_le x le_rfl
  · exact goeMatrixFromUpper_apply_of_gt x hlt

/-- Every matrix reconstructed by `PaperLib.ProbabilityTheory.goeMatrixFromUpper` is symmetric
(Hermitian over `ℝ`). -/
theorem isHermitian_goeMatrixFromUpper {n : ℕ}
    (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :
    (goeMatrixFromUpper x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [star_trivial]
  rcases le_total i j with hij | hij
  · rw [goeMatrixFromUpper_apply_of_le x hij, goeMatrixFromUpper_apply_of_ge x hij]
  · rw [goeMatrixFromUpper_apply_of_ge x hij, goeMatrixFromUpper_apply_of_le x hij]

/-- Reconstructing a symmetric matrix from its upper-triangular entries recovers the matrix. -/
theorem goeMatrixFromUpper_eq_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    goeMatrixFromUpper (fun u ↦ A u.val.1 u.val.2) = A := by
  ext i j
  rcases le_total i j with hij | hij
  · exact goeMatrixFromUpper_apply_of_le _ hij
  · rw [goeMatrixFromUpper_apply_of_ge _ hij]
    simpa only [star_trivial] using hA.apply i j

/-- Continuity of `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
theorem continuous_goeMatrixFromUpper {n : ℕ} : Continuous (goeMatrixFromUpper (n := n)) := by
  refine continuous_matrix fun i j ↦ ?_
  rcases le_total i j with hij | hij
  · simp only [goeMatrixFromUpper_apply_of_le _ hij]
    exact continuous_apply _
  · simp only [goeMatrixFromUpper_apply_of_ge _ hij]
    exact continuous_apply _

/-- Measurability of `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
@[fun_prop]
theorem measurable_goeMatrixFromUpper {n : ℕ} : Measurable (goeMatrixFromUpper (n := n)) :=
  continuous_goeMatrixFromUpper.measurable

/-- Canonical probability measure of the `n × n` real Gaussian Orthogonal Ensemble on
`Matrix (Fin n) (Fin n) ℝ`, pushed forward from the independent product of upper-triangular
Gaussian laws under `PaperLib.ProbabilityTheory.goeMatrixFromUpper`. -/
noncomputable def goeMatrixMeasure (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
    gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)).map goeMatrixFromUpper

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.goeMatrixMeasure`. -/
theorem goeMatrixMeasure_def (n : ℕ) :
    goeMatrixMeasure n =
      (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)).map goeMatrixFromUpper := by
  rfl

/-- `PaperLib.ProbabilityTheory.goeMatrixMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_goeMatrixMeasure (n : ℕ) :
    IsProbabilityMeasure (goeMatrixMeasure n) := by
  rw [goeMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_goeMatrixFromUpper.aemeasurable).2
    inferInstance

/-- Predicate asserting that `G : Ω → Matrix (Fin n) (Fin n) ℝ` is a real Gaussian Orthogonal
Ensemble (GOE) matrix under `P`: `P` is a probability measure, `G ω` is `P`-almost surely symmetric
(`IsHermitian`), the upper-triangular entries `(G · i j)_{i ≤ j}` are mutually independent under
`P`, diagonal entries have law `gaussianReal 0 2`, and strictly upper-triangular entries have law
`gaussianReal 0 1`. -/
def IsGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, (G ω).IsHermitian) ∧
    iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ G ω u.val.1 u.val.2) P ∧
    (∀ i, HasLaw (fun ω ↦ G ω i i) (gaussianReal 0 2) P) ∧
    (∀ i j, i < j → HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsGOEMatrix`. -/
theorem isGOEMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) :
    IsGOEMatrix G P =
      (IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, (G ω).IsHermitian) ∧
        iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ G ω u.val.1 u.val.2) P ∧
        (∀ i, HasLaw (fun ω ↦ G ω i i) (gaussianReal 0 2) P) ∧
        (∀ i j, i < j → HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsGOEMatrix` by its five defining conditions. -/
theorem isGOEMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) :
    IsGOEMatrix G P ↔
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, (G ω).IsHermitian) ∧
        iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ G ω u.val.1 u.val.2) P ∧
        (∀ i, HasLaw (fun ω ↦ G ω i i) (gaussianReal 0 2) P) ∧
        (∀ i j, i < j → HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P) := by
  rfl

section IsGOEMatrixAPI

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
  {P : Measure Ω}

/-- Convenience constructor for `PaperLib.ProbabilityTheory.IsGOEMatrix` from pointwise symmetry
`∀ ω, (G ω).IsHermitian`. -/
theorem IsGOEMatrix.of_forall (hP : IsProbabilityMeasure P) (hHerm : ∀ ω, (G ω).IsHermitian)
    (hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ G ω u.val.1 u.val.2) P)
    (hdiag : ∀ i, HasLaw (fun ω ↦ G ω i i) (gaussianReal 0 2) P)
    (hoff : ∀ i j, i < j → HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P) :
    IsGOEMatrix G P := by
  exact ⟨hP, Filter.Eventually.of_forall hHerm, hindep, hdiag, hoff⟩

/-- A GOE matrix lives on a probability space. -/
theorem IsGOEMatrix.isProbabilityMeasure (hG : IsGOEMatrix G P) : IsProbabilityMeasure P :=
  hG.1

/-- A GOE matrix is `P`-almost surely symmetric (`IsHermitian`). -/
theorem IsGOEMatrix.ae_isHermitian (hG : IsGOEMatrix G P) : ∀ᵐ ω ∂P, (G ω).IsHermitian :=
  hG.2.1

/-- `P`-almost everywhere entry symmetry `G ω j i = G ω i j` for a GOE matrix. -/
theorem IsGOEMatrix.ae_apply_symm (hG : IsGOEMatrix G P) (i j : Fin n) :
    ∀ᵐ ω ∂P, G ω j i = G ω i j :=
  hG.ae_isHermitian.mono fun ω hω ↦ by simpa only [star_trivial] using hω.apply i j

/-- The upper-triangular entries of a GOE matrix are mutually independent. -/
theorem IsGOEMatrix.iIndepFun_upper (hG : IsGOEMatrix G P) :
    iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ G ω u.val.1 u.val.2) P :=
  hG.2.2.1

/-- Diagonal entries of a GOE matrix have law `gaussianReal 0 2`. -/
theorem IsGOEMatrix.hasLaw_diag (hG : IsGOEMatrix G P) (i : Fin n) :
    HasLaw (fun ω ↦ G ω i i) (gaussianReal 0 2) P :=
  hG.2.2.2.1 i

/-- Strictly upper-triangular entries of a GOE matrix have law `gaussianReal 0 1`. -/
theorem IsGOEMatrix.hasLaw_of_lt (hG : IsGOEMatrix G P) {i j : Fin n} (hij : i < j) :
    HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P :=
  hG.2.2.2.2 i j hij

/-- Distinct-index entries of a GOE matrix have law `gaussianReal 0 1`. -/
theorem IsGOEMatrix.hasLaw_of_ne (hG : IsGOEMatrix G P) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hG.hasLaw_of_lt hlt
  · exact (hG.hasLaw_of_lt hlt).congr (hG.ae_apply_symm j i)

/-- Every entry `(i, j)` of a GOE matrix has law `gaussianReal 0 (goeEntryVariance i j)`. -/
theorem IsGOEMatrix.hasLaw_apply (hG : IsGOEMatrix G P) (i j : Fin n) :
    HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 (goeEntryVariance i j)) P := by
  by_cases h : i = j
  · subst h
    simpa only [goeEntryVariance_self] using hG.hasLaw_diag i
  · simpa only [goeEntryVariance_of_ne h] using hG.hasLaw_of_ne h

/-- Every entry `(i, j)` of a GOE matrix is `AEMeasurable` under `P`. -/
theorem IsGOEMatrix.aemeasurable_apply (hG : IsGOEMatrix G P) (i j : Fin n) :
    AEMeasurable (fun ω ↦ G ω i j) P :=
  (hG.hasLaw_apply i j).aemeasurable

/-- A GOE matrix map `G : Ω → Matrix (Fin n) (Fin n) ℝ` is `AEMeasurable` under `P`. -/
theorem IsGOEMatrix.aemeasurable (hG : IsGOEMatrix G P) : AEMeasurable G P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hG.aemeasurable_apply i j

/-- Every entry `(i, j)` of a GOE matrix is `P`-integrable. -/
theorem IsGOEMatrix.integrable_apply (hG : IsGOEMatrix G P) (i j : Fin n) :
    Integrable (fun ω ↦ G ω i j) P :=
  (hG.hasLaw_apply i j).integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

/-- Every entry `(i, j)` of a GOE matrix has expectation `0`. -/
theorem IsGOEMatrix.integral_apply (hG : IsGOEMatrix G P) (i j : Fin n) :
    ∫ ω, G ω i j ∂P = 0 := by
  rw [(hG.hasLaw_apply i j).integral_eq, integral_id_gaussianReal]

/-- A GOE matrix has law equal to the canonical measure
`PaperLib.ProbabilityTheory.goeMatrixMeasure n`. -/
theorem IsGOEMatrix.hasLaw_goeMatrixMeasure (hG : IsGOEMatrix G P) :
    HasLaw G (goeMatrixMeasure n) P := by
  have hpi : HasLaw (fun ω u ↦ G ω u.val.1 u.val.2)
      (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)) P :=
    hG.iIndepFun_upper.hasLaw_pi fun u ↦ hG.hasLaw_apply u.val.1 u.val.2
  have hcomp : HasLaw (fun ω ↦ goeMatrixFromUpper (fun u ↦ G ω u.val.1 u.val.2))
      (goeMatrixMeasure n) P :=
    (hasLaw_map measurable_goeMatrixFromUpper.aemeasurable).comp hpi
  exact hcomp.congr (hG.ae_isHermitian.mono fun ω hω ↦ (goeMatrixFromUpper_eq_self hω).symm)

end IsGOEMatrixAPI

private lemma measurableSet_isHermitian (n : ℕ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} =
      ⋂ i : Fin n, ⋂ j : Fin n, {A : Matrix (Fin n) (Fin n) ℝ | A j i = A i j} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by simpa only [star_trivial] using h.apply i j,
      fun h ↦ Matrix.IsHermitian.ext fun i j ↦ by simpa only [star_trivial] using h i j⟩
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun ?_ ?_
  · exact (measurable_pi_apply i).comp (measurable_pi_apply j)
  · exact (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- The identity map on `Matrix (Fin n) (Fin n) ℝ` is a real GOE matrix under
`PaperLib.ProbabilityTheory.goeMatrixMeasure n`. -/
theorem isGOEMatrix_id_goeMatrixMeasure (n : ℕ) :
    IsGOEMatrix id (goeMatrixMeasure n) := by
  let μπ : Measure ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)
  have haeHerm : ∀ᵐ A ∂goeMatrixMeasure n, A.IsHermitian := by
    rw [goeMatrixMeasure_def,
      ae_map_iff measurable_goeMatrixFromUpper.aemeasurable (measurableSet_isHermitian n)]
    exact Filter.Eventually.of_forall fun x ↦ isHermitian_goeMatrixFromUpper x
  let extract : Matrix (Fin n) (Fin n) ℝ → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun A u ↦ A u.val.1 u.val.2
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.val.2).comp (measurable_pi_apply u.val.1)
  have hcomp : extract ∘ goeMatrixFromUpper = id := by
    funext x u
    exact goeMatrixFromUpper_apply_of_le x u.property
  have hmap_extract : (goeMatrixMeasure n).map extract = μπ := by
    rw [goeMatrixMeasure_def, Measure.map_map hextract_meas measurable_goeMatrixFromUpper,
      hcomp, Measure.map_id]
  have hlaw_u : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2},
      HasLaw (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A u.val.1 u.val.2)
        (gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)) (goeMatrixMeasure n) := by
    intro u
    have hev := (measurePreserving_eval (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)) u).hasLaw
    have hex : HasLaw extract μπ (goeMatrixMeasure n) :=
      ⟨hextract_meas.aemeasurable, hmap_extract⟩
    exact hev.comp hex
  have hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      fun A : Matrix (Fin n) (Fin n) ℝ ↦ A u.val.1 u.val.2) (goeMatrixMeasure n) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hlaw_u u).aemeasurable]
    rw [show (fun (A : Matrix (Fin n) (Fin n) ℝ) u ↦ A u.val.1 u.val.2) = extract from rfl,
      hmap_extract]
    exact congrArg Measure.pi (funext fun u ↦ (hlaw_u u).map_eq.symm)
  refine ⟨inferInstance, haeHerm, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [id_eq, goeEntryVariance_self] using hlaw_u ⟨(i, i), le_rfl⟩
  · simpa only [id_eq, goeEntryVariance_of_ne hij.ne] using hlaw_u ⟨(i, j), hij.le⟩

/-- On a probability space `(Ω, P)`, `G` is a GOE matrix if and only if `G` has law
`PaperLib.ProbabilityTheory.goeMatrixMeasure n`. -/
theorem hasLaw_goeMatrixMeasure_iff_isGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    HasLaw G (goeMatrixMeasure n) P ↔ IsGOEMatrix G P := by
  refine ⟨fun hG ↦ ?_, fun hG ↦ hG.hasLaw_goeMatrixMeasure⟩
  have hid := isGOEMatrix_id_goeMatrixMeasure n
  have hae : ∀ᵐ ω ∂P, (G ω).IsHermitian := by
    rw [← hG.map_eq] at hid
    exact ae_of_ae_map hG.aemeasurable hid.ae_isHermitian
  let extract : Matrix (Fin n) (Fin n) ℝ → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun A u ↦ A u.val.1 u.val.2
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.val.2).comp (measurable_pi_apply u.val.1)
  have hlaw_u : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2},
      HasLaw (fun ω ↦ G ω u.val.1 u.val.2)
        (gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)) P := fun u ↦
    (hid.hasLaw_apply u.val.1 u.val.2).comp hG
  have hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      fun ω ↦ G ω u.val.1 u.val.2) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hlaw_u u).aemeasurable]
    have hcomp : HasLaw (extract ∘ G) ((goeMatrixMeasure n).map extract) P :=
      (hasLaw_map hextract_meas.aemeasurable).comp hG
    have hpi : (goeMatrixMeasure n).map extract =
        Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
          gaussianReal 0 (goeEntryVariance u.val.1 u.val.2) := by
      have hid_map := hid.iIndepFun_upper.map_fun_eq_pi_map
        fun (u : {p : Fin n × Fin n // p.1 ≤ p.2}) ↦
          (hid.hasLaw_apply u.val.1 u.val.2).aemeasurable
      have hcongr : Measure.pi (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
            (goeMatrixMeasure n).map fun A ↦ A u.val.1 u.val.2) =
          Measure.pi (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
            gaussianReal 0 (goeEntryVariance u.val.1 u.val.2)) :=
        congrArg Measure.pi (funext fun (u : {p : Fin n × Fin n // p.1 ≤ p.2}) ↦
          (hid.hasLaw_apply u.val.1 u.val.2).map_eq)
      exact hid_map.trans hcongr
    rw [show (fun ω u ↦ G ω u.val.1 u.val.2) = extract ∘ G from rfl, hcomp.map_eq, hpi]
    exact congrArg Measure.pi (funext fun (u : {p : Fin n × Fin n // p.1 ≤ p.2}) ↦
      (hlaw_u u).map_eq.symm)
  refine ⟨inferInstance, hae, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [goeEntryVariance_self] using hlaw_u ⟨(i, i), le_rfl⟩
  · simpa only [goeEntryVariance_of_ne hij.ne] using hlaw_u ⟨(i, j), hij.le⟩

/-- Normalized symmetrization `(1 / Real.sqrt 2) • (R + Rᵀ)` of an `n × n` real matrix. -/
noncomputable def symmetrizedGaussianMatrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt 2) • (R + Rᵀ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix`. -/
theorem symmetrizedGaussianMatrix_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    symmetrizedGaussianMatrix R = (1 / Real.sqrt 2) • (R + Rᵀ) := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix`. -/
@[simp, grind =]
theorem symmetrizedGaussianMatrix_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmetrizedGaussianMatrix R i j = (1 / Real.sqrt 2) * (R i j + R j i) := by
  rfl

/-- `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix R` is symmetric (`IsHermitian`) for
every `R`. -/
theorem isHermitian_symmetrizedGaussianMatrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizedGaussianMatrix R).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [star_trivial, symmetrizedGaussianMatrix_apply, add_comm]

/-- Continuity of `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix`. -/
theorem continuous_symmetrizedGaussianMatrix {n : ℕ} :
    Continuous (symmetrizedGaussianMatrix (n := n)) := by
  have hentry : ∀ a b : Fin n,
      Continuous fun R : Matrix (Fin n) (Fin n) ℝ ↦ R a b :=
    fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  refine continuous_matrix fun i j ↦ ?_
  simp only [symmetrizedGaussianMatrix_apply]
  exact continuous_const.mul ((hentry i j).add (hentry j i))

/-- Measurability of `PaperLib.ProbabilityTheory.symmetrizedGaussianMatrix`. -/
@[fun_prop]
theorem measurable_symmetrizedGaussianMatrix {n : ℕ} :
    Measurable (symmetrizedGaussianMatrix (n := n)) :=
  continuous_symmetrizedGaussianMatrix.measurable

/-- Functions of pairwise disjoint finite blocks of an independent family are mutually
independent. -/
private lemma iIndepFun_comp_disjoint_blocks {Ω α γ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : α → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ a, AEMeasurable (X a) P) (B : γ → Finset α)
    (hB : ∀ u v, u ≠ v → Disjoint (B u) (B v)) (g : ∀ u : γ, (B u → ℝ) → ℝ)
    (hg : ∀ u, Measurable (g u)) :
    iIndepFun (fun u ω ↦ g u (fun a : B u ↦ X a ω)) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert u S hu ih =>
      have hS_meas : ∀ v ∈ S, MeasurableSet (sets v) :=
        fun v hv ↦ hsets v (Finset.mem_insert_of_mem hv)
      have ih' := ih hS_meas
      let T : Finset α := S.biUnion B
      have hdisj : Disjoint (B u) T := by
        rw [Finset.disjoint_left]
        intro p hpu hpT
        rw [Finset.mem_biUnion] at hpT
        rcases hpT with ⟨v, hv, hpv⟩
        exact (Finset.disjoint_left.mp (hB u v fun huv ↦ hu (huv ▸ hv))) hpu hpv
      have hind : IndepFun (fun ω (a : B u) ↦ X a ω) (fun ω (a : T) ↦ X a ω) P :=
        hindep.indepFun_finset₀ (B u) T hdisj hX
      let A_u : Set (B u → ℝ) := g u ⁻¹' sets u
      have hA_u : MeasurableSet A_u := (hg u) (hsets u (Finset.mem_insert_self u S))
      let A_S : Set (T → ℝ) :=
        ⋂ v : S, {z : T → ℝ |
          g v.val (fun a : B v.val ↦ z ⟨a.val, Finset.mem_biUnion.mpr ⟨v.val, v.property,
            a.property⟩⟩) ∈ sets v.val}
      have hA_S : MeasurableSet A_S := by
        refine MeasurableSet.iInter fun v ↦ ?_
        have hcomp : Measurable (fun z : T → ℝ ↦
            g v.val (fun a : B v.val ↦ z ⟨a.val, Finset.mem_biUnion.mpr ⟨v.val, v.property,
              a.property⟩⟩)) :=
          (hg v.val).comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply _)
        exact hcomp (hS_meas v.val v.property)
      have hpre_u : (fun ω (a : B u) ↦ X a ω) ⁻¹' A_u =
          (fun ω ↦ g u (fun a : B u ↦ X a ω)) ⁻¹' sets u := rfl
      have hpre_S : (fun ω (a : T) ↦ X a ω) ⁻¹' A_S =
          ⋂ v ∈ S, (fun ω ↦ g v (fun a : B v ↦ X a ω)) ⁻¹' sets v := by
        ext ω
        simp [A_S]
      have hinter := hind.measure_inter_preimage_eq_mul A_u A_S hA_u hA_S
      rw [hpre_u, hpre_S] at hinter
      rw [Finset.set_biInter_insert, Finset.prod_insert hu, hinter, ih']

/-- If `R : Ω → Matrix (Fin n) (Fin n) ℝ` has mutually independent `gaussianReal 0 1` entries,
then `fun ω ↦ symmetrizedGaussianMatrix (R ω)` is a real GOE matrix under `P`. -/
theorem isGOEMatrix_symmetrizedGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {R : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ R ω p.1 p.2) P)
    (hR : ∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 1) P) :
    IsGOEMatrix (fun ω ↦ symmetrizedGaussianMatrix (R ω)) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let B : {p : Fin n × Fin n // p.1 ≤ p.2} → Finset (Fin n × Fin n) :=
    fun u ↦ {u.val, (u.val.2, u.val.1)}
  have hB : ∀ u v : {p : Fin n × Fin n // p.1 ≤ p.2}, u ≠ v → Disjoint (B u) (B v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro p hpu hpv
    have hmin_max : ∀ w : {p : Fin n × Fin n // p.1 ≤ p.2}, p ∈ B w →
        w.val = (min p.1 p.2, max p.1 p.2) := by
      intro w hpw
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hpw
      rcases hpw with rfl | rfl
      · ext <;> simp [min_eq_left w.property, max_eq_right w.property]
      · ext <;> simp [min_eq_right w.property, max_eq_left w.property]
    exact huv (Subtype.ext ((hmin_max u hpu).trans (hmin_max v hpv).symm))
  let g : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2}, (B u → ℝ) → ℝ :=
    fun u z ↦ (1 / Real.sqrt 2) *
      (z ⟨u.val, Finset.mem_insert_self _ _⟩ +
        z ⟨(u.val.2, u.val.1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hg : ∀ u, Measurable (g u) := fun u ↦
    measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))
  have hindep_upper : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      fun ω ↦ symmetrizedGaussianMatrix (R ω) u.val.1 u.val.2) P := by
    simpa only [g, symmetrizedGaussianMatrix_apply] using
      iIndepFun_comp_disjoint_blocks hindep (fun p ↦ (hR p.1 p.2).aemeasurable) B hB g hg
  refine IsGOEMatrix.of_forall hP (fun ω ↦ isHermitian_symmetrizedGaussianMatrix (R ω))
    hindep_upper (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · have hmul : (fun ω ↦ symmetrizedGaussianMatrix (R ω) i i) =
        fun ω ↦ Real.sqrt 2 * R ω i i := by
      funext ω
      rw [symmetrizedGaussianMatrix_apply, ← two_mul]
      have h2 : (1 / Real.sqrt 2) * (2 * R ω i i) = (2 / Real.sqrt 2) * R ω i i := by ring
      rw [h2, show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 by
        rw [div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos), Real.mul_self_sqrt (by norm_num)]]
    have hlaw := gaussianReal_const_mul (hR i i) (Real.sqrt 2)
    have hvar : (NNReal.mk ((Real.sqrt 2) ^ 2) (sq_nonneg _) * (1 : ℝ≥0)) = 2 := by
      apply NNReal.coe_injective
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_zero, hvar] at hlaw
    rwa [hmul]
  · have hne : ((i, j) : Fin n × Fin n) ≠ (j, i) := fun h ↦
      hij.ne (congrArg Prod.fst h)
    have hind_pair : IndepFun (fun ω ↦ R ω i j) (fun ω ↦ R ω j i) P :=
      hindep.indepFun hne
    have hadd : HasLaw (fun ω ↦ R ω i j + R ω j i) (gaussianReal 0 2) P := by
      have h := hind_pair.hasLaw_add (hR i j) (hR j i)
      rw [gaussianReal_conv_gaussianReal, zero_add] at h
      rw [Pi.add_def] at h
      simpa only [one_add_one_eq_two] using h
    have hmul := gaussianReal_const_mul hadd (1 / Real.sqrt 2)
    have hvar : (NNReal.mk ((1 / Real.sqrt 2) ^ 2) (sq_nonneg _) * (2 : ℝ≥0)) = 1 := by
      apply NNReal.coe_injective
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_zero, hvar] at hmul
    simpa only [symmetrizedGaussianMatrix_apply] using hmul

/-- Symmetrizing an array of i.i.d. standard Gaussian variables under
`Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)` produces a real GOE matrix. -/
theorem isGOEMatrix_symmetrizedGaussianMatrix_pi (n : ℕ) :
    IsGOEMatrix
      (fun x : (Fin n × Fin n → ℝ) ↦ symmetrizedGaussianMatrix fun i j ↦ x (i, j))
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1) := by
  have hind : iIndepFun (fun p : Fin n × Fin n ↦ fun x : (Fin n × Fin n → ℝ) ↦ x p)
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i j : Fin n,
      HasLaw (fun x : (Fin n × Fin n → ℝ) ↦ x (i, j)) (gaussianReal 0 1)
        (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1) :=
    fun i j ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ gaussianReal 0 1) (i, j)).hasLaw
  exact isGOEMatrix_symmetrizedGaussianMatrix
    (R := fun (x : Fin n × Fin n → ℝ) i j ↦ x (i, j)) hind hlaw

private lemma sum_upper_eq_sum_prod_of_symm {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f j i = f i j) :
    ∑ u : {p : Fin n × Fin n // p.1 ≤ p.2},
        (if u.val.1 = u.val.2 then f u.val.1 u.val.2 else 2 * f u.val.1 u.val.2) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  classical
  let U := {p : Fin n × Fin n // p.1 ≤ p.2}
  have hsplit_rhs : ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ u : U, f u.val.1 u.val.2) +
        ∑ p : {p : Fin n × Fin n // ¬ (p.1 ≤ p.2)}, f p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
      fun p ↦ f p.1 p.2).symm
  have hsplit_lhs : ∑ u : U, (if u.val.1 =
    u.val.2 then f u.val.1 u.val.2 else 2 * f u.val.1 u.val.2) =
      (∑ u : U, f u.val.1 u.val.2) +
        ∑ u : U, (if u.val.1 = u.val.2 then 0 else f u.val.1 u.val.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : u.val.1 = u.val.2 <;> simp [h, two_mul]
  let e : {u : U // u.val.1 ≠ u.val.2} ≃ {p : Fin n × Fin n // ¬ (p.1 ≤ p.2)} :=
    { toFun := fun u ↦ ⟨(u.val.val.2, u.val.val.1),
      not_le_of_gt (lt_of_le_of_ne u.val.property u.property)⟩
      invFun := fun p ↦ ⟨⟨(p.val.2, p.val.1), (not_le.mp p.property).le⟩, (not_le.mp p.property).ne⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have htail : ∑ u : U, (if u.val.1 = u.val.2 then 0 else f u.val.1 u.val.2) =
      ∑ p : {p : Fin n × Fin n // ¬ (p.1 ≤ p.2)}, f p.val.1 p.val.2 := by
    have hite : ∑ u : U, (if u.val.1 = u.val.2 then 0 else f u.val.1 u.val.2) =
        ∑ u : {u : U // u.val.1 ≠ u.val.2}, f u.val.val.1 u.val.val.2 := by
      have hsum := Fintype.sum_subtype_add_sum_subtype (fun u : U ↦ u.val.1 = u.val.2)
        fun u ↦ if u.val.1 = u.val.2 then (0 : ℝ) else f u.val.1 u.val.2
      rw [← hsum]
      have h1 : ∑ u : {u : U // u.val.1 = u.val.2},
          (if u.val.val.1 = u.val.val.2 then (0 : ℝ) else f u.val.val.1 u.val.val.2) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ ite_eq_left u.property
      have h2 : ∑ u : {u : U // ¬ (u.val.1 = u.val.2)},
          (if u.val.val.1 = u.val.val.2 then (0 : ℝ) else f u.val.val.1 u.val.val.2) =
          ∑ u : {u : U // u.val.1 ≠ u.val.2}, f u.val.val.1 u.val.val.2 :=
        Finset.sum_congr rfl fun u _ ↦ ite_eq_right u.property
      rw [h1, zero_add, h2]
    rw [hite]
    refine Fintype.sum_equiv e _ _ fun u ↦ ?_
    exact (hf u.val.val.1 u.val.val.2).symm
  rw [hsplit_lhs, hsplit_rhs, htail]

/-- Quadratic-form law for a real GOE matrix: for any `G` satisfying `IsGOEMatrix G P` and any
vector `x : Fin n → ℝ`, `x ⬝ᵥ (G ω *ᵥ x)` has centered Gaussian distribution with variance
`2 * (x ⬝ᵥ x) ^ 2`. -/
theorem IsGOEMatrix.hasLaw_quadForm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P) (x : Fin n → ℝ) :
    HasLaw (fun ω ↦ x ⬝ᵥ (G ω *ᵥ x))
      (gaussianReal 0 (NNReal.mk (2 * (x ⬝ᵥ x) ^ 2) (by positivity))) P := by
  let U := {p : Fin n × Fin n // p.1 ≤ p.2}
  let c : U → ℝ := fun u ↦ if u.val.1 = u.val.2 then x u.val.1 ^ 2 else 2 * x u.val.1 * x u.val.2
  have hsum_law := iIndepFun.hasLaw_sum_const_mul_gaussianReal hG.iIndepFun_upper c
    fun u ↦ hG.hasLaw_apply u.val.1 u.val.2
  have hmean : (∑ u : U, c u * 0) = 0 := by simp
  have hvar : (∑ u : U, NNReal.mk (c u ^ 2) (sq_nonneg _) * goeEntryVariance u.val.1 u.val.2) =
      NNReal.mk (2 * (x ⬝ᵥ x) ^ 2) (by positivity) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
    have hterm : ∀ u : U, c u ^ 2 * (goeEntryVariance u.val.1 u.val.2 : ℝ) =
        if u.val.1 = u.val.2 then 2 * (x u.val.1 ^ 2 * x u.val.2 ^ 2)
        else 2 * (2 * (x u.val.1 ^ 2 * x u.val.2 ^ 2)) := by
      intro u
      by_cases h : u.val.1 = u.val.2
      · simp only [c, h, ↓reduceIte, goeEntryVariance_self, NNReal.coe_ofNat]
        ring
      · simp only [c, h, ↓reduceIte, goeEntryVariance_of_ne h, NNReal.coe_one, mul_one]
        ring
    simp_rw [hterm]
    rw [sum_upper_eq_sum_prod_of_symm (fun i j ↦ 2 * (x i ^ 2 * x j ^ 2)) (fun i j ↦ by ring)]
    simp only [dotProduct, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hmean, hvar] at hsum_law
  refine hsum_law.congr (hG.ae_isHermitian.mono fun ω hω ↦ ?_)
  have hsym : ∀ i j : Fin n, x j * G ω j i * x i = x i * G ω i j * x j := by
    intro i j
    have hij : G ω j i = G ω i j := by simpa only [star_trivial] using hω.apply i j
    rw [hij]
    ring
  have hquad : x ⬝ᵥ (G ω *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, x i * G ω i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  dsimp only
  rw [hquad, ← sum_upper_eq_sum_prod_of_symm (fun i j ↦ x i * G ω i j * x j) hsym]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : u.val.1 = u.val.2
  · simp only [c, h, ↓reduceIte]
    ring
  · simp only [c, h, ↓reduceIte]
    ring

/-- Affine GOE perturbation quadratic-form law: for any deterministic `Q_nom`, `β : ℝ`, GOE matrix
`G` under `P`, and `x : Fin n → ℝ`, the quadratic form `x ⬝ᵥ ((Q_nom + β • G ω) *ᵥ x)` has law
`gaussianReal (x ⬝ᵥ (Q_nom *ᵥ x)) (NNReal.mk ((Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2) (sq_nonneg _))`. -/
theorem IsGOEMatrix.hasLaw_quadForm_add_smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (Q_nom : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (x : Fin n → ℝ) :
    HasLaw (fun ω ↦ x ⬝ᵥ ((Q_nom + β • G ω) *ᵥ x))
      (gaussianReal (x ⬝ᵥ (Q_nom *ᵥ x))
        (NNReal.mk ((Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2) (sq_nonneg _))) P := by
  have hfn : (fun ω ↦ x ⬝ᵥ ((Q_nom + β • G ω) *ᵥ x)) =
      fun ω ↦ (x ⬝ᵥ (Q_nom *ᵥ x)) + β * (x ⬝ᵥ (G ω *ᵥ x)) := by
    funext ω
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hmul := gaussianReal_const_mul (hG.hasLaw_quadForm x) β
  have hadd := gaussianReal_const_add hmul (x ⬝ᵥ (Q_nom *ᵥ x))
  have hvar : (NNReal.mk (β ^ 2) (sq_nonneg β) * NNReal.mk (2 * (x ⬝ᵥ x) ^ 2) (by positivity)) =
      NNReal.mk ((Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2) (sq_nonneg _) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc β ^ 2 * (2 * (x ⬝ᵥ x) ^ 2)
        = (Real.sqrt 2) ^ 2 * β ^ 2 * (x ⬝ᵥ x) ^ 2 := by rw [h2]; ring
      _ = (Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2 := by ring
  rw [mul_zero, zero_add, hvar] at hadd
  rwa [hfn]

/-- Exact standard-normal cumulative distribution formula for an affine GOE perturbation quadratic
form when `β ≠ 0` and `x ≠ 0`. -/
theorem IsGOEMatrix.cdf_quadForm_add_smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (Q_nom : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (hβ : β ≠ 0) {x : Fin n → ℝ} (hx : x ≠ 0)
    (t : ℝ) :
    P.real {ω | x ⬝ᵥ ((Q_nom + β • G ω) *ᵥ x) ≤ t} =
      cdf (gaussianReal 0 1)
        ((t - x ⬝ᵥ (Q_nom *ᵥ x)) / (Real.sqrt 2 * |β| * (x ⬝ᵥ x))) := by
  have hlaw := hG.hasLaw_quadForm_add_smul Q_nom β x
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  let v : ℝ≥0 := NNReal.mk ((Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2) (sq_nonneg _)
  have hv_ne : v ≠ 0 := by
    intro hv
    have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal hv
    change (Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2 = 0 at hcoe
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hcoe) with h1 | hxx0
    · rcases mul_eq_zero.mp h1 with hsq | hβ0
      · exact (Real.sqrt_pos.mpr two_pos).ne' hsq
      · exact hβ hβ0
    · exact hxx_pos.ne' hxx0
  have hsqrt_v : √(v : ℝ) = Real.sqrt 2 * |β| * (x ⬝ᵥ x) := by
    change √((Real.sqrt 2 * β * (x ⬝ᵥ x)) ^ 2) = Real.sqrt 2 * |β| * (x ⬝ᵥ x)
    rw [Real.sqrt_sq_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.sqrt_pos.mpr two_pos), abs_of_pos hxx_pos]
  rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ y ≤ t) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv_ne, hsqrt_v]

/-- Negative non-degeneracy witness: for `1 ≤ n`, the constant zero matrix is never a GOE matrix
under any measure `P`. -/
theorem not_isGOEMatrix_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Ω) : ¬ IsGOEMatrix (fun _ : Ω ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) P := by
  intro hG
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hdiag := hG.hasLaw_diag ⟨0, hn⟩
  have hdirac : P.map (fun _ : Ω ↦ (0 : ℝ)) = gaussianReal 0 0 := by
    rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  have heq : gaussianReal 0 0 = gaussianReal 0 2 := by
    rw [← hdirac]
    exact hdiag.map_eq
  have h2 := (gaussianReal_ext_iff.mp heq).2
  norm_num at h2

end GOEMatrix

/-! ### 3. Wishart quadratic-form laws and Gamma CDF strict monotonicity -/

section WishartQuadraticForm

/-- Rank-one quadratic form pushforward of the Gaussian-Gram Wishart law: for `1 ≤ p`,
positive-semidefinite scale `S`, and `x : Fin n → ℝ` with `0 < x ⬝ᵥ (S *ᵥ x)`, pushing forward
`TauCeti.Probability.wishartGramMeasure p S` by `W ↦ x ⬝ᵥ (W *ᵥ x)` yields
`gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹)`. -/
theorem wishartGramMeasure_map_quadForm {n p : ℕ} (hp : 1 ≤ p)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {x : Fin n → ℝ}
    (hx : 0 < x ⬝ᵥ (S *ᵥ x)) :
    (TauCeti.Probability.wishartGramMeasure p S).map
        (fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
          x ⬝ᵥ ((W : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)) =
      gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹) := by
  let M : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ x j
  have hquad_entry : ∀ A : Matrix (Fin n) (Fin n) ℝ, (M * A * Mᵀ) 0 0 = x ⬝ᵥ (A *ᵥ x) := by
    intro A
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcomp :
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
          x ⬝ᵥ ((W : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)) =
        TauCeti.symmetricFinOneEquiv ∘ Matrix.symmetricCongruenceLinearMap M := by
    funext W
    rw [Function.comp_apply, TauCeti.symmetricFinOneEquiv_apply,
      Matrix.coe_symmetricCongruenceLinearMap_apply, hquad_entry]
  have hcong : Measurable (Matrix.symmetricCongruenceLinearMap M) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hS' : 0 ≤ (M * S * Mᵀ) 0 0 := by
    rw [hquad_entry]
    exact hx.le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [hcomp, ← Measure.map_map TauCeti.symmetricFinOneEquiv.continuous.measurable hcong,
    TauCeti.Probability.map_symmetricCongruenceLinearMap_wishartGramMeasure p M hS,
    TauCeti.Probability.map_symmetricFinOneEquiv_wishartGramMeasure p hS',
    hquad_entry, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hp_pos,
    TauCeti.Probability.gammaMeasure_map_const_mul hx]
  congr 1
  field_simp [hx.ne']

/-- Quadratic-form law for a Gaussian-Gram Wishart random matrix: if `W` has law
`TauCeti.Probability.wishartGramMeasure p S` with `1 ≤ p`, `S.PosSemidef`, and
`0 < x ⬝ᵥ (S *ᵥ x)`, then `x ⬝ᵥ (W *ᵥ x)` has law
`gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹)`. -/
theorem HasLaw.quadForm_wishartGramMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hW : HasLaw W (TauCeti.Probability.wishartGramMeasure p S) P)
    (hp : 1 ≤ p) (hS : S.PosSemidef) {x : Fin n → ℝ} (hx : 0 < x ⬝ᵥ (S *ᵥ x)) :
    HasLaw (fun ω ↦ x ⬝ᵥ ((W ω : Matrix (Fin n) (Fin n) ℝ) *ᵥ x))
      (gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹)) P := by
  have hcont : Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      x ⬝ᵥ ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact (selfAdjoint.continuous_coe_apply i j).mul continuous_const
  exact (⟨hcont.measurable.aemeasurable,
    wishartGramMeasure_map_quadForm hp hS hx⟩ : HasLaw _ _ _).fun_comp hW

/-- Quadratic-form law for a nonsingular Wishart random matrix: if `W` has law
`TauCeti.Probability.nonsingularWishartMeasure (p : ℝ) S` with `n ≤ p`, `S.PosDef`, and `x ≠ 0`,
then `x ⬝ᵥ (W *ᵥ x)` has law `gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹)`. -/
theorem HasLaw.quadForm_nonsingularWishartMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hW : HasLaw W (TauCeti.Probability.nonsingularWishartMeasure (p : ℝ) S) P)
    (hnp : n ≤ p) (hS : S.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    HasLaw (fun ω ↦ x ⬝ᵥ ((W ω : Matrix (Fin n) (Fin n) ℝ) *ᵥ x))
      (gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹)) P := by
  have hxpos : 0 < x ⬝ᵥ (S *ᵥ x) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hx
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    subst hn'
    exact hx (Subsingleton.elim x 0)
  have hp : 1 ≤ p := hn1.trans hnp
  rw [← TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure hS hnp] at hW
  exact HasLaw.quadForm_wishartGramMeasure hW hp hS.posSemidef hxpos

/-- Exact cumulative distribution formula for the quadratic form of a shifted Gaussian-Gram Wishart
matrix `W - η • 1`, evaluated via the unit-rate Gamma CDF
`cdf (gammaMeasure ((p : ℝ) / 2) 1)`. -/
theorem HasLaw.cdf_quadForm_shifted_wishart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hW : HasLaw W (TauCeti.Probability.wishartGramMeasure p S) P)
    (hp : 1 ≤ p) (hS : S.PosSemidef) (η : ℝ) {x : Fin n → ℝ} (hx : 0 < x ⬝ᵥ (S *ᵥ x))
    (t : ℝ) :
    P.real {ω | x ⬝ᵥ (((W ω : Matrix (Fin n) (Fin n) ℝ) - η • 1) *ᵥ x) ≤ t} =
      cdf (gammaMeasure ((p : ℝ) / 2) 1)
        ((t - x ⬝ᵥ ((-η • 1) *ᵥ x)) / (x ⬝ᵥ ((2 • S) *ᵥ x))) := by
  have hshift : ∀ ω, (x ⬝ᵥ (((W ω : Matrix (Fin n) (Fin n) ℝ) - η • 1) *ᵥ x) ≤ t) ↔
      (x ⬝ᵥ ((W ω : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ≤ t - x ⬝ᵥ ((-η • 1) *ᵥ x)) := by
    intro ω
    have hid : x ⬝ᵥ (((W ω : Matrix (Fin n) (Fin n) ℝ) - η • 1) *ᵥ x) =
        x ⬝ᵥ ((W ω : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) + x ⬝ᵥ ((-η • 1) *ᵥ x) := by
      rw [sub_eq_add_neg, ← neg_smul, Matrix.add_mulVec, dotProduct_add]
    rw [hid]
    exact le_sub_iff_add_le.symm
  have hset : {ω | x ⬝ᵥ (((W ω : Matrix (Fin n) (Fin n) ℝ) - η • 1) *ᵥ x) ≤ t} =
      {ω | x ⬝ᵥ ((W ω : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ≤ t - x ⬝ᵥ ((-η • 1) *ᵥ x)} := by
    ext ω
    exact hshift ω
  have hquad := HasLaw.quadForm_wishartGramMeasure hW hp hS hx
  have ha : (0 : ℝ) < (p : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hp) two_pos
  have hr : (0 : ℝ) < (2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹ := inv_pos.mpr (mul_pos two_pos hx)
  have hprob : IsProbabilityMeasure (gammaMeasure ((p : ℝ) / 2) ((2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹)) :=
    isProbabilityMeasure_gammaMeasure ha hr
  have h2S : x ⬝ᵥ ((2 • S) *ᵥ x) = 2 * (x ⬝ᵥ (S *ᵥ x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul]
    norm_num
  rw [hset, hquad.measureReal_eq (p := fun y : ℝ ↦ y ≤ t - x ⬝ᵥ ((-η • 1) *ᵥ x)) measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real, TauCeti.Probability.cdf_gammaMeasure_eq ha hr,
    TauCeti.Probability.cdf_gammaMeasure_eq ha one_pos, h2S, one_mul]
  congr 1
  ring

end WishartQuadraticForm

section GammaCdfStrictMono

/-- For positive shape `a` and rate `r`, the positivity set `{t : ℝ | 0 < cdf (gammaMeasure a r) t}`
is the open half-line `Set.Ioi 0`. -/
theorem setOf_pos_cdf_gammaMeasure_eq_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    {t : ℝ | 0 < cdf (gammaMeasure a r) t} = Set.Ioi 0 := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, TauCeti.Probability.cdf_gammaMeasure_eq ha hr,
    TauCeti.regularizedGamma_pos_iff ha, mul_pos_iff_of_pos_left hr]

/-- For positive shape `a` and rate `r`, `cdf (gammaMeasure a r)` is strictly increasing on its
positivity locus `{t : ℝ | 0 < cdf (gammaMeasure a r) t}`. -/
theorem strictMonoOn_cdf_gammaMeasure_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    StrictMonoOn (cdf (gammaMeasure a r)) {t : ℝ | 0 < cdf (gammaMeasure a r) t} := by
  rw [setOf_pos_cdf_gammaMeasure_eq_Ioi ha hr]
  intro u hu v hv huv
  rw [TauCeti.Probability.cdf_gammaMeasure_eq ha hr, TauCeti.Probability.cdf_gammaMeasure_eq ha hr]
  exact TauCeti.strictMonoOn_regularizedGamma ha
    (Set.mem_Ici.mpr (mul_pos hr hu).le)
    (Set.mem_Ici.mpr (mul_pos hr hv).le)
    (mul_lt_mul_of_pos_left huv hr)

end GammaCdfStrictMono

/-! ### 4. Concrete two-dimensional GOE and non-diagonal Wishart witness -/

/-- Positive non-vacuity witness on `Fin 2`: the canonical GOE law `goeMatrixMeasure 2` and the
non-diagonal positive-definite Wishart law with scale `S = Matrix.of (if i = j then 2 else 1)` and
degree `2` yield exact Gaussian and Gamma/exponential quadratic-form laws and CDF evaluations at
`x = fun _ ↦ 1`. -/
private theorem exists_fin_two_goeMatrix_and_wishart_quadForm_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      S.PosDef ∧ S 0 0 = 2 ∧ S 0 1 = 1 ∧ S 1 0 = 1 ∧ S 1 1 = 2 ∧ x ≠ 0 ∧
      IsGOEMatrix id (goeMatrixMeasure 2) ∧
      HasLaw (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ x ⬝ᵥ (M *ᵥ x))
        (gaussianReal 0 8) (goeMatrixMeasure 2) ∧
      (goeMatrixMeasure 2).real {M | x ⬝ᵥ ((1 + M) *ᵥ x) ≤ 2} = 1 / 2 ∧
      HasLaw (fun W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          x ⬝ᵥ ((W : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
        (gammaMeasure 1 (12⁻¹)) (TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ) S) ∧
      (TauCeti.Probability.wishartGramMeasure 2 S).real
          {W | x ⬝ᵥ (((W : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) ≤ 4} =
        1 - Real.exp (-(1 / 2 : ℝ)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hS_herm : S.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simp only [S, Matrix.of_apply, star_trivial, eq_comm]
  have hS_pos : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun y hy ↦ ?_
    have hsum : star y ⬝ᵥ (S *ᵥ y) = (y 0 + y 1) ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
      simp only [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply]
      norm_num
      ring
    rw [hsum]
    have h01 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_ne_iff, not_ne_iff] at h
      exact hy (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases h01 with h0 | h1
    · positivity
    · positivity
  have hS_entries : S 0 0 = 2 ∧ S 0 1 = 1 ∧ S 1 0 = 1 ∧ S 1 1 = 2 := by
    simp [S]
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x] at h0
  have hxx : x ⬝ᵥ x = 2 := by
    simp [x, dotProduct]
  have hxSx : x ⬝ᵥ (S *ᵥ x) = 6 := by
    simp [S, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hgoe : IsGOEMatrix id (goeMatrixMeasure 2) := isGOEMatrix_id_goeMatrixMeasure 2
  have hgoe_quad : HasLaw (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ x ⬝ᵥ (M *ᵥ x))
      (gaussianReal 0 8) (goeMatrixMeasure 2) := by
    have hq := hgoe.hasLaw_quadForm x
    have hv : (NNReal.mk (2 * (x ⬝ᵥ x) ^ 2) (by positivity)) = 8 := by
      apply NNReal.coe_injective
      simp [hxx]
      norm_num
    rw [hv] at hq
    simpa only [id_eq] using hq
  have hgoe_cdf : (goeMatrixMeasure 2).real {M | x ⬝ᵥ ((1 + M) *ᵥ x) ≤ 2} = 1 / 2 := by
    have h := hgoe.cdf_quadForm_add_smul 1 one_ne_zero hx_ne 2
    have h1x : x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) = 2 := by
      simpa only [Matrix.one_mulVec] using hxx
    simp only [one_smul, h1x, sub_self, zero_div,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h
    exact h
  have hwish_quad : HasLaw (fun W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
      x ⬝ᵥ ((W : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
      (gammaMeasure 1 (12⁻¹)) (TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ) S) := by
    have hq := HasLaw.quadForm_nonsingularWishartMeasure
      (HasLaw.id (μ := TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ) S))
      (p := 2) le_rfl hS_pos hx_ne
    have hp2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hr12 : (2 * (x ⬝ᵥ (S *ᵥ x)))⁻¹ = (12 : ℝ)⁻¹ := by rw [hxSx]; norm_num
    simpa only [id_eq, hp2, hr12] using hq
  have hwish_cdf : (TauCeti.Probability.wishartGramMeasure 2 S).real
      {W | x ⬝ᵥ (((W : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) ≤ 4} =
      1 - Real.exp (-(1 / 2 : ℝ)) := by
    have hxSx_pos : 0 < x ⬝ᵥ (S *ᵥ x) := by rw [hxSx]; norm_num
    have h := HasLaw.cdf_quadForm_shifted_wishart
      (HasLaw.id (μ := TauCeti.Probability.wishartGramMeasure 2 S))
      (by decide) hS_pos.posSemidef 1 hxSx_pos 4
    have hneg1 : x ⬝ᵥ (((-(1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x)) = -2 := by
      rw [neg_smul, one_smul, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, hxx]
    have h2S : x ⬝ᵥ ((2 • S) *ᵥ x) = 12 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul, hxSx]
      norm_num
    have hp2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    simp only [id_eq, one_smul] at h
    rw [h, hneg1, h2S, hp2, TauCeti.Probability.cdf_gammaMeasure_eq one_pos one_pos, one_mul,
      TauCeti.regularizedGamma_one (by norm_num)]
    norm_num
  exact ⟨S, x, hS_pos, hS_entries.1, hS_entries.2.1, hS_entries.2.2.1, hS_entries.2.2.2,
    hx_ne, hgoe, hgoe_quad, hgoe_cdf, hwish_quad, hwish_cdf⟩

end PaperLib.ProbabilityTheory
