module

public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Independence

import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Gaussian Graphical Models: Precision Zeros, Conditional Independence, and Cones

Quadratic-form completion of squares, positive-definite diagonal perturbations, empirical scatter
trace identities for `TauCeti.Probability.multivariateGaussianPDFReal`, marginal independence via
covariance zeros, the genuine measure-theoretic `ProbabilityTheory.CondIndepFun` characterization of
precision zeros for nondegenerate multivariate Gaussian laws, density-factorization equivalence,
graphical positive-definite precision cones, pairwise Markov equivalence, and three-vertex chain
separation witnesses.

## Main declarations

- `Matrix.posDef_add_diagonal`, `Matrix.posDef_smul_inv_add_diagonal_inv`,
  `Matrix.posDef_inv_smul_add_diagonal_inv`
- `ProbabilityTheory.gaussian_completion_of_square_add`,
  `ProbabilityTheory.gaussian_completion_of_square_sub`,
  `ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_completed_square`,
  `ProbabilityTheory.sum_inner_toEuclideanLin_eq_trace_mul_scatter`,
  `ProbabilityTheory.prod_multivariateGaussianPDFReal_zero_eq_exp_trace`
- `ProbabilityTheory.indepFun_eval_multivariateGaussian_iff_cov_eq_zero`,
  `ProbabilityTheory.indepFun_eval_of_hasLaw_multivariateGaussian_iff`
- `ProbabilityTheory.restCoords`,
  `ProbabilityTheory.condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero`,
  `ProbabilityTheory.condIndepFun_eval_of_hasLaw_multivariateGaussian_iff`,
  `ProbabilityTheory.blockCondIndep_multivariateGaussian_pair_iff_prec_eq_zero`,
  `ProbabilityTheory.condIndepFun_multivariateGaussian_iff_density_factorizes`
- `ProbabilityTheory.graphPosDefCone`, `ProbabilityTheory.symmGraphPosDefCone`,
  `ProbabilityTheory.convex_graphPosDefCone`, `ProbabilityTheory.convex_symmGraphPosDefCone`,
  `ProbabilityTheory.measurableSet_graphPosDefCone`,
  `ProbabilityTheory.isPairwiseMarkov_multivariateGaussian_iff_inv_mem_graphPosDefCone`,
  `ProbabilityTheory.condIndepFun_pairwiseMarkov_multivariateGaussian_iff`
- `ProbabilityTheory.pathThreeGraph`, `ProbabilityTheory.pathThreePrecision`,
  `ProbabilityTheory.posDef_pathThreePrecision`,
  `ProbabilityTheory.condIndepFun_pathThree_zero_two`,
  `ProbabilityTheory.not_indepFun_pathThree_zero_two`,
  `ProbabilityTheory.exists_nontrivial_gaussianGraphicalModel_witnesses`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Positive-Definite Diagonal Perturbations -/

namespace Matrix

section PosDefPerturbations

variable {V : Type*} [DecidableEq V]

/-- Adding a strictly positive diagonal matrix to a positive-semidefinite real matrix produces a
positive-definite matrix. -/
theorem posDef_add_diagonal {A : Matrix V V ℝ} (hA : A.PosSemidef) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) : (A + Matrix.diagonal d).PosDef :=
  (Matrix.PosDef.diagonal hd).posSemidef_add hA

/-- For a positive-definite real matrix `A`, a nonnegative scalar `c`, and strictly positive
diagonal entries `d i`, the perturbed precision matrix `c • A⁻¹ + diag (d⁻¹)` is positive definite.
-/
theorem posDef_smul_inv_add_diagonal_inv [Fintype V] {A : Matrix V V ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 ≤ c) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (c • A⁻¹ + Matrix.diagonal (fun i ↦ (d i)⁻¹)).PosDef :=
  posDef_add_diagonal (hA.inv.posSemidef.smul hc) fun i ↦ inv_pos.mpr (hd i)

/-- For a positive-semidefinite real matrix `A`, a nonnegative scalar `c`, and strictly positive
diagonal entries `d i`, the matrix `c⁻¹ • A + diag (d⁻¹)` is positive definite (including `c = 0`,
where `0⁻¹ = 0`). -/
theorem posDef_inv_smul_add_diagonal_inv {A : Matrix V V ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (c⁻¹ • A + Matrix.diagonal (fun i ↦ (d i)⁻¹)).PosDef :=
  posDef_add_diagonal (hA.smul (inv_nonneg.mpr hc)) fun i ↦ inv_pos.mpr (hd i)

end PosDefPerturbations

end Matrix

/-! ### 2. Quadratic Completion of Squares, Density Link, and Sample Scatter Trace -/

namespace ProbabilityTheory

section QuadraticAndScatter

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma inner_toEuclideanLin_eq_sum (A : Matrix V V ℝ) (u v : EuclideanSpace ℝ V) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : V, ∑ j : V, A i j * u i * v j := by
  have hmul : (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A.toEuclideanLin v).ofLp i * u.ofLp i = ∑ j : V, A i j * u.ofLp i * v.ofLp j
  rw [hmul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ V) : ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = A i j := by simpa using hA.apply i j
  rw [hji]; ring

/-- Additive completion of squares for a real symmetric (Hermitian) matrix `A` on
`EuclideanSpace ℝ V`: for every `x, b` and `μ` satisfying `A μ = b`,
`⟪x, A x⟫ + 2 ⟪b, x⟫ = ⟪x + μ, A (x + μ)⟫ - ⟪μ, A μ⟫`. -/
theorem gaussian_completion_of_square_add {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {x b μ : EuclideanSpace ℝ V} (hμ : A.toEuclideanLin μ = b) :
    ⟪x, A.toEuclideanLin x⟫ + 2 * ⟪b, x⟫ =
      ⟪x + μ, A.toEuclideanLin (x + μ)⟫ - ⟪μ, A.toEuclideanLin μ⟫ := by
  have hsym := inner_toEuclideanLin_symm hA x μ
  have hbx : ⟪b, x⟫ = ⟪μ, A.toEuclideanLin x⟫ := by rw [← hμ, real_inner_comm, hsym]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym, hbx]; ring

/-- Subtractive completion of squares for a real symmetric (Hermitian) matrix `A` on
`EuclideanSpace ℝ V`: for every `x, b` and `μ` satisfying `A μ = b`,
`⟪x, A x⟫ - 2 ⟪b, x⟫ = ⟪x - μ, A (x - μ)⟫ - ⟪μ, A μ⟫`. -/
theorem gaussian_completion_of_square_sub {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {x b μ : EuclideanSpace ℝ V} (hμ : A.toEuclideanLin μ = b) :
    ⟪x, A.toEuclideanLin x⟫ - 2 * ⟪b, x⟫ =
      ⟪x - μ, A.toEuclideanLin (x - μ)⟫ - ⟪μ, A.toEuclideanLin μ⟫ := by
  have hsym := inner_toEuclideanLin_symm hA x μ
  have hbx : ⟪b, x⟫ = ⟪μ, A.toEuclideanLin x⟫ := by rw [← hμ, real_inner_comm, hsym]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hbx]; ring

/-- Rewriting `TauCeti.Probability.multivariateGaussianPDFReal` in completed-square exponential
form: isolating `-⟪x, S⁻¹ x⟫ / 2` and `⟪S⁻¹ m, x⟫` from the mean-dependent factor. -/
theorem multivariateGaussianPDFReal_eq_exp_completed_square
    {S : Matrix V V ℝ} (hS : S.IsHermitian) (m x : EuclideanSpace ℝ V) :
    multivariateGaussianPDFReal m S x =
      (2 * π) ^ (-(Fintype.card V : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-⟪m, S⁻¹.toEuclideanLin m⟫ / 2) *
          exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2 + ⟪S⁻¹.toEuclideanLin m, x⟫) := by
  have hquad := gaussian_completion_of_square_sub (A := S⁻¹) hS.inv (x := x)
    (b := S⁻¹.toEuclideanLin m) (μ := m) rfl
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [mul_assoc ((2 * π) ^ _ * _), ← Real.exp_add]
  congr 2; linarith

/-- Finite-sample sum of quadratic forms rewritten as a matrix trace against the unnormalized
sample scatter matrix `∑ k, vecMulVec (x k) (x k)`. -/
theorem sum_inner_toEuclideanLin_eq_trace_mul_scatter {ι : Type*} [Fintype ι]
    (Ω : Matrix V V ℝ) (x : ι → EuclideanSpace ℝ V) :
    (∑ k : ι, ⟪x k, Ω.toEuclideanLin (x k)⟫) =
      (Ω * ∑ k : ι, Matrix.vecMulVec (x k).ofLp (x k).ofLp).trace := by
  have hterm : ∀ k : ι, ⟪x k, Ω.toEuclideanLin (x k)⟫ =
      (Ω * Matrix.vecMulVec (x k).ofLp (x k).ofLp).trace := fun k ↦ by
    rw [inner_toEuclideanLin_eq_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change Ω i j * (x k).ofLp i * (x k).ofLp j = Ω i j * ((x k).ofLp j * (x k).ofLp i)
    ring
  simp_rw [hterm]
  rw [Matrix.mul_sum, Matrix.trace_sum]

/-- Centered i.i.d. multivariate Gaussian joint likelihood expressed directly via the trace of
`S⁻¹` against the unnormalized sample scatter matrix `∑ k, vecMulVec (x k) (x k)`. -/
theorem prod_multivariateGaussianPDFReal_zero_eq_exp_trace {ι : Type*} [Fintype ι]
    (S : Matrix V V ℝ) (x : ι → EuclideanSpace ℝ V) :
    (∏ k : ι, multivariateGaussianPDFReal 0 S (x k)) =
      ((2 * π) ^ (-(Fintype.card V : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) ^ Fintype.card ι *
        exp (-(S⁻¹ * ∑ k : ι, Matrix.vecMulVec (x k).ofLp (x k).ofLp).trace / 2) := by
  simp only [multivariateGaussianPDFReal_def, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div, ← mul_pow]
  rw [Finset.sum_neg_distrib, sum_inner_toEuclideanLin_eq_trace_mul_scatter]

end QuadraticAndScatter

/-! ### 3. Marginal Independence via Covariance Zeros -/

section MarginalIndependence

variable {V : Type*} [Fintype V] [DecidableEq V]

private def coordRowMatrix (i : V) : Matrix Unit V ℝ :=
  Matrix.of fun _ j ↦ if j = i then 1 else 0

private lemma coordRowMatrix_toEuclideanLin (i : V) (x : EuclideanSpace ℝ V) :
    ((coordRowMatrix i).toEuclideanLin x) () = x i := by
  have hmul : ((coordRowMatrix i).toEuclideanLin x).ofLp = (coordRowMatrix i).mulVec x.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) (coordRowMatrix i) x
  change ((coordRowMatrix i).toEuclideanLin x).ofLp () = x.ofLp i
  rw [hmul, Matrix.mulVec, dotProduct]; simp [coordRowMatrix]

private lemma coordRowMatrix_mul_mul_transpose (S : Matrix V V ℝ) (i j : V) :
    coordRowMatrix i * S * (coordRowMatrix j).transpose = Matrix.of fun _ _ ↦ S i j := by
  ext ⟨⟩ ⟨⟩; simp [coordRowMatrix, Matrix.mul_apply]

/-- Two coordinates `x i` and `x j` of a multivariate Gaussian vector with positive-semidefinite
covariance `S` are independent if and only if the covariance entry `S i j` vanishes. -/
theorem indepFun_eval_multivariateGaussian_iff_cov_eq_zero
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosSemidef) (i j : V) :
    IndepFun (fun x : EuclideanSpace ℝ V ↦ x i) (fun x : EuclideanSpace ℝ V ↦ x j)
      (multivariateGaussian m S) ↔ S i j = 0 := by
  have hmat := indepFun_matrix_multivariateGaussian_iff m hS (coordRowMatrix i) (coordRowMatrix j)
  rw [coordRowMatrix_mul_mul_transpose] at hmat
  have hzero : (Matrix.of fun (_ _ : Unit) ↦ S i j) = 0 ↔ S i j = 0 :=
    ⟨fun h ↦ congrFun (congrFun h ()) (), fun h ↦ by ext ⟨⟩ ⟨⟩; exact h⟩
  rw [hzero] at hmat; rw [← hmat]
  let e : EuclideanSpace ℝ Unit ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Unit → ℝ)).symm.trans (MeasurableEquiv.funUnique Unit ℝ)
  have he : ∀ u : V, (fun x : EuclideanSpace ℝ V ↦ x u) =
      e ∘ (fun x : EuclideanSpace ℝ V ↦ (coordRowMatrix u).toEuclideanLin x) :=
    fun u ↦ funext fun x ↦ (coordRowMatrix_toEuclideanLin u x).symm
  have hes : ∀ u : V, (fun x : EuclideanSpace ℝ V ↦ (coordRowMatrix u).toEuclideanLin x) =
      e.symm ∘ (fun x : EuclideanSpace ℝ V ↦ x u) :=
    fun u ↦ funext fun x ↦ by
      rw [he u, Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
  exact ⟨fun h ↦ hes i ▸ hes j ▸ h.comp e.symm.measurable e.symm.measurable,
    fun h ↦ he i ▸ he j ▸ h.comp e.measurable e.measurable⟩

/-- For any random vector `X` with law `multivariateGaussian m S` (`S.PosSemidef`), coordinates
`X · i` and `X · j` are independent if and only if `S i j = 0`. -/
theorem indepFun_eval_of_hasLaw_multivariateGaussian_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ V}
    {m : EuclideanSpace ℝ V} {S : Matrix V V ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m S) P) (i j : V) :
    IndepFun (fun ω ↦ X ω i) (fun ω ↦ X ω j) P ↔ S i j = 0 := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlaw_f := hasLaw_map (P := multivariateGaussian m S)
    (X := fun x : EuclideanSpace ℝ V ↦ (x i, x j)) (by fun_prop)
  have hpair : IdentDistrib (fun ω ↦ (X ω i, X ω j)) (fun x : EuclideanSpace ℝ V ↦ (x i, x j))
      P (multivariateGaussian m S) := (HasLaw.fun_comp hlaw_f hX).identDistrib hlaw_f
  rw [← indepFun_eval_multivariateGaussian_iff_cov_eq_zero m hS i j]
  exact ⟨fun h ↦ indepFun_of_identDistrib_pair h hpair,
    fun h ↦ indepFun_of_identDistrib_pair h hpair.symm⟩

end MarginalIndependence

/-! ### 4. Coordinate Restriction, Precision Zeros, and Conditional Independence -/

section RestCoordsAPI

variable {V : Type*}

/-- Coordinate restriction of `x : EuclideanSpace ℝ V` to the complement `V \ {i, j}` of two
vertices `i, j : V`. -/
def restCoords (i j : V) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ {v : V // v ≠ i ∧ v ≠ j} :=
  WithLp.toLp 2 fun v ↦ x v.val

/-- Definitional equality for `restCoords`. -/
lemma restCoords_def (i j : V) (x : EuclideanSpace ℝ V) :
    restCoords i j x = WithLp.toLp 2 fun v : {v : V // v ≠ i ∧ v ≠ j} ↦ x v.val := rfl

/-- Coordinate evaluation of `restCoords i j x`. -/
@[simp, grind =]
lemma restCoords_apply (i j : V) (x : EuclideanSpace ℝ V) (v : {v : V // v ≠ i ∧ v ≠ j}) :
    restCoords i j x v = x v.val := rfl

/-- `restCoords i j` is measurable on `EuclideanSpace ℝ V`. -/
@[fun_prop]
lemma measurable_restCoords (i j : V) : Measurable (restCoords i j) := by
  rw [funext fun x ↦ restCoords_def i j x]
  exact (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun v ↦ by fun_prop)

/-- The block sub-$\sigma$-algebra generated by coordinates outside `{i, j}` coincides with the
comap $\sigma$-algebra of `restCoords i j`. -/
lemma blockSigma_univ_sdiff_pair_eq_comap_restCoords (i j : V) :
    blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) (Set.univ \ ({i, j} : Set V)) =
      MeasurableSpace.comap (restCoords i j) inferInstance := by
  apply le_antisymm
  · refine blockSigma_le_iff.mpr fun v hv ↦ ?_
    have hv' : v ≠ i ∧ v ≠ j := by
      simpa [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hv
    have hfun : (fun x : EuclideanSpace ℝ V ↦ x v) =
        (fun y : EuclideanSpace ℝ {w : V // w ≠ i ∧ w ≠ j} ↦ y ⟨v, hv'⟩) ∘ restCoords i j := by
      funext x; rfl
    rw [hfun]
    exact (by fun_prop : Measurable fun y : EuclideanSpace ℝ {w : V // w ≠ i ∧ w ≠ j} ↦
      y ⟨v, hv'⟩).comp (comap_measurable _)
  · refine Measurable.comap_le ?_
    rw [funext fun x ↦ restCoords_def i j x]
    refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
    let _ : MeasurableSpace (EuclideanSpace ℝ V) :=
      blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) (Set.univ \ ({i, j} : Set V))
    refine Measurable.of_eval fun v ↦ ?_
    have hv : v.val ∈ Set.univ \ ({i, j} : Set V) := by
      simp [v.property.1, v.property.2]
    exact measurable_blockSigma_of_mem (Z := fun w (x : EuclideanSpace ℝ V) ↦ x w) hv

end RestCoordsAPI

section ConditionalIndependence

variable {V : Type*} [Fintype V] [DecidableEq V]

private def pairRestEquiv {i j : V} (hij : i ≠ j) :
    Bool ⊕ {v : V // v ≠ i ∧ v ≠ j} ≃ V where
  toFun
    | Sum.inl false => i
    | Sum.inl true => j
    | Sum.inr v => v.val
  invFun v :=
    if hvi : v = i then Sum.inl false
    else if hvj : v = j then Sum.inl true
    else Sum.inr ⟨v, hvi, hvj⟩
  left_inv
    | Sum.inl false => by simp
    | Sum.inl true => by simp [hij.symm]
    | Sum.inr ⟨v, hvi, hvj⟩ => by simp [hvi, hvj]
  right_inv v := by
    by_cases hvi : v = i
    · simp [hvi]
    · by_cases hvj : v = j
      · subst hvj; simp [hvi]
      · simp [hvi, hvj]

private lemma inv_gaussianCondCov_eq_inv_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    (S.gaussianCondCov)⁻¹ = (S⁻¹).submatrix Sum.inl Sum.inl := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by ext (a | a) (b | b) <;> rfl
  have hC : S.gaussianCondCov = S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁ :=
    Matrix.gaussianCondCov_of_posDef hS₂₂
  have hCpd : S.gaussianCondCov.PosDef := hS.gaussianCondCov
  let _ : Invertible S₂₂ := hS₂₂.isUnit.invertible
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) := Invertible.copy ‹Invertible S› _ hblocks
  let _ : Invertible (S₁₁ - S₁₂ * ⅟S₂₂ * S₂₁) := by
    have heq : S₁₁ - S₁₂ * ⅟S₂₂ * S₂₁ = S.gaussianCondCov := by
      rw [hC, Matrix.invOf_eq_nonsing_inv]
    exact Invertible.copy hCpd.isUnit.invertible _ heq
  have hinv := Matrix.invOf_fromBlocks₂₂_eq S₁₁ S₁₂ S₂₁ S₂₂
  rw [Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv,
    hblocks] at hinv
  have h11 : (S⁻¹).submatrix Sum.inl Sum.inl = (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁)⁻¹ := by
    ext a b
    have h := congrFun (congrFun hinv (Sum.inl a)) (Sum.inl b)
    simpa [Matrix.fromBlocks] using h
  rw [hC, h11]

private lemma posDef_bool_entry_eq_zero_iff_inv {C : Matrix Bool Bool ℝ} (hC : C.PosDef) :
    C false true = 0 ↔ C⁻¹ false true = 0 := by
  have hdet : C.det ≠ 0 := hC.det_pos.ne'
  have hmul : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hdet)
  have h01 : C false true * C⁻¹ true true + C false false * C⁻¹ false true = 0 := by
    have h := congrFun (congrFun hmul false) true
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] using h
  have h00_pos : 0 < C false false := hC.diag_pos
  have h11_inv_pos : 0 < C⁻¹ true true := hC.inv.diag_pos
  constructor
  · intro h0
    rw [h0, zero_mul, zero_add] at h01
    exact (mul_eq_zero.mp h01).resolve_left h00_pos.ne'
  · intro h0
    rw [h0, mul_zero, add_zero] at h01
    exact (mul_eq_zero.mp h01).resolve_right h11_inv_pos.ne'

/-- **Conditional independence via precision zeros for multivariate Gaussians**: for distinct
vertices `i ≠ j` and a positive-definite covariance `S : Matrix V V ℝ`, the coordinates `x i` and
`x j` are conditionally independent given all remaining coordinates `restCoords i j x` under
`multivariateGaussian m S` if and only if `(S⁻¹) i j = 0`. -/
theorem condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef) {i j : V} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le
      (fun x : EuclideanSpace ℝ V ↦ x i) (fun x : EuclideanSpace ℝ V ↦ x j)
      (multivariateGaussian m S) ↔ S⁻¹ i j = 0 := by
  let Rest := {v : V // v ≠ i ∧ v ≠ j}
  let e : Bool ⊕ Rest ≃ V := pairRestEquiv hij
  let μ : Measure (EuclideanSpace ℝ V) := multivariateGaussian m S
  let f : EuclideanSpace ℝ V → ℝ := fun x ↦ x i
  let g : EuclideanSpace ℝ V → ℝ := fun x ↦ x j
  let k : EuclideanSpace ℝ V → EuclideanSpace ℝ Rest := restCoords i j
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hk : Measurable k := measurable_restCoords i j
  let m' : EuclideanSpace ℝ (Bool ⊕ Rest) := WithLp.toLp 2 fun u ↦ m (e u)
  let S' : Matrix (Bool ⊕ Rest) (Bool ⊕ Rest) ℝ := S.submatrix e e
  have hS' : S'.PosDef := hS.submatrix e.injective
  let Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ (Bool ⊕ Rest) :=
    fun x ↦ WithLp.toLp 2 fun u ↦ x (e u)
  have hΦ_meas : Measurable Φ :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun u ↦ by fun_prop)
  have hΦ_law : HasLaw Φ (multivariateGaussian m' S') μ :=
    ⟨hΦ_meas.aemeasurable, map_comp_multivariateGaussian m hS.posSemidef e⟩
  let pairOfBool : EuclideanSpace ℝ Bool → ℝ × ℝ := fun y ↦ (y false, y true)
  have hpairOfBool : Measurable pairOfBool := by fun_prop
  have hΦ_snd : (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).2) = k := by
    funext x; ext v; rfl
  have hcd_block : condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) k μ =ᵐ[μ.map k]
      m'.gaussianCondKernel S' := by
    simpa only [hΦ_snd] using condDistrib_multivariateGaussian Φ m' hΦ_law hS'.posSemidef
  have hcd_map : ∀ {γ : Type} [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
      {φ : EuclideanSpace ℝ Bool → γ} (hφ : Measurable φ) {h : EuclideanSpace ℝ V → γ},
      φ ∘ (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) = h →
      condDistrib h k μ =ᵐ[μ.map k] (m'.gaussianCondKernel S').map φ := by
    intro γ _ _ _ φ hφ h heq
    have hcomp := condDistrib_comp (μ := μ) hk.aemeasurable
      (by fun_prop : AEMeasurable (fun x ↦ (EuclideanSpace.sumEquivProd (Φ x)).1) μ) hφ
    rw [heq] at hcomp
    filter_upwards [hcomp, hcd_block] with z hz1 hz2
    rw [hz1, Kernel.map_apply _ hφ, Kernel.map_apply _ hφ, hz2]
  have hcd_pair : condDistrib (fun x ↦ (f x, g x)) k μ =ᵐ[μ.map k]
      (m'.gaussianCondKernel S').map pairOfBool := hcd_map hpairOfBool (by funext x; rfl)
  have hcd_f : condDistrib f k μ =ᵐ[μ.map k]
      (m'.gaussianCondKernel S').map (fun y : EuclideanSpace ℝ Bool ↦ y false) :=
    hcd_map (by fun_prop) (by funext x; rfl)
  have hcd_g : condDistrib g k μ =ᵐ[μ.map k]
      (m'.gaussianCondKernel S').map (fun y : EuclideanSpace ℝ Bool ↦ y true) :=
    hcd_map (by fun_prop) (by funext x; rfl)
  have hci_iff : CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le f g μ ↔
      condDistrib (fun x ↦ (f x, g x)) k μ =ᵐ[μ.map k]
        (condDistrib f k μ ×ₖ condDistrib g k μ) := by
    rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hf hg hk,
      ← Measure.compProd_eq_comp_prod,
      ← compProd_map_condDistrib hk.aemeasurable (hf.prodMk hg).aemeasurable,
      Kernel.compProd_eq_iff]
  have hgauss_fac : ∀ z : EuclideanSpace ℝ Rest,
      (m'.gaussianCondKernel S' z).map pairOfBool =
        ((m'.gaussianCondKernel S' z).map fun y ↦ y false).prod
          ((m'.gaussianCondKernel S' z).map fun y ↦ y true) ↔
        S'.gaussianCondCov false true = 0 := fun z ↦ by
    rw [EuclideanSpace.gaussianCondKernel_apply]
    have hind := indepFun_iff_map_prod_eq_prod_map_map
      (μ := multivariateGaussian (m'.gaussianCondMean S' z) S'.gaussianCondCov)
      (f := fun y : EuclideanSpace ℝ Bool ↦ y false)
      (g := fun y : EuclideanSpace ℝ Bool ↦ y true) (by fun_prop) (by fun_prop)
    rw [← hind, indepFun_eval_multivariateGaussian_iff_cov_eq_zero _ hS'.gaussianCondCov.posSemidef]
  have hprec : S'.gaussianCondCov false true = 0 ↔ S⁻¹ i j = 0 := by
    rw [posDef_bool_entry_eq_zero_iff_inv hS'.gaussianCondCov,
      inv_gaussianCondCov_eq_inv_submatrix hS', Matrix.submatrix_apply,
      Matrix.inv_submatrix_equiv S e e, Matrix.submatrix_apply]
    rfl
  rw [hci_iff, ← hprec]
  have _ : IsProbabilityMeasure (μ.map k) :=
    (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr inferInstance
  constructor
  · intro hae
    have hall : ∀ᵐ z ∂(μ.map k),
        (m'.gaussianCondKernel S' z).map pairOfBool =
          ((m'.gaussianCondKernel S' z).map fun y ↦ y false).prod
            ((m'.gaussianCondKernel S' z).map fun y ↦ y true) := by
      filter_upwards [hae, hcd_pair, hcd_f, hcd_g] with z hz hzp hzf hzg
      rw [← Kernel.map_apply _ hpairOfBool, ← hzp, hz, Kernel.prod_apply, hzf, hzg,
        Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop)]
    obtain ⟨z, hz⟩ := hall.exists
    exact (hgauss_fac z).mp hz
  · intro hcov0
    filter_upwards [hcd_pair, hcd_f, hcd_g] with z hzp hzf hzg
    rw [hzp, Kernel.prod_apply, hzf, hzg, Kernel.map_apply _ hpairOfBool,
      Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop)]
    exact (hgauss_fac z).mpr hcov0

/-- Random-vector form of the Gaussian conditional-independence characterization: if `X` is a
measurable random vector on a standard Borel space with law `multivariateGaussian m S`
(`S.PosDef`), then for `i ≠ j`, `X · i` and `X · j` are conditionally independent given
`restCoords i j ∘ X` if and only if `(S⁻¹) i j = 0`. -/
theorem condIndepFun_eval_of_hasLaw_multivariateGaussian_iff
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ V} {m : EuclideanSpace ℝ V} {S : Matrix V V ℝ}
    (hS : S.PosDef) (hX_meas : Measurable X) (hX : HasLaw X (multivariateGaussian m S) P)
    {i j : V} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (fun ω ↦ restCoords i j (X ω)) inferInstance)
      ((measurable_restCoords i j).comp hX_meas).comap_le
      (fun ω ↦ X ω i) (fun ω ↦ X ω j) P ↔ S⁻¹ i j = 0 := by
  let f : EuclideanSpace ℝ V → ℝ := fun x ↦ x i
  let g : EuclideanSpace ℝ V → ℝ := fun x ↦ x j
  let k : EuclideanSpace ℝ V → EuclideanSpace ℝ {v : V // v ≠ i ∧ v ≠ j} := restCoords i j
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hk : Measurable k := measurable_restCoords i j
  have hPmap : P.map X = multivariateGaussian m S := hX.map_eq
  have hmap_k : P.map (k ∘ X) = (multivariateGaussian m S).map k := by
    rw [← Measure.map_map hk hX_meas, hPmap]
  have hmap_kfg : P.map (fun ω ↦ (k (X ω), f (X ω), g (X ω))) =
      (multivariateGaussian m S).map (fun x ↦ (k x, f x, g x)) := by
    rw [← hPmap, Measure.map_map (by fun_prop) hX_meas]; rfl
  have hcd_f : condDistrib f k (multivariateGaussian m S) =ᵐ[(multivariateGaussian m S).map k]
      condDistrib (f ∘ X) (k ∘ X) P := by
    have h := condDistrib_map (ν := P) (f := X) (X := k) (Y := f)
      hk.aemeasurable hf.aemeasurable hX_meas.aemeasurable
    simpa only [hPmap, hmap_k] using h
  have hcd_g : condDistrib g k (multivariateGaussian m S) =ᵐ[(multivariateGaussian m S).map k]
      condDistrib (g ∘ X) (k ∘ X) P := by
    have h := condDistrib_map (ν := P) (f := X) (X := k) (Y := g)
      hk.aemeasurable hg.aemeasurable hX_meas.aemeasurable
    simpa only [hPmap, hmap_k] using h
  have hprod_eq : (Kernel.id ×ₖ (condDistrib (f ∘ X) (k ∘ X) P ×ₖ condDistrib (g ∘ X) (k ∘ X) P))
        ∘ₘ P.map (k ∘ X) =
      (Kernel.id ×ₖ (condDistrib f k (multivariateGaussian m S) ×ₖ
        condDistrib g k (multivariateGaussian m S))) ∘ₘ (multivariateGaussian m S).map k := by
    rw [← Measure.compProd_eq_comp_prod, ← Measure.compProd_eq_comp_prod, hmap_k]
    refine Measure.compProd_congr ?_
    filter_upwards [hcd_f, hcd_g] with z hzf hzg
    rw [Kernel.prod_apply, Kernel.prod_apply, hzf, hzg]
  rw [← condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hij]
  have hci1 := condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (μ := P)
    (hf.comp hX_meas) (hg.comp hX_meas) (hk.comp hX_meas)
  have hci2 := condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
    (μ := multivariateGaussian m S) hf hg hk
  change CondIndepFun (MeasurableSpace.comap (k ∘ X) inferInstance)
      (hk.comp hX_meas).comap_le (f ∘ X) (g ∘ X) P ↔
    CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le f g (multivariateGaussian m S)
  rw [hci1, hci2]
  change P.map (fun ω ↦ (k (X ω), f (X ω), g (X ω))) = _ ↔
    (multivariateGaussian m S).map (fun x ↦ (k x, f x, g x)) = _
  rw [hmap_kfg]
  exact ⟨fun h ↦ h.trans hprod_eq, fun h ↦ h.trans hprod_eq.symm⟩

/-- Bridge to `ProbabilityTheory.blockCondIndep`: for `i ≠ j` and `S.PosDef`, the pairwise block
conditional independence `blockCondIndep (fun v x ↦ x v) (multivariateGaussian m S) {i} {j}
(Set.univ \ {i, j})` holds if and only if `(S⁻¹) i j = 0`. -/
theorem blockCondIndep_multivariateGaussian_pair_iff_prec_eq_zero
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef) {i j : V} (hij : i ≠ j) :
    blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S)
      {i} {j} (Set.univ \ ({i, j} : Set V)) ↔ S⁻¹ i j = 0 := by
  have hcoord : ∀ v : V, Measurable (fun x : EuclideanSpace ℝ V ↦ x v) := fun _ ↦ by fun_prop
  rw [blockCondIndep_iff_condIndep hcoord, ← condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero
    m hS hij, condIndepFun_iff_condIndep]
  have hsi : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) {i} =
      MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ x i) inferInstance := by
    simp [blockSigma_def]
  have hsj : blockSigma (fun v (x : EuclideanSpace ℝ V) ↦ x v) {j} =
      MeasurableSpace.comap (fun x : EuclideanSpace ℝ V ↦ x j) inferInstance := by
    simp [blockSigma_def]
  simp only [hsi, hsj, blockSigma_univ_sdiff_pair_eq_comap_restCoords]

/-- **Density-factorization characterization of Gaussian conditional independence**: for `i ≠ j`
and `S.PosDef`, coordinates `x i` and `x j` are conditionally independent given `restCoords i j x`
under `multivariateGaussian m S` if and only if the density `multivariateGaussianPDFReal m S`
factors as a product `f * g` where `f` does not depend on coordinate `i` and `g` does not depend
on coordinate `j`. -/
theorem condIndepFun_multivariateGaussian_iff_density_factorizes
    (m : EuclideanSpace ℝ V) {S : Matrix V V ℝ} (hS : S.PosDef) {i j : V} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le
      (fun x : EuclideanSpace ℝ V ↦ x i) (fun x : EuclideanSpace ℝ V ↦ x j)
      (multivariateGaussian m S) ↔
      ∃ f g : EuclideanSpace ℝ V → ℝ,
        (∀ x y : EuclideanSpace ℝ V, (∀ v ≠ i, x v = y v) → f x = f y) ∧
        (∀ x y : EuclideanSpace ℝ V, (∀ v ≠ j, x v = y v) → g x = g y) ∧
        ∀ x : EuclideanSpace ℝ V, multivariateGaussianPDFReal m S x = f x * g x := by
  rw [condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hij]
  let Ω : Matrix V V ℝ := S⁻¹
  have hΩ_symm : ∀ u v : V, Ω u v = Ω v u := fun u v ↦ by
    simpa [Ω] using hS.inv.isHermitian.apply v u
  let c : ℝ := (2 * π) ^ (-(Fintype.card V : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by
    have hdet : 0 < S.det := hS.det_pos
    positivity
  constructor
  · intro h0
    have h0' : Ω i j = 0 := h0
    have h0ji : Ω j i = 0 := by rw [hΩ_symm, h0']
    let q : V → V → EuclideanSpace ℝ V → ℝ :=
      fun u v x ↦ Ω u v * (x u - m u) * (x v - m v)
    let Qf : EuclideanSpace ℝ V → ℝ :=
      fun x ↦ ∑ u : V, ∑ v : V, if u ≠ i ∧ v ≠ i then q u v x else 0
    let Qg : EuclideanSpace ℝ V → ℝ :=
      fun x ↦ ∑ u : V, ∑ v : V, if (u = i ∨ v = i) ∧ u ≠ j ∧ v ≠ j then q u v x else 0
    refine ⟨fun x ↦ c * exp (-Qf x / 2), fun x ↦ exp (-Qg x / 2), ?_, ?_, ?_⟩
    · intro x y hxy; dsimp only
      have hQf : Qf x = Qf y := Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with huv
        · simp only [q, hxy u huv.1, hxy v huv.2]
        · rfl
      rw [hQf]
    · intro x y hxy; dsimp only
      have hQg : Qg x = Qg y := Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with huv
        · simp only [q, hxy u huv.2.1, hxy v huv.2.2]
        · rfl
      rw [hQg]
    · intro x
      have hsum : ⟪x - m, Ω.toEuclideanLin (x - m)⟫ = Qf x + Qg x := by
        rw [inner_toEuclideanLin_eq_sum]; dsimp only [Qf, Qg]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hui : u = i
        · by_cases hvj : v = j <;> simp [q, hui, hij, hvj, h0']
        · by_cases hvi : v = i
          · by_cases huj : u = j <;> simp [q, hvi, hij, huj, h0ji]
          · simp [q, hui, hvi]
      rw [multivariateGaussianPDFReal_def]; dsimp only
      rw [mul_assoc c, ← Real.exp_add]
      change c * exp (-⟪x - m, Ω.toEuclideanLin (x - m)⟫ / 2) = c * exp (-Qf x / 2 + -Qg x / 2)
      rw [hsum]; congr 2; ring
  · rintro ⟨f, g, hf_dep, hg_dep, hfac⟩
    let ei : EuclideanSpace ℝ V := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ V := EuclideanSpace.single j (1 : ℝ)
    have hf10 : f (m + ei) = f m := hf_dep _ _ fun v hvi ↦ by simp [ei, hvi]
    have hf11 : f (m + ei + ej) = f (m + ej) := hf_dep _ _ fun v hvi ↦ by simp [ei, hvi]
    have hg01 : g (m + ej) = g m := hg_dep _ _ fun v hvj ↦ by simp [ej, hvj]
    have hg11 : g (m + ei + ej) = g (m + ei) := hg_dep _ _ fun v hvj ↦ by simp [ej, hvj]
    have hcross : multivariateGaussianPDFReal m S m *
          multivariateGaussianPDFReal m S (m + ei + ej) =
        multivariateGaussianPDFReal m S (m + ei) * multivariateGaussianPDFReal m S (m + ej) := by
      rw [hfac, hfac, hfac, hfac, hf10, hf11, hg01, hg11]; ring
    have hq_single : ∀ u v : V,
        ⟪EuclideanSpace.single u (1 : ℝ), Ω.toEuclideanLin (EuclideanSpace.single v (1 : ℝ))⟫ =
          Ω u v := fun u v ↦ by rw [inner_toEuclideanLin_eq_sum]; simp [PiLp.single_apply]
    have hq00 : ⟪m - m, Ω.toEuclideanLin (m - m)⟫ = 0 := by simp
    have hq10 : ⟪m + ei - m, Ω.toEuclideanLin (m + ei - m)⟫ = Ω i i := by
      simpa [ei] using hq_single i i
    have hq01 : ⟪m + ej - m, Ω.toEuclideanLin (m + ej - m)⟫ = Ω j j := by
      simpa [ej] using hq_single j j
    have hq11 : ⟪m + ei + ej - m, Ω.toEuclideanLin (m + ei + ej - m)⟫ =
        Ω i i + 2 * Ω i j + Ω j j := by
      have hsub : m + ei + ej - m = ei + ej := by abel
      rw [hsub, map_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [ei, ej, hq_single, hΩ_symm j i]; ring
    simp only [multivariateGaussianPDFReal_def] at hcross
    change (c * exp (-⟪m - m, Ω.toEuclideanLin (m - m)⟫ / 2)) *
        (c * exp (-⟪m + ei + ej - m, Ω.toEuclideanLin (m + ei + ej - m)⟫ / 2)) =
      (c * exp (-⟪m + ei - m, Ω.toEuclideanLin (m + ei - m)⟫ / 2)) *
        (c * exp (-⟪m + ej - m, Ω.toEuclideanLin (m + ej - m)⟫ / 2)) at hcross
    rw [hq00, hq11, hq10, hq01] at hcross
    have hexp : exp (-(Ω i i + 2 * Ω i j + Ω j j) / 2) = exp (-Ω i i / 2 + -Ω j j / 2) := by
      refine mul_left_cancel₀ (mul_pos hc_pos hc_pos).ne' ?_
      rw [Real.exp_add]
      have h0' : exp (-0 / 2) = 1 := by simp
      rw [h0', mul_one] at hcross; linarith
    have hlin := Real.exp_injective hexp
    linarith

end ConditionalIndependence

/-! ### 5. Graphical Positive-Definite Precision Cones and Markov Equivalence -/

section GraphicalPrecisionCones

variable {V : Type*}

/-- The cone of positive-definite real matrices whose off-diagonal entries vanish on all
non-adjacent vertex pairs of a simple graph `G`. -/
def graphPosDefCone (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {M | M.PosDef ∧ ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → M i j = 0}

/-- Definitional equality for `graphPosDefCone`. -/
lemma graphPosDefCone_def (G : SimpleGraph V) :
    graphPosDefCone G = {M | M.PosDef ∧ ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → M i j = 0} := rfl

/-- Membership characterization for `graphPosDefCone G`. -/
@[simp, grind =]
lemma mem_graphPosDefCone {G : SimpleGraph V} {M : Matrix V V ℝ} :
    M ∈ graphPosDefCone G ↔ M.PosDef ∧ ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → M i j = 0 := Iff.rfl

/-- The graphical positive-definite precision cone inside the real symmetric matrix submodule
`selfAdjoint.submodule ℝ (Matrix V V ℝ)`. -/
def symmGraphPosDefCone (G : SimpleGraph V) : Set (selfAdjoint.submodule ℝ (Matrix V V ℝ)) :=
  {M | (M : Matrix V V ℝ) ∈ graphPosDefCone G}

/-- Definitional equality for `symmGraphPosDefCone`. -/
lemma symmGraphPosDefCone_def (G : SimpleGraph V) :
    symmGraphPosDefCone G =
      {M : selfAdjoint.submodule ℝ (Matrix V V ℝ) | (M : Matrix V V ℝ) ∈ graphPosDefCone G} := rfl

/-- Membership characterization for `symmGraphPosDefCone G`. -/
@[simp, grind =]
lemma mem_symmGraphPosDefCone {G : SimpleGraph V}
    {M : selfAdjoint.submodule ℝ (Matrix V V ℝ)} :
    M ∈ symmGraphPosDefCone G ↔
      (M : Matrix V V ℝ).PosDef ∧
        ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → (M : Matrix V V ℝ) i j = 0 := Iff.rfl

/-- Spanning-supergraph monotonicity of `graphPosDefCone`: adding edges relaxes zero constraints. -/
theorem graphPosDefCone_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    graphPosDefCone G₁ ⊆ graphPosDefCone G₂ := fun _ ⟨hpd, hzero⟩ ↦
  ⟨hpd, fun _ _ hne hnadj ↦ hzero hne fun hadj ↦ hnadj (hle hadj)⟩

/-- Spanning-supergraph monotonicity of `symmGraphPosDefCone`. -/
theorem symmGraphPosDefCone_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    symmGraphPosDefCone G₁ ⊆ symmGraphPosDefCone G₂ := fun _ hM ↦
  graphPosDefCone_mono hle hM

/-- Over the complete graph `⊤`, `graphPosDefCone ⊤` is the full positive-definite cone. -/
@[simp]
theorem graphPosDefCone_top : graphPosDefCone (⊤ : SimpleGraph V) = {M | M.PosDef} := by
  ext M
  simp only [mem_graphPosDefCone, Set.mem_ofPred_eq, SimpleGraph.top_adj, not_not,
    and_iff_left_iff_imp]
  exact fun _ _ _ hne heq ↦ (hne heq).elim

/-- The identity matrix belongs to `graphPosDefCone G` for every simple graph `G`. -/
theorem one_mem_graphPosDefCone [DecidableEq V] (G : SimpleGraph V) :
    (1 : Matrix V V ℝ) ∈ graphPosDefCone G :=
  ⟨Matrix.PosDef.one, fun _ _ hne _ ↦ Matrix.one_apply_ne hne⟩

/-- `graphPosDefCone G` is closed under positive scalar multiplication. -/
theorem smul_mem_graphPosDefCone {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ graphPosDefCone G) {c : ℝ} (hc : 0 < c) : c • M ∈ graphPosDefCone G :=
  ⟨hM.1.smul hc, fun i j hne hnadj ↦ by simp [hM.2 hne hnadj]⟩

/-- `graphPosDefCone G` is closed under matrix addition. -/
theorem add_mem_graphPosDefCone {G : SimpleGraph V} {M N : Matrix V V ℝ}
    (hM : M ∈ graphPosDefCone G) (hN : N ∈ graphPosDefCone G) :
    M + N ∈ graphPosDefCone G :=
  ⟨hM.1.add hN.1, fun i j hne hnadj ↦ by simp [hM.2 hne hnadj, hN.2 hne hnadj]⟩

/-- The graphical precision cone `graphPosDefCone G` is convex over `ℝ`. -/
theorem convex_graphPosDefCone (G : SimpleGraph V) : Convex ℝ (graphPosDefCone G) := by
  rw [convex_iff_forall_pos]
  exact fun _ hA _ hB _ _ ha hb _ ↦
    add_mem_graphPosDefCone (smul_mem_graphPosDefCone hA ha) (smul_mem_graphPosDefCone hB hb)

/-- The symmetric graphical precision cone `symmGraphPosDefCone G` is convex over `ℝ`. -/
theorem convex_symmGraphPosDefCone (G : SimpleGraph V) : Convex ℝ (symmGraphPosDefCone G) := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb _
  exact ⟨(hA.1.smul ha).add (hB.1.smul hb), fun i j hne hnadj ↦ by
    change a * (A : Matrix V V ℝ) i j + b * (B : Matrix V V ℝ) i j = 0
    simp [hA.2 hne hnadj, hB.2 hne hnadj]⟩

/-- On a finite vertex set `V`, `graphPosDefCone G` is a Borel measurable subset of
`Matrix V V ℝ`. -/
theorem measurableSet_graphPosDefCone [Finite V] (G : SimpleGraph V) :
    MeasurableSet (graphPosDefCone G) := by
  have heq : graphPosDefCone G = {M : Matrix V V ℝ | M.PosDef} ∩
      ⋂ (p : {p : V × V // p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2}),
        {M : Matrix V V ℝ | M p.val.1 p.val.2 = 0} := by
    ext M
    simp only [mem_graphPosDefCone, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Subtype.forall, Prod.forall]
    exact ⟨fun ⟨hpd, hz⟩ ↦ ⟨hpd, fun i j h ↦ hz h.1 h.2⟩,
      fun ⟨hpd, hz⟩ ↦ ⟨hpd, fun i j hne hnadj ↦ hz i j ⟨hne, hnadj⟩⟩⟩
  rw [heq]
  refine TauCeti.measurableSet_setOfPred_posDef.inter (MeasurableSet.iInter fun p ↦ ?_)
  exact (isClosed_eq ((continuous_apply p.val.2).comp (continuous_apply p.val.1))
    continuous_const).measurableSet

/-- **Pairwise Markov equivalence for Gaussian graphical models (block form)**: a nondegenerate
multivariate Gaussian law `multivariateGaussian m S` (`S.PosDef`) satisfies `IsPairwiseMarkov G`
for its coordinate `blockCondIndep` relation if and only if its precision matrix `S⁻¹` belongs to
`graphPosDefCone G`. -/
theorem isPairwiseMarkov_multivariateGaussian_iff_inv_mem_graphPosDefCone
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) :
    IsPairwiseMarkov G
      (blockCondIndep (fun v (x : EuclideanSpace ℝ V) ↦ x v) (multivariateGaussian m S)) ↔
      S⁻¹ ∈ graphPosDefCone G := by
  rw [isPairwiseMarkov_iff, mem_graphPosDefCone]
  refine ⟨fun h ↦ ⟨hS.inv, fun i j hne hnadj ↦
      (blockCondIndep_multivariateGaussian_pair_iff_prec_eq_zero m hS hne).mp (h hne hnadj)⟩,
    fun ⟨_, hz⟩ i j hne hnadj ↦
      (blockCondIndep_multivariateGaussian_pair_iff_prec_eq_zero m hS hne).mpr (hz hne hnadj)⟩

/-- **Pairwise Markov equivalence for Gaussian graphical models (`CondIndepFun` form)**: for
`S.PosDef`, every pair of distinct non-adjacent vertices `i, j` in `G` has `x i` and `x j`
conditionally independent given `restCoords i j x` under `multivariateGaussian m S` if and only if
`S⁻¹ ∈ graphPosDefCone G`. -/
theorem condIndepFun_pairwiseMarkov_multivariateGaussian_iff
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : EuclideanSpace ℝ V)
    {S : Matrix V V ℝ} (hS : S.PosDef) :
    (∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j →
      CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
        (measurable_restCoords i j).comap_le
        (fun x : EuclideanSpace ℝ V ↦ x i) (fun x : EuclideanSpace ℝ V ↦ x j)
        (multivariateGaussian m S)) ↔ S⁻¹ ∈ graphPosDefCone G := by
  rw [mem_graphPosDefCone]
  refine ⟨fun h ↦ ⟨hS.inv, fun i j hne hnadj ↦
      (condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hne).mp (h hne hnadj)⟩,
    fun ⟨_, hz⟩ i j hne hnadj ↦
      (condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hne).mpr (hz hne hnadj)⟩

end GraphicalPrecisionCones

/-! ### 6. Three-Vertex Path Graph Separation and Non-Vacuity Witnesses -/

section PathThreeWitnesses

/-- The three-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
def pathThreeGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}

/-- Definitional equality for `pathThreeGraph`. -/
lemma pathThreeGraph_def :
    pathThreeGraph = SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)} := rfl

/-- Adjacency characterization of `pathThreeGraph`. -/
@[simp, grind =]
lemma pathThreeGraph_adj {u v : Fin 3} :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rw [pathThreeGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff, Sym2.eq_iff]
  fin_cases u <;> fin_cases v <;> simp

/-- `pathThreeGraph` is a nontrivial simple graph on `Fin 3`: it is neither `⊥` nor `⊤`. -/
lemma pathThreeGraph_ne_bot_and_ne_top :
    pathThreeGraph ≠ ⊥ ∧ pathThreeGraph ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadj : pathThreeGraph.Adj 0 1 := by simp
    rw [h] at hadj; exact hadj
  · have hnadj : ¬ pathThreeGraph.Adj 0 2 := by simp
    rw [h] at hnadj; exact hnadj (by decide)

/-- The tridiagonal precision matrix `[[2, 1, 0], [1, 2, 1], [0, 1, 2]]` on `Fin 3`. -/
def pathThreePrecision : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
    else 0

/-- Definitional equality for `pathThreePrecision`. -/
lemma pathThreePrecision_def :
    pathThreePrecision = Matrix.of fun i j ↦
      if i = j then 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else 0 := rfl

/-- Entry evaluation of `pathThreePrecision`. -/
@[simp, grind =]
lemma pathThreePrecision_apply (i j : Fin 3) :
    pathThreePrecision i j =
      if i = j then 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else 0 := rfl

/-- Explicit inverse `[[3, -2, 1], [-2, 4, -2], [1, -2, 3]] / 4` of `pathThreePrecision`. -/
private def pathThreeCovExplicit : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 3 / 4
    else if i = 1 ∧ j = 1 then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 4
    else -(1 / 2)

/-- `pathThreePrecision` is positive definite: its quadratic form equals
`x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2`. -/
theorem posDef_pathThreePrecision : pathThreePrecision.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ pathThreePrecision *ᵥ x =
      x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
      pathThreePrecision_apply]
    norm_num; ring
  rw [hquad]
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ hx ?_
  have h0' : x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 = 0 := h0.symm
  have hsq0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have hsq01 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
  have hsq12 : 0 ≤ (x 1 + x 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have hx0 : x 0 = 0 := by nlinarith
  have hx2 : x 2 = 0 := by nlinarith
  have hx1 : x 1 = 0 := by nlinarith
  funext i; fin_cases i <;> simp [hx0, hx1, hx2]

private lemma pathThreePrecision_inv_inv : (pathThreePrecision⁻¹)⁻¹ = pathThreePrecision :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp posDef_pathThreePrecision.isUnit)

private lemma pathThreePrecision_inv_eq : pathThreePrecision⁻¹ = pathThreeCovExplicit := by
  have hmul : pathThreePrecision * pathThreeCovExplicit = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, pathThreeCovExplicit] <;> norm_num
  have hleft : pathThreePrecision⁻¹ * pathThreePrecision = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp posDef_pathThreePrecision.isUnit)
  calc pathThreePrecision⁻¹ = pathThreePrecision⁻¹ * (pathThreePrecision * pathThreeCovExplicit) :=
        by rw [hmul, Matrix.mul_one]
    _ = pathThreeCovExplicit := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

/-- The `(0, 2)` entry of the covariance matrix `pathThreePrecision⁻¹` is `1 / 4`. -/
lemma pathThreePrecision_inv_zero_two : pathThreePrecision⁻¹ 0 2 = 1 / 4 := by
  rw [pathThreePrecision_inv_eq]; simp [pathThreeCovExplicit]

/-- `pathThreePrecision` lies in the graphical precision cone `graphPosDefCone pathThreeGraph`. -/
theorem pathThreePrecision_mem_graphPosDefCone :
    pathThreePrecision ∈ graphPosDefCone pathThreeGraph := by
  refine ⟨posDef_pathThreePrecision, fun i j hne hnadj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- `pathThreePrecision⁻¹` is positive definite yet does not lie in
`graphPosDefCone pathThreeGraph`, because its `(0, 2)` entry equals `1 / 4 ≠ 0`. -/
theorem not_mem_graphPosDefCone_pathThreeCov :
    pathThreePrecision⁻¹ ∉ graphPosDefCone pathThreeGraph := by
  intro hmem
  have h0 := hmem.2 (i := (0 : Fin 3)) (j := 2) (by decide) (by simp)
  rw [pathThreePrecision_inv_zero_two] at h0; norm_num at h0

/-- In the three-vertex Gaussian chain with precision `pathThreePrecision`, endpoints `0` and `2`
are conditionally independent given `{1}`. -/
theorem condIndepFun_pathThree_zero_two :
    CondIndepFun (MeasurableSpace.comap (restCoords (0 : Fin 3) 2) inferInstance)
      (measurable_restCoords (0 : Fin 3) 2).comap_le
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2)
      (multivariateGaussian 0 pathThreePrecision⁻¹) := by
  rw [condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero 0 posDef_pathThreePrecision.inv
    (by decide), pathThreePrecision_inv_inv]
  simp

/-- In the three-vertex Gaussian chain with precision `pathThreePrecision`, endpoints `0` and `2`
are **not** marginally independent, because `(pathThreePrecision⁻¹) 0 2 = 1 / 4 ≠ 0`. -/
theorem not_indepFun_pathThree_zero_two :
    ¬ IndepFun (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2)
      (multivariateGaussian 0 pathThreePrecision⁻¹) := by
  rw [indepFun_eval_multivariateGaussian_iff_cov_eq_zero 0
    posDef_pathThreePrecision.inv.posSemidef, pathThreePrecision_inv_zero_two]
  norm_num

/-- The centered Gaussian law with covariance `pathThreePrecision⁻¹` satisfies the pairwise Markov
property with respect to `pathThreeGraph`. -/
theorem isPairwiseMarkov_pathThree :
    IsPairwiseMarkov pathThreeGraph
      (blockCondIndep (fun v (x : EuclideanSpace ℝ (Fin 3)) ↦ x v)
        (multivariateGaussian 0 pathThreePrecision⁻¹)) := by
  rw [isPairwiseMarkov_multivariateGaussian_iff_inv_mem_graphPosDefCone _ _
    posDef_pathThreePrecision.inv, pathThreePrecision_inv_inv]
  exact pathThreePrecision_mem_graphPosDefCone

/-- The centered Gaussian law with covariance `pathThreePrecision⁻¹` does **not** satisfy the
pairwise Markov property with respect to the empty graph `⊥`. -/
theorem not_isPairwiseMarkov_pathThree_bot :
    ¬ IsPairwiseMarkov (⊥ : SimpleGraph (Fin 3))
      (blockCondIndep (fun v (x : EuclideanSpace ℝ (Fin 3)) ↦ x v)
        (multivariateGaussian 0 pathThreePrecision⁻¹)) := by
  rw [isPairwiseMarkov_multivariateGaussian_iff_inv_mem_graphPosDefCone _ _
    posDef_pathThreePrecision.inv, pathThreePrecision_inv_inv]
  intro hmem
  have h01 := hmem.2 (i := (0 : Fin 3)) (j := 1) (by decide) (by simp)
  simp at h01

/-- Non-vacuity and separation witnesses on `Fin 3` and the path graph `0 - 1 - 2`, witnessing
positive/negative membership in `graphPosDefCone`, genuine `CondIndepFun` holding while marginal
`IndepFun` fails, and positive/negative `IsPairwiseMarkov` witnesses. -/
theorem exists_nontrivial_gaussianGraphicalModel_witnesses :
    ∃ (G : SimpleGraph (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ S.PosDef ∧ S⁻¹ ∈ graphPosDefCone G ∧ S ∉ graphPosDefCone G ∧
        CondIndepFun (MeasurableSpace.comap (restCoords (0 : Fin 3) 2) inferInstance)
          (measurable_restCoords (0 : Fin 3) 2).comap_le
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2)
          (multivariateGaussian 0 S) ∧
        ¬ IndepFun (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) (multivariateGaussian 0 S) ∧
        IsPairwiseMarkov G
          (blockCondIndep (fun v (x : EuclideanSpace ℝ (Fin 3)) ↦ x v)
            (multivariateGaussian 0 S)) ∧
        ¬ IsPairwiseMarkov (⊥ : SimpleGraph (Fin 3))
          (blockCondIndep (fun v (x : EuclideanSpace ℝ (Fin 3)) ↦ x v)
            (multivariateGaussian 0 S)) :=
  ⟨pathThreeGraph, pathThreePrecision⁻¹, pathThreeGraph_ne_bot_and_ne_top.1,
    pathThreeGraph_ne_bot_and_ne_top.2, posDef_pathThreePrecision.inv,
    pathThreePrecision_inv_inv.symm ▸ pathThreePrecision_mem_graphPosDefCone,
    not_mem_graphPosDefCone_pathThreeCov, condIndepFun_pathThree_zero_two,
    not_indepFun_pathThree_zero_two, isPairwiseMarkov_pathThree,
    not_isPairwiseMarkov_pathThree_bot⟩

end PathThreeWitnesses

end ProbabilityTheory
