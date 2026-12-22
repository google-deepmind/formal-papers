module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Probability.Moments.MultivariateHaviland

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Polynomial Matrix Inequalities, PMI Localizing Matrices, and Moment Localization

This module develops polynomial matrix inequality (PMI) constraints, their directional
scalarizations, PMI localizing matrices, bounded-degree quadratic modules, Putinar uniform
monomial bounds, finite rational scalarization, and the Putinar–Haviland moment-measure support
theorem on intersections with PMI loci:

1. **PMI loci, scalarizations, and localizing matrices**: `pmiSet Q` for
   `Q : Matrix τ τ (MvPolynomial σ ℝ)`, directional scalarization `pmiScalarPoly Q w`, block
   localizing matrix `pmiLocalizingMatrix d Q L`, closedness and compactness (`isClosed_pmiSet`,
   `isCompact_basicClosedSet_inter_pmiSet`), and positive semidefiniteness inheritance
   (`posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix`,
   `posSemidef_pmiLocalizingMatrix_eval`).
2. **Bounded-degree quadratic modules**: `IsBoundedDegreeQM d G p`, degree monotonicity,
   equivalence with `AddSubmonoid.quadraticModuleClosure G`, and truncated moment nonnegativity.
3. **Putinar uniform bounds and rational scalarization**: uniform moment bounds from an
   Archimedean quadratic module (`exists_bound_monomial_of_isArchimedeanQuadraticModule`),
   finite rational scalarization of strict PMI positivity
   (`exists_finite_rational_scalarize_pos_of_pmi`), and uniform degree bounds on truncated PMI
   relaxations (`exists_degree_bound_mul_map_one_le_of_pmi`).
4. **Putinar–Haviland PMI moment-measure support theorem**: any moment functional nonnegative on
   sums of squares, `G`-multiples, and scalarizations `pmiScalarPoly Q w` admits a representing
   Radon measure supported on `basicClosedSet G ∩ pmiSet Q`
   (`exists_isMvMomentMeasure_inter_pmiSet`), proved via Putinar's Positivstellensatz,
   Riesz–Haviland, Stone–Weierstrass uniform approximation, dominated convergence, and countable
   rational union.
5. **Nontrivial `Fin 2` witnesses**: positive joint witness and asymmetry sharpness witness.

## Main declarations

- `pmiSet`, `pmiScalarPoly`, `pmiLocalizingMatrix`, `card_pmiLocalizingIndex`,
  `isClosed_pmiSet`, `isCompact_basicClosedSet_inter_pmiSet`, `pmiScalarPoly_halfDegree_le`,
  `posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix`,
  `posSemidef_pmiLocalizingMatrix_eval`.
- `IsBoundedDegreeQM`, `mem_quadraticModuleClosure_iff_exists_isBoundedDegreeQM`,
  `nonneg_of_isBoundedDegreeQM_of_posSemidef_localizingMatrix`.
- `exists_bound_monomial_of_isArchimedeanQuadraticModule`,
  `exists_finite_rational_scalarize_pos_of_pmi`, `exists_degree_bound_mul_map_one_le_of_pmi`.
- `exists_isMvMomentMeasure_inter_pmiSet`,
  `exists_isMvMomentMeasure_inter_pmiSet_of_posSemidef_pmiLocalizingMatrix`.
- `exists_isMvMomentMeasure_inter_pmiSet_fin2_witness`,
  `exists_not_isMvMomentMeasure_asymmetric_pmi_fin2`.

## References

* Mohamed Abdalmoaty, Jared Miller, Mingzhou Yin, Roy S. Smith, *Frequency-Domain Identification
  of Discrete-Time Systems using Sum-of-Rational Optimization*, arXiv:2312.15722 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### PMI feasible sets, scalarization, and localizing matrices -/

section PMIBasic

variable {σ τ : Type*}

/-- The polynomial matrix inequality (PMI) feasible locus
`{x : σ → ℝ | (Q.map (eval x)).PosSemidef}` cut out by `Q : Matrix τ τ (MvPolynomial σ ℝ)`. -/
def pmiSet (Q : Matrix τ τ (MvPolynomial σ ℝ)) : Set (σ → ℝ) :=
  {x | (Q.map (eval x)).PosSemidef}

/-- Definitional formula for `Optimization.SumOfSquares.pmiSet`. -/
theorem pmiSet_def (Q : Matrix τ τ (MvPolynomial σ ℝ)) :
    pmiSet Q = {x | (Q.map (eval x)).PosSemidef} := by rfl

/-- Membership characterization of `Optimization.SumOfSquares.pmiSet`. -/
@[simp, grind =] theorem mem_pmiSet_iff {Q : Matrix τ τ (MvPolynomial σ ℝ)} {x : σ → ℝ} :
    x ∈ pmiSet Q ↔ (Q.map (eval x)).PosSemidef := by rfl

/-- Over `[IsEmpty τ]`, every point satisfies the vacuously `0 × 0` PMI constraint. -/
@[simp] theorem pmiSet_empty [IsEmpty τ] (Q : Matrix τ τ (MvPolynomial σ ℝ)) :
    pmiSet Q = Set.univ := by
  ext x; simp only [mem_pmiSet_iff, Set.mem_univ, iff_true]
  refine ⟨Matrix.ext fun i _ ↦ isEmptyElim i, fun v ↦ ?_⟩
  rw [show v = 0 from Finsupp.ext fun i ↦ isEmptyElim i]; simp

/-- The directional scalarization `wᵀ Q(X) w = ∑ i, ∑ j, C (w i * w j) * Q i j` of
`Q : Matrix τ τ (MvPolynomial σ ℝ)` along `w : τ → ℝ`. -/
noncomputable def pmiScalarPoly [Fintype τ] (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (w : τ → ℝ) : MvPolynomial σ ℝ :=
  ∑ i : τ, ∑ j : τ, C (w i * w j) * Q i j

/-- Definitional formula for `Optimization.SumOfSquares.pmiScalarPoly`. -/
theorem pmiScalarPoly_def [Fintype τ] (Q : Matrix τ τ (MvPolynomial σ ℝ)) (w : τ → ℝ) :
    pmiScalarPoly Q w = ∑ i : τ, ∑ j : τ, C (w i * w j) * Q i j := by rfl

/-- Pointwise evaluation of `pmiScalarPoly Q w` equals the quadratic form `wᵀ Q(x) w`. -/
@[simp, grind =] theorem eval_pmiScalarPoly [Fintype τ]
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (w : τ → ℝ) (x : σ → ℝ) :
    eval x (pmiScalarPoly Q w) = dotProduct w ((Q.map (eval x)).mulVec w) := by
  simp only [pmiScalarPoly_def, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec,
    Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalarizing along the zero vector yields the zero polynomial. -/
@[simp] theorem pmiScalarPoly_zero_right [Fintype τ] (Q : Matrix τ τ (MvPolynomial σ ℝ)) :
    pmiScalarPoly Q 0 = 0 := by simp [pmiScalarPoly_def]

/-- Scaling `w` scales `pmiScalarPoly Q w` quadratically by `c ^ 2`. -/
theorem pmiScalarPoly_smul_right [Fintype τ] (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (c : ℝ) (w : τ → ℝ) :
    pmiScalarPoly Q (c • w) = C (c ^ 2) * pmiScalarPoly Q w := by
  simp only [pmiScalarPoly_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc (C (c ^ 2))]; congr 1; rw [← map_mul]; congr 1; ring

private lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {m : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ m) :
    (∑ i ∈ s, f i).totalDegree ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Total degree of `pmiScalarPoly Q w` is bounded by the maximum entry degree of `Q`. -/
theorem totalDegree_pmiScalarPoly_le [Fintype τ]
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (w : τ → ℝ) :
    (pmiScalarPoly Q w).totalDegree ≤
      Finset.univ.sup fun p : τ × τ ↦ (Q p.1 p.2).totalDegree := by
  rw [pmiScalarPoly_def]
  refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦
    totalDegree_finset_sum_le Finset.univ _ fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact Finset.le_sup (f := fun p : τ × τ ↦ (Q p.1 p.2).totalDegree) (Finset.mem_univ (i, j))

/-- Half-degree ceiling of `pmiScalarPoly Q w` is bounded by the maximum entry half-degree
of `Q`. -/
theorem pmiScalarPoly_halfDegree_le [Fintype τ]
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (w : τ → ℝ) :
    polyHalfDegree (pmiScalarPoly Q w) ≤
      Finset.univ.sup fun p : τ × τ ↦ polyHalfDegree (Q p.1 p.2) := by
  rw [polyHalfDegree_le_iff]
  refine (totalDegree_pmiScalarPoly_le Q w).trans (Finset.sup_le fun p _ ↦ ?_)
  exact polyHalfDegree_le_iff.mp
    (Finset.le_sup (f := fun q : τ × τ ↦ polyHalfDegree (Q q.1 q.2)) (Finset.mem_univ p))

/-- The order-`d` PMI localizing matrix `M_d(Q L)` for `Q : Matrix τ τ (MvPolynomial σ ℝ)` and
`L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`, with `((i, α), (j, β))`-entry
`L (Q i j * monomial (α.1 + β.1) 1)`. -/
noncomputable def pmiLocalizingMatrix (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix (τ × BoundedDegreeIndex σ d) (τ × BoundedDegreeIndex σ d) ℝ :=
  Matrix.of fun p q ↦ L (Q p.1 q.1 * monomial (p.2.val + q.2.val) 1)

/-- Definitional formula for `Optimization.SumOfSquares.pmiLocalizingMatrix`. -/
theorem pmiLocalizingMatrix_def (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    pmiLocalizingMatrix d Q L =
      Matrix.of fun p q ↦ L (Q p.1 q.1 * monomial (p.2.val + q.2.val) 1) := by rfl

/-- Entry formula for `Optimization.SumOfSquares.pmiLocalizingMatrix`. -/
@[simp, grind =] lemma pmiLocalizingMatrix_apply (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (p q : τ × BoundedDegreeIndex σ d) :
    pmiLocalizingMatrix d Q L p q = L (Q p.1 q.1 * monomial (p.2.val + q.2.val) 1) := by rfl

/-- The PMI localizing matrix of the zero functional is `0`. -/
@[simp] theorem pmiLocalizingMatrix_zero_map (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ)) :
    pmiLocalizingMatrix d Q (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by ext p q; simp

/-- The PMI localizing matrix of the zero matrix polynomial is `0`. -/
@[simp] theorem pmiLocalizingMatrix_zero_mat (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    pmiLocalizingMatrix d (0 : Matrix τ τ (MvPolynomial σ ℝ)) L = 0 := by ext p q; simp

/-- `Optimization.SumOfSquares.pmiLocalizingMatrix` is additive in `L`. -/
theorem pmiLocalizingMatrix_add_map (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    pmiLocalizingMatrix d Q (L₁ + L₂) =
      pmiLocalizingMatrix d Q L₁ + pmiLocalizingMatrix d Q L₂ := by ext p q; simp

/-- `Optimization.SumOfSquares.pmiLocalizingMatrix` is homogeneous in `L`. -/
theorem pmiLocalizingMatrix_smul_map (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (c : ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    pmiLocalizingMatrix d Q (c • L) = c • pmiLocalizingMatrix d Q L := by ext p q; simp

/-- When `Q` is symmetric (`Qᵀ = Q`), `pmiLocalizingMatrix d Q L` is symmetric. -/
theorem pmiLocalizingMatrix_isSymm (d : ℕ) {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    (hQ : Qᵀ = Q) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : (pmiLocalizingMatrix d Q L).IsSymm := by
  ext p q
  have hQij : Q q.1 p.1 = Q p.1 q.1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hQ p.1) q.1
  simp only [Matrix.transpose_apply, pmiLocalizingMatrix_apply, hQij, add_comm q.2.val p.2.val]

/-- When `Q` is symmetric (`Qᵀ = Q`), `pmiLocalizingMatrix d Q L` is Hermitian. -/
theorem pmiLocalizingMatrix_isHermitian (d : ℕ) {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    (hQ : Qᵀ = Q) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : (pmiLocalizingMatrix d Q L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (pmiLocalizingMatrix_isSymm d hQ L)

/-- Dimension of the block index type `τ × BoundedDegreeIndex σ d` of `pmiLocalizingMatrix`. -/
theorem card_pmiLocalizingIndex (σ τ : Type*) [Fintype σ] [Fintype τ] (d : ℕ) :
    Fintype.card (τ × BoundedDegreeIndex σ d) =
      Fintype.card τ * (d + Fintype.card σ).choose (Fintype.card σ) := by
  rw [Fintype.card_prod, card_boundedDegreeIndex]

end PMIBasic

section PMITopologyAndScalarization

/-- For a finite matrix dimension `[Finite τ]`, every PMI feasible locus `pmiSet Q` is
topologically closed in `σ → ℝ`. -/
theorem isClosed_pmiSet {σ τ : Type*} [Finite τ] (Q : Matrix τ τ (MvPolynomial σ ℝ)) :
    IsClosed (pmiSet Q) := by
  cases nonempty_fintype τ
  have heq : pmiSet Q =
      (⋂ i : τ, ⋂ j : τ, {x : σ → ℝ | eval x (Q j i) = eval x (Q i j)}) ∩
        (⋂ v : τ → ℝ, {x : σ → ℝ | 0 ≤ eval x (pmiScalarPoly Q v)}) := by
    ext x
    simp only [mem_pmiSet_iff, Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, eval_pmiScalarPoly, star_trivial]
    refine and_congr ?_ Iff.rfl
    rw [Matrix.isHermitian_iff_isSymm]
    exact ⟨fun h i j ↦ by simpa [Matrix.transpose_apply] using congrFun (congrFun h i) j,
      fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.transpose_apply] using h i j⟩
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (Q j i).continuous_eval (Q i j).continuous_eval).inter
    (isClosed_iInter fun v ↦ isClosed_le continuous_const (pmiScalarPoly Q v).continuous_eval)

/-- Intersecting a compact basic closed semialgebraic set with a PMI feasible locus preserves
compactness. -/
theorem isCompact_basicClosedSet_inter_pmiSet {σ τ : Type*} [Finite τ]
    {G : Set (MvPolynomial σ ℝ)} (hK : IsCompact (basicClosedSet G))
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) : IsCompact (basicClosedSet G ∩ pmiSet Q) :=
  hK.inter_right (isClosed_pmiSet Q)

/-- Quadratic form identity relating `pmiLocalizingMatrix d Q L` evaluated on the Kronecker
vector `w ⊗ c` to the scalarized localizing matrix `localizingMatrix d (pmiScalarPoly Q w) L`
evaluated on `c`. -/
theorem dotProduct_pmiLocalizingMatrix_mulVec {σ τ : Type*} [Fintype σ] [Fintype τ]
    (d : ℕ) (Q : Matrix τ τ (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w : τ → ℝ) (c : BoundedDegreeIndex σ d → ℝ) :
    dotProduct (fun p : τ × BoundedDegreeIndex σ d ↦ w p.1 * c p.2)
      ((pmiLocalizingMatrix d Q L).mulVec
        (fun p : τ × BoundedDegreeIndex σ d ↦ w p.1 * c p.2)) =
    dotProduct c ((localizingMatrix d (pmiScalarPoly Q w) L).mulVec c) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  calc ∑ i : τ, ∑ j : τ, ∑ β : BoundedDegreeIndex σ d,
        w i * c α * (pmiLocalizingMatrix d Q L (i, α) (j, β) * (w j * c β))
      = ∑ i : τ, ∑ j : τ, ∑ β : BoundedDegreeIndex σ d,
          c α * ((w i * w j) * L (Q i j * monomial (α.val + β.val) 1) * c β) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun β _ ↦ by rw [pmiLocalizingMatrix_apply]; ring
    _ = ∑ i : τ, ∑ β : BoundedDegreeIndex σ d, ∑ j : τ,
          c α * ((w i * w j) * L (Q i j * monomial (α.val + β.val) 1) * c β) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ β : BoundedDegreeIndex σ d, ∑ i : τ, ∑ j : τ,
          c α * ((w i * w j) * L (Q i j * monomial (α.val + β.val) 1) * c β) := Finset.sum_comm
    _ = ∑ β : BoundedDegreeIndex σ d,
          c α * (localizingMatrix d (pmiScalarPoly Q w) L α β * c β) := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [localizingMatrix_apply, pmiScalarPoly_def, Finset.sum_mul, map_sum, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul]

/-- Positive semidefiniteness of `pmiLocalizingMatrix d Q L` implies positive semidefiniteness of
every scalarized localizing matrix `localizingMatrix d (pmiScalarPoly Q w) L`. -/
theorem posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix
    {σ τ : Type*} [Finite σ] [Fintype τ] {d : ℕ}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hQ : (pmiLocalizingMatrix d Q L).PosSemidef) (w : τ → ℝ) :
    (localizingMatrix d (pmiScalarPoly Q w) L).PosSemidef := by
  cases nonempty_fintype σ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (localizingMatrix_isHermitian _ _ _)
    fun c ↦ ?_
  rw [star_trivial, ← dotProduct_pmiLocalizingMatrix_mulVec]
  simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (fun p ↦ w p.1 * c p.2)

/-- At any feasible point `x ∈ pmiSet Q`, the point-evaluation PMI localizing matrix
`pmiLocalizingMatrix d Q (aeval x).toLinearMap` is positive semidefinite. -/
theorem posSemidef_pmiLocalizingMatrix_eval {σ τ : Type*} [Finite σ] [Finite τ] (d : ℕ)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {x : σ → ℝ} (hx : x ∈ pmiSet Q) :
    (pmiLocalizingMatrix d Q (aeval x).toLinearMap).PosSemidef := by
  cases nonempty_fintype σ; cases nonempty_fintype τ
  have hsymm : (pmiLocalizingMatrix d Q (aeval x).toLinearMap).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext p q
    have hji : eval x (Q q.1 p.1) = eval x (Q p.1 q.1) := by
      simpa [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply] using
        congrFun (congrFun hx.isHermitian p.1) q.1
    simp only [Matrix.transpose_apply, pmiLocalizingMatrix_apply, AlgHom.toLinearMap_apply,
      aeval_eq_eval, map_mul, hji, add_comm q.2.val p.2.val]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  let u : τ → ℝ := fun i ↦ ∑ α : BoundedDegreeIndex σ d, v (i, α) * monomialVec d x α
  have hid :
      star v ⬝ᵥ ((pmiLocalizingMatrix d Q (aeval x).toLinearMap) *ᵥ v) =
        star u ⬝ᵥ ((Q.map (eval x)) *ᵥ u) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]; dsimp only [u]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [pmiLocalizingMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, map_mul,
      Matrix.map_apply, ← monomialVec_mul_monomialVec x α β]
    ring
  rw [hid]
  exact hx.dotProduct_mulVec_nonneg u

end PMITopologyAndScalarization

/-! ### Bounded-degree quadratic modules -/

section BoundedDegreeQM

variable {σ : Type*}

/-- A polynomial `p : MvPolynomial σ ℝ` belongs to the degree-`d` truncated quadratic module
generated by `G : Set (MvPolynomial σ ℝ)` if `p = s₀ + ∑ j : Fin k, g j * s j` with
`IsBoundedDegreeSOS d s₀`, `g j ∈ G`, `polyHalfDegree (g j) ≤ d`, and
`IsBoundedDegreeSOS (d - polyHalfDegree (g j)) (s j)`. -/
def IsBoundedDegreeQM (d : ℕ) (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (k : ℕ) (g s : Fin k → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS d s₀ ∧
    (∀ j, g j ∈ G ∧ polyHalfDegree (g j) ≤ d ∧
      IsBoundedDegreeSOS (d - polyHalfDegree (g j)) (s j)) ∧
    p = s₀ + ∑ j, g j * s j

/-- Definitional formula for `Optimization.SumOfSquares.IsBoundedDegreeQM`. -/
theorem isBoundedDegreeQM_def (d : ℕ) (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) :
    IsBoundedDegreeQM d G p =
      (∃ (s₀ : MvPolynomial σ ℝ) (k : ℕ) (g s : Fin k → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS d s₀ ∧
        (∀ j, g j ∈ G ∧ polyHalfDegree (g j) ≤ d ∧
          IsBoundedDegreeSOS (d - polyHalfDegree (g j)) (s j)) ∧
        p = s₀ + ∑ j, g j * s j) := by rfl

/-- Characterization of `Optimization.SumOfSquares.IsBoundedDegreeQM`. -/
@[simp, grind =] theorem isBoundedDegreeQM_iff {d : ℕ} {G : Set (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeQM d G p ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (k : ℕ) (g s : Fin k → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS d s₀ ∧
        (∀ j, g j ∈ G ∧ polyHalfDegree (g j) ≤ d ∧
          IsBoundedDegreeSOS (d - polyHalfDegree (g j)) (s j)) ∧
        p = s₀ + ∑ j, g j * s j := by rfl

/-- Zero belongs to `IsBoundedDegreeQM d G` for every degree `d` and generator set `G`. -/
theorem isBoundedDegreeQM_zero (d : ℕ) (G : Set (MvPolynomial σ ℝ)) :
    IsBoundedDegreeQM d G 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, isBoundedDegreeSOS_zero d, fun j ↦ j.elim0, by simp⟩

/-- Monotonicity of `IsBoundedDegreeQM` in the degree parameter `d`. -/
theorem IsBoundedDegreeQM.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {G : Set (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} (hp : IsBoundedDegreeQM d₁ G p) : IsBoundedDegreeQM d₂ G p := by
  obtain ⟨s₀, k, g, s, hs₀, hgs, rfl⟩ := hp
  exact ⟨s₀, k, g, s, hs₀.mono hd, fun j ↦
    ⟨(hgs j).1, (hgs j).2.1.trans hd, (hgs j).2.2.mono (Nat.sub_le_sub_right hd _)⟩, rfl⟩

/-- `IsBoundedDegreeQM d G` is closed under addition. -/
theorem IsBoundedDegreeQM.add {d : ℕ} {G : Set (MvPolynomial σ ℝ)} {p q : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeQM d G p) (hq : IsBoundedDegreeQM d G q) :
    IsBoundedDegreeQM d G (p + q) := by
  obtain ⟨s₀₁, k₁, g₁, s₁, hs₀₁, hgs₁, rfl⟩ := hp
  obtain ⟨s₀₂, k₂, g₂, s₂, hs₀₂, hgs₂, rfl⟩ := hq
  refine ⟨s₀₁ + s₀₂, k₁ + k₂, Fin.addCases g₁ g₂, Fin.addCases s₁ s₂, hs₀₁.add hs₀₂,
    Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hgs₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hgs₂ i), ?_⟩
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin k₁, Fin.addCases g₁ g₂ (Fin.castAdd k₂ i) *
      Fin.addCases s₁ s₂ (Fin.castAdd k₂ i) = ∑ i : Fin k₁, g₁ i * s₁ i :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have h2 : ∑ i : Fin k₂, Fin.addCases g₁ g₂ (Fin.natAdd k₁ i) *
      Fin.addCases s₁ s₂ (Fin.natAdd k₁ i) = ∑ i : Fin k₂, g₂ i * s₂ i :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [h1, h2]; ring

/-- Every polynomial in `IsBoundedDegreeQM d G` has total degree at most `2 * d`. -/
theorem IsBoundedDegreeQM.totalDegree_le {d : ℕ} {G : Set (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} (hp : IsBoundedDegreeQM d G p) : p.totalDegree ≤ 2 * d := by
  obtain ⟨s₀, k, g, s, hs₀, hgs, rfl⟩ := hp
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hs₀.totalDegree_le ?_)
  refine totalDegree_finset_sum_le Finset.univ _ fun j _ ↦ ?_
  have hdg := totalDegree_le_two_mul_polyHalfDegree (g j)
  have hds := (hgs j).2.2.totalDegree_le
  have hle := (hgs j).2.1
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- Every polynomial in `IsBoundedDegreeQM d G` belongs to
`AddSubmonoid.quadraticModuleClosure G`. -/
theorem IsBoundedDegreeQM.mem_quadraticModuleClosure {d : ℕ} {G : Set (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} (hp : IsBoundedDegreeQM d G p) :
    p ∈ AddSubmonoid.quadraticModuleClosure G := by
  obtain ⟨s₀, k, g, s, hs₀, hgs, rfl⟩ := hp
  set M := AddSubmonoid.quadraticModuleClosure G
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  refine M.add_mem (hM.mem_of_isSumSq hs₀.isSumSq) (sum_mem fun j _ ↦ ?_)
  rw [mul_comm]
  exact hM.isSumSq_mul_mem (hgs j).2.2.isSumSq
    (AddSubmonoid.subset_quadraticModuleClosure G (hgs j).1)

/-- Exact characterization of `AddSubmonoid.quadraticModuleClosure G` as the union of the
degree-truncated cones `IsBoundedDegreeQM d G`. -/
theorem mem_quadraticModuleClosure_iff_exists_isBoundedDegreeQM
    {G : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ} :
    p ∈ AddSubmonoid.quadraticModuleClosure G ↔ ∃ d : ℕ, IsBoundedDegreeQM d G p := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, hp⟩ ↦ hp.mem_quadraticModuleClosure⟩
  induction hp using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
    · exact ⟨a.totalDegree, a ^ 2, 0, Fin.elim0, Fin.elim0,
        isBoundedDegreeSOS_sq le_rfl, fun j ↦ j.elim0, by simp⟩
    · refine ⟨polyHalfDegree g + a.totalDegree, 0, 1, fun _ ↦ g, fun _ ↦ a ^ 2,
        isBoundedDegreeSOS_zero _, fun _ ↦ ⟨hg, Nat.le_add_right _ _, ?_⟩, by simp [mul_comm]⟩
      dsimp only; exact isBoundedDegreeSOS_sq (by omega)
  | zero => exact ⟨0, isBoundedDegreeQM_zero 0 G⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d₁, hx⟩ := ihx; obtain ⟨d₂, hy⟩ := ihy
    exact ⟨max d₁ d₂, (hx.mono (le_max_left _ _)).add (hy.mono (le_max_right _ _))⟩

/-- Truncated moment nonnegativity: if `(momentMatrix d L).PosSemidef` and every `g ∈ G` with
`polyHalfDegree g ≤ d` has `(localizingMatrix (d - polyHalfDegree g) g L).PosSemidef`, then
`0 ≤ L p` for all `p` satisfying `IsBoundedDegreeQM d G p`. -/
theorem nonneg_of_isBoundedDegreeQM_of_posSemidef_localizingMatrix [Finite σ]
    {d : ℕ} {G : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hp : IsBoundedDegreeQM d G p) (hmom : (momentMatrix d L).PosSemidef)
    (hloc : ∀ g ∈ G, polyHalfDegree g ≤ d →
      (localizingMatrix (d - polyHalfDegree g) g L).PosSemidef) : 0 ≤ L p := by
  obtain ⟨s₀, k, g, s, hs₀, hgs, rfl⟩ := hp
  rw [map_add, map_sum]
  exact add_nonneg (posSemidef_momentMatrix_iff.mp hmom s₀ hs₀) (Finset.sum_nonneg fun j _ ↦
    posSemidef_localizingMatrix_iff.mp (hloc (g j) (hgs j).1 (hgs j).2.1) (s j) (hgs j).2.2)

end BoundedDegreeQM

/-! ### Putinar uniform bounds and finite rational scalarization -/

section PutinarUniformAndRationalScalarize

/-- Uniform linear-functional bound for any polynomial `f` from an Archimedean quadratic module
`M(G)`: there exist `D : ℕ` and `C ≥ 0` such that `|L f| ≤ C * L 1` for every order `d ≥ D` and
every functional `L` with PSD moment matrix and PSD `G`-localizing matrices. -/
theorem exists_bound_of_isArchimedeanQuadraticModule {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    (f : MvPolynomial σ ℝ) :
    ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ d ≥ D, ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      (momentMatrix d L).PosSemidef →
      (∀ g ∈ G, polyHalfDegree g ≤ d →
        (localizingMatrix (d - polyHalfDegree g) g L).PosSemidef) →
      |L f| ≤ C * L 1 := by
  obtain ⟨k₁, hk₁⟩ := hArch.2 f; obtain ⟨k₂, hk₂⟩ := hArch.2 (-f)
  obtain ⟨D₁, hD₁⟩ := mem_quadraticModuleClosure_iff_exists_isBoundedDegreeQM.mp hk₁
  obtain ⟨D₂, hD₂⟩ := mem_quadraticModuleClosure_iff_exists_isBoundedDegreeQM.mp hk₂
  refine ⟨max D₁ D₂, (max k₁ k₂ : ℝ), by positivity, fun d hd L hmom hloc ↦ ?_⟩
  have h1 := nonneg_of_isBoundedDegreeQM_of_posSemidef_localizingMatrix
    (hD₁.mono ((le_max_left _ _).trans hd)) hmom hloc
  have h2 := nonneg_of_isBoundedDegreeQM_of_posSemidef_localizingMatrix
    (hD₂.mono ((le_max_right _ _).trans hd)) hmom hloc
  have hL1_nonneg : 0 ≤ L 1 := posSemidef_momentMatrix_iff.mp hmom 1 (isBoundedDegreeSOS_one d)
  have hLk (k : ℕ) : L (k : MvPolynomial σ ℝ) = (k : ℝ) * L 1 := by
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_one]
  rw [map_sub, hLk k₁] at h1
  rw [map_sub, map_neg, hLk k₂, sub_neg_eq_add] at h2
  have hk1_le : (k₁ : ℝ) ≤ (max k₁ k₂ : ℝ) := by exact_mod_cast le_max_left k₁ k₂
  have hk2_le : (k₂ : ℝ) ≤ (max k₁ k₂ : ℝ) := by exact_mod_cast le_max_right k₁ k₂
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Uniform monomial bound from an Archimedean quadratic module `M(G)`: for any multi-index
`α : σ →₀ ℕ`, there exist `D : ℕ` and `C ≥ 0` such that `|L (monomial α 1)| ≤ C * L 1` for all
orders `d ≥ D` and all functionals `L` with PSD moment matrix and PSD `G`-localizing matrices. -/
theorem exists_bound_monomial_of_isArchimedeanQuadraticModule {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    (α : σ →₀ ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ d ≥ D, ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      (momentMatrix d L).PosSemidef →
      (∀ g ∈ G, polyHalfDegree g ≤ d →
        (localizingMatrix (d - polyHalfDegree g) g L).PosSemidef) →
      |L (monomial α 1)| ≤ C * L 1 :=
  exists_bound_of_isArchimedeanQuadraticModule hArch (monomial α 1)

private lemma exists_rat_vec_eval_pmiScalarPoly_neg {σ τ : Type*} [Fintype τ]
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {x : σ → ℝ} (hx : x ∉ pmiSet Q) :
    ∃ w : τ → ℚ, eval x (pmiScalarPoly Q (fun i ↦ (w i : ℝ))) < 0 := by
  classical
  have hQ_herm : (Q.map (eval x)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simpa [Matrix.transpose_apply, Matrix.map_apply] using
      congrArg (eval x) (congrFun (congrFun hQ_symm i) j)
  have hnot_all : ¬ ∀ v : τ → ℝ, 0 ≤ star v ⬝ᵥ ((Q.map (eval x)) *ᵥ v) := fun hall ↦
    hx (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hQ_herm, hall⟩)
  push Not at hnot_all; obtain ⟨v, hv⟩ := hnot_all
  rw [star_trivial, ← eval_pmiScalarPoly] at hv
  let f : (τ → ℝ) → ℝ := fun u ↦ eval x (pmiScalarPoly Q u)
  have hf_cont : Continuous f := by
    rw [show f = fun u ↦ ∑ i : τ, ∑ j : τ, (u i * u j) * eval x (Q i j) by
      ext u; simp [f, pmiScalarPoly_def]]
    fun_prop
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp (isOpen_lt hf_cont continuous_const) v hv
  have hrat_i : ∀ i : τ, ∃ q : ℚ, i ∈ I → (q : ℝ) ∈ t i := fun i ↦ by
    by_cases hi : i ∈ I
    · obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp (ht i hi).1 (v i) (ht i hi).2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v i - δ < v i + δ by linarith)
      refine ⟨q, fun _ ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose w hw using hrat_i
  exact ⟨w, hsub fun i hi ↦ hw i hi⟩

/-- **Finite Rational Scalarization of Strict PMI Positivity**: if `M(G)` is Archimedean,
`Qᵀ = Q`, and `q` is strictly greater than `c` on `basicClosedSet G ∩ pmiSet Q`, then there
exists a finite set `W : Finset (τ → ℚ)` such that `q - C c` belongs to the quadratic module
generated by `G` together with `{pmiScalarPoly Q (fun i ↦ (w i : ℝ)) | w ∈ W}`. -/
theorem exists_finite_rational_scalarize_pos_of_pmi {σ τ : Type*} [Finite σ] [Fintype τ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {q : MvPolynomial σ ℝ} {c : ℝ}
    (hq : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, c < eval x q) :
    ∃ W : Finset (τ → ℚ),
      q - C c ∈ AddSubmonoid.quadraticModuleClosure
        (G ∪ {p | ∃ w ∈ W, p = pmiScalarPoly Q (fun i ↦ (w i : ℝ))}) := by
  classical
  have hK_compact : IsCompact (basicClosedSet G) := by
    rw [← basicClosedSet_quadraticModuleClosure G]; exact hArch.isCompact_basicClosedSet
  let S : Set (σ → ℝ) := basicClosedSet G ∩ {x | eval x q ≤ c}
  have hS_compact : IsCompact S :=
    hK_compact.inter_right (isClosed_le q.continuous_eval continuous_const)
  have hpt : ∀ x ∈ S, ∃ w : τ → ℚ, eval x (pmiScalarPoly Q (fun i ↦ (w i : ℝ))) < 0 :=
    fun x hx ↦ exists_rat_vec_eval_pmiScalarPoly_neg hQ_symm fun hpmi ↦
      (hq x ⟨hx.1, hpmi⟩).not_ge hx.2
  let U : (τ → ℚ) → Set (σ → ℝ) := fun w ↦
    {x | eval x (pmiScalarPoly Q (fun i ↦ (w i : ℝ))) < 0}
  obtain ⟨W, hW⟩ := hS_compact.elim_finite_subcover U
    (fun w ↦ isOpen_lt (pmiScalarPoly Q (fun i ↦ (w i : ℝ))).continuous_eval continuous_const)
    fun x hx ↦ let ⟨w, hw⟩ := hpt x hx; Set.mem_iUnion.mpr ⟨w, hw⟩
  refine ⟨W, ?_⟩
  let G' : Set (MvPolynomial σ ℝ) :=
    G ∪ {p | ∃ w ∈ W, p = pmiScalarPoly Q (fun i ↦ (w i : ℝ))}
  have hArch' : (AddSubmonoid.quadraticModuleClosure G').IsArchimedeanQuadraticModule := by
    have hle : AddSubmonoid.quadraticModuleClosure G ≤ AddSubmonoid.quadraticModuleClosure G' :=
      (AddSubmonoid.quadraticModuleClosure_le_iff
        (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G')).mpr
        (Set.subset_union_left.trans (AddSubmonoid.subset_quadraticModuleClosure G'))
    exact ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure G', fun f ↦
      let ⟨k, hk⟩ := hArch.2 f; ⟨k, hle hk⟩⟩
  refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch' fun x hx ↦ ?_
  rw [basicClosedSet_quadraticModuleClosure G'] at hx
  have hxG : x ∈ basicClosedSet G := fun g hg ↦ hx g (Set.mem_union_left _ hg)
  have hq_gt : c < eval x q := by
    by_contra! hle
    have hmemU := hW ⟨hxG, hle⟩
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq] at hmemU
    obtain ⟨w, hwW, hw_lt⟩ := hmemU
    exact hw_lt.not_ge (hx _ (Set.mem_union_right _ ⟨w, hwW, rfl⟩))
  rw [map_sub, eval_C]; linarith

/-- Uniform degree bound on truncated PMI relaxations: if `M(G)` is Archimedean, `Qᵀ = Q`, and
`c < eval x q` on `basicClosedSet G ∩ pmiSet Q`, let `d_Q := sup_{i, j} polyHalfDegree (Q i j)`.
Then there exists `D ≥ d_Q` such that `c * L 1 ≤ L q` for every `d ≥ D` and every `L` with PSD
moment matrix, PSD `G`-localizing matrices, and `(pmiLocalizingMatrix (d - d_Q) Q L).PosSemidef`. -/
theorem exists_degree_bound_mul_map_one_le_of_pmi {σ τ : Type*} [Finite σ] [Fintype τ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {q : MvPolynomial σ ℝ} {c : ℝ}
    (hq : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, c < eval x q) :
    let d_Q := Finset.univ.sup fun p : τ × τ ↦ polyHalfDegree (Q p.1 p.2)
    ∃ D : ℕ, d_Q ≤ D ∧ ∀ d ≥ D, ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      (momentMatrix d L).PosSemidef →
      (∀ g ∈ G, polyHalfDegree g ≤ d →
        (localizingMatrix (d - polyHalfDegree g) g L).PosSemidef) →
      (pmiLocalizingMatrix (d - d_Q) Q L).PosSemidef → c * L 1 ≤ L q := by
  intro d_Q
  obtain ⟨W, hmem⟩ := exists_finite_rational_scalarize_pos_of_pmi hArch hQ_symm hq
  obtain ⟨D₀, s₀, k, g, s, hs₀, hgs, heq⟩ :=
    mem_quadraticModuleClosure_iff_exists_isBoundedDegreeQM.mp hmem
  refine ⟨D₀ + d_Q, Nat.le_add_left _ _, fun d hd L hmom hlocG hlocQ ↦ ?_⟩
  have hL_sub : 0 ≤ L (q - C c) := by
    rw [heq, map_add, map_sum]
    refine add_nonneg (posSemidef_momentMatrix_iff.mp hmom s₀ (hs₀.mono (by omega)))
      (Finset.sum_nonneg fun j _ ↦ ?_)
    rcases (hgs j).1 with hgG | ⟨w, _, hgw⟩
    · exact posSemidef_localizingMatrix_iff.mp
        (hlocG (g j) hgG ((hgs j).2.1.trans (by omega))) (s j) ((hgs j).2.2.mono (by omega))
    · rw [hgw]
      exact posSemidef_localizingMatrix_iff.mp
        (posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix hlocQ _)
        (s j) ((hgs j).2.2.mono (by omega))
  rw [map_sub, show (C c : MvPolynomial σ ℝ) = c • 1 by simp [smul_eq_C_mul],
    map_smul, smul_eq_mul] at hL_sub
  linarith

end PutinarUniformAndRationalScalarize

/-! ### Putinar–Haviland PMI moment-measure support theorem -/

section PutinarHavilandPMI

private lemma nonneg_of_mem_quadraticModuleClosure {σ : Type*}
    {G : Set (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL_sos : ∀ p, IsSumSq p → 0 ≤ L p) (hL_G : ∀ g ∈ G, ∀ p, IsSumSq p → 0 ≤ L (g * p))
    {f : MvPolynomial σ ℝ} (hf : f ∈ AddSubmonoid.quadraticModuleClosure G) : 0 ≤ L f := by
  induction hf using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
    · exact hL_sos (a ^ 2) (IsSquare.sq a).isSumSq
    · rw [mul_comm]; exact hL_G g hg (a ^ 2) (IsSquare.sq a).isSumSq
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact add_nonneg ihx ihy

private noncomputable def evalContinuousMapAlgHom (σ : Type*) :
    MvPolynomial σ ℝ →ₐ[ℝ] C(σ → ℝ, ℝ) where
  toFun p := ⟨fun x ↦ eval x p, p.continuous_eval⟩
  map_one' := by ext x; simp
  map_mul' p q := by ext x; simp
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp
  commutes' r := by ext x; simp

private lemma separatesPoints_evalContinuousMapAlgHom_range (σ : Type*) :
    (evalContinuousMapAlgHom σ).range.SeparatesPoints := by
  intro x y hxy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  exact ⟨evalContinuousMapAlgHom σ (X i), ⟨evalContinuousMapAlgHom σ (X i), ⟨X i, rfl⟩, rfl⟩,
    by simpa [evalContinuousMapAlgHom] using hi⟩

private lemma measure_eval_pmiScalarPoly_lt_zero_eq_zero {σ τ : Type*} [Finite σ] [Fintype τ]
    {K : Set (σ → ℝ)} (hK_compact : IsCompact K) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : MeasureTheory.Measure (σ → ℝ)} (hμ : ProbabilityTheory.IsMvMomentMeasure L K μ)
    (Q : Matrix τ τ (MvPolynomial σ ℝ))
    (hL_Q : ∀ w : τ → ℝ, ∀ p, IsSumSq p → 0 ≤ L (pmiScalarPoly Q w * p)) (w : τ → ℚ) :
    μ {x : σ → ℝ | eval x (pmiScalarPoly Q (fun i ↦ (w i : ℝ))) < 0} = 0 := by
  cases nonempty_fintype σ
  rcases hμ with ⟨_, _, hfin, hμ_Kc, hrep⟩
  let p_w : MvPolynomial σ ℝ := pmiScalarPoly Q (fun i ↦ (w i : ℝ))
  let f : C(σ → ℝ, ℝ) :=
    ⟨fun x ↦ max 0 (-eval x p_w), continuous_const.max p_w.continuous_eval.neg⟩
  have happrox : ∀ n : ℕ, ∃ q : MvPolynomial σ ℝ,
      ∀ x ∈ K, |eval x q - f x| < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨g, ⟨q, rfl⟩, hqg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        (separatesPoints_evalContinuousMapAlgHom_range σ) f hK_compact
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨q, fun x hx ↦ by simpa [Real.norm_eq_abs, evalContinuousMapAlgHom] using hqg x hx⟩
  choose q hq_approx using happrox
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |eval x p_w| ≤ B := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, by simp⟩
    · obtain ⟨M, hM⟩ := (hK_compact.image p_w.continuous_eval.abs).bddAbove
      exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨B, hB_nonneg, hB_bound⟩ := hB
  have hae_K : ∀ᵐ x ∂μ, x ∈ K := by rw [MeasureTheory.ae_iff]; exact hμ_Kc
  have hnonneg_n : ∀ n : ℕ, 0 ≤ ∫ x : σ → ℝ, eval x p_w * (eval x (q n)) ^ 2 ∂μ := fun n ↦ by
    have hL_ge : 0 ≤ L (p_w * q n ^ 2) := hL_Q _ (q n ^ 2) (IsSquare.sq (q n)).isSumSq
    rw [(hrep (p_w * q n ^ 2)).2] at hL_ge
    simpa [map_mul, map_pow] using hL_ge
  have htend_int :
      Filter.Tendsto (fun n : ℕ ↦ ∫ x : σ → ℝ, eval x p_w * (eval x (q n)) ^ 2 ∂μ)
        Filter.atTop (nhds (∫ x : σ → ℝ, eval x p_w * (f x) ^ 2 ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ B * (1 + B) ^ 2)
      (fun n ↦ (p_w.continuous_eval.mul ((q n).continuous_eval.pow 2)).aestronglyMeasurable)
      (MeasureTheory.integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [hae_K] with x hxK
      have hfx_nonneg : 0 ≤ f x := le_max_left _ _
      have hq_abs : |eval x (q n)| ≤ 1 + B := by
        have h1 : |eval x (q n) - f x| ≤ 1 :=
          (hq_approx n x hxK).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
        have hfx_le : f x ≤ B :=
          max_le hB_nonneg (by linarith [neg_le_abs (eval x p_w), hB_bound x hxK])
        have h2 : |f x| = f x := abs_of_nonneg hfx_nonneg
        linarith [abs_sub_abs_le_abs_sub (eval x (q n)) (f x)]
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hB_bound x hxK) (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2)
        (sq_nonneg _) hB_nonneg
    · filter_upwards [hae_K] with x hxK
      have hle : ∀ n : ℕ, ‖eval x (q n) - f x‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
        rw [Real.norm_eq_abs]; exact (hq_approx n x hxK).le
      exact tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) hle
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).pow 2)
  have hint_lim_nonneg : 0 ≤ ∫ x : σ → ℝ, eval x p_w * (f x) ^ 2 ∂μ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_int hnonneg_n
  have hf_val : ∀ x : σ → ℝ, f x = max 0 (-eval x p_w) := fun _ ↦ rfl
  have hprod_eq : ∀ x : σ → ℝ, eval x p_w * (f x) ^ 2 = -(f x) ^ 3 := fun x ↦ by
    rw [hf_val x]; rcases le_or_gt 0 (eval x p_w) with hx | hx
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  simp_rw [hprod_eq] at hint_lim_nonneg
  have hint_f3 : MeasureTheory.Integrable (fun x : σ → ℝ ↦ (f x) ^ 3) μ := by
    refine (MeasureTheory.integrable_const (B ^ 3)).mono'
      (f.continuous.pow 3).aestronglyMeasurable ?_
    filter_upwards [hae_K] with x hxK
    have hfx_nonneg : 0 ≤ f x := le_max_left _ _
    have hfx_le : f x ≤ B :=
      max_le hB_nonneg (by linarith [neg_le_abs (eval x p_w), hB_bound x hxK])
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hfx_nonneg]
    exact pow_le_pow_left₀ hfx_nonneg hfx_le 3
  have hint_f3_eq0 : ∫ x : σ → ℝ, (f x) ^ 3 ∂μ = 0 := by
    rw [MeasureTheory.integral_neg] at hint_lim_nonneg
    have hint_ge0 : 0 ≤ ∫ x : σ → ℝ, (f x) ^ 3 ∂μ :=
      MeasureTheory.integral_nonneg fun x ↦ pow_nonneg (le_max_left _ _) 3
    linarith
  have hae_f3 : ∀ᵐ x ∂μ, (f x) ^ 3 = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ pow_nonneg (le_max_left _ _) 3) hint_f3).mp hint_f3_eq0
  refine MeasureTheory.measure_mono_null (t := {x | (f x) ^ 3 ≠ 0}) (fun x hx ↦ ?_)
    (by simpa [MeasureTheory.ae_iff] using hae_f3)
  have hfx_pos : 0 < f x := by
    rw [hf_val x, max_eq_right (by linarith [Set.mem_ofPred_eq.mp hx])]
    linarith [Set.mem_ofPred_eq.mp hx]
  exact pow_ne_zero 3 hfx_pos.ne'

/-- **Putinar–Haviland PMI Moment-Measure Support Theorem**: if `M(G)` is Archimedean,
`[Finite σ]`, `[Fintype τ]`, `Qᵀ = Q`, and `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` is nonnegative on
sums of squares, `G`-multiples of sums of squares, and scalarized `pmiScalarPoly Q w`-multiples
of sums of squares, then `L` is represented by a Radon Borel measure supported on
`basicClosedSet G ∩ pmiSet Q`. -/
theorem exists_isMvMomentMeasure_inter_pmiSet {σ τ : Type*} [Finite σ] [Fintype τ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL_sos : ∀ p, IsSumSq p → 0 ≤ L p)
    (hL_G : ∀ g ∈ G, ∀ p, IsSumSq p → 0 ≤ L (g * p))
    (hL_Q : ∀ w : τ → ℝ, ∀ p, IsSumSq p → 0 ≤ L (pmiScalarPoly Q w * p)) :
    ∃ μ : MeasureTheory.Measure (σ → ℝ),
      ProbabilityTheory.IsMvMomentMeasure L (basicClosedSet G ∩ pmiSet Q) μ := by
  have hK_compact : IsCompact (basicClosedSet G) := by
    rw [← basicClosedSet_quadraticModuleClosure G]; exact hArch.isCompact_basicClosedSet
  have hL_posCone : ∀ p ∈ MvPolynomial.posCone (basicClosedSet G), 0 ≤ L p := by
    intro p hp; have hL1 : 0 ≤ L 1 := hL_sos 1 IsSumSq.one; by_contra! hLp
    let ε : ℝ := (-L p) / (L 1 + 1)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hmem := MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch
      (f := p + C ε) fun x hx ↦ by
        rw [basicClosedSet_quadraticModuleClosure] at hx; rw [map_add, eval_C]; linarith [hp x hx]
    have hge := nonneg_of_mem_quadraticModuleClosure hL_sos hL_G hmem
    rw [map_add, show (C ε : MvPolynomial σ ℝ) = ε • 1 by simp [smul_eq_C_mul],
      map_smul, smul_eq_mul] at hge
    have hε_mul : ε * L 1 < -L p := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨μ, hμ_reg, hμ_inner, hμ_fin, hμ_Kc, hμ_rep⟩ :=
    (ProbabilityTheory.exists_isMvMomentMeasure_iff (isClosed_basicClosedSet G) L).mpr hL_posCone
  have hnull_w := measure_eval_pmiScalarPoly_lt_zero_eq_zero hK_compact
    ⟨hμ_reg, hμ_inner, hμ_fin, hμ_Kc, hμ_rep⟩ Q hL_Q
  have hdiff_sub : basicClosedSet G \ pmiSet Q ⊆
      ⋃ w : τ → ℚ, {x : σ → ℝ | eval x (pmiScalarPoly Q (fun i ↦ (w i : ℝ))) < 0} :=
    fun x ⟨_, hx_pmi⟩ ↦ Set.mem_iUnion.mpr (exists_rat_vec_eval_pmiScalarPoly_neg hQ_symm hx_pmi)
  have hdiff_null : μ (basicClosedSet G \ pmiSet Q) = 0 :=
    MeasureTheory.measure_mono_null hdiff_sub (MeasureTheory.measure_iUnion_null hnull_w)
  have hcompl_sub : (basicClosedSet G ∩ pmiSet Q)ᶜ ⊆
      (basicClosedSet G)ᶜ ∪ (basicClosedSet G \ pmiSet Q) := fun x hx ↦ by
    by_cases hxG : x ∈ basicClosedSet G
    · exact Or.inr ⟨hxG, fun hxQ ↦ hx ⟨hxG, hxQ⟩⟩
    · exact Or.inl hxG
  exact ⟨μ, hμ_reg, hμ_inner, hμ_fin, MeasureTheory.measure_mono_null hcompl_sub
    (MeasureTheory.measure_union_null hμ_Kc hdiff_null), hμ_rep⟩

/-- Localizing-matrix formulation of `exists_isMvMomentMeasure_inter_pmiSet`: if `M(G)` is
Archimedean, `[Finite σ]`, `[Finite τ]`, `Qᵀ = Q`, and `L` has PSD moment matrices, PSD
`G`-localizing matrices, and PSD PMI localizing matrices at every order `d : ℕ`, then `L` admits
a representing Radon measure supported on `basicClosedSet G ∩ pmiSet Q`. -/
theorem exists_isMvMomentMeasure_inter_pmiSet_of_posSemidef_pmiLocalizingMatrix
    {σ τ : Type*} [Finite σ] [Finite τ] {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hmom : ∀ d : ℕ, (momentMatrix d L).PosSemidef)
    (hlocG : ∀ g ∈ G, ∀ d : ℕ, (localizingMatrix d g L).PosSemidef)
    (hlocQ : ∀ d : ℕ, (pmiLocalizingMatrix d Q L).PosSemidef) :
    ∃ μ : MeasureTheory.Measure (σ → ℝ),
      ProbabilityTheory.IsMvMomentMeasure L (basicClosedSet G ∩ pmiSet Q) μ := by
  cases nonempty_fintype τ
  refine exists_isMvMomentMeasure_inter_pmiSet hArch hQ_symm L ?_ ?_ ?_
  · rintro p hp; obtain ⟨d, hd⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hp
    exact posSemidef_momentMatrix_iff.mp (hmom d) p hd
  · rintro g hg p hp; obtain ⟨d, hd⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hp
    exact posSemidef_localizingMatrix_iff.mp (hlocG g hg d) p hd
  · rintro w p hp; obtain ⟨d, hd⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hp
    exact posSemidef_localizingMatrix_iff.mp
      (posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix (hlocQ d) w)
      p hd

end PutinarHavilandPMI

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private noncomputable def witnessBox : Set (MvPolynomial (Fin 2) ℝ) :=
  {X 0 - C (-1), C 1 - X 0, X 1 - C (-1), C 1 - X 1}

private lemma witnessBox_arch_and_zero :
    (AddSubmonoid.quadraticModuleClosure witnessBox).IsArchimedeanQuadraticModule ∧
      (0 : Fin 2 → ℝ) ∈ basicClosedSet witnessBox := by
  refine ⟨isArchimedeanQuadraticModule_of_box_bounds (a := fun _ ↦ -1) (b := fun _ ↦ 1)
      (fun i ↦ by fin_cases i <;> simp [witnessBox])
      (fun i ↦ by fin_cases i <;> simp [witnessBox]),
    fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl <;> simp⟩

private noncomputable def witnessPMI : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - X 0 ^ 2 else X 1)
    else (if j = 0 then X 1 else 1 - X 1 ^ 2)

private lemma witnessPMI_symm : witnessPMIᵀ = witnessPMI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessPMI]

/-- Positive joint witness on `Fin 2`: there exists a symmetric matrix polynomial `Q` on `Fin 2`
such that for unit-box constraints `G`, `M(G)` is Archimedean, `0 ∈ basicClosedSet G ∩ pmiSet Q`,
`(![1, 1] : Fin 2 → ℝ) ∉ pmiSet Q`, `L = aeval 0` has PSD PMI localizing matrices at every
order `d`, and `L` admits a representing measure supported on `basicClosedSet G ∩ pmiSet Q`. -/
theorem exists_isMvMomentMeasure_inter_pmiSet_fin2_witness :
    let G : Set (MvPolynomial (Fin 2) ℝ) :=
      {X 0 - C (-1), C 1 - X 0, X 1 - C (-1), C 1 - X 1}
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := (aeval (0 : Fin 2 → ℝ)).toLinearMap
    ∃ Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ),
      Qᵀ = Q ∧ (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule ∧
      (0 : Fin 2 → ℝ) ∈ basicClosedSet G ∩ pmiSet Q ∧ (![1, 1] : Fin 2 → ℝ) ∉ pmiSet Q ∧
      (∀ d : ℕ, (pmiLocalizingMatrix d Q L).PosSemidef) ∧
      ∃ μ : MeasureTheory.Measure (Fin 2 → ℝ),
        ProbabilityTheory.IsMvMomentMeasure L (basicClosedSet G ∩ pmiSet Q) μ := by
  intro G L
  obtain ⟨hArch, h0_G⟩ := witnessBox_arch_and_zero
  have h0_pmi : (0 : Fin 2 → ℝ) ∈ pmiSet witnessPMI := by
    rw [mem_pmiSet_iff, show witnessPMI.map (eval (0 : Fin 2 → ℝ)) = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessPMI]]
    exact Matrix.PosSemidef.one
  have h1_nmem : (![1, 1] : Fin 2 → ℝ) ∉ pmiSet witnessPMI := fun h ↦ by
    have hnonneg := h.dotProduct_mulVec_nonneg ![1, -1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero, map_sub, map_one, map_pow, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, witnessPMI] at hnonneg
    norm_num at hnonneg
  have hpsd_L : ∀ d : ℕ, (pmiLocalizingMatrix d witnessPMI L).PosSemidef := fun d ↦
    posSemidef_pmiLocalizingMatrix_eval d h0_pmi
  exact ⟨witnessPMI, witnessPMI_symm, hArch, ⟨h0_G, h0_pmi⟩, h1_nmem, hpsd_L,
    exists_isMvMomentMeasure_inter_pmiSet_of_posSemidef_pmiLocalizingMatrix hArch witnessPMI_symm
      L (fun d ↦ posSemidef_momentMatrix_eval d 0)
      (fun g hg d ↦ posSemidef_localizingMatrix_eval_of_nonneg d (h0_G g hg)) hpsd_L⟩

private noncomputable def asymmetricWitnessPMI :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun i j ↦
    if i = 0 then (1 : MvPolynomial (Fin 2) ℝ) else (if j = 0 then 0 else 1)

/-- Sharpness witness for symmetry `Qᵀ = Q` in `exists_isMvMomentMeasure_inter_pmiSet`: there
exists an asymmetric matrix polynomial `Q` on `Fin 2` such that for unit-box constraints `G`,
`M(G)` is Archimedean and `L = aeval 0` is nonnegative on sums of squares, `G`-multiples, and all
scalarizations `pmiScalarPoly Q w * p`, yet `pmiSet Q = ∅` so no moment measure supported on
`basicClosedSet G ∩ pmiSet Q` exists. -/
theorem exists_not_isMvMomentMeasure_asymmetric_pmi_fin2 :
    let G : Set (MvPolynomial (Fin 2) ℝ) :=
      {X 0 - C (-1), C 1 - X 0, X 1 - C (-1), C 1 - X 1}
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := (aeval (0 : Fin 2 → ℝ)).toLinearMap
    ∃ Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ),
      (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule ∧
      (∀ p, IsSumSq p → 0 ≤ L p) ∧ (∀ g ∈ G, ∀ p, IsSumSq p → 0 ≤ L (g * p)) ∧
      (∀ w : Fin 2 → ℝ, ∀ p, IsSumSq p → 0 ≤ L (pmiScalarPoly Q w * p)) ∧
      pmiSet Q = ∅ ∧ ¬ ∃ μ : MeasureTheory.Measure (Fin 2 → ℝ),
        ProbabilityTheory.IsMvMomentMeasure L (basicClosedSet G ∩ pmiSet Q) μ := by
  intro G L
  obtain ⟨hArch, h0_G⟩ := witnessBox_arch_and_zero
  have hempty : pmiSet asymmetricWitnessPMI = ∅ := by
    ext x; simp only [mem_pmiSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hpsd
    have h01 := congrFun (congrFun hpsd.isHermitian 1) 0
    simp [Matrix.conjTranspose_apply, star_trivial, asymmetricWitnessPMI] at h01
  have hL_Q : ∀ w : Fin 2 → ℝ, ∀ p, IsSumSq p →
      0 ≤ L (pmiScalarPoly asymmetricWitnessPMI w * p) := fun w p hp ↦ by
    simp only [L, AlgHom.toLinearMap_apply, aeval_eq_eval, map_mul, eval_pmiScalarPoly,
      dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, one_ne_zero, asymmetricWitnessPMI]
    have hquad : 0 ≤
        w 0 * ((eval 0 (1 : MvPolynomial (Fin 2) ℝ)) * w 0 +
          (eval 0 (1 : MvPolynomial (Fin 2) ℝ)) * w 1) +
        w 1 * ((eval 0 (0 : MvPolynomial (Fin 2) ℝ)) * w 0 +
          (eval 0 (1 : MvPolynomial (Fin 2) ℝ)) * w 1) := by
      simp only [map_one, map_zero, one_mul, zero_mul, zero_add]
      nlinarith [sq_nonneg (2 * w 0 + w 1), sq_nonneg (w 1)]
    exact mul_nonneg hquad (MvPolynomial.isSumSq_eval_nonneg hp 0)
  refine ⟨asymmetricWitnessPMI, hArch,
    fun p hp ↦ by simpa [L] using MvPolynomial.isSumSq_eval_nonneg hp 0,
    fun g hg p hp ↦ by
      simpa [L] using mul_nonneg (h0_G g hg) (MvPolynomial.isSumSq_eval_nonneg hp 0),
    hL_Q, hempty, fun ⟨μ, hμ⟩ ↦ ?_⟩
  rw [hempty, Set.inter_empty] at hμ
  have h0 : L 1 = 0 := by
    rw [(hμ.2.2.2.2 1).2]
    have hμ0 : μ = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mp (by simpa using hμ.2.2.2.1)
    simp [hμ0]
  simp [L] at h0

end Witnesses

end Optimization.SumOfSquares
