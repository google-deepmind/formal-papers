module

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.Conic.SemidefiniteCone

import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Bounded-Degree Sum-of-Squares Polynomials, Gram-Matrix LMIs, and Truncated Moment Duality

This module develops the convex-optimization and semidefinite-programming foundations for
multivariate sum-of-squares (SOS) polynomials over `ℝ`:

1. **Bounded-degree sum-of-squares cone and convexity**: `IsBoundedDegreeSOS d p` (sums of squares
   of polynomials of total degree at most `d`), basic cone closure properties, degree bounds,
   pointwise nonnegativity, and `Convex ℝ` theorems for `IsSumSq`, `IsBoundedDegreeSOS d`,
   arbitrary quadratic modules, and `AddSubmonoid.quadraticModuleClosure G`.
2. **Gram-matrix PSD / LMI characterization**: canonical exponent index `BoundedDegreeIndex σ d`
   with cardinality `(d + Fintype.card σ).choose (Fintype.card σ)`, the monomial evaluation vector
   `monomialVec d x`, the quadratic Gram map `gramPoly Q`, and the main three-way equivalence
   `isBoundedDegreeSOS_tfae` connecting `IsBoundedDegreeSOS d p`, positive semidefinite matrices
   `Q.PosSemidef`, and `ProperCone.psdCone (BoundedDegreeIndex σ d)`.
3. **Truncated moment matrices and Riesz–Frobenius trace duality**: `momentMatrix d L`, symmetry,
   exact trace pairing `L (gramPoly Q) = (Q * momentMatrix d L).trace`, Frobenius inner-product
   duality in `Matrix.SymmFrobenius`, and the positive-semidefiniteness characterization
   `posSemidef_momentMatrix_iff`.
4. **Box-generator Archimedeanness bridge to Putinar**:
   `isArchimedeanQuadraticModule_of_box_bounds` and the resulting Putinar membership criterion on
   compact coordinate boxes.
5. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses for `IsBoundedDegreeSOS` on
   `MvPolynomial (Fin 2) ℝ`.

## Main declarations

- `Optimization.SumOfSquares.IsBoundedDegreeSOS`,
  `Optimization.SumOfSquares.convex_setOf_isSumSq`,
  `Optimization.SumOfSquares.convex_setOf_isBoundedDegreeSOS`,
  `Optimization.SumOfSquares.convex_of_isQuadraticModule`,
  `Optimization.SumOfSquares.convex_quadraticModuleClosure`.
- `Optimization.SumOfSquares.BoundedDegreeIndex`,
  `Optimization.SumOfSquares.card_boundedDegreeIndex`,
  `Optimization.SumOfSquares.monomialVec`,
  `Optimization.SumOfSquares.gramPoly`,
  `Optimization.SumOfSquares.eval_gramPoly`,
  `Optimization.SumOfSquares.gramPoly_vecMulVec`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_tfae`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_mem_psdCone`.
- `Optimization.SumOfSquares.momentMatrix`,
  `Optimization.SumOfSquares.momentMatrix_isSymm`,
  `Optimization.SumOfSquares.rieszLinearMap_gramPoly_eq_trace_mul`,
  `Optimization.SumOfSquares.rieszLinearMap_gramPoly_eq_inner_momentMatrix`,
  `Optimization.SumOfSquares.posSemidef_momentMatrix_iff`,
  `Optimization.SumOfSquares.momentMatrix_eval_eq_vecMulVec`,
  `Optimization.SumOfSquares.posSemidef_momentMatrix_eval`.
- `Optimization.SumOfSquares.isArchimedeanQuadraticModule_of_box_bounds`,
  `Optimization.SumOfSquares.mem_quadraticModuleClosure_of_box_bounds_of_forall_eval_pos`.
- `Optimization.SumOfSquares.isBoundedDegreeSOS_X_zero_sq_add_X_one_sq`,
  `Optimization.SumOfSquares.not_isBoundedDegreeSOS_neg_one`,
  `Optimization.SumOfSquares.not_isBoundedDegreeSOS_X_zero`.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Bounded-degree sum-of-squares cone and convexity -/

section BoundedDegreeSOS

variable {σ : Type*}

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` is a *bounded-degree sum of squares* of
half-degree at most `d` if it can be written as a finite sum `∑ j, h j ^ 2` of squares of
polynomials each having `totalDegree ≤ d`. -/
def IsBoundedDegreeSOS (d : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
    (∀ j, (h j).totalDegree ≤ d) ∧ p = ∑ j, h j ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsBoundedDegreeSOS`. -/
theorem isBoundedDegreeSOS_def (d : ℕ) (p : MvPolynomial σ ℝ) :
    IsBoundedDegreeSOS d p =
      (∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
        (∀ j, (h j).totalDegree ≤ d) ∧ p = ∑ j, h j ^ 2) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsBoundedDegreeSOS`. -/
@[simp, grind =] theorem isBoundedDegreeSOS_iff {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeSOS d p ↔
      ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
        (∀ j, (h j).totalDegree ≤ d) ∧ p = ∑ j, h j ^ 2 := Iff.rfl

private lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Zero is a bounded-degree sum of squares of every half-degree `d`. -/
theorem isBoundedDegreeSOS_zero (d : ℕ) : IsBoundedDegreeSOS d (0 : MvPolynomial σ ℝ) :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- The square of any polynomial of total degree at most `d` satisfies `IsBoundedDegreeSOS d`. -/
theorem isBoundedDegreeSOS_sq {d : ℕ} {h : MvPolynomial σ ℝ} (hh : h.totalDegree ≤ d) :
    IsBoundedDegreeSOS d (h ^ 2) :=
  ⟨1, fun _ ↦ h, fun _ ↦ hh, by simp⟩

/-- Every nonnegative real constant polynomial satisfies `IsBoundedDegreeSOS d`. -/
theorem isBoundedDegreeSOS_C (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedDegreeSOS d (C r : MvPolynomial σ ℝ) := by
  have hsq : (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt hr]
  rw [hsq]
  exact isBoundedDegreeSOS_sq (by simp)

/-- The constant polynomial `1` satisfies `IsBoundedDegreeSOS d` for every `d`. -/
theorem isBoundedDegreeSOS_one (d : ℕ) : IsBoundedDegreeSOS d (1 : MvPolynomial σ ℝ) := by
  simpa only [map_one] using isBoundedDegreeSOS_C (σ := σ) d zero_le_one

/-- Bounded-degree sums of squares of half-degree `d` are closed under addition. -/
theorem IsBoundedDegreeSOS.add {d : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) (hq : IsBoundedDegreeSOS d q) :
    IsBoundedDegreeSOS d (p + q) := by
  obtain ⟨k₁, h₁, hd₁, rfl⟩ := hp
  obtain ⟨k₂, h₂, hd₂, rfl⟩ := hq
  refine ⟨k₁ + k₂, Fin.addCases h₁ h₂, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using hd₁ i
    · simpa only [Fin.addCases_right] using hd₂ i
  · rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Bounded-degree sums of squares of half-degree `d` are closed under nonnegative real scaling. -/
theorem IsBoundedDegreeSOS.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) : IsBoundedDegreeSOS d (c • p) := by
  obtain ⟨k, h, hd, rfl⟩ := hp
  refine ⟨k, fun j ↦ Real.sqrt c • h j, fun j ↦ (totalDegree_smul_le _ _).trans (hd j), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, Real.sq_sqrt hc]

/-- Monotonicity of `IsBoundedDegreeSOS` in the half-degree bound `d`. -/
theorem IsBoundedDegreeSOS.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d₁ p) : IsBoundedDegreeSOS d₂ p := by
  obtain ⟨k, h, hdeg, rfl⟩ := hp
  exact ⟨k, h, fun j ↦ (hdeg j).trans hd, rfl⟩

/-- Finite sums of bounded-degree sums of squares remain bounded-degree sums of squares. -/
theorem IsBoundedDegreeSOS.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsBoundedDegreeSOS d (f i)) : IsBoundedDegreeSOS d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isBoundedDegreeSOS_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every bounded-degree sum of squares is a sum of squares (`IsSumSq`). -/
theorem IsBoundedDegreeSOS.isSumSq {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) : IsSumSq p := by
  obtain ⟨_, h, -, rfl⟩ := hp
  exact IsSumSq.sum_sq Finset.univ h

/-- Every polynomial in `IsBoundedDegreeSOS d` has total degree at most `2 * d`. -/
theorem IsBoundedDegreeSOS.totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) : p.totalDegree ≤ 2 * d := by
  obtain ⟨_, h, hdeg, rfl⟩ := hp
  exact totalDegree_finset_sum_le Finset.univ (fun j ↦ h j ^ 2) fun j _ ↦
    (MvPolynomial.totalDegree_pow (h j) 2).trans (Nat.mul_le_mul_left 2 (hdeg j))

/-- Every bounded-degree sum-of-squares polynomial evaluates nonnegatively at every real point. -/
theorem IsBoundedDegreeSOS.eval_nonneg {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) (x : σ → ℝ) : 0 ≤ eval x p :=
  MvPolynomial.isSumSq_eval_nonneg hp.isSumSq x

/-- A multivariate real polynomial is a sum of squares if and only if it is a bounded-degree sum
of squares for some half-degree `d : ℕ`. -/
theorem isSumSq_iff_exists_isBoundedDegreeSOS {p : MvPolynomial σ ℝ} :
    IsSumSq p ↔ ∃ d : ℕ, IsBoundedDegreeSOS d p := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, hp⟩ ↦ hp.isSumSq⟩
  induction hp with
  | zero => exact ⟨0, isBoundedDegreeSOS_zero 0⟩
  | @sq_add a b _ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨max a.totalDegree d, ?_⟩
    rw [← sq]
    exact (isBoundedDegreeSOS_sq (le_max_left _ _)).add (hd.mono (le_max_right _ _))

/-- The cone `{p : MvPolynomial σ ℝ | IsSumSq p}` of real sum-of-squares polynomials is convex. -/
theorem convex_setOf_isSumSq (σ : Type*) : Convex ℝ {p : MvPolynomial σ ℝ | IsSumSq p} := by
  intro p hp q hq a b ha hb _
  have hsmul : ∀ {c : ℝ} {f : MvPolynomial σ ℝ}, 0 ≤ c → IsSumSq f → IsSumSq (c • f) :=
    fun {c f} hc hf ↦ by
      have hrew : c • f = C (Real.sqrt c) ^ 2 * f := by
        rw [← map_pow, Real.sq_sqrt hc, smul_eq_C_mul]
      rw [hrew]
      exact (IsSquare.sq (C (Real.sqrt c))).isSumSq.mul hf
  exact (hsmul ha hp).add (hsmul hb hq)

/-- For each half-degree `d : ℕ`, the cone `{p : MvPolynomial σ ℝ | IsBoundedDegreeSOS d p}` is
convex in `MvPolynomial σ ℝ`. -/
theorem convex_setOf_isBoundedDegreeSOS (σ : Type*) (d : ℕ) :
    Convex ℝ {p : MvPolynomial σ ℝ | IsBoundedDegreeSOS d p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- Every quadratic module `M` on `MvPolynomial σ ℝ` is a convex subset of `MvPolynomial σ ℝ`. -/
theorem convex_of_isQuadraticModule {M : AddSubmonoid (MvPolynomial σ ℝ)}
    (hM : M.IsQuadraticModule) : Convex ℝ (M : Set (MvPolynomial σ ℝ)) := by
  intro p hp q hq a b ha hb _
  have hsmul : ∀ {c : ℝ} {f : MvPolynomial σ ℝ}, 0 ≤ c → f ∈ M → c • f ∈ M :=
    fun {c f} hc hf ↦ by
      have hrew : c • f = C (Real.sqrt c) ^ 2 * f := by
        rw [← map_pow, Real.sq_sqrt hc, smul_eq_C_mul]
      rw [hrew]
      exact hM.sq_mul_mem _ hf
  exact M.add_mem (hsmul ha hp) (hsmul hb hq)

/-- The quadratic module generated by any polynomial set `G ⊆ MvPolynomial σ ℝ` is convex. -/
theorem convex_quadraticModuleClosure (G : Set (MvPolynomial σ ℝ)) :
    Convex ℝ (AddSubmonoid.quadraticModuleClosure G : Set (MvPolynomial σ ℝ)) :=
  convex_of_isQuadraticModule (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G)

end BoundedDegreeSOS

/-! ### Gram-matrix PSD / LMI characterization of bounded-degree SOS -/

section GramMatrix

/-- Canonical subtype of exponent multi-indices `α : σ →₀ ℕ` of total degree at most `d`. -/
abbrev BoundedDegreeIndex (σ : Type*) (d : ℕ) := {α : σ →₀ ℕ // α.degree ≤ d}

/-- For a finite variable set `[Fintype σ]`, the set of exponent multi-indices of degree at most
`d` is finite. -/
noncomputable instance instFintypeBoundedDegreeIndex {σ : Type*} [Fintype σ] (d : ℕ) :
    Fintype (BoundedDegreeIndex σ d) :=
  (Finsupp.finite_of_degree_le d).fintype

/-- The number of monomials of total degree at most `d` in `n = Fintype.card σ` variables equals
`Nat.choose (d + n) n`. -/
theorem card_boundedDegreeIndex (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (BoundedDegreeIndex σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  have heq : {s : σ →₀ ℕ | (s.sum fun _ e ↦ e) ≤ d} = {s : σ →₀ ℕ | s.degree ≤ d} := by
    ext s
    rfl
  rw [← Nat.card_eq_fintype_card, ← TauCeti.finrank_restrictTotalDegree σ ℝ d,
    MvPolynomial.restrictTotalDegree,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ _), heq]
  rfl

variable {σ : Type*} [Fintype σ]

/-- The monomial basis evaluation vector `v_d(x) : BoundedDegreeIndex σ d → ℝ` sending a
multi-index `α` to `∏ i : σ, x i ^ α.1 i`. -/
noncomputable def monomialVec (d : ℕ) (x : σ → ℝ) : BoundedDegreeIndex σ d → ℝ :=
  fun α ↦ ∏ i : σ, x i ^ α.val i

/-- Definitional formula for `Optimization.SumOfSquares.monomialVec`. -/
theorem monomialVec_def (d : ℕ) (x : σ → ℝ) :
    monomialVec d x = fun α ↦ ∏ i : σ, x i ^ α.val i := rfl

/-- Component evaluation formula for `Optimization.SumOfSquares.monomialVec`. -/
@[simp, grind =] lemma monomialVec_apply (d : ℕ) (x : σ → ℝ) (α : BoundedDegreeIndex σ d) :
    monomialVec d x α = ∏ i : σ, x i ^ α.val i := rfl

/-- Evaluating the monomial `X^α` at `x` equals the `α`-th entry of `monomialVec d x`. -/
theorem eval_monomial_eq_monomialVec {d : ℕ} (x : σ → ℝ) (α : BoundedDegreeIndex σ d) :
    eval x (monomial α.val (1 : ℝ)) = monomialVec d x α := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Product of two entries of `monomialVec d x` equals evaluation of `X^(α + β)` at `x`. -/
theorem monomialVec_mul_monomialVec {d : ℕ} (x : σ → ℝ) (α β : BoundedDegreeIndex σ d) :
    monomialVec d x α * monomialVec d x β = eval x (monomial (α.val + β.val) (1 : ℝ)) := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    monomialVec_apply, monomialVec_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, pow_add]

/-- The polynomial `∑ α, ∑ β, C (Q α β) * monomial (α + β) 1` associated to a Gram matrix
`Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ`. -/
noncomputable def gramPoly {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) : MvPolynomial σ ℝ :=
  ∑ α, ∑ β, C (Q α β) * monomial (α.val + β.val) 1

/-- Definitional formula for `Optimization.SumOfSquares.gramPoly`. -/
theorem gramPoly_def {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    gramPoly Q = ∑ α, ∑ β, C (Q α β) * monomial (α.val + β.val) 1 := rfl

/-- The Gram polynomial of the zero matrix is `0`. -/
@[simp] theorem gramPoly_zero (d : ℕ) :
    gramPoly (0 : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) = 0 := by
  simp [gramPoly_def]

/-- `Optimization.SumOfSquares.gramPoly` is additive in the Gram matrix. -/
@[simp] theorem gramPoly_add {d : ℕ}
    (Q₁ Q₂ : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    gramPoly (Q₁ + Q₂) = gramPoly Q₁ + gramPoly Q₂ := by
  simp only [gramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `Optimization.SumOfSquares.gramPoly` is homogeneous with respect to real scalar
multiplication. -/
@[simp] theorem gramPoly_smul {d : ℕ} (c : ℝ)
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    gramPoly (c • Q) = c • gramPoly Q := by
  simp only [gramPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- `Optimization.SumOfSquares.gramPoly` commutes with finite sums of matrices. -/
theorem gramPoly_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (Q : ι → Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    gramPoly (∑ i ∈ s, Q i) = ∑ i ∈ s, gramPoly (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, gramPoly_add, ih, Finset.sum_insert ha]

/-- Transposing the Gram matrix leaves `Optimization.SumOfSquares.gramPoly` unchanged. -/
@[simp] theorem gramPoly_transpose {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    gramPoly Qᵀ = gramPoly Q := by
  simp only [gramPoly_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [add_comm β.val α.val]

/-- Every Gram polynomial `gramPoly Q` of half-degree `d` has total degree at most `2 * d`. -/
theorem gramPoly_totalDegree_le {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    (gramPoly Q).totalDegree ≤ 2 * d := by
  rw [gramPoly_def]
  refine totalDegree_finset_sum_le Finset.univ _ fun α _ ↦
    totalDegree_finset_sum_le Finset.univ _ fun β _ ↦ ?_
  calc (C (Q α β) * monomial (α.val + β.val) (1 : ℝ)).totalDegree
      ≤ (C (Q α β) : MvPolynomial σ ℝ).totalDegree +
          (monomial (α.val + β.val) (1 : ℝ)).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + (α.val + β.val).degree := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_monomial_le (α.val + β.val) 1) 0
    _ = α.val.degree + β.val.degree := by rw [zero_add, map_add]
    _ ≤ d + d := Nat.add_le_add α.property β.property
    _ = 2 * d := (two_mul d).symm

/-- Pointwise evaluation of `gramPoly Q` equals the quadratic form
`v_d(x)ᵀ Q v_d(x)`. -/
theorem eval_gramPoly {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) (x : σ → ℝ) :
    eval x (gramPoly Q) = dotProduct (monomialVec d x) (Q.mulVec (monomialVec d x)) := by
  simp only [gramPoly_def, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← monomialVec_mul_monomialVec x α β]
  ring

/-- The Gram polynomial of a rank-one outer product `c cᵀ` equals the square of the polynomial
with coefficient vector `c`. -/
theorem gramPoly_vecMulVec {d : ℕ} (c : BoundedDegreeIndex σ d → ℝ) :
    gramPoly (Matrix.vecMulVec c c) = (∑ α, C (c α) * monomial α.val 1) ^ 2 := by
  rw [gramPoly_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, map_mul]
  calc C (c α) * C (c β) * monomial (α.val + β.val) (1 : ℝ)
      = C (c α) * C (c β) * (monomial α.val 1 * monomial β.val 1) := by
          rw [monomial_mul_monomial, one_mul]
    _ = C (c α) * monomial α.val 1 * (C (c β) * monomial β.val 1) := by ring

private lemma eq_sum_boundedDegreeIndex_of_totalDegree_le {d : ℕ} {h : MvPolynomial σ ℝ}
    (hh : h.totalDegree ≤ d) :
    h = ∑ α : BoundedDegreeIndex σ d, C (h.coeff α.val) * monomial α.val 1 := by
  classical
  have hsub : h.support ⊆
      (Finset.univ : Finset (BoundedDegreeIndex σ d)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro s hs
    have hdeg : s.degree ≤ d := (MvPolynomial.le_totalDegree hs).trans hh
    exact Finset.mem_map.mpr ⟨⟨s, hdeg⟩, Finset.mem_univ _, rfl⟩
  calc h = ∑ s ∈ h.support, monomial s (h.coeff s) := h.as_sum
    _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map
          ⟨Subtype.val, Subtype.val_injective⟩, monomial s (h.coeff s) := by
        refine Finset.sum_subset hsub fun s _ hs ↦ ?_
        rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : BoundedDegreeIndex σ d, monomial α.val (h.coeff α.val) := by
        rw [Finset.sum_map]
        rfl
    _ = ∑ α : BoundedDegreeIndex σ d, C (h.coeff α.val) * monomial α.val 1 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [C_mul_monomial, mul_one]

private lemma totalDegree_sum_boundedDegreeIndex_le {d : ℕ} (c : BoundedDegreeIndex σ d → ℝ) :
    (∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.val (1 : ℝ)).totalDegree ≤ d := by
  refine totalDegree_finset_sum_le Finset.univ _ fun α _ ↦ ?_
  calc (C (c α) * monomial α.val (1 : ℝ)).totalDegree
      ≤ (C (c α) : MvPolynomial σ ℝ).totalDegree + (monomial α.val (1 : ℝ)).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 0 + α.val.degree := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_monomial_le α.val 1) 0
    _ ≤ d := by simpa only [zero_add] using α.property

private lemma posSemidef_sum {ι n : Type*} {s : Finset ι}
    {A : ι → Matrix n n ℝ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- **Gram-Matrix LMI Characterization of Bounded-Degree SOS**: for a polynomial
`p : MvPolynomial σ ℝ` in finitely many variables (`[Fintype σ]`) and any half-degree `d : ℕ`,
the following are equivalent:
1. `p` is a bounded-degree sum of squares of half-degree at most `d`;
2. `p = gramPoly Q` for some positive semidefinite matrix
   `Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ`;
3. `p = gramPoly Q.toMatrix` for some `Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d)`. -/
theorem isBoundedDegreeSOS_tfae {d : ℕ} (p : MvPolynomial σ ℝ) :
    List.TFAE
      [IsBoundedDegreeSOS d p,
       ∃ Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ,
         Q.PosSemidef ∧ gramPoly Q = p,
       ∃ Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d), gramPoly Q.toMatrix = p] := by
  tfae_have 1 → 2 := by
    rintro ⟨k, h, hdeg, rfl⟩
    let c : Fin k → BoundedDegreeIndex σ d → ℝ := fun j α ↦ (h j).coeff α.val
    refine ⟨∑ j : Fin k, Matrix.vecMulVec (c j) (c j),
      posSemidef_sum fun j _ ↦ ?_, ?_⟩
    · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (c j)
    · rw [gramPoly_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gramPoly_vecMulVec, ← eq_sum_boundedDegreeIndex_of_totalDegree_le (hdeg j)]
  tfae_have 2 → 3 := by
    rintro ⟨Q, hQ, rfl⟩
    let Qs : Matrix.SymmFrobenius (BoundedDegreeIndex σ d) :=
      Matrix.SymmFrobenius.ofIsSymm Q (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
    exact ⟨Qs, ProperCone.mem_psdCone_iff.mpr (by simpa only [Qs,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hQ), rfl⟩
  tfae_have 3 → 2 := by
    rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.toMatrix, ProperCone.mem_psdCone_iff.mp hQ, rfl⟩
  tfae_have 2 → 1 := by
    rintro ⟨Q, hQ, rfl⟩
    classical
    open scoped MatrixOrder in
    let R := CFC.sqrt Q
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
    have hR_symm : ∀ α γ, R α γ = R γ α := fun α γ ↦ by
      have := congrFun (congrFun hR_psd.isHermitian γ) α
      simpa only [Matrix.conjTranspose_apply, star_trivial] using this
    have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
    have hQ_eq : Q = ∑ γ : BoundedDegreeIndex σ d,
        Matrix.vecMulVec (fun α ↦ R γ α) (fun α ↦ R γ α) := by
      ext α β
      rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.vecMulVec_apply, hR_symm α γ]
    let e := Fintype.equivFin (BoundedDegreeIndex σ d)
    refine ⟨Fintype.card (BoundedDegreeIndex σ d),
      fun j ↦ ∑ α : BoundedDegreeIndex σ d, C (R (e.symm j) α) * monomial α.val 1,
      fun j ↦ totalDegree_sum_boundedDegreeIndex_le _, ?_⟩
    rw [hQ_eq, gramPoly_sum]
    conv_lhs =>
      arg 2
      ext γ
      rw [gramPoly_vecMulVec]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  tfae_finish

/-- A polynomial satisfies `IsBoundedDegreeSOS d p` if and only if it admits a positive
semidefinite Gram matrix `Q`. -/
theorem isBoundedDegreeSOS_iff_exists_posSemidef {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeSOS d p ↔
      ∃ Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ,
        Q.PosSemidef ∧ gramPoly Q = p :=
  (isBoundedDegreeSOS_tfae p).out 1 2

/-- A polynomial satisfies `IsBoundedDegreeSOS d p` if and only if it is the Gram polynomial of an
element of `ProperCone.psdCone (BoundedDegreeIndex σ d)`. -/
theorem isBoundedDegreeSOS_iff_exists_mem_psdCone {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeSOS d p ↔
      ∃ Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d), gramPoly Q.toMatrix = p :=
  (isBoundedDegreeSOS_tfae p).out 1 3

/-- The Gram polynomial of any positive semidefinite matrix is a bounded-degree sum of squares. -/
theorem isBoundedDegreeSOS_gramPoly_of_posSemidef {d : ℕ}
    {Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ} (hQ : Q.PosSemidef) :
    IsBoundedDegreeSOS d (gramPoly Q) :=
  isBoundedDegreeSOS_iff_exists_posSemidef.mpr ⟨Q, hQ, rfl⟩

end GramMatrix

/-! ### Truncated moment matrix and Riesz–Frobenius trace duality -/

section MomentMatrixBasic

variable {σ : Type*}

/-- The truncated moment (Hankel) matrix `M_d(L)` of order `d` associated to a real linear
functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`, with `(α, β)`-entry `L (X^(α + β))`. -/
noncomputable def momentMatrix (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ :=
  Matrix.of fun α β ↦ L (monomial (α.val + β.val) 1)

/-- Definitional formula for `Optimization.SumOfSquares.momentMatrix`. -/
theorem momentMatrix_def (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentMatrix d L = Matrix.of fun α β ↦ L (monomial (α.val + β.val) 1) := rfl

/-- Entry `(α, β)` of `Optimization.SumOfSquares.momentMatrix d L`. -/
@[simp, grind =] lemma momentMatrix_apply (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (α β : BoundedDegreeIndex σ d) :
    momentMatrix d L α β = L (monomial (α.val + β.val) 1) := rfl

/-- Every truncated moment matrix `momentMatrix d L` is symmetric. -/
theorem momentMatrix_isSymm (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix d L).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, momentMatrix_apply, add_comm β.val α.val]

/-- Every truncated moment matrix `momentMatrix d L` is Hermitian (real symmetric). -/
theorem momentMatrix_isHermitian (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix d L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (momentMatrix_isSymm d L)

/-- The moment matrix of the zero linear functional is `0`. -/
@[simp] theorem momentMatrix_zero (d : ℕ) :
    momentMatrix d (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by
  ext α β; simp

/-- `Optimization.SumOfSquares.momentMatrix` is additive in the Riesz functional. -/
@[simp] theorem momentMatrix_add (d : ℕ) (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentMatrix d (L₁ + L₂) = momentMatrix d L₁ + momentMatrix d L₂ := by
  ext α β; simp

/-- `Optimization.SumOfSquares.momentMatrix` is homogeneous in the Riesz functional. -/
@[simp] theorem momentMatrix_smul (d : ℕ) (c : ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentMatrix d (c • L) = c • momentMatrix d L := by
  ext α β; simp

end MomentMatrixBasic

section MomentMatrixFintype

variable {σ : Type*} [Fintype σ]

/-- **Riesz–Frobenius trace duality**: applying a linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`
to a Gram polynomial `gramPoly Q` equals the matrix trace `(Q * momentMatrix d L).trace`. -/
theorem rieszLinearMap_gramPoly_eq_trace_mul {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    L (gramPoly Q) = (Q * momentMatrix d L).trace := by
  rw [gramPoly_def, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, momentMatrix_apply, add_comm β.val α.val]

/-- Frobenius inner-product form of Riesz duality in `Matrix.SymmFrobenius`: for symmetric `Q`,
`L (gramPoly Q.toMatrix)` equals the Frobenius inner product of `Q` with the symmetric moment
matrix of `L`. -/
theorem rieszLinearMap_gramPoly_eq_inner_momentMatrix {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (Q : Matrix.SymmFrobenius (BoundedDegreeIndex σ d)) :
    L (gramPoly Q.toMatrix) =
      inner ℝ Q (Matrix.SymmFrobenius.ofIsSymm (momentMatrix d L) (momentMatrix_isSymm d L)) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    rieszLinearMap_gramPoly_eq_trace_mul]

/-- The quadratic form `cᵀ M_d(L) c` of the truncated moment matrix evaluates `L` on the square
`(∑ α, C (c α) * X^α) ^ 2`. -/
theorem dotProduct_momentMatrix_mulVec {d : ℕ} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (c : BoundedDegreeIndex σ d → ℝ) :
    dotProduct c ((momentMatrix d L).mulVec c) =
      L ((∑ α, C (c α) * monomial α.val 1) ^ 2) := by
  rw [← gramPoly_vecMulVec, rieszLinearMap_gramPoly_eq_trace_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [momentMatrix_apply, momentMatrix_apply, add_comm β.val α.val]
  ring

/-- The truncated moment matrix of the point-evaluation functional `MvPolynomial.aeval x` is the
rank-one outer product `v_d(x) v_d(x)ᵀ`. -/
theorem momentMatrix_eval_eq_vecMulVec (d : ℕ) (x : σ → ℝ) :
    momentMatrix d (aeval x).toLinearMap =
      Matrix.vecMulVec (monomialVec d x) (monomialVec d x) := by
  ext α β
  simp only [momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, Matrix.vecMulVec_apply,
    monomialVec_mul_monomialVec]

end MomentMatrixFintype

section MomentMatrixFinite

/-- **Moment–SOS Duality Theorem**: over finitely many variables (`[Finite σ]`), the truncated
moment matrix `momentMatrix d L` is positive semidefinite if and only if `L` is nonnegative on all
bounded-degree sums of squares of half-degree at most `d`. -/
theorem posSemidef_momentMatrix_iff {σ : Type*} [Finite σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (momentMatrix d L).PosSemidef ↔ ∀ p, IsBoundedDegreeSOS d p → 0 ≤ L p := by
  cases nonempty_fintype σ
  refine ⟨fun hM p hp ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := isBoundedDegreeSOS_iff_exists_posSemidef.mp hp
    rw [rieszLinearMap_gramPoly_eq_trace_mul]
    exact hQ.trace_mul_nonneg hM
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (momentMatrix_isHermitian d L) fun c ↦ ?_
    rw [star_trivial, dotProduct_momentMatrix_mulVec]
    exact hL _ (isBoundedDegreeSOS_sq (totalDegree_sum_boundedDegreeIndex_le c))

/-- The truncated moment matrix of every point evaluation `MvPolynomial.aeval x` over finitely many
variables (`[Finite σ]`) is positive semidefinite. -/
theorem posSemidef_momentMatrix_eval {σ : Type*} [Finite σ] (d : ℕ) (x : σ → ℝ) :
    (momentMatrix d (aeval x).toLinearMap).PosSemidef := by
  cases nonempty_fintype σ
  rw [momentMatrix_eval_eq_vecMulVec]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (monomialVec d x)

end MomentMatrixFinite

/-! ### Box-generator Archimedeanness bridge to Putinar -/

section BoxArchimedean

/-- **Box-Generator Archimedeanness Theorem**: if a generator set `G ⊆ MvPolynomial σ ℝ` contains
lower and upper box constraints `X i - C (a i)` and `C (b i) - X i` for every coordinate `i : σ`,
then `AddSubmonoid.quadraticModuleClosure G` is an Archimedean quadratic module. -/
theorem isArchimedeanQuadraticModule_of_box_bounds {σ : Type*}
    {G : Set (MvPolynomial σ ℝ)} {a b : σ → ℝ}
    (ha : ∀ i, X i - C (a i) ∈ G) (hb : ∀ i, C (b i) - X i ∈ G) :
    (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule := by
  set M := AddSubmonoid.quadraticModuleClosure G
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have hC_mem : ∀ {r : ℝ}, 0 ≤ r → C r ∈ M := fun {r} hr ↦
    (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
      hM.sq_mem _
  have hC_mul : ∀ {r : ℝ}, 0 ≤ r → ∀ {f : MvPolynomial σ ℝ}, f ∈ M → C r * f ∈ M :=
    fun {r} hr {_} hf ↦
      (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
        hM.sq_mul_mem _ hf
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨hM, fun i ↦ ?_⟩
  let c : ℕ := max 1 (max ⌈-a i⌉₊ ⌈b i⌉₊)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast le_max_left 1 (max ⌈-a i⌉₊ ⌈b i⌉₊)
  have hca : -a i ≤ (c : ℝ) :=
    (Nat.le_ceil (-a i)).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hcb : b i ≤ (c : ℝ) :=
    (Nat.le_ceil (b i)).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hplus : C (c : ℝ) + X i ∈ M := by
    have hrew : C (c : ℝ) + X i = (X i - C (a i)) + C ((c : ℝ) + a i) := by
      rw [map_add]; ring
    rw [hrew]
    exact M.add_mem (AddSubmonoid.subset_quadraticModuleClosure G (ha i)) (hC_mem (by linarith))
  have hminus : C (c : ℝ) - X i ∈ M := by
    have hrew : C (c : ℝ) - X i = (C (b i) - X i) + C ((c : ℝ) - b i) := by
      rw [map_sub]; ring
    rw [hrew]
    exact M.add_mem (AddSubmonoid.subset_quadraticModuleClosure G (hb i)) (hC_mem (by linarith))
  let α : ℝ := 1 / (2 * (c : ℝ))
  have hα_nonneg : 0 ≤ α := by dsimp [α]; positivity
  have hα_mul : α * (2 * (c : ℝ)) = 1 := by
    dsimp [α]
    field_simp [hc_pos.ne']
  have hid : ((c ^ 2 : ℕ) : MvPolynomial σ ℝ) - X i ^ 2 =
      C α * ((C (c : ℝ) - X i) ^ 2 * (C (c : ℝ) + X i)) +
        C α * ((C (c : ℝ) + X i) ^ 2 * (C (c : ℝ) - X i)) := by
    have h1 : C α * (2 * C (c : ℝ)) = (1 : MvPolynomial σ ℝ) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_mul, hα_mul, map_one]
    have h2 : ((c ^ 2 : ℕ) : MvPolynomial σ ℝ) = C (c : ℝ) ^ 2 := by
      rw [Nat.cast_pow, map_natCast]
    rw [h2]
    calc C (c : ℝ) ^ 2 - X i ^ 2
        = 1 * (C (c : ℝ) ^ 2 - X i ^ 2) := (one_mul _).symm
      _ = C α * (2 * C (c : ℝ)) * (C (c : ℝ) ^ 2 - X i ^ 2) := by rw [h1]
      _ = C α * ((C (c : ℝ) - X i) ^ 2 * (C (c : ℝ) + X i)) +
            C α * ((C (c : ℝ) + X i) ^ 2 * (C (c : ℝ) - X i)) := by ring
  refine ⟨c ^ 2, hid ▸ M.add_mem (hC_mul hα_nonneg (hM.sq_mul_mem _ hplus))
    (hC_mul hα_nonneg (hM.sq_mul_mem _ hminus))⟩

/-- **Box-Constrained Putinar Membership**: over finitely many variables (`[Finite σ]`), if `G`
contains box constraints `X i - C (a i)` and `C (b i) - X i`, then every polynomial strictly
positive on `MvPolynomial.basicClosedSet G` belongs to `AddSubmonoid.quadraticModuleClosure G`. -/
theorem mem_quadraticModuleClosure_of_box_bounds_of_forall_eval_pos {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)} {a b : σ → ℝ}
    (ha : ∀ i, X i - C (a i) ∈ G) (hb : ∀ i, C (b i) - X i ∈ G)
    {f : MvPolynomial σ ℝ} (hf : ∀ x ∈ basicClosedSet G, 0 < eval x f) :
    f ∈ AddSubmonoid.quadraticModuleClosure G := by
  refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
    (isArchimedeanQuadraticModule_of_box_bounds ha hb) fun x hx ↦ ?_
  rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
  exact hf x hx

end BoxArchimedean

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: `X 0 ^ 2 + X 1 ^ 2` is a bounded-degree sum of
squares of half-degree `1`. -/
theorem isBoundedDegreeSOS_X_zero_sq_add_X_one_sq :
    IsBoundedDegreeSOS 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) :=
  (isBoundedDegreeSOS_sq (by simp)).add (isBoundedDegreeSOS_sq (by simp))

/-- Negative non-tautology witness on `Fin 2`: `-1` is never a bounded-degree sum of squares for
any half-degree `d : ℕ`. -/
theorem not_isBoundedDegreeSOS_neg_one (d : ℕ) :
    ¬ IsBoundedDegreeSOS d (-1 : MvPolynomial (Fin 2) ℝ) := by
  intro h
  have hev := h.eval_nonneg (fun _ ↦ 0)
  simp only [map_neg, map_one] at hev
  linarith

/-- Negative non-tautology witness on `Fin 2`: the coordinate polynomial `X 0` is never a
bounded-degree sum of squares for any half-degree `d : ℕ`. -/
theorem not_isBoundedDegreeSOS_X_zero (d : ℕ) :
    ¬ IsBoundedDegreeSOS d (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) := by
  intro h
  have hev := h.eval_nonneg ![-1, 0]
  simp only [eval_X, Matrix.cons_val_zero] at hev
  linarith

end Witnesses

end Optimization.SumOfSquares
