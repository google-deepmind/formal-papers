module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polyharmonic Spline Saddle-Point Systems, Interpolants, and Linear-Functional Weights

This module develops the linear-algebraic, functional-analytic, and numerical-integration theory of
polyharmonic spline (PHS) saddle-point interpolation augmented with multivariate polynomials of
total degree at most `deg` on `EuclideanSpace ℝ (Fin d)`:

1. **Polynomial unisolvency and stencil cardinality (`RadialBasis`)**: the predicate
   `IsPolyUnisolventOn d deg x` asserting triviality of the joint nodal kernel on
   `euclideanPolySubspace d deg`, reindexing and affine-automorphism invariance, and the sharp
   stencil cardinality lower bound $\binom{d + \mathrm{deg}}{\mathrm{deg}} \le |\iota|$.
2. **Polyharmonic saddle-point matrix system (`RadialBasis`)**: the polynomial evaluation matrix
   `polyEvalMatrix`, the kernel Gram matrix `phsKernelMatrix`, the symmetric block saddle-point
   matrix `phsSaddleMatrix`, block-system equivalences, unconditional singularity under
   non-unisolvency or insufficient cardinality, and the sharp invertibility characterization
   `IsUnit (phsSaddleMatrix d ℓ deg x) ↔ IsPolyUnisolventOn d deg x` for $\ell \ge 1$,
   $\lfloor \ell / 2 \rfloor \le \mathrm{deg}$, and pairwise distinct nodes `x`.
3. **Polyharmonic spline interpolant (`RadialBasis`)**: coefficient vector `phsCoeffs`,
   interpolant `polyharmonicInterpolant`, nodal interpolation, vanishing polynomial moments, exact
   reproduction of `euclideanPolySubspace d deg`, nodal congruence, linearity, global continuity
   and off-diagonal $C^\infty$ smoothness, and rigid-motion (isometry + translation) invariance.
4. **General linear-functional RBF weights and Bochner quadrature (`RadialBasis`)**: saddle-point
   linear-functional weights `rbfFunctionalWeights` and polynomial multipliers
   `rbfFunctionalPolyMultipliers`, the symmetry duality identity, exactness on
   `euclideanPolySubspace d deg` and on all PHS interpolants, and the Bochner set-integral
   specialization `rbfQuadratureWeights` (including exactness for constants:
   `∑ i, w i = μ.real E`).
5. **Non-vacuity and separation witnesses (`RadialBasis`)**: concrete unisolvent and collinear
   non-unisolvent node sets and an invertible PHS saddle-point matrix witness on nontrivial
   Euclidean spaces.

## Main declarations

* `RadialBasis.IsPolyUnisolventOn`, `RadialBasis.isPolyUnisolventOn_def`,
  `RadialBasis.isPolyUnisolventOn_iff`, `RadialBasis.isPolyUnisolventOn_congr_equiv`,
  `RadialBasis.isPolyUnisolventOn_comp_linearEquiv_add`,
  `RadialBasis.choose_le_card_of_isPolyUnisolventOn`.
* `RadialBasis.polyEvalMatrix`, `RadialBasis.phsKernelMatrix`, `RadialBasis.phsSaddleMatrix`,
  `RadialBasis.isSymm_phsKernelMatrix`, `RadialBasis.isSymm_phsSaddleMatrix`,
  `RadialBasis.phsSaddleMatrix_mulVec_iff`,
  `RadialBasis.not_isUnit_phsSaddleMatrix_of_not_isPolyUnisolventOn`,
  `RadialBasis.not_isUnit_phsSaddleMatrix_of_card_lt_choose`,
  `RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn`.
* `RadialBasis.phsCoeffs`, `RadialBasis.polyharmonicInterpolant`,
  `RadialBasis.phsSaddleMatrix_mulVec_phsCoeffs`, `RadialBasis.polyharmonicInterpolant_node`,
  `RadialBasis.sum_phsCoeffs_mul_monomial_eq_zero`,
  `RadialBasis.polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace`,
  `RadialBasis.polyharmonicInterpolant_congr_nodes`, `RadialBasis.polyharmonicInterpolant_zero`,
  `RadialBasis.polyharmonicInterpolant_add`, `RadialBasis.polyharmonicInterpolant_smul`,
  `RadialBasis.continuous_polyharmonicInterpolant`,
  `RadialBasis.contDiffAt_polyharmonicInterpolant`,
  `RadialBasis.polyharmonicInterpolant_comp_isometry_add`.
* `RadialBasis.rbfFunctionalWeights`, `RadialBasis.rbfFunctionalPolyMultipliers`,
  `RadialBasis.phsSaddleMatrix_mulVec_rbfFunctionalWeights`,
  `RadialBasis.sum_rbfFunctionalWeights_mul_eq`,
  `RadialBasis.sum_rbfFunctionalWeights_mul_monomial_eq`,
  `RadialBasis.sum_rbfFunctionalWeights_mul_eq_apply_polyharmonicInterpolant`,
  `RadialBasis.sum_rbfFunctionalWeights_mul_eq_of_mem_euclideanPolySubspace`,
  `RadialBasis.rbfQuadratureWeights`,
  `RadialBasis.sum_rbfQuadratureWeights_mul_eq_setIntegral_polyharmonicInterpolant`,
  `RadialBasis.sum_rbfQuadratureWeights_mul_eq_setIntegral_of_mem_euclideanPolySubspace`,
  `RadialBasis.sum_rbfQuadratureWeights_eq_measureReal`.
* Witnesses: `RadialBasis.isPolyUnisolventOn_fin_one_zero`,
  `RadialBasis.not_isPolyUnisolventOn_collinear_fin_two`,
  `RadialBasis.isUnit_phsSaddleMatrix_witness`.
-/

@[expose] public section

open MeasureTheory Set Function Matrix
open scoped Matrix

namespace RadialBasis

/-! ### 1. Polynomial Unisolvency and Stencil Cardinality Lower Bound -/

section Unisolvency

/-- A node family `x : ι → EuclideanSpace ℝ (Fin d)` is *unisolvent* for degree-`deg`
multivariate polynomials if the only polynomial in `euclideanPolySubspace d deg` vanishing at
every node `x i` is the zero polynomial. -/
def IsPolyUnisolventOn (d deg : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ p ∈ euclideanPolySubspace d deg, (∀ i, p (x i) = 0) → p = 0

/-- Definitional formula for `RadialBasis.IsPolyUnisolventOn`. -/
theorem isPolyUnisolventOn_def (d deg : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) :
    IsPolyUnisolventOn d deg x =
      (∀ p ∈ euclideanPolySubspace d deg, (∀ i, p (x i) = 0) → p = 0) := rfl

/-- Characterization of `RadialBasis.IsPolyUnisolventOn`. -/
@[simp, grind =]
theorem isPolyUnisolventOn_iff {d deg : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin d)} :
    IsPolyUnisolventOn d deg x ↔
      ∀ p ∈ euclideanPolySubspace d deg, (∀ i, p (x i) = 0) → p = 0 := Iff.rfl

/-- Polynomial unisolvency is invariant under reindexing the node family along an equivalence
`e : ι' ≃ ι`. -/
theorem isPolyUnisolventOn_congr_equiv {d deg : ℕ} {ι ι' : Type*} (e : ι' ≃ ι)
    {x : ι → EuclideanSpace ℝ (Fin d)} :
    IsPolyUnisolventOn d deg (x ∘ e) ↔ IsPolyUnisolventOn d deg x := by
  constructor
  · intro h p hp hvan
    exact h p hp fun i' ↦ hvan (e i')
  · intro h p hp hvan
    exact h p hp fun i ↦ by simpa [Function.comp_apply] using hvan (e.symm i)

/-- **Affine invariance of polynomial unisolvency**: transforming a node family by an invertible
affine map $x_i \mapsto A x_i + b$ preserves unisolvency for `euclideanPolySubspace d deg`. -/
theorem isPolyUnisolventOn_comp_linearEquiv_add {d deg : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    IsPolyUnisolventOn d deg (fun i ↦ A (x i) + b) ↔ IsPolyUnisolventOn d deg x := by
  constructor
  · intro h p hp hvan
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p (A.symm y + (-A.symm b))
    have hq_mem : q ∈ euclideanPolySubspace d deg :=
      comp_linearMap_add_mem_euclideanPolySubspace hp A.symm.toLinearMap (-A.symm b)
    have hq_van : ∀ i, q (A (x i) + b) = 0 := fun i ↦ by
      simp only [q, map_add, LinearEquiv.symm_apply_apply, add_neg_cancel_right]
      exact hvan i
    have hq0 : q = 0 := h q hq_mem hq_van
    ext y
    have hy := congrFun hq0 (A y + b)
    simpa only [q, map_add, LinearEquiv.symm_apply_apply, add_neg_cancel_right,
      Pi.zero_apply] using hy
  · intro h p hp hvan
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p (A y + b)
    have hq_mem : q ∈ euclideanPolySubspace d deg :=
      comp_linearMap_add_mem_euclideanPolySubspace hp A.toLinearMap b
    have hq0 : q = 0 := h q hq_mem hvan
    ext y
    have hy := congrFun hq0 (A.symm (y - b))
    simpa only [q, LinearEquiv.apply_symm_apply, sub_add_cancel, Pi.zero_apply] using hy

/-- **Stencil cardinality lower bound**: any finite node family unisolvent for
`euclideanPolySubspace d deg` has at least $\binom{d + \mathrm{deg}}{\mathrm{deg}}$ nodes. -/
theorem choose_le_card_of_isPolyUnisolventOn {d deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (huni : IsPolyUnisolventOn d deg x) :
    (d + deg).choose deg ≤ Fintype.card ι := by
  have : FiniteDimensional ℝ (euclideanPolySubspace d deg) :=
    Module.Finite.of_basis (euclideanPolyBasis d deg)
  let ev : euclideanPolySubspace d deg →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun p i ↦ (p : EuclideanSpace ℝ (Fin d) → ℝ) (x i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev :=
    (injective_iff_map_eq_zero ev).mpr fun p hp ↦
      Subtype.ext (huni p.val p.property fun i ↦ congrFun hp i)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_euclideanPolySubspace, Module.finrank_pi] at hle

end Unisolvency

/-! ### 2. Polyharmonic Saddle-Point Matrix System -/

section SaddleMatrix

/-- The multivariate polynomial evaluation (Vandermonde) matrix $P_{i,\alpha} = x_i^\alpha$ for
nodes `x : ι → EuclideanSpace ℝ (Fin d)` and multi-indices
`α : MvPolynomial.PrincipalLattice d deg`. -/
def polyEvalMatrix (d deg : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix ι (MvPolynomial.PrincipalLattice d deg) ℝ :=
  Matrix.of fun i α ↦ euclideanMonomial d α.val (x i)

/-- Definitional formula for `RadialBasis.polyEvalMatrix`. -/
theorem polyEvalMatrix_def (d deg : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) :
    polyEvalMatrix d deg x = Matrix.of fun i α ↦ euclideanMonomial d α.val (x i) := rfl

/-- Entry formula for `RadialBasis.polyEvalMatrix`. -/
@[simp, grind =]
theorem polyEvalMatrix_apply (d deg : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) (α : MvPolynomial.PrincipalLattice d deg) :
    polyEvalMatrix d deg x i α = euclideanMonomial d α.val (x i) := rfl

/-- The polyharmonic spline kernel Gram matrix $A_{i,j} = \Phi_\ell(x_i, x_j)$. -/
noncomputable def phsKernelMatrix (ℓ : ℕ) {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ polyharmonicKernel ℓ (x i) (x j)

/-- Definitional formula for `RadialBasis.phsKernelMatrix`. -/
theorem phsKernelMatrix_def (ℓ : ℕ) {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    phsKernelMatrix ℓ x = Matrix.of fun i j ↦ polyharmonicKernel ℓ (x i) (x j) := rfl

/-- Entry formula for `RadialBasis.phsKernelMatrix`. -/
@[simp, grind =]
theorem phsKernelMatrix_apply (ℓ : ℕ) {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    phsKernelMatrix ℓ x i j = polyharmonicKernel ℓ (x i) (x j) := rfl

/-- The augmented polyharmonic spline saddle-point block matrix
$\begin{pmatrix} A & P \\ P^\top & 0 \end{pmatrix}$ of size $(|\iota| + Q) \times (|\iota| + Q)$
where $Q = \binom{d + \mathrm{deg}}{\mathrm{deg}}$. -/
noncomputable def phsSaddleMatrix (d ℓ deg : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (ι ⊕ MvPolynomial.PrincipalLattice d deg)
      (ι ⊕ MvPolynomial.PrincipalLattice d deg) ℝ :=
  Matrix.fromBlocks (phsKernelMatrix ℓ x) (polyEvalMatrix d deg x) (polyEvalMatrix d deg x)ᵀ 0

/-- Definitional formula for `RadialBasis.phsSaddleMatrix`. -/
theorem phsSaddleMatrix_def (d ℓ deg : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) :
    phsSaddleMatrix d ℓ deg x =
      Matrix.fromBlocks (phsKernelMatrix ℓ x) (polyEvalMatrix d deg x)
        (polyEvalMatrix d deg x)ᵀ 0 := rfl

/-- Symmetry of the polyharmonic spline kernel Gram matrix. -/
theorem isSymm_phsKernelMatrix (ℓ : ℕ) {d : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (phsKernelMatrix ℓ x).IsSymm := by
  ext i j
  exact polyharmonicKernel_symm ℓ (x j) (x i)

/-- Symmetry of the augmented polyharmonic spline saddle-point block matrix. -/
theorem isSymm_phsSaddleMatrix (d ℓ deg : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (phsSaddleMatrix d ℓ deg x).IsSymm := by
  rw [phsSaddleMatrix_def]
  exact Matrix.IsSymm.fromBlocks (isSymm_phsKernelMatrix ℓ x) rfl Matrix.isSymm_zero

/-- Block-system expansion for multiplying `phsSaddleMatrix d ℓ deg x` by `Sum.elim c a` with an
arbitrary right-hand side `Sum.elim rhs₁ rhs₂`. -/
theorem phsSaddleMatrix_mulVec_eq_iff {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    {c rhs₁ : ι → ℝ} {a rhs₂ : MvPolynomial.PrincipalLattice d deg → ℝ} :
    phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim c a = Sum.elim rhs₁ rhs₂ ↔
      (∀ i, ∑ j, c j * polyharmonicKernel ℓ (x i) (x j) +
          ∑ α, a α * euclideanMonomial d α.val (x i) = rhs₁ i) ∧
        (∀ α, ∑ j, c j * euclideanMonomial d α.val (x j) = rhs₂ α) := by
  rw [phsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have hL : (Sum.elim c a) ∘ Sum.inl = c := funext fun _ ↦ rfl
  have hR : (Sum.elim c a) ∘ Sum.inr = a := funext fun _ ↦ rfl
  rw [hL, hR]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · have hi := congrFun h (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, phsKernelMatrix_apply,
        polyEvalMatrix_apply] at hi
      simpa only [mul_comm] using hi
    · have hα := congrFun h (Sum.inr α)
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        polyEvalMatrix_apply] at hα
      simpa only [mul_comm] using hα
  · rintro ⟨h1, h2⟩
    ext k
    cases k with
    | inl i =>
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, phsKernelMatrix_apply,
        polyEvalMatrix_apply]
      simpa only [mul_comm] using h1 i
    | inr α =>
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        polyEvalMatrix_apply]
      simpa only [mul_comm] using h2 α

/-- Block-system characterization of the homogeneous-moment saddle-point equation
`phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim c a = Sum.elim f 0`. -/
theorem phsSaddleMatrix_mulVec_iff {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    {c f : ι → ℝ} {a : MvPolynomial.PrincipalLattice d deg → ℝ} :
    phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim c a = Sum.elim f 0 ↔
      (∀ i, ∑ j, c j * polyharmonicKernel ℓ (x i) (x j) +
          ∑ α, a α * euclideanMonomial d α.val (x i) = f i) ∧
        (∀ α : MvPolynomial.PrincipalLattice d deg,
          ∑ j, c j * euclideanMonomial d α.val (x j) = 0) :=
  phsSaddleMatrix_mulVec_eq_iff

/-- Expansion of a polynomial `p ∈ euclideanPolySubspace d deg` in the canonical monomial basis
`euclideanPolyBasis d deg`. -/
private lemma eq_sum_euclideanPolyBasis_repr {d deg : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ α : MvPolynomial.PrincipalLattice d deg,
      (euclideanPolyBasis d deg).repr ⟨p, hp⟩ α * euclideanMonomial d α.val z = p z := by
  have hfun : (∑ α : MvPolynomial.PrincipalLattice d deg,
      (euclideanPolyBasis d deg).repr ⟨p, hp⟩ α • euclideanMonomial d α.val) = p := by
    have h := congrArg (Submodule.subtype (euclideanPolySubspace d deg))
      ((euclideanPolyBasis d deg).sum_repr ⟨p, hp⟩)
    simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis] using h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hfun z

/-- Any linear combination of monomials of degree at most `deg` lies in
`euclideanPolySubspace d deg`. -/
private lemma sum_mul_euclideanMonomial_mem {d deg : ℕ}
    (a : MvPolynomial.PrincipalLattice d deg → ℝ) :
    (fun u ↦ ∑ α, a α * euclideanMonomial d α.val u) ∈ euclideanPolySubspace d deg := by
  have hfun : (fun u ↦ ∑ α, a α * euclideanMonomial d α.val u) =
      ∑ α : MvPolynomial.PrincipalLattice d deg, a α • euclideanMonomial d α.val := by
    ext u; simp [Finset.sum_apply]
  rw [hfun]
  exact (euclideanPolySubspace d deg).sum_mem fun α _ ↦
    (euclideanPolySubspace d deg).smul_mem (a α)
        (euclideanMonomial_mem_euclideanPolySubspace α.property)

/-- If weights `c : ι → ℝ` annihilate every monomial of degree at most `deg` at nodes `x`, then
they annihilate the entire polynomial subspace `euclideanPolySubspace d deg`. -/
private lemma sum_mul_eq_zero_of_monomials {d deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hmon : ∀ α : MvPolynomial.PrincipalLattice d deg,
      ∑ i, c i * euclideanMonomial d α.val (x i) = 0)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d deg) :
    ∑ i, c i * q (x i) = 0 := by
  have hq_exp : ∀ i, q (x i) = ∑ α,
      (euclideanPolyBasis d deg).repr ⟨q, hq⟩ α * euclideanMonomial d α.val (x i) :=
    fun i ↦ (eq_sum_euclideanPolyBasis_repr hq (x i)).symm
  calc
    ∑ i, c i * q (x i) =
        ∑ i, ∑ α, c i * ((euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
          euclideanMonomial d α.val (x i)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hq_exp i, Finset.mul_sum]
    _ = ∑ α, (euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
          ∑ i, c i * euclideanMonomial d α.val (x i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by simp [hmon]

/-- **Unconditional singularity under non-unisolvency**: if `x` is not unisolvent for
`euclideanPolySubspace d deg`, then `phsSaddleMatrix d ℓ deg x` is not a unit (for every
order `ℓ` and degree `deg`). -/
theorem not_isUnit_phsSaddleMatrix_of_not_isPolyUnisolventOn {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hnot : ¬ IsPolyUnisolventOn d deg x) :
    ¬ IsUnit (phsSaddleMatrix d ℓ deg x) := by
  rw [isPolyUnisolventOn_iff] at hnot
  push Not at hnot
  obtain ⟨p, hp, hvan, hpne⟩ := hnot
  let a : MvPolynomial.PrincipalLattice d deg → ℝ := (euclideanPolyBasis d deg).repr ⟨p, hp⟩
  have hmul : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim (0 : ι → ℝ) a = 0 := by
    rw [show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
        Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
      by ext k; cases k <;> rfl]
    rw [phsSaddleMatrix_mulVec_iff]
    refine ⟨fun i ↦ ?_, fun α ↦ by simp⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact (eq_sum_euclideanPolyBasis_repr hp (x i)).trans (hvan i)
  have hne : Sum.elim (0 : ι → ℝ) a ≠ 0 := by
    intro h0
    have ha0 : a = 0 := funext fun α ↦ congrFun h0 (Sum.inr α)
    apply hpne
    ext z
    rw [← eq_sum_euclideanPolyBasis_repr hp z]
    change ∑ α, a α * euclideanMonomial d α.val z = 0
    simp [ha0]
  intro hunit
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  exact hne (hinj (by rw [hmul, Matrix.mulVec_zero]))

/-- **Cardinality obstruction to invertibility**: if fewer than
$\binom{d + \mathrm{deg}}{\mathrm{deg}}$ nodes are used, then `phsSaddleMatrix d ℓ deg x` is
singular. -/
theorem not_isUnit_phsSaddleMatrix_of_card_lt_choose {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hlt : Fintype.card ι < (d + deg).choose deg) :
    ¬ IsUnit (phsSaddleMatrix d ℓ deg x) :=
  not_isUnit_phsSaddleMatrix_of_not_isPolyUnisolventOn fun huni ↦
    hlt.not_ge (choose_le_card_of_isPolyUnisolventOn huni)

/-- **Sharp invertibility characterization of the polyharmonic saddle-point matrix**: for every
polyharmonic order $\ell \ge 1$, polynomial degree $\mathrm{deg} \ge \lfloor \ell / 2 \rfloor$,
and pairwise distinct finite node family `x`, `phsSaddleMatrix d ℓ deg x` is invertible if and
only if `x` is unisolvent for `euclideanPolySubspace d deg`. -/
theorem isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    IsUnit (phsSaddleMatrix d ℓ deg x) ↔ IsPolyUnisolventOn d deg x := by
  refine ⟨fun hunit ↦ by_contra fun hnot ↦
    not_isUnit_phsSaddleMatrix_of_not_isPolyUnisolventOn hnot hunit, fun huni ↦ ?_⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix d ℓ deg x))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : phsSaddleMatrix d ℓ deg x *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let c : ι → ℝ := fun i ↦ v (Sum.inl i)
  let a : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ v (Sum.inr α)
  have hv_elim : v = Sum.elim c a := by ext k; cases k <;> rfl
  rw [hv_elim, show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
      Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
    by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff] at hv0
  obtain ⟨h1, h2⟩ := hv0
  let s : ℝ := (-1 : ℝ) ^ (ℓ / 2 + 1)
  have hs_sq : s * s = 1 := by
    dsimp [s]; rw [← mul_pow]; norm_num
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs_sq; exact zero_ne_one hs_sq
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eQ : Fin (Fintype.card (MvPolynomial.PrincipalLattice d deg)) ≃
      MvPolynomial.PrincipalLattice d deg :=
    (Fintype.equivFin (MvPolynomial.PrincipalLattice d deg)).symm
  let bFin : Module.Basis (Fin (Fintype.card (MvPolynomial.PrincipalLattice d deg))) ℝ
      (euclideanPolySubspace d deg) :=
    (euclideanPolyBasis d deg).reindex eQ.symm
  have hx' : Function.Injective (x ∘ eι) := hx.comp eι.injective
  have huni' : ∀ p ∈ euclideanPolySubspace d deg, (∀ k, p ((x ∘ eι) k) = 0) → p = 0 :=
    (isPolyUnisolventOn_congr_equiv eι).mpr huni
  have huniq := Matrix.existsUnique_cpdSaddlePoint
    (isStrictlyCPD_signedPolyharmonicKernel (d := d) hℓ hdeg) bFin hx' huni' 0
  have hsol :
      (∀ k, ∑ j, (s * c (eι j)) * signedPolyharmonicKernel ℓ (x (eι k)) (x (eι j)) +
          ∑ l, a (eQ l) * (bFin l : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι k)) = 0) ∧
        (∀ l, ∑ j, (s * c (eι j)) *
          (bFin l : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι j)) = 0) := by
    refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
    · have hsum1 : ∑ j, (s * c (eι j)) * signedPolyharmonicKernel ℓ (x (eι k)) (x (eι j)) =
          ∑ j : ι, c j * polyharmonicKernel ℓ (x (eι k)) (x j) := by
        rw [Fintype.sum_equiv eι _ (fun j ↦ c j * polyharmonicKernel ℓ (x (eι k)) (x j))]
        intro j
        rw [signedPolyharmonicKernel_def]
        calc
          (s * c (eι j)) * (s * polyharmonicKernel ℓ (x (eι k)) (x (eι j)))
              = (s * s) * (c (eι j) * polyharmonicKernel ℓ (x (eι k)) (x (eι j))) := by ring
          _ = c (eι j) * polyharmonicKernel ℓ (x (eι k)) (x (eι j)) := by rw [hs_sq, one_mul]
      have hsum2 : ∑ l, a (eQ l) * (bFin l : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι k)) =
          ∑ α, a α * euclideanMonomial d α.val (x (eι k)) := by
        rw [Fintype.sum_equiv eQ _ (fun α ↦ a α * euclideanMonomial d α.val (x (eι k)))]
        intro l
        simp [bFin, Module.Basis.reindex_apply, coe_euclideanPolyBasis]
      rw [hsum1, hsum2]
      exact h1 (eι k)
    · have hsum :
          ∑ j, (s * c (eι j)) * (bFin l : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι j)) =
            s * ∑ j : ι, c j * euclideanMonomial d (eQ l).val (x j) := by
        rw [Finset.mul_sum,
          Fintype.sum_equiv eι _ (fun j ↦ s * (c j * euclideanMonomial d (eQ l).val (x j)))]
        intro j
        simp only [bFin, Module.Basis.reindex_apply, Equiv.symm_symm, coe_euclideanPolyBasis]
        ring
      rw [hsum, h2 (eQ l), mul_zero]
  have hzero_sol :
      (∀ k, ∑ j, (0 : ℝ) * signedPolyharmonicKernel ℓ (x (eι k)) (x (eι j)) +
          ∑ l, (0 : ℝ) * (bFin l : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι k)) = 0) ∧
        (∀ l, ∑ j, (0 : ℝ) * (bFin l : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι j)) = 0) :=
    ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  have heq : ((fun j ↦ s * c (eι j)), fun l ↦ a (eQ l)) = (0, 0) :=
    huniq.unique hsol hzero_sol
  have hc0 : ∀ i : ι, c i = 0 := fun i ↦ by
    have hsi : s * c i = 0 := by
      simpa using congrFun (congrArg Prod.fst heq) (eι.symm i)
    exact (mul_eq_zero.mp hsi).resolve_left hs_ne
  have ha0 : ∀ α : MvPolynomial.PrincipalLattice d deg, a α = 0 := fun α ↦ by
    simpa using congrFun (congrArg Prod.snd heq) (eQ.symm α)
  rw [hv_elim]
  ext k
  cases k with
  | inl i => exact hc0 i
  | inr α => exact ha0 α

end SaddleMatrix

/-! ### 3. Polyharmonic Spline Interpolant -/

section Interpolant

/-- The augmented coefficient vector `(c, a) = M⁻¹ *ᵥ (f ∘ x, 0)` solving the polyharmonic
spline saddle-point system for `f` at nodes `x`. -/
noncomputable def phsCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ :=
  (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim (fun i ↦ f (x i)) 0

/-- Definitional formula for `RadialBasis.phsCoeffs`. -/
theorem phsCoeffs_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    phsCoeffs d ℓ deg x f =
      (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim (fun i ↦ f (x i)) 0 := rfl

/-- The polyharmonic spline interpolant
$s_f(z) = \sum_{i \in \iota} c_i \Phi_\ell(z, x_i) + \sum_{\alpha} a_\alpha z^\alpha$
associated to `phsCoeffs d ℓ deg x f`. -/
noncomputable def polyharmonicInterpolant (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, phsCoeffs d ℓ deg x f (Sum.inl i) * polyharmonicKernel ℓ z (x i) +
    ∑ α, phsCoeffs d ℓ deg x f (Sum.inr α) * euclideanMonomial d α.val z

/-- Definitional formula for `RadialBasis.polyharmonicInterpolant`. -/
theorem polyharmonicInterpolant_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x f z =
      ∑ i, phsCoeffs d ℓ deg x f (Sum.inl i) * polyharmonicKernel ℓ z (x i) +
        ∑ α, phsCoeffs d ℓ deg x f (Sum.inr α) * euclideanMonomial d α.val z := rfl

/-- When `phsSaddleMatrix d ℓ deg x` is invertible, `phsCoeffs d ℓ deg x f` solves the
saddle-point linear system with data `Sum.elim (f ∘ x) 0`. -/
theorem phsSaddleMatrix_mulVec_phsCoeffs {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    phsSaddleMatrix d ℓ deg x *ᵥ phsCoeffs d ℓ deg x f = Sum.elim (fun i ↦ f (x i)) 0 := by
  rw [phsCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Uniqueness of the polyharmonic saddle-point coefficient vector when
`IsUnit (phsSaddleMatrix d ℓ deg x)`. -/
theorem phsCoeffs_eq_of_mulVec_eq {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ}
    (hv : phsSaddleMatrix d ℓ deg x *ᵥ v = Sum.elim (fun i ↦ f (x i)) 0) :
    v = phsCoeffs d ℓ deg x f :=
  Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (hv.trans (phsSaddleMatrix_mulVec_phsCoeffs hunit f).symm)

/-- **Exact nodal interpolation**: when `phsSaddleMatrix d ℓ deg x` is invertible,
`polyharmonicInterpolant d ℓ deg x f` matches `f` at every node `x i`. -/
theorem polyharmonicInterpolant_node {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : ι) :
    polyharmonicInterpolant d ℓ deg x f (x i) = f (x i) := by
  have h := phsSaddleMatrix_mulVec_phsCoeffs hunit f
  have helim : phsCoeffs d ℓ deg x f =
      Sum.elim (fun j ↦ phsCoeffs d ℓ deg x f (Sum.inl j))
        (fun α ↦ phsCoeffs d ℓ deg x f (Sum.inr α)) := by ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at h; exact h.1 i

/-- **Vanishing polynomial moments**: when `phsSaddleMatrix d ℓ deg x` is invertible, the radial
coefficients of `phsCoeffs d ℓ deg x f` annihilate every monomial of degree at most `deg`. -/
theorem sum_phsCoeffs_mul_monomial_eq_zero {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : MvPolynomial.PrincipalLattice d deg) :
    ∑ i, phsCoeffs d ℓ deg x f (Sum.inl i) * euclideanMonomial d α.val (x i) = 0 := by
  have h := phsSaddleMatrix_mulVec_phsCoeffs hunit f
  have helim : phsCoeffs d ℓ deg x f =
      Sum.elim (fun j ↦ phsCoeffs d ℓ deg x f (Sum.inl j))
        (fun β ↦ phsCoeffs d ℓ deg x f (Sum.inr β)) := by ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at h; exact h.2 α

/-- **Exact polynomial reproduction**: when `phsSaddleMatrix d ℓ deg x` is invertible, every
polynomial `p ∈ euclideanPolySubspace d deg` is reproduced identically by
`polyharmonicInterpolant d ℓ deg x p`. -/
theorem polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x p z = p z := by
  let a : MvPolynomial.PrincipalLattice d deg → ℝ := (euclideanPolyBasis d deg).repr ⟨p, hp⟩
  have hsol : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim (0 : ι → ℝ) a =
      Sum.elim (fun i ↦ p (x i)) 0 := by
    rw [phsSaddleMatrix_mulVec_iff]
    refine ⟨fun i ↦ ?_, fun _ ↦ by simp⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact eq_sum_euclideanPolyBasis_repr hp (x i)
  have hcoeffs : Sum.elim (0 : ι → ℝ) a = phsCoeffs d ℓ deg x p :=
    phsCoeffs_eq_of_mulVec_eq hunit hsol
  rw [polyharmonicInterpolant_def, ← hcoeffs]
  simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  exact eq_sum_euclideanPolyBasis_repr hp z

/-- Specialization of nodal interpolation under the Micchelli--Duchon hypotheses
`0 < ℓ`, `ℓ / 2 ≤ deg`, `Function.Injective x`, and `IsPolyUnisolventOn d deg x`. -/
theorem polyharmonicInterpolant_node_of_isPolyUnisolventOn {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : IsPolyUnisolventOn d deg x) (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : ι) :
    polyharmonicInterpolant d ℓ deg x f (x i) = f (x i) :=
  polyharmonicInterpolant_node
    ((isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn hℓ hdeg hx).mpr huni) f i

/-- Specialization of polynomial reproduction under the Micchelli--Duchon hypotheses. -/
theorem polyharmonicInterpolant_eq_of_mem_of_isPolyUnisolventOn {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : IsPolyUnisolventOn d deg x) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg) (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x p z = p z :=
  polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace
    ((isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn hℓ hdeg hx).mpr huni) hp z

/-- **Nodal data congruence**: `polyharmonicInterpolant` depends on `f` only through its nodal
values `f (x i)`. -/
theorem polyharmonicInterpolant_congr_nodes {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : ∀ i, f (x i) = g (x i))
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x f z = polyharmonicInterpolant d ℓ deg x g z := by
  have hdata : (fun i ↦ f (x i)) = fun i ↦ g (x i) := funext hfg
  simp only [polyharmonicInterpolant_def, phsCoeffs_def, hdata]

/-- Linearity of `phsCoeffs` at zero. -/
@[simp, grind =]
theorem phsCoeffs_zero (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) : phsCoeffs d ℓ deg x 0 = 0 := by
  rw [phsCoeffs_def, show Sum.elim (fun i ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) (x i))
      (0 : MvPolynomial.PrincipalLattice d deg → ℝ) = 0 from by ext k; cases k <;> rfl,
    Matrix.mulVec_zero]

/-- Additivity of `phsCoeffs` in the data function. -/
theorem phsCoeffs_add (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    phsCoeffs d ℓ deg x (f + g) = phsCoeffs d ℓ deg x f + phsCoeffs d ℓ deg x g := by
  rw [phsCoeffs_def, phsCoeffs_def, phsCoeffs_def, ← Matrix.mulVec_add]
  congr 1; ext k; cases k <;> simp

/-- Homogeneity of `phsCoeffs` in the data function. -/
theorem phsCoeffs_smul (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    phsCoeffs d ℓ deg x (r • f) = r • phsCoeffs d ℓ deg x f := by
  rw [phsCoeffs_def, phsCoeffs_def, ← Matrix.mulVec_smul]
  congr 1; ext k; cases k <;> simp

/-- The polyharmonic spline interpolant of the zero function is identically zero. -/
@[simp, grind =]
theorem polyharmonicInterpolant_zero (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x 0 z = 0 := by simp [polyharmonicInterpolant_def]

/-- Additivity of `polyharmonicInterpolant` in the data function. -/
theorem polyharmonicInterpolant_add (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x (f + g) z =
      polyharmonicInterpolant d ℓ deg x f z + polyharmonicInterpolant d ℓ deg x g z := by
  simp only [polyharmonicInterpolant_def, phsCoeffs_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

/-- Homogeneity of `polyharmonicInterpolant` in the data function. -/
theorem polyharmonicInterpolant_smul (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x (r • f) z =
      r * polyharmonicInterpolant d ℓ deg x f z := by
  simp only [polyharmonicInterpolant_def, phsCoeffs_smul, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

/-- **Global continuity**: for every order $\ell \ge 1$, the polyharmonic spline interpolant
`polyharmonicInterpolant d ℓ deg x f` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_polyharmonicInterpolant {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hℓ : 0 < ℓ) (x : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (polyharmonicInterpolant d ℓ deg x f) := by
  unfold polyharmonicInterpolant
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
    exact (continuous_polyharmonicKernel hℓ).comp (continuous_id.prodMk continuous_const)
  · refine continuous_finsetSum Finset.univ fun α _ ↦ continuous_const.mul ?_
    exact (contDiff_euclideanMonomial d α.val 0).continuous

/-- **Off-node $C^n$ regularity**: at any point `z ∉ Set.range x`, `polyharmonicInterpolant` is
$C^n$-smooth for every regularity order `n` (in particular $C^\infty$). -/
theorem contDiffAt_polyharmonicInterpolant {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : WithTop ℕ∞) (x : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ Set.range x) :
    ContDiffAt ℝ n (polyharmonicInterpolant d ℓ deg x f) z := by
  unfold polyharmonicInterpolant
  refine ContDiffAt.add ?_ ?_
  · refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_
    exact contDiffAt_polyharmonicKernel ℓ n (fun h ↦ hz ⟨i, h.symm⟩)
  · refine ContDiffAt.sum fun α _ ↦ contDiffAt_const.mul ?_
    exact (contDiff_euclideanMonomial d α.val n).contDiffAt

/-- Rigid-motion invariance of invertibility of `phsSaddleMatrix d ℓ deg x`. -/
private lemma isUnit_phsSaddleMatrix_comp_isometry_add {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    IsUnit (phsSaddleMatrix d ℓ deg (fun i ↦ Q (x i) + b)) := by
  let x' : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ Q (x i) + b
  have hker_iso : ∀ u v : EuclideanSpace ℝ (Fin d),
      polyharmonicKernel ℓ (Q u + b) (Q v + b) = polyharmonicKernel ℓ u v := fun u v ↦ by
    rw [polyharmonicKernel_def, polyharmonicKernel_def, add_sub_add_right_eq_sub, ← map_sub,
      Q.norm_map]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix d ℓ deg x'))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : phsSaddleMatrix d ℓ deg x' *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let cv : ι → ℝ := fun i ↦ v (Sum.inl i)
  let av : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ v (Sum.inr α)
  have hv_elim : v = Sum.elim cv av := by ext k; cases k <;> rfl
  rw [hv_elim, show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
      Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
    by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff] at hv0
  let qv : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∑ α, av α * euclideanMonomial d α.val y
  have hqv_back_mem : (fun u ↦ qv (Q u + b)) ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace (sum_mul_euclideanMonomial_mem av)
      Q.toLinearEquiv.toLinearMap b
  let av_back : MvPolynomial.PrincipalLattice d deg → ℝ :=
    (euclideanPolyBasis d deg).repr ⟨fun u ↦ qv (Q u + b), hqv_back_mem⟩
  have hback0 : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim cv av_back = 0 := by
    rw [show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
        Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
      by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff]
    refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · have h1i := hv0.1 i
      simp only [x', hker_iso] at h1i
      rw [eq_sum_euclideanPolyBasis_repr hqv_back_mem (x i)]; exact h1i
    · have hmem : (fun y ↦ euclideanMonomial d α.val (Q.symm y + (-Q.symm b))) ∈
          euclideanPolySubspace d deg :=
        comp_linearMap_add_mem_euclideanPolySubspace
          (euclideanMonomial_mem_euclideanPolySubspace α.property) Q.symm.toLinearEquiv.toLinearMap
          (-Q.symm b)
      simpa [x'] using sum_mul_eq_zero_of_monomials hv0.2 hmem
  have hpull0 : Sum.elim cv av_back = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hback0, Matrix.mulVec_zero])
  have hcv0 : cv = 0 := funext fun i ↦ congrFun hpull0 (Sum.inl i)
  have hav_back0 : av_back = 0 := funext fun α ↦ congrFun hpull0 (Sum.inr α)
  have hqv0 : qv = 0 := by
    ext y
    have hback_val : qv (Q (Q.symm (y - b)) + b) = 0 := by
      rw [← eq_sum_euclideanPolyBasis_repr hqv_back_mem (Q.symm (y - b))]
      change ∑ α, av_back α * euclideanMonomial d α.val (Q.symm (y - b)) = 0
      simp [hav_back0]
    simpa using hback_val
  have hav0 : av = 0 := by
    have hlin : ∑ α : MvPolynomial.PrincipalLattice d deg,
        av α • euclideanMonomial d α.val = 0 := by
      ext y; simpa [qv, Finset.sum_apply] using congrFun hqv0 y
    exact funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_euclideanMonomial d deg) av hlin)
  rw [hv_elim, hcv0, hav0]; ext k; cases k <;> rfl

/-- **Rigid-motion invariance**: for any linear isometry equivalence `Q` on
`EuclideanSpace ℝ (Fin d)` and translation `b`, if `phsSaddleMatrix d ℓ deg x` is invertible,
then the polyharmonic spline interpolant commutes with the rigid motion $y \mapsto Q y + b$:
$s_{\tilde{x}, \tilde{f}}(Q z + b) = s_{x, f}(z)$ where $\tilde{x}_i = Q x_i + b$ and
$\tilde{f}(y) = f(Q^{-1}(y - b))$. -/
theorem polyharmonicInterpolant_comp_isometry_add {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg (fun i ↦ Q (x i) + b)
        (fun y ↦ f (Q.symm (y - b))) (Q z + b) =
      polyharmonicInterpolant d ℓ deg x f z := by
  let x' : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ Q (x i) + b
  let f' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f (Q.symm (y - b))
  have hker_iso : ∀ u v : EuclideanSpace ℝ (Fin d),
      polyharmonicKernel ℓ (Q u + b) (Q v + b) = polyharmonicKernel ℓ u v := fun u v ↦ by
    rw [polyharmonicKernel_def, polyharmonicKernel_def, add_sub_add_right_eq_sub, ← map_sub,
      Q.norm_map]
  let c : ι → ℝ := fun i ↦ phsCoeffs d ℓ deg x f (Sum.inl i)
  let a : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun α ↦ phsCoeffs d ℓ deg x f (Sum.inr α)
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ α, a α * euclideanMonomial d α.val u
  let p' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p (Q.symm y + (-Q.symm b))
  have hp'_mem : p' ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace (sum_mul_euclideanMonomial_mem a)
      Q.symm.toLinearEquiv.toLinearMap (-Q.symm b)
  let a' : MvPolynomial.PrincipalLattice d deg → ℝ :=
    (euclideanPolyBasis d deg).repr ⟨p', hp'_mem⟩
  have hp'_eval : ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ α, a' α * euclideanMonomial d α.val (Q u + b) = p u := fun u ↦ by
    rw [eq_sum_euclideanPolyBasis_repr hp'_mem (Q u + b)]; simp [p']
  have hsol_orig := phsSaddleMatrix_mulVec_phsCoeffs hunit f
  have helim_orig : phsCoeffs d ℓ deg x f = Sum.elim c a := by ext k; cases k <;> rfl
  rw [helim_orig, phsSaddleMatrix_mulVec_iff] at hsol_orig
  have hsol' :
      phsSaddleMatrix d ℓ deg x' *ᵥ Sum.elim c a' = Sum.elim (fun i ↦ f' (x' i)) 0 := by
    rw [phsSaddleMatrix_mulVec_iff]
    refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · simp only [x', f', hker_iso, hp'_eval (x i), add_sub_cancel_right,
        LinearIsometryEquiv.symm_apply_apply]
      exact hsol_orig.1 i
    · have hmem : (fun u ↦ euclideanMonomial d α.val (Q u + b)) ∈ euclideanPolySubspace d deg :=
        comp_linearMap_add_mem_euclideanPolySubspace
          (euclideanMonomial_mem_euclideanPolySubspace α.property) Q.toLinearEquiv.toLinearMap b
      exact sum_mul_eq_zero_of_monomials hsol_orig.2 hmem
  have hcoeffs' : Sum.elim c a' = phsCoeffs d ℓ deg x' f' :=
    phsCoeffs_eq_of_mulVec_eq (isUnit_phsSaddleMatrix_comp_isometry_add hunit Q b) hsol'
  change polyharmonicInterpolant d ℓ deg x' f' (Q z + b) =
    polyharmonicInterpolant d ℓ deg x f z
  rw [polyharmonicInterpolant_def, ← hcoeffs', polyharmonicInterpolant_def]
  simp only [Sum.elim_inl, Sum.elim_inr, x', hker_iso, hp'_eval z, p, c, a]

end Interpolant

/-! ### 4. General Linear-Functional RBF Weights and Bochner Quadrature Weights -/

section FunctionalWeights

/-- The RBF weights $w \in \mathbb{R}^\iota$ approximating a linear functional $L$ from its kernel
moments `mΦ i = L (Φ_ℓ(·, x_i))` and polynomial moments `mP α = L (·^α)`, given by the upper
block of `(phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP`. -/
noncomputable def rbfFunctionalWeights (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (mΦ : ι → ℝ)
    (mP : MvPolynomial.PrincipalLattice d deg → ℝ) : ι → ℝ :=
  fun i ↦ ((phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP) (Sum.inl i)

/-- Definitional formula for `RadialBasis.rbfFunctionalWeights`. -/
theorem rbfFunctionalWeights_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (mΦ : ι → ℝ)
    (mP : MvPolynomial.PrincipalLattice d deg → ℝ) (i : ι) :
    rbfFunctionalWeights d ℓ deg x mΦ mP i =
      ((phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP) (Sum.inl i) := rfl

/-- The polynomial Lagrange multipliers $\gamma$ accompanying `rbfFunctionalWeights`, defined as
the lower block of `(phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP`. -/
noncomputable def rbfFunctionalPolyMultipliers (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (mΦ : ι → ℝ)
    (mP : MvPolynomial.PrincipalLattice d deg → ℝ) :
    MvPolynomial.PrincipalLattice d deg → ℝ :=
  fun α ↦ ((phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP) (Sum.inr α)

/-- Definitional formula for `RadialBasis.rbfFunctionalPolyMultipliers`. -/
theorem rbfFunctionalPolyMultipliers_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (mΦ : ι → ℝ)
    (mP : MvPolynomial.PrincipalLattice d deg → ℝ)
    (α : MvPolynomial.PrincipalLattice d deg) :
    rbfFunctionalPolyMultipliers d ℓ deg x mΦ mP α =
      ((phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP) (Sum.inr α) := rfl

/-- The paired vector `Sum.elim (rbfFunctionalWeights ...) (rbfFunctionalPolyMultipliers ...)`
solves the saddle-point system with right-hand side `Sum.elim mΦ mP` whenever
`IsUnit (phsSaddleMatrix d ℓ deg x)`. -/
theorem phsSaddleMatrix_mulVec_rbfFunctionalWeights {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (mΦ : ι → ℝ)
    (mP : MvPolynomial.PrincipalLattice d deg → ℝ) :
    phsSaddleMatrix d ℓ deg x *ᵥ
        Sum.elim (rbfFunctionalWeights d ℓ deg x mΦ mP)
          (rbfFunctionalPolyMultipliers d ℓ deg x mΦ mP) =
      Sum.elim mΦ mP := by
  have helim : Sum.elim (rbfFunctionalWeights d ℓ deg x mΦ mP)
      (rbfFunctionalPolyMultipliers d ℓ deg x mΦ mP) =
      (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim mΦ mP := by
    ext k; cases k <;> rfl
  rw [helim, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- **Saddle-point duality identity**: when `phsSaddleMatrix d ℓ deg x` is invertible, contracting
the functional weights `w = rbfFunctionalWeights d ℓ deg x mΦ mP` against nodal values `f (x i)`
equals pairing the interpolant coefficients `phsCoeffs d ℓ deg x f` against `(mΦ, mP)`. -/
theorem sum_rbfFunctionalWeights_mul_eq {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (mΦ : ι → ℝ) (mP : MvPolynomial.PrincipalLattice d deg → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i, rbfFunctionalWeights d ℓ deg x mΦ mP i * f (x i) =
      ∑ i, phsCoeffs d ℓ deg x f (Sum.inl i) * mΦ i +
        ∑ α, phsCoeffs d ℓ deg x f (Sum.inr α) * mP α := by
  let M := phsSaddleMatrix d ℓ deg x
  let u : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := M⁻¹ *ᵥ Sum.elim mΦ mP
  let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := phsCoeffs d ℓ deg x f
  have hsymm : Mᵀ = M := isSymm_phsSaddleMatrix d ℓ deg x
  have hMu : M *ᵥ u = Sum.elim mΦ mP := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hMv : M *ᵥ v = Sum.elim (fun i ↦ f (x i)) 0 := phsSaddleMatrix_mulVec_phsCoeffs hunit f
  have hdual : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc
      u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [hsymm]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  rw [hMv, hMu] at hdual
  simpa only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, rbfFunctionalWeights_def, u, v, M] using hdual

/-- **Monomial moment exactness**: when `phsSaddleMatrix d ℓ deg x` is invertible, the functional
weights reproduce every prescribed monomial moment `mP α`. -/
theorem sum_rbfFunctionalWeights_mul_monomial_eq {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (mΦ : ι → ℝ)
    (mP : MvPolynomial.PrincipalLattice d deg → ℝ) (α : MvPolynomial.PrincipalLattice d deg) :
    ∑ i, rbfFunctionalWeights d ℓ deg x mΦ mP i * euclideanMonomial d α.val (x i) = mP α :=
  (phsSaddleMatrix_mulVec_eq_iff.mp
    (phsSaddleMatrix_mulVec_rbfFunctionalWeights hunit mΦ mP)).2 α

/-- **Interpolant functional identity**: for any linear functional
`L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ`, the RBF weights computed from the
moments `mΦ i = L (polyharmonicKernel ℓ · (x i))` and `mP α = L (euclideanMonomial d α.1)`
evaluate `L` exactly on `polyharmonicInterpolant d ℓ deg x f`. -/
theorem sum_rbfFunctionalWeights_mul_eq_apply_polyharmonicInterpolant {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i, rbfFunctionalWeights d ℓ deg x
        (fun j ↦ L fun z ↦ polyharmonicKernel ℓ z (x j))
        (fun α ↦ L (euclideanMonomial d α.val)) i * f (x i) =
      L (polyharmonicInterpolant d ℓ deg x f) := by
  rw [sum_rbfFunctionalWeights_mul_eq hunit]
  have hfun : polyharmonicInterpolant d ℓ deg x f =
      (∑ i, phsCoeffs d ℓ deg x f (Sum.inl i) • (fun z ↦ polyharmonicKernel ℓ z (x i))) +
        ∑ α, phsCoeffs d ℓ deg x f (Sum.inr α) • euclideanMonomial d α.val := by
    ext z
    simp [polyharmonicInterpolant_def, Finset.sum_apply]
  rw [hfun, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- **Polynomial exactness for general linear functionals**: for any linear functional `L`, the
RBF weights computed from the kernel and monomial moments of `L` are exact on the entire
polynomial subspace `euclideanPolySubspace d deg`. -/
theorem sum_rbfFunctionalWeights_mul_eq_of_mem_euclideanPolySubspace {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    ∑ i, rbfFunctionalWeights d ℓ deg x
        (fun j ↦ L fun z ↦ polyharmonicKernel ℓ z (x j))
        (fun α ↦ L (euclideanMonomial d α.val)) i * p (x i) = L p := by
  rw [sum_rbfFunctionalWeights_mul_eq_apply_polyharmonicInterpolant hunit L p]
  congr 1
  exact funext (polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp)

/-- The RBF quadrature weights for integrating over a measurable set `E` with respect to a measure
`μ`, obtained from `rbfFunctionalWeights` with Bochner set-integral moments. -/
noncomputable def rbfQuadratureWeights (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : ι → ℝ :=
  rbfFunctionalWeights d ℓ deg x
    (fun j ↦ ∫ z in E, polyharmonicKernel ℓ z (x j) ∂μ)
    (fun α ↦ ∫ z in E, euclideanMonomial d α.val z ∂μ)

/-- Definitional formula for `RadialBasis.rbfQuadratureWeights`. -/
theorem rbfQuadratureWeights_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    rbfQuadratureWeights d ℓ deg x μ E =
      rbfFunctionalWeights d ℓ deg x
        (fun j ↦ ∫ z in E, polyharmonicKernel ℓ z (x j) ∂μ)
        (fun α ↦ ∫ z in E, euclideanMonomial d α.val z ∂μ) := rfl

/-- **Exact integration of the polyharmonic spline interpolant**: when `phsSaddleMatrix d ℓ deg x`
is invertible and the kernel sections and monomials are integrable on `E`, the quadrature rule
with `rbfQuadratureWeights` integrates `polyharmonicInterpolant d ℓ deg x f` over `E` exactly. -/
theorem sum_rbfQuadratureWeights_mul_eq_setIntegral_polyharmonicInterpolant {d ℓ deg : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hΦ_int : ∀ i, IntegrableOn (fun z ↦ polyharmonicKernel ℓ z (x i)) E μ)
    (hP_int : ∀ α : MvPolynomial.PrincipalLattice d deg,
      IntegrableOn (euclideanMonomial d α.val) E μ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i, rbfQuadratureWeights d ℓ deg x μ E i * f (x i) =
      ∫ z in E, polyharmonicInterpolant d ℓ deg x f z ∂μ := by
  rw [rbfQuadratureWeights_def, sum_rbfFunctionalWeights_mul_eq hunit]
  have h1_int : IntegrableOn
      (fun z ↦ ∑ i, phsCoeffs d ℓ deg x f (Sum.inl i) * polyharmonicKernel ℓ z (x i))
      E μ :=
    integrable_finsetSum _ fun i _ ↦ (hΦ_int i).const_mul _
  have h2_int : IntegrableOn
      (fun z ↦ ∑ α, phsCoeffs d ℓ deg x f (Sum.inr α) * euclideanMonomial d α.val z) E μ :=
    integrable_finsetSum _ fun α _ ↦ (hP_int α).const_mul _
  symm
  simp only [polyharmonicInterpolant_def]
  rw [integral_add h1_int h2_int,
    integral_finsetSum _ fun i _ ↦ (hΦ_int i).const_mul _,
    integral_finsetSum _ fun α _ ↦ (hP_int α).const_mul _]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  · exact Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _

/-- **Exact polynomial integration over `E`**: when `phsSaddleMatrix d ℓ deg x` is invertible and
all monomials of degree at most `deg` are integrable on `E`, `rbfQuadratureWeights` integrates
every `p ∈ euclideanPolySubspace d deg` over `E` exactly. -/
theorem sum_rbfQuadratureWeights_mul_eq_setIntegral_of_mem_euclideanPolySubspace {d ℓ deg : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hP_int : ∀ α : MvPolynomial.PrincipalLattice d deg,
      IntegrableOn (euclideanMonomial d α.val) E μ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    ∑ i, rbfQuadratureWeights d ℓ deg x μ E i * p (x i) = ∫ z in E, p z ∂μ := by
  let a : MvPolynomial.PrincipalLattice d deg → ℝ := (euclideanPolyBasis d deg).repr ⟨p, hp⟩
  have hp_eq : ∀ z, p z = ∑ α, a α * euclideanMonomial d α.val z :=
    fun z ↦ (eq_sum_euclideanPolyBasis_repr hp z).symm
  have hsum : ∑ i, rbfQuadratureWeights d ℓ deg x μ E i * p (x i) =
      ∑ α, a α *
        (∑ i, rbfQuadratureWeights d ℓ deg x μ E i * euclideanMonomial d α.val (x i)) := by
    calc
      ∑ i, rbfQuadratureWeights d ℓ deg x μ E i * p (x i)
          = ∑ i, ∑ α, rbfQuadratureWeights d ℓ deg x μ E i *
              (a α * euclideanMonomial d α.val (x i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hp_eq (x i), Finset.mul_sum]
      _ = ∑ α, a α * ∑ i, rbfQuadratureWeights d ℓ deg x μ E i *
              euclideanMonomial d α.val (x i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  have hmom : ∀ α : MvPolynomial.PrincipalLattice d deg,
      ∑ i, rbfQuadratureWeights d ℓ deg x μ E i * euclideanMonomial d α.val (x i) =
        ∫ z in E, euclideanMonomial d α.val z ∂μ :=
    fun α ↦ sum_rbfFunctionalWeights_mul_monomial_eq hunit _ _ α
  simp_rw [hmom]
  symm
  rw [show (fun z ↦ p z) = fun z ↦ ∑ α, a α * euclideanMonomial d α.val z from funext hp_eq,
    integral_finsetSum _ fun α _ ↦ (hP_int α).const_mul _]
  exact Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _

/-- **Partition-of-measure exactness**: when `phsSaddleMatrix d ℓ deg x` is invertible, the sum of
the RBF quadrature weights over `E` equals `μ.real E` (exactness for the constant polynomial
`1 ∈ euclideanPolySubspace d deg`). -/
theorem sum_rbfQuadratureWeights_eq_measureReal {d ℓ deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∑ i, rbfQuadratureWeights d ℓ deg x μ E i = μ.real E := by
  let α₀ : MvPolynomial.PrincipalLattice d deg := ⟨0, by simp⟩
  have h0 := sum_rbfFunctionalWeights_mul_monomial_eq hunit
    (fun j ↦ ∫ z in E, polyharmonicKernel ℓ z (x j) ∂μ)
    (fun α ↦ ∫ z in E, euclideanMonomial d α.val z ∂μ) α₀
  simpa [rbfQuadratureWeights_def, α₀, Measure.real] using h0

end FunctionalWeights

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Positive unisolvency witness**: on the nontrivial space `EuclideanSpace ℝ (Fin 1)`,
the single node `0` is unisolvent for constant polynomials `euclideanPolySubspace 1 0`. -/
theorem isPolyUnisolventOn_fin_one_zero :
    IsPolyUnisolventOn 1 0 (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
  intro p hp hvan
  have hzero : ∀ α : MvPolynomial.PrincipalLattice 1 0, α.val = 0 := fun α ↦ by
    ext j
    have hle := α.apply_le j
    simp only [Pi.zero_apply]
    omega
  ext z
  rw [← eq_sum_euclideanPolyBasis_repr hp z]
  have h0 := eq_sum_euclideanPolyBasis_repr hp 0
  rw [hvan 0] at h0
  simpa [hzero] using h0

/-- **Negative unisolvency witness**: on `EuclideanSpace ℝ (Fin 2)`, three collinear nodes
`(0, 0), (1, 0), (2, 0)` satisfy the cardinality bound `3 = (2 + 1).choose 1` yet fail unisolvency
for linear polynomials `euclideanPolySubspace 2 1` (vanishing along the nonzero coordinate
function $y = x_1$). -/
theorem not_isPolyUnisolventOn_collinear_fin_two :
    ¬ IsPolyUnisolventOn 2 1
        (fun i : Fin 3 ↦ EuclideanSpace.single (0 : Fin 2) (i : ℝ)) := by
  intro huni
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := euclideanMonomial 2 (Pi.single (1 : Fin 2) 1)
  have hp_mem : p ∈ euclideanPolySubspace 2 1 :=
    euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply])
  have hp_van : ∀ i : Fin 3, p (EuclideanSpace.single (0 : Fin 2) (i : ℝ)) = 0 := fun i ↦ by
    simp [p]
  have hp0 : p = 0 := huni p hp_mem hp_van
  have h1 := congrFun hp0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  simp [p] at h1

/-- **Active invertibility witness**: for polyharmonic order `ℓ = 1` and degree `deg = 0` on
`EuclideanSpace ℝ (Fin 1)`, the saddle-point matrix at the single node `0` is invertible. -/
theorem isUnit_phsSaddleMatrix_witness :
    IsUnit (phsSaddleMatrix 1 1 0 (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))) :=
  (isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn zero_lt_one (by norm_num)
    (fun i j _ ↦ Subsingleton.elim i j)).mpr isPolyUnisolventOn_fin_one_zero

end Witnesses

end RadialBasis
