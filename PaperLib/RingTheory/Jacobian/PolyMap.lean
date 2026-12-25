module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial Maps, Formal Jacobians, and Triangular Automorphisms

This module develops the formal Jacobian calculus of multivariate polynomial maps, polynomial
invertibility and its correspondence with `R`-algebra automorphisms of `MvPolynomial σ R`,
order-at-least-two nonlinear perturbations (via `MvPolynomial.orderAt`), strictly lower triangular
polynomial families, and explicit recursive polynomial inverses (including permutation-conjugated
triangular maps).

Building on `PaperLib.MvPolynomial.jacobianMatrix`
(`PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent`), `TauCeti.jacobiMatrixAt`,
`MvPolynomial.orderAt` (`TauCeti.RingTheory.MvPolynomial.OrderAt`), and the multivariate chain rule
`MvPolynomial.pderiv_aeval` (`TauCeti.Algebra.MvPolynomial.PDeriv`), every declaration in this file
uses only standard Lean axioms.

## Main declarations

- `MvPolynomial.jacobianMatrix_add`, `MvPolynomial.jacobianMatrix_smul`,
  `MvPolynomial.jacobianMatrix_C_mul_X`, `MvPolynomial.jacobianMatrix_rename_perm`: algebraic and
  permutation-conjugation identities for `PaperLib.MvPolynomial.jacobianMatrix`.
- `MvPolynomial.compPoly`, `MvPolynomial.compPoly_def`, `MvPolynomial.compPoly_apply`,
  `MvPolynomial.compPoly_X`, `MvPolynomial.X_compPoly`, `MvPolynomial.compPoly_assoc`,
  `MvPolynomial.eval_compPoly`, `MvPolynomial.jacobiMatrixAt_compPoly`,
  `MvPolynomial.jacobianMatrix_compPoly`, `MvPolynomial.det_jacobianMatrix_compPoly`: polynomial-map
  composition and formal/pointwise Jacobian chain rules.
- `MvPolynomial.IsPolyInverse`, `MvPolynomial.HasPolyInverse`,
  `MvPolynomial.IsPolyInverse.algEquiv`, `MvPolynomial.hasPolyInverse_iff_exists_algEquiv`,
  `MvPolynomial.isPolyInverse_iff_eval`, `MvPolynomial.IsPolyInverse.isUnit_det_jacobianMatrix`,
  `MvPolynomial.HasPolyInverse.isUnit_det_jacobianMatrix`, `MvPolynomial.eq_C_of_isUnit`,
  `MvPolynomial.HasPolyInverse.det_jacobianMatrix_eq_C`: polynomial invertibility, equivalence with
  `MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R` and pointwise invertibility over infinite integral
  domains, and necessity of a unit (constant unit over an integral domain) Jacobian determinant.
- `MvPolynomial.pderiv_eq_zero_iff_notMem_vars`: in characteristic zero over a cancel-mul-zero
  semiring, `pderiv j f = 0 ↔ j ∉ f.vars`.
- `MvPolynomial.two_le_orderAt_zero_iff_coeff`, `MvPolynomial.orderAt_le_orderAt_smul`,
  `MvPolynomial.eval_pderiv_eq_zero_of_two_le_orderAt`,
  `MvPolynomial.orderAt_zero_le_orderAt_zero_aeval`,
  `MvPolynomial.orderAt_zero_le_orderAt_zero_rename`,
  `MvPolynomial.orderAt_zero_le_orderAt_zero_aeval_linear`,
  `MvPolynomial.eq_zero_of_orderAt_zero_pos_of_vars_eq_empty`: order-`≥ 2` polynomial perturbations
  over `MvPolynomial.orderAt`.
- `MvPolynomial.IsStrictlyLowerTriangularPoly`,
  `MvPolynomial.isStrictlyLowerTriangularPoly_iff_mem_supported`,
  `MvPolynomial.IsStrictlyLowerTriangularPoly.pderiv_eq_zero_of_le`,
  `MvPolynomial.IsStrictlyLowerTriangularPoly.vars_zero`,
  `MvPolynomial.IsStrictlyLowerTriangularPoly.apply_zero_eq_zero_of_coeff_zero`,
  `MvPolynomial.IsStrictlyLowerTriangularPoly.apply_zero_eq_zero`,
  `MvPolynomial.isStrictlyLowerTriangularPoly_iff_pderiv_eq_zero`,
  `MvPolynomial.triangularPolyMap`,
  `MvPolynomial.isLowerTriangular_jacobianMatrix_triangularPolyMap`,
  `MvPolynomial.det_jacobianMatrix_triangularPolyMap`, `MvPolynomial.triangularPolyInv`,
  `MvPolynomial.triangularPolyInv_def`, `MvPolynomial.triangularPolyInv_eq`,
  `MvPolynomial.isPolyInverse_triangularPolyMap_triangularPolyInv`,
  `MvPolynomial.hasPolyInverse_triangularPolyMap`: strictly lower triangular polynomial maps and
  their explicit recursive polynomial inverses over any commutative ring.
- `MvPolynomial.conjPermPoly`, `MvPolynomial.conjPermPoly_symm_conjPermPoly`,
  `MvPolynomial.conjPermPoly_conjPermPoly_symm`, `MvPolynomial.conjPermPoly_compPoly`,
  `MvPolynomial.isPolyInverse_conjPermPoly_iff`, `MvPolynomial.hasPolyInverse_conjPermPoly_iff`,
  `MvPolynomial.det_jacobianMatrix_conjPermPoly`,
  `MvPolynomial.isPolyInverse_triangularPolyMap_conjPermPoly_inv`,
  `MvPolynomial.hasPolyInverse_of_exists_perm_triangular`: simultaneous coordinate permutation
  conjugation and invertibility of permutation-triangular polynomial maps.
- Concrete witnesses over `ℤ`: `MvPolynomial.isStrictlyLowerTriangularPoly_shearInt`,
  `MvPolynomial.two_le_orderAt_zero_shearInt`, `MvPolynomial.triangularPolyInv_shearInt`,
  `MvPolynomial.isPolyInverse_shearInt`, `MvPolynomial.not_hasPolyInverse_sq_fin1_int`,
  `MvPolynomial.not_hasPolyInverse_sq_fin2_int`,
  `MvPolynomial.not_two_le_orderAt_zero_X_zero_int`,
  `MvPolynomial.not_isStrictlyLowerTriangularPoly_const_X_one_int`.

## References

* J. A. Vera, *Trivial Isochronous Centers in Odd Degrees: a Two--Branch Picture*,
  arXiv:2510.25795 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace MvPolynomial

/-! ### 1. Polynomial-map composition and formal Jacobian calculus -/

section CompositionSemiring

variable {R σ ι κ μ : Type*} [CommSemiring R]

private lemma aeval_congr_vars {S : Type*} [CommSemiring S] [Algebra R S]
    {f₁ f₂ : σ → S} {p : MvPolynomial σ R} (h : ∀ j ∈ p.vars, f₁ j = f₂ j) :
    aeval f₁ p = aeval f₂ p := by
  refine hom_congr_vars ?_ (fun i hi _ ↦ by simp [h i hi]) rfl
  ext r
  simp

/-- Composition `Q ∘ P` of polynomial maps `Q : κ → MvPolynomial ι R` and
`P : ι → MvPolynomial σ R`, given coordinatewise by `k ↦ aeval P (Q k)`. -/
@[expose]
noncomputable def compPoly (Q : κ → MvPolynomial ι R) (P : ι → MvPolynomial σ R) :
    κ → MvPolynomial σ R :=
  fun k ↦ aeval P (Q k)

/-- Definitional expansion of `MvPolynomial.compPoly`. -/
theorem compPoly_def (Q : κ → MvPolynomial ι R) (P : ι → MvPolynomial σ R) :
    compPoly Q P = fun k ↦ aeval P (Q k) := rfl

@[simp, grind =]
theorem compPoly_apply (Q : κ → MvPolynomial ι R) (P : ι → MvPolynomial σ R) (k : κ) :
    compPoly Q P k = aeval P (Q k) := rfl

/-- Right-composing a polynomial map with the identity map `X` leaves it unchanged. -/
@[simp]
theorem compPoly_X (Q : κ → MvPolynomial ι R) :
    compPoly Q (X : ι → MvPolynomial ι R) = Q := by
  refine _root_.funext fun k ↦ ?_
  exact aeval_X_left_apply (Q k)

/-- Left-composing the identity map `X` with a polynomial map `P` returns `P`. -/
@[simp]
theorem X_compPoly (P : ι → MvPolynomial σ R) :
    compPoly (X : ι → MvPolynomial ι R) P = P := by
  refine _root_.funext fun i ↦ ?_
  simp

private lemma aeval_comp_aeval (P : ι → MvPolynomial σ R) (Q : κ → MvPolynomial ι R) :
    (aeval P).comp (aeval Q) = aeval (compPoly Q P) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp

/-- Associativity of polynomial-map composition `MvPolynomial.compPoly`. -/
theorem compPoly_assoc (S : μ → MvPolynomial κ R) (Q : κ → MvPolynomial ι R)
    (P : ι → MvPolynomial σ R) :
    compPoly S (compPoly Q P) = compPoly (compPoly S Q) P := by
  refine _root_.funext fun m ↦ ?_
  simpa [compPoly_apply, AlgHom.comp_apply] using
    (AlgHom.congr_fun (aeval_comp_aeval P Q) (S m)).symm

/-- Pointwise evaluation of a composite polynomial map `compPoly Q P` at `x : σ → R`. -/
theorem eval_compPoly (Q : κ → MvPolynomial ι R) (P : ι → MvPolynomial σ R) (x : σ → R) (k : κ) :
    eval x (compPoly Q P k) = eval (fun i ↦ eval x (P i)) (Q k) := by
  have h : (aeval x).comp (aeval P) = aeval (fun i ↦ eval x (P i)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp
  simpa [compPoly_apply, AlgHom.comp_apply] using AlgHom.congr_fun h (Q k)

/-- Pointwise Jacobian chain rule for `TauCeti.jacobiMatrixAt` under polynomial-map composition. -/
theorem jacobiMatrixAt_compPoly [Fintype ι]
    (Q : κ → MvPolynomial ι R) (P : ι → MvPolynomial σ R) (x : σ → R) :
    TauCeti.jacobiMatrixAt (compPoly Q P) x =
      TauCeti.jacobiMatrixAt Q (fun i ↦ eval x (P i)) * TauCeti.jacobiMatrixAt P x := by
  ext k j
  simp only [TauCeti.jacobiMatrixAt_apply, compPoly_apply, pderiv_aeval, map_sum, map_mul,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show eval x (aeval P (pderiv i (Q k))) = eval (fun l ↦ eval x (P l)) (pderiv i (Q k)) from
    eval_compPoly (fun _ : Unit ↦ pderiv i (Q k)) P x ()]

end CompositionSemiring

section JacobianRing

variable {R σ ι κ : Type*} [CommRing R]

/-- Additivity of the formal polynomial Jacobian matrix `PaperLib.MvPolynomial.jacobianMatrix`. -/
theorem jacobianMatrix_add (P Q : ι → MvPolynomial σ R) :
    PaperLib.MvPolynomial.jacobianMatrix (P + Q) = PaperLib.MvPolynomial.jacobianMatrix P
      + PaperLib.MvPolynomial.jacobianMatrix Q := by
  refine Matrix.ext fun i j ↦ ?_
  simp

/-- Scalar-linearity of the formal polynomial Jacobian matrix
`PaperLib.MvPolynomial.jacobianMatrix`. -/
theorem jacobianMatrix_smul (r : R) (P : ι → MvPolynomial σ R) :
    PaperLib.MvPolynomial.jacobianMatrix (r • P) = r • PaperLib.MvPolynomial.jacobianMatrix P := by
  refine Matrix.ext fun i j ↦ ?_
  simp

/-- The formal Jacobian matrix of a diagonal scaling map `i ↦ C (r i) * X i` is the diagonal
matrix with entries `C (r i)`. -/
theorem jacobianMatrix_C_mul_X [DecidableEq σ] (r : σ → R) :
    PaperLib.MvPolynomial.jacobianMatrix (fun i ↦ C (r i) * X i) = Matrix.diagonal (fun i ↦
      C (r i)) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [pderiv_X, Pi.single_apply, Matrix.diagonal_apply]

/-- Simultaneous coordinate permutation conjugation conjugates
`PaperLib.MvPolynomial.jacobianMatrix` by
reindexing rows and columns along `e` and applying `rename e.symm` entrywise. -/
theorem jacobianMatrix_rename_perm (e : Equiv.Perm σ) (P : σ → MvPolynomial σ R) :
    PaperLib.MvPolynomial.jacobianMatrix (fun i ↦ rename e.symm (P (e i))) =
      ((PaperLib.MvPolynomial.jacobianMatrix P).submatrix e e).map (rename e.symm) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [jacobianMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
  simpa using pderiv_rename (R := R) e.symm.injective (e j) (P (e i))

/-- Formal Jacobian chain rule:
`jacobianMatrix (compPoly Q P) = (jacobianMatrix Q).map (aeval P) * jacobianMatrix P`. -/
theorem jacobianMatrix_compPoly [Fintype ι]
    (Q : κ → MvPolynomial ι R) (P : ι → MvPolynomial σ R) :
    PaperLib.MvPolynomial.jacobianMatrix
      (compPoly Q P) = (PaperLib.MvPolynomial.jacobianMatrix Q).map (aeval P)
      * PaperLib.MvPolynomial.jacobianMatrix P := by
  refine Matrix.ext fun k j ↦ ?_
  simp only [jacobianMatrix_apply, compPoly_apply, Matrix.mul_apply, Matrix.map_apply,
    pderiv_aeval]

/-- Determinant chain rule for square polynomial maps:
`(jacobianMatrix (compPoly Q P)).det = aeval P (jacobianMatrix Q).det * (jacobianMatrix P).det`. -/
theorem det_jacobianMatrix_compPoly [Fintype σ] [DecidableEq σ]
    (Q P : σ → MvPolynomial σ R) :
    (PaperLib.MvPolynomial.jacobianMatrix (compPoly Q P)).det =
      aeval P (PaperLib.MvPolynomial.jacobianMatrix Q).det * (PaperLib.MvPolynomial.jacobianMatrix
        P).det := by
  rw [jacobianMatrix_compPoly, Matrix.det_mul, (aeval P).map_det]
  rfl

end JacobianRing

/-! ### 2. Polynomial invertibility and Jacobian determinant necessity -/

section PolyInverseSemiring

variable {R σ : Type*} [CommSemiring R]

/-- Two square polynomial maps `P, Q : σ → MvPolynomial σ R` are mutual polynomial inverses if
`compPoly Q P = X` and `compPoly P Q = X`. -/
def IsPolyInverse (P Q : σ → MvPolynomial σ R) : Prop :=
  compPoly Q P = X ∧ compPoly P Q = X

/-- Definitional expansion of `MvPolynomial.IsPolyInverse`. -/
theorem isPolyInverse_def (P Q : σ → MvPolynomial σ R) :
    IsPolyInverse P Q ↔ compPoly Q P = X ∧ compPoly P Q = X := Iff.rfl

/-- Symmetry of polynomial invertibility. -/
theorem IsPolyInverse.symm {P Q : σ → MvPolynomial σ R} (h : IsPolyInverse P Q) :
    IsPolyInverse Q P :=
  ⟨h.2, h.1⟩

/-- Reflexivity of polynomial invertibility on the identity map `X`. -/
theorem IsPolyInverse.refl : IsPolyInverse (X : σ → MvPolynomial σ R) X :=
  ⟨compPoly_X X, compPoly_X X⟩

/-- Composition of mutually inverse polynomial maps. -/
theorem IsPolyInverse.comp {P₁ Q₁ P₂ Q₂ : σ → MvPolynomial σ R}
    (h₁ : IsPolyInverse P₁ Q₁) (h₂ : IsPolyInverse P₂ Q₂) :
    IsPolyInverse (compPoly P₁ P₂) (compPoly Q₂ Q₁) := by
  refine ⟨?_, ?_⟩
  · rw [compPoly_assoc, ← compPoly_assoc Q₂ Q₁ P₁, h₁.1, compPoly_X, h₂.1]
  · rw [compPoly_assoc, ← compPoly_assoc P₁ P₂ Q₂, h₂.2, compPoly_X, h₁.2]

/-- A square polynomial map `P : σ → MvPolynomial σ R` is polynomially invertible if it admits a
two-sided polynomial inverse `Q`. -/
def HasPolyInverse (P : σ → MvPolynomial σ R) : Prop :=
  ∃ Q, IsPolyInverse P Q

/-- Definitional expansion of `MvPolynomial.HasPolyInverse`. -/
theorem hasPolyInverse_def (P : σ → MvPolynomial σ R) :
    HasPolyInverse P ↔ ∃ Q, IsPolyInverse P Q := Iff.rfl

/-- The identity polynomial map `X` has a polynomial inverse. -/
theorem HasPolyInverse.id : HasPolyInverse (X : σ → MvPolynomial σ R) :=
  ⟨X, IsPolyInverse.refl⟩

/-- Composition of polynomially invertible maps is polynomially invertible. -/
theorem HasPolyInverse.comp {P₁ P₂ : σ → MvPolynomial σ R}
    (h₁ : HasPolyInverse P₁) (h₂ : HasPolyInverse P₂) :
    HasPolyInverse (compPoly P₁ P₂) := by
  obtain ⟨Q₁, hQ₁⟩ := h₁
  obtain ⟨Q₂, hQ₂⟩ := h₂
  exact ⟨compPoly Q₂ Q₁, hQ₁.comp hQ₂⟩

/-- A pair of mutually inverse polynomial maps `P, Q : σ → MvPolynomial σ R` induces an `R`-algebra
automorphism `MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R` sending `X i ↦ P i` with inverse
`X i ↦ Q i`. -/
@[expose]
noncomputable def IsPolyInverse.algEquiv {P Q : σ → MvPolynomial σ R}
    (h : IsPolyInverse P Q) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval P) (aeval Q)
    (MvPolynomial.algHom_ext fun i ↦ by
      simpa [AlgHom.comp_apply] using congrFun h.1 i)
    (MvPolynomial.algHom_ext fun i ↦ by
      simpa [AlgHom.comp_apply] using congrFun h.2 i)

@[simp]
theorem IsPolyInverse.algEquiv_apply {P Q : σ → MvPolynomial σ R}
    (h : IsPolyInverse P Q) (f : MvPolynomial σ R) :
    h.algEquiv f = aeval P f := rfl

@[simp]
theorem IsPolyInverse.algEquiv_symm_apply {P Q : σ → MvPolynomial σ R}
    (h : IsPolyInverse P Q) (f : MvPolynomial σ R) :
    h.algEquiv.symm f = aeval Q f := rfl

/-- Evaluating the induced algebra automorphism on `X i` recovers `P i`. -/
theorem IsPolyInverse.algEquiv_X {P Q : σ → MvPolynomial σ R}
    (h : IsPolyInverse P Q) (i : σ) :
    h.algEquiv (X i) = P i := by
  simp

/-- A polynomial map `P : σ → MvPolynomial σ R` has a polynomial inverse if and only if it is the
image of the coordinate variables under an `R`-algebra automorphism of `MvPolynomial σ R`. -/
theorem hasPolyInverse_iff_exists_algEquiv (P : σ → MvPolynomial σ R) :
    HasPolyInverse P ↔ ∃ e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R, ∀ i, e (X i) = P i := by
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨hQ.algEquiv, hQ.algEquiv_X⟩
  · rintro ⟨e, he⟩
    refine ⟨fun i ↦ e.symm (X i), ?_, ?_⟩
    · have haP : aeval P = e.toAlgHom := MvPolynomial.algHom_ext fun i ↦ by simp [he i]
      refine _root_.funext fun i ↦ ?_
      simp [compPoly_apply, haP]
    · have haQ : aeval (fun i ↦ e.symm (X i)) = e.symm.toAlgHom :=
        MvPolynomial.algHom_ext fun i ↦ by simp
      refine _root_.funext fun i ↦ ?_
      simp [compPoly_apply, haQ, ← he i]

end PolyInverseSemiring

section PolyInverseRing

variable {R σ : Type*} [CommRing R]

/-- Over an infinite integral domain `R`, polynomial invertibility `IsPolyInverse P Q` is equivalent
to pointwise function invertibility of the induced maps `σ → R`. -/
theorem isPolyInverse_iff_eval [IsDomain R] [Infinite R] (P Q : σ → MvPolynomial σ R) :
    IsPolyInverse P Q ↔
      (∀ x : σ → R, (fun i ↦ eval (fun j ↦ eval x (P j)) (Q i)) = x) ∧
      (∀ y : σ → R, (fun i ↦ eval (fun j ↦ eval y (Q j)) (P i)) = y) := by
  constructor
  · rintro ⟨hQP, hPQ⟩
    refine ⟨fun x ↦ _root_.funext fun i ↦ ?_, fun y ↦ _root_.funext fun i ↦ ?_⟩
    · rw [← eval_compPoly, hQP, eval_X]
    · rw [← eval_compPoly, hPQ, eval_X]
  · rintro ⟨hQP, hPQ⟩
    refine ⟨_root_.funext fun i ↦ MvPolynomial.funext fun x ↦ ?_,
      _root_.funext fun i ↦ MvPolynomial.funext fun y ↦ ?_⟩
    · rw [eval_compPoly, eval_X]
      exact congrFun (hQP x) i
    · rw [eval_compPoly, eval_X]
      exact congrFun (hPQ y) i

/-- Necessity of a unit Jacobian determinant: if `IsPolyInverse P Q`, then
`(jacobianMatrix P).det` is a unit in `MvPolynomial σ R`. -/
theorem IsPolyInverse.isUnit_det_jacobianMatrix [Fintype σ] [DecidableEq σ]
    {P Q : σ → MvPolynomial σ R} (h : IsPolyInverse P Q) :
    IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det := by
  have hdet : (PaperLib.MvPolynomial.jacobianMatrix P).det * aeval P
    (PaperLib.MvPolynomial.jacobianMatrix Q).det = 1 := by
    rw [mul_comm, ← det_jacobianMatrix_compPoly, h.1, jacobianMatrix_X, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-- If `P` has a polynomial inverse, then `(jacobianMatrix P).det` is a unit in
`MvPolynomial σ R`. -/
theorem HasPolyInverse.isUnit_det_jacobianMatrix [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ R} (h : HasPolyInverse P) :
    IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det := by
  obtain ⟨_, hQ⟩ := h
  exact hQ.isUnit_det_jacobianMatrix

/-- Over an integral domain `R`, every unit `p` of `MvPolynomial σ R` is a constant polynomial
`C (eval 0 p)` whose scalar value `eval 0 p` is a unit in `R`. -/
theorem eq_C_of_isUnit [IsDomain R] {p : MvPolynomial σ R} (hp : IsUnit p) :
    p = C (eval 0 p) ∧ IsUnit (eval 0 p) := by
  obtain ⟨r, hu, hC⟩ := (isUnit_iff_eq_C_of_isReduced (P := p)).mp hp
  have hev : eval 0 p = r := by
    rw [hC]
    simp
  rw [hev]
  exact ⟨hC, hu⟩

/-- Over an integral domain `R`, a polynomially invertible map has constant unit Jacobian
determinant. -/
theorem HasPolyInverse.det_jacobianMatrix_eq_C [IsDomain R] [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ R} (h : HasPolyInverse P) :
    (PaperLib.MvPolynomial.jacobianMatrix P).det = C (eval 0 (PaperLib.MvPolynomial.jacobianMatrix
      P).det) ∧
      IsUnit (eval 0 (PaperLib.MvPolynomial.jacobianMatrix P).det) :=
  eq_C_of_isUnit h.isUnit_det_jacobianMatrix

end PolyInverseRing

/-! ### 3. Partial-derivative vanishing and order-`≥ 2` perturbations -/

section OrderTwoSemiring

variable {R σ τ : Type*} [CommSemiring R]

/-- Over a characteristic-zero commutative semiring without zero divisors, the formal partial
derivative `pderiv j f` vanishes if and only if `j ∉ f.vars`. -/
theorem pderiv_eq_zero_iff_notMem_vars [IsCancelMulZero R] [CharZero R]
    {j : σ} {f : MvPolynomial σ R} :
    pderiv j f = 0 ↔ j ∉ f.vars := by
  refine ⟨fun hp hj ↦ ?_, pderiv_eq_zero_of_notMem_vars⟩
  obtain ⟨d, hd, hdj⟩ := (mem_vars_iff_mem_support j).mp hj
  have hdj_ne : d j ≠ 0 := Finsupp.mem_support_iff.mp hdj
  set m : σ →₀ ℕ := d - Finsupp.single j 1
  have hdm : m + Finsupp.single j 1 = d := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp only [m, FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [m, Finsupp.single_eq_of_ne hkj]
  have h0 : (pderiv j f).coeff m = 0 := by simp [hp]
  rw [coeff_pderiv, hdm, ← Nat.cast_succ] at h0
  have hne : ((m j + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (mem_support_iff.mp hd) ((mul_eq_zero.mp h0).resolve_right hne)

/-- A polynomial has order at least `2` at the origin if and only if its constant term and all
linear coefficients vanish. -/
theorem two_le_orderAt_zero_iff_coeff (f : MvPolynomial σ R) :
    (2 : ℕ∞) ≤ orderAt f 0 ↔ f.coeff 0 = 0 ∧ ∀ j, f.coeff (Finsupp.single j 1) = 0 := by
  classical
  rw [le_orderAt_iff]
  simp only [taylor_zero]
  constructor
  · intro hf
    refine ⟨hf 0 (by simp), fun j ↦ hf (Finsupp.single j 1) (by simp)⟩
  · rintro ⟨h0, h1⟩ m hm
    have hle : m.sum (fun _ k ↦ k) ≤ 1 := by
      have hm' : m.degree < 2 := by exact_mod_cast hm
      simpa [Finsupp.degree_apply, Finsupp.sum] using Nat.le_of_lt_succ hm'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hsum0 | hsum1
    · have hm0 : m = 0 := by
        ext j
        by_contra hmj
        exact hmj (Finset.sum_eq_zero_iff.mp hsum0 j (Finsupp.mem_support_iff.mpr hmj))
      exact hm0 ▸ h0
    · obtain ⟨j, hj⟩ : m.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [Finsupp.sum, hempty] at hsum1
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hj] at hsum1
      have hmj_pos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hmj_eq : m j = 1 := by omega
      have herase : ∑ k ∈ m.support.erase j, m k = 0 := by omega
      have hm_eq : m = Finsupp.single j 1 := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [hmj_eq]
        · simp only [Finsupp.single_eq_of_ne hkj]
          by_contra hmk
          exact hmk (Finset.sum_eq_zero_iff.mp herase k
            (Finset.mem_erase.mpr ⟨hkj, Finsupp.mem_support_iff.mpr hmk⟩))
      exact hm_eq ▸ h1 j

/-- Scalar multiplication does not decrease the order of vanishing at a point. -/
theorem orderAt_le_orderAt_smul (r : R) (f : MvPolynomial σ R) (a : σ → R) :
    orderAt f a ≤ orderAt (r • f) a := by
  rw [smul_eq_C_mul]
  exact le_trans (le_add_of_nonneg_left bot_le) (le_orderAt_mul (C r) f a)

/-- Every first partial derivative of a polynomial of order at least `2` at `a` vanishes at `a`. -/
theorem eval_pderiv_eq_zero_of_two_le_orderAt {f : MvPolynomial σ R} {a : σ → R}
    (hf : (2 : ℕ∞) ≤ orderAt f a) (j : σ) : eval a (pderiv j f) = 0 := by
  rw [← coeff_single_one_taylor]
  exact (le_orderAt_iff.mp hf) (Finsupp.single j 1) (by simp)

/-- Substitution `aeval g` by a polynomial family vanishing at `0` does not decrease `orderAt · 0`
over any commutative semiring. -/
theorem orderAt_zero_le_orderAt_zero_aeval {g : σ → MvPolynomial τ R}
    (hg : ∀ i, eval 0 (g i) = 0) (f : MvPolynomial σ R) :
    orderAt f 0 ≤ orderAt (aeval g f) 0 := by
  simp only [orderAt_def, taylor_zero]
  exact order_coe_le_order_coe_aeval (fun i ↦ by simpa [MvPolynomial.eval_zero] using hg i) f

/-- Renaming variables (not necessarily injectively) does not decrease `orderAt · 0`. -/
theorem orderAt_zero_le_orderAt_zero_rename (e : σ → τ) (f : MvPolynomial σ R) :
    orderAt f 0 ≤ orderAt (MvPolynomial.rename e f) 0 := by
  have hmap : (MvPolynomial.rename e : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) =
      aeval (fun i ↦ (X (e i) : MvPolynomial τ R)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  rw [AlgHom.congr_fun hmap f]
  exact orderAt_zero_le_orderAt_zero_aeval (fun i ↦ by simp) f

/-- Linear change of variables `g j = ∑ k, C (A j k) * X k` does not decrease `orderAt · 0`. -/
theorem orderAt_zero_le_orderAt_zero_aeval_linear [Fintype τ] {A : σ → τ → R}
    {g : σ → MvPolynomial τ R} (hg : ∀ j, g j = ∑ k : τ, C (A j k) * X k)
    (f : MvPolynomial σ R) :
    orderAt f 0 ≤ orderAt (aeval g f) 0 :=
  orderAt_zero_le_orderAt_zero_aeval (fun j ↦ by simp [hg j]) f

/-- A polynomial of positive order at `0` with no active variables is identically zero. -/
theorem eq_zero_of_orderAt_zero_pos_of_vars_eq_empty {f : MvPolynomial σ R}
    (hf : 0 < orderAt f 0) (hv : f.vars = ∅) : f = 0 := by
  have h0 : f.coeff 0 = 0 := by
    simpa [MvPolynomial.eval_zero, constantCoeff_eq] using orderAt_pos_iff.mp hf
  rw [vars_eq_empty_iff_eq_C.mp hv, h0, map_zero]

end OrderTwoSemiring

/-! ### 4. Strictly lower triangular polynomial maps and explicit recursive inverses -/

section TriangularSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- A polynomial family `g : Fin n → MvPolynomial (Fin n) R` is strictly lower triangular if each
coordinate `g i` involves only strictly earlier variables `j < i`. -/
def IsStrictlyLowerTriangularPoly (g : Fin n → MvPolynomial (Fin n) R) : Prop :=
  ∀ i, ∀ j ∈ (g i).vars, j < i

/-- Definitional expansion of `MvPolynomial.IsStrictlyLowerTriangularPoly`. -/
theorem isStrictlyLowerTriangularPoly_def (g : Fin n → MvPolynomial (Fin n) R) :
    IsStrictlyLowerTriangularPoly g ↔ ∀ i, ∀ j ∈ (g i).vars, j < i := Iff.rfl

/-- Strict lower triangularity is equivalent to each `g i` lying in the supported subalgebra
`MvPolynomial.supported R {j : Fin n | j < i}`. -/
theorem isStrictlyLowerTriangularPoly_iff_mem_supported
    (g : Fin n → MvPolynomial (Fin n) R) :
    IsStrictlyLowerTriangularPoly g ↔ ∀ i, g i ∈ supported R {j : Fin n | j < i} := by
  simp [isStrictlyLowerTriangularPoly_def, mem_supported, Set.subset_def]

/-- For a strictly lower triangular family `g`, every upper-triangular partial derivative
`pderiv j (g i)` (`i ≤ j`) vanishes. -/
theorem IsStrictlyLowerTriangularPoly.pderiv_eq_zero_of_le
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g)
    {i j : Fin n} (hij : i ≤ j) : pderiv j (g i) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hj ↦ not_lt_of_ge hij (hg i j hj)

/-- The `0`-th coordinate of a strictly lower triangular polynomial family has no active variables.
-/
theorem IsStrictlyLowerTriangularPoly.vars_zero {g : Fin n → MvPolynomial (Fin n) R}
    (hg : IsStrictlyLowerTriangularPoly g) (hn : 0 < n) :
    (g ⟨0, hn⟩).vars = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ Nat.not_lt_zero j.val (hg ⟨0, hn⟩ j hj)

/-- If a strictly lower triangular family has vanishing constant term at coordinate `0`, then its
`0`-th coordinate is identically `0`. -/
theorem IsStrictlyLowerTriangularPoly.apply_zero_eq_zero_of_coeff_zero
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g)
    (hn : 0 < n) (hc : (g ⟨0, hn⟩).coeff 0 = 0) :
    g ⟨0, hn⟩ = 0 := by
  rw [vars_eq_empty_iff_eq_C.mp (hg.vars_zero hn), hc, map_zero]

/-- If a strictly lower triangular family has order at least `2` at coordinate `0`, then its `0`-th
coordinate is identically `0`. -/
theorem IsStrictlyLowerTriangularPoly.apply_zero_eq_zero
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g)
    (hn : 0 < n) (ho : (2 : ℕ∞) ≤ orderAt (g ⟨0, hn⟩) 0) :
    g ⟨0, hn⟩ = 0 :=
  eq_zero_of_orderAt_zero_pos_of_vars_eq_empty (lt_of_lt_of_le (by decide) ho) (hg.vars_zero hn)

/-- Over a characteristic-zero commutative semiring without zero divisors, strict lower
triangularity is equivalent to vanishing of all upper-triangular partial derivatives. -/
theorem isStrictlyLowerTriangularPoly_iff_pderiv_eq_zero
    [IsCancelMulZero R] [CharZero R] (g : Fin n → MvPolynomial (Fin n) R) :
    IsStrictlyLowerTriangularPoly g ↔ ∀ i j : Fin n, i ≤ j → pderiv j (g i) = 0 := by
  constructor
  · intro hg i j hij
    exact hg.pderiv_eq_zero_of_le hij
  · intro h i j hj
    by_contra hlt
    exact (pderiv_eq_zero_iff_notMem_vars.mp (h i j (le_of_not_gt hlt))) hj

/-- The triangular polynomial map `i ↦ C (r i) * X i + g i` with diagonal coefficients `r` and
nonlinear/off-diagonal part `g`. -/
@[expose]
noncomputable def triangularPolyMap (r : Fin n → R) (g : Fin n → MvPolynomial (Fin n) R) :
    Fin n → MvPolynomial (Fin n) R :=
  fun i ↦ C (r i) * X i + g i

/-- Definitional expansion of `MvPolynomial.triangularPolyMap`. -/
theorem triangularPolyMap_def (r : Fin n → R) (g : Fin n → MvPolynomial (Fin n) R) :
    triangularPolyMap r g = fun i ↦ C (r i) * X i + g i := rfl

@[simp, grind =]
theorem triangularPolyMap_apply (r : Fin n → R) (g : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    triangularPolyMap r g i = C (r i) * X i + g i := rfl

end TriangularSemiring

section TriangularRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- When `g` is strictly lower triangular, the formal Jacobian matrix of `triangularPolyMap r g` is
lower triangular. -/
theorem isLowerTriangular_jacobianMatrix_triangularPolyMap (r : Fin n → R)
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g) :
    (PaperLib.MvPolynomial.jacobianMatrix (triangularPolyMap r g)).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i < j := hij
  simp only [jacobianMatrix_apply, triangularPolyMap_apply, map_add, pderiv_C_mul,
    pderiv_X_of_ne (ne_of_lt hij_lt), mul_zero, zero_add]
  exact hg.pderiv_eq_zero_of_le (le_of_lt hij_lt)

/-- When `g` is strictly lower triangular, the formal Jacobian determinant of
`triangularPolyMap r g` is the constant polynomial `C (∏ i, r i)`. -/
theorem det_jacobianMatrix_triangularPolyMap (r : Fin n → R)
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g) :
    (PaperLib.MvPolynomial.jacobianMatrix (triangularPolyMap r g)).det = C (∏ i, r i) := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_jacobianMatrix_triangularPolyMap r hg),
    map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [hg.pderiv_eq_zero_of_le le_rfl]

/-- Explicit recursive polynomial inverse of a strictly lower triangular polynomial map
`i ↦ C (r i) * X i + g i` with unit diagonal coefficients `r : Fin n → Rˣ`, defined by strong
recursion on the coordinate index `i.1`. -/
@[expose]
noncomputable def triangularPolyInv (r : Fin n → Rˣ) (g : Fin n → MvPolynomial (Fin n) R)
    (i : Fin n) : MvPolynomial (Fin n) R :=
  C (↑(r i)⁻¹ : R) *
    (X i - aeval (fun j : Fin n ↦ if _ : j.val < i.val then triangularPolyInv r g j else 0) (g i))
termination_by i.val

/-- Definitional one-step unfolding of `MvPolynomial.triangularPolyInv`. -/
theorem triangularPolyInv_def (r : Fin n → Rˣ) (g : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    triangularPolyInv r g i =
      C (↑(r i)⁻¹ : R) *
        (X i - aeval (fun j : Fin n ↦ if _ : j.val < i.val then triangularPolyInv r g j else 0)
          (g i)) := by
  rw [triangularPolyInv]

/-- Recursive equation for `MvPolynomial.triangularPolyInv` when `g` is strictly lower triangular:
`triangularPolyInv r g i = C (↑(r i)⁻¹ : R) * (X i - aeval (triangularPolyInv r g) (g i))`. -/
theorem triangularPolyInv_eq (r : Fin n → Rˣ) {g : Fin n → MvPolynomial (Fin n) R}
    (hg : IsStrictlyLowerTriangularPoly g) (i : Fin n) :
    triangularPolyInv r g i =
      C (↑(r i)⁻¹ : R) * (X i - aeval (triangularPolyInv r g) (g i)) := by
  conv_lhs => rw [triangularPolyInv]
  congr 2
  refine aeval_congr_vars fun j hj ↦ ?_
  have hji : j.val < i.val := hg i j hj
  simp [hji]

/-- Over any commutative ring `R`, `triangularPolyInv r g` is a two-sided polynomial inverse of
`triangularPolyMap (fun i ↦ (r i : R)) g` whenever `g` is strictly lower triangular. -/
theorem isPolyInverse_triangularPolyMap_triangularPolyInv (r : Fin n → Rˣ)
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g) :
    IsPolyInverse (triangularPolyMap (fun i ↦ (r i : R)) g) (triangularPolyInv r g) := by
  set P := triangularPolyMap (fun i ↦ (r i : R)) g
  set Q := triangularPolyInv r g
  refine ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
  · have hstrong : ∀ k : ℕ, ∀ (hk : k < n), compPoly Q P ⟨k, hk⟩ = X ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        let i₀ : Fin n := ⟨k, hk⟩
        change aeval P (Q i₀) = X i₀
        rw [show Q i₀ = C (↑(r i₀)⁻¹ : R) * (X i₀ - aeval Q (g i₀)) from
            triangularPolyInv_eq r hg i₀,
          map_mul, map_sub, aeval_C, aeval_X,
          show aeval P (aeval Q (g i₀)) = aeval (compPoly Q P) (g i₀) from by
            simpa [AlgHom.comp_apply] using AlgHom.congr_fun (aeval_comp_aeval P Q) (g i₀)]
        have hgi : aeval (compPoly Q P) (g i₀) = g i₀ := by
          trans aeval (X : Fin n → MvPolynomial (Fin n) R) (g i₀)
          · refine aeval_congr_vars fun j hj ↦ ?_
            exact ih j.val (hg i₀ j hj) j.isLt
          · exact aeval_X_left_apply (g i₀)
        rw [hgi]
        simp only [P, triangularPolyMap_apply, add_sub_cancel_right, algebraMap_eq]
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    exact hstrong i.val i.isLt
  · change aeval Q (C (r i : R) * X i + g i) = X i
    rw [map_add, map_mul, aeval_C, aeval_X,
      show Q i = C (↑(r i)⁻¹ : R) * (X i - aeval Q (g i)) from triangularPolyInv_eq r hg i]
    simp only [algebraMap_eq]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, sub_add_cancel]

/-- Every strictly lower triangular polynomial map with unit diagonal coefficients admits a
polynomial inverse. -/
theorem hasPolyInverse_triangularPolyMap (r : Fin n → Rˣ)
    {g : Fin n → MvPolynomial (Fin n) R} (hg : IsStrictlyLowerTriangularPoly g) :
    HasPolyInverse (triangularPolyMap (fun i ↦ (r i : R)) g) :=
  ⟨triangularPolyInv r g, isPolyInverse_triangularPolyMap_triangularPolyInv r hg⟩

end TriangularRing

/-! ### 5. Simultaneous permutation conjugation and permutation-triangular inverses -/

section PermConjSemiring

variable {R ι : Type*} [CommSemiring R]

/-- Simultaneous permutation conjugation of a square polynomial map `P : ι → MvPolynomial ι R` by
`e : Equiv.Perm ι`, defined by `i ↦ rename e.symm (P (e i))`. -/
@[expose]
noncomputable def conjPermPoly (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) :
    ι → MvPolynomial ι R :=
  fun i ↦ rename e.symm (P (e i))

/-- Definitional expansion of `MvPolynomial.conjPermPoly`. -/
theorem conjPermPoly_def (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) :
    conjPermPoly e P = fun i ↦ rename e.symm (P (e i)) := rfl

@[simp, grind =]
theorem conjPermPoly_apply (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) (i : ι) :
    conjPermPoly e P i = rename e.symm (P (e i)) := rfl

/-- Permutation conjugation fixes the identity polynomial map `X`. -/
@[simp]
theorem conjPermPoly_X (e : Equiv.Perm ι) :
    conjPermPoly e (X : ι → MvPolynomial ι R) = X := by
  refine _root_.funext fun i ↦ ?_
  simp

/-- Conjugating by `e` and then by `e.symm` recovers the original polynomial map. -/
@[simp]
theorem conjPermPoly_symm_conjPermPoly (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) :
    conjPermPoly e.symm (conjPermPoly e P) = P := by
  refine _root_.funext fun i ↦ ?_
  simp [rename_rename]

/-- Conjugating by `e.symm` and then by `e` recovers the original polynomial map. -/
@[simp]
theorem conjPermPoly_conjPermPoly_symm (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) :
    conjPermPoly e (conjPermPoly e.symm P) = P := by
  simpa using conjPermPoly_symm_conjPermPoly e.symm P

/-- Simultaneous permutation conjugation preserves polynomial-map composition `compPoly`. -/
theorem conjPermPoly_compPoly (e : Equiv.Perm ι) (Q P : ι → MvPolynomial ι R) :
    conjPermPoly e (compPoly Q P) = compPoly (conjPermPoly e Q) (conjPermPoly e P) := by
  refine _root_.funext fun i ↦ ?_
  simp only [conjPermPoly_apply, compPoly_apply, aeval_rename]
  have hcomp : (rename e.symm).comp (aeval P) =
      aeval (fun j ↦ rename e.symm (P (e (e.symm j)))) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  simpa [AlgHom.comp_apply, Function.comp_def] using AlgHom.congr_fun hcomp (Q (e i))

/-- Simultaneous permutation conjugation preserves and reflects mutual polynomial inverses. -/
theorem isPolyInverse_conjPermPoly_iff (e : Equiv.Perm ι) (P Q : ι → MvPolynomial ι R) :
    IsPolyInverse (conjPermPoly e P) (conjPermPoly e Q) ↔ IsPolyInverse P Q := by
  have hfwd : ∀ (π : Equiv.Perm ι) (A B : ι → MvPolynomial ι R),
      IsPolyInverse A B → IsPolyInverse (conjPermPoly π A) (conjPermPoly π B) := by
    rintro π A B ⟨hBA, hAB⟩
    exact ⟨by rw [← conjPermPoly_compPoly, hBA, conjPermPoly_X],
      by rw [← conjPermPoly_compPoly, hAB, conjPermPoly_X]⟩
  refine ⟨fun h ↦ ?_, hfwd e P Q⟩
  simpa using hfwd e.symm (conjPermPoly e P) (conjPermPoly e Q) h

/-- Simultaneous permutation conjugation preserves and reflects polynomial invertibility. -/
theorem hasPolyInverse_conjPermPoly_iff (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) :
    HasPolyInverse (conjPermPoly e P) ↔ HasPolyInverse P := by
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨conjPermPoly e.symm Q,
      (isPolyInverse_conjPermPoly_iff e P (conjPermPoly e.symm Q)).mp ?_⟩
    simpa [conjPermPoly_conjPermPoly_symm] using hQ
  · rintro ⟨Q, hQ⟩
    exact ⟨conjPermPoly e Q, (isPolyInverse_conjPermPoly_iff e P Q).mpr hQ⟩

/-- Conjugating a triangular map `triangularPolyMap r f` by a permutation `e` permutes the diagonal
entries by `e` and conjugates `f` by `e`. -/
theorem conjPermPoly_triangularPolyMap {n : ℕ} (e : Equiv.Perm (Fin n)) (r : Fin n → R)
    (f : Fin n → MvPolynomial (Fin n) R) :
    conjPermPoly e (triangularPolyMap r f) = triangularPolyMap (r ∘ e) (conjPermPoly e f) := by
  refine _root_.funext fun i ↦ ?_
  simp [conjPermPoly_apply, triangularPolyMap_apply]

end PermConjSemiring

section PermConjRing

variable {R ι : Type*} [CommRing R]

/-- The formal Jacobian determinant of `conjPermPoly e P` equals `rename e.symm` applied to the
formal Jacobian determinant of `P`. -/
theorem det_jacobianMatrix_conjPermPoly [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (P : ι → MvPolynomial ι R) :
    (PaperLib.MvPolynomial.jacobianMatrix (conjPermPoly e P)).det = rename e.symm
      (PaperLib.MvPolynomial.jacobianMatrix P).det := by
  rw [conjPermPoly_def, jacobianMatrix_rename_perm]
  have hmap : (((PaperLib.MvPolynomial.jacobianMatrix P).submatrix e e).map (rename e.symm)).det =
      rename e.symm ((PaperLib.MvPolynomial.jacobianMatrix P).submatrix e e).det :=
    ((rename e.symm).map_det ((PaperLib.MvPolynomial.jacobianMatrix P).submatrix e e)).symm
  rw [hmap, Matrix.det_submatrix_equiv_self]

/-- Explicit inverse formula for a polynomial map `triangularPolyMap (fun i ↦ (r i : R)) f` whose
permutation conjugate `conjPermPoly e f` is strictly lower triangular. -/
theorem isPolyInverse_triangularPolyMap_conjPermPoly_inv {n : ℕ} (e : Equiv.Perm (Fin n))
    (r : Fin n → Rˣ) {f : Fin n → MvPolynomial (Fin n) R}
    (hf : IsStrictlyLowerTriangularPoly (conjPermPoly e f)) :
    IsPolyInverse (triangularPolyMap (fun i ↦ (r i : R)) f)
      (conjPermPoly e.symm (triangularPolyInv (r ∘ e) (conjPermPoly e f))) := by
  rw [← isPolyInverse_conjPermPoly_iff e, conjPermPoly_triangularPolyMap,
    conjPermPoly_conjPermPoly_symm]
  exact isPolyInverse_triangularPolyMap_triangularPolyInv (r ∘ e) hf

/-- If `f` becomes strictly lower triangular after some coordinate permutation and every diagonal
entry `r i` is a unit, then `triangularPolyMap r f` has a polynomial inverse. -/
theorem hasPolyInverse_of_exists_perm_triangular {n : ℕ} {r : Fin n → R} (hr : ∀ i, IsUnit (r i))
    {f : Fin n → MvPolynomial (Fin n) R}
    (hf : ∃ e : Equiv.Perm (Fin n), IsStrictlyLowerTriangularPoly (conjPermPoly e f)) :
    HasPolyInverse (triangularPolyMap r f) := by
  obtain ⟨e, he⟩ := hf
  let u : Fin n → Rˣ := fun i ↦ (hr i).unit
  have hu : (fun i ↦ (u i : R)) = r := _root_.funext fun i ↦ (hr i).unit_spec
  rw [← hu]
  exact ⟨conjPermPoly e.symm (triangularPolyInv (u ∘ e) (conjPermPoly e f)),
    isPolyInverse_triangularPolyMap_conjPermPoly_inv e u he⟩

end PermConjRing

/-! ### 6. Concrete positive and negative witnesses over `ℤ` -/

section Witnesses

/-- Concrete quadratic shear perturbation `g(X₀, X₁) = (0, X₀^2)` over `ℤ` is strictly lower
triangular. -/
theorem isStrictlyLowerTriangularPoly_shearInt :
    IsStrictlyLowerTriangularPoly
      (fun i : Fin 2 ↦ if i = 0 then 0 else (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) := by
  intro i j hj
  fin_cases i
  · simp at hj
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, hne, ↓reduceIte] at hj
    have hsub : ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2).vars ⊆ {0} :=
      (vars_pow _ _).trans (by simp [vars_X])
    have hj0 : j = 0 := Finset.mem_singleton.mp (hsub hj)
    subst hj0
    decide

/-- Each coordinate of the quadratic shear perturbation `(0, X₀^2)` over `ℤ` has order at least
`2` at `0`. -/
theorem two_le_orderAt_zero_shearInt (i : Fin 2) :
    (2 : ℕ∞) ≤ orderAt
      (if i = 0 then (0 : MvPolynomial (Fin 2) ℤ) else (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) 0 := by
  fin_cases i
  · simp [orderAt_zero]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, hne, ↓reduceIte, two_le_orderAt_zero_iff_coeff]
    have hsq : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 2 =
        monomial (Finsupp.single (0 : Fin 2) 2) 1 := by
      rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hsq]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [coeff_monomial, ite_eq_right]
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp at this
    · rw [coeff_monomial, ite_eq_right]
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      by_cases hj : j = 0
      · subst hj
        simp at this
      · simp [Finsupp.single_eq_of_ne (Ne.symm hj)] at this

/-- Explicit evaluation of `triangularPolyInv` on the quadratic shear `(X₀, X₁ + X₀^2)` over `ℤ`
yields `(X₀, X₁ - X₀^2)`. -/
theorem triangularPolyInv_shearInt :
    triangularPolyInv (fun _ : Fin 2 ↦ (1 : ℤˣ))
      (fun i : Fin 2 ↦ if i = 0 then 0 else (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) =
      fun i : Fin 2 ↦ if i = 0 then X 0 else X 1 - X 0 ^ 2 := by
  have htri := isStrictlyLowerTriangularPoly_shearInt
  have h0 : triangularPolyInv (fun _ : Fin 2 ↦ (1 : ℤˣ))
      (fun i : Fin 2 ↦ if i = 0 then 0 else (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) 0 = X 0 := by
    rw [triangularPolyInv_eq _ htri 0]
    simp
  refine _root_.funext fun i ↦ ?_
  fin_cases i
  · exact h0
  · change triangularPolyInv (fun _ : Fin 2 ↦ (1 : ℤˣ))
      (fun i : Fin 2 ↦ if i = 0 then 0 else (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) 1 =
      if (1 : Fin 2) = 0 then X 0 else X 1 - X 0 ^ 2
    rw [triangularPolyInv_eq _ htri 1]
    simp [h0]

/-- Concrete positive witness: `P(X₀, X₁) = (X₀, X₁ + X₀^2)` and `Q(X₀, X₁) = (X₀, X₁ - X₀^2)` over
`ℤ` satisfy `IsPolyInverse P Q`. -/
theorem isPolyInverse_shearInt :
    IsPolyInverse
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1 + X 0 ^ 2)
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1 - X 0 ^ 2) := by
  have hinv := isPolyInverse_triangularPolyMap_triangularPolyInv (fun _ : Fin 2 ↦ (1 : ℤˣ))
    isStrictlyLowerTriangularPoly_shearInt
  rw [triangularPolyInv_shearInt] at hinv
  have hmap : triangularPolyMap (fun _ : Fin 2 ↦ ((1 : ℤˣ) : ℤ))
      (fun i : Fin 2 ↦ if i = 0 then 0 else (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) =
      fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1 + X 0 ^ 2 := by
    refine _root_.funext fun i ↦ ?_
    fin_cases i <;> simp
  rwa [hmap] at hinv

/-- Negative witness for order `≥ 2`: `X 0` on `Fin 2` over `ℤ` does not have order at least `2`
at `0`. -/
theorem not_two_le_orderAt_zero_X_zero_int :
    ¬ (2 : ℕ∞) ≤ orderAt (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) 0 := by
  rw [two_le_orderAt_zero_iff_coeff]
  intro h
  have h1 := h.2 0
  simp [X] at h1

/-- Negative witness for `IsStrictlyLowerTriangularPoly`: the constant family `i ↦ X 1` on `Fin 2`
over `ℤ` is not strictly lower triangular. -/
theorem not_isStrictlyLowerTriangularPoly_const_X_one_int :
    ¬ IsStrictlyLowerTriangularPoly (fun _ : Fin 2 ↦ (X 1 : MvPolynomial (Fin 2) ℤ)) := by
  intro h
  have hlt := h 0 1 (by simp [vars_X])
  exact absurd hlt (by decide)

/-- Sharpness witness over `ℤ`: the squaring map `P(X₀) = X₀^2` has non-unit Jacobian determinant
`2 * X₀`, hence admits no polynomial inverse. -/
theorem not_hasPolyInverse_sq_fin1_int :
    ¬ HasPolyInverse (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) ℤ) ^ 2) := by
  intro hinv
  have hdet : (PaperLib.MvPolynomial.jacobianMatrix (fun _ : Fin 1 ↦
    (X 0 : MvPolynomial (Fin 1) ℤ) ^ 2)).det =
      2 * X 0 := by
    rw [Matrix.det_fin_one]
    simp
  have ⟨hC, _⟩ := hinv.det_jacobianMatrix_eq_C
  rw [hdet] at hC
  have hev1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℤ))) hC
  simp at hev1

/-- Two-variable sharpness witness over `ℤ`: the map `P(X₀, X₁) = (X₀^2, X₁)` on `Fin 2` has
non-unit Jacobian determinant `2 * X₀`, hence admits no polynomial inverse. -/
theorem not_hasPolyInverse_sq_fin2_int :
    ¬ HasPolyInverse
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2 else X 1) := by
  intro hinv
  have hdet : (PaperLib.MvPolynomial.jacobianMatrix
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2 else X 1)).det =
      2 * X 0 := by
    rw [Matrix.det_fin_two]
    simp
  have ⟨hC, _⟩ := hinv.det_jacobianMatrix_eq_C
  rw [hdet] at hC
  have hev1 := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℤ))) hC
  simp at hev1

end Witnesses

end MvPolynomial
