/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.DerivedCovering
public import PaperLib.GroupTheory.KazhdanConstant.CayleyGap
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Spectra of Abelian Lifts of Multigraphs and Simple Graphs

This module develops the spectral theory of permutation-matrix regular representations and
group-labeled lifts of finite multigraphs (`TauCeti.SerreGraph`) and finite simple graphs
(`SimpleGraph`):

1. **Right-regular permutation matrices (`Matrix.rightRegPermMatrix`)**: for a group `G`, the
   matrix `P_g(a, b) = 1` if `a * g = b` and `0` otherwise defines a group homomorphism
   `G →* Matrix.GeneralLinearGroup G R`, satisfies `P_gᵀ = P_{g⁻¹}` (so `P_g` is symmetric iff
   `g⁻¹ = g`), has `P_g ^ |G| = 1` for finite `G` (forcing all eigenvalues over any field to be
   `|G|`-th roots of unity, and over `ℂ` to lie on the unit circle), and commutes pairwise when `G`
   is abelian, admitting an explicit common eigenbasis of multiplicative characters
   `Matrix.rightRegCharBasis`.
2. **Mohar–Tayfeh-Rezaie spectral decomposition for multigraph lifts**: for a finite `SerreGraph`
   `Γ`, a finite group `Gr` with gain assignment `φ : Γ.E → Gr`, and any common eigenbasis
   `b : Module.Basis ι ℂ (Gr → ℂ)` of `{P_{φ e} | e : Γ.E}`, conjugation by `Q ⊗ I`
   block-diagonalizes the adjacency matrix of `Γ.derivedGraph φ hφ` into Hermitian fiber matrices
   `Γ.gainFiberMatrix φ (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))`,
   yielding `charpoly(A(Γ(φ))) = ∏ k, charpoly(A_k)`.
3. **Simple-graph permutation, group, and constant lifts**: ordered-edge signatures on
   `G.OrderedEdge`, general permutation lifts `G.permLift`, group lifts `G.groupLift`, constant
   lifts `G.constGroupLift`, the fiber characteristic-polynomial factorization for `G.groupLift`,
   the cospectrality criterion `SimpleGraph.adjSpectrum_groupLift_eq_of_fiberCharpoly_eq`, and the
   Kronecker-product cospectrality theorem for symmetric constant lifts
   `SimpleGraph.adjSpectrum_constGroupLift_eq`.
4. **Concrete witnesses**: a `ZMod 2`-lift of `C₄` (`cycleGraph 4`) recovering the `8`-cycle
   characteristic polynomial `(X ^ 2 - 4) * (X ^ 2 - 2) ^ 2 * X ^ 2`, and a sharpness
   counterexample (`K₁,₄` vs `C₄ ⊔ K₁` over `ZMod 3` with non-symmetric `g = 1`) showing that
   symmetry of `P_g` cannot be omitted from `adjSpectrum_constGroupLift_eq`.

## Main declarations

- `Matrix.rightRegPermMatrix`, `Matrix.rightRegPermMatrixHom`, `Matrix.rightRegPermMatrixGLHom`,
  `Matrix.isSymm_rightRegPermMatrix_iff`, `Matrix.rightRegPermMatrix_pow_card_eq_one`,
  `Matrix.eigenvalue_rightRegPermMatrix_pow_card_eq_one`.
- `Matrix.rayleighEigval`, `Matrix.rightRegCharVec`, `Matrix.rightRegCharBasis`,
  `Matrix.exists_common_eigenbasis_rightRegPermMatrix`.
- `TauCeti.SerreGraph.adjMatrix_apply_eq_sum`, `TauCeti.SerreGraph.isHermitian_adjMatrix`,
  `TauCeti.SerreGraph.gainFiberMatrix`, `TauCeti.SerreGraph.isHermitian_gainFiberMatrix`,
  `TauCeti.SerreGraph.charpoly_adjMatrix_derivedGraph_eq_prod`,
  `TauCeti.SerreGraph.roots_charpoly_adjMatrix_derivedGraph_eq_sum`.
- `SimpleGraph.OrderedEdge`, `SimpleGraph.permLift`, `SimpleGraph.groupLift`,
  `SimpleGraph.constGroupLift`, `SimpleGraph.groupLiftFiberMatrix`,
  `SimpleGraph.charpoly_adjMatrix_groupLift_eq_prod`,
  `SimpleGraph.adjSpectrum_groupLift_eq_sum`,
  `SimpleGraph.adjSpectrum_groupLift_eq_of_fiberCharpoly_eq`,
  `SimpleGraph.adjMatrix_constGroupLift_eq_kronecker`,
  `SimpleGraph.charpoly_adjMatrix_constGroupLift_of_isSymm`,
  `SimpleGraph.adjSpectrum_constGroupLift_eq`.

## References

* F. Ramezani, *Cospectral lifts of graphs*, arXiv:1601.02354 (2016) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker Polynomial

/-! ### 1. Right-Regular Permutation Matrices and Character Eigenbasis -/

namespace Matrix

section RightRegBasic

variable (G : Type*) (R : Type*) [Group G] [DecidableEq G]

/-- The right-regular permutation matrix `P_g` of `g : G` over `R`, with `(a, b)`-entry `1`
if `a * g = b` and `0` otherwise. -/
def rightRegPermMatrix [Zero R] [One R] (g : G) : Matrix G G R :=
  (Equiv.mulRight g).permMatrix R

/-- Definitional unfolding of `Matrix.rightRegPermMatrix`. -/
theorem rightRegPermMatrix_def [Zero R] [One R] (g : G) :
    rightRegPermMatrix G R g = (Equiv.mulRight g).permMatrix R := rfl

/-- Entry formula for `Matrix.rightRegPermMatrix`. -/
@[simp, grind =]
theorem rightRegPermMatrix_apply [Zero R] [One R] (g a b : G) :
    rightRegPermMatrix G R g a b = if a * g = b then 1 else 0 := by
  simp only [rightRegPermMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.coe_mulRight, Option.mem_def, Option.some.injEq, eq_comm]

/-- The identity element gives the identity matrix. -/
@[simp, grind =]
theorem rightRegPermMatrix_one [Zero R] [One R] :
    rightRegPermMatrix G R 1 = 1 := by
  ext a b; simp [Matrix.one_apply]

/-- The transpose of `P_g` is `P_{g⁻¹}`. -/
@[simp, grind =]
theorem rightRegPermMatrix_transpose [Zero R] [One R] (g : G) :
    (rightRegPermMatrix G R g)ᵀ = rightRegPermMatrix G R g⁻¹ := by
  rw [rightRegPermMatrix_def, rightRegPermMatrix_def, Matrix.transpose_permMatrix]
  congr 1; ext x; simp

/-- The conjugate transpose of `P_g` is `P_{g⁻¹}`. -/
@[simp, grind =]
theorem rightRegPermMatrix_conjTranspose [NonAssocSemiring R] [StarRing R] (g : G) :
    (rightRegPermMatrix G R g)ᴴ = rightRegPermMatrix G R g⁻¹ := by
  rw [rightRegPermMatrix_def, rightRegPermMatrix_def, Matrix.conjTranspose_permMatrix]
  congr 1; ext x; simp

/-- `P_g` is symmetric over a nontrivial `0`/`1` type if and only if `g⁻¹ = g`. -/
theorem isSymm_rightRegPermMatrix_iff [Zero R] [One R] [NeZero (1 : R)] (g : G) :
    (rightRegPermMatrix G R g).IsSymm ↔ g⁻¹ = g := by
  rw [Matrix.IsSymm, rightRegPermMatrix_transpose]
  constructor
  · intro h
    have h1 : rightRegPermMatrix G R g⁻¹ 1 g⁻¹ = rightRegPermMatrix G R g 1 g⁻¹ :=
      congrFun (congrFun h 1) g⁻¹
    simp only [rightRegPermMatrix_apply, one_mul, ↓reduceIte] at h1
    by_cases heq : g = g⁻¹
    · exact heq.symm
    · exact absurd h1.symm (by simp [heq])
  · intro h; rw [h]

end RightRegBasic

section RightRegFinite

variable (G : Type*) (R : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- Multiplication of right-regular permutation matrices is covariant: `P_{g * h} = P_g * P_h`. -/
@[simp, grind =]
theorem rightRegPermMatrix_mul [NonAssocSemiring R] (g h : G) :
    rightRegPermMatrix G R (g * h) = rightRegPermMatrix G R g * rightRegPermMatrix G R h := by
  have hcomp : Equiv.mulRight (g * h) = (Equiv.mulRight h) * (Equiv.mulRight g) := by
    ext x; simp [mul_assoc]
  rw [rightRegPermMatrix_def, rightRegPermMatrix_def, rightRegPermMatrix_def, hcomp,
    Matrix.permMatrix_mul]

/-- The right-regular permutation matrix representation `G →* Matrix G G R`. -/
def rightRegPermMatrixHom [NonAssocSemiring R] : G →* Matrix G G R where
  toFun := rightRegPermMatrix G R
  map_one' := rightRegPermMatrix_one G R
  map_mul' := rightRegPermMatrix_mul G R

@[simp, grind =]
theorem rightRegPermMatrixHom_apply [NonAssocSemiring R] (g : G) :
    rightRegPermMatrixHom G R g = rightRegPermMatrix G R g := rfl

/-- The right-regular permutation matrices commute pairwise when `H` is commutative. -/
theorem commute_rightRegPermMatrix {H : Type*} (R : Type*) [CommGroup H] [Fintype H] [DecidableEq H]
    [NonAssocSemiring R] (g h : H) :
    Commute (rightRegPermMatrix H R g) (rightRegPermMatrix H R h) := by
  rw [Commute, SemiconjBy, ← rightRegPermMatrix_mul, ← rightRegPermMatrix_mul, mul_comm]

/-- Right-regular permutation representation into `Matrix.GeneralLinearGroup G R`. -/
def rightRegPermMatrixGLHom [CommRing R] : G →* Matrix.GeneralLinearGroup G R where
  toFun g :=
    ⟨rightRegPermMatrix G R g, rightRegPermMatrix G R g⁻¹,
      by rw [← rightRegPermMatrix_mul, mul_inv_cancel, rightRegPermMatrix_one],
      by rw [← rightRegPermMatrix_mul, inv_mul_cancel, rightRegPermMatrix_one]⟩
  map_one' := Units.ext (rightRegPermMatrix_one G R)
  map_mul' g h := Units.ext (rightRegPermMatrix_mul G R g h)

@[simp, grind =]
theorem rightRegPermMatrixGLHom_apply [CommRing R] (g : G) :
    ((rightRegPermMatrixGLHom G R g : Matrix G G R)) = rightRegPermMatrix G R g := rfl

/-- Powers of `P_g` match group powers: `P_g ^ k = P_{g ^ k}`. -/
@[simp, grind =]
theorem rightRegPermMatrix_pow [Semiring R] (g : G) (k : ℕ) :
    rightRegPermMatrix G R g ^ k = rightRegPermMatrix G R (g ^ k) :=
  (map_pow (rightRegPermMatrixHom G R) g k).symm

/-- For a finite group `G` of order `n`, `P_g ^ n = 1` for every `g : G`. -/
theorem rightRegPermMatrix_pow_card_eq_one [Semiring R] (g : G) :
    rightRegPermMatrix G R g ^ Fintype.card G = 1 := by
  rw [rightRegPermMatrix_pow, pow_card_eq_one, rightRegPermMatrix_one]

/-- Every eigenvalue of `P_g` over a field `K` is an `|G|`-th root of unity. -/
theorem eigenvalue_rightRegPermMatrix_pow_card_eq_one {K : Type*} [Field K] (g : G) {μ : K}
    {v : G → K} (hv : v ≠ 0) (heig : rightRegPermMatrix G K g *ᵥ v = μ • v) :
    μ ^ Fintype.card G = 1 := by
  have hpow : ∀ k : ℕ, (rightRegPermMatrix G K g ^ k) *ᵥ v = μ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ']
      congr 1; ring
  have h1 : (1 : Matrix G G K) *ᵥ v = μ ^ Fintype.card G • v := by
    rw [← rightRegPermMatrix_pow_card_eq_one G K g, hpow]
  rw [Matrix.one_mulVec] at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hci := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at hci
  exact mul_right_cancel₀ hi (hci.symm.trans (one_mul (v i)).symm)

/-- Over `ℂ`, every eigenvalue of `P_g` satisfies `μ⁻¹ = star μ`. -/
theorem eigenvalue_rightRegPermMatrix_inv_eq_star (g : G) {μ : ℂ} {v : G → ℂ} (hv : v ≠ 0)
    (heig : rightRegPermMatrix G ℂ g *ᵥ v = μ • v) :
    μ⁻¹ = star μ := by
  have hpow : μ ^ Fintype.card G = 1 :=
    eigenvalue_rightRegPermMatrix_pow_card_eq_one G g hv heig
  have hnorm_pow : ‖μ‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hnorm : ‖μ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hpos.ne').mp hnorm_pow
  have hmul : μ * star μ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm]
    norm_num
  exact inv_eq_of_mul_eq_one_right hmul

end RightRegFinite

section Eigenbasis

variable {n : Type*} [Fintype n]

/-- The Rayleigh quotient `(vᴴ ⬝ᵥ A *ᵥ v) / (vᴴ ⬝ᵥ v)` extracting the eigenvalue of a matrix
`A : Matrix n n ℂ` on a nonzero eigenvector `v : n → ℂ`. -/
noncomputable def rayleighEigval (A : Matrix n n ℂ) (v : n → ℂ) : ℂ :=
  dotProduct (star v) (A *ᵥ v) / dotProduct (star v) v

/-- Definitional unfolding of `Matrix.rayleighEigval`. -/
theorem rayleighEigval_def (A : Matrix n n ℂ) (v : n → ℂ) :
    rayleighEigval A v = dotProduct (star v) (A *ᵥ v) / dotProduct (star v) v := rfl

private lemma dotProduct_star_self_ne_zero {v : n → ℂ} (hv : v ≠ 0) :
    dotProduct (star v) v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ j : n, ‖v j‖ ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos ?_⟩
    exact norm_pos_iff.mpr hi
  have heq : dotProduct (star v) v = ((∑ j : n, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum]
    push_cast; rfl
  rw [heq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- On any nonzero eigenvector `v` of `A`, `Matrix.rayleighEigval A v` recovers the exact
eigenvalue. -/
theorem rayleighEigval_eq_of_mulVec {A : Matrix n n ℂ} {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (heig : A *ᵥ v = μ • v) :
    rayleighEigval A v = μ := by
  rw [rayleighEigval_def, heig, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (dotProduct_star_self_ne_zero hv)]

/-- If `v` is an eigenvector of `A`, then `A *ᵥ v = rayleighEigval A v • v`. -/
theorem mulVec_eq_rayleighEigval_smul {A : Matrix n n ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (h : ∃ μ : ℂ, A *ᵥ v = μ • v) :
    A *ᵥ v = rayleighEigval A v • v := by
  obtain ⟨μ, hμ⟩ := h
  rw [rayleighEigval_eq_of_mulVec hv hμ, hμ]

end Eigenbasis

section AbelianCharBasis

variable (G : Type*) [CommGroup G]

/-- The complex character vector `g ↦ ψ (Additive.ofMul g)` associated to an additive character
`ψ : AddChar (Additive G) ℂ`. -/
def rightRegCharVec (ψ : AddChar (Additive G) ℂ) (g : G) : ℂ :=
  ψ (Additive.ofMul g)

/-- Definitional unfolding of `Matrix.rightRegCharVec`. -/
theorem rightRegCharVec_def (ψ : AddChar (Additive G) ℂ) (g : G) :
    rightRegCharVec G ψ g = ψ (Additive.ofMul g) := rfl

/-- Every character vector `Matrix.rightRegCharVec G ψ` is an eigenvector of `P_g` with eigenvalue
`ψ (Additive.ofMul g)`. -/
theorem rightRegPermMatrix_mulVec_rightRegCharVec [Fintype G] [DecidableEq G]
    (ψ : AddChar (Additive G) ℂ) (g : G) :
    rightRegPermMatrix G ℂ g *ᵥ rightRegCharVec G ψ =
      ψ (Additive.ofMul g) • rightRegCharVec G ψ := by
  ext a
  simp only [Matrix.mulVec, dotProduct, rightRegPermMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    rightRegCharVec_def, ofMul_mul, AddChar.map_add_eq_mul, mul_comm]

/-- The canonical common eigenbasis of `G → ℂ` formed by the complex characters of a finite
abelian group `G`. -/
noncomputable def rightRegCharBasis [Fintype G] :
    Module.Basis (AddChar (Additive G) ℂ) ℂ (G → ℂ) :=
  let eFun : (Additive G → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f g ↦ f (Additive.ofMul g)
      invFun := fun f x ↦ f (Additive.toMul x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlin : LinearIndependent ℂ (fun ψ : AddChar (Additive G) ℂ ↦ (ψ : Additive G → ℂ)) :=
    AddChar.linearIndependent (Additive G) ℂ
  have hcard : Fintype.card (AddChar (Additive G) ℂ) =
      Module.finrank ℂ (Additive G → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, AddChar.card_eq]
  (basisOfLinearIndependentOfCardEqFinrank hlin hcard).map eFun

@[simp, grind =]
theorem rightRegCharBasis_apply [Fintype G] (ψ : AddChar (Additive G) ℂ) (g : G) :
    rightRegCharBasis G ψ g = ψ (Additive.ofMul g) := by
  simp only [rightRegCharBasis, Module.Basis.map_apply, LinearEquiv.coe_mk,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- `rightRegCharBasis G ψ` equals `rightRegCharVec G ψ` as a function `G → ℂ`. -/
theorem rightRegCharBasis_eq_rightRegCharVec [Fintype G] (ψ : AddChar (Additive G) ℂ) :
    rightRegCharBasis G ψ = rightRegCharVec G ψ :=
  funext (rightRegCharBasis_apply G ψ)

/-- Every finite abelian group `G` admits a basis of `G → ℂ` consisting of common eigenvectors of
all right-regular permutation matrices `P_g` (`g : G`). -/
theorem exists_common_eigenbasis_rightRegPermMatrix [Fintype G] [DecidableEq G] :
    ∃ (b : Module.Basis (AddChar (Additive G) ℂ) ℂ (G → ℂ)),
      ∀ (ψ : AddChar (Additive G) ℂ) (g : G),
        ∃ μ : ℂ, rightRegPermMatrix G ℂ g *ᵥ b ψ = μ • b ψ :=
  ⟨rightRegCharBasis G, fun ψ g ↦ ⟨ψ (Additive.ofMul g), by
    rw [rightRegCharBasis_eq_rightRegCharVec]
    exact rightRegPermMatrix_mulVec_rightRegCharVec G ψ g⟩⟩

end AbelianCharBasis

/-! ### 2. Conjugation and Block-Diagonalization Helpers -/

section ConjugationHelpers

private lemma charpoly_conj_of_mul_eq_one {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (Q : Matrix m n R) (Q' : Matrix n m R) (hcard : Fintype.card m = Fintype.card n)
    (h2 : Q * Q' = 1) (A : Matrix m m R) :
    (Q' * A * Q).charpoly = A.charpoly := by
  have hcomm := Matrix.charpoly_mul_comm' Q' (A * Q)
  rw [← Matrix.mul_assoc, hcard] at hcomm
  have hreg : IsRegular (Polynomial.X ^ Fintype.card n : R[X]) :=
    Polynomial.Monic.isRegular (Polynomial.monic_X_pow _)
  rw [hreg.left.eq_iff.mp hcomm, Matrix.mul_assoc, h2, Matrix.mul_one]

private lemma charpoly_blockDiagonal_eq_prod {m o R : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] [CommRing R] (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).charpoly = ∏ i : o, (M i).charpoly := by
  let e : (Σ _ : o, m) ≃ m × o :=
    ⟨fun ⟨i, a⟩ ↦ (a, i), fun ⟨a, i⟩ ↦ ⟨i, a⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hre : Matrix.reindex e e (Matrix.blockDiagonal' M) = Matrix.blockDiagonal M := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Matrix.blockDiagonal'_apply, e, Equiv.coe_fn_symm_mk]
    split_ifs with h <;> first | (subst h; rfl) | rfl
  rw [← hre, Matrix.charpoly_reindex, Matrix.charpoly_blockDiagonal']

private lemma basis_toMatrix_conj_eq_diagonal {G ι : Type*} [Fintype G] [Finite ι]
    [DecidableEq ι] (b : Module.Basis ι ℂ (G → ℂ))
    (A : Matrix G G ℂ) (μ : ι → ℂ) (heig : ∀ k : ι, A *ᵥ b k = μ k • b k) :
    b.toMatrix (Pi.basisFun ℂ G) * A * (Pi.basisFun ℂ G).toMatrix b = Matrix.diagonal μ := by
  classical
  cases nonempty_fintype ι
  let Q := (Pi.basisFun ℂ G).toMatrix b
  let Q' := b.toMatrix (Pi.basisFun ℂ G)
  have hQ'Q : Q' * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun ℂ G)
  have hAQ : A * Q = Q * Matrix.diagonal μ := by
    ext g k
    have hcol : Q *ᵥ Pi.single k (1 : ℂ) = b k := by
      ext x
      simp only [Q, Matrix.mulVec_single_one, Matrix.col_apply, Module.Basis.toMatrix_apply,
        Pi.basisFun_repr]
    have hsmul : Pi.single k (μ k) = μ k • Pi.single k (1 : ℂ) := by
      ext j; by_cases hj : j = k <;> simp [hj]
    have hmul : (A * Q) *ᵥ Pi.single k (1 : ℂ) =
        (Q * Matrix.diagonal μ) *ᵥ Pi.single k (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hcol, heig k, ← Matrix.mulVec_mulVec,
        Matrix.diagonal_mulVec_single, mul_one, hsmul, Matrix.mulVec_smul, hcol]
    simpa [Matrix.mulVec_single_one] using congrFun hmul g
  calc Q' * A * Q = Q' * (A * Q) := Matrix.mul_assoc _ _ _
    _ = Q' * (Q * Matrix.diagonal μ) := by rw [hAQ]
    _ = (Q' * Q) * Matrix.diagonal μ := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal μ := by rw [hQ'Q, Matrix.one_mul]

end ConjugationHelpers

end Matrix

/-! ### 3. Mohar–Tayfeh-Rezaie Spectral Decomposition for Multigraph Lifts -/

namespace TauCeti.SerreGraph

section SerreAdj

universe u v

/-- Under finiteness of darts and decidable vertex equality, `(Γ.adjMatrix R) u v` equals the
sum over all darts `e : Γ.E` with source `u` and target `v` of `1`. -/
theorem adjMatrix_apply_eq_sum (Γ : SerreGraph.{u, v}) (R : Type*) [Semiring R]
    [Fintype Γ.E] [DecidableEq Γ.V] (u v : Γ.V) :
    Γ.adjMatrix R u v = ∑ e : Γ.E, if Γ.src e = u ∧ Γ.tgt e = v then 1 else 0 := by
  classical
  have hset : ({e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v} : Set Γ.E) =
      ↑(Finset.univ.filter fun e : Γ.E ↦ Γ.src e = u ∧ Γ.tgt e = v) := by
    ext e; simp
  rw [adjMatrix_apply, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The complex adjacency matrix of any `SerreGraph` is Hermitian. -/
theorem isHermitian_adjMatrix (Γ : SerreGraph.{u, v}) :
    (Γ.adjMatrix ℂ).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, adjMatrix_apply, star_natCast]
  simpa [Matrix.transpose_apply, adjMatrix_apply] using (isSymm_adjMatrix Γ ℂ).apply u v

/-- The `μ`-weighted fiber adjacency matrix `A_x` of a gain graph `(Γ, φ)`, whose `(u, v)`-entry
sums `μ (φ e)` over all darts `e : Γ.E` from `u` to `v`. -/
def gainFiberMatrix (Γ : SerreGraph.{u, v}) {Gr : Type*} (φ : Γ.E → Gr) (μ : Gr → ℂ)
    [Fintype Γ.E] [DecidableEq Γ.V] :
    Matrix Γ.V Γ.V ℂ :=
  Matrix.of fun u v ↦ ∑ e : Γ.E, if Γ.src e = u ∧ Γ.tgt e = v then μ (φ e) else 0

/-- Definitional unfolding of `TauCeti.SerreGraph.gainFiberMatrix`. -/
theorem gainFiberMatrix_def (Γ : SerreGraph.{u, v}) {Gr : Type*} (φ : Γ.E → Gr) (μ : Gr → ℂ)
    [Fintype Γ.E] [DecidableEq Γ.V] :
    Γ.gainFiberMatrix φ μ =
      Matrix.of fun u v ↦ ∑ e : Γ.E, if Γ.src e = u ∧ Γ.tgt e = v then μ (φ e) else 0 := rfl

@[simp, grind =]
theorem gainFiberMatrix_apply (Γ : SerreGraph.{u, v}) {Gr : Type*} (φ : Γ.E → Gr) (μ : Gr → ℂ)
    [Fintype Γ.E] [DecidableEq Γ.V] (u v : Γ.V) :
    Γ.gainFiberMatrix φ μ u v = ∑ e : Γ.E, if Γ.src e = u ∧ Γ.tgt e = v then μ (φ e) else 0 := rfl

/-- When `μ (φ (Γ.rev e)) = star (μ (φ e))` for every dart `e`, the fiber matrix
`Γ.gainFiberMatrix φ μ` is Hermitian. -/
theorem isHermitian_gainFiberMatrix (Γ : SerreGraph.{u, v}) {Gr : Type*} (φ : Γ.E → Gr)
    (μ : Gr → ℂ) [Fintype Γ.E] [DecidableEq Γ.V]
    (hstar : ∀ e : Γ.E, μ (φ (Γ.rev e)) = star (μ (φ e))) :
    (Γ.gainFiberMatrix φ μ).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, gainFiberMatrix_apply, star_sum]
  refine (Fintype.sum_equiv ⟨Γ.rev, Γ.rev, Γ.rev_rev, Γ.rev_rev⟩ _ _ fun e ↦ ?_).symm
  simp only [Equiv.coe_fn_mk, Γ.src_rev, Γ.tgt_rev, and_comm]
  split_ifs
  · simpa [Γ.rev_rev] using hstar (Γ.rev e)
  · exact (star_zero _).symm

/-- For a gain assignment `φ : Γ.E → Gr` into a finite group `Gr` and a common eigenvector `v`
of `{P_{φ e} | e : Γ.E}`, the fiber matrix with weights `g ↦ rayleighEigval (P_g) v` is
Hermitian. -/
theorem isHermitian_gainFiberMatrix_rayleigh (Γ : SerreGraph.{u, v}) {Gr : Type*} [Group Gr]
    [Fintype Gr] [DecidableEq Gr] [Fintype Γ.E] [DecidableEq Γ.V] {φ : Γ.E → Gr}
    (hφ : Γ.IsGainAssignment φ) {v : Gr → ℂ} (hv : v ≠ 0)
    (heig : ∀ e : Γ.E, ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (φ e) *ᵥ v = μ • v) :
    (Γ.gainFiberMatrix φ
      (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) v)).IsHermitian := by
  refine Γ.isHermitian_gainFiberMatrix φ _ fun e ↦ ?_
  have he := Matrix.mulVec_eq_rayleighEigval_smul hv (heig e)
  set μ := Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ (φ e)) v
  have hstar : μ⁻¹ = star μ := Matrix.eigenvalue_rightRegPermMatrix_inv_eq_star Gr (φ e) hv he
  have hinv_eig : Matrix.rightRegPermMatrix Gr ℂ (φ e)⁻¹ *ᵥ v = μ⁻¹ • v := by
    have hmul : Matrix.rightRegPermMatrix Gr ℂ (φ e)⁻¹ *ᵥ
        (Matrix.rightRegPermMatrix Gr ℂ (φ e) *ᵥ v) =
        Matrix.rightRegPermMatrix Gr ℂ (φ e)⁻¹ *ᵥ (μ • v) := congrArg _ he
    rw [Matrix.mulVec_mulVec, ← Matrix.rightRegPermMatrix_mul, inv_mul_cancel,
      Matrix.rightRegPermMatrix_one, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    have hne : μ ≠ 0 := fun hz ↦ hv (by simpa [hz] using hmul)
    calc Matrix.rightRegPermMatrix Gr ℂ (φ e)⁻¹ *ᵥ v
        = μ⁻¹ • (μ • (Matrix.rightRegPermMatrix Gr ℂ (φ e)⁻¹ *ᵥ v)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = μ⁻¹ • v := by rw [← hmul]
  rw [hφ e, Matrix.rayleighEigval_eq_of_mulVec hv hinv_eig, hstar]

private lemma adjMatrix_derivedGraph_eq_sum_kronecker (Γ : SerreGraph.{u, v}) {Gr : Type*}
    [Group Gr] [Finite Gr] [DecidableEq Gr] [Fintype Γ.E] [DecidableEq Γ.V] {φ : Γ.E → Gr}
    (hφ : Γ.IsGainAssignment φ) :
    (Γ.derivedGraph φ hφ).adjMatrix ℂ =
      ∑ e : Γ.E, Matrix.rightRegPermMatrix Gr ℂ (φ e) ⊗ₖ
        Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ) := by
  cases nonempty_fintype Gr
  let _ : Fintype (Γ.derivedGraph φ hφ).E := inferInstanceAs (Fintype (Gr × Γ.E))
  let _ : DecidableEq (Γ.derivedGraph φ hφ).V := inferInstanceAs (DecidableEq (Gr × Γ.V))
  ext ⟨a, u⟩ ⟨b, v⟩
  rw [adjMatrix_apply_eq_sum]
  change (∑ e : Gr × Γ.E, if (Γ.derivedGraph φ hφ).src e = (a, u) ∧
      (Γ.derivedGraph φ hφ).tgt e = (b, v) then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [derivedGraph_src, derivedGraph_tgt, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.single_apply, Matrix.rightRegPermMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · by_cases hsrc : Γ.src e = u <;> by_cases htgt : Γ.tgt e = v <;>
      by_cases hmul : a * φ e = b <;> simp [hsrc, htgt, hmul] <;> grind
  · intro g _ hga
    have hne : ¬((g, Γ.src e) = (a, u) ∧ (g * φ e, Γ.tgt e) = (b, v)) := fun h ↦
      hga (congrArg Prod.fst h.1)
    simp [hne]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Mohar–Tayfeh-Rezaie spectral decomposition** for lifts of finite multigraphs: for any
finite `SerreGraph` `Γ`, finite group `Gr`, gain assignment `φ : Γ.E → Gr`, and common
eigenbasis `b : Module.Basis ι ℂ (Gr → ℂ)` of `{P_{φ e} | e : Γ.E}`, the characteristic
polynomial of `Γ.derivedGraph φ hφ` factors as the product of the characteristic polynomials of
the fiber matrices `Γ.gainFiberMatrix φ (fun g ↦ Matrix.rayleighEigval (P_g) (b k))`. -/
theorem charpoly_adjMatrix_derivedGraph_eq_prod (Γ : SerreGraph.{u, v}) {Gr ι : Type*} [Group Gr]
    [Fintype Gr] [DecidableEq Gr] [Fintype ι] [Fintype Γ.E] [Fintype Γ.V]
    [DecidableEq Γ.V] {φ : Γ.E → Gr} (hφ : Γ.IsGainAssignment φ)
    (b : Module.Basis ι ℂ (Gr → ℂ))
    (heig : ∀ (k : ι) (e : Γ.E), ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (φ e) *ᵥ b k = μ • b k) :
    let _ : Fintype (Γ.derivedGraph φ hφ).V := inferInstanceAs (Fintype (Gr × Γ.V))
    let _ : DecidableEq (Γ.derivedGraph φ hφ).V := inferInstanceAs (DecidableEq (Gr × Γ.V))
    ((Γ.derivedGraph φ hφ).adjMatrix ℂ).charpoly =
      ∏ k : ι, (Γ.gainFiberMatrix φ
        (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly := by
  classical
  let _ : Fintype (Γ.derivedGraph φ hφ).V := inferInstanceAs (Fintype (Gr × Γ.V))
  let _ : DecidableEq (Γ.derivedGraph φ hφ).V := inferInstanceAs (DecidableEq (Gr × Γ.V))
  let Q : Matrix Gr ι ℂ := (Pi.basisFun ℂ Gr).toMatrix b
  let Q' : Matrix ι Gr ℂ := b.toMatrix (Pi.basisFun ℂ Gr)
  have hQQ' : Q * Q' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ Gr) b
  have hcard : Fintype.card (Gr × Γ.V) = Fintype.card (ι × Γ.V) := by
    simp only [Fintype.card_prod]
    have hι : Fintype.card Gr = Fintype.card ι := by
      have h1 := Module.finrank_eq_card_basis (Pi.basisFun ℂ Gr)
      have h2 := Module.finrank_eq_card_basis b
      exact h1.symm.trans h2
    rw [hι]
  let Qext : Matrix (Gr × Γ.V) (ι × Γ.V) ℂ := Q ⊗ₖ (1 : Matrix Γ.V Γ.V ℂ)
  let Q'ext : Matrix (ι × Γ.V) (Gr × Γ.V) ℂ := Q' ⊗ₖ (1 : Matrix Γ.V Γ.V ℂ)
  have h2 : Qext * Q'ext = 1 := by
    rw [← Matrix.mul_kronecker_mul, hQQ', Matrix.one_mul, Matrix.one_kronecker_one]
  let lam : ι → Gr → ℂ := fun k g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k)
  have hdiag : ∀ e : Γ.E,
      Q' * Matrix.rightRegPermMatrix Gr ℂ (φ e) * Q = Matrix.diagonal (fun k ↦ lam k (φ e)) := by
    intro e
    exact Matrix.basis_toMatrix_conj_eq_diagonal b (Matrix.rightRegPermMatrix Gr ℂ (φ e))
      (fun k ↦ lam k (φ e)) fun k ↦ Matrix.mulVec_eq_rayleighEigval_smul (b.ne_zero k) (heig k e)
  have hconj : Q'ext * (Γ.derivedGraph φ hφ).adjMatrix ℂ * Qext =
      Matrix.reindex (Equiv.prodComm Γ.V ι) (Equiv.prodComm Γ.V ι)
        (Matrix.blockDiagonal fun k : ι ↦ Γ.gainFiberMatrix φ (lam k)) := by
    rw [adjMatrix_derivedGraph_eq_sum_kronecker Γ hφ, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ e : Γ.E,
        Q'ext * (Matrix.rightRegPermMatrix Gr ℂ (φ e) ⊗ₖ
          Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ)) * Qext =
          Matrix.reindex (Equiv.prodComm Γ.V ι) (Equiv.prodComm Γ.V ι)
            (Matrix.blockDiagonal fun k : ι ↦
              lam k (φ e) • Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ)) := by
      intro e
      calc Q'ext * (Matrix.rightRegPermMatrix Gr ℂ (φ e) ⊗ₖ
              Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ)) * Qext
          = (Q' * Matrix.rightRegPermMatrix Gr ℂ (φ e) * Q) ⊗ₖ
              (1 * Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ) * 1) := by
              simp only [Qext, Q'ext, ← Matrix.mul_kronecker_mul]
        _ = Matrix.diagonal (fun k ↦ lam k (φ e)) ⊗ₖ
              Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ) := by
              rw [hdiag e, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.reindex (Equiv.prodComm Γ.V ι) (Equiv.prodComm Γ.V ι)
              (Matrix.blockDiagonal fun k : ι ↦
                lam k (φ e) • Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ)) :=
              Matrix.diagonal_kronecker _ _
    have hsum_reindex : (∑ e : Γ.E, Matrix.reindex (Equiv.prodComm Γ.V ι) (Equiv.prodComm Γ.V ι)
        (Matrix.blockDiagonal fun k : ι ↦
          lam k (φ e) • Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ))) =
        Matrix.reindex (Equiv.prodComm Γ.V ι) (Equiv.prodComm Γ.V ι)
          (∑ e : Γ.E, Matrix.blockDiagonal fun k : ι ↦
            lam k (φ e) • Matrix.single (Γ.src e) (Γ.tgt e) (1 : ℂ)) := by
      ext ⟨u, k₁⟩ ⟨v, k₂⟩
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e, hsum_reindex]
    congr 1
    ext ⟨u, k₁⟩ ⟨v, k₂⟩
    simp only [Matrix.sum_apply, Matrix.blockDiagonal_apply, gainFiberMatrix_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with hk
    · subst hk
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hsrc : Γ.src e = u <;> by_cases htgt : Γ.tgt e = v <;>
        simp [hsrc, htgt]
    · simp
  dsimp only
  rw [← Matrix.charpoly_conj_of_mul_eq_one Qext Q'ext hcard h2, hconj, Matrix.charpoly_reindex,
    Matrix.charpoly_blockDiagonal_eq_prod]

/-- Complex eigenvalue-multiset decomposition for `Γ.derivedGraph φ hφ`: the multiset of roots of
the adjacency characteristic polynomial is the multiset sum of the fiber spectra. -/
theorem roots_charpoly_adjMatrix_derivedGraph_eq_sum (Γ : SerreGraph.{u, v}) {Gr ι : Type*}
    [Group Gr] [Fintype Gr] [DecidableEq Gr] [Fintype ι] [Fintype Γ.E] [Fintype Γ.V]
    [DecidableEq Γ.V] {φ : Γ.E → Gr} (hφ : Γ.IsGainAssignment φ)
    (b : Module.Basis ι ℂ (Gr → ℂ))
    (heig : ∀ (k : ι) (e : Γ.E), ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (φ e) *ᵥ b k = μ • b k) :
    let _ : Fintype (Γ.derivedGraph φ hφ).V := inferInstanceAs (Fintype (Gr × Γ.V))
    let _ : DecidableEq (Γ.derivedGraph φ hφ).V := inferInstanceAs (DecidableEq (Gr × Γ.V))
    ((Γ.derivedGraph φ hφ).adjMatrix ℂ).charpoly.roots =
      ∑ k : ι, (Γ.gainFiberMatrix φ (fun g ↦
        Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly.roots := by
  classical
  have hprod := charpoly_adjMatrix_derivedGraph_eq_prod Γ hφ b heig
  dsimp only at hprod ⊢
  rw [hprod, Polynomial.roots_prod]
  · rw [Finset.sum_eq_multiset_sum]; rfl
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Matrix.charpoly_monic _).ne_zero

end SerreAdj

end TauCeti.SerreGraph

/-! ### 4. Simple-Graph Lifts, Fiber Factorization, and Constant Involution Lifts -/

namespace SimpleGraph

section LiftDefs

variable {V : Type*} (G : SimpleGraph V)

/-- The set `Ė(G)` of ordered edges `(i, j)` with `i < j` and `G.Adj i j`. -/
abbrev OrderedEdge [LT V] : Type _ :=
  { e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2 }

/-- A general permutation lift `G(s)` on `V × F` associated to a map `s : G.OrderedEdge → Perm F`.
For `u < v` adjacent in `G`, `(u, a)` is adjacent to `(v, b)` iff `s (u, v) a = b`. -/
def permLift [LinearOrder V] {F : Type*} (s : G.OrderedEdge → Equiv.Perm F) :
    SimpleGraph (V × F) where
  Adj x y :=
    (∃ (huv : x.1 < y.1) (hadj : G.Adj x.1 y.1), s ⟨(x.1, y.1), huv, hadj⟩ x.2 = y.2) ∨
    (∃ (hvu : y.1 < x.1) (hadj : G.Adj y.1 x.1), s ⟨(y.1, x.1), hvu, hadj⟩ y.2 = x.2)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

/-- Adjacency characterization for `SimpleGraph.permLift`. -/
@[simp, grind =]
theorem permLift_adj_iff [LinearOrder V] {F : Type*} (s : G.OrderedEdge → Equiv.Perm F)
    (x y : V × F) :
    (G.permLift s).Adj x y ↔
      (∃ (huv : x.1 < y.1) (hadj : G.Adj x.1 y.1), s ⟨(x.1, y.1), huv, hadj⟩ x.2 = y.2) ∨
      (∃ (hvu : y.1 < x.1) (hadj : G.Adj y.1 x.1), s ⟨(y.1, x.1), hvu, hadj⟩ y.2 = x.2) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.permLift`. -/
instance instDecidableRelPermLiftAdj [LinearOrder V] [DecidableRel G.Adj] {F : Type*}
    [DecidableEq F] (s : G.OrderedEdge → Equiv.Perm F) :
    DecidableRel (G.permLift s).Adj := fun x y ↦
  decidable_of_iff
    ((if huv : x.1 < y.1 then if hadj : G.Adj x.1 y.1 then
        s ⟨(x.1, y.1), huv, hadj⟩ x.2 = y.2 else False else False) ∨
     (if hvu : y.1 < x.1 then if hadj : G.Adj y.1 x.1 then
        s ⟨(y.1, x.1), hvu, hadj⟩ y.2 = x.2 else False else False))
    (by
      rw [permLift_adj_iff]
      constructor <;> rintro (h | h)
      · left; split_ifs at h with huv hadj; exact ⟨huv, hadj, h⟩
      · right; split_ifs at h with hvu hadj; exact ⟨hvu, hadj, h⟩
      · left; rcases h with ⟨huv, hadj, h⟩; simp [huv, hadj, h]
      · right; rcases h with ⟨hvu, hadj, h⟩; simp [hvu, hadj, h])

/-- A group lift `G(s)` on `V × Gr` associated to a group signature `s : G.OrderedEdge → Gr`.
For `u < v` adjacent in `G`, `(u, a)` is adjacent to `(v, b)` iff `a * s (u, v) = b`. -/
def groupLift [LinearOrder V] {Gr : Type*} [Group Gr] (s : G.OrderedEdge → Gr) :
    SimpleGraph (V × Gr) :=
  G.permLift fun e ↦ Equiv.mulRight (s e)

/-- Adjacency characterization for `SimpleGraph.groupLift`. -/
@[simp, grind =]
theorem groupLift_adj_iff [LinearOrder V] {Gr : Type*} [Group Gr] (s : G.OrderedEdge → Gr)
    (x y : V × Gr) :
    (G.groupLift s).Adj x y ↔
      (∃ (huv : x.1 < y.1) (hadj : G.Adj x.1 y.1), x.2 * s ⟨(x.1, y.1), huv, hadj⟩ = y.2) ∨
      (∃ (hvu : y.1 < x.1) (hadj : G.Adj y.1 x.1), y.2 * s ⟨(y.1, x.1), hvu, hadj⟩ = x.2) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.groupLift`. -/
instance instDecidableRelGroupLiftAdj [LinearOrder V] [DecidableRel G.Adj] {Gr : Type*}
    [Group Gr] [DecidableEq Gr] (s : G.OrderedEdge → Gr) :
    DecidableRel (G.groupLift s).Adj :=
  G.instDecidableRelPermLiftAdj (fun e ↦ Equiv.mulRight (s e))

/-- The constant group lift `G_g` assigning the fixed element `g : Gr` to every ordered edge. -/
def constGroupLift [LinearOrder V] {Gr : Type*} [Group Gr] (g : Gr) :
    SimpleGraph (V × Gr) :=
  G.groupLift fun _ ↦ g

/-- Adjacency characterization for `SimpleGraph.constGroupLift`. -/
@[simp, grind =]
theorem constGroupLift_adj_iff [LinearOrder V] {Gr : Type*} [Group Gr] (g : Gr)
    (x y : V × Gr) :
    (G.constGroupLift g).Adj x y ↔
      (x.1 < y.1 ∧ G.Adj x.1 y.1 ∧ x.2 * g = y.2) ∨
      (y.1 < x.1 ∧ G.Adj y.1 x.1 ∧ y.2 * g = x.2) := by
  simp [constGroupLift, groupLift_adj_iff, and_left_comm]

/-- Decidable adjacency instance for `SimpleGraph.constGroupLift`. -/
instance instDecidableRelConstGroupLiftAdj [LinearOrder V] [DecidableRel G.Adj] {Gr : Type*}
    [Group Gr] [DecidableEq Gr] (g : Gr) :
    DecidableRel (G.constGroupLift g).Adj :=
  G.instDecidableRelGroupLiftAdj (fun _ ↦ g)

/-- The `μ`-weighted Hermitian adjacency matrix `A_x` associated to a simple graph `G` and
signature `s : G.OrderedEdge → Gr`, with `(i, j)`-entry `μ (s (i, j))` for `i < j` adjacent,
`(μ (s (j, i)))⁻¹` for `j < i` adjacent, and `0` otherwise. -/
noncomputable def groupLiftFiberMatrix [LinearOrder V] {Gr : Type*} (s : G.OrderedEdge → Gr)
    (μ : Gr → ℂ) : Matrix V V ℂ :=
  let _ := Classical.propDecidable
  Matrix.of fun i j ↦
    if hij : i < j then if hadj : G.Adj i j then μ (s ⟨(i, j), hij, hadj⟩) else 0
    else if hji : j < i then if hadj : G.Adj j i then (μ (s ⟨(j, i), hji, hadj⟩))⁻¹ else 0
    else 0

/-- Entry formula for `SimpleGraph.groupLiftFiberMatrix` when `i < j` and `G.Adj i j`. -/
theorem groupLiftFiberMatrix_apply_lt [LinearOrder V] {Gr : Type*} (s : G.OrderedEdge → Gr)
    (μ : Gr → ℂ) {i j : V} (hij : i < j) (hadj : G.Adj i j) :
    G.groupLiftFiberMatrix s μ i j = μ (s ⟨(i, j), hij, hadj⟩) := by
  classical
  simp [groupLiftFiberMatrix, hij, hadj]

/-- Entry formula for `SimpleGraph.groupLiftFiberMatrix` when `j < i` and `G.Adj i j`. -/
theorem groupLiftFiberMatrix_apply_gt [LinearOrder V] {Gr : Type*} (s : G.OrderedEdge → Gr)
    (μ : Gr → ℂ) {i j : V} (hji : j < i) (hadj : G.Adj i j) :
    G.groupLiftFiberMatrix s μ i j = (μ (s ⟨(j, i), hji, hadj.symm⟩))⁻¹ := by
  classical
  have hij : ¬ i < j := not_lt.mpr hji.le
  simp [groupLiftFiberMatrix, hij, hji, hadj.symm]

/-- Entry formula for `SimpleGraph.groupLiftFiberMatrix` when `¬ G.Adj i j`. -/
theorem groupLiftFiberMatrix_apply_of_not_adj [LinearOrder V] {Gr : Type*}
    (s : G.OrderedEdge → Gr) (μ : Gr → ℂ) {i j : V} (hnot : ¬ G.Adj i j) :
    G.groupLiftFiberMatrix s μ i j = 0 := by
  classical
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [groupLiftFiberMatrix, hij, hnot]
  · simp [groupLiftFiberMatrix]
  · have hnot' : ¬ G.Adj j i := fun h ↦ hnot h.symm
    simp [groupLiftFiberMatrix, hji, hji.not_gt, hnot']

/-- Diagonal entries of `SimpleGraph.groupLiftFiberMatrix` are `0`. -/
@[simp, grind =]
theorem groupLiftFiberMatrix_apply_self [LinearOrder V] {Gr : Type*} (s : G.OrderedEdge → Gr)
    (μ : Gr → ℂ) (i : V) :
    G.groupLiftFiberMatrix s μ i i = 0 :=
  G.groupLiftFiberMatrix_apply_of_not_adj s μ (G.loopless.irrefl i)

end LiftDefs

section LiftSpectrum

variable {V : Type*} [LinearOrder V]

/-- For a finite group `Gr` and a common eigenvector `v` of `{P_{s e} | e : G.OrderedEdge}`,
the fiber matrix `G.groupLiftFiberMatrix s (fun g ↦ rayleighEigval (P_g) v)` is Hermitian. -/
theorem isHermitian_groupLiftFiberMatrix_rayleigh {Gr : Type*} [Group Gr] [Fintype Gr]
    [DecidableEq Gr] (G : SimpleGraph V) (s : G.OrderedEdge → Gr) {v : Gr → ℂ} (hv : v ≠ 0)
    (heig : ∀ e : G.OrderedEdge,
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ v = μ • v) :
    (G.groupLiftFiberMatrix s
      (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) v)).IsHermitian := by
  classical
  let μ : Gr → ℂ := fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) v
  ext i j
  simp only [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hadj : G.Adj i j
    · rw [groupLiftFiberMatrix_apply_gt G s μ hij hadj.symm,
        groupLiftFiberMatrix_apply_lt G s μ hij hadj]
      have hvec := Matrix.mulVec_eq_rayleighEigval_smul hv (heig ⟨(i, j), hij, hadj⟩)
      have hstar := Matrix.eigenvalue_rightRegPermMatrix_inv_eq_star Gr (s ⟨(i, j), hij, hadj⟩)
        hv hvec
      have hmu : μ (s ⟨(i, j), hij, hadj⟩) =
          Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ (s ⟨(i, j), hij, hadj⟩)) v := rfl
      rw [hmu, hstar, star_star]
    · rw [groupLiftFiberMatrix_apply_of_not_adj G s μ (fun h ↦ hadj h.symm),
        groupLiftFiberMatrix_apply_of_not_adj G s μ hadj, star_zero]
  · simp
  · by_cases hadj : G.Adj i j
    · rw [groupLiftFiberMatrix_apply_lt G s μ hji hadj.symm,
        groupLiftFiberMatrix_apply_gt G s μ hji hadj]
      have hvec := Matrix.mulVec_eq_rayleighEigval_smul hv (heig ⟨(j, i), hji, hadj.symm⟩)
      have hstar := Matrix.eigenvalue_rightRegPermMatrix_inv_eq_star Gr (s ⟨(j, i), hji, hadj.symm⟩)
        hv hvec
      exact hstar.symm
    · rw [groupLiftFiberMatrix_apply_of_not_adj G s μ (fun h ↦ hadj h.symm),
        groupLiftFiberMatrix_apply_of_not_adj G s μ hadj, star_zero]

private lemma adjMatrix_groupLift_eq_sum_kronecker [Fintype V] {Gr : Type*} [Group Gr]
    [DecidableEq Gr] (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.OrderedEdge → Gr) :
    ((G.groupLift s).adjMatrix ℂ).reindex (Equiv.prodComm V Gr) (Equiv.prodComm V Gr) =
      ∑ e : G.OrderedEdge,
        (Matrix.rightRegPermMatrix Gr ℂ (s e) ⊗ₖ Matrix.single e.val.1 e.val.2 (1 : ℂ) +
         Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ ⊗ₖ Matrix.single e.val.2 e.val.1 (1 : ℂ)) := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.reindex_apply, Equiv.prodComm_symm,
    Matrix.sum_apply, Matrix.add_apply,
    Matrix.kronecker_apply, Matrix.single_apply, Matrix.rightRegPermMatrix_apply]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · by_cases hadj : G.Adj u v
    · let e₀ : G.OrderedEdge := ⟨(u, v), huv, hadj⟩
      rw [Finset.sum_eq_single e₀]
      · by_cases hmul : a * s e₀ = b <;>
          simp [e₀, huv, hadj, hmul, huv.ne, huv.not_gt, SimpleGraph.adjMatrix_apply]
      · intro e _ he
        simp [show ¬(e.val.1 = u ∧ e.val.2 = v) from fun h ↦ he (Subtype.ext (Prod.ext h.1 h.2)),
          show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ huv.not_gt (h.1 ▸ h.2 ▸ e.property.1)]
      · intro he; exact absurd (Finset.mem_univ e₀) he
    · have hzero : ∑ e : G.OrderedEdge,
          ((if a * s e = b then (1 : ℂ) else 0) * (if e.val.1 = u ∧ e.val.2 = v then 1 else 0) +
           (if a * (s e)⁻¹ = b then 1 else 0) * (if e.val.2 = u ∧ e.val.1 = v then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          simp [show ¬(e.val.1 = u ∧ e.val.2 = v) from fun h ↦ hadj (h.1 ▸ h.2 ▸ e.property.2),
            show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ huv.not_gt (h.1 ▸ h.2 ▸ e.property.1)]
      rw [hzero]; simp [SimpleGraph.adjMatrix_apply, hadj, huv.not_gt]
  · have hzero : ∑ e : G.OrderedEdge,
        ((if a * s e = b then (1 : ℂ) else 0) * (if e.val.1 = u ∧ e.val.2 = u then 1 else 0) +
         (if a * (s e)⁻¹ = b then 1 else 0) * (if e.val.2 = u ∧ e.val.1 = u then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        simp [show ¬(e.val.1 = u ∧ e.val.2 = u) from fun h ↦ e.property.1.ne (h.1.trans h.2.symm),
          show ¬(e.val.2 = u ∧ e.val.1 = u) from fun h ↦ e.property.1.ne (h.2.trans h.1.symm)]
    rw [hzero]; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj v u
    · let e₀ : G.OrderedEdge := ⟨(v, u), hvu, hadj⟩
      rw [Finset.sum_eq_single e₀]
      · have h1 : ¬(e₀.val.1 = u ∧ e₀.val.2 = v) := fun h ↦ hvu.ne h.1
        have hinv : a * (s e₀)⁻¹ = b ↔ b * s e₀ = a := by
          constructor <;> intro h <;> rw [← h, mul_assoc] <;> simp
        by_cases hmul : b * s e₀ = a
        · simp [e₀, hvu, hvu.not_gt, hadj, h1, hmul, hinv.mpr hmul, SimpleGraph.adjMatrix_apply]
        · simp [e₀, hvu, hvu.not_gt, hadj, h1, hmul, show ¬a * (s e₀)⁻¹ = b from fun h ↦
            hmul (hinv.mp h), SimpleGraph.adjMatrix_apply]
      · intro e _ he
        simp [show ¬(e.val.1 = u ∧ e.val.2 = v) from fun h ↦ hvu.not_gt (h.1 ▸ h.2 ▸ e.property.1),
          show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ he (Subtype.ext (Prod.ext h.2 h.1))]
      · intro he; exact absurd (Finset.mem_univ e₀) he
    · have hzero : ∑ e : G.OrderedEdge,
          ((if a * s e = b then (1 : ℂ) else 0) * (if e.val.1 = u ∧ e.val.2 = v then 1 else 0) +
           (if a * (s e)⁻¹ = b then 1 else 0) * (if e.val.2 = u ∧ e.val.1 = v then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          simp [show ¬(e.val.1 = u ∧
              e.val.2 = v) from fun h ↦ hvu.not_gt (h.1 ▸ h.2 ▸ e.property.1),
            show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ hadj (h.2 ▸ h.1 ▸ e.property.2)]
      rw [hzero]; simp [SimpleGraph.adjMatrix_apply, hadj, hvu.not_gt]

/-- **Spectral decomposition for group lifts of simple graphs**: given a group signature
`s : G.OrderedEdge → Gr` into a finite group `Gr` and a common eigenbasis
`b : Module.Basis ι ℂ (Gr → ℂ)` of `{P_{s e} | e : G.OrderedEdge}`, the complex adjacency
characteristic polynomial of `G.groupLift s` equals the product of the characteristic polynomials
of the fiber matrices `G.groupLiftFiberMatrix s (fun g ↦ Matrix.rayleighEigval (P_g) (b k))`. -/
theorem charpoly_adjMatrix_groupLift_eq_prod [Fintype V] {Gr ι : Type*} [Group Gr] [Fintype Gr]
    [DecidableEq Gr] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : G.OrderedEdge → Gr) (b : Module.Basis ι ℂ (Gr → ℂ))
    (heig : ∀ (k : ι) (e : G.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b k = μ • b k) :
    ((G.groupLift s).adjMatrix ℂ).charpoly =
      ∏ k : ι, (G.groupLiftFiberMatrix s
        (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly := by
  classical
  let Q : Matrix Gr ι ℂ := (Pi.basisFun ℂ Gr).toMatrix b
  let Q' : Matrix ι Gr ℂ := b.toMatrix (Pi.basisFun ℂ Gr)
  have hQQ' : Q * Q' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ Gr) b
  have hcard : Fintype.card (Gr × V) = Fintype.card (ι × V) := by
    simp only [Fintype.card_prod]
    have hι : Fintype.card Gr = Fintype.card ι := by
      have h1 := Module.finrank_eq_card_basis (Pi.basisFun ℂ Gr)
      have h2 := Module.finrank_eq_card_basis b
      exact h1.symm.trans h2
    rw [hι]
  let Qext : Matrix (Gr × V) (ι × V) ℂ := Q ⊗ₖ (1 : Matrix V V ℂ)
  let Q'ext : Matrix (ι × V) (Gr × V) ℂ := Q' ⊗ₖ (1 : Matrix V V ℂ)
  have h2 : Qext * Q'ext = 1 := by
    rw [← Matrix.mul_kronecker_mul, hQQ', Matrix.one_mul, Matrix.one_kronecker_one]
  let lam : ι → Gr → ℂ := fun k g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k)
  have hinv_eig : ∀ (k : ι) (e : G.OrderedEdge),
      Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ *ᵥ b k = (lam k (s e))⁻¹ • b k := fun k e ↦ by
    have he := Matrix.mulVec_eq_rayleighEigval_smul (b.ne_zero k) (heig k e)
    have hmul : Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ *ᵥ
        (Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b k) =
        Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ *ᵥ (lam k (s e) • b k) := congrArg _ he
    rw [Matrix.mulVec_mulVec, ← Matrix.rightRegPermMatrix_mul, inv_mul_cancel,
      Matrix.rightRegPermMatrix_one, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    have hne : lam k (s e) ≠ 0 := fun hz ↦ b.ne_zero k (by simpa [hz] using hmul)
    calc Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ *ᵥ b k
        = (lam k (s e))⁻¹ • (lam k (s e) • (Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ *ᵥ b k)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (lam k (s e))⁻¹ • b k := by rw [← hmul]
  have hdiag : ∀ e : G.OrderedEdge,
      Q' * Matrix.rightRegPermMatrix Gr ℂ (s e) * Q = Matrix.diagonal (fun k ↦ lam k (s e)) :=
    fun e ↦ Matrix.basis_toMatrix_conj_eq_diagonal b (Matrix.rightRegPermMatrix Gr ℂ (s e))
      (fun k ↦ lam k (s e)) fun k ↦ Matrix.mulVec_eq_rayleighEigval_smul (b.ne_zero k) (heig k e)
  have hdiag_inv : ∀ e : G.OrderedEdge,
      Q' * Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ * Q =
        Matrix.diagonal (fun k ↦ (lam k (s e))⁻¹) :=
    fun e ↦ Matrix.basis_toMatrix_conj_eq_diagonal b (Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹)
      (fun k ↦ (lam k (s e))⁻¹) (fun k ↦ hinv_eig k e)
  have hconj :
      Q'ext * (((G.groupLift s).adjMatrix ℂ).reindex
        (Equiv.prodComm V Gr) (Equiv.prodComm V Gr)) * Qext =
        Matrix.reindex (Equiv.prodComm V ι) (Equiv.prodComm V ι)
          (Matrix.blockDiagonal fun k : ι ↦ G.groupLiftFiberMatrix s (lam k)) := by
    rw [adjMatrix_groupLift_eq_sum_kronecker G s, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ e : G.OrderedEdge,
        Q'ext * (Matrix.rightRegPermMatrix Gr ℂ (s e) ⊗ₖ Matrix.single e.val.1 e.val.2 (1 : ℂ) +
            Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ ⊗ₖ Matrix.single e.val.2 e.val.1
                (1 : ℂ)) * Qext =
          Matrix.reindex (Equiv.prodComm V ι) (Equiv.prodComm V ι)
            (Matrix.blockDiagonal fun k : ι ↦
              lam k (s e) • Matrix.single e.val.1 e.val.2 (1 : ℂ) +
              (lam k (s e))⁻¹ • Matrix.single e.val.2 e.val.1 (1 : ℂ)) := by
      intro e
      rw [Matrix.mul_add, Matrix.add_mul]
      have ha : Q'ext * (Matrix.rightRegPermMatrix Gr ℂ (s e) ⊗ₖ
          Matrix.single e.val.1 e.val.2 (1 : ℂ)) * Qext =
          Matrix.reindex (Equiv.prodComm V ι) (Equiv.prodComm V ι)
            (Matrix.blockDiagonal fun k : ι ↦ lam k (s e) • Matrix.single e.val.1 e.val.2
                (1 : ℂ)) := by
        calc Q'ext * _ * Qext
            = (Q' * Matrix.rightRegPermMatrix Gr ℂ (s e) * Q) ⊗ₖ
                (1 * Matrix.single e.val.1 e.val.2 (1 : ℂ) * 1) := by
                simp only [Qext, Q'ext, ← Matrix.mul_kronecker_mul]
          _ = _ := by rw [hdiag e, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_kronecker]
      have hb : Q'ext * (Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ ⊗ₖ
          Matrix.single e.val.2 e.val.1 (1 : ℂ)) * Qext =
          Matrix.reindex (Equiv.prodComm V ι) (Equiv.prodComm V ι)
            (Matrix.blockDiagonal fun k : ι ↦
              (lam k (s e))⁻¹ • Matrix.single e.val.2 e.val.1 (1 : ℂ)) := by
        calc Q'ext * _ * Qext
            = (Q' * Matrix.rightRegPermMatrix Gr ℂ (s e)⁻¹ * Q) ⊗ₖ
                (1 * Matrix.single e.val.2 e.val.1 (1 : ℂ) * 1) := by
                simp only [Qext, Q'ext, ← Matrix.mul_kronecker_mul]
          _ = _ := by rw [hdiag_inv e, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_kronecker]
      rw [ha, hb]
      ext ⟨k₁, u⟩ ⟨k₂, v⟩
      simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockDiagonal_apply]
      split_ifs <;> simp
    have hsum_reindex :
        (∑ e : G.OrderedEdge, Matrix.reindex (Equiv.prodComm V ι) (Equiv.prodComm V ι)
          (Matrix.blockDiagonal fun k : ι ↦
            lam k (s e) • Matrix.single e.val.1 e.val.2 (1 : ℂ) +
            (lam k (s e))⁻¹ • Matrix.single e.val.2 e.val.1 (1 : ℂ))) =
        Matrix.reindex (Equiv.prodComm V ι) (Equiv.prodComm V ι)
          (∑ e : G.OrderedEdge, Matrix.blockDiagonal fun k : ι ↦
            lam k (s e) • Matrix.single e.val.1 e.val.2 (1 : ℂ) +
            (lam k (s e))⁻¹ • Matrix.single e.val.2 e.val.1 (1 : ℂ)) := by
      ext ⟨u, k₁⟩ ⟨v, k₂⟩
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e, hsum_reindex]
    congr 1; ext ⟨u, k₁⟩ ⟨v, k₂⟩
    simp only [Matrix.sum_apply, Matrix.blockDiagonal_apply]
    split_ifs with hk
    · subst hk
      rcases lt_trichotomy u v with huv | rfl | hvu
      · by_cases hadj : G.Adj u v
        · let e₀ : G.OrderedEdge := ⟨(u, v), huv, hadj⟩
          rw [groupLiftFiberMatrix_apply_lt G s (lam k₁) huv hadj, Finset.sum_eq_single e₀]
          · simp [e₀, show ¬(v = u ∧ u = v) from fun h ↦ huv.ne h.2]
          · intro e _ he
            simp [show ¬(e.val.1 = u ∧
                e.val.2 = v) from fun h ↦ he (Subtype.ext (Prod.ext h.1 h.2)),
              show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ huv.not_gt (h.1 ▸ h.2 ▸ e.property.1)]
          · intro he; exact absurd (Finset.mem_univ e₀) he
        · rw [groupLiftFiberMatrix_apply_of_not_adj G s (lam k₁) hadj]
          exact Finset.sum_eq_zero fun e _ ↦ by
            simp [show ¬(e.val.1 = u ∧ e.val.2 = v) from fun h ↦ hadj (h.1 ▸ h.2 ▸ e.property.2),
              show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ huv.not_gt (h.1 ▸ h.2 ▸ e.property.1)]
      · rw [groupLiftFiberMatrix_apply_self]
        exact Finset.sum_eq_zero fun e _ ↦ by
          simp [show ¬(e.val.1 = u ∧ e.val.2 = u) from fun h ↦ e.property.1.ne (h.1.trans h.2.symm),
            show ¬(e.val.2 = u ∧ e.val.1 = u) from fun h ↦ e.property.1.ne (h.2.trans h.1.symm)]
      · by_cases hadj : G.Adj v u
        · let e₀ : G.OrderedEdge := ⟨(v, u), hvu, hadj⟩
          rw [groupLiftFiberMatrix_apply_gt G s (lam k₁) hvu hadj.symm, Finset.sum_eq_single e₀]
          · simp [e₀, show ¬(v = u ∧ u = v) from fun h ↦ hvu.ne h.1]
          · intro e _ he
            simp [show ¬(e.val.1 = u ∧
                e.val.2 = v) from fun h ↦ hvu.not_gt (h.1 ▸ h.2 ▸ e.property.1),
              show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ he (Subtype.ext (Prod.ext h.2 h.1))]
          · intro he; exact absurd (Finset.mem_univ e₀) he
        · rw [groupLiftFiberMatrix_apply_of_not_adj G s (lam k₁) (fun h ↦ hadj h.symm)]
          exact Finset.sum_eq_zero fun e _ ↦ by
            simp [show ¬(e.val.1 = u ∧
                e.val.2 = v) from fun h ↦ hvu.not_gt (h.1 ▸ h.2 ▸ e.property.1),
              show ¬(e.val.2 = u ∧ e.val.1 = v) from fun h ↦ hadj (h.2 ▸ h.1 ▸ e.property.2)]
    · simp
  rw [← Matrix.charpoly_reindex (Equiv.prodComm V Gr) ((G.groupLift s).adjMatrix ℂ),
    ← Matrix.charpoly_conj_of_mul_eq_one Qext Q'ext hcard h2, hconj, Matrix.charpoly_reindex,
    Matrix.charpoly_blockDiagonal_eq_prod]

private lemma charpoly_adjMatrix_map_ofReal {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] :
    (K.adjMatrix ℝ).charpoly.map Complex.ofRealHom = (K.adjMatrix ℂ).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1; ext x y; simp [SimpleGraph.adjMatrix_apply]

/-- Multiset-union spectral decomposition for `SimpleGraph.groupLift`: the complex-embedded
adjacency spectrum of `G.groupLift s` is the multiset sum of the root multisets of the fiber
matrices `G.groupLiftFiberMatrix s`. -/
theorem adjSpectrum_groupLift_eq_sum [Fintype V] {Gr ι : Type*} [Group Gr] [Fintype Gr]
    [DecidableEq Gr] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : G.OrderedEdge → Gr) (b : Module.Basis ι ℂ (Gr → ℂ))
    (heig : ∀ (k : ι) (e : G.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b k = μ • b k) :
    (G.groupLift s).adjSpectrum.map Complex.ofReal =
      ∑ k : ι, (G.groupLiftFiberMatrix s (fun g ↦
        Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly.roots := by
  classical
  have hmap := charpoly_adjMatrix_map_ofReal (G.groupLift s)
  have hsplits : (((G.groupLift s).adjMatrix ℝ).charpoly).Splits :=
    (SimpleGraph.isHermitian_adjMatrix ℝ (G.groupLift s)).splits_charpoly
  have hcoe : (Complex.ofReal : ℝ → ℂ) = ⇑Complex.ofRealHom := rfl
  rw [SimpleGraph.adjSpectrum_eq_roots_charpoly, hcoe, ← hsplits.roots_map Complex.ofRealHom, hmap,
    charpoly_adjMatrix_groupLift_eq_prod G s b heig, Polynomial.roots_prod]
  · rw [Finset.sum_eq_multiset_sum]; rfl
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Matrix.charpoly_monic _).ne_zero

/-- Cospectrality criterion via fiber characteristic polynomials: if two group lifts `G.groupLift s`
and `H.groupLift s'` admit common eigenbases whose fiber matrices have equal characteristic
polynomials under a bijection `e : ι ≃ ι'`, then `G.groupLift s` and `H.groupLift s'` have the
same adjacency spectrum. -/
theorem adjSpectrum_groupLift_eq_of_fiberCharpoly_eq [Fintype V] {W Gr Gr' ι ι' : Type*}
    [Fintype W] [LinearOrder W]
    [Group Gr] [Fintype Gr] [DecidableEq Gr] [Group Gr'] [Fintype Gr'] [DecidableEq Gr']
    [Finite ι] [Finite ι']
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (s : G.OrderedEdge → Gr) (s' : H.OrderedEdge → Gr')
    (b : Module.Basis ι ℂ (Gr → ℂ)) (b' : Module.Basis ι' ℂ (Gr' → ℂ))
    (heig : ∀ (k : ι) (e : G.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b k = μ • b k)
    (heig' : ∀ (k : ι') (e : H.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr' ℂ (s' e) *ᵥ b' k = μ • b' k)
    (e : ι ≃ ι')
    (hchar : ∀ k : ι,
      (G.groupLiftFiberMatrix s
        (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly =
      (H.groupLiftFiberMatrix s'
        (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr' ℂ g) (b' (e k)))).charpoly) :
    (G.groupLift s).adjSpectrum = (H.groupLift s').adjSpectrum := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  have hreal : ((G.groupLift s).adjMatrix ℝ).charpoly =
      ((H.groupLift s').adjMatrix ℝ).charpoly := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [charpoly_adjMatrix_map_ofReal (G.groupLift s),
      charpoly_adjMatrix_map_ofReal (H.groupLift s'),
      charpoly_adjMatrix_groupLift_eq_prod G s b heig,
      charpoly_adjMatrix_groupLift_eq_prod H s' b' heig']
    exact Fintype.prod_equiv e _ _ fun k ↦ hchar k
  rw [SimpleGraph.adjSpectrum_eq_roots_charpoly, SimpleGraph.adjSpectrum_eq_roots_charpoly, hreal]

end LiftSpectrum

section ConstantLift

variable {V : Type*} [LinearOrder V]

/-- When `P_g` is symmetric over a commutative ring `R`, the adjacency matrix of the constant
group lift `G_g` equals the Kronecker product `A(G) ⊗ₖ P_g`. -/
theorem adjMatrix_constGroupLift_eq_kronecker (G : SimpleGraph V) [DecidableRel G.Adj]
    {Gr : Type*} [Group Gr] [DecidableEq Gr] (R : Type*) [Semiring R] [NeZero (1 : R)]
    (g : Gr) (hsym : (Matrix.rightRegPermMatrix Gr R g).IsSymm) :
    (G.constGroupLift g).adjMatrix R =
      G.adjMatrix R ⊗ₖ Matrix.rightRegPermMatrix Gr R g := by
  classical
  have hginv : g⁻¹ = g := (Matrix.isSymm_rightRegPermMatrix_iff Gr R g).mp hsym
  ext ⟨u, a⟩ ⟨v, b⟩
  simp only [SimpleGraph.adjMatrix_apply, Matrix.kronecker_apply, Matrix.rightRegPermMatrix_apply]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · by_cases hadj : G.Adj u v
    · by_cases hmul : a * g = b <;>
        simp [constGroupLift_adj_iff, huv, hadj, huv.not_gt, hmul]
    · simp [constGroupLift_adj_iff, hadj, huv.not_gt]
  · simp [constGroupLift_adj_iff]
  · have hinv : b * g = a ↔ a * g = b := by
      have hg2 : g * g = 1 := by
        calc g * g = g⁻¹ * g := by rw [hginv]
          _ = 1 := inv_mul_cancel g
      constructor <;> intro h
      · rw [← h, mul_assoc, hg2, mul_one]
      · rw [← h, mul_assoc, hg2, mul_one]
    by_cases hadj : G.Adj u v
    · by_cases hmul : a * g = b
      · have hmul' : b * g = a := hinv.mpr hmul
        simp [constGroupLift_adj_iff, hvu, hvu.not_gt, hadj, hadj.symm, hmul, hmul']
      · have hmul' : ¬ b * g = a := fun h ↦ hmul (hinv.mp h)
        simp [constGroupLift_adj_iff, hvu, hvu.not_gt, hadj, hadj.symm, hmul, hmul']
    · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [constGroupLift_adj_iff, hadj, hadj']

/-- Characteristic polynomial formula for a symmetric constant lift `G_g`:
`χ(A(G_g)) = ∏ i : Gr, χ(A(G)).scaleRoots (λ_i(P_g))`. -/
theorem charpoly_adjMatrix_constGroupLift_of_isSymm [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Gr : Type*} [Group Gr] [Fintype Gr] [DecidableEq Gr]
    (g : Gr) (hsym : (Matrix.rightRegPermMatrix Gr ℝ g).IsSymm) :
    ((G.constGroupLift g).adjMatrix ℝ).charpoly =
      ∏ i : Gr, (G.adjMatrix ℝ).charpoly.scaleRoots
        ((show (Matrix.rightRegPermMatrix Gr ℝ g).IsHermitian from hsym).eigenvalues i) := by
  classical
  let Pg := Matrix.rightRegPermMatrix Gr ℝ g
  have hPg : Pg.IsHermitian := hsym
  let U : Matrix Gr Gr ℝ := (hPg.eigenvectorUnitary : Matrix Gr Gr ℝ)
  let U' : Matrix Gr Gr ℝ := (star hPg.eigenvectorUnitary : Matrix Gr Gr ℝ)
  have hUU' : U * U' = 1 := by simp [U, U']
  have hdiag : U' * Pg * U = Matrix.diagonal hPg.eigenvalues := by
    have hs := hPg.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, U', Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hs
  let Uext : Matrix (V × Gr) (V × Gr) ℝ := (1 : Matrix V V ℝ) ⊗ₖ U
  let U'ext : Matrix (V × Gr) (V × Gr) ℝ := (1 : Matrix V V ℝ) ⊗ₖ U'
  have h2 : Uext * U'ext = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU', Matrix.one_kronecker_one]
  have hconj : U'ext * (G.constGroupLift g).adjMatrix ℝ * Uext =
      Matrix.blockDiagonal fun i : Gr ↦ hPg.eigenvalues i • G.adjMatrix ℝ := by
    rw [adjMatrix_constGroupLift_eq_kronecker G ℝ g hsym]
    calc U'ext * (G.adjMatrix ℝ ⊗ₖ Pg) * Uext
        = (1 * G.adjMatrix ℝ * 1) ⊗ₖ (U' * Pg * U) := by
            simp only [Uext, U'ext, ← Matrix.mul_kronecker_mul]
      _ = G.adjMatrix ℝ ⊗ₖ Matrix.diagonal hPg.eigenvalues := by
            rw [Matrix.one_mul, Matrix.mul_one, hdiag]
      _ = Matrix.blockDiagonal fun i : Gr ↦ MulOpposite.op (hPg.eigenvalues i) • G.adjMatrix ℝ :=
            Matrix.kronecker_diagonal _ _
      _ = Matrix.blockDiagonal fun i : Gr ↦ hPg.eigenvalues i • G.adjMatrix ℝ := by
            congr 1; funext i; ext a b; simp [mul_comm]
  rw [← Matrix.charpoly_conj_of_mul_eq_one Uext U'ext rfl h2, hconj,
    Matrix.charpoly_blockDiagonal_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Matrix.charpoly_smul_eq_scaleRoots (G.adjMatrix ℝ) (hPg.eigenvalues i)

/-- Constant lifts `G_g` and `H_g` of cospectral graphs `G` and `H` by an element `g` whose
permutation matrix `P_g` is symmetric are cospectral. -/
theorem adjSpectrum_constGroupLift_eq {W Gr : Type*} [Fintype V] [Fintype W] [LinearOrder W]
    [Group Gr] [Fintype Gr] [DecidableEq Gr]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G.adjSpectrum = H.adjSpectrum) (g : Gr)
    (hsym : (Matrix.rightRegPermMatrix Gr ℝ g).IsSymm) :
    (G.constGroupLift g).adjSpectrum = (H.constGroupLift g).adjSpectrum := by
  have hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [SimpleGraph.charpoly_adjMatrix_eq_prod, SimpleGraph.charpoly_adjMatrix_eq_prod, hGH]
  rw [SimpleGraph.adjSpectrum_eq_roots_charpoly, SimpleGraph.adjSpectrum_eq_roots_charpoly,
    charpoly_adjMatrix_constGroupLift_of_isSymm G g hsym,
    charpoly_adjMatrix_constGroupLift_of_isSymm H g hsym, hchar]

end ConstantLift

/-! ### 5. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- A non-constant `Multiplicative (ZMod 2)` signature on `cycleGraph 4` giving `0` on
`(0,1), (1,2), (2,3)` and `1` on `(0,3)`, lifting `C₄` to `C₈`. -/
def cycleFourZModTwoSig : (cycleGraph 4).OrderedEdge → Multiplicative (ZMod 2) :=
  fun e ↦ if e.val.1 = 0 ∧ e.val.2 = 3 then Multiplicative.ofAdd (1 : ZMod 2) else 1

private lemma zmodTwo_char_cases (ψ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ) :
    ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) = 1 ∨
    ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) = -1 := by
  set z := ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))
  have hz2 : z ^ 2 = 1 := by
    have h2 : (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) +
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) = 0 := by decide
    calc z ^ 2 = z * z := sq z
      _ = ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
            Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) := (ψ.map_add_eq_mul _ _).symm
      _ = 1 := by rw [h2, ψ.map_zero_eq_one]
  exact sq_eq_one_iff.mp hz2

/-- The `8`-vertex `ZMod 2`-lift of `C₄` via `cycleFourZModTwoSig` has characteristic polynomial
`(X ^ 2 - 4) * (X ^ 2 - 2) ^ 2 * X ^ 2` (matching `C₈`). -/
theorem cycleFourZModTwoLift_charpoly :
    (((cycleGraph 4).groupLift cycleFourZModTwoSig).adjMatrix ℤ).charpoly =
      (Polynomial.X ^ 2 - 4) * (Polynomial.X ^ 2 - 2) ^ 2 * Polynomial.X ^ 2 := by
  classical
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hmap : (((cycleGraph 4).groupLift cycleFourZModTwoSig).adjMatrix ℤ).charpoly.map
      (Int.castRingHom ℂ) =
      (((cycleGraph 4).groupLift cycleFourZModTwoSig).adjMatrix ℂ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext x y; simp [SimpleGraph.adjMatrix_apply]
  rw [hmap]
  let b := Matrix.rightRegCharBasis (Multiplicative (ZMod 2))
  have heig : ∀ (ψ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ)
      (e : (cycleGraph 4).OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix (Multiplicative (ZMod 2)) ℂ
        (cycleFourZModTwoSig e) *ᵥ b ψ = μ • b ψ := fun ψ e ↦
    ⟨ψ (Additive.ofMul (cycleFourZModTwoSig e)), by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec _ ψ _⟩
  rw [charpoly_adjMatrix_groupLift_eq_prod (cycleGraph 4) cycleFourZModTwoSig b heig]
  let lam : AddChar (Additive (Multiplicative (ZMod 2))) ℂ →
      Multiplicative (ZMod 2) → ℂ := fun ψ g ↦
    Matrix.rayleighEigval (Matrix.rightRegPermMatrix (Multiplicative (ZMod 2)) ℂ g) (b ψ)
  have hlam : ∀ ψ g, lam ψ g = ψ (Additive.ofMul g) := fun ψ g ↦
    Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec _ ψ g)
  have hinj : Function.Injective fun ψ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ ↦
      ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) := fun ψ₁ ψ₂ h ↦ by
    ext x
    rcases (show x = 0 ∨ x = Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) by
      fin_cases x <;> [left; right] <;> rfl) with rfl | rfl
    · simp [AddChar.map_zero_eq_one]
    · exact h
  have hex_neg : ∃ ψ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ,
      ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) = -1 := by
    by_contra hnone; push Not at hnone
    have hall : ∀ ψ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ,
        ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) = 1 :=
      fun ψ ↦ (zmodTwo_char_cases ψ).resolve_right (hnone ψ)
    have : Subsingleton (AddChar (Additive (Multiplicative (ZMod 2))) ℂ) :=
      ⟨fun ψ₁ ψ₂ ↦ hinj ((hall ψ₁).trans (hall ψ₂).symm)⟩
    have hcard : Fintype.card (AddChar (Additive (Multiplicative (ZMod 2))) ℂ) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ Subsingleton.elim a b
    have h2 : Fintype.card (AddChar (Additive (Multiplicative (ZMod 2))) ℂ) = 2 := by
      rw [AddChar.card_eq, Fintype.card_additive, Fintype.card_multiplicative, ZMod.card]
    omega
  obtain ⟨ψ₁, hψ₁⟩ := hex_neg
  have hne : (0 : AddChar (Additive (Multiplicative (ZMod 2))) ℂ) ≠ ψ₁ := fun h ↦ by
    have := congrArg (fun φ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ ↦
      φ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) h
    simp [hψ₁] at this; norm_num at this
  have huniv : (Finset.univ : Finset (AddChar (Additive (Multiplicative (ZMod 2))) ℂ)) =
      {0, ψ₁} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hne, Finset.card_univ, AddChar.card_eq, Fintype.card_additive,
      Fintype.card_multiplicative, ZMod.card]
  have hfiber : ∀ ψ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ,
      (cycleGraph 4).groupLiftFiberMatrix cycleFourZModTwoSig (lam ψ) =
        Matrix.of fun i j : Fin 4 ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
             (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (1 : ℂ)
          else if i = 0 ∧ j = 3 then ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))
          else if i = 3 ∧ j = 0 then (ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))))⁻¹
          else 0 := fun ψ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      first
      | (rw [groupLiftFiberMatrix_apply_lt _ _ _ (by decide) (by decide)];
          simp [cycleFourZModTwoSig, hlam])
      | (rw [groupLiftFiberMatrix_apply_gt _ _ _ (by decide) (by decide)];
          simp [cycleFourZModTwoSig, hlam])
      | (rw [groupLiftFiberMatrix_apply_of_not_adj _ _ _ (by decide)]; rfl)
  have hchar0 : ((cycleGraph 4).groupLiftFiberMatrix cycleFourZModTwoSig (lam 0)).charpoly =
      (Polynomial.X ^ 2 - 4) * Polynomial.X ^ 2 := by
    rw [hfiber 0, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring
  have hchar1 : ((cycleGraph 4).groupLiftFiberMatrix cycleFourZModTwoSig (lam ψ₁)).charpoly =
      (Polynomial.X ^ 2 - 2) ^ 2 := by
    rw [hfiber ψ₁, hψ₁, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring
  rw [huniv, Finset.prod_pair hne, hchar0, hchar1]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_ofNat]; ring

/-- Five-vertex star `K₁,₄` on `Fin 5` centered at vertex `0`. -/
def k14Fin5 : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.k14Fin5`. -/
instance instDecidableRelK14Fin5Adj : DecidableRel k14Fin5.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- Five-vertex disjoint union `C₄ ⊔ K₁` on `Fin 5` with `C₄` on `{0, 1, 2, 3}` and isolated `4`. -/
def c4SumK1Fin5 : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Decidable adjacency instance for `SimpleGraph.c4SumK1Fin5`. -/
instance instDecidableRelC4SumK1Fin5Adj : DecidableRel c4SumK1Fin5.Adj := fun i j ↦
  inferInstanceAs (Decidable (
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)))

private def sub4 : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2

private def sub5 : Fin 5 → Fin 4 → Fin 5
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3

private lemma det_fin_four_explicit {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = M 0 0 * (M.submatrix (sub4 0) (sub4 0)).det -
      M 0 1 * (M.submatrix (sub4 0) (sub4 1)).det + M 0 2 * (M.submatrix (sub4 0) (sub4 2)).det -
      M 0 3 * (M.submatrix (sub4 0) (sub4 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs : (Fin.succ : Fin 3 → Fin 4) = sub4 0 ∧ Fin.succAbove 0 = sub4 0 ∧
      Fin.succAbove 1 = sub4 1 ∧ Fin.succAbove 2 = sub4 2 ∧ Fin.succAbove 3 = sub4 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)
  rcases hs with ⟨hr, h0, h1, h2, h3⟩; simp [hr, h0, h1, h2, h3]; ring

private lemma det_fin_five_explicit {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det = M 0 0 * (M.submatrix (sub5 0) (sub5 0)).det -
      M 0 1 * (M.submatrix (sub5 0) (sub5 1)).det + M 0 2 * (M.submatrix (sub5 0) (sub5 2)).det -
      M 0 3 * (M.submatrix (sub5 0) (sub5 3)).det +
      M 0 4 * (M.submatrix (sub5 0) (sub5 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hs : (Fin.succ : Fin 4 → Fin 5) = sub5 0 ∧ Fin.succAbove 0 = sub5 0 ∧
      Fin.succAbove 1 = sub5 1 ∧ Fin.succAbove 2 = sub5 2 ∧ Fin.succAbove 3 = sub5 3 ∧
      Fin.succAbove 4 = sub5 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)
  rcases hs with ⟨hr, h0, h1, h2, h3, h4⟩; simp [hr, h0, h1, h2, h3, h4]; ring

private noncomputable def k14CharMat : Fin 5 → Fin 5 → ℝ[X]
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => Polynomial.X
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 2, 0 | 3, 0 | 4, 0 => -1
  | _, _ => 0

private noncomputable def c4CharMat : Fin 5 → Fin 5 → ℝ[X]
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => Polynomial.X
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 0, 3 | 3, 0 => -1
  | _, _ => 0

private lemma adjSpectrum_k14Fin5_eq_c4SumK1Fin5 :
    k14Fin5.adjSpectrum = c4SumK1Fin5.adjSpectrum := by
  have hk14 : (k14Fin5.adjMatrix ℝ).charpoly = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 := by
    have hM : Matrix.charmatrix (k14Fin5.adjMatrix ℝ) = Matrix.of k14CharMat := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
        SimpleGraph.adjMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [k14Fin5, k14CharMat]
    rw [Matrix.charpoly, hM, det_fin_five_explicit]
    simp only [det_fin_four_explicit, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.det_fin_three, sub4, sub5, k14CharMat]; ring
  have hc4 : (c4SumK1Fin5.adjMatrix ℝ).charpoly = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 := by
    have hM : Matrix.charmatrix (c4SumK1Fin5.adjMatrix ℝ) = Matrix.of c4CharMat := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
        SimpleGraph.adjMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [c4SumK1Fin5, c4CharMat]
    rw [Matrix.charpoly, hM, det_fin_five_explicit]
    simp only [det_fin_four_explicit, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.det_fin_three, sub4, sub5, c4CharMat]; ring
  rw [SimpleGraph.adjSpectrum_eq_roots_charpoly, SimpleGraph.adjSpectrum_eq_roots_charpoly,
    hk14, hc4]

private noncomputable def k14Mat (w : ℂ) : Fin 5 → Fin 5 → ℂ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => 1
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 => -w
  | 1, 0 | 2, 0 | 3, 0 | 4, 0 => -w⁻¹
  | _, _ => 0

private noncomputable def c4Mat (w : ℂ) : Fin 5 → Fin 5 → ℂ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => 1
  | 0, 1 | 1, 2 | 2, 3 | 0, 3 => -w
  | 1, 0 | 2, 1 | 3, 2 | 3, 0 => -w⁻¹
  | _, _ => 0

private lemma det_one_sub_k14Fiber (w : ℂ) (hw : w ≠ 0) :
    (Matrix.scalar (Fin 5) (1 : ℂ) - Matrix.of fun i j : Fin 5 ↦
      if i = 0 ∧ j ≠ 0 then w else if j = 0 ∧ i ≠ 0 then w⁻¹ else 0).det = -3 := by
  have hM : (Matrix.scalar (Fin 5) (1 : ℂ) - Matrix.of fun i j : Fin 5 ↦
      if i = 0 ∧ j ≠ 0 then w else if j = 0 ∧ i ≠ 0 then w⁻¹ else 0) = Matrix.of (k14Mat w) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k14Mat]
  rw [hM, det_fin_five_explicit, det_fin_four_explicit, det_fin_four_explicit,
    det_fin_four_explicit, det_fin_four_explicit, det_fin_four_explicit]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_three, sub4, sub5, k14Mat]
  field_simp [hw]; ring

private lemma det_one_sub_c4SumK1Fiber (w : ℂ) (hw : w ≠ 0) (hw3 : w ^ 3 = 1)
    (hsum : w ^ 2 + w + 1 = 0) :
    (Matrix.scalar (Fin 5) (1 : ℂ) - Matrix.of fun i j : Fin 5 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 0 ∧ j = 3) then w
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) then w⁻¹
      else 0).det = 0 := by
  have hM : (Matrix.scalar (Fin 5) (1 : ℂ) - Matrix.of fun i j : Fin 5 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 0 ∧ j = 3) then w
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) then w⁻¹
      else 0) = Matrix.of (c4Mat w) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c4Mat]
  rw [hM, det_fin_five_explicit, det_fin_four_explicit, det_fin_four_explicit,
    det_fin_four_explicit, det_fin_four_explicit, det_fin_four_explicit]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_three, sub4, sub5, c4Mat]
  have hwinv : w⁻¹ = w ^ 2 := by
    calc w⁻¹ = w⁻¹ * w ^ 3 := by rw [hw3, mul_one]
      _ = w ^ 2 := by field_simp [hw]
  rw [hwinv]
  linear_combination (-1) * hsum + (-w ^ 4 + 2 * w ^ 3 - w ^ 2 - w - 2) * (sub_eq_zero.mpr hw3)

/-- Sharpness counterexample for `adjSpectrum_constGroupLift_eq`: `k14Fin5` (`≅ K₁,₄`) and
`c4SumK1Fin5` (`≅ C₄ ⊕g K₁`) have the same adjacency spectrum, yet for the non-symmetric element
`g = 1 ∈ Multiplicative (ZMod 3)`, their constant `g`-lifts do not. -/
theorem not_adjSpectrum_eq_constGroupLift_k14_c4_zmod3 :
    k14Fin5.adjSpectrum = c4SumK1Fin5.adjSpectrum ∧
      ¬ (Matrix.rightRegPermMatrix (Multiplicative (ZMod 3)) ℝ
          (Multiplicative.ofAdd (1 : ZMod 3))).IsSymm ∧
      (k14Fin5.constGroupLift (Multiplicative.ofAdd (1 : ZMod 3))).adjSpectrum ≠
        (c4SumK1Fin5.constGroupLift (Multiplicative.ofAdd (1 : ZMod 3))).adjSpectrum := by
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  refine ⟨adjSpectrum_k14Fin5_eq_c4SumK1Fin5,
    by rw [Matrix.isSymm_rightRegPermMatrix_iff]; decide, fun hlift ↦ ?_⟩
  have hcharR : ((k14Fin5.constGroupLift g).adjMatrix ℝ).charpoly =
      ((c4SumK1Fin5.constGroupLift g).adjMatrix ℝ).charpoly := by
    rw [SimpleGraph.charpoly_adjMatrix_eq_prod, SimpleGraph.charpoly_adjMatrix_eq_prod, hlift]
  have hcharC : ((k14Fin5.constGroupLift g).adjMatrix ℂ).charpoly =
      ((c4SumK1Fin5.constGroupLift g).adjMatrix ℂ).charpoly := by
    rw [← charpoly_adjMatrix_map_ofReal (k14Fin5.constGroupLift g),
      ← charpoly_adjMatrix_map_ofReal (c4SumK1Fin5.constGroupLift g), hcharR]
  let Z3 := Multiplicative (ZMod 3)
  let b := Matrix.rightRegCharBasis Z3
  let lam : AddChar (Additive Z3) ℂ → Z3 → ℂ :=
    fun ψ x ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Z3 ℂ x) (b ψ)
  have heig : ∀ ψ : AddChar (Additive Z3) ℂ,
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Z3 ℂ g *ᵥ b ψ = μ • b ψ :=
    fun ψ ↦ ⟨ψ (Additive.ofMul g), by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec _ ψ g⟩
  have hprodK : ((k14Fin5.constGroupLift g).adjMatrix ℂ).charpoly =
      ∏ k, (k14Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam k)).charpoly :=
    charpoly_adjMatrix_groupLift_eq_prod k14Fin5 (fun _ ↦ g) b (fun ψ _ ↦ heig ψ)
  have hprodC : ((c4SumK1Fin5.constGroupLift g).adjMatrix ℂ).charpoly =
      ∏ k, (c4SumK1Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam k)).charpoly :=
    charpoly_adjMatrix_groupLift_eq_prod c4SumK1Fin5 (fun _ ↦ g) b (fun ψ _ ↦ heig ψ)
  have hlam : ∀ ψ, lam ψ g = ψ (Additive.ofMul g) := fun ψ ↦
    Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z3 ψ g)
  have hcube : ∀ ψ : AddChar (Additive Z3) ℂ, (ψ (Additive.ofMul g)) ^ 3 = 1 := fun ψ ↦ by
    have h3 : (Additive.ofMul g) + (Additive.ofMul g) + (Additive.ofMul g) = 0 := by decide
    calc (ψ (Additive.ofMul g)) ^ 3 = ψ (Additive.ofMul g + Additive.ofMul g + Additive.ofMul g) :=
          by rw [ψ.map_add_eq_mul, ψ.map_add_eq_mul]; ring
      _ = 1 := by rw [h3, ψ.map_zero_eq_one]
  have hevalK : ∀ ψ, (k14Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam ψ)).charpoly.eval 1 = -3 :=
    fun ψ ↦ by
    set w := ψ (Additive.ofMul g)
    have hw0 : w ≠ 0 := fun hz ↦ by
      have h1 := hcube ψ; have hz' : ψ (Additive.ofMul g) = 0 := hz; rw [hz'] at h1; norm_num at h1
    have hmat : k14Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam ψ) = Matrix.of fun i j : Fin 5 ↦
        if i = 0 ∧ j ≠ 0 then w else if j = 0 ∧ i ≠ 0 then w⁻¹ else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        first
        | (rw [groupLiftFiberMatrix_apply_lt _ _ _ (by decide) (by decide)]; simp [hlam, w])
        | (rw [groupLiftFiberMatrix_apply_gt _ _ _ (by decide) (by decide)]; simp [hlam, w])
        | (rw [groupLiftFiberMatrix_apply_of_not_adj _ _ _ (by decide)]; rfl)
    rw [Matrix.eval_charpoly, hmat]; exact det_one_sub_k14Fiber w hw0
  have hinj3 : Function.Injective fun ψ : AddChar (Additive Z3) ℂ ↦ ψ (Additive.ofMul g) :=
    fun ψ₁ ψ₂ h ↦ by
    ext x
    rcases (show x = 0 ∨ x = Additive.ofMul g ∨ x = Additive.ofMul g + Additive.ofMul g by
      fin_cases x <;> [left; right; right] <;> first | rfl | (left; rfl) | (right; rfl)) with
      rfl | rfl | rfl
    · simp [AddChar.map_zero_eq_one]
    · exact h
    · simp [AddChar.map_add_eq_mul, h]
  have hex_nontriv : ∃ ψ : AddChar (Additive Z3) ℂ, ψ (Additive.ofMul g) ≠ 1 := by
    by_contra hnone; push Not at hnone
    have : Subsingleton (AddChar (Additive Z3) ℂ) :=
      ⟨fun ψ₁ ψ₂ ↦ hinj3 ((hnone ψ₁).trans (hnone ψ₂).symm)⟩
    have hcard : Fintype.card (AddChar (Additive Z3) ℂ) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ Subsingleton.elim a b
    have h3 : Fintype.card (AddChar (Additive Z3) ℂ) = 3 := by
      rw [AddChar.card_eq, Fintype.card_additive, Fintype.card_multiplicative, ZMod.card]
    omega
  obtain ⟨ψ₁, hψ₁⟩ := hex_nontriv
  have hevalC : (c4SumK1Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam ψ₁)).charpoly.eval 1 = 0 := by
    set w := ψ₁ (Additive.ofMul g)
    have hw0 : w ≠ 0 := fun hz ↦ by
      have h1 := hcube ψ₁; have hz' : ψ₁ (Additive.ofMul g) = 0 := hz
      rw [hz'] at h1; norm_num at h1
    have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
        _ = 0 := by rw [hcube ψ₁, sub_self]
    have hmat : c4SumK1Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam ψ₁) =
        Matrix.of fun i j : Fin 5 ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 0 ∧ j = 3) then w
          else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) then w⁻¹
          else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        first
        | (rw [groupLiftFiberMatrix_apply_lt _ _ _ (by decide) (by decide)]; simp [hlam, w])
        | (rw [groupLiftFiberMatrix_apply_gt _ _ _ (by decide) (by decide)]; simp [hlam, w])
        | (rw [groupLiftFiberMatrix_apply_of_not_adj _ _ _ (by decide)]; rfl)
    rw [Matrix.eval_charpoly, hmat]
    exact det_one_sub_c4SumK1Fiber w hw0 (hcube ψ₁)
      ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hψ₁))
  have hev := congrArg (Polynomial.eval (1 : ℂ)) hcharC
  rw [hprodK, hprodC, Polynomial.eval_prod, Polynomial.eval_prod] at hev
  have hlhs : (∏ ψ, (k14Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam ψ)).charpoly.eval 1) =
      (-3 : ℂ) ^ 3 := by
    simp_rw [hevalK]
    rw [Finset.prod_const, Finset.card_univ, AddChar.card_eq, Fintype.card_additive,
      Fintype.card_multiplicative, ZMod.card]
  have hrhs : (∏ ψ, (c4SumK1Fin5.groupLiftFiberMatrix (fun _ ↦ g) (lam ψ)).charpoly.eval 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ψ₁) hevalC
  rw [hlhs, hrhs] at hev; norm_num at hev

end Witnesses

end SimpleGraph
