module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Quaternion.MulMatrix

/-!
# The Real Block Embedding of Quaternionic Matrices

For any commutative ring $R$, expanding each quaternion
$q = a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k} \in \mathbb{H}[R]$ in the standard
$R$-basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$ embeds rectangular quaternionic matrices
$Q \in M_{m \times n}(\mathbb{H}[R])$ into $4 \times 4$ block matrices
$\Phi_{\mathbb{R}}(Q) \in M_{(\mathrm{Fin}\,4 \times m) \times (\mathrm{Fin}\,4 \times n)}(R)$
whose $(p, q)$ block agrees entrywise with the left-multiplication matrix
`Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)) (Q i j)`:
\[
  \Phi_{\mathbb{R}}(Q) =
  \begin{pmatrix}
    Q_1 & -Q_2 & -Q_3 & -Q_4 \\
    Q_2 &  Q_1 & -Q_4 &  Q_3 \\
    Q_3 &  Q_4 &  Q_1 & -Q_2 \\
    Q_4 & -Q_3 &  Q_2 &  Q_1
  \end{pmatrix}.
\]

On column vectors, `Quaternion.vecToReal` yields an $R$-linear equivalence
`(n → ℍ[R]) ≃ₗ[R] (Fin 4 × n → R)` intertwining left matrix-vector multiplication with
`Matrix.quatToReal`. Over any commutative ring $R$, `Matrix.quatToReal` is an injective
$R$-linear map preserving matrix multiplication, units, and conjugate transposition
(`Qᴴ.quatToReal = Q.quatToRealᵀ`), whose image is cut out by the twelve block constraints
`Matrix.IsQuatRealBlock` and inverted on its image by the first-block-column projection
`Matrix.realToQuatProj`. On arbitrary real block matrices outside the image, projection fails to
commute with multiplication or $U V^{\mathsf{T}}$ products. Over $\mathbb{R}$,
`Quaternion.vecToReal` preserves Euclidean $\ell^2$ norms, `Matrix.quatToReal` scales the
Frobenius norm by $2$, and the real matrix rank satisfies
$\mathrm{rank}_{\mathbb{R}}(\Phi_{\mathbb{R}}(Q)) = 4\,\mathrm{rank}_{\mathbb{H}}(Q)$.

## Main declarations

* `Quaternion.vecToReal`, `Quaternion.vecToRealLinearEquiv`: coordinate expansion of quaternionic
  column vectors `(n → ℍ[R]) ≃ₗ[R] (Fin 4 × n → R)`, with Euclidean norm preservation
  `Quaternion.sum_sq_vecToReal` and `Quaternion.norm_toLp_vecToReal`.
* `Matrix.quatToReal`, `Matrix.quatToRealLinearMap`, `Matrix.quatToRealAlgHom`,
  `Matrix.quatToRealStarAlgHom`: the $4 \times 4$ block real embedding and its algebraic
  bundlings, with `Matrix.quatToReal_apply_eq_leftMulMatrix`, `Matrix.vecToReal_mulVec`,
  `Matrix.quatToReal_mul`, `Matrix.quatToReal_conjTranspose`, `Matrix.quatToReal_injective`,
  `Matrix.isSymm_quatToReal_iff`, `Matrix.trace_quatToReal`, `Matrix.det_quatToReal_fin_one`,
  and `Matrix.isUnit_quatToReal_iff`.
* `Matrix.realToQuatProj`, `Matrix.realToQuatProjLinearMap`, `Matrix.IsQuatRealBlock`:
  the first-block-column projection $\mathcal{P}_{\mathbb{H}}$ and the twelve-equation image
  characterization `Matrix.mem_range_quatToReal_iff`, `Matrix.exists_quatToReal_eq_iff`,
  `Matrix.quatToReal_realToQuatProj_of_isQuatRealBlock`,
  `Matrix.isQuatRealBlock_iff_quatToReal_realToQuatProj`,
  `Matrix.realToQuatProj_mul_of_isQuatRealBlock`, together with separation and non-commutation
  witnesses `Matrix.exists_isQuatRealBlock_ne_zero`, `Matrix.exists_not_isQuatRealBlock`,
  `Matrix.exists_realToQuatProj_mul_transpose_ne`, and `Matrix.exists_realToQuatProj_mul_ne`.
* `Matrix.frobenius_norm_quatToReal_sq`, `Matrix.frobenius_norm_quatToReal`:
  Frobenius norm equivalence $\|\Phi_{\mathbb{R}}(Q)\|_F = 2\|Q\|_F$ over $\mathbb{R}$.
* `Matrix.rank_quatToReal`, `Matrix.four_dvd_rank_quatToReal`:
  rank preservation $\mathrm{rank}_{\mathbb{R}}(\Phi_{\mathbb{R}}(Q)) =
  4 \cdot \mathrm{finrank}_{\mathbb{H}^{\mathrm{op}}}(\mathrm{span}_{\mathbb{H}^{\mathrm{op}}}
  (\mathrm{range}\,Q.\mathrm{col}))$.

## References

* Salman Ahmadi-Asl, Yang Zhang, *Efficient Low-Rank Approximation of Quaternion Matrices via
  Adaptive Cross Approximation*, arXiv:2610.39901 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix

namespace Quaternion

/-! ### Real coordinate expansion of quaternionic column vectors -/

section Vector

variable {R n : Type*} [CommRing R]

/-- Real coordinate expansion of a quaternionic column vector $x : n \to \mathbb{H}[R]$ into
$\mathrm{Fin}\,4 \times n \to R$, ordering the four coordinate blocks as
$(\mathrm{re}, \mathrm{imI}, \mathrm{imJ}, \mathrm{imK})$. -/
def vecToReal (x : n → ℍ[R]) : Fin 4 × n → R :=
  fun p ↦ Quaternion.equivTuple R (x p.2) p.1

/-- Defining formula for `Quaternion.vecToReal`. -/
theorem vecToReal_def (x : n → ℍ[R]) :
    vecToReal x = fun p ↦ Quaternion.equivTuple R (x p.2) p.1 :=
  (rfl)

@[simp, grind =] theorem vecToReal_apply_zero (x : n → ℍ[R]) (j : n) :
    vecToReal x (0, j) = (x j).re := (rfl)

@[simp, grind =] theorem vecToReal_apply_one (x : n → ℍ[R]) (j : n) :
    vecToReal x (1, j) = (x j).imI := (rfl)

@[simp, grind =] theorem vecToReal_apply_two (x : n → ℍ[R]) (j : n) :
    vecToReal x (2, j) = (x j).imJ := (rfl)

@[simp, grind =] theorem vecToReal_apply_three (x : n → ℍ[R]) (j : n) :
    vecToReal x (3, j) = (x j).imK := (rfl)

/-- Bridge between `Quaternion.vecToReal` and the coordinate representation in
`QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)`. -/
theorem vecToReal_apply_eq_basisOneIJK_repr (x : n → ℍ[R]) (p : Fin 4) (j : n) :
    vecToReal x (p, j) = (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)).repr (x j) p := by
  rw [QuaternionAlgebra.coe_basisOneIJK_repr]
  rfl

@[simp, grind =] theorem vecToReal_zero : vecToReal (0 : n → ℍ[R]) = 0 := by
  ext ⟨p, j⟩; fin_cases p <;> rfl

@[simp, grind =] theorem vecToReal_add (x y : n → ℍ[R]) :
    vecToReal (x + y) = vecToReal x + vecToReal y := by ext ⟨p, j⟩; fin_cases p <;> rfl

@[simp, grind =] theorem vecToReal_sub (x y : n → ℍ[R]) :
    vecToReal (x - y) = vecToReal x - vecToReal y := by ext ⟨p, j⟩; fin_cases p <;> rfl

@[simp, grind =] theorem vecToReal_neg (x : n → ℍ[R]) :
    vecToReal (-x) = -vecToReal x := by ext ⟨p, j⟩; fin_cases p <;> rfl

@[simp, grind =] theorem vecToReal_smul (r : R) (x : n → ℍ[R]) :
    vecToReal (r • x) = r • vecToReal x := by ext ⟨p, j⟩; fin_cases p <;> rfl

/-- The real coordinate expansion `Quaternion.vecToReal` is injective. -/
theorem vecToReal_injective : Function.Injective (vecToReal (R := R) (n := n)) := by
  intro x y h
  ext j
  · exact congr_fun h (0, j)
  · exact congr_fun h (1, j)
  · exact congr_fun h (2, j)
  · exact congr_fun h (3, j)

@[simp, grind =]
theorem vecToReal_inj {x y : n → ℍ[R]} : vecToReal x = vecToReal y ↔ x = y :=
  vecToReal_injective.eq_iff

@[simp, grind =]
theorem vecToReal_eq_zero_iff {x : n → ℍ[R]} : vecToReal x = 0 ↔ x = 0 := by
  rw [← vecToReal_zero, vecToReal_inj]

variable (R n) in
/-- The real coordinate expansion `Quaternion.vecToReal` bundled as an $R$-linear equivalence
`(n → ℍ[R]) ≃ₗ[R] (Fin 4 × n → R)` with explicit coordinate inverse. -/
def vecToRealLinearEquiv : (n → ℍ[R]) ≃ₗ[R] (Fin 4 × n → R) where
  toFun := vecToReal
  map_add' := vecToReal_add
  map_smul' := vecToReal_smul
  invFun v j := ⟨v (0, j), v (1, j), v (2, j), v (3, j)⟩
  left_inv x := by
    ext j <;> rfl
  right_inv v := by
    ext ⟨p, j⟩
    fin_cases p <;> rfl

@[simp, grind =]
theorem vecToRealLinearEquiv_apply (x : n → ℍ[R]) :
    vecToRealLinearEquiv R n x = vecToReal x :=
  (rfl)

@[simp, grind =]
theorem vecToRealLinearEquiv_symm_apply (v : Fin 4 × n → R) (j : n) :
    (vecToRealLinearEquiv R n).symm v j = ⟨v (0, j), v (1, j), v (2, j), v (3, j)⟩ :=
  (rfl)

@[simp, grind =]
theorem vecToRealLinearEquiv_symm_vecToReal (x : n → ℍ[R]) :
    (vecToRealLinearEquiv R n).symm (vecToReal x) = x :=
  (vecToRealLinearEquiv R n).symm_apply_apply x

@[simp, grind =]
theorem vecToReal_vecToRealLinearEquiv_symm (v : Fin 4 × n → R) :
    vecToReal ((vecToRealLinearEquiv R n).symm v) = v :=
  (vecToRealLinearEquiv R n).apply_symm_apply v

end Vector

section RealNorm

variable {n : Type*} [Fintype n]

/-- Euclidean sum-of-squares preservation for `Quaternion.vecToReal` over $\mathbb{R}$:
$\sum_{p \in \mathrm{Fin}\,4 \times n} (\mathrm{vecToReal}(x)_p)^2 = \sum_{j \in n} \|x_j\|^2$. -/
theorem sum_sq_vecToReal (x : n → ℍ[ℝ]) :
    ∑ p : Fin 4 × n, (vecToReal x p) ^ 2 = ∑ j : n, ‖x j‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [vecToReal_apply_zero, vecToReal_apply_one, vecToReal_apply_two,
    vecToReal_apply_three, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq ‖x j‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

/-- Euclidean $\ell^2$ norm preservation for `Quaternion.vecToReal` over $\mathbb{R}$:
`‖WithLp.toLp 2 (vecToReal x)‖ = ‖WithLp.toLp 2 x‖`. -/
@[simp, grind =]
theorem norm_toLp_vecToReal (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (vecToReal x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_sq_vecToReal]

end RealNorm

end Quaternion

namespace Matrix

/-! ### The $4 \times 4$ block real embedding of quaternionic matrices -/

section Rectangular

variable {R m n p : Type*} [CommRing R]

/-- The $4 \times 4$ block real embedding
$\Phi_{\mathbb{R}}(Q) \in M_{(\mathrm{Fin}\,4 \times m) \times (\mathrm{Fin}\,4 \times n)}(R)$
of a rectangular quaternionic matrix $Q \in M_{m \times n}(\mathbb{H}[R])$.
Each $(i, j)$ entry $q = a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k}$ populates the $4 \times 4$
left-multiplication block `Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)) q`
across the sixteen block positions. -/
def quatToReal (Q : Matrix m n ℍ[R]) : Matrix (Fin 4 × m) (Fin 4 × n) R :=
  Matrix.of fun r s ↦
    match r.1, s.1 with
    | ⟨0, _⟩, ⟨0, _⟩ => (Q r.2 s.2).re
    | ⟨0, _⟩, ⟨1, _⟩ => -(Q r.2 s.2).imI
    | ⟨0, _⟩, ⟨2, _⟩ => -(Q r.2 s.2).imJ
    | ⟨0, _⟩, ⟨3, _⟩ => -(Q r.2 s.2).imK
    | ⟨1, _⟩, ⟨0, _⟩ => (Q r.2 s.2).imI
    | ⟨1, _⟩, ⟨1, _⟩ => (Q r.2 s.2).re
    | ⟨1, _⟩, ⟨2, _⟩ => -(Q r.2 s.2).imK
    | ⟨1, _⟩, ⟨3, _⟩ => (Q r.2 s.2).imJ
    | ⟨2, _⟩, ⟨0, _⟩ => (Q r.2 s.2).imJ
    | ⟨2, _⟩, ⟨1, _⟩ => (Q r.2 s.2).imK
    | ⟨2, _⟩, ⟨2, _⟩ => (Q r.2 s.2).re
    | ⟨2, _⟩, ⟨3, _⟩ => -(Q r.2 s.2).imI
    | ⟨3, _⟩, ⟨0, _⟩ => (Q r.2 s.2).imK
    | ⟨3, _⟩, ⟨1, _⟩ => -(Q r.2 s.2).imJ
    | ⟨3, _⟩, ⟨2, _⟩ => (Q r.2 s.2).imI
    | ⟨3, _⟩, ⟨3, _⟩ => (Q r.2 s.2).re

@[simp, grind =] theorem quatToReal_apply_zero_zero (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (0, i) (0, j) = (Q i j).re := (rfl)

@[simp, grind =] theorem quatToReal_apply_zero_one (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (0, i) (1, j) = -(Q i j).imI := (rfl)

@[simp, grind =] theorem quatToReal_apply_zero_two (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (0, i) (2, j) = -(Q i j).imJ := (rfl)

@[simp, grind =] theorem quatToReal_apply_zero_three (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (0, i) (3, j) = -(Q i j).imK := (rfl)

@[simp, grind =] theorem quatToReal_apply_one_zero (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (1, i) (0, j) = (Q i j).imI := (rfl)

@[simp, grind =] theorem quatToReal_apply_one_one (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (1, i) (1, j) = (Q i j).re := (rfl)

@[simp, grind =] theorem quatToReal_apply_one_two (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (1, i) (2, j) = -(Q i j).imK := (rfl)

@[simp, grind =] theorem quatToReal_apply_one_three (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (1, i) (3, j) = (Q i j).imJ := (rfl)

@[simp, grind =] theorem quatToReal_apply_two_zero (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (2, i) (0, j) = (Q i j).imJ := (rfl)

@[simp, grind =] theorem quatToReal_apply_two_one (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (2, i) (1, j) = (Q i j).imK := (rfl)

@[simp, grind =] theorem quatToReal_apply_two_two (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (2, i) (2, j) = (Q i j).re := (rfl)

@[simp, grind =] theorem quatToReal_apply_two_three (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (2, i) (3, j) = -(Q i j).imI := (rfl)

@[simp, grind =] theorem quatToReal_apply_three_zero (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (3, i) (0, j) = (Q i j).imK := (rfl)

@[simp, grind =] theorem quatToReal_apply_three_one (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (3, i) (1, j) = -(Q i j).imJ := (rfl)

@[simp, grind =] theorem quatToReal_apply_three_two (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (3, i) (2, j) = (Q i j).imI := (rfl)

@[simp, grind =] theorem quatToReal_apply_three_three (Q : Matrix m n ℍ[R]) (i : m) (j : n) :
    Q.quatToReal (3, i) (3, j) = (Q i j).re := (rfl)

/-- Bridge to `TauCeti.Algebra.Quaternion.MulMatrix`: the `((a, i), (b, j))` entry of
`Q.quatToReal` equals the `(a, b)` entry of the $4 \times 4$ left-multiplication matrix
`Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)) (Q i j)`. -/
theorem quatToReal_apply_eq_leftMulMatrix (Q : Matrix m n ℍ[R]) (a : Fin 4) (i : m)
    (b : Fin 4) (j : n) :
    Q.quatToReal (a, i) (b, j) =
      Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)) (Q i j) a b := by
  rw [Algebra.leftMulMatrix_quaternion]
  fin_cases a <;> fin_cases b <;> rfl

/-- Defining block formula for `Matrix.quatToReal` in terms of `Algebra.leftMulMatrix`. -/
theorem quatToReal_def (Q : Matrix m n ℍ[R]) :
    Q.quatToReal =
      Matrix.of fun r s ↦
        Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1))
          (Q r.2 s.2) r.1 s.1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  exact quatToReal_apply_eq_leftMulMatrix Q a i b j

@[simp, grind =]
theorem quatToReal_zero : (0 : Matrix m n ℍ[R]).quatToReal = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [quatToReal_apply_eq_leftMulMatrix]
  simp

@[simp, grind =]
theorem quatToReal_one [DecidableEq n] : (1 : Matrix n n ℍ[R]).quatToReal = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [quatToReal_apply_eq_leftMulMatrix]
  by_cases h : i = j
  · subst h
    simp [Matrix.one_apply]
  · simp [h]

@[simp, grind =]
theorem quatToReal_add (P Q : Matrix m n ℍ[R]) :
    (P + Q).quatToReal = P.quatToReal + Q.quatToReal := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [quatToReal_apply_eq_leftMulMatrix, Matrix.add_apply, map_add]

@[simp, grind =]
theorem quatToReal_sub (P Q : Matrix m n ℍ[R]) :
    (P - Q).quatToReal = P.quatToReal - Q.quatToReal := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [quatToReal_apply_eq_leftMulMatrix, Matrix.sub_apply, map_sub]

@[simp, grind =]
theorem quatToReal_neg (Q : Matrix m n ℍ[R]) : (-Q).quatToReal = -Q.quatToReal := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [quatToReal_apply_eq_leftMulMatrix, Matrix.neg_apply, map_neg]

@[simp, grind =]
theorem quatToReal_smul (r : R) (Q : Matrix m n ℍ[R]) :
    (r • Q).quatToReal = r • Q.quatToReal := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [quatToReal_apply_eq_leftMulMatrix, Matrix.smul_apply, map_smul]

/-- `Matrix.quatToReal` preserves rectangular matrix multiplication:
$\Phi_{\mathbb{R}}(P Q) = \Phi_{\mathbb{R}}(P)\,\Phi_{\mathbb{R}}(Q)$. -/
@[simp, grind =]
theorem quatToReal_mul [Fintype n] (P : Matrix m n ℍ[R]) (Q : Matrix n p ℍ[R]) :
    (P * Q).quatToReal = P.quatToReal * Q.quatToReal := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [quatToReal_apply_eq_leftMulMatrix, Matrix.mul_apply, map_sum, Matrix.sum_apply]
  simp only [map_mul, Matrix.mul_apply]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [quatToReal_apply_eq_leftMulMatrix]

/-- `Matrix.quatToReal` sends conjugate transposition to real matrix transposition:
$\Phi_{\mathbb{R}}(Q^*) = \Phi_{\mathbb{R}}(Q)^{\mathsf{T}}$. -/
@[simp, grind =]
theorem quatToReal_conjTranspose (Q : Matrix m n ℍ[R]) :
    Qᴴ.quatToReal = Q.quatToRealᵀ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [conjTranspose_apply]

/-- Matrix-vector intertwining for `Quaternion.vecToReal` and `Matrix.quatToReal`:
$\mathrm{vecToReal}(Q x) = \Phi_{\mathbb{R}}(Q)\,\mathrm{vecToReal}(x)$. -/
theorem vecToReal_mulVec [Fintype n] (Q : Matrix m n ℍ[R]) (x : n → ℍ[R]) :
    Quaternion.vecToReal (Q *ᵥ x) = Q.quatToReal *ᵥ Quaternion.vecToReal x := by
  ext ⟨a, i⟩
  rw [Quaternion.vecToReal_apply_eq_basisOneIJK_repr, Matrix.mulVec, dotProduct]
  change (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)).coord a (∑ j, Q i j * x j) = _
  rw [map_sum]
  simp only [Module.Basis.coord_apply, ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec,
    dotProduct]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [quatToReal_apply_eq_leftMulMatrix, Quaternion.vecToReal_apply_eq_basisOneIJK_repr]

/-- Taking a submatrix commutes with `Matrix.quatToReal` via `Prod.map id`. -/
@[simp, grind =]
theorem quatToReal_submatrix {k l : Type*} (Q : Matrix m n ℍ[R]) (r : k → m) (c : l → n) :
    (Q.submatrix r c).quatToReal =
      Q.quatToReal.submatrix (Prod.map id r) (Prod.map id c) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [quatToReal_apply_eq_leftMulMatrix, submatrix_apply, Prod.map_apply, id_eq]

/-- Reindexing a quaternionic matrix along `e₁` and `e₂` reindexes its real embedding along
`(Equiv.refl (Fin 4)).prodCongr e₁` and `(Equiv.refl (Fin 4)).prodCongr e₂`. -/
@[grind =]
theorem quatToReal_reindex {k l : Type*} (e₁ : m ≃ k) (e₂ : n ≃ l) (Q : Matrix m n ℍ[R]) :
    (Matrix.reindex e₁ e₂ Q).quatToReal =
      Matrix.reindex ((Equiv.refl (Fin 4)).prodCongr e₁) ((Equiv.refl (Fin 4)).prodCongr e₂)
        Q.quatToReal := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, quatToReal_submatrix]
  rfl

/-- The block real embedding `Matrix.quatToReal` is injective. -/
theorem quatToReal_injective :
    Function.Injective (quatToReal (R := R) (m := m) (n := n)) := by
  intro P Q h
  refine Matrix.ext fun i j ↦ ?_
  ext
  · exact congr_fun₂ h (0, i) (0, j)
  · exact congr_fun₂ h (1, i) (0, j)
  · exact congr_fun₂ h (2, i) (0, j)
  · exact congr_fun₂ h (3, i) (0, j)

@[simp, grind =]
theorem quatToReal_inj {P Q : Matrix m n ℍ[R]} : P.quatToReal = Q.quatToReal ↔ P = Q :=
  quatToReal_injective.eq_iff

@[simp, grind =]
theorem quatToReal_eq_zero_iff {Q : Matrix m n ℍ[R]} : Q.quatToReal = 0 ↔ Q = 0 := by
  rw [← quatToReal_zero, quatToReal_inj]

@[simp, grind =]
theorem quatToReal_eq_one_iff [DecidableEq n] {Q : Matrix n n ℍ[R]} :
    Q.quatToReal = 1 ↔ Q = 1 := by
  rw [← quatToReal_one, quatToReal_inj]

variable (R m n) in
/-- The rectangular real embedding `Matrix.quatToReal` bundled as an $R$-linear map
`Matrix m n ℍ[R] →ₗ[R] Matrix (Fin 4 × m) (Fin 4 × n) R`. -/
def quatToRealLinearMap :
    Matrix m n ℍ[R] →ₗ[R] Matrix (Fin 4 × m) (Fin 4 × n) R where
  toFun := quatToReal
  map_add' := quatToReal_add
  map_smul' := quatToReal_smul

@[simp, grind =]
theorem quatToRealLinearMap_apply (Q : Matrix m n ℍ[R]) :
    quatToRealLinearMap R m n Q = Q.quatToReal :=
  (rfl)

end Rectangular

/-! ### Square algebra homomorphism, symmetry, trace, determinant, and units -/

section Square

variable {R n : Type*} [CommRing R]

/-- A square quaternionic matrix is Hermitian if and only if its real embedding is symmetric. -/
@[simp, grind =]
theorem isSymm_quatToReal_iff {Q : Matrix n n ℍ[R]} :
    Q.quatToReal.IsSymm ↔ Q.IsHermitian := by
  rw [Matrix.IsSymm, Matrix.IsHermitian, ← quatToReal_conjTranspose, quatToReal_inj]

/-- The trace of $\Phi_{\mathbb{R}}(Q)$ equals $4 \sum_{i \in n} \mathrm{Re}(Q_{i,i})$. -/
@[simp, grind =]
theorem trace_quatToReal [Fintype n] (Q : Matrix n n ℍ[R]) :
    Q.quatToReal.trace = 4 * ∑ i : n, (Q i i).re := by
  rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [diag_apply, quatToReal_apply_zero_zero, quatToReal_apply_one_one,
    quatToReal_apply_two_two, quatToReal_apply_three_three]
  ring

variable (R n) in
/-- The square block real embedding bundled as an $R$-algebra homomorphism
`Matrix n n ℍ[R] →ₐ[R] Matrix (Fin 4 × n) (Fin 4 × n) R`. -/
def quatToRealAlgHom [Fintype n] [DecidableEq n] :
    Matrix n n ℍ[R] →ₐ[R] Matrix (Fin 4 × n) (Fin 4 × n) R where
  toFun := quatToReal
  map_one' := quatToReal_one
  map_mul' := quatToReal_mul
  map_zero' := quatToReal_zero
  map_add' := quatToReal_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, quatToReal_smul,
      quatToReal_one]

@[simp, grind =]
theorem quatToRealAlgHom_apply [Fintype n] [DecidableEq n] (Q : Matrix n n ℍ[R]) :
    quatToRealAlgHom R n Q = Q.quatToReal :=
  (rfl)

/-- The $R$-algebra homomorphism `Matrix.quatToRealAlgHom` is injective. -/
theorem quatToRealAlgHom_injective [Fintype n] [DecidableEq n] :
    Function.Injective (quatToRealAlgHom R n) :=
  quatToReal_injective

variable (R n) in
/-- Over a commutative star ring with trivial star (in particular $\mathbb{R}$), the square block
real embedding promotes to an $R$-star-algebra homomorphism. -/
def quatToRealStarAlgHom [StarRing R] [TrivialStar R] [Fintype n] [DecidableEq n] :
    Matrix n n ℍ[R] →⋆ₐ[R] Matrix (Fin 4 × n) (Fin 4 × n) R :=
  { quatToRealAlgHom R n with
    map_star' Q := by
      change Qᴴ.quatToReal = Q.quatToRealᴴ
      rw [quatToReal_conjTranspose, conjTranspose_eq_transpose_of_trivial] }

@[simp, grind =]
theorem quatToRealStarAlgHom_apply [StarRing R] [TrivialStar R] [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℍ[R]) :
    quatToRealStarAlgHom R n Q = Q.quatToReal :=
  (rfl)

/-- On $1 \times 1$ quaternionic matrices indexed by `Fin 1`, the determinant of the real embedding
equals `(Quaternion.normSq q) ^ 2`. -/
@[simp]
theorem det_quatToReal_fin_one (q : ℍ[R]) :
    (Matrix.of fun _ _ : Fin 1 ↦ q).quatToReal.det = Quaternion.normSq q ^ 2 := by
  let e : Fin 4 × Fin 1 ≃ Fin 4 := Equiv.prodUnique (Fin 4) (Fin 1)
  have hreindex :
      Matrix.reindex e e (Matrix.of fun _ _ : Fin 1 ↦ q).quatToReal =
        Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)) q := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact quatToReal_apply_eq_leftMulMatrix (Matrix.of fun _ _ : Fin 1 ↦ q) a 0 b 0
  rw [← Matrix.det_reindex_self e, hreindex, ← Algebra.toMatrix_lmul_eq,
    LinearMap.det_toMatrix, Quaternion.det_mulLeft]

/-- Invertibility preservation: a square quaternionic matrix `Q` is a unit if and only if its
real embedding `Q.quatToReal` is a unit. -/
theorem isUnit_quatToReal_iff [Fintype n] [DecidableEq n] {Q : Matrix n n ℍ[R]} :
    IsUnit Q.quatToReal ↔ IsUnit Q := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.map (quatToRealAlgHom R n)⟩
  obtain ⟨u, hu⟩ := hU
  let M : Matrix (Fin 4 × n) (Fin 4 × n) R := ↑u⁻¹
  have hMQ : M * Q.quatToReal = 1 := hu ▸ Units.inv_mul u
  have hQM : Q.quatToReal * M = 1 := hu ▸ Units.mul_inv u
  let e := Quaternion.vecToRealLinearEquiv R n
  let f : (n → ℍ[R]) →+ (n → ℍ[R]) :=
    { toFun := fun x ↦ e.symm (M *ᵥ e x)
      map_zero' := by simp [e]
      map_add' := fun x y ↦ by simp [e, Matrix.mulVec_add] }
  have hfQ : ∀ x, f (Q *ᵥ x) = x := fun x ↦ by
    simp [f, e, vecToReal_mulVec, Matrix.mulVec_mulVec, hMQ]
  have hQf : ∀ x, Q *ᵥ f x = x := fun x ↦ by
    apply Quaternion.vecToReal_injective
    simp [f, e, vecToReal_mulVec, Matrix.mulVec_mulVec, hQM]
  have hf_right : ∀ (x : n → ℍ[R]) (a : ℍ[R]),
      f (fun j ↦ x j * a) = fun j ↦ f x j * a := fun x a ↦ by
    apply Function.LeftInverse.injective hfQ
    rw [hQf]
    funext i
    calc
      x i * a = (Q *ᵥ f x) i * a := by rw [hQf]
      _ = (∑ j, Q i j * f x j) * a := rfl
      _ = ∑ j, Q i j * (f x j * a) := by simp [Finset.sum_mul, mul_assoc]
  let P : Matrix n n ℍ[R] := Matrix.of fun i j ↦ f (Pi.single j 1) i
  have hf_eq : ∀ x, f x = P *ᵥ x := fun x ↦ by
    have hx : x = ∑ j : n, fun k ↦ (Pi.single j (1 : ℍ[R]) : n → ℍ[R]) k * x j := by
      funext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    funext i
    simp only [hf_right, Finset.sum_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply]
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have h := congr_fun (hfQ (Pi.single j 1)) i
    rw [hf_eq, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using h
  have hQP : Q * P = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have h := congr_fun (hQf (Pi.single j 1)) i
    rw [hf_eq, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using h
  exact ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩

end Square

/-! ### Projection $\mathcal{P}_{\mathbb{H}}$, image characterization, and non-commutation -/

section Projection

variable {R m n p : Type*} [CommRing R]

/-- The quaternion projection
$\mathcal{P}_{\mathbb{H}}(M) \in M_{m \times n}(\mathbb{H}[R])$ of an arbitrary $4 \times 4$
block matrix $M \in M_{(\mathrm{Fin}\,4 \times m) \times (\mathrm{Fin}\,4 \times n)}(R)$,
extracting the first block column
$M_{0,0} + M_{1,0}\mathbf{i} + M_{2,0}\mathbf{j} + M_{3,0}\mathbf{k}$.
On the image of `Matrix.quatToReal`, this is the exact inverse $\Phi_{\mathbb{R}}^{-1}$. -/
def realToQuatProj (M : Matrix (Fin 4 × m) (Fin 4 × n) R) : Matrix m n ℍ[R] :=
  Matrix.of fun i j ↦ ⟨M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j)⟩

/-- Defining formula for `Matrix.realToQuatProj`. -/
theorem realToQuatProj_def (M : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    M.realToQuatProj =
      Matrix.of fun i j ↦ ⟨M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j)⟩ :=
  (rfl)

@[simp, grind =]
theorem realToQuatProj_apply (M : Matrix (Fin 4 × m) (Fin 4 × n) R) (i : m) (j : n) :
    M.realToQuatProj i j = ⟨M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j)⟩ :=
  (rfl)

@[simp, grind =] theorem realToQuatProj_zero :
    (0 : Matrix (Fin 4 × m) (Fin 4 × n) R).realToQuatProj = 0 := by ext i j <;> rfl

@[simp, grind =] theorem realToQuatProj_one [DecidableEq n] :
    (1 : Matrix (Fin 4 × n) (Fin 4 × n) R).realToQuatProj = 1 := by
  ext i j <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp, grind =] theorem realToQuatProj_add (M N : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    (M + N).realToQuatProj = M.realToQuatProj + N.realToQuatProj := by ext i j <;> rfl

@[simp, grind =] theorem realToQuatProj_sub (M N : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    (M - N).realToQuatProj = M.realToQuatProj - N.realToQuatProj := by ext i j <;> rfl

@[simp, grind =] theorem realToQuatProj_neg (M : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    (-M).realToQuatProj = -M.realToQuatProj := by ext i j <;> rfl

@[simp, grind =] theorem realToQuatProj_smul (r : R) (M : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    (r • M).realToQuatProj = r • M.realToQuatProj := by ext i j <;> rfl

/-- Left-inverse property: `Matrix.realToQuatProj` is an exact left inverse to
`Matrix.quatToReal`. -/
@[simp, grind =]
theorem realToQuatProj_quatToReal (Q : Matrix m n ℍ[R]) :
    Q.quatToReal.realToQuatProj = Q := by
  ext i j <;> rfl

variable (R m n) in
/-- The quaternion projection `Matrix.realToQuatProj` bundled as an $R$-linear map. -/
def realToQuatProjLinearMap :
    Matrix (Fin 4 × m) (Fin 4 × n) R →ₗ[R] Matrix m n ℍ[R] where
  toFun := realToQuatProj
  map_add' := realToQuatProj_add
  map_smul' := realToQuatProj_smul

@[simp, grind =]
theorem realToQuatProjLinearMap_apply (M : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    realToQuatProjLinearMap R m n M = M.realToQuatProj :=
  (rfl)

/-- A block matrix $M \in M_{(\mathrm{Fin}\,4 \times m) \times (\mathrm{Fin}\,4 \times n)}(R)$
has the quaternionic real-embedding block structure when its sixteen $m \times n$ blocks satisfy
the twelve linear relations characterizing the image of `Matrix.quatToReal`:
$M_{0,0} = M_{1,1} = M_{2,2} = M_{3,3}$,
$M_{0,1} = M_{2,3} = -M_{1,0} = -M_{3,2}$,
$M_{0,2} = M_{3,1} = -M_{2,0} = -M_{1,3}$, and
$M_{0,3} = M_{1,2} = -M_{3,0} = -M_{2,1}$. -/
def IsQuatRealBlock (M : Matrix (Fin 4 × m) (Fin 4 × n) R) : Prop :=
  ∀ i j,
    (M (0, i) (0, j) = M (1, i) (1, j) ∧ M (1, i) (1, j) = M (2, i) (2, j) ∧
      M (2, i) (2, j) = M (3, i) (3, j)) ∧
    (M (0, i) (1, j) = M (2, i) (3, j) ∧ M (2, i) (3, j) = -M (1, i) (0, j) ∧
      -M (1, i) (0, j) = -M (3, i) (2, j)) ∧
    (M (0, i) (2, j) = M (3, i) (1, j) ∧ M (3, i) (1, j) = -M (2, i) (0, j) ∧
      -M (2, i) (0, j) = -M (1, i) (3, j)) ∧
    (M (0, i) (3, j) = M (1, i) (2, j) ∧ M (1, i) (2, j) = -M (3, i) (0, j) ∧
      -M (3, i) (0, j) = -M (2, i) (1, j))

/-- Defining formula for `Matrix.IsQuatRealBlock`. -/
theorem isQuatRealBlock_def (M : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    M.IsQuatRealBlock ↔
      ∀ i j,
        (M (0, i) (0, j) = M (1, i) (1, j) ∧ M (1, i) (1, j) = M (2, i) (2, j) ∧
          M (2, i) (2, j) = M (3, i) (3, j)) ∧
        (M (0, i) (1, j) = M (2, i) (3, j) ∧ M (2, i) (3, j) = -M (1, i) (0, j) ∧
          -M (1, i) (0, j) = -M (3, i) (2, j)) ∧
        (M (0, i) (2, j) = M (3, i) (1, j) ∧ M (3, i) (1, j) = -M (2, i) (0, j) ∧
          -M (2, i) (0, j) = -M (1, i) (3, j)) ∧
        (M (0, i) (3, j) = M (1, i) (2, j) ∧ M (1, i) (2, j) = -M (3, i) (0, j) ∧
          -M (3, i) (0, j) = -M (2, i) (1, j)) :=
  Iff.rfl

/-- Every matrix in the image of `Matrix.quatToReal` satisfies `Matrix.IsQuatRealBlock`. -/
theorem isQuatRealBlock_quatToReal (Q : Matrix m n ℍ[R]) : Q.quatToReal.IsQuatRealBlock := by
  intro i j
  simp

/-- Right-inverse property on structured blocks: if `M.IsQuatRealBlock`, then re-embedding
`M.realToQuatProj` recovers `M`. -/
theorem quatToReal_realToQuatProj_of_isQuatRealBlock {M : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) :
    M.realToQuatProj.quatToReal = M := by
  ext ⟨a, i⟩ ⟨b, j⟩
  obtain ⟨⟨h00, h11, h22⟩, ⟨h01, h23, h10⟩, ⟨h02, h31, h20⟩, ⟨h03, h12, h30⟩⟩ := hM i j
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      quatToReal_apply_zero_zero, quatToReal_apply_zero_one, quatToReal_apply_zero_two,
      quatToReal_apply_zero_three, quatToReal_apply_one_zero, quatToReal_apply_one_one,
      quatToReal_apply_one_two, quatToReal_apply_one_three, quatToReal_apply_two_zero,
      quatToReal_apply_two_one, quatToReal_apply_two_two, quatToReal_apply_two_three,
      quatToReal_apply_three_zero, quatToReal_apply_three_one, quatToReal_apply_three_two,
      quatToReal_apply_three_three, realToQuatProj_apply]
  · exact (h01.trans h23).symm
  · exact (h02.trans h31).symm
  · exact (h03.trans h12).symm
  · exact h00
  · exact h12.symm
  · exact neg_inj.mp h20
  · exact neg_inj.mp h30
  · exact h00.trans h11
  · exact h23.symm
  · exact h31.symm
  · exact neg_inj.mp h10
  · exact (h00.trans h11).trans h22

/-- Image characterization of `Matrix.quatToReal`: a block matrix $M$ lies in `Set.range quatToReal`
if and only if `M.IsQuatRealBlock`. -/
theorem mem_range_quatToReal_iff {M : Matrix (Fin 4 × m) (Fin 4 × n) R} :
    M ∈ Set.range (quatToReal (R := R) (m := m) (n := n)) ↔ M.IsQuatRealBlock := by
  refine ⟨?_, fun hM ↦ ⟨M.realToQuatProj, quatToReal_realToQuatProj_of_isQuatRealBlock hM⟩⟩
  rintro ⟨Q, rfl⟩
  exact isQuatRealBlock_quatToReal Q

/-- Existential form of `Matrix.mem_range_quatToReal_iff`. -/
theorem exists_quatToReal_eq_iff {M : Matrix (Fin 4 × m) (Fin 4 × n) R} :
    (∃ Q : Matrix m n ℍ[R], Q.quatToReal = M) ↔ M.IsQuatRealBlock :=
  mem_range_quatToReal_iff

/-- A block matrix satisfies `Matrix.IsQuatRealBlock` if and only if it is fixed by
`quatToReal ∘ realToQuatProj`. -/
theorem isQuatRealBlock_iff_quatToReal_realToQuatProj {M : Matrix (Fin 4 × m) (Fin 4 × n) R} :
    M.IsQuatRealBlock ↔ M.realToQuatProj.quatToReal = M :=
  ⟨quatToReal_realToQuatProj_of_isQuatRealBlock, fun h ↦ h ▸ isQuatRealBlock_quatToReal _⟩

theorem isQuatRealBlock_zero : (0 : Matrix (Fin 4 × m) (Fin 4 × n) R).IsQuatRealBlock := by
  rw [← quatToReal_zero]
  exact isQuatRealBlock_quatToReal 0

theorem isQuatRealBlock_one [DecidableEq n] :
    (1 : Matrix (Fin 4 × n) (Fin 4 × n) R).IsQuatRealBlock := by
  rw [← quatToReal_one]
  exact isQuatRealBlock_quatToReal 1

theorem IsQuatRealBlock.add {M N : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) (hN : N.IsQuatRealBlock) : (M + N).IsQuatRealBlock := by
  obtain ⟨P, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hN
  exact quatToReal_add P Q ▸ isQuatRealBlock_quatToReal _

theorem IsQuatRealBlock.sub {M N : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) (hN : N.IsQuatRealBlock) : (M - N).IsQuatRealBlock := by
  obtain ⟨P, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hN
  exact quatToReal_sub P Q ▸ isQuatRealBlock_quatToReal _

theorem IsQuatRealBlock.neg {M : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) : (-M).IsQuatRealBlock := by
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  exact quatToReal_neg Q ▸ isQuatRealBlock_quatToReal _

theorem IsQuatRealBlock.smul (r : R) {M : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) : (r • M).IsQuatRealBlock := by
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  exact quatToReal_smul r Q ▸ isQuatRealBlock_quatToReal _

theorem IsQuatRealBlock.mul [Fintype n] {M : Matrix (Fin 4 × m) (Fin 4 × n) R}
    {N : Matrix (Fin 4 × n) (Fin 4 × p) R}
    (hM : M.IsQuatRealBlock) (hN : N.IsQuatRealBlock) : (M * N).IsQuatRealBlock := by
  obtain ⟨P, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hN
  exact quatToReal_mul P Q ▸ isQuatRealBlock_quatToReal _

theorem IsQuatRealBlock.transpose {M : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) : Mᵀ.IsQuatRealBlock := by
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  exact quatToReal_conjTranspose Q ▸ isQuatRealBlock_quatToReal _

/-- On matrices satisfying `Matrix.IsQuatRealBlock`, `Matrix.realToQuatProj` preserves
multiplication. -/
theorem realToQuatProj_mul_of_isQuatRealBlock [Fintype n]
    {M : Matrix (Fin 4 × m) (Fin 4 × n) R} {N : Matrix (Fin 4 × n) (Fin 4 × p) R}
    (hM : M.IsQuatRealBlock) (hN : N.IsQuatRealBlock) :
    (M * N).realToQuatProj = M.realToQuatProj * N.realToQuatProj := by
  obtain ⟨P, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hN
  rw [← quatToReal_mul, realToQuatProj_quatToReal, realToQuatProj_quatToReal,
    realToQuatProj_quatToReal]

/-- On matrices satisfying `Matrix.IsQuatRealBlock`, `Matrix.realToQuatProj` converts real
transposition into quaternionic conjugate transposition. -/
theorem realToQuatProj_transpose_of_isQuatRealBlock {M : Matrix (Fin 4 × m) (Fin 4 × n) R}
    (hM : M.IsQuatRealBlock) :
    Mᵀ.realToQuatProj = M.realToQuatProjᴴ := by
  obtain ⟨Q, rfl⟩ := mem_range_quatToReal_iff.mpr hM
  rw [← quatToReal_conjTranspose, realToQuatProj_quatToReal, realToQuatProj_quatToReal]

/-! ### Non-vacuity, separation, and projection non-commutation witnesses -/

/-- Non-vacuity witness on `Fin 2`: over any nontrivial commutative ring `R`, there exists a
nonzero matrix satisfying `Matrix.IsQuatRealBlock`. -/
theorem exists_isQuatRealBlock_ne_zero [Nontrivial R] :
    ∃ M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) R, M.IsQuatRealBlock ∧ M ≠ 0 := by
  refine ⟨(Matrix.diagonal fun _ : Fin 2 ↦ (⟨0, 1, 0, 0⟩ : ℍ[R])).quatToReal,
    isQuatRealBlock_quatToReal _, fun h ↦ ?_⟩
  have h0 := congr_fun₂ h (1, 0) (0, 0)
  simp at h0

/-- Separation witness on `Fin 2`: over any nontrivial commutative ring `R`,
`Matrix.IsQuatRealBlock` cuts out a proper subspace of
`Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) R`. -/
theorem exists_not_isQuatRealBlock [Nontrivial R] :
    ∃ M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) R, ¬ M.IsQuatRealBlock := by
  refine ⟨Matrix.single (0, 0) (0, 0) (1 : R), fun hM ↦ ?_⟩
  have h00 := (hM 0 0).1.1
  simp at h00

/-- Non-commutation of quaternion projection with factor products $U V^{\mathsf{T}}$: over any
nontrivial commutative ring `R` and nonempty finite index types, there exist real block matrices
`U` and `V` (with nonzero quaternion projections) such that
$\mathcal{P}_{\mathbb{H}}(U V^{\mathsf{T}})$ disagrees with both
$\mathcal{P}_{\mathbb{H}}(U)\,\mathcal{P}_{\mathbb{H}}(V)^*$ and
$\mathcal{P}_{\mathbb{H}}(U)\,\mathcal{P}_{\mathbb{H}}(V)^{\mathsf{T}}$. -/
theorem exists_realToQuatProj_mul_transpose_ne [Nontrivial R] [Nonempty m] [Fintype n]
    [Nonempty n] :
    ∃ U V : Matrix (Fin 4 × m) (Fin 4 × n) R,
      U.realToQuatProj ≠ 0 ∧ V.realToQuatProj ≠ 0 ∧
      (U * Vᵀ).realToQuatProj ≠ U.realToQuatProj * V.realToQuatProjᴴ ∧
      (U * Vᵀ).realToQuatProj ≠ U.realToQuatProj * V.realToQuatProjᵀ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let U : Matrix (Fin 4 × m) (Fin 4 × n) R :=
    Matrix.single (0, i₀) (0, j₀) 1 + Matrix.single (0, i₀) (1, j₀) 1
  have hU_proj : U.realToQuatProj = Matrix.single i₀ j₀ (1 : ℍ[R]) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;> (ext <;> simp [U, hi, hj])
  have hU_ne : U.realToQuatProj ≠ 0 := by
    intro h
    have h0 := congrArg QuaternionAlgebra.re (congr_fun₂ h i₀ j₀)
    rw [hU_proj] at h0
    simp at h0
  have hLHS : ((U * Uᵀ).realToQuatProj i₀ i₀).re = 1 + 1 := by
    simp only [realToQuatProj_apply, Matrix.mul_apply, Matrix.transpose_apply, U,
      Matrix.add_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    simp
  have hRHS_H : ((U.realToQuatProj * U.realToQuatProjᴴ) i₀ i₀).re = 1 := by
    rw [hU_proj]
    simp [Matrix.mul_apply, Matrix.single_apply]
  have hRHS_T : ((U.realToQuatProj * U.realToQuatProjᵀ) i₀ i₀).re = 1 := by
    rw [hU_proj]
    simp [Matrix.mul_apply, Matrix.single_apply]
  refine ⟨U, U, hU_ne, hU_ne, ?_, ?_⟩
  · intro h
    have hre := congrArg QuaternionAlgebra.re (congr_fun₂ h i₀ i₀)
    rw [hLHS, hRHS_H] at hre
    simp at hre
  · intro h
    have hre := congrArg QuaternionAlgebra.re (congr_fun₂ h i₀ i₀)
    rw [hLHS, hRHS_T] at hre
    simp at hre

/-- Non-commutation of quaternion projection with matrix multiplication: over any nontrivial
commutative ring `R` and nonempty index types (`[Fintype n]`), there exist block matrices `U` and
`V` with `(U * V).realToQuatProj ≠ U.realToQuatProj * V.realToQuatProj`. -/
theorem exists_realToQuatProj_mul_ne [Nontrivial R] [Nonempty m] [Fintype n] [Nonempty n]
    [Nonempty p] :
    ∃ (U : Matrix (Fin 4 × m) (Fin 4 × n) R) (V : Matrix (Fin 4 × n) (Fin 4 × p) R),
      (U * V).realToQuatProj ≠ U.realToQuatProj * V.realToQuatProj := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  obtain ⟨k₀⟩ := ‹Nonempty p›
  let U : Matrix (Fin 4 × m) (Fin 4 × n) R := Matrix.single (0, i₀) (1, j₀) 1
  let V : Matrix (Fin 4 × n) (Fin 4 × p) R := Matrix.single (1, j₀) (0, k₀) 1
  refine ⟨U, V, fun h ↦ ?_⟩
  have hU : U.realToQuatProj = 0 := by
    ext i j <;> simp [U]
  have hre := congrArg QuaternionAlgebra.re (congr_fun₂ h i₀ k₀)
  rw [hU, Matrix.zero_mul] at hre
  simp only [realToQuatProj_apply, Matrix.mul_apply, U, V, Matrix.single_apply,
    Matrix.zero_apply] at hre
  rw [Fintype.sum_prod_type, Fin.sum_univ_four] at hre
  simp at hre

end Projection

/-! ### Frobenius norm equivalence over $\mathbb{R}$ -/

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem sum_sq_quatToReal_block {m n : Type*} (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    ∑ a : Fin 4, ∑ b : Fin 4, Q.quatToReal (a, i) (b, j) ^ 2 = 4 * ‖Q i j‖ ^ 2 := by
  simp only [Fin.sum_univ_four,
    quatToReal_apply_zero_zero, quatToReal_apply_zero_one, quatToReal_apply_zero_two,
    quatToReal_apply_zero_three, quatToReal_apply_one_zero, quatToReal_apply_one_one,
    quatToReal_apply_one_two, quatToReal_apply_one_three, quatToReal_apply_two_zero,
    quatToReal_apply_two_one, quatToReal_apply_two_two, quatToReal_apply_two_three,
    quatToReal_apply_three_zero, quatToReal_apply_three_one, quatToReal_apply_three_two,
    quatToReal_apply_three_three]
  rw [sq ‖Q i j‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  ring

private theorem frobenius_norm_sq_eq {α β γ : Type*} [Fintype α] [Fintype β]
    [SeminormedAddCommGroup γ] (A : Matrix α β γ) :
    ‖A‖ ^ 2 = ∑ r : α, ∑ s : β, ‖A r s‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two]
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      rw [Real.rpow_two]; exact sq_nonneg _

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Frobenius norm scaling for the real embedding:
$\|\Phi_{\mathbb{R}}(Q)\|_F^2 = 4 \|Q\|_F^2$ for every $Q \in M_{m \times n}(\mathbb{H})$. -/
theorem frobenius_norm_quatToReal_sq (Q : Matrix m n ℍ[ℝ]) :
    ‖Q.quatToReal‖ ^ 2 = 4 * ‖Q‖ ^ 2 := by
  rw [frobenius_norm_sq_eq Q.quatToReal, frobenius_norm_sq_eq Q, Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  calc
    ∑ a : Fin 4, ∑ s : Fin 4 × n, Q.quatToReal (a, i) s ^ 2
        = ∑ a : Fin 4, ∑ j : n, ∑ b : Fin 4, Q.quatToReal (a, i) (b, j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type_right _
    _ = ∑ j : n, ∑ a : Fin 4, ∑ b : Fin 4, Q.quatToReal (a, i) (b, j) ^ 2 := Finset.sum_comm
    _ = ∑ j : n, 4 * ‖Q i j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ sum_sq_quatToReal_block Q i j

/-- Frobenius norm equivalence for the real embedding:
$\|\Phi_{\mathbb{R}}(Q)\|_F = 2 \|Q\|_F$ for every $Q \in M_{m \times n}(\mathbb{H})$. -/
@[simp, grind =]
theorem frobenius_norm_quatToReal (Q : Matrix m n ℍ[ℝ]) :
    ‖Q.quatToReal‖ = 2 * ‖Q‖ := by
  have hsq : ‖Q.quatToReal‖ ^ 2 = (2 * ‖Q‖) ^ 2 := by
    rw [frobenius_norm_quatToReal_sq]
    ring
  have hnonneg₁ : 0 ≤ ‖Q.quatToReal‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ 2 * ‖Q‖ := by positivity
  nlinarith [sq_abs ‖Q.quatToReal‖, sq_abs (2 * ‖Q‖)]

end Frobenius

/-! ### Rank preservation over $\mathbb{R}$ -/

section Rank

variable {m n : Type*}

private theorem finrank_real_quaternion_op : Module.finrank ℝ ℍ[ℝ]ᵐᵒᵖ = 4 := by
  rw [← (MulOpposite.opLinearEquiv ℝ : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ]ᵐᵒᵖ).finrank_eq]
  exact QuaternionAlgebra.finrank_eq_four (-1 : ℝ) 0 (-1)

/-- Rank preservation under the real embedding: for any $Q \in M_{m \times n}(\mathbb{H})$, the
real matrix rank of $\Phi_{\mathbb{R}}(Q)$ equals four times the right quaternionic column-space
dimension
$\mathrm{finrank}_{\mathbb{H}^{\mathrm{op}}}(\mathrm{span}_{\mathbb{H}^{\mathrm{op}}}
(\mathrm{range}\,Q.\mathrm{col}))$. -/
theorem rank_quatToReal (Q : Matrix m n ℍ[ℝ]) :
    Q.quatToReal.rank =
      4 * Module.finrank ℍ[ℝ]ᵐᵒᵖ (Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Q.col)) := by
  let S : Submodule ℍ[ℝ]ᵐᵒᵖ (m → ℍ[ℝ]) := Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Q.col)
  let e := Quaternion.vecToRealLinearEquiv ℝ m
  have hcol_smul (j : n) (q : ℍ[ℝ]) :
      e (MulOpposite.op q • Q.col j) =
        q.re • Q.quatToReal.col (0, j) + q.imI • Q.quatToReal.col (1, j) +
        q.imJ • Q.quatToReal.col (2, j) + q.imK • Q.quatToReal.col (3, j) := by
    ext ⟨p, i⟩
    fin_cases p <;> simp [e, Matrix.col_apply, MulOpposite.smul_eq_mul_unop] <;> ring
  have hmap :
      Submodule.map e.toLinearMap (S.restrictScalars ℝ) =
        Submodule.span ℝ (Set.range Q.quatToReal.col) := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Q.col) at hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [← MulOpposite.op_unop (c j)]
      change e (MulOpposite.op (c j).unop • Q.col j) ∈ _
      rw [hcol_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, j), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, j), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(2, j), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(3, j), rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨⟨k, j⟩, rfl⟩
      have hmem (q : ℍ[ℝ]) (hq : e (MulOpposite.op q • Q.col j) = Q.quatToReal.col (k, j)) :
          Q.quatToReal.col (k, j) ∈ Submodule.map e.toLinearMap (S.restrictScalars ℝ) :=
        ⟨MulOpposite.op q • Q.col j,
          Submodule.smul_mem S (MulOpposite.op q) (Submodule.subset_span ⟨j, rfl⟩), hq⟩
      fin_cases k
      · exact hmem ⟨1, 0, 0, 0⟩ (by rw [hcol_smul]; simp)
      · exact hmem ⟨0, 1, 0, 0⟩ (by rw [hcol_smul]; simp)
      · exact hmem ⟨0, 0, 1, 0⟩ (by rw [hcol_smul]; simp)
      · exact hmem ⟨0, 0, 0, 1⟩ (by rw [hcol_smul]; simp)
  have htower :
      Module.finrank ℝ ℍ[ℝ]ᵐᵒᵖ * Module.finrank ℍ[ℝ]ᵐᵒᵖ S = Module.finrank ℝ S :=
    Module.finrank_mul_finrank ℝ ℍ[ℝ]ᵐᵒᵖ S
  rw [← Matrix.finrank_span_range_col, ← hmap, e.finrank_map_eq]
  change Module.finrank ℝ S = 4 * Module.finrank ℍ[ℝ]ᵐᵒᵖ S
  rw [← htower, finrank_real_quaternion_op]

/-- The real matrix rank of every embedded quaternionic matrix is divisible by `4`. -/
theorem four_dvd_rank_quatToReal (Q : Matrix m n ℍ[ℝ]) : 4 ∣ Q.quatToReal.rank :=
  ⟨Module.finrank ℍ[ℝ]ᵐᵒᵖ (Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Q.col)), rank_quatToReal Q⟩

end Rank

end Matrix

end
