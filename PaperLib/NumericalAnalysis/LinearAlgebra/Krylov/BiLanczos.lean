module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius

/-!
# Non-Symmetric Bi-Lanczos Decompositions, Rectangular Arnoldi, QMR, and BiCGSTAB Stabilization

Algebraic and Euclidean foundations for non-symmetric Krylov solvers: multiplicative and squaring
closure of $\mathcal{P}_k^{(1)}(R)$ and BiCGSTAB stabilizing polynomials (`Polynomial`);
rectangular Hessenberg/tridiagonal blocks (`Matrix.firstCols`, `Matrix.topSquare`,
`Matrix.IsRectUpperHessenberg`, `Matrix.IsRectTridiagonal`, `Matrix.rectTridiagonal`);
biorthogonal pairs and bi-Lanczos decompositions with Petrov–Galerkin compression, dual
similarity, Hermitian reduction, and breakdown obstruction; rectangular Arnoldi with two-way bridge
to `Matrix.IsArnoldiDecomp` and GMRES Hessenberg least squares; QMR `Wᴴ`-pseudonorm reduction;
BiCG/BiCGSTAB Petrov–Galerkin orthogonality; and exact 1D steepest-descent stabilization.

## Main declarations

- `Polynomial.residualPolySet_mul`, `Polynomial.residualPolySet_sq`, `Polynomial.stabilizingPoly`,
  `Polynomial.stabilizingPoly_mem_residualPolySet`, `Polynomial.exists_stabilizingPoly_ne_one`.
- `Matrix.firstCols`, `Matrix.topSquare`, `Matrix.IsRectUpperHessenberg`,
  `Matrix.IsRectTridiagonal`, `Matrix.rectTridiagonal`.
- `Matrix.IsBiorthogonalPair`, `Matrix.isBiorthogonalPair_comm`,
  `Matrix.isBiorthogonalPair_self_iff_isUnitaryCols`, `Matrix.IsBiorthogonalPair.mulVec_injective`,
  `Matrix.IsBiorthogonalPair.inv_mul_conjTranspose_mul`, `Matrix.IsBiLanczosDecomp`,
  `Matrix.IsBiLanczosDecomp.conjTranspose_mul_mul`,
  `Matrix.IsBiLanczosDecomp.isHermitian_topSquare_and_isUnitaryCols`,
  `Matrix.dotProduct_star_smul_ne_one_of_eq_zero`.
- `Matrix.IsRectArnoldi`, `Matrix.IsRectArnoldi.isArnoldiDecomp`,
  `Matrix.IsArnoldiDecomp.exists_isRectArnoldi`, `Matrix.IsRectArnoldi.linearResidual_eq`,
  `Matrix.IsRectArnoldi.norm_linearResidual_eq`,
  `Matrix.IsRectArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol`.
- `Matrix.qmrPseudoNorm`, `Matrix.IsBiLanczosDecomp.linearResidual_eq`,
  `Matrix.IsBiLanczosDecomp.qmrPseudoNorm_linearResidual_eq`,
  `Matrix.IsBiLanczosDecomp.forall_qmrPseudoNorm_linearResidual_le_iff_isLeastSquaresSol`,
  `Matrix.IsBiLanczosDecomp.conjTranspose_firstCols_toEuclideanLin_linearResidual_eq_zero_iff`,
  `Matrix.isLeast_norm_sub_smul_bicgstab`, `Matrix.norm_sub_smul_eq_bicgstab_iff`.

## References

* Gang Wu, Hong-kui Pang, *On the correction equation of the Jacobi-Davidson method*,
  arXiv:1510.01073 (2015) (source licensed under CC0 1.0).
-/

public section

open Polynomial

/-! ### 1. Residual polynomial closure and BiCGSTAB stabilizing polynomials -/

namespace Polynomial

section ResidualPolyClosure
variable {R : Type*} [Semiring R]

/-- Multiplicative closure: $p \in \mathcal{P}_{k_1}^{(1)}(R)$ and
$q \in \mathcal{P}_{k_2}^{(1)}(R)$ imply $p q \in \mathcal{P}_{k_1 + k_2}^{(1)}(R)$. -/
theorem residualPolySet_mul {k₁ k₂ : ℕ} {p q : R[X]}
    (hp : p ∈ residualPolySet R k₁) (hq : q ∈ residualPolySet R k₂) :
    p * q ∈ residualPolySet R (k₁ + k₂) := by
  rw [mem_residualPolySet_iff] at hp hq ⊢
  refine ⟨Polynomial.mem_degreeLE.mpr ?_, ?_⟩
  · calc (p * q).degree ≤ p.degree + q.degree := degree_mul_le p q
      _ ≤ (k₁ : WithBot ℕ) + (k₂ : WithBot ℕ) :=
          add_le_add (Polynomial.mem_degreeLE.mp hp.1) (Polynomial.mem_degreeLE.mp hq.1)
      _ = ((k₁ + k₂ : ℕ) : WithBot ℕ) := by norm_cast
  · rw [← coeff_zero_eq_eval_zero, mul_coeff_zero, coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero, hp.2, hq.2, mul_one]

/-- Squaring closure: $p \in \mathcal{P}_k^{(1)}(R)$ implies $p^2 \in \mathcal{P}_{2k}^{(1)}(R)$. -/
theorem residualPolySet_sq {k : ℕ} {p : R[X]} (hp : p ∈ residualPolySet R k) :
    p ^ 2 ∈ residualPolySet R (2 * k) := by
  rw [sq, two_mul]; exact residualPolySet_mul hp hp
end ResidualPolyClosure

section StabilizingPoly
variable {R : Type*} [Ring R]

/-- The factored BiCGSTAB stabilizing polynomial $\psi_\omega(X) = \prod_i (1 - \omega_i X)$. -/
noncomputable def stabilizingPoly (ω : List R) : R[X] :=
  (ω.map fun w ↦ (1 : R[X]) - C w * X).prod

/-- Definitional expansion of `Polynomial.stabilizingPoly`. -/
theorem stabilizingPoly_def (ω : List R) :
    stabilizingPoly ω = (ω.map fun w ↦ (1 : R[X]) - C w * X).prod := by rfl

@[simp, grind =] theorem stabilizingPoly_nil : stabilizingPoly ([] : List R) = 1 := by rfl

@[simp, grind =] theorem stabilizingPoly_cons (w : R) (ω : List R) :
    stabilizingPoly (w :: ω) = (1 - C w * X) * stabilizingPoly ω := by rfl

@[simp, grind =] theorem stabilizingPoly_append (ω₁ ω₂ : List R) :
    stabilizingPoly (ω₁ ++ ω₂) = stabilizingPoly ω₁ * stabilizingPoly ω₂ := by
  simp [stabilizingPoly]

/-- Every stabilizing polynomial evaluates to `1` at `0`. -/
@[simp, grind =] theorem eval_zero_stabilizingPoly (ω : List R) :
    (stabilizingPoly ω).eval 0 = 1 := by
  induction ω with
  | nil => simp
  | cons w ω ih =>
    rw [stabilizingPoly_cons, ← coeff_zero_eq_eval_zero, mul_coeff_zero, coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero, ih]
    simp

/-- Degree bound $\deg(\psi_\omega) \le \mathrm{length}(\omega)$. -/
theorem degree_stabilizingPoly_le (ω : List R) :
    (stabilizingPoly ω).degree ≤ (ω.length : WithBot ℕ) := by
  induction ω with
  | nil => simp
  | cons w ω ih =>
    rw [stabilizingPoly_cons, List.length_cons]
    have hlin : ((1 : R[X]) - C w * X).degree ≤ (1 : WithBot ℕ) :=
      (degree_sub_le 1 (C w * X)).trans <|
        max_le (degree_one_le.trans (by norm_cast))
          ((degree_mul_le (C w) X).trans ((add_le_add degree_C_le degree_X_le).trans (by simp)))
    calc ((1 - C w * X) * stabilizingPoly ω).degree
        ≤ (1 - C w * X).degree + (stabilizingPoly ω).degree := degree_mul_le _ _
      _ ≤ (1 : WithBot ℕ) + (ω.length : WithBot ℕ) := add_le_add hlin ih
      _ = ((ω.length + 1 : ℕ) : WithBot ℕ) := by norm_cast; omega

/-- Natural degree bound $\mathrm{natDegree}(\psi_\omega) \le \mathrm{length}(\omega)$. -/
theorem natDegree_stabilizingPoly_le (ω : List R) : (stabilizingPoly ω).natDegree ≤ ω.length :=
  natDegree_le_of_degree_le (degree_stabilizingPoly_le ω)

/-- Every stabilizing polynomial belongs to $\mathcal{P}_{\mathrm{length}(\omega)}^{(1)}(R)$. -/
theorem stabilizingPoly_mem_residualPolySet (ω : List R) :
    stabilizingPoly ω ∈ residualPolySet R ω.length :=
  mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_stabilizingPoly_le ω), eval_zero_stabilizingPoly ω⟩

/-- Non-vacuity witness for `Polynomial.stabilizingPoly` over `[Nontrivial R]`. -/
theorem exists_stabilizingPoly_ne_one [Nontrivial R] :
    ∃ ω : List R, ω.length = 1 ∧ stabilizingPoly ω ≠ 1 ∧
      stabilizingPoly ω ∈ residualPolySet R 1 := by
  refine ⟨[1], rfl, fun h ↦ ?_, stabilizingPoly_mem_residualPolySet [1]⟩
  have hc := congr_arg (fun f : R[X] ↦ f.coeff 1) h
  simp only [stabilizingPoly_cons, stabilizingPoly_nil, mul_one, map_one, one_mul, coeff_sub,
    coeff_one, Nat.one_ne_zero, ↓reduceIte, coeff_X_one, zero_sub] at hc
  exact neg_ne_zero.mpr one_ne_zero hc
end StabilizingPoly

end Polynomial

/-! ### 2. Rectangular upper Hessenberg and tridiagonal matrices -/

namespace Matrix

open scoped Matrix InnerProductSpace

section RectBlocks
variable {I R : Type*}

/-- The leading `I × Fin k` column block of `M : Matrix I (Fin (k + 1)) R`. -/
def firstCols {k : ℕ} (M : Matrix I (Fin (k + 1)) R) : Matrix I (Fin k) R :=
  Matrix.of fun i j ↦ M i j.castSucc

/-- Definitional expansion of `Matrix.firstCols`. -/
theorem firstCols_def {k : ℕ} (M : Matrix I (Fin (k + 1)) R) :
    M.firstCols = Matrix.of fun i j ↦ M i j.castSucc := by rfl

@[simp, grind =] theorem firstCols_apply {k : ℕ} (M : Matrix I (Fin (k + 1)) R)
    (i : I) (j : Fin k) : M.firstCols i j = M i j.castSucc := by rfl

@[simp, grind =] theorem firstCols_zero [Zero R] {k : ℕ} :
    (0 : Matrix I (Fin (k + 1)) R).firstCols = 0 := by rfl

/-- Left matrix multiplication commutes with `Matrix.firstCols`. -/
theorem mul_firstCols {J : Type*} [Fintype J] [NonUnitalNonAssocSemiring R] {k : ℕ}
    (A : Matrix I J R) (M : Matrix J (Fin (k + 1)) R) :
    A * M.firstCols = (A * M).firstCols := by ext i j; simp [Matrix.mul_apply]

/-- The leading `Fin k × Fin k` square block of `H : Matrix (Fin (k + 1)) (Fin k) R`. -/
def topSquare {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ H i.castSucc j

/-- Definitional expansion of `Matrix.topSquare`. -/
theorem topSquare_def {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) R) :
    H.topSquare = Matrix.of fun i j ↦ H i.castSucc j := by rfl

@[simp, grind =] theorem topSquare_apply {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) R)
    (i j : Fin k) : H.topSquare i j = H i.castSucc j := by rfl

@[simp, grind =] theorem topSquare_zero [Zero R] {k : ℕ} :
    (0 : Matrix (Fin (k + 1)) (Fin k) R).topSquare = 0 := by rfl
end RectBlocks

section RectHessenbergTridiagonal
variable {R : Type*} [Zero R]

/-- Rectangular `(k + 1) × k` upper Hessenberg predicate: `(j : ℕ) + 1 < i → H i j = 0`. -/
def IsRectUpperHessenberg {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) R) : Prop :=
  ∀ i : Fin (k + 1), ∀ j : Fin k, (j : ℕ) + 1 < (i : ℕ) → H i j = 0

/-- Definitional expansion of `Matrix.IsRectUpperHessenberg`. -/
theorem isRectUpperHessenberg_def {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) R) :
    H.IsRectUpperHessenberg ↔
      ∀ i : Fin (k + 1), ∀ j : Fin k, (j : ℕ) + 1 < (i : ℕ) → H i j = 0 := by rfl

@[simp, grind =] theorem isRectUpperHessenberg_iff {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin k) R} :
    H.IsRectUpperHessenberg ↔
      ∀ i : Fin (k + 1), ∀ j : Fin k, (j : ℕ) + 1 < (i : ℕ) → H i j = 0 := by rfl

theorem isRectUpperHessenberg_zero {k : ℕ} :
    (0 : Matrix (Fin (k + 1)) (Fin k) R).IsRectUpperHessenberg := fun _ _ _ ↦ rfl

/-- The leading `k × k` block of a rectangular upper Hessenberg matrix is upper Hessenberg. -/
theorem IsRectUpperHessenberg.topSquare_isUpperHessenberg {k : ℕ}
    {H : Matrix (Fin (k + 1)) (Fin k) R} (hH : H.IsRectUpperHessenberg) :
    H.topSquare.IsUpperHessenberg := by
  rw [isUpperHessenberg_fin_iff]; intro i j hij; exact hH i.castSucc j (by simpa using hij)

/-- Positive and negative witnesses for `Matrix.IsRectUpperHessenberg` on `Fin 3 × Fin 2`. -/
theorem exists_isRectUpperHessenberg_and_not_fin_three_two [Nontrivial R] :
    (∃ H : Matrix (Fin 3) (Fin 2) R, H.IsRectUpperHessenberg ∧ H ≠ 0) ∧
      ∃ H : Matrix (Fin 3) (Fin 2) R, ¬ H.IsRectUpperHessenberg := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  refine ⟨⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then r else 0, fun i j hij ↦ ?_,
    fun h0 ↦ hr (by simpa using congr_fun (congr_fun h0 1) 0)⟩,
    ⟨Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then r else 0,
      fun hH ↦ hr (by simpa using hH 2 0 (by decide))⟩⟩
  simp only [Matrix.of_apply, ite_eq_right_iff]; intro heq; omega

/-- Rectangular `(k + 1) × k` tridiagonal predicate: entries at distance `> 1` from the diagonal
vanish. -/
def IsRectTridiagonal {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) R) : Prop :=
  ∀ i : Fin (k + 1), ∀ j : Fin k, (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ) → T i j = 0

/-- Definitional expansion of `Matrix.IsRectTridiagonal`. -/
theorem isRectTridiagonal_def {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin k) R) :
    T.IsRectTridiagonal ↔
      ∀ i : Fin (k + 1), ∀ j : Fin k,
        (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ) → T i j = 0 := by rfl

@[simp, grind =] theorem isRectTridiagonal_iff {k : ℕ} {T : Matrix (Fin (k + 1)) (Fin k) R} :
    T.IsRectTridiagonal ↔
      ∀ i : Fin (k + 1), ∀ j : Fin k,
        (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ) → T i j = 0 := by rfl

theorem isRectTridiagonal_zero {k : ℕ} :
    (0 : Matrix (Fin (k + 1)) (Fin k) R).IsRectTridiagonal := fun _ _ _ ↦ rfl

/-- Every rectangular tridiagonal matrix is rectangular upper Hessenberg. -/
theorem IsRectTridiagonal.isRectUpperHessenberg {k : ℕ} {T : Matrix (Fin (k + 1)) (Fin k) R}
    (hT : T.IsRectTridiagonal) : T.IsRectUpperHessenberg := fun i j hij ↦ hT i j (Or.inl hij)

/-- The leading `k × k` block of a rectangular tridiagonal matrix is tridiagonal. -/
theorem IsRectTridiagonal.isTridiagonal_topSquare {k : ℕ} {T : Matrix (Fin (k + 1)) (Fin k) R}
    (hT : T.IsRectTridiagonal) : T.topSquare.IsTridiagonal := by
  rw [isTridiagonal_iff]; intro i j hij; exact hT i.castSucc j (by simpa using hij.symm)

/-- Positive and negative witnesses for `Matrix.IsRectTridiagonal` on `Fin 3 × Fin 2`. -/
theorem exists_isRectTridiagonal_and_not_fin_three_two [Nontrivial R] :
    (∃ T : Matrix (Fin 3) (Fin 2) R, T.IsRectTridiagonal ∧ T ≠ 0) ∧
      ∃ T : Matrix (Fin 3) (Fin 2) R, ¬ T.IsRectTridiagonal := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  refine ⟨⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then r else 0, fun i j hij ↦ ?_,
    fun h0 ↦ hr (by simpa using congr_fun (congr_fun h0 1) 0)⟩,
    ⟨Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then r else 0,
      fun hT ↦ hr (by simpa using hT 2 0 (Or.inl (by decide)))⟩⟩
  simp only [Matrix.of_apply, ite_eq_right_iff]; intro heq; omega

/-- Explicit rectangular `(k + 1) × k` tridiagonal matrix with diagonal `α`, subdiagonal `β`, and
superdiagonal `γ`. -/
def rectTridiagonal {k : ℕ} (α β γ : Fin k → R) : Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then α j
    else if (i : ℕ) = (j : ℕ) + 1 then β j
    else if h : (i : ℕ) + 1 = (j : ℕ) then γ ⟨(i : ℕ), by omega⟩
    else 0

/-- Definitional expansion of `Matrix.rectTridiagonal`. -/
theorem rectTridiagonal_def {k : ℕ} (α β γ : Fin k → R) :
    rectTridiagonal α β γ = Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
      if (i : ℕ) = (j : ℕ) then α j
      else if (i : ℕ) = (j : ℕ) + 1 then β j
      else if h : (i : ℕ) + 1 = (j : ℕ) then γ ⟨(i : ℕ), by omega⟩
      else 0 := by rfl

@[simp, grind =] theorem rectTridiagonal_apply_castSucc {k : ℕ} (α β γ : Fin k → R) (j : Fin k) :
    rectTridiagonal α β γ j.castSucc j = α j := by simp [rectTridiagonal]

@[simp, grind =] theorem rectTridiagonal_apply_succ {k : ℕ} (α β γ : Fin k → R) (j : Fin k) :
    rectTridiagonal α β γ j.succ j = β j := by simp [rectTridiagonal]

@[simp, grind =] theorem rectTridiagonal_apply_superdiag {k : ℕ} (α β γ : Fin k → R) {i j : Fin k}
    (hij : (i : ℕ) + 1 = (j : ℕ)) : rectTridiagonal α β γ i.castSucc j = γ i := by
  have h1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [rectTridiagonal, h1, h2, hij]

/-- Off-tridiagonal entries of `Matrix.rectTridiagonal` vanish. -/
theorem rectTridiagonal_apply_of_off_tridiag {k : ℕ} (α β γ : Fin k → R) {i : Fin (k + 1)}
    {j : Fin k} (hij : (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ)) :
    rectTridiagonal α β γ i j = 0 := by
  have h1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  have h3 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
  simp [rectTridiagonal, h1, h2, h3]

/-- Every `Matrix.rectTridiagonal` matrix satisfies `Matrix.IsRectTridiagonal`. -/
theorem isRectTridiagonal_rectTridiagonal {k : ℕ} (α β γ : Fin k → R) :
    (rectTridiagonal α β γ).IsRectTridiagonal :=
  fun _ _ hij ↦ rectTridiagonal_apply_of_off_tridiag α β γ hij

/-- Every `Matrix.rectTridiagonal` matrix satisfies `Matrix.IsRectUpperHessenberg`. -/
theorem isRectUpperHessenberg_rectTridiagonal {k : ℕ} (α β γ : Fin k → R) :
    (rectTridiagonal α β γ).IsRectUpperHessenberg :=
  (isRectTridiagonal_rectTridiagonal α β γ).isRectUpperHessenberg

/-- The leading square block of `Matrix.rectTridiagonal` satisfies `Matrix.IsTridiagonal`. -/
theorem isTridiagonal_topSquare_rectTridiagonal {k : ℕ} (α β γ : Fin k → R) :
    (rectTridiagonal α β γ).topSquare.IsTridiagonal :=
  (isRectTridiagonal_rectTridiagonal α β γ).isTridiagonal_topSquare
end RectHessenbergTridiagonal

/-! ### 3. Biorthogonal pairs and bi-Lanczos decompositions -/

section BiorthogonalSemiring
variable {I J R : Type*} [Fintype I] [Semiring R] [StarRing R]

section Pair
variable [DecidableEq J]

/-- Two matrices `V, W : Matrix I J R` form a *biorthogonal pair* if `Wᴴ * V = 1`. -/
def IsBiorthogonalPair (V W : Matrix I J R) : Prop := Wᴴ * V = 1

/-- Definitional expansion of `Matrix.IsBiorthogonalPair`. -/
theorem isBiorthogonalPair_def (V W : Matrix I J R) : IsBiorthogonalPair V W ↔ Wᴴ * V = 1 := by rfl

@[simp, grind =] theorem isBiorthogonalPair_iff {V W : Matrix I J R} :
    IsBiorthogonalPair V W ↔ Wᴴ * V = 1 := by rfl

/-- Biorthogonality is symmetric: `Wᴴ * V = 1 ↔ Vᴴ * W = 1`. -/
theorem isBiorthogonalPair_comm {V W : Matrix I J R} :
    IsBiorthogonalPair V W ↔ IsBiorthogonalPair W V := by
  constructor <;> intro h <;>
  · have hc := congr_arg Matrix.conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at hc

/-- Self-biorthogonality `IsBiorthogonalPair V V` coincides with `V.IsUnitaryCols`. -/
theorem isBiorthogonalPair_self_iff_isUnitaryCols {V : Matrix I J R} :
    IsBiorthogonalPair V V ↔ V.IsUnitaryCols := by rw [isBiorthogonalPair_iff, isUnitaryCols_iff]

/-- In any biorthogonal pair `(V, W)`, left-multiplication by `V` is injective. -/
theorem IsBiorthogonalPair.mulVec_injective [Fintype J] {V W : Matrix I J R}
    (h : IsBiorthogonalPair V W) : Function.Injective V.mulVec := fun x y hxy ↦ by
  have hmul : (Wᴴ * V) *ᵥ x = (Wᴴ * V) *ᵥ y := by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [isBiorthogonalPair_iff.mp h, one_mulVec] using hmul
end Pair

private lemma conjTranspose_firstCols_mul_eq_topSquare {k : ℕ}
    {V W : Matrix I (Fin (k + 1)) R} (hVW : IsBiorthogonalPair V W)
    (T : Matrix (Fin (k + 1)) (Fin k) R) : W.firstColsᴴ * V * T = T.topSquare := by
  have hWV : ∀ (i : Fin k) (l : Fin (k + 1)),
      (W.firstColsᴴ * V) i l = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) i.castSucc l :=
    fun i l ↦ by
      simpa [Matrix.mul_apply] using
        congr_fun (congr_fun (isBiorthogonalPair_iff.mp hVW) i.castSucc) l
  ext i j; rw [Matrix.mul_apply, topSquare_apply]
  trans ∑ l : Fin (k + 1), (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) i.castSucc l * T l j
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [hWV i l]
  · simp [Matrix.one_apply]

/-- A $k$-step *bi-Lanczos decomposition* `A * V.firstCols = V * T` with biorthogonal `(V, W)` and
rectangular tridiagonal `T`. -/
def IsBiLanczosDecomp (A : Matrix I I R) {k : ℕ} (V W : Matrix I (Fin (k + 1)) R)
    (T : Matrix (Fin (k + 1)) (Fin k) R) : Prop :=
  IsBiorthogonalPair V W ∧ T.IsRectTridiagonal ∧ A * V.firstCols = V * T

/-- Definitional expansion of `Matrix.IsBiLanczosDecomp`. -/
theorem isBiLanczosDecomp_def (A : Matrix I I R) {k : ℕ} (V W : Matrix I (Fin (k + 1)) R)
    (T : Matrix (Fin (k + 1)) (Fin k) R) :
    A.IsBiLanczosDecomp V W T ↔
      IsBiorthogonalPair V W ∧ T.IsRectTridiagonal ∧ A * V.firstCols = V * T := by rfl

@[simp, grind =] theorem isBiLanczosDecomp_iff {A : Matrix I I R} {k : ℕ}
    {V W : Matrix I (Fin (k + 1)) R} {T : Matrix (Fin (k + 1)) (Fin k) R} :
    A.IsBiLanczosDecomp V W T ↔
      IsBiorthogonalPair V W ∧ T.IsRectTridiagonal ∧ A * V.firstCols = V * T := by rfl

/-- Petrov–Galerkin compression: `Wᴴ * A * V.firstCols = T`. -/
theorem IsBiLanczosDecomp.conjTranspose_mul_mul {A : Matrix I I R} {k : ℕ}
    {V W : Matrix I (Fin (k + 1)) R} {T : Matrix (Fin (k + 1)) (Fin k) R}
    (h : A.IsBiLanczosDecomp V W T) : Wᴴ * A * V.firstCols = T := by
  rw [Matrix.mul_assoc, h.2.2, ← Matrix.mul_assoc, isBiorthogonalPair_iff.mp h.1, Matrix.one_mul]

/-- Leading square Petrov–Galerkin compression: `W.firstColsᴴ * A * V.firstCols = T.topSquare`. -/
theorem IsBiLanczosDecomp.conjTranspose_firstCols_mul_mul {A : Matrix I I R} {k : ℕ}
    {V W : Matrix I (Fin (k + 1)) R} {T : Matrix (Fin (k + 1)) (Fin k) R}
    (h : A.IsBiLanczosDecomp V W T) : W.firstColsᴴ * A * V.firstCols = T.topSquare := by
  rw [Matrix.mul_assoc, h.2.2, ← Matrix.mul_assoc]
  exact conjTranspose_firstCols_mul_eq_topSquare h.1 T

/-- Symmetric reduction (Hermitian Lanczos): when `A.IsHermitian` and `V = W`, `T.topSquare` is
Hermitian and `V` has unitary columns. -/
theorem IsBiLanczosDecomp.isHermitian_topSquare_and_isUnitaryCols {A : Matrix I I R}
    (hA : A.IsHermitian) {k : ℕ} {V : Matrix I (Fin (k + 1)) R}
    {T : Matrix (Fin (k + 1)) (Fin k) R} (h : A.IsBiLanczosDecomp V V T) :
    T.topSquare.IsHermitian ∧ V.IsUnitaryCols := by
  refine ⟨?_, isBiorthogonalPair_self_iff_isUnitaryCols.mp h.1⟩
  rw [IsHermitian, ← h.conjTranspose_firstCols_mul_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
end BiorthogonalSemiring

section BiorthogonalComm
variable {I R : Type*} [Fintype I]

/-- **Dual similarity for complete square biorthogonal bases**: if `Wᴴ * V = 1`,
then `W⁻¹ * Aᴴ * W = (V⁻¹ * A * V)ᴴ`. -/
theorem IsBiorthogonalPair.inv_mul_conjTranspose_mul [DecidableEq I] [CommRing R] [StarRing R]
    {V W : Matrix I I R} (hVW : IsBiorthogonalPair V W) (A : Matrix I I R) :
    W⁻¹ * Aᴴ * W = (V⁻¹ * A * V)ᴴ := by
  have hdetV : IsUnit V.det := isUnit_iff_exists_inv.mpr
    ⟨Wᴴ.det, by rw [mul_comm, ← Matrix.det_mul, isBiorthogonalPair_iff.mp hVW, Matrix.det_one]⟩
  have hWh_eq : Wᴴ = V⁻¹ := by
    calc Wᴴ = Wᴴ * (V * V⁻¹) := by rw [mul_nonsing_inv V hdetV, Matrix.mul_one]
      _ = (Wᴴ * V) * V⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = V⁻¹ := by rw [isBiorthogonalPair_iff.mp hVW, Matrix.one_mul]
  have hW_eq : W = (V⁻¹)ᴴ := by rw [← conjTranspose_conjTranspose W, hWh_eq]
  have hWinv : W⁻¹ = Vᴴ :=
    Matrix.inv_eq_left_inv (isBiorthogonalPair_iff.mp (isBiorthogonalPair_comm.mp hVW))
  rw [hWinv, hW_eq, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- **Bi-Lanczos breakdown obstruction**: if `dotProduct (star w) v = 0` over a nontrivial
commutative star semiring, no scalar rescaling `(c₁ • v, c₂ • w)` achieves
`dotProduct (star (c₂ • w)) (c₁ • v) = 1`. -/
theorem dotProduct_star_smul_ne_one_of_eq_zero [CommSemiring R] [StarRing R] [Nontrivial R]
    {v w : I → R} (hvw : dotProduct (star w) v = 0) (c₁ c₂ : R) :
    dotProduct (star (c₂ • w)) (c₁ • v) ≠ 1 := by
  have hzero : dotProduct (star (c₂ • w)) (c₁ • v) = 0 := by
    calc dotProduct (star (c₂ • w)) (c₁ • v)
        = ∑ i : I, star (c₂ * w i) * (c₁ * v i) := rfl
      _ = (star c₂ * c₁) * ∑ i : I, star (w i) * v i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul]; ring
      _ = (star c₂ * c₁) * dotProduct (star w) v := rfl
      _ = 0 := by rw [hvw, mul_zero]
  rw [hzero]; exact zero_ne_one
end BiorthogonalComm

section BiorthogonalWitnesses
variable {R : Type*} [Ring R] [StarRing R] [Nontrivial R]

/-- Concrete `[Nontrivial]` separation witnesses for `Matrix.IsBiorthogonalPair` on `Fin 2`. -/
theorem exists_isBiorthogonalPair_and_not_fin_two :
    (∃ V W : Matrix (Fin 2) (Fin 2) R, IsBiorthogonalPair V W ∧ V ≠ W) ∧
      ∃ V W : Matrix (Fin 2) (Fin 2) R, ¬ IsBiorthogonalPair V W := by
  let V : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0
  let W : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
  refine ⟨⟨V, W, ?_, fun h ↦ ?_⟩, ⟨0, 0, fun h ↦ ?_⟩⟩
  · rw [isBiorthogonalPair_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  · have h01 := congr_fun (congr_fun h 0) 1; simp [V, W] at h01
  · have h00 := congr_fun (congr_fun (isBiorthogonalPair_iff.mp h) 0) 0; simp at h00

/-- Concrete `[Nontrivial]` separation witnesses for `Matrix.IsBiLanczosDecomp` on `Fin 2`. -/
theorem exists_isBiLanczosDecomp_and_not_fin_two :
    (∃ (A V W : Matrix (Fin 2) (Fin 2) R) (T : Matrix (Fin 2) (Fin 1) R),
      A.IsBiLanczosDecomp V W T ∧ V ≠ W) ∧
      ∃ (A V W : Matrix (Fin 2) (Fin 2) R) (T : Matrix (Fin 2) (Fin 1) R),
        ¬ A.IsBiLanczosDecomp V W T := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let V : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0
  let W : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let T : Matrix (Fin 2) (Fin 1) R := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨⟨A, V, W, T, ⟨?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega, ?_⟩,
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [V, W] at h01⟩,
    ⟨1, 1, 1, 0, fun h ↦ ?_⟩⟩
  · rw [isBiorthogonalPair_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, V, T, Matrix.mul_apply]
  · have h00 := congr_fun (congr_fun h.2.2 0) 0
    rw [Matrix.one_mul, Matrix.mul_zero, firstCols_apply, Matrix.zero_apply] at h00
    exact one_ne_zero ((Matrix.one_apply_eq (0 : Fin 2)).symm.trans h00)
end BiorthogonalWitnesses

/-! ### 4. Rectangular Arnoldi, GMRES least squares, QMR pseudonorm, and BiCGSTAB -/

section RectArnoldiAlgebraic
variable {I R : Type*} [Fintype I] [Semiring R] [StarRing R]

/-- A rectangular $k$-step Arnoldi decomposition `A * Q.firstCols = Q * H` with unitary columns `Q`
and rectangular upper Hessenberg `H`. -/
def IsRectArnoldi (A : Matrix I I R) {k : ℕ} (Q : Matrix I (Fin (k + 1)) R)
    (H : Matrix (Fin (k + 1)) (Fin k) R) : Prop :=
  Q.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Q.firstCols = Q * H

/-- Definitional expansion of `Matrix.IsRectArnoldi`. -/
theorem isRectArnoldi_def (A : Matrix I I R) {k : ℕ} (Q : Matrix I (Fin (k + 1)) R)
    (H : Matrix (Fin (k + 1)) (Fin k) R) :
    A.IsRectArnoldi Q H ↔
      Q.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Q.firstCols = Q * H := by rfl

@[simp, grind =] theorem isRectArnoldi_iff {A : Matrix I I R} {k : ℕ}
    {Q : Matrix I (Fin (k + 1)) R} {H : Matrix (Fin (k + 1)) (Fin k) R} :
    A.IsRectArnoldi Q H ↔
      Q.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Q.firstCols = Q * H := by rfl

/-- Galerkin Hessenberg compression: `Qᴴ * A * Q.firstCols = H`. -/
theorem IsRectArnoldi.conjTranspose_mul_mul {A : Matrix I I R} {k : ℕ}
    {Q : Matrix I (Fin (k + 1)) R} {H : Matrix (Fin (k + 1)) (Fin k) R}
    (h : A.IsRectArnoldi Q H) : Qᴴ * A * Q.firstCols = H := by
  rw [Matrix.mul_assoc, h.2.2, ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, Matrix.one_mul]

/-- Concrete `[Nontrivial]` separation witnesses for `Matrix.IsRectArnoldi` on `Fin 2`. -/
theorem exists_isRectArnoldi_and_not_fin_two [Nontrivial R] :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
    (∃ (Q : Matrix (Fin 2) (Fin 2) R) (H : Matrix (Fin 2) (Fin 1) R), A.IsRectArnoldi Q H) ∧
      ∃ (Q : Matrix (Fin 2) (Fin 2) R) (H : Matrix (Fin 2) (Fin 1) R), ¬ A.IsRectArnoldi Q H := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
  let H : Matrix (Fin 2) (Fin 1) R := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨⟨1, H, isUnitaryCols_one, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega, ?_⟩,
    ⟨0, 0, fun h ↦ by
      have h00 := congr_fun (congr_fun (isUnitaryCols_iff.mp h.1) 0) 0; simp at h00⟩⟩
  rw [mul_firstCols, Matrix.mul_one, Matrix.one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> rfl
end RectArnoldiAlgebraic

section EuclideanKrylov
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Forward bridge (`IsRectArnoldi` to `IsArnoldiDecomp`)**: splitting off the last column of `Q`
and bottom subdiagonal entry of `H` yields `Matrix.IsArnoldiDecomp`. -/
theorem IsRectArnoldi.isArnoldiDecomp {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin (k + 1)) 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : A.IsRectArnoldi Q H) :
    A.IsArnoldiDecomp Q.firstCols H.topSquare
      (if hk : 0 < k then H (Fin.last k) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ else 0)
      (WithLp.toLp 2 fun i ↦ Q i (Fin.last k)) := by
  rcases h with ⟨hQ, hH, hAQ⟩
  have hQQ := isUnitaryCols_iff.mp hQ
  let q_last : EuclideanSpace 𝕜 I := WithLp.toLp 2 fun i ↦ Q i (Fin.last k)
  have hQ_first : Q.firstColsᴴ * Q.firstCols = 1 := by
    ext r s
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hQQ r.castSucc) s.castSucc
  have horth : Q.firstColsᴴ.toEuclideanLin q_last = 0 := by
    apply WithLp.ofLp_injective 2; ext r
    have hne : r.castSucc ≠ Fin.last k := Fin.ne_of_lt r.castSucc_lt_last
    simpa [q_last, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne]
      using congr_fun (congr_fun hQQ r.castSucc) (Fin.last k)
  have hnorm : ‖q_last‖ = 1 := by
    have hre := congr_arg RCLike.re (congr_fun (congr_fun hQQ (Fin.last k)) (Fin.last k))
    have hsq : ‖q_last‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, map_sum,
        RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re,
        RCLike.one_re] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine isArnoldiDecomp_iff.mpr ⟨hQ_first, horth, Or.inr hnorm, hH.topSquare_isUpperHessenberg, ?_⟩
  rw [hAQ]; ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc]
  congr 1
  split_ifs with hj hk
  · have hj_eq : j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [← hj_eq]; exact mul_comm _ _
  · omega
  · rw [hH (Fin.last k) j (by simp; omega), mul_zero]

/-- **Reverse bridge (`IsArnoldiDecomp` to `IsRectArnoldi`)**: when `‖q_next‖ = 1`, appending
`q_next` to `Q` and `[0, …, 0, h_sub]` to `H` yields `Matrix.IsRectArnoldi`. -/
theorem IsArnoldiDecomp.exists_isRectArnoldi {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsArnoldiDecomp Q H h_sub q_next)
    (hq_norm : ‖q_next‖ = 1) :
    ∃ (Q_ext : Matrix I (Fin (k + 1)) 𝕜) (H_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜),
      Q_ext.firstCols = Q ∧ H_ext.topSquare = H ∧ A.IsRectArnoldi Q_ext H_ext := by
  rcases isArnoldiDecomp_iff.mp h with ⟨hQ, hq_orth, -, hH, hAQ⟩
  let Q_ext : Matrix I (Fin (k + 1)) 𝕜 :=
    Matrix.of fun i l ↦ Fin.lastCases (q_next.ofLp i) (fun j ↦ Q i j) l
  let H_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜 :=
    Matrix.of fun l j ↦ Fin.lastCases (if (j : ℕ) + 1 = k then h_sub else 0) (fun i ↦ H i j) l
  have hQ_first : Q_ext.firstCols = Q := by ext i j; simp [Q_ext]
  have hq_mul : ∀ r : Fin k, ∑ i : I, star (Q i r) * q_next.ofLp i = 0 := fun r ↦ by
    simpa [toLpLin_apply, mulVec, dotProduct] using congr_fun (congr_arg WithLp.ofLp hq_orth) r
  have hq_self : ∑ i : I, star (q_next.ofLp i) * q_next.ofLp i = 1 := by
    have hsq : ‖q_next‖ ^ 2 = 1 := by rw [hq_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [RCLike.star_def, RCLike.conj_mul] using
      (by exact_mod_cast hsq : ((∑ i : I, ‖q_next.ofLp i‖ ^ 2 : ℝ) : 𝕜) = 1)
  refine ⟨Q_ext, H_ext, hQ_first, by ext i j; simp [H_ext], ?_, ?_, ?_⟩
  · rw [isUnitaryCols_iff]; ext r s
    cases r using Fin.lastCases with
    | last => cases s using Fin.lastCases with
      | last => simpa [Q_ext, Matrix.mul_apply] using hq_self
      | cast s' =>
        have hc := congr_arg star (hq_mul s')
        simp only [star_sum, star_mul, star_star, star_zero] at hc
        rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.ne_of_gt s'.castSucc_lt_last)]
        simpa [Q_ext] using hc
    | cast r' => cases s using Fin.lastCases with
      | last =>
        rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.ne_of_lt r'.castSucc_lt_last)]
        simpa [Q_ext] using hq_mul r'
      | cast s' =>
        simpa [Q_ext, Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hQ r') s'
  · intro i j hij; cases i using Fin.lastCases with
    | last => have hne : (j : ℕ) + 1 ≠ k := by simp at hij; omega
              simp [H_ext, hne]
    | cast i' =>
      simp only [H_ext, Matrix.of_apply, Fin.lastCases_castSucc]
      exact (isUpperHessenberg_fin_iff.mp hH) i' j (by simpa using hij)
  · rw [hQ_first, hAQ]; ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_castSucc]
    simp only [Q_ext, H_ext, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    congr 1; split_ifs <;> ring

private lemma linearResidual_eq_of_mul_firstCols {A : Matrix I I 𝕜} {k : ℕ}
    {V : Matrix I (Fin (k + 1)) 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hAV : A * V.firstCols = V * H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z) =
      V.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin z) := by
  have hlin : A.toEuclideanLin (V.firstCols.toEuclideanLin z) =
      V.toEuclideanLin (H.toEuclideanLin z) := by
    have hcomp : (A * V.firstCols).toEuclideanLin z = (V * H).toEuclideanLin z := by rw [hAV]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  rw [linearResidual_def, map_add, sub_add_eq_sub_sub, hres₀, hlin, map_sub, map_smul]

/-- **Exact rectangular Arnoldi residual identity**:
`A.linearResidual b (x₀ + Q.firstCols z) = Q (β e₀ - H z)`. -/
theorem IsRectArnoldi.linearResidual_eq {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin (k + 1)) 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : A.IsRectArnoldi Q H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • Q.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    A.linearResidual b (x₀ + Q.firstCols.toEuclideanLin z) =
      Q.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin z) :=
  linearResidual_eq_of_mul_firstCols h.2.2 hres₀ z

/-- **Exact GMRES Hessenberg residual norm identity**:
`‖A.linearResidual b (x₀ + Q.firstCols z)‖ = ‖β e₀ - H z‖`. -/
theorem IsRectArnoldi.norm_linearResidual_eq {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin (k + 1)) 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : A.IsRectArnoldi Q H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • Q.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    ‖A.linearResidual b (x₀ + Q.firstCols.toEuclideanLin z)‖ =
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin z‖ := by
  rw [h.linearResidual_eq hres₀ z, h.1.norm_toEuclideanLin]

/-- **GMRES Hessenberg least-squares equivalence**: minimizing `‖A.linearResidual b (x₀ + Q_k z)‖`
over `z` is equivalent to `H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) z`. -/
theorem IsRectArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol
    {A : Matrix I I 𝕜} {k : ℕ} {Q : Matrix I (Fin (k + 1)) 𝕜}
    {H : Matrix (Fin (k + 1)) (Fin k) 𝕜} (h : A.IsRectArnoldi Q H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • Q.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    (∀ y : EuclideanSpace 𝕜 (Fin k),
      ‖A.linearResidual b (x₀ + Q.firstCols.toEuclideanLin z)‖ ≤
        ‖A.linearResidual b (x₀ + Q.firstCols.toEuclideanLin y)‖) ↔
      H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) z := by
  simp only [h.norm_linearResidual_eq hres₀, isLeastSquaresSol_iff, norm_sub_rev]

/-! ### 5. QMR pseudonorm, quasi-minimal residual reduction, and Petrov–Galerkin orthogonality -/

section QMRPseudoNorm
variable {J : Type*} [Fintype J]

/-- The QMR `Wᴴ`-pseudonorm `‖Wᴴ r‖₂` induced by `W : Matrix I J 𝕜`. -/
noncomputable def qmrPseudoNorm (W : Matrix I J 𝕜) (r : EuclideanSpace 𝕜 I) : ℝ :=
  ‖Wᴴ.toEuclideanLin r‖

/-- Definitional expansion of `Matrix.qmrPseudoNorm`. -/
theorem qmrPseudoNorm_def (W : Matrix I J 𝕜) (r : EuclideanSpace 𝕜 I) :
    qmrPseudoNorm W r = ‖Wᴴ.toEuclideanLin r‖ := by rfl

@[simp, grind =] theorem qmrPseudoNorm_zero (W : Matrix I J 𝕜) : qmrPseudoNorm W 0 = 0 := by
  simp [qmrPseudoNorm]

@[simp, grind =] theorem qmrPseudoNorm_zero_matrix (r : EuclideanSpace 𝕜 I) :
    qmrPseudoNorm (0 : Matrix I J 𝕜) r = 0 := by simp [qmrPseudoNorm]

@[simp, grind =] theorem qmrPseudoNorm_neg (W : Matrix I J 𝕜) (r : EuclideanSpace 𝕜 I) :
    qmrPseudoNorm W (-r) = qmrPseudoNorm W r := by simp [qmrPseudoNorm]

/-- The QMR pseudonorm is unconditionally nonnegative. -/
theorem qmrPseudoNorm_nonneg (W : Matrix I J 𝕜) (r : EuclideanSpace 𝕜 I) :
    0 ≤ qmrPseudoNorm W r := norm_nonneg _

@[simp, grind =] theorem qmrPseudoNorm_smul (W : Matrix I J 𝕜) (c : 𝕜) (r : EuclideanSpace 𝕜 I) :
    qmrPseudoNorm W (c • r) = ‖c‖ * qmrPseudoNorm W r := by simp [qmrPseudoNorm, norm_smul]

/-- Triangle inequality for `Matrix.qmrPseudoNorm`. -/
theorem qmrPseudoNorm_add_le (W : Matrix I J 𝕜) (r₁ r₂ : EuclideanSpace 𝕜 I) :
    qmrPseudoNorm W (r₁ + r₂) ≤ qmrPseudoNorm W r₁ + qmrPseudoNorm W r₂ := by
  rw [qmrPseudoNorm_def, map_add]; exact norm_add_le _ _

/-- On the range of a biorthogonal partner `V` (`Wᴴ * V = 1`), `qmrPseudoNorm W (V y) = ‖y‖`. -/
theorem IsBiorthogonalPair.qmrPseudoNorm_toEuclideanLin [DecidableEq J] {V W : Matrix I J 𝕜}
    (hVW : IsBiorthogonalPair V W) (y : EuclideanSpace 𝕜 J) :
    qmrPseudoNorm W (V.toEuclideanLin y) = ‖y‖ := by
  rw [qmrPseudoNorm_def, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    isBiorthogonalPair_iff.mp hVW, toLpLin_one, LinearMap.id_apply]
end QMRPseudoNorm

/-- **Exact bi-Lanczos residual factorization**:
`A.linearResidual b (x₀ + V.firstCols z) = V (β e₀ - T z)`. -/
theorem IsBiLanczosDecomp.linearResidual_eq {A : Matrix I I 𝕜} {k : ℕ}
    {V W : Matrix I (Fin (k + 1)) 𝕜} {T : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : A.IsBiLanczosDecomp V W T) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z) =
      V.toEuclideanLin (β • EuclideanSpace.single 0 1 - T.toEuclideanLin z) :=
  linearResidual_eq_of_mul_firstCols h.2.2 hres₀ z

/-- **Exact QMR pseudonorm reduction**:
`qmrPseudoNorm W (A.linearResidual b (x₀ + V.firstCols z)) = ‖β e₀ - T z‖`. -/
theorem IsBiLanczosDecomp.qmrPseudoNorm_linearResidual_eq {A : Matrix I I 𝕜} {k : ℕ}
    {V W : Matrix I (Fin (k + 1)) 𝕜} {T : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : A.IsBiLanczosDecomp V W T) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    qmrPseudoNorm W (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z)) =
      ‖β • EuclideanSpace.single 0 1 - T.toEuclideanLin z‖ := by
  rw [h.linearResidual_eq hres₀ z, h.1.qmrPseudoNorm_toEuclideanLin]

/-- **QMR tridiagonal least-squares equivalence**: minimizing `qmrPseudoNorm W` of the residual
over `z` is equivalent to `T.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) z`. -/
theorem IsBiLanczosDecomp.forall_qmrPseudoNorm_linearResidual_le_iff_isLeastSquaresSol
    {A : Matrix I I 𝕜} {k : ℕ} {V W : Matrix I (Fin (k + 1)) 𝕜}
    {T : Matrix (Fin (k + 1)) (Fin k) 𝕜} (h : A.IsBiLanczosDecomp V W T)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    (∀ y : EuclideanSpace 𝕜 (Fin k),
      qmrPseudoNorm W (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z)) ≤
        qmrPseudoNorm W (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin y))) ↔
      T.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) z := by
  simp only [h.qmrPseudoNorm_linearResidual_eq hres₀, isLeastSquaresSol_iff, norm_sub_rev]

/-- **Petrov–Galerkin equivalence for BiCG / BiCGSTAB**: for `[NeZero k]`,
`W.firstColsᴴ (A.linearResidual b (x₀ + V.firstCols z)) = 0` iff `T.topSquare z = β • e₀`. -/
theorem IsBiLanczosDecomp.conjTranspose_firstCols_toEuclideanLin_linearResidual_eq_zero_iff
    {A : Matrix I I 𝕜} {k : ℕ} [NeZero k] {V W : Matrix I (Fin (k + 1)) 𝕜}
    {T : Matrix (Fin (k + 1)) (Fin k) 𝕜} (h : A.IsBiLanczosDecomp V W T)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (z : EuclideanSpace 𝕜 (Fin k)) :
    W.firstColsᴴ.toEuclideanLin (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z)) = 0 ↔
      T.topSquare.toEuclideanLin z = β • EuclideanSpace.single 0 1 := by
  have hWVe0 : (W.firstColsᴴ * V).toEuclideanLin (EuclideanSpace.single (0 : Fin (k + 1)) 1) =
      EuclideanSpace.single (0 : Fin k) 1 := by
    apply WithLp.ofLp_injective 2; ext i
    have h0 : (0 : Fin (k + 1)) = (0 : Fin k).castSucc := by ext; simp
    have h1 := congr_fun (congr_fun (isBiorthogonalPair_iff.mp h.1) i.castSucc) (0 : Fin k).castSucc
    have hmul : (W.firstColsᴴ * V) i (0 : Fin (k + 1)) = (Wᴴ * V) i.castSucc (0 : Fin k).castSucc :=
      by rw [h0]; simp [Matrix.mul_apply]
    simp only [toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hmul, h1, Matrix.one_apply, Fin.castSucc_inj]
  have hmul : (W.firstColsᴴ * V).toEuclideanLin (T.toEuclideanLin z) =
      T.topSquare.toEuclideanLin z := by
    rw [← conjTranspose_firstCols_mul_eq_topSquare h.1 T]; simp [toEuclideanLin, toLpLin_mul_same]
  have hproj : W.firstColsᴴ.toEuclideanLin
      (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z)) =
      β • EuclideanSpace.single (0 : Fin k) 1 - T.topSquare.toEuclideanLin z := by
    rw [h.linearResidual_eq hres₀ z, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      map_sub, map_smul, ← toEuclideanLin, hWVe0, hmul]
  rw [hproj, sub_eq_zero, eq_comm]

/-- **Petrov–Galerkin orthogonality (BiCG / BiCGSTAB)**: if `T.topSquare z = β • e₀`, then
`W.firstColsᴴ (A.linearResidual b (x₀ + V.firstCols z)) = 0`. -/
theorem IsBiLanczosDecomp.conjTranspose_firstCols_toEuclideanLin_linearResidual_eq_zero
    {A : Matrix I I 𝕜} {k : ℕ} [NeZero k] {V W : Matrix I (Fin (k + 1)) 𝕜}
    {T : Matrix (Fin (k + 1)) (Fin k) 𝕜} (h : A.IsBiLanczosDecomp V W T)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {z : EuclideanSpace 𝕜 (Fin k)}
    (hz : T.topSquare.toEuclideanLin z = β • EuclideanSpace.single 0 1) :
    W.firstColsᴴ.toEuclideanLin (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin z)) = 0 :=
  (h.conjTranspose_firstCols_toEuclideanLin_linearResidual_eq_zero_iff hres₀ z).mpr hz
end EuclideanKrylov

/-! ### 6. 1D steepest-descent stabilization (BiCGSTAB local minimization) -/

section BiCGSTABStabilization
variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]

/-- Orthogonality of the 1D steepest-descent residual `s - ω⋆ • t` to `t` when `t ≠ 0`. -/
theorem inner_sub_bicgstab_smul_eq_zero (s : EuclideanSpace 𝕜 I) {t : EuclideanSpace 𝕜 I}
    (ht : t ≠ 0) : ⟪t, s - (⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)) • t⟫_𝕜 = 0 := by
  have ht2 : ((‖t‖ ^ 2 : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    div_mul_cancel₀ _ ht2, sub_self]

/-- **Exact Pythagorean excess identity for 1D BiCGSTAB stabilization**: when `t ≠ 0`, setting
`ω⋆ = ⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)`,
`‖s - ω • t‖ ^ 2 = ‖s - ω⋆ • t‖ ^ 2 + ‖ω - ω⋆‖ ^ 2 * ‖t‖ ^ 2`. -/
theorem norm_sub_smul_sq_eq_bicgstab (s : EuclideanSpace 𝕜 I) {t : EuclideanSpace 𝕜 I}
    (ht : t ≠ 0) (ω : 𝕜) :
    let ω₀ : 𝕜 := ⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)
    ‖s - ω • t‖ ^ 2 = ‖s - ω₀ • t‖ ^ 2 + ‖ω - ω₀‖ ^ 2 * ‖t‖ ^ 2 := by
  intro ω₀
  have hdecomp : s - ω • t = (s - ω₀ • t) + (ω₀ - ω) • t := by rw [sub_smul]; abel
  have horth : ⟪s - ω₀ • t, (ω₀ - ω) • t⟫_𝕜 = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, inner_sub_bicgstab_smul_eq_zero s ht, map_zero,
      mul_zero]
  rw [hdecomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    ← sq, ← sq, norm_smul, norm_sub_rev ω₀ ω, mul_pow]

/-- **1D steepest-descent minimization (BiCGSTAB)**: when `t ≠ 0`,
`ω⋆ = ⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)` minimizes `‖s - ω • t‖` over all `ω : 𝕜`. -/
theorem norm_sub_bicgstab_smul_le (s : EuclideanSpace 𝕜 I) {t : EuclideanSpace 𝕜 I}
    (ht : t ≠ 0) (ω : 𝕜) :
    ‖s - (⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)) • t‖ ≤ ‖s - ω • t‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_smul_sq_eq_bicgstab s ht ω]; exact le_add_of_nonneg_right (by positivity)

/-- `IsLeast` formulation of 1D BiCGSTAB steepest-descent minimization. -/
theorem isLeast_norm_sub_smul_bicgstab (s : EuclideanSpace 𝕜 I) {t : EuclideanSpace 𝕜 I}
    (ht : t ≠ 0) :
    IsLeast (Set.range fun ω : 𝕜 ↦ ‖s - ω • t‖) ‖s - (⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)) • t‖ :=
  ⟨⟨⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜), rfl⟩,
    by rintro _ ⟨ω, rfl⟩; exact norm_sub_bicgstab_smul_le s ht ω⟩

/-- Uniqueness of the 1D BiCGSTAB steepest-descent minimizer when `t ≠ 0`. -/
theorem norm_sub_smul_eq_bicgstab_iff (s : EuclideanSpace 𝕜 I) {t : EuclideanSpace 𝕜 I}
    (ht : t ≠ 0) (ω : 𝕜) :
    ‖s - ω • t‖ = ‖s - (⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)) • t‖ ↔
      ω = ⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := norm_sub_smul_sq_eq_bicgstab s ht ω; dsimp only at hsq; rw [heq] at hsq
  have hmul0 : ‖ω - ⟪t, s⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)‖ ^ 2 * ‖t‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)))))
end BiCGSTABStabilization
end Matrix
