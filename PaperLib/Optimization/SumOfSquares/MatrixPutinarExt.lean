module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation

/-!
# Matrix Sum-of-Squares Polynomials and Matrix Moment–SOS Convergence

This module develops real multivariate matrix sum-of-squares (SOS) polynomials, matrix quadratic
modules, polynomial matrix inequality (PMI) localizing matrices, the matrix Putinar / Scherer–Hol
Positivstellensatz, and convergence of the Henrion–Lasserre matrix moment–SOS hierarchy under the
Archimedean compactness condition.

## Main declarations

- `Optimization.SumOfSquares.IsMatrixSOS`, `Optimization.SumOfSquares.matrixFrobInner`,
  `Optimization.SumOfSquares.matrixLocalizingMatrix`,
  `Optimization.SumOfSquares.posSemidef_matrixLocalizingMatrix_iff`.
- `Optimization.SumOfSquares.matrixQuadraticModule`,
  `Optimization.SumOfSquares.IsMatrixArchimedean`,
  `Optimization.SumOfSquares.IsMatrixArchimedean.isArchimedeanQuadraticModule`,
  `Optimization.SumOfSquares.mem_matrixQuadraticModule_of_forall_pos_of_isMatrixArchimedean`.
- `Optimization.SumOfSquares.matrixHalfDegree`,
  `Optimization.SumOfSquares.IsMatrixMomentFeasible`,
  `Optimization.SumOfSquares.matrixLasserreVal`,
  `Optimization.SumOfSquares.matrixLasserreVal_mono`,
  `Optimization.SumOfSquares.matrixLasserreVal_le_matrixOptVal`,
  `Optimization.SumOfSquares.tendsto_matrixLasserreVal`.
- Non-vacuity and sharpness witnesses:
  `Optimization.SumOfSquares.isMatrixSOS_diag_fin_two`,
  `Optimization.SumOfSquares.not_isMatrixSOS_diag_neg_one_fin_two`.

## References

* Marek Tyburec, Michal Kočvara, Marouan Handa, Jan Zeman, *Global weight optimization of frame
  structures under free-vibration eigenvalue constraints*, arXiv:2405.08894 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MvPolynomial Set Filter Topology
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Matrix Sum-of-Squares Polynomials and Frobenius Pairing -/

section MatrixSOS

variable {σ m : Type*}

/-- The Frobenius inner product `∑ i, ∑ j, A i j * B i j` of two polynomial matrices over
`MvPolynomial σ ℝ`. -/
@[expose] noncomputable def matrixFrobInner [Fintype m]
    (A B : Matrix m m (MvPolynomial σ ℝ)) : MvPolynomial σ ℝ :=
  ∑ i : m, ∑ j : m, A i j * B i j

/-- Explicit definitional formula for `Optimization.SumOfSquares.matrixFrobInner`. -/
theorem matrixFrobInner_def [Fintype m] (A B : Matrix m m (MvPolynomial σ ℝ)) :
    matrixFrobInner A B = ∑ i : m, ∑ j : m, A i j * B i j := rfl

@[simp, grind =] theorem matrixFrobInner_zero_left [Fintype m]
    (B : Matrix m m (MvPolynomial σ ℝ)) : matrixFrobInner 0 B = 0 := by
  simp [matrixFrobInner_def]

@[simp, grind =] theorem matrixFrobInner_zero_right [Fintype m]
    (A : Matrix m m (MvPolynomial σ ℝ)) : matrixFrobInner A 0 = 0 := by
  simp [matrixFrobInner_def]

/-- `Optimization.SumOfSquares.matrixFrobInner` is additive in its left matrix argument. -/
theorem matrixFrobInner_add_left [Fintype m] (A₁ A₂ B : Matrix m m (MvPolynomial σ ℝ)) :
    matrixFrobInner (A₁ + A₂) B = matrixFrobInner A₁ B + matrixFrobInner A₂ B := by
  simp [matrixFrobInner_def, add_mul, Finset.sum_add_distrib]

/-- `Optimization.SumOfSquares.matrixFrobInner` pulls out scalar-polynomial multiplication in its
left matrix argument. -/
theorem matrixFrobInner_smul_left [Fintype m] (c : MvPolynomial σ ℝ)
    (A B : Matrix m m (MvPolynomial σ ℝ)) :
    matrixFrobInner (c • A) B = c * matrixFrobInner A B := by
  simp only [matrixFrobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluating `Optimization.SumOfSquares.matrixFrobInner A B` at `x : σ → ℝ` equals the entrywise
Frobenius inner product of the evaluated real matrices. -/
theorem eval_matrixFrobInner [Fintype m] (x : σ → ℝ)
    (A B : Matrix m m (MvPolynomial σ ℝ)) :
    eval x (matrixFrobInner A B) =
      ∑ i : m, ∑ j : m, eval x (A i j) * eval x (B i j) := by
  simp [matrixFrobInner_def]

/-- `Optimization.SumOfSquares.matrixFrobInner` distributes over finite sums on the left. -/
theorem matrixFrobInner_sum_left {ι : Type*} [Fintype m] (s : Finset ι)
    (A : ι → Matrix m m (MvPolynomial σ ℝ)) (B : Matrix m m (MvPolynomial σ ℝ)) :
    matrixFrobInner (∑ r ∈ s, A r) B = ∑ r ∈ s, matrixFrobInner (A r) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, matrixFrobInner_add_left, ih, Finset.sum_insert ha]

/-- Frobenius pairing with a rank-one outer product `q qᵀ` equals the quadratic form `qᵀ G q`. -/
theorem matrixFrobInner_vecMulVec_left [Fintype m] (q : m → MvPolynomial σ ℝ)
    (G : Matrix m m (MvPolynomial σ ℝ)) :
    matrixFrobInner (Matrix.vecMulVec q q) G = dotProduct q (G.mulVec q) := by
  simp only [matrixFrobInner_def, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A polynomial matrix `S : Matrix m m (MvPolynomial σ ℝ)` is a *bounded-degree matrix sum of
squares* of half-degree at most `d` if `S = ∑ r, vecMulVec (q r) (q r)` for finitely many vector
polynomials `q r : m → MvPolynomial σ ℝ` whose entries each have `totalDegree ≤ d`. -/
@[expose] def IsMatrixSOS (d : ℕ) (S : Matrix m m (MvPolynomial σ ℝ)) : Prop :=
  ∃ (k : ℕ) (q : Fin k → m → MvPolynomial σ ℝ),
    (∀ r i, (q r i).totalDegree ≤ d) ∧ S = ∑ r, Matrix.vecMulVec (q r) (q r)

/-- Explicit definitional formula for `Optimization.SumOfSquares.IsMatrixSOS`. -/
theorem isMatrixSOS_def (d : ℕ) (S : Matrix m m (MvPolynomial σ ℝ)) :
    IsMatrixSOS d S =
      (∃ (k : ℕ) (q : Fin k → m → MvPolynomial σ ℝ),
        (∀ r i, (q r i).totalDegree ≤ d) ∧ S = ∑ r, Matrix.vecMulVec (q r) (q r)) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsMatrixSOS`. -/
@[simp, grind =] theorem isMatrixSOS_iff {d : ℕ} {S : Matrix m m (MvPolynomial σ ℝ)} :
    IsMatrixSOS d S ↔
      ∃ (k : ℕ) (q : Fin k → m → MvPolynomial σ ℝ),
        (∀ r i, (q r i).totalDegree ≤ d) ∧ S = ∑ r, Matrix.vecMulVec (q r) (q r) := Iff.rfl

/-- The zero polynomial matrix satisfies `IsMatrixSOS d` for every half-degree `d`. -/
theorem isMatrixSOS_zero (d : ℕ) : IsMatrixSOS d (0 : Matrix m m (MvPolynomial σ ℝ)) :=
  ⟨0, Fin.elim0, fun r ↦ r.elim0, by simp⟩

/-- Every rank-one outer product `q qᵀ` of entries of degree at most `d` satisfies
`IsMatrixSOS d`. -/
theorem isMatrixSOS_vecMulVec {d : ℕ} {q : m → MvPolynomial σ ℝ}
    (hq : ∀ i, (q i).totalDegree ≤ d) : IsMatrixSOS d (Matrix.vecMulVec q q) :=
  ⟨1, fun _ ↦ q, fun _ ↦ hq, by simp⟩

/-- Bounded-degree matrix sums of squares are closed under matrix addition. -/
theorem IsMatrixSOS.add {d : ℕ} {S₁ S₂ : Matrix m m (MvPolynomial σ ℝ)}
    (h₁ : IsMatrixSOS d S₁) (h₂ : IsMatrixSOS d S₂) : IsMatrixSOS d (S₁ + S₂) := by
  obtain ⟨k₁, q₁, hd₁, rfl⟩ := h₁
  obtain ⟨k₂, q₂, hd₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, Fin.addCases q₁ q₂, fun r ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · simpa only [Fin.addCases_left] using hd₁ i
    · simpa only [Fin.addCases_right] using hd₂ i
  · rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Bounded-degree matrix sums of squares are closed under nonnegative scalar scaling. -/
theorem IsMatrixSOS.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {S : Matrix m m (MvPolynomial σ ℝ)} (hS : IsMatrixSOS d S) :
    IsMatrixSOS d ((C c : MvPolynomial σ ℝ) • S) := by
  obtain ⟨k, q, hd, rfl⟩ := hS
  refine ⟨k, fun r i ↦ C (Real.sqrt c) * q r i, fun r i ↦ ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans
      (by rw [totalDegree_C (Real.sqrt c), zero_add]; exact hd r i)
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr (M := MvPolynomial σ ℝ) rfl fun r _ ↦ ?_
    calc (C c : MvPolynomial σ ℝ) * (q r i * q r j)
        = (C (Real.sqrt c) : MvPolynomial σ ℝ) ^ 2 * (q r i * q r j) := by
          rw [← map_pow, Real.sq_sqrt hc]
      _ = (C (Real.sqrt c) * q r i) * (C (Real.sqrt c) * q r j) := by ring

/-- Monotonicity of `IsMatrixSOS` with respect to the half-degree bound `d`. -/
theorem IsMatrixSOS.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {S : Matrix m m (MvPolynomial σ ℝ)} (hS : IsMatrixSOS d₁ S) : IsMatrixSOS d₂ S := by
  obtain ⟨k, q, hq, rfl⟩ := hS
  exact ⟨k, q, fun r i ↦ (hq r i).trans hd, rfl⟩

/-- Every matrix SOS polynomial is symmetric. -/
theorem IsMatrixSOS.isSymm {d : ℕ} {S : Matrix m m (MvPolynomial σ ℝ)}
    (hS : IsMatrixSOS d S) : S.IsSymm := by
  obtain ⟨k, q, -, rfl⟩ := hS
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm (q r j) (q r i)

/-- Evaluating a matrix SOS polynomial at any point `x : σ → ℝ` produces a positive semidefinite
real matrix. -/
theorem IsMatrixSOS.eval_posSemidef [Finite m] {d : ℕ}
    {S : Matrix m m (MvPolynomial σ ℝ)} (hS : IsMatrixSOS d S) (x : σ → ℝ) :
    (S.map (eval x)).PosSemidef := by
  obtain ⟨k, q, -, rfl⟩ := hS
  have hsum : (∑ r : Fin k, Matrix.vecMulVec (q r) (q r)).map (eval x) =
      ∑ r : Fin k, Matrix.vecMulVec (fun i ↦ eval x (q r i)) (fun i ↦ eval x (q r i)) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hsum]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Matrix m m ℝ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_psd :
        (Matrix.vecMulVec (fun i ↦ eval x (q a i)) (fun i ↦ eval x (q a i))).PosSemidef := by
      simpa only [star_trivial] using
        Matrix.posSemidef_vecMulVec_self_star (fun i ↦ eval x (q a i))
    exact ha_psd.add ih

/-- Coefficient-matrix characterization of `IsMatrixSOS d S`: `S` is matrix SOS of half-degree `d`
iff it is a finite sum of `H r * vecMulVec b_d b_d * (H r)ᵀ` for real matrices `H r`. -/
theorem isMatrixSOS_iff_exists_coeffMatrix [Fintype σ] {d : ℕ}
    {S : Matrix m m (MvPolynomial σ ℝ)} :
    IsMatrixSOS d S ↔
      ∃ (k : ℕ) (H : Fin k → Matrix m (BoundedDegreeIndex σ d) ℝ),
        S = ∑ r, Matrix.vecMulVec
          (fun i ↦ ∑ α : BoundedDegreeIndex σ d, C (H r i α) * monomial α.val 1)
          (fun i ↦ ∑ α : BoundedDegreeIndex σ d, C (H r i α) * monomial α.val 1) := by
  classical
  refine ⟨fun ⟨k, q, hq, hS⟩ ↦ ⟨k, fun r i α ↦ (q r i).coeff α.val, ?_⟩,
    fun ⟨k, H, hS⟩ ↦ ⟨k, fun r i ↦ ∑ α : BoundedDegreeIndex σ d, C (H r i α) * monomial α.val 1,
      fun r i ↦ ?_, hS⟩⟩
  · subst hS
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq : ∀ i, q r i =
        ∑ α : BoundedDegreeIndex σ d, C ((q r i).coeff α.val) * monomial α.val 1 := fun i ↦ by
      have hsub : (q r i).support ⊆ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map
          ⟨Subtype.val, Subtype.val_injective⟩ := fun s hs ↦
        Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans (hq r i)⟩,
          Finset.mem_univ _, rfl⟩
      calc q r i = ∑ s ∈ (q r i).support, monomial s ((q r i).coeff s) := (q r i).as_sum
        _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map
              ⟨Subtype.val, Subtype.val_injective⟩, monomial s ((q r i).coeff s) :=
            Finset.sum_subset hsub fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]
        _ = ∑ α : BoundedDegreeIndex σ d, C ((q r i).coeff α.val) * monomial α.val 1 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun α _ ↦ by simp [C_mul_monomial]
    exact congrArg₂ Matrix.vecMulVec (funext heq) (funext heq)
  · refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun α _ ↦ ?_)
    exact (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_monomial_le α.val 1).trans α.property

/-- If `G` evaluates to a positive semidefinite matrix at `x` and `S` is matrix SOS, then
`eval x (matrixFrobInner S G) ≥ 0`. -/
theorem IsMatrixSOS.matrixFrobInner_eval_nonneg [Fintype m] {d : ℕ}
    {S G : Matrix m m (MvPolynomial σ ℝ)} (hS : IsMatrixSOS d S)
    {x : σ → ℝ} (hG : (G.map (eval x)).PosSemidef) :
    0 ≤ eval x (matrixFrobInner S G) := by
  obtain ⟨k, q, -, rfl⟩ := hS
  rw [matrixFrobInner_sum_left]
  simp_rw [matrixFrobInner_vecMulVec_left]
  rw [map_sum]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hquad : eval x (dotProduct (q r) (G.mulVec (q r))) =
      dotProduct (fun i ↦ eval x (q r i))
        ((G.map (eval x)).mulVec (fun i ↦ eval x (q r i))) := by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum, Matrix.map_apply]
  rw [hquad]
  simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg (fun i ↦ eval x (q r i))

end MatrixSOS

/-! ### Matrix Localizing Matrices and Trace–Frobenius Duality -/

section MatrixLocalizing

variable {σ m : Type*}

/-- Half-degree ceiling of a polynomial matrix `G : Matrix m m (MvPolynomial σ ℝ)`, defined as
the supremum of `polyHalfDegree (G i j)` over all entries `(i, j)`. -/
@[expose] noncomputable def matrixHalfDegree [Fintype m]
    (G : Matrix m m (MvPolynomial σ ℝ)) : ℕ :=
  Finset.sup Finset.univ fun p : m × m ↦ polyHalfDegree (G p.1 p.2)

/-- Explicit definitional formula for `Optimization.SumOfSquares.matrixHalfDegree`. -/
theorem matrixHalfDegree_def [Fintype m] (G : Matrix m m (MvPolynomial σ ℝ)) :
    matrixHalfDegree G =
      Finset.sup Finset.univ fun p : m × m ↦ polyHalfDegree (G p.1 p.2) := rfl

/-- Each entry's half-degree ceiling is bounded by `matrixHalfDegree G`. -/
theorem polyHalfDegree_le_matrixHalfDegree [Fintype m]
    (G : Matrix m m (MvPolynomial σ ℝ)) (i j : m) :
    polyHalfDegree (G i j) ≤ matrixHalfDegree G :=
  Finset.le_sup (f := fun p : m × m ↦ polyHalfDegree (G p.1 p.2)) (Finset.mem_univ (i, j))

/-- Each entry of `G` has total degree at most `2 * matrixHalfDegree G`. -/
theorem totalDegree_entry_le_two_mul_matrixHalfDegree [Fintype m]
    (G : Matrix m m (MvPolynomial σ ℝ)) (i j : m) :
    (G i j).totalDegree ≤ 2 * matrixHalfDegree G :=
  (totalDegree_le_two_mul_polyHalfDegree (G i j)).trans
    (Nat.mul_le_mul_left 2 (polyHalfDegree_le_matrixHalfDegree G i j))

/-- The order-`d` matrix localizing matrix `L (b_d ⊗ b_d^T ⊗ G)` indexed by
`BoundedDegreeIndex σ d × m`. -/
@[expose] noncomputable def matrixLocalizingMatrix (d : ℕ) (G : Matrix m m (MvPolynomial σ ℝ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix (BoundedDegreeIndex σ d × m) (BoundedDegreeIndex σ d × m) ℝ :=
  Matrix.of fun p q ↦ L (G p.2 q.2 * monomial (p.1.val + q.1.val) 1)

/-- Explicit definitional formula for `Optimization.SumOfSquares.matrixLocalizingMatrix`. -/
theorem matrixLocalizingMatrix_def (d : ℕ) (G : Matrix m m (MvPolynomial σ ℝ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    matrixLocalizingMatrix d G L =
      Matrix.of fun p q ↦ L (G p.2 q.2 * monomial (p.1.val + q.1.val) 1) := rfl

@[simp, grind =] lemma matrixLocalizingMatrix_apply (d : ℕ)
    (G : Matrix m m (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p q : BoundedDegreeIndex σ d × m) :
    matrixLocalizingMatrix d G L p q = L (G p.2 q.2 * monomial (p.1.val + q.1.val) 1) := rfl

/-- The matrix localizing matrix of a symmetric polynomial matrix `G` is symmetric. -/
theorem matrixLocalizingMatrix_isSymm (d : ℕ) {G : Matrix m m (MvPolynomial σ ℝ)}
    (hG : G.IsSymm) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (matrixLocalizingMatrix d G L).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, matrixLocalizingMatrix_apply, add_comm q.1.val p.1.val]
  have hij : G q.2 p.2 = G p.2 q.2 := congrFun (congrFun hG p.2) q.2
  rw [hij]

/-- The matrix localizing matrix of a symmetric polynomial matrix `G` is Hermitian. -/
theorem matrixLocalizingMatrix_isHermitian (d : ℕ) {G : Matrix m m (MvPolynomial σ ℝ)}
    (hG : G.IsSymm) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (matrixLocalizingMatrix d G L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (matrixLocalizingMatrix_isSymm d hG L)

/-- Quadratic form identity pairing `matrixLocalizingMatrix d G L` with `matrixFrobInner`. -/
theorem dotProduct_matrixLocalizingMatrix_mulVec [Fintype σ] [Fintype m] (d : ℕ)
    (G : Matrix m m (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (c : BoundedDegreeIndex σ d × m → ℝ) :
    let q : m → MvPolynomial σ ℝ :=
      fun i ↦ ∑ α : BoundedDegreeIndex σ d, C (c (α, i)) * monomial α.val 1
    dotProduct c ((matrixLocalizingMatrix d G L).mulVec c) =
      L (matrixFrobInner (Matrix.vecMulVec q q) G) := by
  intro q
  rw [matrixFrobInner_vecMulVec_left]
  have hlhs : dotProduct c ((matrixLocalizingMatrix d G L).mulVec c) =
      ∑ i : m, ∑ j : m, ∑ α : BoundedDegreeIndex σ d, ∑ β : BoundedDegreeIndex σ d,
        c (α, i) * c (β, j) * L (G i j * monomial (α.val + β.val) 1) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, matrixLocalizingMatrix_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hswap : ∑ α : BoundedDegreeIndex σ d, ∑ β : BoundedDegreeIndex σ d, ∑ j : m,
          c (α, i) * (L (G i j * monomial (α.val + β.val) 1) * c (β, j)) =
        ∑ α : BoundedDegreeIndex σ d, ∑ j : m, ∑ β : BoundedDegreeIndex σ d,
          c (α, i) * c (β, j) * L (G i j * monomial (α.val + β.val) 1) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    rw [hswap, Finset.sum_comm]
  have hrhs : L (dotProduct q (G.mulVec q)) =
      ∑ i : m, ∑ j : m, ∑ α : BoundedDegreeIndex σ d, ∑ β : BoundedDegreeIndex σ d,
        c (α, i) * c (β, j) * L (G i j * monomial (α.val + β.val) 1) := by
    simp only [dotProduct, Matrix.mulVec, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [q]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hterm : C (c (α, i)) * monomial α.val (1 : ℝ) *
        (G i j * (C (c (β, j)) * monomial β.val 1)) =
        (c (α, i) * c (β, j)) • (G i j * monomial (α.val + β.val) 1) := by
      rw [smul_eq_C_mul, map_mul, show monomial (α.val + β.val) (1 : ℝ) =
        monomial α.val 1 * monomial β.val 1 by rw [monomial_mul_monomial, one_mul]]
      ring
    rw [hterm, map_smul, smul_eq_mul]
  exact hlhs.trans hrhs.symm

/-- **Matrix Localizing-Matrix PSD Duality**: for symmetric `G : Matrix m m (MvPolynomial σ ℝ)`
over finitely many variables (`[Finite σ]`, `[Fintype m]`), `matrixLocalizingMatrix d G L` is
positive semidefinite if and only if `0 ≤ L (matrixFrobInner S G)` for every bounded-degree matrix
sum of squares `S` of half-degree at most `d`. -/
theorem posSemidef_matrixLocalizingMatrix_iff [Finite σ] [Fintype m] {d : ℕ}
    {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (matrixLocalizingMatrix d G L).PosSemidef ↔
      ∀ S : Matrix m m (MvPolynomial σ ℝ), IsMatrixSOS d S → 0 ≤ L (matrixFrobInner S G) := by
  cases nonempty_fintype σ
  classical
  refine ⟨fun hM S hS ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨k, H, rfl⟩ := isMatrixSOS_iff_exists_coeffMatrix.mp hS
    rw [matrixFrobInner_sum_left, map_sum]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    let c : BoundedDegreeIndex σ d × m → ℝ := fun p ↦ H r p.2 p.1
    rw [← dotProduct_matrixLocalizingMatrix_mulVec d G L c]
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg c
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (matrixLocalizingMatrix_isHermitian d hG L) fun c ↦ ?_
    rw [star_trivial, dotProduct_matrixLocalizingMatrix_mulVec]
    refine hL _ (isMatrixSOS_vecMulVec fun i ↦ ?_)
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun α _ ↦ ?_)
    exact (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_monomial_le α.val 1).trans α.property

end MatrixLocalizing

/-! ### Matrix Quadratic Modules and Matrix Putinar Positivstellensatz -/

section MatrixPutinar

variable {σ m : Type*}

/-- The scalar quadratic module generated by all quadratic forms `qᵀ G q` of a polynomial matrix
`G : Matrix m m (MvPolynomial σ ℝ)`. -/
@[expose] noncomputable def matrixQuadraticModule [Fintype m]
    (G : Matrix m m (MvPolynomial σ ℝ)) : AddSubmonoid (MvPolynomial σ ℝ) :=
  AddSubmonoid.quadraticModuleClosure
    {f : MvPolynomial σ ℝ | ∃ q : m → MvPolynomial σ ℝ, f = dotProduct q (G.mulVec q)}

/-- Explicit definitional formula for `Optimization.SumOfSquares.matrixQuadraticModule`. -/
theorem matrixQuadraticModule_def [Fintype m] (G : Matrix m m (MvPolynomial σ ℝ)) :
    matrixQuadraticModule G = AddSubmonoid.quadraticModuleClosure
      {f : MvPolynomial σ ℝ | ∃ q : m → MvPolynomial σ ℝ, f = dotProduct q (G.mulVec q)} := rfl

/-- The Frobenius pairing of a bounded-degree matrix SOS polynomial `S` with `G` belongs to
`matrixQuadraticModule G`. -/
theorem matrixFrobInner_mem_matrixQuadraticModule [Fintype m] {d : ℕ}
    {S G : Matrix m m (MvPolynomial σ ℝ)} (hS : IsMatrixSOS d S) :
    matrixFrobInner S G ∈ matrixQuadraticModule G := by
  obtain ⟨k, q, -, rfl⟩ := hS
  rw [matrixFrobInner_sum_left]
  refine sum_mem fun r _ ↦ ?_
  rw [matrixFrobInner_vecMulVec_left]
  exact AddSubmonoid.subset_quadraticModuleClosure _ ⟨q r, rfl⟩

/-- Decomposition of elements of `matrixQuadraticModule G` into a bounded-degree scalar SOS part
and a bounded-degree matrix SOS pairing with `G`. -/
theorem mem_matrixQuadraticModule_iff [Fintype m] {G : Matrix m m (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} :
    p ∈ matrixQuadraticModule G ↔
      ∃ (d : ℕ) (p₀ : MvPolynomial σ ℝ) (S : Matrix m m (MvPolynomial σ ℝ)),
        IsBoundedDegreeSOS d p₀ ∧ IsMatrixSOS d S ∧ p = p₀ + matrixFrobInner S G := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rw [matrixQuadraticModule_def, AddSubmonoid.quadraticModuleClosure_def] at hp
    induction hp using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨a, _, ⟨q, rfl⟩, rfl⟩
      · refine ⟨a.totalDegree, a ^ 2, 0, isBoundedDegreeSOS_sq le_rfl, isMatrixSOS_zero _, ?_⟩
        rw [matrixFrobInner_zero_left, add_zero]
      · let q' : m → MvPolynomial σ ℝ := fun i ↦ a * q i
        have hmul : a ^ 2 * dotProduct q (G.mulVec q) = dotProduct q' (G.mulVec q') := by
          simp only [q', dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        let d : ℕ := Finset.sup Finset.univ (fun i : m ↦ (q' i).totalDegree)
        refine ⟨d, 0, Matrix.vecMulVec q' q', isBoundedDegreeSOS_zero d,
          isMatrixSOS_vecMulVec (fun i ↦
            Finset.le_sup (f := fun i : m ↦ (q' i).totalDegree) (Finset.mem_univ i)), ?_⟩
        rw [zero_add, matrixFrobInner_vecMulVec_left, hmul]
    | zero => exact ⟨0, 0, 0, isBoundedDegreeSOS_zero 0, isMatrixSOS_zero 0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨d₁, p₁, S₁, hp₁, hS₁, rfl⟩ := ih₁
      obtain ⟨d₂, p₂, S₂, hp₂, hS₂, rfl⟩ := ih₂
      refine ⟨max d₁ d₂, p₁ + p₂, S₁ + S₂,
        (hp₁.mono (le_max_left _ _)).add (hp₂.mono (le_max_right _ _)),
        (hS₁.mono (le_max_left _ _)).add (hS₂.mono (le_max_right _ _)), ?_⟩
      rw [matrixFrobInner_add_left]; ring
  · rintro ⟨d, p₀, S, hp₀, hS, rfl⟩
    have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
      {f : MvPolynomial σ ℝ | ∃ q : m → MvPolynomial σ ℝ, f = dotProduct q (G.mulVec q)}
    exact (matrixQuadraticModule G).add_mem (hM.mem_of_isSumSq hp₀.isSumSq)
      (matrixFrobInner_mem_matrixQuadraticModule hS)

/-- The basic closed locus cut out by `matrixQuadraticModule G` coincides with
`{x | (G.map (eval x)).PosSemidef}` for symmetric `G`. -/
theorem mem_basicClosedSet_matrixQuadraticModule_iff [Fintype m]
    {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm) {x : σ → ℝ} :
    x ∈ basicClosedSet (matrixQuadraticModule G : Set (MvPolynomial σ ℝ)) ↔
      (G.map (eval x)).PosSemidef := by
  refine ⟨fun hx ↦ ?_, fun hPSD p hp ↦ ?_⟩
  · have hHerm : (G.map (eval x)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      exact congrArg (eval x) (congrFun (congrFun hG i) j)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    let q : m → MvPolynomial σ ℝ := fun i ↦ C (v i)
    have hmem : dotProduct q (G.mulVec q) ∈ matrixQuadraticModule G :=
      AddSubmonoid.subset_quadraticModuleClosure _ ⟨q, rfl⟩
    have hnonneg := hx _ hmem
    have hev : eval x (dotProduct q (G.mulVec q)) =
        dotProduct v ((G.map (eval x)).mulVec v) := by
      simp only [q, dotProduct, Matrix.mulVec, map_sum, map_mul, eval_C, Finset.mul_sum,
        Matrix.map_apply]
    rwa [star_trivial, ← hev]
  · obtain ⟨d, p₀, S, hp₀, hS, rfl⟩ := mem_matrixQuadraticModule_iff.mp hp
    rw [map_add]
    exact add_nonneg (hp₀.eval_nonneg x) (hS.matrixFrobInner_eval_nonneg hPSD)

private lemma continuous_eval_mv {σ : Type*} (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact continuous_add.comp (hp.prodMk hq)
  | mul_X p s hp =>
    simp only [map_mul, eval_X]
    exact continuous_mul.comp (hp.prodMk (continuous_apply s))

private lemma preorderingClosure_singleton_le_quadraticModuleClosure (u : MvPolynomial σ ℝ) :
    (Subsemiring.preorderingClosure {u}).toAddSubmonoid ≤
      AddSubmonoid.quadraticModuleClosure {u} := by
  let M := AddSubmonoid.quadraticModuleClosure ({u} : Set (MvPolynomial σ ℝ))
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure {u}
  have hu : u ∈ M := AddSubmonoid.subset_quadraticModuleClosure {u} (Set.mem_singleton u)
  have hmul : ∀ {x y : MvPolynomial σ ℝ}, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    dsimp only [M] at hx
    rw [AddSubmonoid.quadraticModuleClosure_def] at hx
    induction hx using AddSubmonoid.closure_induction generalizing y with
    | mem z hz =>
      rcases hz with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
      · exact hM.sq_mul_mem a hy
      · rw [Set.mem_singleton_iff.mp hg]
        dsimp only [M] at hy
        rw [AddSubmonoid.quadraticModuleClosure_def] at hy
        induction hy using AddSubmonoid.closure_induction with
        | mem w hw =>
          rcases hw with ⟨b, rfl⟩ | ⟨b, h, hh, rfl⟩
          · rw [show a ^ 2 * u * b ^ 2 = (a * b) ^ 2 * u by ring]
            exact hM.sq_mul_mem (a * b) hu
          · rw [Set.mem_singleton_iff.mp hh]
            rw [show a ^ 2 * u * (b ^ 2 * u) = (a * b * u) ^ 2 by ring]
            exact hM.sq_mem (a * b * u)
        | zero => simp
        | add w₁ w₂ _ _ ih₁ ih₂ =>
          rw [mul_add]; exact M.add_mem ih₁ ih₂
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_mul]; exact M.add_mem (ih₁ hy) (ih₂ hy)
  intro p hp
  change p ∈ Subsemiring.closure _ at hp
  induction hp using Subsemiring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | hy
    · exact hM.sq_mem a
    · rw [Set.mem_singleton_iff.mp hy]
      exact hu
  | zero => exact M.zero_mem
  | one => exact hM.one_mem
  | add _ _ _ _ ih₁ ih₂ => exact M.add_mem ih₁ ih₂
  | mul _ _ _ _ ih₁ ih₂ => exact hmul ih₁ ih₂

/-- The Henrion–Lasserre Archimedean condition for a polynomial matrix `G`: there exist scalar SOS
`p₀` and matrix SOS `S` such that `{x | 0 ≤ eval x (p₀ + matrixFrobInner S G)}` is compact. -/
@[expose] def IsMatrixArchimedean [Fintype m]
    (G : Matrix m m (MvPolynomial σ ℝ)) : Prop :=
  ∃ (d : ℕ) (p₀ : MvPolynomial σ ℝ) (S : Matrix m m (MvPolynomial σ ℝ)),
    IsBoundedDegreeSOS d p₀ ∧ IsMatrixSOS d S ∧
      IsCompact {x : σ → ℝ | 0 ≤ eval x (p₀ + matrixFrobInner S G)}

/-- Explicit definitional formula for `Optimization.SumOfSquares.IsMatrixArchimedean`. -/
theorem isMatrixArchimedean_def [Fintype m] (G : Matrix m m (MvPolynomial σ ℝ)) :
    IsMatrixArchimedean G =
      (∃ (d : ℕ) (p₀ : MvPolynomial σ ℝ) (S : Matrix m m (MvPolynomial σ ℝ)),
        IsBoundedDegreeSOS d p₀ ∧ IsMatrixSOS d S ∧
          IsCompact {x : σ → ℝ | 0 ≤ eval x (p₀ + matrixFrobInner S G)}) := rfl

/-- Compactness of a single SOS-weighted superlevel set makes the scalar matrix quadratic module
`matrixQuadraticModule G` Archimedean via Wörmann's theorem on the singleton `{u}`. -/
theorem IsMatrixArchimedean.isArchimedeanQuadraticModule [Finite σ] [Fintype m]
    {G : Matrix m m (MvPolynomial σ ℝ)} (hArch : IsMatrixArchimedean G) :
    (matrixQuadraticModule G).IsArchimedeanQuadraticModule := by
  cases nonempty_fintype σ
  obtain ⟨d, p₀, S, hp₀, hS, hcomp⟩ := hArch
  let u : MvPolynomial σ ℝ := p₀ + matrixFrobInner S G
  have hu_mem : u ∈ matrixQuadraticModule G :=
    (matrixQuadraticModule G).add_mem
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).mem_of_isSumSq hp₀.isSumSq)
      (matrixFrobInner_mem_matrixQuadraticModule hS)
  have hB_comp : IsCompact (basicClosedSet {u}) := by
    rwa [basicClosedSet_def, show {x : σ → ℝ | ∀ f ∈ ({u} : Set (MvPolynomial σ ℝ)), 0 ≤ eval x f} =
      {x : σ → ℝ | 0 ≤ eval x u} by ext x; simp]
  let sqSum : MvPolynomial σ ℝ := ∑ i : σ, X i ^ 2
  obtain ⟨B, hB⟩ := (hB_comp.image (continuous_eval_mv sqSum)).bddAbove
  let N : ℕ := ⌈max B 0⌉₊ + 1
  have hN_pos : ∀ x ∈ basicClosedSet {u}, 0 < eval x ((N : MvPolynomial σ ℝ) - sqSum) := by
    intro x hx
    have hxu : eval x sqSum ≤ B := hB ⟨x, hx, rfl⟩
    have hceil : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
    rw [map_sub, map_natCast, Nat.cast_add, Nat.cast_one]
    linarith [le_max_left B 0]
  have hpre : (N : MvPolynomial σ ℝ) - sqSum ∈ Subsemiring.preorderingClosure {u} :=
    mem_preorderingClosure_of_isCompact_of_forall_eval_pos (Set.finite_singleton u)
      hB_comp hN_pos
  have hqm_u : (N : MvPolynomial σ ℝ) - sqSum ∈ AddSubmonoid.quadraticModuleClosure {u} :=
    preorderingClosure_singleton_le_quadraticModuleClosure u hpre
  have hle : AddSubmonoid.quadraticModuleClosure {u} ≤ matrixQuadraticModule G :=
    (AddSubmonoid.quadraticModuleClosure_le_iff
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _)).mpr
      (Set.singleton_subset_iff.mpr hu_mem)
  exact AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, N, hle hqm_u⟩

/-- **Matrix Putinar Positivstellensatz**: under `IsMatrixArchimedean G` and symmetry `G.IsSymm`,
every polynomial `f` strictly positive on `{x | (G.map (eval x)).PosSemidef}` belongs to
`matrixQuadraticModule G`. -/
theorem mem_matrixQuadraticModule_of_forall_pos_of_isMatrixArchimedean [Finite σ] [Fintype m]
    {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm) (hArch : IsMatrixArchimedean G)
    {f : MvPolynomial σ ℝ} (hf : ∀ x : σ → ℝ, (G.map (eval x)).PosSemidef → 0 < eval x f) :
    f ∈ matrixQuadraticModule G :=
  mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
    hArch.isArchimedeanQuadraticModule fun x hx ↦
      hf x ((mem_basicClosedSet_matrixQuadraticModule_iff hG).mp hx)

end MatrixPutinar

/-! ### Matrix Moment–SOS Hierarchy and Henrion–Lasserre Convergence -/

section MatrixLasserre

variable {σ m : Type*}

/-- Feasibility of a linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` for the order-`r`
moment–SOS relaxation of `min f(x) s.t. G(x) ⪰ 0`. -/
@[expose] noncomputable def IsMatrixMomentFeasible [Fintype m] (r : ℕ)
    (G : Matrix m m (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧ (momentMatrix r L).PosSemidef ∧
    (matrixLocalizingMatrix (r - matrixHalfDegree G) G L).PosSemidef

/-- Explicit definitional formula for `Optimization.SumOfSquares.IsMatrixMomentFeasible`. -/
theorem isMatrixMomentFeasible_def [Fintype m] (r : ℕ)
    (G : Matrix m m (MvPolynomial σ ℝ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsMatrixMomentFeasible r G L =
      (L 1 = 1 ∧ (momentMatrix r L).PosSemidef ∧
        (matrixLocalizingMatrix (r - matrixHalfDegree G) G L).PosSemidef) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsMatrixMomentFeasible`. -/
@[simp, grind =] theorem isMatrixMomentFeasible_iff [Fintype m] {r : ℕ}
    {G : Matrix m m (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsMatrixMomentFeasible r G L ↔
      L 1 = 1 ∧ (momentMatrix r L).PosSemidef ∧
        (matrixLocalizingMatrix (r - matrixHalfDegree G) G L).PosSemidef := Iff.rfl

/-- Point evaluation at any feasible point `(G.map (eval x)).PosSemidef` yields an order-`r`
feasible moment functional `(aeval x).toLinearMap`. -/
theorem isMatrixMomentFeasible_eval [Finite σ] [Fintype m] (r : ℕ)
    {G : Matrix m m (MvPolynomial σ ℝ)} {x : σ → ℝ} (hx : (G.map (eval x)).PosSemidef) :
    IsMatrixMomentFeasible r G (aeval x : MvPolynomial σ ℝ →ₐ[ℝ] ℝ).toLinearMap := by
  cases nonempty_fintype σ
  refine ⟨by simp [AlgHom.toLinearMap_apply], posSemidef_momentMatrix_eval r x, ?_⟩
  let L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ := (aeval x : MvPolynomial σ ℝ →ₐ[ℝ] ℝ).toLinearMap
  have hHerm : (matrixLocalizingMatrix (r - matrixHalfDegree G) G L).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext p q
    simp only [Matrix.transpose_apply, matrixLocalizingMatrix_apply, add_comm q.1.val p.1.val, L,
      AlgHom.toLinearMap_apply, aeval_eq_eval, map_mul]
    have hsym := congrFun (congrFun hx.isHermitian p.2) q.2
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply] at hsym
    rw [hsym]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  rw [star_trivial, dotProduct_matrixLocalizingMatrix_mulVec,
    AlgHom.toLinearMap_apply, aeval_eq_eval]
  refine (isMatrixSOS_vecMulVec
    (d := r - matrixHalfDegree G) fun i ↦ ?_).matrixFrobInner_eval_nonneg hx
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun α _ ↦ ?_)
  exact (totalDegree_mul _ _).trans <| by
    rw [totalDegree_C, zero_add]
    exact (totalDegree_monomial_le α.val 1).trans α.property

/-- Truncation monotonicity: any feasible moment functional of order `r₂` restricts to a feasible
moment functional of any lower order `r₁ ≤ r₂`. -/
theorem IsMatrixMomentFeasible.mono [Finite σ] [Fintype m] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r₂ G L) : IsMatrixMomentFeasible r₁ G L := by
  refine ⟨hL.1, ?_, ?_⟩
  · rw [posSemidef_momentMatrix_iff]
    intro p hp
    exact (posSemidef_momentMatrix_iff.mp hL.2.1) p (hp.mono hr)
  · rw [posSemidef_matrixLocalizingMatrix_iff hG]
    intro S hS
    exact (posSemidef_matrixLocalizingMatrix_iff hG).mp hL.2.2 S
      (hS.mono (Nat.sub_le_sub_right hr _))

/-- Trace nonnegativity of an order-`r` feasible moment functional against any matrix Putinar
decomposition `p₀ + matrixFrobInner S G` with `d₀ ≤ r` and `d₁ ≤ r - matrixHalfDegree G`. -/
theorem IsMatrixMomentFeasible.nonneg_of_sos_decomp [Finite σ] [Fintype m] {r d₀ d₁ : ℕ}
    {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r G L) (hd₀ : d₀ ≤ r) (hd₁ : d₁ ≤ r - matrixHalfDegree G)
    {p₀ : MvPolynomial σ ℝ} {S : Matrix m m (MvPolynomial σ ℝ)}
    (hp₀ : IsBoundedDegreeSOS d₀ p₀) (hS : IsMatrixSOS d₁ S) :
    0 ≤ L (p₀ + matrixFrobInner S G) := by
  rw [map_add]
  exact add_nonneg ((posSemidef_momentMatrix_iff.mp hL.2.1) p₀ (hp₀.mono hd₀))
    (((posSemidef_matrixLocalizingMatrix_iff hG).mp hL.2.2) S (hS.mono hd₁))

/-- Optimal value `f^{(r)}` of the order-`r` matrix moment–SOS relaxation. -/
@[expose] noncomputable def matrixLasserreVal [Fintype m] (f : MvPolynomial σ ℝ)
    (G : Matrix m m (MvPolynomial σ ℝ)) (r : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, IsMatrixMomentFeasible r G L ∧ v = L f}

/-- Explicit definitional formula for `Optimization.SumOfSquares.matrixLasserreVal`. -/
theorem matrixLasserreVal_def [Fintype m] (f : MvPolynomial σ ℝ)
    (G : Matrix m m (MvPolynomial σ ℝ)) (r : ℕ) :
    matrixLasserreVal f G r =
      sInf {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, IsMatrixMomentFeasible r G L ∧ v = L f} := rfl

/-- Optimal value `f^*` of the polynomial matrix optimization problem `min f(x) s.t. G(x) ⪰ 0`. -/
@[expose] noncomputable def matrixOptVal (f : MvPolynomial σ ℝ)
    (G : Matrix m m (MvPolynomial σ ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef ∧ v = eval x f}

/-- Explicit definitional formula for `Optimization.SumOfSquares.matrixOptVal`. -/
theorem matrixOptVal_def (f : MvPolynomial σ ℝ)
    (G : Matrix m m (MvPolynomial σ ℝ)) :
    matrixOptVal f G =
      sInf {v : ℝ | ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef ∧ v = eval x f} := rfl

/-- Weak duality: whenever the order-`r` matrix moment relaxation is bounded below and the
feasible set is nonempty, `matrixLasserreVal f G r ≤ matrixOptVal f G`. -/
theorem matrixLasserreVal_le_matrixOptVal [Finite σ] [Fintype m]
    {f : MvPolynomial σ ℝ} {G : Matrix m m (MvPolynomial σ ℝ)} {r : ℕ}
    (hK : ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef)
    (hbdd : BddBelow {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      IsMatrixMomentFeasible r G L ∧ v = L f}) :
    matrixLasserreVal f G r ≤ matrixOptVal f G := by
  obtain ⟨x₀, hx₀⟩ := hK
  refine le_csInf ⟨eval x₀ f, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact csInf_le hbdd ⟨(aeval x : MvPolynomial σ ℝ →ₐ[ℝ] ℝ).toLinearMap,
    isMatrixMomentFeasible_eval r hx, rfl⟩

/-- Monotonicity of the matrix moment–SOS relaxation lower bounds in the order `r`. -/
theorem matrixLasserreVal_mono [Finite σ] [Fintype m]
    {f : MvPolynomial σ ℝ} {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hK : ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef)
    (hbdd₁ : BddBelow {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      IsMatrixMomentFeasible r₁ G L ∧ v = L f}) :
    matrixLasserreVal f G r₁ ≤ matrixLasserreVal f G r₂ := by
  obtain ⟨x₀, hx₀⟩ := hK
  refine le_csInf ⟨eval x₀ f, (aeval x₀ : MvPolynomial σ ℝ →ₐ[ℝ] ℝ).toLinearMap,
    isMatrixMomentFeasible_eval r₂ hx₀, rfl⟩ ?_
  rintro _ ⟨L, hL, rfl⟩
  exact csInf_le hbdd₁ ⟨L, hL.mono hr hG, rfl⟩

/-- **Henrion–Lasserre Convergence Theorem**: if `G` is symmetric and satisfies the matrix
Archimedean condition and the feasible locus `{x | (G.map (eval x)).PosSemidef}` is nonempty,
then the matrix moment–SOS relaxation values `matrixLasserreVal f G r` are eventually finite and
converge monotonically from below to `matrixOptVal f G`. -/
theorem tendsto_matrixLasserreVal [Finite σ] [Fintype m]
    {f : MvPolynomial σ ℝ} {G : Matrix m m (MvPolynomial σ ℝ)} (hG : G.IsSymm)
    (hArch : IsMatrixArchimedean G) (hK : ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef) :
    Tendsto (fun r ↦ matrixLasserreVal f G r) atTop (𝓝 (matrixOptVal f G)) := by
  have hK_bdd : BddBelow {v : ℝ | ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef ∧ v = eval x f} := by
    obtain ⟨d, p₀, S, hp₀, hS, hcomp⟩ := hArch
    have hcompK : IsCompact {x : σ → ℝ | (G.map (eval x)).PosSemidef} := by
      have hset : {x : σ → ℝ | (G.map (eval x)).PosSemidef} =
          basicClosedSet (matrixQuadraticModule G : Set (MvPolynomial σ ℝ)) :=
        Set.ext fun x ↦ (mem_basicClosedSet_matrixQuadraticModule_iff hG).symm
      refine IsCompact.of_isClosed_subset hcomp (hset ▸ isClosed_basicClosedSet _) ?_
      intro x hx
      change 0 ≤ eval x (p₀ + matrixFrobInner S G)
      rw [map_add]
      exact add_nonneg (hp₀.eval_nonneg x) (hS.matrixFrobInner_eval_nonneg hx)
    have ⟨x₀, hx₀⟩ := hK
    obtain ⟨xm, _, hxm⟩ := hcompK.exists_isMinOn ⟨x₀, hx₀⟩ (continuous_eval_mv f).continuousOn
    exact ⟨eval xm f, by rintro _ ⟨x, hx, rfl⟩; exact hxm hx⟩
  have h_eps : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R,
      matrixOptVal f G - ε ≤ matrixLasserreVal f G r ∧
        matrixLasserreVal f G r ≤ matrixOptVal f G := by
    intro ε hε
    have hpos : ∀ x : σ → ℝ, (G.map (eval x)).PosSemidef →
        0 < eval x (f - C (matrixOptVal f G - ε)) := fun x hx ↦ by
      have hle : matrixOptVal f G ≤ eval x f := csInf_le hK_bdd ⟨x, hx, rfl⟩
      rw [map_sub, eval_C]
      linarith
    obtain ⟨d, p₀, S, hp₀, hS, hEq⟩ := mem_matrixQuadraticModule_iff.mp
      (mem_matrixQuadraticModule_of_forall_pos_of_isMatrixArchimedean hG hArch hpos)
    refine ⟨d + matrixHalfDegree G, fun r hr ↦ ?_⟩
    have hd₀ : d ≤ r := Nat.le_trans (Nat.le_add_right d _) hr
    have hd₁ : d ≤ r - matrixHalfDegree G := Nat.le_sub_of_add_le hr
    have hL_ge : ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, IsMatrixMomentFeasible r G L →
        matrixOptVal f G - ε ≤ L f := fun L hL ↦ by
      have hnn := hL.nonneg_of_sos_decomp hG hd₀ hd₁ hp₀ hS
      rw [← hEq, map_sub, ← mul_one (C (matrixOptVal f G - ε)), ← smul_eq_C_mul, map_smul, hL.1,
        smul_eq_mul, mul_one] at hnn
      linarith
    have hbdd : BddBelow {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        IsMatrixMomentFeasible r G L ∧ v = L f} :=
      ⟨matrixOptVal f G - ε, by rintro _ ⟨L, hL, rfl⟩; exact hL_ge L hL⟩
    have ⟨x₀, hx₀⟩ := hK
    have hne : {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        IsMatrixMomentFeasible r G L ∧ v = L f}.Nonempty :=
      ⟨eval x₀ f, (aeval x₀ : MvPolynomial σ ℝ →ₐ[ℝ] ℝ).toLinearMap,
        isMatrixMomentFeasible_eval r hx₀, rfl⟩
    refine ⟨le_csInf hne ?_, matrixLasserreVal_le_matrixOptVal hK hbdd⟩
    rintro _ ⟨L, hL, rfl⟩
    exact hL_ge L hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := h_eps (ε / 2) (half_pos hε)
  refine ⟨R, fun r hr ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hR r hr
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end MatrixLasserre

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: the diagonal polynomial matrix
`diag(X 0 ^ 2, X 1 ^ 2)` belongs to `IsMatrixSOS 1`. -/
theorem isMatrixSOS_diag_fin_two :
    IsMatrixSOS 1 (Matrix.diagonal (fun i : Fin 2 ↦ (X i : MvPolynomial (Fin 2) ℝ) ^ 2)) := by
  let q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ :=
    fun r i ↦ if r = i then X r else 0
  refine ⟨2, q, fun r i ↦ by dsimp [q]; split_ifs <;> simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q, Matrix.sum_apply, Matrix.vecMulVec_apply, pow_two]

/-- Negative sharpness witness on `Fin 2`: `diag(-1, 0)` does not belong to `IsMatrixSOS d` for
any half-degree `d : ℕ`. -/
theorem not_isMatrixSOS_diag_neg_one_fin_two (d : ℕ) :
    ¬ IsMatrixSOS d
      (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (-1 : MvPolynomial (Fin 2) ℝ) else 0)) := by
  intro h
  have hPSD := h.eval_posSemidef (fun _ ↦ 0)
  have h00 := hPSD.dotProduct_mulVec_nonneg ![1, 0]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.diagonal_apply_eq] at h00
  norm_num [Matrix.diagonal] at h00

end Witnesses

end Optimization.SumOfSquares
