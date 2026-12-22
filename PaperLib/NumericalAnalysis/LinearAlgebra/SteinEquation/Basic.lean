module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Order

/-!
# Rectangular Stein Equations: Operators and Spectral Conditioning

This module develops algebraic and spectral foundations for rectangular Stein matrix equations
`X - A * X * B = C` and shifted rectangular Stein equations `A * X * B + d • X = C`:

1. **Rectangular Stein and shifted Stein operators**: `Matrix.steinSubMap` (`X ↦ X - A * X * B`)
   and `Matrix.steinShiftMap` (`X ↦ A * X * B + d • X`), Kronecker vectorization formulas
   (`1 - Bᵀ ⊗ₖ A` and `Bᵀ ⊗ₖ A + d • (1 ⊗ₖ 1)`), `Matrix.vecLinearEquiv` conjugations, and
   `(B ⊗ₖ A + d • (1 ⊗ₖ 1)) *ᵥ X.vec = C.vec ↔ A * X * B + d • X = C` when `B.IsSymm`.
2. **Positive definiteness and exact spectral conditioning of `B ⊗ₖ A + d • 1`**:
   `Matrix.PosSemidef.posDef_kronecker_add_smul_one`,
   `Matrix.PosSemidef.posDef_kronecker_add_smul_one_kronecker_one`,
   `Matrix.PosSemidef.bijective_steinShiftMap`, `Matrix.PosSemidef.existsUnique_steinShift`,
   `Matrix.PosSemidef.steinShiftLinearEquiv`, exact extremal eigenvalues
   `Matrix.PosSemidef.maxEigenvalue_kronecker`, `Matrix.PosSemidef.minEigenvalue_kronecker`,
   `Matrix.PosSemidef.maxEigenvalue_kronecker_add_smul_one`,
   `Matrix.PosSemidef.minEigenvalue_kronecker_add_smul_one`, exact condition number
   `Matrix.PosSemidef.spectralCond_kronecker_add_smul_one`, upper bound
   `Matrix.PosSemidef.spectralCond_kronecker_add_smul_one_le`, and exact strict-inequality
   characterization `Matrix.PosSemidef.spectralCond_kronecker_add_smul_one_lt_iff`.

## Main declarations

* `Matrix.steinSubMap`, `Matrix.vec_steinSubMap`, `Matrix.conj_vecLinearEquiv_steinSubMap`,
  `Matrix.steinSubMap_transpose_self`, `Matrix.steinShiftMap`, `Matrix.vec_steinShiftMap`,
  `Matrix.conj_vecLinearEquiv_steinShiftMap`, `Matrix.vec_steinShiftMap_of_isSymm`,
  `Matrix.kronecker_add_smul_mulVec_vec_eq_iff`.
* `Matrix.PosSemidef.posDef_kronecker_add_smul_one`,
  `Matrix.PosSemidef.posDef_kronecker_add_smul_one_kronecker_one`,
  `Matrix.PosSemidef.bijective_steinShiftMap`, `Matrix.PosSemidef.existsUnique_steinShift`,
  `Matrix.PosSemidef.steinShiftLinearEquiv`, `Matrix.PosSemidef.maxEigenvalue_kronecker`,
  `Matrix.PosSemidef.minEigenvalue_kronecker`, `Matrix.IsSymm.maxEigenvalue_add_smul_one`,
  `Matrix.IsSymm.minEigenvalue_add_smul_one`,
  `Matrix.PosSemidef.maxEigenvalue_kronecker_add_smul_one`,
  `Matrix.PosSemidef.minEigenvalue_kronecker_add_smul_one`,
  `Matrix.PosSemidef.spectralCond_kronecker_add_smul_one`,
  `Matrix.PosSemidef.spectralCond_kronecker_add_smul_one_le`,
  `Matrix.PosSemidef.spectralCond_kronecker_add_smul_one_lt_iff`.

## References

* Sebastian Esche, Martin Stoll, *Low-rank computation of the posterior mean in Multi-Output
  Gaussian Processes*, arXiv:2504.21527 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Kronecker MatrixOrder

namespace Matrix

/-! ### 1. Rectangular Stein and shifted Stein linear operators -/

section SteinSubMap

variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

/-- The rectangular **Stein linear operator** `X ↦ X - A * X * B` on `Matrix m n R`. -/
def steinSubMap (A : Matrix m m R) (B : Matrix n n R) : Matrix m n R →ₗ[R] Matrix m n R where
  toFun X := X - A * X * B
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- Definitional expansion of `Matrix.steinSubMap`. -/
theorem steinSubMap_def (A : Matrix m m R) (B : Matrix n n R) :
    ⇑(steinSubMap A B) = fun X ↦ X - A * X * B := rfl

@[simp, grind =]
theorem steinSubMap_apply (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    steinSubMap A B X = X - A * X * B := rfl

@[simp, grind =]
theorem steinSubMap_zero_left (B : Matrix n n R) :
    steinSubMap (0 : Matrix m m R) B = LinearMap.id := by ext X i j; simp

@[simp, grind =]
theorem steinSubMap_zero_right (A : Matrix m m R) :
    steinSubMap A (0 : Matrix n n R) = LinearMap.id := by ext X i j; simp

/-- Column-stacking vectorization of `Matrix.steinSubMap A B X` equals multiplication by
`1 - Bᵀ ⊗ₖ A`. -/
theorem vec_steinSubMap [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    (steinSubMap A B X).vec = (1 - Bᵀ ⊗ₖ A) *ᵥ X.vec := by
  rw [steinSubMap_apply, vec_sub, sub_mulVec, one_mulVec, kronecker_mulVec_vec,
    transpose_transpose]

/-- Conjugating `Matrix.steinSubMap A B` by `Matrix.vecLinearEquiv R` yields
`(1 - Bᵀ ⊗ₖ A).mulVecLin`. -/
theorem conj_vecLinearEquiv_steinSubMap [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    (vecLinearEquiv R).conj (steinSubMap A B) = (1 - Bᵀ ⊗ₖ A).mulVecLin :=
  LinearMap.ext fun v ↦ by
    rw [LinearEquiv.conj_apply_apply, vecLinearEquiv_apply, vec_steinSubMap, mulVecLin_apply,
      vec_vecLinearEquiv_symm]

end SteinSubMap

/-- Compatibility of `Matrix.steinSubMap` with `Matrix.steinLinearMap`: for square real matrices,
`steinSubMap Aᵀ A = steinLinearMap A`. -/
theorem steinSubMap_transpose_self {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    steinSubMap Aᵀ A = steinLinearMap A := by ext P i j; rfl

section SteinShiftMap

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- The **shifted rectangular Stein linear operator** `X ↦ A * X * B + d • X` on `Matrix m n R`. -/
def steinShiftMap (A : Matrix m m R) (B : Matrix n n R) (d : R) :
    Matrix m n R →ₗ[R] Matrix m n R where
  toFun X := A * X * B + d • X
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add, smul_comm d c]

/-- Definitional expansion of `Matrix.steinShiftMap`. -/
theorem steinShiftMap_def (A : Matrix m m R) (B : Matrix n n R) (d : R) :
    ⇑(steinShiftMap A B d) = fun X ↦ A * X * B + d • X := rfl

@[simp, grind =]
theorem steinShiftMap_apply (A : Matrix m m R) (B : Matrix n n R) (d : R) (X : Matrix m n R) :
    steinShiftMap A B d X = A * X * B + d • X := rfl

/-- Evaluation of `Matrix.steinShiftMap` at zero shift: `steinShiftMap A B 0 X = A * X * B`. -/
theorem steinShiftMap_zero_shift (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    steinShiftMap A B 0 X = A * X * B := by simp

/-- Column-stacking vectorization of `Matrix.steinShiftMap A B d X` equals multiplication by
`Bᵀ ⊗ₖ A + d • (1 ⊗ₖ 1)`. -/
theorem vec_steinShiftMap [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (d : R) (X : Matrix m n R) :
    (steinShiftMap A B d X).vec =
      (Bᵀ ⊗ₖ A + d • ((1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R))) *ᵥ X.vec := by
  rw [steinShiftMap_apply, vec_add, vec_smul, add_mulVec, smul_mulVec, one_kronecker_one,
    one_mulVec, kronecker_mulVec_vec, transpose_transpose]

/-- Conjugating `Matrix.steinShiftMap A B d` by `Matrix.vecLinearEquiv R` yields
`(Bᵀ ⊗ₖ A + d • (1 ⊗ₖ 1)).mulVecLin`. -/
theorem conj_vecLinearEquiv_steinShiftMap [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (d : R) :
    (vecLinearEquiv R).conj (steinShiftMap A B d) =
      (Bᵀ ⊗ₖ A + d • ((1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R))).mulVecLin :=
  LinearMap.ext fun v ↦ by
    rw [LinearEquiv.conj_apply_apply, vecLinearEquiv_apply, vec_steinShiftMap, mulVecLin_apply,
      vec_vecLinearEquiv_symm]

/-- When `B` is symmetric, vectorizing `steinShiftMap A B d X` yields
`(B ⊗ₖ A + d • (1 ⊗ₖ 1)) *ᵥ X.vec`. -/
theorem vec_steinShiftMap_of_isSymm [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) {B : Matrix n n R} (hB : B.IsSymm) (d : R) (X : Matrix m n R) :
    (steinShiftMap A B d X).vec =
      (B ⊗ₖ A + d • ((1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R))) *ᵥ X.vec := by
  rw [vec_steinShiftMap, hB.eq]

/-- Equivalence between `(B ⊗ₖ A + d • (1 ⊗ₖ 1)) *ᵥ X.vec = C.vec` and `A * X * B + d • X = C`
when `B` is symmetric. -/
theorem kronecker_add_smul_mulVec_vec_eq_iff [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) {B : Matrix n n R} (hB : B.IsSymm) (d : R) (X C : Matrix m n R) :
    (B ⊗ₖ A + d • ((1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R))) *ᵥ X.vec = C.vec ↔
      A * X * B + d • X = C := by
  rw [← vec_steinShiftMap_of_isSymm A hB d X, vec_inj, steinShiftMap_apply]

end SteinShiftMap

/-! ### 2. Spectral conditioning and positive definiteness of `B ⊗ₖ A + d • 1` -/

section ShiftedSteinPosDef

/-- For real positive semidefinite `A` and `B` and `0 < d`, `B ⊗ₖ A + d • 1` is positive
definite. -/
theorem PosSemidef.posDef_kronecker_add_smul_one {m n : Type*} [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (B ⊗ₖ A + d • (1 : Matrix (n × m) (n × m) ℝ)).PosDef := by
  rw [add_comm]; exact (PosDef.one.smul hd).add_posSemidef (hB.kronecker hA)

/-- For real positive semidefinite `A` and `B` and `0 < d`, `B ⊗ₖ A + d • (1 ⊗ₖ 1)` is positive
definite. -/
theorem PosSemidef.posDef_kronecker_add_smul_one_kronecker_one {m n : Type*}
    [Finite m] [Finite n] [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (B ⊗ₖ A + d • ((1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix m m ℝ))).PosDef := by
  rw [one_kronecker_one]; exact hA.posDef_kronecker_add_smul_one hB hd

/-- Bijectivity of `steinShiftMap A B d` when `A` and `B` are positive semidefinite and `0 < d`. -/
theorem PosSemidef.bijective_steinShiftMap {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {d : ℝ} (hd : 0 < d) : Function.Bijective (steinShiftMap A B d) := by
  classical
  have hinj_vec : Function.Injective
      (B ⊗ₖ A + d • ((1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix m m ℝ))).mulVecLin :=
    mulVec_injective_iff_isUnit.mpr (hA.posDef_kronecker_add_smul_one_kronecker_one hB hd).isUnit
  have hinj : Function.Injective (steinShiftMap A B d) := fun X Y hXY ↦ by
    have hvec := congr_arg Matrix.vec hXY
    rw [vec_steinShiftMap_of_isSymm A hB.isHermitian.isSymm d X,
      vec_steinShiftMap_of_isSymm A hB.isHermitian.isSymm d Y] at hvec
    exact vec_inj.mp (hinj_vec hvec)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Unique solvability of `A * X * B + d • X = C` for every `C : Matrix m n ℝ` when `A` and `B`
are positive semidefinite and `0 < d`. -/
theorem PosSemidef.existsUnique_steinShift {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {d : ℝ} (hd : 0 < d) (C : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, A * X * B + d • X = C :=
  (hA.bijective_steinShiftMap hB hd).existsUnique C

/-- Bundled `ℝ`-linear automorphism `X ↦ A * X * B + d • X` on `Matrix m n ℝ` when `A` and `B`
are positive semidefinite and `0 < d`. -/
noncomputable def PosSemidef.steinShiftLinearEquiv {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {d : ℝ} (hd : 0 < d) : Matrix m n ℝ ≃ₗ[ℝ] Matrix m n ℝ :=
  LinearEquiv.ofBijective (steinShiftMap A B d) (hA.bijective_steinShiftMap hB hd)

@[simp, grind =]
theorem PosSemidef.steinShiftLinearEquiv_apply {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {d : ℝ} (hd : 0 < d) (X : Matrix m n ℝ) :
    hA.steinShiftLinearEquiv hB hd X = A * X * B + d • X := rfl

end ShiftedSteinPosDef

section ShiftedSteinSpectrum

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma isSymm_minEigenvalue_eq_of_eq {I : Type*} [Fintype I] {M₁ M₂ : Matrix I I ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (heq : M₁ = M₂) :
    h₁.minEigenvalue = h₂.minEigenvalue := by subst heq; rfl

private lemma isSymm_maxEigenvalue_eq_of_eq {I : Type*} [Fintype I] {M₁ M₂ : Matrix I I ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (heq : M₁ = M₂) :
    h₁.maxEigenvalue = h₂.maxEigenvalue := by subst heq; rfl

private lemma dotProduct_tensor_vec {u : m → ℝ} {v : n → ℝ} (hu : dotProduct u u = 1)
    (hv : dotProduct v v = 1) :
    dotProduct (fun ij : n × m ↦ v ij.1 * u ij.2) (fun ij : n × m ↦ v ij.1 * u ij.2) = 1 := by
  calc dotProduct (fun ij : n × m ↦ v ij.1 * u ij.2) (fun ij : n × m ↦ v ij.1 * u ij.2)
      = ∑ ij : n × m, (v ij.1 * v ij.1) * (u ij.2 * u ij.2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ j : n, v j * v j) * (∑ i : m, u i * u i) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = 1 := by change dotProduct v v * dotProduct u u = 1; rw [hv, hu, mul_one]

private lemma eigenbasis_orth_and_mul {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hM : M.IsHermitian) :
    let U : Matrix I I ℝ := Matrix.of fun i q ↦ hM.eigenvectorBasis q i
    Uᵀ * U = 1 ∧ M * U = U * diagonal hM.eigenvalues := by
  intro U; constructor
  · ext q₁ q₂
    have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal q₁ q₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
    rw [Matrix.mul_apply, Matrix.one_apply, ← horth]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · ext i q
    have h := congr_fun (hM.mulVec_eigenvectorBasis q) i
    rw [mul_diagonal]
    simpa [U, Matrix.mul_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using h

private lemma kronecker_spectral_quad_bounds {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (z : n × m → ℝ) :
    hB.isHermitian.isSymm.minEigenvalue * hA.isHermitian.isSymm.minEigenvalue * dotProduct z z ≤
      dotProduct z ((B ⊗ₖ A) *ᵥ z) ∧
    dotProduct z ((B ⊗ₖ A) *ᵥ z) ≤
      hB.isHermitian.isSymm.maxEigenvalue *
        hA.isHermitian.isSymm.maxEigenvalue * dotProduct z z := by
  classical
  let hHA := hA.isHermitian
  let hHB := hB.isHermitian
  let U : Matrix m m ℝ := Matrix.of fun i q ↦ hHA.eigenvectorBasis q i
  let V : Matrix n n ℝ := Matrix.of fun j p ↦ hHB.eigenvectorBasis p j
  obtain ⟨hU_orth, hAU⟩ := eigenbasis_orth_and_mul hHA
  obtain ⟨hV_orth, hBV⟩ := eigenbasis_orth_and_mul hHB
  let Q : Matrix (n × m) (n × m) ℝ := V ⊗ₖ U
  have hQ_orth : Qᵀ * Q = 1 := by
    rw [show Qᵀ = Vᵀ ⊗ₖ Uᵀ from transpose_kronecker V U, ← mul_kronecker_mul, hV_orth, hU_orth,
      one_kronecker_one]
  have hQQ_orth : Q * Qᵀ = 1 := _root_.mul_eq_one_comm.mp hQ_orth
  let d : n × m → ℝ := fun pq ↦ hHB.eigenvalues pq.1 * hHA.eigenvalues pq.2
  have hQ_BA_Q : Qᵀ * ((B ⊗ₖ A) * Q) = diagonal d := by
    have hdiag_kron : diagonal hHB.eigenvalues ⊗ₖ diagonal hHA.eigenvalues = diagonal d := by
      ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> simp [d, Prod.ext_iff, hp, hq]
    have hBA_Q : (B ⊗ₖ A) * Q = Q * diagonal d := by
      rw [show Q = V ⊗ₖ U from rfl, ← mul_kronecker_mul, hBV, hAU, mul_kronecker_mul,
        hdiag_kron]
    rw [hBA_Q, ← Matrix.mul_assoc, hQ_orth, Matrix.one_mul]
  let c : n × m → ℝ := Qᵀ *ᵥ z
  have hz_eq : z = Q *ᵥ c := by dsimp [c]; rw [mulVec_mulVec, hQQ_orth, one_mulVec]
  have hnorm_eq : dotProduct z z = ∑ pq : n × m, c pq ^ 2 := by
    calc dotProduct z z = dotProduct (Q *ᵥ c) (Q *ᵥ c) := by rw [← hz_eq]
      _ = dotProduct ((Q *ᵥ c) ᵥ* Q) c := by rw [dotProduct_mulVec]
      _ = dotProduct (Qᵀ *ᵥ (Q *ᵥ c)) c := by rw [← mulVec_transpose]
      _ = dotProduct ((Qᵀ * Q) *ᵥ c) c := by rw [mulVec_mulVec]
      _ = ∑ pq : n × m, c pq ^ 2 := by rw [hQ_orth, one_mulVec]; simp [dotProduct, sq]
  have hquad_eq : dotProduct z ((B ⊗ₖ A) *ᵥ z) = ∑ pq : n × m, d pq * c pq ^ 2 := by
    have hBA_symm : (B ⊗ₖ A).IsSymm := isHermitian_iff_isSymm.mp (hB.kronecker hA).isHermitian
    calc dotProduct z ((B ⊗ₖ A) *ᵥ z)
        = dotProduct (Q *ᵥ c) ((B ⊗ₖ A) *ᵥ (Q *ᵥ c)) := by
          conv_lhs => rw [hz_eq]
      _ = dotProduct (Q *ᵥ c) (((B ⊗ₖ A) * Q) *ᵥ c) := by rw [← mulVec_mulVec]
      _ = dotProduct ((Q *ᵥ c) ᵥ* ((B ⊗ₖ A) * Q)) c := by rw [dotProduct_mulVec]
      _ = dotProduct (((B ⊗ₖ A) * Q)ᵀ *ᵥ (Q *ᵥ c)) c := by rw [← mulVec_transpose]
      _ = dotProduct ((Qᵀ * ((B ⊗ₖ A) * Q)) *ᵥ c) c := by
          rw [transpose_mul, hBA_symm.eq, mulVec_mulVec, ← Matrix.mul_assoc]
      _ = dotProduct (diagonal d *ᵥ c) c := by rw [hQ_BA_Q]
      _ = ∑ pq : n × m, d pq * c pq ^ 2 := by
          simp [dotProduct, mulVec_diagonal, sq, mul_assoc]
  rw [hnorm_eq, hquad_eq, Finset.mul_sum, Finset.mul_sum]
  rcases isEmpty_or_nonempty (n × m) with hne | hne
  · simp
  · have : Nonempty m := ⟨hne.some.2⟩
    have : Nonempty n := ⟨hne.some.1⟩
    have hminA_nn : 0 ≤ hA.isHermitian.isSymm.minEigenvalue := by
      obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
      have hquad := hA.dotProduct_mulVec_nonneg v
      rwa [star_trivial, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hquad
    have hminB_nn : 0 ≤ hB.isHermitian.isSymm.minEigenvalue := by
      obtain ⟨v, hv1, heig⟩ := hB.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
      have hquad := hB.dotProduct_mulVec_nonneg v
      rwa [star_trivial, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hquad
    constructor
    · refine Finset.sum_le_sum fun pq _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp_lo : hB.isHermitian.isSymm.minEigenvalue ≤ hHB.eigenvalues pq.1 := by
        rw [IsSymm.minEigenvalue_def]; exact csInf_le (Set.finite_range _).bddBelow ⟨pq.1, rfl⟩
      have hq_lo : hA.isHermitian.isSymm.minEigenvalue ≤ hHA.eigenvalues pq.2 := by
        rw [IsSymm.minEigenvalue_def]; exact csInf_le (Set.finite_range _).bddBelow ⟨pq.2, rfl⟩
      exact mul_le_mul hp_lo hq_lo hminA_nn (hminB_nn.trans hp_lo)
    · refine Finset.sum_le_sum fun pq _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp_hi : hHB.eigenvalues pq.1 ≤ hB.isHermitian.isSymm.maxEigenvalue := by
        rw [IsSymm.maxEigenvalue_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨pq.1, rfl⟩
      have hq_hi : hHA.eigenvalues pq.2 ≤ hA.isHermitian.isSymm.maxEigenvalue := by
        rw [IsSymm.maxEigenvalue_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨pq.2, rfl⟩
      exact mul_le_mul hp_hi hq_hi (hA.eigenvalues_nonneg pq.2)
        ((hB.eigenvalues_nonneg pq.1).trans hp_hi)

/-- On nonempty finite index types, `λ_max(B ⊗ₖ A) = λ_max(B) * λ_max(A)` for positive semidefinite
`A` and `B`. -/
theorem PosSemidef.maxEigenvalue_kronecker [Nonempty m] [Nonempty n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (hB.kronecker hA).isHermitian.isSymm.maxEigenvalue =
      hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue := by
  refine le_antisymm
    ((hB.kronecker hA).isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct
      fun z ↦ (kronecker_spectral_quad_bounds hA hB z).2) ?_
  obtain ⟨u, hu1, hu_eig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  obtain ⟨v, hv1, hv_eig⟩ := hB.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  have hw1 := dotProduct_tensor_vec hu1 hv1
  have hw_ne : (fun ij : n × m ↦ v ij.1 * u ij.2) ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  exact ((hB.kronecker hA).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne
    (kronecker_mulVec_mul_of_mulVec_eq_smul hv_eig hu_eig)).2

/-- On nonempty finite index types, `λ_min(B ⊗ₖ A) = λ_min(B) * λ_min(A)` for positive semidefinite
`A` and `B`. -/
theorem PosSemidef.minEigenvalue_kronecker [Nonempty m] [Nonempty n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (hB.kronecker hA).isHermitian.isSymm.minEigenvalue =
      hB.isHermitian.isSymm.minEigenvalue * hA.isHermitian.isSymm.minEigenvalue := by
  refine le_antisymm ?_
    ((hB.kronecker hA).isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le
      fun z ↦ (kronecker_spectral_quad_bounds hA hB z).1)
  obtain ⟨u, hu1, hu_eig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  obtain ⟨v, hv1, hv_eig⟩ := hB.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hw1 := dotProduct_tensor_vec hu1 hv1
  have hw_ne : (fun ij : n × m ↦ v ij.1 * u ij.2) ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  exact ((hB.kronecker hA).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne
    (kronecker_mulVec_mul_of_mulVec_eq_smul hv_eig hu_eig)).1

/-- Shifting a symmetric matrix `M` on a nonempty finite index type by `d • 1` shifts its largest
eigenvalue by `d`: `λ_max(M + d • 1) = λ_max(M) + d`. -/
theorem IsSymm.maxEigenvalue_add_smul_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {M : Matrix I I ℝ} (hM : M.IsSymm) (d : ℝ) :
    (hM.add (isSymm_one.smul d)).maxEigenvalue = hM.maxEigenvalue + d := by
  refine le_antisymm ?_ ?_
  · refine (hM.add (isSymm_one.smul d)).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    exact add_le_add_left (hM.dotProduct_mulVec_le_maxEigenvalue_mul c) (d * dotProduct c c)
  · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    have h := (hM.add (isSymm_one.smul d)).dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h

/-- Shifting a symmetric matrix `M` on a nonempty finite index type by `d • 1` shifts its smallest
eigenvalue by `d`: `λ_min(M + d • 1) = λ_min(M) + d`. -/
theorem IsSymm.minEigenvalue_add_smul_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {M : Matrix I I ℝ} (hM : M.IsSymm) (d : ℝ) :
    (hM.add (isSymm_one.smul d)).minEigenvalue = hM.minEigenvalue + d := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_minEigenvalue
    have h := (hM.add (isSymm_one.smul d)).minEigenvalue_mul_dotProduct_le v
    rwa [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
  · refine (hM.add (isSymm_one.smul d)).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    exact add_le_add_left (hM.minEigenvalue_mul_dotProduct_le c) (d * dotProduct c c)

/-- Exact largest eigenvalue `λ_max(B ⊗ₖ A + d • 1) = λ_max(B) * λ_max(A) + d`. -/
theorem PosSemidef.maxEigenvalue_kronecker_add_smul_one [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (hA.posDef_kronecker_add_smul_one hB hd).isHermitian.isSymm.maxEigenvalue =
      hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue + d := by
  have hsym := (hB.kronecker hA).isHermitian.isSymm
  rw [isSymm_maxEigenvalue_eq_of_eq _ (hsym.add (isSymm_one.smul d)) rfl,
    hsym.maxEigenvalue_add_smul_one d, hA.maxEigenvalue_kronecker hB]

/-- Exact smallest eigenvalue `λ_min(B ⊗ₖ A + d • 1) = λ_min(B) * λ_min(A) + d`. -/
theorem PosSemidef.minEigenvalue_kronecker_add_smul_one [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (hA.posDef_kronecker_add_smul_one hB hd).isHermitian.isSymm.minEigenvalue =
      hB.isHermitian.isSymm.minEigenvalue * hA.isHermitian.isSymm.minEigenvalue + d := by
  have hsym := (hB.kronecker hA).isHermitian.isSymm
  rw [isSymm_minEigenvalue_eq_of_eq _ (hsym.add (isSymm_one.smul d)) rfl,
    hsym.minEigenvalue_add_smul_one d, hA.minEigenvalue_kronecker hB]

/-- **Exact Euclidean spectral condition number** of `B ⊗ₖ A + d • 1`:
`κ₂(B ⊗ₖ A + d • 1) = (λ_max(B) * λ_max(A) + d) / (λ_min(B) * λ_min(A) + d)`. -/
theorem PosSemidef.spectralCond_kronecker_add_smul_one [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (hA.posDef_kronecker_add_smul_one hB hd).spectralCond =
      (hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue + d) /
        (hB.isHermitian.isSymm.minEigenvalue * hA.isHermitian.isSymm.minEigenvalue + d) := by
  rw [PosDef.spectralCond_def, hA.maxEigenvalue_kronecker_add_smul_one hB hd,
    hA.minEigenvalue_kronecker_add_smul_one hB hd]

private lemma posSemidef_minEigenvalue_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    0 ≤ hS.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hS.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hquad := hS.dotProduct_mulVec_nonneg v
  rwa [star_trivial, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hquad

private lemma posSemidef_maxEigenvalue_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    0 ≤ hS.isHermitian.isSymm.maxEigenvalue :=
  (posSemidef_minEigenvalue_nonneg hS).trans hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue

/-- **Upper bound on the spectral condition number** of `B ⊗ₖ A + d • 1`:
`κ₂(B ⊗ₖ A + d • 1) ≤ 1 + λ_max(B) * λ_max(A) / d` for positive semidefinite `A, B` and `0 < d`. -/
theorem PosSemidef.spectralCond_kronecker_add_smul_one_le [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (hA.posDef_kronecker_add_smul_one hB hd).spectralCond ≤
      1 + hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue / d := by
  rw [hA.spectralCond_kronecker_add_smul_one hB hd]
  set lam := hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue
  set mu := hB.isHermitian.isSymm.minEigenvalue * hA.isHermitian.isSymm.minEigenvalue
  have hlam : 0 ≤ lam :=
    mul_nonneg (posSemidef_maxEigenvalue_nonneg hB) (posSemidef_maxEigenvalue_nonneg hA)
  have hmu : 0 ≤ mu :=
    mul_nonneg (posSemidef_minEigenvalue_nonneg hB) (posSemidef_minEigenvalue_nonneg hA)
  calc (lam + d) / (mu + d)
      ≤ (lam + d) / d := div_le_div_of_nonneg_left (by linarith) hd (by linarith)
    _ = 1 + lam / d := by rw [add_div, div_self hd.ne', add_comm]

private lemma posSemidef_minEigenvalue_pos_iff_posDef {I : Type*} [Fintype I] [Nonempty I]
    {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    0 < hS.isHermitian.isSymm.minEigenvalue ↔ S.PosDef :=
  ⟨fun hpos ↦ PosDef.of_dotProduct_mulVec_pos hS.isHermitian fun v hv ↦ by
    rw [star_trivial]
    have hv_pos : 0 < dotProduct v v := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
    exact (mul_pos hpos hv_pos).trans_le (hS.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v),
    fun hpd ↦ hpd.isSymm_minEigenvalue_pos⟩

/-- **Exact strict-inequality characterization** for `κ₂(B ⊗ₖ A + d • 1)`:
`κ₂(B ⊗ₖ A + d • 1) < 1 + λ_max(B) * λ_max(A) / d` holds iff `A.PosDef ∧ B.PosDef`. -/
theorem PosSemidef.spectralCond_kronecker_add_smul_one_lt_iff [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {d : ℝ} (hd : 0 < d) :
    (hA.posDef_kronecker_add_smul_one hB hd).spectralCond <
      1 + hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue / d ↔
        A.PosDef ∧ B.PosDef := by
  rw [hA.spectralCond_kronecker_add_smul_one hB hd]
  set lam := hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue
  set muB := hB.isHermitian.isSymm.minEigenvalue
  set muA := hA.isHermitian.isSymm.minEigenvalue
  have hlam : 0 ≤ lam :=
    mul_nonneg (posSemidef_maxEigenvalue_nonneg hB) (posSemidef_maxEigenvalue_nonneg hA)
  have hmuB : 0 ≤ muB := posSemidef_minEigenvalue_nonneg hB
  have hmuA : 0 ≤ muA := posSemidef_minEigenvalue_nonneg hA
  have hden : 0 < muB * muA + d := by nlinarith [mul_nonneg hmuB hmuA]
  rw [show 1 + lam / d = (lam + d) / d by rw [add_div, div_self hd.ne', add_comm],
    div_lt_div_iff₀ hden hd, ← posSemidef_minEigenvalue_pos_iff_posDef hA,
    ← posSemidef_minEigenvalue_pos_iff_posDef hB]
  exact ⟨fun hlt ↦ ⟨pos_of_mul_pos_right (by nlinarith) hmuB,
      pos_of_mul_pos_left (by nlinarith) hmuA⟩,
    fun ⟨hAp, hBp⟩ ↦ by nlinarith [mul_pos hBp hAp]⟩

end ShiftedSteinSpectrum

end Matrix
