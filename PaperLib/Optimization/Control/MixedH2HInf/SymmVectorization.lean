module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.LinearAlgebra.Matrix.Vec
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Unscaled Symmetric Vectorization and Kronecker Linearization of Closed-Loop Lyapunov Equations

This module develops the unscaled half-vectorization calculus on `TauCeti.upperTriangle n` and
Kronecker-algebraic linearizations of continuous-time closed-loop Lyapunov equations for mixed
$\mathcal{H}_2/\mathcal{H}_\infty$ state-feedback synthesis:

1. **Unscaled half-vectorization, symmetric matricization, duplication, elimination, and quadratic
   regressor**: `PaperLib.Matrix.halfVec` and `PaperLib.Matrix.symmMat` identify symmetric
   `n × n` matrices with upper-triangular coordinate vectors `TauCeti.upperTriangle n → R` over
   any semiring `R`, bundled as `PaperLib.Matrix.halfVecLinearMap`,
   `PaperLib.Matrix.symmMatLinearMap`, `PaperLib.Matrix.symmMatSubmodule`, and
   `PaperLib.Matrix.halfVecLinearEquiv`. Composing with `Matrix.vecLinearEquiv` yields the
   duplication and elimination maps `PaperLib.Matrix.duplicationLinearMap` and
   `PaperLib.Matrix.eliminationLinearMap` satisfying `E_n ∘ D_n = id`, together with the quadratic
   regressor `PaperLib.Matrix.quadVec` satisfying `quadVec x ⬝ᵥ halfVec P = x ⬝ᵥ (P *ᵥ x)` for
   every symmetric `P`.
2. **Kronecker vectorization of closed-loop Lyapunov and Riccati terms**: the Lyapunov
   Kronecker-sum formula `PaperLib.Matrix.vec_transpose_mul_add_mul`, and the closed-loop control-
   and disturbance-feedback vectorization identities `PaperLib.Matrix.vec_controlFeedback_symm` and
   `PaperLib.Matrix.vec_disturbFeedback_symm`.
3. **Data-driven closed-loop operator and Hurwitz invertibility**: the linear operator
   `PaperLib.Matrix.upsilonLinearMap` built from regression operators `Φ₁, Φ₂`, its exact action
   `PaperLib.Matrix.upsilonLinearMap_halfVec_eq` on symmetric matrices, equivalence
   `PaperLib.Matrix.upsilonLinearMap_halfVec_eq_neg_iff` with the closed-loop Lyapunov equation, and
   bijectivity and explicit inverse formula
   `PaperLib.Matrix.bijective_upsilonLinearMap_of_isHurwitzStable`,
   `PaperLib.Matrix.existsUnique_symm_closedLoopLyapunov_of_isHurwitzStable`, and
   `PaperLib.Matrix.halfVec_eq_neg_symm_upsilonLinearMap` over `ℝ` whenever `A - B₁ * K + B₂ * L`
   is Hurwitz stable.
4. **Concrete `Fin 2` witness**: explicit coupled `Fin 2` verification of the quadratic-regressor
   identity, `PaperLib.Matrix.upsilonLinearMap_halfVec_eq`, Hurwitz bijectivity, and the exact
   Lyapunov solution with its minus sign.

## Main definitions

* `PaperLib.Matrix.halfVec`, `PaperLib.Matrix.symmMat`, `PaperLib.Matrix.halfVecLinearMap`,
  `PaperLib.Matrix.symmMatLinearMap`, `PaperLib.Matrix.symmMatSubmodule`,
  `PaperLib.Matrix.halfVecLinearEquiv`, `PaperLib.Matrix.duplicationLinearMap`,
  `PaperLib.Matrix.eliminationLinearMap`, `PaperLib.Matrix.quadVec`,
  `PaperLib.Matrix.upsilonLinearMap`.

## Main results

* `PaperLib.Matrix.isSymm_symmMat`, `PaperLib.Matrix.halfVec_symmMat`,
  `PaperLib.Matrix.symmMat_halfVec`, `PaperLib.Matrix.halfVec_inj_of_isSymm`,
  `PaperLib.Matrix.elimination_comp_duplication`, `PaperLib.Matrix.dotProduct_quadVec_halfVec`.
* `PaperLib.Matrix.vec_transpose_mul_add_mul`, `PaperLib.Matrix.vec_controlFeedback_symm`,
  `PaperLib.Matrix.vec_disturbFeedback_symm`.
* `PaperLib.Matrix.upsilonLinearMap_halfVec_eq`,
  `PaperLib.Matrix.upsilonLinearMap_halfVec_eq_neg_iff`,
  `PaperLib.Matrix.bijective_upsilonLinearMap_of_isHurwitzStable`,
  `PaperLib.Matrix.halfVec_eq_neg_symm_upsilonLinearMap`,
  `PaperLib.Matrix.existsUnique_symm_closedLoopLyapunov_of_isHurwitzStable`.

## References

* J. R. Magnus and H. Neudecker, *The Elimination Matrix: Some Lemmas and Applications*,
  SIAM Journal on Algebraic and Discrete Methods, 1980, `doi:10.1137/0601049`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, Basel, 2003, doi:10.1007/978-3-0348-8081-7.
* Lekan Molu, *Mixed $\mathcal{H}_2/\mathcal{H}_\infty$-Policy Learning Synthesis*,
  arXiv:2302.08846 (2023) (source licensed under CC BY 4.0).
-/

public section

open _root_.Matrix
open scoped Kronecker

namespace PaperLib.Matrix

/-! ### 1. Unscaled Half-Vectorization, Symmetric Matricization, Duplication, and Elimination -/

section HalfVecBasic

variable {n : ℕ} {R : Type*}

/-- Unscaled half-vectorization extracting the upper-triangular entries `(i, j)` (`i ≤ j`) of a
square matrix `P : Matrix (Fin n) (Fin n) R`. -/
@[expose]
def halfVec (P : Matrix (Fin n) (Fin n) R) : TauCeti.upperTriangle n → R :=
  fun ij ↦ P ij.val.1 ij.val.2

/-- Symmetric matricization reconstructing a symmetric `n × n` matrix from upper-triangular
coordinates `v : TauCeti.upperTriangle n → R` by reflecting across the diagonal. -/
@[expose]
def symmMat (v : TauCeti.upperTriangle n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩

/-- Definitional expansion of `PaperLib.Matrix.halfVec`. -/
theorem halfVec_def (P : Matrix (Fin n) (Fin n) R) :
    halfVec P = fun ij ↦ P ij.val.1 ij.val.2 := rfl

@[grind =]
theorem halfVec_apply (P : Matrix (Fin n) (Fin n) R) (ij : TauCeti.upperTriangle n) :
    halfVec P ij = P ij.val.1 ij.val.2 := rfl

/-- Definitional expansion of `PaperLib.Matrix.symmMat`. -/
theorem symmMat_def (v : TauCeti.upperTriangle n → R) :
    symmMat v =
      Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩ := rfl

@[grind =]
theorem symmMat_apply (v : TauCeti.upperTriangle n → R) (i j : Fin n) :
    symmMat v i j = if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩ := rfl

/-- On and above the diagonal (`i ≤ j`), `symmMat v i j` reads off `v ⟨(i, j), h⟩`. -/
theorem symmMat_apply_of_le (v : TauCeti.upperTriangle n → R) {i j : Fin n} (h : i ≤ j) :
    symmMat v i j = v ⟨(i, j), h⟩ :=
  dite_eq_left h

/-- On and below the diagonal (`j ≤ i`), `symmMat v i j` reads off `v ⟨(j, i), h⟩`. -/
theorem symmMat_apply_of_ge (v : TauCeti.upperTriangle n → R) {i j : Fin n} (h : j ≤ i) :
    symmMat v i j = v ⟨(j, i), h⟩ := by
  by_cases h' : i ≤ j
  · obtain rfl : i = j := le_antisymm h' h
    exact dite_eq_left h'
  · exact dite_eq_right h'

/-- Every matrix reconstructed by `PaperLib.Matrix.symmMat` is symmetric. -/
theorem isSymm_symmMat (v : TauCeti.upperTriangle n → R) : (symmMat v).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  rcases le_total i j with h | h
  · rw [symmMat_apply_of_ge v h, symmMat_apply_of_le v h]
  · rw [symmMat_apply_of_le v h, symmMat_apply_of_ge v h]

@[simp, grind =]
theorem transpose_symmMat (v : TauCeti.upperTriangle n → R) : (symmMat v)ᵀ = symmMat v :=
  (isSymm_symmMat v).eq

/-- `PaperLib.Matrix.halfVec` is left-inverse to `PaperLib.Matrix.symmMat`. -/
@[simp, grind =]
theorem halfVec_symmMat (v : TauCeti.upperTriangle n → R) : halfVec (symmMat v) = v := by
  funext ⟨⟨i, j⟩, hij⟩
  exact symmMat_apply_of_le v hij

/-- On any symmetric matrix `P`, `PaperLib.Matrix.symmMat` recovers `P` from `halfVec P`. -/
theorem symmMat_halfVec {P : Matrix (Fin n) (Fin n) R} (hP : P.IsSymm) :
    symmMat (halfVec P) = P := by
  ext i j
  rcases le_total i j with h | h
  · rw [symmMat_apply_of_le _ h, halfVec_apply]
  · rw [symmMat_apply_of_ge _ h, halfVec_apply, hP.apply]

/-- Two symmetric matrices coincide if and only if they have the same `PaperLib.Matrix.halfVec`. -/
theorem halfVec_inj_of_isSymm {P Q : Matrix (Fin n) (Fin n) R} (hP : P.IsSymm) (hQ : Q.IsSymm) :
    halfVec P = halfVec Q ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg halfVec h⟩
  rw [← symmMat_halfVec hP, ← symmMat_halfVec hQ, h]

@[simp]
theorem halfVec_zero [Zero R] : halfVec (0 : Matrix (Fin n) (Fin n) R) = 0 := rfl

@[simp]
theorem halfVec_add [Add R] (P Q : Matrix (Fin n) (Fin n) R) :
    halfVec (P + Q) = halfVec P + halfVec Q := rfl

@[simp]
theorem halfVec_neg [Neg R] (P : Matrix (Fin n) (Fin n) R) :
    halfVec (-P) = -halfVec P := rfl

@[simp]
theorem halfVec_sub [Sub R] (P Q : Matrix (Fin n) (Fin n) R) :
    halfVec (P - Q) = halfVec P - halfVec Q := rfl

@[simp]
theorem halfVec_smul {S : Type*} [SMul S R] (c : S) (P : Matrix (Fin n) (Fin n) R) :
    halfVec (c • P) = c • halfVec P := rfl

@[simp]
theorem symmMat_zero [Zero R] : symmMat (0 : TauCeti.upperTriangle n → R) = 0 := by
  ext i j
  simp only [symmMat_apply, Pi.zero_apply, Matrix.zero_apply, dite_eq_ite, ite_self]

@[simp]
theorem symmMat_add [Add R] (u v : TauCeti.upperTriangle n → R) :
    symmMat (u + v) = symmMat u + symmMat v := by
  ext i j
  by_cases h : i ≤ j <;> simp [symmMat_apply, h]

@[simp]
theorem symmMat_neg [Neg R] (v : TauCeti.upperTriangle n → R) :
    symmMat (-v) = -symmMat v := by
  ext i j
  by_cases h : i ≤ j <;> simp [symmMat_apply, h]

@[simp]
theorem symmMat_sub [Sub R] (u v : TauCeti.upperTriangle n → R) :
    symmMat (u - v) = symmMat u - symmMat v := by
  ext i j
  by_cases h : i ≤ j <;> simp [symmMat_apply, h]

@[simp]
theorem symmMat_smul {S : Type*} [SMul S R] (c : S) (v : TauCeti.upperTriangle n → R) :
    symmMat (c • v) = c • symmMat v := by
  ext i j
  by_cases h : i ≤ j <;> simp [symmMat_apply, h]

end HalfVecBasic

section HalfVecLinearMaps

variable (R : Type*) (n : ℕ) [Semiring R]

/-- Unscaled half-vectorization bundled as an `R`-linear map
`Matrix (Fin n) (Fin n) R →ₗ[R] (TauCeti.upperTriangle n → R)`. -/
@[expose]
def halfVecLinearMap : Matrix (Fin n) (Fin n) R →ₗ[R] (TauCeti.upperTriangle n → R) where
  toFun := halfVec
  map_add' := halfVec_add
  map_smul' := halfVec_smul

/-- Symmetric matricization bundled as an `R`-linear map
`(TauCeti.upperTriangle n → R) →ₗ[R] Matrix (Fin n) (Fin n) R`. -/
@[expose]
def symmMatLinearMap : (TauCeti.upperTriangle n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := symmMat
  map_add' := symmMat_add
  map_smul' := symmMat_smul

/-- The `R`-submodule of symmetric `n × n` matrices `{P : Matrix (Fin n) (Fin n) R | P.IsSymm}`. -/
@[expose]
def symmMatSubmodule : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {P : Matrix (Fin n) (Fin n) R | P.IsSymm}
  add_mem' := IsSymm.add
  zero_mem' := isSymm_zero
  smul_mem' c _ hP := hP.smul c

/-- Bundled `R`-linear equivalence identifying the submodule of symmetric `n × n` matrices
`PaperLib.Matrix.symmMatSubmodule R n` with upper-triangular coordinate vectors
`TauCeti.upperTriangle n → R`. -/
@[expose]
def halfVecLinearEquiv : symmMatSubmodule R n ≃ₗ[R] (TauCeti.upperTriangle n → R) where
  toFun P := halfVec P.val
  invFun v := ⟨symmMat v, isSymm_symmMat v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv P := Subtype.ext (symmMat_halfVec P.property)
  right_inv := halfVec_symmMat

/-- The duplication linear map `D_n : (TauCeti.upperTriangle n → R) →ₗ[R] (Fin n × Fin n → R)`
sending upper-triangular coordinates `v` to `(symmMat v).vec`. -/
@[expose]
def duplicationLinearMap : (TauCeti.upperTriangle n → R) →ₗ[R] (Fin n × Fin n → R) :=
  (vecLinearEquiv R).toLinearMap.comp (symmMatLinearMap R n)

/-- The elimination linear map `E_n : (Fin n × Fin n → R) →ₗ[R] (TauCeti.upperTriangle n → R)`
sending a vectorized matrix `w` to `halfVec ((vecLinearEquiv R).symm w)`. -/
@[expose]
def eliminationLinearMap : (Fin n × Fin n → R) →ₗ[R] (TauCeti.upperTriangle n → R) :=
  (halfVecLinearMap R n).comp (vecLinearEquiv R).symm.toLinearMap

@[simp, grind =]
theorem halfVecLinearMap_apply (P : Matrix (Fin n) (Fin n) R) :
    halfVecLinearMap R n P = halfVec P := rfl

@[simp, grind =]
theorem symmMatLinearMap_apply (v : TauCeti.upperTriangle n → R) :
    symmMatLinearMap R n v = symmMat v := rfl

@[simp]
theorem mem_symmMatSubmodule {P : Matrix (Fin n) (Fin n) R} :
    P ∈ symmMatSubmodule R n ↔ P.IsSymm := Iff.rfl

@[simp, grind =]
theorem halfVecLinearEquiv_apply (P : symmMatSubmodule R n) :
    halfVecLinearEquiv R n P = halfVec P.val := rfl

@[simp, grind =]
theorem halfVecLinearEquiv_symm_apply (v : TauCeti.upperTriangle n → R) :
    ((halfVecLinearEquiv R n).symm v : Matrix (Fin n) (Fin n) R) = symmMat v := rfl

@[simp, grind =]
theorem duplicationLinearMap_apply (v : TauCeti.upperTriangle n → R) :
    duplicationLinearMap R n v = (symmMat v).vec := by
  change (vecLinearEquiv R) (symmMat v) = (symmMat v).vec
  rw [vecLinearEquiv_apply]

@[simp, grind =]
theorem eliminationLinearMap_apply (w : Fin n × Fin n → R) :
    eliminationLinearMap R n w = halfVec ((vecLinearEquiv R).symm w) := rfl

/-- Applying `PaperLib.Matrix.eliminationLinearMap` to `P.vec` extracts `halfVec P`. -/
theorem eliminationLinearMap_vec (P : Matrix (Fin n) (Fin n) R) :
    eliminationLinearMap R n P.vec = halfVec P := by
  rw [eliminationLinearMap_apply, vecLinearEquiv_symm_vec]

/-- On symmetric `P`, applying `PaperLib.Matrix.duplicationLinearMap` to `halfVec P` yields
`P.vec`. -/
theorem duplicationLinearMap_halfVec {P : Matrix (Fin n) (Fin n) R} (hP : P.IsSymm) :
    duplicationLinearMap R n (halfVec P) = P.vec := by
  rw [duplicationLinearMap_apply, symmMat_halfVec hP]

/-- Left-inverse identity for elimination and duplication: `E_n ∘ D_n = id`. -/
@[simp]
theorem elimination_comp_duplication :
    (eliminationLinearMap R n).comp (duplicationLinearMap R n) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp

/-- Pointwise form of `PaperLib.Matrix.elimination_comp_duplication`. -/
theorem eliminationLinearMap_duplicationLinearMap (v : TauCeti.upperTriangle n → R) :
    eliminationLinearMap R n (duplicationLinearMap R n v) = v := by
  simp

end HalfVecLinearMaps

/-! ### 2. Quadratic Regressor Vector -/

section QuadVec

/-- Quadratic regressor vector `vecv(x) : TauCeti.upperTriangle n → R` with entries
`x i * x i` on the diagonal (`i = j`) and `2 * (x i * x j)` strictly above the diagonal (`i < j`).
-/
@[expose]
def quadVec {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) : TauCeti.upperTriangle n → R :=
  fun ij ↦ if ij.val.1 = ij.val.2 then x ij.val.1 * x ij.val.1 else 2 * (x ij.val.1 * x ij.val.2)

/-- Definitional expansion of `PaperLib.Matrix.quadVec`. -/
theorem quadVec_def {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) :
    quadVec x =
      fun ij ↦ if ij.val.1 =
          ij.val.2 then x ij.val.1 * x ij.val.1 else 2 * (x ij.val.1 * x ij.val.2) := rfl

@[grind =]
theorem quadVec_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R)
    (ij : TauCeti.upperTriangle n) :
    quadVec x ij =
      if ij.val.1 = ij.val.2 then x ij.val.1 * x ij.val.1 else 2 * (x ij.val.1 * x ij.val.2) := rfl

private def upperTriangleSplitEquiv (n : ℕ) :
    Fin n ⊕ {ij : Fin n × Fin n // ij.1 < ij.2} ≃ TauCeti.upperTriangle n where
  toFun
    | Sum.inl i => ⟨(i, i), le_rfl⟩
    | Sum.inr ij => ⟨ij.val, ij.property.le⟩
  invFun ij :=
    if h : ij.val.1 = ij.val.2 then Sum.inl ij.val.1
    else Sum.inr ⟨ij.val, lt_of_le_of_ne ij.property h⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr ⟨⟨i, j⟩, hij⟩ => by simp [hij.ne]
  right_inv ij := by
    rcases ij with ⟨⟨i, j⟩, hij⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl

private lemma sum_prod_symm_eq_diag_add_two_mul_strictUpper {n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → Fin n → R) (hf : ∀ i j : Fin n, f j i = f i j) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        2 * ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, f ij.val.1 ij.val.2 := by
  rw [show (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ p : Fin n × Fin n, f p.1 p.2 from
      (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ f p.1 p.2)).symm]
  let e : (Fin n ⊕ {ij : Fin n × Fin n // ij.1 < ij.2}) ⊕
      {ij : Fin n × Fin n // ij.1 < ij.2} ≃ Fin n × Fin n :=
    { toFun
        | Sum.inl (Sum.inl i) => (i, i)
        | Sum.inl (Sum.inr ij) => ij.val
        | Sum.inr ij => (ij.val.2, ij.val.1)
      invFun p :=
        if h : p.1 = p.2 then Sum.inl (Sum.inl p.1)
        else if hlt : p.1 < p.2 then Sum.inl (Sum.inr ⟨p, hlt⟩)
        else Sum.inr ⟨(p.2, p.1), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩
      left_inv
        | Sum.inl (Sum.inl i) => by simp
        | Sum.inl (Sum.inr ⟨⟨i, j⟩, hij⟩) => by simp [hij.ne, hij]
        | Sum.inr ⟨⟨i, j⟩, hij⟩ => by simp [hij.ne', not_lt.mpr hij.le]
      right_inv p := by
        rcases p with ⟨i, j⟩
        dsimp only
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt.ne, hlt]
        · simp
        · simp [hgt.ne', not_lt.mpr hgt.le] }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hswap : (∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, f ij.val.2 ij.val.1) =
      ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, f ij.val.1 ij.val.2 :=
    Finset.sum_congr rfl fun ij _ ↦ hf ij.val.1 ij.val.2
  simp only [e, Equiv.coe_fn_mk]
  rw [hswap, two_mul, add_assoc]

/-- Quadratic-form pairing identity: for every symmetric matrix `P : Matrix (Fin n) (Fin n) R` over
a commutative semiring `R` and every vector `x : Fin n → R`,
`quadVec x ⬝ᵥ halfVec P = x ⬝ᵥ (P *ᵥ x)`. -/
theorem dotProduct_quadVec_halfVec {n : ℕ} {R : Type*} [CommSemiring R]
    {P : Matrix (Fin n) (Fin n) R} (hP : P.IsSymm) (x : Fin n → R) :
    quadVec x ⬝ᵥ halfVec P = x ⬝ᵥ (P *ᵥ x) := by
  have hlhs : quadVec x ⬝ᵥ halfVec P =
      (∑ i : Fin n, x i * (P i i * x i)) +
        2 * ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
          x ij.val.1 * (P ij.val.1 ij.val.2 * x ij.val.2) := by
    rw [dotProduct, ← Equiv.sum_comp (upperTriangleSplitEquiv n), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [upperTriangleSplitEquiv, Equiv.coe_fn_mk, quadVec_apply, halfVec_apply,
        ↓reduceIte]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
      simp only [upperTriangleSplitEquiv, Equiv.coe_fn_mk, quadVec_apply, halfVec_apply,
        hij.ne, ↓reduceIte]
      ring
  have hrhs : x ⬝ᵥ (P *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, x i * (P i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hlhs, hrhs]
  symm
  refine sum_prod_symm_eq_diag_add_two_mul_strictUpper (fun i j ↦ x i * (P i j * x j)) ?_
  intro i j
  rw [hP.apply]
  ring

end QuadVec

/-! ### 3. Kronecker Vectorization of Closed-Loop Lyapunov Terms -/

section KroneckerVectorization

/-- Kronecker-sum vectorization of the continuous Lyapunov operator `P ↦ Aᵀ * P + P * A`. -/
theorem vec_transpose_mul_add_mul {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A P : Matrix n n R) :
    (Aᵀ * P + P * A).vec =
      (((1 : Matrix n n R) ⊗ₖ Aᵀ) + (Aᵀ ⊗ₖ (1 : Matrix n n R))) *ᵥ P.vec := by
  have h1 : (Aᵀ * P).vec = ((1 : Matrix n n R) ⊗ₖ Aᵀ) *ᵥ P.vec :=
    vec_mul_eq_mulVec Aᵀ P
  have h2 : (P * A).vec = (Aᵀ ⊗ₖ (1 : Matrix n n R)) *ᵥ P.vec := by
    rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose]
  rw [vec_add, add_mulVec, h1, h2]

private lemma swapOne_mulVec_vec {p n R : Type*} [Semiring R] [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] (X : Matrix p n R) :
    ((1 : Matrix (p × n) (p × n) R).submatrix id Prod.swap) *ᵥ X.vec = Xᵀ.vec := by
  ext ⟨a, b⟩
  rw [mulVec, dotProduct, Fintype.sum_eq_single (b, a)]
  · rw [Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk, Matrix.one_apply_eq, one_mul]
    rfl
  · intro q hq
    have hne : (a, b) ≠ q.swap := fun h ↦ hq (by simpa using congrArg Prod.swap h.symm)
    simp [Matrix.submatrix_apply, hne]

/-- Kronecker vectorization of the symmetric control-feedback Lyapunov term
`Kᵀ * B₁ᵀ * P + P * B₁ * K` in terms of `(B₁ᵀ * P).vec`. -/
theorem vec_controlFeedback_symm {n p R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {P : Matrix n n R} (hP : P.IsSymm)
    (B₁ : Matrix n p R) (K : Matrix p n R) :
    (Kᵀ * B₁ᵀ * P + P * B₁ * K).vec =
      (((1 : Matrix n n R) ⊗ₖ Kᵀ) +
        (Kᵀ ⊗ₖ (1 : Matrix n n R)) *
          ((1 : Matrix (p × n) (p × n) R).submatrix id Prod.swap)) *ᵥ
        (B₁ᵀ * P).vec := by
  have h1 : (Kᵀ * B₁ᵀ * P).vec = ((1 : Matrix n n R) ⊗ₖ Kᵀ) *ᵥ (B₁ᵀ * P).vec := by
    rw [Matrix.mul_assoc, vec_mul_eq_mulVec]
  have hPB : (B₁ᵀ * P)ᵀ = P * B₁ := by
    rw [transpose_mul, hP.eq, transpose_transpose]
  have h2 : (P * B₁ * K).vec =
      ((Kᵀ ⊗ₖ (1 : Matrix n n R)) *
        ((1 : Matrix (p × n) (p × n) R).submatrix id Prod.swap)) *ᵥ (B₁ᵀ * P).vec := by
    calc (P * B₁ * K).vec
        = ((1 : Matrix n n R) * (B₁ᵀ * P)ᵀ * Kᵀᵀ).vec := by
            rw [hPB, Matrix.one_mul, transpose_transpose]
      _ = (Kᵀ ⊗ₖ (1 : Matrix n n R)) *ᵥ (B₁ᵀ * P)ᵀ.vec :=
            (kronecker_mulVec_vec _ _ _).symm
      _ = (Kᵀ ⊗ₖ (1 : Matrix n n R)) *ᵥ
            (((1 : Matrix (p × n) (p × n) R).submatrix id Prod.swap) *ᵥ (B₁ᵀ * P).vec) := by
          rw [swapOne_mulVec_vec]
      _ = ((Kᵀ ⊗ₖ (1 : Matrix n n R)) *
            ((1 : Matrix (p × n) (p × n) R).submatrix id Prod.swap)) *ᵥ (B₁ᵀ * P).vec := by
          rw [mulVec_mulVec]
  rw [vec_add, add_mulVec, h1, h2]

/-- Kronecker vectorization of the disturbance-feedback Lyapunov term
`Lᵀ * B₂ᵀ * P + P * B₂ * L` in terms of `P.vec`. -/
theorem vec_disturbFeedback_symm {n q R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [Fintype q] (P : Matrix n n R) (B₂ : Matrix n q R) (L : Matrix q n R) :
    (Lᵀ * B₂ᵀ * P + P * B₂ * L).vec =
      (((1 : Matrix n n R) ⊗ₖ (Lᵀ * B₂ᵀ)) + ((Lᵀ * B₂ᵀ) ⊗ₖ (1 : Matrix n n R))) *ᵥ P.vec := by
  have h1 : (Lᵀ * B₂ᵀ * P).vec = ((1 : Matrix n n R) ⊗ₖ (Lᵀ * B₂ᵀ)) *ᵥ P.vec :=
    vec_mul_eq_mulVec (Lᵀ * B₂ᵀ) P
  have h2 : (P * B₂ * L).vec = ((Lᵀ * B₂ᵀ) ⊗ₖ (1 : Matrix n n R)) *ᵥ P.vec := by
    rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_mul, transpose_transpose,
      transpose_transpose, Matrix.mul_assoc]
  rw [vec_add, add_mulVec, h1, h2]

end KroneckerVectorization

/-! ### 4. Data-Driven Closed-Loop Operator `upsilonLinearMap` and Hurwitz Invertibility -/

section UpsilonOperator

/-- Data-driven closed-loop Lyapunov linear operator
`Υ(K, L) : (TauCeti.upperTriangle n → R) →ₗ[R] (TauCeti.upperTriangle n → R)` assembled from
regression operators `Φ₁` and `Φ₂`, disturbance input matrix `B₂`, control gain `K`, and
disturbance gain `L`. -/
@[expose]
def upsilonLinearMap {n : ℕ} {p q R : Type*} [CommRing R] [Fintype p] [DecidableEq p] [Fintype q]
    (Φ₁ : (TauCeti.upperTriangle n → R) →ₗ[R] (TauCeti.upperTriangle n → R))
    (Φ₂ : (TauCeti.upperTriangle n → R) →ₗ[R] (Fin n × p → R))
    (B₂ : Matrix (Fin n) q R) (K : Matrix p (Fin n) R) (L : Matrix q (Fin n) R) :
    (TauCeti.upperTriangle n → R) →ₗ[R] (TauCeti.upperTriangle n → R) :=
  Φ₁
    - (eliminationLinearMap R n).comp
        ((((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Kᵀ +
            (Kᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) *
              ((1 : Matrix (p × Fin n) (p × Fin n) R).submatrix id Prod.swap)).mulVecLin).comp
          Φ₂)
    + (eliminationLinearMap R n).comp
        ((((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ (Lᵀ * B₂ᵀ) +
            ((Lᵀ * B₂ᵀ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R))).mulVecLin).comp
          (duplicationLinearMap R n))

/-- Definitional expansion of `PaperLib.Matrix.upsilonLinearMap`. -/
theorem upsilonLinearMap_def {n : ℕ} {p q R : Type*} [CommRing R] [Fintype p] [DecidableEq p]
    [Fintype q]
    (Φ₁ : (TauCeti.upperTriangle n → R) →ₗ[R] (TauCeti.upperTriangle n → R))
    (Φ₂ : (TauCeti.upperTriangle n → R) →ₗ[R] (Fin n × p → R))
    (B₂ : Matrix (Fin n) q R) (K : Matrix p (Fin n) R) (L : Matrix q (Fin n) R) :
    upsilonLinearMap Φ₁ Φ₂ B₂ K L =
      Φ₁
        - (eliminationLinearMap R n).comp
            ((((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Kᵀ +
                (Kᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) *
                  ((1 : Matrix (p × Fin n) (p × Fin n) R).submatrix id Prod.swap)).mulVecLin).comp
              Φ₂)
        + (eliminationLinearMap R n).comp
            ((((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ (Lᵀ * B₂ᵀ) +
                ((Lᵀ * B₂ᵀ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R))).mulVecLin).comp
              (duplicationLinearMap R n)) := rfl

private lemma isSymm_transpose_mul_add_mul {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) {P : Matrix (Fin n) (Fin n) R} (hP : P.IsSymm) :
    (Mᵀ * P + P * M).IsSymm := by
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP.eq, add_comm]

/-- Action of `PaperLib.Matrix.upsilonLinearMap` on `halfVec P`: whenever `P` is symmetric and
`Φ₁, Φ₂` satisfy the regression identities at `halfVec P`,
`upsilonLinearMap Φ₁ Φ₂ B₂ K L (halfVec P)` equals
`halfVec ((A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L))`. -/
theorem upsilonLinearMap_halfVec_eq {n : ℕ} {p q R : Type*} [CommRing R] [Fintype p]
    [DecidableEq p] [Fintype q]
    {Φ₁ : (TauCeti.upperTriangle n → R) →ₗ[R] (TauCeti.upperTriangle n → R)}
    {Φ₂ : (TauCeti.upperTriangle n → R) →ₗ[R] (Fin n × p → R)}
    {A : Matrix (Fin n) (Fin n) R} {B₁ : Matrix (Fin n) p R} {B₂ : Matrix (Fin n) q R}
    {K : Matrix p (Fin n) R} {L : Matrix q (Fin n) R} {P : Matrix (Fin n) (Fin n) R}
    (hP : P.IsSymm)
    (hΦ₁ : Φ₁ (halfVec P) = halfVec (Aᵀ * P + P * A))
    (hΦ₂ : Φ₂ (halfVec P) = (B₁ᵀ * P).vec) :
    upsilonLinearMap Φ₁ Φ₂ B₂ K L (halfVec P) =
      halfVec ((A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L)) := by
  have hctrl :
      eliminationLinearMap R n
          (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Kᵀ +
            (Kᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) *
              ((1 : Matrix (p × Fin n) (p × Fin n) R).submatrix id Prod.swap)) *ᵥ
            Φ₂ (halfVec P)) =
        halfVec (Kᵀ * B₁ᵀ * P + P * B₁ * K) := by
    rw [hΦ₂, ← vec_controlFeedback_symm hP B₁ K, eliminationLinearMap_vec]
  have hdist :
      eliminationLinearMap R n
          (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ (Lᵀ * B₂ᵀ) +
            ((Lᵀ * B₂ᵀ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R))) *ᵥ
            duplicationLinearMap R n (halfVec P)) =
        halfVec (Lᵀ * B₂ᵀ * P + P * B₂ * L) := by
    rw [duplicationLinearMap_halfVec R n hP, ← vec_disturbFeedback_symm P B₂ L,
      eliminationLinearMap_vec]
  have hmat :
      (A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) =
        (Aᵀ * P + P * A) - (Kᵀ * B₁ᵀ * P + P * B₁ * K) + (Lᵀ * B₂ᵀ * P + P * B₂ * L) := by
    simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  simp only [upsilonLinearMap_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    mulVecLin_apply]
  rw [hΦ₁, hctrl, hdist, ← halfVec_sub, ← halfVec_add, hmat]

/-- Equivalence between the symmetric closed-loop Lyapunov equation
`(A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) + S = 0` and the linear equation
`upsilonLinearMap Φ₁ Φ₂ B₂ K L (halfVec P) = -halfVec S`. -/
theorem upsilonLinearMap_halfVec_eq_neg_iff {n : ℕ} {p q R : Type*} [CommRing R] [Fintype p]
    [DecidableEq p] [Fintype q]
    {Φ₁ : (TauCeti.upperTriangle n → R) →ₗ[R] (TauCeti.upperTriangle n → R)}
    {Φ₂ : (TauCeti.upperTriangle n → R) →ₗ[R] (Fin n × p → R)}
    {A : Matrix (Fin n) (Fin n) R} {B₁ : Matrix (Fin n) p R} {B₂ : Matrix (Fin n) q R}
    {K : Matrix p (Fin n) R} {L : Matrix q (Fin n) R} {P S : Matrix (Fin n) (Fin n) R}
    (hP : P.IsSymm) (hS : S.IsSymm)
    (hΦ₁ : Φ₁ (halfVec P) = halfVec (Aᵀ * P + P * A))
    (hΦ₂ : Φ₂ (halfVec P) = (B₁ᵀ * P).vec) :
    (A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) + S = 0 ↔
      upsilonLinearMap Φ₁ Φ₂ B₂ K L (halfVec P) = -halfVec S := by
  rw [upsilonLinearMap_halfVec_eq hP hΦ₁ hΦ₂, ← halfVec_neg,
    halfVec_inj_of_isSymm (isSymm_transpose_mul_add_mul _ hP) hS.neg, add_eq_zero_iff_eq_neg]

/-- **Hurwitz invertibility of `PaperLib.Matrix.upsilonLinearMap`**: over `ℝ`, if
`A - B₁ * K + B₂ * L` is Hurwitz stable and `Φ₁, Φ₂` satisfy the regression identities for all
symmetric matrices `P`, then `upsilonLinearMap Φ₁ Φ₂ B₂ K L` is bijective. -/
theorem bijective_upsilonLinearMap_of_isHurwitzStable {n : ℕ} {p q : Type*} [Fintype p]
    [DecidableEq p] [Fintype q]
    {Φ₁ : (TauCeti.upperTriangle n → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle n → ℝ)}
    {Φ₂ : (TauCeti.upperTriangle n → ℝ) →ₗ[ℝ] (Fin n × p → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin n) p ℝ} {B₂ : Matrix (Fin n) q ℝ}
    {K : Matrix p (Fin n) ℝ} {L : Matrix q (Fin n) ℝ}
    (hHurw : (A - B₁ * K + B₂ * L).IsHurwitzStable)
    (hΦ₁ : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm → Φ₁ (halfVec P) = halfVec (Aᵀ * P + P * A))
    (hΦ₂ : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm → Φ₂ (halfVec P) = (B₁ᵀ * P).vec) :
    Function.Bijective (upsilonLinearMap Φ₁ Φ₂ B₂ K L) := by
  have hinj : Function.Injective (upsilonLinearMap Φ₁ Φ₂ B₂ K L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let P : Matrix (Fin n) (Fin n) ℝ := symmMat v
    have hP : P.IsSymm := isSymm_symmMat v
    have hvP : halfVec P = v := halfVec_symmMat v
    have hlyapVec : halfVec ((A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L)) = 0 := by
      rw [← upsilonLinearMap_halfVec_eq hP (hΦ₁ P hP) (hΦ₂ P hP), hvP, hv]
    have hlyap : (A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) = 0 := by
      rw [← halfVec_zero] at hlyapVec
      exact (halfVec_inj_of_isSymm (isSymm_transpose_mul_add_mul _ hP) isSymm_zero).mp hlyapVec
    have hP0 : P = 0 := by
      refine hHurw.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero ?_
      simpa only [transpose_transpose] using hlyap
    rw [← hvP, hP0, halfVec_zero]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Explicit inverse formula for any symmetric solution `P` of the closed-loop Lyapunov equation
under Hurwitz stability: `halfVec P = -(e.symm (halfVec S))` where
`e = LinearEquiv.ofBijective (upsilonLinearMap Φ₁ Φ₂ B₂ K L) ...`. -/
theorem halfVec_eq_neg_symm_upsilonLinearMap {n : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q]
    {Φ₁ : (TauCeti.upperTriangle n → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle n → ℝ)}
    {Φ₂ : (TauCeti.upperTriangle n → ℝ) →ₗ[ℝ] (Fin n × p → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin n) p ℝ} {B₂ : Matrix (Fin n) q ℝ}
    {K : Matrix p (Fin n) ℝ} {L : Matrix q (Fin n) ℝ} {P S : Matrix (Fin n) (Fin n) ℝ}
    (hHurw : (A - B₁ * K + B₂ * L).IsHurwitzStable)
    (hΦ₁ : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → Φ₁ (halfVec M) = halfVec (Aᵀ * M + M * A))
    (hΦ₂ : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → Φ₂ (halfVec M) = (B₁ᵀ * M).vec)
    (hP : P.IsSymm) (hS : S.IsSymm)
    (hEq : (A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) + S = 0) :
    halfVec P =
      -((LinearEquiv.ofBijective (upsilonLinearMap Φ₁ Φ₂ B₂ K L)
        (bijective_upsilonLinearMap_of_isHurwitzStable hHurw hΦ₁ hΦ₂)).symm (halfVec S)) := by
  let e := LinearEquiv.ofBijective (upsilonLinearMap Φ₁ Φ₂ B₂ K L)
    (bijective_upsilonLinearMap_of_isHurwitzStable hHurw hΦ₁ hΦ₂)
  have heq : e (halfVec P) = -halfVec S :=
    (upsilonLinearMap_halfVec_eq_neg_iff hP hS (hΦ₁ P hP) (hΦ₂ P hP)).mp hEq
  calc halfVec P = e.symm (e (halfVec P)) := (e.symm_apply_apply _).symm
    _ = e.symm (-halfVec S) := congrArg e.symm heq
    _ = -(e.symm (halfVec S)) := map_neg e.symm _

/-- Existence and uniqueness of the symmetric closed-loop Lyapunov solution via
`PaperLib.Matrix.upsilonLinearMap` under Hurwitz stability, together with its explicit
negated-inverse representation `halfVec P = -(e.symm (halfVec S))`. -/
theorem existsUnique_symm_closedLoopLyapunov_of_isHurwitzStable {n : ℕ} {p q : Type*} [Fintype p]
    [DecidableEq p] [Fintype q]
    {Φ₁ : (TauCeti.upperTriangle n → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle n → ℝ)}
    {Φ₂ : (TauCeti.upperTriangle n → ℝ) →ₗ[ℝ] (Fin n × p → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin n) p ℝ} {B₂ : Matrix (Fin n) q ℝ}
    {K : Matrix p (Fin n) ℝ} {L : Matrix q (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hHurw : (A - B₁ * K + B₂ * L).IsHurwitzStable)
    (hΦ₁ : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → Φ₁ (halfVec M) = halfVec (Aᵀ * M + M * A))
    (hΦ₂ : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → Φ₂ (halfVec M) = (B₁ᵀ * M).vec)
    (hS : S.IsSymm) :
    ∃! P : Matrix (Fin n) (Fin n) ℝ,
      P.IsSymm ∧ (A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) + S = 0 ∧
        halfVec P =
          -((LinearEquiv.ofBijective (upsilonLinearMap Φ₁ Φ₂ B₂ K L)
            (bijective_upsilonLinearMap_of_isHurwitzStable hHurw hΦ₁ hΦ₂)).symm (halfVec S)) := by
  let e := LinearEquiv.ofBijective (upsilonLinearMap Φ₁ Φ₂ B₂ K L)
    (bijective_upsilonLinearMap_of_isHurwitzStable hHurw hΦ₁ hΦ₂)
  let P₀ : Matrix (Fin n) (Fin n) ℝ := symmMat (-(e.symm (halfVec S)))
  have hP₀ : P₀.IsSymm := isSymm_symmMat _
  have hhalfP₀ : halfVec P₀ = -(e.symm (halfVec S)) := halfVec_symmMat _
  have hEq₀ : (A - B₁ * K + B₂ * L)ᵀ * P₀ + P₀ * (A - B₁ * K + B₂ * L) + S = 0 := by
    rw [upsilonLinearMap_halfVec_eq_neg_iff hP₀ hS (hΦ₁ P₀ hP₀) (hΦ₂ P₀ hP₀), hhalfP₀]
    change e (-(e.symm (halfVec S))) = -halfVec S
    rw [map_neg, e.apply_symm_apply]
  refine ⟨P₀, ⟨hP₀, hEq₀, hhalfP₀⟩, ?_⟩
  rintro P ⟨hP, hEq, -⟩
  have hhalfP := halfVec_eq_neg_symm_upsilonLinearMap hHurw hΦ₁ hΦ₂ hP hS hEq
  exact (halfVec_inj_of_isSymm hP hP₀).mp (hhalfP.trans hhalfP₀.symm)

end UpsilonOperator

/-! ### 5. Concrete `Fin 2` Witness -/

section FinTwoWitness

/-- Open-loop `Fin 2` drift matrix `[[-2, 1], [0, -1]]` for the symmetric-vectorization witness. -/
private def symmVecWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1

/-- Single-input control channel `[[0], [1]]` for the `Fin 2` witness. -/
private def symmVecWitnessB1 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 0 | 1, 0 => 1

/-- Single-channel disturbance input `[[1], [0]]` for the `Fin 2` witness. -/
private def symmVecWitnessB2 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 0

/-- State-feedback control gain `[[1, 1]]` for the `Fin 2` witness. -/
private def symmVecWitnessK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1

/-- State-feedback disturbance gain `[[1, 0]]` for the `Fin 2` witness. -/
private def symmVecWitnessL : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0

/-- Symmetric positive-definite `Fin 2` witness matrix `[[2, 1], [1, 3]]`. -/
private def symmVecWitnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 3

/-- Symmetric stage-cost matrix `[[6, 4], [4, 10]]` solving the witness closed-loop Lyapunov
equation with `symmVecWitnessP`. -/
private def symmVecWitnessS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 6 | 0, 1 => 4 | 1, 0 => 4 | 1, 1 => 10

/-- Concrete `Fin 2` state vector `(3, -2)` for the quadratic-regressor witness. -/
private def symmVecWitnessX : Fin 2 → ℝ
  | 0 => 3
  | 1 => -2

/-- Canonical open-loop Lyapunov regression operator `Φ₁` on `TauCeti.upperTriangle 2 → ℝ` for
`symmVecWitnessA`. -/
private def symmVecWitnessPhi1 :
    (TauCeti.upperTriangle 2 → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle 2 → ℝ) :=
  (halfVecLinearMap ℝ 2).comp
    ((mulLeftLinearMap (Fin 2) ℝ symmVecWitnessAᵀ +
      mulRightLinearMap (Fin 2) ℝ symmVecWitnessA).comp (symmMatLinearMap ℝ 2))

/-- Canonical control-input regression operator `Φ₂` on `TauCeti.upperTriangle 2 → ℝ` for
`symmVecWitnessB1`. -/
private def symmVecWitnessPhi2 : (TauCeti.upperTriangle 2 → ℝ) →ₗ[ℝ] (Fin 2 × Fin 1 → ℝ) :=
  (vecLinearEquiv ℝ).toLinearMap.comp
    ((mulLeftLinearMap (Fin 2) ℝ symmVecWitnessB1ᵀ).comp (symmMatLinearMap ℝ 2))

private lemma isSymm_symmVecWitnessP : symmVecWitnessP.IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma isSymm_symmVecWitnessS : symmVecWitnessS.IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma symmVecWitnessPhi1_halfVec (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsSymm) :
    symmVecWitnessPhi1 (halfVec M) = halfVec (symmVecWitnessAᵀ * M + M * symmVecWitnessA) := by
  simp [symmVecWitnessPhi1, symmMat_halfVec hM]

private lemma symmVecWitnessPhi2_halfVec (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsSymm) :
    symmVecWitnessPhi2 (halfVec M) = (symmVecWitnessB1ᵀ * M).vec := by
  simp only [symmVecWitnessPhi2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mulLeftLinearMap_apply, symmMatLinearMap_apply, symmMat_halfVec hM]
  rw [vecLinearEquiv_apply]

private lemma isHurwitzStable_symmVecWitnessAcl :
    (symmVecWitnessA - symmVecWitnessB1 * symmVecWitnessK +
      symmVecWitnessB2 * symmVecWitnessL).IsHurwitzStable := by
  rw [isHurwitzStable_fin_two_iff]
  constructor
  · simp [symmVecWitnessA, symmVecWitnessB1, symmVecWitnessB2, symmVecWitnessK, symmVecWitnessL,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [symmVecWitnessA, symmVecWitnessB1, symmVecWitnessB2, symmVecWitnessK, symmVecWitnessL,
      Matrix.det_fin_two, Matrix.mul_apply]
    norm_num

private lemma symmVecWitness_lyapunov_eq :
    (symmVecWitnessA - symmVecWitnessB1 * symmVecWitnessK +
        symmVecWitnessB2 * symmVecWitnessL)ᵀ * symmVecWitnessP +
      symmVecWitnessP *
        (symmVecWitnessA - symmVecWitnessB1 * symmVecWitnessK +
          symmVecWitnessB2 * symmVecWitnessL) + symmVecWitnessS = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmVecWitnessA, symmVecWitnessB1, symmVecWitnessB2, symmVecWitnessK, symmVecWitnessL,
      symmVecWitnessP, symmVecWitnessS, Matrix.mul_apply, Function.swap, Fin.sum_univ_two] <;>
    norm_num

/-- Concrete `Fin 2` witness verifying `quadVec x ⬝ᵥ halfVec P = x ⬝ᵥ (P *ᵥ x) = 18`. -/
private theorem dotProduct_quadVec_halfVec_witness :
    quadVec symmVecWitnessX ⬝ᵥ halfVec symmVecWitnessP =
        symmVecWitnessX ⬝ᵥ (symmVecWitnessP *ᵥ symmVecWitnessX) ∧
      symmVecWitnessX ⬝ᵥ (symmVecWitnessP *ᵥ symmVecWitnessX) = 18 := by
  refine ⟨dotProduct_quadVec_halfVec isSymm_symmVecWitnessP symmVecWitnessX, ?_⟩
  simp [symmVecWitnessX, symmVecWitnessP, dotProduct, mulVec, Fin.sum_univ_two]
  norm_num

/-- Concrete `Fin 2` witness verifying `PaperLib.Matrix.upsilonLinearMap_halfVec_eq` on the
coupled plant. -/
private theorem upsilonLinearMap_halfVec_witness :
    upsilonLinearMap symmVecWitnessPhi1 symmVecWitnessPhi2 symmVecWitnessB2 symmVecWitnessK
        symmVecWitnessL (halfVec symmVecWitnessP) =
      halfVec
        ((symmVecWitnessA - symmVecWitnessB1 * symmVecWitnessK +
            symmVecWitnessB2 * symmVecWitnessL)ᵀ * symmVecWitnessP +
          symmVecWitnessP *
            (symmVecWitnessA - symmVecWitnessB1 * symmVecWitnessK +
              symmVecWitnessB2 * symmVecWitnessL)) :=
  upsilonLinearMap_halfVec_eq isSymm_symmVecWitnessP
    (symmVecWitnessPhi1_halfVec symmVecWitnessP isSymm_symmVecWitnessP)
    (symmVecWitnessPhi2_halfVec symmVecWitnessP isSymm_symmVecWitnessP)

/-- Concrete `Fin 2` witness verifying bijectivity of `PaperLib.Matrix.upsilonLinearMap` for a
Hurwitz closed-loop matrix. -/
private theorem bijective_upsilonLinearMap_witness :
    Function.Bijective
      (upsilonLinearMap symmVecWitnessPhi1 symmVecWitnessPhi2 symmVecWitnessB2 symmVecWitnessK
        symmVecWitnessL) :=
  bijective_upsilonLinearMap_of_isHurwitzStable isHurwitzStable_symmVecWitnessAcl
    symmVecWitnessPhi1_halfVec symmVecWitnessPhi2_halfVec

/-- Concrete `Fin 2` witness verifying the exact negated-inverse Lyapunov solution formula
`halfVec P = -(e.symm (halfVec S))`. -/
private theorem halfVec_symmVecWitnessP_eq_neg_symm :
    halfVec symmVecWitnessP =
      -((LinearEquiv.ofBijective
        (upsilonLinearMap symmVecWitnessPhi1 symmVecWitnessPhi2 symmVecWitnessB2 symmVecWitnessK
          symmVecWitnessL)
        bijective_upsilonLinearMap_witness).symm (halfVec symmVecWitnessS)) :=
  halfVec_eq_neg_symm_upsilonLinearMap isHurwitzStable_symmVecWitnessAcl
    symmVecWitnessPhi1_halfVec symmVecWitnessPhi2_halfVec
    isSymm_symmVecWitnessP isSymm_symmVecWitnessS symmVecWitness_lyapunov_eq

end FinTwoWitness

end PaperLib.Matrix
