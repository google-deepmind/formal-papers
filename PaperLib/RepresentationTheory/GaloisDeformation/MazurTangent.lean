module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
public import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polarized Matrix Submodules, Tangent Excess, and Mazur Reduced Tangent Spaces

This module develops the linear-algebraic and local-algebraic foundations of Mazur's presentation
theory for Galois deformation rings and the Clozel–Harris–Taylor theory of odd polarized Galois
deformations:

1. **Symplectic $\mathrm{GL}_2$ conjugation and bilinear matrix submodules**: the standard
   $2 \times 2$ alternating matrix `Matrix.symplecticFinTwo` ($J_2 \in \mathrm{GL}_2(A)$), the
   universal identity $M^T J_2 M = (\det M) J_2$ and scalar-multiplier characterization, the
   symmetric and skew-symmetric matrix submodules `Matrix.symmSubmodule` and
   `Matrix.skewSymmSubmodule` at natural index and coefficient generality, upper-triangular and
   strictly upper-triangular coordinate equivalences over arbitrary linear orders (reusing
   `Matrix.ofStrictUpper` from `TauCeti`), bridges to `selfAdjointMatricesSubmodule` and
   `skewAdjointMatricesSubmodule`, free finite-rank formulas, and the transpose-involution direct
   sum $\mathfrak{so}_n(A) \times \mathrm{Sym}_n(A) \simeq_A M_n(A)$ when $2 \in A^\times$.
2. **Clozel–Harris–Taylor odd polarized tangent excess**: the quantity
   `Matrix.polarizedTangentExcess` ($d \cdot m(m + 1) / 2 = d \cdot \binom{m + 1}{2}$) and Euler
   characteristic identities expressing the odd polarized tangent dimension $h^1$ in terms of the
   obstruction dimension $h^2$ and the symmetric matrix rank.
3. **Mazur reduced tangent spaces, cotangent presentations, and Artinian local algebras**: the
   reduced tangent module `Ideal.ReducedTangent` ($\mathrm{Hom}_k(I / I^2, k)$), contravariant
   pullbacks `Ideal.reducedTangentPullback`, cotangent surjectivity and relation-kernel formulas
   for surjective presentations, dual pullback injectivity onto the relation dual annihilator,
   Mazur's generator lower bound, and functorial specialization to morphisms in
   `TauCeti.Deformation.ArtinLocalAlg`.

## Main declarations

- `Matrix.symplecticFinTwo`, `Matrix.symplecticFinTwoGL`,
  `Matrix.transpose_mul_symplecticFinTwo_mul`,
  `Matrix.transpose_mul_symplecticFinTwo_mul_eq_smul_iff`,
  `Matrix.transpose_mul_symplecticFinTwo_mul_eq_self_iff`
- `Matrix.symmSubmodule`, `Matrix.symmUpperLinearEquiv`, `Matrix.finrank_symmSubmodule_fin`,
  `Matrix.finrank_symmSubmodule_fin_eq_choose`
- `Matrix.skewSymmSubmodule`, `Matrix.skewSymmStrictUpperLinearEquiv`,
  `Matrix.finrank_skewSymmSubmodule_fin`, `Matrix.finrank_skewSymmSubmodule_fin_eq_choose`
- `Matrix.symmSubmodule_eq_selfAdjointMatricesSubmodule_one`,
  `Matrix.skewSymmSubmodule_eq_skewAdjointMatricesSubmodule_one`,
  `Matrix.isCompl_skewSymmSubmodule_symmSubmodule`, `Matrix.skewSymmProdSymmLinearEquiv`,
  `Matrix.finrank_skewSymmSubmodule_add_finrank_symmSubmodule`
- `Matrix.polarizedTangentExcess`, `Matrix.polarizedTangentExcess_eq_mul_choose`,
  `Matrix.polarizedTangentExcess_eq_mul_finrank_symmSubmodule`,
  `Matrix.oddPolarizedTangent_eq_add_mul_finrank`, `Matrix.oddPolarizedTangent_eq_add_excess`,
  `Matrix.polarizedTangentExcess_le_of_euler`
- `Ideal.ReducedTangent`, `Ideal.reducedTangentPullback`,
  `Ideal.mapCotangent_surjective_of_surjective`, `Ideal.ker_mapCotangent_eq_of_surjective`,
  `Ideal.reducedTangentPullback_injective_of_surjective`,
  `Ideal.range_reducedTangentPullback_eq_dualAnnihilator`, `Ideal.finrank_reducedTangent`,
  `Ideal.finrank_cotangent_eq_add_finrank_ker`,
  `Ideal.finrank_reducedTangent_le_finrank_cotangent`,
  `Ideal.polarizedTangentExcess_le_finrank_cotangent`
- `TauCeti.Deformation.ArtinLocalAlg.comap_maximalIdeal_hom`,
  `TauCeti.Deformation.ArtinLocalAlg.reducedTangentPullbackHom`,
  `TauCeti.Deformation.ArtinLocalAlg.reducedTangentPullbackHom_injective_of_surjective`
-/

@[expose] public section

namespace Matrix
/-! ### Standard $2 \times 2$ symplectic matrix and $\mathrm{GL}_2$ conjugation -/
section SymplecticFinTwo

/-- The standard $2 \times 2$ symplectic matrix $J_2 = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0
\end{smallmatrix}\bigr)$ over a commutative ring $A$. -/
def symplecticFinTwo (A : Type*) [CommRing A] : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0

variable {A : Type*} [CommRing A]

/-- The $(0, 0)$-entry of `Matrix.symplecticFinTwo` is $0$. -/
@[simp, grind =] theorem symplecticFinTwo_zero_zero : symplecticFinTwo A 0 0 = 0 := rfl

/-- The $(0, 1)$-entry of `Matrix.symplecticFinTwo` is $1$. -/
@[simp, grind =] theorem symplecticFinTwo_zero_one : symplecticFinTwo A 0 1 = 1 := rfl

/-- The $(1, 0)$-entry of `Matrix.symplecticFinTwo` is $-1$. -/
@[simp, grind =] theorem symplecticFinTwo_one_zero : symplecticFinTwo A 1 0 = -1 := rfl

/-- The $(1, 1)$-entry of `Matrix.symplecticFinTwo` is $0$. -/
@[simp, grind =] theorem symplecticFinTwo_one_one : symplecticFinTwo A 1 1 = 0 := rfl

/-- The transpose of `Matrix.symplecticFinTwo` equals its negative. -/
@[simp] theorem transpose_symplecticFinTwo : (symplecticFinTwo A)ᵀ = -symplecticFinTwo A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The square of `Matrix.symplecticFinTwo` in $M_2(A)$ equals $-1$. -/
@[simp]
theorem symplecticFinTwo_mul_symplecticFinTwo : symplecticFinTwo A * symplecticFinTwo A = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant of `Matrix.symplecticFinTwo` over any commutative ring $A$ equals $1$. -/
@[simp] theorem det_symplecticFinTwo : (symplecticFinTwo A).det = 1 := by
  simp [det_fin_two]

variable (A) in
/-- The standard $2 \times 2$ symplectic matrix $J_2$ as an element of $\mathrm{GL}_2(A)$ with
inverse $-J_2$. -/
def symplecticFinTwoGL : GL (Fin 2) A where
  val := symplecticFinTwo A
  inv := -symplecticFinTwo A
  val_inv := by rw [Matrix.mul_neg, symplecticFinTwo_mul_symplecticFinTwo, neg_neg]
  inv_val := by rw [Matrix.neg_mul, symplecticFinTwo_mul_symplecticFinTwo, neg_neg]

/-- The underlying matrix of `Matrix.symplecticFinTwoGL` is `Matrix.symplecticFinTwo`. -/
@[simp, grind =] theorem val_symplecticFinTwoGL :
    (symplecticFinTwoGL A : Matrix (Fin 2) (Fin 2) A) = symplecticFinTwo A := rfl

/-- The underlying matrix of `(Matrix.symplecticFinTwoGL A)⁻¹` is `-Matrix.symplecticFinTwo A`. -/
@[simp, grind =] theorem val_symplecticFinTwoGL_inv :
    (↑(symplecticFinTwoGL A)⁻¹ : Matrix (Fin 2) (Fin 2) A) = -symplecticFinTwo A := rfl

/-- Universal $2 \times 2$ symplectic identity: $M^T J_2 M = (\det M) J_2$ for every $M \in
M_2(A)$ over a commutative ring $A$. -/
theorem transpose_mul_symplecticFinTwo_mul (M : Matrix (Fin 2) (Fin 2) A) :
    Mᵀ * symplecticFinTwo A * M = M.det • symplecticFinTwo A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
        det_fin_two, Matrix.smul_apply, smul_eq_mul, symplecticFinTwo_zero_zero,
        symplecticFinTwo_zero_one, symplecticFinTwo_one_zero, symplecticFinTwo_one_one]
      ring

/-- Dual $2 \times 2$ symplectic identity: $M J_2 M^T = (\det M) J_2$ for every $M \in M_2(A)$
over a commutative ring $A$. -/
theorem mul_symplecticFinTwo_mul_transpose (M : Matrix (Fin 2) (Fin 2) A) :
    M * symplecticFinTwo A * Mᵀ = M.det • symplecticFinTwo A := by
  have h := transpose_mul_symplecticFinTwo_mul Mᵀ
  rwa [transpose_transpose, det_transpose] at h

/-- Over any commutative ring $A$, a matrix $M \in M_2(A)$ satisfies $M^T J_2 M = c \cdot J_2$ if
and only if $\det M = c$. -/
theorem transpose_mul_symplecticFinTwo_mul_eq_smul_iff (M : Matrix (Fin 2) (Fin 2) A) (c : A) :
    Mᵀ * symplecticFinTwo A * M = c • symplecticFinTwo A ↔ M.det = c := by
  rw [transpose_mul_symplecticFinTwo_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congr_fun (congr_fun h 0) 1

/-- Over any commutative ring $A$, $M^T J_2 M = J_2$ holds if and only if $\det M = 1$. -/
theorem transpose_mul_symplecticFinTwo_mul_eq_self_iff (M : Matrix (Fin 2) (Fin 2) A) :
    Mᵀ * symplecticFinTwo A * M = symplecticFinTwo A ↔ M.det = 1 := by
  simpa only [one_smul] using transpose_mul_symplecticFinTwo_mul_eq_smul_iff M 1

end SymplecticFinTwo
/-! ### Symmetric and skew-symmetric matrix submodules -/
section SymmSubmodule

/-- The $A$-submodule $\mathrm{Sym}_n(A) = \{X \in M_n(A) \mid X^T = X\}$ of symmetric $n \times
n$ matrices over a commutative semiring $A$. -/
def symmSubmodule (n A : Type*) [CommSemiring A] : Submodule A (Matrix n n A) where
  carrier := {X : Matrix n n A | Xᵀ = X}
  add_mem' {X Y} (hX : Xᵀ = X) (hY : Yᵀ = Y) :=
    (transpose_add X Y).trans (congrArg₂ (· + ·) hX hY)
  zero_mem' := transpose_zero
  smul_mem' c {X} (hX : Xᵀ = X) := (transpose_smul c X).trans (congrArg (c • ·) hX)

variable {n A : Type*} [CommSemiring A]

/-- A matrix $X \in M_n(A)$ belongs to `Matrix.symmSubmodule` if and only if $X^T = X$. -/
@[simp, grind =]
theorem mem_symmSubmodule_iff {X : Matrix n n A} : X ∈ symmSubmodule n A ↔ Xᵀ = X := Iff.rfl

/-- The identity matrix belongs to `Matrix.symmSubmodule` over any commutative semiring. -/
theorem one_mem_symmSubmodule [DecidableEq n] : (1 : Matrix n n A) ∈ symmSubmodule n A :=
  transpose_one

/-- Over any nontrivial commutative semiring $A$, the elementary matrix $E_{0,1} \in M_2(A)$ is
not symmetric. -/
theorem single_zero_one_notMem_symmSubmodule [Nontrivial A] :
    Matrix.single (0 : Fin 2) 1 (1 : A) ∉ symmSubmodule (Fin 2) A := by
  intro h
  have h01 := congr_fun (congr_fun (mem_symmSubmodule_iff.mp h) 0) 1
  simp at h01

end SymmSubmodule
section SymmUpperEquiv

/-- Over any commutative semiring $A$ and linearly ordered index type $n$, restriction to
upper-triangular index pairs $(i \le j)$ defines an $A$-linear equivalence $\mathrm{Sym}_n(A)
\simeq_A (\{p : n \times n \mid p.1 \le p.2\} \to A)$. -/
def symmUpperLinearEquiv (n A : Type*) [LinearOrder n] [CommSemiring A] :
    symmSubmodule n A ≃ₗ[A] ({p : n × n // p.1 ≤ p.2} → A) where
  toFun X p := X.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩, by
      rw [mem_symmSubmodule_iff]
      ext i j
      simp only [transpose_apply, of_apply]
      by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
      · obtain rfl : i = j := le_antisymm hij hji
        rfl
      · simp [hij, hji]
      · simp [hij, hji]
      · exact False.elim (hji (le_of_not_ge hij))⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [of_apply]
    split_ifs with hij
    · rfl
    · simpa [transpose_apply] using congr_fun (congr_fun X.property i) j
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [of_apply, hij]

variable {n A : Type*} [LinearOrder n] [CommSemiring A]

/-- Evaluating `Matrix.symmUpperLinearEquiv` at $X \in \mathrm{Sym}_n(A)$ reads the
upper-triangular entry $X_{p.1, p.2}$. -/
@[simp, grind =]
theorem symmUpperLinearEquiv_apply (X : symmSubmodule n A) (p : {p : n × n // p.1 ≤ p.2}) :
    symmUpperLinearEquiv n A X p = (X : Matrix n n A) p.val.1 p.val.2 := rfl

/-- For $i \le j$, the $(i, j)$-entry of `(Matrix.symmUpperLinearEquiv n A).symm f` equals
$f(i, j)$. -/
@[simp] theorem symmUpperLinearEquiv_symm_apply_le (f : {p : n × n // p.1 ≤ p.2} → A) {i j : n}
    (hij : i ≤ j) :
    ((symmUpperLinearEquiv n A).symm f : Matrix n n A) i j = f ⟨(i, j), hij⟩ := by
  change (Matrix.of fun a b ↦
    if h : a ≤ b then f ⟨(a, b), h⟩ else f ⟨(b, a), le_of_not_ge h⟩) i j = f ⟨(i, j), hij⟩
  simp [hij]

/-- For $j \le i$, the $(i, j)$-entry of `(Matrix.symmUpperLinearEquiv n A).symm f` equals
$f(j, i)$. -/
@[simp] theorem symmUpperLinearEquiv_symm_apply_ge (f : {p : n × n // p.1 ≤ p.2} → A) {i j : n}
    (hji : j ≤ i) :
    ((symmUpperLinearEquiv n A).symm f : Matrix n n A) i j = f ⟨(j, i), hji⟩ := by
  change (Matrix.of fun a b ↦
    if h : a ≤ b then f ⟨(a, b), h⟩ else f ⟨(b, a), le_of_not_ge h⟩) i j = f ⟨(j, i), hji⟩
  by_cases hij : i ≤ j
  · obtain rfl : i = j := le_antisymm hij hji
    simp
  · simp [hij]

end SymmUpperEquiv
section SkewSymmSubmodule

/-- The $A$-submodule $\mathfrak{so}_n(A) = \{X \in M_n(A) \mid X^T = -X\}$ of skew-symmetric $n
\times n$ matrices over a commutative ring $A$. -/
def skewSymmSubmodule (n A : Type*) [CommRing A] : Submodule A (Matrix n n A) where
  carrier := {X : Matrix n n A | Xᵀ = -X}
  add_mem' {X Y} (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :=
    (transpose_add X Y).trans (by rw [hX, hY, neg_add_rev, add_comm])
  zero_mem' := by simp
  smul_mem' c {X} (hX : Xᵀ = -X) := (transpose_smul c X).trans (by rw [hX, smul_neg])

variable {n A : Type*} [CommRing A]

/-- A matrix $X \in M_n(A)$ belongs to `Matrix.skewSymmSubmodule` if and only if $X^T = -X$. -/
@[simp, grind =]
theorem mem_skewSymmSubmodule_iff {X : Matrix n n A} : X ∈ skewSymmSubmodule n A ↔ Xᵀ = -X :=
  Iff.rfl

/-- The standard $2 \times 2$ symplectic matrix $J_2$ belongs to $\mathfrak{so}_2(A)$. -/
theorem symplecticFinTwo_mem_skewSymmSubmodule :
    symplecticFinTwo A ∈ skewSymmSubmodule (Fin 2) A := transpose_symplecticFinTwo

/-- Over any nontrivial commutative ring $A$, the elementary matrix $E_{0,1} \in M_2(A)$ is not
skew-symmetric. -/
theorem single_zero_one_notMem_skewSymmSubmodule [Nontrivial A] :
    Matrix.single (0 : Fin 2) 1 (1 : A) ∉ skewSymmSubmodule (Fin 2) A := by
  intro h
  have h01 := congr_fun (congr_fun (mem_skewSymmSubmodule_iff.mp h) 0) 1
  simp at h01

/-- Every skew-symmetric matrix over a commutative ring in which $2$ is a unit has zero diagonal
entries. -/
theorem skewSymmSubmodule_diag_eq_zero {X : Matrix n n A} (h2 : IsUnit (2 : A))
    (hX : X ∈ skewSymmSubmodule n A) (i : n) : X i i = 0 :=
  diag_eq_zero_of_transpose_eq_neg hX h2.eq_zero_of_add_self_eq_zero i

end SkewSymmSubmodule
section SkewSymmStrictUpperEquiv

/-- When $2 \in A^\times$ and $n$ is linearly ordered, restriction to strictly upper-triangular
entries $(i < j)$ gives an $A$-linear equivalence $\mathfrak{so}_n(A) \simeq_A (\{p : n \times n
\mid p.1 < p.2\} \to A)$ with inverse induced by `Matrix.ofStrictUpper`. -/
def skewSymmStrictUpperLinearEquiv (n : Type*) [LinearOrder n] {A : Type*} [CommRing A]
    (h2 : IsUnit (2 : A)) :
    skewSymmSubmodule n A ≃ₗ[A] ({p : n × n // p.1 < p.2} → A) where
  toFun X p := X.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨ofStrictUpper f, transpose_ofStrictUpper f⟩
  left_inv X := Subtype.ext <|
    ofStrictUpper_eq_of_transpose_eq_neg h2.eq_zero_of_add_self_eq_zero X.val X.property
  right_inv f := funext (ofStrictUpper_apply_of_lt f)

variable {n A : Type*} [LinearOrder n] [CommRing A]

/-- Evaluating `Matrix.skewSymmStrictUpperLinearEquiv` at $X \in \mathfrak{so}_n(A)$ reads the
strictly upper-triangular entry $X_{p.1, p.2}$. -/
@[simp, grind =] theorem skewSymmStrictUpperLinearEquiv_apply (h2 : IsUnit (2 : A))
    (X : skewSymmSubmodule n A) (p : {p : n × n // p.1 < p.2}) :
    skewSymmStrictUpperLinearEquiv n h2 X p = (X : Matrix n n A) p.val.1 p.val.2 := rfl

/-- For $i < j$, the $(i, j)$-entry of `(Matrix.skewSymmStrictUpperLinearEquiv n h2).symm f`
equals $f(i, j)$. -/
@[simp] theorem skewSymmStrictUpperLinearEquiv_symm_apply_lt (h2 : IsUnit (2 : A))
    (f : {p : n × n // p.1 < p.2} → A) {i j : n} (hij : i < j) :
    ((skewSymmStrictUpperLinearEquiv n h2).symm f : Matrix n n A) i j = f ⟨(i, j), hij⟩ :=
  ofStrictUpper_apply_of_lt f ⟨(i, j), hij⟩

/-- For $j < i$, the $(i, j)$-entry of `(Matrix.skewSymmStrictUpperLinearEquiv n h2).symm f`
equals $-f(j, i)$. -/
@[simp] theorem skewSymmStrictUpperLinearEquiv_symm_apply_gt (h2 : IsUnit (2 : A))
    (f : {p : n × n // p.1 < p.2} → A) {i j : n} (hji : j < i) :
    ((skewSymmStrictUpperLinearEquiv n h2).symm f : Matrix n n A) i j = -f ⟨(j, i), hji⟩ :=
  ofStrictUpper_apply_of_gt f ⟨(j, i), hji⟩

/-- Every diagonal entry of `(Matrix.skewSymmStrictUpperLinearEquiv n h2).symm f` vanishes. -/
@[simp] theorem skewSymmStrictUpperLinearEquiv_symm_apply_self (h2 : IsUnit (2 : A))
    (f : {p : n × n // p.1 < p.2} → A) (i : n) :
    ((skewSymmStrictUpperLinearEquiv n h2).symm f : Matrix n n A) i i = 0 :=
  ofStrictUpper_apply_diag f i

end SkewSymmStrictUpperEquiv
section AdjointBridge

/-- Over a commutative ring $A$ and finite decidable index type $n$, `Matrix.symmSubmodule`
coincides with `selfAdjointMatricesSubmodule` for the identity matrix $1 \in M_n(A)$. -/
theorem symmSubmodule_eq_selfAdjointMatricesSubmodule_one (n A : Type*) [Fintype n]
    [DecidableEq n] [CommRing A] :
    symmSubmodule n A = selfAdjointMatricesSubmodule (1 : Matrix n n A) := by
  ext X; simp [Matrix.IsSelfAdjoint, Matrix.IsAdjointPair]

/-- Over a commutative ring $A$ and finite decidable index type $n$, `Matrix.skewSymmSubmodule`
coincides with `skewAdjointMatricesSubmodule` for the identity matrix $1 \in M_n(A)$. -/
theorem skewSymmSubmodule_eq_skewAdjointMatricesSubmodule_one (n A : Type*) [Fintype n]
    [DecidableEq n] [CommRing A] :
    skewSymmSubmodule n A = skewAdjointMatricesSubmodule (1 : Matrix n n A) := by
  ext X; simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

end AdjointBridge
/-! ### Freeness, finiteness, triangular cardinalities, and free ranks -/
section FreeAndFinrank

/-- For any finite linearly ordered index type $n$ and commutative semiring $A$,
`Matrix.symmSubmodule` is a free $A$-module. -/
instance instModuleFreeSymmSubmodule (n A : Type*) [Finite n] [LinearOrder n] [CommSemiring A] :
    Module.Free A (symmSubmodule n A) :=
  let _ : Fintype n := Fintype.ofFinite n
  Module.Free.of_equiv (symmUpperLinearEquiv n A).symm

/-- For any finite linearly ordered index type $n$ and commutative semiring $A$,
`Matrix.symmSubmodule` is a finitely generated $A$-module. -/
instance instModuleFiniteSymmSubmodule (n A : Type*) [Finite n] [LinearOrder n] [CommSemiring A] :
    Module.Finite A (symmSubmodule n A) :=
  let _ : Fintype n := Fintype.ofFinite n
  Module.Finite.equiv (symmUpperLinearEquiv n A).symm

/-- Over a commutative ring $A$ with $2 \in A^\times$, $\mathfrak{so}_m(A)$ is a free $A$-module. -/
theorem moduleFree_skewSymmSubmodule_fin (m : ℕ) {A : Type*} [CommRing A] (h2 : IsUnit (2 : A)) :
    Module.Free A (skewSymmSubmodule (Fin m) A) :=
  Module.Free.of_equiv (skewSymmStrictUpperLinearEquiv (Fin m) h2).symm

/-- Over a commutative ring $A$ with $2 \in A^\times$, $\mathfrak{so}_m(A)$ is a finitely
generated $A$-module. -/
theorem moduleFinite_skewSymmSubmodule_fin (m : ℕ) {A : Type*} [CommRing A] (h2 : IsUnit (2 : A)) :
    Module.Finite A (skewSymmSubmodule (Fin m) A) :=
  Module.Finite.equiv (skewSymmStrictUpperLinearEquiv (Fin m) h2).symm

/-- The number of strictly upper-triangular pairs $(i, j) \in \mathrm{Fin}\,m \times
\mathrm{Fin}\,m$ with $i < j$ equals $\binom{m}{2}$. -/
private theorem card_strictUpperTriangular_eq_choose (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The number of strictly upper-triangular pairs $(i, j) \in \mathrm{Fin}\,m \times
\mathrm{Fin}\,m$ with $i < j$ equals $m(m - 1) / 2$. -/
private theorem card_strictUpperTriangular (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) / 2 := by
  rw [card_strictUpperTriangular_eq_choose, Nat.choose_two_right]

/-- Twice the number of strictly upper-triangular pairs in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,m$ equals $m(m - 1)$. -/
private theorem two_mul_card_strictUpperTriangular (m : ℕ) :
    2 * Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) := by
  rw [card_strictUpperTriangular]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- The number of upper-triangular pairs $(i, j) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,m$ with
$i \le j$ equals $m(m + 1) / 2$. -/
private theorem card_upperTriangular (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) / 2 := by
  have hcompl := Fintype.card_subtype_compl (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)
  have hle := Fintype.card_subtype_le (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)
  have hswap :
      Fintype.card {p : Fin m × Fin m // ¬ p.1 ≤ p.2} =
        Fintype.card {p : Fin m × Fin m // p.1 < p.2} := by
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.swap, not_le.mp hp⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p.swap, not_le.mpr hp⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard : Fintype.card (Fin m × Fin m) = m * m := by simp
  have hstrict := two_mul_card_strictUpperTriangular m
  rw [hswap, hcard] at hcompl
  have hmul : m * (m - 1) + m * (m + 1) = 2 * (m * m) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, mul_one]
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  omega

/-- The number of upper-triangular pairs $(i, j) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,m$ with
$i \le j$ equals $\binom{m + 1}{2}$. -/
private theorem card_upperTriangular_eq_choose (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = (m + 1).choose 2 := by
  rw [card_upperTriangular, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Over a commutative semiring $A$ satisfying the strong rank condition, the free $A$-rank of
$\mathrm{Sym}_m(A)$ equals $m(m + 1) / 2$. -/
theorem finrank_symmSubmodule_fin {A : Type*} [CommSemiring A] [StrongRankCondition A] (m : ℕ) :
    Module.finrank A (symmSubmodule (Fin m) A) = m * (m + 1) / 2 := by
  rw [(symmUpperLinearEquiv (Fin m) A).finrank_eq, Module.finrank_pi, card_upperTriangular]

/-- Over a commutative semiring $A$ satisfying the strong rank condition, the free $A$-rank of
$\mathrm{Sym}_m(A)$ equals $\binom{m + 1}{2}$. -/
theorem finrank_symmSubmodule_fin_eq_choose {A : Type*} [CommSemiring A] [StrongRankCondition A]
    (m : ℕ) :
    Module.finrank A (symmSubmodule (Fin m) A) = (m + 1).choose 2 := by
  rw [(symmUpperLinearEquiv (Fin m) A).finrank_eq, Module.finrank_pi,
    card_upperTriangular_eq_choose]

/-- Over a commutative ring $A$ satisfying the strong rank condition with $2 \in A^\times$, the
free $A$-rank of $\mathfrak{so}_m(A)$ equals $m(m - 1) / 2$. -/
theorem finrank_skewSymmSubmodule_fin {A : Type*} [CommRing A] [StrongRankCondition A] (m : ℕ)
    (h2 : IsUnit (2 : A)) :
    Module.finrank A (skewSymmSubmodule (Fin m) A) = m * (m - 1) / 2 := by
  rw [(skewSymmStrictUpperLinearEquiv (Fin m) h2).finrank_eq, Module.finrank_pi,
    card_strictUpperTriangular]

/-- Over a commutative ring $A$ satisfying the strong rank condition with $2 \in A^\times$, the
free $A$-rank of $\mathfrak{so}_m(A)$ equals $\binom{m}{2}$. -/
theorem finrank_skewSymmSubmodule_fin_eq_choose {A : Type*} [CommRing A] [StrongRankCondition A]
    (m : ℕ) (h2 : IsUnit (2 : A)) :
    Module.finrank A (skewSymmSubmodule (Fin m) A) = m.choose 2 := by
  rw [(skewSymmStrictUpperLinearEquiv (Fin m) h2).finrank_eq, Module.finrank_pi,
    card_strictUpperTriangular_eq_choose]

end FreeAndFinrank
/-! ### Transpose-involution decomposition -/
section TransposeInvolutionDecomp

variable {n A : Type*} [CommRing A]

/-- For $2 \in A^\times$ and $X \in M_n(A)$, the skew-symmetrization $2^{-1}(X - X^T)$ lies in
`Matrix.skewSymmSubmodule`. -/
theorem half_sub_transpose_mem_skewSymmSubmodule (h2 : IsUnit (2 : A)) (X : Matrix n n A) :
    (↑h2.unit⁻¹ : A) • (X - Xᵀ) ∈ skewSymmSubmodule n A := by
  rw [mem_skewSymmSubmodule_iff, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg,
    neg_sub]

/-- For $2 \in A^\times$ and $X \in M_n(A)$, the symmetrization $2^{-1}(X + X^T)$ lies in
`Matrix.symmSubmodule`. -/
theorem half_add_transpose_mem_symmSubmodule (h2 : IsUnit (2 : A)) (X : Matrix n n A) :
    (↑h2.unit⁻¹ : A) • (X + Xᵀ) ∈ symmSubmodule n A := by
  rw [mem_symmSubmodule_iff, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- For $2 \in A^\times$, every matrix $X \in M_n(A)$ decomposes as the sum of $2^{-1}(X - X^T)$
and $2^{-1}(X + X^T)$. -/
theorem half_sub_transpose_add_half_add_transpose (h2 : IsUnit (2 : A)) (X : Matrix n n A) :
    (↑h2.unit⁻¹ : A) • (X - Xᵀ) + (↑h2.unit⁻¹ : A) • (X + Xᵀ) = X := by
  have hu : (↑h2.unit⁻¹ : A) * 2 = 1 := by simp
  rw [← smul_add, sub_add_add_cancel, ← two_smul A X, ← mul_smul, hu, one_smul]

/-- When $2 \in A^\times$, `Matrix.skewSymmSubmodule` and `Matrix.symmSubmodule` are
complementary $A$-submodules of $M_n(A)$. -/
theorem isCompl_skewSymmSubmodule_symmSubmodule (h2 : IsUnit (2 : A)) :
    IsCompl (skewSymmSubmodule n A) (symmSubmodule n A) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro X hX
    rcases Submodule.mem_inf.mp hX with ⟨hskew, hsymm⟩
    rw [mem_skewSymmSubmodule_iff] at hskew
    rw [mem_symmSubmodule_iff] at hsymm
    rw [Submodule.mem_bot]
    ext i j
    apply h2.eq_zero_of_add_self_eq_zero
    have hij := congr_fun (congr_fun (hsymm.symm.trans hskew) i) j
    simp only [Matrix.neg_apply] at hij
    nth_rewrite 1 [hij]
    exact neg_add_cancel _
  · rw [eq_top_iff]
    intro X _
    rw [← half_sub_transpose_add_half_add_transpose h2 X]
    exact Submodule.add_mem_sup (half_sub_transpose_mem_skewSymmSubmodule h2 X)
      (half_add_transpose_mem_symmSubmodule h2 X)

variable (n) in
/-- Direct-sum $A$-linear equivalence $\mathfrak{so}_n(A) \times \mathrm{Sym}_n(A) \simeq_A
M_n(A)$ given by $(Y, Z) \mapsto Y + Z$ when $2 \in A^\times$. -/
noncomputable def skewSymmProdSymmLinearEquiv (h2 : IsUnit (2 : A)) :
    (skewSymmSubmodule n A × symmSubmodule n A) ≃ₗ[A] Matrix n n A where
  toFun p := p.1.val + p.2.val
  map_add' p q := by
    simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, RingHom.id_apply, smul_add]
  invFun X :=
    (⟨(↑h2.unit⁻¹ : A) • (X - Xᵀ), half_sub_transpose_mem_skewSymmSubmodule h2 X⟩,
     ⟨(↑h2.unit⁻¹ : A) • (X + Xᵀ), half_add_transpose_mem_symmSubmodule h2 X⟩)
  left_inv := fun ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩ ↦ by
    rw [mem_skewSymmSubmodule_iff] at hY
    rw [mem_symmSubmodule_iff] at hZ
    have hu : (↑h2.unit⁻¹ : A) * 2 = 1 := by simp
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only
      rw [transpose_add, hY, hZ, sub_eq_add_neg, neg_add_rev, neg_neg]
      have hY2 : Y + Z + (-Z + Y) = (2 : A) • Y := by rw [two_smul]; abel
      rw [hY2, ← mul_smul, hu, one_smul]
    · dsimp only
      rw [transpose_add, hY, hZ]
      have hZ2 : Y + Z + (-Y + Z) = (2 : A) • Z := by rw [two_smul]; abel
      rw [hZ2, ← mul_smul, hu, one_smul]
  right_inv := half_sub_transpose_add_half_add_transpose h2

/-- Applying `Matrix.skewSymmProdSymmLinearEquiv` to $(Y, Z)$ yields the sum $Y + Z$. -/
@[simp, grind =] theorem skewSymmProdSymmLinearEquiv_apply (h2 : IsUnit (2 : A))
    (p : skewSymmSubmodule n A × symmSubmodule n A) :
    skewSymmProdSymmLinearEquiv n h2 p = (p.1 : Matrix n n A) + (p.2 : Matrix n n A) := rfl

/-- The first component of `(Matrix.skewSymmProdSymmLinearEquiv n h2).symm X` is the
skew-symmetrization $2^{-1}(X - X^T)$. -/
@[simp, grind =]
theorem skewSymmProdSymmLinearEquiv_symm_apply_fst_coe (h2 : IsUnit (2 : A)) (X : Matrix n n A) :
    (((skewSymmProdSymmLinearEquiv n h2).symm X).1 : Matrix n n A) =
      (↑h2.unit⁻¹ : A) • (X - Xᵀ) := rfl

/-- The second component of `(Matrix.skewSymmProdSymmLinearEquiv n h2).symm X` is the
symmetrization $2^{-1}(X + X^T)$. -/
@[simp, grind =]
theorem skewSymmProdSymmLinearEquiv_symm_apply_snd_coe (h2 : IsUnit (2 : A)) (X : Matrix n n A) :
    (((skewSymmProdSymmLinearEquiv n h2).symm X).2 : Matrix n n A) =
      (↑h2.unit⁻¹ : A) • (X + Xᵀ) := rfl

/-- Over $A$ satisfying the strong rank condition with $2 \in A^\times$, the sum of the free
$A$-ranks of $\mathfrak{so}_m(A)$ and $\mathrm{Sym}_m(A)$ equals $m^2$. -/
theorem finrank_skewSymmSubmodule_add_finrank_symmSubmodule [StrongRankCondition A] (m : ℕ)
    (h2 : IsUnit (2 : A)) :
    Module.finrank A (skewSymmSubmodule (Fin m) A) +
      Module.finrank A (symmSubmodule (Fin m) A) = m * m := by
  have heq := (skewSymmProdSymmLinearEquiv (Fin m) h2).finrank_eq
  have : Module.Free A (skewSymmSubmodule (Fin m) A) := moduleFree_skewSymmSubmodule_fin m h2
  have : Module.Finite A (skewSymmSubmodule (Fin m) A) := moduleFinite_skewSymmSubmodule_fin m h2
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one] at heq
  exact heq

end TransposeInvolutionDecomp
/-! ### Clozel–Harris–Taylor polarized tangent excess -/
section PolarizedTangentExcess

/-- Clozel–Harris–Taylor odd polarized tangent-obstruction excess $d \cdot m(m + 1) / 2$. -/
def polarizedTangentExcess (d m : ℕ) : ℕ := d * (m * (m + 1) / 2)

/-- Definitional unfolding of `Matrix.polarizedTangentExcess`. -/
@[simp, grind =] theorem polarizedTangentExcess_apply (d m : ℕ) :
    polarizedTangentExcess d m = d * (m * (m + 1) / 2) := rfl

/-- For $m = 2$, the polarized tangent excess equals $3d$. -/
theorem polarizedTangentExcess_two (d : ℕ) : polarizedTangentExcess d 2 = d * 3 := rfl

/-- Binomial-coefficient form $d \cdot \binom{m + 1}{2}$ of `Matrix.polarizedTangentExcess`. -/
theorem polarizedTangentExcess_eq_mul_choose (d m : ℕ) :
    polarizedTangentExcess d m = d * (m + 1).choose 2 := by
  rw [polarizedTangentExcess_apply, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m + 1) m]

/-- Over any commutative semiring $A$ satisfying the strong rank condition,
`Matrix.polarizedTangentExcess` equals $d \cdot \mathrm{finrank}_A \mathrm{Sym}_m(A)$. -/
theorem polarizedTangentExcess_eq_mul_finrank_symmSubmodule (A : Type*) [CommSemiring A]
    [StrongRankCondition A] (d m : ℕ) :
    polarizedTangentExcess d m = d * Module.finrank A (symmSubmodule (Fin m) A) := by
  rw [finrank_symmSubmodule_fin, polarizedTangentExcess_apply]

/-- Under the odd polarized Euler characteristic identity $h^1 + d \cdot \mathrm{finrank}_A
\mathfrak{so}_m(A) = h^2 + d m^2$ with $2 \in A^\times$, the tangent dimension satisfies $h^1 =
h^2 + d \cdot \mathrm{finrank}_A \mathrm{Sym}_m(A)$. -/
theorem oddPolarizedTangent_eq_add_mul_finrank {A : Type*} [CommRing A] [StrongRankCondition A]
    (h2 : IsUnit (2 : A)) {d m h1 h2_obs : ℕ}
    (heuler : h1 + d * Module.finrank A (skewSymmSubmodule (Fin m) A) = h2_obs + d * (m * m)) :
    h1 = h2_obs + d * Module.finrank A (symmSubmodule (Fin m) A) := by
  have hdecomp := finrank_skewSymmSubmodule_add_finrank_symmSubmodule m h2
  have hdist :
      d * Module.finrank A (skewSymmSubmodule (Fin m) A) +
        d * Module.finrank A (symmSubmodule (Fin m) A) = d * (m * m) := by
    rw [← Nat.mul_add, hdecomp]
  omega

/-- Under the odd polarized Euler characteristic identity $h^1 + d \cdot \mathrm{finrank}_A
\mathfrak{so}_m(A) = h^2 + d m^2$ with $2 \in A^\times$, the tangent dimension satisfies $h^1 =
h^2 + d \cdot m(m + 1) / 2$. -/
theorem oddPolarizedTangent_eq_add_excess {A : Type*} [CommRing A] [StrongRankCondition A]
    (h2 : IsUnit (2 : A)) {d m h1 h2_obs : ℕ}
    (heuler : h1 + d * Module.finrank A (skewSymmSubmodule (Fin m) A) = h2_obs + d * (m * m)) :
    h1 = h2_obs + polarizedTangentExcess d m := by
  rw [oddPolarizedTangent_eq_add_mul_finrank h2 heuler,
    ← polarizedTangentExcess_eq_mul_finrank_symmSubmodule A]

/-- Under the odd polarized Euler characteristic identity with $2 \in A^\times$, the tangent
dimension $h^1$ is bounded below by `Matrix.polarizedTangentExcess` at $(d, m)$. -/
theorem polarizedTangentExcess_le_of_euler {A : Type*} [CommRing A] [StrongRankCondition A]
    (h2 : IsUnit (2 : A)) {d m h1 h2_obs : ℕ}
    (heuler : h1 + d * Module.finrank A (skewSymmSubmodule (Fin m) A) = h2_obs + d * (m * m)) :
    polarizedTangentExcess d m ≤ h1 := by
  have := oddPolarizedTangent_eq_add_excess h2 heuler; omega

end PolarizedTangentExcess

end Matrix
/-! ### Mazur reduced tangent spaces and cotangent presentations -/

namespace Ideal

/-- Mazur's reduced tangent $k$-module $\mathrm{Hom}_k(I / I^2, k)$ associated to an ideal $I$ of
a $k$-algebra $R$, defined as the $k$-linear dual of `Ideal.Cotangent`. -/
abbrev ReducedTangent (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    (I : Ideal R) : Type _ := Module.Dual k I.Cotangent

section Pullback

variable {k T S R : Type*} [CommRing k] [CommRing T] [CommRing S] [CommRing R]
variable [Algebra k T] [Algebra k S] [Algebra k R]

/-- Contravariant pullback map $J.\mathrm{ReducedTangent}\,k \to_k I.\mathrm{ReducedTangent}\,k$
induced by a $k$-algebra homomorphism $f : S \to_k R$ satisfying $I \le f^{-1}(J)$. -/
def reducedTangentPullback {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R) (h : I ≤ J.comap f) :
    J.ReducedTangent k →ₗ[k] I.ReducedTangent k := (Ideal.mapCotangent I J f h).dualMap

/-- Definitional unfolding of `Ideal.reducedTangentPullback` via `LinearMap.dualMap`. -/
theorem reducedTangentPullback_def {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R)
    (h : I ≤ J.comap f) :
    reducedTangentPullback f h = (Ideal.mapCotangent I J f h).dualMap := rfl

/-- Evaluating `Ideal.reducedTangentPullback f h` at $\varphi$ and $x$ applies $\varphi$ to
`Ideal.mapCotangent I J f h x`. -/
@[simp, grind =] theorem reducedTangentPullback_apply {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R)
    (h : I ≤ J.comap f) (φ : J.ReducedTangent k) (x : I.Cotangent) :
    reducedTangentPullback f h φ x = φ (Ideal.mapCotangent I J f h x) := rfl

/-- The reduced tangent pullback along `AlgHom.id` is the identity linear map. -/
@[simp] theorem reducedTangentPullback_id (I : Ideal R)
    (h : I ≤ I.comap (AlgHom.id k R) := fun _ hx ↦ hx) :
    reducedTangentPullback (AlgHom.id k R) h = LinearMap.id := by
  ext φ x; obtain ⟨r, rfl⟩ := I.toCotangent_surjective x
  simp

/-- Contravariant functoriality of `Ideal.reducedTangentPullback` under composition of
$k$-algebra homomorphisms. -/
theorem reducedTangentPullback_comp {L : Ideal T} {I : Ideal S} {J : Ideal R}
    (g : S →ₐ[k] R) (f : T →ₐ[k] S) (hg : I ≤ J.comap g) (hf : L ≤ I.comap f) :
    reducedTangentPullback (g.comp f) (hf.trans (Ideal.comap_mono hg)) =
      (reducedTangentPullback f hf).comp (reducedTangentPullback g hg) := by
  ext φ x; obtain ⟨t, rfl⟩ := L.toCotangent_surjective x
  simp

/-- A surjective $k$-algebra homomorphism $f : S \to_k R$ with $f^{-1}(J) = I$ induces a
surjective $k$-linear map $I / I^2 \twoheadrightarrow J / J^2$ on cotangent modules. -/
theorem mapCotangent_surjective_of_surjective {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R)
    (hf : Function.Surjective f) (hcomap : J.comap f = I) :
    Function.Surjective (Ideal.mapCotangent I J f hcomap.ge) := by
  intro y
  obtain ⟨⟨r, hr⟩, rfl⟩ := J.toCotangent_surjective y
  obtain ⟨s, rfl⟩ := hf r
  have hs : s ∈ I := hcomap ▸ hr
  exact ⟨I.toCotangent ⟨s, hs⟩, Ideal.mapCotangent_toCotangent I J f hcomap.ge ⟨s, hs⟩⟩

/-- For a surjective $k$-algebra presentation $f : S \to_k R$ with $f^{-1}(J) = I$, the kernel of
$I / I^2 \to J / J^2$ equals the image of $\ker(f) \cap I$ in $I / I^2$. -/
theorem ker_mapCotangent_eq_of_surjective {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R)
    (hf : Function.Surjective f) (hcomap : J.comap f = I) :
    LinearMap.ker (Ideal.mapCotangent I J f hcomap.ge) =
      ((Submodule.comap I.subtype (RingHom.ker f.toRingHom)).map I.toCotangent).restrictScalars
        k := by
  let _ : Algebra S R := f.toRingHom.toAlgebra
  have heq : J.comap (algebraMap S R) = RingHom.ker (algebraMap S R) ⊔ I := by
    refine hcomap.trans (sup_eq_right.mpr fun s hs ↦ ?_).symm
    have hfs : (f : S →+* R) s = 0 := hs
    rw [← hcomap, Ideal.mem_comap, hfs]
    exact J.zero_mem
  have hker := Ideal.mapCotangent_ker_of_surjective hf heq
  ext x
  have hmem :
      x ∈ LinearMap.ker (Ideal.mapCotangent I J f hcomap.ge) ↔
        x ∈ LinearMap.ker (Ideal.mapCotangent I J (Algebra.ofId S R)
          (le_of_le_of_eq le_sup_right heq.symm)) := by
    obtain ⟨s, rfl⟩ := I.toCotangent_surjective x
    rfl
  rw [hmem, hker, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  rfl

/-- For a surjective $k$-algebra presentation $f : S \to_k R$ with $f^{-1}(J) = I$, the dual
pullback `Ideal.reducedTangentPullback` is injective. -/
theorem reducedTangentPullback_injective_of_surjective {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R)
    (hf : Function.Surjective f) (hcomap : J.comap f = I) :
    Function.Injective (reducedTangentPullback f hcomap.ge) :=
  LinearMap.dualMap_injective_of_surjective (mapCotangent_surjective_of_surjective f hf hcomap)

/-- For a surjective $k$-algebra presentation $f : S \to_k R$ with $f^{-1}(J) = I$, the range of
`Ideal.reducedTangentPullback` equals the dual annihilator of $\ker(I / I^2 \to J / J^2)$. -/
theorem range_reducedTangentPullback_eq_dualAnnihilator {I : Ideal S} {J : Ideal R} (f : S →ₐ[k] R)
    (hf : Function.Surjective f) (hcomap : J.comap f = I) :
    LinearMap.range (reducedTangentPullback f hcomap.ge) =
      (LinearMap.ker (Ideal.mapCotangent I J f hcomap.ge)).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _
    (mapCotangent_surjective_of_surjective f hf hcomap)

end Pullback
section FieldDimension

variable {K S R : Type*} [Field K] [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]

/-- Over a field $K$, when `Ideal.Cotangent` of $I$ is finite-dimensional over $K$, the
$K$-vector space dimension of `Ideal.ReducedTangent` equals that of `Ideal.Cotangent`. -/
theorem finrank_reducedTangent (I : Ideal R) [Module.Finite K I.Cotangent] :
    Module.finrank K (I.ReducedTangent K) = Module.finrank K I.Cotangent := by
  classical exact (Module.Free.chooseBasis K I.Cotangent).toDualEquiv.symm.finrank_eq

/-- For a surjective $K$-algebra presentation $f : S \to_K R$ with $f^{-1}(J) = I$ and
finite-dimensional $I / I^2$, $\dim_K (I / I^2) = \dim_K J.\mathrm{ReducedTangent}\,K + \dim_K
\ker(I / I^2 \to J / J^2)$. -/
theorem finrank_cotangent_eq_add_finrank_ker {I : Ideal S} {J : Ideal R}
    [Module.Finite K I.Cotangent] (f : S →ₐ[K] R) (hf : Function.Surjective f)
    (hcomap : J.comap f = I) :
    Module.finrank K I.Cotangent =
      Module.finrank K (J.ReducedTangent K) +
        Module.finrank K (LinearMap.ker (Ideal.mapCotangent I J f hcomap.ge)) := by
  have hsurj := mapCotangent_surjective_of_surjective f hf hcomap
  have : Module.Finite K J.Cotangent :=
    Module.Finite.of_surjective (Ideal.mapCotangent I J f hcomap.ge) hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (Ideal.mapCotangent I J f hcomap.ge)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← finrank_reducedTangent (K := K) J] at hrn
  exact hrn.symm

/-- Every surjective $K$-algebra presentation $f : S \to_K R$ with $f^{-1}(J) = I$ and
finite-dimensional $I / I^2$ satisfies $\dim_K J.\mathrm{ReducedTangent}\,K \le \dim_K (I /
I^2)$. -/
theorem finrank_reducedTangent_le_finrank_cotangent {I : Ideal S} {J : Ideal R}
    [Module.Finite K I.Cotangent] (f : S →ₐ[K] R) (hf : Function.Surjective f)
    (hcomap : J.comap f = I) :
    Module.finrank K (J.ReducedTangent K) ≤ Module.finrank K I.Cotangent := by
  have := finrank_cotangent_eq_add_finrank_ker f hf hcomap; omega

/-- Mazur–Clozel–Harris–Taylor generator lower bound: if a $K$-algebra $R$ with ideal $J$ whose
reduced tangent space satisfies the odd polarized Euler characteristic identity is presented via
a surjective $K$-algebra homomorphism $f : S \twoheadrightarrow R$ with $f^{-1}(J) = I$ and
finite-dimensional $I / I^2$, then `Matrix.polarizedTangentExcess` at $(d, m)$ is at most $\dim_K
(I / I^2)$. -/
theorem polarizedTangentExcess_le_finrank_cotangent {A : Type*} [CommRing A]
    [StrongRankCondition A] (h2 : IsUnit (2 : A)) {I : Ideal S} {J : Ideal R}
    [Module.Finite K I.Cotangent] (f : S →ₐ[K] R) (hf : Function.Surjective f)
    (hcomap : J.comap f = I) {d m h2_obs : ℕ}
    (heuler : Module.finrank K (J.ReducedTangent K) +
      d * Module.finrank A (Matrix.skewSymmSubmodule (Fin m) A) = h2_obs + d * (m * m)) :
    Matrix.polarizedTangentExcess d m ≤ Module.finrank K I.Cotangent :=
  (Matrix.polarizedTangentExcess_le_of_euler h2 heuler).trans
    (finrank_reducedTangent_le_finrank_cotangent f hf hcomap)

end FieldDimension

end Ideal
/-! ### Functorial bridge to `TauCeti.Deformation.ArtinLocalAlg` -/

namespace TauCeti.Deformation.ArtinLocalAlg

open CategoryTheory

/-- Every morphism $f : A \longrightarrow B$ in the Artinian coefficient category
`TauCeti.Deformation.ArtinLocalAlg` pulls the maximal ideal of $B$ back to the maximal ideal of
$A$. -/
theorem comap_maximalIdeal_hom {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    (IsLocalRing.maximalIdeal B.obj.left).comap f.hom.left.hom =
      IsLocalRing.maximalIdeal A.obj.left := by
  ext a; simp

section Equicharacteristic

variable {k : Type*} [Field k]

/-- Contravariant reduced tangent pullback induced by a morphism $f : A \longrightarrow B$ in
`TauCeti.Deformation.ArtinLocalAlg` over $\Lambda = k$. -/
def reducedTangentPullbackHom {A B : ArtinLocalAlg k k} (f : A ⟶ B) :
    (IsLocalRing.maximalIdeal B.obj.left).ReducedTangent k →ₗ[k]
      (IsLocalRing.maximalIdeal A.obj.left).ReducedTangent k :=
  Ideal.reducedTangentPullback f.hom.left.hom (comap_maximalIdeal_hom f).ge

/-- Definitional unfolding of `TauCeti.Deformation.ArtinLocalAlg.reducedTangentPullbackHom`. -/
theorem reducedTangentPullbackHom_def {A B : ArtinLocalAlg k k} (f : A ⟶ B) :
    reducedTangentPullbackHom f =
      Ideal.reducedTangentPullback f.hom.left.hom (comap_maximalIdeal_hom f).ge := rfl

/-- Evaluating `TauCeti.Deformation.ArtinLocalAlg.reducedTangentPullbackHom f` at $\varphi$ and
$x$ applies $\varphi$ to the induced cotangent map on $x$. -/
@[simp, grind =] theorem reducedTangentPullbackHom_apply {A B : ArtinLocalAlg k k} (f : A ⟶ B)
    (φ : (IsLocalRing.maximalIdeal B.obj.left).ReducedTangent k)
    (x : (IsLocalRing.maximalIdeal A.obj.left).Cotangent) :
    reducedTangentPullbackHom f φ x =
      φ (Ideal.mapCotangent _ _ f.hom.left.hom (comap_maximalIdeal_hom f).ge x) := rfl

/-- The reduced tangent pullback of the identity morphism in `ArtinLocalAlg k k` is the identity
$k$-linear map. -/
@[simp] theorem reducedTangentPullbackHom_id (A : ArtinLocalAlg k k) :
    reducedTangentPullbackHom (𝟙 A) = LinearMap.id := by
  ext φ x; obtain ⟨a, rfl⟩ := (IsLocalRing.maximalIdeal A.obj.left).toCotangent_surjective x
  simp

/-- Contravariant functoriality of `reducedTangentPullbackHom` along composition in
`ArtinLocalAlg k k`. -/
theorem reducedTangentPullbackHom_comp {A B C : ArtinLocalAlg k k} (f : A ⟶ B) (g : B ⟶ C) :
    reducedTangentPullbackHom (f ≫ g) =
      (reducedTangentPullbackHom f).comp (reducedTangentPullbackHom g) := by
  ext φ x; obtain ⟨a, rfl⟩ := (IsLocalRing.maximalIdeal A.obj.left).toCotangent_surjective x
  simp

/-- A morphism $f : A \longrightarrow B$ in `ArtinLocalAlg k k` whose underlying $k$-algebra map
is surjective induces an injective $k$-linear map on reduced tangent spaces. -/
theorem reducedTangentPullbackHom_injective_of_surjective {A B : ArtinLocalAlg k k} (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) :
    Function.Injective (reducedTangentPullbackHom f) :=
  Ideal.reducedTangentPullback_injective_of_surjective f.hom.left.hom hf (comap_maximalIdeal_hom f)

/-- Every small extension in `ArtinLocalAlg k k` induces an injective map on reduced tangent
spaces. -/
theorem IsSmallExtension.reducedTangentPullbackHom_injective {A B : ArtinLocalAlg k k}
    {f : A ⟶ B} (hf : IsSmallExtension f) :
    Function.Injective (reducedTangentPullbackHom f) :=
  reducedTangentPullbackHom_injective_of_surjective f hf.surjective

/-- Non-vacuity witness: the augmentation morphism `k[ε] ⟶ k` of the dual numbers in
`ArtinLocalAlg k k` induces an injective map on reduced tangent spaces. -/
theorem reducedTangentPullbackHom_toResidue_dualNumbers_injective :
    Function.Injective (reducedTangentPullbackHom (toResidue (dualNumbers k k))) :=
  isSmallExtension_toResidue_dualNumbers.reducedTangentPullbackHom_injective

end Equicharacteristic

end TauCeti.Deformation.ArtinLocalAlg
