module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial

import PaperLib.FieldTheory.Finite.NormalBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Moore Matrices over Finite Field Extensions

Given a finite field $K$ of cardinality $q = |K|$, an extension field $L / K$, an integer $r \ge 0$,
and a $k$-tuple $\beta = (\beta_0, \dots, \beta_{k - 1}) \in L^k$, the $r \times k$ Moore matrix
$M_r(\beta) \in L^{r \times k}$ has $(i, j)$-entry $\beta_j^{q^i}$ ($0 \le i < r$, $0 \le j < k$).
Moore matrices play the role of Vandermonde matrices for $q$-linearized polynomials: left
multiplication by a row vector $u \in L^r$ evaluates the $q$-linearized polynomial
$\sum_{i = 0}^{r - 1} u_i X^{q^i} \in L[X]$ at $\beta_0, \dots, \beta_{k - 1}$, while right
multiplication by $K$-rational vectors commutes with Frobenius powers.

This module develops the structural, nonsingularity, and rank theory of Moore matrices:

1. **Definition, submatrix restrictions, and $K$-linearity (`FiniteField.mooreMatrix`)**:
   explicit entry, row, column, and submatrix APIs (`mooreMatrix_submatrix_cols`,
   `mooreMatrix_submatrix_castLE`), $K$-linearity in the tuple $\beta$, the right-multiplication
   change-of-basis identity $M_r(\beta) \cdot A_L = M_r(\beta A)$, and the determinant
   transformation formula $\det M_k(\beta A) = \det(A) \det M_k(\beta)$ for $A \in K^{k \times k}$.
2. **Linearized polynomial evaluation and Moore's nonsingularity theorem
   (`FiniteField.isUnit_mooreMatrix_of_linearIndependent`)**: using Ore's $q$-linearized lift
   `Polynomial.qLinearizedMap` from `PaperLib.FieldTheory.Finite.LinearizedPolynomial`, any
   $K$-linearly independent tuple $\beta \in L^k$ has invertible $k \times k$ Moore matrix
   $M_k(\beta) \in \mathrm{GL}_k(L)$ (with nonvanishing determinant and full rank $k$), because a
   nonzero $q$-linearized polynomial of degree at most $q^{k - 1}$ cannot vanish on all $q^k$
   elements of $\mathrm{span}_K(\beta_0, \dots, \beta_{k - 1})$.
3. **Rectangular Moore matrices, full characterization, and general rank formula
   (`FiniteField.linearIndependent_col_mooreMatrix_iff`, `FiniteField.isUnit_mooreMatrix_iff`,
   `FiniteField.rank_mooreMatrix_eq_min_finrank_span`)**: for $k \le r$, column linear independence
   over $L$ and rank $k$ over $L$ are each equivalent to $K$-linear independence of $\beta$;
   for $k = r$, invertibility and nonvanishing determinant are equivalent to $K$-linear
   independence of $\beta$; and for arbitrary $r, k \ge 0$ and $\beta \in L^k$,
   $\mathrm{rank}_L(M_r(\beta)) = \min(r, \dim_K \mathrm{span}_K(\beta_0, \dots, \beta_{k - 1}))$.
4. **Non-vacuity and sharpness witnesses**: concrete invertible and singular Moore matrices over
   $\mathbb{F}_2$ and over a quadratic extension of $\mathbb{F}_2$.

## Main declarations

- `FiniteField.mooreMatrix`: the $r \times k$ Moore matrix $(\beta_j^{|K|^i})_{i, j}$ over $L$,
  with `FiniteField.mooreMatrix_def`, `FiniteField.mooreMatrix_apply`,
  `FiniteField.mooreMatrix_map`,
  `FiniteField.mooreMatrix_submatrix_cols`, `FiniteField.mooreMatrix_submatrix_castLE`,
  `FiniteField.mooreMatrix_mul_map`, and `FiniteField.det_mooreMatrix_linearCombination`.
- `FiniteField.vecMul_mooreMatrix_eq_eval_qLinearizedMap` and
  `FiniteField.mulVec_mooreMatrix_algebraMap`: left action via $q$-linearized polynomial evaluation
  and right action on $K$-rational vectors.
- `FiniteField.isUnit_mooreMatrix_of_linearIndependent`,
  `FiniteField.det_mooreMatrix_ne_zero_of_linearIndependent`, and
  `FiniteField.rank_mooreMatrix_square`: Moore's nonsingularity, nonvanishing-determinant, and
  full-rank theorems for square Moore matrices.
- `FiniteField.linearIndependent_col_mooreMatrix`, `FiniteField.rank_mooreMatrix`,
  `FiniteField.linearIndependent_col_mooreMatrix_iff`, `FiniteField.isUnit_mooreMatrix_iff`,
  `FiniteField.det_mooreMatrix_ne_zero_iff`, `FiniteField.rank_mooreMatrix_eq_iff`,
  `FiniteField.rank_mooreMatrix_eq_min_finrank_span`, `FiniteField.isUnit_mooreMatrix_basis`,
  `FiniteField.mulVec_mooreMatrix_eq_zero_iff`, `FiniteField.vecMul_mooreMatrix_eq_zero_iff`,
  `FiniteField.mooreMatrix_frobenius_apply`, and `FiniteField.isSymm_mooreMatrix_frobenius`:
  rectangular column independence, exact equivalences, general rank formula, kernel triviality,
  and Frobenius-orbit symmetry.
- `FiniteField.isUnit_mooreMatrix_one_zmod_two`,
  `FiniteField.not_isUnit_mooreMatrix_two_zmod_two`,
  `FiniteField.rank_mooreMatrix_three_two_zmod_two`, and
  `FiniteField.exists_quadratic_extension_mooreMatrix_witness`: non-vacuity and sharpness
  witnesses.

## References

* Manik Dhar, Sivakanth Gopi, *A construction of Maximally Recoverable LRCs for small number of
  local groups*, arXiv:2212.12123 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace FiniteField

private lemma frobenius_pow_apply {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (n : ℕ) (x : L) :
    x ^ (Fintype.card K ^ n) = ((FiniteField.frobeniusAlgHom K L) ^ n) x := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

private theorem isUnit_iff_linearIndependent_row {n : ℕ} {L : Type*} [Field L]
    (A : Matrix (Fin n) (Fin n) L) : IsUnit A ↔ LinearIndependent L A.row :=
  Matrix.vecMul_injective_iff_isUnit.symm.trans Matrix.vecMul_injective_iff

private theorem isUnit_iff_linearIndependent_col {n : ℕ} {L : Type*} [Field L]
    (A : Matrix (Fin n) (Fin n) L) : IsUnit A ↔ LinearIndependent L A.col :=
  Matrix.mulVec_injective_iff_isUnit.symm.trans Matrix.mulVec_injective_iff

/-! ### 1. Definition, Submatrix Restrictions, and $K$-Linearity of Moore Matrices -/

section Basic

/-- The $r \times k$ Moore matrix $M_r(\beta) \in L^{r \times k}$ associated to a $k$-tuple
$\beta : \mathrm{Fin}\,k \to L$ over a finite field $K$, with $(i, j)$-entry
$\beta_j^{|K|^i}$. -/
def mooreMatrix (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) : Matrix (Fin r) (Fin k) L :=
  Matrix.of fun i j ↦ β j ^ (Fintype.card K ^ (i : ℕ))

/-- Explicit unfolding of `FiniteField.mooreMatrix` via `Matrix.of`. -/
theorem mooreMatrix_def (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) :
    mooreMatrix K L r β = Matrix.of fun (i : Fin r) (j : Fin k) ↦
      β j ^ (Fintype.card K ^ (i : ℕ)) := rfl

/-- The $(i, j)$-entry of `FiniteField.mooreMatrix K L r β` is $\beta_j^{|K|^i}$. -/
@[simp, grind =]
theorem mooreMatrix_apply (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) (i : Fin r) (j : Fin k) :
    mooreMatrix K L r β i j = β j ^ (Fintype.card K ^ (i : ℕ)) := rfl

/-- Mapping entries of `FiniteField.mooreMatrix` along a field homomorphism $\varphi : L \to+* L'$
commutes with `FiniteField.mooreMatrix`. -/
theorem mooreMatrix_map (K : Type*) {L L' : Type*} [Fintype K] [Field L] [Field L']
    (φ : L →+* L') (r : ℕ) {k : ℕ} (β : Fin k → L) :
    (mooreMatrix K L r β).map φ = mooreMatrix K L' r (fun j ↦ φ (β j)) := by
  ext i j
  simp [map_pow]

/-- The $i$-th row of `FiniteField.mooreMatrix K L r β` is
$j \mapsto \beta_j^{|K|^i}$. -/
theorem mooreMatrix_row (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) (i : Fin r) :
    (mooreMatrix K L r β).row i = fun j : Fin k ↦ β j ^ (Fintype.card K ^ (i : ℕ)) := rfl

/-- The $j$-th column of `FiniteField.mooreMatrix K L r β` is the Frobenius power tuple
$i \mapsto \beta_j^{|K|^i}$. -/
theorem mooreMatrix_col (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) (j : Fin k) :
    (mooreMatrix K L r β).col j = fun i : Fin r ↦ β j ^ (Fintype.card K ^ (i : ℕ)) := rfl

/-- Reindexing the columns of a Moore matrix along `e : Fin m → Fin k` yields the Moore matrix
of the reindexed tuple `β ∘ e`. -/
theorem mooreMatrix_submatrix_cols (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k m : ℕ} (β : Fin k → L) (e : Fin m → Fin k) :
    (mooreMatrix K L r β).submatrix id e = mooreMatrix K L r (β ∘ e) := rfl

/-- Restricting the rows of an $r \times k$ Moore matrix to the top $k$ rows via `Fin.castLE`
yields the $k \times k$ Moore matrix. -/
theorem mooreMatrix_submatrix_castLE (K L : Type*) [Fintype K] [Field L]
    {r k : ℕ} (hkr : k ≤ r) (β : Fin k → L) :
    (mooreMatrix K L r β).submatrix (Fin.castLE hkr) id = mooreMatrix K L k β := rfl

/-- When $0 < r$, the $0$-th row of `mooreMatrix K L r β` is the tuple `β` itself. -/
theorem mooreMatrix_zero_row (K L : Type*) [Fintype K] [Field L]
    {r : ℕ} (hr : 0 < r) {k : ℕ} (β : Fin k → L) (j : Fin k) :
    mooreMatrix K L r β ⟨0, hr⟩ j = β j := by
  simp

/-- Each row of a Moore matrix is the $|K|$-th power of the preceding row. -/
theorem mooreMatrix_succ_apply (K L : Type*) [Fintype K] [Field L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) (i : Fin r) (j : Fin k) :
    mooreMatrix K L (r + 1) β i.succ j =
      (mooreMatrix K L r β i j) ^ Fintype.card K := by
  simp only [mooreMatrix_apply, Fin.val_succ, pow_succ, pow_mul]

/-- The Moore matrix of the zero tuple is the zero matrix. -/
@[simp]
theorem mooreMatrix_zero (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (r k : ℕ) :
    mooreMatrix K L r (0 : Fin k → L) = 0 := by
  ext i j
  simp [frobenius_pow_apply]

/-- The Moore matrix is additive in the tuple $\beta$. -/
theorem mooreMatrix_add (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (r : ℕ) {k : ℕ} (β γ : Fin k → L) :
    mooreMatrix K L r (β + γ) = mooreMatrix K L r β + mooreMatrix K L r γ := by
  ext i j
  simp [frobenius_pow_apply, map_add]

/-- The Moore matrix commutes with negation of the tuple $\beta$. -/
theorem mooreMatrix_neg (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (r : ℕ) {k : ℕ} (β : Fin k → L) :
    mooreMatrix K L r (-β) = -mooreMatrix K L r β := by
  ext i j
  simp [frobenius_pow_apply, map_neg]

/-- The Moore matrix commutes with subtraction of tuples. -/
theorem mooreMatrix_sub (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (r : ℕ) {k : ℕ} (β γ : Fin k → L) :
    mooreMatrix K L r (β - γ) = mooreMatrix K L r β - mooreMatrix K L r γ := by
  ext i j
  simp [frobenius_pow_apply, map_sub]

/-- The Moore matrix is $K$-homogeneous in the tuple $\beta$. -/
theorem mooreMatrix_smul (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (r : ℕ) {k : ℕ} (c : K) (β : Fin k → L) :
    mooreMatrix K L r (c • β) = c • mooreMatrix K L r β := by
  ext i j
  simp [frobenius_pow_apply, map_smul]

/-- Right multiplication of $M_r(\beta)$ by the image of a matrix $A \in K^{k \times m}$ under
`algebraMap K L` produces the Moore matrix of the $K$-linear combination tuple
$l \mapsto \sum_j A_{j, l} \beta_j$. -/
theorem mooreMatrix_mul_map (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (r : ℕ) {k m : ℕ} (β : Fin k → L) (A : Matrix (Fin k) (Fin m) K) :
    mooreMatrix K L r β * A.map (algebraMap K L) =
      mooreMatrix K L r (fun l ↦ ∑ j : Fin k, A j l • β j) := by
  ext i l
  rw [Matrix.mul_apply, mooreMatrix_apply, frobenius_pow_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mooreMatrix_apply, Matrix.map_apply, map_smul, frobenius_pow_apply, Algebra.smul_def,
    mul_comm]

/-- Under a $K$-linear transformation $A \in K^{k \times k}$ of the tuple $\beta$, the determinant
of the square Moore matrix transforms by $\det(A)$. -/
theorem det_mooreMatrix_linearCombination (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] {k : ℕ} (β : Fin k → L) (A : Matrix (Fin k) (Fin k) K) :
    (mooreMatrix K L k (fun l ↦ ∑ j : Fin k, A j l • β j)).det =
      algebraMap K L A.det * (mooreMatrix K L k β).det := by
  rw [← mooreMatrix_mul_map, Matrix.det_mul, ← RingHom.mapMatrix_apply, RingHom.map_det, mul_comm]

end Basic

/-! ### 2. Linearized Polynomial Evaluation and Moore's Nonsingularity Theorem -/

section Nonsingular

/-- Left multiplication of `mooreMatrix K L r β` by a row vector $u \in L^r$ evaluates the
$|K|$-linearized polynomial $\mathcal{L}_{|K|}(\sum_i u_i X^i) \in L[X]$ at $\beta_j$. -/
theorem vecMul_mooreMatrix_eq_eval_qLinearizedMap (K L : Type*) [Fintype K]
    [Field L] (r : ℕ) {k : ℕ} (β : Fin k → L) (u : Fin r → L) (j : Fin k) :
    (u ᵥ* mooreMatrix K L r β) j =
      (Polynomial.qLinearizedMap L (Fintype.card K)
        (∑ i : Fin r, Polynomial.monomial (i : ℕ) (u i))).eval (β j) := by
  simp [Matrix.vecMul, dotProduct, map_sum, Polynomial.eval_finsetSum]

/-- Right multiplication of `mooreMatrix K L r β` by a $K$-rational column vector
`algebraMap K L ∘ c` computes the $|K|^i$-th powers of $\sum_j c_j \beta_j$. -/
theorem mulVec_mooreMatrix_algebraMap (K L : Type*) [Field K] [Fintype K]
    [Field L] [Algebra K L] (r : ℕ) {k : ℕ} (β : Fin k → L) (c : Fin k → K) (i : Fin r) :
    (mooreMatrix K L r β *ᵥ (algebraMap K L ∘ c)) i =
      (∑ j : Fin k, c j • β j) ^ (Fintype.card K ^ (i : ℕ)) := by
  rw [Matrix.mulVec, dotProduct, frobenius_pow_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mooreMatrix_apply, Function.comp_apply, map_smul, frobenius_pow_apply, Algebra.smul_def,
    mul_comm]

/-- **Moore's Nonsingularity Theorem**: if $\beta : \mathrm{Fin}\,k \to L$ is linearly independent
over the finite field $K$, then the $k \times k$ Moore matrix `mooreMatrix K L k β` is invertible
in $M_k(L)$. -/
theorem isUnit_mooreMatrix_of_linearIndependent {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} {β : Fin k → L} (hβ : LinearIndependent K β) :
    IsUnit (mooreMatrix K L k β) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Subsingleton.elim (mooreMatrix K L 0 β) 1]
    exact isUnit_one
  rw [isUnit_iff_linearIndependent_row, Fintype.linearIndependent_iff]
  intro u hu
  by_contra! hu_ne
  obtain ⟨r₀, hr₀⟩ := hu_ne
  let q : ℕ := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let f : L[X] := ∑ r : Fin k, Polynomial.monomial (r : ℕ) (u r)
  let P : L[X] := Polynomial.qLinearizedMap L q f
  have hf_coeff : ∀ r : Fin k, f.coeff (r : ℕ) = u r := by
    intro r
    rw [finsetSum_coeff, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      rw [coeff_monomial_apply, ite_eq_right]
      exact fun h ↦ hr' (Fin.ext h.symm)
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hr₀
    rw [← hf_coeff r₀, hf0, coeff_zero]
  have hf_deg : f.natDegree ≤ k - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeff_monomial_apply, ite_eq_right]
    omega
  have hP_ne : P ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hf_ne
  have hP_deg : P.natDegree < q ^ k := by
    rw [Polynomial.natDegree_qLinearizedMap hq hf_ne]
    exact Nat.pow_lt_pow_right hq (by omega)
  have hP_lin : P.IsQLinearized (Nat.card K) := by
    dsimp [P, q]
    rw [← Nat.card_eq_fintype_card]
    exact Polynomial.isQLinearized_qLinearizedMap (Nat.card K) f
  have hP_beta : ∀ j : Fin k, P.eval (β j) = 0 := by
    intro j
    have hj := congrFun hu j
    have hvec : (u ᵥ* mooreMatrix K L k β) j = 0 := by
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    rw [← vecMul_mooreMatrix_eq_eval_qLinearizedMap K L k β u j]
    exact hvec
  let φ : (Fin k → K) → L := fun c ↦ ∑ j : Fin k, c j • β j
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hceq
    have hdiff : ∑ j : Fin k, (c₁ j - c₂ j) • β j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hceq
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hβ (fun j ↦ c₁ j - c₂ j) hdiff j)
  have hP_phi : ∀ c : Fin k → K, P.eval (φ c) = 0 := by
    intro c
    change hP_lin.evalLinearMap (∑ j : Fin k, c j • β j) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, hP_lin.evalLinearMap_apply, hP_beta j, smul_zero]
  let Z : Finset L := Finset.univ.image φ
  have hZ_sub : Z.val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact (Polynomial.mem_roots hP_ne).mpr (hP_phi c)
  have hZ_card : Z.card = q ^ k := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hle : Z.card ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots hZ_sub
  omega

/-- If $\beta : \mathrm{Fin}\,k \to L$ is linearly independent over the finite field $K$, then
the determinant of `mooreMatrix K L k β` is nonzero. -/
theorem det_mooreMatrix_ne_zero_of_linearIndependent {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} {β : Fin k → L} (hβ : LinearIndependent K β) :
    (mooreMatrix K L k β).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mooreMatrix_of_linearIndependent hβ)).ne_zero

/-- If $\beta : \mathrm{Fin}\,k \to L$ is linearly independent over the finite field $K$, then the
rows of `mooreMatrix K L k β` are linearly independent over $L$. -/
theorem linearIndependent_row_mooreMatrix_of_linearIndependent {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} {β : Fin k → L} (hβ : LinearIndependent K β) :
    LinearIndependent L (mooreMatrix K L k β).row :=
  (isUnit_iff_linearIndependent_row _).mp (isUnit_mooreMatrix_of_linearIndependent hβ)

/-- If $\beta : \mathrm{Fin}\,k \to L$ is linearly independent over the finite field $K$, then the
columns of `mooreMatrix K L k β` are linearly independent over $L$. -/
theorem linearIndependent_col_mooreMatrix_of_linearIndependent {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} {β : Fin k → L} (hβ : LinearIndependent K β) :
    LinearIndependent L (mooreMatrix K L k β).col :=
  (isUnit_iff_linearIndependent_col _).mp (isUnit_mooreMatrix_of_linearIndependent hβ)

/-- If $\beta : \mathrm{Fin}\,k \to L$ is linearly independent over the finite field $K$, then the
square Moore matrix `mooreMatrix K L k β` has rank $k$. -/
theorem rank_mooreMatrix_square {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} {β : Fin k → L} (hβ : LinearIndependent K β) :
    (mooreMatrix K L k β).rank = k := by
  simpa using (linearIndependent_row_mooreMatrix_of_linearIndependent hβ).rank_matrix

end Nonsingular

/-! ### 3. Rectangular Moore Matrices, Full Characterization, and Rank Formula -/

section RectangularAndRank

/-- If $\beta : \mathrm{Fin}\,k \to L$ is $K$-linearly independent and $k \le r$, then the columns
of the $r \times k$ Moore matrix `mooreMatrix K L r β` are $L$-linearly independent. -/
theorem linearIndependent_col_mooreMatrix {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (hkr : k ≤ r) {β : Fin k → L}
    (hβ : LinearIndependent K β) :
    LinearIndependent L (mooreMatrix K L r β).col := by
  have hcol_sq : LinearIndependent L (mooreMatrix K L k β).col :=
    linearIndependent_col_mooreMatrix_of_linearIndependent hβ
  rw [Fintype.linearIndependent_iff] at hcol_sq ⊢
  intro g hg
  refine hcol_sq g (funext fun i ↦ ?_)
  have hi := congrFun hg (Fin.castLE hkr i)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

/-- If $\beta : \mathrm{Fin}\,k \to L$ is $K$-linearly independent and $r \le k$, then the rows
of the $r \times k$ Moore matrix `mooreMatrix K L r β` are $L$-linearly independent. -/
theorem linearIndependent_row_mooreMatrix {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (hrk : r ≤ k) {β : Fin k → L}
    (hβ : LinearIndependent K β) :
    LinearIndependent L (mooreMatrix K L r β).row := by
  let e : Fin r → Fin k := Fin.castLE hrk
  have hβe : LinearIndependent K (β ∘ e) := hβ.comp e (Fin.castLE_injective hrk)
  have hrow_sq : LinearIndependent L (mooreMatrix K L r (β ∘ e)).row :=
    linearIndependent_row_mooreMatrix_of_linearIndependent hβe
  rw [Fintype.linearIndependent_iff] at hrow_sq ⊢
  intro u hu
  refine hrow_sq u (funext fun j ↦ ?_)
  have hj := congrFun hu (e j)
  simpa [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj

/-- If $\beta : \mathrm{Fin}\,k \to L$ is $K$-linearly independent and $k \le r$, then the
$r \times k$ Moore matrix `mooreMatrix K L r β` has rank $k$. -/
theorem rank_mooreMatrix {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (hkr : k ≤ r) {β : Fin k → L}
    (hβ : LinearIndependent K β) :
    (mooreMatrix K L r β).rank = k := by
  rw [← Matrix.rank_transpose]
  have hrow : LinearIndependent L (mooreMatrix K L r β)ᵀ.row := by
    simpa [Matrix.row_transpose] using linearIndependent_col_mooreMatrix hkr hβ
  simpa using hrow.rank_matrix

/-- If $\beta : \mathrm{Fin}\,k \to L$ is $K$-linearly independent and $r \le k$, then the
$r \times k$ Moore matrix `mooreMatrix K L r β` has rank $r$. -/
theorem rank_mooreMatrix_of_le {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (hrk : r ≤ k) {β : Fin k → L}
    (hβ : LinearIndependent K β) :
    (mooreMatrix K L r β).rank = r := by
  simpa using (linearIndependent_row_mooreMatrix hrk hβ).rank_matrix

/-- For any $K$-linearly independent tuple $\beta : \mathrm{Fin}\,k \to L$ and any $r \ge 0$,
the $r \times k$ Moore matrix has rank $\min(r, k)$. -/
theorem rank_mooreMatrix_eq_min {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] (r : ℕ) {k : ℕ} {β : Fin k → L}
    (hβ : LinearIndependent K β) :
    (mooreMatrix K L r β).rank = min r k := by
  rcases le_total r k with hrk | hkr
  · rw [min_eq_left hrk, rank_mooreMatrix_of_le hrk hβ]
  · rw [min_eq_right hkr, rank_mooreMatrix hkr hβ]

/-- Conversely, for any $r, k \ge 0$, if the columns of `mooreMatrix K L r β` are $L$-linearly
independent, then $\beta$ is $K$-linearly independent. -/
theorem linearIndependent_of_linearIndependent_col_mooreMatrix {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} {β : Fin k → L}
    (hcol : LinearIndependent L (mooreMatrix K L r β).col) :
    LinearIndependent K β := by
  rw [Fintype.linearIndependent_iff] at hcol ⊢
  intro c hc j
  let v : Fin k → L := fun l ↦ algebraMap K L (c l)
  have hv : ∑ l : Fin k, v l • (mooreMatrix K L r β).col l = 0 := by
    ext i
    have hmul : (mooreMatrix K L r β *ᵥ (algebraMap K L ∘ c)) i = 0 := by
      rw [mulVec_mooreMatrix_algebraMap K L r β c i, hc,
        zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
    rw [Finset.sum_apply]
    simp only [v, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
    simp_rw [mul_comm]
    exact hmul
  exact (algebraMap K L).injective (by simpa [v] using hcol v hv j)

/-- For $k \le r$, the columns of `mooreMatrix K L r β` are $L$-linearly independent if and only
if $\beta$ is $K$-linearly independent. -/
theorem linearIndependent_col_mooreMatrix_iff {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (hkr : k ≤ r) (β : Fin k → L) :
    LinearIndependent L (mooreMatrix K L r β).col ↔ LinearIndependent K β :=
  ⟨linearIndependent_of_linearIndependent_col_mooreMatrix,
    linearIndependent_col_mooreMatrix hkr⟩

/-- The square $k \times k$ Moore matrix `mooreMatrix K L k β` is invertible over $L$ if and only
if $\beta$ is $K$-linearly independent. -/
theorem isUnit_mooreMatrix_iff {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} (β : Fin k → L) :
    IsUnit (mooreMatrix K L k β) ↔ LinearIndependent K β := by
  rw [isUnit_iff_linearIndependent_col, linearIndependent_col_mooreMatrix_iff le_rfl β]

/-- The determinant of the square $k \times k$ Moore matrix `mooreMatrix K L k β` is nonzero if
and only if $\beta$ is $K$-linearly independent. -/
theorem det_mooreMatrix_ne_zero_iff {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} (β : Fin k → L) :
    (mooreMatrix K L k β).det ≠ 0 ↔ LinearIndependent K β := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_mooreMatrix_iff]

/-- The rows of the square $k \times k$ Moore matrix `mooreMatrix K L k β` are $L$-linearly
independent if and only if $\beta$ is $K$-linearly independent. -/
theorem linearIndependent_row_mooreMatrix_iff {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} (β : Fin k → L) :
    LinearIndependent L (mooreMatrix K L k β).row ↔ LinearIndependent K β := by
  rw [← isUnit_iff_linearIndependent_row, isUnit_mooreMatrix_iff]

/-- For $k \le r$, the $r \times k$ Moore matrix `mooreMatrix K L r β` has rank $k$ if and only
if $\beta$ is $K$-linearly independent. -/
theorem rank_mooreMatrix_eq_iff {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (hkr : k ≤ r) (β : Fin k → L) :
    (mooreMatrix K L r β).rank = k ↔ LinearIndependent K β := by
  rw [← Matrix.finrank_span_range_col, ← linearIndependent_col_mooreMatrix_iff hkr β,
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact eq_comm

/-- **General Moore Matrix Rank Formula**: for any $r, k \ge 0$ and any tuple
$\beta : \mathrm{Fin}\,k \to L$, the rank of `mooreMatrix K L r β` over $L$ equals
$\min(r, \dim_K \mathrm{span}_K(\beta_0, \dots, \beta_{k - 1}))$. -/
theorem rank_mooreMatrix_eq_min_finrank_span {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] (r : ℕ) {k : ℕ} (β : Fin k → L) :
    (mooreMatrix K L r β).rank = min r (Module.finrank K (Submodule.span K (Set.range β))) := by
  classical
  let W : Submodule K L := Submodule.span K (Set.range β)
  have hW_fg : W.FG := Submodule.fg_span (Set.finite_range β)
  have _ : Module.Finite K W := Module.Finite.iff_fg.mpr hW_fg
  let d : ℕ := Module.finrank K W
  let b : Module.Basis (Fin d) K W := Module.finBasis K W
  let γ : Fin d → L := fun t ↦ (b t : L)
  have hγ : LinearIndependent K γ :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  let A : Matrix (Fin d) (Fin k) K :=
    Matrix.of fun t j ↦ b.repr ⟨β j, Submodule.subset_span ⟨j, rfl⟩⟩ t
  have hβ_eq : ∀ j : Fin k, ∑ t : Fin d, A t j • γ t = β j := by
    intro j
    have hsum := congrArg Subtype.val (b.sum_repr ⟨β j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, A, γ, Matrix.of_apply]
      using hsum
  have hMβ : mooreMatrix K L r β = mooreMatrix K L r γ * A.map (algebraMap K L) := by
    rw [mooreMatrix_mul_map]
    congr 1
    ext j
    exact (hβ_eq j).symm
  have hγ_mem : ∀ t : Fin d, ∃ c : Fin k → K, ∑ j : Fin k, c j • β j = γ t := by
    intro t
    exact (Submodule.mem_span_range_iff_exists_fun K).mp (b t).property
  let B : Matrix (Fin k) (Fin d) K := Matrix.of fun j t ↦ (hγ_mem t).choose j
  have hMγ : mooreMatrix K L r γ = mooreMatrix K L r β * B.map (algebraMap K L) := by
    rw [mooreMatrix_mul_map]
    congr 1
    ext t
    exact (hγ_mem t).choose_spec.symm
  have hrank_eq : (mooreMatrix K L r β).rank = (mooreMatrix K L r γ).rank := by
    apply le_antisymm
    · rw [hMβ]
      exact Matrix.rank_mul_le_left _ _
    · rw [hMγ]
      exact Matrix.rank_mul_le_left _ _
  rw [hrank_eq, rank_mooreMatrix_eq_min r hγ]

/-- When $r \ge \dim_K \mathrm{span}_K(\beta_0, \dots, \beta_{k - 1})$, the rank of
`mooreMatrix K L r β` over $L$ equals $\dim_K \mathrm{span}_K(\beta_0, \dots, \beta_{k - 1})$. -/
theorem rank_mooreMatrix_eq_finrank_span {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {r k : ℕ} (β : Fin k → L)
    (hr : Module.finrank K (Submodule.span K (Set.range β)) ≤ r) :
    (mooreMatrix K L r β).rank = Module.finrank K (Submodule.span K (Set.range β)) := by
  rw [rank_mooreMatrix_eq_min_finrank_span r β, min_eq_right hr]

/-- The square Moore matrix of any $K$-basis `b : Module.Basis (Fin k) K L` is invertible in
$M_k(L)$. -/
theorem isUnit_mooreMatrix_basis {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {k : ℕ} (b : Module.Basis (Fin k) K L) :
    IsUnit (mooreMatrix K L k b) :=
  isUnit_mooreMatrix_of_linearIndependent b.linearIndependent

/-- For $k \le r$ and $K$-linearly independent $\beta : \mathrm{Fin}\,k \to L$, right
multiplication by `mooreMatrix K L r β` has trivial kernel: $M_r(\beta) v = 0 \iff v = 0$. -/
theorem mulVec_mooreMatrix_eq_zero_iff {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {r k : ℕ} (hkr : k ≤ r) {β : Fin k → L} (hβ : LinearIndependent K β)
    (v : Fin k → L) :
    mooreMatrix K L r β *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩
  exact Matrix.mulVec_injective_iff.mpr (linearIndependent_col_mooreMatrix hkr hβ)
    (hv.trans (Matrix.mulVec_zero _).symm)

/-- For $K$-linearly independent $\beta : \mathrm{Fin}\,k \to L$, left multiplication by the
square Moore matrix `mooreMatrix K L k β` has trivial kernel: $u M_k(\beta) = 0 \iff u = 0$. -/
theorem vecMul_mooreMatrix_eq_zero_iff {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {k : ℕ} {β : Fin k → L} (hβ : LinearIndependent K β) (u : Fin k → L) :
    u ᵥ* mooreMatrix K L k β = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [hu, Matrix.zero_vecMul]⟩
  exact Matrix.vecMul_injective_of_isUnit (isUnit_mooreMatrix_of_linearIndependent hβ)
    (hu.trans (Matrix.zero_vecMul _).symm)

/-- For a Frobenius-power tuple $l \mapsto \alpha^{|K|^l}$, the $(i, j)$-entry of the Moore
matrix is $\alpha^{|K|^{i + j}}$. -/
theorem mooreMatrix_frobenius_apply (K L : Type*) [Fintype K] [Field L]
    (r k : ℕ) (α : L) (i : Fin r) (j : Fin k) :
    mooreMatrix K L r (fun l : Fin k ↦ α ^ (Fintype.card K ^ (l : ℕ))) i j =
      α ^ (Fintype.card K ^ ((i : ℕ) + (j : ℕ))) := by
  rw [mooreMatrix_apply, ← pow_mul, ← pow_add, add_comm]

/-- The square Moore matrix of a Frobenius-power tuple $l \mapsto \alpha^{|K|^l}$ is
symmetric. -/
theorem isSymm_mooreMatrix_frobenius (K L : Type*) [Fintype K] [Field L]
    (k : ℕ) (α : L) :
    (mooreMatrix K L k (fun l : Fin k ↦ α ^ (Fintype.card K ^ (l : ℕ)))).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, mooreMatrix_frobenius_apply, mooreMatrix_frobenius_apply, add_comm]

end RectangularAndRank

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Over $\mathbb{F}_2$, the $1 \times 1$ Moore matrix of the basis element $1$ is invertible. -/
theorem isUnit_mooreMatrix_one_zmod_two :
    IsUnit (mooreMatrix (ZMod 2) (ZMod 2) 1 (fun _ : Fin 1 ↦ (1 : ZMod 2))) := by
  refine isUnit_mooreMatrix_of_linearIndependent ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simpa using hg

/-- Over $\mathbb{F}_2$, the $2 \times 2$ Moore matrix of the linearly dependent tuple $(1, 1)$
is not invertible. -/
theorem not_isUnit_mooreMatrix_two_zmod_two :
    ¬ IsUnit (mooreMatrix (ZMod 2) (ZMod 2) 2 (fun _ : Fin 2 ↦ (1 : ZMod 2))) := by
  rw [isUnit_mooreMatrix_iff]
  intro hli
  have hsum : ∑ j : Fin 2, (1 : ZMod 2) • (1 : ZMod 2) = 0 := by decide
  have hone : (1 : ZMod 2) = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ZMod 2)) hsum 0
  exact one_ne_zero hone

/-- Over $\mathbb{F}_2$, the $3 \times 2$ Moore matrix of $(1, 1)$ has rank $1 < 2$. -/
theorem rank_mooreMatrix_three_two_zmod_two :
    (mooreMatrix (ZMod 2) (ZMod 2) 3 (fun _ : Fin 2 ↦ (1 : ZMod 2))).rank = 1 := by
  rw [rank_mooreMatrix_eq_min_finrank_span]
  have hspan : Submodule.span (ZMod 2) (Set.range (fun _ : Fin 2 ↦ (1 : ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    fin_cases x
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨0, rfl⟩
  rw [hspan, finrank_top, Module.finrank_self]
  decide

/-- Non-vacuity and sharpness witness over a quadratic extension of $\mathbb{F}_2$: there exists
a degree-$2$ extension $E / \mathbb{F}_2$ and a $2$-element $\mathbb{F}_2$-basis
$b : \mathrm{Fin}\,2 \to E$ whose $2 \times 2$ Moore matrix is invertible, whereas the
$2 \times 2$ Moore matrix of the constant tuple $(1, 1)$ is not invertible. -/
theorem exists_quadratic_extension_mooreMatrix_witness :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 2 ∧
        ∃ b : Fin 2 → E,
          LinearIndependent (ZMod 2) b ∧
          IsUnit (mooreMatrix (ZMod 2) E 2 b) ∧
          ¬ IsUnit (mooreMatrix (ZMod 2) E 2 (fun _ : Fin 2 ↦ (1 : E))) := by
  obtain ⟨E, instF, instFT, instA, hdeg⟩ :=
    exists_finiteField_extension (ZMod 2) (n := 2) (by omega)
  let b : Module.Basis (Fin 2) (ZMod 2) E := Module.finBasisOfFinrankEq (ZMod 2) E hdeg
  refine ⟨E, instF, instFT, instA, hdeg, b, b.linearIndependent,
    isUnit_mooreMatrix_basis b, ?_⟩
  rw [isUnit_mooreMatrix_iff]
  intro hli
  have hsum : ∑ j : Fin 2, (1 : ZMod 2) • (1 : E) = 0 := by
    rw [Fin.sum_univ_two, ← add_smul]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  have hone : (1 : ZMod 2) = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ZMod 2)) hsum 0
  exact one_ne_zero hone

end Witnesses

end FiniteField
