module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.MooreMatrix
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# $q$-Linearized Polynomials of Bounded Degree, Moore Matrices, and Dickson's Matrix Criterion

This module develops the matrix-theoretic criterion of Lidl and Niederreiter for $q$-linearized
permutation polynomials over finite field extensions, together with base-field specialization to
circulant matrices and concrete witnesses in degree $3$:

1. **Bounded-degree $q$-linearized polynomials (`PaperLib.Polynomial.qLinearizedFin`)**: over any
   semiring $R$, the $q$-linearized polynomial $\sum_{i = 0}^{n - 1} c_i X^{q^i} \in R[X]$ generated
   by a coefficient tuple $c : \mathrm{Fin}\, n \to R$, its evaluation formula, bridge to Ore's lift
   `Polynomial.qLinearizedMap`, $q$-linearized predicate membership, $q^i$-coefficient recovery for
   $1 < q$, coefficient-ring functoriality, and degree-$3$ expansions.
2. **Root criterion for $q$-linearized permutation polynomials**: over a finite field extension
   $E / F$ with $q = |F|$, a $q$-linearized polynomial $P \in E[X]$ permutes $E$ if and only if
   $0$ is its sole root in $E$
   (`PaperLib.FiniteField.isPermutation_iff_forall_eval_eq_zero_of_isQLinearized`,
   `PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_forall_eval_eq_zero`).
3. **Moore and Dickson ($q$-circulant) matrices (`FiniteField.mooreMatrix`,
   `PaperLib.FiniteField.dicksonMatrix`)**: the Moore matrix $M(\alpha) = (\alpha_k^{q^j})_{j,k}$
   and the Dickson matrix $D(c) = (c_{j - i}^{q^i})_{i,j}$, their base-change and degree-$3$
   explicit forms, nonvanishing of $\det M(\alpha)$ for $F$-linearly independent tuples $\alpha$ of
   length $n = [E : F]$ (`FiniteField.det_mooreMatrix_ne_zero_of_linearIndependent`), the
   intertwining identity $D(c) M(\alpha) = M(P(\alpha))$
   (`PaperLib.FiniteField.dicksonMatrix_mul_mooreMatrix`), and the Dickson matrix permutation
   criterion `PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero`.
4. **Base-field circulant specialization and concrete degree-$3$ witnesses**: when the coefficients
   lie in the base field $F$, $D(c)$ becomes a classical circulant matrix over $F$ whose
   $3 \times 3$ determinant is $a^3 + b^3 + c^3 - 3abc$
   (`PaperLib.FiniteField.det_dicksonMatrix_algebraMap_fin_three`,
   `PaperLib.FiniteField.forall_eval_qLinearizedFin_fin_three_ne_zero_iff`), illustrated by positive
   and negative witnesses on `GaloisField 3 3` over `ZMod 3`.

## Main definitions

* `PaperLib.Polynomial.qLinearizedFin`: the bounded-degree $q$-linearized polynomial
  $\sum_{i = 0}^{n - 1} c_i X^{q^i} \in R[X]$.
* `PaperLib.FiniteField.dicksonMatrix`: the $n \times n$ Dickson ($q$-circulant) matrix
  $D(c) = (c_{j - i}^{q^i})_{i, j}$.

## Main results

* `PaperLib.Polynomial.eval_qLinearizedFin`, `PaperLib.Polynomial.qLinearizedFin_eq_qLinearizedMap`,
  `PaperLib.Polynomial.isQLinearized_qLinearizedFin`,
  `PaperLib.Polynomial.coeff_qLinearizedFin_pow`, `PaperLib.Polynomial.qLinearizedFin_map`,
  `PaperLib.Polynomial.qLinearizedFin_fin_three`,
  `PaperLib.Polynomial.eval_qLinearizedFin_fin_three`: bounded-degree $q$-linearized polynomial API.
* `PaperLib.FiniteField.isPermutation_iff_forall_eval_eq_zero_of_isQLinearized`,
  `PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_forall_eval_eq_zero`: root criterion for
  $q$-linearized permutation polynomials over finite fields.
* `PaperLib.FiniteField.dicksonMatrix_apply`, `PaperLib.FiniteField.dicksonMatrix_fin_three`,
  `PaperLib.FiniteField.dicksonMatrix_algebraMap`,
  `PaperLib.FiniteField.dicksonMatrix_mul_mooreMatrix`,
  `PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero`: Dickson matrix
  API, Moore--Dickson intertwining identity, and Dickson's determinant criterion.
* `PaperLib.FiniteField.det_dicksonMatrix_algebraMap_fin_three`,
  `PaperLib.FiniteField.det_dicksonMatrix_algebraMap_fin_three_of`,
  `PaperLib.FiniteField.forall_eval_qLinearizedFin_fin_three_ne_zero_iff`: cubic base-field
  circulant determinant criterion and concrete witnesses on `GaloisField 3 3` over `ZMod 3`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, doi:10.1017/cbo9780511525926.
* Ø. Ore, *On a Special Class of Polynomials*, Transactions of the American Mathematical Society
  (1933), doi:10.1090/s0002-9947-1933-1501703-0.
* R. Lidl, G. L. Mullen, and G. Turnwald, *Dickson Polynomials*, Longman Scientific & Technical,
  Harlow, 1993, ISBN:0-582-09119-5.
* João Paulo Guardieiro, Adler Marques, Luciane Quoos, Guilherme Tizziotti, *On planar functions
  over $\mathbb{F}_{q^3}$*, arXiv:2605.26263 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped _root_.Polynomial

namespace PaperLib

/-! ### 1. Bounded-Degree $q$-Linearized Polynomials -/

namespace Polynomial

open _root_.Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The bounded-degree $q$-linearized polynomial $\sum_{i = 0}^{n - 1} c_i X^{q^i} \in R[X]$
associated to a coefficient tuple $c : \mathrm{Fin}\, n \to R$. -/
noncomputable def qLinearizedFin (q : ℕ) {n : ℕ} (c : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (c i) * X ^ (q ^ (i : ℕ))

/-- Definitional unfolding of `PaperLib.Polynomial.qLinearizedFin`. -/
theorem qLinearizedFin_def (q : ℕ) {n : ℕ} (c : Fin n → R) :
    qLinearizedFin q c = ∑ i : Fin n, C (c i) * X ^ (q ^ (i : ℕ)) := by
  rfl

/-- Evaluating `PaperLib.Polynomial.qLinearizedFin q c` at $x \in R$ yields
$\sum_{i = 0}^{n - 1} c_i x^{q^i}$. -/
@[simp, grind =]
theorem eval_qLinearizedFin (q : ℕ) {n : ℕ} (c : Fin n → R) (x : R) :
    (qLinearizedFin q c).eval x = ∑ i : Fin n, c i * x ^ (q ^ (i : ℕ)) := by
  simp [qLinearizedFin_def, eval_finsetSum]

/-- `PaperLib.Polynomial.qLinearizedFin q c` is the image of $\sum_{i = 0}^{n - 1} c_i X^i$ under
Ore's $q$-linearized lift `Polynomial.qLinearizedMap`. -/
theorem qLinearizedFin_eq_qLinearizedMap (q : ℕ) {n : ℕ} (c : Fin n → R) :
    qLinearizedFin q c = qLinearizedMap R q (∑ i : Fin n, C (c i) * X ^ (i : ℕ)) := by
  rw [qLinearizedFin_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qLinearizedMap_C_mul_X_pow]

/-- Every `PaperLib.Polynomial.qLinearizedFin q c` is $q$-linearized. -/
theorem isQLinearized_qLinearizedFin (q : ℕ) {n : ℕ} (c : Fin n → R) :
    (qLinearizedFin q c).IsQLinearized q := by
  rw [qLinearizedFin_eq_qLinearizedMap]
  exact isQLinearized_qLinearizedMap q _

/-- For $1 < q$, the $q^i$-th coefficient of `PaperLib.Polynomial.qLinearizedFin q c` is `c i`. -/
@[simp]
theorem coeff_qLinearizedFin_pow {q : ℕ} (hq : 1 < q) {n : ℕ} (c : Fin n → R) (i : Fin n) :
    (qLinearizedFin q c).coeff (q ^ (i : ℕ)) = c i := by
  rw [qLinearizedFin_eq_qLinearizedMap, coeff_qLinearizedMap_pow hq, finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial, coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right fun hval ↦ hji (Fin.ext hval.symm)
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Mapping coefficients of `PaperLib.Polynomial.qLinearizedFin q c` along a semiring homomorphism
$\varphi$ commutes with `PaperLib.Polynomial.qLinearizedFin`. -/
theorem qLinearizedFin_map {S : Type*} [Semiring S] (φ : R →+* S) (q : ℕ) {n : ℕ}
    (c : Fin n → R) :
    (qLinearizedFin q c).map φ = qLinearizedFin q (fun i ↦ φ (c i)) := by
  simp [qLinearizedFin_def, _root_.Polynomial.map_sum]

/-- Explicit expansion of `PaperLib.Polynomial.qLinearizedFin` on `Fin 3`. -/
theorem qLinearizedFin_fin_three (q : ℕ) (v : Fin 3 → R) :
    qLinearizedFin q v = C (v 2) * X ^ (q ^ 2) + C (v 1) * X ^ q + C (v 0) * X := by
  rw [qLinearizedFin_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  abel

/-- Explicit evaluation formula for `PaperLib.Polynomial.qLinearizedFin` on `Fin 3`. -/
theorem eval_qLinearizedFin_fin_three (q : ℕ) (v : Fin 3 → R) (x : R) :
    (qLinearizedFin q v).eval x = v 2 * x ^ (q ^ 2) + v 1 * x ^ q + v 0 * x := by
  rw [qLinearizedFin_fin_three]
  simp only [eval_add, eval_C_mul, eval_X, eval_X_pow]

end Semiring

end Polynomial

/-! ### 2. Root Criterion, Moore Matrices, and Dickson Matrices -/

namespace FiniteField

open _root_.FiniteField

section RootCriterion

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- A $|F|$-linearized polynomial $P \in E[X]$ over a finite field extension $E / F$ is a
permutation polynomial of $E$ if and only if $0$ is its only root in $E$. -/
theorem isPermutation_iff_forall_eval_eq_zero_of_isQLinearized {P : E[X]}
    (hP : P.IsQLinearized (Nat.card F)) :
    P.IsPermutation ↔ ∀ x : E, P.eval x = 0 → x = 0 := by
  refine ⟨fun hperm x hx ↦ ?_, fun hroot ↦ ?_⟩
  · exact hperm.1 (hx.trans (hP.eval_zero Finite.one_lt_card).symm)
  · rw [_root_.Polynomial.isPermutation_iff_injective]
    intro x y hxy
    have hxy' : P.eval x = P.eval y := hxy
    rw [← sub_eq_zero]
    exact hroot (x - y) (by rw [hP.eval_sub, hxy', sub_self])

/-- A bounded-degree $|F|$-linearized polynomial `PaperLib.Polynomial.qLinearizedFin (Nat.card F) c`
is a permutation polynomial of $E$ if and only if $0$ is its only root in $E$. -/
theorem isPermutation_qLinearizedFin_iff_forall_eval_eq_zero {n : ℕ} (c : Fin n → E) :
    (Polynomial.qLinearizedFin (Nat.card F) c).IsPermutation ↔
      ∀ x : E, (Polynomial.qLinearizedFin (Nat.card F) c).eval x = 0 → x = 0 :=
  isPermutation_iff_forall_eval_eq_zero_of_isQLinearized
    (Polynomial.isQLinearized_qLinearizedFin (Nat.card F) c)

end RootCriterion

section MooreAndDickson

/-- The $n \times n$ Dickson ($q$-circulant) matrix $D(c) = (c_{j - i}^{q^i})_{i,j}$ associated
to a coefficient tuple $c : \mathrm{Fin}\, n \to E$. -/
@[expose] noncomputable def dicksonMatrix (q : ℕ) {E : Type*} [Semiring E]
    {n : ℕ} (c : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j : Fin n ↦ c (j - i) ^ (q ^ (i : ℕ))

/-- Definitional unfolding of `PaperLib.FiniteField.dicksonMatrix`. -/
theorem dicksonMatrix_def (q : ℕ) {E : Type*} [Semiring E]
    {n : ℕ} (c : Fin n → E) :
    dicksonMatrix q c = Matrix.of fun i j : Fin n ↦ c (j - i) ^ (q ^ (i : ℕ)) := by
  rfl

/-- Entrywise evaluation of `PaperLib.FiniteField.dicksonMatrix`. -/
@[simp, grind =]
theorem dicksonMatrix_apply (q : ℕ) {E : Type*} [Semiring E] {n : ℕ}
    (c : Fin n → E) (i j : Fin n) :
    dicksonMatrix q c i j = c (j - i) ^ (q ^ (i : ℕ)) := by
  rfl

/-- Explicit $3 \times 3$ matrix form of `PaperLib.FiniteField.dicksonMatrix`. -/
theorem dicksonMatrix_fin_three (q : ℕ) {E : Type*} [Semiring E]
    (c : Fin 3 → E) :
    dicksonMatrix q c = Matrix.of
      ![![c 0, c 1, c 2],
        ![c 2 ^ q, c 0 ^ q, c 1 ^ q],
        ![c 1 ^ (q ^ 2), c 2 ^ (q ^ 2), c 0 ^ (q ^ 2)]] := by
  have h1 : (-1 : Fin 3) = 2 := rfl
  have h2 : (-2 : Fin 3) = 1 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- When coefficients come from the finite base field $F$ via `algebraMap F E`, every Frobenius
power fixes them, so the Dickson matrix reduces to a classical circulant matrix over $F$ mapped to
$E$. -/
theorem dicksonMatrix_algebraMap {F E : Type*} [Field F] [Finite F] [Semiring E] [Algebra F E]
    {n : ℕ} (v : Fin n → F) :
    dicksonMatrix (Nat.card F) (fun i ↦ algebraMap F E (v i)) =
      (Matrix.of fun i j : Fin n ↦ v (j - i)).map (algebraMap F E) := by
  let _ := Fintype.ofFinite F
  ext i j
  simp only [dicksonMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← map_pow]
  congr 1
  induction (i : ℕ) with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, _root_.FiniteField.pow_card]

end MooreAndDickson

/-! ### 3. Moore Nonvanishing and Dickson's Determinant Criterion -/

section Criterion

private lemma pow_natCard_pow_eq_self {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n : ℕ} (hn : Module.finrank F E = n) (x : E) :
    x ^ (Nat.card F ^ n) = x := by
  let _ := Fintype.ofFinite E
  have hcard : Nat.card E = Nat.card F ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hn]
  rw [← hcard, Nat.card_eq_fintype_card, _root_.FiniteField.pow_card]

private lemma pow_natCard_pow_add_fin {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n : ℕ} (hn : Module.finrank F E = n) (x : E) (m i : Fin n) :
    x ^ (Nat.card F ^ ((m : ℕ) + (i : ℕ))) = x ^ (Nat.card F ^ ((m + i : Fin n) : ℕ)) := by
  have hn0 : n ≠ 0 := by
    have hpos := Module.finrank_pos (R := F) (M := E)
    omega
  let _ : NeZero n := ⟨hn0⟩
  have hdiv : ((m : ℕ) + (i : ℕ)) = n * (((m : ℕ) + (i : ℕ)) / n) + ((m + i : Fin n) : ℕ) := by
    rw [Fin.val_add]
    exact (Nat.div_add_mod _ n).symm
  rw [hdiv, pow_add (Nat.card F), pow_mul x]
  have hfix : ∀ k : ℕ, x ^ (Nat.card F ^ (n * k)) = x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, pow_natCard_pow_eq_self hn]
  rw [hfix]

/-- **Intertwining identity**: multiplying the Dickson matrix $D(c)$ by the canonical Moore matrix
`FiniteField.mooreMatrix F E n α` on the right evaluates
`PaperLib.Polynomial.qLinearizedFin (Nat.card F) c` on the tuple $\alpha$. -/
theorem dicksonMatrix_mul_mooreMatrix {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {n : ℕ} (hn : Module.finrank F E = n) (c α : Fin n → E) :
    dicksonMatrix (Nat.card F) c * mooreMatrix F E n α =
      mooreMatrix F E n (fun k ↦ (Polynomial.qLinearizedFin (Nat.card F) c).eval (α k)) := by
  have hn0 : n ≠ 0 := (hn ▸ Module.finrank_pos (R := F) (M := E)).ne'
  let _ : NeZero n := ⟨hn0⟩
  ext i k
  rw [Matrix.mul_apply, mooreMatrix_apply, ← Nat.card_eq_fintype_card,
    Polynomial.eval_qLinearizedFin]
  rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E (i : ℕ), map_sum]
  have hterm : ∀ m : Fin n,
      ((_root_.FiniteField.frobeniusAlgHom F E) ^ (i : ℕ)) (c m * α k ^ (Nat.card F ^ (m : ℕ))) =
        c m ^ (Nat.card F ^ (i : ℕ)) * α k ^ (Nat.card F ^ ((m + i : Fin n) : ℕ)) := fun m ↦ by
    rw [map_mul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, ← pow_mul, ← pow_add,
      pow_natCard_pow_add_fin hn]
  simp_rw [hterm]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  simp only [dicksonMatrix_apply, mooreMatrix_apply, ← Nat.card_eq_fintype_card,
    Equiv.subRight_apply, sub_add_cancel]

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- **Dickson matrix permutation criterion**: over a degree-$n$ finite field extension $E / F$,
`PaperLib.Polynomial.qLinearizedFin (Nat.card F) c` permutes $E$ if and only if the Dickson matrix
`PaperLib.FiniteField.dicksonMatrix (Nat.card F) c` has nonzero determinant. -/
theorem isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero {n : ℕ}
    (hn : Module.finrank F E = n) (c : Fin n → E) :
    (Polynomial.qLinearizedFin (Nat.card F) c).IsPermutation ↔
      (dicksonMatrix (Nat.card F) c).det ≠ 0 := by
  let _ := Fintype.ofFinite F
  have := Module.finite_of_finite F (M := E)
  let b : Module.Basis (Fin n) F E := Module.finBasisOfFinrankEq F E hn
  let P := Polynomial.qLinearizedFin (Nat.card F) c
  have hP := Polynomial.isQLinearized_qLinearizedFin (Nat.card F) c
  let β : Fin n → E := fun k ↦ P.eval (b k)
  have hmul_det : (dicksonMatrix (Nat.card F) c).det * (mooreMatrix F E n b).det =
      (mooreMatrix F E n β).det := by
    rw [← Matrix.det_mul, dicksonMatrix_mul_mooreMatrix hn c b]
  have hM_ne : (mooreMatrix F E n b).det ≠ 0 :=
    det_mooreMatrix_ne_zero_of_linearIndependent b.linearIndependent
  constructor
  · intro hperm
    have hinj : Function.Injective hP.evalLinearMap := hperm.1
    have hβ_li : LinearIndependent F β :=
      b.linearIndependent.map' hP.evalLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    have hMβ_ne : (mooreMatrix F E n β).det ≠ 0 :=
      det_mooreMatrix_ne_zero_of_linearIndependent hβ_li
    intro h0
    rw [h0, zero_mul] at hmul_det
    exact hMβ_ne hmul_det.symm
  · intro hdet
    have hMβ_ne : (mooreMatrix F E n β).det ≠ 0 := by
      rw [← hmul_det]
      exact mul_ne_zero hdet hM_ne
    have hβ_li : LinearIndependent F β := (det_mooreMatrix_ne_zero_iff (K := F) β).mp hMβ_ne
    rw [isPermutation_qLinearizedFin_iff_forall_eval_eq_zero c]
    intro x hx
    have hsum_zero : ∑ k : Fin n, b.repr x k • β k = 0 := by
      have hlin : ∑ k : Fin n, b.repr x k • hP.evalLinearMap (b k) =
          hP.evalLinearMap (∑ k : Fin n, b.repr x k • b k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul]
      have hx' : hP.evalLinearMap (∑ k : Fin n, b.repr x k • b k) = 0 := by
        rwa [b.sum_repr x, _root_.Polynomial.IsQLinearized.evalLinearMap_apply]
      exact hlin.trans hx'
    have hcoeff : ∀ k : Fin n, b.repr x k = 0 :=
      (Fintype.linearIndependent_iff.mp hβ_li) _ hsum_zero
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoeff k, zero_smul]

end Criterion

/-! ### 4. Cubic Base-Field Specialization and Concrete Witnesses -/

section FinThree

/-- Determinant of the $3 \times 3$ Dickson matrix for a coefficient tuple coming from the finite
base field $F$. -/
theorem det_dicksonMatrix_algebraMap_fin_three {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] (v : Fin 3 → F) :
    (dicksonMatrix (Nat.card F) (fun i : Fin 3 ↦ algebraMap F E (v i))).det =
      algebraMap F E (v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 - 3 * v 0 * v 1 * v 2) := by
  rw [dicksonMatrix_algebraMap]
  change ((algebraMap F E).mapMatrix (Matrix.of fun i j : Fin 3 ↦ v (j - i))).det = _
  rw [← RingHom.map_det]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have h01 : (0 - 1 : Fin 3) = 2 := by decide
  have h02 : (0 - 2 : Fin 3) = 1 := by decide
  have h10 : (1 - 0 : Fin 3) = 1 := by decide
  have h12 : (1 - 2 : Fin 3) = 2 := by decide
  have h20 : (2 - 0 : Fin 3) = 2 := by decide
  have h21 : (2 - 1 : Fin 3) = 1 := by decide
  simp only [sub_self, h01, h02, h10, h12, h20, h21]
  ring

/-- Tuple specialization of `PaperLib.FiniteField.det_dicksonMatrix_algebraMap_fin_three` to
`![c, b, a]`. -/
theorem det_dicksonMatrix_algebraMap_fin_three_of {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] (a b c : F) :
    (dicksonMatrix (Nat.card F) (fun i : Fin 3 ↦ algebraMap F E (![c, b, a] i))).det =
      algebraMap F E (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) := by
  rw [det_dicksonMatrix_algebraMap_fin_three]
  congr 1
  have h0 : (![c, b, a] : Fin 3 → F) 0 = c := rfl
  have h1 : (![c, b, a] : Fin 3 → F) 1 = b := rfl
  have h2 : (![c, b, a] : Fin 3 → F) 2 = a := rfl
  rw [h0, h1, h2]
  ring

/-- Over a degree-$3$ finite field extension $E / F$ ($q = |F|$), the trinomial
$a x^{q^2} + b x^q + c x$ ($a, b, c \in F$) has no nonzero roots in $E$ if and only if
$a^3 + b^3 + c^3 - 3abc \neq 0$ in $F$. -/
theorem forall_eval_qLinearizedFin_fin_three_ne_zero_iff {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (hdeg : Module.finrank F E = 3) (a b c : F) :
    (∀ x : E, x ≠ 0 →
      algebraMap F E a * x ^ (Nat.card F ^ 2) + algebraMap F E b * x ^ Nat.card F +
        algebraMap F E c * x ≠ 0) ↔
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 0 := by
  let w : Fin 3 → E := fun i ↦ algebraMap F E (![c, b, a] i)
  have heval : ∀ x : E, (Polynomial.qLinearizedFin (Nat.card F) w).eval x =
      algebraMap F E a * x ^ (Nat.card F ^ 2) + algebraMap F E b * x ^ Nat.card F +
        algebraMap F E c * x := fun x ↦ by
    rw [Polynomial.eval_qLinearizedFin_fin_three]
    simp [w]
  have hroot : (∀ x : E, x ≠ 0 →
      algebraMap F E a * x ^ (Nat.card F ^ 2) + algebraMap F E b * x ^ Nat.card F +
        algebraMap F E c * x ≠ 0) ↔
      (∀ x : E, (Polynomial.qLinearizedFin (Nat.card F) w).eval x = 0 → x = 0) := by
    refine ⟨fun h x hx ↦ ?_, fun h x hx hfx ↦ hx (h x (by rwa [heval]))⟩
    by_contra hx0
    exact h x hx0 ((heval x).symm.trans hx)
  rw [hroot, ← isPermutation_qLinearizedFin_iff_forall_eval_eq_zero w,
    isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero hdeg w,
    det_dicksonMatrix_algebraMap_fin_three_of, ne_eq, ne_eq,
    ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]

end FinThree

section Witnesses

private theorem finrank_zmod_three_galoisField_three_three :
    Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
  GaloisField.finrank 3 (by decide)

/-- Concrete positive witness on `GaloisField 3 3` over `ZMod 3`: the Dickson matrix of
`![1, -1, 1]` has nonzero determinant. -/
private theorem dicksonMatrix_det_witness_galoisField_three_three_ne_zero :
    (dicksonMatrix (Nat.card (ZMod 3))
      (fun i : Fin 3 ↦ algebraMap (ZMod 3) (GaloisField 3 3) (![1, -1, 1] i))).det ≠ 0 := by
  rw [det_dicksonMatrix_algebraMap_fin_three_of, ne_eq,
    ← map_zero (algebraMap (ZMod 3) (GaloisField 3 3)),
    (algebraMap (ZMod 3) (GaloisField 3 3)).injective.eq_iff]
  decide

/-- Concrete positive witness on `GaloisField 3 3` over `ZMod 3`: $X^9 - X^3 + X$ is a permutation
polynomial of `GaloisField 3 3`. -/
private theorem isPermutation_qLinearizedFin_witness_galoisField_three_three :
    (Polynomial.qLinearizedFin (Nat.card (ZMod 3))
      (fun i : Fin 3 ↦ algebraMap (ZMod 3) (GaloisField 3 3) (![1, -1, 1] i))).IsPermutation :=
  (isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero
    finrank_zmod_three_galoisField_three_three _).mpr
    dicksonMatrix_det_witness_galoisField_three_three_ne_zero

/-- Concrete positive witness on `GaloisField 3 3`: the trinomial $x^9 - x^3 + x$ has $0$ as its
sole root in `GaloisField 3 3`. -/
private theorem forall_eval_witness_galoisField_three_three_eq_zero :
    ∀ x : GaloisField 3 3, x ^ 9 - x ^ 3 + x = 0 → x = 0 := by
  have hne : ∀ x : GaloisField 3 3, x ≠ 0 →
      algebraMap (ZMod 3) (GaloisField 3 3) 1 * x ^ (Nat.card (ZMod 3) ^ 2) +
        algebraMap (ZMod 3) (GaloisField 3 3) (-1) * x ^ Nat.card (ZMod 3) +
        algebraMap (ZMod 3) (GaloisField 3 3) 1 * x ≠ 0 :=
    (forall_eval_qLinearizedFin_fin_three_ne_zero_iff
      finrank_zmod_three_galoisField_three_three 1 (-1) 1).mpr (by decide)
  intro x hx
  by_contra hx0
  apply hne x hx0
  simpa [Nat.card_zmod, sub_eq_add_neg] using hx

/-- Concrete negative witness on `GaloisField 3 3` over `ZMod 3`: the Dickson matrix of
`![1, 1, 1]` has determinant $0$. -/
private theorem dicksonMatrix_det_witness_galoisField_three_three_eq_zero :
    (dicksonMatrix (Nat.card (ZMod 3))
      (fun i : Fin 3 ↦ algebraMap (ZMod 3) (GaloisField 3 3) (![1, 1, 1] i))).det = 0 := by
  rw [det_dicksonMatrix_algebraMap_fin_three_of]
  have h0 : (1 ^ 3 + 1 ^ 3 + 1 ^ 3 - 3 * 1 * 1 * 1 : ZMod 3) = 0 := by decide
  rw [h0, map_zero]

/-- Concrete negative witness on `GaloisField 3 3` over `ZMod 3`: $X^9 + X^3 + X$ is not a
permutation polynomial of `GaloisField 3 3`. -/
private theorem not_isPermutation_qLinearizedFin_witness_galoisField_three_three :
    ¬ (Polynomial.qLinearizedFin (Nat.card (ZMod 3))
      (fun i : Fin 3 ↦ algebraMap (ZMod 3) (GaloisField 3 3) (![1, 1, 1] i))).IsPermutation := by
  rw [isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero
    finrank_zmod_three_galoisField_three_three, not_not]
  exact dicksonMatrix_det_witness_galoisField_three_three_eq_zero

/-- Concrete negative witness on `GaloisField 3 3`: the trinomial $x^9 + x^3 + x$ has a nonzero
root in `GaloisField 3 3`. -/
theorem exists_ne_zero_eval_witness_galoisField_three_three :
    ∃ x : GaloisField 3 3, x ≠ 0 ∧ x ^ 9 + x ^ 3 + x = 0 := by
  have hnot : ¬ ∀ x : GaloisField 3 3, x ≠ 0 →
      algebraMap (ZMod 3) (GaloisField 3 3) 1 * x ^ (Nat.card (ZMod 3) ^ 2) +
        algebraMap (ZMod 3) (GaloisField 3 3) 1 * x ^ Nat.card (ZMod 3) +
        algebraMap (ZMod 3) (GaloisField 3 3) 1 * x ≠ 0 := by
    rw [forall_eval_qLinearizedFin_fin_three_ne_zero_iff
      finrank_zmod_three_galoisField_three_three 1 1 1]
    decide
  push Not at hnot
  rcases hnot with ⟨x, hx0, hx⟩
  refine ⟨x, hx0, ?_⟩
  simpa [Nat.card_zmod] using hx

end Witnesses

end FiniteField

end PaperLib
