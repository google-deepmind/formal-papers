module

public import TauCeti.Combinatorics.Young.Rect.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import Mathlib.Algebra.Polynomial.Div
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Macdonald's 7th Variation Alternants and Schur Polynomials

Over a finite field $F = \mathbb{F}_q$ with $q = |F|$ elements and any commutative $F$-algebra $A$,
Macdonald's 7th variation of the Schur functions replaces the ordinary powers $x_i^{\alpha_j}$
in the alternant determinant by iterated Frobenius powers $x_i^{q^{\alpha_j}}$:
\[
  A_\alpha(x_0, \dots, x_{n-1}) := \det\bigl(x_i^{q^{\alpha_j}}\bigr)_{0 \le i, j < n}.
\]
Because the $q^k$-th power map is $F$-linear on every commutative $F$-algebra $A$, the resulting
$q$-alternant is $\mathrm{SL}_n(F)$-invariant and scales by $\det(g)$ under any
$g \in \mathrm{GL}_n(F)$. For the staircase exponent tuple $\delta_n(j) = n - 1 - j$, the universal
staircase $q$-alternant in $F[X_0, \dots, X_{n-1}]$ factors into a Moore-type product of all monic
$F$-linear forms,
\[
  A_{\delta_n} = \prod_{k=0}^{n-1} \prod_{v \in F^{n-1-k}}
    \Bigl(X_k + \sum_{j > k} v_j X_j\Bigr),
\]
which divides every $q$-alternant $A_\alpha$ universally in $F[X_0, \dots, X_{n-1}]$. Dividing
$A_{\lambda + \delta_n}$ by $A_{\delta_n}$ in $F[X_0, \dots, X_{n-1}]$ produces the
$\mathrm{GL}_n(F)$-invariant universal 7th-variation Schur polynomial
$S_\lambda(X_0, \dots, X_{n-1})$ for every Young diagram $\lambda$ with $\lambda'_0 \le n$.
Evaluation on any basis of a finite-dimensional $F$-subspace $V \subseteq A$ is therefore
independent of the choice of basis and defines $S_\lambda(V) \in A$, along with the complete
homogeneous and elementary specializations $H_r(V) = S_{(r)}(V)$ and $E_r(V) = S_{(1^r)}(V)$.

## Main declarations

- `SeventhVariation.qAlternant`, `SeventhVariation.qAlternant_def`,
  `SeventhVariation.map_qAlternant`, `SeventhVariation.qAlternant_col_eq`,
  `SeventhVariation.qAlternant_eq_zero_of_linear_dep`, `SeventhVariation.qAlternant_matrix_smul`:
  the $q$-alternant determinant in any commutative $F$-algebra $A$, functoriality under $F$-algebra
  homomorphisms, column-repetition vanishing, linear-dependence vanishing, and matrix-action
  determinant scaling.
- `SeventhVariation.mvQAlternant`, `SeventhVariation.staircase`,
  `SeventhVariation.strictAnti_staircase`, `SeventhVariation.mvQAlternant_staircase_ne_zero`:
  the universal $q$-alternant in $F[X_0, \dots, X_{n-1}]$ and nonvanishing on $\delta_n$.
- `SeventhVariation.mooreLinearProd`, `SeventhVariation.finSuccEquiv_mvQAlternant_staircase`,
  `SeventhVariation.mvQAlternant_staircase_eq_mooreLinearProd`,
  `SeventhVariation.mooreLinearProd_dvd_of_forall_linear_zero`,
  `SeventhVariation.mvQAlternant_staircase_dvd`: the Moore linear-form product, recursive
  `finSuccEquiv` factorization of $A_{\delta_{n+1}}$, and universal divisibility
  $A_{\delta_n} \mid A_\alpha$.
- `SeventhVariation.mvSeventhSchur`, `SeventhVariation.mvSeventhSchur_mul_staircase`,
  `SeventhVariation.mvSeventhSchur_bot`, `SeventhVariation.mvSeventhSchur_of_lt_colLen`,
  `SeventhVariation.gl_invariant_mvSeventhSchur`: universal 7th-variation Schur polynomials and
  $\mathrm{GL}_n(F)$-invariance.
- `SeventhVariation.seventhSchur`, `SeventhVariation.seventhSchur_eq_aeval_basis`,
  `SeventhVariation.seventhH`, `SeventhVariation.seventhE`, `SeventhVariation.map_seventhSchur`,
  `SeventhVariation.map_seventhH`, `SeventhVariation.map_seventhE`: basis-independent subspace
  Schur, complete homogeneous, and elementary elements together with injective $F$-algebra
  functoriality and concrete finite-field/polynomial witnesses.

## Source correspondence

- I. G. Macdonald, *Schur functions: theme and variations*, Actes 28e Séminaire Lotharingien,
  Publ. I.R.M.A. Strasbourg (1992), pp. 5–39 (7th Variation).
- David Goss, *Basic Structures of Function Field Arithmetic*, Springer (1998), Section 1.3.

## References

* Darij Grinberg, *The V/L recursion for Macdonald's 7th Variation Schur polynomials*,
  arXiv:2605.26775 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SeventhVariation

open Finset MvPolynomial
open scoped Polynomial

/-! ### 1. $q$-Alternants and the Staircase -/

section QAlternant

/-- The $q$-alternant $\det(x_i^{q^{\alpha_j}})_{0 \le i, j < n}$ in a commutative ring $A$
for parameter $q = |F|$ where $F$ is a type (typically a finite field). -/
noncomputable def qAlternant (F : Type*) {A : Type*} [CommRing A]
    {n : ℕ} (x : Fin n → A) (α : Fin n → ℕ) : A :=
  (Matrix.of fun i j ↦ x i ^ (Nat.card F ^ α j)).det

/-- Definitional expansion of `SeventhVariation.qAlternant`. -/
theorem qAlternant_def (F : Type*) {A : Type*} [CommRing A]
    {n : ℕ} (x : Fin n → A) (α : Fin n → ℕ) :
    qAlternant F x α = (Matrix.of fun i j ↦ x i ^ (Nat.card F ^ α j)).det := rfl

/-- Applying a ring homomorphism `ψ : A →+* B` commutes with `SeventhVariation.qAlternant`. -/
@[simp, grind =]
theorem map_qAlternant (F : Type*) {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) {n : ℕ} (x : Fin n → A) (α : Fin n → ℕ) :
    ψ (qAlternant F x α) = qAlternant F (ψ ∘ x) α := by
  rw [qAlternant_def, qAlternant_def, RingHom.map_det]; congr 1; ext i j; simp [Function.comp_apply]

/-- A $q$-alternant vanishes whenever two distinct columns share the same exponent. -/
theorem qAlternant_col_eq (F : Type*) {A : Type*} [CommRing A]
    {n : ℕ} (x : Fin n → A) {α : Fin n → ℕ} {j k : Fin n} (hjk : j ≠ k) (hα : α j = α k) :
    qAlternant F x α = 0 :=
  Matrix.det_zero_of_column_eq hjk fun i ↦ by simp [hα]

/-- Iterated Frobenius power on a commutative $F$-algebra $A$ is $F$-linear on finite sums. -/
private lemma sum_smul_pow_natCard_pow (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] {m : ℕ} (c : Fin m → F) (x : Fin m → A) (k : ℕ) :
    (∑ i : Fin m, c i • x i) ^ (Nat.card F ^ k) =
      ∑ i : Fin m, c i • x i ^ (Nat.card F ^ k) := by
  let _ := Fintype.ofFinite F
  let φ : A →ₐ[F] A := FiniteField.frobeniusAlgHom F A ^ k
  calc
    (∑ i : Fin m, c i • x i) ^ (Nat.card F ^ k)
        = φ (∑ i : Fin m, c i • x i) :=
          (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A k _).symm
    _ = ∑ i : Fin m, c i • φ (x i) := by simp only [map_sum, map_smul]
    _ = ∑ i : Fin m, c i • x i ^ (Nat.card F ^ k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A k]

/-- A $q$-alternant evaluated on an $F$-linearly dependent family of elements in any commutative
$F$-algebra $A$ vanishes. -/
theorem qAlternant_eq_zero_of_linear_dep (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] {n : ℕ} {x : Fin n → A} {c : Fin n → F} (hc : c ≠ 0)
    (hcx : ∑ i, c i • x i = 0) (α : Fin n → ℕ) : qAlternant F x α = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  dsimp only [Pi.zero_apply] at hi₀
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ x i ^ (Nat.card F ^ α j)
  let E : Matrix (Fin n) (Fin n) A :=
    Matrix.of fun i k ↦ if i = i₀ then algebraMap F A (c k) else if i = k then 1 else 0
  have hE_det : E.det = algebraMap F A (c i₀) := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [E]
    · intro σ _ hσ
      have hne : ∃ i : Fin n, i ≠ i₀ ∧ σ i ≠ i := by
        by_contra h
        push Not at h
        apply hσ
        ext i
        rcases eq_or_ne i i₀ with rfl | hi
        · by_contra hsi
          have hsi' : σ i ≠ i := fun h0 ↦ hsi (Fin.val_eq_of_eq h0 ▸ rfl)
          exact hsi' (σ.injective (h (σ i) hsi'))
        · exact congrArg Fin.val (h i hi)
      obtain ⟨i, hi1, hi2⟩ := hne
      have hzero : E.transpose (σ i) i = 0 := by simp [E, Matrix.transpose_apply, hi1, hi2.symm]
      have hprod : (∏ j : Fin n, E.transpose (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprod, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ 1))
  have hEM_zero : (E * M).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    rw [Matrix.mul_apply]
    have hrow : ∑ k : Fin n, E i₀ k * M k j = ∑ k : Fin n, c k • x k ^ (Nat.card F ^ α j) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [E, M, Algebra.smul_def]
    rw [hrow, ← sum_smul_pow_natCard_pow F c x (α j), hcx,
      zero_pow (pow_ne_zero (α j) (Finite.card_pos.ne'))]
  have hmul : algebraMap F A (c i₀) * qAlternant F x α = 0 := by
    rw [← hE_det, qAlternant_def, ← Matrix.det_mul]; exact hEM_zero
  simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hi₀] using
    congrArg (algebraMap F A (c i₀)⁻¹ * ·) hmul

/-- Linear transformation of the input vector by an $n \times n$ matrix over $F$ scales
`SeventhVariation.qAlternant` by the determinant of the matrix. -/
theorem qAlternant_matrix_smul (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (x : Fin n → A) (α : Fin n → ℕ) :
    qAlternant F (fun i ↦ ∑ k, M i k • x k) α = M.det • qAlternant F x α := by
  have hmat : (Matrix.of fun i j ↦ (∑ k, M i k • x k) ^ (Nat.card F ^ α j)) =
      M.map (algebraMap F A) * Matrix.of fun k j ↦ x k ^ (Nat.card F ^ α j) := by
    ext i j
    rw [Matrix.of_apply, sum_smul_pow_natCard_pow F (M i) x (α j), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Algebra.smul_def]
  rw [qAlternant_def, hmat, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← Algebra.smul_def, qAlternant_def]

/-- The universal $q$-alternant $A_\alpha(X_0, \dots, X_{n-1})$ in `MvPolynomial (Fin n) F`. -/
noncomputable def mvQAlternant (F : Type*) [CommRing F] (n : ℕ) (α : Fin n → ℕ) :
    MvPolynomial (Fin n) F :=
  qAlternant F (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F) α

/-- Definitional expansion of `SeventhVariation.mvQAlternant`. -/
theorem mvQAlternant_def (F : Type*) [CommRing F] (n : ℕ) (α : Fin n → ℕ) :
    mvQAlternant F n α = qAlternant F (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F) α := rfl

/-- Identification of `SeventhVariation.mvQAlternant` with `TauCeti.alternant` at the
exponent tuple `j ↦ Nat.card F ^ α j`. -/
theorem mvQAlternant_eq_alternant (F : Type*) [CommRing F] (n : ℕ) (α : Fin n → ℕ) :
    mvQAlternant F n α = TauCeti.alternant (Fin n) F (fun j ↦ Nat.card F ^ α j) := by
  rw [mvQAlternant_def, qAlternant_def, TauCeti.alternant_def]

/-- Evaluating `SeventhVariation.mvQAlternant` at `x : Fin n → A` returns
`SeventhVariation.qAlternant F x α`. -/
@[simp, grind =]
theorem aeval_mvQAlternant (F : Type*) [CommRing F] {A : Type*} [CommRing A]
    [Algebra F A] {n : ℕ} (x : Fin n → A) (α : Fin n → ℕ) :
    MvPolynomial.aeval x (mvQAlternant F n α) = qAlternant F x α := by
  rw [mvQAlternant_def]
  change (MvPolynomial.aeval x).toRingHom (qAlternant F MvPolynomial.X α) = qAlternant F x α
  rw [map_qAlternant]
  congr 1; ext i; simp

/-- `SeventhVariation.mvQAlternant F n α` is homogeneous of degree `∑ j, Nat.card F ^ α j`. -/
theorem isHomogeneous_mvQAlternant (F : Type*) [CommRing F] (n : ℕ) (α : Fin n → ℕ) :
    (mvQAlternant F n α).IsHomogeneous (∑ j, Nat.card F ^ α j) := by
  rw [mvQAlternant_eq_alternant]
  exact TauCeti.isHomogeneous_alternant _

/-- Permuting the variables of `SeventhVariation.mvQAlternant` scales it by `Perm.sign e`. -/
@[simp]
theorem rename_mvQAlternant (F : Type*) [CommRing F] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (α : Fin n → ℕ) :
    MvPolynomial.rename e (mvQAlternant F n α) = Equiv.Perm.sign e • mvQAlternant F n α := by
  rw [mvQAlternant_eq_alternant, TauCeti.rename_alternant]

/-- Permuting the exponent tuple of `SeventhVariation.mvQAlternant` scales it by `Perm.sign e`. -/
@[simp]
theorem mvQAlternant_comp_perm (F : Type*) [CommRing F] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (α : Fin n → ℕ) :
    mvQAlternant F n (α ∘ e) = Equiv.Perm.sign e • mvQAlternant F n α := by
  rw [mvQAlternant_eq_alternant, mvQAlternant_eq_alternant]
  exact TauCeti.alternant_comp_perm (R := F) e (fun j ↦ Nat.card F ^ α j)

/-- The staircase tuple $\delta_n = (n - 1, n - 2, \dots, 0) : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def staircase (n : ℕ) (j : Fin n) : ℕ := n - 1 - j.val

/-- Definitional expansion of `SeventhVariation.staircase`. -/
theorem staircase_def (n : ℕ) (j : Fin n) : staircase n j = n - 1 - j.val := rfl

/-- The staircase tuple `SeventhVariation.staircase n` is strictly antitone on `Fin n`. -/
theorem strictAnti_staircase (n : ℕ) : StrictAnti (staircase n) := fun i j hij ↦ by
  simp only [staircase_def]
  have hj : (j : ℕ) < n := j.isLt
  have hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  omega

private lemma staircase_succ_zero (n : ℕ) : staircase (n + 1) 0 = n := by simp [staircase_def]

private lemma staircase_succ_succ (n : ℕ) (j : Fin n) :
    staircase (n + 1) j.succ = staircase n j := by
  simp only [staircase_def, Fin.val_succ]; omega

/-- The universal staircase $q$-alternant `SeventhVariation.mvQAlternant F n (staircase n)`
is nonzero. -/
theorem mvQAlternant_staircase_ne_zero (F : Type*) [Field F] [Finite F] (n : ℕ) :
    mvQAlternant F n (staircase n) ≠ 0 := by
  rw [mvQAlternant_eq_alternant]
  exact TauCeti.alternant_ne_zero_of_injective
    ((Nat.pow_right_injective Finite.one_lt_card).comp (strictAnti_staircase n).injective)

end QAlternant

/-! ### 2. Moore Product, `finSuccEquiv` Decomposition, and Divisibility -/

section MooreFactorization

/-- The Moore-type product of monic $F$-linear forms in `MvPolynomial (Fin n) F`, defined
recursively by $M_0 = 1$ and
$M_{n+1} = \bigl(\prod_{v : \mathrm{Fin}\,n \to F} (X_0 + \sum_j v_j X_{j+1})\bigr) \cdot
\mathrm{rename}\,\mathrm{succ}(M_n)$. -/
noncomputable def mooreLinearProd (F : Type*) [Field F] [Finite F] :
    ∀ n : ℕ, MvPolynomial (Fin n) F
  | 0 => 1
  | n + 1 =>
    (∏ᶠ v : Fin n → F, (X 0 + ∑ j : Fin n, C (v j) * X j.succ)) *
      rename Fin.succ (mooreLinearProd F n)

/-- Base case `n = 0` of `SeventhVariation.mooreLinearProd`. -/
@[simp, grind =]
theorem mooreLinearProd_zero (F : Type*) [Field F] [Finite F] : mooreLinearProd F 0 = 1 := rfl

/-- `finprod` recursive step of `SeventhVariation.mooreLinearProd`. -/
theorem mooreLinearProd_succ_finprod (F : Type*) [Field F] [Finite F] (n : ℕ) :
    mooreLinearProd F (n + 1) =
      (∏ᶠ v : Fin n → F, (X 0 + ∑ j : Fin n, C (v j) * X j.succ)) *
        rename Fin.succ (mooreLinearProd F n) := rfl

/-- `Fintype` recursive step of `SeventhVariation.mooreLinearProd`. -/
theorem mooreLinearProd_succ (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    mooreLinearProd F (n + 1) =
      (∏ v : Fin n → F, (X 0 + ∑ j : Fin n, C (v j) * X j.succ)) *
        rename Fin.succ (mooreLinearProd F n) := by
  rw [mooreLinearProd_succ_finprod, finprod_eq_prod_of_fintype]

private lemma finSuccEquiv_eval_eq_aeval (F : Type*) [Field F] {n : ℕ}
    (r : MvPolynomial (Fin n) F) (p : MvPolynomial (Fin (n + 1)) F) :
    (MvPolynomial.finSuccEquiv F n p).eval r = aeval (Fin.cons r X) p := by
  have hring : (Polynomial.evalRingHom r).comp (MvPolynomial.finSuccEquiv F n).toRingHom =
      (aeval (Fin.cons r (X : Fin n → MvPolynomial (Fin n) F))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [finSuccEquiv_apply]
    · intro i
      induction i using Fin.cases with
      | zero => simp [finSuccEquiv_X_zero]
      | succ j => simp [finSuccEquiv_X_succ]
  exact RingHom.congr_fun hring p

private lemma finSuccEquiv_rename_succ (F : Type*) [Field F] {n : ℕ} (p : MvPolynomial (Fin n) F) :
    MvPolynomial.finSuccEquiv F n (rename Fin.succ p) = Polynomial.C p := by
  have hring : (MvPolynomial.finSuccEquiv F n).toRingHom.comp
      (rename (R := F) Fin.succ).toRingHom = Polynomial.C :=
    MvPolynomial.ringHom_ext (fun a ↦ by simp [finSuccEquiv_apply])
      (fun j ↦ by simp [finSuccEquiv_X_succ])
  exact RingHom.congr_fun hring p

private lemma linear_form_inj {F : Type*} [Field F] {n : ℕ} {v w : Fin n → F}
    (h : (∑ j : Fin n, C (v j) * X j) = ∑ j : Fin n, C (w j) * X j) : v = w := by
  ext j
  have hc := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff (Finsupp.single j 1)) h
  simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using hc

private lemma prod_X_add_linear_dvd_of_eval_eq_zero {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (P : (MvPolynomial (Fin n) F)[X])
    (hP : ∀ v : Fin n → F, P.eval (- ∑ j : Fin n, C (v j) * X j) = 0) :
    (∏ v : Fin n → F, (Polynomial.X + Polynomial.C (∑ j : Fin n, C (v j) * X j))) ∣ P := by
  classical
  have hdvd : ∀ S : Finset (Fin n → F),
      (∏ v ∈ S, (Polynomial.X + Polynomial.C (∑ j : Fin n, C (v j) * X j))) ∣ P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v₀ S hv₀ ihS =>
      obtain ⟨u, hu⟩ := ihS
      rw [prod_insert hv₀, hu, mul_comm (∏ v ∈ S, _) u]
      refine mul_dvd_mul_right ?_ _
      rw [show Polynomial.X + Polynomial.C (∑ j : Fin n, C (v₀ j) * X j) =
          Polynomial.X - Polynomial.C (- ∑ j : Fin n, C (v₀ j) * X j) by simp [sub_eq_add_neg]]
      refine Polynomial.dvd_iff_isRoot.mpr ?_
      have h0 := hP v₀
      rw [hu, Polynomial.eval_mul] at h0
      refine (mul_eq_zero.mp h0).resolve_left ?_
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro heq
      have heq' : (∑ j : Fin n, C (v j) * X j) = ∑ j : Fin n, C (v₀ j) * X j := by
        linear_combination heq
      exact hv₀ (linear_form_inj heq' ▸ hv)
  exact hdvd Finset.univ

private lemma degree_and_leadingCoeff_finSuccEquiv_staircase (F : Type*) [Field F] [Finite F]
    (n : ℕ) :
    (MvPolynomial.finSuccEquiv F n (mvQAlternant F (n + 1) (staircase (n + 1)))).degree =
      (Nat.card F ^ n : ℕ) ∧
    (MvPolynomial.finSuccEquiv F n (mvQAlternant F (n + 1) (staircase (n + 1)))).leadingCoeff =
      mvQAlternant F n (staircase n) := by
  set e := MvPolynomial.finSuccEquiv F n
  set S := MvPolynomial (Fin n) F
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) F) :=
    Matrix.of fun i j ↦ X i ^ (Nat.card F ^ staircase (n + 1) j)
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) S[X] := e.toRingHom.mapMatrix M
  have he_det : e (mvQAlternant F (n + 1) (staircase (n + 1))) = N.det := by
    rw [mvQAlternant_def, qAlternant_def]
    exact AlgEquiv.map_det e M
  have hN_row0 : ∀ j : Fin (n + 1),
      N 0 j = Polynomial.X ^ (Nat.card F ^ staircase (n + 1) j) := fun j ↦ by
    simp [N, M, e, finSuccEquiv_X_zero]
  have hN_succ : ∀ (r : Fin n) (j : Fin (n + 1)),
      N r.succ j = Polynomial.C (X r ^ (Nat.card F ^ staircase (n + 1) j)) := fun r j ↦ by
    simp [N, M, e, finSuccEquiv_X_succ]
  have hsub0 : (N.submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det =
      Polynomial.C (mvQAlternant F n (staircase n)) := by
    have hmat : N.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
        Polynomial.C.mapMatrix (Matrix.of fun r k : Fin n ↦
          X r ^ (Nat.card F ^ staircase n k)) := by
      ext r k; simp [hN_succ, staircase_succ_succ]
    rw [hmat, ← RingHom.map_det, mvQAlternant_def, qAlternant_def]
  have hsub_deg : ∀ k : Fin n, ((N.submatrix Fin.succ k.succ.succAbove).det).degree ≤ 0 := by
    intro k
    have hmat : N.submatrix Fin.succ k.succ.succAbove =
        Polynomial.C.mapMatrix (Matrix.of fun r l : Fin n ↦
          X r ^ (Nat.card F ^ staircase (n + 1) (k.succ.succAbove l))) := by
      ext r l; simp [hN_succ]
    rw [hmat, ← RingHom.map_det]
    exact Polynomial.degree_C_le
  have hexp : N.det =
      Polynomial.C (mvQAlternant F n (staircase n)) * Polynomial.X ^ (Nat.card F ^ n) +
        ∑ k : Fin n, (-1 : S[X]) ^ (k.succ : ℕ) *
          Polynomial.X ^ (Nat.card F ^ staircase n k) *
            (N.submatrix Fin.succ k.succ.succAbove).det := by
    rw [Matrix.det_succ_row_zero N, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_mul, hN_row0, staircase_succ_zero, hsub0, mul_comm]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hN_row0, staircase_succ_succ]
  set lead : S[X] :=
    Polynomial.C (mvQAlternant F n (staircase n)) * Polynomial.X ^ (Nat.card F ^ n)
  set tail : S[X] := ∑ k : Fin n, (-1 : S[X]) ^ (k.succ : ℕ) *
    Polynomial.X ^ (Nat.card F ^ staircase n k) * (N.submatrix Fin.succ k.succ.succAbove).det
  have hlead_deg : lead.degree = (Nat.card F ^ n : ℕ) :=
    Polynomial.degree_C_mul_X_pow _ (mvQAlternant_staircase_ne_zero F n)
  have hlead_lc : lead.leadingCoeff = mvQAlternant F n (staircase n) :=
    Polynomial.leadingCoeff_C_mul_X_pow _ _
  have htail_deg : tail.degree < (Nat.card F ^ n : ℕ) := by
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (Nat.card F ^ n))).mpr fun k _ ↦ ?_
    have h1 : ((-1 : S[X]) ^ (k.succ : ℕ)).degree ≤ 0 := by
      rw [← map_one Polynomial.C, ← map_neg, ← map_pow]; exact Polynomial.degree_C_le
    have h2 : (Polynomial.X ^ (Nat.card F ^ staircase n k) : S[X]).degree ≤
        (Nat.card F ^ staircase n k : ℕ) := Polynomial.degree_X_pow_le _
    have h3 : ((N.submatrix Fin.succ k.succ.succAbove).det).degree ≤ 0 := hsub_deg k
    have hlt : Nat.card F ^ staircase n k < Nat.card F ^ n :=
      Nat.pow_lt_pow_right Finite.one_lt_card
        (by simp only [staircase_def]; have hk := k.isLt; omega)
    have hsum_deg : ((-1 : S[X]) ^ (k.succ : ℕ) *
        Polynomial.X ^ (Nat.card F ^ staircase n k) *
          (N.submatrix Fin.succ k.succ.succAbove).det).degree ≤
        ((Nat.card F ^ staircase n k : ℕ) : WithBot ℕ) := by
      calc
        _ ≤ ((-1 : S[X]) ^ (k.succ : ℕ) *
              Polynomial.X ^ (Nat.card F ^ staircase n k)).degree +
              ((N.submatrix Fin.succ k.succ.succAbove).det).degree := Polynomial.degree_mul_le _ _
        _ ≤ (((-1 : S[X]) ^ (k.succ : ℕ)).degree +
              (Polynomial.X ^ (Nat.card F ^ staircase n k) : S[X]).degree) +
              ((N.submatrix Fin.succ k.succ.succAbove).det).degree := by
              gcongr; exact Polynomial.degree_mul_le _ _
        _ ≤ (0 + (Nat.card F ^ staircase n k : ℕ)) + 0 := by gcongr
        _ = ((Nat.card F ^ staircase n k : ℕ) : WithBot ℕ) := by simp
    exact lt_of_le_of_lt hsum_deg (WithBot.coe_lt_coe.mpr hlt)
  rw [he_det, hexp]
  exact ⟨by rw [Polynomial.degree_add_eq_left_of_degree_lt (htail_deg.trans_eq hlead_deg.symm),
      hlead_deg],
    by rw [Polynomial.leadingCoeff_add_of_degree_lt' (htail_deg.trans_eq hlead_deg.symm), hlead_lc]⟩

/-- Recursive `finSuccEquiv` factorization of the universal staircase $q$-alternant in
`Polynomial (MvPolynomial (Fin n) F)`. -/
theorem finSuccEquiv_mvQAlternant_staircase (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    MvPolynomial.finSuccEquiv F n (mvQAlternant F (n + 1) (staircase (n + 1))) =
      Polynomial.C (mvQAlternant F n (staircase n)) *
        ∏ v : Fin n → F,
          (Polynomial.X + Polynomial.C (∑ j : Fin n, MvPolynomial.C (v j) * MvPolynomial.X j)) := by
  set P := MvPolynomial.finSuccEquiv F n (mvQAlternant F (n + 1) (staircase (n + 1)))
  set Q : (MvPolynomial (Fin n) F)[X] :=
    ∏ v : Fin n → F,
      (Polynomial.X + Polynomial.C (∑ j : Fin n, MvPolynomial.C (v j) * MvPolynomial.X j))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun v _ ↦ Polynomial.monic_X_add_C _
  have hQ_natDeg : Q.natDegree = Nat.card F ^ n := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun v _ ↦ Polynomial.monic_X_add_C _]
    simp_rw [Polynomial.natDegree_X_add_C]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
      Fintype.card_fin, Nat.card_eq_fintype_card]
  have hQ_deg : Q.degree = (Nat.card F ^ n : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
  have hP_eval : ∀ v : Fin n → F, P.eval (- ∑ j : Fin n, C (v j) * X j) = 0 := fun v ↦ by
    rw [finSuccEquiv_eval_eq_aeval, aeval_mvQAlternant]
    refine qAlternant_eq_zero_of_linear_dep F (c := Fin.cons (1 : F) v)
      (fun h ↦ one_ne_zero (congrFun h 0)) ?_ _
    rw [Fin.sum_univ_succ]; simp [MvPolynomial.smul_eq_C_mul]
  obtain ⟨u, hu⟩ := prod_X_add_linear_dvd_of_eval_eq_zero P hP_eval
  have hu' : P = Q * u := hu
  obtain ⟨hP_deg, hP_lc⟩ := degree_and_leadingCoeff_finSuccEquiv_staircase F n
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_degree_gt (by
    change ((MvPolynomial.finSuccEquiv F n) (mvQAlternant F (n + 1) (staircase (n + 1)))).degree >
      ⊥
    rw [hP_deg]; exact WithBot.bot_lt_coe _)
  have hu_ne : u ≠ 0 := fun hu0 ↦ hP_ne (by rw [hu', hu0, mul_zero])
  have hu_deg : u.degree = 0 := by
    have hmul : P.degree = Q.degree + u.degree := by rw [hu', Polynomial.degree_mul]
    rw [hP_deg, hQ_deg, Polynomial.degree_eq_natDegree hu_ne] at hmul
    norm_cast at hmul
    have hu_nat : u.natDegree = 0 := by omega
    rw [Polynomial.degree_eq_natDegree hu_ne, hu_nat]; rfl
  have hu_C : u = Polynomial.C u.leadingCoeff := by
    have hnat : u.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hu_deg
    rw [Polynomial.leadingCoeff, hnat]
    exact Polynomial.eq_C_of_degree_eq_zero hu_deg
  have hu_lc : u.leadingCoeff = mvQAlternant F n (staircase n) := by
    have hlc : P.leadingCoeff = Q.leadingCoeff * u.leadingCoeff := by
      rw [hu', Polynomial.leadingCoeff_mul]
    rw [hP_lc, hQ_monic.leadingCoeff, one_mul] at hlc; exact hlc.symm
  rw [hu', hu_C, hu_lc, mul_comm]

/-- `finprod` variant of `SeventhVariation.finSuccEquiv_mvQAlternant_staircase` requiring only
`[Finite F]`. -/
theorem finSuccEquiv_mvQAlternant_staircase_finprod (F : Type*) [Field F] [Finite F] (n : ℕ) :
    MvPolynomial.finSuccEquiv F n (mvQAlternant F (n + 1) (staircase (n + 1))) =
      Polynomial.C (mvQAlternant F n (staircase n)) *
        ∏ᶠ v : Fin n → F,
          (Polynomial.X + Polynomial.C (∑ j : Fin n, MvPolynomial.C (v j) * MvPolynomial.X j)) := by
  let _ := Fintype.ofFinite F
  rw [finSuccEquiv_mvQAlternant_staircase, finprod_eq_prod_of_fintype]

/-- The universal staircase $q$-alternant equals the Moore-type product
`SeventhVariation.mooreLinearProd F n`. -/
theorem mvQAlternant_staircase_eq_mooreLinearProd (F : Type*) [Field F] [Finite F] (n : ℕ) :
    mvQAlternant F n (staircase n) = mooreLinearProd F n := by
  let _ := Fintype.ofFinite F
  induction n with
  | zero => simp [mvQAlternant_def, qAlternant_def]
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv F n).injective
    rw [finSuccEquiv_mvQAlternant_staircase, mooreLinearProd_succ, map_mul,
      finSuccEquiv_rename_succ, map_prod, ← ih, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [finSuccEquiv_apply]

/-- Any polynomial in $F[X_0, \dots, X_{n-1}]$ vanishing under every $F$-linearly dependent
substitution is divisible by `SeventhVariation.mooreLinearProd F n`. -/
theorem mooreLinearProd_dvd_of_forall_linear_zero (F : Type*) [Field F] [Finite F] {n : ℕ}
    (p : MvPolynomial (Fin n) F)
    (hp : ∀ (c : Fin n → F) (f : Fin n → MvPolynomial (Fin n) F),
      c ≠ 0 → ∑ i, c i • f i = 0 → MvPolynomial.aeval f p = 0) :
    mooreLinearProd F n ∣ p := by
  let _ := Fintype.ofFinite F
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv F n
    have hroot : ∀ v : Fin n → F, (e p).eval (- ∑ j : Fin n, C (v j) * X j) = 0 := by
      intro v
      apply MvPolynomial.rename_injective (Fin.succ : Fin n → Fin (n + 1)) (Fin.succ_injective n)
      rw [map_zero, finSuccEquiv_eval_eq_aeval, ← AlgHom.comp_apply]
      have hcomp : (rename (R := F) Fin.succ : _ →ₐ[F] _).comp
          (aeval (Fin.cons (- ∑ j : Fin n, C (v j) * X j) X)) =
          aeval (Fin.cons (- ∑ j : Fin n, C (v j) * X j.succ) (fun j : Fin n ↦ X j.succ)) := by
        apply MvPolynomial.algHom_ext
        intro i
        induction i using Fin.cases with
        | zero => simp [map_neg, map_sum, map_mul, rename_X]
        | succ j => simp
      rw [hcomp]
      refine hp (Fin.cons (1 : F) v) _ (fun h ↦ one_ne_zero (congrFun h 0)) ?_
      rw [Fin.sum_univ_succ]; simp [MvPolynomial.smul_eq_C_mul]
    obtain ⟨q0, hq0⟩ := prod_X_add_linear_dvd_of_eval_eq_zero (e p) hroot
    have hmap_zero : ∀ (c : Fin n → F) (f : Fin n → MvPolynomial (Fin n) F),
        c ≠ 0 → ∑ i, c i • f i = 0 → q0.map (aeval f).toRingHom = 0 := by
      intro c f hc hcf
      let ψ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F := (aeval f).toRingHom
      let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
        Fin.cons (X 0) (fun j ↦ rename Fin.succ (f j))
      have hcomp : (Polynomial.mapRingHom ψ).comp (e : MvPolynomial (Fin (n + 1)) F →+* _) =
          (e : MvPolynomial (Fin (n + 1)) F →+* _).comp (aeval g).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [e, ψ, finSuccEquiv_apply]
        · intro i
          induction i using Fin.cases with
          | zero => simp [e, g, finSuccEquiv_X_zero]
          | succ j =>
            simp [e, ψ, g, finSuccEquiv_X_succ, finSuccEquiv_rename_succ]
      have hp0 := congrArg (Polynomial.mapRingHom ψ) hq0
      have hlhs : Polynomial.mapRingHom ψ (e p) = 0 := by
        change ((Polynomial.mapRingHom ψ).comp (e : MvPolynomial (Fin (n + 1)) F →+* _)) p = 0
        rw [hcomp, RingHom.comp_apply]
        have hgp : aeval g p = 0 := by
          refine hp (Fin.cons (0 : F) c) g (fun h ↦ hc (funext fun i ↦ congrFun h i.succ)) ?_
          rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
          calc
            ∑ i : Fin n, c i • rename Fin.succ (f i)
                = rename Fin.succ (∑ i : Fin n, c i • f i) := by simp [map_sum, map_smul]
            _ = 0 := by rw [hcf, map_zero]
        change e (aeval g p) = 0
        rw [hgp, map_zero]
      rw [hlhs, map_mul, map_prod] at hp0
      have hmonic : (∏ v : Fin n → F, Polynomial.mapRingHom ψ
          (Polynomial.X + Polynomial.C (∑ j : Fin n, C (v j) * X j))).Monic := by
        refine Polynomial.monic_prod_of_monic _ _ fun v _ ↦ ?_
        have hm : Polynomial.mapRingHom ψ
            (Polynomial.X + Polynomial.C (∑ j : Fin n, C (v j) * X j)) =
            Polynomial.X + Polynomial.C (ψ (∑ j : Fin n, C (v j) * X j)) := by
          rw [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
        rw [hm]
        exact Polynomial.monic_X_add_C _
      exact (mul_eq_zero.mp hp0.symm).resolve_left hmonic.ne_zero
    have hdvd_tail : Polynomial.C (mooreLinearProd F n) ∣ q0 := by
      rw [q0.as_sum_support_C_mul_X_pow]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      obtain ⟨u, hu⟩ := ih (q0.coeff k) fun c f hc hcf ↦ by
        simpa [Polynomial.coeff_map] using congrArg (fun q ↦ q.coeff k) (hmap_zero c f hc hcf)
      exact ⟨Polynomial.C u, by rw [hu, map_mul]⟩
    obtain ⟨u, hu⟩ := hdvd_tail
    refine ⟨e.symm u, e.injective ?_⟩
    rw [hq0, hu, mooreLinearProd_succ, map_mul, map_mul, finSuccEquiv_rename_succ, map_prod,
      e.apply_symm_apply, ← mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [e, finSuccEquiv_apply]

/-- Universal staircase divisibility: for any exponent tuple
$\alpha : \mathrm{Fin}\,n \to \mathbb{N}$, `mvQAlternant F n (staircase n)` divides
`mvQAlternant F n α` in `MvPolynomial (Fin n) F`. -/
theorem mvQAlternant_staircase_dvd (F : Type*) [Field F] [Finite F] (n : ℕ) (α : Fin n → ℕ) :
    mvQAlternant F n (staircase n) ∣ mvQAlternant F n α := by
  rw [mvQAlternant_staircase_eq_mooreLinearProd]
  refine mooreLinearProd_dvd_of_forall_linear_zero F _ fun c f hc hcf ↦ ?_
  rw [aeval_mvQAlternant]
  exact qAlternant_eq_zero_of_linear_dep F hc hcf α

end MooreFactorization

/-! ### 3. Universal 7th Variation Schur Polynomials and $\mathrm{GL}_n(F)$-Invariance -/

section MvSeventhSchur

/-- The universal 7th-variation Schur polynomial
$S_\lambda(X_0, \dots, X_{n-1}) \in F[X_0, \dots, X_{n-1}]$ for a Young diagram $\lambda$, defined
as the exact quotient $A_{\lambda + \delta_n} / A_{\delta_n}$ when $\lambda'_0 \le n$ and $0$
otherwise. -/
noncomputable def mvSeventhSchur (F : Type*) [Field F] [Finite F] (n : ℕ)
    (lam : YoungDiagram) : MvPolynomial (Fin n) F :=
  if lam.colLen 0 ≤ n then
    Classical.choose (mvQAlternant_staircase_dvd F n (fun j ↦ lam.rowLen j + staircase n j))
  else 0

/-- Definitional expansion of `SeventhVariation.mvSeventhSchur`. -/
theorem mvSeventhSchur_def (F : Type*) [Field F] [Finite F] (n : ℕ) (lam : YoungDiagram) :
    mvSeventhSchur F n lam =
      if lam.colLen 0 ≤ n then
        Classical.choose (mvQAlternant_staircase_dvd F n (fun j ↦ lam.rowLen j + staircase n j))
      else 0 := rfl

/-- Universal bialternant identity: when `lam.colLen 0 ≤ n`, multiplying `mvSeventhSchur F n lam`
by the staircase $q$-alternant yields `mvQAlternant F n (fun j ↦ lam.rowLen j + staircase n j)`. -/
theorem mvSeventhSchur_mul_staircase (F : Type*) [Field F] [Finite F] (n : ℕ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) :
    mvSeventhSchur F n lam * mvQAlternant F n (staircase n) =
      mvQAlternant F n (fun j ↦ lam.rowLen j + staircase n j) := by
  rw [mvSeventhSchur_def, ite_eq_left hlam, mul_comm]
  exact (Classical.choose_spec
    (mvQAlternant_staircase_dvd F n (fun j ↦ lam.rowLen j + staircase n j))).symm

/-- Uniqueness characterization of `SeventhVariation.mvSeventhSchur` when `lam.colLen 0 ≤ n`. -/
theorem eq_mvSeventhSchur_of_mul_staircase (F : Type*) [Field F] [Finite F] (n : ℕ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) {p : MvPolynomial (Fin n) F}
    (hp : p * mvQAlternant F n (staircase n) =
      mvQAlternant F n (fun j ↦ lam.rowLen j + staircase n j)) :
    p = mvSeventhSchur F n lam :=
  mul_right_cancel₀ (mvQAlternant_staircase_ne_zero F n)
    (hp.trans (mvSeventhSchur_mul_staircase F n hlam).symm)

/-- For the empty Young diagram `⊥`, `mvSeventhSchur F n ⊥ = 1`. -/
@[simp, grind =]
theorem mvSeventhSchur_bot (F : Type*) [Field F] [Finite F] (n : ℕ) :
    mvSeventhSchur F n ⊥ = 1 := by
  refine (eq_mvSeventhSchur_of_mul_staircase F n (by simp [YoungDiagram.colLen_bot]) ?_).symm
  simp [YoungDiagram.rowLen_bot]

/-- When `n < lam.colLen 0`, `mvSeventhSchur F n lam = 0`. -/
theorem mvSeventhSchur_of_lt_colLen (F : Type*) [Field F] [Finite F] {n : ℕ}
    {lam : YoungDiagram} (hlam : n < lam.colLen 0) :
    mvSeventhSchur F n lam = 0 := by
  rw [mvSeventhSchur_def, ite_eq_right (not_le_of_gt hlam)]

/-- $\mathrm{GL}_n(F)$-invariance of the universal 7th-variation Schur polynomial
`SeventhVariation.mvSeventhSchur F n lam`. -/
theorem gl_invariant_mvSeventhSchur (F : Type*) [Field F] [Finite F] (n : ℕ)
    (lam : YoungDiagram) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    MvPolynomial.aeval (fun i ↦ ∑ k, g.val i k • MvPolynomial.X k) (mvSeventhSchur F n lam) =
      mvSeventhSchur F n lam := by
  by_cases hlam : lam.colLen 0 ≤ n
  · have hdet_ne : C (g.val.det) * mvQAlternant F n (staircase n) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr g.det_ne_zero) (mvQAlternant_staircase_ne_zero F n)
    apply mul_right_cancel₀ hdet_ne
    have hact : ∀ α : Fin n → ℕ,
        aeval (fun i ↦ ∑ k, g.val i k • X k) (mvQAlternant F n α) =
          C (g.val.det) * mvQAlternant F n α := fun α ↦ by
      rw [aeval_mvQAlternant, qAlternant_matrix_smul, MvPolynomial.smul_eq_C_mul, mvQAlternant_def]
    calc
      aeval (fun i ↦ ∑ k, g.val i k • X k) (mvSeventhSchur F n lam) *
          (C (g.val.det) * mvQAlternant F n (staircase n))
          = aeval (fun i ↦ ∑ k, g.val i k • X k)
              (mvSeventhSchur F n lam * mvQAlternant F n (staircase n)) := by
              rw [map_mul, hact]
      _ = aeval (fun i ↦ ∑ k, g.val i k • X k)
            (mvQAlternant F n (fun j ↦ lam.rowLen j + staircase n j)) := by
            rw [mvSeventhSchur_mul_staircase F n hlam]
      _ = C (g.val.det) * mvQAlternant F n (fun j ↦ lam.rowLen j + staircase n j) := hact _
      _ = mvSeventhSchur F n lam * (C (g.val.det) * mvQAlternant F n (staircase n)) := by
            rw [← mvSeventhSchur_mul_staircase F n hlam]; ring
  · rw [mvSeventhSchur_of_lt_colLen F (lt_of_not_ge hlam), map_zero]

/-- The universal 7th-variation Schur polynomial for the single-column rectangle `(n × 1)` equals
$A_{\delta_n}^{q-1}$. -/
theorem mvSeventhSchur_rectangle_one (F : Type*) [Field F] [Finite F] (n : ℕ) :
    mvSeventhSchur F n (YoungDiagram.rect n 1) =
      mvQAlternant F n (staircase n) ^ (Nat.card F - 1) := by
  let _ := Fintype.ofFinite F
  have hcol : (YoungDiagram.rect n 1).colLen 0 ≤ n :=
    (YoungDiagram.le_rect_iff.mp le_rfl).1
  refine (eq_mvSeventhSchur_of_mul_staircase F n hcol ?_).symm
  have hpow : mvQAlternant F n (staircase n) ^ (Nat.card F - 1) * mvQAlternant F n (staircase n) =
      mvQAlternant F n (staircase n) ^ Nat.card F := by
    have hq : 1 ≤ Nat.card F := Finite.card_pos
    conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
  rw [hpow]
  have hshift :
      (fun j : Fin n ↦ (YoungDiagram.rect n 1).rowLen j + staircase n j) =
        fun j : Fin n ↦ 1 + staircase n j := funext fun j ↦ by
    rw [YoungDiagram.rowLen_rect, ite_eq_left j.isLt]
  rw [hshift, mvQAlternant_def, qAlternant_def, mvQAlternant_def, qAlternant_def]
  have hfrob : (Matrix.of fun i j : Fin n ↦
      (X i : MvPolynomial (Fin n) F) ^ (Nat.card F ^ staircase n j)).det ^ Nat.card F =
      (FiniteField.frobeniusAlgHom F (MvPolynomial (Fin n) F))
        (Matrix.of fun i j : Fin n ↦ X i ^ (Nat.card F ^ staircase n j)).det := by
    rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
  rw [hfrob, AlgHom.map_det]
  congr 1; ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    FiniteField.frobeniusAlgHom_apply, ← pow_mul, Nat.card_eq_fintype_card,
    Nat.add_comm 1 (staircase n j), pow_succ]

/-- In one variable, the universal 7th-variation Schur polynomial for the single-row shape
`(1 × r)` is `X 0 ^ (q ^ r - 1)`. -/
theorem mvSeventhSchur_one_rectangle (F : Type*) [Field F] [Finite F] (r : ℕ) :
    mvSeventhSchur F 1 (YoungDiagram.rect 1 r) =
      MvPolynomial.X 0 ^ (Nat.card F ^ r - 1) := by
  have hcol : (YoungDiagram.rect 1 r).colLen 0 ≤ 1 :=
    (YoungDiagram.le_rect_iff.mp le_rfl).1
  refine (eq_mvSeventhSchur_of_mul_staircase F 1 hcol ?_).symm
  have hst : mvQAlternant F 1 (staircase 1) = X 0 := by
    rw [mvQAlternant_def, qAlternant_def, Matrix.det_fin_one]; simp [staircase_def]
  have hrhs :
      mvQAlternant F 1 (fun j ↦ (YoungDiagram.rect 1 r).rowLen j + staircase 1 j) =
        X 0 ^ (Nat.card F ^ r) := by
    rw [mvQAlternant_def, qAlternant_def, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero,
      YoungDiagram.rowLen_rect, ite_eq_left Nat.zero_lt_one, staircase_def, Fin.val_zero]
    simp
  rw [hst, hrhs, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow r _ Finite.card_pos)]

end MvSeventhSchur

/-! ### 4. Subspace 7th Variation Schur, $H_r(V)$, and $E_r(V)$ -/

section SubspaceSeventhSchur

/-- The 7th-variation Schur element $S_\lambda(V) \in A$ of a finite-dimensional $F$-subspace
$V \subseteq A$, obtained by evaluating `mvSeventhSchur` on an arbitrary basis of $V$ (and set to
$0$ when $\dim_F V < \lambda'_0$). -/
noncomputable def seventhSchur (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] (V : Submodule F A) [Module.Finite F V] (lam : YoungDiagram) : A :=
  if lam.colLen 0 ≤ Module.finrank F V then
    MvPolynomial.aeval (fun i ↦ (Module.finBasis F V i : A))
      (mvSeventhSchur F (Module.finrank F V) lam)
  else 0

/-- Definitional expansion of `SeventhVariation.seventhSchur`. -/
theorem seventhSchur_def (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] (lam : YoungDiagram) :
    seventhSchur F V lam =
      if lam.colLen 0 ≤ Module.finrank F V then
        MvPolynomial.aeval (fun i ↦ (Module.finBasis F V i : A))
          (mvSeventhSchur F (Module.finrank F V) lam)
      else 0 := rfl

private lemma aeval_mvSeventhSchur_basis_eq (F : Type*) [Field F] [Finite F] {A : Type*}
    [CommRing A] [Algebra F A] {V : Submodule F A} {n : ℕ}
    (b₁ b₂ : Module.Basis (Fin n) F V) (lam : YoungDiagram) :
    MvPolynomial.aeval (fun i ↦ (b₁ i : A)) (mvSeventhSchur F n lam) =
      MvPolynomial.aeval (fun i ↦ (b₂ i : A)) (mvSeventhSchur F n lam) := by
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i k ↦ b₁.repr (b₂ i) k
  let H : Matrix (Fin n) (Fin n) F := Matrix.of fun k j ↦ b₂.repr (b₁ k) j
  have hGH : G * H = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin n, b₁.repr (b₂ i) k * b₂.repr (b₁ k) j =
        ∑ k : Fin n, b₂.repr (b₁ k) j * b₁.repr (b₂ i) k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp only [G, H, Matrix.of_apply]
    rw [hsum, Module.Basis.sum_repr_mul_repr, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm (a := j)]
  have hHG : H * G = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin n, b₂.repr (b₁ i) k * b₁.repr (b₂ k) j =
        ∑ k : Fin n, b₁.repr (b₂ k) j * b₂.repr (b₁ i) k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp only [G, H, Matrix.of_apply]
    rw [hsum, Module.Basis.sum_repr_mul_repr, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm (a := j)]
  let g : Matrix.GeneralLinearGroup (Fin n) F := ⟨G, H, hGH, hHG⟩
  have hgl := congrArg (MvPolynomial.aeval (fun i ↦ (b₁ i : A)))
    (gl_invariant_mvSeventhSchur F n lam g)
  rw [← AlgHom.comp_apply] at hgl
  have hcomp : (MvPolynomial.aeval (fun i ↦ (b₁ i : A))).comp
      (MvPolynomial.aeval (fun i ↦ ∑ k : Fin n, g.val i k • (X k : MvPolynomial (Fin n) F))) =
      MvPolynomial.aeval (fun i ↦ (b₂ i : A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, map_sum, map_smul]
    have hvec : (∑ k : Fin n, g.val i k • b₁ k : V) = b₂ i := by
      simp [g, G, Matrix.of_apply]
    simpa [map_sum, map_smul] using congrArg (V.subtype) hvec
  rw [hcomp] at hgl
  exact hgl.symm

private lemma aeval_reindex_finCongr (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] {V : Submodule F A} {m n : ℕ} (hmn : m = n)
    (b : Module.Basis (Fin m) F V) (lam : YoungDiagram) :
    MvPolynomial.aeval (fun i ↦ (b i : A)) (mvSeventhSchur F m lam) =
      MvPolynomial.aeval (fun i ↦ (b.reindex (finCongr hmn) i : A)) (mvSeventhSchur F n lam) := by
  subst hmn; simp

/-- Basis-independence of `SeventhVariation.seventhSchur`: for any `Fin n`-basis `b` of `V`,
`seventhSchur F V lam` equals the evaluation of `mvSeventhSchur F n lam` at `b`. -/
theorem seventhSchur_eq_aeval_basis (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] {V : Submodule F A} [Module.Finite F V] {n : ℕ}
    (b : Module.Basis (Fin n) F V) (lam : YoungDiagram) :
    seventhSchur F V lam = MvPolynomial.aeval (fun i ↦ (b i : A)) (mvSeventhSchur F n lam) := by
  have hdim : Module.finrank F V = n :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  by_cases hlam : lam.colLen 0 ≤ n
  · rw [seventhSchur_def, ite_eq_left (hdim ▸ hlam),
      aeval_reindex_finCongr F hdim (Module.finBasis F V) lam]
    exact aeval_mvSeventhSchur_basis_eq F (Module.finBasisOfFinrankEq F V hdim) b lam
  · have hlt : n < lam.colLen 0 := lt_of_not_ge hlam
    rw [seventhSchur_def, ite_eq_right (hdim ▸ hlam), mvSeventhSchur_of_lt_colLen F hlt, map_zero]

/-- For the empty Young diagram `⊥`, `seventhSchur F V ⊥ = 1`. -/
@[simp, grind =]
theorem seventhSchur_bot (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] :
    seventhSchur F V ⊥ = 1 := by
  rw [seventhSchur_def, ite_eq_left (by simp [YoungDiagram.colLen_bot]),
    mvSeventhSchur_bot, map_one]

/-- If `Module.finrank F V < lam.colLen 0`, then `seventhSchur F V lam = 0`. -/
theorem seventhSchur_eq_zero_of_finrank_lt (F : Type*) [Field F] [Finite F] {A : Type*}
    [CommRing A] [Algebra F A] (V : Submodule F A) [Module.Finite F V] {lam : YoungDiagram}
    (h : Module.finrank F V < lam.colLen 0) :
    seventhSchur F V lam = 0 := by
  rw [seventhSchur_def, ite_eq_right (not_le_of_gt h)]

/-- Functoriality of `SeventhVariation.seventhSchur` under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` that is injective on `V`. -/
theorem map_seventhSchur (F : Type*) [Field F] [Finite F] {A B : Type*} [CommRing A]
    [Algebra F A] [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B) (V : Submodule F A)
    [Module.Finite F V] (hψ : Set.InjOn ψ V) (lam : YoungDiagram) :
    ψ (seventhSchur F V lam) = seventhSchur F (V.map ψ.toLinearMap) lam := by
  let e : V ≃ₗ[F] (V.map ψ.toLinearMap) :=
    LinearEquiv.ofBijective (ψ.toLinearMap.submoduleMap V)
      ⟨LinearMap.submoduleMap_injective_of_injOn hψ, LinearMap.submoduleMap_surjective _ _⟩
  let b := Module.finBasis F V
  let b' := b.map e
  rw [seventhSchur_eq_aeval_basis F b lam, seventhSchur_eq_aeval_basis F b' lam,
    ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, aeval_X, b', Module.Basis.coe_map, Function.comp_apply, e]
  exact (LinearMap.submoduleMap_coe_apply ψ.toLinearMap (b i)).symm

/-- The 7th-variation complete homogeneous element $H_r(V) = S_{(r)}(V) \in A$ for $r \ge 0$,
and $0$ for $r < 0$. -/
noncomputable def seventhH (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] (V : Submodule F A) [Module.Finite F V] (r : ℤ) : A :=
  if 0 ≤ r then seventhSchur F V (YoungDiagram.rect 1 r.toNat) else 0

/-- Definitional expansion of `SeventhVariation.seventhH`. -/
theorem seventhH_def (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] (r : ℤ) :
    seventhH F V r =
      if 0 ≤ r then seventhSchur F V (YoungDiagram.rect 1 r.toNat) else 0 := rfl

/-- For `r < 0`, `seventhH F V r = 0`. -/
theorem seventhH_neg (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] {r : ℤ} (hr : r < 0) :
    seventhH F V r = 0 := by rw [seventhH_def, ite_eq_right (not_le_of_gt hr)]

/-- At degree `0`, `seventhH F V 0 = 1`. -/
@[simp, grind =]
theorem seventhH_zero (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] :
    seventhH F V 0 = 1 := by
  rw [seventhH_def, ite_eq_left le_rfl, Int.toNat_zero, YoungDiagram.rect_zero_right,
    seventhSchur_bot]

/-- When `Module.finrank F V = 0` and `0 < r`, `seventhH F V r = 0`. -/
theorem seventhH_finrank_zero_of_pos (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] (V : Submodule F A) [Module.Finite F V] (hV : Module.finrank F V = 0)
    {r : ℤ} (hr : 0 < r) :
    seventhH F V r = 0 := by
  rw [seventhH_def, ite_eq_left hr.le]
  refine seventhSchur_eq_zero_of_finrank_lt F V ?_
  rw [hV, YoungDiagram.colLen_rect, ite_eq_left (by omega)]
  exact Nat.zero_lt_one

/-- Functoriality of `SeventhVariation.seventhH` under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` that is injective on `V`. -/
theorem map_seventhH (F : Type*) [Field F] [Finite F] {A B : Type*} [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B) (V : Submodule F A) [Module.Finite F V]
    (hψ : Set.InjOn ψ V) (r : ℤ) :
    ψ (seventhH F V r) = seventhH F (V.map ψ.toLinearMap) r := by
  by_cases hr : 0 ≤ r
  · simp only [seventhH_def, ite_eq_left hr]; exact map_seventhSchur F ψ V hψ _
  · simp only [seventhH_def, ite_eq_right hr, map_zero]

/-- The 7th-variation elementary element $E_r(V) = S_{(1^r)}(V) \in A$ for $r \ge 0$, and $0$
for $r < 0$. -/
noncomputable def seventhE (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] (V : Submodule F A) [Module.Finite F V] (r : ℤ) : A :=
  if 0 ≤ r then seventhSchur F V (YoungDiagram.rect r.toNat 1) else 0

/-- Definitional expansion of `SeventhVariation.seventhE`. -/
theorem seventhE_def (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] (r : ℤ) :
    seventhE F V r =
      if 0 ≤ r then seventhSchur F V (YoungDiagram.rect r.toNat 1) else 0 := rfl

/-- For `r < 0`, `seventhE F V r = 0`. -/
theorem seventhE_neg (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] {r : ℤ} (hr : r < 0) :
    seventhE F V r = 0 := by rw [seventhE_def, ite_eq_right (not_le_of_gt hr)]

/-- At degree `0`, `seventhE F V 0 = 1`. -/
@[simp, grind =]
theorem seventhE_zero (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]
    (V : Submodule F A) [Module.Finite F V] :
    seventhE F V 0 = 1 := by
  rw [seventhE_def, ite_eq_left le_rfl, Int.toNat_zero, YoungDiagram.rect_zero_left,
    seventhSchur_bot]

/-- When `(Module.finrank F V : ℤ) < r`, `seventhE F V r = 0`. -/
theorem seventhE_of_finrank_lt (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A]
    [Algebra F A] (V : Submodule F A) [Module.Finite F V] {r : ℤ}
    (hr : (Module.finrank F V : ℤ) < r) :
    seventhE F V r = 0 := by
  have hr0 : 0 ≤ r := (Int.natCast_nonneg (Module.finrank F V)).trans hr.le
  rw [seventhE_def, ite_eq_left hr0]
  refine seventhSchur_eq_zero_of_finrank_lt F V ?_
  rw [YoungDiagram.colLen_rect, ite_eq_left Nat.zero_lt_one]
  omega

/-- Top elementary element $E_{\dim V}(V)$ evaluated on any basis `b : Basis (Fin n) F V` equals
$A_{\delta_n}(b_0, \dots, b_{n-1})^{q-1}$. -/
theorem seventhE_eq_qAlternant_pow_of_basis (F : Type*) [Field F] [Finite F] {A : Type*}
    [CommRing A] [Algebra F A] {V : Submodule F A} [Module.Finite F V] {n : ℕ}
    (b : Module.Basis (Fin n) F V) :
    seventhE F V n = qAlternant F (fun i ↦ (b i : A)) (staircase n) ^ (Nat.card F - 1) := by
  rw [seventhE_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
    seventhSchur_eq_aeval_basis F b, mvSeventhSchur_rectangle_one, map_pow, aeval_mvQAlternant]

/-- Functoriality of `SeventhVariation.seventhE` under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` that is injective on `V`. -/
theorem map_seventhE (F : Type*) [Field F] [Finite F] {A B : Type*} [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B) (V : Submodule F A) [Module.Finite F V]
    (hψ : Set.InjOn ψ V) (r : ℤ) :
    ψ (seventhE F V r) = seventhE F (V.map ψ.toLinearMap) r := by
  by_cases hr : 0 ≤ r
  · simp only [seventhE_def, ite_eq_left hr]; exact map_seventhSchur F ψ V hψ _
  · simp only [seventhE_def, ite_eq_right hr, map_zero]

end SubspaceSeventhSchur

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete rank-1 evaluation over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ in $\mathbb{F}_2[X]$:
for the line $V = \mathbb{F}_2 \cdot X$, $H_1(V) = X$, $H_2(V) = X^3$, and $E_2(V) = 0$,
separating $H_2$ from both $H_1$ and $E_2$. -/
theorem seventhH_seventhE_polynomial_zmod_two_witness :
    let V : Submodule (ZMod 2) (Polynomial (ZMod 2)) :=
      Submodule.span (ZMod 2) {Polynomial.X}
    seventhH (ZMod 2) V 1 = Polynomial.X ∧
      seventhH (ZMod 2) V 2 = Polynomial.X ^ 3 ∧
      seventhE (ZMod 2) V 2 = 0 ∧
      seventhH (ZMod 2) V 2 ≠ seventhH (ZMod 2) V 1 ∧
      seventhH (ZMod 2) V 2 ≠ seventhE (ZMod 2) V 2 := by
  let V : Submodule (ZMod 2) (Polynomial (ZMod 2)) := Submodule.span (ZMod 2) {Polynomial.X}
  let x₀ : V := ⟨Polynomial.X, Submodule.subset_span rfl⟩
  have hli : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ x₀) :=
    linearIndependent_unique_iff.mpr fun h ↦ Polynomial.X_ne_zero (congrArg Subtype.val h)
  have hsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (fun _ : Fin 1 ↦ x₀)) := by
    rintro ⟨p, hp⟩ _
    obtain ⟨c, hpc⟩ := Submodule.mem_span_singleton.mp hp
    rw [show (⟨p, hp⟩ : V) = c • x₀ from Subtype.ext hpc.symm]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩))
  let b : Module.Basis (Fin 1) (ZMod 2) V := Module.Basis.mk hli hsp
  have hdim : Module.finrank (ZMod 2) V = 1 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 1)
  have hH : ∀ r : ℕ, seventhH (ZMod 2) V r = Polynomial.X ^ (2 ^ r - 1) := fun r ↦ by
    rw [seventhH_def, ite_eq_left (Int.natCast_nonneg r), Int.toNat_natCast,
      seventhSchur_eq_aeval_basis (ZMod 2) b, mvSeventhSchur_one_rectangle, map_pow, aeval_X]
    simp [b, x₀]
  have h1 : seventhH (ZMod 2) V 1 = Polynomial.X := by simpa using hH 1
  have h2 : seventhH (ZMod 2) V 2 = Polynomial.X ^ 3 := by simpa using hH 2
  have hE2 : seventhE (ZMod 2) V 2 = 0 :=
    seventhE_of_finrank_lt (ZMod 2) V (by rw [hdim]; decide)
  have hne1 : seventhH (ZMod 2) V 2 ≠ seventhH (ZMod 2) V 1 := fun h ↦ by
    have hdeg := congrArg Polynomial.natDegree h; rw [h2, h1] at hdeg; simp at hdeg
  exact ⟨h1, h2, hE2, hne1, by rw [h2, hE2]; exact pow_ne_zero 3 Polynomial.X_ne_zero⟩

/-- Concrete rank-2 evaluation in `GaloisField 2 2` over `ZMod 2`: `seventhE (ZMod 2) ⊤ 2 ≠ 0`
whereas `seventhE (ZMod 2) ⊤ 3 = 0`. -/
theorem seventhE_galoisField_two_two_witness :
    seventhE (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 2)) 2 ≠ 0 ∧
      seventhE (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 2)) 3 = 0 := by
  let V : Submodule (ZMod 2) (GaloisField 2 2) := ⊤
  have hdim : Module.finrank (ZMod 2) V = 2 := by
    rw [finrank_top]; exact GaloisField.finrank 2 (by decide)
  let b : Module.Basis (Fin 2) (ZMod 2) V := Module.finBasisOfFinrankEq (ZMod 2) V hdim
  have hE2 : seventhE (ZMod 2) V 2 =
      qAlternant (ZMod 2) (fun i ↦ (b i : GaloisField 2 2)) (staircase 2) := by
    simpa [Nat.card_zmod] using seventhE_eq_qAlternant_pow_of_basis (ZMod 2) b
  have hlin : ∀ (c₀ c₁ : ZMod 2), c₀ • (b 0 : GaloisField 2 2) + c₁ • (b 1 : GaloisField 2 2) = 0 →
      c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hsum
    have hrepr := congrArg b.repr (Subtype.ext hsum : c₀ • b 0 + c₁ • b 1 = 0)
    rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self, map_zero] at hrepr
    exact ⟨by simpa using congrArg (fun f : Fin 2 →₀ ZMod 2 ↦ f 0) hrepr,
      by simpa using congrArg (fun f : Fin 2 →₀ ZMod 2 ↦ f 1) hrepr⟩
  have hb0 : (b 0 : GaloisField 2 2) ≠ 0 := fun h ↦ one_ne_zero (hlin 1 0 (by simp [h])).1
  have hb1 : (b 1 : GaloisField 2 2) ≠ 0 := fun h ↦ one_ne_zero (hlin 0 1 (by simp [h])).2
  have hsub : (b 0 : GaloisField 2 2) - (b 1 : GaloisField 2 2) ≠ 0 := fun h ↦ by
    have h1 : (1 : ZMod 2) • (b 0 : GaloisField 2 2) + (-1 : ZMod 2) • (b 1 : GaloisField 2 2) =
        0 := by
      rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg]; exact h
    exact one_ne_zero (hlin 1 (-1) h1).1
  have hne : seventhE (ZMod 2) V 2 ≠ 0 := by
    rw [hE2, qAlternant_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, staircase_def, Fin.val_zero, Fin.val_one, Nat.card_zmod]
    have hfac : (b 0 : GaloisField 2 2) ^ (2 ^ (2 - 1 - 0)) *
          (b 1 : GaloisField 2 2) ^ (2 ^ (2 - 1 - 1)) -
        (b 0 : GaloisField 2 2) ^ (2 ^ (2 - 1 - 1)) *
          (b 1 : GaloisField 2 2) ^ (2 ^ (2 - 1 - 0)) =
        (b 0 : GaloisField 2 2) * (b 1 : GaloisField 2 2) *
          ((b 0 : GaloisField 2 2) - (b 1 : GaloisField 2 2)) := by ring
    rw [hfac]; exact mul_ne_zero (mul_ne_zero hb0 hb1) hsub
  exact ⟨hne, seventhE_of_finrank_lt (ZMod 2) V (by omega)⟩

/-- Concrete evaluation on `ZMod 2` separating the empty subspace `⊥` from `⊤` on $H_1$. -/
theorem seventhH_zmod_two_bot_vs_top_witness :
    seventhH (ZMod 2) (⊥ : Submodule (ZMod 2) (ZMod 2)) 0 = 1 ∧
      seventhH (ZMod 2) (⊥ : Submodule (ZMod 2) (ZMod 2)) 1 = 0 ∧
      seventhH (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) 1 = 1 := by
  have hdim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) = 1 := by simp
  let b : Module.Basis (Fin 1) (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) :=
    Module.finBasisOfFinrankEq (ZMod 2) _ hdim
  have htop : seventhH (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) 1 = 1 := by
    rw [seventhH_def, ite_eq_left (by decide), show (1 : ℤ).toNat = 1 from rfl,
      seventhSchur_eq_aeval_basis (ZMod 2) b, mvSeventhSchur_one_rectangle, map_pow, aeval_X,
      Nat.card_zmod]
    have hpow : 2 ^ 1 - 1 = 1 := rfl
    rw [hpow, pow_one]
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _
      (fun h ↦ (b.ne_zero 0) (Subtype.ext h))
  exact ⟨seventhH_zero _ _, seventhH_finrank_zero_of_pos (ZMod 2) _ (by simp) (by decide), htop⟩

end Witnesses

end SeventhVariation
