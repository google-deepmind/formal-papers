module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import PaperLib.RingTheory.WeylAlgebra.Simplicity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Characteristic-Zero Multivariate Jacobian Criterion for Algebraic Independence

This module establishes the characteristic-zero multivariate Jacobian criterion for algebraic
independence of polynomials over a field `K`: if `f : Fin m → MvPolynomial σ K` is a family of
`m` polynomials and `s : Fin m → σ` is a choice of `m` variables such that the `m × m` formal
Jacobian matrix `(∂(f i)/∂X_{s j})_{i, j}` has nonzero determinant in `MvPolynomial σ K`, then
`f` is algebraically independent over `K`
(`MvPolynomial.algebraicIndependent_of_det_jacobian_ne_zero`). As an immediate corollary via
`RingHom.map_det`, nonvanishing of the evaluated Jacobian determinant at a single point `a : σ → K`
suffices (`MvPolynomial.algebraicIndependent_of_det_jacobian_eval_ne_zero`).

The proof proceeds by well-founded strong induction (`WellFounded.induction` on `Nat.lt_wfRel`)
on the total degree of a putative polynomial relation `p` with `aeval f p = 0`, differentiating
`aeval f p = 0` via the multivariate chain rule `MvPolynomial.pderiv_aeval`
(`TauCeti.Algebra.MvPolynomial.PDeriv`), cancelling the nonzero Jacobian determinant over the
integral domain `MvPolynomial σ K` via the adjugate identity `Matrix.adjugate_mul`, and invoking
the characteristic-zero constant-derivation theorem `MvPolynomial.forall_pderiv_eq_zero_iff`
(`PaperLib.RingTheory.WeylAlgebra.Simplicity`).

## Main declarations

- `MvPolynomial.algebraicIndependent_of_det_pderiv_ne_zero`,
  `MvPolynomial.algebraicIndependent_of_det_jacobian_ne_zero`: characteristic-zero formal
  multivariate Jacobian criterion for algebraic independence.
- `MvPolynomial.algebraicIndependent_of_det_pderiv_eval_ne_zero`,
  `MvPolynomial.algebraicIndependent_of_det_jacobian_eval_ne_zero`: pointwise characteristic-zero
  Jacobian criterion at an evaluation point `a : σ → K`.
- `MvPolynomial.algebraicIndependent_of_det_jacobianMatrix_ne_zero`,
  `MvPolynomial.algebraicIndependent_of_det_jacobiMatrixAt_ne_zero`: square-system specializations
  for `PaperLib.MvPolynomial.jacobianMatrix` and `TauCeti.jacobiMatrixAt`.
- `MvPolynomial.algebraicIndependent_finOne_of_pderiv_ne_zero`,
  `MvPolynomial.ne_of_jacobian_finTwo_ne_zero`,
  `MvPolynomial.algebraicIndependent_finTwo_of_jacobian_ne_zero`,
  `MvPolynomial.algebraicIndependent_finTwo_of_jacobian_eval_ne_zero`,
  `MvPolynomial.algebraicIndependent_finTwo_X`: low-dimensional (`Fin 1` and `Fin 2`)
  specializations.
- Positive witnesses over `ℚ`: `MvPolynomial.det_jacobian_eval_elemSymm_finTwo_rat`,
  `MvPolynomial.algebraicIndependent_elemSymm_finTwo_rat`,
  `MvPolynomial.algebraicIndependent_nonlinear_finThree_rat`,
  `MvPolynomial.algebraicIndependent_triangular_nat_rat`.
- Characteristic-`2` witnesses over `ZMod 2`: `MvPolynomial.pderiv_sq_zmod_two`,
  `MvPolynomial.det_jacobian_sq_finOne_zmod_two`,
  `MvPolynomial.algebraicIndependent_sq_finOne_zmod_two`,
  `MvPolynomial.det_jacobian_sq_X_finTwo_zmod_two`,
  `MvPolynomial.algebraicIndependent_sq_X_finTwo_zmod_two`,
  `MvPolynomial.not_algebraicIndependent_sq_fourth_zmod_two`.

## References

* Jon Links, *The Yang-Baxter paradox*, arXiv:2105.02437 (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace MvPolynomial

/-! ### 1. Characteristic-zero formal and pointwise Jacobian criteria -/

section MainCriteria

/-- **Characteristic-zero multivariate Jacobian criterion (finite index set)**: over a
characteristic-zero field `K`, if `f : ι → MvPolynomial σ K` is a finite family of polynomials and
`s : ι → σ` is a choice of variables such that the `ι × ι` Jacobian matrix
`(∂(f i)/∂X_{s j})_{i, j}` has nonzero determinant in `MvPolynomial σ K`, then `f` is
algebraically independent over `K`. -/
theorem algebraicIndependent_of_det_pderiv_ne_zero
    {K σ ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (f : ι → MvPolynomial σ K) (s : ι → σ)
    (hdet : Matrix.det (Matrix.of fun i j : ι ↦ pderiv (s j) (f i)) ≠ 0) :
    AlgebraicIndependent K f := by
  rw [algebraicIndependent_iff]
  suffices h : ∀ (n : ℕ) (p : MvPolynomial ι K),
      p.totalDegree = n → aeval f p = 0 → p = 0 from
    fun p hp ↦ h p.totalDegree p rfl hp
  intro n
  refine WellFounded.induction Nat.lt_wfRel.wf
    (C := fun n ↦ ∀ p : MvPolynomial ι K, p.totalDegree = n → aeval f p = 0 → p = 0) n ?_
  intro n ih p hdeg hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c, rfl⟩ : ∃ c : K, p = C c :=
      ⟨p.coeff 0, totalDegree_eq_zero_iff_eq_C.mp hdeg⟩
    simp only [aeval_C, MvPolynomial.algebraMap_eq, C_eq_zero] at hp
    rw [hp, map_zero]
  · set J : Matrix ι ι (MvPolynomial σ K) := Matrix.of fun i j : ι ↦ pderiv (s j) (f i)
    set v : ι → MvPolynomial σ K := fun i ↦ aeval f (pderiv i p)
    have hmulVec : Jᵀ *ᵥ v = 0 := by
      refine funext fun j ↦ ?_
      have h0 : pderiv (s j) (aeval f p) = 0 := by rw [hp, map_zero]
      rw [pderiv_aeval f (s j) p] at h0
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, J, Matrix.of_apply, v,
        mul_comm, Pi.zero_apply] using h0
    have hpderiv_aeval : ∀ i : ι, aeval f (pderiv i p) = 0 := by
      intro i
      have hadj := congrFun (congrArg (Jᵀ.adjugate *ᵥ ·) hmulVec) i
      simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul] at hadj
      exact (mul_eq_zero.mp hadj).resolve_left hdet
    have hpderiv_zero : ∀ i : ι, pderiv i p = 0 := by
      intro i
      have hlt : (pderiv i p).totalDegree < n := by
        have hle := totalDegree_pderiv_le i p
        omega
      exact ih _ hlt (pderiv i p) rfl (hpderiv_aeval i)
    obtain ⟨c, rfl⟩ := forall_pderiv_eq_zero_iff.mp hpderiv_zero
    rw [totalDegree_C] at hdeg
    omega

/-- **Characteristic-zero multivariate Jacobian criterion**: over a characteristic-zero field `K`,
if `f : Fin m → MvPolynomial σ K` is a family of `m` polynomials and `s : Fin m → σ` is a choice
of `m` variables such that the `m × m` Jacobian matrix `(∂(f i)/∂X_{s j})_{i, j}` has nonzero
determinant in `MvPolynomial σ K`, then `f` is algebraically independent over `K`. -/
theorem algebraicIndependent_of_det_jacobian_ne_zero
    {K σ : Type*} [Field K] [CharZero K] {m : ℕ}
    (f : Fin m → MvPolynomial σ K) (s : Fin m → σ)
    (hdet : Matrix.det (Matrix.of fun i j : Fin m ↦ pderiv (s j) (f i)) ≠ 0) :
    AlgebraicIndependent K f :=
  algebraicIndependent_of_det_pderiv_ne_zero f s hdet

/-- **Pointwise characteristic-zero Jacobian criterion (finite index set)**: over a
characteristic-zero field `K`, if there exists an evaluation point `a : σ → K` at which the
specialized `ι × ι` Jacobian matrix `(eval a (∂(f i)/∂X_{s j}))_{i, j}` has nonzero determinant
in `K`, then `f` is algebraically independent over `K`. -/
theorem algebraicIndependent_of_det_pderiv_eval_ne_zero
    {K σ ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (f : ι → MvPolynomial σ K) (s : ι → σ) (a : σ → K)
    (hdet : Matrix.det (Matrix.of fun i j : ι ↦ eval a (pderiv (s j) (f i))) ≠ 0) :
    AlgebraicIndependent K f := by
  refine algebraicIndependent_of_det_pderiv_ne_zero f s fun hzero ↦ hdet ?_
  have hmap : (eval a).mapMatrix (Matrix.of fun i j : ι ↦ pderiv (s j) (f i)) =
      Matrix.of fun i j : ι ↦ eval a (pderiv (s j) (f i)) := by
    ext i j
    rfl
  rw [← hmap, ← RingHom.map_det, hzero, map_zero]

/-- **Pointwise characteristic-zero Jacobian criterion**: over a characteristic-zero field `K`,
if there exists an evaluation point `a : σ → K` at which the specialized `m × m` Jacobian matrix
`(eval a (∂(f i)/∂X_{s j}))_{i, j}` has nonzero determinant in `K`, then `f` is algebraically
independent over `K`. -/
theorem algebraicIndependent_of_det_jacobian_eval_ne_zero
    {K σ : Type*} [Field K] [CharZero K] {m : ℕ}
    (f : Fin m → MvPolynomial σ K) (s : Fin m → σ) (a : σ → K)
    (hdet : Matrix.det (Matrix.of fun i j : Fin m ↦ eval a (pderiv (s j) (f i))) ≠ 0) :
    AlgebraicIndependent K f :=
  algebraicIndependent_of_det_pderiv_eval_ne_zero f s a hdet

/-- Over a characteristic-zero field `K`, a square polynomial family `f : ι → MvPolynomial ι K`
whose formal Jacobian matrix `MvPolynomial.jacobianMatrix f` has nonzero determinant is
algebraically independent over `K`. -/
private theorem algebraicIndependent_of_det_jacobianMatrix_ne_zero
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (f : ι → MvPolynomial ι K) (hdet : (PaperLib.MvPolynomial.jacobianMatrix f).det ≠ 0) :
    AlgebraicIndependent K f :=
  algebraicIndependent_of_det_pderiv_ne_zero f id hdet

/-- Over a characteristic-zero field `K`, a square polynomial family `f : ι → MvPolynomial ι K`
whose evaluated Jacobian matrix `TauCeti.jacobiMatrixAt f a` at some point `a : ι → K` has nonzero
determinant is algebraically independent over `K`. -/
theorem algebraicIndependent_of_det_jacobiMatrixAt_ne_zero
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (f : ι → MvPolynomial ι K) (a : ι → K) (hdet : (TauCeti.jacobiMatrixAt f a).det ≠ 0) :
    AlgebraicIndependent K f := by
  refine algebraicIndependent_of_det_pderiv_eval_ne_zero f id a ?_
  have heq : (Matrix.of fun i j : ι ↦ eval a (pderiv (id j) (f i))) =
      TauCeti.jacobiMatrixAt f a := by
    ext i j
    simp
  rwa [heq]

end MainCriteria

/-! ### 2. Low-dimensional specializations (`Fin 1` and `Fin 2`) -/

section LowDimensional

/-- **One-polynomial specialization**: over a characteristic-zero field `K`, a single
polynomial `f₀ : MvPolynomial σ K` with a nonzero partial derivative `pderiv s₀ f₀ ≠ 0` forms an
algebraically independent singleton family `![f₀]`. -/
theorem algebraicIndependent_finOne_of_pderiv_ne_zero
    {K σ : Type*} [Field K] [CharZero K] (f₀ : MvPolynomial σ K) (s₀ : σ)
    (hp : pderiv s₀ f₀ ≠ 0) :
    AlgebraicIndependent K (![f₀] : Fin 1 → MvPolynomial σ K) := by
  refine algebraicIndependent_of_det_jacobian_ne_zero ![f₀] ![s₀] ?_
  rw [Matrix.det_fin_one]
  simpa using hp

/-- Nonvanishing of the `2 × 2` Jacobian determinant of `f₀, f₁` with respect to variables
`s₀, s₁ : σ` automatically forces `s₀ ≠ s₁`. -/
theorem ne_of_jacobian_finTwo_ne_zero
    {R σ : Type*} [CommRing R] (f₀ f₁ : MvPolynomial σ R) {s₀ s₁ : σ}
    (hdet : pderiv s₀ f₀ * pderiv s₁ f₁ - pderiv s₁ f₀ * pderiv s₀ f₁ ≠ 0) :
    s₀ ≠ s₁ := by
  rintro rfl
  exact hdet (sub_self _)

/-- **`Fin 2` Jacobian criterion**: over a characteristic-zero field `K`, two polynomials
`f₀, f₁ : MvPolynomial σ K` are algebraically independent whenever their `2 × 2` Jacobian
determinant `pderiv s₀ f₀ * pderiv s₁ f₁ - pderiv s₁ f₀ * pderiv s₀ f₁` with respect to variables
`s₀, s₁ : σ` is nonzero (which automatically implies `s₀ ≠ s₁`). -/
theorem algebraicIndependent_finTwo_of_jacobian_ne_zero
    {K σ : Type*} [Field K] [CharZero K] (f₀ f₁ : MvPolynomial σ K) (s₀ s₁ : σ)
    (hdet : pderiv s₀ f₀ * pderiv s₁ f₁ - pderiv s₁ f₀ * pderiv s₀ f₁ ≠ 0) :
    AlgebraicIndependent K (![f₀, f₁] : Fin 2 → MvPolynomial σ K) := by
  refine algebraicIndependent_of_det_jacobian_ne_zero ![f₀, f₁] ![s₀, s₁] ?_
  rw [Matrix.det_fin_two]
  simpa using hdet

/-- **Pointwise `Fin 2` Jacobian criterion**: over a characteristic-zero field `K`, two
polynomials `f₀, f₁ : MvPolynomial σ K` are algebraically independent whenever their `2 × 2`
Jacobian determinant with respect to `s₀, s₁ : σ` is nonzero at some point `a : σ → K`. -/
theorem algebraicIndependent_finTwo_of_jacobian_eval_ne_zero
    {K σ : Type*} [Field K] [CharZero K] (f₀ f₁ : MvPolynomial σ K) (s₀ s₁ : σ) (a : σ → K)
    (hdet : eval a (pderiv s₀ f₀) * eval a (pderiv s₁ f₁) -
      eval a (pderiv s₁ f₀) * eval a (pderiv s₀ f₁) ≠ 0) :
    AlgebraicIndependent K (![f₀, f₁] : Fin 2 → MvPolynomial σ K) := by
  refine algebraicIndependent_of_det_jacobian_eval_ne_zero ![f₀, f₁] ![s₀, s₁] a ?_
  rw [Matrix.det_fin_two]
  simpa using hdet

/-- Over a characteristic-zero field `K`, any two distinct coordinate variables `X s₀` and `X s₁`
(`s₀ ≠ s₁`) are algebraically independent. -/
theorem algebraicIndependent_finTwo_X
    {K σ : Type*} [Field K] [CharZero K] {s₀ s₁ : σ} (hs : s₀ ≠ s₁) :
    AlgebraicIndependent K (![X s₀, X s₁] : Fin 2 → MvPolynomial σ K) := by
  refine algebraicIndependent_finTwo_of_jacobian_ne_zero (X s₀) (X s₁) s₀ s₁ ?_
  simp [pderiv_X_self, pderiv_X_of_ne hs, pderiv_X_of_ne hs.symm]

end LowDimensional

/-! ### 3. Concrete positive witnesses over `ℚ` and characteristic-`2` witnesses over `ZMod 2` -/

section Witnesses

/-- At the point `(1, 0) : Fin 2 → ℚ`, the evaluated Jacobian determinant of the bivariate
elementary symmetric polynomials `![X 0 + X 1, X 0 * X 1]` equals `1`. -/
theorem det_jacobian_eval_elemSymm_finTwo_rat :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦
      eval (![1, 0] : Fin 2 → ℚ)
        (pderiv ((![0, 1] : Fin 2 → Fin 2) j)
          ((![X 0 + X 1, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) i))) = 1 := by
  rw [Matrix.det_fin_two]
  simp [pderiv_X]

/-- Positive witness over `ℚ`: the bivariate elementary symmetric polynomials
`![X 0 + X 1, X 0 * X 1]` are algebraically independent over `ℚ`, witnessed by their Jacobian
determinant at `(1, 0)`. -/
theorem algebraicIndependent_elemSymm_finTwo_rat :
    AlgebraicIndependent ℚ (![X 0 + X 1, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  refine algebraicIndependent_of_det_jacobian_eval_ne_zero
    (![X 0 + X 1, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) ![0, 1] ![1, 0] ?_
  rw [det_jacobian_eval_elemSymm_finTwo_rat]
  exact one_ne_zero

/-- Positive non-square witness over `ℚ`: in three ambient variables `Fin 3`, the two nonlinear
polynomials `![X 0 ^ 2 + X 1, X 1 * X 2 + X 0]` are algebraically independent over `ℚ`, witnessed
by their `2 × 2` Jacobian minor with respect to `(X₀, X₂)` at `(1, 1, 0)`. -/
theorem algebraicIndependent_nonlinear_finThree_rat :
    AlgebraicIndependent ℚ
      (![X 0 ^ 2 + X 1, X 1 * X 2 + X 0] : Fin 2 → MvPolynomial (Fin 3) ℚ) := by
  refine algebraicIndependent_finTwo_of_jacobian_eval_ne_zero
    (X 0 ^ 2 + X 1 : MvPolynomial (Fin 3) ℚ) (X 1 * X 2 + X 0) 0 2 ![1, 1, 0] ?_
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [map_add, pderiv_X_self, pderiv_X_of_ne h02, pderiv_X_of_ne h02.symm,
    pderiv_X_of_ne h12, pderiv_X_of_ne h01.symm, Derivation.leibniz_pow, Derivation.leibniz,
    map_one, map_zero]
  norm_num

/-- Positive infinite-variable witness over `ℚ`: in countably infinitely many variables `ℕ`,
the nonlinear polynomial pair `![X 0 + X 1 ^ 2, X 1 + X 2 ^ 3]` is algebraically independent over
`ℚ`, witnessed by its formal `2 × 2` Jacobian determinant in `(X₀, X₁)`. -/
theorem algebraicIndependent_triangular_nat_rat :
    AlgebraicIndependent ℚ (![X 0 + X 1 ^ 2, X 1 + X 2 ^ 3] : Fin 2 → MvPolynomial ℕ ℚ) := by
  refine algebraicIndependent_finTwo_of_jacobian_ne_zero
    (X 0 + X 1 ^ 2 : MvPolynomial ℕ ℚ) (X 1 + X 2 ^ 3) 0 1 ?_
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  simp [pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm,
    pderiv_X_of_ne h21, pderiv_X_of_ne h20, Derivation.leibniz_pow]

/-- Over `ZMod 2`, the formal derivative of `X 0 ^ 2` vanishes identically. -/
theorem pderiv_sq_zmod_two :
    pderiv (0 : Fin 1) ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (ZMod 2), CharP.cast_eq_zero, zero_smul]

/-- Over `ZMod 2`, the `1 × 1` Jacobian determinant of `![X 0 ^ 2]` is zero. -/
theorem det_jacobian_sq_finOne_zmod_two :
    Matrix.det (Matrix.of fun i j : Fin 1 ↦
      pderiv ((![0] : Fin 1 → Fin 1) j)
        ((![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) i)) = 0 := by
  rw [Matrix.det_fin_one]
  simpa using pderiv_sq_zmod_two

/-- **Characteristic-`2` converse failure (one variable)**: over `ZMod 2`, the family `![X 0 ^ 2]`
is algebraically independent even though its formal Jacobian determinant vanishes identically
(`det_jacobian_sq_finOne_zmod_two`). -/
theorem algebraicIndependent_sq_finOne_zmod_two :
    AlgebraicIndependent (ZMod 2) (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) := by
  rw [algebraicIndependent_iff]
  have hcoeff : ∀ (p : MvPolynomial (Fin 1) (ZMod 2)) (k : ℕ),
      (aeval (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) p).coeff
        (Finsupp.single 0 (2 * k)) = p.coeff (Finsupp.single 0 k) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      intro k
      have hα : α = Finsupp.single 0 (α 0) := by
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        simp
      have hprod :
          ((Finsupp.single (0 : Fin 1) (α 0)).prod fun i k ↦
            (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) i ^ k) =
            (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) 0 ^ α 0 :=
        Finsupp.prod_single_index (pow_zero _)
      have hpow : (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) 0 ^ α 0 =
          X 0 ^ (2 * α 0) := by
        simp [← pow_mul]
      conv_lhs => rw [hα]
      rw [aeval_monomial, hprod, hpow, MvPolynomial.algebraMap_eq,
        C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
      by_cases h : α = Finsupp.single 0 k
      · subst h
        simp
      · have hk : k ≠ α 0 := fun h0 ↦ h (hα.trans (by rw [h0]))
        simp [hk, Ne.symm h]
    | add p q ihp ihq =>
      intro k
      rw [map_add (aeval (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2))),
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        add_apply, add_apply, ihp k, ihq k]
  intro p hp
  ext m
  have hm : m = Finsupp.single 0 (m 0) := by
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i
    simp
  rw [hm, ← hcoeff p (m 0), hp]
  simp

/-- Over `ZMod 2`, the `2 × 2` Jacobian determinant of `![X 0 ^ 2, X 1]` vanishes identically. -/
theorem det_jacobian_sq_X_finTwo_zmod_two :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦
      pderiv ((![0, 1] : Fin 2 → Fin 2) j)
        ((![X 0 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) i)) = 0 := by
  have h0 : pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (ZMod 2), CharP.cast_eq_zero, zero_smul]
  rw [Matrix.det_fin_two]
  simp [h0]

/-- **Characteristic-`2` converse failure (two variables)**: over `ZMod 2`, the pair
`![X 0 ^ 2, X 1]` is algebraically independent even though its `2 × 2` Jacobian determinant
vanishes (`det_jacobian_sq_X_finTwo_zmod_two`). -/
theorem algebraicIndependent_sq_X_finTwo_zmod_two :
    AlgebraicIndependent (ZMod 2)
      (![X 0 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [algebraicIndependent_iff]
  let φ : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) :=
    fun m ↦ Finsupp.single 0 (2 * m 0) + Finsupp.single 1 (m 1)
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
    simp only [φ, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i
    · exact Nat.eq_of_mul_eq_mul_left two_pos h0
    · exact h1
  have hcoeff : ∀ (p : MvPolynomial (Fin 2) (ZMod 2)) (m : Fin 2 →₀ ℕ),
      (aeval (![X 0 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) p).coeff (φ m) =
        p.coeff m := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      intro m
      have hprod :
          (α.prod fun i k ↦
            (![X 0 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) i ^ k) =
            X 0 ^ (2 * α 0) * X 1 ^ α 1 := by
        rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [← pow_mul]
      have hmon :
          C c * (X (0 : Fin 2) ^ (2 * α 0) * X 1 ^ α 1) =
            (monomial (φ α) c : MvPolynomial (Fin 2) (ZMod 2)) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          C_mul_monomial, mul_one]
      rw [aeval_monomial, MvPolynomial.algebraMap_eq, hprod, hmon, coeff_monomial, coeff_monomial]
      by_cases h : α = m
      · subst h
        simp
      · have hne : φ m ≠ φ α := fun h' ↦ h (hφ_inj h').symm
        simp [Ne.symm h, hne]
    | add p q ihp ihq =>
      intro m
      rw [map_add (aeval (![X 0 ^ 2, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 2))),
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        add_apply, add_apply, ihp m, ihq m]
  intro p hp
  ext m
  rw [← hcoeff p m, hp]
  simp

/-- **Negative witness over `ZMod 2`**: the pair `![X 0 ^ 2, X 0 ^ 4]` in
`MvPolynomial (Fin 1) (ZMod 2)` is algebraically dependent over `ZMod 2`, annihilating the
nonzero polynomial `X 0 ^ 2 - X 1`. -/
theorem not_algebraicIndependent_sq_fourth_zmod_two :
    ¬ AlgebraicIndependent (ZMod 2)
      (![X 0 ^ 2, X 0 ^ 4] : Fin 2 → MvPolynomial (Fin 1) (ZMod 2)) := by
  intro hind
  have hp : aeval (![X 0 ^ 2, X 0 ^ 4] : Fin 2 → MvPolynomial (Fin 1) (ZMod 2))
      (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    simp [map_sub, map_pow, ← pow_mul]
  have hzero := hind.eq_zero_of_aeval_eq_zero _ hp
  have hev := congrArg (eval (![0, 1] : Fin 2 → ZMod 2)) hzero
  simp at hev

end Witnesses

end MvPolynomial
