module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Lie Conformal Superalgebras and Formal Conformal Polynomials

This module introduces univariate and bivariate finitely supported formal conformal polynomials
(`ConfPoly`, `BivConfPoly`), the `LieConformalSuperalgebra` typeclass over a characteristic-zero
field `K`, the derived formal `λ`-bracket `[a_λ b]` together with sesquilinearity and the
conformal Jacobi identity, the center `Z(R)`, centralizers `Z_a(R)`, and conformal automorphisms
`ConformalAut`.

## Main declarations

- `LieConformalSuperalgebra.ConfPoly`, `LieConformalSuperalgebra.BivConfPoly`: univariate and
  bivariate finitely supported formal conformal polynomials `ℕ →₀ M` and `(ℕ × ℕ) →₀ M`.
- `LieConformalSuperalgebra.IsEvenTranslation`: parity preservation of the translation action
  `∂ = (X : K[X]) • ·`.
- `LieSuperalgebra.LieConformalSuperalgebra`: typeclass encoding a Lie conformal superalgebra
  structure on an internally `ZMod 2`-graded `K[X]`-module `(R, ℛ)` via its `n`-products
  `(C0)`–`(C3)`.
- `LieConformalSuperalgebra.lambdaBracket`: formal `λ`-bracket `[a_λ b]`, left sesquilinearity,
  and the conformal Jacobi identity.
- `LieConformalSuperalgebra.center`, `LieConformalSuperalgebra.centralizer`,
  `LieConformalSuperalgebra.ConformalAut`: center, centralizer, and automorphism group.

## References

* Tianqi Feng, Jun Zhao, Liangyun Chen, *Conformal $(\sigma,\tau)$-Derivations on Lie conformal
  superalgebras*, arXiv:2105.09292 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace LieConformalSuperalgebra

open Superalgebra
open scoped Polynomial

/-! ### Univariate and bivariate formal conformal polynomials -/

/-- Univariate formal conformal polynomials `∑ n, cₙ λⁿ` with coefficients in `M`, represented as
finitely supported functions `ℕ →₀ M`. -/
abbrev ConfPoly (M : Type*) [Zero M] := ℕ →₀ M

/-- Bivariate formal conformal polynomials `∑ m n, cₘₙ λᵐ μⁿ` with coefficients in `M`,
represented as finitely supported functions `(ℕ × ℕ) →₀ M`. -/
abbrev BivConfPoly (M : Type*) [Zero M] := (ℕ × ℕ) →₀ M

section PolyOps

/-- Multiply a univariate formal conformal polynomial `p(λ)` by the formal variable `λ`, sending
`∑ n, pₙ λⁿ` to `∑ n, pₙ λⁿ⁺¹`. -/
noncomputable def ConfPoly.shiftLambda {M : Type*} [AddCommMonoid M] (p : ConfPoly M) :
    ConfPoly M :=
  Finsupp.onFinset (p.support.image (· + 1))
    (fun n ↦ if n = 0 then 0 else p (n - 1))
    (fun n hn ↦ by
      simp only [Finset.mem_image, Finsupp.mem_support_iff]
      cases n with
      | zero => simp at hn
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hn
        exact ⟨m, hn, rfl⟩)

/-- Coefficient of `λ⁰` in `p.shiftLambda` is `0`. -/
@[simp, grind =]
theorem ConfPoly.shiftLambda_zero {M : Type*} [AddCommMonoid M] (p : ConfPoly M) :
    p.shiftLambda 0 = 0 := by
  unfold ConfPoly.shiftLambda
  rw [Finsupp.onFinset_apply]
  simp

/-- Coefficient of `λⁿ⁺¹` in `p.shiftLambda` is `p n`. -/
@[simp, grind =]
theorem ConfPoly.shiftLambda_succ {M : Type*} [AddCommMonoid M] (p : ConfPoly M) (n : ℕ) :
    p.shiftLambda (n + 1) = p n := by
  unfold ConfPoly.shiftLambda
  rw [Finsupp.onFinset_apply]
  simp

/-- `p.shiftLambda` vanishes if and only if `p = 0`. -/
@[simp, grind =]
theorem ConfPoly.shiftLambda_eq_zero_iff {M : Type*} [AddCommMonoid M] {p : ConfPoly M} :
    p.shiftLambda = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun n ↦ ?_, fun h ↦ Finsupp.ext fun n ↦ ?_⟩
  · simpa using DFunLike.congr_fun h (n + 1)
  · cases n with
    | zero => simp
    | succ m => simp [h]

/-- Apply a linear map coefficientwise to a univariate formal conformal polynomial. -/
noncomputable def ConfPoly.mapCoeff {K M N : Type*} [Semiring K] [AddCommMonoid M]
    [AddCommMonoid N] [Module K M] [Module K N] (T : M →ₗ[K] N) (p : ConfPoly M) :
    ConfPoly N :=
  p.mapRange T (map_zero T)

/-- Evaluation of `ConfPoly.mapCoeff T p` at degree `n`. -/
@[simp, grind =]
theorem ConfPoly.mapCoeff_apply {K M N : Type*} [Semiring K] [AddCommMonoid M]
    [AddCommMonoid N] [Module K M] [Module K N] (T : M →ₗ[K] N) (p : ConfPoly M) (n : ℕ) :
    p.mapCoeff T n = T (p n) :=
  Finsupp.mapRange_apply

/-- Apply a linear map coefficientwise to a bivariate formal conformal polynomial. -/
noncomputable def BivConfPoly.mapCoeff {K M N : Type*} [Semiring K] [AddCommMonoid M]
    [AddCommMonoid N] [Module K M] [Module K N] (T : M →ₗ[K] N) (p : BivConfPoly M) :
    BivConfPoly N :=
  p.mapRange T (map_zero T)

/-- Evaluation of `BivConfPoly.mapCoeff T p` at bidegree `(m, n)`. -/
@[simp, grind =]
theorem BivConfPoly.mapCoeff_apply {K M N : Type*} [Semiring K] [AddCommMonoid M]
    [AddCommMonoid N] [Module K M] [Module K N] (T : M →ₗ[K] N) (p : BivConfPoly M)
    (mn : ℕ × ℕ) :
    p.mapCoeff T mn = T (p mn) :=
  Finsupp.mapRange_apply

/-- Substitute `λ + μ` into a univariate formal conformal polynomial `p(λ) = ∑ s, pₛ λˢ`,
producing `∑ m n, Nat.choose (m + n) m • p (m + n) λᵐ μⁿ`. -/
noncomputable def ConfPoly.evalAtAdd {M : Type*} [AddCommMonoid M] (p : ConfPoly M) :
    BivConfPoly M :=
  Finsupp.onFinset (p.support.biUnion fun s ↦ Finset.antidiagonal s)
    (fun mn ↦ (mn.1 + mn.2).choose mn.1 • p (mn.1 + mn.2))
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finsupp.mem_support_iff]
      refine ⟨mn.1 + mn.2, fun hp ↦ hmn (by simp [hp]), rfl⟩)

/-- Evaluation of `p.evalAtAdd` at bidegree `(m, n)`. -/
@[simp, grind =]
theorem ConfPoly.evalAtAdd_apply {M : Type*} [AddCommMonoid M] (p : ConfPoly M) (m n : ℕ) :
    p.evalAtAdd (m, n) = (m + n).choose m • p (m + n) :=
  Finsupp.onFinset_apply

/-- Substitute `μ - λ` into a univariate formal conformal polynomial `p(λ) = ∑ s, pₛ λˢ`,
producing `∑ m n, ((-1 : K) ^ m * (m + n).choose m) • p (m + n) λᵐ μⁿ`. -/
noncomputable def ConfPoly.evalAtSub (K : Type*) {M : Type*} [Ring K] [AddCommGroup M]
    [Module K M] (p : ConfPoly M) : BivConfPoly M :=
  Finsupp.onFinset (p.support.biUnion fun s ↦ Finset.antidiagonal s)
    (fun mn ↦ ((-1 : K) ^ mn.1 * ((mn.1 + mn.2).choose mn.1 : K)) • p (mn.1 + mn.2))
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finsupp.mem_support_iff]
      refine ⟨mn.1 + mn.2, fun hp ↦ hmn (by simp [hp]), rfl⟩)

/-- Evaluation of `p.evalAtSub K` at bidegree `(m, n)`. -/
@[simp, grind =]
theorem ConfPoly.evalAtSub_apply (K : Type*) {M : Type*} [Ring K] [AddCommGroup M]
    [Module K M] (p : ConfPoly M) (m n : ℕ) :
    p.evalAtSub K (m, n) =
      ((-1 : K) ^ m * ((m + n).choose m : K)) • p (m + n) :=
  Finsupp.onFinset_apply

/-- Substitute `-∂ - λ` into a univariate formal conformal polynomial `p(λ) = ∑ s, pₛ λˢ` with
coefficients in a `K[X]`-module `R`, producing `∑ n, (∑ s ≥ n, (-1)ˢ (s.choose n) Xˢ⁻ⁿ • pₛ) λⁿ`. -/
noncomputable def ConfPoly.evalNegPartialSub (K : Type*) {R : Type*} [Ring K] [AddCommGroup R]
    [Module K R] [Module K[X] R] (p : ConfPoly R) : ConfPoly R :=
  Finsupp.onFinset (p.support.biUnion fun s ↦ Finset.range (s + 1))
    (fun n ↦ ∑ s ∈ p.support,
      if n ≤ s then ((-1 : K) ^ s * (s.choose n : K)) • ((Polynomial.X ^ (s - n) : K[X]) • p s)
      else 0)
    (fun n hn ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_range]
      by_contra! hall
      apply hn
      apply Finset.sum_eq_zero
      intro s hs
      have hlt := hall s hs
      have hns : ¬ n ≤ s := by omega
      simp [hns])

/-- Evaluation of `p.evalNegPartialSub K` at degree `n`. -/
theorem ConfPoly.evalNegPartialSub_apply (K : Type*) {R : Type*} [Ring K] [AddCommGroup R]
    [Module K R] [Module K[X] R] (p : ConfPoly R) (n : ℕ) :
    p.evalNegPartialSub K n =
      ∑ s ∈ p.support,
        if n ≤ s then ((-1 : K) ^ s * (s.choose n : K)) • ((Polynomial.X ^ (s - n) : K[X]) • p s)
        else 0 :=
  Finsupp.onFinset_apply

end PolyOps

/-! ### Even translation operator and Lie conformal superalgebras -/

/-- Typeclass asserting that the translation operator `∂ = (X : K[X]) • ·` on an internally
`ZMod 2`-graded `K[X]`-module `(M, ℳ)` preserves parity. -/
class IsEvenTranslation (K : Type*) {M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    [Module K[X] M] (ℳ : ZMod 2 → Submodule K M) : Prop where
  /-- Multiplication by `X` maps `ℳ i` into `ℳ i`. -/
  partial_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → (Polynomial.X : K[X]) • x ∈ ℳ i

/-- Multiplication by `X` commutes with the homogeneous projection `proj ℳ i` when the translation
operator is even. -/
theorem proj_partial_eq {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    [Module K[X] M] (ℳ : ZMod 2 → Submodule K M)
    [DirectSum.Decomposition ℳ] [IsEvenTranslation K ℳ] (i : ZMod 2) (x : M) :
    proj ℳ i ((Polynomial.X : K[X]) • x) = (Polynomial.X : K[X]) • proj ℳ i x := by
  induction x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous j m =>
    by_cases hij : j = i
    · subst hij
      rw [proj_of_mem_same ℳ m.property, proj_of_mem_same ℳ
          (IsEvenTranslation.partial_mem_grading m.property)]
    · rw [proj_of_mem_ne ℳ m.property hij, smul_zero,
        proj_of_mem_ne ℳ (IsEvenTranslation.partial_mem_grading m.property) hij]
  | @add x y hx hy =>
    rw [smul_add, map_add, map_add, smul_add, hx, hy]

end LieConformalSuperalgebra

namespace LieSuperalgebra

open Superalgebra LieConformalSuperalgebra
open scoped Polynomial

/-- A Lie conformal superalgebra over a characteristic-zero field `K` on an internally
`ZMod 2`-graded `K[X]`-module `(R, ℛ)` with even translation operator `∂ = X • ·`. -/
class LieConformalSuperalgebra (K : Type*) {R : Type*} [Field K] [CharZero K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ]
    extends IsEvenTranslation K ℛ where
  /-- The `n`-th product `a_{(n)} b` for `n : ℕ`. -/
  nProd : ℕ → R →ₗ[K] R →ₗ[K] R
  /-- Local finiteness `(C0)`: `a_{(n)} b = 0` for sufficiently large `n`. -/
  nProd_eventually_zero : ∀ a b : R, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nProd n a b = 0
  /-- Grading compatibility: `a_{(n)} b ∈ ℛ (i + j)` for `a ∈ ℛ i` and `b ∈ ℛ j`. -/
  nProd_mem_grading :
    ∀ (n : ℕ) ⦃i j : ZMod 2⦄ ⦃a b : R⦄, a ∈ ℛ i → b ∈ ℛ j → nProd n a b ∈ ℛ (i + j)
  /-- Conformal sesquilinearity `(C1)`: `(∂ a)_{(n)} b = -n • a_{(n-1)} b`. -/
  partial_nProd :
    ∀ (n : ℕ) (a b : R),
      nProd n ((Polynomial.X : K[X]) • a) b =
        if n = 0 then 0 else -((n : K) • nProd (n - 1) a b)
  /-- Skew-supersymmetry `(C2)` in `n`-product form. -/
  nProd_skew :
    ∀ (n : ℕ) ⦃i j : ZMod 2⦄ ⦃a b : R⦄, a ∈ ℛ i → b ∈ ℛ j →
      ∃ N : ℕ, (∀ k : ℕ, N ≤ k → nProd (n + k) b a = 0) ∧
        nProd n a b =
          -(Superalgebra.koszulSign i j •
            ∑ k ∈ Finset.range N,
              ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (n + k) b a))
  /-- Conformal Jacobi identity `(C3)` in `n`-product form. -/
  nProd_jacobi :
    ∀ (m n : ℕ) ⦃i j : ZMod 2⦄ ⦃a b : R⦄ (c : R), a ∈ ℛ i → b ∈ ℛ j →
      nProd m a (nProd n b c) =
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) • nProd (m + n - k) (nProd k a b) c) +
          Superalgebra.koszulSign i j • nProd n b (nProd m a c)

end LieSuperalgebra

namespace LieConformalSuperalgebra

open Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra
open scoped Polynomial

section CoreLCS

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- The formal `λ`-bracket `[a_λ b] = ∑ n, (n!)⁻¹ • (a_{(n)} b) λⁿ` of a Lie conformal
superalgebra. -/
noncomputable def lambdaBracket (a b : R) : ConfPoly R :=
  Finsupp.onFinset
    (Finset.range (Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) a b)))
    (fun n ↦ (n.factorial : K)⁻¹ • nProd (K := K) (ℛ := ℛ) n a b)
    (fun n hn ↦ by
      simp only [Finset.mem_range]
      by_contra! hle
      have h0 := Classical.choose_spec (nProd_eventually_zero (K := K) (ℛ := ℛ) a b) n hle
      exact hn (by simp [h0]))

/-- Degree-`n` coefficient of the formal `λ`-bracket `[a_λ b]`. -/
@[simp, grind =]
theorem lambdaBracket_apply (a b : R) (n : ℕ) :
    lambdaBracket ℛ a b n = (n.factorial : K)⁻¹ • nProd (K := K) (ℛ := ℛ) n a b :=
  Finsupp.onFinset_apply

/-- Left sesquilinearity `(C1)_λ`: `[(∂ a)_λ b] = -λ [a_λ b]`. -/
theorem lambdaBracket_partial_left (a b : R) :
    lambdaBracket ℛ ((Polynomial.X : K[X]) • a) b = -(lambdaBracket ℛ a b).shiftLambda := by
  ext n
  cases n with
  | zero =>
    simp [partial_nProd (K := K) (ℛ := ℛ) 0 a b]
  | succ m =>
    simp only [FunLike.coe_neg, Pi.neg_apply, lambdaBracket_apply, ConfPoly.shiftLambda_succ,
      partial_nProd (K := K) (ℛ := ℛ) (m + 1) a b, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    rw [smul_neg]
    congr 1
    rw [← smul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

/-- Bivariate polynomial `[a_λ q(μ)]` obtained by bracketing `a` on the left with a univariate
conformal polynomial `q(μ)`. -/
noncomputable def bracketLeftPoly (a : R) (q : ConfPoly R) : BivConfPoly R :=
  Finsupp.onFinset
    (q.support.biUnion fun n ↦
      (Finset.range (Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) a (q n)))).image
        (fun m ↦ (m, n)))
    (fun mn ↦ (mn.1.factorial : K)⁻¹ • nProd (K := K) (ℛ := ℛ) mn.1 a (q mn.2))
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
      have hq : q mn.2 ≠ 0 := fun h0 ↦ hmn (by simp [h0])
      refine ⟨mn.2, hq, mn.1, ?_, rfl⟩
      by_contra! hle
      have h0 := Classical.choose_spec
        (nProd_eventually_zero (K := K) (ℛ := ℛ) a (q mn.2)) mn.1 hle
      exact hmn (by simp [h0]))

/-- Bidegree-`(m, n)` coefficient of `[a_λ q(μ)]`. -/
@[simp, grind =]
theorem bracketLeftPoly_apply (a : R) (q : ConfPoly R) (m n : ℕ) :
    bracketLeftPoly ℛ a q (m, n) =
      (m.factorial : K)⁻¹ • nProd (K := K) (ℛ := ℛ) m a (q n) :=
  Finsupp.onFinset_apply

/-- Bivariate polynomial `[p(λ)_{λ+μ} c]` obtained by substituting `λ + μ` into the bracket of
`p(λ)` with `c`. -/
noncomputable def bracketRightPoly (p : ConfPoly R) (c : R) : BivConfPoly R :=
  Finsupp.onFinset
    (p.support.biUnion fun r ↦
      (Finset.range (Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) (p r) c))).biUnion
        fun s ↦ (Finset.antidiagonal s).image fun kn ↦ (r + kn.1, kn.2))
    (fun mn ↦ ∑ k ∈ Finset.range (mn.1 + 1),
      ((k.factorial : K)⁻¹ * (mn.2.factorial : K)⁻¹) •
        nProd (K := K) (ℛ := ℛ) (k + mn.2) (p (mn.1 - k)) c)
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range,
        Finset.mem_antidiagonal]
      by_contra! hall
      apply hmn
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hp : p (mn.1 - k) = 0
      · simp [hp]
      · have hk_le : k ≤ mn.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hlt : k + mn.2 <
            Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) (p (mn.1 - k)) c)
        · exact False.elim (hall (mn.1 - k) hp (k + mn.2) hlt (k, mn.2)
            rfl (Prod.ext (Nat.sub_add_cancel hk_le) rfl))
        · have h0 := Classical.choose_spec
            (nProd_eventually_zero (K := K) (ℛ := ℛ) (p (mn.1 - k)) c) (k + mn.2) (by omega)
          simp [h0])

/-- Bidegree-`(m, n)` coefficient of `[p(λ)_{λ+μ} c]`. -/
@[simp, grind =]
theorem bracketRightPoly_apply (p : ConfPoly R) (c : R) (m n : ℕ) :
    bracketRightPoly ℛ p c (m, n) =
      ∑ k ∈ Finset.range (m + 1),
        ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹) •
          nProd (K := K) (ℛ := ℛ) (k + n) (p (m - k)) c :=
  Finsupp.onFinset_apply

/-- Bivariate polynomial `[b_μ p(λ)]` obtained by bracketing `b` on the left (with parameter `μ`)
with a univariate conformal polynomial `p(λ)`. -/
noncomputable def bracketRightVarPoly (b : R) (p : ConfPoly R) : BivConfPoly R :=
  Finsupp.onFinset
    (p.support.biUnion fun m ↦
      (Finset.range (Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) b (p m)))).image
        (fun n ↦ (m, n)))
    (fun mn ↦ (mn.2.factorial : K)⁻¹ • nProd (K := K) (ℛ := ℛ) mn.2 b (p mn.1))
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
      have hp : p mn.1 ≠ 0 := fun h0 ↦ hmn (by simp [h0])
      refine ⟨mn.1, hp, mn.2, ?_, rfl⟩
      by_contra! hle
      have h0 := Classical.choose_spec
        (nProd_eventually_zero (K := K) (ℛ := ℛ) b (p mn.1)) mn.2 hle
      exact hmn (by simp [h0]))

/-- Bidegree-`(m, n)` coefficient of `[b_μ p(λ)]`. -/
@[simp, grind =]
theorem bracketRightVarPoly_apply (b : R) (p : ConfPoly R) (m n : ℕ) :
    bracketRightVarPoly ℛ b p (m, n) =
      (n.factorial : K)⁻¹ • nProd (K := K) (ℛ := ℛ) n b (p m) :=
  Finsupp.onFinset_apply

/-- Conformal Jacobi identity `(C3)_λ` in `λ`-bracket form:
`[a_λ [b_μ c]] = [[a_λ b]_{λ+μ} c] + (-1)^{|a||b|} [b_μ [a_λ c]]`. -/
theorem lambdaBracket_jacobi {i j : ZMod 2} {a b : R} (c : R) (ha : a ∈ ℛ i) (hb : b ∈ ℛ j) :
    bracketLeftPoly ℛ a (lambdaBracket ℛ b c) =
      bracketRightPoly ℛ (lambdaBracket ℛ a b) c +
        Superalgebra.koszulSign i j • bracketRightVarPoly ℛ b (lambdaBracket ℛ a c) := by
  ext ⟨m, n⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    bracketLeftPoly_apply, bracketRightPoly_apply, bracketRightVarPoly_apply, lambdaBracket_apply]
  rw [map_smul, map_smul, smul_smul, smul_smul, smul_comm (Superalgebra.koszulSign i j)]
  have hjac := congrArg (fun x ↦ ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) • x)
    (nProd_jacobi (K := K) (ℛ := ℛ) m n c ha hb)
  rw [smul_add, Finset.smul_sum] at hjac
  refine hjac.trans ?_
  congr 1
  · rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [map_smul, LinearMap.smul_apply, smul_smul, Nat.choose_symm hk_le]
    have hidx : m + n - (m - k) = k + n := by omega
    rw [hidx]
    refine congrArg
      (fun x : K ↦ x • nProd (K := K) (ℛ := ℛ) (k + n) (nProd (K := K) (ℛ := ℛ) (m - k) a b) c) ?_
    have hnat : (m - k).factorial * k.factorial * m.choose k = m.factorial := by
      have h1 := Nat.add_choose_mul_factorial_mul_factorial (m - k) k
      rw [Nat.sub_add_cancel hk_le] at h1
      linarith [mul_comm (m.choose k) ((m - k).factorial * k.factorial)]
    have hm_fac : (m.factorial : K) =
        ((m - k).factorial : K) * (k.factorial : K) * (m.choose k : K) := by
      exact_mod_cast hnat.symm
    have hne1 : ((m - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (m.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    rw [hm_fac]
    field_simp [hne1, hne2, hne3, hne4]
  · rw [mul_comm ((m.factorial : K)⁻¹)]

/-- The center `Z(R) = {a ∈ R | ∀ n b, a_{(n)} b = 0}` of a Lie conformal superalgebra `R`,
equipped with its canonical `K[X]`-submodule structure. -/
def center : Submodule K[X] R where
  carrier := {a : R | ∀ (n : ℕ) (b : R), nProd (K := K) (ℛ := ℛ) n a b = 0}
  add_mem' ha hb n c := by simp [ha n c, hb n c]
  zero_mem' n c := by simp
  smul_mem' p {a} ha := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro n b
      rw [add_smul, map_add, LinearMap.add_apply, hp n b, hq n b, add_zero]
    | monomial k c =>
      intro n b
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
      have hpow : ∀ (r : ℕ) (m : ℕ),
          nProd (K := K) (ℛ := ℛ) m ((Polynomial.X ^ r : K[X]) • a) b = 0 := by
        intro r
        induction r with
        | zero => intro m; simpa using ha m b
        | succ r ihr =>
          intro m
          rw [pow_succ', mul_smul, partial_nProd (K := K) (ℛ := ℛ)]
          split_ifs with hm
          · rfl
          · rw [ihr (m - 1), smul_zero, neg_zero]
      have hC : (Polynomial.C c : K[X]) • ((Polynomial.X ^ k : K[X]) • a) =
          c • ((Polynomial.X ^ k : K[X]) • a) :=
        algebraMap_smul K[X] c _
      rw [hC, map_smul, LinearMap.smul_apply, hpow k n, smul_zero]

/-- Membership in `center ℛ` characterized by vanishing of all `n`-products. -/
@[simp, grind =]
theorem mem_center_iff {a : R} :
    a ∈ center ℛ ↔ ∀ (n : ℕ) (b : R), nProd (K := K) (ℛ := ℛ) n a b = 0 := Iff.rfl

/-- Membership in `center ℛ` characterized by vanishing of the `λ`-bracket. -/
theorem mem_center_iff_lambdaBracket {a : R} :
    a ∈ center ℛ ↔ ∀ b : R, lambdaBracket ℛ a b = 0 := by
  refine ⟨fun ha b ↦ Finsupp.ext fun n ↦ by simp [ha n b], fun ha n b ↦ ?_⟩
  have hn := DFunLike.congr_fun (ha b) n
  simp only [lambdaBracket_apply, FunLike.coe_zero, Pi.zero_apply, smul_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at hn
  exact hn

/-- The centralizer `Z_a(R) = {b ∈ R | ∀ n, a_{(n)} b = 0}` of an element `a : R`. -/
def centralizer (a : R) : Submodule K R where
  carrier := {b : R | ∀ n : ℕ, nProd (K := K) (ℛ := ℛ) n a b = 0}
  add_mem' hb hc n := by simp [hb n, hc n]
  zero_mem' n := by simp
  smul_mem' c {b} hb n := by simp [hb n]

/-- Membership in `centralizer ℛ a` characterized by vanishing of `n`-products. -/
@[simp, grind =]
theorem mem_centralizer_iff {a b : R} :
    b ∈ centralizer ℛ a ↔ ∀ n : ℕ, nProd (K := K) (ℛ := ℛ) n a b = 0 := Iff.rfl

/-- Membership in `centralizer ℛ a` characterized by vanishing of the `λ`-bracket. -/
theorem mem_centralizer_iff_lambdaBracket {a b : R} :
    b ∈ centralizer ℛ a ↔ lambdaBracket ℛ a b = 0 := by
  refine ⟨fun hb ↦ Finsupp.ext fun n ↦ by simp [hb n], fun hb n ↦ ?_⟩
  have hn := DFunLike.congr_fun hb n
  simp only [lambdaBracket_apply, FunLike.coe_zero, Pi.zero_apply, smul_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at hn
  exact hn

end CoreLCS

/-- Automorphism of a Lie conformal superalgebra `R` over `K[X]`. -/
structure ConformalAut (K : Type*) {R : Type*} [Field K] [CharZero K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]
    extends R ≃ₗ[K[X]] R where
  /-- Parity preservation: `σ` maps `ℛ i` into `ℛ i`. -/
  map_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄, a ∈ ℛ i → toLinearEquiv a ∈ ℛ i
  /-- Compatibility with all `n`-products: `σ (a_{(n)} b) = (σ a)_{(n)} (σ b)`. -/
  map_nProd :
    ∀ (n : ℕ) (a b : R),
      toLinearEquiv (nProd (K := K) (ℛ := ℛ) n a b) =
        nProd (K := K) (ℛ := ℛ) n (toLinearEquiv a) (toLinearEquiv b)

noncomputable section AutGroup

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable {ℛ : ZMod 2 → Submodule K R} [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

instance : CoeFun (ConformalAut K ℛ) (fun _ ↦ R → R) where
  coe σ := σ.toLinearEquiv

@[ext]
theorem ConformalAut.ext {σ τ : ConformalAut K ℛ} (h : ∀ a : R, σ a = τ a) : σ = τ := by
  cases σ
  cases τ
  congr 1
  exact LinearEquiv.ext h

instance : One (ConformalAut K ℛ) where
  one :=
    { toLinearEquiv := LinearEquiv.refl K[X] R
      map_mem_grading := fun _ _ ha ↦ ha
      map_nProd := fun _ _ _ ↦ rfl }

instance : Mul (ConformalAut K ℛ) where
  mul σ τ :=
    { toLinearEquiv := τ.toLinearEquiv.trans σ.toLinearEquiv
      map_mem_grading := fun _ _ ha ↦ σ.map_mem_grading (τ.map_mem_grading ha)
      map_nProd := fun n a b ↦ by
        simp only [LinearEquiv.trans_apply]
        rw [τ.map_nProd, σ.map_nProd] }

instance : Inv (ConformalAut K ℛ) where
  inv σ :=
    { toLinearEquiv := σ.toLinearEquiv.symm
      map_mem_grading := fun i a ha ↦ by
        set x := σ.toLinearEquiv.symm a
        have hdecomp : proj ℛ 0 x + proj ℛ 1 x = x := proj_zero_add_proj_one ℛ x
        have hap : σ.toLinearEquiv (proj ℛ 0 x) + σ.toLinearEquiv (proj ℛ 1 x) = a := by
          rw [← map_add, hdecomp, LinearEquiv.apply_symm_apply]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · have h1 : proj ℛ 1 x = 0 := by
            apply σ.toLinearEquiv.injective
            rw [map_zero]
            have hp := congrArg (proj ℛ 1) hap
            rw [map_add, proj_of_mem_ne ℛ (σ.map_mem_grading (proj_mem ℛ 0 x)) (by decide),
              zero_add, proj_of_mem_same ℛ (σ.map_mem_grading (proj_mem ℛ 1 x)),
              proj_of_mem_ne ℛ ha (by decide)] at hp
            exact hp
          rw [← hdecomp, h1, add_zero]
          exact proj_mem ℛ 0 x
        · have h0 : proj ℛ 0 x = 0 := by
            apply σ.toLinearEquiv.injective
            rw [map_zero]
            have hp := congrArg (proj ℛ 0) hap
            rw [map_add, proj_of_mem_same ℛ (σ.map_mem_grading (proj_mem ℛ 0 x)),
              proj_of_mem_ne ℛ (σ.map_mem_grading (proj_mem ℛ 1 x)) (by decide),
              add_zero, proj_of_mem_ne ℛ ha (by decide)] at hp
            exact hp
          rw [← hdecomp, h0, zero_add]
          exact proj_mem ℛ 1 x
      map_nProd := fun n a b ↦ by
        apply σ.toLinearEquiv.injective
        rw [LinearEquiv.apply_symm_apply, σ.map_nProd,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }

@[simp, grind =]
theorem ConformalAut.one_apply (a : R) : (1 : ConformalAut K ℛ) a = a := rfl

@[simp, grind =]
theorem ConformalAut.mul_apply (σ τ : ConformalAut K ℛ) (a : R) :
    (σ * τ) a = σ (τ a) := rfl

@[simp, grind =]
theorem ConformalAut.inv_apply (σ : ConformalAut K ℛ) (a : R) :
    σ⁻¹ a = σ.toLinearEquiv.symm a := rfl

instance : Group (ConformalAut K ℛ) where
  mul_assoc _ _ _ := ConformalAut.ext fun _ ↦ rfl
  one_mul _ := ConformalAut.ext fun _ ↦ rfl
  mul_one _ := ConformalAut.ext fun _ ↦ rfl
  inv_mul_cancel σ := ConformalAut.ext fun a ↦ σ.toLinearEquiv.symm_apply_apply a

end AutGroup

end LieConformalSuperalgebra
